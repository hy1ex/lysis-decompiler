mod analysis;
mod block_analysis;
mod builder;
mod jfloat;
mod model;
mod nodebuilder;
mod nodes;
mod pawnfile;
mod source_structure;
mod sourcebuilder;
mod sourcemod_symbols;
mod structure;
mod typeprop;
mod types;
mod util;

use crate::analysis as na;
use crate::builder::MethodParser;
use crate::model::*;
use crate::nodebuilder::NodeBuilder;
use crate::nodes::NodeGraph;
use crate::pawnfile::PawnFile;
use crate::source_structure::SourceStructureBuilder;
use crate::sourcebuilder::{OutputSyntax, SourceBuilder};
use crate::typeprop::{BackwardTypePropagation, ForwardTypePropagation};
use std::cell::RefCell;
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;

fn panic_message(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else if let Some(s) = payload.downcast_ref::<&str>() {
        s.to_string()
    } else {
        "null".to_string()
    }
}

fn run_guarded<F: FnOnce() -> Result<(), String>>(f: F) -> Result<(), String> {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(r) => r,
        Err(p) => Err(panic_message(p)),
    }
}

pub fn preprocess_method(file: Rc<RefCell<PawnFile>>, func: FuncRef) -> Result<(), String> {
    let mut mp = MethodParser::new(file.clone(), func.clone());
    mp.preprocess()?;
    let nargs = mp.get_num_args();
    let code_len = file.borrow().code.bytes.len() as i64;
    if func.borrow().code_end() == code_len + 1 {
        func.borrow_mut().set_code_end(mp.get_exit_pc() - 4);
    }
    let need_args = {
        let fb = func.borrow();
        match fb.args() {
            None => true,
            Some(a) => a.len() < nargs as usize,
        }
    };
    if need_args {
        let mut args: Vec<Argument> = Vec::new();
        let mut start: usize = 0;
        let num = nargs as usize;
        {
            let fb = func.borrow();
            if let Some(existing) = fb.args() {
                start = existing.len();
                for a in existing {
                    args.push(a.clone());
                }
            }
        }
        for i in start..num {
            let mut arg = Argument::new(VariableType::Normal, &format!("_arg{}", i), 0, None, None);
            arg.generated = true;
            let added = file.borrow_mut().add_argument_dummy_var(&func, i as i32);
            if !added {
                match file.borrow().build_argument_info(&func, i as i32) {
                    Some(a) => arg = a,
                    None => panic!("null"),
                }
            }
            args.push(arg);
        }
        let mut i = num;
        loop {
            let arg = file.borrow().build_argument_info(&func, i as i32);
            match arg {
                None => break,
                Some(a) => args.push(a),
            }
            i += 1;
        }
        func.borrow_mut().set_arguments(args);
    }
    Ok(())
}

pub fn dump_method(
    file: Rc<RefCell<PawnFile>>,
    source: &mut SourceBuilder,
    func: FuncRef,
) -> Result<(), String> {
    let mut mp = MethodParser::new(file.clone(), func.clone());
    let graph = match mp.parse()? {
        Some(g) => g,
        None => return Ok(()),
    };

    let nb = NodeBuilder::new(file.clone(), graph);
    let nblocks = nb.build_nodes()?;
    let ngraph = NodeGraph::new(file.clone(), nblocks);

    na::remove_dead_code(&ngraph);

    let rewriter = na::NodeRewriter { graph: &ngraph };
    rewriter.rewrite()?;

    na::collapse_array_references(&ngraph);

    {
        let ftypes = ForwardTypePropagation::new(&ngraph);
        ftypes.propagate();
        let btypes = BackwardTypePropagation::new(&ngraph);
        btypes.propagate();
        ftypes.propagate();
        btypes.propagate();
    }

    na::collapse_array_references(&ngraph);

    {
        let ftypes = ForwardTypePropagation::new(&ngraph);
        let btypes = BackwardTypePropagation::new(&ngraph);
        ftypes.propagate();
        btypes.propagate();
    }

    na::coalesce_load_stores(&ngraph);
    na::handle_memcopys(&ngraph);
    na::analyze_heap_usage(&ngraph);
    na::remove_guards(&ngraph);
    na::remove_dead_code(&ngraph);

    let renamer = na::NodeRenamer { graph: &ngraph };
    renamer.rename();

    na::coalesce_loads_and_declarations(&ngraph);

    let mut sb = SourceStructureBuilder::new(ngraph);
    let structure = sb.build();
    source.write(&structure)?;
    Ok(())
}

fn usage() {
    eprintln!("usage: lysis [--syntax old|modern] <file.smx> or <file.amxx> or <file.amx>");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut syntax = OutputSyntax::Modern;
    let mut path: Option<String> = None;
    let mut i = 1;
    while i < args.len() {
        let arg = &args[i];
        if arg == "--syntax" {
            i += 1;
            if i >= args.len() {
                usage();
                return;
            }
            match OutputSyntax::parse(&args[i]) {
                Some(s) => syntax = s,
                None => {
                    eprintln!("unknown syntax mode: {}", args[i]);
                    usage();
                    return;
                }
            }
        } else if let Some(value) = arg.strip_prefix("--syntax=") {
            match OutputSyntax::parse(value) {
                Some(s) => syntax = s,
                None => {
                    eprintln!("unknown syntax mode: {}", value);
                    usage();
                    return;
                }
            }
        } else if arg.starts_with("--") {
            eprintln!("unknown option: {}", arg);
            usage();
            return;
        } else if path.is_none() {
            path = Some(arg.clone());
        } else {
            usage();
            return;
        }
        i += 1;
    }
    let path = match path {
        Some(p) => p,
        None => {
            usage();
            return;
        }
    };

    // Suppress Rust panic backtraces on stderr; errors are printed to stdout below.
    std::panic::set_hook(Box::new(|_| {}));

    let pf = match PawnFile::from_file(&path) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("{}", e);
            return;
        }
    };
    let file = Rc::new(RefCell::new(pf));

    let mut i: usize = 0;
    loop {
        let fun = {
            let fb = file.borrow();
            match fb.functions.as_ref().and_then(|fs| fs.get(i)) {
                Some(f) => f.clone(),
                None => break,
            }
        };
        let res = run_guarded(|| preprocess_method(file.clone(), fun.clone()));
        if let Err(e) = res {
            println!();
            println!("/* ERROR PREPROCESSING! {} */", e);
            let name = fun.borrow().sig.name.clone();
            println!(" function \"{}\" (number {})", name, i);
        }
        i += 1;
    }

    let mut source = SourceBuilder::with_syntax(file.clone(), syntax);
    if let Err(e) = source.write_globals() {
        eprintln!("{}", e);
    }

    let mut i: usize = 0;
    loop {
        let fun = {
            let fb = file.borrow();
            match fb.functions.as_ref().and_then(|fs| fs.get(i)) {
                Some(f) => f.clone(),
                None => break,
            }
        };
        if syntax == OutputSyntax::Modern && source.is_standard_include_function(&fun) {
            i += 1;
            continue;
        }
        source.reset_for_function();
        let res = run_guarded(|| dump_method(file.clone(), &mut source, fun.clone()));
        match res {
            Ok(()) => {}
            Err(e) => {
                println!();
                println!("/* ERROR! {} */", e);
                let name = fun.borrow().sig.name.clone();
                if syntax == OutputSyntax::Modern {
                    println!("// function \"{}\" (number {})", name, i);
                } else {
                    println!(" function \"{}\" (number {})", name, i);
                }
                source.recover_from_error();
                if syntax == OutputSyntax::Modern && !source.function_was_started() {
                    source.write_failed_stub(&fun);
                }
            }
        }
        source.end_function();
        i += 1;
    }
    source.finish();

    let _ = std::io::stdout().flush();
}
