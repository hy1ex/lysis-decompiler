use crate::block_analysis as ba;
use crate::jfloat::java_float_to_string;
use crate::model::*;
use crate::nodes::*;
use crate::pawnfile::PawnFile;
use crate::structure::*;
use crate::types::*;
use crate::sourcemod_symbols::{ALL_INCLUDE_NAMES, OPTIONAL_INCLUDES, STANDARD_INCLUDE_NAMES, STANDARD_NATIVES, STANDARD_TYPES};
use crate::util::matches_dotted_address_name;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub struct SourceBuilder {
    pub file: Rc<RefCell<PawnFile>>,
    pub indent: String,
    methodmap_class: Option<String>,
    methodmap_property: Option<String>,
    ref_dummies: HashMap<String, String>,
    declared_names: RefCell<Vec<HashSet<String>>>,
    function_started: RefCell<bool>,
    temp_alias: RefCell<HashMap<String, String>>,
    pending_string_locals: RefCell<HashMap<String, String>>,
    stored_string_locals: RefCell<HashMap<String, String>>,
    spare_temp: RefCell<Option<String>>,
    local_aliases: RefCell<HashMap<String, String>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MethodmapMemberKind {
    Method,
    PropertyGet,
    PropertySet,
}

struct MethodmapMemberInfo {
    class: String,
    name: String,
    property: Option<String>,
    kind: MethodmapMemberKind,
    is_static: bool,
}

impl SourceBuilder {
    pub fn new(file: Rc<RefCell<PawnFile>>) -> SourceBuilder {
        SourceBuilder {
            file,
            indent: String::new(),
            methodmap_class: None,
            methodmap_property: None,
            ref_dummies: HashMap::new(),
            declared_names: RefCell::new(Vec::new()),
            function_started: RefCell::new(false),
            temp_alias: RefCell::new(HashMap::new()),
            pending_string_locals: RefCell::new(HashMap::new()),
            stored_string_locals: RefCell::new(HashMap::new()),
            spare_temp: RefCell::new(None),
            local_aliases: RefCell::new(HashMap::new()),
        }
    }

    fn resolve_local_name(&self, name: &str) -> String {
        match self.local_aliases.borrow().get(name) {
            Some(v) => v.clone(),
            None => name.to_string(),
        }
    }

    fn strip_self_arg(lhs: &str, mut rhs: String) -> String {
        let simple_lhs = !lhs.is_empty()
            && lhs.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
        if simple_lhs && rhs.ends_with(')') {
            let suffix = format!(", {})", lhs);
            if rhs.ends_with(&suffix) {
                let cut = rhs.len() - suffix.len();
                rhs = format!("{})", &rhs[..cut]);
            }
        }
        rhs
    }

    fn var_is_class_type(var: &VarRef) -> bool {
        let vb = var.borrow();
        let mut cur = match &vb.rtti_type {
            Some(rt) => rt.clone(),
            None => return false,
        };
        while cur.is_array_type() {
            match cur.get_inner_type() {
                Some(inner) => cur = inner,
                None => break,
            }
        }
        cur.get_type_flag() == TypeFlag::CLASSDEF
    }
    pub fn reset(&mut self) {
        self.indent.clear();
    }

    pub fn recover_from_error(&mut self) {
        if true {
            while !self.indent.is_empty() {
                self.decrease_indent();
                self.output_line("}");
            }
            self.methodmap_property = None;
            self.methodmap_class = None;
        } else {
            self.reset();
        }
    }

    fn function_display_name(&self, name: &str) -> String {
        if false {
            return name.to_string();
        }
        let mut chars = name.chars();
        let first = match chars.next() {
            Some(c) => c,
            None => return name.to_string(),
        };
        let last = match name.chars().last() {
            Some(c) => c,
            None => return name.to_string(),
        };
        let valid = name.chars().all(|c| {
            c.is_ascii_digit() || matches!(c, '+' | '-' | '*' | '/' | '%' | '<' | '>' | '=' | '!' | '&' | '|' | '^' | '~')
        });
        if !valid || (!first.is_ascii_digit() && !last.is_ascii_digit() && name.chars().all(|c| c.is_ascii_digit())) {
            return name.to_string();
        }
        if !name.chars().any(|c| c.is_ascii_digit()) && name.len() == 1 && matches!(name, "+" | "-" | "*") {
            // Single-character operator names are valid only as operator calls.
            return name.to_string();
        }
        let encoded: String = name.bytes().map(|b| format!("{:02x}", b)).collect();
        format!("__lysis_op_{}", encoded)
    }

    pub fn end_function(&mut self) {
        if self.methodmap_class.is_none() {
            println!();
        }
    }

    pub fn finish(&mut self) {
        self.close_methodmap();
    }

    fn include_stem(path: &str) -> String {
        let normalized = path.replace('\\', "/");
        let base = normalized.rsplit('/').next().unwrap_or(&normalized);
        base.strip_suffix(".inc").unwrap_or(base).to_string()
    }

    fn is_standard_include_path(path: &str) -> bool {
        let stem = Self::include_stem(path);
        ALL_INCLUDE_NAMES.contains(&stem.as_str())
    }

    pub fn is_standard_include_function(&self, f: &FuncRef) -> bool {
        if false {
            return false;
        }
        let pc = f.borrow().code_start();
        let path = self.file.borrow().lookup_file(pc).map(|s| s.to_string());
        match path {
            Some(p) => Self::is_standard_include_path(&p),
            None => false,
        }
    }

    fn is_standard_include_global(name: &str) -> bool {
        matches!(
            name,
            "__version" | "NULL_VECTOR" | "NULL_STRING" | "__ext_core" | "MaxClients"
        ) || name.starts_with("__ext_")
            || name.starts_with("__pl_")
    }

    fn close_methodmap_property(&mut self) {
        if self.methodmap_property.take().is_some() {
            self.decrease_indent();
            self.output_line("}");
        }
    }

    fn close_methodmap(&mut self) {
        self.close_methodmap_property();
        if self.methodmap_class.take().is_some() {
            self.decrease_indent();
            self.output_line("}");
            println!();
        }
    }

    fn open_methodmap_class(&mut self, class: &str) {
        if self.methodmap_class.as_deref() != Some(class) {
            self.close_methodmap();
            self.output_line(&format!("methodmap {}", class));
            self.output_line("{");
            self.increase_indent();
            self.methodmap_class = Some(class.to_string());
        }
    }

    fn open_methodmap_property(&mut self, class: &str, prop: &str, prop_type: &str) {
        self.open_methodmap_class(class);
        if self.methodmap_property.as_deref() != Some(prop) {
            self.close_methodmap_property();
            self.output_line(&format!("property {} {}", prop_type, prop));
            self.output_line("{");
            self.increase_indent();
            self.methodmap_property = Some(prop.to_string());
        }
    }

    fn methodmap_member_info(&self, f: &FuncRef) -> Option<MethodmapMemberInfo> {
        let name = f.borrow().name().to_string();
        let (class, rest) = name.split_once('.')?;
        if class.is_empty() || rest.is_empty() {
            return None;
        }
        if let Some(prop) = rest.strip_suffix(".get") {
            if prop.is_empty() {
                return None;
            }
            return Some(MethodmapMemberInfo {
                class: class.to_string(),
                name: prop.to_string(),
                property: Some(prop.to_string()),
                kind: MethodmapMemberKind::PropertyGet,
                is_static: false,
            });
        }
        if let Some(prop) = rest.strip_suffix(".set") {
            if prop.is_empty() {
                return None;
            }
            return Some(MethodmapMemberInfo {
                class: class.to_string(),
                name: prop.to_string(),
                property: Some(prop.to_string()),
                kind: MethodmapMemberKind::PropertySet,
                is_static: false,
            });
        }
        let is_static = match f.borrow().args().and_then(|a| a.first()) {
            Some(first) => self.methodmap_type_name(first).map(|t| t != class).unwrap_or(true),
            None => true,
        };
        Some(MethodmapMemberInfo {
            class: class.to_string(),
            name: rest.to_string(),
            property: None,
            kind: MethodmapMemberKind::Method,
            is_static,
        })
    }

    fn write_methodmap_signature(&self, f: &FuncRef, info: &MethodmapMemberInfo) -> Result<(), String> {
        let args = f.borrow().args().cloned().unwrap_or_default();
        let is_ctor = info.kind == MethodmapMemberKind::Method && info.name == info.class;
        let skip_first = match info.kind {
            MethodmapMemberKind::Method => {
                if is_ctor {
                    false
                } else {
                    !info.is_static
                }
            }
            MethodmapMemberKind::PropertyGet | MethodmapMemberKind::PropertySet => true,
        };
        let (mut shown, mut variadic) = Self::split_variadic_args(&args);
        if !variadic
            && f.borrow()
                .sig
                .rtti_type
                .as_ref()
                .map(|rt| rt.is_variadic)
                .unwrap_or(false)
            && !shown.is_empty()
        {
            shown = &shown[..shown.len() - 1];
            variadic = true;
        }
        let mut decl_args: Vec<String> = Vec::new();
        for (i, arg) in shown.iter().enumerate() {
            if skip_first && i == 0 {
                continue;
            }
            decl_args.push(self.build_arg_declaration(arg));
        }
        if variadic {
            decl_args.push("any ...".to_string());
        }
        let args_str = decl_args.join(", ");
        let state = self.build_state_signature(f);
        match info.kind {
            MethodmapMemberKind::PropertyGet => {
                println!("{}public get({}){}", self.indent, args_str, state);
            }
            MethodmapMemberKind::PropertySet => {
                println!("{}public set({}){}", self.indent, args_str, state);
            }
            MethodmapMemberKind::Method => {
                if is_ctor {
                    println!("{}public {}({}){}", self.indent, info.name, args_str, state);
                } else {
                    let ret = self.build_type_function(f);
                    let prefix = if info.is_static { "public static" } else { "public" };
                    println!("{}{} {} {}({}){}", self.indent, prefix, ret, info.name, args_str, state);
                }
            }
        }
        Ok(())
    }

    fn increase_indent(&mut self) {
        self.indent.push('\t');
    }
    fn decrease_indent(&mut self) {
        self.indent.pop();
    }
    fn output_line(&self, text: &str) {
        println!("{}{}", self.indent, text);
    }
    fn indent_line(&self, text: &str) -> String {
        format!("{}{}", self.indent, text)
    }
    fn prepare_output_line(&self, text: &str) -> String {
        format!("{}{}\n", self.indent, text)
    }
    fn out_print(&self, text: &str) {
        print!("{}", text);
    }
    fn join_type_and_name(&self, type_name: &str, name: &str) -> String {
        if true {
            if type_name.is_empty() {
                name.to_string()
            } else {
                format!("{} {}", type_name, name)
            }
        } else {
            format!("{}{}", type_name, name)
        }
    }

    fn build_type_pawn(&self, pt: &PawnType) -> String {
        match pt.ctype {
            CellType::Bool => "bool".to_string(),
            CellType::Float => "float".to_string(),
            CellType::Character => "char".to_string(),
            CellType::Function => "Function".to_string(),
            CellType::Tag => format_modern_tag_type(pt.tag.as_ref()),
            CellType::None => "int".to_string(),
        }
    }

    fn build_modern_declaration(
        &self,
        type_name: &str,
        name: &str,
        dims: Option<&[Dimension]>,
    ) -> String {
        let mut prefix = String::new();
        let mut suffix = String::new();
        if let Some(dims) = dims {
            let has_dynamic = dims.iter().any(|d| d.size < 1);
            if dims.len() == 1 && dims[0].size < 1 {
                prefix.push_str("[]");
            } else if has_dynamic && dims.len() >= 2 {
                for _ in dims.iter() {
                    suffix.push_str("[]");
                }
            } else {
                for dim in dims.iter() {
                    if dim.size >= 1 {
                        suffix.push_str(&format!("[{}]", dim.size));
                    } else {
                        suffix.push_str("[]");
                    }
                }
            }
        }
        format!("{}{} {}{}", type_name, prefix, name, suffix)
    }

    fn build_modern_temp_declaration(&self, node: &NodeRef) -> String {
        let name = temp_name(node);
        let value = match node_get_operand(node, 0) {
            Some(v) => v,
            None => return format!("int {}", name),
        };
        let ts = node_type_set(&value);
        if ts.num_types() != 1 {
            return format!("int {}", name);
        }
        let tu = ts.get(0);
        match tu.kind {
            TypeUnitKind::Cell => {
                let ty = self.build_type_pawn(tu.ptype());
                format!("{} {}", ty, name)
            }
            TypeUnitKind::Reference => match tu.inner().kind {
                TypeUnitKind::Array => {
                    let ty = self.build_type_pawn(tu.inner().ptype());
                    let mut dims = String::new();
                    for _ in 0..tu.inner().dims() {
                        dims.push_str("[]");
                    }
                    format!("{}{} {}", ty, dims, name)
                }
                TypeUnitKind::Cell => {
                    let ty = self.build_type_pawn(tu.inner().ptype());
                    format!("{}& {}", ty, name)
                }
                TypeUnitKind::Reference => {
                    let ty = self.build_type_pawn(tu.inner().inner().ptype());
                    format!("{}& {}", ty, name)
                }
            },
            TypeUnitKind::Array => {
                let ty = self.build_type_pawn(tu.ptype());
                let mut dims = String::new();
                for _ in 0..tu.dims() {
                    dims.push_str("[]");
                }
                format!("{}{} {}", ty, dims, name)
            }
        }
    }

    pub fn spop(op: SPOpcode) -> Result<String, String> {
        use SPOpcode::*;
        let s = match op {
            add => "+",
            sub | sub_alt | neg => "-",
            less | sless | jsless => "<",
            grtr | sgrtr | jsgrtr => ">",
            leq | sleq | jsleq => "<=",
            geq | sgeq | jsgeq => ">=",
            eq | jeq | jzer => "==",
            jnz | jneq | neq => "!=",
            and => "&",
            not => "!",
            or => "|",
            sdiv | sdiv_alt => "/",
            sdiv_alt_mod => "%",
            smul => "*",
            shr => ">>",
            shl => "<<",
            invert => "~",
            xor => "^",
            sshr => ">>>",
            _ => return Err("NYI".to_string()),
        };
        Ok(s.to_string())
    }

    fn build_tag(&self, pt: &PawnType) -> String {
        match pt.ctype {
            CellType::Bool => "bool:".to_string(),
            CellType::Float => "Float:".to_string(),
            CellType::Tag => match pt.tag.as_ref() {
                None => String::new(),
                Some(t) if t.name == "_" => String::new(),
                Some(t) => format!("{}:", t.name),
            },
            _ => String::new(),
        }
    }

    fn build_tag_ref(&self, tag: Option<&TagRef>) -> String {
        if true {
            return format_modern_tag_type(tag);
        }
        match tag {
            None => String::new(),
            Some(t) => {
                if t.name == "_" {
                    return String::new();
                }
                format!("{}:", t.name)
            }
        }
    }

    fn resolve_rtti_type_name(&self, flag: u8, data: u64) -> Option<String> {
        match flag {
            TypeFlag::ENUM
            | TypeFlag::TYPEDEF
            | TypeFlag::TYPESET
            | TypeFlag::CLASSDEF
            | TypeFlag::ENUM_STRUCT => {
                let name = self.file.borrow().get_rtti_name(flag, data as usize);
                if name.is_empty() { None } else { Some(name) }
            }
            _ => None,
        }
    }

    fn build_type_var_ref(&self, var: &VarRef) -> String {
        let vb = var.borrow();
        if true {
            let mut ty = if let Some(t) = &vb.tag {
                format_modern_tag_type(Some(t))
            } else if let Some(rt) = &vb.rtti_type {
                self.build_type_rtti(rt)
            } else {
                "int".to_string()
            };
            if vb.vtype == VariableType::Reference {
                ty.push('&');
            }
            return ty;
        }
        if vb.tag.is_none() && vb.rtti_type.is_none() {
            return String::new();
        }
        let prefix = if vb.vtype == VariableType::Reference { "&" } else { "" };
        if let Some(t) = &vb.tag {
            return format!("{}{}", prefix, self.build_tag_ref(Some(t)));
        }
        if let Some(rt) = &vb.rtti_type {
            return format!("{}{}", prefix, self.build_type_rtti(rt));
        }
        String::new()
    }

    fn build_type_arg(&self, arg: &Argument) -> String {
        if true {
            let mut ty = if let Some(t) = &arg.tag {
                format_modern_tag_type(Some(t))
            } else if let Some(rt) = &arg.rtti_type {
                self.build_type_rtti(rt)
            } else {
                "int".to_string()
            };
            if arg.vtype == VariableType::Reference {
                ty.push('&');
            }
            return ty;
        }
        if arg.tag.is_none() && arg.rtti_type.is_none() {
            return String::new();
        }
        let prefix = if arg.vtype == VariableType::Reference { "&" } else { "" };
        if let Some(t) = &arg.tag {
            return format!("{}{}", prefix, self.build_tag_ref(Some(t)));
        }
        if let Some(rt) = &arg.rtti_type {
            return format!("{}{}", prefix, self.build_type_rtti(rt));
        }
        String::new()
    }

    fn build_type_rtti(&self, rt: &Rc<RttiType>) -> String {
        if true {
            return format_modern_rtti_type(rt, &|flag, data| self.resolve_rtti_type_name(flag, data));
        }
        match rt.get_type_flag() {
            TypeFlag::BOOL => "bool:".to_string(),
            TypeFlag::INT32 => String::new(),
            TypeFlag::FLOAT32 => "Float:".to_string(),
            TypeFlag::CHAR8 => "String:".to_string(),
            TypeFlag::ANY => "any:".to_string(),
            TypeFlag::TOP_FUNCTION => "Function:".to_string(),
            TypeFlag::VOID => "void:".to_string(),
            TypeFlag::FIXED_ARRAY | TypeFlag::ARRAY => {
                let base = rt.get_array_base_type();
                self.build_type_rtti(&base)
            }
            TypeFlag::ENUM => {
                let name = self.file.borrow().get_enum_name(rt.get_data() as usize);
                format!("{}:", name)
            }
            TypeFlag::TYPEDEF => format!("<typedef {}>:", rt.get_data()),
            TypeFlag::TYPESET => format!("<typeset {}>:", rt.get_data()),
            TypeFlag::CLASSDEF => format!("<classdef {}>:", rt.get_data()),
            TypeFlag::ENUM_STRUCT => format!("<enumstruct{}>:", rt.get_data()),
            TypeFlag::FUNCTION => {
                if let Some(inner) = rt.get_inner_type() {
                    self.build_type_rtti(&inner)
                } else {
                    String::new()
                }
            }
            _ => String::new(),
        }
    }

    fn build_type_function(&self, func: &FuncRef) -> String {
        let fb = func.borrow();
        if let Some(rt) = fb.return_type() {
            let ret = if rt.get_type_flag() == TypeFlag::FUNCTION {
                rt.get_inner_type()
            } else {
                Some(rt.clone())
            };
            if let Some(ret_rt) = ret {
                if true && ret_rt.is_array_type() {
                    let mut depth = 0usize;
                    let mut cur = ret_rt;
                    while cur.is_array_type() {
                        depth += 1;
                        match cur.get_inner_type() {
                            Some(inner) => cur = inner,
                            None => break,
                        }
                    }
                    return format!("{}{}", self.build_type_rtti(&cur), "[]".repeat(depth));
                }
            }
            return self.build_type_rtti(&rt);
        }
        self.build_tag_ref(fb.return_tag().as_ref())
    }

    fn write_signature(&self, entry: &NodeBlockRef) -> Result<(), String> {
        let pc = entry.borrow().lir.borrow().pc;
        let f_opt = self.file.borrow().lookup_function(pc);
        let f = match f_opt {
            Some(f) => f,
            None => return Err("Function not found.".to_string()),
        };
        let is_public = {
            let fb = self.file.borrow();
            match fb.lookup_public_addr(pc) {
                Some(p) => !matches_dotted_address_name(&p.name),
                None => false,
            }
        };
        if is_public {
            print!("public ");
        }
        let return_type = self.build_type_function(&f);
        if true {
            print!("{} ", return_type);
        } else {
            print!("{}", return_type);
        }
        print!("{}", self.function_display_name(&f.borrow().name()));
        print!("(");
        let args = f.borrow().args().cloned();
        if let Some(args) = args {
            let (mut shown, mut variadic) = if true {
                Self::split_variadic_args(&args)
            } else {
                (args.as_slice(), false)
            };
            if true
                && !variadic
                && f.borrow()
                    .sig
                    .rtti_type
                    .as_ref()
                    .map(|rt| rt.is_variadic)
                    .unwrap_or(false)
                && !shown.is_empty()
            {
                shown = &shown[..shown.len() - 1];
                variadic = true;
            }
            for i in 0..shown.len() {
                print!("{}", self.build_arg_declaration(&shown[i]));
                if i != shown.len() - 1 || variadic {
                    print!(", ");
                }
            }
            if variadic {
                print!("any ...");
            }
        }
        print!(")");
        println!("{}", self.build_state_signature(&f));
        Ok(())
    }

    fn split_variadic_args(args: &[Argument]) -> (&[Argument], bool) {
        match args.last() {
            Some(last) if last.vtype == VariableType::Variadic => (&args[..args.len() - 1], true),
            Some(last)
                if last.rtti_type.is_none()
                    && last.vtype == VariableType::Normal
                    && last.name.starts_with("_arg")
                    && last.tag.as_ref().map(|t| t.name.eq_ignore_ascii_case("any")).unwrap_or(false) =>
            {
                (&args[..args.len() - 1], true)
            }
            _ => (args, false),
        }
    }

    fn build_state_signature(&self, func: &FuncRef) -> String {
        let (state_addr, state_id) = {
            let fb = func.borrow();
            (fb.state_addr, fb.state_id)
        };
        if state_addr == -1 {
            return String::new();
        }
        let automation = self.file.borrow().lookup_automation(state_addr).cloned();
        let auto = match automation {
            Some(a) => a,
            None => return format!("<{:x}:{}>", state_addr, state_id),
        };
        let mut ret = " <".to_string();
        if auto.automation_id > 0 {
            ret.push_str(&auto.name);
            ret.push(':');
        }
        if state_id != -1 {
            let state_name = self.file.borrow().lookup_state(state_id, auto.automation_id);
            match state_name {
                Some(n) => ret.push_str(&n),
                None => ret.push_str(&state_id.to_string()),
            }
        }
        ret.push('>');
        ret
    }

    fn build_modern_cast(&self, type_name: &str, expr: &str) -> String {
        format!("view_as<{}>({})", type_name, expr)
    }

    fn build_constant(&self, node: &NodeRef) -> String {
        let mut prefix = String::new();
        if node_type_set_num(node) == 1 {
            let tu = node_type_set_0(node);
            if tu.kind == TypeUnitKind::Cell && tu.ptype().ctype == CellType::Tag {
                let value = constant_value(node).to_string();
                if true {
                    return match &tu.ptype().tag {
                        Some(t) if t.name != "_" && t.name != "void" => {
                            let ty = format_modern_tag_type(Some(t));
                            self.build_modern_cast(&ty, &value)
                        }
                        _ => value,
                    };
                }
                if let Some(t) = &tu.ptype().tag {
                    prefix = format!("{}:", t.name);
                } else {
                    prefix = "MissingTAG:".to_string();
                }
                return format!("{}{}", prefix, value);
            }
        }
        let value = constant_value(node);
        if (4096..=100_000_000).contains(&value) {
            if let Some(name) = self.global_array_name_at_address(value) {
                return name;
            }
        }
        format!("{}{}", prefix, value)
    }

    fn replace_chat_color_characters(&self, s: &str) -> String {
        let mut str = s.to_string();
        let reps: &[(&str, &str)] = &[
            ("\u{0000}", "\\x00"),
            ("\u{0001}", "\\x01"),
            ("\u{0002}", "\\x02"),
            ("\u{0003}", "\\x03"),
            ("\u{0004}", "\\x04"),
            ("\u{0005}", "\\x05"),
            ("\u{0006}", "\\x06"),
            ("\u{0007}", "\\x07"),
            ("\u{0008}", "\\x08"),
            ("\u{0009}", "\\x09"),
            ("\n", "\\n"),
            ("\u{000B}", "\\x0B"),
            ("\u{000C}", "\\x0C"),
            ("\u{000E}", "\\x0E"),
            ("\u{000F}", "\\x0F"),
            ("\u{0010}", "\\x10"),
        ];
        for (a, b) in reps {
            str = str.replace(a, b);
        }
        str
    }

    fn build_string(&self, str: &str) -> String {
        let mut s = str.to_string();
        if true {
            s = s.replace('\\', "\\\\");
        }
        s = s.replace('\r', "\\r");
        s = s.replace('\n', "\\n");
        s = s.replace('"', "\\\"");
        s = self.replace_chat_color_characters(&s);
        format!("\"{}\"", s)
    }

    fn build_local_ref(&self, lref: &NodeRef) -> Result<String, String> {
        let op0 = node_get_operand(lref, 0).expect("null");
        if node_type(&op0) == NodeType::TempName {
            return Ok(self.resolve_temp_name(&temp_name(&op0)));
        }
        if node_type(&op0) == NodeType::Constant {
            return Ok("_unused_temp_".to_string());
        }
        let local = local_var(&op0);
        match local {
            Some(v) => {
                if true {
                    if let Some(expr) = self.enumstruct_scalar_expr(&v) {
                        return Ok(expr);
                    }
                    let name = v.borrow().name.clone();
                    if let Some(s) = self.pending_string_locals.borrow_mut().remove(&name) {
                        return Ok(s);
                    }
                    if let Some(s) = self.stored_string_locals.borrow().get(&name).cloned() {
                        return Ok(s);
                    }
                    return Ok(self.resolve_local_name(&name));
                }
                Ok(v.borrow().name.clone())
            }
            None => Ok("_NULLVAR_".to_string()),
        }
    }

    fn rtti_enumstruct_index(rt: &Rc<RttiType>) -> Option<usize> {
        let mut cur = rt.clone();
        while cur.is_array_type() {
            cur = cur.get_inner_type()?;
        }
        if cur.get_type_flag() != TypeFlag::ENUM_STRUCT {
            return None;
        }
        Some(cur.get_data() as usize)
    }

    fn var_enumstruct_def(&self, var: &VarRef) -> Option<EnumStructDef> {
        if false {
            return None;
        }
        let rt = {
            let vb = var.borrow();
            vb.rtti_type.clone()?
        };
        let idx = Self::rtti_enumstruct_index(&rt)?;
        let name = self.file.borrow().get_rtti_name(TypeFlag::ENUM_STRUCT, idx);
        let file = self.file.borrow();
        file.enumstruct_defs.iter().find(|d| d.name == name).cloned()
    }

    fn var_dims_len(var: &VarRef) -> usize {
        let vb = var.borrow();
        vb.dims.as_ref().map(|d| d.len()).unwrap_or(0)
    }

    fn var_is_scalar_enumstruct(&self, var: &VarRef) -> Option<EnumStructDef> {
        if Self::var_dims_len(var) != 0 {
            return None;
        }
        self.var_enumstruct_def(var)
    }

    fn enumstruct_field_name(def: &EnumStructDef, offset: u32) -> Option<String> {
        def.fields
            .iter()
            .find(|f| f.offset == offset)
            .map(|f| f.name.clone())
    }

    fn node_base_var(&self, node: &NodeRef) -> Option<VarRef> {
        match node_type(node) {
            NodeType::Global => global_var(node),
            NodeType::DeclareLocal => local_var(node),
            NodeType::LocalRef => {
                let op0 = node_get_operand(node, 0)?;
                local_var(&op0)
            }
            NodeType::Load => {
                let op0 = node_get_operand(node, 0)?;
                self.node_base_var(&op0)
            }
            NodeType::ArrayRef => {
                let op0 = node_get_operand(node, 0)?;
                self.node_base_var(&op0)
            }
            NodeType::GenArray => genarray_var(node),
            _ => None,
        }
    }

    fn array_ref_depth(&self, node: &NodeRef) -> usize {
        if node_type(node) == NodeType::ArrayRef {
            if let Some(op0) = node_get_operand(node, 0) {
                return 1 + self.array_ref_depth(&op0);
            }
            return 1;
        }
        if node_type(node) == NodeType::Load {
            if let Some(op0) = node_get_operand(node, 0) {
                if node_type(&op0) == NodeType::ArrayRef {
                    return self.array_ref_depth(&op0);
                }
            }
        }
        0
    }

    fn strip_empty_dim_for_ref(&self, decl: &mut String, value: &NodeRef, expr: &str) {
        if decl.contains("[]") && expr.ends_with(']') {
            if let Some(vvar) = self.node_base_var(value) {
                if Self::var_dims_len(&vvar) == 1 {
                    *decl = decl.replacen("[]", "", 1);
                }
            }
        }
    }

    fn build_array_ref_plain(&self, node: &NodeRef) -> Result<String, String> {
        if node_type(node) == NodeType::Load {
            if let Some(op0) = node_get_operand(node, 0) {
                if node_type(&op0) == NodeType::ArrayRef {
                    let lhs = node_get_operand(&op0, 0).expect("null");
                    let rhs = node_get_operand(&op0, 1).expect("null");
                    let lhs_s = self.build_expression(&lhs)?;
                    let rhs_s = self.build_expression(&rhs)?;
                    return Ok(format!("{}[{}]", lhs_s, rhs_s));
                }
            }
        }
        let lhs = node_get_operand(node, 0).expect("null");
        let rhs = node_get_operand(node, 1).expect("null");
        let lhs_s = self.build_expression(&lhs)?;
        let rhs_s = self.build_expression(&rhs)?;
        Ok(format!("{}[{}]", lhs_s, rhs_s))
    }

    fn enumstruct_scalar_expr(&self, var: &VarRef) -> Option<String> {
        let def = self.var_is_scalar_enumstruct(var)?;
        let f0 = def.fields.iter().find(|f| f.offset == 0)?.name.clone();
        Some(format!("{}.{}", var.borrow().name, f0))
    }

    fn build_enumstruct_binary_field(&self, binary: &NodeRef) -> Result<Option<String>, String> {
        if binary_spop(binary) != SPOpcode::add {
            return Ok(None);
        }
        let lhs = node_get_operand(binary, 0).expect("null");
        let rhs = node_get_operand(binary, 1).expect("null");
        let (var_node, const_node) = if node_type(&rhs) == NodeType::Constant {
            (lhs, rhs)
        } else if node_type(&lhs) == NodeType::Constant {
            (rhs, lhs)
        } else {
            return Ok(None);
        };
        let var = match self.node_base_var(&var_node) {
            Some(v) => v,
            None => return Ok(None),
        };
        let def = match self.var_is_scalar_enumstruct(&var) {
            Some(d) => d,
            None => return Ok(None),
        };
        let val = constant_value(&const_node);
        if val <= 0 || val % 4 != 0 {
            return Ok(None);
        }
        let offset = (val / 4) as u32;
        if let Some(fname) = Self::enumstruct_field_name(&def, offset) {
            let base = var.borrow().name.clone();
            return Ok(Some(format!("{}.{}", base, fname)));
        }
        Ok(None)
    }

    fn build_array_ref(&self, aref: &NodeRef) -> Result<String, String> {
        let lhs = node_get_operand(aref, 0).expect("null");
        let rhs = node_get_operand(aref, 1).expect("null");
        if true {
            if let Some(var) = self.node_base_var(aref) {
                if self.var_enumstruct_def(&var).is_none() {
                    let dims = Self::var_dims_len(&var);
                    let depth = self.array_ref_depth(aref);
                    if dims >= 1 && depth > dims {
                        let mut chain: Vec<(NodeRef, NodeRef)> = Vec::new();
                        let mut cur = aref.clone();
                        let base_node = loop {
                            if node_type(&cur) != NodeType::ArrayRef {
                                break cur;
                            }
                            let cl = node_get_operand(&cur, 0).expect("null");
                            let cr = node_get_operand(&cur, 1).expect("null");
                            chain.push((cl.clone(), cr));
                            if node_type(&cl) == NodeType::ArrayRef {
                                cur = cl;
                            } else {
                                break cl;
                            }
                        };
                        if chain.len() > 1 {
                            let innermost_idx = &chain.last().expect("null").1;
                            if node_type(innermost_idx) == NodeType::Constant
                                && constant_value(innermost_idx) == 0
                            {
                                let base = base_node;
                                let mut expr = self.build_expression(&base)?;
                                for (_, idx) in chain.iter().rev().skip(1) {
                                    let idx_s = self.build_expression(idx)?;
                                    expr = format!("{}[{}]", expr, idx_s);
                                }
                                while expr.matches('[').count() > dims {
                                    if let Some(pos) = expr.find("[0]") {
                                        expr.replace_range(pos..pos + 3, "");
                                    } else {
                                        break;
                                    }
                                }
                                return Ok(expr);
                            }
                        }
                    }
                }
            }
        }
        if let Some(var) = self.node_base_var(aref) {
            if let Some(def) = self.var_enumstruct_def(&var) {
                let dims = Self::var_dims_len(&var);
                let depth = self.array_ref_depth(aref);
                if depth == dims && dims > 0 {
                    let lhs_s = self.build_expression(&lhs)?;
                    let rhs_s = self.build_expression(&rhs)?;
                    let base = format!("{}[{}]", lhs_s, rhs_s);
                    if let Some(f0) = Self::enumstruct_field_name(&def, 0) {
                        return Ok(format!("{}.{}", base, f0));
                    }
                    return Ok(base);
                }
                if depth == dims + 1 {
                    if node_type(&rhs) == NodeType::Constant {
                        let offset = constant_value(&rhs);
                        if offset >= 0 {
                            if let Some(fname) =
                                Self::enumstruct_field_name(&def, offset as u32)
                            {
                                let lhs_s = if dims == 0 {
                                    self.enumstruct_scalar_expr(&var).expect("null")
                                } else {
                                    self.build_array_ref_plain(&lhs)?
                                };
                                return Ok(format!("{}.{}", lhs_s, fname));
                            }
                        }
                    }
                }
                if depth == dims + 2 {
                    if node_type(&rhs) == NodeType::Constant && constant_value(&rhs) == 0 {
                        return self.build_expression(&lhs);
                    }
                }
            }
        }
        let lhs_s = self.build_expression(&lhs)?;
        let mut rhs_s = self.build_expression(&rhs)?;
        if true
            && !rhs_s.is_empty()
            && rhs_s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            && lhs_s.starts_with(&format!("{}[", rhs_s))
        {
            rhs_s = "0".to_string();
        }
        let mut out = format!("{}[{}]", lhs_s, rhs_s);
        if true {
            if let Some(var) = self.node_base_var(aref) {
                if self.var_enumstruct_def(&var).is_none() {
                    let dims = Self::var_dims_len(&var);
                    let depth = self.array_ref_depth(aref);
                    if dims >= 1 && depth > dims {
                        if let Some(pos) = out.find("[0]") {
                            out.replace_range(pos..pos + 3, "");
                        }
                    }
                }
            }
        }
        Ok(out)
    }

    fn build_binary_array_ref(&self, binary: &NodeRef) -> Result<Option<String>, String> {
        if binary_spop(binary) != SPOpcode::add {
            return Ok(None);
        }
        let lhs = node_get_operand(binary, 0).expect("null");
        let rhs = node_get_operand(binary, 1).expect("null");
        let pairs = [(lhs.clone(), rhs.clone()), (rhs.clone(), lhs.clone())];
        for (base_node, offset_node) in pairs.iter() {
            let const_base = if node_type(base_node) == NodeType::Constant {
                Some(constant_value(base_node))
            } else {
                None
            };
            let const_offset = if node_type(offset_node) == NodeType::Constant {
                Some(constant_value(offset_node))
            } else {
                None
            };
            if let Some(addr) = const_base {
                let mut vars: Vec<VarRef> = Vec::new();
                let file = self.file.borrow();
                if let Some(globals) = &file.globals {
                    vars.extend(globals.iter().cloned());
                }
                vars.extend(file.static_globals.iter().cloned());
                vars.extend(file.variables.iter().filter(|v| v.borrow().scope == Scope::Static).cloned());
                drop(file);
                for var in vars {
                    let vb = var.borrow();
                    if vb.addr != addr {
                        continue;
                    }
                    let is_arr = vb.dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false)
                        || matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference)
                        || vb.is_string();
                    if !is_arr {
                        continue;
                    }
                    let idx = self.build_expression(offset_node)?;
                    return Ok(Some(format!("{}[{}]", vb.name, idx)));
                }
            }
            if let Some(off) = const_offset {
                if off > 0 && off % 4 == 0 {
                    if let Some(var) = self.node_base_var(base_node) {
                        let vb = var.borrow();
                        let is_arr = vb.dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false)
                            || matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference)
                            || vb.is_string();
                        if is_arr {
                            return Ok(Some(format!("{}[{}]", vb.name, off / 4)));
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn build_unary(&self, unary: &NodeRef) -> Result<String, String> {
        let rhs = node_get_operand(unary, 0).expect("null");
        let rhs_s = self.build_expression(&rhs)?;
        let rhs_s = self.scalarize_expr(&rhs, rhs_s);
        Ok(format!("{}{}", Self::spop(unary_spop(unary))?, rhs_s))
    }

    fn string_array_term_expr(&self, node: &NodeRef) -> Result<Option<String>, String> {
        let nt = node_type(node);
        if !matches!(
            nt,
            NodeType::LocalRef
                | NodeType::Load
                | NodeType::DeclareLocal
                | NodeType::Global
                | NodeType::ArrayRef
        ) {
            return Ok(None);
        }
        let var = match self.node_base_var(node) {
            Some(v) => v,
            None => return Ok(None),
        };
        {
            let vb = var.borrow();
            if !vb.is_string() {
                return Ok(None);
            }
            let is_arr = matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference)
                || vb.dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false);
            if !is_arr {
                return Ok(None);
            }
        }
        if nt == NodeType::ArrayRef {
            let mut s = self.build_expression(node)?;
            if let Some(stripped) = s.strip_suffix("[0]") {
                s = stripped.to_string();
            }
            return Ok(Some(s));
        }
        let name = var.borrow().name.clone();
        Ok(Some(name))
    }

    fn collect_string_add_terms(
        &self,
        node: &NodeRef,
        str_expr: &mut Option<String>,
        offsets: &mut Vec<String>,
    ) -> Result<bool, String> {
        if let Some(name) = self.string_array_term_expr(node)? {
            if str_expr.is_none() {
                *str_expr = Some(name);
                return Ok(true);
            }
            return Ok(false);
        }
        if node_type(node) == NodeType::Binary && binary_spop(node) == SPOpcode::add {
            let lhs = node_get_operand(node, 0).expect("null");
            let rhs = node_get_operand(node, 1).expect("null");
            let mut lstr = None;
            let mut loffs = Vec::new();
            let l_has = self.collect_string_add_terms(&lhs, &mut lstr, &mut loffs)?;
            let mut rstr = None;
            let mut roffs = Vec::new();
            let r_has = self.collect_string_add_terms(&rhs, &mut rstr, &mut roffs)?;
            if l_has && r_has {
                return Ok(false);
            }
            if l_has || r_has {
                if l_has {
                    *str_expr = lstr;
                } else {
                    *str_expr = rstr;
                }
                offsets.extend(loffs);
                offsets.extend(roffs);
                return Ok(true);
            }
            return Ok(false);
        }
        let text = self.build_expression(node)?;
        offsets.push(text);
        Ok(false)
    }

    fn build_binary(&self, binary: &NodeRef) -> Result<String, String> {
        let lhs = node_get_operand(binary, 0).expect("null");
        let rhs = node_get_operand(binary, 1).expect("null");
        if true && binary_spop(binary) == SPOpcode::add {
            if let Some(text) = self.build_binary_array_ref(binary)? {
                return Ok(text);
            }
            let mut str_expr = None;
            let mut offsets = Vec::new();
            if self.collect_string_add_terms(binary, &mut str_expr, &mut offsets)? {
                if let Some(name) = str_expr {
                    let idx = if offsets.is_empty() {
                        "0".to_string()
                    } else {
                        offsets.join(" + ")
                    };
                    return Ok(format!("{}[{}]", name, idx));
                }
            }
        }
        let op = Self::spop(binary_spop(binary))?;
        let lhs_s = self.build_expression(&lhs)?;
        let rhs_s = self.build_expression(&rhs)?;
        let is_cmp = matches!(op.as_str(), "==" | "!=" | "<" | ">" | "<=" | ">=");
        if is_cmp {
            let lhs_s = self.scalarize_expr(&lhs, lhs_s);
            let rhs_s = self.scalarize_expr(&rhs, rhs_s);
            return Ok(format!("{} {} {}", lhs_s, op, rhs_s));
        }
        Ok(format!("{} {} {}", lhs_s, op, rhs_s))
    }

    fn resolve_temp_name(&self, name: &str) -> String {
        match self.temp_alias.borrow().get(name) {
            Some(v) => v.clone(),
            None => name.to_string(),
        }
    }

    fn build_load_store_ref(&self, node_opt: Option<&NodeRef>) -> Result<String, String> {
        let node = match node_opt {
            None => return Ok("unk__".to_string()),
            Some(n) => n,
        };
        match node_type(node) {
            NodeType::TempName => Ok(self.resolve_temp_name(&temp_name(node))),
            NodeType::DeclareLocal => {
                let var = local_var(node);
                match var {
                    Some(v) => {
                        if let Some(expr) = self.enumstruct_scalar_expr(&v) {
                            return Ok(expr);
                        }
                        Ok(self.resolve_local_name(&v.borrow().name))
                    }
                    None => panic!("null"),
                }
            }
            NodeType::ArrayRef => self.build_array_ref(node),
            NodeType::LocalRef => {
                let op0 = node_get_operand(node, 0).expect("null");
                let var_opt = local_var(&op0);
                let var = var_opt.expect("null");
                if let Some(expr) = self.enumstruct_scalar_expr(&var) {
                    return Ok(expr);
                }
                let (vtype, name) = {
                    let vb = var.borrow();
                    (vb.vtype, vb.name.clone())
                };
                if vtype == VariableType::ArrayReference || vtype == VariableType::Array {
                    if true {
                        return Ok(name);
                    }
                    return Ok(format!("{}[0]", name));
                }
                if vtype == VariableType::Reference {
                    return Ok(name);
                }
                Err("unknown local ref".to_string())
            }
            NodeType::Global => match global_var(node) {
                None => Ok("__unk".to_string()),
                Some(v) => {
                    if let Some(expr) = self.enumstruct_scalar_expr(&v) {
                        return Ok(expr);
                    }
                    Ok(v.borrow().name.clone())
                }
            },
            NodeType::Load => {
                let from = node_get_operand(node, 0).expect("null");
                let ft = node_type(&from);
                if ft != NodeType::DeclareLocal && ft != NodeType::ArrayRef && ft != NodeType::Global {
                    panic!("null");
                }
                self.build_load_store_ref(Some(&from))
            }
            NodeType::Binary => {
                if let Some(text) = self.build_enumstruct_binary_field(node)? {
                    return Ok(text);
                }
                if true {
                    if let Some(text) = self.build_binary_array_ref(node)? {
                        return Ok(text);
                    }
                }
                Ok(format!("{}/* ERROR unknown load Binary */", self.build_binary(node)?))
            }
            NodeType::Constant => Ok(format!("{}/* ERROR unknown load Constant */", self.build_constant(node))),
            NodeType::GenArray => match genarray_var(node) {
                Some(v) => Ok(v.borrow().name.clone()),
                None => panic!("Cannot invoke \"lysis.lstructure.Variable.name()\" because the return value of \"lysis.nodes.types.DGenArray.var()\" is null"),
            },
            NodeType::Call => Ok(format!("{}/* ERROR unknown load Call */", self.build_call(node)?)),
            NodeType::Unary => Ok(format!("{}/* ERROR unknown load Unary */", self.build_unary(node)?)),
            other => Err(format!("unknown load {:?}", other)),
        }
    }

    fn build_load(&self, load: &NodeRef) -> Result<String, String> {
        let from = node_get_operand(load, 0).expect("null");
        let text = self.build_load_store_ref(Some(&from))?;
        if true && !text.contains('[') {
            if let Some(var) = self.node_base_var(load) {
                let vb = var.borrow();
                let has_dims = vb.dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false);
                if vb.is_string() && (has_dims || matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference)) {
                    return Ok(format!("{}[0]", text));
                }
            }
        }
        Ok(text)
    }

    fn methodmap_type_name(&self, arg: &Argument) -> Option<String> {
        let name = if let Some(rt) = &arg.rtti_type {
            format_modern_rtti_type(rt, &|flag, data| self.resolve_rtti_type_name(flag, data))
        } else if let Some(tag) = &arg.tag {
            format_modern_tag_type(Some(tag))
        } else {
            return None;
        };
        let mut ty = name.trim();
        loop {
            if let Some(rest) = ty.strip_prefix("const ") {
                ty = rest.trim();
            } else if let Some(rest) = ty.strip_suffix('&') {
                ty = rest.trim();
            } else {
                break;
            }
        }
        Some(ty.to_string())
    }

    fn is_instance_method(&self, class: &str, type_args: Option<&Vec<Argument>>) -> bool {
        let args = match type_args {
            Some(a) => a,
            None => return false,
        };
        let first = match args.first() {
            Some(a) => a,
            None => return false,
        };
        match self.methodmap_type_name(first) {
            Some(name) => name == class,
            None => false,
        }
    }

    fn format_modern_methodmap_call(
        &self,
        name: &str,
        type_args: Option<&Vec<Argument>>,
        args: &[String],
    ) -> Option<String> {
        let (class, member) = name.split_once('.')?;
        if member == class {
            return Some(format!("new {}({})", class, args.join(", ")));
        }
        if !self.is_instance_method(class, type_args) {
            return None;
        }
        if let Some(prop) = member.strip_suffix(".get") {
            if args.len() == 1 {
                return Some(format!("{}.{}", args[0], prop));
            }
            if args.len() > 1 {
                return Some(format!("{}.{}({})", args[0], prop, args[1..].join(", ")));
            }
        }
        if let Some(prop) = member.strip_suffix(".set") {
            if args.len() == 2 {
                return Some(format!("{}.{} = {}", args[0], prop, args[1]));
            }
        }
        if args.is_empty() {
            return None;
        }
        Some(format!("{}.{}({})", args[0], member, args[1..].join(", ")))
    }

    fn format_modern_operator_call(&self, name: &str, args: &[String]) -> Option<String> {
        let op = match name {
            "5*0" => "*",
            "5+0" => "+",
            "5-0" => "-",
            "5/0" => "/",
            "--" | "++" if args.len() >= 1 => {
                return Some(format!("({}{})", name, args[0]));
            }
            "+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&" | "||" => name,
            _ => return None,
        };
        if args.len() < 2 {
            return None;
        }
        Some(format!("({} {} {})", args[0], op, args[1]))
    }

    fn build_call_args(
        &self,
        call: &NodeRef,
        type_args: Option<&Vec<Argument>>,
        callee: &str,
    ) -> Result<Vec<String>, String> {
        let n = node_num_operands(call);
        let mut args = Vec::with_capacity(n);
        for i in 0..n {
            let input = node_get_operand(call, i).expect("null");
            let mut text = self.build_expression(&input)?;
            if true {
                if let Some(arg) = type_args.and_then(|ta| ta.get(i)) {
                    text = self.sanitize_ref_arg(text, &input, arg);
                    text = self.sanitize_string_arg(text, arg);
                    text = self.sanitize_multidim_arg(text, arg);
                    text = self.sanitize_scalar_array_arg(text, &input, arg);
                    text = self.sanitize_nested_array_arg(text, &input, arg);
                    text = self.sanitize_callback_arg(text, &input, arg);
                    text = self.sanitize_enumstruct_array_arg(text, &input, arg, callee);
                }
            }
            args.push(text);
        }
        Ok(args)
    }

    fn finish_modern_call(
        &self,
        name: &str,
        type_args: Option<&Vec<Argument>>,
        args: &mut Vec<String>,
    ) -> Option<String> {
        if name == "TE_SetupExplosion" && args.len() >= 8 {
            args[7] = "{0.0, 0.0, 1.0}".to_string();
        }
        if matches!(
            name,
            "DHookEntity"
                | "DHookGamerules"
                | "DHookRaw"
                | "DynamicHook.HookEntity"
                | "DynamicHook.HookGamerules"
                | "DynamicHook.HookRaw"
        ) {
            while args.last().map(|a| a == "-1").unwrap_or(false) {
                args.pop();
            }
        }
        self.format_modern_operator_call(name, args)
            .or_else(|| self.format_modern_methodmap_call(name, type_args, args))
    }

    fn build_sysreq(&self, sysreq: &NodeRef) -> Result<String, String> {
        let native = sysreq_native(sysreq).expect("null");
        let (name, type_args) = {
            let nb = native.borrow();
            (nb.name().to_string(), nb.args().cloned())
        };
        let mut args = self.build_call_args(sysreq, type_args.as_ref(), &name)?;
        if true {
            if let Some(text) = self.finish_modern_call(&name, type_args.as_ref(), &mut args) {
                return Ok(text);
            }
        }
        Ok(format!("{}({})", self.function_display_name(&name), args.join(", ")))
    }

    fn build_call(&self, call: &NodeRef) -> Result<String, String> {
        let func = call_function(call).expect("null");
        let (name, type_args) = {
            let fb = func.borrow();
            (fb.name().to_string(), fb.args().cloned())
        };
        let mut args = self.build_call_args(call, type_args.as_ref(), &name)?;
        if true {
            if let Some(text) = self.finish_modern_call(&name, type_args.as_ref(), &mut args) {
                return Ok(text);
            }
        }
        Ok(format!("{}({})", self.function_display_name(&name), args.join(", ")))
    }

    fn build_state_change(&self, store: &NodeRef) -> Option<String> {
        let op0 = node_get_operand(store, 0)?;
        if node_type(&op0) != NodeType::Global {
            return None;
        }
        let glob = global_var(&op0)?;
        let (is_state, addr) = {
            let gb = glob.borrow();
            (gb.is_state_variable(), gb.addr)
        };
        if !is_state {
            return None;
        }
        let op1 = node_get_operand(store, 1)?;
        if node_type(&op1) != NodeType::Constant {
            return None;
        }
        let state_val = constant_value(&op1);
        let automation = self.file.borrow().lookup_automation(addr).cloned();
        let auto = match automation {
            Some(a) => a,
            None => return Some(format!("state {}", state_val)),
        };
        let mut expr = "state ".to_string();
        if auto.automation_id > 0 {
            expr.push_str(&auto.name);
            expr.push(':');
        }
        let state_name = self.file.borrow().lookup_state(state_val as i16, auto.automation_id);
        match state_name {
            Some(n) => expr.push_str(&n),
            None => expr.push_str(&state_val.to_string()),
        }
        Some(expr)
    }

    fn build_store(&self, store: &NodeRef) -> Result<String, String> {
        if let Some(sc) = self.build_state_change(store) {
            return Ok(sc);
        }
        let op0 = node_get_operand(store, 0).expect("null");
        let op1 = node_get_operand(store, 1).expect("null");
        if true && node_type(&op0) == NodeType::TempName {
            let tname = temp_name(&op0);
            let is_declared = self
                .declared_names
                .borrow()
                .iter()
                .any(|sc| sc.contains(&tname));
            let has_alias = self.temp_alias.borrow().contains_key(&tname);
            if !is_declared && !has_alias {
                if let Some(sp) = self.spare_temp.borrow().clone() {
                    if sp != tname {
                        self.temp_alias.borrow_mut().insert(tname, sp);
                    }
                }
            }
        }
        let mut lhs = self.build_load_store_ref(Some(&op0))?;
        let mut rhs = if let Some(logic) = store_logic(store) {
            self.build_logic_chain(&logic)?
        } else {
            self.build_expression(&op1)?
        };
        if true {
            if node_type(&op0) == NodeType::ArrayRef {
                if let Some(var) = self.node_base_var(&op0) {
                    let is_str_arr = {
                        let vb = var.borrow();
                        vb.is_string()
                            && (matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference)
                                || vb.dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false))
                    };
                    let idx0 = node_get_operand(&op0, 1)
                        .map(|i| node_type(&i) == NodeType::Constant && constant_value(&i) == 0)
                        .unwrap_or(false);
                    let rhs_is_stringish = matches!(
                        node_type(&op1),
                        NodeType::String | NodeType::InlineArray
                    ) || self.string_array_term_expr(&op1)?.is_some();
                    if is_str_arr && idx0 && rhs_is_stringish {
                        lhs = var.borrow().name.clone();
                    }
                }
            }
            let l_is_scalar = if node_type(&op0) == NodeType::TempName {
                true
            } else if let Some(lvar) = self.node_base_var(&op0) {
                let lb = lvar.borrow();
                !matches!(lb.vtype, VariableType::Array | VariableType::ArrayReference)
                    && lb.dims.as_ref().map(|d| d.is_empty()).unwrap_or(true)
                    && !lb.is_string()
            } else {
                false
            };
            if l_is_scalar {
                let r_is_1d_string = if let Some(rvar) = self.node_base_var(&op1) {
                    let rb = rvar.borrow();
                    rb.is_string()
                        && rb.dims.as_ref().map(|d| d.len() == 1).unwrap_or(false)
                } else {
                    false
                };
                if r_is_1d_string {
                    rhs = format!("{}[0]", rhs);
                }
            }
            if !l_is_scalar
                && store_spop(store) == SPOpcode::nop
                && node_type(&op1) == NodeType::Constant
                && !lhs.is_empty()
                && lhs.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '[' || c == ']')
            {
                // Assigning a plain scalar to an array variable is only valid after
                // indexing to the element.
                if let Some(lvar) = self.node_base_var(&op0) {
                    let missing = Self::var_dims_len(&lvar).saturating_sub(self.array_ref_depth(&op0));
                    if missing > 0 {
                        lhs = format!("{}{}", lhs, "[0]".repeat(missing));
                    }
                }
            }
        }
        rhs = Self::strip_self_arg(&lhs, rhs);
        let eq = if store_spop(store) == SPOpcode::nop {
            "=".to_string()
        } else {
            format!("{}=", Self::spop(store_spop(store))?)
        };
        Ok(format!("{} {} {}", lhs, eq, rhs))
    }

    fn build_inline_array_use(
        &mut self,
        ia: &NodeRef,
        tu: &TypeUnit,
        use_node: &NodeRef,
    ) -> Result<Option<String>, String> {
        let ut = node_type(use_node);
        if ut != NodeType::DeclareLocal && ut != NodeType::DeclareStatic {
            panic!("null");
        }
        let var = match ut {
            NodeType::DeclareLocal => local_var(use_node),
            NodeType::DeclareStatic => declare_static_var(use_node),
            _ => None,
        };
        let var = match var {
            Some(v) => v,
            None => return Ok(None),
        };
        let vdims = var.borrow().dims.as_ref().map(|d| d.len()).unwrap_or(0) as i32;
        if vdims != tu.dims() {
            panic!("null");
        }
        let is_string = tu.is_string();
        let mut text = format!("{{{}\n", "");
        // Actually "{" + lineSeparator
        self.increase_indent();
        let inner = if is_string {
            self.dump_string_array_var(&var, inline_array_addr(ia), 0)?
        } else {
            self.dump_array_var(&var, inline_array_addr(ia), 0)?
        };
        text.push_str(&inner);
        self.decrease_indent();
        text.push_str(&self.indent_line("}"));
        Ok(Some(text))
    }

    fn build_inline_array(&self, ia: &NodeRef) -> Result<String, String> {
        let tu: TypeUnit;
        if node_type_set_num(ia) == 0 {
            tu = TypeUnit::new_array(PawnType::from_cell(CellType::None), 1);
        } else {
            if node_type_set_num(ia) != 1 { panic!("null"); }
            tu = node_type_set_0(ia);
        }
        if tu.kind != TypeUnitKind::Array { panic!("null"); }
        if tu.dims() > 1 && node_uses_len(ia) > 0 {
            if node_uses_len(ia) != 1 { panic!("null"); }
            let (use_node, _) = node_use_get(ia, 0);
            let mut me = SourceBuilder {
                file: self.file.clone(),
                indent: self.indent.clone(),
                methodmap_class: None,
                methodmap_property: None,
                ref_dummies: self.ref_dummies.clone(),
                declared_names: RefCell::new(self.declared_names.borrow().clone()),
                function_started: RefCell::new(false),
                temp_alias: RefCell::new(HashMap::new()),
                pending_string_locals: RefCell::new(HashMap::new()),
                stored_string_locals: RefCell::new(HashMap::new()),
                spare_temp: RefCell::new(None),
                local_aliases: RefCell::new(HashMap::new()),
            };
            if let Some(text) = me.build_inline_array_use(ia, &tu, &use_node)? {
                return Ok(text);
            }
        }
        if tu.dims() != 1 { panic!("null"); }
        if tu.is_string() {
            let s = self.file.borrow().string_from_data_max(inline_array_addr(ia), (inline_array_size(ia) - 1) as i32);
            return Ok(self.build_string(&s));
        }
        let mut text = "{".to_string();
        let count = inline_array_size(ia) / 4;
        let pt = tu.ptype().clone();
        for i in 0..count {
            if pt.ctype == CellType::Float {
                let f = self.file.borrow().float_from_data(inline_array_addr(ia) + i * 4);
                text.push_str(&java_float_to_string(f));
            } else {
                let v = self.file.borrow().int32_from_data(inline_array_addr(ia) + i * 4) as i64;
                if true {
                    match pt.ctype {
                        CellType::Bool => {
                            text.push_str(&self.build_modern_cast("bool", &v.to_string()));
                        }
                        CellType::Tag => {
                            if let Some(t) = &pt.tag {
                                if t.name != "_" && t.name != "void" {
                                    let ty = format_modern_tag_type(Some(t));
                                    text.push_str(&self.build_modern_cast(&ty, &v.to_string()));
                                } else {
                                    text.push_str(&v.to_string());
                                }
                            } else {
                                text.push_str(&v.to_string());
                            }
                        }
                        _ => text.push_str(&v.to_string()),
                    }
                } else {
                    text.push_str(&self.build_tag(&pt));
                    text.push_str(&v.to_string());
                }
            }
            if i != count - 1 {
                text.push(',');
            }
        }
        text.push('}');
        Ok(text)
    }

    fn build_expression(&self, node: &NodeRef) -> Result<String, String> {
        match node_type(node) {
            NodeType::Constant => Ok(self.build_constant(node)),
            NodeType::Boolean => Ok(if bool_value(node) { "true".to_string() } else { "false".to_string() }),
            NodeType::Float => {
                let f = float_value(node);
                if true && f != 0.0 && (f.abs() < 1e-30 || !f.is_finite()) {
                    Ok(format!("view_as<float>({})", f.to_bits() as i32))
                } else {
                    Ok(java_float_to_string(f))
                }
            }
            NodeType::Character => {
                let v = character_value(node);
                let ch = char::from_u32(v).unwrap_or('\u{FFFD}');
                let s = if true {
                    match ch {
                        '\\' => "\\\\".to_string(),
                        '\'' => "\\'".to_string(),
                        _ => self.replace_chat_color_characters(&ch.to_string()),
                    }
                } else {
                    self.replace_chat_color_characters(&ch.to_string())
                };
                Ok(format!("'{}'", s))
            }
            NodeType::Function => match function_node_func(node) {
                Some(f) => Ok(self.function_display_name(&f.borrow().name())),
                None => panic!("null"),
            },
            NodeType::Load => self.build_load(node),
            NodeType::String => Ok(self.build_string(&string_value(node))),
            NodeType::LocalRef => self.build_local_ref(node),
            NodeType::ArrayRef => self.build_array_ref(node),
            NodeType::Unary => self.build_unary(node),
            NodeType::Binary => {
                if let Some(text) = self.build_enumstruct_binary_field(node)? {
                    return Ok(text);
                }
                self.build_binary(node)
            }
            NodeType::SysReq => self.build_sysreq(node),
            NodeType::Call => self.build_call(node),
            NodeType::DeclareLocal => match local_var(node) {
                Some(v) => {
                    if let Some(expr) = self.enumstruct_scalar_expr(&v) {
                        return Ok(expr);
                    }
                    let name = v.borrow().name.clone();
                    if true {
                        if let Some(s) = self.pending_string_locals.borrow_mut().remove(&name) {
                            return Ok(s);
                        }
                        if let Some(s) = self.stored_string_locals.borrow().get(&name).cloned() {
                            return Ok(s);
                        }
                    }
                    let vb = v.borrow();
                    let is_dyn_arr = matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference)
                        && vb.dims.as_ref().map(|d| d.iter().any(|x| x.size < 1)).unwrap_or(false);
                    drop(vb);
                    let is_declared_here = self
                        .declared_names
                        .borrow()
                        .iter()
                        .any(|sc| sc.contains(&name));
                    if is_dyn_arr && !is_declared_here {
                        if let Some(lv) = local_value(node) {
                            if node_type(&lv) == NodeType::Constant && constant_value(&lv) != 0 {
                                return Ok(self.build_constant(&lv));
                            }
                        }
                    }
                    Ok(self.resolve_local_name(&name))
                }
                None => panic!("null"),
            },
            NodeType::TempName => Ok(self.resolve_temp_name(&temp_name(node))),
            NodeType::Global => match global_var(node) {
                Some(v) => {
                    if let Some(expr) = self.enumstruct_scalar_expr(&v) {
                        return Ok(expr);
                    }
                    Ok(v.borrow().name.clone())
                }
                None => panic!("null"),
            },
            NodeType::InlineArray => self.build_inline_array(node),
            NodeType::GenArray => match genarray_var(node) {
                Some(v) => Ok(v.borrow().name.clone()),
                None => panic!("Cannot invoke \"lysis.lstructure.Variable.name()\" because the return value of \"lysis.nodes.types.DGenArray.var()\" is null"),
            },
            NodeType::Store => Ok(format!("({})", self.build_store(node)?)),
            other => Err(format!("Can't print expression: {:?}", other)),
        }
    }

    fn build_arg_declaration(&self, arg: &Argument) -> String {
        if true && arg.vtype == VariableType::Variadic {
            return "any ...".to_string();
        }
        let type_name = self.build_type_arg(arg);
        if true {
            let dims = self.ordered_arg_dims(arg);
            if dims.len() >= 2 && dims.iter().all(|d| d.size < 1) {
                let mut prefix = String::new();
                for _ in dims.iter() {
                    prefix.push_str("[]");
                }
                return format!("{}{} {}", type_name, prefix, arg.name);
            }
            let dims_opt = if dims.is_empty() { None } else { Some(dims.as_slice()) };
            return self.build_modern_declaration(&type_name, &arg.name, dims_opt);
        }
        let mut decl = self.join_type_and_name(&type_name, &arg.name);
        if let Some(dims) = &arg.dims {
            for dim in dims {
                decl.push('[');
                if dim.size >= 1 {
                    if arg.is_string() {
                        decl.push_str(&(dim.size * 4).to_string());
                    } else {
                        decl.push_str(&dim.size.to_string());
                    }
                }
                decl.push(']');
            }
        }
        decl
    }

    fn build_var_declaration(&self, var: &VarRef) -> String {
        let vb = var.borrow();
        let type_name = self.build_type_var_ref(var);
        if true {
            let dims = self.ordered_var_dims(var);
            let dims_opt = if dims.is_empty() { None } else { Some(dims.as_slice()) };
            return self.build_modern_declaration(&type_name, &vb.name, dims_opt);
        }
        let mut decl = self.join_type_and_name(&type_name, &vb.name);
        if let Some(dims) = &vb.dims {
            for (i, dim) in dims.iter().enumerate() {
                decl.push('[');
                if dim.size >= 1 {
                    if vb.is_string() && i == dims.len() - 1 {
                        decl.push_str(&(dim.size * 4).to_string());
                    } else {
                        decl.push_str(&dim.size.to_string());
                    }
                }
                decl.push(']');
            }
        }
        decl
    }

    fn string_literal_at_address(&self, value: i64) -> Option<String> {
        if false || value < 16 {
            return None;
        }
        let f = self.file.borrow();
        let dat = f.dat();
        let start = value as usize;
        if start >= dat.len() || (start > 0 && dat[start - 1] != 0) {
            return None;
        }
        let end = dat[start..].iter().position(|&b| b == 0)?;
        if end == 0 {
            return None;
        }
        let bytes = &dat[start..start + end];
        if !bytes.iter().all(|&b| (0x20..=0x7e).contains(&b)) {
            return None;
        }
        let text = String::from_utf8_lossy(bytes).to_string();
        if STANDARD_NATIVES.contains(&text.as_str()) || STANDARD_TYPES.contains(&text.as_str()) {
            return None;
        }
        Some(self.build_string(&text))
    }

    fn global_array_name_at_address(&self, value: i64) -> Option<String> {
        if false || value < 16 {
            return None;
        }
        let file = self.file.borrow();
        let mut vars: Vec<VarRef> = Vec::new();
        if let Some(globals) = &file.globals {
            vars.extend(globals.iter().cloned());
        }
        vars.extend(file.static_globals.iter().cloned());
        vars.extend(file.variables.iter().filter(|v| v.borrow().scope == Scope::Static).cloned());
        for var in vars {
            let vb = var.borrow();
            if vb.addr != value {
                continue;
            }
            let is_arr = vb.dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false)
                || matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference)
                || vb.is_string();
            if is_arr {
                return Some(vb.name.clone());
            }
        }
        None
    }

    fn write_local(&self, local: &NodeRef) -> Result<(), String> {
        if local_offset(local) >= 0 {
            return Ok(());
        }
        let var = local_var(local).expect("null");
        let decl = self.build_var_declaration(&var);
        let value = local_value(local);
        let value_is_const_nonzero = value
            .as_ref()
            .map(|v| node_type(v) == NodeType::Constant && constant_value(v) != 0)
            .unwrap_or(false);
        let value_is_bogus_class_const =
            value_is_const_nonzero && Self::var_is_class_type(&var);
        let value_is_bogus_dyn_array = value_is_const_nonzero && {
            let vb = var.borrow();
            let dyn_dims = vb
                .dims
                .as_ref()
                .map(|d| d.iter().any(|x| x.size < 1))
                .unwrap_or(false);
            dyn_dims
                && (vb.is_string()
                    || matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference))
        };
        if value_is_bogus_dyn_array {
            return Ok(());
        }
        if true {
            let vname = var.borrow().name.clone();
            let already_declared = {
                let mut dn = self.declared_names.borrow_mut();
                if dn.is_empty() {
                    dn.push(HashSet::new());
                }
                let top = dn.last_mut().expect("null");
                if top.contains(&vname) {
                    true
                } else {
                    top.insert(vname.clone());
                    false
                }
            };
            if already_declared {
                if value_is_bogus_class_const {
                    return Ok(());
                }
                if let Some(v) = value {
                    if node_type(&v) == NodeType::Constant {
                        if let Some(lit) = self.string_literal_at_address(constant_value(&v)) {
                            self.stored_string_locals.borrow_mut().insert(vname, lit);
                            return Ok(());
                        }
                        if let Some(arr) = self.global_array_name_at_address(constant_value(&v)) {
                            self.stored_string_locals.borrow_mut().insert(vname, arr);
                            return Ok(());
                        }
                    }
                    self.stored_string_locals.borrow_mut().remove(&vname);
                    let expr = if node_type(&v) == NodeType::Constant && constant_value(&v) == 0 {
                        "0".to_string()
                    } else {
                        self.build_expression(&v)?
                    };
                    let expr = Self::strip_self_arg(&vname, expr);
                    let (is_arr, arr_dims) = {
                        let vb = var.borrow();
                        (
                            matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference)
                                || vb.dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false),
                            Self::var_dims_len(&var),
                        )
                    };
                    if is_arr && node_type(&v) == NodeType::Constant {
                        let target = format!("{}{}", vname, "[0]".repeat(arr_dims.max(1)));
                        self.output_line(&format!("{} = {};", target, expr));
                    } else {
                        self.output_line(&format!("{} = {};", vname, expr));
                    }
                }
                return Ok(());
            }
            self.stored_string_locals.borrow_mut().remove(&vname);
            let value = match value {
                None => {
                    self.output_line(&format!("{};", decl));
                    return Ok(());
                }
                Some(v) => v,
            };
            if node_type(&value) == NodeType::Constant && constant_value(&value) == 0 {
                self.output_line(&format!("{};", decl));
                return Ok(());
            }
            if value_is_bogus_class_const {
                self.output_line(&format!("{};", decl));
                return Ok(());
            }
            let has_dims = var.borrow().dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false);
            if !has_dims && node_type(&value) == NodeType::Constant {
                if let Some(lit) = self.string_literal_at_address(constant_value(&value)) {
                    self.pending_string_locals.borrow_mut().insert(vname.clone(), lit);
                    self.output_line(&format!("{};", decl));
                    return Ok(());
                }
                if let Some(arr) = self.global_array_name_at_address(constant_value(&value)) {
                    self.stored_string_locals.borrow_mut().insert(vname.clone(), arr);
                    self.output_line(&format!("{};", decl));
                    return Ok(());
                }
            }
            let expr = Self::strip_self_arg(&vname, self.build_expression(&value)?);
            let mut decl = decl;
            self.strip_empty_dim_for_ref(&mut decl, &value, &expr);
            let is_empty_braces = !expr.is_empty()
                && expr
                    .chars()
                    .all(|c| c == '{' || c == '}' || c.is_whitespace());
            if is_empty_braces {
                let fixed_decl = decl.replace("[][]", "[16][2]");
                self.output_line(&format!("{};", fixed_decl));
                return Ok(());
            }
            if expr_uses_identifier(&expr, &vname) {
                self.output_line(&format!("{};", decl));
                self.output_line(&format!("{} = {};", vname, expr));
            } else {
                let decl_rhs = Self::strip_self_arg(&vname, expr);
                self.output_line(&format!("{} = {};", decl, decl_rhs));
            }
            return Ok(());
        }
        let value = match value {
            None => {
                self.output_line(&format!("decl {};", decl));
                return Ok(());
            }
            Some(v) => v,
        };
        if node_type(&value) == NodeType::Constant && constant_value(&value) == 0 {
            self.output_line(&format!("new {};", decl));
            return Ok(());
        }
        let expr = self.build_expression(&value)?;
        self.output_line(&format!("new {} = {};", decl, expr));
        Ok(())
    }

    fn write_gen_array(&self, array: &NodeRef) -> Result<(), String> {
        let var = match genarray_var(array) {
            Some(v) => v,
            None => panic!("Cannot invoke \"lysis.lstructure.Variable.name()\" because the return value of \"lysis.nodes.types.DGenArray.var()\" is null"),
        };
        let n = node_num_operands(array);
        if true {
            let base_type = self.build_type_var_ref(&var);
            let mut dims = String::new();
            for _ in 0..n {
                dims.push_str("[]");
            }
            let mut alloc = format!("new {}", base_type);
            for i in (0..n).rev() {
                let op = node_get_operand(array, i).expect("null");
                alloc.push('[');
                alloc.push_str(&self.build_expression(&op)?);
                alloc.push(']');
            }
            self.output_line(&format!("{}{} {} = {};", base_type, dims, var.borrow().name, alloc));
            return Ok(());
        }
        let prefix = if genarray_autozero(array) { "new " } else { "decl " };
        let mut decl = format!("{}{}", prefix, var.borrow().name);
        for i in (0..n).rev() {
            let op = node_get_operand(array, i).expect("null");
            decl.push('[');
            decl.push_str(&self.build_expression(&op)?);
            decl.push(']');
        }
        self.output_line(&format!("{};", decl));
        Ok(())
    }

    fn write_static(&mut self, decl: &NodeRef) -> Result<(), String> {
        let var = declare_static_var(decl).expect("null");
        self.write_global(&var)
    }

    fn write_sysreq(&self, sysreq: &NodeRef) -> Result<(), String> {
        self.output_line(&format!("{};", self.build_sysreq(sysreq)?));
        Ok(())
    }
    fn write_call(&self, call: &NodeRef) -> Result<(), String> {
        self.output_line(&format!("{};", self.build_call(call)?));
        Ok(())
    }
    fn write_store(&self, store: &NodeRef) -> Result<(), String> {
        if true {
            if let (Some(op0), Some(op1)) = (node_get_operand(store, 0), node_get_operand(store, 1)) {
                if let Some(var) = self.node_base_var(&op0) {
                    let (is_scalar, name) = {
                        let vb = var.borrow();
                        (
                            !matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference)
                                && vb.dims.as_ref().map(|d| d.is_empty()).unwrap_or(true)
                                && !vb.is_string(),
                            vb.name.clone(),
                        )
                    };
                    if is_scalar && store_spop(store) == SPOpcode::nop && store_logic(store).is_none() {
                        if node_type(&op1) == NodeType::Constant {
                            if let Some(lit) = self.string_literal_at_address(constant_value(&op1)) {
                                self.stored_string_locals.borrow_mut().insert(name, lit);
                                return Ok(());
                            }
                            if let Some(arr) = self.global_array_name_at_address(constant_value(&op1)) {
                                self.stored_string_locals.borrow_mut().insert(name, arr);
                                return Ok(());
                            }
                        }
                        self.stored_string_locals.borrow_mut().remove(&name);
                    }
                }
            }
        }
        self.output_line(&format!("{};", self.build_store(store)?));
        Ok(())
    }

    fn write_return(&self, block: &ControlBlock) -> Result<(), String> {
        if true {
            if let Some(source) = block.source.as_ref() {
                let pc = source.borrow().lir.borrow().pc;
                if let Some(f) = self.file.borrow().lookup_function(pc) {
                    let is_void = if let Some(mut rt) = f.borrow().return_type() {
                        while rt.get_type_flag() == TypeFlag::FUNCTION {
                            match rt.get_inner_type() {
                                Some(inner) => rt = inner,
                                None => break,
                            }
                        }
                        rt.get_type_flag() == TypeFlag::VOID
                    } else {
                        f.borrow().return_tag().map(|t| t.name == "void").unwrap_or(false)
                    };
                    if is_void {
                        self.output_line("return;");
                        return Ok(());
                    }
                }
            }
        }
        let operand: String;
        if let ControlKind::Return { chain } = &block.kind {
            if let Some(ch) = chain {
                operand = self.build_logic_chain(ch)?;
            } else {
                let source = block.source.as_ref().expect("null");
                let ret = nb_last(source);
                let op0 = node_get_operand(&ret, 0).expect("null");
                operand = self.build_expression(&op0)?;
            }
        } else {
            panic!("not return block");
        }
        self.output_line(&format!("return {};", operand));
        Ok(())
    }

    fn write_inc_dec(&self, incdec: &NodeRef) -> Result<(), String> {
        let op0 = node_get_operand(incdec, 0).expect("null");
        let lhs = self.build_load_store_ref(Some(&op0))?;
        let rhs = if incdec_amount(incdec) == 1 { "++" } else { "--" };
        self.output_line(&format!("{}{};", lhs, rhs));
        Ok(())
    }

    fn write_temp_name(&self, name: &NodeRef) -> Result<(), String> {
        if true {
            let mut decl = self.build_modern_temp_declaration(name);
            let tname = temp_name(name);
            {
                let mut dn = self.declared_names.borrow_mut();
                if dn.is_empty() {
                    dn.push(HashSet::new());
                }
                dn.last_mut().expect("null").insert(tname.clone());
            }
            if let Some(op0) = node_get_operand(name, 0) {
                let expr = self.build_expression(&op0)?;
                self.strip_empty_dim_for_ref(&mut decl, &op0, &expr);
                self.output_line(&format!("{} = {};", decl, expr));
            } else {
                *self.spare_temp.borrow_mut() = Some(tname.clone());
                self.output_line(&format!("{};", decl));
            }
            return Ok(());
        }
        let n = temp_name(name);
        if let Some(op0) = node_get_operand(name, 0) {
            self.output_line(&format!("new {} = {};", n, self.build_expression(&op0)?));
        } else {
            self.output_line(&format!("new {};", n));
        }
        Ok(())
    }

    fn write_statement(&mut self, node: &NodeRef) -> Result<(), String> {
        match node_type(node) {
            NodeType::DeclareLocal => self.write_local(node),
            NodeType::DeclareStatic => self.write_static(node),
            NodeType::Jump | NodeType::JumpCondition | NodeType::Return | NodeType::Switch => Ok(()),
            NodeType::SysReq => self.write_sysreq(node),
            NodeType::Call => self.write_call(node),
            NodeType::Store => self.write_store(node),
            NodeType::BoundsCheck => Ok(()),
            NodeType::TempName => self.write_temp_name(node),
            NodeType::IncDec => self.write_inc_dec(node),
            NodeType::GenArray => self.write_gen_array(node),
            NodeType::Label => {
                self.write_label(node);
                Ok(())
            }
            other => Err(format!("unknown op ({:?})", other)),
        }
    }

    fn lgop(lop: LogicOperator) -> &'static str {
        if lop == LogicOperator::And {
            "&&"
        } else {
            "||"
        }
    }

    fn scalarize_expr(&self, node: &NodeRef, text: String) -> String {
        if text.is_empty() {
            return text;
        }
        if !matches!(
            node_type(node),
            NodeType::ArrayRef
                | NodeType::LocalRef
                | NodeType::Load
                | NodeType::DeclareLocal
                | NodeType::GenArray
        ) {
            return text;
        }
        let var = match self.node_base_var(node) {
            Some(v) => v,
            None => return text,
        };
        if let Some(def) = self.var_enumstruct_def(&var) {
            if let Some(fname) = text.rsplit('.').next() {
                if let Some(field) = def.fields.iter().find(|f| f.name == fname) {
                    let is_arr = field
                        .rtti_type
                        .as_ref()
                        .map(|rt| rt.is_array_type())
                        .unwrap_or(false);
                    if is_arr && !text.ends_with(']') {
                        return format!("{}[0]", text);
                    }
                }
            }
            return text;
        }
        let dims = Self::var_dims_len(&var);
        if dims > 0 {
            let depth = text.matches('[').count();
            if depth < dims
                && text.chars().all(|c| {
                    c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '[' || c == ']'
                })
            {
                return format!("{}{}", text, "[0]".repeat(dims - depth));
            }
        }
        text
    }

    fn build_logic_expr(&self, node: &LogicNode) -> Result<String, String> {
        match node {
            LogicNode::SubChain(sub) => {
                let text = self.build_logic_chain(sub)?;
                if sub.borrow().nodes.len() == 1 {
                    return Ok(text);
                }
                Ok(format!("({})", text))
            }
            LogicNode::Expr(expr) => {
                let text = self.build_expression(expr)?;
                Ok(self.scalarize_expr(expr, text))
            }
        }
    }

    fn build_logic_chain(&self, chain: &LogicChainRef) -> Result<String, String> {
        let (op, nodes) = {
            let c = chain.borrow();
            (c.op, c.nodes.len())
        };
        let first = {
            let c = chain.borrow();
            let n0 = unsafe { &*(c.nodes.get(0).expect("empty chain") as *const LogicNode) };
            self.build_logic_expr(n0)?
        };
        let mut text = first;
        for i in 1..nodes {
            let node_ref = {
                let c = chain.borrow();
                let n = &c.nodes[i] as *const LogicNode;
                unsafe { &*n }
            };
            let sub = self.build_logic_expr(node_ref)?;
            text.push(' ');
            text.push_str(Self::lgop(op));
            text.push(' ');
            text.push_str(&sub);
        }
        Ok(text)
    }

    fn write_statements(&mut self, block: &NodeBlockRef) -> Result<(), String> {
        let sentinel = block.borrow().sentinel.clone();
        let mut cur = nb_first(block);
        while !Rc::ptr_eq(&cur, &sentinel) {
            let node = cur.clone();
            let next = node_next(&node).unwrap_or_else(|| sentinel.clone());
            self.write_statement(&node)?;
            cur = next;
        }
        Ok(())
    }

    fn write_if(&mut self, block: &ControlBlock) -> Result<(), String> {
        let source = block.source.as_ref().expect("null").clone();
        self.write_statements(&source)?;
        let (logic, invert, true_arm, false_arm, join) = match &block.kind {
            ControlKind::If { logic, invert, true_arm, false_arm, join } => {
                (logic.clone(), *invert, true_arm, false_arm, join)
            }
            _ => panic!("not if"),
        };
        let cond: String;
        if let Some(lg) = logic {
            let text = self.build_logic_chain(&lg)?;
            if invert {
                cond = format!("!({})", text);
            } else {
                cond = text;
            }
        } else {
            let jcc = nb_last(&source);
            let op0 = node_get_operand(&jcc, 0).expect("null");
            if invert {
                if node_type(&op0) == NodeType::Unary && unary_spop(&op0) == SPOpcode::not {
                    let inner = node_get_operand(&op0, 0).expect("null");
                    let text = self.build_expression(&inner)?;
                    cond = self.scalarize_expr(&inner, text);
                } else if node_type(&op0) == NodeType::Load {
                    let text = self.build_expression(&op0)?;
                    cond = format!("!{}", self.scalarize_expr(&op0, text));
                } else {
                    let text = self.build_expression(&op0)?;
                    cond = format!("!({})", self.scalarize_expr(&op0, text));
                }
            } else {
                let text = self.build_expression(&op0)?;
                cond = self.scalarize_expr(&op0, text);
            }
        }
        self.output_line(&format!("if ({})", cond));
        self.output_line("{");
        self.push_scope();
        if let Some(arm) = true_arm {
            self.increase_indent();
            let r = self.write_block(arm);
            if let Err(e) = r {
                self.pop_scope();
                return Err(e);
            }
            self.decrease_indent();
        }
        if let Some(arm) = false_arm {
            let arm_source = arm.source.as_ref().expect("null");
            if ba::get_empty_target(arm_source).is_none() {
                self.pop_scope();
                self.output_line("}");
                self.output_line("else");
                self.output_line("{");
                self.push_scope();
                self.increase_indent();
                let r = self.write_block(arm);
                if let Err(e) = r {
                    self.pop_scope();
                    return Err(e);
                }
                self.decrease_indent();
            }
        }
        self.pop_scope();
        self.output_line("}");
        if let Some(jn) = join {
            self.write_block(jn)?;
        }
        Ok(())
    }

    fn write_while_loop(&mut self, block: &ControlBlock) -> Result<(), String> {
        let (logic, body, join, source) = match &block.kind {
            ControlKind::WhileLoop { logic, body, join, .. } => {
                (logic.clone(), body, join, block.source.clone())
            }
            _ => panic!("not while"),
        };
        let cond: String;
        if let Some(lg) = logic {
            cond = self.build_logic_chain(&lg)?;
        } else {
            let src = source.as_ref().expect("null");
            self.write_statements(src)?;
            let jcc = nb_last(src);
            if node_type(&jcc) == NodeType::JumpCondition {
                let op0 = node_get_operand(&jcc, 0).expect("null");
                let text = self.build_expression(&op0)?;
                cond = self.scalarize_expr(&op0, text);
            } else {
                cond = "true".to_string();
            }
        }
        self.output_line(&format!("while ({})", cond));
        self.output_line("{");
        self.push_scope();
        self.increase_indent();
        if let Some(b) = body {
            if let Err(e) = self.write_block(b) {
                self.pop_scope();
                return Err(e);
            }
        }
        self.decrease_indent();
        self.pop_scope();
        self.output_line("}");
        if let Some(jn) = join {
            self.write_block(jn)?;
        }
        Ok(())
    }

    fn write_do_while_loop(&mut self, block: &ControlBlock) -> Result<(), String> {
        let (logic, body, join, source) = match &block.kind {
            ControlKind::WhileLoop { logic, body, join, .. } => {
                (logic.clone(), body, join, block.source.clone())
            }
            _ => panic!("not do-while"),
        };
        self.output_line("do {");
        self.push_scope();
        self.increase_indent();
        if let Some(b) = body {
            if let Err(e) = self.write_block(b) {
                self.pop_scope();
                return Err(e);
            }
        }
        self.pop_scope();
        let cond: String;
        if let Some(lg) = logic {
            self.decrease_indent();
            cond = self.build_logic_chain(&lg)?;
        } else {
            let src = source.as_ref().expect("null");
            self.write_statements(src)?;
            self.decrease_indent();
            let last = nb_last(src);
            if node_type(&last) == NodeType::JumpCondition {
                let op0 = node_get_operand(&last, 0).expect("null");
                let text = self.build_expression(&op0)?;
                cond = self.scalarize_expr(&op0, text);
            } else {
                if node_type(&last) == NodeType::Jump {
                    let target = jump_target(&last).expect("null");
                    self.write_statements(&target)?;
                }
                cond = "true".to_string();
            }
        }
        self.output_line(&format!("}} while ({});", cond));
        if let Some(jn) = join {
            self.write_block(jn)?;
        }
        Ok(())
    }

    fn write_switch(&mut self, block: &ControlBlock) -> Result<(), String> {
        let source = block.source.as_ref().expect("null").clone();
        self.write_statements(&source)?;
        let (default_case, cases, join) = match &block.kind {
            ControlKind::Switch { default_case, cases, join } => (default_case, cases, join),
            _ => panic!("not switch"),
        };
        let last = nb_last(&source);
        let op0 = node_get_operand(&last, 0).expect("null");
        let text = self.build_expression(&op0)?;
        let cond = self.scalarize_expr(&op0, text);
        self.output_line(&format!("switch ({})", cond));
        self.output_line("{");
        self.increase_indent();
        for cas in cases {
            let mut values = String::new();
            for (j, v) in cas.values.iter().enumerate() {
                if j > 0 {
                    values.push_str(", ");
                }
                values.push_str(&v.to_string());
            }
            self.output_line(&format!("case {}:", values));
            self.output_line("{");
            self.push_scope();
            self.increase_indent();
            if let Some(t) = &cas.target {
                if let Err(e) = self.write_block(t) {
                    self.pop_scope();
                    return Err(e);
                }
            }
            self.decrease_indent();
            self.pop_scope();
            self.output_line("}");
        }
        self.output_line("default:");
        self.output_line("{");
        self.push_scope();
        self.increase_indent();
        if let Some(dc) = default_case {
            if let Err(e) = self.write_block(dc) {
                self.pop_scope();
                return Err(e);
            }
        }
        self.decrease_indent();
        self.pop_scope();
        self.output_line("}");
        self.decrease_indent();
        self.output_line("}");
        if let Some(jn) = join {
            self.write_block(jn)?;
        }
        Ok(())
    }

    fn write_label(&self, label: &NodeRef) {
        self.output_line(&format!("{}:", label_label(label)));
    }

    fn write_goto(&mut self, block: &ControlBlock) -> Result<(), String> {
        let source = block.source.as_ref().expect("null").clone();
        self.write_statements(&source)?;
        let target = match &block.kind {
            ControlKind::Goto { target } => target.clone().expect("null"),
            _ => panic!("not goto"),
        };
        let label = nb_first(&target);
        self.output_line(&format!("goto {};", label_label(&label)));
        Ok(())
    }

    fn write_statement_block(&mut self, block: &ControlBlock) -> Result<(), String> {
        let source = block.source.as_ref().expect("null").clone();
        self.write_statements(&source)?;
        if let ControlKind::Statement { next } = &block.kind {
            if let Some(n) = next {
                self.write_block(n)?;
            }
        }
        Ok(())
    }

    fn push_scope(&mut self) {
        self.declared_names.borrow_mut().push(HashSet::new());
    }
    fn pop_scope(&mut self) {
        self.declared_names.borrow_mut().pop();
    }
    fn write_block(&mut self, block: &ControlBlock) -> Result<(), String> {
        let res = match block.ctype() {
            ControlType::If => self.write_if(block),
            ControlType::WhileLoop => self.write_while_loop(block),
            ControlType::DoWhileLoop => self.write_do_while_loop(block),
            ControlType::Statement => self.write_statement_block(block),
            ControlType::Return => {
                let source = block.source.as_ref().expect("null").clone();
                self.write_statements(&source)?;
                self.write_return(block)
            }
            ControlType::Switch => self.write_switch(block),
            ControlType::Goto => self.write_goto(block),
        };
        res
    }

    fn is_array_valid(&self, address: i64, dims: &[i32], level: usize) -> bool {
        if level == dims.len() - 1 {
            return self.file.borrow().is_valid_data_address(address);
        }
        for i in 0..dims[level] {
            let abase = address + (i as i64) * 4;
            let inner = self.file.borrow().int32_from_data(abase) as i64;
            let final_x = self.array_pointer_address(abase, inner);
            if !self.is_array_valid(final_x, dims, level + 1) {
                return false;
            }
        }
        true
    }

    fn is_array_empty_bytes(&self, address: i64, bytes: i64) -> bool {
        let f = self.file.borrow();
        let dat = f.dat();
        let mut i = address;
        while i < address + bytes {
            if dat.len() as i64 > i && dat[i as usize] != 0 {
                return false;
            }
            i += 1;
        }
        true
    }

    fn is_array_empty_dims(&self, address: i64, dims: &[i32], level: usize) -> bool {
        if level == dims.len() - 1 {
            return self.is_array_empty_bytes(address, (dims[level] as i64) * 4);
        }
        for i in 0..dims[level] {
            let abase = address + (i as i64) * 4;
            let inner = self.file.borrow().int32_from_data(abase) as i64;
            if inner == 0 {
                return true;
            }
            let final_x = self.array_pointer_address(abase, inner);
            if !self.is_array_empty_dims(final_x, dims, level + 1) {
                return false;
            }
        }
        true
    }

    fn sourcepawn_version(&self) -> (u32, u32) {
        let f = self.file.borrow();
        let dat = f.dat();
        let end = dat.iter().position(|&b| b == 0).unwrap_or(0);
        if end == 0 {
            return (0, 0);
        }
        let text = match std::str::from_utf8(&dat[..end]) {
            Ok(s) => s,
            Err(_) => return (0, 0),
        };
        let mut parts = text.split('.');
        let major = parts.next().and_then(|x| x.parse::<u32>().ok()).unwrap_or(0);
        let minor = parts.next().and_then(|x| x.parse::<u32>().ok()).unwrap_or(0);
        (major, minor)
    }

    fn rtti_dims_reversed(&self) -> bool {
        let (major, minor) = self.sourcepawn_version();
        major > 1 || (major == 1 && minor >= 11)
    }

    fn uses_absolute_array_pointers(&self) -> bool {
        true && self.rtti_dims_reversed()
    }

    fn array_pointer_address(&self, abase: i64, inner: i64) -> i64 {
        if self.uses_absolute_array_pointers() {
            inner
        } else {
            abase + inner
        }
    }

    fn ordered_dims_from_rtti(&self, dims: Option<&[Dimension]>, from_rtti: bool) -> Vec<Dimension> {
        let mut result = dims.map(|d| d.to_vec()).unwrap_or_default();
        if true && from_rtti && self.rtti_dims_reversed() {
            result.reverse();
        }
        result
    }

    fn ordered_var_dims(&self, var: &VarRef) -> Vec<Dimension> {
        let vb = var.borrow();
        self.ordered_dims_from_rtti(vb.dims.as_deref(), vb.rtti_type.is_some())
    }

    fn ordered_arg_dims(&self, arg: &Argument) -> Vec<Dimension> {
        self.ordered_dims_from_rtti(arg.dims.as_deref(), arg.rtti_type.is_some())
    }

    fn is_array_empty_var(&self, var: &VarRef) -> bool {
        let (addr, dims, is_string) = {
            let vb = var.borrow();
            let dims: Vec<i32> = self.ordered_var_dims(var).iter().map(|x| x.size).collect();
            (vb.addr, dims, vb.is_string())
        };
        let dims_opt = Some(dims);
        let mut dims = dims_opt.unwrap();
        let last_dim_is_zero = !dims.is_empty() && *dims.last().unwrap() == 0;
        if is_string && !dims.is_empty() {
            let last = dims.len() - 1;
            dims[last] /= 4;
        }
        if !self.is_array_valid(addr, &dims, 0) {
            return true;
        }
        if last_dim_is_zero {
            return false;
        }
        self.is_array_empty_dims(addr, &dims, 0)
    }

    fn dump_string_array_plain(&self, address: i64, size: i32) -> Result<String, String> {
        let mut text = String::new();
        for i in 0..size {
            let abase = address + (i as i64) * 4;
            let inner = self.file.borrow().int32_from_data(abase) as i64;
            let final_x = self.array_pointer_address(abase, inner);
            let s = self.file.borrow().string_from_data(final_x);
            let mut print_str = self.build_string(&s);
            if i != size - 1 {
                print_str.push(',');
            }
            text.push_str(&self.prepare_output_line(&print_str));
        }
        Ok(text)
    }

    fn dump_string_array_var(&mut self, var: &VarRef, address: i64, level: usize) -> Result<String, String> {
        let dims = self.ordered_var_dims(var);
        self.dump_string_array_dims(&dims, address, level)
    }

    fn dump_string_array_dims(&mut self, dims: &[Dimension], address: i64, level: usize) -> Result<String, String> {
        let dims_len = dims.len();
        let dim_size = dims[level].size;
        if level == dims_len - 2 {
            return self.dump_string_array_plain(address, dim_size);
        }
        let mut text = String::new();
        for i in 0..dim_size {
            let abase = address + (i as i64) * 4;
            let inner = self.file.borrow().int32_from_data(abase) as i64;
            let final_x = self.array_pointer_address(abase, inner);
            text.push_str(&self.prepare_output_line("{"));
            self.increase_indent();
            text.push_str(&self.dump_string_array_dims(dims, final_x, level + 1)?);
            self.decrease_indent();
            if i == dim_size - 1 {
                text.push_str(&self.prepare_output_line("}"));
            } else {
                text.push_str(&self.prepare_output_line("},"));
            }
        }
        Ok(text)
    }

    fn dump_entire_array(&self, address: i64, size: i32) -> String {
        let mut text = String::new();
        for i in 0..size {
            let cell = self.file.borrow().int32_from_data(address + (i as i64) * 4) as i64;
            text.push_str(&cell.to_string());
            if i != size - 1 {
                text.push_str(", ");
            }
        }
        self.prepare_output_line(&text)
    }

    fn dump_array_plain(&self, address: i64, size: i32) -> String {
        let first = self.file.borrow().int32_from_data(address) as i64;
        for i in 1..size {
            let cell = self.file.borrow().int32_from_data(address + (i as i64) * 4) as i64;
            if first != cell {
                return self.dump_entire_array(address, size);
            }
        }
        self.prepare_output_line(&format!("{}, ...", first))
    }

    fn dump_array_var(&mut self, var: &VarRef, address: i64, level: usize) -> Result<String, String> {
        let dims = self.ordered_var_dims(var);
        self.dump_array_dims(&dims, address, level)
    }

    fn dump_array_dims(&mut self, dims: &[Dimension], address: i64, level: usize) -> Result<String, String> {
        let dims_len = dims.len();
        let dim_size = dims[level].size;
        if level == dims_len - 1 {
            return Ok(self.dump_array_plain(address, dim_size));
        }
        let mut text = String::new();
        for i in 0..dim_size {
            let abase = address + (i as i64) * 4;
            let inner = self.file.borrow().int32_from_data(abase) as i64;
            let final_x = self.array_pointer_address(abase, inner);
            text.push_str(&self.prepare_output_line("{"));
            self.increase_indent();
            text.push_str(&self.dump_array_dims(dims, final_x, level + 1)?);
            self.decrease_indent();
            if i == dim_size - 1 {
                text.push_str(&self.prepare_output_line("}"));
            } else {
                text.push_str(&self.prepare_output_line("},"));
            }
        }
        Ok(text)
    }

    fn write_global(&mut self, var: &VarRef) -> Result<(), String> {
        let (scope, name, addr) = {
            let vb = var.borrow();
            (vb.scope, vb.name.clone(), vb.addr)
        };
        let decl = if scope == Scope::Global { "new" } else { "static" };
        if name == "myinfo" {
            let name_off = self.file.borrow().int32_from_data(addr + 0);
            let desc_off = self.file.borrow().int32_from_data(addr + 4);
            let author_off = self.file.borrow().int32_from_data(addr + 8);
            let version_off = self.file.borrow().int32_from_data(addr + 12);
            let url_off = self.file.borrow().int32_from_data(addr + 16);
            let get_str = |off: i64| -> String {
                let f = self.file.borrow();
                if f.is_valid_data_address(off) {
                    f.string_from_data(off)
                } else {
                    "[INVALID_STRING]".to_string()
                }
            };
            let name_s = get_str(name_off as i64);
            let desc = get_str(desc_off as i64);
            let author = get_str(author_off as i64);
            let version = get_str(version_off as i64);
            let url = get_str(url_off as i64);
            if true {
                self.output_line("public Plugin myinfo =");
            } else {
                self.output_line("public Plugin:myinfo =");
            }
            self.output_line("{");
            self.increase_indent();
            self.output_line(&format!("name = {},", self.build_string(&name_s)));
            self.output_line(&format!("description = {},", self.build_string(&desc)));
            self.output_line(&format!("author = {},", self.build_string(&author)));
            self.output_line(&format!("version = {},", self.build_string(&version)));
            self.output_line(&format!("url = {}", self.build_string(&url)));
            self.decrease_indent();
            self.output_line("};");
        } else if name.starts_with("__ext_") {
            let name_off = self.file.borrow().int32_from_data(addr + 0);
            let file_off = self.file.borrow().int32_from_data(addr + 4);
            let autoload = self.file.borrow().int32_from_data(addr + 8);
            let required = self.file.borrow().int32_from_data(addr + 12);
            let get_str = |off: i64| -> String {
                let f = self.file.borrow();
                if f.is_valid_data_address(off) {
                    f.string_from_data(off)
                } else {
                    "[INVALID_STRING]".to_string()
                }
            };
            let name_s = get_str(name_off as i64);
            let file_s = get_str(file_off as i64);
            if true {
                self.output_line(&format!("public Extension {} =", name));
            } else {
                self.output_line(&format!("public Extension:{} =", name));
            }
            self.output_line("{");
            self.increase_indent();
            self.output_line(&format!("name = {},", self.build_string(&name_s)));
            self.output_line(&format!("file = {},", self.build_string(&file_s)));
            self.output_line(&format!("autoload = {},", autoload));
            self.output_line(&format!("required = {},", required));
            self.decrease_indent();
            self.output_line("};");
        } else if name.starts_with("__pl_") {
            let name_off = self.file.borrow().int32_from_data(addr + 0);
            let file_off = self.file.borrow().int32_from_data(addr + 4);
            let required = self.file.borrow().int32_from_data(addr + 8);
            let get_str = |off: i64| -> String {
                let f = self.file.borrow();
                if f.is_valid_data_address(off) {
                    f.string_from_data(off)
                } else {
                    "[INVALID_STRING]".to_string()
                }
            };
            let name_s = get_str(name_off as i64);
            let file_s = get_str(file_off as i64);
            if true {
                self.output_line(&format!("public SharedPlugin {} =", name));
            } else {
                self.output_line(&format!("public SharedPlugin:{} =", name));
            }
            self.output_line("{");
            self.increase_indent();
            self.output_line(&format!("name = {},", self.build_string(&name_s)));
            self.output_line(&format!("file = {},", self.build_string(&file_s)));
            self.output_line(&format!("required = {},", required));
            self.decrease_indent();
            self.output_line("};");
        } else if name == "__version" {
            let version = self.file.borrow().int32_from_data(addr + 0);
            let fv_off = self.file.borrow().int32_from_data(addr + 4);
            let date_off = self.file.borrow().int32_from_data(addr + 8);
            let time_off = self.file.borrow().int32_from_data(addr + 12);
            let get_str = |off: i64| -> String {
                let f = self.file.borrow();
                if f.is_valid_data_address(off) {
                    f.string_from_data(off)
                } else {
                    "[INVALID_STRING]".to_string()
                }
            };
            let fv = get_str(fv_off as i64);
            let date = get_str(date_off as i64);
            let time = get_str(time_off as i64);
            if true {
                self.output_line("public PlVers __version =");
            } else {
                self.output_line("public PlVers:__version =");
            }
            self.output_line("{");
            self.increase_indent();
            self.output_line(&format!("version = {},", version));
            self.output_line(&format!("filevers = {},", self.build_string(&fv)));
            self.output_line(&format!("date = {},", self.build_string(&date)));
            self.output_line(&format!("time = {}", self.build_string(&time)));
            self.decrease_indent();
            self.output_line("};");
        } else {
            if true {
                return self.write_modern_global(var);
            }
            let (is_string, dims_opt) = {
                let vb = var.borrow();
                (vb.is_string(), vb.dims.clone())
            };
            if is_string {
                let dims = dims_opt.expect("null");
                if dims.len() == 1 {
                    let text = format!("{} String:{}[{}]", decl, name, dims[0].size * 4);
                    let primer = self.file.borrow().string_from_data(addr);
                    if !primer.is_empty() {
                        let line = format!("{} = {}", text, self.build_string(&primer));
                        self.output_line(&format!("{};", line));
                    } else {
                        self.output_line(&format!("{};", text));
                    }
                } else {
                    let mut text = format!("{} {}", decl, self.join_type_and_name(&self.build_type_var_ref(var), &name));
                    for (i, dim) in dims.iter().enumerate() {
                        let mut size = dim.size;
                        if i == dims.len() - 1 {
                            size *= 4;
                        }
                        if size == 0 {
                            text.push_str("[]");
                        } else {
                            text.push_str(&format!("[{}]", size));
                        }
                    }
                    if self.is_array_empty_var(var) {
                        self.output_line(&format!("{};", text));
                        return Ok(());
                    }
                    self.output_line(&format!("{} =", text));
                    self.output_line("{");
                    self.increase_indent();
                    let dumped = self.dump_string_array_var(var, addr, 0)?;
                    self.out_print(&dumped);
                    self.decrease_indent();
                    self.output_line("};");
                }
            } else if dims_opt.is_none() || dims_opt.as_ref().unwrap().is_empty() {
                let mut text = format!("{} {}", decl, self.join_type_and_name(&self.build_type_var_ref(var), &name));
                let value = self.file.borrow().int32_from_data(addr) as i64;
                if value != 0 {
                    text.push_str(&format!(" = {}", value));
                }
                text.push(';');
                let is_state = var.borrow().statevar;
                if is_state {
                    text.push_str(&self.build_state_var_comment(var));
                }
                self.output_line(&text);
            } else {
                let dims = dims_opt.unwrap();
                if self.is_array_empty_var(var) {
                    let mut text = format!("{} {}", decl, self.join_type_and_name(&self.build_type_var_ref(var), &name));
                    for dim in &dims {
                        text.push_str(&format!("[{}]", dim.size));
                    }
                    self.output_line(&format!("{};", text));
                } else {
                    let mut text = format!("{} {}", decl, self.join_type_and_name(&self.build_type_var_ref(var), &name));
                    for dim in &dims {
                        text.push_str(&format!("[{}]", dim.size));
                    }
                    self.output_line(&format!("{} =", text));
                    self.output_line("{");
                    self.increase_indent();
                    let dumped = self.dump_array_var(var, addr, 0)?;
                    self.out_print(&dumped);
                    self.decrease_indent();
                    self.output_line("};");
                }
            }
        }
        Ok(())
    }

    fn write_modern_global(&mut self, var: &VarRef) -> Result<(), String> {
        let (scope, name, addr, is_string, dims, statevar) = {
            let vb = var.borrow();
            (
                vb.scope,
                vb.name.clone(),
                vb.addr,
                vb.is_string(),
                self.ordered_var_dims(var),
                vb.statevar,
            )
        };
        let dims_opt = if dims.is_empty() { None } else { Some(dims) };
        let prefix = if scope == Scope::Global { "" } else { "static " };
        let type_name = self.build_type_var_ref(var);
        let type_name = if let Some(rest) = type_name.strip_prefix("const ") {
            rest.to_string()
        } else {
            type_name
        };
        let decl = self.build_modern_declaration(&type_name, &name, dims_opt.as_deref());
        let text = format!("{}{}", prefix, decl);
        let is_enumstruct_base = var
            .borrow()
            .rtti_type
            .as_ref()
            .and_then(|rt| Self::rtti_enumstruct_index(rt))
            .is_some();
        if is_enumstruct_base && dims_opt.is_some() {
            self.output_line(&format!("{};", text));
            return Ok(());
        }
        if is_string {
            let dims = dims_opt.as_ref().expect("null");
            if dims.len() == 1 {
                let primer = self.file.borrow().string_from_data(addr);
                if !primer.is_empty() {
                    self.output_line(&format!("{} = {};", text, self.build_string(&primer)));
                } else {
                    self.output_line(&format!("{};", text));
                }
            } else {
                if self.is_array_empty_var(var) {
                    self.output_line(&format!("{};", text));
                    return Ok(());
                }
                self.output_line(&format!("{} =", text));
                self.output_line("{");
                self.increase_indent();
                let dumped = self.dump_string_array_var(var, addr, 0)?;
                self.out_print(&dumped);
                self.decrease_indent();
                self.output_line("};");
            }
        } else if dims_opt.is_none() || dims_opt.as_ref().unwrap().is_empty() {
            let mut text = text;
            let value = self.file.borrow().int32_from_data(addr) as i64;
            if value != 0 {
                if type_name == "float" {
                    let f = f32::from_bits(value as u32);
                    let lit = if f != 0.0 && f.abs() < 1e-30 {
                        format!("view_as<float>({})", value as i32)
                    } else {
                        java_float_to_string(f)
                    };
                    text.push_str(&format!(" = {}", lit));
                } else {
                    text.push_str(&format!(" = {}", value));
                }
            }
            text.push(';');
            if statevar {
                text.push_str(&self.build_state_var_comment(var));
            }
            self.output_line(&text);
        } else {
            let text = text;
            if self.is_array_empty_var(var) {
                self.output_line(&format!("{};", text));
            } else {
                self.output_line(&format!("{} =", text));
                self.output_line("{");
                self.increase_indent();
                let dumped = self.dump_array_var(var, addr, 0)?;
                self.out_print(&dumped);
                self.decrease_indent();
                self.output_line("};");
            }
        }
        Ok(())
    }

    fn build_state_var_comment(&self, var: &VarRef) -> String {
        let addr = var.borrow().addr;
        let automation = self.file.borrow().lookup_automation(addr).cloned();
        match automation {
            None => " // Internal state variable".to_string(),
            Some(auto) => {
                let mut comment = " // Internal state variable for ".to_string();
                if auto.automation_id > 0 {
                    comment.push_str(&format!("automation {}", auto.name));
                } else {
                    comment.push_str("default automation");
                }
                comment
            }
        }
    }

    fn ref_arg_type_name(&self, arg: &Argument) -> String {
        let mut ty = self.build_type_arg(arg);
        if let Some(rest) = ty.strip_suffix('&') {
            ty = rest.trim().to_string();
        }
        ty
    }

    fn setup_ref_dummies(&mut self) -> Vec<String> {
        let mut dummies: HashMap<String, String> = HashMap::new();
        let mut lines: Vec<String> = Vec::new();
        let natives = self.file.borrow().natives.clone().unwrap_or_default();
        let funcs = self.file.borrow().functions.clone().unwrap_or_default();
        let mut all_args: Vec<Argument> = Vec::new();
        for n in natives.iter() {
            if let Some(args) = n.borrow().args() {
                all_args.extend(args.iter().cloned());
            }
        }
        for f in funcs.iter() {
            if let Some(args) = f.borrow().args() {
                all_args.extend(args.iter().cloned());
            }
        }
        for arg in all_args.iter() {
            if arg.vtype != VariableType::Reference {
                continue;
            }
            let ty = self.ref_arg_type_name(arg);
            if ty.is_empty() || dummies.contains_key(&ty) {
                continue;
            }
            let name = format!("__lysis_ref_{}", dummies.len());
            lines.push(format!("{};", self.build_modern_declaration(&ty, &name, None)));
            dummies.insert(ty, name);
        }
        self.ref_dummies = dummies;
        lines
    }

    fn arg_is_string_array(arg: &Argument) -> bool {
        let has_dims = arg
            .dims
            .as_ref()
            .map(|d| !d.is_empty())
            .unwrap_or(false);
        if !has_dims && !matches!(arg.vtype, VariableType::Array | VariableType::ArrayReference) {
            return false;
        }
        if let Some(rt) = &arg.rtti_type {
            return rt.is_string();
        }
        if let Some(t) = &arg.tag {
            return t.is_string();
        }
        false
    }

    fn is_function_like_arg(arg: &Argument) -> bool {
        if let Some(rt) = &arg.rtti_type {
            if matches!(
                rt.get_type_flag(),
                TypeFlag::FUNCTION | TypeFlag::TYPEDEF | TypeFlag::TYPESET | TypeFlag::TOP_FUNCTION
            ) {
                return true;
            }
        }
        if let Some(t) = &arg.tag {
            if t.is_function() {
                return true;
            }
        }
        false
    }

    fn callback_function_name(&self, value: i64) -> Option<String> {
        if value < 0 {
            return None;
        }
        let publics = self.file.borrow().publics.clone()?;
        let idx = (value >> 1) as usize;
        if idx >= publics.len() {
            return None;
        }
        let p = publics[idx].clone();
        let function = self.file.borrow().lookup_function(p.address);
        match function {
            Some(f) => Some(self.function_display_name(&f.borrow().name())),
            None => None,
        }
    }

    fn sanitize_callback_arg(&self, expr: String, node: &NodeRef, arg: &Argument) -> String {
        if !Self::is_function_like_arg(arg) {
            return expr;
        }
        let val = match node_type(node) {
            NodeType::Constant => Some(constant_value(node)),
            NodeType::DeclareLocal => local_value(node).and_then(|lv| {
                if node_type(&lv) == NodeType::Constant {
                    Some(constant_value(&lv))
                } else {
                    None
                }
            }),
            _ => None,
        };
        if let Some(v) = val {
            if let Some(name) = self.callback_function_name(v) {
                return name;
            }
        }
        if let Some(rt) = &arg.rtti_type {
            let ty = self.build_type_rtti(rt);
            if !ty.is_empty() && !ty.starts_with('<') {
                return format!("view_as<{}>({})", ty, expr);
            }
        }
        expr
    }

    fn sanitize_enumstruct_array_arg(&self, expr: String, node: &NodeRef, arg: &Argument, callee: &str) -> String {
        if !callee.ends_with("GetArray") {
            return expr;
        }
        let is_array_arg = arg.dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false)
            || matches!(arg.vtype, VariableType::Array | VariableType::ArrayReference | VariableType::Reference)
            || arg.rtti_type.as_ref().map(|rt| rt.is_array_type()).unwrap_or(false);
        if !is_array_arg {
            return expr;
        }
        if let Some(var) = self.node_base_var(node) {
            if let Some(expected) = self.enumstruct_scalar_expr(&var) {
                if expr == expected {
                    return var.borrow().name.clone();
                }
            }
        }
        expr
    }

    fn strip_scalar_index_suffix(expr: String) -> String {
        if !expr
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '[' || c == ']')
        {
            return expr;
        }
        if let Some(base) = expr.strip_suffix("[0]") {
            return base.to_string();
        }
        expr
    }

    fn sanitize_multidim_arg(&self, expr: String, arg: &Argument) -> String {
        let dims = arg.dims.as_ref().map(|d| d.len()).unwrap_or(0);
        if dims < 2 {
            return expr;
        }
        Self::strip_scalar_index_suffix(expr)
    }

    fn sanitize_string_arg(&self, expr: String, arg: &Argument) -> String {
        let has_dims = arg.dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false);
        if !has_dims && !matches!(arg.vtype, VariableType::Array | VariableType::ArrayReference) {
            return expr;
        }
        Self::strip_scalar_index_suffix(expr)
    }

    fn sanitize_scalar_array_arg(&self, expr: String, node: &NodeRef, arg: &Argument) -> String {
        let is_array_arg = arg.dims.as_ref().map(|d| !d.is_empty()).unwrap_or(false)
            || matches!(arg.vtype, VariableType::Array | VariableType::ArrayReference | VariableType::Reference);
        if is_array_arg || expr.is_empty() {
            return expr;
        }
        if expr.chars().next().map(|c| c.is_ascii_digit()).unwrap_or(false) {
            return expr;
        }
        if !expr.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return expr;
        }
        let var = match self.node_base_var(node) {
            Some(v) => v,
            None => return expr,
        };
        let vb = var.borrow();
        let dims = vb.dims.as_ref().map(|d| d.len()).unwrap_or(0);
        if dims > 0 {
            return format!("{}{}", expr, "[0]".repeat(dims));
        }
        if matches!(vb.vtype, VariableType::Array | VariableType::ArrayReference) {
            return format!("{}[0]", expr);
        }
        expr
    }

    fn sanitize_nested_array_arg(&self, expr: String, node: &NodeRef, arg: &Argument) -> String {
        let mut arg_dims = arg.dims.as_ref().map(|d| d.len()).unwrap_or(0);
        if arg_dims == 0 {
            if let Some(rt) = &arg.rtti_type {
                let mut cur = rt.clone();
                while cur.is_array_type() {
                    arg_dims += 1;
                    match cur.get_inner_type() {
                        Some(inner) => cur = inner,
                        None => break,
                    }
                }
            }
        }
        if arg_dims == 0 || expr.contains('[') {
            return expr;
        }
        if !expr.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return expr;
        }
        let var = match self.node_base_var(node) {
            Some(v) => v,
            None => return expr,
        };
        let vb = var.borrow();
        let var_dims = vb.dims.as_ref().map(|d| d.len()).unwrap_or(0);
        if var_dims > arg_dims {
            return format!("{}{}", expr, "[0]".repeat(var_dims - arg_dims));
        }
        expr
    }

    fn sanitize_ref_arg(&self, expr: String, node: &NodeRef, arg: &Argument) -> String {
        if arg.vtype != VariableType::Reference {
            return expr;
        }
        let is_lvalue = matches!(
            node_type(node),
            NodeType::DeclareLocal
                | NodeType::LocalRef
                | NodeType::Global
                | NodeType::ArrayRef
                | NodeType::Load
                | NodeType::GenArray
        );
        if is_lvalue {
            return expr;
        }
        let ty = self.ref_arg_type_name(arg);
        match self.ref_dummies.get(&ty) {
            Some(name) => name.clone(),
            None => expr,
        }
    }

    fn modern_symbol_sets(&self) -> (Vec<&'static str>, HashSet<&'static str>, HashSet<&'static str>) {
        let file = self.file.borrow();
        let mut used_types: HashSet<String> = HashSet::new();
        for n in file.rtti_enum_names() {
            used_types.insert(n);
        }
        for n in file.rtti_typedef_names() {
            used_types.insert(n);
        }
        for n in file.rtti_typeset_names() {
            used_types.insert(n);
        }
        for n in file.rtti_classdef_names() {
            used_types.insert(n);
        }
        for n in file.rtti_enumstruct_names() {
            used_types.insert(n);
        }
        let native_names: Vec<String> = file
            .natives
            .as_ref()
            .map(|ns| ns.iter().map(|n| n.borrow().name().to_string()).collect())
            .unwrap_or_default();
        let mut includes: Vec<&'static str> = Vec::new();
        let mut inc_types: HashSet<&'static str> = HashSet::new();
        let mut inc_natives: HashSet<&'static str> = HashSet::new();
        for (stem, types, natives) in OPTIONAL_INCLUDES {
            let type_match = types
                .iter()
                .any(|t| used_types.contains(*t) && !STANDARD_TYPES.contains(t));
            let native_match = natives.iter().any(|n| {
                native_names.iter().any(|x| x == n) && !STANDARD_NATIVES.contains(n)
            });
            if type_match || native_match {
                includes.push(stem);
                for t in types.iter() {
                    inc_types.insert(t);
                }
                for n in natives.iter() {
                    inc_natives.insert(n);
                }
            }
        }
        let funcs = file.functions.clone().unwrap_or_default();
        for f in funcs.iter() {
            let pc = f.borrow().code_start();
            if let Some(path) = file.lookup_file(pc) {
                let stem = Self::include_stem(path);
                if ALL_INCLUDE_NAMES.contains(&stem.as_str())
                    && !STANDARD_INCLUDE_NAMES.contains(&stem.as_str())
                    && !includes.contains(&stem.as_str())
                {
                    if let Some((_, types, natives)) =
                        OPTIONAL_INCLUDES.iter().find(|(s, _, _)| *s == stem.as_str())
                    {
                        for t in types.iter() {
                            inc_types.insert(t);
                        }
                        for n in natives.iter() {
                            inc_natives.insert(n);
                        }
                    }
                    if let Some(found) = ALL_INCLUDE_NAMES.iter().find(|s| **s == stem.as_str()) {
                        includes.push(found);
                    }
                }
            }
        }
        (includes, inc_types, inc_natives)
    }

    fn rtti_arg_decl(&self, arg: &RttiType, index: usize) -> String {
        let mut cur = arg.clone();
        let mut is_const = cur.is_const;
        let mut dims: Vec<String> = Vec::new();
        while cur.is_array_type() {
            if cur.is_const {
                is_const = true;
            }
            if cur.typeflag == TypeFlag::FIXED_ARRAY && cur.data > 0 {
                dims.push(format!("[{}]", cur.data));
            } else {
                dims.push("[]".to_string());
            }
            match cur.get_inner_type() {
                Some(inner) => cur = (*inner).clone(),
                None => break,
            }
        }
        if cur.is_const {
            is_const = true;
        }
        let mut ty = String::new();
        if is_const {
            ty.push_str("const ");
        }
        let base = self.build_type_rtti(&Rc::new(cur));
        if is_const && base.starts_with("const ") {
            ty.push_str(&base[6..]);
        } else {
            ty.push_str(&base);
        }
        if arg.is_by_ref {
            ty.push('&');
        }
        let mut dyn_prefix = String::new();
        let mut fixed_suffix = String::new();
        for d in dims.iter() {
            if d == "[]" {
                dyn_prefix.push_str(d);
            } else {
                fixed_suffix.push_str(d);
            }
        }
        format!("{}{} _arg{}{}", ty, dyn_prefix, index, fixed_suffix)
    }

    fn format_rtti_function_decl(&self, func: &RttiType) -> Option<String> {
        if func.typeflag != TypeFlag::FUNCTION {
            return None;
        }
        let ret = match func.get_inner_type() {
            Some(rt) => self.build_type_rtti(&rt),
            None => "void".to_string(),
        };
        let mut args: Vec<String> = Vec::new();
        for (i, a) in func.arguments.iter().enumerate() {
            args.push(self.rtti_arg_decl(a, i));
        }
        if func.is_variadic {
            args.push("any ...".to_string());
        }
        Some(format!("function {}({})", ret, args.join(", ")))
    }

    fn enumstruct_field_decl(&self, name: &str, rt: &Option<Rc<RttiType>>) -> String {
        let rt = match rt {
            Some(r) => r,
            None => return format!("int {}", name),
        };
        let base = self.build_type_rtti(rt);
        let mut dims: Vec<Dimension> = Vec::new();
        let mut cur = rt.clone();
        while cur.is_array_type() {
            let size = if cur.get_type_flag() == TypeFlag::FIXED_ARRAY && cur.get_data() > 0 {
                cur.get_data() as i32
            } else {
                1
            };
            dims.push(Dimension::from_size(size));
            match cur.get_inner_type() {
                Some(inner) => cur = inner,
                None => break,
            }
        }
        let dims_opt = if dims.is_empty() { None } else { Some(dims.as_slice()) };
        self.build_modern_declaration(&base, name, dims_opt)
    }

    fn write_modern_declarations(&mut self) -> Result<(), String> {
        let (includes, inc_types, inc_natives) = self.modern_symbol_sets();
        for stem in includes.iter() {
            self.output_line(&format!("#include <{}>", stem));
        }
        if !includes.is_empty() {
            println!();
        }

        let (enum_names, typedef_names, typeset_names, classdef_names, enumstruct_names, enumstruct_defs, typedef_defs, typeset_defs) = {
            let file = self.file.borrow();
            (
                file.rtti_enum_names(),
                file.rtti_typedef_names(),
                file.rtti_typeset_names(),
                file.rtti_classdef_names(),
                file.rtti_enumstruct_names(),
                file.enumstruct_defs.clone(),
                file.typedef_defs.clone(),
                file.typeset_defs.clone(),
            )
        };
        let all_struct_names: HashSet<String> = enumstruct_names.iter().cloned().collect();
        let scripted_mm_classes: HashSet<String> = {
            let file = self.file.borrow();
            let mut set = HashSet::new();
            if let Some(fs) = file.functions.as_ref() {
                for f in fs.iter() {
                    let nm = f.borrow().name().to_string();
                    if let Some((class, rest)) = nm.split_once('.') {
                        if !class.is_empty()
                            && !rest.is_empty()
                            && class.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                        {
                            set.insert(class.to_string());
                        }
                    }
                }
            }
            set
        };
        let native_mm_classes: HashSet<String> = {
            let file = self.file.borrow();
            let mut set = HashSet::new();
            if let Some(ns) = file.natives.as_ref() {
                for n in ns.iter() {
                    let nm = n.borrow().name().to_string();
                    if let Some((class, rest)) = nm.split_once('.') {
                        if !class.is_empty()
                            && !rest.is_empty()
                            && class.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                            && !scripted_mm_classes.contains(class)
                        {
                            set.insert(class.to_string());
                        }
                    }
                }
            }
            set
        };
        let mut emitted_any = false;
        for name in enum_names.iter() {
            if name.is_empty()
                || STANDARD_TYPES.contains(&name.as_str())
                || inc_types.contains(name.as_str())
                || all_struct_names.contains(name)
                || typedef_names.contains(name)
                || typeset_names.contains(name)
                || classdef_names.contains(name)
                || native_mm_classes.contains(name)
            {
                continue;
            }
            if !name.chars().next().map(|c| c.is_ascii_alphabetic() || c == '_').unwrap_or(false)
                || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                continue;
            }
            self.output_line(&format!("enum {} {{}}", name));
            emitted_any = true;
        }
        if emitted_any {
            println!();
        }

        for es in enumstruct_defs.iter() {
            if STANDARD_TYPES.contains(&es.name.as_str()) || inc_types.contains(es.name.as_str()) {
                continue;
            }
            self.output_line(&format!("enum struct {}", es.name));
            self.output_line("{");
            self.increase_indent();
            for field in es.fields.iter() {
                let decl = self.enumstruct_field_decl(&field.name, &field.rtti_type);
                self.output_line(&format!("{};", decl));
            }
            self.decrease_indent();
            self.output_line("}");
            println!();
        }

        let mut emitted_any = false;
        for td in typedef_defs.iter() {
            if td.name.is_empty()
                || STANDARD_TYPES.contains(&td.name.as_str())
                || inc_types.contains(td.name.as_str())
                || !td.name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                continue;
            }
            if let Some(rt) = &td.rtti_type {
                if let Some(sig) = self.format_rtti_function_decl(rt) {
                    self.output_line(&format!("typedef {} = {};", td.name, sig));
                    emitted_any = true;
                }
            }
        }
        for ts in typeset_defs.iter() {
            if ts.name.is_empty()
                || STANDARD_TYPES.contains(&ts.name.as_str())
                || inc_types.contains(ts.name.as_str())
                || !ts.name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                continue;
            }
            let mut sigs: Vec<String> = Vec::new();
            for f in ts.funcs.iter() {
                if let Some(sig) = self.format_rtti_function_decl(f) {
                    sigs.push(sig);
                }
            }
            if sigs.is_empty() {
                continue;
            }
            self.output_line(&format!("typeset {}", ts.name));
            self.output_line("{");
            self.increase_indent();
            for sig in sigs.iter() {
                self.output_line(&format!("{};", sig));
            }
            self.decrease_indent();
            self.output_line("};");
            emitted_any = true;
        }
        if emitted_any {
            println!();
        }

        let dummy_lines = self.setup_ref_dummies();
        if !dummy_lines.is_empty() {
            for line in dummy_lines.iter() {
                self.output_line(line);
            }
            println!();
        }

        let natives = self.file.borrow().natives.clone().unwrap_or_default();
        let mut emitted_any = false;
        #[derive(Clone)]
        struct NativeProp {
            name: String,
            ty: String,
            get: Option<String>,
            set: Option<String>,
        }
        let mut class_order: Vec<String> = Vec::new();
        let mut class_members: HashMap<String, Vec<String>> = HashMap::new();
        let mut class_props: HashMap<String, Vec<NativeProp>> = HashMap::new();
        for n in natives.iter() {
            let (name, rtti, args) = {
                let nb = n.borrow();
                (nb.sig.name.clone(), nb.sig.rtti_type.clone(), nb.sig.args.clone())
            };
            if STANDARD_NATIVES.contains(&name.as_str()) || inc_natives.contains(name.as_str()) {
                continue;
            }
            let display = self.function_display_name(&name);
            let dotted = name
                .split_once('.')
                .filter(|(c, m)| {
                    !c.is_empty()
                        && !m.is_empty()
                        && c.chars().all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
                        && m.chars().all(|ch| ch.is_ascii_alphanumeric() || ch == '_' || ch == '.')
                })
                .map(|(c, m)| (c.to_string(), m.to_string()));
            if let (Some((class, member)), Some(rt)) = (dotted, rtti.clone()) {
                if scripted_mm_classes.contains(&class) {
                    continue;
                }
                if !class_members.contains_key(&class) {
                    class_order.push(class.clone());
                    class_members.insert(class.clone(), Vec::new());
                }
                let arg_list = args.clone().unwrap_or_default();
                let first_is_this = arg_list
                    .first()
                    .and_then(|a| self.methodmap_type_name(a))
                    .map(|t| t == class)
                    .unwrap_or(false);
                if let Some(prop) = member.strip_suffix(".get") {
                    if !prop.is_empty() {
                        let mut decl_args: Vec<String> = Vec::new();
                        for (i, a) in arg_list.iter().enumerate() {
                            if i == 0 && first_is_this {
                                continue;
                            }
                            decl_args.push(self.build_arg_declaration(a));
                        }
                        let ty = self.build_type_rtti(&rt);
                        let props = class_props.entry(class.clone()).or_default();
                        let entry = match props.iter_mut().find(|p| p.name == prop) {
                            Some(e) => e,
                            None => {
                                props.push(NativeProp {
                                    name: prop.to_string(),
                                    ty,
                                    get: None,
                                    set: None,
                                });
                                props.last_mut().expect("null")
                            }
                        };
                        entry.get = Some(format!("public native get({});", decl_args.join(", ")));
                        emitted_any = true;
                        continue;
                    }
                }
                if let Some(prop) = member.strip_suffix(".set") {
                    if !prop.is_empty() {
                        let mut decl_args: Vec<String> = Vec::new();
                        let mut value_arg: Option<Argument> = None;
                        for (i, a) in arg_list.iter().enumerate() {
                            if i == 0 && first_is_this {
                                continue;
                            }
                            if value_arg.is_none() {
                                value_arg = Some(a.clone());
                            }
                            decl_args.push(self.build_arg_declaration(a));
                        }
                        let ty = value_arg
                            .as_ref()
                            .map(|a| self.build_type_arg(a))
                            .unwrap_or_else(|| "int".to_string());
                        let props = class_props.entry(class.clone()).or_default();
                        let entry = match props.iter_mut().find(|p| p.name == prop) {
                            Some(e) => e,
                            None => {
                                props.push(NativeProp {
                                    name: prop.to_string(),
                                    ty,
                                    get: None,
                                    set: None,
                                });
                                props.last_mut().expect("null")
                            }
                        };
                        entry.set = Some(format!("public native set({});", decl_args.join(", ")));
                        emitted_any = true;
                        continue;
                    }
                }
                let mut decl_args: Vec<String> = Vec::new();
                let is_ctor = member == class;
                for (i, a) in arg_list.iter().enumerate() {
                    if i == 0 && first_is_this && !is_ctor {
                        continue;
                    }
                    decl_args.push(self.build_arg_declaration(a));
                }
                if rt.is_variadic {
                    decl_args.push("any ...".to_string());
                }
                let line = if is_ctor {
                    format!("public native {}({});", class, decl_args.join(", "))
                } else if first_is_this {
                    let ret = self.build_type_rtti(&rt);
                    format!("public native {} {}({});", ret, member, decl_args.join(", "))
                } else {
                    let ret = self.build_type_rtti(&rt);
                    format!("public static native {} {}({});", ret, member, decl_args.join(", "))
                };
                class_members.get_mut(&class).expect("null").push(line);
                emitted_any = true;
                continue;
            }
            if let Some(rt) = rtti {
                let ret = self.build_type_rtti(&rt);
                let mut decl_args: Vec<String> = Vec::new();
                if let Some(args) = args.as_ref() {
                    for a in args.iter() {
                        decl_args.push(self.build_arg_declaration(a));
                    }
                }
                if rt.is_variadic {
                    decl_args.push("any ...".to_string());
                }
                self.output_line(&format!(
                    "native {} {}({});",
                    ret,
                    display,
                    decl_args.join(", ")
                ));
            } else {
                self.output_line(&format!("native any {}(any ...);", display));
            }
            emitted_any = true;
        }
        for class in class_order.iter() {
            let members = class_members.get(class).cloned().unwrap_or_default();
            let props = class_props.get(class).cloned().unwrap_or_default();
            if members.is_empty() && props.is_empty() {
                continue;
            }
            self.output_line(&format!("methodmap {} < Handle", class));
            self.output_line("{");
            self.increase_indent();
            for line in members.iter() {
                self.output_line(line);
            }
            for p in props.iter() {
                self.output_line(&format!("property {} {}", p.ty, p.name));
                self.output_line("{");
                self.increase_indent();
                if let Some(g) = &p.get {
                    self.output_line(g);
                }
                if let Some(s) = &p.set {
                    self.output_line(s);
                }
                self.decrease_indent();
                self.output_line("}");
            }
            self.decrease_indent();
            self.output_line("};");
            println!();
        }
        if emitted_any {
            println!();
        }
        Ok(())
    }

    pub fn write_globals(&mut self) -> Result<(), String> {
        let globals = self.file.borrow().globals.clone();
        let globals = match globals {
            Some(g) => g,
            None => {
                eprintln!("// File got no pubvars?");
                return Ok(());
            }
        };
        if true {
            self.write_modern_declarations()?;
        }
        for g in globals {
            if true {
                let name = g.borrow().name.clone();
                if Self::is_standard_include_global(&name) {
                    continue;
                }
            }
            self.write_global(&g)?;
        }
        if true {
            let statics = self.file.borrow().static_globals.clone();
            for g in statics {
                let name = g.borrow().name.clone();
                if Self::is_standard_include_global(&name) {
                    continue;
                }
                self.write_global(&g)?;
            }
        }
        Ok(())
    }

    pub fn write_failed_stub(&mut self, f: &FuncRef) {
        if false {
            return;
        }
        let fb = f.borrow();
        let name = self.function_display_name(&fb.name());
        let ret = self.build_type_function(f);
        let is_public = {
            let file = self.file.borrow();
            match file.lookup_public_addr(fb.addr) {
                Some(p) => !matches_dotted_address_name(&p.name),
                None => false,
            }
        };
        let args = fb.args().cloned().unwrap_or_default();
        let (shown, variadic) = Self::split_variadic_args(&args);
        let mut decl_args: Vec<String> = Vec::new();
        for a in shown {
            decl_args.push(self.build_arg_declaration(a));
        }
        if variadic {
            decl_args.push("any ...".to_string());
        }
        let prefix = if is_public { "public " } else { "" };
        let body = if ret == "void" {
            "{}".to_string()
        } else {
            format!("{{ return view_as<{}>(0); }}", ret)
        };
        println!();
        println!("{}{} {}({}) {}", prefix, ret, name, decl_args.join(", "), body);
    }

    pub fn reset_for_function(&mut self) {
        self.declared_names.borrow_mut().clear();
        *self.function_started.borrow_mut() = false;
        self.temp_alias.borrow_mut().clear();
        self.local_aliases.borrow_mut().clear();
        self.pending_string_locals.borrow_mut().clear();
        self.stored_string_locals.borrow_mut().clear();
        *self.spare_temp.borrow_mut() = None;
    }

    pub fn function_was_started(&self) -> bool {
        *self.function_started.borrow()
    }

    pub fn write(&mut self, root: &ControlBlock) -> Result<(), String> {
        let source = root.source.clone().expect("null");
        let pc = source.borrow().lir.borrow().pc;
        let f_opt = self.file.borrow().lookup_function(pc);
        let mm_info = if true {
            f_opt.as_ref().and_then(|f| self.methodmap_member_info(f))
        } else {
            None
        };
        if let Some(info) = mm_info {
            let f = f_opt.as_ref().expect("null");
            let fargs = f.borrow().args().cloned().unwrap_or_default();
            if let Some(first) = fargs.first() {
                let has_this = match info.kind {
                    MethodmapMemberKind::Method => !info.is_static,
                    MethodmapMemberKind::PropertyGet | MethodmapMemberKind::PropertySet => true,
                };
                if has_this && !first.name.is_empty() {
                    self.local_aliases
                        .borrow_mut()
                        .insert(first.name.clone(), "this".to_string());
                }
            }
            match info.kind {
                MethodmapMemberKind::PropertyGet => {
                    let prop_type = self.build_type_function(f);
                    let prop = info.property.as_deref().unwrap_or(&info.name);
                    self.open_methodmap_property(&info.class, prop, &prop_type);
                }
                MethodmapMemberKind::PropertySet => {
                    let args = f.borrow().args().cloned().unwrap_or_default();
                    let prop_type = args
                        .get(1)
                        .map(|a| self.build_type_arg(a))
                        .unwrap_or_else(|| self.build_type_function(f));
                    let prop = info.property.as_deref().unwrap_or(&info.name);
                    self.open_methodmap_property(&info.class, prop, &prop_type);
                }
                MethodmapMemberKind::Method => {
                    self.open_methodmap_class(&info.class);
                    self.close_methodmap_property();
                }
            }
            self.write_methodmap_signature(f, &info)?;
        } else {
            self.close_methodmap();
            self.write_signature(&source)?;
        }
        *self.function_started.borrow_mut() = true;
        self.output_line("{");
        self.increase_indent();
        self.push_scope();
        let body_res = self.write_block(root);
        self.pop_scope();
        body_res?;
        self.decrease_indent();
        self.output_line("}");
        Ok(())
    }
}

fn expr_uses_identifier(expr: &str, name: &str) -> bool {
    let bytes = expr.as_bytes();
    let n = name.as_bytes();
    if n.is_empty() || bytes.len() < n.len() {
        return false;
    }
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut i = 0usize;
    while i + n.len() <= bytes.len() {
        if &bytes[i..i + n.len()] == n {
            let before_ok = i == 0 || !is_ident(bytes[i - 1]);
            let after_ok = i + n.len() == bytes.len() || !is_ident(bytes[i + n.len()]);
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}
