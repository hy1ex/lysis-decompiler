use crate::block_analysis as ba;
use crate::jfloat::java_float_to_string;
use crate::model::*;
use crate::nodes::*;
use crate::pawnfile::PawnFile;
use crate::structure::*;
use crate::types::*;
use crate::util::matches_dotted_address_name;
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OutputSyntax {
    Old,
    Modern,
}

impl OutputSyntax {
    pub fn parse(value: &str) -> Option<OutputSyntax> {
        match value {
            "old" => Some(OutputSyntax::Old),
            "modern" => Some(OutputSyntax::Modern),
            _ => None,
        }
    }
}

pub struct SourceBuilder {
    pub file: Rc<RefCell<PawnFile>>,
    pub indent: String,
    pub syntax: OutputSyntax,
    methodmap_class: Option<String>,
    methodmap_property: Option<String>,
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
            syntax: OutputSyntax::Old,
            methodmap_class: None,
            methodmap_property: None,
        }
    }
    pub fn with_syntax(file: Rc<RefCell<PawnFile>>, syntax: OutputSyntax) -> SourceBuilder {
        let mut sb = SourceBuilder::new(file);
        sb.syntax = syntax;
        sb
    }
    pub fn reset(&mut self) {
        self.indent.clear();
    }

    pub fn recover_from_error(&mut self) {
        if self.syntax == OutputSyntax::Modern {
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
        if self.syntax != OutputSyntax::Modern {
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
        if !first.is_ascii_digit() || !last.is_ascii_digit() {
            return name.to_string();
        }
        let valid = name.chars().all(|c| {
            c.is_ascii_digit() || matches!(c, '+' | '-' | '*' | '/' | '%' | '<' | '>' | '=' | '!' | '&' | '|' | '^' | '~')
        });
        if !valid {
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
        let skip_first = match info.kind {
            MethodmapMemberKind::Method => !info.is_static,
            MethodmapMemberKind::PropertyGet | MethodmapMemberKind::PropertySet => true,
        };
        let mut decl_args: Vec<String> = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            if skip_first && i == 0 {
                continue;
            }
            decl_args.push(self.build_arg_declaration(arg));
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
                let ret = self.build_type_function(f);
                let prefix = if info.is_static { "public static" } else { "public" };
                println!("{}{} {} {}({}){}", self.indent, prefix, ret, info.name, args_str, state);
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
        if self.syntax == OutputSyntax::Modern {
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
            if dims.len() == 1 && dims[0].size < 1 {
                prefix.push_str("[]");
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
        if self.syntax == OutputSyntax::Modern {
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
        if self.syntax == OutputSyntax::Modern {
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
        if self.syntax == OutputSyntax::Modern {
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
        if self.syntax == OutputSyntax::Modern {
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
        if self.syntax == OutputSyntax::Modern {
            print!("{} ", return_type);
        } else {
            print!("{}", return_type);
        }
        print!("{}", self.function_display_name(&f.borrow().name()));
        print!("(");
        let args = f.borrow().args().cloned();
        if let Some(args) = args {
            for i in 0..args.len() {
                print!("{}", self.build_arg_declaration(&args[i]));
                if i != args.len() - 1 {
                    print!(", ");
                }
            }
        }
        print!(")");
        println!("{}", self.build_state_signature(&f));
        Ok(())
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
                if self.syntax == OutputSyntax::Modern {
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
        format!("{}{}", prefix, constant_value(node))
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
        s = s.replace('\r', "\\r");
        s = s.replace('\n', "\\n");
        s = s.replace('"', "\\\"");
        s = self.replace_chat_color_characters(&s);
        format!("\"{}\"", s)
    }

    fn build_local_ref(&self, lref: &NodeRef) -> Result<String, String> {
        let op0 = node_get_operand(lref, 0).expect("null");
        if node_type(&op0) == NodeType::TempName {
            return Ok(temp_name(&op0));
        }
        if node_type(&op0) == NodeType::Constant {
            return Ok("_unused_temp_".to_string());
        }
        let local = local_var(&op0);
        match local {
            Some(v) => Ok(v.borrow().name.clone()),
            None => Ok("_NULLVAR_".to_string()),
        }
    }

    fn build_array_ref(&self, aref: &NodeRef) -> Result<String, String> {
        let lhs = node_get_operand(aref, 0).expect("null");
        let rhs = node_get_operand(aref, 1).expect("null");
        let lhs_s = self.build_expression(&lhs)?;
        let rhs_s = self.build_expression(&rhs)?;
        Ok(format!("{}[{}]", lhs_s, rhs_s))
    }

    fn build_unary(&self, unary: &NodeRef) -> Result<String, String> {
        let rhs = node_get_operand(unary, 0).expect("null");
        let rhs_s = self.build_expression(&rhs)?;
        Ok(format!("{}{}", Self::spop(unary_spop(unary))?, rhs_s))
    }

    fn build_binary(&self, binary: &NodeRef) -> Result<String, String> {
        let lhs = node_get_operand(binary, 0).expect("null");
        let rhs = node_get_operand(binary, 1).expect("null");
        let lhs_s = self.build_expression(&lhs)?;
        let rhs_s = self.build_expression(&rhs)?;
        Ok(format!("{} {} {}", lhs_s, Self::spop(binary_spop(binary))?, rhs_s))
    }

    fn build_load_store_ref(&self, node_opt: Option<&NodeRef>) -> Result<String, String> {
        let node = match node_opt {
            None => return Ok("unk__".to_string()),
            Some(n) => n,
        };
        match node_type(node) {
            NodeType::TempName => Ok(temp_name(node)),
            NodeType::DeclareLocal => {
                let var = local_var(node);
                match var {
                    Some(v) => Ok(v.borrow().name.clone()),
                    None => panic!("null"),
                }
            }
            NodeType::ArrayRef => self.build_array_ref(node),
            NodeType::LocalRef => {
                let op0 = node_get_operand(node, 0).expect("null");
                let var_opt = local_var(&op0);
                let var = var_opt.expect("null");
                let (vtype, name) = {
                    let vb = var.borrow();
                    (vb.vtype, vb.name.clone())
                };
                if vtype == VariableType::ArrayReference || vtype == VariableType::Array {
                    return Ok(format!("{}[0]", name));
                }
                if vtype == VariableType::Reference {
                    return Ok(name);
                }
                Err("unknown local ref".to_string())
            }
            NodeType::Global => match global_var(node) {
                None => Ok("__unk".to_string()),
                Some(v) => Ok(v.borrow().name.clone()),
            },
            NodeType::Load => {
                let from = node_get_operand(node, 0).expect("null");
                let ft = node_type(&from);
                if ft != NodeType::DeclareLocal && ft != NodeType::ArrayRef && ft != NodeType::Global {
                    panic!("null");
                }
                self.build_load_store_ref(Some(&from))
            }
            NodeType::Binary => Ok(format!("{}/* ERROR unknown load Binary */", self.build_binary(node)?)),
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
        self.build_load_store_ref(Some(&from))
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

    fn build_sysreq(&self, sysreq: &NodeRef) -> Result<String, String> {
        let n = node_num_operands(sysreq);
        let mut args = Vec::with_capacity(n);
        for i in 0..n {
            let input = node_get_operand(sysreq, i).expect("null");
            args.push(self.build_expression(&input)?);
        }
        let native = sysreq_native(sysreq).expect("null");
        let (name, type_args) = {
            let nb = native.borrow();
            (nb.name().to_string(), nb.args().cloned())
        };
        if self.syntax == OutputSyntax::Modern {
            if let Some(text) = self.format_modern_methodmap_call(&name, type_args.as_ref(), &args) {
                return Ok(text);
            }
        }
        Ok(format!("{}({})", self.function_display_name(&name), args.join(", ")))
    }

    fn build_call(&self, call: &NodeRef) -> Result<String, String> {
        let n = node_num_operands(call);
        let mut args = Vec::with_capacity(n);
        for i in 0..n {
            let input = node_get_operand(call, i).expect("null");
            args.push(self.build_expression(&input)?);
        }
        let func = call_function(call).expect("null");
        let (name, type_args) = {
            let fb = func.borrow();
            (fb.name().to_string(), fb.args().cloned())
        };
        if self.syntax == OutputSyntax::Modern {
            if let Some(text) = self.format_modern_methodmap_call(&name, type_args.as_ref(), &args) {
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
        let lhs = self.build_load_store_ref(Some(&op0))?;
        let rhs = if let Some(logic) = store_logic(store) {
            self.build_logic_chain(&logic)?
        } else {
            self.build_expression(&op1)?
        };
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
                syntax: self.syntax,
                methodmap_class: None,
                methodmap_property: None,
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
                if self.syntax == OutputSyntax::Modern {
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
            NodeType::Float => Ok(java_float_to_string(float_value(node))),
            NodeType::Character => {
                let v = character_value(node);
                let ch = char::from_u32(v).unwrap_or('\u{FFFD}');
                let s = if self.syntax == OutputSyntax::Modern {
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
            NodeType::Binary => self.build_binary(node),
            NodeType::SysReq => self.build_sysreq(node),
            NodeType::Call => self.build_call(node),
            NodeType::DeclareLocal => match local_var(node) {
                Some(v) => Ok(v.borrow().name.clone()),
                None => panic!("null"),
            },
            NodeType::TempName => Ok(temp_name(node)),
            NodeType::Global => match global_var(node) {
                Some(v) => Ok(v.borrow().name.clone()),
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
        let type_name = self.build_type_arg(arg);
        if self.syntax == OutputSyntax::Modern {
            return self.build_modern_declaration(&type_name, &arg.name, arg.dims.as_deref());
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
        if self.syntax == OutputSyntax::Modern {
            return self.build_modern_declaration(&type_name, &vb.name, vb.dims.as_deref());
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

    fn write_local(&self, local: &NodeRef) -> Result<(), String> {
        if local_offset(local) >= 0 {
            return Ok(());
        }
        let var = local_var(local).expect("null");
        let decl = self.build_var_declaration(&var);
        let value = local_value(local);
        if self.syntax == OutputSyntax::Modern {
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
            let expr = self.build_expression(&value)?;
            self.output_line(&format!("{} = {};", decl, expr));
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
        if self.syntax == OutputSyntax::Modern {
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
        self.output_line(&format!("{};", self.build_store(store)?));
        Ok(())
    }

    fn write_return(&self, block: &ControlBlock) -> Result<(), String> {
        if self.syntax == OutputSyntax::Modern {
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
        if self.syntax == OutputSyntax::Modern {
            let decl = self.build_modern_temp_declaration(name);
            if let Some(op0) = node_get_operand(name, 0) {
                self.output_line(&format!("{} = {};", decl, self.build_expression(&op0)?));
            } else {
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

    fn build_logic_expr(&self, node: &LogicNode) -> Result<String, String> {
        match node {
            LogicNode::SubChain(sub) => {
                let text = self.build_logic_chain(sub)?;
                if sub.borrow().nodes.len() == 1 {
                    return Ok(text);
                }
                Ok(format!("({})", text))
            }
            LogicNode::Expr(expr) => self.build_expression(expr),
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
                    cond = self.build_expression(&inner)?;
                } else if node_type(&op0) == NodeType::Load {
                    cond = format!("!{}", self.build_expression(&op0)?);
                } else {
                    cond = format!("!({})", self.build_expression(&op0)?);
                }
            } else {
                cond = self.build_expression(&op0)?;
            }
        }
        self.output_line(&format!("if ({})", cond));
        self.output_line("{");
        if let Some(arm) = true_arm {
            self.increase_indent();
            self.write_block(arm)?;
            self.decrease_indent();
        }
        if let Some(arm) = false_arm {
            let arm_source = arm.source.as_ref().expect("null");
            if ba::get_empty_target(arm_source).is_none() {
                self.output_line("}");
                self.output_line("else");
                self.output_line("{");
                self.increase_indent();
                self.write_block(arm)?;
                self.decrease_indent();
            }
        }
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
                cond = self.build_expression(&op0)?;
            } else {
                cond = "true".to_string();
            }
        }
        self.output_line(&format!("while ({})", cond));
        self.output_line("{");
        self.increase_indent();
        if let Some(b) = body {
            self.write_block(b)?;
        }
        self.decrease_indent();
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
        self.increase_indent();
        if let Some(b) = body {
            self.write_block(b)?;
        }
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
                cond = self.build_expression(&op0)?;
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
        let cond = self.build_expression(&op0)?;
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
            self.increase_indent();
            if let Some(t) = &cas.target {
                self.write_block(t)?;
            }
            self.decrease_indent();
            self.output_line("}");
        }
        self.output_line("default:");
        self.output_line("{");
        self.increase_indent();
        if let Some(dc) = default_case {
            self.write_block(dc)?;
        }
        self.decrease_indent();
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

    fn write_block(&mut self, block: &ControlBlock) -> Result<(), String> {
        match block.ctype() {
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
        }
    }

    fn is_array_valid(&self, address: i64, dims: &[i32], level: usize) -> bool {
        if level == dims.len() - 1 {
            return self.file.borrow().is_valid_data_address(address);
        }
        for i in 0..dims[level] {
            let abase = address + (i as i64) * 4;
            let inner = self.file.borrow().int32_from_data(abase) as i64;
            let final_x = abase + inner;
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
            let final_x = abase + inner;
            if !self.is_array_empty_dims(final_x, dims, level + 1) {
                return false;
            }
        }
        true
    }

    fn is_array_empty_var(&self, var: &VarRef) -> bool {
        let (addr, dims_opt, is_string) = {
            let vb = var.borrow();
            let dims: Vec<i32> = match &vb.dims {
                Some(d) => d.iter().map(|x| x.size).collect(),
                None => Vec::new(),
            };
            (vb.addr, Some(dims), vb.is_string())
        };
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
            let final_x = abase + inner;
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
        let (dims_len, dim_size) = {
            let vb = var.borrow();
            let dims = vb.dims.as_ref().expect("null");
            (dims.len(), dims[level].size)
        };
        if level == dims_len - 2 {
            return self.dump_string_array_plain(address, dim_size);
        }
        let mut text = String::new();
        for i in 0..dim_size {
            let abase = address + (i as i64) * 4;
            let inner = self.file.borrow().int32_from_data(abase) as i64;
            let final_x = abase + inner;
            text.push_str(&self.prepare_output_line("{"));
            self.increase_indent();
            text.push_str(&self.dump_string_array_var(var, final_x, level + 1)?);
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
        let (dims_len, dim_size) = {
            let vb = var.borrow();
            let dims = vb.dims.as_ref().expect("null");
            (dims.len(), dims[level].size)
        };
        if level == dims_len - 1 {
            return Ok(self.dump_array_plain(address, dim_size));
        }
        let mut text = String::new();
        for i in 0..dim_size {
            let abase = address + (i as i64) * 4;
            let inner = self.file.borrow().int32_from_data(abase) as i64;
            let final_x = abase + inner;
            text.push_str(&self.prepare_output_line("{"));
            self.increase_indent();
            text.push_str(&self.dump_array_var(var, final_x, level + 1)?);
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
            if self.syntax == OutputSyntax::Modern {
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
            if self.syntax == OutputSyntax::Modern {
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
            if self.syntax == OutputSyntax::Modern {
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
            if self.syntax == OutputSyntax::Modern {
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
            if self.syntax == OutputSyntax::Modern {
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
        let (scope, name, addr, is_string, dims_opt, statevar) = {
            let vb = var.borrow();
            (
                vb.scope,
                vb.name.clone(),
                vb.addr,
                vb.is_string(),
                vb.dims.clone(),
                vb.statevar,
            )
        };
        let prefix = if scope == Scope::Global { "" } else { "static " };
        let type_name = self.build_type_var_ref(var);
        let type_name = if let Some(rest) = type_name.strip_prefix("const ") {
            rest.to_string()
        } else {
            type_name
        };
        let decl = self.build_modern_declaration(&type_name, &name, dims_opt.as_deref());
        let text = format!("{}{}", prefix, decl);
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
                text.push_str(&format!(" = {}", value));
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

    pub fn write_globals(&mut self) -> Result<(), String> {
        let globals = self.file.borrow().globals.clone();
        let globals = match globals {
            Some(g) => g,
            None => {
                eprintln!("// File got no pubvars?");
                return Ok(());
            }
        };
        for g in globals {
            self.write_global(&g)?;
        }
        Ok(())
    }

    pub fn write(&mut self, root: &ControlBlock) -> Result<(), String> {
        let source = root.source.clone().expect("null");
        let pc = source.borrow().lir.borrow().pc;
        let f_opt = self.file.borrow().lookup_function(pc);
        let mm_info = if self.syntax == OutputSyntax::Modern {
            f_opt.as_ref().and_then(|f| self.methodmap_member_info(f))
        } else {
            None
        };
        if let Some(info) = mm_info {
            let f = f_opt.as_ref().expect("null");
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
        self.output_line("{");
        self.increase_indent();
        self.write_block(root)?;
        self.decrease_indent();
        self.output_line("}");
        Ok(())
    }
}
