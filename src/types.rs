use crate::model::*;
use crate::util::Reader;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CellType {
    None,
    Bool,
    Float,
    Character,
    Tag,
    Function,
}

#[derive(Clone)]
pub struct PawnType {
    pub ctype: CellType,
    pub tag: Option<TagRef>,
}

impl PawnType {
    pub fn equal_to(&self, other: &PawnType) -> bool {
        self.ctype == other.ctype
            && match (&self.tag, &other.tag) {
                (None, None) => true,
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            }
    }
    pub fn from_tag(tag: Option<TagRef>) -> PawnType {
        match tag {
            None => PawnType { ctype: CellType::None, tag: None },
            Some(t) => {
                if t.name == "_" {
                    PawnType { ctype: CellType::None, tag: None }
                } else if t.is_float() {
                    PawnType { ctype: CellType::Float, tag: None }
                } else if t.is_boolean() {
                    PawnType { ctype: CellType::Bool, tag: None }
                } else if t.is_function() {
                    PawnType { ctype: CellType::Function, tag: None }
                } else {
                    PawnType { ctype: CellType::Tag, tag: Some(t) }
                }
            }
        }
    }
    pub fn from_rtti(mut rt: Rc<RttiType>) -> PawnType {
        while rt.is_array_type() {
            rt = rt.get_inner_type().expect("array without inner type");
        }
        let ctype = match rt.typeflag {
            TypeFlag::BOOL => CellType::Bool,
            TypeFlag::CHAR8 => CellType::Character,
            TypeFlag::FLOAT32 => CellType::Float,
            TypeFlag::TOP_FUNCTION => CellType::Function,
            _ => CellType::None,
        };
        PawnType { ctype, tag: None }
    }
    pub fn from_cell(ctype: CellType) -> PawnType {
        PawnType { ctype, tag: None }
    }
    pub fn from_cell_tag(ctype: CellType, tag: Option<TagRef>) -> PawnType {
        PawnType { ctype, tag }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeUnitKind {
    Cell,
    Reference,
    Array,
}

#[derive(Clone)]
pub struct TypeUnit {
    pub kind: TypeUnitKind,
    pub ptype: Option<PawnType>,
    pub dims: i32,
    pub ref_: Option<Rc<TypeUnit>>,
}

impl TypeUnit {
    pub fn new_cell(ptype: PawnType) -> TypeUnit {
        TypeUnit { kind: TypeUnitKind::Cell, ptype: Some(ptype), dims: 0, ref_: None }
    }
    pub fn new_array(ptype: PawnType, dims: i32) -> TypeUnit {
        TypeUnit { kind: TypeUnitKind::Array, ptype: Some(ptype), dims, ref_: None }
    }
    pub fn new_ref(other: TypeUnit) -> TypeUnit {
        TypeUnit { kind: TypeUnitKind::Reference, ptype: None, dims: 0, ref_: Some(Rc::new(other)) }
    }
    pub fn dims(&self) -> i32 {
        if self.kind != TypeUnitKind::Array { panic!("null"); }
        self.dims
    }
    pub fn ptype(&self) -> &PawnType {
        if self.kind != TypeUnitKind::Cell && self.kind != TypeUnitKind::Array { panic!("null"); }
        self.ptype.as_ref().expect("null")
    }
    pub fn inner(&self) -> &TypeUnit {
        if self.kind != TypeUnitKind::Reference { panic!("null"); }
        self.ref_.as_ref().expect("null")
    }
    pub fn load(&self) -> Option<TypeUnit> {
        if self.kind == TypeUnitKind::Cell {
            return None;
        }
        if self.kind == TypeUnitKind::Reference {
            let r = self.inner();
            if r.kind == TypeUnitKind::Array {
                return r.load();
            }
            return Some(r.clone());
        }
        // Array
        if self.dims == 1 {
            if self.is_string() {
                return Some(TypeUnit::new_cell(PawnType::from_cell(CellType::Character)));
            }
            return Some(TypeUnit::new_cell(self.ptype().clone()));
        }
        Some(TypeUnit::new_ref(TypeUnit::new_array(self.ptype().clone(), self.dims - 1)))
    }
    pub fn equal_to(&self, other: &TypeUnit) -> bool {
        if self.kind != other.kind {
            return false;
        }
        if self.kind == TypeUnitKind::Array && self.dims != other.dims {
            return false;
        }
        if self.kind == TypeUnitKind::Reference {
            match (&self.ref_, &other.ref_) {
                (None, None) => {}
                (Some(a), Some(b)) => {
                    if !a.equal_to(b) {
                        return false;
                    }
                }
                _ => return false,
            }
        } else {
            match (&self.ptype, &other.ptype) {
                (Some(a), Some(b)) => {
                    if !a.equal_to(b) {
                        return false;
                    }
                }
                (None, None) => {}
                _ => return false,
            }
        }
        true
    }
    pub fn is_string(&self) -> bool {
        let pt = match &self.ptype {
            Some(p) => p,
            None => return false,
        };
        if pt.ctype == CellType::Tag {
            if let Some(t) = &pt.tag {
                if t.is_string() {
                    return true;
                }
            }
        }
        if pt.ctype == CellType::Character && self.dims == 1 {
            return true;
        }
        false
    }
    pub fn from_tag(tag: Option<TagRef>) -> TypeUnit {
        TypeUnit::new_cell(PawnType::from_tag(tag))
    }
    pub fn from_type(rt: Rc<RttiType>) -> TypeUnit {
        TypeUnit::new_cell(PawnType::from_rtti(rt))
    }
    pub fn from_function(func: &Function) -> TypeUnit {
        if let Some(rt) = func.return_type() {
            return TypeUnit::from_type(rt);
        }
        TypeUnit::from_tag(func.return_tag())
    }
    pub fn from_variable(var: &Variable) -> Option<TypeUnit> {
        if let Some(rt) = &var.rtti_type {
            let dims = var.dims.as_ref().map(|d| d.len() as i32).unwrap_or(0);
            return match var.vtype {
                VariableType::Normal => Some(TypeUnit::from_type(rt.clone())),
                VariableType::Array => Some(TypeUnit::new_array(PawnType::from_rtti(rt.clone()), dims)),
                VariableType::Reference => {
                    let tu = TypeUnit::new_cell(PawnType::from_rtti(rt.clone()));
                    Some(TypeUnit::new_ref(tu))
                }
                VariableType::ArrayReference => {
                    let tu = TypeUnit::new_array(PawnType::from_rtti(rt.clone()), dims);
                    Some(TypeUnit::new_ref(tu))
                }
                VariableType::Variadic => None,
            };
        }
        let dims = var.dims.as_ref().map(|d| d.len() as i32).unwrap_or(0);
        match var.vtype {
            VariableType::Normal => Some(TypeUnit::from_tag(var.tag.clone())),
            VariableType::Array => Some(TypeUnit::new_array(PawnType::from_tag(var.tag.clone()), dims)),
            VariableType::Reference => {
                let tu = TypeUnit::new_cell(PawnType::from_tag(var.tag.clone()));
                Some(TypeUnit::new_ref(tu))
            }
            VariableType::ArrayReference => {
                let tu = TypeUnit::new_array(PawnType::from_tag(var.tag.clone()), dims);
                Some(TypeUnit::new_ref(tu))
            }
            VariableType::Variadic => None,
        }
    }
    pub fn from_argument(arg: &Argument) -> Option<TypeUnit> {
        let dims = arg.dims.as_ref().map(|d| d.len() as i32).unwrap_or(0);
        match arg.vtype {
            VariableType::Normal => {
                if let Some(rt) = &arg.rtti_type {
                    Some(TypeUnit::new_cell(PawnType::from_rtti(rt.clone())))
                } else {
                    Some(TypeUnit::from_tag(arg.tag.clone()))
                }
            }
            VariableType::Array | VariableType::ArrayReference => {
                if let Some(rt) = &arg.rtti_type {
                    Some(TypeUnit::new_array(PawnType::from_rtti(rt.clone()), dims))
                } else {
                    Some(TypeUnit::new_array(PawnType::from_tag(arg.tag.clone()), dims))
                }
            }
            VariableType::Reference | VariableType::Variadic => None,
        }
    }
}

#[derive(Clone, Default)]
pub struct TypeSet {
    pub types: Vec<TypeUnit>,
}

impl TypeSet {
    pub fn new() -> TypeSet {
        TypeSet { types: Vec::new() }
    }
    pub fn num_types(&self) -> usize {
        self.types.len()
    }
    pub fn get(&self, i: usize) -> &TypeUnit {
        &self.types[i]
    }
    pub fn add_type(&mut self, tu: TypeUnit) {
        for t in self.types.iter() {
            if t.equal_to(&tu) {
                return;
            }
        }
        self.types.push(tu);
    }
    pub fn add_types(&mut self, other: &TypeSet) {
        for i in 0..other.num_types() {
            self.add_type(other.get(i).clone());
        }
    }
}

pub struct TypeFlag;
impl TypeFlag {
    pub const BOOL: u8 = 0x01;
    pub const INT32: u8 = 0x06;
    pub const FLOAT32: u8 = 0x0c;
    pub const CHAR8: u8 = 0x0e;
    pub const ANY: u8 = 0x10;
    pub const TOP_FUNCTION: u8 = 0x11;
    pub const FIXED_ARRAY: u8 = 0x30;
    pub const ARRAY: u8 = 0x31;
    pub const FUNCTION: u8 = 0x32;
    pub const ENUM: u8 = 0x42;
    pub const TYPEDEF: u8 = 0x43;
    pub const TYPESET: u8 = 0x44;
    pub const CLASSDEF: u8 = 0x45;
    pub const ENUM_STRUCT: u8 = 0x46;
    pub const VOID: u8 = 0x70;
    pub const VARIADIC: u8 = 0x71;
    pub const BY_REF: u8 = 0x72;
    pub const CONST: u8 = 0x73;
}

#[derive(Clone, Debug)]
pub struct RttiType {
    pub is_const: bool,
    pub is_variadic: bool,
    pub is_by_ref: bool,
    pub typeflag: u8,
    pub data: u64,
    pub inner_type: Option<Rc<RttiType>>,
    pub arguments: Vec<Rc<RttiType>>,
}

impl RttiType {
    pub fn new(typeflag: u8) -> RttiType {
        RttiType {
            is_const: false,
            is_variadic: false,
            is_by_ref: false,
            typeflag,
            data: 0,
            inner_type: None,
            arguments: Vec::new(),
        }
    }
    pub fn get_type_flag(&self) -> u8 {
        self.typeflag
    }
    pub fn is_array_type(&self) -> bool {
        self.typeflag == TypeFlag::ARRAY || self.typeflag == TypeFlag::FIXED_ARRAY
    }
    pub fn is_string(&self) -> bool {
        let rc = Rc::new(self.clone());
        rc.get_array_base_type().typeflag == TypeFlag::CHAR8
    }
    pub fn is_float(&self) -> bool {
        let rc = Rc::new(self.clone());
        rc.get_array_base_type().typeflag == TypeFlag::FLOAT32
    }
    pub fn get_array_base_type(self: &Rc<RttiType>) -> Rc<RttiType> {
        let mut t = self.clone();
        while t.is_array_type() {
            t = t.get_inner_type().expect("array without inner");
        }
        t
    }
    pub fn set_const(&mut self) {
        self.is_const = true;
    }
    pub fn set_variadic(&mut self) {
        self.is_variadic = true;
    }
    pub fn set_by_ref(&mut self) {
        self.is_by_ref = true;
    }
    pub fn get_inner_type(&self) -> Option<Rc<RttiType>> {
        self.inner_type.clone()
    }
    pub fn get_data(&self) -> u64 {
        self.data
    }
    pub fn to_variable_type(&self) -> VariableType {
        if self.is_variadic {
            return VariableType::Variadic;
        }
        if self.is_array_type() {
            if self.is_by_ref {
                return VariableType::ArrayReference;
            }
            return VariableType::Array;
        }
        if self.is_by_ref {
            return VariableType::Reference;
        }
        VariableType::Normal
    }
    pub fn to_string(&self) -> String {
        let mut attributes = String::new();
        if self.is_const {
            attributes.push_str("const ");
        }
        if self.is_by_ref {
            attributes.push('&');
        }
        match self.typeflag {
            TypeFlag::BOOL => format!("{}bool", attributes),
            TypeFlag::INT32 => format!("{}int", attributes),
            TypeFlag::FLOAT32 => format!("{}float", attributes),
            TypeFlag::CHAR8 => format!("{}char", attributes),
            TypeFlag::ANY => format!("{}any", attributes),
            TypeFlag::TOP_FUNCTION => format!("{}Function", attributes),
            TypeFlag::VOID => format!("{}void", attributes),
            TypeFlag::FIXED_ARRAY => format!(
                "{}{}[{}]",
                attributes,
                self.inner_type.as_ref().map(|t| t.to_string()).unwrap_or_default(),
                self.data
            ),
            TypeFlag::ARRAY => format!(
                "{}{}[]",
                attributes,
                self.inner_type.as_ref().map(|t| t.to_string()).unwrap_or_default()
            ),
            TypeFlag::ENUM => format!("{}<enum {}>", attributes, self.data),
            TypeFlag::TYPEDEF => format!("{}<typedef {}>", attributes, self.data),
            TypeFlag::TYPESET => format!("{}<typeset {}>", attributes, self.data),
            TypeFlag::CLASSDEF => format!("{}<classdef {}>", attributes, self.data),
            TypeFlag::ENUM_STRUCT => format!("{}<enumstruct {}>", attributes, self.data),
            TypeFlag::FUNCTION => {
                let mut sig = format!(
                    "function {}(\n",
                    self.inner_type.as_ref().map(|t| t.to_string()).unwrap_or_default()
                );
                let _ = &mut sig;
                let prefix = format!(
                    "function {}(",
                    self.inner_type.as_ref().map(|t| t.to_string()).unwrap_or_default()
                );
                let mut signature = prefix;
                for (i, a) in self.arguments.iter().enumerate() {
                    if i > 0 {
                        signature.push_str(", ");
                    }
                    signature.push_str(&a.to_string());
                }
                if self.is_variadic {
                    signature.push_str("...");
                }
                signature.push(')');
                signature
            }
            _ => format!("<invalid type {}>", self.typeflag),
        }
    }
}

pub fn format_modern_tag_type(tag: Option<&TagRef>) -> String {
    match tag {
        None => "int".to_string(),
        Some(t) => match t.name.as_str() {
            "_" => "int".to_string(),
            "Float" => "float".to_string(),
            "bool" => "bool".to_string(),
            "String" => "char".to_string(),
            "void" => "void".to_string(),
            "any" => "any".to_string(),
            name => name.to_string(),
        },
    }
}

pub fn format_modern_rtti_type<F>(rt: &RttiType, resolve: &F) -> String
where
    F: Fn(u8, u64) -> Option<String>,
{
    let mut current = Rc::new(rt.clone());
    while current.is_array_type() {
        match current.get_inner_type() {
            Some(inner) => current = inner,
            None => break,
        }
    }
    let mut name = match current.typeflag {
        TypeFlag::BOOL => "bool".to_string(),
        TypeFlag::INT32 => "int".to_string(),
        TypeFlag::FLOAT32 => "float".to_string(),
        TypeFlag::CHAR8 => "char".to_string(),
        TypeFlag::ANY => "any".to_string(),
        TypeFlag::TOP_FUNCTION => "Function".to_string(),
        TypeFlag::VOID => "void".to_string(),
        TypeFlag::ENUM => resolve(TypeFlag::ENUM, current.data)
            .unwrap_or_else(|| format!("<enum {}>", current.data)),
        TypeFlag::TYPEDEF => resolve(TypeFlag::TYPEDEF, current.data)
            .unwrap_or_else(|| format!("<typedef {}>", current.data)),
        TypeFlag::TYPESET => resolve(TypeFlag::TYPESET, current.data)
            .unwrap_or_else(|| format!("<typeset {}>", current.data)),
        TypeFlag::CLASSDEF => resolve(TypeFlag::CLASSDEF, current.data)
            .unwrap_or_else(|| format!("<classdef {}>", current.data)),
        TypeFlag::ENUM_STRUCT => resolve(TypeFlag::ENUM_STRUCT, current.data)
            .unwrap_or_else(|| format!("<enumstruct {}>", current.data)),
        TypeFlag::FUNCTION => match current.get_inner_type() {
            Some(inner) => format_modern_rtti_type(&inner, resolve),
            None => "Function".to_string(),
        },
        _ => "int".to_string(),
    };
    if rt.is_const || current.is_const {
        name = format!("const {}", name);
    }
    name
}

struct TypeDecoder<'a> {
    data: &'a [u8],
    pos: usize,
    is_const: bool,
}

impl<'a> TypeDecoder<'a> {
    fn read_byte(&mut self) -> Result<i8, String> {
        if self.pos >= self.data.len() {
            return Err("unexpected end of RTTI data".to_string());
        }
        let b = self.data[self.pos] as i8;
        self.pos += 1;
        Ok(b)
    }
    fn match_flag(&mut self, flag: u8) -> Result<bool, String> {
        let save = self.pos;
        let b = self.read_byte()?;
        if (b as u8) != flag {
            self.pos = save;
            return Ok(false);
        }
        Ok(true)
    }
    fn decode_uint32(&mut self) -> Result<u64, String> {
        let mut value: u64 = 0;
        let mut shift = 0u32;
        loop {
            let b = self.read_byte()? as u8;
            value |= ((b & 0x7f) as u64) << shift;
            if (b & 0x80) == 0 {
                break;
            }
            shift += 7;
        }
        Ok(value)
    }
    fn decode_new(&mut self) -> Result<Rc<RttiType>, String> {
        let was_const = self.is_const;
        self.is_const = false;
        let mut result = self.decode()?;
        if self.is_const {
            let mut t = (*result).clone();
            t.set_const();
            result = Rc::new(t);
        }
        self.is_const = was_const;
        Ok(result)
    }
    fn decode_function(&mut self) -> Result<Rc<RttiType>, String> {
        let argc = self.read_byte()? as i32;
        let mut func = RttiType::new(TypeFlag::FUNCTION);
        if self.match_flag(TypeFlag::VARIADIC)? {
            func.set_variadic();
        }
        if self.match_flag(TypeFlag::VOID)? {
            func.inner_type = Some(Rc::new(RttiType::new(TypeFlag::VOID)));
        } else {
            func.inner_type = Some(self.decode_new()?);
        }
        for _ in 0..argc {
            let is_by_ref = self.match_flag(TypeFlag::BY_REF)?;
            let mut arg = self.decode_new()?;
            if is_by_ref {
                let mut t = (*arg).clone();
                t.set_by_ref();
                arg = Rc::new(t);
            }
            func.arguments.push(arg);
        }
        Ok(Rc::new(func))
    }
    fn decode(&mut self) -> Result<Rc<RttiType>, String> {
        self.is_const = self.match_flag(TypeFlag::CONST)? || self.is_const;
        let type_flag = self.read_byte()? as u8;
        match type_flag {
            TypeFlag::BOOL
            | TypeFlag::INT32
            | TypeFlag::FLOAT32
            | TypeFlag::CHAR8
            | TypeFlag::ANY
            | TypeFlag::TOP_FUNCTION => Ok(Rc::new(RttiType::new(type_flag))),
            TypeFlag::FIXED_ARRAY => {
                let mut ty = RttiType::new(type_flag);
                ty.data = self.decode_uint32()?;
                ty.inner_type = Some(self.decode()?);
                Ok(Rc::new(ty))
            }
            TypeFlag::ARRAY => {
                let mut ty = RttiType::new(type_flag);
                ty.inner_type = Some(self.decode()?);
                Ok(Rc::new(ty))
            }
            TypeFlag::ENUM | TypeFlag::TYPEDEF | TypeFlag::TYPESET | TypeFlag::CLASSDEF | TypeFlag::ENUM_STRUCT => {
                let mut ty = RttiType::new(type_flag);
                ty.data = self.decode_uint32()?;
                Ok(Rc::new(ty))
            }
            TypeFlag::FUNCTION => self.decode_function(),
            _ => Err(format!("Invalid RTTI type flag: {}", type_flag)),
        }
    }
}

pub struct TypeBuilder;

impl TypeBuilder {
    pub fn type_from_type_id(rtti_data: &[u8], typeid: u32) -> Result<Rc<RttiType>, String> {
        let kind = typeid & 0xf;
        let payload = (typeid >> 4) & 0x0fffffff;
        if kind == 0 {
            let array = [
                (payload & 0xff) as u8,
                ((payload >> 8) & 0xff) as u8,
                ((payload >> 16) & 0xff) as u8,
                ((payload >> 24) & 0xff) as u8,
            ];
            let mut d = TypeDecoder { data: &array, pos: 0, is_const: false };
            d.decode_new()
        } else if kind == 1 {
            let mut d = TypeDecoder { data: rtti_data, pos: payload as usize, is_const: false };
            d.decode_new()
        } else {
            Err(format!("Unknown type id kind: {}", kind))
        }
    }
    pub fn function_from_offset(rtti_data: &[u8], offset: usize) -> Result<Rc<RttiType>, String> {
        let mut d = TypeDecoder { data: rtti_data, pos: offset, is_const: false };
        d.decode_function()
    }

    pub fn typeset_from_offset(rtti_data: &[u8], offset: usize) -> Result<Vec<Rc<RttiType>>, String> {
        let mut d = TypeDecoder { data: rtti_data, pos: offset, is_const: false };
        let count = d.read_byte()? as u8 as usize;
        let mut funcs = Vec::with_capacity(count);
        for _ in 0..count {
            funcs.push(d.decode_new()?);
        }
        Ok(funcs)
    }
}

// Used only so Reader import stays referenced if needed elsewhere.
#[allow(dead_code)]
fn _unused(_r: &Reader) {}
