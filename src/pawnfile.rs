use crate::model::*;
use crate::types::{RttiType, TypeBuilder};
use crate::util::*;
use flate2::{Decompress, FlushDecompress, Status};
use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;

#[derive(Clone)]
pub struct AddressRange {
    pub start: i64,
    pub end: i64,
}

pub enum FileKind {
    None,
    SourcePawn {
        rtti_data: Option<Vec<u8>>,
        string_ranges: Vec<AddressRange>,
        enums: Option<Vec<String>>,
        typedefs: Option<Vec<String>>,
        typesets: Option<Vec<String>>,
        classdefs: Option<Vec<String>>,
        enumstructs: Option<Vec<String>>,
    },
    Amxx {
        allvars: Option<Vec<VarRef>>,
        string_tag: Option<TagRef>,
        automations: Option<Vec<Automation>>,
        states: Option<Vec<State>>,
    },
}

pub struct PawnFile {
    pub kind: FileKind,
    pub functions: Option<Vec<FuncRef>>,
    pub publics: Option<Vec<Public>>,
    pub globals: Option<Vec<VarRef>>,
    pub static_globals: Vec<VarRef>,
    pub variables: Vec<VarRef>,
    pub tags: Option<Vec<TagRef>>,
    pub code: Code,
    pub data: Data,
    pub pubvars: Option<Vec<PubVar>>,
    pub natives: Option<Vec<NativeRef>>,
    pub debug_files: Option<Vec<DebugFile>>,
    pub debug_lines: Option<Vec<DebugLine>>,
    pub debug_header: DebugHeader,
    pub enumstruct_defs: Vec<EnumStructDef>,
    pub typedef_defs: Vec<TypedefDef>,
    pub typeset_defs: Vec<TypesetDef>,
}

fn empty_code() -> Code {
    Code { bytes: Vec::new(), cellsize: 0, flags: 0, main: 0, version: 0 }
}
fn empty_data() -> Data {
    Data { bytes: Vec::new(), memory: 0 }
}

pub fn slice_bytes(bytes: &[u8], offset: usize, length: usize) -> Vec<u8> {
    bytes[offset..offset + length].to_vec()
}

fn inflate_raw(input: &[u8], output_len: usize) -> (Vec<u8>, usize) {
    let mut out = vec![0u8; output_len.max(1)];
    let mut d = Decompress::new(false);
    let mut total = 0usize;
    let mut in_pos = 0usize;
    loop {
        let before_in = d.total_in() as usize;
        let before_out = d.total_out() as usize;
        if in_pos >= input.len() {
            break;
        }
        let status = d
            .decompress(&input[in_pos..], &mut out[before_out..], FlushDecompress::Finish)
            .unwrap_or(Status::Ok);
        in_pos += d.total_in() as usize - before_in;
        total = d.total_out() as usize;
        if status == Status::StreamEnd {
            break;
        }
        if d.total_in() as usize == before_in && d.total_out() as usize == before_out {
            break;
        }
        if total >= output_len {
            break;
        }
    }
    out.truncate(total);
    (out, total)
}

fn read_string(bytes: &[u8], offset: i64) -> String {
    if offset < 0 || offset as usize > bytes.len() {
        panic!("offset {}, count 0, length {}", offset, bytes.len());
    }
    let mut count = offset as usize;
    while count < bytes.len() {
        if bytes[count] == 0 {
            break;
        }
        count += 1;
    }
    String::from_utf8_lossy(&bytes[offset as usize..count]).into_owned()
}

fn parse_rtti_name_table(
    binary: &[u8],
    sc: &Section,
    names_offset: i64,
    name_field_offset: usize,
) -> Result<Vec<String>, String> {
    let start = sc.dataoffs as usize;
    let end = start + sc.size as usize;
    let mut br = Reader::new_at(&binary[start..end], 0);
    let _headersize = br.read_u32();
    let rowsize = br.read_u32() as usize;
    let rowcount = br.read_u32() as usize;
    let mut names = Vec::with_capacity(rowcount);
    for _ in 0..rowcount {
        if name_field_offset > 0 {
            br.skip(name_field_offset);
        }
        let nameoffs = br.read_u32() as i64;
        names.push(read_string(binary, names_offset + nameoffs));
        let consumed = name_field_offset + 4;
        if rowsize > consumed {
            br.skip(rowsize - consumed);
        }
    }
    Ok(names)
}

fn read_string_ex(bytes: &[u8], offset: i64, maxread: i64) -> String {
    if offset < 0 || offset as usize > bytes.len() {
        if offset >= 0 && offset as usize > bytes.len() {
            panic!("offset {}, count 0, length {}", offset, bytes.len());
        }
        return String::new();
    }
    let mut count = offset as usize;
    let last = offset + maxread;
    while count < bytes.len() && (count as i64) <= last {
        if bytes[count] == 0 {
            break;
        }
        count += 1;
    }
    if count < offset as usize {
        count = offset as usize;
    }
    String::from_utf8_lossy(&bytes[offset as usize..count]).into_owned()
}

fn amx_read_string(bytes: &[u8], offset: i64) -> String {
    if offset < 0 {
        return String::new();
    }
    let mut buffer: Vec<u8> = Vec::new();
    let mut count = offset as usize;
    while count < bytes.len() {
        if bytes[count] == 0 {
            break;
        }
        let cell = to_int32(bytes, count);
        buffer.push(cell as u8);
        count += 4;
    }
    String::from_utf8_lossy(&buffer).into_owned()
}

fn amx_read_string_ex(bytes: &[u8], offset: i64, maxread: i64) -> String {
    if offset < 0 {
        return String::new();
    }
    let mut buffer: Vec<u8> = Vec::new();
    let mut count = offset as usize;
    let last = offset + maxread;
    while count < bytes.len() && (count as i64) <= last {
        if bytes[count] == 0 {
            break;
        }
        let cell = to_int32(bytes, count);
        buffer.push(cell as u8);
        count += 4;
    }
    String::from_utf8_lossy(&buffer).into_owned()
}

fn amx_read_name_bytes(bytes: &[u8], offset: i64) -> String {
    if offset < 0 || offset as usize >= bytes.len() {
        return String::new();
    }
    let mut count = offset as usize;
    while count < bytes.len() {
        if bytes[count] == 0 {
            break;
        }
        count += 1;
    }
    String::from_utf8_lossy(&bytes[offset as usize..count]).into_owned()
}

fn amx_read_name_reader(r: &mut Reader) -> String {
    let mut buf = Vec::new();
    loop {
        let b = r.read_byte();
        if b == 0 {
            break;
        }
        buf.push(b as u8);
    }
    String::from_utf8_lossy(&buf).into_owned()
}

fn from_ident(ident: i8) -> VariableType {
    match ident {
        2 => VariableType::Reference,
        3 => VariableType::Array,
        4 => VariableType::ArrayReference,
        11 => VariableType::Variadic,
        _ => VariableType::Normal,
    }
}

// Similarity.GetSimilarity
fn trigrams(term: &str, use_filler: bool) -> Vec<String> {
    let chars: Vec<char> = term.chars().collect();
    let mut list = Vec::new();
    if chars.is_empty() {
        return list;
    }
    if use_filler {
        list.push(format!("__{}", chars[0]));
        list.push(format!("_{}{}", chars[0], chars[1 % chars.len()]));
    }
    if chars.len() >= 3 {
        for i in 0..(chars.len() - 2) {
            list.push(format!("{}{}{}", chars[i], chars[i + 1], chars[i + 2]));
        }
    }
    if use_filler && chars.len() >= 2 {
        list.push(format!("{}{}_", chars[chars.len() - 2], chars[chars.len() - 1]));
        list.push(format!("{}__", chars[chars.len() - 1]));
    }
    list
}

fn similarity(first: &str, second: &str) -> f32 {
    let use_filler = if first.len() < 5 { second.len() < 5 } else { false };
    let first_list = trigrams(first, use_filler);
    let second_list = trigrams(second, use_filler);
    let length = first_list.len().min(second_list.len());
    let mut equals = 0usize;
    for i in 0..length {
        if first_list[i].eq_ignore_ascii_case(&second_list[i]) {
            equals += 1;
        }
    }
    2.0 * (equals as f32) / ((first_list.len() + second_list.len()) as f32)
}

#[derive(Clone)]
struct Section {
    nameoffs: i32,
    dataoffs: i32,
    size: i32,
    name: String,
}

struct SectionMap {
    items: Vec<(String, Section)>,
}

impl SectionMap {
    fn new() -> SectionMap {
        SectionMap { items: Vec::new() }
    }
    fn get(&self, name: &str) -> Option<&Section> {
        self.items.iter().find(|(n, _)| n == name).map(|(_, s)| s)
    }
    fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }
    fn put(&mut self, name: String, s: Section) {
        if let Some(e) = self.items.iter_mut().find(|(n, _)| *n == name) {
            e.1 = s;
        } else {
            self.items.push((name, s));
        }
    }
}

impl PawnFile {
    pub fn new_empty() -> PawnFile {
        PawnFile {
            kind: FileKind::None,
            functions: None,
            publics: None,
            globals: None,
            static_globals: Vec::new(),
            variables: Vec::new(),
            tags: None,
            code: empty_code(),
            data: empty_data(),
            pubvars: None,
            natives: None,
            debug_files: None,
            debug_lines: None,
            debug_header: DebugHeader::default(),
            enumstruct_defs: Vec::new(),
            typedef_defs: Vec::new(),
            typeset_defs: Vec::new(),
        }
    }

    pub fn from_file(path: &str) -> Result<PawnFile, String> {
        let vec = std::fs::read(path).map_err(|e| format!("{}", e))?;
        if vec.len() < 6 {
            return Err("not a .amxx or .smx file!".to_string());
        }
        let magic = to_uint32(&vec, 0) as i64;
        let amx_magic = to_uint16(&vec, 4) as i64;
        if magic == 0x53504646 {
            return parse_sourcepawn(vec);
        }
        if magic == 0x414D5858 || magic == 0x414D5842 || amx_magic == 0xE0F1 {
            return parse_amxx(vec);
        }
        Err("not a .amxx or .smx file!".to_string())
    }

    pub fn code(&self) -> &Code {
        &self.code
    }
    pub fn data(&self) -> &Data {
        &self.data
    }
    pub fn dat(&self) -> &[u8] {
        &self.data.bytes
    }
    pub fn functions(&self) -> &Vec<FuncRef> {
        self.functions.as_ref().expect("no functions")
    }
    pub fn publics(&self) -> &Vec<Public> {
        self.publics.as_ref().expect("no publics")
    }
    pub fn globals(&self) -> Option<&Vec<VarRef>> {
        self.globals.as_ref()
    }
    pub fn natives(&self) -> &Vec<NativeRef> {
        self.natives.as_ref().expect("no natives")
    }
    pub fn tags(&self) -> &Vec<TagRef> {
        self.tags.as_ref().expect("no tags")
    }

    pub fn is_valid_data_address(&self, address: i64) -> bool {
        address >= 0 && address < self.data.bytes.len() as i64
    }

    pub fn lookup_function(&self, pc: i64) -> Option<FuncRef> {
        if let Some(fs) = &self.functions {
            for f in fs {
                let fb = f.borrow();
                if pc >= fb.code_start() && pc < fb.code_end() {
                    return Some(f.clone());
                }
            }
        }
        None
    }

    pub fn lookup_public_addr(&self, addr: i64) -> Option<&Public> {
        if let Some(ps) = &self.publics {
            for p in ps {
                if p.address == addr {
                    return Some(p);
                }
            }
        }
        None
    }

    pub fn lookup_file(&self, address: i64) -> Option<&str> {
        let files = self.debug_files.as_ref()?;
        let mut high = files.len() as i32;
        let mut low: i32 = -1;
        while high - low > 1 {
            let mid = ((low + high) >> 1) as usize;
            if files[mid].address <= address {
                low = mid as i32;
            } else {
                high = mid as i32;
            }
        }
        if low == -1 {
            return None;
        }
        Some(&files[low as usize].name)
    }

    pub fn lookup_line(&self, address: i64) -> i32 {
        let lines = match &self.debug_lines {
            Some(l) => l,
            None => return -1,
        };
        let mut high = lines.len() as i32;
        let mut low: i32 = -1;
        while high - low > 1 {
            let mid = ((low + high) >> 1) as usize;
            if lines[mid].address <= address {
                low = mid as i32;
            } else {
                high = mid as i32;
            }
        }
        if low == -1 {
            return -1;
        }
        lines[low as usize].line
    }

    pub fn lookup_declarations(&self, pc: i64, i: &mut i64, scope: Scope) -> Option<VarRef> {
        *i += 1;
        while *i < self.variables.len() as i64 {
            let idx = *i as usize;
            let var = &self.variables[idx];
            let vb = var.borrow();
            if pc != vb.code_start {
                *i += 1;
                continue;
            }
            if vb.scope == scope {
                return Some(var.clone());
            }
            *i += 1;
        }
        None
    }

    pub fn lookup_variable(&self, pc: i64, offset: i64, scope: Scope) -> Option<VarRef> {
        for var in &self.variables {
            let vb = var.borrow();
            if pc >= vb.code_start && pc < vb.code_end && offset == vb.addr && vb.scope == scope {
                return Some(var.clone());
            }
        }
        None
    }

    pub fn lookup_global(&self, address: i64) -> Option<VarRef> {
        if let Some(gs) = &self.globals {
            for var in gs {
                if var.borrow().addr == address {
                    return Some(var.clone());
                }
            }
        }
        None
    }

    pub fn add_function(&mut self, addr: i64) -> FuncRef {
        if let Some(fs) = &self.functions {
            for f in fs {
                if f.borrow().addr == addr {
                    return f.clone();
                }
            }
        }
        let code_len = self.code.bytes.len() as i64;
        let f = Rc::new(RefCell::new(Function::new(addr, addr, code_len + 1, &format!("sub_{:x}", addr as u64))));
        match &mut self.functions {
            Some(fs) => fs.push(f.clone()),
            None => self.functions = Some(vec![f.clone()]),
        }
        f
    }

    pub fn add_argument_dummy_var(&mut self, func: &FuncRef, num: i32) -> bool {
        let var_addr = 12 + (num as i64) * 4;
        let faddr = func.borrow().addr;
        if self.lookup_variable(faddr, var_addr, Scope::Local).is_some() {
            return false;
        }
        let (cs, ce) = {
            let fb = func.borrow();
            (fb.code_start, fb.code_end)
        };
        let var = Variable::new(var_addr, 0, None, cs, ce, VariableType::Normal, Scope::Local, &format!("_arg{}", num), None);
        self.variables.push(var);
        true
    }

    pub fn build_argument_info(&self, func: &FuncRef, arg_num: i32) -> Option<Argument> {
        let arg_offset = 12 + 4 * (arg_num as i64);
        let faddr = func.borrow().addr;
        let var = self.lookup_variable(faddr, arg_offset, Scope::Local)?;
        let vb = var.borrow();
        Some(Argument::new(vb.vtype, &vb.name, vb.tag_id as i32, vb.tag.clone(), vb.dims.clone()))
    }

    pub fn add_global(&mut self, addr: i64) {
        if self.lookup_global(addr).is_some() {
            return;
        }
        for var in &self.variables {
            let vb = var.borrow();
            if addr == vb.addr && vb.scope == Scope::Static {
                return;
            }
        }
        let code_len = self.code.bytes.len() as i64;
        let var = Variable::new(addr, 0, None, 0, code_len, VariableType::Normal, Scope::Global, &format!("g_var{:x}", addr as u64), None);
        match &mut self.globals {
            Some(gs) => gs.push(var),
            None => self.globals = Some(vec![var]),
        }
    }

    pub fn find_tag_by_id(&self, tag_id: i64) -> Option<TagRef> {
        if let Some(tags) = &self.tags {
            for t in tags {
                if t.tag_id == tag_id {
                    return Some(t.clone());
                }
            }
        }
        None
    }

    pub fn find_tag_by_name(&self, name: &str) -> Option<TagRef> {
        if let Some(tags) = &self.tags {
            for t in tags {
                if t.name == name {
                    return Some(t.clone());
                }
            }
        }
        None
    }

    pub fn find_or_create_tag(&mut self, name: &str) -> TagRef {
        let last_id = match &self.tags {
            Some(tags) if !tags.is_empty() => tags[tags.len() - 1].tag_id,
            _ => -1,
        };
        self.add_tag(name, last_id + 1)
    }

    pub fn add_tag(&mut self, name: &str, tag_id: i64) -> TagRef {
        if let Some(t) = self.find_tag_by_name(name) {
            return t;
        }
        if let Some(t) = self.find_tag_by_id(tag_id) {
            return t;
        }
        let tag = Tag::new(name, tag_id);
        match &mut self.tags {
            Some(tags) => tags.push(tag.clone()),
            None => self.tags = Some(vec![tag.clone()]),
        }
        tag
    }

    pub fn string_from_data(&self, address: i64) -> String {
        match &self.kind {
            FileKind::Amxx { .. } => amx_read_string(self.dat(), address),
            _ => read_string(self.dat(), address),
        }
    }

    pub fn string_from_data_max(&self, address: i64, maxread: i32) -> String {
        match &self.kind {
            FileKind::Amxx { .. } => amx_read_string_ex(self.dat(), address, maxread as i64),
            _ => read_string_ex(self.dat(), address, maxread as i64),
        }
    }

    pub fn int32_from_data(&self, address: i64) -> i32 {
        if address < 0 || (self.dat().len() as i64) <= address {
            panic!("null");
        }
        to_int32(self.dat(), address as usize)
    }

    pub fn float_from_data(&self, address: i64) -> f32 {
        to_single(self.dat(), address as usize)
    }

    pub fn pass_arg_count_as_size(&self) -> bool {
        matches!(self.kind, FileKind::Amxx { .. })
    }

    pub fn lookup_automation(&self, state_addr: i64) -> Option<&Automation> {
        if let FileKind::Amxx { automations: Some(autos), .. } = &self.kind {
            for a in autos {
                if a.address == state_addr {
                    return Some(a);
                }
            }
        }
        None
    }

    pub fn lookup_state(&self, state_id: i16, automation_id: i16) -> Option<String> {
        if let FileKind::Amxx { states: Some(states), .. } = &self.kind {
            for s in states {
                if s.automation_id == automation_id && s.state_id == state_id {
                    return Some(s.name.clone());
                }
            }
        }
        None
    }

    pub fn get_rtti_data(&self) -> Option<&[u8]> {
        if let FileKind::SourcePawn { rtti_data, .. } = &self.kind {
            rtti_data.as_deref()
        } else {
            None
        }
    }

    pub fn get_enum_name(&self, index: usize) -> String {
        if let FileKind::SourcePawn { enums: Some(enums), .. } = &self.kind {
            if index < enums.len() {
                return enums[index].clone();
            }
        }
        String::new()
    }

    pub fn get_rtti_name(&self, flag: u8, index: usize) -> String {
        let list = match &self.kind {
            FileKind::SourcePawn { typedefs, typesets, classdefs, enumstructs, enums, .. } => match flag {
                crate::types::TypeFlag::ENUM => enums.as_ref(),
                crate::types::TypeFlag::TYPEDEF => typedefs.as_ref(),
                crate::types::TypeFlag::TYPESET => typesets.as_ref(),
                crate::types::TypeFlag::CLASSDEF => classdefs.as_ref(),
                crate::types::TypeFlag::ENUM_STRUCT => enumstructs.as_ref(),
                _ => None,
            },
            _ => None,
        };
        if let Some(names) = list {
            if index < names.len() {
                return names[index].clone();
            }
        }
        String::new()
    }

    fn rtti_name_list(&self, flag: u8) -> Vec<String> {
        let list = match &self.kind {
            FileKind::SourcePawn { typedefs, typesets, classdefs, enumstructs, enums, .. } => match flag {
                crate::types::TypeFlag::ENUM => enums.as_ref(),
                crate::types::TypeFlag::TYPEDEF => typedefs.as_ref(),
                crate::types::TypeFlag::TYPESET => typesets.as_ref(),
                crate::types::TypeFlag::CLASSDEF => classdefs.as_ref(),
                crate::types::TypeFlag::ENUM_STRUCT => enumstructs.as_ref(),
                _ => None,
            },
            _ => None,
        };
        list.cloned().unwrap_or_default()
    }

    pub fn rtti_enum_names(&self) -> Vec<String> {
        self.rtti_name_list(crate::types::TypeFlag::ENUM)
    }
    pub fn rtti_typedef_names(&self) -> Vec<String> {
        self.rtti_name_list(crate::types::TypeFlag::TYPEDEF)
    }
    pub fn rtti_typeset_names(&self) -> Vec<String> {
        self.rtti_name_list(crate::types::TypeFlag::TYPESET)
    }
    pub fn rtti_classdef_names(&self) -> Vec<String> {
        self.rtti_name_list(crate::types::TypeFlag::CLASSDEF)
    }
    pub fn rtti_enumstruct_names(&self) -> Vec<String> {
        self.rtti_name_list(crate::types::TypeFlag::ENUM_STRUCT)
    }

    pub fn is_maybe_string(&self, mut address: i64) -> bool {
        if !self.is_valid_data_address(address) {
            return false;
        }
        match &self.kind {
            FileKind::SourcePawn { string_ranges, .. } => {
                for range in string_ranges {
                    if address >= range.start && address < range.end {
                        return false;
                    }
                }
                if address > 0 && self.data.bytes[(address - 1) as usize] != 0 {
                    return false;
                }
                let mut len = 0;
                while address < self.data.bytes.len() as i64 {
                    let cell = self.data.bytes[address as usize] as i8;
                    if cell == 0 {
                        break;
                    }
                    if !is_valid_code_point(cell as i32) {
                        return false;
                    }
                    address += 1;
                    len += 1;
                }
                len > 0
            }
            _ => {
                if address >= 4 {
                    let cell = to_int32(self.dat(), (address - 4) as usize);
                    if cell > 0 && is_valid_code_point(cell) {
                        return false;
                    }
                }
                let mut len = 0;
                while address < self.dat().len() as i64 {
                    let cell = to_int32(self.dat(), address as usize);
                    if cell == 0 {
                        break;
                    }
                    if !is_valid_code_point(cell) {
                        return false;
                    }
                    address += 4;
                    len += 1;
                }
                len > 1
            }
        }
    }
}

fn find_duplicate_function(name: &str, new_rc: &FuncRef, funcs: &mut Vec<FuncRef>) -> Result<(), String> {
    let mut existing: Option<usize> = None;
    for (idx, f) in funcs.iter().enumerate() {
        let fb = f.borrow();
        let fname = fb.sig.name.clone();
        if fname == name {
            existing = Some(idx);
            break;
        }
        if fname.ends_with(name) && matches_dotted_address_name(&fname) {
            existing = Some(idx);
            break;
        }
        if let (Some(pm), Some(sm)) = (match_public_operator(&fname), match_symbols_operator(name)) {
            if pm.1 == sm {
                existing = Some(idx);
                break;
            }
        }
    }
    if let Some(idx) = existing {
        let (addr, cs, existing_addr) = {
            let nb = new_rc.borrow();
            let eb = funcs[idx].borrow();
            (nb.addr, nb.code_start, eb.addr)
        };
        let existing_cs = funcs[idx].borrow().code_start;
        if existing_addr != addr || existing_cs != cs {
            return Err(format!(
                "// Duplicate information for symbol \"{}\" at {:x} with different addresses. Keeping the existing at {:x}.\n",
                name, addr as u64, existing_addr as u64
            ));
        }
        funcs.remove(idx);
    }
    Ok(())
}

fn parse_sourcepawn(binary_in: Vec<u8>) -> Result<PawnFile, String> {
    let mut file = PawnFile::new_empty();
    let mut binary = binary_in;
    let mut reader = Reader::new(&binary);
    let magic = reader.read_u32() as i64;
    if magic != 0x53504646 {
        return Err("bad magic - not SourcePawn file".to_string());
    }
    let version = reader.read_i16() as i64;
    let compression_raw = reader.read_u8();
    let compression = compression_raw; // 0 = None, 1 = Gzip
    let disksize = reader.read_u32() as i32;
    let imagesize = reader.read_u32() as i32;
    let sections_count = reader.read_u8() as i32;
    let stringtab = reader.read_u32() as i32;
    let dataoffs = reader.read_u32() as i32;

    let mut sections = SectionMap::new();

    let known_sections_arr: [&str; 9] = [
        ".code", ".data", ".publics", ".pubvars", ".natives", ".names", ".dbg.files", ".dbg.lines", ".dbg.info",
    ];
    let legacy_arr: [&str; 4] = [".tags", ".dbg.natives", ".dbg.strings", ".dbg.symbols"];
    let rtti_arr: [&str; 13] = [
        "rtti.data", "rtti.classdefs", "rtti.enums", "rtti.enumstructs", "rtti.enumstruct_fields", "rtti.fields",
        "rtti.methods", "rtti.natives", "rtti.typedefs", "rtti.typesets", ".dbg.locals", ".dbg.methods",
        ".dbg.globals",
    ];
    let mut known: Vec<String> = Vec::new();
    for s in known_sections_arr.iter().chain(legacy_arr.iter()).chain(rtti_arr.iter()) {
        if !known.iter().any(|k| k == s) {
            known.push((*s).to_string());
        }
    }

    let mut first_data: i32 = 0;
    let mut previous_section: Option<Section> = None;
    let mut previous_unknown = false;
    let mut unknown_sections: Vec<Section> = Vec::new();

    for i in 0..sections_count {
        let mut name_offset = reader.read_u32() as i32;
        let dataoffs_sec = reader.read_u32() as i32;
        if i == 0 {
            first_data = dataoffs_sec;
        }
        let size = reader.read_u32() as i32;
        let name: String;
        if i == sections_count - 1 {
            let start = stringtab + name_offset;
            name = read_string_ex(&binary, start as i64, (first_data - start - 2) as i64);
        } else {
            name = read_string(&binary, (stringtab + name_offset) as i64);
        }

        if previous_unknown {
            let mut recovered_name = String::new();
            if let Some(prev) = &previous_section {
                let mut offset = stringtab + prev.nameoffs;
                while offset < binary.len() as i32 && (offset - stringtab) < (name_offset - 1) {
                    if binary[offset as usize] == 0 {
                        recovered_name.push('_');
                    } else {
                        recovered_name.push_str(&String::from_utf8_lossy(&binary[offset as usize..offset as usize + 1]));
                    }
                    offset += 1;
                }
                if recovered_name != prev.name {
                    eprintln!("// Recovered name of previous section as \"{}\".", recovered_name);
                }
                if let Some(p) = &mut previous_section {
                    p.name = recovered_name.clone();
                    if let Some(last) = unknown_sections.last_mut() {
                        last.name = recovered_name.clone();
                    }
                }
            }
        }

        if known.iter().any(|k| *k == name) {
            previous_unknown = false;
            known.retain(|k| *k != name);
        } else {
            previous_unknown = true;
            eprintln!("// Unknown section \"{}\".", name);
            if let Some(prev) = &previous_section {
                let expected = prev.nameoffs + prev.name.chars().count() as i32 + 1;
                if name_offset != expected {
                    eprintln!(
                        "// Expected name to start at {}, but says it starts at {}. Correcting..",
                        expected, name_offset
                    );
                    name_offset = expected;
                }
            }
        }

        if let Some(prev) = &mut previous_section {
            let next_data_offs = prev.dataoffs + prev.size;
            if dataoffs_sec != next_data_offs {
                eprintln!("// Bad section size for section {}. Trying to repair.", prev.name);
                prev.size = dataoffs_sec - prev.dataoffs;
                let updated = prev.clone();
                if previous_unknown {
                    if let Some(last) = unknown_sections.last_mut() {
                        *last = updated;
                    }
                } else {
                    sections.put(prev.name.clone(), updated);
                }
            }
        }

        previous_section = Some(Section { nameoffs: name_offset, dataoffs: dataoffs_sec, size, name });
        if previous_unknown {
            unknown_sections.push(previous_section.clone().unwrap());
        } else {
            let s = previous_section.clone().unwrap();
            sections.put(s.name.clone(), s);
        }
    }

    if sections.contains_key("rtti.data") {
        for l in legacy_arr.iter() {
            known.retain(|k| k != l);
        }
    } else {
        for r in rtti_arr.iter() {
            known.retain(|k| k != r);
        }
    }

    for section_name in known.iter() {
        if (version != 0x0101 || section_name != ".dbg.natives") && !section_name.starts_with("rtti.") {
            eprintln!("// Missing section \"{}\".", section_name);
        }
    }

    if known.len() == unknown_sections.len() {
        while !known.is_empty() && !unknown_sections.is_empty() {
            let mut highest_similarity: f32 = -1.0;
            let mut best_matching_name: Option<String> = None;
            let mut best_matching_section: Option<usize> = None;
            for missing in known.iter() {
                for (ui, unknown) in unknown_sections.iter().enumerate() {
                    let sim = similarity(missing, &unknown.name);
                    if sim > highest_similarity {
                        highest_similarity = sim;
                        best_matching_name = Some(missing.clone());
                        best_matching_section = Some(ui);
                    }
                }
            }
            if highest_similarity < 0.3 {
                eprintln!("// Can't find good similarity between sections (only coefficient of {:.6}).", highest_similarity);
                break;
            }
            let bmn = best_matching_name.unwrap();
            let bui = best_matching_section.unwrap();
            eprintln!(
                "// Section \"{}\" is probably ({:.6}) missing section \"{}\".",
                unknown_sections[bui].name, highest_similarity, bmn
            );
            known.retain(|k| *k != bmn);
            let mut sec = unknown_sections.remove(bui);
            sec.name = bmn.clone();
            sections.put(bmn, sec);
        }
    }

    let debug_unpacked = version == 0x0101 && !sections.contains_key(".dbg.natives");

    let debug_strings_section = if let Some(s) = sections.get(".dbg.strings") {
        Some(s.clone())
    } else {
        sections.get(".names").cloned()
    };

    match compression {
        0 => {}
        1 => {
            let mut bits = vec![0u8; imagesize as usize];
            for i in 0..dataoffs as usize {
                bits[i] = binary[i];
            }
            let uncompressed_size = (imagesize - dataoffs) as usize;
            let compressed_size = (disksize - dataoffs) as usize;
            let start = (dataoffs + 2) as usize;
            let end = start + compressed_size.saturating_sub(2);
            let input = if end <= binary.len() { &binary[start..end] } else { &binary[start.min(binary.len())..] };
            let (inflated, actually) = inflate_raw(input, uncompressed_size);
            if actually != uncompressed_size {
                eprintln!(
                    "uncompressed size mismatch, bad file? expected {}, got {}",
                    uncompressed_size, actually
                );
            }
            let start_out = dataoffs as usize;
            for (i, b) in inflated.iter().enumerate() {
                if start_out + i < bits.len() {
                    bits[start_out + i] = *b;
                }
            }
            binary = bits;
        }
        _ => return Err("unknown compression".to_string()),
    }

    if let Some(sc) = sections.get(".code").cloned() {
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let codesize = br.read_u32() as usize;
        let cellsize = br.read_byte();
        let codeversion = br.read_byte();
        let flags = br.read_i16() as i32;
        let main = br.read_u32() as i64;
        let codeoffs = br.read_u32() as usize;
        let start = sc.dataoffs as usize + codeoffs;
        let code_bytes = slice_bytes(&binary, start, codesize);
        file.code = Code { bytes: code_bytes, cellsize, flags, main, version: codeversion as i32 };
    }

    if let Some(sc) = sections.get(".data").cloned() {
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let datasize = br.read_u32() as usize;
        let memsize = br.read_u32() as i32;
        let dataoffs_d = br.read_u32() as usize;
        let start = sc.dataoffs as usize + dataoffs_d;
        let data_bytes = slice_bytes(&binary, start, datasize);
        file.data = Data { bytes: data_bytes, memory: memsize };
    }

    if let Some(sc) = sections.get(".publics").cloned() {
        let names = sections.get(".names").cloned().ok_or("no .names section")?;
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let num_publics = sc.size / 8;
        let mut publics = Vec::new();
        let mut functions = Vec::new();
        for _ in 0..num_publics {
            let address = br.read_u32() as i64;
            let name_offset = br.read_u32() as i64;
            let name = read_string(&binary, (names.dataoffs as i64) + name_offset);
            publics.push(Public { name: name.clone(), address });
            functions.push(Rc::new(RefCell::new(Function::new(address, address, file.code.bytes.len() as i64 + 1, &name))));
        }
        file.publics = Some(publics);
        file.functions = Some(functions);
    }

    if let Some(sc) = sections.get(".pubvars").cloned() {
        let names = sections.get(".names").cloned().ok_or("no .names section")?;
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let num_pubvars = sc.size / 8;
        let mut pubvars = Vec::new();
        let mut globals = Vec::new();
        for _ in 0..num_pubvars {
            let address = br.read_u32() as i64;
            let name_offset = br.read_u32() as i64;
            let name = read_string(&binary, (names.dataoffs as i64) + name_offset);
            pubvars.push(PubVar { name: name.clone(), address });
            globals.push(Variable::new(
                address,
                0,
                None,
                0,
                file.code.bytes.len() as i64,
                VariableType::Normal,
                Scope::Global,
                &name,
                None,
            ));
        }
        file.pubvars = Some(pubvars);
        file.globals = Some(globals);
        // collectStructStringRanges
        if let Some(pvs) = file.pubvars.clone() {
            let mut ranges: Vec<AddressRange> = Vec::new();
            for pv in &pvs {
                if pv.name == "myinfo" {
                    let name_offset = file.int32_from_data(pv.address + 0) as i64;
                    let url_offset = file.int32_from_data(pv.address + 16) as i64;
                    let url = file.string_from_data(url_offset);
                    ranges.push(AddressRange { start: name_offset, end: url_offset + url.chars().count() as i64 });
                    ranges.push(AddressRange { start: pv.address, end: pv.address + 20 });
                } else if pv.name.starts_with("__ext_") || pv.name.starts_with("__pl_") {
                    let name_offset = file.int32_from_data(pv.address + 0) as i64;
                    let file_offset = file.int32_from_data(pv.address + 4) as i64;
                    let f = file.string_from_data(file_offset);
                    ranges.push(AddressRange { start: name_offset, end: file_offset + f.chars().count() as i64 });
                    ranges.push(AddressRange { start: pv.address, end: pv.address + 16 });
                } else if pv.name.starts_with("__version") {
                    let filevers_offset = file.int32_from_data(pv.address + 4) as i64;
                    let time_offset = file.int32_from_data(pv.address + 12) as i64;
                    let time = file.string_from_data(time_offset);
                    ranges.push(AddressRange {
                        start: filevers_offset,
                        end: time_offset + time.chars().count() as i64,
                    });
                    ranges.push(AddressRange { start: pv.address, end: pv.address + 16 });
                }
            }
            file.kind = FileKind::SourcePawn {
                rtti_data: None,
                string_ranges: ranges,
                enums: None,
                typedefs: None,
                typesets: None,
                classdefs: None,
                enumstructs: None,
            };
        } else {
            file.kind = FileKind::SourcePawn {
                rtti_data: None,
                string_ranges: Vec::new(),
                enums: None,
                typedefs: None,
                typesets: None,
                classdefs: None,
                enumstructs: None,
            };
        }
    } else {
        file.kind = FileKind::SourcePawn {
            rtti_data: None,
            string_ranges: Vec::new(),
            enums: None,
            typedefs: None,
            typesets: None,
            classdefs: None,
            enumstructs: None,
        };
    }

    if let Some(sc) = sections.get(".natives").cloned() {
        let names = sections.get(".names").cloned().ok_or("no .names section")?;
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let num_natives = sc.size / 4;
        let mut natives = Vec::new();
        for i in 0..num_natives {
            let name_offset = br.read_u32() as i64;
            let name = read_string(&binary, (names.dataoffs as i64) + name_offset);
            natives.push(Rc::new(RefCell::new(Native::new(&name, i))));
        }
        file.natives = Some(natives);
    }

    if let Some(sc) = sections.get(".tags").cloned() {
        let names = sections.get(".names").cloned().ok_or("no .names section")?;
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let num_tags = sc.size / 8;
        let mut tags = Vec::new();
        for _ in 0..num_tags {
            let tag_id = br.read_u32() as i64;
            let name_offset = br.read_u32() as i64;
            let name = read_string(&binary, (names.dataoffs as i64) + name_offset);
            tags.push(Tag::new(&name, tag_id));
        }
        file.tags = Some(tags);
    }

    if let Some(sc) = sections.get(".dbg.info").cloned() {
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        file.debug_header.num_files = br.read_u32() as i32;
        file.debug_header.num_lines = br.read_u32() as i32;
        file.debug_header.num_syms = br.read_u32() as i32;
    }

    if sections.contains_key(".dbg.files") && file.debug_header.num_files > 0 {
        let sc = sections.get(".dbg.files").cloned().unwrap();
        let dss = debug_strings_section.clone().ok_or("no debug strings section")?;
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let mut files = Vec::new();
        for _ in 0..file.debug_header.num_files {
            let address = br.read_u32() as i64;
            let name_offset = br.read_u32() as i64;
            let name = read_string(&binary, dss.dataoffs as i64 + name_offset);
            files.push(DebugFile { address, name });
        }
        file.debug_files = Some(files);
    }

    if sections.contains_key(".dbg.lines") && file.debug_header.num_lines > 0 {
        let sc = sections.get(".dbg.lines").cloned().unwrap();
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let mut lines = Vec::new();
        for _ in 0..file.debug_header.num_lines {
            let address = br.read_u32() as i64;
            let line = br.read_u32() as i32;
            lines.push(DebugLine { address, line });
        }
        file.debug_lines = Some(lines);
    }

    if sections.contains_key(".dbg.symbols") && file.debug_header.num_syms > 0 {
        let sc = sections.get(".dbg.symbols").cloned().unwrap();
        let dss = debug_strings_section.clone().ok_or("no debug strings section")?;
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let mut locals: Vec<VarRef> = Vec::new();
        let mut globals: Vec<VarRef> = file.globals.clone().unwrap_or_default();
        let mut functions: Vec<FuncRef> = file.functions.clone().unwrap_or_default();
        let tags_len = file.tags.as_ref().map(|t| t.len()).unwrap_or(0);

        for i in 0..file.debug_header.num_syms {
            let addr = br.read_i32() as i64;
            let tagid = br.read_i16() as i32;
            if debug_unpacked {
                br.skip(2);
            }
            let codestart = br.read_u32() as i64;
            let codeend = br.read_u32() as i64;
            let ident = br.read_byte();
            let vclass_byte = br.read_byte();
            let vclass = if vclass_byte >= 0 && (vclass_byte as usize) < 3 {
                match vclass_byte {
                    0 => Scope::Global,
                    1 => Scope::Local,
                    _ => Scope::Static,
                }
            } else {
                Scope::Local
            };
            let dimcount = br.read_i16() as i32;
            let name_offset = br.read_u32() as i64;
            let mut name = String::new();
            if (dss.size as i64) > name_offset {
                name = read_string(&binary, dss.dataoffs as i64 + name_offset);
            }

            if addr == 0
                || codeend == 0
                || tagid < 0
                || ident < 0
                || vclass_byte < 0
                || vclass_byte >= 3
                || dimcount < 0
                || dimcount > 4
                || name_offset >= dss.size as i64
            {
                eprintln!("// Error reading .dbg.symbols section. Symbol {} has invalid properties.", i);
                break;
            }

            if ident == 9 {
                let tag = if tags_len == 0 || (tagid as usize) >= tags_len {
                    None
                } else {
                    file.tags.as_ref().map(|t| t[tagid as usize].clone())
                };
                if addr != codestart {
                    eprintln!(
                        "// Error reading .dbg.symbols section. Function {} ({}) has mismatching address and codestart properties ({:x} != {:x}).",
                        i, name, addr as u64, codestart as u64
                    );
                    break;
                }
                let func = Rc::new(RefCell::new(Function::new_with_tag(addr, codestart, codeend, &name, tag)));
                if let Err(e) = find_duplicate_function(&name, &func, &mut functions) {
                    eprintln!("{}", e);
                    break;
                }
                functions.push(func);
            } else {
                let vtype = from_ident(ident);
                let mut dims: Option<Vec<Dimension>> = None;
                if dimcount > 0 {
                    let mut dv = Vec::new();
                    for _ in 0..dimcount {
                        if debug_unpacked {
                            br.skip(2);
                        }
                        let dim_tagid = br.read_u16() as i32;
                        let dim_tag = if tags_len == 0 || (dim_tagid as usize) >= tags_len {
                            None
                        } else {
                            file.tags.as_ref().map(|t| t[dim_tagid as usize].clone())
                        };
                        let size = br.read_u32() as i32;
                        dv.push(Dimension::new(dim_tagid, dim_tag, size));
                    }
                    dims = Some(dv);
                }
                let tag = if tagid < 0 || (tagid as usize) >= tags_len {
                    None
                } else {
                    file.tags.as_ref().map(|t| t[tagid as usize].clone())
                };
                let var = Variable::new(addr, tagid, tag, codestart, codeend, vtype, vclass, &name, dims);
                if vclass == Scope::Global {
                    let mut existing_idx: Option<usize> = None;
                    for (gi, glob) in globals.iter().enumerate() {
                        if name == glob.borrow().name {
                            existing_idx = Some(gi);
                            break;
                        }
                    }
                    if let Some(gi) = existing_idx {
                        let existing_addr = globals[gi].borrow().addr;
                        if existing_addr != addr {
                            eprintln!(
                                "// Error reading .dbg.symbols section. Duplicate information for symbol \"{}\" with differing address {:x} from already known address {:x}.",
                                name, addr as u64, existing_addr as u64
                            );
                            break;
                        }
                        globals.remove(gi);
                    }
                    globals.push(var);
                } else {
                    locals.push(var);
                }
            }
        }

        // Fill in public functions and variables, if they're missing from .dbg.symbols
        let publics = file.publics.clone().unwrap_or_default();
        'public_loop: for pubf in publics.iter() {
            for func in functions.iter() {
                let fname = func.borrow().sig.name.clone();
                if pubf.name == fname {
                    continue 'public_loop;
                }
                if pubf.name.ends_with(&fname) && matches_dotted_address_name(&pubf.name) {
                    continue 'public_loop;
                }
            }
            let f = Rc::new(RefCell::new(Function::new(
                pubf.address,
                pubf.address,
                file.code.bytes.len() as i64 + 1,
                &pubf.name,
            )));
            functions.push(f);
        }

        let pubvars = file.pubvars.clone().unwrap_or_default();
        'public_vars: for pubv in pubvars.iter() {
            for var in globals.iter() {
                if pubv.name == var.borrow().name {
                    continue 'public_vars;
                }
            }
            let var = Variable::new(
                pubv.address,
                0,
                None,
                pubv.address,
                file.code.bytes.len() as i64,
                VariableType::Normal,
                Scope::Global,
                &pubv.name,
                None,
            );
            globals.push(var);
        }

        globals.sort_by(|a, b| ((a.borrow().addr - b.borrow().addr) as i32).cmp(&0));
        functions.sort_by(|a, b| ((a.borrow().addr - b.borrow().addr) as i32).cmp(&0));

        file.variables = locals;
        file.globals = Some(globals);
        file.functions = Some(functions);

        let funcs_snapshot = file.functions.clone().unwrap();
        for fun in funcs_snapshot.iter() {
            let mut arg_num = 0;
            let mut args: Vec<Argument> = Vec::new();
            loop {
                match file.build_argument_info(fun, arg_num) {
                    Some(a) => {
                        args.push(a);
                        arg_num += 1;
                    }
                    None => break,
                }
            }
            fun.borrow_mut().sig.args = Some(args);
        }
    }

    if sections.contains_key(".dbg.natives") && sections.get(".dbg.natives").map(|s| s.size).unwrap_or(0) > 0 {
        let sc = sections.get(".dbg.natives").cloned().unwrap();
        let dss = debug_strings_section.clone().ok_or("no debug strings section")?;
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let nentries = br.read_u32() as i32;
        let tags_len = file.tags.as_ref().map(|t| t.len()).unwrap_or(0);
        let natives_len = file.natives.as_ref().map(|n| n.len()).unwrap_or(0);
        'native_loop: for i in 0..nentries {
            let index = br.read_u32() as i32;
            let name_offset = br.read_u32() as i64;
            let mut name = String::new();
            if (dss.size as i64) > name_offset {
                name = read_string(&binary, dss.dataoffs as i64 + name_offset);
            }
            let tagid = br.read_i16() as i32;
            let nargs = br.read_i16() as i32;
            if tagid < 0 || nargs < 0 || nargs > 32 || name_offset >= dss.size as i64 {
                eprintln!("// Error reading .dbg.natives section. Entry {} has invalid properties.", i);
                break;
            }
            let tag = if (tagid as usize) >= tags_len {
                None
            } else {
                file.tags.as_ref().map(|t| t[tagid as usize].clone())
            };
            let mut args: Vec<Argument> = Vec::new();
            for arg in 0..nargs {
                let ident = br.read_byte();
                let arg_tagid = br.read_i16() as i32;
                let dimcount = br.read_i16() as i32;
                let arg_name_offset = br.read_u32() as i64;
                let mut arg_name = String::new();
                if (dss.size as i64) > arg_name_offset {
                    arg_name = read_string(&binary, dss.dataoffs as i64 + arg_name_offset);
                }
                if arg_tagid < 0 || ident < 0 || dimcount < 0 || dimcount > 4 || arg_name_offset >= dss.size as i64 {
                    eprintln!(
                        "// Error reading .dbg.natives section. Argument {} of entry {} has invalid properties.",
                        arg, i
                    );
                    break 'native_loop;
                }
                let arg_tag = if (arg_tagid as usize) >= tags_len {
                    None
                } else {
                    file.tags.as_ref().map(|t| t[arg_tagid as usize].clone())
                };
                let vtype = from_ident(ident);
                let mut dims: Option<Vec<Dimension>> = None;
                if dimcount > 0 {
                    let mut dv = Vec::new();
                    for _ in 0..dimcount {
                        let dim_tagid = br.read_u16() as i32;
                        let dim_tag = if (dim_tagid as usize) >= tags_len {
                            None
                        } else {
                            file.tags.as_ref().map(|t| t[dim_tagid as usize].clone())
                        };
                        let size = br.read_u32() as i32;
                        dv.push(Dimension::new(dim_tagid, dim_tag, size));
                    }
                    dims = Some(dv);
                }
                args.push(Argument::new(vtype, &arg_name, arg_tagid, arg_tag, dims));
            }

            if index < 0 || (index as usize) >= natives_len {
                continue;
            }
            let native_name = file.natives.as_ref().unwrap()[index as usize].borrow().sig.name.clone();
            if native_name != "@" && !name.is_empty() && name != native_name {
                eprintln!(
                    "// Error reading .dbg.natives section. Native {} has different names. (\"{}\" != \"{}\")",
                    index, native_name, name
                );
                break;
            }
            {
                let n = &file.natives.as_ref().unwrap()[index as usize];
                let mut nb = n.borrow_mut();
                nb.sig.tag_id = tagid as i64;
                nb.sig.tag = tag;
                nb.sig.args = Some(args);
            }
        }
    }

    // Parse RTTI sections.
    let names_offset = sections.get(".names").map(|s| s.dataoffs).unwrap_or(0);
    let mut rtti_data_bytes: Option<Vec<u8>> = None;
    if let Some(sc) = sections.get("rtti.data").cloned() {
        rtti_data_bytes = Some(slice_bytes(&binary, sc.dataoffs as usize, sc.size as usize));
    }

    if let Some(sc) = sections.get("rtti.enums").cloned() {
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let _rt_headersize = br.read_u32();
        let _rt_rowsize = br.read_u32();
        let rt_rowcount = br.read_u32() as usize;
        let mut enums = Vec::new();
        for _ in 0..rt_rowcount {
            let nameoffs = br.read_u32() as i64;
            br.skip(12);
            enums.push(read_string(&binary, names_offset as i64 + nameoffs));
        }
        if let FileKind::SourcePawn { enums: e, .. } = &mut file.kind {
            *e = Some(enums);
        }
    }

    let rtti_name_tables: [(&str, u8, usize); 4] = [
        ("rtti.typedefs", crate::types::TypeFlag::TYPEDEF, 0),
        ("rtti.typesets", crate::types::TypeFlag::TYPESET, 0),
        ("rtti.classdefs", crate::types::TypeFlag::CLASSDEF, 4),
        ("rtti.enumstructs", crate::types::TypeFlag::ENUM_STRUCT, 0),
    ];
    for (section_name, flag, name_field_offset) in rtti_name_tables {
        if let Some(sc) = sections.get(section_name).cloned() {
            let names = parse_rtti_name_table(&binary, &sc, names_offset as i64, name_field_offset)?;
            if let FileKind::SourcePawn { typedefs, typesets, classdefs, enumstructs, .. } = &mut file.kind {
                match flag {
                    crate::types::TypeFlag::TYPEDEF => *typedefs = Some(names),
                    crate::types::TypeFlag::TYPESET => *typesets = Some(names),
                    crate::types::TypeFlag::CLASSDEF => *classdefs = Some(names),
                    crate::types::TypeFlag::ENUM_STRUCT => *enumstructs = Some(names),
                    _ => {}
                }
            }
        }
    }

    if let Some(rtti_data) = rtti_data_bytes.clone() {
        if let Some(sc) = sections.get("rtti.typedefs").cloned() {
            let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
            let _hdr = br.read_u32();
            let rowsize = br.read_u32() as usize;
            let rowcount = br.read_u32() as usize;
            let mut defs: Vec<TypedefDef> = Vec::with_capacity(rowcount);
            for _ in 0..rowcount {
                let nameoffs = br.read_u32() as i64;
                let typeid = br.read_u32();
                let name = read_string(&binary, names_offset as i64 + nameoffs);
                let rtti_type = TypeBuilder::type_from_type_id(&rtti_data, typeid).ok();
                defs.push(TypedefDef { name, rtti_type });
                if rowsize > 8 {
                    br.skip(rowsize - 8);
                }
            }
            file.typedef_defs = defs;
        }
        if let Some(sc) = sections.get("rtti.typesets").cloned() {
            let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
            let _hdr = br.read_u32();
            let rowsize = br.read_u32() as usize;
            let rowcount = br.read_u32() as usize;
            let mut defs: Vec<TypesetDef> = Vec::with_capacity(rowcount);
            for _ in 0..rowcount {
                let nameoffs = br.read_u32() as i64;
                let signature = br.read_u32() as usize;
                let name = read_string(&binary, names_offset as i64 + nameoffs);
                let funcs = TypeBuilder::typeset_from_offset(&rtti_data, signature).unwrap_or_default();
                defs.push(TypesetDef { name, funcs });
                if rowsize > 8 {
                    br.skip(rowsize - 8);
                }
            }
            file.typeset_defs = defs;
        }
    }

    if let (Some(sc), Some(rtti_data)) = (
        sections.get("rtti.enumstruct_fields").cloned(),
        rtti_data_bytes.clone(),
    ) {
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let _hdr = br.read_u32();
        let _rowsize = br.read_u32();
        let rowcount = br.read_u32() as usize;
        let mut fields: Vec<EnumStructField> = Vec::with_capacity(rowcount);
        for _ in 0..rowcount {
            let nameoffs = br.read_u32() as i64;
            let typeid = br.read_u32();
            let offset = br.read_u32();
            let name = read_string(&binary, names_offset as i64 + nameoffs);
            let rtti_type = TypeBuilder::type_from_type_id(&rtti_data, typeid).ok();
            fields.push(EnumStructField { name, offset, rtti_type });
        }
        if let Some(sc) = sections.get("rtti.enumstructs").cloned() {
            let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
            let _hdr = br.read_u32();
            let _rowsize = br.read_u32();
            let rowcount = br.read_u32() as usize;
            let mut rows: Vec<(String, usize)> = Vec::with_capacity(rowcount);
            for _ in 0..rowcount {
                let nameoffs = br.read_u32() as i64;
                let field_start = br.read_u32() as usize;
                let _size = br.read_u32();
                let name = read_string(&binary, names_offset as i64 + nameoffs);
                rows.push((name, field_start));
            }
            let mut defs: Vec<EnumStructDef> = Vec::new();
            for i in 0..rows.len() {
                let start = rows[i].1.min(fields.len());
                let end = if i + 1 < rows.len() { rows[i + 1].1.min(fields.len()) } else { fields.len() };
                let mut fs: Vec<EnumStructField> = Vec::new();
                for j in start..end.max(start) {
                    if j < fields.len() {
                        fs.push(fields[j].clone());
                    }
                }
                defs.push(EnumStructDef { name: rows[i].0.clone(), fields: fs });
            }
            file.enumstruct_defs = defs;
        }
    }

    if let Some(sc) = sections.get("rtti.natives").cloned() {
        let rtti_data = rtti_data_bytes.clone().ok_or("no rtti.data section")?;
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let _rt_headersize = br.read_u32();
        let _rt_rowsize = br.read_u32();
        let rt_rowcount = br.read_u32() as usize;
        for i in 0..rt_rowcount {
            let nameoffs = br.read_u32() as i64;
            let signature_offs = br.read_u32() as usize;
            let name = read_string(&binary, names_offset as i64 + nameoffs);
            let ty = TypeBuilder::function_from_offset(&rtti_data, signature_offs)?;
            let mut args: Vec<Argument> = Vec::new();
            for (j, arg) in ty.arguments.iter().enumerate() {
                let mut dims: Vec<Dimension> = Vec::new();
                let mut array_type = arg.clone();
                while array_type.is_array_type() {
                    dims.insert(0, Dimension::from_size(array_type.get_data() as i32));
                    array_type = array_type.get_inner_type().ok_or("array without inner")?;
                }
                args.push(Argument::new_rtti(
                    arg.to_variable_type(),
                    &format!("_arg{}", j),
                    arg.clone(),
                    Some(dims),
                ));
            }
            let natives_vec = file.natives.as_ref().cloned().unwrap_or_default();
            if i < natives_vec.len() {
                let native_name = natives_vec[i].borrow().sig.name.clone();
                if !name.is_empty() && name != native_name {
                    eprintln!(
                        "// Error reading rtti.natives section. Native {} has different names. (\"{}\" != \"{}\")",
                        i, native_name, name
                    );
                }
                let mut nb = natives_vec[i].borrow_mut();
                nb.sig.rtti_type = Some(ty.clone());
                nb.sig.args = Some(args);
            }
        }
    }

    for section_name in [".dbg.globals", ".dbg.locals"] {
        if let Some(sc) = sections.get(section_name).cloned() {
            let rtti_data = rtti_data_bytes.clone().ok_or("no rtti.data section")?;
            let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
            let _rt_headersize = br.read_u32();
            let _rt_rowsize = br.read_u32();
            let rt_rowcount = br.read_u32() as usize;
            let mut locals: Vec<VarRef> = file.variables.clone();
            let mut globals: Vec<VarRef> = file.globals.clone().unwrap_or_default();
            let mut static_globals: Vec<VarRef> = file.static_globals.clone();
            for _ in 0..rt_rowcount {
                let address = br.read_i32();
                let scope_byte = br.read_byte();
                let scope = if scope_byte >= 0 && (scope_byte as usize) < 3 {
                    match scope_byte {
                        0 => Scope::Global,
                        1 => Scope::Local,
                        _ => Scope::Static,
                    }
                } else {
                    Scope::Local
                };
                let nameoffs = br.read_u32() as i64;
                let codestart = br.read_u32() as i64;
                let codeend = br.read_u32() as i64;
                let typeid = br.read_u32();
                let name = read_string(&binary, names_offset as i64 + nameoffs);
                let ty = TypeBuilder::type_from_type_id(&rtti_data, typeid)?;
                let mut dims: Vec<Dimension> = Vec::new();
                let mut array_type = ty.clone();
                while array_type.is_array_type() {
                    dims.insert(0, Dimension::from_size(array_type.get_data() as i32));
                    array_type = array_type.get_inner_type().ok_or("array without inner")?;
                }
                let var = Variable::new_rtti(
                    address as i64,
                    codestart,
                    codeend,
                    ty.to_variable_type(),
                    scope,
                    &name,
                    Some(dims),
                    Some(ty),
                );
                if scope != Scope::Global {
                    if section_name == ".dbg.globals" && scope == Scope::Static {
                        static_globals.push(var.clone());
                    }
                    locals.push(var);
                } else {
                    let mut existing_idx: Option<usize> = None;
                    for (gi, glob) in globals.iter().enumerate() {
                        if name == glob.borrow().name {
                            existing_idx = Some(gi);
                            break;
                        }
                    }
                    if let Some(gi) = existing_idx {
                        let existing_addr = globals[gi].borrow().addr;
                        if existing_addr != address as i64 {
                            eprintln!(
                                "// Duplicate information for symbol \"{}\" with different addresses. Keeping the existing at {:x}.",
                                name, existing_addr as u64
                            );
                            continue;
                        }
                        globals.remove(gi);
                    }
                    globals.push(var);
                }
            }
            globals.sort_by(|a, b| ((a.borrow().addr - b.borrow().addr) as i32).cmp(&0));
            static_globals.sort_by(|a, b| ((a.borrow().addr - b.borrow().addr) as i32).cmp(&0));
            file.variables = locals;
            file.globals = Some(globals);
            file.static_globals = static_globals;
        }
    }

    if let Some(sc) = sections.get("rtti.methods").cloned() {
        let rtti_data = rtti_data_bytes.clone().ok_or("no rtti.data section")?;
        let mut br = Reader::new_at(&binary[sc.dataoffs as usize..(sc.dataoffs + sc.size) as usize], 0);
        let _rt_headersize = br.read_u32();
        let _rt_rowsize = br.read_u32();
        let rt_rowcount = br.read_u32() as usize;
        let mut functions: Vec<FuncRef> = file.functions.clone().unwrap_or_default();
        for _ in 0..rt_rowcount {
            let nameoffs = br.read_u32() as i64;
            let pcode_start = br.read_u32() as i64;
            let pcode_end = br.read_u32() as i64;
            let signature_offs = br.read_u32() as usize;
            let name = read_string(&binary, names_offset as i64 + nameoffs);
            let ty = TypeBuilder::function_from_offset(&rtti_data, signature_offs)?;
            let func = Rc::new(RefCell::new(Function::new_with_rtti(pcode_start, pcode_start, pcode_end, &name, ty.clone())));
            if let Err(e) = find_duplicate_function(&name, &func, &mut functions) {
                eprintln!("{}", e);
                continue;
            }
            let mut args: Vec<Argument> = Vec::new();
            for (j, arg) in ty.arguments.iter().enumerate() {
                let mut dims: Vec<Dimension> = Vec::new();
                let mut array_type = arg.clone();
                while array_type.is_array_type() {
                    dims.insert(0, Dimension::from_size(array_type.get_data() as i32));
                    array_type = array_type.get_inner_type().ok_or("array without inner")?;
                }
                let var = insert_argument_var(&mut file, &func, j as i32, arg.clone(), dims);
                let vb = var.borrow();
                args.push(Argument::new_rtti(vb.vtype, &vb.name, arg.clone(), vb.dims.clone()));
            }
            func.borrow_mut().sig.args = Some(args);
            functions.push(func);
        }
        file.functions = Some(functions);
    }

    if let FileKind::SourcePawn { rtti_data, .. } = &mut file.kind {
        *rtti_data = rtti_data_bytes;
    }

    Ok(file)
}

fn insert_argument_var(file: &mut PawnFile, func: &FuncRef, arg_num: i32, ty: Rc<RttiType>, dims: Vec<Dimension>) -> VarRef {
    let var_addr = 12 + 4 * (arg_num as i64);
    let faddr = func.borrow().addr;
    if let Some(var) = file.lookup_variable(faddr, var_addr, Scope::Local) {
        if ty.is_by_ref {
            var.borrow_mut().update_by_ref();
        }
        return var;
    }
    let dimarray = if !dims.is_empty() { Some(dims) } else { None };
    let (cs, ce) = {
        let fb = func.borrow();
        (fb.code_start, fb.code_end)
    };
    let var = Variable::new_rtti(
        var_addr,
        cs,
        ce,
        ty.to_variable_type(),
        Scope::Local,
        &format!("_arg{}", arg_num),
        dimarray,
        Some(ty),
    );
    file.variables.push(var.clone());
    var
}

fn parse_amxx(binary_in: Vec<u8>) -> Result<PawnFile, String> {
    let mut file = PawnFile::new_empty();
    let mut binary = binary_in;
    let mut reader = Reader::new(&binary);
    let magic = reader.read_u32() as i64;

    if magic == 0x414D5842 {
        let mut table_entry: Option<(i8, i32, i32)> = None;
        let num_plugins = reader.read_byte() as i32;
        let mut table_index: i32 = 0;
        while table_index < num_plugins {
            let cell_size = reader.read_byte();
            let orig_size = reader.read_i32();
            let offset = reader.read_i32();
            if cell_size == 4 {
                table_entry = Some((cell_size, orig_size, offset));
                break;
            }
            table_index += 1;
        }
        let (_, orig_size, offset) = table_entry.ok_or("could not find applicable cell size")?;
        let section_length: i32;
        if (table_index + 1) < num_plugins {
            let _cell_size2 = reader.read_byte();
            let _orig_size2 = reader.read_i32();
            let offset2 = reader.read_i32();
            section_length = offset2 - offset;
        } else {
            section_length = binary.len() as i32 - offset;
        }
        let input_start = offset as usize + 2;
        let input_end = (input_start + section_length as usize).min(binary.len());
        let input = &binary[input_start..input_end];
        let (bits, _) = inflate_raw(input, orig_size as usize);
        let mut out = vec![0u8; orig_size as usize];
        let n = bits.len().min(out.len());
        out[..n].copy_from_slice(&bits[..n]);
        binary = out;
    } else if magic == 0x414D5858 {
        let version = reader.read_u16() as i64;
        if version > 0x0300 {
            return Err("unexpected version".to_string());
        }
        let num_plugins = reader.read_byte();
        let mut ph: Option<(i8, i32, i32, i32, i32)> = None;
        for _ in 0..num_plugins {
            let cellsize = reader.read_byte();
            let disksize = reader.read_i32();
            let imagesize = reader.read_i32();
            let memsize = reader.read_i32();
            let offset = reader.read_i32();
            if cellsize == 4 {
                ph = Some((cellsize, disksize, imagesize, memsize, offset));
                break;
            }
        }
        let (_, disksize, imagesize, memsize, offset) = ph.ok_or("could not find applicable cell size")?;
        let buffer_size = if imagesize > memsize { imagesize + 1 } else { memsize + 1 };
        let input_start = offset as usize + 2;
        let input_end = (input_start + (disksize as usize).saturating_sub(2)).min(binary.len());
        let input = &binary[input_start..input_end];
        let (inflated, read) = inflate_raw(input, buffer_size as usize);
        if read != imagesize as usize {
            eprintln!("uncompressed size mismatch, bad file? expected {}, got {}", imagesize, read);
        }
        let mut bits = vec![0u8; buffer_size as usize];
        let n = inflated.len().min(bits.len());
        bits[..n].copy_from_slice(&inflated[..n]);
        binary = bits;
    } else {
        let amx_magic = reader.read_u16() as i64;
        if amx_magic != 0xE0F1 {
            return Err("unrecognized file".to_string());
        }
    }

    let mut r = Reader::new(&binary);
    let amx_size = r.read_i32();
    let amx_magic = r.read_u16();
    let file_version = r.read_byte();
    let _amx_version = r.read_byte();
    let amx_flags = r.read_i16() as i32;
    let amx_defsize = r.read_i16();
    let amx_cod = r.read_i32();
    let amx_dat = r.read_i32();
    let amx_hea = r.read_i32();
    let amx_stp = r.read_i32();
    let amx_cip = r.read_i32();
    let amx_publics = r.read_i32();
    let amx_natives = r.read_i32();
    let amx_libraries = r.read_i32();
    let amx_pubvars = r.read_i32();
    let amx_tags = r.read_i32();
    let amx_nametable = r.read_i32();
    let _ = (amx_stp, amx_cip);

    if amx_magic != 0xE0F1 {
        return Err(format!("unrecognized amx header {:x}", amx_magic));
    }
    if file_version < 6 || file_version > 8 {
        return Err("unrecognized amx version".to_string());
    }
    if amx_defsize != 8 {
        return Err("unrecognized header defsize".to_string());
    }

    if amx_publics > 0 {
        let count = (amx_natives - amx_publics) / 8;
        let mut publics = Vec::new();
        let mut functions = Vec::new();
        let mut rr = Reader::new_at(&binary[amx_publics as usize..(amx_publics + count * 8) as usize], 0);
        for _ in 0..count {
            let address = rr.read_u32() as i64;
            let nameoffset = rr.read_i32();
            let name = amx_read_name_bytes(&binary, nameoffset as i64);
            publics.push(Public { name: name.clone(), address });
            functions.push(Rc::new(RefCell::new(Function::new(address, address, 0, &name))));
        }
        file.publics = Some(publics);
        file.functions = Some(functions);
    }

    if (amx_flags & 0x4) == 0x4 {
        binary = decompress_compact_code(amx_size, amx_cod, &binary)?;
    }

    // .CODE
    let code_bytes = slice_bytes(&binary, amx_cod as usize, (amx_dat - amx_cod) as usize);
    file.code = Code { bytes: code_bytes, cellsize: 0, flags: 0, main: 0, version: 0 };
    let code_len = file.code.bytes.len() as i64;
    if let Some(fs) = &mut file.functions {
        for f in fs.iter() {
            f.borrow_mut().code_end = code_len + 1;
        }
    }

    // .DATA
    let data_bytes = slice_bytes(&binary, amx_dat as usize, (amx_hea - amx_dat) as usize);
    file.data = Data { bytes: data_bytes, memory: amx_hea - amx_dat };

    // .NATIVES
    if amx_natives > 0 {
        let count = (amx_libraries - amx_natives) / 8;
        let mut natives = Vec::new();
        let mut rr = Reader::new_at(&binary[amx_natives as usize..(amx_natives + count * 8) as usize], 0);
        for i in 0..count {
            let _addr = rr.read_u32();
            let nameoffset = rr.read_i32();
            let name = amx_read_name_bytes(&binary, nameoffset as i64);
            natives.push(Rc::new(RefCell::new(Native::new(&name, i))));
        }
        file.natives = Some(natives);
    }

    // .PUBVARS
    if amx_pubvars > 0 {
        let count = (amx_tags - amx_pubvars) / 8;
        let mut pubvars = Vec::new();
        let mut globals = Vec::new();
        let mut rr = Reader::new_at(&binary[amx_pubvars as usize..(amx_pubvars + count * 8) as usize], 0);
        for _ in 0..count {
            let address = rr.read_u32() as i64;
            let nameoffset = rr.read_i32();
            let name = amx_read_name_bytes(&binary, nameoffset as i64);
            pubvars.push(PubVar { name: name.clone(), address });
            globals.push(Variable::new(
                address,
                0,
                None,
                0,
                file.code.bytes.len() as i64,
                VariableType::Normal,
                Scope::Global,
                &name,
                None,
            ));
        }
        file.pubvars = Some(pubvars);
        file.globals = Some(globals.clone());
        file.kind = FileKind::Amxx {
            allvars: Some(globals),
            string_tag: None,
            automations: None,
            states: None,
        };
    } else {
        file.kind = FileKind::Amxx { allvars: None, string_tag: None, automations: None, states: None };
    }

    // Debug info.
    if file_version >= 8 && (amx_flags & 0x2) == 0x2 {
        const AMX_DBG_HDR_SIZE: usize = 22;
        let mut rr = Reader::new_at(&binary[amx_hea as usize..(amx_hea as usize + AMX_DBG_HDR_SIZE).min(binary.len())], 0);
        let dbg_size = rr.read_i32();
        let dbg_magic = rr.read_u16();
        let _dbg_file_version = rr.read_byte();
        let _dbg_amx_version = rr.read_byte();
        let _dbg_flags = rr.read_i16();
        let dbg_files_count = rr.read_i16();
        let dbg_lines_count = rr.read_i16();
        let dbg_symbols_count = rr.read_i16();
        let dbg_tags_count = rr.read_i16();
        let dbg_automatons_count = rr.read_i16();
        let dbg_states_count = rr.read_i16();
        if dbg_magic != 0xEFF1 {
            return Err("unrecognized debug magic".to_string());
        }
        let mut r2 = Reader::new_at(
            &binary[(amx_hea as usize + AMX_DBG_HDR_SIZE)..(amx_hea + dbg_size) as usize],
            0,
        );
        file.debug_header.num_files = dbg_files_count as i32;
        file.debug_header.num_lines = dbg_lines_count as i32;
        file.debug_header.num_syms = dbg_symbols_count as i32;

        let mut dfiles = Vec::new();
        for _ in 0..dbg_files_count {
            let offset = r2.read_u32() as i64;
            let name = amx_read_name_reader(&mut r2);
            dfiles.push(DebugFile { address: offset, name });
        }
        file.debug_files = Some(dfiles);

        let mut dlines = Vec::new();
        for _ in 0..dbg_lines_count {
            let offset = r2.read_u32() as i64;
            let lineno = r2.read_i32();
            dlines.push(DebugLine { address: offset, line: lineno });
        }
        file.debug_lines = Some(dlines);

        let mut functions: Vec<FuncRef> = file.functions.clone().unwrap_or_default();
        let mut globals: Vec<VarRef> = file.globals.clone().unwrap_or_default();
        let mut locals: Vec<VarRef> = Vec::new();
        let mut allvars: Vec<VarRef> = Vec::new();

        for _ in 0..dbg_symbols_count {
            let addr = r2.read_i32();
            let tagid = r2.read_u16();
            let codestart = r2.read_u32() as i64;
            let codeend = r2.read_u32() as i64;
            let ident = r2.read_byte();
            let vclass_byte = r2.read_byte();
            let vclass = if vclass_byte >= 0 && (vclass_byte as usize) < 3 {
                match vclass_byte {
                    0 => Scope::Global,
                    1 => Scope::Local,
                    _ => Scope::Static,
                }
            } else {
                Scope::Local
            };
            let dimcount = r2.read_i16() as i32;
            let name = amx_read_name_reader(&mut r2);

            if ident == 9 {
                let func = Rc::new(RefCell::new(Function::new_with_tag_id(addr as i64, codestart, codeend, &name, tagid as i64)));
                let mut existing_idx: Option<usize> = None;
                for (fi, other) in functions.iter().enumerate() {
                    if name == other.borrow().sig.name {
                        existing_idx = Some(fi);
                        break;
                    }
                }
                if let Some(fi) = existing_idx {
                    let (ea, ecs) = {
                        let ob = functions[fi].borrow();
                        (ob.addr, ob.code_start)
                    };
                    let (na, ncs) = {
                        let nb = func.borrow();
                        (nb.addr, nb.code_start)
                    };
                    if ea != na || ecs != ncs {
                        eprintln!(
                            "// Duplicate information for symbol \"{}\" at {:x} with different addresses. Keeping the existing at {:x}.",
                            name, na as u64, ea as u64
                        );
                    }
                    functions.remove(fi);
                }
                functions.push(func);
            } else {
                let vtype = from_ident(ident);
                let mut dims: Option<Vec<Dimension>> = None;
                if dimcount > 0 {
                    let mut dv = Vec::new();
                    for _ in 0..dimcount {
                        let tag_id = r2.read_i16() as i32;
                        let size = r2.read_i32();
                        dv.push(Dimension::new(tag_id, None, size));
                    }
                    dims = Some(dv);
                }
                let var = Variable::new(addr as i64, tagid, None, codestart, codeend, vtype, vclass, &name, dims);
                if vclass == Scope::Global {
                    let mut existing_idx: Option<usize> = None;
                    for (gi, glob) in globals.iter().enumerate() {
                        if name == glob.borrow().name {
                            existing_idx = Some(gi);
                            break;
                        }
                    }
                    if let Some(gi) = existing_idx {
                        let existing_addr = globals[gi].borrow().addr;
                        if existing_addr != addr as i64 {
                            eprintln!(
                                "// Error reading debug info. Duplicate information for symbol \"{}\" with differing address {:x} from already known address {:x}.",
                                name, addr as u32, existing_addr as u64
                            );
                            break;
                        }
                        globals.remove(gi);
                    }
                    globals.push(var);
                } else {
                    locals.push(var);
                }
            }
        }

        globals.sort_by(|a, b| ((a.borrow().addr - b.borrow().addr) as i32).cmp(&0));
        functions.sort_by(|a, b| ((a.borrow().addr - b.borrow().addr) as i32).cmp(&0));
        allvars.extend(locals.iter().cloned());
        allvars.extend(globals.iter().cloned());
        allvars.sort_by(|a, b| ((a.borrow().addr - b.borrow().addr) as i32).cmp(&0));

        file.variables = locals;
        file.globals = Some(globals);
        file.functions = Some(functions);

        let mut tags: Vec<TagRef> = Vec::new();
        for _ in 0..dbg_tags_count {
            let tag_id = r2.read_u16() as i64;
            let name = amx_read_name_reader(&mut r2);
            tags.push(Tag::new(&name, tag_id));
        }
        let mut automations = Vec::new();
        for _ in 0..dbg_automatons_count {
            let automation_id = r2.read_i16();
            let addr = r2.read_i32();
            let name = amx_read_name_reader(&mut r2);
            automations.push(Automation { automation_id, address: addr as i64, name });
        }
        let mut states = Vec::new();
        for _ in 0..dbg_states_count {
            let state_id = r2.read_i16();
            let automation_id = r2.read_i16();
            let name = amx_read_name_reader(&mut r2);
            states.push(State { state_id, automation_id, name });
        }
        let string_tag = Tag::new("String", 100500);
        tags.push(string_tag.clone());
        file.tags = Some(tags);
        file.kind = FileKind::Amxx {
            allvars: Some(allvars),
            string_tag: Some(string_tag.clone()),
            automations: Some(automations),
            states: Some(states),
        };

        // Update symbols.
        let tags_snapshot = file.tags.clone().unwrap();
        let find_tag = |tag_id: i64| -> Option<TagRef> {
            for t in tags_snapshot.iter() {
                if t.tag_id == tag_id {
                    return Some(t.clone());
                }
            }
            None
        };
        let funcs_snapshot = file.functions.clone().unwrap();
        for f in funcs_snapshot.iter() {
            let tid = f.borrow().sig.tag_id;
            let t = find_tag(tid);
            f.borrow_mut().sig.tag = t;
        }
        let find_tag_var = |tag_id: i64, var: &VarRef| -> Option<TagRef> {
            let tag = match find_tag(tag_id) {
                Some(t) => t,
                None => return None,
            };
            if tag.name != "_" {
                return Some(tag);
            }
            // findTagString
            let vb = var.borrow();
            if vb.scope == Scope::Local {
                return Some(tag);
            }
            let dims = match &vb.dims {
                Some(d) => d.clone(),
                None => return Some(tag),
            };
            if dims.len() == 1
                && (vb.vtype == VariableType::ArrayReference
                    || vb.vtype == VariableType::Array
                    || vb.vtype == VariableType::Reference)
            {
                let all = match &file.kind {
                    FileKind::Amxx { allvars: Some(a), .. } => a.clone(),
                    _ => Vec::new(),
                };
                let mut is_past = false;
                let mut size: i64 = 0;
                for av in all.items_len_helper(&all) {
                    let ab = av.borrow();
                    if Rc::ptr_eq(&av, var) {
                        is_past = true;
                        continue;
                    }
                    if is_past && ab.scope != Scope::Local {
                        size = ab.addr - vb.addr;
                        break;
                    }
                }
                if size <= 0 {
                    return Some(tag);
                }
                let end = (vb.addr + size - 4) as usize;
                if end + 4 > file.dat().len() || to_int32(file.dat(), end) != 0 {
                    return Some(tag);
                }
                let mut addr = vb.addr as usize;
                let mut ok = true;
                while addr < file.dat().len() && addr < end {
                    let cell = to_int32(file.dat(), addr);
                    if cell == 0 || !is_valid_code_point(cell) {
                        ok = false;
                        break;
                    }
                    addr += 4;
                }
                if !ok || addr != end {
                    return Some(tag);
                }
                return Some(string_tag.clone());
            }
            Some(tag)
        };
        // Oops: helper iteration below replaces the closure body's loop. Do it directly instead.
        let _ = find_tag_var;

        // Apply tags for variables/globals with inline logic matching findTagString.
        let allvars_snapshot = match &file.kind {
            FileKind::Amxx { allvars: Some(a), .. } => a.clone(),
            _ => Vec::new(),
        };
        let resolve_tag_var = |tag_id: i64, var: &VarRef, file: &PawnFile| -> Option<TagRef> {
            let tag = find_tag(tag_id)?;
            if tag.name != "_" {
                return Some(tag);
            }
            let vb = var.borrow();
            if vb.scope == Scope::Local {
                return Some(tag);
            }
            let dims = match &vb.dims {
                Some(d) => d.clone(),
                None => return Some(tag),
            };
            if dims.len() == 1
                && (vb.vtype == VariableType::ArrayReference
                    || vb.vtype == VariableType::Array
                    || vb.vtype == VariableType::Reference)
            {
                let mut is_past = false;
                let mut size: i64 = 0;
                for av in allvars_snapshot.iter() {
                    if Rc::ptr_eq(av, var) {
                        is_past = true;
                        continue;
                    }
                    let ab = av.borrow();
                    if is_past && ab.scope != Scope::Local {
                        size = ab.addr - vb.addr;
                        break;
                    }
                }
                if size <= 0 {
                    return Some(tag);
                }
                let end_i = vb.addr + size - 4;
                if end_i < 0 || end_i as usize + 4 > file.dat().len() {
                    return Some(tag);
                }
                let end = end_i as usize;
                if to_int32(file.dat(), end) != 0 {
                    return Some(tag);
                }
                let mut addr = vb.addr as usize;
                while addr < file.dat().len() && addr < end {
                    let cell = to_int32(file.dat(), addr);
                    if cell == 0 || !is_valid_code_point(cell) {
                        return Some(tag);
                    }
                    addr += 4;
                }
                if addr != end {
                    return Some(tag);
                }
                return Some(string_tag.clone());
            }
            Some(tag)
        };

        let vars_snapshot = file.variables.clone();
        for v in vars_snapshot.iter() {
            let tid = v.borrow().tag_id;
            let t = resolve_tag_var(tid, v, &file);
            v.borrow_mut().set_tag(t);
        }
        let globs_snapshot = file.globals.clone().unwrap_or_default();
        for v in globs_snapshot.iter() {
            let tid = v.borrow().tag_id;
            let t = resolve_tag_var(tid, v, &file);
            v.borrow_mut().set_tag(t);
        }

        let funcs_snapshot = file.functions.clone().unwrap();
        for fun in funcs_snapshot.iter() {
            let mut arg_num = 0;
            let mut args: Vec<Argument> = Vec::new();
            loop {
                match amxx_build_argument_info(&file, fun, arg_num, &string_tag) {
                    Some(a) => {
                        args.push(a);
                        arg_num += 1;
                    }
                    None => break,
                }
            }
            fun.borrow_mut().sig.args = Some(args);
        }
    } else if file_version == 7 {
        let count = (amx_nametable - amx_tags) / 8;
        let mut rr = Reader::new_at(&binary[amx_tags as usize..(amx_tags + count * 8) as usize], 0);
        let mut tags = Vec::new();
        for _ in 0..count {
            let tag_id = rr.read_u32() as i64;
            let nameoffset = rr.read_i32();
            let name = amx_read_name_bytes(&binary, nameoffset as i64);
            tags.push(Tag::new(&name, tag_id));
        }
        file.tags = Some(tags);
    }

    Ok(file)
}

trait AllItemsHelper {
    fn items_len_helper(&self, v: &[VarRef]) -> Vec<VarRef>;
}
impl AllItemsHelper for Vec<VarRef> {
    fn items_len_helper(&self, v: &[VarRef]) -> Vec<VarRef> {
        v.to_vec()
    }
}

fn amxx_build_argument_info(file: &PawnFile, func: &FuncRef, arg_num: i32, string_tag: &TagRef) -> Option<Argument> {
    let arg_offset = 12 + 4 * (arg_num as i64);
    let faddr = func.borrow().addr;
    let var = file.lookup_variable(faddr, arg_offset, Scope::Local)?;
    {
        let vb = var.borrow();
        // Java compares tag name via reference equality with "_" which is always false here.
        let _ = vb;
    }
    let vb = var.borrow();
    let tag_id = match &vb.tag {
        Some(t) => t.tag_id as i32,
        None => -1,
    };
    let _ = string_tag;
    Some(Argument::new(vb.vtype, &vb.name, tag_id, vb.tag.clone(), vb.dims.clone()))
}

fn decompress_compact_code(amx_size: i32, amx_cod: i32, binary: &[u8]) -> Result<Vec<u8>, String> {
    let mut out: Vec<u8> = Vec::with_capacity(binary.len());
    out.extend_from_slice(&binary[..amx_cod as usize]);
    let mut codesize = amx_size - amx_cod;
    let code = slice_bytes(binary, amx_cod as usize, codesize as usize);
    let mut stack: Vec<i64> = Vec::new();
    while codesize > 0 {
        let mut c: i64 = 0;
        let mut shift: i32 = 0;
        loop {
            codesize -= 1;
            c |= ((code[codesize as usize] & 0x7f) as i64) << shift;
            shift += 7;
            if !(codesize > 0 && (code[(codesize - 1) as usize] & 0x80) != 0) {
                break;
            }
        }
        if (code[codesize as usize] & 0x40) != 0 {
            while shift < 32 {
                c |= 0xffi64 << shift;
                shift += 8;
            }
        }
        stack.push(c);
    }
    while let Some(v) = stack.pop() {
        out.push(((v >> 0) & 0xff) as u8);
        out.push(((v >> 8) & 0xff) as u8);
        out.push(((v >> 16) & 0xff) as u8);
        out.push(((v >> 24) & 0xff) as u8);
    }
    out.extend_from_slice(&binary[amx_size as usize..]);
    Ok(out)
}

// Avoid unused imports warning for HashSet.
#[allow(dead_code)]
fn _unused_set(_s: HashSet<String>) {}
