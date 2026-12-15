#![allow(non_camel_case_types)]
use crate::types::RttiType;
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Register {
    Pri,
    Alt,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scope {
    Global,
    Local,
    Static,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VariableType {
    Normal,
    Reference,
    Array,
    ArrayReference,
    Variadic,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Opcode {
    LoadLocal,
    StoreLocal,
    LoadLocalRef,
    StoreLocalRef,
    Load,
    Constant,
    StackAddress,
    Store,
    IndexAddress,
    Move,
    PushReg,
    PushConstant,
    Pop,
    Stack,
    Return,
    Jump,
    JumpCondition,
    AddConstant,
    MulConstant,
    ZeroGlobal,
    IncGlobal,
    DecGlobal,
    IncLocal,
    DecLocal,
    IncI,
    IncReg,
    DecI,
    DecReg,
    Fill,
    Bounds,
    SysReq,
    Swap,
    PushStackAddress,
    DebugBreak,
    Goto,
    PushLocal,
    Exchange,
    Binary,
    ShiftLeftConstant,
    PushGlobal,
    StoreGlobal,
    LoadGlobal,
    Call,
    EqualConstant,
    LoadIndex,
    Unary,
    StoreGlobalConstant,
    StoreLocalConstant,
    ZeroLocal,
    Heap,
    MemCopy,
    Switch,
    GenArray,
    StackAdjust,
    LoadCtrl,
    StoreCtrl,
    InitArray,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum SPOpcode {
    invalid,
    load_pri,
    load_alt,
    load_s_pri,
    load_s_alt,
    lref_pri,
    lref_alt,
    lref_s_pri,
    lref_s_alt,
    load_i,
    lodb_i,
    const_pri,
    const_alt,
    addr_pri,
    addr_alt,
    stor_pri,
    stor_alt,
    stor_s_pri,
    stor_s_alt,
    sref_pri,
    sref_alt,
    sref_s_pri,
    sref_s_alt,
    stor_i,
    strb_i,
    lidx,
    lidx_b,
    idxaddr,
    idxaddr_b,
    align_pri,
    align_alt,
    lctrl,
    sctrl,
    move_pri,
    move_alt,
    xchg,
    push_pri,
    push_alt,
    push_r,
    push_c,
    push,
    push_s,
    pop_pri,
    pop_alt,
    stack,
    heap,
    proc,
    ret,
    retn,
    call,
    call_pri,
    jump,
    jrel,
    jzer,
    jnz,
    jeq,
    jneq,
    jless,
    jleq,
    jgrtr,
    jgeq,
    jsless,
    jsleq,
    jsgrtr,
    jsgeq,
    shl,
    shr,
    sshr,
    shl_c_pri,
    shl_c_alt,
    shr_c_pri,
    shr_c_alt,
    smul,
    sdiv,
    sdiv_alt,
    umul,
    udiv,
    udiv_alt,
    add,
    sub,
    sub_alt,
    and,
    or,
    xor,
    not,
    neg,
    invert,
    add_c,
    smul_c,
    zero_pri,
    zero_alt,
    zero,
    zero_s,
    sign_pri,
    sign_alt,
    eq,
    neq,
    less,
    leq,
    grtr,
    geq,
    sless,
    sleq,
    sgrtr,
    sgeq,
    eq_c_pri,
    eq_c_alt,
    inc_pri,
    inc_alt,
    inc,
    inc_s,
    inc_i,
    dec_pri,
    dec_alt,
    dec,
    dec_s,
    dec_i,
    movs,
    cmps,
    fill,
    halt,
    bounds,
    sysreq_pri,
    sysreq_c,
    file,
    line,
    symbol,
    srange,
    jump_pri,
    switch_,
    casetbl,
    swap_pri,
    swap_alt,
    push_adr,
    nop,
    sysreq_n,
    symtag,
    dbreak,
    push2_c,
    push2,
    push2_s,
    push2_adr,
    push3_c,
    push3,
    push3_s,
    push3_adr,
    push4_c,
    push4,
    push4_s,
    push4_adr,
    push5_c,
    push5,
    push5_s,
    push5_adr,
    load_both,
    load_s_both,
    const_,
    const_s,
    sysreq_d,
    sysreq_nd,
    tracker_push_c,
    tracker_pop_setheap,
    genarray,
    genarray_z,
    stradjust_pri,
    stackadjust,
    endproc,
    ldgfn_pri,
    rebase,
    initarray_pri,
    initarray_alt,
    heap_save,
    heap_restore,
    fabs,
    float_,
    floatadd,
    floatsub,
    floatmul,
    floatdiv,
    rnd_to_nearest,
    rnd_to_floor,
    rnd_to_ceil,
    rnd_to_zero,
    floatcmp,
    sdiv_alt_mod,
}

pub fn spopcode_from_u32(v: u32) -> SPOpcode {
    use SPOpcode::*;
    const ALL: &[SPOpcode] = &[
        invalid, load_pri, load_alt, load_s_pri, load_s_alt, lref_pri, lref_alt, lref_s_pri, lref_s_alt,
        load_i, lodb_i, const_pri, const_alt, addr_pri, addr_alt, stor_pri, stor_alt, stor_s_pri,
        stor_s_alt, sref_pri, sref_alt, sref_s_pri, sref_s_alt, stor_i, strb_i, lidx, lidx_b, idxaddr,
        idxaddr_b, align_pri, align_alt, lctrl, sctrl, move_pri, move_alt, xchg, push_pri, push_alt,
        push_r, push_c, push, push_s, pop_pri, pop_alt, stack, heap, proc, ret, retn, call, call_pri,
        jump, jrel, jzer, jnz, jeq, jneq, jless, jleq, jgrtr, jgeq, jsless, jsleq, jsgrtr, jsgeq, shl,
        shr, sshr, shl_c_pri, shl_c_alt, shr_c_pri, shr_c_alt, smul, sdiv, sdiv_alt, umul, udiv,
        udiv_alt, add, sub, sub_alt, and, or, xor, not, neg, invert, add_c, smul_c, zero_pri, zero_alt,
        zero, zero_s, sign_pri, sign_alt, eq, neq, less, leq, grtr, geq, sless, sleq, sgrtr, sgeq,
        eq_c_pri, eq_c_alt, inc_pri, inc_alt, inc, inc_s, inc_i, dec_pri, dec_alt, dec, dec_s, dec_i,
        movs, cmps, fill, halt, bounds, sysreq_pri, sysreq_c, file, line, symbol, srange, jump_pri,
        switch_, casetbl, swap_pri, swap_alt, push_adr, nop, sysreq_n, symtag, dbreak, push2_c, push2,
        push2_s, push2_adr, push3_c, push3, push3_s, push3_adr, push4_c, push4, push4_s, push4_adr,
        push5_c, push5, push5_s, push5_adr, load_both, load_s_both, const_, const_s, sysreq_d,
        sysreq_nd, tracker_push_c, tracker_pop_setheap, genarray, genarray_z, stradjust_pri,
        stackadjust, endproc, ldgfn_pri, rebase, initarray_pri, initarray_alt, heap_save, heap_restore,
        fabs, float_, floatadd, floatsub, floatmul, floatdiv, rnd_to_nearest, rnd_to_floor, rnd_to_ceil,
        rnd_to_zero, floatcmp, sdiv_alt_mod,
    ];
    ALL[v as usize]
}

pub fn condition_to_jump(spop: SPOpcode, on_true: bool) -> SPOpcode {
    use SPOpcode::*;
    match spop {
        sleq => {
            if on_true { jsleq } else { jsgrtr }
        }
        sless => {
            if on_true { jsless } else { jsgeq }
        }
        sgrtr => {
            if on_true { jsgrtr } else { jsleq }
        }
        sgeq => {
            if on_true { jsgeq } else { jsless }
        }
        eq => {
            if on_true { jeq } else { jneq }
        }
        neq => {
            if on_true { jneq } else { jeq }
        }
        not => {
            if on_true { jzer } else { jnz }
        }
        _ => {
            panic!("null");
        }
    }
}

pub fn invert_spop(spop: SPOpcode) -> SPOpcode {
    use SPOpcode::*;
    match spop {
        jsleq => jsgrtr,
        jsless => jsgeq,
        jsgrtr => jsleq,
        jsgeq => jsless,
        jeq => jneq,
        jneq => jeq,
        jnz => jzer,
        jzer => jnz,
        sleq => sgrtr,
        sless => sgeq,
        sgrtr => sleq,
        sgeq => sless,
        eq => neq,
        neq => eq,
        _ => {
            panic!("null");
        }
    }
}

// ---------------- lstructure ----------------

pub struct Tag {
    pub tag_id: i64,
    pub name: String,
}

pub type TagRef = Rc<Tag>;

impl Tag {
    pub const FIXED: i64 = 0x40000000;
    pub const FUNC: i64 = 0x20000000;
    pub const OBJECT: i64 = 0x10000000;
    pub const ENUM: i64 = 0x08000000;
    pub const METHODMAP: i64 = 0x04000000;
    pub const STRUCT: i64 = 0x02000000;
    pub const FLAGMASK: i64 = 0x40000000 | 0x20000000 | 0x10000000 | 0x08000000 | 0x04000000 | 0x02000000;

    pub fn new(name: &str, tag_id: i64) -> TagRef {
        Rc::new(Tag { tag_id, name: name.to_string() })
    }
    pub fn id(&self) -> i64 {
        self.tag_id & !Tag::FLAGMASK
    }
    pub fn flags(&self) -> i64 {
        self.tag_id & Tag::FLAGMASK
    }
    pub fn is_function(&self) -> bool {
        (self.flags() & Tag::FUNC) > 0
    }
    pub fn is_float(&self) -> bool {
        self.name == "Float"
    }
    pub fn is_boolean(&self) -> bool {
        self.name == "bool"
    }
    pub fn is_string(&self) -> bool {
        self.name == "String"
    }
}

#[derive(Clone)]
pub struct Dimension {
    pub tag_id: i32,
    pub tag: Option<TagRef>,
    pub size: i32,
}

impl Dimension {
    pub fn new(tag_id: i32, tag: Option<TagRef>, size: i32) -> Dimension {
        Dimension { tag_id, tag, size }
    }
    pub fn from_size(size: i32) -> Dimension {
        Dimension { tag_id: -1, tag: None, size }
    }
}

#[derive(Clone)]
pub struct Argument {
    pub vtype: VariableType,
    pub name: String,
    pub tag_id: i32,
    pub tag: Option<TagRef>,
    pub dims: Option<Vec<Dimension>>,
    pub rtti_type: Option<Rc<RttiType>>,
    pub generated: bool,
}

impl Argument {
    pub fn new(vtype: VariableType, name: &str, tag_id: i32, tag: Option<TagRef>, dims: Option<Vec<Dimension>>) -> Argument {
        Argument { vtype, name: name.to_string(), tag_id, tag, dims, rtti_type: None, generated: false }
    }
    pub fn new_rtti(vtype: VariableType, name: &str, rtti: Rc<RttiType>, dims: Option<Vec<Dimension>>) -> Argument {
        Argument {
            vtype,
            name: name.to_string(),
            tag_id: -1,
            tag: None,
            dims,
            rtti_type: Some(rtti),
            generated: false,
        }
    }
    pub fn is_string(&self) -> bool {
        if let Some(t) = &self.tag {
            if t.is_string() {
                return true;
            }
        }
        if let Some(rt) = &self.rtti_type {
            if rt.is_string() {
                return true;
            }
        }
        false
    }
}

pub struct Signature {
    pub name: String,
    pub tag_id: i64,
    pub tag: Option<TagRef>,
    pub rtti_type: Option<Rc<RttiType>>,
    pub args: Option<Vec<Argument>>,
}

impl Signature {
    pub fn new(name: &str) -> Signature {
        Signature { name: name.to_string(), tag_id: 0, tag: None, rtti_type: None, args: None }
    }
    pub fn is_string_return(&self) -> bool {
        if let Some(t) = &self.tag {
            if t.is_string() {
                return true;
            }
        }
        if let Some(rt) = &self.rtti_type {
            if rt.is_string() {
                return true;
            }
        }
        false
    }
    pub fn set_tag(&mut self, tag: Option<TagRef>) {
        self.tag = tag;
    }
    pub fn set_tag_id(&mut self, tag_id: i64) {
        self.tag_id = tag_id;
    }
    pub fn set_name(&mut self, name: &str) {
        self.name = name.to_string();
    }
    pub fn set_arguments(&mut self, args: Vec<Argument>) {
        self.args = Some(args);
    }
}

pub struct Function {
    pub addr: i64,
    pub code_start: i64,
    pub code_end: i64,
    pub sig: Signature,
    pub state_id: i16,
    pub state_addr: i64,
}

pub type FuncRef = Rc<RefCell<Function>>;

impl Function {
    pub fn new(addr: i64, code_start: i64, code_end: i64, name: &str) -> Function {
        Function {
            addr,
            code_start,
            code_end,
            sig: Signature::new(name),
            state_id: -1,
            state_addr: -1,
        }
    }
    pub fn new_with_tag(addr: i64, code_start: i64, code_end: i64, name: &str, tag: Option<TagRef>) -> Function {
        let mut f = Function::new(addr, code_start, code_end, name);
        f.sig.tag = tag;
        f
    }
    pub fn new_with_tag_id(addr: i64, code_start: i64, code_end: i64, name: &str, tag_id: i64) -> Function {
        let mut f = Function::new(addr, code_start, code_end, name);
        f.sig.tag_id = tag_id;
        f
    }
    pub fn new_with_rtti(addr: i64, code_start: i64, code_end: i64, name: &str, rtti_type: Rc<RttiType>) -> Function {
        let mut f = Function::new(addr, code_start, code_end, name);
        f.sig.rtti_type = Some(rtti_type);
        f
    }
    pub fn address(&self) -> i64 {
        self.addr
    }
    pub fn code_start(&self) -> i64 {
        self.code_start
    }
    pub fn code_end(&self) -> i64 {
        self.code_end
    }
    pub fn name(&self) -> &str {
        &self.sig.name
    }
    pub fn args(&self) -> Option<&Vec<Argument>> {
        self.sig.args.as_ref()
    }
    pub fn return_tag(&self) -> Option<TagRef> {
        self.sig.tag.clone()
    }
    pub fn return_type(&self) -> Option<Rc<RttiType>> {
        self.sig.rtti_type.clone()
    }
    pub fn tag_id(&self) -> i64 {
        self.sig.tag_id
    }
    pub fn set_code_end(&mut self, code_end: i64) {
        self.code_end = code_end;
    }
    pub fn set_state_id(&mut self, state_id: i16) {
        self.state_id = state_id;
    }
    pub fn set_state_addr(&mut self, state_addr: i64) {
        self.state_addr = state_addr;
    }
    pub fn set_name(&mut self, name: &str) {
        self.sig.name = name.to_string();
    }
    pub fn set_tag(&mut self, tag: Option<TagRef>) {
        self.sig.tag = tag;
    }
    pub fn set_tag_id(&mut self, tag_id: i64) {
        self.sig.tag_id = tag_id;
    }
    pub fn set_arguments(&mut self, args: Vec<Argument>) {
        self.sig.args = Some(args);
    }
}

pub struct Native {
    pub sig: Signature,
    pub index: i32,
}

pub type NativeRef = Rc<RefCell<Native>>;

impl Native {
    pub fn new(name: &str, index: i32) -> Native {
        Native { sig: Signature::new(name), index }
    }
    pub fn name(&self) -> &str {
        &self.sig.name
    }
    pub fn args(&self) -> Option<&Vec<Argument>> {
        self.sig.args.as_ref()
    }
    pub fn is_string_return(&self) -> bool {
        self.sig.is_string_return()
    }
    pub fn set_debug_info_tag(&mut self, tag_id: i32, tag: Option<TagRef>, args: Vec<Argument>) {
        self.sig.tag_id = tag_id as i64;
        self.sig.tag = tag;
        self.sig.args = Some(args);
    }
    pub fn set_debug_info_rtti(&mut self, ty: Rc<RttiType>, args: Vec<Argument>) {
        self.sig.rtti_type = Some(ty);
        self.sig.args = Some(args);
    }
}

pub struct Variable {
    pub addr: i64,
    pub tag_id: i64,
    pub tag: Option<TagRef>,
    pub code_start: i64,
    pub code_end: i64,
    pub vtype: VariableType,
    pub scope: Scope,
    pub name: String,
    pub dims: Option<Vec<Dimension>>,
    pub statevar: bool,
    pub rtti_type: Option<Rc<RttiType>>,
}

pub type VarRef = Rc<RefCell<Variable>>;

impl Variable {
    pub fn new(
        addr: i64,
        tag_id: i32,
        tag: Option<TagRef>,
        code_start: i64,
        code_end: i64,
        vtype: VariableType,
        scope: Scope,
        name: &str,
        dims: Option<Vec<Dimension>>,
    ) -> VarRef {
        Rc::new(RefCell::new(Variable {
            addr,
            tag_id: tag_id as i64,
            tag,
            code_start,
            code_end,
            vtype,
            scope,
            name: name.to_string(),
            dims,
            statevar: false,
            rtti_type: None,
        }))
    }
    pub fn new_rtti(
        addr: i64,
        code_start: i64,
        code_end: i64,
        vtype: VariableType,
        scope: Scope,
        name: &str,
        dims: Option<Vec<Dimension>>,
        rtti_type: Option<Rc<RttiType>>,
    ) -> VarRef {
        Rc::new(RefCell::new(Variable {
            addr,
            tag_id: -1,
            tag: None,
            code_start,
            code_end,
            vtype,
            scope,
            name: name.to_string(),
            dims,
            statevar: false,
            rtti_type,
        }))
    }
    pub fn set_tag(&mut self, tag: Option<TagRef>) {
        if let Some(t) = &tag {
            self.tag_id = t.tag_id;
        }
        self.tag = tag;
    }
    pub fn set_tag_id(&mut self, tag_id: i64) {
        self.tag_id = tag_id;
    }
    pub fn set_name(&mut self, name: &str) {
        self.name = name.to_string();
    }
    pub fn mark_as_state_variable(&mut self) {
        self.statevar = true;
    }
    pub fn is_state_variable(&self) -> bool {
        self.statevar
    }
    pub fn update_by_ref(&mut self) {
        if let Some(rt) = &self.rtti_type {
            let mut t = (**rt).clone();
            t.set_by_ref();
            self.vtype = t.to_variable_type();
            self.rtti_type = Some(Rc::new(t));
        }
    }
    pub fn is_string(&self) -> bool {
        if let Some(t) = &self.tag {
            if t.is_string() {
                return true;
            }
        }
        if let Some(rt) = &self.rtti_type {
            if rt.is_string() {
                return true;
            }
        }
        false
    }
    pub fn is_float(&self) -> bool {
        if let Some(t) = &self.tag {
            if t.is_float() {
                return true;
            }
        }
        if let Some(rt) = &self.rtti_type {
            if rt.is_float() {
                return true;
            }
        }
        false
    }
}

#[derive(Clone)]
pub struct Public {
    pub name: String,
    pub address: i64,
}

#[derive(Clone)]
pub struct PubVar {
    pub name: String,
    pub address: i64,
}

#[derive(Clone)]
pub struct DebugFile {
    pub address: i64,
    pub name: String,
}

#[derive(Clone)]
pub struct DebugLine {
    pub address: i64,
    pub line: i32,
}

#[derive(Clone)]
pub struct Automation {
    pub automation_id: i16,
    pub address: i64,
    pub name: String,
}

#[derive(Clone)]
pub struct State {
    pub state_id: i16,
    pub automation_id: i16,
    pub name: String,
}

#[derive(Default, Clone)]
pub struct DebugHeader {
    pub num_files: i32,
    pub num_lines: i32,
    pub num_syms: i32,
}

pub struct Code {
    pub bytes: Vec<u8>,
    pub cellsize: i8,
    pub flags: i32,
    pub main: i64,
    pub version: i32,
}

pub struct Data {
    pub bytes: Vec<u8>,
    pub memory: i32,
}

// ---------------- instructions ----------------

#[derive(Clone)]
pub struct SwitchCase {
    pub values: Vec<i64>,
    pub target: LBlockRef,
}

#[derive(Clone)]
pub enum LKind {
    LoadLocal { reg: Register, offset: i64 },
    StoreLocal { reg: Register, offset: i64 },
    LoadLocalRef { reg: Register, offset: i64 },
    StoreLocalRef { reg: Register, offset: i64 },
    Load { bytes: i64 },
    Constant { val: i64, reg: Register },
    StackAddress { reg: Register, offset: i64 },
    Store { bytes: i64 },
    IndexAddress { shift: i64 },
    Move { reg: Register },
    PushReg { reg: Register },
    PushConstant { val: i64 },
    Pop { reg: Register },
    Stack { amount: i64 },
    Return,
    Jump { target: LBlockRef, target_offs: i64 },
    JumpCondition { spop: SPOpcode, true_target: LBlockRef, false_target: LBlockRef, target_offs: i64 },
    AddConstant { amount: i64 },
    MulConstant { amount: i64 },
    ZeroGlobal { address: i64 },
    IncGlobal { address: i64 },
    DecGlobal { address: i64 },
    IncLocal { offset: i64 },
    DecLocal { offset: i64 },
    IncI,
    IncReg { reg: Register },
    DecI,
    DecReg { reg: Register },
    Fill { amount: i64 },
    Bounds { amount: i64 },
    SysReq { native: Option<NativeRef> },
    Swap { reg: Register },
    PushStackAddress { offset: i64 },
    DebugBreak,
    Goto { target: LBlockRef },
    PushLocal { offset: i64 },
    Exchange,
    Binary { spop: SPOpcode, lhs: Register, rhs: Register },
    ShiftLeftConstant { val: i64, reg: Register },
    PushGlobal { address: i64 },
    StoreGlobal { address: i64, reg: Register },
    LoadGlobal { address: i64, reg: Register },
    Call { address: i64 },
    EqualConstant { reg: Register, value: i64 },
    LoadIndex { shift: i64 },
    Unary { spop: SPOpcode, reg: Register },
    StoreGlobalConstant { address: i64, value: i64 },
    StoreLocalConstant { address: i64, value: i64 },
    ZeroLocal { address: i64 },
    Heap { amount: i64 },
    MemCopy { bytes: i64 },
    Switch { default_case: LBlockRef, cases: Vec<SwitchCase> },
    GenArray { dims: i32, autozero: bool },
    StackAdjust { value: i32 },
    LoadCtrl { index: i32 },
    StoreCtrl { index: i32 },
    InitArray { reg: Register, template: i32, ivcount: i32, copycount: i32, fillcount: i32, fillvalue: i32 },
    StradjustPri,
    TrackerPushC { value: i32 },
    TrackerPopSetHeap,
    HeapSave,
    HeapRestore,
}

#[derive(Clone)]
pub struct LInst {
    pub pc: i64,
    pub kind: LKind,
}

impl LInst {
    pub fn new(pc: i64, kind: LKind) -> LInst {
        LInst { pc, kind }
    }
    pub fn op(&self) -> Opcode {
        use LKind::*;
        match &self.kind {
            LoadLocal { .. } => Opcode::LoadLocal,
            StoreLocal { .. } => Opcode::StoreLocal,
            LoadLocalRef { .. } => Opcode::LoadLocalRef,
            StoreLocalRef { .. } => Opcode::StoreLocalRef,
            Load { .. } => Opcode::Load,
            Constant { .. } => Opcode::Constant,
            StackAddress { .. } => Opcode::StackAddress,
            Store { .. } => Opcode::Store,
            IndexAddress { .. } => Opcode::IndexAddress,
            Move { .. } => Opcode::Move,
            PushReg { .. } => Opcode::PushReg,
            PushConstant { .. } => Opcode::PushConstant,
            Pop { .. } => Opcode::Pop,
            Stack { .. } => Opcode::Stack,
            Return => Opcode::Return,
            Jump { .. } => Opcode::Jump,
            JumpCondition { .. } => Opcode::JumpCondition,
            AddConstant { .. } => Opcode::AddConstant,
            MulConstant { .. } => Opcode::MulConstant,
            ZeroGlobal { .. } => Opcode::ZeroGlobal,
            IncGlobal { .. } => Opcode::IncGlobal,
            DecGlobal { .. } => Opcode::DecGlobal,
            IncLocal { .. } => Opcode::IncLocal,
            DecLocal { .. } => Opcode::DecLocal,
            IncI => Opcode::IncI,
            IncReg { .. } => Opcode::IncReg,
            DecI => Opcode::DecI,
            DecReg { .. } => Opcode::DecReg,
            Fill { .. } => Opcode::Fill,
            Bounds { .. } => Opcode::Bounds,
            SysReq { .. } => Opcode::SysReq,
            Swap { .. } => Opcode::Swap,
            PushStackAddress { .. } => Opcode::PushStackAddress,
            DebugBreak => Opcode::DebugBreak,
            Goto { .. } => Opcode::Goto,
            PushLocal { .. } => Opcode::PushLocal,
            Exchange => Opcode::Exchange,
            Binary { .. } => Opcode::Binary,
            ShiftLeftConstant { .. } => Opcode::ShiftLeftConstant,
            PushGlobal { .. } => Opcode::PushGlobal,
            StoreGlobal { .. } => Opcode::StoreGlobal,
            LoadGlobal { .. } => Opcode::LoadGlobal,
            Call { .. } => Opcode::Call,
            EqualConstant { .. } => Opcode::EqualConstant,
            LoadIndex { .. } => Opcode::LoadIndex,
            Unary { .. } => Opcode::Unary,
            StoreGlobalConstant { .. } => Opcode::StoreGlobalConstant,
            StoreLocalConstant { .. } => Opcode::StoreLocalConstant,
            ZeroLocal { .. } => Opcode::ZeroLocal,
            Heap { .. } => Opcode::Heap,
            MemCopy { .. } => Opcode::MemCopy,
            Switch { .. } => Opcode::Switch,
            GenArray { .. } => Opcode::GenArray,
            StackAdjust { .. } => Opcode::StackAdjust,
            LoadCtrl { .. } => Opcode::LoadCtrl,
            StoreCtrl { .. } => Opcode::StoreCtrl,
            InitArray { .. } => Opcode::InitArray,
            StradjustPri | TrackerPushC { .. } | TrackerPopSetHeap | HeapSave | HeapRestore => Opcode::DebugBreak,
        }
    }
    pub fn is_control(&self) -> bool {
        matches!(self.kind, LKind::Return | LKind::Jump { .. } | LKind::JumpCondition { .. } | LKind::Goto { .. } | LKind::Switch { .. })
    }
    pub fn reg(&self) -> Register {
        use LKind::*;
        match &self.kind {
            LoadLocal { reg, .. }
            | StoreLocal { reg, .. }
            | LoadLocalRef { reg, .. }
            | StoreLocalRef { reg, .. }
            | Constant { reg, .. }
            | StackAddress { reg, .. }
            | Move { reg }
            | PushReg { reg }
            | Pop { reg }
            | IncReg { reg }
            | DecReg { reg }
            | Swap { reg }
            | ShiftLeftConstant { reg, .. }
            | StoreGlobal { reg, .. }
            | LoadGlobal { reg, .. }
            | EqualConstant { reg, .. }
            | Unary { reg, .. }
            | InitArray { reg, .. } => *reg,
            _ => Register::Pri,
        }
    }
    pub fn num_successors(&self) -> usize {
        use LKind::*;
        match &self.kind {
            Return => 0,
            Jump { .. } | Goto { .. } => 1,
            JumpCondition { .. } => 2,
            Switch { cases, .. } => cases.len() + 1,
            _ => 0,
        }
    }
    pub fn get_successor(&self, i: usize) -> LBlockRef {
        use LKind::*;
        match &self.kind {
            Jump { target, .. } | Goto { target } => target.clone(),
            JumpCondition { true_target, false_target, .. } => {
                if i == 0 {
                    true_target.clone()
                } else {
                    false_target.clone()
                }
            }
            Switch { default_case, cases, .. } => {
                if i == 0 {
                    default_case.clone()
                } else {
                    cases[i - 1].target.clone()
                }
            }
            _ => panic!("no successors"),
        }
    }
    pub fn replace_successor(&mut self, i: usize, block: LBlockRef) {
        use LKind::*;
        match &mut self.kind {
            Jump { target, .. } | Goto { target } => {
                *target = block;
            }
            JumpCondition { true_target, false_target, .. } => {
                if i == 0 {
                    *true_target = block;
                } else {
                    *false_target = block;
                }
            }
            Switch { default_case, cases, .. } => {
                if i == 0 {
                    *default_case = block;
                } else {
                    cases[i - 1].target = block;
                }
            }
            _ => panic!("no successors"),
        }
    }
}

pub struct LBlock {
    pub pc: i64,
    pub instructions: Vec<LInst>,
    pub predecessors: Vec<LBlockRef>,
    pub marked: bool,
    pub id: usize,
    pub backedge: Option<LBlockRef>,
    pub loop_: Option<LBlockRef>,
    pub idom: Option<LBlockRef>,
    pub dominators: Vec<LBlockRef>,
    pub idominated: Vec<LBlockRef>,
}

pub type LBlockRef = Rc<RefCell<LBlock>>;

pub fn new_lblock(pc: i64) -> LBlockRef {
    Rc::new(RefCell::new(LBlock {
        pc,
        instructions: Vec::new(),
        predecessors: Vec::new(),
        marked: false,
        id: 0,
        backedge: None,
        loop_: None,
        idom: None,
        dominators: Vec::new(),
        idominated: Vec::new(),
    }))
}

pub fn lblock_last(b: &LBlockRef) -> LInst {
    let bb = b.borrow();
    match bb.instructions.last() {
        Some(i) => i.clone(),
        None => panic!("Cannot read the array length because the return value of \"lysis.lstructure.LBlock.instructions()\" is null"),
    }
}

pub fn lblock_num_successors(b: &LBlockRef) -> usize {
    lblock_last(b).num_successors()
}

pub fn lblock_get_successor(b: &LBlockRef, i: usize) -> LBlockRef {
    lblock_last(b).get_successor(i)
}

pub fn lblock_replace_successor(b: &LBlockRef, pos: usize, split: LBlockRef) {
    let mut bb = b.borrow_mut();
    let last = bb.instructions.last_mut().expect("no last");
    last.replace_successor(pos, split);
}

pub fn lblock_add_predecessor(b: &LBlockRef, pred: &LBlockRef) {
    let mut bb = b.borrow_mut();
    if bb.predecessors.iter().any(|p| Rc::ptr_eq(p, pred)) { panic!("null"); }
    bb.predecessors.push(pred.clone());
}

pub fn lblock_remove_predecessor(b: &LBlockRef, pred: &LBlockRef) {
    let mut bb = b.borrow_mut();
    let idx = bb.predecessors.iter().position(|p| Rc::ptr_eq(p, pred));
    if let Some(i) = idx {
        bb.predecessors.remove(i);
    } else {
        panic!("null");
    }
}

pub struct LGraph {
    pub entry: Option<LBlockRef>,
    pub blocks: Vec<LBlockRef>,
    pub nargs: i32,
}
