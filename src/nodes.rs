use crate::model::*;
use crate::structure::LogicChain;
use crate::types::{TypeSet, TypeUnit};
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NodeType {
    Sentinel,
    Constant,
    DeclareLocal,
    DeclareStatic,
    LocalRef,
    Jump,
    JumpCondition,
    SysReq,
    Binary,
    BoundsCheck,
    ArrayRef,
    Store,
    Load,
    Return,
    Global,
    String,
    Boolean,
    Float,
    Function,
    Character,
    Call,
    TempName,
    Phi,
    Unary,
    IncDec,
    Heap,
    MemCopy,
    InlineArray,
    Switch,
    GenArray,
    Label,
}

pub struct DUse {
    pub node: NodeRef,
    pub index: usize,
}

pub enum DKind {
    Sentinel,
    Constant { value: i64, pc: i64 },
    Character { value: u32 },
    Float { value: f32 },
    Boolean { value: bool },
    String { value: String },
    Global { var: Option<VarRef> },
    Function { pc: i64, function: Option<FuncRef> },
    DeclareLocal { pc: i64, offset: i64, var: Option<VarRef> },
    DeclareStatic { var: Option<VarRef> },
    LocalRef,
    TempName { name: String },
    Phi,
    Jump { target: Option<NodeBlockRef>, is_break: bool },
    JumpCondition {
        spop: SPOpcode,
        true_target: Option<NodeBlockRef>,
        false_target: Option<NodeBlockRef>,
        join_target: Option<NodeBlockRef>,
    },
    SysReq { native: Option<NativeRef> },
    Binary { spop: SPOpcode },
    BoundsCheck { amount: i64 },
    ArrayRef { shift: i64 },
    Store { spop: SPOpcode },
    Load,
    Return,
    Unary { spop: SPOpcode },
    IncDec { amount: i64 },
    Heap { amount: i64 },
    MemCopy { bytes: i64 },
    InlineArray { address: i64, size: i64 },
    Switch { default_case: LBlockRef, cases: Vec<SwitchCase> },
    Call { function: Option<FuncRef> },
    GenArray { pc: i64, var: Option<VarRef>, offset: i64, autozero: bool },
    Label { address: i64 },
}

impl DKind {
    pub fn node_type(&self) -> NodeType {
        use DKind::*;
        match self {
            Sentinel => NodeType::Sentinel,
            Constant { .. } => NodeType::Constant,
            Character { .. } => NodeType::Character,
            Float { .. } => NodeType::Float,
            Boolean { .. } => NodeType::Boolean,
            String { .. } => NodeType::String,
            Global { .. } => NodeType::Global,
            Function { .. } => NodeType::Function,
            DeclareLocal { .. } => NodeType::DeclareLocal,
            DeclareStatic { .. } => NodeType::DeclareStatic,
            LocalRef => NodeType::LocalRef,
            TempName { .. } => NodeType::TempName,
            Phi => NodeType::Phi,
            Jump { .. } => NodeType::Jump,
            JumpCondition { .. } => NodeType::JumpCondition,
            SysReq { .. } => NodeType::SysReq,
            Binary { .. } => NodeType::Binary,
            BoundsCheck { .. } => NodeType::BoundsCheck,
            ArrayRef { .. } => NodeType::ArrayRef,
            Store { .. } => NodeType::Store,
            Load => NodeType::Load,
            Return => NodeType::Return,
            Unary { .. } => NodeType::Unary,
            IncDec { .. } => NodeType::IncDec,
            Heap { .. } => NodeType::Heap,
            MemCopy { .. } => NodeType::MemCopy,
            InlineArray { .. } => NodeType::InlineArray,
            Switch { .. } => NodeType::Switch,
            Call { .. } => NodeType::Call,
            GenArray { .. } => NodeType::GenArray,
            Label { .. } => NodeType::Label,
        }
    }
}

pub struct DNode {
    pub block: Option<NodeBlockRef>,
    pub uses: Vec<DUse>,
    pub next: Option<NodeRef>,
    pub prev: Option<NodeRef>,
    pub used_as_array_index: bool,
    pub used_as_reference: bool,
    pub types: TypeSet,
    pub operands: Vec<Option<NodeRef>>,
    pub kind: DKind,
    pub logic: Option<Rc<RefCell<LogicChain>>>,
}

pub type NodeRef = Rc<RefCell<DNode>>;

pub struct NodeBlock {
    pub lir: LBlockRef,
    pub stack: Option<AbstractStack>,
    pub sentinel: NodeRef,
}

pub type NodeBlockRef = Rc<RefCell<NodeBlock>>;

pub fn alloc_node(kind: DKind, operands: Vec<Option<NodeRef>>) -> NodeRef {
    let rc = Rc::new(RefCell::new(DNode {
        block: None,
        uses: Vec::new(),
        next: None,
        prev: None,
        used_as_array_index: false,
        used_as_reference: false,
        types: TypeSet::new(),
        operands: operands.clone(),
        kind,
        logic: None,
    }));
    for (i, op) in operands.iter().enumerate() {
        if let Some(child) = op {
            child.borrow_mut().uses.push(DUse { node: rc.clone(), index: i });
        }
    }
    rc
}

pub fn node_type(n: &NodeRef) -> NodeType {
    n.borrow().kind.node_type()
}

pub fn node_num_operands(n: &NodeRef) -> usize {
    n.borrow().operands.len()
}

pub fn node_get_operand(n: &NodeRef, i: usize) -> Option<NodeRef> {
    let t = node_type(n);
    if i != 0 && matches!(t, NodeType::Switch | NodeType::BoundsCheck | NodeType::Unary | NodeType::Load | NodeType::JumpCondition | NodeType::IncDec | NodeType::LocalRef | NodeType::Return | NodeType::DeclareLocal | NodeType::TempName) {
        panic!("null");
    }
    n.borrow().operands.get(i).cloned().flatten()
}

pub fn node_operands(n: &NodeRef) -> Vec<Option<NodeRef>> {
    n.borrow().operands.clone()
}

pub fn node_init_operand(n: &NodeRef, i: usize, child: Option<NodeRef>) {
    if let Some(c) = &child {
        c.borrow_mut().uses.push(DUse { node: n.clone(), index: i });
    }
    let mut nb = n.borrow_mut();
    if i < nb.operands.len() {
        nb.operands[i] = child;
    } else {
        nb.operands.push(child);
    }
}

pub fn node_remove_use(target: &NodeRef, index: usize, user: &NodeRef) {
    let mut tb = target.borrow_mut();
    let pos = tb.uses.iter().position(|u| u.index == index && Rc::ptr_eq(&u.node, user));
    if let Some(p) = pos {
        tb.uses.remove(p);
    } else {
        panic!("null");
    }
}

pub fn node_replace_operand(n: &NodeRef, i: usize, child: Option<NodeRef>) {
    let current = node_get_operand(n, i);
    let same = match (&current, &child) {
        (None, None) => true,
        (Some(a), Some(b)) => Rc::ptr_eq(a, b),
        _ => false,
    };
    if same {
        return;
    }
    if let Some(old) = &current {
        node_remove_use(old, i, n);
    }
    node_init_operand(n, i, child);
}

pub fn node_replace_all_uses_with(n: &NodeRef, with: &NodeRef) {
    let uses: Vec<(NodeRef, usize)> = n.borrow().uses.iter().map(|u| (u.node.clone(), u.index)).collect();
    for (user, index) in uses {
        node_replace_operand(&user, index, Some(with.clone()));
    }
}

pub fn node_remove_from_use_chains(n: &NodeRef) {
    let count = node_num_operands(n);
    for i in 0..count {
        node_replace_operand(n, i, None);
    }
}

pub fn node_uses_len(n: &NodeRef) -> usize {
    n.borrow().uses.len()
}

pub fn node_use_get(n: &NodeRef, i: usize) -> (NodeRef, usize) {
    let b = n.borrow();
    let u = &b.uses[i];
    (u.node.clone(), u.index)
}

pub fn node_uses(n: &NodeRef) -> Vec<(NodeRef, usize)> {
    n.borrow().uses.iter().map(|u| (u.node.clone(), u.index)).collect()
}

pub fn node_set_block(n: &NodeRef, b: &NodeBlockRef) {
    n.borrow_mut().block = Some(b.clone());
}

pub fn node_block(n: &NodeRef) -> Option<NodeBlockRef> {
    n.borrow().block.clone()
}

pub fn node_next(n: &NodeRef) -> Option<NodeRef> {
    n.borrow().next.clone()
}

pub fn node_prev(n: &NodeRef) -> Option<NodeRef> {
    n.borrow().prev.clone()
}

pub fn node_next_set(n: &NodeRef, v: Option<NodeRef>) {
    n.borrow_mut().next = v;
}

pub fn node_prev_set(n: &NodeRef, v: Option<NodeRef>) {
    n.borrow_mut().prev = v;
}

pub fn node_idempotent(n: &NodeRef) -> bool {
    !matches!(
        n.borrow().kind,
        DKind::TempName { .. }
            | DKind::Jump { .. }
            | DKind::JumpCondition { .. }
            | DKind::SysReq { .. }
            | DKind::Call { .. }
            | DKind::Return
            | DKind::Store { .. }
            | DKind::IncDec { .. }
            | DKind::Label { .. }
            | DKind::Switch { .. }
            | DKind::DeclareLocal { .. }
            | DKind::DeclareStatic { .. }
            | DKind::MemCopy { .. }
    )
}

pub fn node_guard(n: &NodeRef) -> bool {
    matches!(n.borrow().kind, DKind::BoundsCheck { .. })
}

pub fn node_control_flow(n: &NodeRef) -> bool {
    matches!(n.borrow().kind, DKind::Jump { .. } | DKind::JumpCondition { .. } | DKind::Return | DKind::Switch { .. })
}

pub fn node_set_used_as_array_index(n: &NodeRef) {
    n.borrow_mut().used_as_array_index = true;
}
pub fn node_used_as_array_index(n: &NodeRef) -> bool {
    n.borrow().used_as_array_index
}
pub fn node_set_used_as_reference(n: &NodeRef) {
    n.borrow_mut().used_as_reference = true;
}
pub fn node_used_as_reference(n: &NodeRef) -> bool {
    n.borrow().used_as_reference
}
pub fn node_add_type(n: &NodeRef, tu: TypeUnit) {
    n.borrow_mut().types.add_type(tu);
}
pub fn node_add_types(n: &NodeRef, ts: &TypeSet) {
    n.borrow_mut().types.add_types(ts);
}
pub fn node_type_set(n: &NodeRef) -> TypeSet {
    n.borrow().types.clone()
}
pub fn node_type_set_num(n: &NodeRef) -> usize {
    n.borrow().types.num_types()
}
pub fn node_type_set_0(n: &NodeRef) -> TypeUnit {
    n.borrow().types.get(0).clone()
}

// ---- constructors ----

pub fn new_sentinel() -> NodeRef {
    let rc = alloc_node(DKind::Sentinel, vec![]);
    rc.borrow_mut().prev = Some(rc.clone());
    rc.borrow_mut().next = Some(rc.clone());
    rc
}

pub fn new_constant(value: i64, pc: i64) -> NodeRef {
    alloc_node(DKind::Constant { value, pc }, vec![])
}
pub fn new_constant_pc(value: i64) -> NodeRef {
    alloc_node(DKind::Constant { value, pc: 0 }, vec![])
}
pub fn new_character(value: u32) -> NodeRef {
    alloc_node(DKind::Character { value }, vec![])
}
pub fn new_float(value: f32) -> NodeRef {
    alloc_node(DKind::Float { value }, vec![])
}
pub fn new_boolean(value: bool) -> NodeRef {
    alloc_node(DKind::Boolean { value }, vec![])
}
pub fn new_string(value: String) -> NodeRef {
    alloc_node(DKind::String { value }, vec![])
}
pub fn new_global(var: Option<VarRef>) -> NodeRef {
    if var.is_none() { panic!("null"); }
    alloc_node(DKind::Global { var }, vec![])
}
pub fn new_function(pc: i64, function: Option<FuncRef>) -> NodeRef {
    alloc_node(DKind::Function { pc, function }, vec![])
}
pub fn new_declare_local(pc: i64, value: Option<NodeRef>) -> NodeRef {
    alloc_node(DKind::DeclareLocal { pc, offset: 0, var: None }, vec![value])
}
pub fn new_declare_static(var: Option<VarRef>) -> NodeRef {
    alloc_node(DKind::DeclareStatic { var }, vec![])
}
pub fn new_local_ref(local: Option<NodeRef>) -> NodeRef {
    alloc_node(DKind::LocalRef, vec![local])
}
pub fn new_temp_name(name: &str) -> NodeRef {
    alloc_node(DKind::TempName { name: name.to_string() }, vec![None])
}
pub fn new_phi(node: NodeRef) -> NodeRef {
    alloc_node(DKind::Phi, vec![Some(node)])
}
pub fn phi_add_input(phi: &NodeRef, node: Option<NodeRef>) {
    let idx = {
        let mut pb = phi.borrow_mut();
        pb.operands.push(None);
        pb.operands.len() - 1
    };
    node_init_operand(phi, idx, node);
}
pub fn new_jump(target: NodeBlockRef) -> NodeRef {
    alloc_node(DKind::Jump { target: Some(target), is_break: false }, vec![])
}
pub fn new_jump_condition(spop: SPOpcode, node: NodeRef, lht: NodeBlockRef, rht: NodeBlockRef) -> NodeRef {
    alloc_node(
        DKind::JumpCondition {
            spop,
            true_target: Some(lht),
            false_target: Some(rht),
            join_target: None,
        },
        vec![Some(node)],
    )
}
pub fn new_sysreq(native: Option<NativeRef>, args: Vec<Option<NodeRef>>) -> NodeRef {
    alloc_node(DKind::SysReq { native }, args)
}
pub fn new_binary(spop: SPOpcode, lhs: NodeRef, rhs: NodeRef) -> NodeRef {
    alloc_node(DKind::Binary { spop }, vec![Some(lhs), Some(rhs)])
}
pub fn new_bounds_check(index: NodeRef, amount: i64) -> NodeRef {
    alloc_node(DKind::BoundsCheck { amount }, vec![Some(index)])
}
pub fn new_array_ref(bas: NodeRef, index: NodeRef, shift: i64) -> NodeRef {
    alloc_node(DKind::ArrayRef { shift }, vec![Some(bas), Some(index)])
}
pub fn new_store(addr: Option<NodeRef>, value: Option<NodeRef>) -> NodeRef {
    if value.is_none() { panic!("null"); }
    alloc_node(DKind::Store { spop: SPOpcode::nop }, vec![addr, value])
}
pub fn new_load(addr: Option<NodeRef>) -> NodeRef {
    alloc_node(DKind::Load, vec![addr])
}
pub fn new_return(value: Option<NodeRef>) -> NodeRef {
    alloc_node(DKind::Return, vec![value])
}
pub fn new_unary(spop: SPOpcode, node: NodeRef) -> NodeRef {
    alloc_node(DKind::Unary { spop }, vec![Some(node)])
}
pub fn new_incdec(node: NodeRef, amount: i64) -> NodeRef {
    alloc_node(DKind::IncDec { amount }, vec![Some(node)])
}
pub fn new_heap(amount: i64) -> NodeRef {
    alloc_node(DKind::Heap { amount }, vec![])
}
pub fn new_memcopy(to: NodeRef, from: NodeRef, bytes: i64) -> NodeRef {
    alloc_node(DKind::MemCopy { bytes }, vec![Some(to), Some(from)])
}
pub fn new_inline_array(address: i64, size: i64) -> NodeRef {
    alloc_node(DKind::InlineArray { address, size }, vec![])
}
pub fn new_switch(node: NodeRef, default_case: LBlockRef, cases: Vec<SwitchCase>) -> NodeRef {
    alloc_node(DKind::Switch { default_case, cases }, vec![Some(node)])
}
pub fn new_call(function: Option<FuncRef>, args: Vec<Option<NodeRef>>) -> NodeRef {
    alloc_node(DKind::Call { function }, args)
}
pub fn new_genarray(pc: i64, dims: Vec<Option<NodeRef>>, autozero: bool) -> NodeRef {
    alloc_node(DKind::GenArray { pc, var: None, offset: 0, autozero }, dims)
}
pub fn new_label(address: i64) -> NodeRef {
    alloc_node(DKind::Label { address }, vec![])
}

// ---- accessors ----

pub fn local_set_offset(n: &NodeRef, offset: i64) {
    if let DKind::DeclareLocal { offset: o, .. } = &mut n.borrow_mut().kind {
        *o = offset;
    }
}
pub fn local_offset(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::DeclareLocal { offset, .. } => *offset,
        _ => panic!("not a local"),
    }
}
pub fn local_pc(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::DeclareLocal { pc, .. } => *pc,
        _ => panic!("not a local"),
    }
}
pub fn local_set_var(n: &NodeRef, var: Option<VarRef>) {
    if let DKind::DeclareLocal { var: v, .. } = &mut n.borrow_mut().kind {
        *v = var;
    }
}
pub fn local_var(n: &NodeRef) -> Option<VarRef> {
    match &n.borrow().kind {
        DKind::DeclareLocal { var, .. } => var.clone(),
        _ => None,
    }
}
pub fn local_value(n: &NodeRef) -> Option<NodeRef> {
    node_get_operand(n, 0)
}

pub fn genarray_set_var(n: &NodeRef, var: Option<VarRef>) {
    if let DKind::GenArray { var: v, .. } = &mut n.borrow_mut().kind {
        *v = var;
    }
}
pub fn genarray_var(n: &NodeRef) -> Option<VarRef> {
    match &n.borrow().kind {
        DKind::GenArray { var, .. } => var.clone(),
        _ => None,
    }
}
pub fn genarray_pc(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::GenArray { pc, .. } => *pc,
        _ => panic!("not genarray"),
    }
}
pub fn genarray_offset(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::GenArray { offset, .. } => *offset,
        _ => panic!("not genarray"),
    }
}
pub fn genarray_set_offset(n: &NodeRef, off: i64) {
    if let DKind::GenArray { offset, .. } = &mut n.borrow_mut().kind {
        *offset = off;
    }
}
pub fn genarray_autozero(n: &NodeRef) -> bool {
    match &n.borrow().kind {
        DKind::GenArray { autozero, .. } => *autozero,
        _ => false,
    }
}

pub fn global_var(n: &NodeRef) -> Option<VarRef> {
    match &n.borrow().kind {
        DKind::Global { var } => var.clone(),
        _ => None,
    }
}
pub fn declare_static_var(n: &NodeRef) -> Option<VarRef> {
    match &n.borrow().kind {
        DKind::DeclareStatic { var } => var.clone(),
        _ => None,
    }
}
pub fn constant_value(n: &NodeRef) -> i64 {
    let b = n.borrow();
    match &b.kind {
        DKind::Constant { value, .. } => {
            if b.used_as_array_index {
                *value / 4
            } else {
                *value
            }
        }
        _ => panic!("not constant"),
    }
}
pub fn constant_raw_value(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::Constant { value, .. } => *value,
        _ => panic!("not constant"),
    }
}
pub fn constant_pc(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::Constant { pc, .. } => *pc,
        _ => panic!("not constant"),
    }
}
pub fn string_value(n: &NodeRef) -> String {
    match &n.borrow().kind {
        DKind::String { value } => value.clone(),
        _ => panic!("not string"),
    }
}
pub fn float_value(n: &NodeRef) -> f32 {
    match &n.borrow().kind {
        DKind::Float { value } => *value,
        _ => panic!("not float"),
    }
}
pub fn bool_value(n: &NodeRef) -> bool {
    match &n.borrow().kind {
        DKind::Boolean { value } => *value,
        _ => panic!("not bool"),
    }
}
pub fn character_value(n: &NodeRef) -> u32 {
    match &n.borrow().kind {
        DKind::Character { value } => *value,
        _ => panic!("not character"),
    }
}
pub fn function_node_func(n: &NodeRef) -> Option<FuncRef> {
    match &n.borrow().kind {
        DKind::Function { function, .. } => function.clone(),
        _ => None,
    }
}
pub fn function_node_pc(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::Function { pc, .. } => *pc,
        _ => panic!("not function node"),
    }
}
pub fn inline_array_addr(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::InlineArray { address, .. } => *address,
        _ => panic!("not inline array"),
    }
}
pub fn inline_array_size(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::InlineArray { size, .. } => *size,
        _ => panic!("not inline array"),
    }
}
pub fn boundscheck_amount(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::BoundsCheck { amount } => *amount,
        _ => 0,
    }
}
pub fn incdec_amount(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::IncDec { amount } => *amount,
        _ => 0,
    }
}
pub fn memcopy_bytes(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::MemCopy { bytes } => *bytes,
        _ => 0,
    }
}
pub fn binary_spop(n: &NodeRef) -> SPOpcode {
    match &n.borrow().kind {
        DKind::Binary { spop } => *spop,
        _ => panic!("not binary"),
    }
}
pub fn unary_spop(n: &NodeRef) -> SPOpcode {
    match &n.borrow().kind {
        DKind::Unary { spop } => *spop,
        _ => panic!("not unary"),
    }
}
pub fn arrayref_shift(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::ArrayRef { shift } => *shift,
        _ => panic!("not arrayref"),
    }
}
pub fn store_spop(n: &NodeRef) -> SPOpcode {
    match &n.borrow().kind {
        DKind::Store { spop } => *spop,
        _ => panic!("not store"),
    }
}
pub fn store_make_op(n: &NodeRef, op: SPOpcode) {
    if let DKind::Store { spop } = &mut n.borrow_mut().kind {
        *spop = op;
    }
}
pub fn store_set_logic(n: &NodeRef, logic: Option<Rc<RefCell<LogicChain>>>) {
    n.borrow_mut().logic = logic;
}
pub fn store_logic(n: &NodeRef) -> Option<Rc<RefCell<LogicChain>>> {
    n.borrow().logic.clone()
}
pub fn call_function(n: &NodeRef) -> Option<FuncRef> {
    match &n.borrow().kind {
        DKind::Call { function } => function.clone(),
        _ => None,
    }
}
pub fn sysreq_native(n: &NodeRef) -> Option<NativeRef> {
    match &n.borrow().kind {
        DKind::SysReq { native } => native.clone(),
        _ => None,
    }
}
pub fn jump_target(n: &NodeRef) -> Option<NodeBlockRef> {
    match &n.borrow().kind {
        DKind::Jump { target, .. } => target.clone(),
        _ => None,
    }
}
pub fn jump_set_break(n: &NodeRef) {
    if let DKind::Jump { is_break, .. } = &mut n.borrow_mut().kind {
        *is_break = true;
    }
}
pub fn jump_is_break(n: &NodeRef) -> bool {
    match &n.borrow().kind {
        DKind::Jump { is_break, .. } => *is_break,
        _ => false,
    }
}
pub fn jcc_spop(n: &NodeRef) -> SPOpcode {
    match &n.borrow().kind {
        DKind::JumpCondition { spop, .. } => *spop,
        _ => panic!("not jcc"),
    }
}
pub fn jcc_set_spop(n: &NodeRef, op: SPOpcode) {
    if let DKind::JumpCondition { spop, .. } = &mut n.borrow_mut().kind {
        *spop = op;
    }
}
pub fn jcc_true_target(n: &NodeRef) -> Option<NodeBlockRef> {
    match &n.borrow().kind {
        DKind::JumpCondition { true_target, .. } => true_target.clone(),
        _ => None,
    }
}
pub fn jcc_false_target(n: &NodeRef) -> Option<NodeBlockRef> {
    match &n.borrow().kind {
        DKind::JumpCondition { false_target, .. } => false_target.clone(),
        _ => None,
    }
}
pub fn jcc_join_target(n: &NodeRef) -> Option<NodeBlockRef> {
    match &n.borrow().kind {
        DKind::JumpCondition { join_target, .. } => join_target.clone(),
        _ => None,
    }
}
pub fn jcc_set_true_target(n: &NodeRef, b: NodeBlockRef) {
    if let DKind::JumpCondition { true_target, .. } = &mut n.borrow_mut().kind {
        *true_target = Some(b);
    }
}
pub fn jcc_set_false_target(n: &NodeRef, b: NodeBlockRef) {
    if let DKind::JumpCondition { false_target, .. } = &mut n.borrow_mut().kind {
        *false_target = Some(b);
    }
}
pub fn jcc_set_join_target(n: &NodeRef, b: Option<NodeBlockRef>) {
    if let DKind::JumpCondition { join_target, .. } = &mut n.borrow_mut().kind {
        *join_target = b;
    }
}
pub fn jcc_rewrite(n: &NodeRef, spop: SPOpcode, node: Option<NodeRef>) {
    jcc_set_spop(n, spop);
    node_replace_operand(n, 0, node);
}
pub fn switch_default_case(n: &NodeRef) -> LBlockRef {
    match &n.borrow().kind {
        DKind::Switch { default_case, .. } => default_case.clone(),
        _ => panic!("not switch"),
    }
}
pub fn switch_num_cases(n: &NodeRef) -> usize {
    match &n.borrow().kind {
        DKind::Switch { cases, .. } => cases.len(),
        _ => 0,
    }
}
pub fn switch_get_case(n: &NodeRef, i: usize) -> SwitchCase {
    match &n.borrow().kind {
        DKind::Switch { cases, .. } => cases[i].clone(),
        _ => panic!("not switch"),
    }
}
pub fn switch_cases(n: &NodeRef) -> Vec<SwitchCase> {
    match &n.borrow().kind {
        DKind::Switch { cases, .. } => cases.clone(),
        _ => Vec::new(),
    }
}
pub fn label_label(n: &NodeRef) -> String {
    match &n.borrow().kind {
        DKind::Label { address } => format!("Label_{:X}", *address as u64),
        _ => panic!("not label"),
    }
}
pub fn label_address(n: &NodeRef) -> i64 {
    match &n.borrow().kind {
        DKind::Label { address } => *address,
        _ => panic!("not label"),
    }
}
pub fn temp_name(n: &NodeRef) -> String {
    match &n.borrow().kind {
        DKind::TempName { name } => name.clone(),
        _ => panic!("not tempname"),
    }
}
pub fn temp_name_init(n: &NodeRef, value: Option<NodeRef>) {
    node_replace_operand(n, 0, value);
}

// ---- node list / block helpers ----

pub fn list_insert_before(at: &NodeRef, node: &NodeRef) {
    let at_prev = at.borrow().prev.clone().expect("at.prev is null");
    {
        let mut nb = node.borrow_mut();
        nb.next = Some(at.clone());
        nb.prev = Some(at_prev.clone());
    }
    at_prev.borrow_mut().next = Some(node.clone());
    at.borrow_mut().prev = Some(node.clone());
}

// Matches the Java implementation, where insertAfter has the same body as insertBefore.
pub fn list_insert_after(at: &NodeRef, node: &NodeRef) {
    list_insert_before(at, node);
}

pub fn list_remove(node: &NodeRef) {
    let prev = node.borrow().prev.clone();
    let next = node.borrow().next.clone();
    if let (Some(p), Some(nx)) = (prev, next) {
        p.borrow_mut().next = Some(nx.clone());
        nx.borrow_mut().prev = Some(p);
    }
    let mut nb = node.borrow_mut();
    nb.next = None;
    nb.prev = None;
}

pub fn list_replace(at: &NodeRef, with: &NodeRef) {
    let at_prev = at.borrow().prev.clone().expect("at.prev null");
    let at_next = at.borrow().next.clone().expect("at.next null");
    {
        let mut wb = with.borrow_mut();
        wb.prev = Some(at_prev.clone());
        wb.next = Some(at_next.clone());
    }
    at_prev.borrow_mut().next = Some(with.clone());
    at_next.borrow_mut().prev = Some(with.clone());
    let mut ab = at.borrow_mut();
    ab.prev = None;
    ab.next = None;
}

pub fn new_nodeblock(lir: LBlockRef) -> NodeBlockRef {
    let sentinel = new_sentinel();
    Rc::new(RefCell::new(NodeBlock { lir, stack: None, sentinel }))
}

pub fn nb_add(block: &NodeBlockRef, node: &NodeRef) {
    node_set_block(node, block);
    let sentinel = block.borrow().sentinel.clone();
    list_insert_before(&sentinel, node);
}
pub fn nb_prepend(block: &NodeBlockRef, node: &NodeRef) {
    node_set_block(node, block);
    let sentinel = block.borrow().sentinel.clone();
    let last = sentinel.borrow().prev.clone().expect("sentinel prev");
    list_insert_before(&last, node);
}
pub fn nb_first(block: &NodeBlockRef) -> NodeRef {
    let s = block.borrow().sentinel.clone();
    let res = { let sb = s.borrow(); sb.next.clone() };
    res.expect("sentinel next")
}
pub fn nb_last(block: &NodeBlockRef) -> NodeRef {
    let s = block.borrow().sentinel.clone();
    let res = { let sb = s.borrow(); sb.prev.clone() };
    res.expect("sentinel prev")
}
pub fn nb_stack(block: &NodeBlockRef) -> Option<AbstractStack> {
    block.borrow().stack.clone()
}
pub fn nb_set_stack(block: &NodeBlockRef, stack: AbstractStack) {
    block.borrow_mut().stack = Some(stack);
}

pub fn nb_inherit(block: &NodeBlockRef, graph: &LGraph, other: Option<&NodeBlockRef>) {
    if let Some(other_b) = other {
        let other_stack = other_b.borrow().stack.clone();
        let this_stack_none = block.borrow().stack.is_none();
        if this_stack_none {
            if other_stack.is_none() { panic!("null"); }
            block.borrow_mut().stack = other_stack;
        } else {
            NodeBlock_ref_inherit_join(block, other_b);
        }
    } else {
        let lir_pc = block.borrow().lir.borrow().pc;
        block.borrow_mut().stack = Some(AbstractStack::new(graph.nargs as usize));
        for i in 0..graph.nargs {
            let local = new_declare_local(lir_pc, None);
            local_set_offset(&local, (i as i64) * 4 + 12);
            nb_add(block, &local);
            if let Some(st) = block.borrow_mut().stack.as_mut() {
                st.init_entry((i as i64) * 4 + 12, local.clone());
            }
        }
    }
}

fn NodeBlock_ref_inherit_join(block: &NodeBlockRef, other: &NodeBlockRef) {
    let other_stack = other.borrow().stack.clone().expect("null");
    for reg in [Register::Pri, Register::Alt] {
        let value = if reg == Register::Pri { other_stack.pri.clone() } else { other_stack.alt.clone() };
        if value.is_none() {
            continue;
        }
        let value = value.unwrap();
        let cur = {
            let st = block.borrow().stack.clone().expect("stack null");
            if reg == Register::Pri { st.pri.clone() } else { st.alt.clone() }
        };
        if let Some(c) = &cur {
            if Rc::ptr_eq(c, &value) {
                continue;
            }
        }
        if cur.is_none() {
            if let Some(st) = block.borrow_mut().stack.as_mut() {
                st.set_reg(reg, Some(value));
            }
            continue;
        }
        let cur_node = cur.unwrap();
        let is_phi_here = node_type(&cur_node) == NodeType::Phi
            && match node_block(&cur_node) {
                Some(b) => Rc::ptr_eq(&b, block),
                None => false,
            };
        let phi = if !is_phi_here {
            let p = new_phi(cur_node.clone());
            if let Some(st) = block.borrow_mut().stack.as_mut() {
                st.set_reg(reg, Some(p.clone()));
            }
            nb_add(block, &p);
            p
        } else {
            cur_node
        };
        phi_add_input(&phi, Some(value));
    }
}

// ---- AbstractStack ----

#[derive(Clone)]
pub struct StackEntry {
    pub declaration: Option<NodeRef>,
    pub assignment: Option<NodeRef>,
}

pub struct AbstractStack {
    pub stack: Vec<StackEntry>,
    pub args: Vec<StackEntry>,
    pub pri: Option<NodeRef>,
    pub alt: Option<NodeRef>,
}

impl Clone for AbstractStack {
    fn clone(&self) -> Self {
        AbstractStack {
            stack: self.stack.clone(),
            args: self.args.clone(),
            pri: self.pri.clone(),
            alt: self.alt.clone(),
        }
    }
}

impl AbstractStack {
    pub fn new(nargs: usize) -> AbstractStack {
        let mut args = Vec::new();
        for _ in 0..nargs {
            args.push(StackEntry { declaration: None, assignment: None });
        }
        AbstractStack { stack: Vec::new(), args, pri: None, alt: None }
    }
    pub fn push_local(&mut self, local: &NodeRef) {
        let value = local_value(local);
        self.stack.push(StackEntry { declaration: Some(local.clone()), assignment: value });
        let depth = self.depth();
        local_set_offset(local, depth);
    }
    pub fn push_genarray(&mut self, array: &NodeRef) {
        self.stack.push(StackEntry { declaration: Some(array.clone()), assignment: None });
        let depth = self.depth();
        genarray_set_offset(array, depth);
    }
    pub fn pop(&mut self) -> Result<(), String> {
        if self.stack.pop().is_none() {
            return Err("null".to_string());
        }
        Ok(())
    }
    pub fn pop_as_temp(&mut self) -> Result<Option<NodeRef>, String> {
        let entry = self.stack.pop().ok_or("null")?;
        let uses = match &entry.declaration {
            Some(d) => d.borrow().uses.len(),
            None => panic!("null declaration"),
        };
        if uses == 0 {
            return Ok(entry.assignment);
        }
        panic!("null");
    }
    pub fn pop_name(&mut self) -> Result<Option<NodeRef>, String> {
        if self.stack.is_empty() {
            return Err("null".to_string());
        }
        let value = self.stack.last().unwrap().declaration.clone();
        self.stack.pop();
        Ok(value)
    }
    pub fn pop_value(&mut self) -> Result<Option<NodeRef>, String> {
        if self.stack.is_empty() {
            return Err("null".to_string());
        }
        let value = self.stack.last().unwrap().assignment.clone();
        self.stack.pop();
        Ok(value)
    }
    pub fn peek_name(&self) -> Option<NodeRef> {
        self.stack.last().and_then(|e| e.declaration.clone())
    }
    fn locate(&self, offset: i64) -> Option<(bool, usize)> {
        if offset < 0 {
            let idx = ((-offset) / 4 - 1) as usize;
            if idx < self.stack.len() {
                Some((true, idx))
            } else {
                None
            }
        } else {
            let argidx = (offset - 12) / 4;
            if argidx < 0 || argidx as usize >= self.args.len() {
                None
            } else {
                Some((false, argidx as usize))
            }
        }
    }
    pub fn get_name(&self, offset: i64) -> Option<NodeRef> {
        match self.locate(offset) {
            Some((true, idx)) => self.stack[idx].declaration.clone(),
            Some((false, idx)) => self.args[idx].declaration.clone(),
            None => None,
        }
    }
    pub fn nargs(&self) -> usize {
        self.args.len()
    }
    pub fn depth(&self) -> i64 {
        -((self.stack.len() as i64) * 4)
    }
    pub fn pri(&self) -> Option<NodeRef> {
        self.pri.clone()
    }
    pub fn alt(&self) -> Option<NodeRef> {
        self.alt.clone()
    }
    pub fn reg(&self, reg: Register) -> Option<NodeRef> {
        if reg == Register::Pri {
            self.pri.clone()
        } else {
            self.alt.clone()
        }
    }
    pub fn set_reg(&mut self, reg: Register, node: Option<NodeRef>) {
        if reg == Register::Pri {
            self.pri = node;
        } else {
            self.alt = node;
        }
    }
    pub fn set_entry(&mut self, offset: i64, value: Option<NodeRef>) {
        match self.locate(offset) {
            Some((true, idx)) => self.stack[idx].assignment = value,
            Some((false, idx)) => self.args[idx].assignment = value,
            None => {
                // Java entry() creates a temporary out-of-range entry when reading,
                // but writing to it would be lost as well.
            }
        }
    }
    pub fn init_entry(&mut self, offset: i64, local: NodeRef) {
        match self.locate(offset) {
            Some((true, idx)) => {
                self.stack[idx].declaration = Some(local);
                self.stack[idx].assignment = None;
            }
            Some((false, idx)) => {
                self.args[idx].declaration = Some(local);
                self.args[idx].assignment = None;
            }
            None => {}
        }
    }
}

// ---- NodeGraph ----

pub struct NodeGraph {
    pub file: Rc<RefCell<crate::pawnfile::PawnFile>>,
    pub blocks: Vec<NodeBlockRef>,
    pub name_counter: std::cell::Cell<i32>,
    pub function: Option<FuncRef>,
}

impl NodeGraph {
    pub fn new(file: Rc<RefCell<crate::pawnfile::PawnFile>>, blocks: Vec<NodeBlockRef>) -> NodeGraph {
        let pc = blocks[0].borrow().lir.borrow().pc;
        let function = file.borrow().lookup_function(pc);
        NodeGraph { file, blocks, name_counter: std::cell::Cell::new(0), function }
    }
    pub fn temp_name(&self) -> String {
        let v = self.name_counter.get() + 1;
        self.name_counter.set(v);
        format!("var{}", v)
    }
    pub fn num_blocks(&self) -> usize {
        self.blocks.len()
    }
    pub fn block(&self, i: usize) -> NodeBlockRef {
        self.blocks[i].clone()
    }
}
