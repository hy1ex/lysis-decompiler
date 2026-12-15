use crate::model::*;
use crate::nodes::*;
use crate::types::{CellType, PawnType, TypeSet, TypeUnit, TypeUnitKind};
use std::cell::RefCell;
use std::rc::Rc;

pub fn expect_op(n: &NodeRef, i: usize) -> NodeRef {
    match node_get_operand(n, i) {
        Some(v) => v,
        None => panic!("null"),
    }
}

fn same(a: &NodeRef, b: &NodeRef) -> bool {
    Rc::ptr_eq(a, b)
}

pub fn signature_args(node: &NodeRef) -> Option<Vec<Argument>> {
    match node_type(node) {
        NodeType::Call => {
            let f = call_function(node).expect("null");
            let r = f.borrow().sig.args.clone();
            r
        }
        NodeType::SysReq => {
            let n = sysreq_native(node).expect("null");
            let r = n.borrow().sig.args.clone();
            r
        }
        _ => None,
    }
}

pub fn signature_is_string_return(node: &NodeRef) -> bool {
    match node_type(node) {
        NodeType::Call => call_function(node).expect("null").borrow().sig.is_string_return(),
        NodeType::SysReq => sysreq_native(node).expect("null").borrow().sig.is_string_return(),
        _ => false,
    }
}

// -------------------- NodeAnalysis --------------------

pub fn remove_guards(graph: &NodeGraph) {
    for bi in (0..graph.num_blocks()).rev() {
        let block = graph.block(bi);
        let mut cur = nb_last(&block);
        while node_type(&cur) != NodeType::Sentinel {
            let prev = node_prev(&cur).expect("null");
            if node_guard(&cur) {
                if !node_idempotent(&cur) { panic!("null"); }
                node_remove_from_use_chains(&cur);
                list_remove(&cur);
                cur = prev;
                continue;
            }
            cur = prev;
        }
    }
}

fn is_const_or_localref_const(v: &NodeRef) -> bool {
    if node_type(v) == NodeType::Constant {
        return true;
    }
    if node_type(v) == NodeType::LocalRef {
        if let Some(op0) = node_get_operand(v, 0) {
            if let Some(op00) = node_get_operand(&op0, 0) {
                return node_type(&op00) == NodeType::Constant;
            }
        }
    }
    false
}

fn remove_dead_code_in_block(block: &NodeBlockRef) {
    let mut cur = nb_last(block);
    loop {
        if node_type(&cur) == NodeType::Sentinel {
            break;
        }
        let node = cur.clone();
        let prev = node_prev(&node).expect("null");
        if node_type(&node) == NodeType::DeclareLocal {
            let decl = node.clone();
            let uses = node_uses_len(&decl);
            if local_var(&decl).is_none() && (uses == 0 || (uses == 1 && local_value(&decl).is_some())) {
                if uses == 1 {
                    let (user, index) = node_use_get(&decl, 0);
                    let value = local_value(&decl);
                    let keep = match &value {
                        Some(v) => is_const_or_localref_const(v),
                        None => false,
                    };
                    if keep {
                        cur = prev;
                        continue;
                    }
                    node_replace_operand(&user, index, value);
                }
                node_remove_from_use_chains(&decl);
                list_remove(&decl);
                cur = prev;
                continue;
            }
        }

        if node_type(&node) == NodeType::Store {
            let op0 = node_get_operand(&node, 0);
            if let Some(op0) = op0 {
                if node_type(&op0) == NodeType::Heap && node_uses_len(&op0) == 1 {
                    node_remove_from_use_chains(&node);
                    list_remove(&node);
                    cur = prev;
                    if node_type(&cur) == NodeType::Sentinel {
                        break;
                    }
                }
            }
        }

        if !node_idempotent(&cur) || node_guard(&cur) || node_uses_len(&cur) > 0 {
            cur = node_prev(&cur).expect("null");
            continue;
        }
        node_remove_from_use_chains(&cur);
        let p = node_prev(&cur).expect("null");
        list_remove(&cur);
        cur = p;
    }
}

pub fn remove_dead_code(graph: &NodeGraph) {
    for bi in (0..graph.num_blocks()).rev() {
        remove_dead_code_in_block(&graph.block(bi));
    }
}

fn is_array_ts(ts: &TypeSet) -> bool {
    if ts.num_types() != 1 {
        return false;
    }
    let tu = ts.get(0);
    if tu.kind == TypeUnitKind::Array {
        return true;
    }
    if tu.kind == TypeUnitKind::Reference {
        let inner = tu.inner();
        if inner.kind == TypeUnitKind::Array && inner.ptype.is_some() {
            return true;
        }
    }
    false
}

fn guess_array_base(op1: &NodeRef, op2: &NodeRef) -> Option<NodeRef> {
    if node_used_as_array_index(op1) {
        return Some(op2.clone());
    }
    if node_used_as_array_index(op2) {
        return Some(op1.clone());
    }
    let t1 = node_type(op1);
    if t1 == NodeType::ArrayRef || t1 == NodeType::LocalRef || is_array_ts(&node_type_set(op1)) {
        return Some(op1.clone());
    }
    let t2 = node_type(op2);
    if t2 == NodeType::ArrayRef || t2 == NodeType::LocalRef || is_array_ts(&node_type_set(op2)) {
        return Some(op2.clone());
    }
    if t1 == NodeType::Load {
        if let Some(from) = node_get_operand(op1, 0) {
            if node_type(&from) == NodeType::ArrayRef {
                return Some(op1.clone());
            }
        }
    }
    if t2 == NodeType::Load {
        if let Some(from) = node_get_operand(op2, 0) {
            if node_type(&from) == NodeType::ArrayRef {
                return Some(op2.clone());
            }
        }
    }
    None
}

fn is_really_likely_array_compute(node: &NodeRef, abase: &NodeRef) -> bool {
    let bt = node_type(abase);
    if bt == NodeType::ArrayRef {
        return true;
    }
    if bt == NodeType::Load {
        if let Some(from) = node_get_operand(abase, 0) {
            if node_type(&from) == NodeType::ArrayRef {
                return true;
            }
        }
    }
    if is_array_ts(&node_type_set(abase)) {
        return true;
    }
    for (user, _) in node_uses(node) {
        let ut = node_type(&user);
        if ut == NodeType::Store || ut == NodeType::Load {
            return true;
        }
    }
    false
}

fn should_operants_be_switched(abase: &NodeRef, index: &NodeRef, _binary: &NodeRef) -> bool {
    if node_type(abase) != NodeType::Load || node_type(index) != NodeType::Load {
        return false;
    }
    let a0 = node_get_operand(abase, 0);
    if let Some(a0) = a0 {
        if same(&a0, index) {
            if let Some(i0) = node_get_operand(index, 0) {
                if node_type(&i0) == NodeType::DeclareLocal {
                    return true;
                }
            }
        }
    }
    false
}

pub fn has_enough_array_dimensions(check: &NodeRef, num_dims: i32) -> bool {
    match node_type(check) {
        NodeType::Load => {
            let from = expect_op(check, 0);
            has_enough_array_dimensions(&from, num_dims)
        }
        NodeType::DeclareLocal => {
            if let Some(var) = local_var(check) {
                let vb = var.borrow();
                if let Some(dims) = &vb.dims {
                    if (dims.len() as i32) < num_dims {
                        return true;
                    }
                }
            }
            false
        }
        NodeType::Global => {
            if let Some(var) = global_var(check) {
                let vb = var.borrow();
                if let Some(dims) = &vb.dims {
                    if (dims.len() as i32) < num_dims {
                        return true;
                    }
                }
            }
            false
        }
        NodeType::GenArray => {
            if let Some(var) = genarray_var(check) {
                let vb = var.borrow();
                if let Some(dims) = &vb.dims {
                    if (dims.len() as i32) < num_dims {
                        return true;
                    }
                }
            }
            false
        }
        NodeType::Constant => {
            if node_uses_len(check) == 1 {
                let (user, _) = node_use_get(check, 0);
                if node_type(&user) == NodeType::Binary {
                    let op0 = expect_op(&user, 0);
                    return has_enough_array_dimensions(&op0, num_dims);
                }
            }
            false
        }
        _ => false,
    }
}

fn collapse_array_references_block(block: &NodeBlockRef) -> bool {
    let mut changed = false;
    let mut cur = nb_last(block);
    while node_type(&cur) != NodeType::Sentinel {
        let node = cur.clone();
        let nt = node_type(&node);
        if nt == NodeType::Store || nt == NodeType::Load {
            let op0 = expect_op(&node, 0);
            if node_type(&op0) != NodeType::ArrayRef && is_array_ts(&node_type_set(&op0)) {
                let index0 = new_constant_pc(0);
                let aref0 = new_array_ref(op0, index0.clone(), 0);
                list_insert_before(&node, &index0);
                list_insert_before(&node, &aref0);
                node_replace_operand(&node, 0, Some(aref0));
                changed = true;
                cur = node_prev(&node).expect("null");
                continue;
            }
        }

        if nt != NodeType::Binary {
            cur = node_prev(&node).expect("null");
            continue;
        }
        if binary_spop(&node) != SPOpcode::add {
            cur = node_prev(&node).expect("null");
            continue;
        }
        let lhs = expect_op(&node, 0);
        let rhs = expect_op(&node, 1);
        let abase_opt = guess_array_base(&lhs, &rhs);
        let abase_opt = match abase_opt {
            Some(b) => b,
            None => {
                cur = node_prev(&node).expect("null");
                continue;
            }
        };
        let mut abase = abase_opt.clone();
        let mut index = if same(&abase, &lhs) { rhs.clone() } else { lhs.clone() };

        if should_operants_be_switched(&abase, &index, &node) {
            abase = rhs.clone();
            index = lhs.clone();
        }

        if !is_really_likely_array_compute(&node, &abase) {
            cur = node_prev(&node).expect("null");
            continue;
        }

        if node_type(&abase) == NodeType::Load {
            let load = abase.clone();
            if let Some(from) = node_get_operand(&load, 0) {
                if node_type(&from) == NodeType::ArrayRef
                    && node_uses_len(&node) == 1
                    && node_type(&index) == NodeType::Constant
                {
                    let (user, _) = node_use_get(&node, 0);
                    if node_type(&user) == NodeType::Store {
                        if let Some(store_rhs) = node_get_operand(&user, 1) {
                            if same(&store_rhs, &node) {
                                cur = node_prev(&node).expect("null");
                                continue;
                            }
                        }
                    }
                }
            }
        }

        let mut num_dims = 1;
        let mut check = abase.clone();
        while node_type(&check) == NodeType::Load {
            let from = expect_op(&check, 0);
            if node_type(&from) != NodeType::ArrayRef {
                break;
            }
            num_dims += 1;
            let lhs_of_ref = expect_op(&from, 0);
            check = lhs_of_ref;
        }
        if has_enough_array_dimensions(&check, num_dims) {
            cur = node_prev(&node).expect("null");
            continue;
        }

        if node_type(&index) == NodeType::Load {
            if let Some(i0) = node_get_operand(&index, 0) {
                if same(&i0, &abase) {
                    let prev_of_node = node_prev(&node).expect("null");
                    node_replace_all_uses_with(&node, &index);
                    node_remove_from_use_chains(&node);
                    list_remove(&node);
                    cur = prev_of_node;
                    changed = true;
                    continue;
                }
            }
        }

        if node_type(&index) == NodeType::Constant {
            node_set_used_as_array_index(&index);
        }

        let aref = new_array_ref(abase, index, 2);
        node_replace_all_uses_with(&node, &aref);
        node_remove_from_use_chains(&node);
        let prev_of_node = node_prev(&node).expect("null");
        list_remove(&node);
        // Matches Java: iterator advanced to prev node, then insertBefore(iter.node(), aref).
        list_insert_before(&prev_of_node, &aref);
        changed = true;
        cur = node_prev(&prev_of_node).expect("null");
        continue;
    }
    changed
}

pub fn collapse_array_references(graph: &NodeGraph) {
    loop {
        let mut changed = false;
        for bi in (0..graph.num_blocks()).rev() {
            changed |= collapse_array_references_block(&graph.block(bi));
        }
        if !changed {
            break;
        }
    }
}

pub fn coalesce_loads_and_declarations(graph: &NodeGraph) {
    for bi in 0..graph.num_blocks() {
        let block = graph.block(bi);
        let mut cur = nb_first(&block);
        while node_type(&cur) != NodeType::Sentinel {
            let node = cur.clone();
            if node_type(&node) == NodeType::DeclareLocal {
                let next = node_next(&node).expect("null");
                if node_type(&next) == NodeType::Store {
                    let store = next.clone();
                    let s0 = node_get_operand(&store, 0);
                    let s1 = node_get_operand(&store, 1);
                    let op0_is_local = match &s0 {
                        Some(v) => same(v, &node),
                        None => false,
                    };
                    let rhs_not_unary = match &s1 {
                        Some(v) => node_type(v) != NodeType::Unary,
                        None => true,
                    };
                    if op0_is_local && rhs_not_unary {
                        let rhs = s1.expect("null");
                        let replacement = if store_spop(&store) != SPOpcode::nop {
                            let lv = node_get_operand(&node, 0);
                            alloc_node(DKind::Binary { spop: store_spop(&store) }, vec![lv, Some(rhs)])
                        } else {
                            rhs
                        };
                        node_replace_operand(&node, 0, Some(replacement));
                        node_remove_from_use_chains(&store);
                        let next_after = node_next(&store).unwrap_or_else(|| {
                            let s = block.borrow().sentinel.clone();
                            s
                        });
                        list_remove(&store);
                        cur = next_after;
                        continue;
                    }
                }
            }
            cur = node_next(&node).unwrap_or_else(|| {
                let s = block.borrow().sentinel.clone();
                s
            });
        }
    }
}

fn coalesce_load_stores_block(block: &NodeBlockRef) {
    let mut cur = nb_last(block);
    while node_type(&cur) != NodeType::Sentinel {
        let node = cur.clone();
        if node_type(&node) != NodeType::Store {
            cur = node_prev(&node).expect("null");
            continue;
        }
        let store = node.clone();
        let mut coalesce: Option<NodeRef> = None;
        let rhs = expect_op(&store, 1);
        if node_type(&rhs) == NodeType::Binary {
            let rhs_bin = rhs.clone();
            let lhs_of_rhs = expect_op(&rhs_bin, 0);
            let store_lhs = expect_op(&store, 0);
            if node_type(&lhs_of_rhs) == NodeType::Load {
                let load_node = lhs_of_rhs.clone();
                if let Some(load_from) = node_get_operand(&load_node, 0) {
                    if same(&load_from, &store_lhs) {
                        coalesce = node_get_operand(&rhs_bin, 1);
                    } else if node_type(&load_from) == NodeType::ArrayRef
                        && node_type(&store_lhs) == NodeType::Load
                    {
                        let aref = load_from.clone();
                        let store_lhs_load = store_lhs.clone();
                        let aref_base = expect_op(&aref, 0);
                        let aref_index = expect_op(&aref, 1);
                        if same(&aref_base, &store_lhs_load)
                            && node_type(&aref_index) == NodeType::Constant
                            && constant_value(&aref_index) == 0
                        {
                            coalesce = node_get_operand(&rhs_bin, 1);
                            node_replace_operand(&store, 0, Some(aref));
                        }
                    }
                }
            }
            if coalesce.is_some() {
                store_make_op(&store, binary_spop(&rhs_bin));
            }
        } else if node_type(&rhs) == NodeType::Load {
            let r0 = node_get_operand(&rhs, 0);
            let store_lhs = node_get_operand(&store, 0);
            let matched = match (&r0, &store_lhs) {
                (Some(a), Some(b)) => same(a, b),
                _ => false,
            };
            if matched {
                let p = node_prev(&store).expect("null");
                if node_type(&p) == NodeType::IncDec {
                    if let Some(p0) = node_get_operand(&p, 0) {
                        if same(&p0, &rhs) {
                            node_remove_from_use_chains(&store);
                            list_remove(&store);
                            // iterator now points at the IncDec
                            let inner = node_get_operand(&p, 0).expect("null");
                            let inner0 = node_get_operand(&inner, 0);
                            node_replace_operand(&p, 0, inner0);
                            if let Some(c) = &coalesce {
                                node_replace_operand(&store, 1, Some(c.clone()));
                            }
                            cur = node_prev(&p).expect("null");
                            continue;
                        }
                    }
                }
            }
        }
        if let Some(c) = &coalesce {
            node_replace_operand(&store, 1, Some(c.clone()));
        }
        cur = node_prev(&node).expect("null");
    }
}

pub fn coalesce_load_stores(graph: &NodeGraph) {
    for bi in 0..graph.num_blocks() {
        coalesce_load_stores_block(&graph.block(bi));
    }
}

pub fn handle_memcopys(graph: &NodeGraph) {
    for bi in 0..graph.num_blocks() {
        let block = graph.block(bi);
        let mut cur = nb_first(&block);
        while node_type(&cur) != NodeType::Sentinel {
            let node = cur.clone();
            let next = node_next(&node).unwrap_or_else(|| block.borrow().sentinel.clone());
            if node_type(&node) == NodeType::MemCopy {
                let mcpy = node.clone();
                let mfrom = expect_op(&mcpy, 1);
                let mto = expect_op(&mcpy, 0);
                let ft = node_type(&mfrom);
                let tt = node_type(&mto);
                if ft == NodeType::Load && tt == NodeType::DeclareLocal {
                    let load = mfrom.clone();
                    let local = mto.clone();
                    let arr = match local_var(&local) {
                        Some(v) => v.borrow().vtype == VariableType::Array,
                        None => false,
                    };
                    if arr {
                        let store = new_store(Some(local), Some(load));
                        list_insert_after(&node, &store);
                    }
                } else if ft == NodeType::ArrayRef && tt == NodeType::Load {
                    let arrayref = mfrom.clone();
                    let load = mto.clone();
                    let store = new_store(Some(load), Some(arrayref));
                    list_insert_after(&node, &store);
                } else if ft == NodeType::DeclareLocal && tt == NodeType::ArrayRef {
                    let local = mfrom.clone();
                    let arrayref = mto.clone();
                    let store = new_store(Some(local), Some(arrayref));
                    list_insert_after(&node, &store);
                } else if ft == NodeType::DeclareLocal && tt == NodeType::DeclareLocal {
                    let local_from = mfrom.clone();
                    let local_to = mto.clone();
                    let arr_from = match local_var(&local_from) {
                        Some(v) => v.borrow().vtype == VariableType::Array,
                        None => false,
                    };
                    let arr_to = match local_var(&local_to) {
                        Some(v) => v.borrow().vtype == VariableType::Array,
                        None => false,
                    };
                    if arr_from && arr_to {
                        let store = new_store(Some(local_to), Some(local_from));
                        list_insert_after(&node, &store);
                    }
                } else if ft == NodeType::Constant && tt == NodeType::Constant {
                    let con_from = mfrom.clone();
                    let con_to = mto.clone();
                    let cf = constant_value(&con_from);
                    let ct = constant_value(&con_to);
                    if cf > 0 && ct > 0 {
                        let mut global_from = graph.file.borrow().lookup_global(cf);
                        if global_from.is_none() {
                            global_from = graph.file.borrow().lookup_variable(
                                constant_pc(&con_from),
                                cf,
                                Scope::Static,
                            );
                        }
                        let mut global_to = graph.file.borrow().lookup_global(ct);
                        if global_to.is_none() {
                            global_to = graph.file.borrow().lookup_variable(
                                constant_pc(&con_to),
                                ct,
                                Scope::Static,
                            );
                        }
                        if global_from.is_some() && global_to.is_some() {
                            let dglobal_from = new_global(global_from);
                            let load_from = new_load(Some(dglobal_from.clone()));
                            let declare_from = new_declare_local(constant_pc(&con_from), Some(load_from.clone()));
                            list_insert_after(&node, &dglobal_from);
                            list_insert_after(&dglobal_from, &load_from);
                            list_insert_after(&load_from, &declare_from);
                            let dglobal_to = new_global(global_to);
                            let load_to = new_load(Some(dglobal_to.clone()));
                            let declare_to = new_declare_local(constant_pc(&con_to), Some(load_to.clone()));
                            list_insert_after(&declare_from, &dglobal_to);
                            list_insert_after(&dglobal_to, &load_to);
                            list_insert_after(&load_to, &declare_to);
                            let store = new_store(Some(declare_to.clone()), Some(declare_from));
                            list_insert_after(&declare_to, &store);
                        }
                    }
                } else if (ft == NodeType::Constant && tt == NodeType::DeclareLocal)
                    || (ft == NodeType::DeclareLocal && tt == NodeType::Constant)
                {
                    let (con, local, from_is_const) = if ft == NodeType::Constant {
                        (mfrom.clone(), mto.clone(), true)
                    } else {
                        (mto.clone(), mfrom.clone(), false)
                    };
                    let cv = constant_value(&con);
                    let local_var_opt = local_var(&local);
                    let is_arr = match &local_var_opt {
                        Some(v) => v.borrow().vtype == VariableType::Array,
                        None => false,
                    };
                    if cv > 0 && is_arr {
                        let mut global = graph.file.borrow().lookup_global(cv);
                        if global.is_none() {
                            global = graph.file.borrow().lookup_variable(constant_pc(&con), cv, Scope::Static);
                        }
                        if global.is_none() {
                            let ia = new_inline_array(cv, memcopy_bytes(&mcpy));
                            list_insert_after(&node, &ia);
                            let var = local_var_opt.expect("null");
                            let tu = TypeUnit::from_variable(&var.borrow()).expect("null");
                            node_add_type(&ia, tu);
                            let lb = node_block(&local).expect("null");
                            let cb = node_block(&con).expect("null");
                            let same_lir = {
                                let a = lb.borrow().lir.borrow().id;
                                let b = cb.borrow().lir.borrow().id;
                                a == b
                            };
                            if same_lir {
                                node_replace_operand(&local, 0, Some(ia));
                            } else {
                                let store = new_store(Some(local.clone()), Some(ia.clone()));
                                list_insert_after(&ia, &store);
                            }
                        } else {
                            let dglobal = new_global(global);
                            let load = new_load(Some(dglobal.clone()));
                            let declare = new_declare_local(constant_pc(&con), Some(load.clone()));
                            list_insert_after(&node, &dglobal);
                            list_insert_after(&dglobal, &load);
                            list_insert_after(&load, &declare);
                            if from_is_const {
                                let store = new_store(Some(local.clone()), Some(declare.clone()));
                                list_insert_after(&declare, &store);
                            } else {
                                let store = new_store(Some(declare.clone()), Some(local.clone()));
                                list_insert_after(&declare, &store);
                            }
                        }
                    }
                }
            }
            cur = next;
        }
    }
}

fn analyze_heap_node(block: &NodeBlockRef, node: &NodeRef) -> bool {
    let uses = node_uses(node);
    if uses.len() == 2 {
        let last_use = uses[1].clone();
        let first_use = uses[0].clone();
        let lt = node_type(&last_use.0);
        if (lt == NodeType::Call || lt == NodeType::SysReq)
            && node_type(&first_use.0) == NodeType::Store
            && first_use.1 == 0
        {
            let v = node_get_operand(&first_use.0, 1);
            node_replace_operand(&last_use.0, last_use.1, v);
            return true;
        }
        if (lt == NodeType::Call || lt == NodeType::SysReq)
            && node_type(&first_use.0) == NodeType::MemCopy
            && first_use.1 == 0
        {
            let memcopy = first_use.0.clone();
            let cv = node_get_operand(&memcopy, 1).expect("null");
            let ia = new_inline_array(constant_value(&cv), memcopy_bytes(&memcopy));
            list_insert_after(node, &ia);
            node_replace_operand(&last_use.0, last_use.1, Some(ia.clone()));
            let args = signature_args(&last_use.0);
            if let Some(args) = args {
                if last_use.1 < args.len() {
                    let tu = TypeUnit::from_argument(&args[last_use.1]);
                    if let Some(tu) = tu {
                        node_add_type(&ia, tu);
                    }
                }
            }
            return true;
        }
        if node_type(&last_use.0) == NodeType::Store
            && node_type(&first_use.0) == NodeType::Phi
            && node_num_operands(&first_use.0) == 2
        {
            let next = node_next(node).expect("null");
            if node_type(&next) == NodeType::Call {
                node_replace_operand(&last_use.0, last_use.1, Some(next));
                return true;
            }
        }
    } else if uses.len() == 1 {
        let use_pair = uses[0].clone();
        let ut = node_type(&use_pair.0);
        if ut == NodeType::SysReq || ut == NodeType::Call {
            let mut next = node.clone();
            while !same(&next, &use_pair.0) {
                if node_type(&next) == NodeType::Call {
                    break;
                }
                next = node_next(&next).expect("null");
            }
            if node_type(&next) == NodeType::Call {
                let call = next;
                if signature_is_string_return(&call) {
                    node_replace_operand(&use_pair.0, use_pair.1, Some(call));
                    return true;
                }
            }
        }
    }
    false
}

pub fn analyze_heap_usage(graph: &NodeGraph) {
    for bi in 0..graph.num_blocks() {
        let block = graph.block(bi);
        let mut cur = nb_last(&block);
        while node_type(&cur) != NodeType::Sentinel {
            let node = cur.clone();
            let prev = node_prev(&node).expect("null");
            if node_type(&node) == NodeType::Heap {
                if analyze_heap_node(&block, &node) {
                    list_remove(&node);
                }
            }
            cur = prev;
        }
    }
}

// -------------------- NodeRewriter --------------------

pub struct NodeRewriter<'a> {
    pub graph: &'a NodeGraph,
}

impl<'a> NodeRewriter<'a> {
    pub fn rewrite(&self) -> Result<(), String> {
        for i in 0..self.graph.num_blocks() {
            self.rewrite_block(&self.graph.block(i));
        }
        Ok(())
    }

    fn rewrite_block(&self, block: &NodeBlockRef) {
        let mut cur = nb_first(block);
        while node_type(&cur) != NodeType::Sentinel {
            let node = cur.clone();
            let next_after = node_next(&node).expect("null");
            let mut replaced: Option<NodeRef> = None;

            match node_type(&node) {
                NodeType::SysReq => {
                    let native = sysreq_native(&node).expect("null");
                    let native_name = native.borrow().sig.name.clone();
                    if node_num_operands(&node) == 1 && native_name == "__FLOAT_NOT__" {
                        let op0 = expect_op(&node, 0);
                        node_add_type(&op0, TypeUnit::new_cell(PawnType::from_cell(CellType::Float)));
                        let unary = new_unary(SPOpcode::not, op0);
                        node_replace_all_uses_with(&node, &unary);
                        node_remove_from_use_chains(&node);
                        replaced = Some(unary);
                    }
                    if replaced.is_none() && node_num_operands(&node) == 2 {
                        let spop = match native_name.as_str() {
                            "FloatAdd" => Some(SPOpcode::add),
                            "FloatSub" => Some(SPOpcode::sub),
                            "FloatMul" => Some(SPOpcode::smul),
                            "FloatDiv" => Some(SPOpcode::sdiv_alt),
                            "__FLOAT_GT__" => Some(SPOpcode::sgrtr),
                            "__FLOAT_GE__" => Some(SPOpcode::sgeq),
                            "__FLOAT_LT__" => Some(SPOpcode::sless),
                            "__FLOAT_LE__" => Some(SPOpcode::sleq),
                            "__FLOAT_EQ__" => Some(SPOpcode::eq),
                            "__FLOAT_NE__" => Some(SPOpcode::neq),
                            _ => None,
                        };
                        if let Some(spop) = spop {
                            let o0 = expect_op(&node, 0);
                            let o1 = expect_op(&node, 1);
                            let (lhs, rhs) = if (spop == SPOpcode::add || spop == SPOpcode::smul)
                                && node_type(&o0) == NodeType::DeclareLocal
                            {
                                (o1.clone(), o0.clone())
                            } else {
                                (o0.clone(), o1.clone())
                            };
                            let binary = new_binary(spop, lhs, rhs);
                            node_add_type(&o0, TypeUnit::new_cell(PawnType::from_cell(CellType::Float)));
                            node_add_type(&o1, TypeUnit::new_cell(PawnType::from_cell(CellType::Float)));
                            node_replace_all_uses_with(&node, &binary);
                            node_remove_from_use_chains(&node);
                            replaced = Some(binary);
                        }
                    }
                }
                NodeType::Phi => {
                    let phi = node.clone();
                    let phi_block = node_block(&phi).expect("null");
                    let idom_lir = phi_block.borrow().lir.borrow().idom.clone().expect("null");
                    let idom_block = self.graph.block(idom_lir.borrow().id);
                    let name = new_temp_name(&self.graph.temp_name());
                    nb_prepend(&idom_block, &name);
                    let n = node_num_operands(&phi);
                    for i in 0..n {
                        let input = node_get_operand(&phi, i);
                        let store = new_store(Some(name.clone()), input);
                        let pred_lir = phi_block.borrow().lir.borrow().predecessors.get(i).cloned().expect("null");
                        let pred = self.graph.block(pred_lir.borrow().id);
                        nb_prepend(&pred, &store);
                    }
                    node_replace_all_uses_with(&phi, &name);
                }
                NodeType::Call => {
                    let f = call_function(&node).expect("null");
                    let fname = f.borrow().sig.name.clone();
                    let chars: Vec<char> = fname.chars().collect();
                    if chars.len() >= 8 {
                        let prefix: String = chars[0..8].iter().collect();
                        if prefix == "operator" {
                            let mut op = String::new();
                            for i in 8..chars.len() {
                                if chars[i] == '(' {
                                    break;
                                }
                                op.push(chars[i]);
                            }
                            let spop = if node_num_operands(&node) == 2 {
                                match op.as_str() {
                                    ">" => SPOpcode::sgrtr,
                                    ">=" => SPOpcode::sgeq,
                                    "<" => SPOpcode::sless,
                                    "<=" => SPOpcode::sleq,
                                    "==" => SPOpcode::eq,
                                    "!=" => SPOpcode::neq,
                                    "+" => SPOpcode::add,
                                    "-" => SPOpcode::sub,
                                    "*" => SPOpcode::smul,
                                    "/" => SPOpcode::sdiv_alt,
                                    _ => panic!("unknown operator ({})", op),
                                }
                            } else {
                                match op.as_str() {
                                    "-" => SPOpcode::neg,
                                    "!" => SPOpcode::not,
                                    "++" => SPOpcode::inc,
                                    "--" => SPOpcode::dec,
                                    _ => panic!("unknown operator ({})", op),
                                }
                            };
                            let op0 = expect_op(&node, 0);
                            let rep: NodeRef = match spop {
                                SPOpcode::sgeq
                                | SPOpcode::sleq
                                | SPOpcode::sgrtr
                                | SPOpcode::sless
                                | SPOpcode::eq
                                | SPOpcode::neq
                                | SPOpcode::add
                                | SPOpcode::sub
                                | SPOpcode::smul
                                | SPOpcode::sdiv_alt => {
                                    let op1 = expect_op(&node, 1);
                                    new_binary(spop, op0, op1)
                                }
                                SPOpcode::inc | SPOpcode::dec => {
                                    let binop = if spop == SPOpcode::inc { SPOpcode::add } else { SPOpcode::sub };
                                    new_binary(binop, op0, new_float(1.0))
                                }
                                SPOpcode::neg | SPOpcode::not => new_unary(spop, op0),
                                _ => panic!("unknown spop"),
                            };
                            node_replace_all_uses_with(&node, &rep);
                            node_remove_from_use_chains(&node);
                            replaced = Some(rep);
                        }
                    }
                }
                _ => {}
            }

            if replaced.is_some() {
                let repl = replaced.unwrap();
                list_replace(&node, &repl);
                node_set_block(&repl, block);
                cur = next_after;
                continue;
            }
            cur = next_after;
        }
    }
}

// -------------------- NodeRenamer --------------------

pub struct NodeRenamer<'a> {
    pub graph: &'a NodeGraph,
}

impl<'a> NodeRenamer<'a> {
    pub fn rename(&self) {
        for i in 0..self.graph.num_blocks() {
            self.rename_block(&self.graph.block(i));
        }
    }

    fn rename_block(&self, block: &NodeBlockRef) {
        let sentinel = block.borrow().sentinel.clone();
        let mut cur = nb_first(block);
        while node_type(&cur) != NodeType::Sentinel {
            let node = cur.clone();
            let next_after = node_next(&node).unwrap_or_else(|| sentinel.clone());
            let nt = node_type(&node);
            match nt {
                NodeType::TempName
                | NodeType::Jump
                | NodeType::JumpCondition
                | NodeType::Store
                | NodeType::Return
                | NodeType::IncDec
                | NodeType::DeclareStatic
                | NodeType::Switch
                | NodeType::GenArray
                | NodeType::Label => {
                    cur = next_after;
                    continue;
                }
                NodeType::DeclareLocal => {
                    if local_var(&node).is_none() {
                        let uses = node_uses_len(&node);
                        if uses <= 1 {
                            if uses == 1 {
                                let (user, index) = node_use_get(&node, 0);
                                let val = local_value(&node);
                                node_replace_operand(&user, index, val);
                            }
                            list_remove(&node);
                            cur = next_after;
                            continue;
                        }
                        let name = new_temp_name(&self.graph.temp_name());
                        node_replace_all_uses_with(&node, &name);
                        let val = local_value(&node);
                        temp_name_init(&name, val);
                        list_replace(&node, &name);
                        node_set_block(&name, block);
                        cur = next_after;
                        continue;
                    }
                    cur = next_after;
                    continue;
                }
                NodeType::SysReq | NodeType::Call => {
                    let uses = node_uses_len(&node);
                    if uses <= 1 {
                        if uses == 1 {
                            list_remove(&node);
                        }
                        cur = next_after;
                        continue;
                    }
                }
                NodeType::Constant => {
                    list_remove(&node);
                    cur = next_after;
                    continue;
                }
                _ => {
                    if node_uses_len(&node) <= 1 {
                        list_remove(&node);
                        cur = next_after;
                        continue;
                    }
                }
            }

            if node_uses_len(&node) == 2 {
                let (first_node, first_idx) = node_use_get(&node, 0);
                let (second_node, second_idx) = node_use_get(&node, 1);
                let ft = node_type(&first_node);
                let st = node_type(&second_node);
                if ft == NodeType::Store && (st == NodeType::Binary || st == NodeType::JumpCondition) {
                    node_replace_operand(&second_node, second_idx, Some(first_node.clone()));
                    list_remove(&first_node);
                    cur = node_next(&node).unwrap_or_else(|| sentinel.clone());
                    list_remove(&node);
                    continue;
                }
                if ft == NodeType::Binary && st == NodeType::Binary {
                    if node_uses_len(&first_node) == 1 && node_uses_len(&second_node) == 1 {
                        let (fu0_node, _) = node_use_get(&first_node, 0);
                        let (su0_node, _) = node_use_get(&second_node, 0);
                        if same(&fu0_node, &su0_node) && node_type(&fu0_node) == NodeType::Binary {
                            let connector = fu0_node.clone();
                            if binary_spop(&connector) == SPOpcode::and {
                                if first_idx != 1 { panic!("null"); }
                                let left_side = node_get_operand(&connector, 1).expect("null");
                                let right_side = node_get_operand(&connector, 0).expect("null");
                                node_replace_operand(&left_side, 1, Some(right_side.clone()));
                                if second_idx == 1 {
                                    let rop = binary_spop(&right_side);
                                    let inv = match rop {
                                        SPOpcode::jsleq => SPOpcode::jsgeq,
                                        SPOpcode::jsless => SPOpcode::jsgrtr,
                                        SPOpcode::jsgrtr => SPOpcode::jsless,
                                        SPOpcode::jsgeq => SPOpcode::jsleq,
                                        SPOpcode::sleq => SPOpcode::sgeq,
                                        SPOpcode::sless => SPOpcode::sgrtr,
                                        SPOpcode::sgrtr => SPOpcode::sless,
                                        SPOpcode::sgeq => SPOpcode::sleq,
                                        _ => rop,
                                    };
                                    let rrhs = expect_op(&right_side, 1);
                                    let rlhs = expect_op(&right_side, 0);
                                    let right_inverted = new_binary(inv, rrhs, rlhs);
                                    node_replace_all_uses_with(&right_side, &right_inverted);
                                    node_remove_from_use_chains(&right_side);
                                }
                                node_replace_all_uses_with(&connector, &left_side);
                                node_remove_from_use_chains(&connector);
                                list_remove(&right_side);
                                list_remove(&connector);
                                cur = node_next(&node).unwrap_or_else(|| sentinel.clone());
                                list_remove(&node);
                                continue;
                            }
                        }
                    }
                }
            }

            let replacement = new_temp_name(&self.graph.temp_name());
            node_replace_all_uses_with(&node, &replacement);
            temp_name_init(&replacement, Some(node.clone()));
            list_replace(&node, &replacement);
            node_set_block(&replacement, block);
            cur = next_after;
            let _ = first_idx_unused();
        }
    }
}

fn first_idx_unused() {}

