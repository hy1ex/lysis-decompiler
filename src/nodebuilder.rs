use crate::model::*;
use crate::nodes::*;
use crate::pawnfile::PawnFile;
use crate::util::*;
use std::cell::RefCell;
use std::rc::Rc;

pub struct NodeBuilder {
    pub file: Rc<RefCell<PawnFile>>,
    pub graph: LGraph,
    pub blocks: Vec<NodeBlockRef>,
}

impl NodeBuilder {
    pub fn new(file: Rc<RefCell<PawnFile>>, graph: LGraph) -> NodeBuilder {
        let blocks: Vec<NodeBlockRef> = graph.blocks.iter().map(|b| new_nodeblock(b.clone())).collect();
        NodeBuilder { file, graph, blocks }
    }

    pub fn build_nodes(&self) -> Result<Vec<NodeBlockRef>, String> {
        nb_inherit(&self.blocks[0], &self.graph, None);
        self.traverse(&self.blocks[0])?;
        Ok(self.blocks.clone())
    }

    fn traverse(&self, block: &NodeBlockRef) -> Result<(), String> {
        let lir = block.borrow().lir.clone();
        let num_preds = lir.borrow().predecessors.len();
        for i in 0..num_preds {
            let pred_lir = lir.borrow().predecessors[i].clone();
            let pred_id = pred_lir.borrow().id;
            let pred = self.blocks[pred_id].clone();
            if pred.borrow().lir.borrow().id >= lir.borrow().id {
                continue;
            }
            nb_inherit(block, &self.graph, Some(&pred));
        }

        let instructions = lir.borrow().instructions.clone();
        for uins in instructions {
            if uins.op() != Opcode::Goto {
                let mut i: i64 = -1;
                loop {
                    let var = self.file.borrow().lookup_declarations(uins.pc, &mut i, Scope::Static);
                    match var {
                        None => break,
                        Some(v) => {
                            let node = new_declare_static(Some(v));
                            nb_add(block, &node);
                        }
                    }
                }
            }

            match &uins.kind {
                LKind::DebugBreak | LKind::StradjustPri | LKind::TrackerPushC { .. } | LKind::TrackerPopSetHeap | LKind::HeapSave | LKind::HeapRestore => {}
                LKind::Stack { amount } => {
                    if *amount < 0 {
                        let n = -*amount / 4;
                        for _ in 0..n {
                            let local = new_declare_local(uins.pc, None);
                            {
                                let mut bb = block.borrow_mut();
                                let st = bb.stack.as_mut().expect("null");
                                st.push_local(&local);
                            }
                            nb_add(block, &local);
                        }
                    } else {
                        let n = *amount / 4;
                        for _ in 0..n {
                            let mut bb = block.borrow_mut();
                            let st = bb.stack.as_mut().expect("null");
                            st.pop().map_err(|e| e)?;
                        }
                    }
                }
                LKind::Fill { amount } => {
                    let (alt_node, pri_node) = {
                        let bb = block.borrow();
                        let st = bb.stack.as_ref().expect("null");
                        (st.alt(), st.pri())
                    };
                    let local = alt_node.expect("null");
                    if node_type(&local) != NodeType::DeclareLocal {
                        panic!("null");
                    }
                    let pri = pri_node.expect("null");
                    if node_type(&pri) != NodeType::Constant { panic!("null"); }
                    let loff = local_offset(&local);
                    for i in (0..*amount).step_by(4) {
                        let mut bb = block.borrow_mut();
                        let st = bb.stack.as_mut().expect("null");
                        st.set_entry(loff + i, Some(pri.clone()));
                    }
                    let con = pri.clone();
                    if local_value(&local).is_none() && constant_value(&con) == 0 {
                        node_init_operand(&local, 0, Some(con.clone()));
                    }
                    if *amount == 4 && constant_value(&con) != 0 {
                        let value = constant_value(&con);
                        let buffer = (value as i32).to_le_bytes();
                        let lv = value as f64;
                        let required_bytes = ((lv.ln() / 2f64.ln()).ceil() / 8.0) as i32 + 1;
                        let rb = if required_bytes < 0 { 0 } else { required_bytes as usize };
                        let mut bytes: Vec<u8> = Vec::new();
                        for i in 0..rb {
                            bytes.push(buffer[i]);
                        }
                        let s = String::from_utf8_lossy(&bytes).to_string();
                        let str_node = new_string(s);
                        let store = new_store(Some(local.clone()), Some(str_node));
                        nb_add(block, &store);
                    }
                }
                LKind::Constant { val, reg } => {
                    let v = new_constant(*val, uins.pc);
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(*reg, Some(v.clone()));
                    }
                    nb_add(block, &v);
                }
                LKind::PushConstant { val } => {
                    let v = new_constant(*val, uins.pc);
                    let local = new_declare_local(uins.pc, Some(v.clone()));
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").push_local(&local);
                    }
                    nb_add(block, &v);
                    nb_add(block, &local);
                }
                LKind::PushReg { reg } => {
                    let val = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").reg(*reg)
                    };
                    let local = new_declare_local(uins.pc, val);
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").push_local(&local);
                    }
                    nb_add(block, &local);
                }
                LKind::Pop { reg } => {
                    let node = {
                        let mut bb = block.borrow_mut();
                        let st = bb.stack.as_mut().expect("null");
                        let n = st.pop_as_temp().map_err(|e| e)?;
                        st.set_reg(*reg, n);
                        ()
                    };
                    let _ = node;
                }
                LKind::StackAddress { reg, offset } => {
                    let local = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").get_name(*offset).expect("null")
                    };
                    if node_type(&local) != NodeType::DeclareLocal {
                        panic!("null");
                    }
                    let mut bb = block.borrow_mut();
                    bb.stack.as_mut().expect("null").set_reg(*reg, Some(local));
                }
                LKind::PushStackAddress { offset } => {
                    let target = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").get_name(*offset).expect("null")
                    };
                    if node_type(&target) != NodeType::DeclareLocal {
                        panic!("null");
                    }
                    let lref = new_local_ref(Some(target));
                    let local = new_declare_local(uins.pc, Some(lref.clone()));
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").push_local(&local);
                    }
                    nb_add(block, &lref);
                    nb_add(block, &local);
                }
                LKind::Goto { target } => {
                    let tid = target.borrow().id;
                    let node = new_jump(self.blocks[tid].clone());
                    nb_add(block, &node);
                }
                LKind::Jump { target, .. } => {
                    let tid = target.borrow().id;
                    let node = new_jump(self.blocks[tid].clone());
                    nb_add(block, &node);
                }
                LKind::JumpCondition { spop, true_target, false_target, .. } => {
                    let lhtarget = self.blocks[true_target.borrow().id].clone();
                    let rhtarget = self.blocks[false_target.borrow().id].clone();
                    let mut cmp = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").pri().expect("null")
                    };
                    let mut jmp = *spop;
                    if jmp != SPOpcode::jzer && jmp != SPOpcode::jnz {
                        let newop;
                        match spop {
                            SPOpcode::jeq => {
                                newop = SPOpcode::neq;
                                jmp = SPOpcode::jzer;
                            }
                            SPOpcode::jneq => {
                                newop = SPOpcode::eq;
                                jmp = SPOpcode::jzer;
                            }
                            SPOpcode::jsgeq => {
                                newop = SPOpcode::sless;
                                jmp = SPOpcode::jzer;
                            }
                            SPOpcode::jsgrtr => {
                                newop = SPOpcode::sleq;
                                jmp = SPOpcode::jzer;
                            }
                            SPOpcode::jsleq => {
                                newop = SPOpcode::sgrtr;
                                jmp = SPOpcode::jzer;
                            }
                            SPOpcode::jsless => {
                                newop = SPOpcode::sgeq;
                                jmp = SPOpcode::jzer;
                            }
                            _ => {
                                panic!("null");
                            }
                        }
                        let (pri, alt) = {
                            let bb = block.borrow();
                            let st = bb.stack.as_ref().expect("null");
                            (st.pri().expect("null"), st.alt().expect("null"))
                        };
                        let bin = new_binary(newop, pri, alt);
                        nb_add(block, &bin);
                        cmp = bin;
                    }
                    let jcc = new_jump_condition(jmp, cmp, lhtarget, rhtarget);
                    nb_add(block, &jcc);
                }
                LKind::LoadLocal { reg, offset } => {
                    let name = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").get_name(*offset)
                    };
                    let load = new_load(name);
                    let mut bb = block.borrow_mut();
                    bb.stack.as_mut().expect("null").set_reg(*reg, Some(load.clone()));
                    drop(bb);
                    nb_add(block, &load);
                }
                LKind::LoadLocalRef { reg, offset } => {
                    let name = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").get_name(*offset)
                    };
                    let inner = new_load(name);
                    let load = new_load(Some(inner));
                    let mut bb = block.borrow_mut();
                    bb.stack.as_mut().expect("null").set_reg(*reg, Some(load.clone()));
                    drop(bb);
                    nb_add(block, &load);
                }
                LKind::StoreLocal { reg, offset } => {
                    let (mut reg_node, name) = {
                        let bb = block.borrow();
                        let st = bb.stack.as_ref().expect("null");
                        (st.reg(*reg), st.get_name(*offset))
                    };
                    if reg_node.is_none() {
                        let prev = nb_last(block);
                        if node_type(&prev) != NodeType::Store { panic!("null"); }
                        reg_node = node_get_operand(&prev, 1);
                    }
                    let store = new_store(name, reg_node);
                    nb_add(block, &store);
                }
                LKind::StoreLocalRef { reg, offset } => {
                    let (load_name, reg_node) = {
                        let bb = block.borrow();
                        let st = bb.stack.as_ref().expect("null");
                        (st.get_name(*offset), st.reg(*reg))
                    };
                    let load = new_load(load_name);
                    let store = new_store(Some(load), reg_node);
                    nb_add(block, &store);
                }
                LKind::SysReq { native } => {
                    let args_node = {
                        let mut bb = block.borrow_mut();
                        let st = bb.stack.as_mut().expect("null");
                        st.pop_value().map_err(|e| e)?.expect("null")
                    };
                    if node_type(&args_node) != NodeType::Constant {
                        panic!("null");
                    }
                    let mut argslength = constant_value(&args_node);
                    if self.file.borrow().pass_arg_count_as_size() {
                        argslength /= 4;
                    }
                    let mut arguments: Vec<Option<NodeRef>> = Vec::new();
                    for _ in 0..argslength {
                        let a = {
                            let mut bb = block.borrow_mut();
                            let st = bb.stack.as_mut().expect("null");
                            st.pop_name().map_err(|e| e)?
                        };
                        arguments.push(a);
                    }
                    let call = new_sysreq(native.clone(), arguments);
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(call.clone()));
                    }
                    nb_add(block, &call);
                }
                LKind::AddConstant { amount } => {
                    let val = new_constant_pc(*amount);
                    let pri = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").pri().expect("null")
                    };
                    let node = new_binary(SPOpcode::add, pri, val.clone());
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(node.clone()));
                    }
                    nb_add(block, &val);
                    nb_add(block, &node);
                }
                LKind::MulConstant { amount } => {
                    let val = new_constant_pc(*amount);
                    let pri = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").pri().expect("null")
                    };
                    let node = new_binary(SPOpcode::smul, pri, val.clone());
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(node.clone()));
                    }
                    nb_add(block, &val);
                    nb_add(block, &node);
                }
                LKind::Bounds { amount } => {
                    let pri = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").pri().expect("null")
                    };
                    let node = new_bounds_check(pri, *amount);
                    nb_add(block, &node);
                }
                LKind::IndexAddress { shift } => {
                    let (alt, pri) = {
                        let bb = block.borrow();
                        let st = bb.stack.as_ref().expect("null");
                        (st.alt().expect("null"), st.pri().expect("null"))
                    };
                    let node = new_array_ref(alt, pri, *shift);
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(node.clone()));
                    }
                    nb_add(block, &node);
                }
                LKind::Move { reg } => {
                    let mut bb = block.borrow_mut();
                    let st = bb.stack.as_mut().expect("null");
                    if *reg == Register::Pri {
                        let a = st.alt();
                        st.set_reg(Register::Pri, a);
                    } else {
                        let p = st.pri();
                        st.set_reg(Register::Alt, p);
                    }
                }
                LKind::Store { .. } => {
                    let (alt, pri) = {
                        let bb = block.borrow();
                        let st = bb.stack.as_ref().expect("null");
                        (st.alt(), st.pri())
                    };
                    let store = new_store(alt, pri);
                    nb_add(block, &store);
                }
                LKind::Load { .. } => {
                    let pri = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").pri()
                    };
                    let load = new_load(pri);
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(load.clone()));
                    }
                    nb_add(block, &load);
                }
                LKind::Swap { reg } => {
                    let (lhs, rhs) = {
                        let mut bb = block.borrow_mut();
                        let st = bb.stack.as_mut().expect("null");
                        let lhs = st.pop_as_temp().map_err(|e| e)?;
                        let rhs = st.reg(*reg);
                        (lhs, rhs)
                    };
                    let local = new_declare_local(uins.pc, rhs);
                    {
                        let mut bb = block.borrow_mut();
                        let st = bb.stack.as_mut().expect("null");
                        st.set_reg(*reg, lhs);
                        st.push_local(&local);
                    }
                    nb_add(block, &local);
                }
                LKind::IncI => {
                    let pri = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").pri().expect("null")
                    };
                    let inc = new_incdec(pri, 1);
                    nb_add(block, &inc);
                }
                LKind::DecI => {
                    let pri = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").pri().expect("null")
                    };
                    let dec = new_incdec(pri, -1);
                    nb_add(block, &dec);
                }
                LKind::IncLocal { offset } => {
                    let local = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").get_name(*offset).expect("null")
                    };
                    if node_type(&local) != NodeType::DeclareLocal {
                        panic!("null");
                    }
                    let inc = new_incdec(local, 1);
                    nb_add(block, &inc);
                }
                LKind::IncReg { reg } => {
                    let node = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").reg(*reg).expect("null")
                    };
                    let dec = new_incdec(node, 1);
                    nb_add(block, &dec);
                }
                LKind::DecLocal { offset } => {
                    let local = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").get_name(*offset).expect("null")
                    };
                    if node_type(&local) != NodeType::DeclareLocal {
                        panic!("null");
                    }
                    let dec = new_incdec(local, -1);
                    nb_add(block, &dec);
                }
                LKind::DecReg { reg } => {
                    let node = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").reg(*reg).expect("null")
                    };
                    let dec = new_incdec(node, -1);
                    nb_add(block, &dec);
                }
                LKind::Return => {
                    let pri = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").pri()
                    };
                    let node = new_return(pri);
                    nb_add(block, &node);
                }
                LKind::PushLocal { offset } => {
                    let name = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").get_name(*offset)
                    };
                    let load = new_load(name);
                    let local = new_declare_local(uins.pc, Some(load.clone()));
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").push_local(&local);
                    }
                    nb_add(block, &load);
                    nb_add(block, &local);
                }
                LKind::Exchange => {
                    let mut bb = block.borrow_mut();
                    let st = bb.stack.as_mut().expect("null");
                    let node = st.alt();
                    let p = st.pri();
                    st.set_reg(Register::Alt, p);
                    st.set_reg(Register::Pri, node);
                }
                LKind::Unary { spop, reg } => {
                    let val = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").reg(*reg).expect("null")
                    };
                    let unary = new_unary(*spop, val);
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(unary.clone()));
                    }
                    nb_add(block, &unary);
                }
                LKind::Binary { spop, lhs, rhs } => {
                    let (node_lhs, node_rhs) = {
                        let bb = block.borrow();
                        let st = bb.stack.as_ref().expect("null");
                        (st.reg(*lhs).expect("null"), st.reg(*rhs).expect("null"))
                    };
                    let binary = new_binary(*spop, node_lhs.clone(), node_rhs.clone());
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(binary.clone()));
                    }
                    nb_add(block, &binary);
                    if *spop == SPOpcode::sdiv_alt || *spop == SPOpcode::sdiv {
                        let binary2 = new_binary(SPOpcode::sdiv_alt_mod, node_lhs, node_rhs);
                        {
                            let mut bb = block.borrow_mut();
                            bb.stack.as_mut().expect("null").set_reg(Register::Alt, Some(binary2.clone()));
                        }
                        nb_add(block, &binary2);
                    }
                }
                LKind::ShiftLeftConstant { val, reg } => {
                    let v = new_constant_pc(*val);
                    let reg_val = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").reg(*reg).expect("null")
                    };
                    let node = new_binary(SPOpcode::shl, reg_val, v.clone());
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(*reg, Some(node.clone()));
                    }
                    nb_add(block, &v);
                    nb_add(block, &node);
                }
                LKind::PushGlobal { address } => {
                    let global = self.lookup_global_or_static(*address, uins.pc);
                    let dglobal = new_global(global);
                    let node = new_load(Some(dglobal.clone()));
                    let local = new_declare_local(uins.pc, Some(node.clone()));
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").push_local(&local);
                    }
                    nb_add(block, &dglobal);
                    nb_add(block, &node);
                    nb_add(block, &local);
                }
                LKind::LoadGlobal { address, reg } => {
                    let global = self.lookup_global_or_static(*address, uins.pc);
                    let dglobal = new_global(global);
                    let node = new_load(Some(dglobal.clone()));
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(*reg, Some(node.clone()));
                    }
                    nb_add(block, &dglobal);
                    nb_add(block, &node);
                }
                LKind::StoreGlobal { address, reg } => {
                    let global = self.lookup_global_or_static(*address, uins.pc);
                    let node = new_global(global);
                    let reg_val = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").reg(*reg)
                    };
                    let store = new_store(Some(node.clone()), reg_val);
                    nb_add(block, &node);
                    nb_add(block, &store);
                }
                LKind::Call { address } => {
                    let f = self.file.borrow().lookup_function(*address);
                    let args_node = {
                        let mut bb = block.borrow_mut();
                        let st = bb.stack.as_mut().expect("null");
                        st.pop_value().map_err(|e| e)?.expect("null")
                    };
                    if node_type(&args_node) != NodeType::Constant {
                        panic!("null");
                    }
                    let mut argslength = constant_value(&args_node);
                    if self.file.borrow().pass_arg_count_as_size() {
                        argslength /= 4;
                    }
                    let mut arguments: Vec<Option<NodeRef>> = Vec::new();
                    for _ in 0..argslength {
                        let a = {
                            let mut bb = block.borrow_mut();
                            let st = bb.stack.as_mut().expect("null");
                            st.pop_name().map_err(|e| e)?
                        };
                        arguments.push(a);
                    }
                    let call = new_call(f, arguments);
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(call.clone()));
                    }
                    nb_add(block, &call);
                }
                LKind::EqualConstant { reg, value } => {
                    let c = new_constant_pc(*value);
                    let reg_val = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").reg(*reg).expect("null")
                    };
                    let node = new_binary(SPOpcode::eq, reg_val, c.clone());
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(node.clone()));
                    }
                    nb_add(block, &c);
                    nb_add(block, &node);
                }
                LKind::LoadIndex { shift } => {
                    let (alt, pri) = {
                        let bb = block.borrow();
                        let st = bb.stack.as_ref().expect("null");
                        (st.alt().expect("null"), st.pri().expect("null"))
                    };
                    let aref = new_array_ref(alt, pri, *shift);
                    let load = new_load(Some(aref.clone()));
                    {
                        let mut bb = block.borrow_mut();
                        bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(load.clone()));
                    }
                    nb_add(block, &aref);
                    nb_add(block, &load);
                }
                LKind::ZeroGlobal { address } => {
                    let global = self.lookup_global_or_static(*address, uins.pc);
                    let dglobal = new_global(global);
                    let rhs = new_constant(0, 0);
                    let lhs = new_store(Some(dglobal.clone()), Some(rhs.clone()));
                    nb_add(block, &dglobal);
                    nb_add(block, &rhs);
                    nb_add(block, &lhs);
                }
                LKind::IncGlobal { address } => {
                    let global = self.lookup_global_or_static(*address, uins.pc);
                    let dglobal = new_global(global);
                    let load = new_load(Some(dglobal.clone()));
                    let val = new_constant(1, 0);
                    let add = new_binary(SPOpcode::add, load.clone(), val.clone());
                    let store = new_store(Some(dglobal.clone()), Some(add.clone()));
                    nb_add(block, &load);
                    nb_add(block, &val);
                    nb_add(block, &add);
                    nb_add(block, &store);
                }
                LKind::DecGlobal { address } => {
                    let global = self.lookup_global_or_static(*address, uins.pc);
                    let dglobal = new_global(global);
                    let load = new_load(Some(dglobal.clone()));
                    let val = new_constant(1, 0);
                    let sub = new_binary(SPOpcode::sub, load.clone(), val.clone());
                    let store = new_store(Some(dglobal.clone()), Some(sub.clone()));
                    nb_add(block, &load);
                    nb_add(block, &val);
                    nb_add(block, &sub);
                    nb_add(block, &store);
                }
                LKind::StoreGlobalConstant { address, value } => {
                    let var = self.lookup_global_or_static(*address, uins.pc);
                    let val = new_constant(*value, 0);
                    let global = new_global(var);
                    let store = new_store(Some(global.clone()), Some(val.clone()));
                    nb_add(block, &val);
                    nb_add(block, &global);
                    nb_add(block, &store);
                }
                LKind::StoreLocalConstant { address, value } => {
                    let var = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").get_name(*address).expect("null")
                    };
                    if node_type(&var) != NodeType::DeclareLocal {
                        panic!("null");
                    }
                    let val = new_constant(*value, 0);
                    let store = new_store(Some(var), Some(val.clone()));
                    nb_add(block, &val);
                    nb_add(block, &store);
                }
                LKind::ZeroLocal { address } => {
                    let var = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").get_name(*address).expect("null")
                    };
                    if node_type(&var) != NodeType::DeclareLocal {
                        panic!("null");
                    }
                    let val = new_constant(0, 0);
                    let store = new_store(Some(var), Some(val.clone()));
                    nb_add(block, &val);
                    nb_add(block, &store);
                }
                LKind::Heap { amount } => {
                    let heap = new_heap(*amount);
                    nb_add(block, &heap);
                    let mut bb = block.borrow_mut();
                    bb.stack.as_mut().expect("null").set_reg(Register::Alt, Some(heap));
                }
                LKind::MemCopy { bytes } => {
                    let (alt, pri) = {
                        let bb = block.borrow();
                        let st = bb.stack.as_ref().expect("null");
                        (st.alt().expect("null"), st.pri().expect("null"))
                    };
                    let copy = new_memcopy(alt, pri, *bytes);
                    nb_add(block, &copy);
                }
                LKind::Switch { default_case, cases } => {
                    let pri = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").pri().expect("null")
                    };
                    let switch_ = new_switch(pri, default_case.clone(), cases.clone());
                    nb_add(block, &switch_);
                }
                LKind::GenArray { dims, autozero } => {
                    let mut dim_nodes: Vec<Option<NodeRef>> = Vec::new();
                    for _ in 0..*dims {
                        let d = {
                            let mut bb = block.borrow_mut();
                            let st = bb.stack.as_mut().expect("null");
                            st.pop_value().map_err(|e| e)?
                        };
                        dim_nodes.push(d);
                    }
                    let pc = uins.pc + 4 * (*dims as i64) + 4;
                    let genarray_ = new_genarray(pc, dim_nodes, *autozero);
                    {
                        let mut bb = block.borrow_mut();
                        let st = bb.stack.as_mut().expect("null");
                        st.push_genarray(&genarray_);
                    }
                    nb_add(block, &genarray_);
                }
                LKind::InitArray { .. } => {}
                LKind::StackAdjust { value } => {
                    let val = *value as i64;
                    if val % 4 != 0 { panic!("null"); }
                    let depth = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").depth()
                    };
                    let val = *value as i64;
                    if val < depth {
                        let amt = (val - depth) / -4;
                        for _ in 0..amt {
                            let local = new_declare_local(uins.pc, None);
                            {
                                let mut bb = block.borrow_mut();
                                bb.stack.as_mut().expect("null").push_local(&local);
                            }
                            nb_add(block, &local);
                        }
                    } else {
                        let amt = (depth - val) / -4;
                        for _ in 0..amt {
                            let mut bb = block.borrow_mut();
                            bb.stack.as_mut().expect("null").pop().map_err(|e| e)?;
                        }
                    }
                    let first = nb_first(block);
                    let last = nb_last(block);
                    if val > 0 || Rc::ptr_eq(&first, &last) {
                        let label = new_label(uins.pc);
                        nb_add(block, &label);
                    }
                }
                LKind::LoadCtrl { index } => {
                    if *index != 5 { panic!("null"); }
                    let mut bb = block.borrow_mut();
                    bb.stack.as_mut().expect("null").set_reg(Register::Pri, Some(new_constant(0, 0)));
                }
                LKind::StoreCtrl { index } => {
                    if *index != 4 { panic!("null"); }
                    let pri = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").pri().expect("null")
                    };
                    if node_type(&pri) != NodeType::Binary {
                        panic!("null");
                    }
                    let lhs = node_get_operand(&pri, 0).expect("null");
                    let rhs = node_get_operand(&pri, 1).expect("null");
                    if node_type(&lhs) != NodeType::Constant || node_type(&rhs) != NodeType::Constant {
                        panic!("null");
                    }
                    if constant_value(&lhs) != 0 { panic!("null"); }
                    let stkadjust = constant_value(&rhs);
                    if stkadjust > 0 || stkadjust % 4 != 0 { panic!("null"); }
                    let depth = {
                        let bb = block.borrow();
                        bb.stack.as_ref().expect("null").depth()
                    };
                    if stkadjust < depth {
                        let amt = (stkadjust - depth) / -4;
                        for _ in 0..amt {
                            let local = new_declare_local(uins.pc, None);
                            {
                                let mut bb = block.borrow_mut();
                                bb.stack.as_mut().expect("null").push_local(&local);
                            }
                            nb_add(block, &local);
                        }
                    } else {
                        let amt = (depth - stkadjust) / -4;
                        for _ in 0..amt {
                            let mut bb = block.borrow_mut();
                            bb.stack.as_mut().expect("null").pop().map_err(|e| e)?;
                        }
                    }
                    let label = new_label(uins.pc);
                    nb_add(block, &label);
                }
                other => {
                    return Err(format!("unhandled opcode {:?}", uins.op()));
                    let _ = other;
                }
            }
        }

        let idominated = lir.borrow().idominated.clone();
        for lib in idominated {
            let id = lib.borrow().id;
            self.traverse(&self.blocks[id])?;
        }
        Ok(())
    }

    fn lookup_global_or_static(&self, address: i64, pc: i64) -> Option<VarRef> {
        let f = self.file.borrow();
        match f.lookup_global(address) {
            Some(g) => Some(g),
            None => f.lookup_variable(pc, address, Scope::Static),
        }
    }
}
