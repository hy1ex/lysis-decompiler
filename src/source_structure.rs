use crate::block_analysis as ba;
use crate::model::*;
use crate::nodes::*;
use crate::structure::*;
use std::cell::RefCell;
use std::rc::Rc;

fn lir_of(b: &NodeBlockRef) -> LBlockRef {
    b.borrow().lir.clone()
}

fn lir_instructions(b: &LBlockRef) -> Vec<LInst> {
    b.borrow().instructions.clone()
}

pub struct SourceStructureBuilder {
    pub graph: crate::nodes::NodeGraph,
    join_stack: Vec<Option<NodeBlockRef>>,
    depth: usize,
}

impl SourceStructureBuilder {
    pub fn new(graph: crate::nodes::NodeGraph) -> SourceStructureBuilder {
        SourceStructureBuilder { graph, join_stack: Vec::new(), depth: 0 }
    }

    fn push_scope(&mut self, block: Option<NodeBlockRef>) {
        self.join_stack.push(block);
    }
    fn pop_scope(&mut self) -> Option<NodeBlockRef> {
        self.join_stack.pop().flatten()
    }
    fn is_join(&self, block: Option<&NodeBlockRef>) -> bool {
        for i in (0..self.join_stack.len()).rev() {
            let same = match (&self.join_stack[i], block) {
                (None, None) => true,
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            };
            if same {
                return true;
            }
        }
        false
    }

    fn has_shared_target(pred: &NodeBlockRef, jcc: &NodeRef) -> bool {
        let tt = jcc_true_target(jcc).expect("null");
        let true_target = match ba::effective_target(Some(&tt)) {
            Some(t) => t,
            None => return false,
        };
        let tt_lir = lir_of(&true_target);
        if tt_lir.borrow().predecessors.len() == 1 {
            return false;
        }
        {
            let tl = tt_lir.borrow();
            if let Some(lp) = &tl.loop_ {
                if let Some(be) = &lp.borrow().backedge {
                    if Rc::ptr_eq(be, &tt_lir) {
                        return false;
                    }
                }
            }
        }
        let pred_lir = lir_of(pred);
        if pred_lir.borrow().idominated.len() > 3 {
            return true;
        }
        let ins = lir_instructions(&tt_lir);
        if ins.len() == 2 && ins[0].op() == Opcode::Constant && ins[1].op() == Opcode::Jump {
            return true;
        }
        false
    }

    fn to_logic_op(jcc: &NodeRef) -> LogicOperator {
        let tt = jcc_true_target(jcc).expect("null");
        let true_target = ba::constant_setting_target(&tt).expect("null");
        let tlir = lir_of(&true_target);
        let ins = lir_instructions(&tlir);
        let val = match &ins[0].kind {
            LKind::Constant { val, .. } => *val,
            _ => panic!("not constant"),
        };
        let target_is_truthy = val == 1;
        if jcc_spop(jcc) == SPOpcode::jnz && target_is_truthy {
            LogicOperator::Or
        } else {
            LogicOperator::And
        }
    }

    fn single_target(block: &NodeBlockRef) -> NodeBlockRef {
        let last = nb_last(block);
        jump_target(&last).expect("null")
    }

    fn assert_inner_join_validity(join: &NodeBlockRef, early_exit: &NodeBlockRef) {
        let last = nb_last(join);
        let jcc = last;
        let tt = jcc_true_target(&jcc).expect("null");
        let eff = ba::effective_target(Some(&tt));
        let ok_a = eff.as_ref().map(|t| Rc::ptr_eq(t, early_exit)).unwrap_or(false);
        let ok_b = Rc::ptr_eq(join, &Self::single_target(early_exit));
        if !(ok_a || ok_b) { panic!("null"); }
    }

    fn build_logic_chain(
        &mut self,
        block: &NodeBlockRef,
        early_exit_stop: Option<&NodeBlockRef>,
        join: Option<&NodeBlockRef>,
    ) -> (Option<NodeBlockRef>, LogicChainRef) {
        self.depth += 1;
        if self.depth > 1000 { self.depth -= 1; panic!("null"); }
        let r = self.build_logic_chain_inner(block, early_exit_stop, join);
        self.depth -= 1;
        r
    }

    fn build_logic_chain_inner(
        &mut self,
        block: &NodeBlockRef,
        early_exit_stop: Option<&NodeBlockRef>,
        _join: Option<&NodeBlockRef>,
    ) -> (Option<NodeBlockRef>, LogicChainRef) {
        let last = nb_last(block);
        let jcc = last;
        let mut chain = LogicChain::new(Self::to_logic_op(&jcc));
        let tt = jcc_true_target(&jcc).expect("null");
        let mut early_exit = ba::effective_target(Some(&tt)).expect("null");
        let mut expr_block = block.clone();

        'outer: loop {
            loop {
                let child_jcc = nb_last(&expr_block);
                let ctt = jcc_true_target(&child_jcc).expect("null");
                let eff = ba::effective_target(Some(&ctt)).expect("null");
                let ft;
                if !Rc::ptr_eq(&eff, &early_exit) {
                    let (inner_join_opt, rhs) =
                        self.build_logic_chain(&expr_block, Some(&early_exit), None);
                    let inner_join = inner_join_opt.expect("null");
                    Self::assert_inner_join_validity(&inner_join, &early_exit);
                    LogicChain::append_chain(&chain, rhs);
                    expr_block = inner_join;
                    let child_jcc2 = nb_last(&expr_block);
                    ft = jcc_false_target(&child_jcc2).expect("null");
                } else {
                    let op0 = node_get_operand(&child_jcc, 0).expect("null");
                    LogicChain::append_expr(&chain, op0);
                    ft = jcc_false_target(&child_jcc).expect("null");
                }
                expr_block = ft;
                if node_type(&nb_last(&expr_block)) != NodeType::JumpCondition {
                    break;
                }
            }

            loop {
                let eb_lir = lir_of(&expr_block);
                let eb_ins = lir_instructions(&eb_lir);
                if eb_ins.is_empty() || eb_ins[0].op() != Opcode::Constant { panic!("null"); }
                let cond_block = Self::single_target(&expr_block);
                let join_ret = Some(cond_block.clone());

                if let Some(ees) = early_exit_stop {
                    if Rc::ptr_eq(&Self::single_target(ees), &cond_block) {
                        return (join_ret, chain);
                    }
                }

                let cond_lir = lir_of(&cond_block);
                let cond_ins = lir_instructions(&cond_lir);
                if cond_ins[0].op() == Opcode::Jump
                    && Rc::ptr_eq(&early_exit, &Self::single_target(&cond_block))
                {
                    return (join_ret, chain);
                }

                if node_type(&nb_first(&cond_block)) == NodeType::Store {
                    return (join_ret, chain);
                }

                if node_type(&nb_last(&cond_block)) == NodeType::Return {
                    return (join_ret, chain);
                }

                if node_type(&nb_last(&cond_block)) == NodeType::Jump {
                    if let Some(eff) = ba::effective_target(Some(&cond_block)) {
                        if Rc::ptr_eq(&eff, &early_exit) {
                            return (join_ret, chain);
                        }
                    }
                    if cond_lir.borrow().loop_.is_some() {
                        let st = ba::get_single_target(&cond_block).expect("null");
                        let loop_ref = cond_lir.borrow().loop_.clone().unwrap();
                        if Rc::ptr_eq(&st.borrow().lir, &loop_ref) {
                            return (join_ret, chain);
                        }
                    }
                }

                let cond_jcc = nb_last(&cond_block);
                if node_type(&cond_jcc) != NodeType::JumpCondition {
                    let cls = match node_type(&cond_jcc) {
                        NodeType::Jump => "DJump",
                        NodeType::Constant => "DConstant",
                        NodeType::Store => "DStore",
                        NodeType::Return => "DReturn",
                        NodeType::Switch => "DSwitch",
                        _ => "DNode",
                    };
                    panic!("class lysis.nodes.types.{} cannot be cast to class lysis.nodes.types.DJumpCondition (lysis.nodes.types.{} and lysis.nodes.types.DJumpCondition are in unnamed module of loader 'app')", cls, cls);
                }
                let cj_tt = jcc_true_target(&cond_jcc).expect("null");
                let eff_tt = ba::effective_target(Some(&cj_tt)).expect("null");
                if let Some(ees) = early_exit_stop {
                    if Rc::ptr_eq(&eff_tt, ees) {
                        return (join_ret, chain);
                    }
                }

                if !Self::has_shared_target(&cond_block, &cond_jcc) {
                    return (join_ret, chain);
                }

                early_exit = eff_tt.clone();
                let early_lir = lir_of(&early_exit);
                let early_ins = lir_instructions(&early_lir);
                if early_ins[0].op() != Opcode::Constant {
                    return (join_ret, chain);
                }

                let cj_ft = jcc_false_target(&cond_jcc).expect("null");
                let (inner_join_opt, rhs) =
                    self.build_logic_chain(&cj_ft, Some(&early_exit), None);
                let inner_join = inner_join_opt.expect("null");

                let root = LogicChain::new(Self::to_logic_op(&cond_jcc));
                LogicChain::append_chain(&root, chain.clone());
                LogicChain::append_chain(&root, rhs);
                chain = root;

                if node_type(&nb_last(&inner_join)) == NodeType::Return {
                    return (Some(inner_join), chain);
                }

                Self::assert_inner_join_validity(&inner_join, &early_exit);

                let inner_jcc = nb_last(&inner_join);
                let inner_ft = jcc_false_target(&inner_jcc).expect("null");
                if node_type(&nb_last(&inner_ft)) == NodeType::JumpCondition {
                    expr_block = inner_ft;
                    let child_jcc = nb_last(&expr_block);
                    let ctt = jcc_true_target(&child_jcc).expect("null");
                    let exit = ba::effective_target(Some(&ctt)).expect("null");
                    let exit_lir = lir_of(&exit);
                    let exit_ins = lir_instructions(&exit_lir);
                    if exit_ins[0].op() != Opcode::Constant {
                        return (Some(inner_join), chain);
                    }
                    continue 'outer;
                }

                expr_block = early_exit.clone();
            }
        }
    }

    fn find_join_of_simple_if(&self, block: &NodeBlockRef, jcc: &NodeRef) -> Option<NodeBlockRef> {
        if !Rc::ptr_eq(&nb_last(block), jcc) { panic!("null"); }
        let block_lir = lir_of(block);
        let idoms = block_lir.borrow().idominated.clone();
        let tt_lir = lir_of(&jcc_true_target(jcc).expect("null"));
        let ft_lir = lir_of(&jcc_false_target(jcc).expect("null"));
        if idoms.len() < 2 { panic!("null"); }
        if !(Rc::ptr_eq(&idoms[0], &ft_lir) || Rc::ptr_eq(&idoms[0], &tt_lir)) { panic!("null"); }
        if !(Rc::ptr_eq(&idoms[1], &ft_lir) || Rc::ptr_eq(&idoms[1], &tt_lir)) { panic!("null"); }
        if idoms.len() == 2 {
            let tt = jcc_true_target(jcc).expect("null");
            if let Some(tt_eff) = ba::effective_target_no_loop(Some(&tt)) {
                if !Rc::ptr_eq(&tt, &tt_eff) {
                    return Some(tt);
                }
            }
            let ft = jcc_false_target(jcc).expect("null");
            if let Some(ft_eff) = ba::effective_target_no_loop(Some(&ft)) {
                if !Rc::ptr_eq(&ft, &ft_eff) {
                    return Some(ft);
                }
            }
            return None;
        }
        let id = idoms[2].borrow().id;
        Some(self.graph.block(id))
    }

    fn traverse_complex_if(&mut self, block: &NodeBlockRef, jcc: &NodeRef) -> ControlBlock {
        let _ = jcc;
        let (join_opt, chain) = self.build_logic_chain(block, None, None);
        let join = join_opt.expect("null");
        if node_type(&nb_last(&join)) == NodeType::Jump {
            return if_block_logic_full(block.clone(), false, chain, None, None, None);
        }
        if node_type(&nb_first(&join)) == NodeType::Store {
            let store_ = nb_first(&join);
            store_set_logic(&store_, Some(chain));
            let jid = lir_of(&join).borrow().id;
            let next_block = self.graph.block(jid);
            let next = self.traverse_block(&next_block);
            return statement_block(block.clone(), Some(next));
        }
        if node_type(&nb_last(&join)) == NodeType::Return {
            return return_block_logic(block.clone(), chain);
        }
        let final_jcc = nb_last(&join);
        if jcc_spop(&final_jcc) != SPOpcode::jzer { panic!("null"); }
        let join_block_opt = self.find_join_of_simple_if(&join, &final_jcc);
        let mut join_block = join_block_opt;
        let mut true_block = jcc_false_target(&final_jcc).expect("null");
        let mut false_block = Some(jcc_true_target(&final_jcc).expect("null"));
        if join_block.is_none() {
            join_block = Some(false_block.clone().unwrap());
        }
        let jb = join_block.clone().unwrap();
        if let Some(fb) = &false_block {
            if Rc::ptr_eq(fb, &jb) {
                false_block = None;
            }
        }
        let mut invert = false;
        if Rc::ptr_eq(&true_block, &jb) {
            true_block = false_block.clone().unwrap_or_else(|| jb.clone());
            false_block = None;
            invert = !invert;
        }
        let join_lir = lir_of(&join);
        let join_idom_len = join_lir.borrow().idominated.len();
        let eff_false = ba::effective_target(false_block.as_ref());
        let is_one_arm = join_idom_len == 2
            || eff_false.as_ref().map(|e| Rc::ptr_eq(e, &jb)).unwrap_or(false);
        if is_one_arm {
            let mut jb2 = jb.clone();
            if join_idom_len == 3 {
                jb2 = eff_false.expect("null");
            }
            self.push_scope(Some(jb2.clone()));
            let true_arm = self.traverse_block(&true_block);
            self.pop_scope();
            let join_arm = self.traverse_join(Some(&jb2));
            return if_block_logic_simple(block.clone(), invert, chain, Some(true_arm), join_arm);
        }
        self.push_scope(Some(jb.clone()));
        let true_arm = self.traverse_block(&true_block);
        let false_arm = self.traverse_block(false_block.as_ref().expect("null"));
        self.pop_scope();
        let join_arm = self.traverse_join(Some(&jb));
        return if_block_logic_full(
            block.clone(),
            invert,
            chain,
            Some(true_arm),
            Some(false_arm),
            join_arm,
        );
    }

    fn traverse_if(&mut self, block: &NodeBlockRef, jcc: &NodeRef) -> ControlBlock {
        if Self::has_shared_target(block, jcc) {
            return self.traverse_complex_if(block, jcc);
        }
        let spop = jcc_spop(jcc);
        let mut true_target = Some(if spop == SPOpcode::jzer {
            jcc_false_target(jcc).expect("null")
        } else {
            jcc_true_target(jcc).expect("null")
        });
        let mut false_target = Some(if spop == SPOpcode::jzer {
            jcc_true_target(jcc).expect("null")
        } else {
            jcc_false_target(jcc).expect("null")
        });
        let mut join_target = self.find_join_of_simple_if(block, jcc);
        if join_target.is_none() {
            join_target = false_target.clone();
        }
        let jt = join_target.clone().unwrap();
        if let Some(ft) = &false_target {
            let eff = ba::effective_target_no_loop(Some(ft));
            if Rc::ptr_eq(ft, &jt) || eff.as_ref().map(|e| Rc::ptr_eq(e, &jt)).unwrap_or(false) {
                false_target = None;
            }
        }
        let mut invert = false;
        if let Some(tt) = &true_target {
            let eff = ba::effective_target_no_loop(Some(tt));
            if Rc::ptr_eq(tt, &jt) || eff.as_ref().map(|e| Rc::ptr_eq(e, &jt)).unwrap_or(false) {
                true_target = false_target.clone();
                false_target = None;
                invert = !invert;
            }
        }
        if let Some(tt) = &true_target {
            if ba::effective_target_no_loop(Some(tt)).is_none() {
                true_target = None;
            }
        }
        if ba::effective_target_no_loop(Some(&jt)).is_none() {
            true_target = Some(jt.clone());
            join_target = None;
            invert = !invert;
        }
        let mut true_arm: Option<ControlBlock> = None;
        if let Some(tt) = &true_target {
            self.push_scope(join_target.clone());
            true_arm = Some(self.traverse_block(tt));
            self.pop_scope();
        }
        let join_arm = self.traverse_join(join_target.as_ref());
        if false_target.is_none() {
            return if_block_simple(block.clone(), invert, true_arm, join_arm);
        }
        let ft = false_target.unwrap();
        self.push_scope(join_target.clone());
        let false_arm = self.traverse_block(&ft);
        self.pop_scope();
        return if_block_full(block.clone(), invert, true_arm, Some(false_arm), join_arm);
    }

    fn find_loop_join_and_body(
        &self,
        header: &NodeBlockRef,
        effective_header: &NodeBlockRef,
    ) -> (ControlType, Option<NodeBlockRef>, Option<NodeBlockRef>, Option<NodeBlockRef>) {
        let eff_lir = lir_of(effective_header);
        let header_lir = lir_of(header);
        let eff_num_succ = lblock_num_successors(&eff_lir);
        if eff_num_succ < 1 { panic!("null"); }
        let succ1 = lblock_get_successor(&eff_lir, 0);
        let mut succ2: Option<LBlockRef> = None;
        if eff_num_succ == 2 {
            succ2 = Some(lblock_get_successor(&eff_lir, 1));
        }

        let succ1_loop_is_header = succ1
            .borrow()
            .loop_
            .as_ref()
            .map(|l| Rc::ptr_eq(l, &header_lir))
            .unwrap_or(false);
        let succ2_loop_is_header = succ2
            .as_ref()
            .map(|s| {
                s.borrow()
                    .loop_
                    .as_ref()
                    .map(|l| Rc::ptr_eq(l, &header_lir))
                    .unwrap_or(false)
            })
            .unwrap_or(false);
        let cond_a = succ1_loop_is_header && succ2.is_none();
        let cond_b = succ2.is_some() && (!succ1_loop_is_header || !succ2_loop_is_header);
        if cond_a || cond_b {
            if !(succ1_loop_is_header || (succ2.is_some() && succ2_loop_is_header)) { panic!("null"); }
            let (join, body): (Option<NodeBlockRef>, Option<NodeBlockRef>) = if !succ1_loop_is_header {
                (
                    Some(self.graph.block(succ1.borrow().id)),
                    succ2.as_ref().map(|s| self.graph.block(s.borrow().id)),
                )
            } else {
                (
                    succ2.as_ref().map(|s| self.graph.block(s.borrow().id)),
                    Some(self.graph.block(succ1.borrow().id)),
                )
            };
            if Rc::ptr_eq(header, effective_header) {
                if let Some(b) = &body {
                    if let Some(t) = ba::get_empty_target(b) {
                        if Rc::ptr_eq(&t, header) {
                            return (
                                ControlType::DoWhileLoop,
                                join,
                                None,
                                Some(header.clone()),
                            );
                        }
                    }
                }
            }
            return (ControlType::WhileLoop, join, body, Some(header.clone()));
        } else {
            let mut backedge = header_lir.borrow().backedge.clone().expect("null");
            let be_node = self.graph.block(backedge.borrow().id);
            if let Some(t) = ba::get_empty_target(&be_node) {
                if Rc::ptr_eq(&t, header) {
                    let preds = backedge.borrow().predecessors.clone();
                    if preds.len() != 1 { panic!("null"); }
                    backedge = preds[0].clone();
                }
            }
            let b_succ_num = lblock_num_successors(&backedge);
            if !(b_succ_num == 1 || b_succ_num == 2) { panic!("null"); }
            let s1 = lblock_get_successor(&backedge, 0);
            let s2: Option<LBlockRef> = if b_succ_num > 1 {
                Some(lblock_get_successor(&backedge, 1))
            } else {
                None
            };
            let s1_in = s1
                .borrow()
                .loop_
                .as_ref()
                .map(|l| Rc::ptr_eq(l, &header_lir))
                .unwrap_or(false);
            let join = if !s1_in {
                Some(self.graph.block(s1.borrow().id))
            } else if let Some(s2r) = s2 {
                let s2_in = s2r.borrow().loop_.as_ref().map(|l| Rc::ptr_eq(l, &header_lir)).unwrap_or(false);
                if s2_in { panic!("null"); }
                Some(self.graph.block(s2r.borrow().id))
            } else {
                None
            };
            let cond = Some(self.graph.block(backedge.borrow().id));
            return (
                ControlType::DoWhileLoop,
                join,
                Some(header.clone()),
                cond,
            );
        }
    }

    fn traverse_loop(&mut self, block: &NodeBlockRef) -> ControlBlock {
        let mut last = nb_last(block);
        let mut effective_header = block.clone();
        let mut chain: Option<LogicChainRef> = None;
        if node_type(&last) == NodeType::JumpCondition {
            let jcc = last.clone();
            if Self::has_shared_target(block, &jcc) {
                let (join_ret, ch) = self.build_logic_chain(block, None, Some(&effective_header));
                chain = Some(ch);
                if let Some(j) = join_ret {
                    let jid = lir_of(&j).borrow().id;
                    effective_header = self.graph.block(jid);
                }
            }
        }
        last = nb_last(&effective_header);
        if node_type(&last) == NodeType::Switch {
            let switch_ = last.clone();
            let sw = self.traverse_switch(block, &switch_);
            return while_loop_source(ControlType::DoWhileLoop, Some(effective_header), Some(sw), None);
        }

        if node_type(&last) != NodeType::JumpCondition && node_type(&last) != NodeType::Jump {
            panic!("null");
        }
        {
            let be = lir_of(block).borrow().backedge.clone().expect("null");
            let be_node = self.graph.block(be.borrow().id);
            let st = ba::get_single_target(&be_node);
            let ok = st.as_ref().map(|t| Rc::ptr_eq(t, block)).unwrap_or(false);
            if !ok { panic!("null"); }
        }
        if node_type(&last) == NodeType::JumpCondition || node_type(&last) == NodeType::Jump {
            let (ltype, join, body, cond) = self.find_loop_join_and_body(block, &effective_header);
            let mut join_arm: Option<ControlBlock> = None;
            if let Some(j) = &join {
                self.push_scope(Some(block.clone()));
                self.push_scope(cond.clone());
                join_arm = self.traverse_join(Some(j));
                self.pop_scope();
                self.pop_scope();
            }
            let mut body_arm: Option<ControlBlock> = None;
            if let Some(b) = &body {
                self.push_scope(Some(block.clone()));
                self.push_scope(cond.clone());
                body_arm = Some(self.traverse_block_no_loop(b));
                self.pop_scope();
                self.pop_scope();
            }
            if let Some(ch) = &chain {
                if ltype != ControlType::DoWhileLoop {
                    return while_loop_logic(ltype, ch.clone(), body_arm, join_arm);
                }
            }
            return while_loop_source(ltype, cond, body_arm, join_arm);
        }
        return_block(block.clone())
    }

    fn traverse_switch(&mut self, block: &NodeBlockRef, switch_: &NodeRef) -> ControlBlock {
        let block_lir = lir_of(block);
        let mut dominators: Vec<LBlockRef> = block_lir.borrow().idominated.clone();
        let default_case = switch_default_case(switch_);
        let default_id = default_case.borrow().id;
        dominators.retain(|d| !Rc::ptr_eq(d, &default_case) && d.borrow().id != default_id);
        let cases = switch_cases(switch_);
        for c in &cases {
            let tid = c.target.borrow().id;
            dominators.retain(|d| !Rc::ptr_eq(d, &c.target) && d.borrow().id != tid);
        }
        let join: Option<NodeBlockRef> = if !dominators.is_empty() {
            if dominators.len() != 1 { panic!("null"); }
            let last_d = dominators.last().unwrap();
            let id = last_d.borrow().id;
            Some(self.graph.block(id))
        } else {
            None
        };
        let mut join_arm: Option<ControlBlock> = None;
        if let Some(j) = &join {
            let eff = ba::effective_target(Some(j)).expect("null");
            let eff_id = lir_of(&eff).borrow().id;
            if eff_id > block_lir.borrow().id {
                join_arm = self.traverse_join(Some(j));
            }
        }
        self.push_scope(Some(block.clone()));
        self.push_scope(join);
        let mut out_cases: Vec<SwitchBlockCase> = Vec::new();
        let default_block = self.graph.block(default_id);
        let mut default_arm: Option<ControlBlock> = None;
        if !self.is_join(Some(&default_block)) {
            default_arm = Some(self.traverse_block(&default_block));
        }
        self.push_scope(Some(default_block));
        for c in &cases {
            let tid = c.target.borrow().id;
            let target_block = self.graph.block(tid);
            let arm = self.traverse_block(&target_block);
            out_cases.push(SwitchBlockCase { values: c.values.clone(), target: Some(Box::new(arm)) });
        }
        self.pop_scope();
        self.pop_scope();
        self.pop_scope();
        switch_block(block.clone(), default_arm, out_cases, join_arm)
    }

    fn traverse_join(&mut self, block: Option<&NodeBlockRef>) -> Option<ControlBlock> {
        if self.is_join(block) {
            return None;
        }
        let b = block.expect("null");
        Some(self.traverse_block(b))
    }

    fn traverse_block_no_loop(&mut self, block: &NodeBlockRef) -> ControlBlock {
        let last = nb_last(block);
        if node_type(&last) == NodeType::JumpCondition {
            return self.traverse_if(block, &last);
        }
        if node_type(&last) == NodeType::Jump {
            let target = jump_target(&last).expect("null");
            if node_type(&nb_first(&target)) == NodeType::Label {
                let block_lir = lir_of(block);
                let ins = lir_instructions(&block_lir);
                if ins.last().map(|i| i.op()) == Some(Opcode::Jump) {
                    return goto_block(block.clone(), Some(target));
                }
            }
            let mut next: Option<ControlBlock> = None;
            if !self.is_join(Some(&target)) {
                next = Some(self.traverse_block(&target));
            }
            return statement_block(block.clone(), next);
        }
        if node_type(&last) == NodeType::Switch {
            return self.traverse_switch(block, &last);
        }
        if node_type(&last) != NodeType::Return { panic!("null"); }
        return_block(block.clone())
    }

    fn traverse_block(&mut self, block: &NodeBlockRef) -> ControlBlock {
        self.depth += 1;
        if self.depth > 1000 { self.depth -= 1; panic!("null"); }
        let r = self.traverse_block_inner(block);
        self.depth -= 1;
        r
    }

    fn traverse_block_inner(&mut self, block: &NodeBlockRef) -> ControlBlock {
        let has_backedge = lir_of(block).borrow().backedge.is_some();
        if has_backedge {
            return self.traverse_loop(block);
        }
        self.traverse_block_no_loop(block)
    }

    pub fn build(&mut self) -> ControlBlock {
        let b0 = self.graph.block(0);
        self.traverse_block(&b0)
    }
}
