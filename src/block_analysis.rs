use crate::model::*;
use crate::nodes::*;
use crate::pawnfile::PawnFile;
use std::cell::RefCell;
use std::rc::Rc;

pub fn order(entry: &LBlockRef) -> Vec<LBlockRef> {
    let mut pending: Vec<LBlockRef> = Vec::new();
    let mut successors: Vec<usize> = Vec::new();
    let mut done: Vec<LBlockRef> = Vec::new();

    let mut current = entry.clone();
    let mut next_successor: usize = 0;

    loop {
        if !current.borrow().marked {
            current.borrow_mut().marked = true;
            let num_succ = lblock_num_successors(&current);
            if next_successor < num_succ {
                pending.push(current.clone());
                successors.push(next_successor);
                current = lblock_get_successor(&current, next_successor);
                next_successor = 0;
                continue;
            }
            done.push(current.clone());
        }
        if pending.is_empty() {
            break;
        }
        current = pending.pop().unwrap();
        if !current.borrow().marked { panic!("null"); }
        current.borrow_mut().marked = false;
        next_successor = successors.pop().unwrap() + 1;
    }

    let mut blocks = Vec::new();
    while let Some(current) = done.pop() {
        if !current.borrow().marked { panic!("null"); }
        current.borrow_mut().marked = false;
        let id = blocks.len();
        current.borrow_mut().id = id;
        blocks.push(current);
    }
    blocks
}

pub fn split_critical_edges(blocks: &[LBlockRef]) {
    for block in blocks {
        if lblock_num_successors(block) < 2 {
            continue;
        }
        let mut j = 0;
        while j < lblock_num_successors(block) {
            let target = lblock_get_successor(block, j);
            if target.borrow().predecessors.len() < 2 {
                j += 1;
                continue;
            }
            let split = new_lblock(block.borrow().pc);
            let ins = LInst::new(0, LKind::Goto { target: target.clone() });
            split.borrow_mut().instructions = vec![ins];
            lblock_replace_successor(block, j, split.clone());
            lblock_remove_predecessor(&target, block);
            lblock_add_predecessor(&target, &split);
            lblock_add_predecessor(&split, block);
            j += 1;
        }
    }
}

struct RBlock {
    predecessors: Vec<usize>,
    successors: Vec<usize>,
}

pub fn is_reducible(blocks: &[LBlockRef]) -> bool {
    let n = blocks.len();
    let mut rblocks: Vec<RBlock> = (0..n).map(|_| RBlock { predecessors: Vec::new(), successors: Vec::new() }).collect();
    for i in 0..n {
        let block = &blocks[i];
        let (preds, succs) = {
            let bb = block.borrow();
            let preds: Vec<usize> = bb.predecessors.iter().map(|p| p.borrow().id).collect();
            let num_succ = lblock_num_successors(block);
            let mut succs = Vec::new();
            for j in 0..num_succ {
                succs.push(lblock_get_successor(block, j).borrow().id);
            }
            (preds, succs)
        };
        rblocks[i].predecessors = preds;
        rblocks[i].successors = succs;
    }

    let mut queue: Vec<usize> = (0..n).collect();
    loop {
        let mut delete_queue: Vec<usize> = Vec::new();
        let snapshot = queue.clone();
        for &ri in &snapshot {
            rblocks[ri].predecessors.retain(|x| *x != ri);
            rblocks[ri].successors.retain(|x| *x != ri);
            if rblocks[ri].predecessors.len() == 1 {
                delete_queue.push(ri);
                let predecessor = rblocks[ri].predecessors[0];
                rblocks[predecessor].successors.retain(|x| *x != ri);
                let succs = rblocks[ri].successors.clone();
                for succ in succs {
                    rblocks[succ].predecessors.retain(|x| *x != ri);
                    if !rblocks[succ].predecessors.contains(&predecessor) {
                        rblocks[succ].predecessors.push(predecessor);
                    }
                    if !rblocks[predecessor].successors.contains(&succ) {
                        rblocks[predecessor].successors.push(succ);
                    }
                }
            }
        }
        if delete_queue.is_empty() {
            break;
        }
        for d in delete_queue {
            if let Some(pos) = queue.iter().position(|x| *x == d) {
                queue.remove(pos);
            }
        }
    }
    queue.len() == 1
}

pub fn compute_dominators(blocks: &[LBlockRef]) {
    let n = blocks.len();
    let mut doms: Vec<Vec<bool>> = vec![vec![false; n]; n];
    if n == 0 {
        return;
    }
    doms[0][0] = true;
    for i in 1..n {
        for j in 0..n {
            doms[i][j] = true;
        }
    }
    let mut changed;
    loop {
        changed = false;
        for i in 1..n {
            let block = blocks[i].clone();
            let num_preds = block.borrow().predecessors.len();
            for j in 0..num_preds {
                let pred = block.borrow().predecessors[j].clone();
                let bid = block.borrow().id;
                let pid = pred.borrow().id;
                let old = doms[i].clone();
                for x in 0..n {
                    doms[bid][x] = doms[bid][x] && doms[pid][x];
                }
                doms[bid][bid] = true;
                if doms[bid] != old {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    for i in 0..n {
        let block = blocks[i].clone();
        let bid = block.borrow().id;
        let mut list: Vec<LBlockRef> = Vec::new();
        for j in 0..n {
            if doms[bid][j] {
                list.push(blocks[j].clone());
            }
        }
        block.borrow_mut().dominators = list;
    }
}

fn strictly_dominates_a_dominator(from: &LBlockRef, dom: &LBlockRef) -> bool {
    let from_doms = from.borrow().dominators.clone();
    for other in from_doms {
        if Rc::ptr_eq(&other, from) || Rc::ptr_eq(&other, dom) {
            continue;
        }
        let other_doms = other.borrow().dominators.clone();
        for x in other_doms {
            if Rc::ptr_eq(&x, dom) {
                return true;
            }
        }
    }
    false
}

fn compute_immediate_dominator(block: &LBlockRef) {
    let doms = block.borrow().dominators.clone();
    for dom in doms {
        if Rc::ptr_eq(&dom, block) {
            continue;
        }
        if !strictly_dominates_a_dominator(block, &dom) {
            block.borrow_mut().idom = Some(dom);
            return;
        }
    }
    // assert(false) unreachable in valid graphs
}

pub fn compute_immediate_dominators(blocks: &[LBlockRef]) {
    if blocks.is_empty() {
        return;
    }
    blocks[0].borrow_mut().idom = Some(blocks[0].clone());
    for i in 1..blocks.len() {
        compute_immediate_dominator(&blocks[i]);
    }
}

pub fn compute_dominator_tree(blocks: &[LBlockRef]) {
    let n = blocks.len();
    let mut idominated: Vec<Vec<LBlockRef>> = (0..n).map(|_| Vec::new()).collect();
    for i in 1..n {
        let block = blocks[i].clone();
        let idom_id = block.borrow().idom.as_ref().expect("null").borrow().id;
        idominated[idom_id].push(block);
    }
    for i in 0..n {
        blocks[i].borrow_mut().idominated = idominated[i].clone();
    }
}

pub fn follow_goto(block: LBlockRef) -> LBlockRef {
    if block.borrow().instructions.len() > 1 {
        return block;
    }
    let last = lblock_last(&block);
    if last.op() != Opcode::Goto {
        return block;
    }
    let target = last.get_successor(0);
    follow_goto(target)
}

fn find_skipping_parent(blocks: &[LBlockRef], unbalanced_id: usize, block: &LBlockRef) -> Option<LBlockRef> {
    let idom_block = {
        let idom_id = block.borrow().idom.as_ref().expect("null").borrow().id;
        blocks[idom_id].clone()
    };
    let last_ins = lblock_last(&idom_block);
    if last_ins.op() == Opcode::JumpCondition {
        let t = lblock_get_successor(&idom_block, 0);
        let f = lblock_get_successor(&idom_block, 1);
        let target = if Rc::ptr_eq(&t, block) {
            f
        } else if Rc::ptr_eq(&f, block) {
            t
        } else {
            return find_skipping_parent(blocks, unbalanced_id, &idom_block);
        };
        if target.borrow().id > unbalanced_id {
            return Some(target);
        }
        return find_skipping_parent(blocks, unbalanced_id, &idom_block);
    }
    None
}

struct BalanceValidator<'a> {
    stack_levels: Vec<i32>,
    file: &'a PawnFile,
}

impl<'a> BalanceValidator<'a> {
    fn find_unbalanced_block(&mut self, block: &LBlockRef) -> Option<LBlockRef> {
        let bid = block.borrow().id;
        let num_preds = block.borrow().predecessors.len();
        for i in 0..num_preds {
            let pred = block.borrow().predecessors[i].clone();
            let pid = pred.borrow().id;
            if pid >= bid {
                continue;
            }
            if self.stack_levels[bid] == 0 {
                self.stack_levels[bid] = self.stack_levels[pid];
            }
        }

        let mut last_constant: Option<i64> = None;
        let instructions = block.borrow().instructions.clone();
        for ins in instructions {
            match &ins.kind {
                LKind::Stack { amount } => {
                    if *amount < 0 {
                        self.stack_levels[bid] += (*amount / -4) as i32;
                    } else {
                        self.stack_levels[bid] -= (*amount / 4) as i32;
                    }
                }
                LKind::PushConstant { val } => {
                    last_constant = Some(*val);
                    self.stack_levels[bid] += 1;
                    continue;
                }
                LKind::PushGlobal { .. } | LKind::PushLocal { .. } | LKind::PushReg { .. } | LKind::PushStackAddress { .. } => {
                    self.stack_levels[bid] += 1;
                }
                LKind::AddConstant { amount } => {
                    last_constant = Some(*amount);
                    continue;
                }
                LKind::StoreCtrl { index } => {
                    if *index != 4 { panic!("null"); }
                    let lc = last_constant.expect("null");
                    self.stack_levels[bid] = (lc / -4) as i32;
                }
                LKind::StackAdjust { value } => {
                    self.stack_levels[bid] = *value / -4;
                }
                LKind::Call { .. } | LKind::SysReq { .. } => {
                    let mut lc = last_constant.expect("null");
                    if self.file.pass_arg_count_as_size() {
                        lc /= 4;
                    }
                    self.stack_levels[bid] -= lc as i32;
                    self.stack_levels[bid] -= 1;
                }
                LKind::GenArray { dims, .. } => {
                    self.stack_levels[bid] -= *dims;
                    self.stack_levels[bid] += 1;
                }
                LKind::Pop { .. } => {
                    self.stack_levels[bid] -= 1;
                }
                _ => {}
            }
            last_constant = None;
            if self.stack_levels[bid] < 0 {
                return Some(block.clone());
            }
        }

        let children = block.borrow().idominated.clone();
        for child in children {
            if let Some(u) = self.find_unbalanced_block(&child) {
                return Some(u);
            }
        }
        None
    }
}

pub fn enforce_stack_balance(file: &PawnFile, blocks: &[LBlockRef]) -> Option<LBlockRef> {
    let mut validator = BalanceValidator { stack_levels: vec![0; blocks.len()], file };
    let unbalanced = validator.find_unbalanced_block(&blocks[0])?;
    let unbalanced_id = unbalanced.borrow().id;
    // idomBlock / lastIns: assert lastIns is JumpCondition (assertions disabled in Java)
    find_skipping_parent(blocks, unbalanced_id, &unbalanced)
}

fn skip_contained_loop(mut block: LBlockRef, header: Option<LBlockRef>) -> LBlockRef {
    loop {
        let loop_opt = block.borrow().loop_.clone();
        let is_self_loop = match &loop_opt {
            Some(l) => Rc::ptr_eq(l, &block),
            None => false,
        };
        if !(loop_opt.is_some() && is_self_loop) {
            break;
        }
        let l_opt = block.borrow().loop_.clone();
        if let Some(l) = l_opt {
            block = l;
        }
        if let Some(h) = &header {
            if Rc::ptr_eq(&block, h) {
                break;
            }
        }
        block = get_loop_predecessor(&block);
    }
    block
}

fn get_loop_predecessor(block: &LBlockRef) -> LBlockRef {
    {
        let bb = block.borrow();
        let is_self_loop = bb.loop_.as_ref().map(|l| Rc::ptr_eq(l, block)).unwrap_or(false);
        if !is_self_loop { panic!("null"); }
    }
    let preds = block.borrow().predecessors.clone();
    if preds.len() != 2 {
        panic!("null");
    }
    let p0 = preds[0].clone();
    let p1 = preds[1].clone();
    let bid = block.borrow().id;
    if p0.borrow().id < bid {
        if !(p1.borrow().id >= bid) { panic!("null"); }
        return p0;
    }
    if !(p1.borrow().id < bid) { panic!("null"); }
    p1
}

struct LoopBodyWorklist {
    stack: Vec<LBlockRef>,
    backedge: LBlockRef,
}

impl LoopBodyWorklist {
    fn scan(&mut self, block: &LBlockRef) {
        let num_preds = block.borrow().predecessors.len();
        for i in 0..num_preds {
            let mut pred = block.borrow().predecessors[i].clone();
            let backedge_loop = self.backedge.borrow().loop_.clone();
            let pred_loop = pred.borrow().loop_.clone();
            let same_loop = match (&pred_loop, &backedge_loop) {
                (None, None) => true,
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            };
            if same_loop {
                continue;
            }
            pred = skip_contained_loop(pred, backedge_loop.clone());
            let ok = match (&pred.borrow().loop_, &backedge_loop) {
                (None, _) => true,
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            };
            if !ok { panic!("null"); }
            if pred.borrow().loop_.is_some() {
                continue;
            }
            self.stack.push(pred);
        }
    }
    fn empty(&self) -> bool {
        self.stack.is_empty()
    }
    fn pop(&mut self) -> LBlockRef {
        self.stack.pop().unwrap()
    }
}

fn mark_loop(backedge: LBlockRef) {
    let mut worklist = LoopBodyWorklist { stack: Vec::new(), backedge: backedge.clone() };
    worklist.scan(&backedge);
    while !worklist.empty() {
        let block = worklist.pop();
        worklist.scan(&block);
        let header = backedge.borrow().loop_.clone();
        block.borrow_mut().loop_ = header;
    }
}

pub fn find_loops(blocks: &[LBlockRef]) {
    for i in 1..blocks.len() {
        let block = blocks[i].clone();
        let num_succ = lblock_num_successors(&block);
        for j in 0..num_succ {
            let successor = lblock_get_successor(&block, j);
            if successor.borrow().id < block.borrow().id {
                successor.borrow_mut().backedge = Some(block.clone());
                successor.borrow_mut().loop_ = Some(successor.clone());
                block.borrow_mut().loop_ = Some(successor.clone());
                break;
            }
        }
    }
    for block in blocks {
        let backedge = block.borrow().backedge.clone();
        if let Some(b) = backedge {
            mark_loop(b);
        }
    }
}

pub fn get_single_target(block: &NodeBlockRef) -> Option<NodeBlockRef> {
    let last = nb_last(block);
    if node_type(&last) != NodeType::Jump {
        return None;
    }
    jump_target(&last)
}

pub fn get_empty_target(block: &NodeBlockRef) -> Option<NodeBlockRef> {
    if !Rc::ptr_eq(&nb_last(block), &nb_first(block)) {
        return None;
    }
    get_single_target(block)
}

pub fn effective_target_no_loop(block: Option<&NodeBlockRef>) -> Option<NodeBlockRef> {
    let block = match block {
        Some(b) => b,
        None => return None,
    };
    let mut target = block.clone();
    let mut recursion_check: Vec<NodeBlockRef> = vec![block.clone()];
    let mut cur = Some(block.clone());
    loop {
        let next = match &cur {
            Some(c) => get_empty_target(c),
            None => None,
        };
        let next = match next {
            Some(n) => n,
            None => return Some(target),
        };
        if recursion_check.iter().any(|b| Rc::ptr_eq(b, &next)) {
            return None;
        }
        recursion_check.push(next.clone());
        target = next.clone();
        cur = Some(next);
    }
}

pub fn effective_target(block: Option<&NodeBlockRef>) -> Option<NodeBlockRef> {
    let mut cur = match block {
        Some(b) => b.clone(),
        None => return None,
    };
    let mut target = cur.clone();
    loop {
        match get_empty_target(&cur) {
            Some(n) => {
                target = n.clone();
                cur = n;
            }
            None => return Some(target),
        }
    }
}

pub fn constant_setting_target(block: &NodeBlockRef) -> Option<NodeBlockRef> {
    let mut target = block.clone();
    let mut cur = block.clone();
    loop {
        let is_const_jump = {
            let lir = cur.borrow().lir.clone();
            let ins = lir.borrow().instructions.clone();
            ins.len() == 2
                && ins[0].op() == Opcode::Constant
                && (ins[1].op() == Opcode::Jump || ins[1].op() == Opcode::Goto)
        };
        if is_const_jump {
            return Some(target);
        }
        match get_empty_target(&cur) {
            Some(n) => {
                target = n.clone();
                cur = n;
            }
            None => return None,
        }
    }
}
