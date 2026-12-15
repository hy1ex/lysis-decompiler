use crate::nodes::{NodeBlockRef, NodeRef};
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ControlType {
    If,
    Return,
    Statement,
    WhileLoop,
    DoWhileLoop,
    Switch,
    Goto,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LogicOperator {
    Or,
    And,
}

#[derive(Clone)]
pub enum LogicNode {
    Expr(NodeRef),
    SubChain(Rc<RefCell<LogicChain>>),
}

pub struct LogicChain {
    pub op: LogicOperator,
    pub nodes: Vec<LogicNode>,
}

pub type LogicChainRef = Rc<RefCell<LogicChain>>;

impl LogicChain {
    pub fn new(op: LogicOperator) -> LogicChainRef {
        Rc::new(RefCell::new(LogicChain { op, nodes: Vec::new() }))
    }
    pub fn append_expr(chain: &LogicChainRef, expr: NodeRef) {
        chain.borrow_mut().nodes.push(LogicNode::Expr(expr));
    }
    pub fn append_chain(chain: &LogicChainRef, sub: LogicChainRef) {
        chain.borrow_mut().nodes.push(LogicNode::SubChain(sub));
    }
}

pub struct SwitchBlockCase {
    pub values: Vec<i64>,
    pub target: Option<Box<ControlBlock>>,
}

pub enum ControlKind {
    If {
        true_arm: Option<Box<ControlBlock>>,
        false_arm: Option<Box<ControlBlock>>,
        join: Option<Box<ControlBlock>>,
        logic: Option<LogicChainRef>,
        invert: bool,
    },
    Return {
        chain: Option<LogicChainRef>,
    },
    Statement {
        next: Option<Box<ControlBlock>>,
    },
    WhileLoop {
        body: Option<Box<ControlBlock>>,
        join: Option<Box<ControlBlock>>,
        logic: Option<LogicChainRef>,
        loop_type: ControlType,
    },
    Switch {
        default_case: Option<Box<ControlBlock>>,
        cases: Vec<SwitchBlockCase>,
        join: Option<Box<ControlBlock>>,
    },
    Goto {
        target: Option<NodeBlockRef>,
    },
}

pub struct ControlBlock {
    pub source: Option<NodeBlockRef>,
    pub kind: ControlKind,
}

impl ControlBlock {
    pub fn new(source: Option<NodeBlockRef>, kind: ControlKind) -> ControlBlock {
        ControlBlock { source, kind }
    }
    pub fn ctype(&self) -> ControlType {
        match &self.kind {
            ControlKind::If { .. } => ControlType::If,
            ControlKind::Return { .. } => ControlType::Return,
            ControlKind::Statement { .. } => ControlType::Statement,
            ControlKind::WhileLoop { loop_type, .. } => *loop_type,
            ControlKind::Switch { .. } => ControlType::Switch,
            ControlKind::Goto { .. } => ControlType::Goto,
        }
    }
}

pub fn if_block_simple(
    source: NodeBlockRef,
    invert: bool,
    true_arm: Option<ControlBlock>,
    join: Option<ControlBlock>,
) -> ControlBlock {
    ControlBlock::new(
        Some(source),
        ControlKind::If {
            true_arm: true_arm.map(Box::new),
            false_arm: None,
            join: join.map(Box::new),
            logic: None,
            invert,
        },
    )
}

pub fn if_block_full(
    source: NodeBlockRef,
    invert: bool,
    true_arm: Option<ControlBlock>,
    false_arm: Option<ControlBlock>,
    join: Option<ControlBlock>,
) -> ControlBlock {
    ControlBlock::new(
        Some(source),
        ControlKind::If {
            true_arm: true_arm.map(Box::new),
            false_arm: false_arm.map(Box::new),
            join: join.map(Box::new),
            logic: None,
            invert,
        },
    )
}

pub fn if_block_logic_simple(
    source: NodeBlockRef,
    invert: bool,
    chain: LogicChainRef,
    true_arm: Option<ControlBlock>,
    join: Option<ControlBlock>,
) -> ControlBlock {
    ControlBlock::new(
        Some(source),
        ControlKind::If {
            true_arm: true_arm.map(Box::new),
            false_arm: None,
            join: join.map(Box::new),
            logic: Some(chain),
            invert,
        },
    )
}

pub fn if_block_logic_full(
    source: NodeBlockRef,
    invert: bool,
    chain: LogicChainRef,
    true_arm: Option<ControlBlock>,
    false_arm: Option<ControlBlock>,
    join: Option<ControlBlock>,
) -> ControlBlock {
    ControlBlock::new(
        Some(source),
        ControlKind::If {
            true_arm: true_arm.map(Box::new),
            false_arm: false_arm.map(Box::new),
            join: join.map(Box::new),
            logic: Some(chain),
            invert,
        },
    )
}

pub fn return_block(source: NodeBlockRef) -> ControlBlock {
    ControlBlock::new(Some(source), ControlKind::Return { chain: None })
}
pub fn return_block_logic(source: NodeBlockRef, chain: LogicChainRef) -> ControlBlock {
    ControlBlock::new(Some(source), ControlKind::Return { chain: Some(chain) })
}
pub fn statement_block(source: NodeBlockRef, next: Option<ControlBlock>) -> ControlBlock {
    ControlBlock::new(Some(source), ControlKind::Statement { next: next.map(Box::new) })
}
pub fn goto_block(source: NodeBlockRef, target: Option<NodeBlockRef>) -> ControlBlock {
    ControlBlock::new(Some(source), ControlKind::Goto { target })
}
pub fn while_loop_source(
    loop_type: ControlType,
    source: Option<NodeBlockRef>,
    body: Option<ControlBlock>,
    join: Option<ControlBlock>,
) -> ControlBlock {
    ControlBlock::new(
        source,
        ControlKind::WhileLoop {
            body: body.map(Box::new),
            join: join.map(Box::new),
            logic: None,
            loop_type,
        },
    )
}
pub fn while_loop_logic(
    loop_type: ControlType,
    logic: LogicChainRef,
    body: Option<ControlBlock>,
    join: Option<ControlBlock>,
) -> ControlBlock {
    ControlBlock::new(
        None,
        ControlKind::WhileLoop {
            body: body.map(Box::new),
            join: join.map(Box::new),
            logic: Some(logic),
            loop_type,
        },
    )
}
pub fn switch_block(
    source: NodeBlockRef,
    default_case: Option<ControlBlock>,
    cases: Vec<SwitchBlockCase>,
    join: Option<ControlBlock>,
) -> ControlBlock {
    ControlBlock::new(
        Some(source),
        ControlKind::Switch {
            default_case: default_case.map(Box::new),
            cases,
            join: join.map(Box::new),
        },
    )
}
