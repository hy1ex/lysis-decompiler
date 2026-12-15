use crate::block_analysis as ba;
use crate::model::*;
use crate::pawnfile::PawnFile;
use crate::util::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

struct LIR {
    entry: Option<LBlockRef>,
    instructions: Vec<LInst>,
    targets: HashMap<i64, LBlockRef>,
    entry_pc: i64,
    exit_pc: i64,
    arg_depth: i64,
}

impl LIR {
    fn new() -> LIR {
        LIR {
            entry: None,
            instructions: Vec::new(),
            targets: HashMap::new(),
            entry_pc: 0,
            exit_pc: 0,
            arg_depth: 0,
        }
    }
    fn is_target(&self, offs: i64) -> bool {
        if !(offs >= self.entry_pc && offs < self.exit_pc) { panic!("null"); }
        self.targets.contains_key(&offs)
    }
    fn block_of_target(&self, offs: i64) -> LBlockRef {
        if !(offs >= self.entry_pc && offs < self.exit_pc) { panic!("null"); }
        self.targets.get(&offs).cloned().expect("null")
    }
}

pub struct MethodParser {
    file: Rc<RefCell<PawnFile>>,
    func: FuncRef,
    pc: i64,
    current_pc: i64,
    lir: LIR,
    need_proc: bool,
}

impl MethodParser {
    pub fn new(file: Rc<RefCell<PawnFile>>, func: FuncRef) -> MethodParser {
        let start = func.borrow().addr;
        MethodParser {
            file,
            func,
            pc: start,
            current_pc: 0,
            lir: LIR::new(),
            need_proc: true,
        }
    }

    fn new_at(file: Rc<RefCell<PawnFile>>, func: FuncRef, pc: i64) -> MethodParser {
        MethodParser {
            file,
            func,
            pc,
            current_pc: 0,
            lir: LIR::new(),
            need_proc: false,
        }
    }

    fn read_int32(&mut self) -> i64 {
        self.pc += 4;
        let bytes = self.file.borrow().code.bytes.clone();
        let off = (self.pc - 4) as usize;
        to_int32(&bytes, off) as i64
    }

    fn read_uint32(&mut self) -> i64 {
        self.pc += 4;
        let bytes = self.file.borrow().code.bytes.clone();
        let off = (self.pc - 4) as usize;
        to_uint32(&bytes, off) as i64
    }

    fn read_op(&mut self) -> SPOpcode {
        let v = self.read_uint32();
        spopcode_from_u32(v as u32)
    }

    fn peek_op(&mut self) -> SPOpcode {
        let op = self.read_uint32();
        self.pc -= 4;
        spopcode_from_u32(op as u32)
    }

    fn add(&mut self, mut ins: LInst) -> LInst {
        ins.pc = self.current_pc;
        self.lir.instructions.push(ins.clone());
        ins
    }

    fn prepare_jump_target(&mut self, offset: i64) -> LBlockRef {
        if !self.lir.targets.contains_key(&offset) {
            self.lir.targets.insert(offset, new_lblock(offset));
        }
        self.lir.targets.get(&offset).unwrap().clone()
    }

    fn track_stack(&mut self, offset: i64) -> i64 {
        if offset < 0 {
            return offset;
        }
        if offset > self.lir.arg_depth && ((offset - 12) / 4) + 1 <= 32 {
            self.lir.arg_depth = offset;
        }
        offset
    }

    fn track_global(&mut self, addr: i64) -> i64 {
        self.file.borrow_mut().add_global(addr);
        addr
    }

    fn ins(kind: LKind) -> LInst {
        LInst::new(0, kind)
    }

    fn read_instruction(&mut self, op: SPOpcode) -> Result<LInst, String> {
        use SPOpcode::*;
        let result = match op {
            load_pri | load_alt => {
                let reg = if op == load_pri { Register::Pri } else { Register::Alt };
                let addr = self.read_int32();
                let a = self.track_global(addr);
                Self::ins(LKind::LoadGlobal { address: a, reg })
            }
            load_s_pri | load_s_alt => {
                let reg = if op == load_s_pri { Register::Pri } else { Register::Alt };
                let off = self.read_int32();
                let o = self.track_stack(off);
                Self::ins(LKind::LoadLocal { reg, offset: o })
            }
            lref_s_pri | lref_s_alt => {
                let reg = if op == lref_s_pri { Register::Pri } else { Register::Alt };
                let off = self.read_int32();
                let o = self.track_stack(off);
                Self::ins(LKind::LoadLocalRef { reg, offset: o })
            }
            stor_s_pri | stor_s_alt => {
                let reg = if op == stor_s_pri { Register::Pri } else { Register::Alt };
                let off = self.read_int32();
                let o = self.track_stack(off);
                Self::ins(LKind::StoreLocal { reg, offset: o })
            }
            sref_s_pri | sref_s_alt => {
                let reg = if op == sref_s_pri { Register::Pri } else { Register::Alt };
                let off = self.read_int32();
                let o = self.track_stack(off);
                Self::ins(LKind::StoreLocalRef { reg, offset: o })
            }
            load_i => Self::ins(LKind::Load { bytes: 4 }),
            lodb_i => {
                let b = self.read_int32();
                Self::ins(LKind::Load { bytes: b })
            }
            const_pri | const_alt => {
                let reg = if op == const_pri { Register::Pri } else { Register::Alt };
                let v = self.read_int32();
                Self::ins(LKind::Constant { val: v, reg })
            }
            addr_pri | addr_alt => {
                let reg = if op == addr_pri { Register::Pri } else { Register::Alt };
                let off = self.read_int32();
                let o = self.track_stack(off);
                Self::ins(LKind::StackAddress { reg, offset: o })
            }
            stor_pri | stor_alt => {
                let reg = if op == stor_pri { Register::Pri } else { Register::Alt };
                let addr = self.read_int32();
                let a = self.track_global(addr);
                Self::ins(LKind::StoreGlobal { address: a, reg })
            }
            stor_i => Self::ins(LKind::Store { bytes: 4 }),
            strb_i => {
                let b = self.read_int32();
                Self::ins(LKind::Store { bytes: b })
            }
            lidx => Self::ins(LKind::LoadIndex { shift: 4 }),
            lidx_b => {
                let s = self.read_int32();
                Self::ins(LKind::LoadIndex { shift: s })
            }
            idxaddr => Self::ins(LKind::IndexAddress { shift: 2 }),
            idxaddr_b => {
                let s = self.read_int32();
                Self::ins(LKind::IndexAddress { shift: s })
            }
            move_pri | move_alt => {
                let reg = if op == move_pri { Register::Pri } else { Register::Alt };
                Self::ins(LKind::Move { reg })
            }
            xchg => Self::ins(LKind::Exchange),
            push_pri | push_alt => {
                let reg = if op == push_pri { Register::Pri } else { Register::Alt };
                Self::ins(LKind::PushReg { reg })
            }
            push_c => {
                let v = self.read_int32();
                Self::ins(LKind::PushConstant { val: v })
            }
            push => {
                let addr = self.read_int32();
                let a = self.track_global(addr);
                Self::ins(LKind::PushGlobal { address: a })
            }
            push_s => {
                let off = self.read_int32();
                let o = self.track_stack(off);
                Self::ins(LKind::PushLocal { offset: o })
            }
            pop_pri | pop_alt => {
                let reg = if op == pop_pri { Register::Pri } else { Register::Alt };
                Self::ins(LKind::Pop { reg })
            }
            stack => {
                let a = self.read_int32();
                Self::ins(LKind::Stack { amount: a })
            }
            retn => Self::ins(LKind::Return),
            call => {
                let addr = self.read_int32();
                self.file.borrow_mut().add_function(addr);
                Self::ins(LKind::Call { address: addr })
            }
            jump => {
                let offset = self.read_uint32();
                let t = self.prepare_jump_target(offset);
                Self::ins(LKind::Jump { target: t, target_offs: offset })
            }
            jeq | jneq | jnz | jzer | jsgeq | jsless | jsgrtr | jsleq => {
                let offset = self.read_uint32();
                if offset == self.pc {
                    let t = self.prepare_jump_target(offset);
                    Self::ins(LKind::Jump { target: t, target_offs: offset })
                } else {
                    let true_target = self.prepare_jump_target(offset);
                    let false_target = self.prepare_jump_target(self.pc);
                    Self::ins(LKind::JumpCondition { spop: op, true_target, false_target, target_offs: offset })
                }
            }
            sdiv_alt | sub_alt => Self::ins(LKind::Binary { spop: op, lhs: Register::Alt, rhs: Register::Pri }),
            add | and | or | smul | sdiv | shr | shl | sub | sshr | xor => {
                Self::ins(LKind::Binary { spop: op, lhs: Register::Pri, rhs: Register::Alt })
            }
            shl_c_pri | shl_c_alt => {
                let reg = if op == shl_c_pri { Register::Pri } else { Register::Alt };
                let v = self.read_int32();
                Self::ins(LKind::ShiftLeftConstant { val: v, reg })
            }
            not | neg | invert => Self::ins(LKind::Unary { spop: op, reg: Register::Pri }),
            add_c => {
                let a = self.read_int32();
                Self::ins(LKind::AddConstant { amount: a })
            }
            smul_c => {
                let a = self.read_int32();
                Self::ins(LKind::MulConstant { amount: a })
            }
            zero_pri | zero_alt => {
                let reg = if op == zero_pri { Register::Pri } else { Register::Alt };
                Self::ins(LKind::Constant { val: 0, reg })
            }
            zero_s => {
                let off = self.read_int32();
                let o = self.track_stack(off);
                Self::ins(LKind::ZeroLocal { address: o })
            }
            zero => {
                let addr = self.read_int32();
                let a = self.track_global(addr);
                Self::ins(LKind::ZeroGlobal { address: a })
            }
            eq | neq | sleq | sgeq | sgrtr | sless => {
                Self::ins(LKind::Binary { spop: op, lhs: Register::Pri, rhs: Register::Alt })
            }
            eq_c_pri | eq_c_alt => {
                let reg = if op == eq_c_pri { Register::Pri } else { Register::Alt };
                let v = self.read_int32();
                Self::ins(LKind::EqualConstant { reg, value: v })
            }
            inc => {
                let addr = self.read_int32();
                let a = self.track_global(addr);
                Self::ins(LKind::IncGlobal { address: a })
            }
            dec => {
                let addr = self.read_int32();
                let a = self.track_global(addr);
                Self::ins(LKind::DecGlobal { address: a })
            }
            inc_s => {
                let off = self.read_int32();
                let o = self.track_stack(off);
                Self::ins(LKind::IncLocal { offset: o })
            }
            dec_s => {
                let off = self.read_int32();
                let o = self.track_stack(off);
                Self::ins(LKind::DecLocal { offset: o })
            }
            inc_i => Self::ins(LKind::IncI),
            inc_pri | inc_alt => {
                let reg = if op == inc_pri { Register::Pri } else { Register::Alt };
                Self::ins(LKind::IncReg { reg })
            }
            dec_pri | dec_alt => {
                let reg = if op == dec_pri { Register::Pri } else { Register::Alt };
                Self::ins(LKind::DecReg { reg })
            }
            dec_i => Self::ins(LKind::DecI),
            fill => {
                let a = self.read_int32();
                Self::ins(LKind::Fill { amount: a })
            }
            bounds => {
                let a = self.read_int32();
                Self::ins(LKind::Bounds { amount: a })
            }
            swap_pri | swap_alt => {
                let reg = if op == swap_pri { Register::Pri } else { Register::Alt };
                Self::ins(LKind::Swap { reg })
            }
            push_adr => {
                let off = self.read_int32();
                let o = self.track_stack(off);
                Self::ins(LKind::PushStackAddress { offset: o })
            }
            sysreq_c => {
                let index = self.read_uint32() as usize;
                let pre_peep = self.pc;
                let next_op = self.read_op();
                let next_value = self.read_int32();
                let last_val = {
                    match self.lir.instructions.last().map(|i| &i.kind) {
                        Some(LKind::PushConstant { val }) => *val,
                        _ => panic!("null"),
                    }
                };
                let mut arg_size = last_val;
                if !self.file.borrow().pass_arg_count_as_size() {
                    arg_size *= 4;
                }
                arg_size += 4;
                if next_op != stack || next_value != arg_size {
                    panic!("null");
                }
                let native = self.file.borrow().natives.clone().expect("null")[index].clone();
                Self::ins(LKind::SysReq { native: Some(native) })
            }
            sysreq_n => {
                let index = self.read_uint32() as usize;
                let v = self.read_uint32() as u32 as i32 as i64;
                self.add(Self::ins(LKind::PushConstant { val: v }));
                let native = self.file.borrow().natives.clone().expect("null")[index].clone();
                Self::ins(LKind::SysReq { native: Some(native) })
            }
            dbreak => Self::ins(LKind::DebugBreak),
            push2_s => {
                let v1 = self.read_int32();
                let o1 = self.track_stack(v1);
                self.add(Self::ins(LKind::PushLocal { offset: o1 }));
                let v2 = self.read_int32();
                let o2 = self.track_stack(v2);
                Self::ins(LKind::PushLocal { offset: o2 })
            }
            push2_adr => {
                let v1 = self.read_int32();
                let o1 = self.track_stack(v1);
                self.add(Self::ins(LKind::PushStackAddress { offset: o1 }));
                let v2 = self.read_int32();
                let o2 = self.track_stack(v2);
                Self::ins(LKind::PushStackAddress { offset: o2 })
            }
            push2_c => {
                let v1 = self.read_int32();
                self.add(Self::ins(LKind::PushConstant { val: v1 }));
                let v2 = self.read_int32();
                Self::ins(LKind::PushConstant { val: v2 })
            }
            push2 => {
                let v1 = self.read_int32();
                let a1 = self.track_global(v1);
                self.add(Self::ins(LKind::PushGlobal { address: a1 }));
                let v2 = self.read_int32();
                let a2 = self.track_global(v2);
                Self::ins(LKind::PushGlobal { address: a2 })
            }
            push3_s => {
                for _ in 0..2 {
                    let v = self.read_int32();
                    let o = self.track_stack(v);
                    self.add(Self::ins(LKind::PushLocal { offset: o }));
                }
                let v = self.read_int32();
                let o = self.track_stack(v);
                Self::ins(LKind::PushLocal { offset: o })
            }
            push3_adr => {
                for _ in 0..2 {
                    let v = self.read_int32();
                    let o = self.track_stack(v);
                    self.add(Self::ins(LKind::PushStackAddress { offset: o }));
                }
                let v = self.read_int32();
                let o = self.track_stack(v);
                Self::ins(LKind::PushStackAddress { offset: o })
            }
            push3_c => {
                for _ in 0..2 {
                    let v = self.read_int32();
                    self.add(Self::ins(LKind::PushConstant { val: v }));
                }
                let v = self.read_int32();
                Self::ins(LKind::PushConstant { val: v })
            }
            push3 => {
                for _ in 0..2 {
                    let v = self.read_int32();
                    let a = self.track_global(v);
                    self.add(Self::ins(LKind::PushGlobal { address: a }));
                }
                let v = self.read_int32();
                let a = self.track_global(v);
                Self::ins(LKind::PushGlobal { address: a })
            }
            push4_s => {
                for _ in 0..3 {
                    let v = self.read_int32();
                    let o = self.track_stack(v);
                    self.add(Self::ins(LKind::PushLocal { offset: o }));
                }
                let v = self.read_int32();
                let o = self.track_stack(v);
                Self::ins(LKind::PushLocal { offset: o })
            }
            push4_adr => {
                for _ in 0..3 {
                    let v = self.read_int32();
                    let o = self.track_stack(v);
                    self.add(Self::ins(LKind::PushStackAddress { offset: o }));
                }
                let v = self.read_int32();
                let o = self.track_stack(v);
                Self::ins(LKind::PushStackAddress { offset: o })
            }
            push4_c => {
                for _ in 0..3 {
                    let v = self.read_int32();
                    self.add(Self::ins(LKind::PushConstant { val: v }));
                }
                let v = self.read_int32();
                Self::ins(LKind::PushConstant { val: v })
            }
            push4 => {
                for _ in 0..3 {
                    let v = self.read_int32();
                    let a = self.track_global(v);
                    self.add(Self::ins(LKind::PushGlobal { address: a }));
                }
                let v = self.read_int32();
                let a = self.track_global(v);
                Self::ins(LKind::PushGlobal { address: a })
            }
            push5_s => {
                for _ in 0..4 {
                    let v = self.read_int32();
                    let o = self.track_stack(v);
                    self.add(Self::ins(LKind::PushLocal { offset: o }));
                }
                let v = self.read_int32();
                let o = self.track_stack(v);
                Self::ins(LKind::PushLocal { offset: o })
            }
            push5_c => {
                for _ in 0..4 {
                    let v = self.read_int32();
                    self.add(Self::ins(LKind::PushConstant { val: v }));
                }
                let v = self.read_int32();
                Self::ins(LKind::PushConstant { val: v })
            }
            push5_adr => {
                for _ in 0..4 {
                    let v = self.read_int32();
                    let o = self.track_stack(v);
                    self.add(Self::ins(LKind::PushStackAddress { offset: o }));
                }
                let v = self.read_int32();
                let o = self.track_stack(v);
                Self::ins(LKind::PushStackAddress { offset: o })
            }
            push5 => {
                for _ in 0..4 {
                    let v = self.read_int32();
                    let a = self.track_global(v);
                    self.add(Self::ins(LKind::PushGlobal { address: a }));
                }
                let v = self.read_int32();
                let a = self.track_global(v);
                Self::ins(LKind::PushGlobal { address: a })
            }
            load_both => {
                let a1 = self.read_int32();
                let a1 = self.track_global(a1);
                self.add(Self::ins(LKind::LoadGlobal { address: a1, reg: Register::Pri }));
                let a2 = self.read_int32();
                let a2 = self.track_global(a2);
                Self::ins(LKind::LoadGlobal { address: a2, reg: Register::Alt })
            }
            load_s_both => {
                let v1 = self.read_int32();
                let o1 = self.track_stack(v1);
                self.add(Self::ins(LKind::LoadLocal { reg: Register::Pri, offset: o1 }));
                let v2 = self.read_int32();
                let o2 = self.track_stack(v2);
                Self::ins(LKind::LoadLocal { reg: Register::Alt, offset: o2 })
            }
            const_ => {
                let a = self.read_int32();
                let a = self.track_global(a);
                let v = self.read_int32();
                Self::ins(LKind::StoreGlobalConstant { address: a, value: v })
            }
            const_s => {
                let a = self.read_int32();
                let a = self.track_stack(a);
                let v = self.read_int32();
                Self::ins(LKind::StoreLocalConstant { address: a, value: v })
            }
            heap => {
                let a = self.read_int32();
                Self::ins(LKind::Heap { amount: a })
            }
            movs => {
                let b = self.read_int32();
                Self::ins(LKind::MemCopy { bytes: b })
            }
            switch_ => {
                let table = self.read_uint32();
                let save_pc = self.pc;
                self.pc = table;
                let casetbl_op = self.read_op();
                if casetbl_op != SPOpcode::casetbl { panic!("null"); }
                let ncases = self.read_int32();
                let default_case = self.read_uint32();
                let mut cases: Vec<SwitchCase> = Vec::new();
                for _ in 0..ncases {
                    let value = self.read_int32();
                    let target_pc = self.read_uint32();
                    let target = self.prepare_jump_target(target_pc);
                    let mut multiple = false;
                    for c in cases.iter_mut() {
                        if Rc::ptr_eq(&c.target, &target) {
                            c.values.push(value);
                            multiple = true;
                            break;
                        }
                    }
                    if !multiple {
                        cases.push(SwitchCase { values: vec![value], target });
                    }
                }
                self.pc = save_pc;
                let default_block = self.prepare_jump_target(default_case);
                Self::ins(LKind::Switch { default_case: default_block, cases })
            }
            casetbl => {
                let ncases = self.read_int32();
                self.pc += ncases * 8 + 4;
                Self::ins(LKind::DebugBreak)
            }
            genarray => {
                let dims = self.read_int32() as i32;
                Self::ins(LKind::GenArray { dims, autozero: false })
            }
            genarray_z => {
                let dims = self.read_int32() as i32;
                Self::ins(LKind::GenArray { dims, autozero: true })
            }
            tracker_pop_setheap => Self::ins(LKind::TrackerPopSetHeap),
            tracker_push_c => {
                let v = self.read_int32() as i32;
                Self::ins(LKind::TrackerPushC { value: v })
            }
            stradjust_pri => Self::ins(LKind::StradjustPri),
            stackadjust => {
                let v = self.read_int32() as i32;
                if v > 0 { panic!("null"); }
                Self::ins(LKind::StackAdjust { value: v })
            }
            heap_save => Self::ins(LKind::HeapSave),
            heap_restore => Self::ins(LKind::HeapRestore),
            initarray_pri | initarray_alt => {
                let reg = if op == initarray_pri { Register::Pri } else { Register::Alt };
                let template = self.read_int32() as i32;
                let ivcount = self.read_int32() as i32;
                let copycount = self.read_int32() as i32;
                let fillcount = self.read_int32() as i32;
                let fillvalue = self.read_int32() as i32;
                Self::ins(LKind::InitArray { reg, template, ivcount, copycount, fillcount, fillvalue })
            }
            nop => Self::ins(LKind::DebugBreak),
            halt => {
                self.read_int32();
                Self::ins(LKind::DebugBreak)
            }
            lctrl => {
                let index = self.read_int32() as i32;
                Self::ins(LKind::LoadCtrl { index })
            }
            sctrl => {
                let index = self.read_int32() as i32;
                Self::ins(LKind::StoreCtrl { index })
            }
            line => {
                self.read_uint32();
                self.read_uint32();
                Self::ins(LKind::DebugBreak)
            }
            file => {
                let num = self.read_uint32();
                self.read_uint32();
                self.pc += num - 4;
                Self::ins(LKind::DebugBreak)
            }
            srange => {
                self.read_uint32();
                self.read_uint32();
                Self::ins(LKind::DebugBreak)
            }
            symtag => {
                self.read_uint32();
                Self::ins(LKind::DebugBreak)
            }
            symbol => {
                let num = self.read_uint32();
                self.read_uint32();
                self.read_uint32();
                self.pc += num - 8;
                Self::ins(LKind::DebugBreak)
            }
            _ => return Err(format!("Unrecognized opcode: {:?}", op)),
        };
        Ok(result)
    }

    fn read_all(&mut self) -> Result<(), String> {
        self.lir.entry_pc = self.pc;
        let code_len = self.file.borrow().code.bytes.len() as i64;

        if self.need_proc {
            while self.pc < code_len {
                self.current_pc = self.pc;
                let op = self.read_op();
                if op == SPOpcode::proc {
                    break;
                }
                match op {
                    SPOpcode::symtag => {
                        let ins = self.read_instruction(op)?;
                        self.add(ins);
                    }
                    _ => {
                        return Err(format!("invalid method, first op must be PROC, but found {:?}", op));
                    }
                }
            }
        }

        while self.pc < code_len {
            self.current_pc = self.pc;
            let op = self.read_op();
            if op == SPOpcode::proc || op == SPOpcode::endproc {
                break;
            }
            let ins = self.read_instruction(op)?;
            self.add(ins);
        }

        self.lir.exit_pc = self.pc;
        Ok(())
    }

    fn read_state_table(&mut self) -> Result<(), String> {
        self.lir.entry_pc = self.pc;
        self.current_pc = self.pc;
        let op = self.read_op();
        if op != SPOpcode::load_pri {
            panic!("null");
        }
        let ins = self.read_instruction(op)?;
        self.add(ins);

        self.current_pc = self.pc;
        let op = self.read_op();
        if op != SPOpcode::switch_ {
            panic!("null");
        }
        let ins = self.read_instruction(op)?;
        self.add(ins);

        let code_len = self.file.borrow().code.bytes.len() as i64;
        while self.pc < code_len {
            self.current_pc = self.pc;
            let op = self.read_op();
            if op != SPOpcode::casetbl {
                break;
            }
            let ins = self.read_instruction(op)?;
            self.add(ins);
        }
        self.lir.exit_pc = self.current_pc;

        let state_var_addr = match self.lir.instructions[0].kind {
            LKind::LoadGlobal { address, .. } => address,
            _ => panic!("null"),
        };
        let state_var = self.file.borrow().lookup_global(state_var_addr).expect("null");
        {
            let mut vb = state_var.borrow_mut();
            let addr = vb.addr;
            vb.set_name(&format!("g_statevar_{}", addr));
            vb.mark_as_state_variable();
        }

        let (default_pc, num_cases, case_vals_targets) = match &self.lir.instructions[1].kind {
            LKind::Switch { default_case, cases } => (
                default_case.borrow().pc,
                cases.len(),
                cases
                    .iter()
                    .map(|c| {
                        if c.values.len() != 1 { panic!("null"); }
                        (c.values[0], c.target.borrow().pc)
                    })
                    .collect::<Vec<(i64, i64)>>(),
            ),
            _ => panic!("null"),
        };

        let default_func = self.file.borrow_mut().add_function(default_pc);
        {
            let f = self.func.borrow();
            let name = f.sig.name.clone();
            let tag = f.sig.tag.clone();
            let tag_id = f.sig.tag_id;
            let mut db = default_func.borrow_mut();
            db.set_name(&name);
            db.set_state_addr(state_var_addr);
            db.set_tag(tag);
            db.set_tag_id(tag_id);
        }

        for (state_id, start_addr) in case_vals_targets.into_iter().take(num_cases) {
            let state_func = self.file.borrow_mut().add_function(start_addr);
            let f = self.func.borrow();
            let name = f.sig.name.clone();
            let tag = f.sig.tag.clone();
            let tag_id = f.sig.tag_id;
            let mut sb = state_func.borrow_mut();
            sb.set_name(&name);
            sb.set_state_id(state_id as i16);
            sb.set_state_addr(state_var_addr);
            sb.set_tag(tag);
            sb.set_tag_id(tag_id);
        }
        Ok(())
    }

    fn build_blocks(&mut self) -> Result<LGraph, String> {
        let entry_pc = self.lir.entry_pc;
        self.lir.entry = Some(new_lblock(entry_pc));
        let entry = self.lir.entry.clone().unwrap();

        let mut pending: Vec<LInst> = Vec::with_capacity(self.lir.instructions.len());
        let mut block: Option<LBlockRef> = Some(entry.clone());
        for i in 0..self.lir.instructions.len() {
            let ins = self.lir.instructions[i].clone();
            if self.lir.is_target(ins.pc) {
                let next = self.lir.block_of_target(ins.pc);
                let same = match &block {
                    Some(b) => Rc::ptr_eq(b, &next),
                    None => false,
                };
                if !same {
                    if let Some(cur) = &block {
                        let last_pending_control = pending.last().map(|x| x.is_control()).unwrap_or(false);
                        if pending.is_empty() || last_pending_control { panic!("null"); }
                        pending.push(LInst::new(0, LKind::Goto { target: next.clone() }));
                        lblock_add_predecessor(&next, cur);
                    }
                    // transitionBlocks(next)
                    if let Some(cur) = &block {
                        let pc = cur.borrow().pc;
                        if !(pc >= entry_pc && pc < self.lir.exit_pc) { panic!("null"); }
                        cur.borrow_mut().instructions = std::mem::take(&mut pending);
                    }
                    pending.clear();
                    block = Some(next);
                }
            }

            if block.is_none() {
                continue;
            }

            pending.push(ins.clone());

            match &ins.kind {
                LKind::Return => {
                    if let Some(cur) = &block {
                        cur.borrow_mut().instructions = std::mem::take(&mut pending);
                    }
                    pending.clear();
                    block = None;
                }
                LKind::Jump { target, .. } => {
                    let cur = block.clone().unwrap();
                    lblock_add_predecessor(target, &cur);
                    cur.borrow_mut().instructions = std::mem::take(&mut pending);
                    pending.clear();
                    block = None;
                }
                LKind::JumpCondition { true_target, false_target, .. } => {
                    let cur = block.clone().unwrap();
                    if let Some(nxt) = self.lir.instructions.get(i + 1) {
                        if nxt.pc != false_target.borrow().pc { panic!("null"); }
                    } else {
                        panic!("null");
                    }
                    lblock_add_predecessor(true_target, &cur);
                    lblock_add_predecessor(false_target, &cur);
                    cur.borrow_mut().instructions = std::mem::take(&mut pending);
                    pending.clear();
                    block = None;
                }
                LKind::Switch { default_case, cases } => {
                    let cur = block.clone().unwrap();
                    lblock_add_predecessor(default_case, &cur);
                    for c in cases {
                        lblock_add_predecessor(&c.target, &cur);
                    }
                    cur.borrow_mut().instructions = std::mem::take(&mut pending);
                    pending.clear();
                    block = None;
                }
                _ => {}
            }
        }

        let mut blocks = ba::order(&entry);

        // Remove dead references.
        for block in blocks.iter() {
            let mut num_predecessors = block.borrow().predecessors.len();
            let mut i = 0;
            while i < num_predecessors {
                let pred = {
                    let bb = block.borrow();
                    if i >= bb.predecessors.len() {
                        break;
                    }
                    bb.predecessors[i].clone()
                };
                let found = blocks.iter().any(|b| Rc::ptr_eq(b, &pred));
                if !found {
                    lblock_remove_predecessor(block, &pred);
                    num_predecessors -= 1;
                }
                i += 1;
            }
        }

        if !ba::is_reducible(&blocks) {
            return Err("control flow graph is not reducible".to_string());
        }

        ba::split_critical_edges(&blocks);

        blocks = ba::order(&entry);
        if !ba::is_reducible(&blocks) { panic!("null"); }

        ba::compute_dominators(&blocks);
        ba::compute_immediate_dominators(&blocks);
        ba::compute_dominator_tree(&blocks);
        let new_entry = {
            let file_ref = self.file.borrow();
            ba::enforce_stack_balance(&file_ref, &blocks)
        };
        if let Some(new_entry) = new_entry {
            let ne = ba::follow_goto(new_entry);
            let ne_pc = ne.borrow().pc;
            let mut sub_parser = MethodParser::new_at(self.file.clone(), self.func.clone(), ne_pc);
            sub_parser.read_all()?;
            let graph = sub_parser.build_blocks()?;
            if let Some(e) = &graph.entry {
                e.borrow_mut().pc = self.lir.entry_pc;
            }
            return Ok(graph);
        }
        ba::find_loops(&blocks);

        let graph = LGraph {
            entry: Some(blocks[0].clone()),
            blocks,
            nargs: self.get_num_args(),
        };
        Ok(graph)
    }

    pub fn preprocess(&mut self) -> Result<bool, String> {
        let op = self.peek_op();
        if op == SPOpcode::load_pri {
            self.read_state_table()?;
            let exit = self.get_exit_pc();
            self.func.borrow_mut().set_code_end(exit);
            return Ok(false);
        }
        self.read_all()?;
        Ok(true)
    }

    pub fn parse(&mut self) -> Result<Option<LGraph>, String> {
        if !self.preprocess()? {
            return Ok(None);
        }
        Ok(Some(self.build_blocks()?))
    }

    pub fn get_exit_pc(&self) -> i64 {
        self.lir.exit_pc
    }

    pub fn get_num_args(&self) -> i32 {
        if self.lir.arg_depth > 0 {
            (((self.lir.arg_depth - 12) / 4) + 1) as i32
        } else {
            0
        }
    }
}
