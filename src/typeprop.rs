use crate::model::*;
use crate::nodes::*;
use crate::types::*;
use crate::util::split_percent;

pub struct ForwardTypePropagation<'a> {
    pub graph: &'a NodeGraph,
}

impl<'a> ForwardTypePropagation<'a> {
    pub fn new(graph: &'a NodeGraph) -> Self {
        ForwardTypePropagation { graph }
    }

    pub fn propagate(&self) {
        for bi in 0..self.graph.num_blocks() {
            let block = self.graph.block(bi);
            let sentinel = block.borrow().sentinel.clone();
            let mut cur = nb_first(&block);
            while !std::rc::Rc::ptr_eq(&cur, &sentinel) {
                let node = cur.clone();
                let next = node_next(&node).unwrap_or_else(|| sentinel.clone());
                self.visit_node(&node);
                cur = next;
            }
        }
    }

    fn visit_node(&self, node: &NodeRef) {
        match node_type(node) {
            NodeType::DeclareLocal => self.visit_declare_local(node),
            NodeType::LocalRef => {
                let local = node_get_operand(node, 0).expect("null");
                let local_types = node_type_set(&local);
                node_add_types(node, &local_types);
            }
            NodeType::JumpCondition => {
                node_add_type(node, TypeUnit::new_cell(PawnType::from_cell(CellType::Bool)));
            }
            NodeType::SysReq => {
                if let Some(n) = sysreq_native(node) {
                    let args = n.borrow().args().cloned();
                    self.visit_signature(node, args);
                }
            }
            NodeType::Call => {
                if let Some(f) = call_function(node) {
                    let args = f.borrow().args().cloned();
                    self.visit_signature(node, args);
                }
            }
            NodeType::BoundsCheck => {
                let op0 = node_get_operand(node, 0).expect("null");
                node_set_used_as_array_index(&op0);
            }
            NodeType::ArrayRef => {
                let abase = node_get_operand(node, 0).expect("null");
                let base_types = node_type_set(&abase);
                for i in 0..base_types.num_types() {
                    node_add_type(node, base_types.get(i).clone());
                }
            }
            NodeType::Store => {
                let op0 = node_get_operand(node, 0).expect("null");
                let op1 = node_get_operand(node, 1);
                if node_type_set_num(&op0) == 1 && op1.as_ref().map(|n| node_type(n)) == Some(NodeType::Constant) {
                    let tu = node_type_set_0(&op0);
                    let rhs = op1.unwrap();
                    if tu.kind == TypeUnitKind::Cell {
                        let pt = tu.ptype().clone();
                        node_add_type(&rhs, TypeUnit::new_cell(PawnType::from_cell(pt.ctype)));
                    } else if tu.kind == TypeUnitKind::Reference {
                        let inner_pt = tu.inner().ptype().clone();
                        node_add_type(&rhs, TypeUnit::new_cell(PawnType::from_cell(inner_pt.ctype)));
                    }
                }
            }
            NodeType::Load => {
                let from = node_get_operand(node, 0).expect("null");
                let from_types = node_type_set(&from);
                for i in 0..from_types.num_types() {
                    let tu = from_types.get(i).clone();
                    let actual = match tu.load() {
                        Some(a) => a,
                        None => tu,
                    };
                    node_add_type(node, actual);
                }
            }
            NodeType::Global => {
                if let Some(var) = global_var(node) {
                    let tu_opt = {
                        let vb = var.borrow();
                        TypeUnit::from_variable(&vb)
                    };
                    let tu = tu_opt.expect("null");
                    node_add_type(node, tu);
                }
            }
            NodeType::GenArray => {
                let pc = genarray_pc(node);
                let off = genarray_offset(node);
                let var = self.lookup_local_var(pc, off);
                genarray_set_var(node, var.clone());
                let n = node_num_operands(node);
                for i in 0..n {
                    if let Some(op) = node_get_operand(node, i) {
                        self.visit_node(&op);
                    }
                }
                if let Some(var) = var {
                    let tu_opt = {
                        let vb = var.borrow();
                        TypeUnit::from_variable(&vb)
                    };
                    let tu = tu_opt.expect("null");
                    let wrapped = TypeUnit::new_ref(tu);
                    node_add_type(node, wrapped);
                }
            }
            _ => {}
        }
    }

    fn lookup_local_var(&self, pc: i64, offset: i64) -> Option<VarRef> {
        {
            let file = self.graph.file.borrow();
            if let Some(v) = file.lookup_variable(pc, offset, Scope::Local) {
                return Some(v);
            }
        }
        let func = self.graph.function.as_ref()?;
        let (fstart, fend) = {
            let fb = func.borrow();
            (fb.code_start(), fb.code_end())
        };
        let file = self.graph.file.borrow();
        let mut best: Option<(i64, VarRef)> = None;
        for var in &file.variables {
            let vb = var.borrow();
            if vb.scope != Scope::Local || vb.addr != offset {
                continue;
            }
            if vb.code_end < fstart || vb.code_start > fend {
                continue;
            }
            let dist = if pc >= vb.code_start && pc < vb.code_end {
                0
            } else if pc < vb.code_start {
                vb.code_start - pc
            } else {
                pc - vb.code_end
            };
            if best.as_ref().map(|(d, _)| dist < *d).unwrap_or(true) {
                best = Some((dist, var.clone()));
            }
        }
        best.map(|(_, v)| v)
    }

    fn visit_declare_local(&self, local: &NodeRef) {
        let pc = local_pc(local);
        let offset = local_offset(local);
        let var = self.lookup_local_var(pc, offset);
        local_set_var(local, var.clone());
        if let Some(var) = var {
            let (tu_opt, is_float, tag, rtti) = {
                let vb = var.borrow();
                (
                    TypeUnit::from_variable(&vb),
                    vb.is_float(),
                    vb.tag.clone(),
                    vb.rtti_type.clone(),
                )
            };
            let tu = tu_opt.expect("null");
            {
                node_add_type(local, TypeUnit::new_ref(tu.clone()));
                if let Some(val) = local_value(local) {
                    if node_type(&val) == NodeType::Constant && is_float {
                        let mut raw: Option<TypeUnit> = None;
                        if let Some(t) = tag {
                            raw = Some(TypeUnit::new_cell(PawnType::from_tag(Some(t))));
                        }
                        if let Some(rt) = rtti {
                            raw = Some(TypeUnit::new_cell(PawnType::from_rtti(rt)));
                        }
                        let rtu = raw.expect("null");
                        node_add_type(&val, rtu);
                    }
                }
            }
        }
    }

    fn visit_signature(&self, call: &NodeRef, args_opt: Option<Vec<Argument>>) {
        let args = match args_opt {
            Some(a) => a,
            None => return,
        };
        let nargs = args.len();
        let num_operands = node_num_operands(call);
        let format_index: usize;
        if node_type(call) == NodeType::SysReq {
            if nargs < 2 {
                return;
            }
            if args[nargs - 1].vtype != VariableType::Variadic {
                return;
            }
            if !args[nargs - 2].is_string() {
                return;
            }
            if num_operands == nargs - 2 {
                return;
            }
            format_index = nargs - 2;
        } else {
            if nargs == 0 || num_operands <= nargs {
                return;
            }
            let format_arg = args[nargs - 1].clone();
            if !format_arg.is_string() {
                return;
            }
            format_index = nargs - 1;
        }

        let format_node = match node_get_operand(call, format_index) {
            Some(n) => n,
            None => return,
        };
        if node_type(&format_node) != NodeType::DeclareLocal {
            return;
        }
        let fmt_op0 = match node_get_operand(&format_node, 0) {
            Some(n) => n,
            None => return,
        };
        if node_type(&fmt_op0) != NodeType::String {
            return;
        }
        let format_string = string_value(&fmt_op0).replace("%%", "");
        let parts_ref = split_percent(&format_string);
        let parts: Vec<String> = parts_ref.iter().map(|s| s.to_string()).collect();
        let mut argument_index = format_index + 1;
        let mut i = 1;
        while i < parts.len() && argument_index < num_operands {
            let first_char = parts[i].chars().next();
            match first_char {
                Some('f') => {
                    if let Some(float_arg) = node_get_operand(call, argument_index) {
                        if node_type_set_num(&float_arg) == 0 {
                            node_add_type(&float_arg, TypeUnit::new_cell(PawnType::from_cell(CellType::Float)));
                        }
                    }
                }
                Some('s') | Some('t') | Some('T') => {
                    if let Some(string_arg) = node_get_operand(call, argument_index) {
                        if first_char == Some('T') {
                            argument_index += 1;
                        }
                        if node_type_set_num(&string_arg) == 0 && node_type(&string_arg) != NodeType::Heap {
                            let tag = args[format_index].tag.clone();
                            let pt = PawnType::from_tag(tag);
                            node_add_type(&string_arg, TypeUnit::new_array(pt, 1));
                        }
                    }
                }
                Some('c') => {
                    if let Some(char_arg) = node_get_operand(call, argument_index) {
                        if node_type_set_num(&char_arg) == 0 {
                            node_add_type(&char_arg, TypeUnit::new_cell(PawnType::from_cell(CellType::Character)));
                        }
                    }
                }
                _ => {}
            }
            argument_index += 1;
            i += 1;
        }
    }
}

// -------------------- Backward --------------------

pub struct BackwardTypePropagation<'a> {
    pub graph: &'a NodeGraph,
}

impl<'a> BackwardTypePropagation<'a> {
    pub fn new(graph: &'a NodeGraph) -> Self {
        BackwardTypePropagation { graph }
    }

    pub fn propagate(&self) {
        let mut bi = self.graph.num_blocks();
        while bi > 0 {
            bi -= 1;
            let block = self.graph.block(bi);
            let sentinel = block.borrow().sentinel.clone();
            let mut cur = nb_last(&block);
            while !std::rc::Rc::ptr_eq(&cur, &sentinel) {
                let node = cur.clone();
                let prev = node_prev(&node).unwrap_or_else(|| sentinel.clone());
                self.visit_node(&block, &node);
                cur = prev;
            }
        }
    }

    fn propagate_inputs(lhs: &NodeRef, rhs: &NodeRef) {
        let lhs_types = node_type_set(lhs);
        let rhs_types = node_type_set(rhs);
        node_add_types(lhs, &rhs_types);
        node_add_types(rhs, &lhs_types);
    }

    fn constant_to_reference(&self, node: &NodeRef, tu: Option<&TypeUnit>) -> Option<NodeRef> {
        let value = constant_value(node);
        let global = {
            let f = self.graph.file.borrow();
            let pc = constant_pc(node);
            match f.lookup_global(value) {
                Some(g) => Some(g),
                None => f.lookup_variable(pc, value, Scope::Static),
            }
        };
        if let Some(g) = global {
            return Some(new_global(Some(g)));
        }
        if let Some(t) = tu {
            if t.is_string() {
                let s = self.graph.file.borrow().string_from_data(value);
                return Some(new_string(s));
            }
        }
        None
    }

    fn visit_node(&self, block: &NodeBlockRef, node: &NodeRef) {
        match node_type(node) {
            NodeType::Constant => self.visit_constant(block, node),
            NodeType::DeclareLocal => {
                if let Some(value) = local_value(node) {
                    if local_var(node).is_none() {
                        let ts = node_type_set(node);
                        node_add_types(&value, &ts);
                    }
                }
            }
            NodeType::LocalRef => {
                let local = node_get_operand(node, 0).expect("null");
                let ts = node_type_set(&local);
                node_add_types(node, &ts);
            }
            NodeType::JumpCondition => {
                if let Some(op0) = node_get_operand(node, 0) {
                    if node_type(&op0) == NodeType::Binary {
                        let lhs = node_get_operand(&op0, 0).expect("null");
                        let rhs = node_get_operand(&op0, 1).expect("null");
                        Self::propagate_inputs(&lhs, &rhs);
                    }
                }
            }
            NodeType::Call => {
                if let Some(f) = call_function(node) {
                    let args = f.borrow().args().cloned();
                    self.visit_signature(block, node, args);
                }
            }
            NodeType::SysReq => {
                if let Some(n) = sysreq_native(node) {
                    let args = n.borrow().args().cloned();
                    self.visit_signature(block, node, args);
                }
            }
            NodeType::Binary => self.visit_binary(node),
            NodeType::ArrayRef => {
                let abase = node_get_operand(node, 0).expect("null");
                node_set_used_as_reference(&abase);
            }
            NodeType::Store => {
                let op0 = node_get_operand(node, 0).expect("null");
                node_set_used_as_reference(&op0);
            }
            NodeType::Load => self.visit_load(block, node),
            NodeType::Return => {
                if let Some(func) = &self.graph.function {
                    if let Some(input) = node_get_operand(node, 0) {
                        let tu = TypeUnit::from_function(&func.borrow());
                        node_add_type(&input, tu);
                    }
                }
            }
            NodeType::GenArray => {
                let n = node_num_operands(node);
                for i in 0..n {
                    if let Some(op) = node_get_operand(node, i) {
                        self.visit_node(block, &op);
                    }
                }
            }
            _ => {}
        }
    }

    fn visit_constant(&self, _block: &NodeBlockRef, node: &NodeRef) {
        let mut replacement: Option<NodeRef> = None;
        if node_type_set_num(node) == 1 {
            let tu = node_type_set_0(node);
            match tu.kind {
                TypeUnitKind::Cell => {
                    let ct = tu.ptype().ctype;
                    match ct {
                        CellType::Bool => {
                            replacement = Some(new_boolean(constant_value(node) != 0));
                        }
                        CellType::Character => {
                            let v = (constant_value(node) as u32) & 0xffff;
                            replacement = Some(new_character(v));
                        }
                        CellType::Float => {
                            let bits = constant_value(node) as u32;
                            replacement = Some(new_float(f32::from_bits(bits)));
                        }
                        CellType::Function => {
                            let value = constant_value(node);
                            if value < 0 {
                                return;
                            }
                            let publics = {
                                let f = self.graph.file.borrow();
                                f.publics.clone()
                            };
                            if let Some(ps) = publics {
                                let idx = (value >> 1) as usize;
                                if idx >= ps.len() {
                                    return;
                                }
                                let p = ps[idx].clone();
                                let function = self.graph.file.borrow().lookup_function(p.address);
                                replacement = Some(new_function(p.address, function));
                            }
                        }
                        _ => return,
                    }
                }
                TypeUnitKind::Array => {
                    replacement = self.constant_to_reference(node, Some(&tu));
                }
                _ => return,
            }
        }
        if replacement.is_none() && node_used_as_reference(node) {
            replacement = self.constant_to_reference(node, None);
        }
        if let Some(rep) = replacement {
            list_insert_after(node, &rep);
            node_replace_all_uses_with(node, &rep);
        }
    }

    fn visit_signature(&self, _block: &NodeBlockRef, call: &NodeRef, args_opt: Option<Vec<Argument>>) {
        let args = match args_opt {
            None => {
                let n = node_num_operands(call);
                for i in 0..n {
                    if let Some(arg) = node_get_operand(call, i) {
                        self.visit_argument(call, &arg, i);
                    }
                }
                return;
            }
            Some(a) => a,
        };
        let nargs = args.len();
        let num_ops = node_num_operands(call);
        let limit = if num_ops < nargs { num_ops } else { nargs };
        for i in 0..limit {
            let mut node = match node_get_operand(call, i) {
                Some(n) => n,
                None => continue,
            };
            let arg = args[i].clone();
            let is_underscore_tag = arg.tag.as_ref().map(|t| t.name == "_").unwrap_or(false);
            if arg.generated
                || (arg.vtype == VariableType::ArrayReference
                    && arg.dims.as_ref().map(|d| d.len() == 1).unwrap_or(false)
                    && is_underscore_tag)
            {
                if node_type(&node) == NodeType::Constant {
                    let val = constant_value(&node);
                    if self.graph.file.borrow().is_maybe_string(val) {
                        let s = self.graph.file.borrow().string_from_data(val);
                        node_replace_operand(call, i, Some(new_string(s)));
                        continue;
                    }
                } else if node_type(&node) == NodeType::DeclareLocal {
                    if let Some(lv) = local_value(&node) {
                        if node_type(&lv) == NodeType::Constant {
                            let val = constant_value(&lv);
                            if val > 0 && self.graph.file.borrow().is_maybe_string(val) {
                                let s = self.graph.file.borrow().string_from_data(val);
                                node_replace_operand(call, i, Some(new_string(s)));
                                continue;
                            }
                        }
                    }
                }
            }

            if arg.vtype == VariableType::Reference && node_type(&node) == NodeType::DeclareLocal {
                if let Some(op0) = node_get_operand(&node, 0) {
                    if node_type(&op0) == NodeType::Constant {
                        let const_val = constant_value(&op0);
                        let pc = local_pc(&node);
                        let global = {
                            let f = self.graph.file.borrow();
                            match f.lookup_global(const_val) {
                                Some(g) => Some(g),
                                None => f.lookup_variable(pc, const_val, Scope::Static),
                            }
                        };
                        if let Some(g) = global {
                            node_replace_operand(call, i, Some(new_global(Some(g))));
                            node = node_get_operand(call, i).expect("null");
                        }
                    }
                }
            }

            let mut tu_opt = TypeUnit::from_argument(&arg);
            if let Some(tu) = tu_opt.clone() {
                if tu.kind == TypeUnitKind::Cell
                    && tu.ptype().ctype == CellType::Function
                    && node_type(&node) == NodeType::DeclareLocal
                {
                    if let Some(op0) = node_get_operand(&node, 0) {
                        if node_type(&op0) == NodeType::Constant && constant_value(&op0) < 0 {
                            tu_opt = Some(TypeUnit::new_cell(PawnType::from_cell_tag(
                                CellType::Tag,
                                arg.tag.clone(),
                            )));
                        }
                    }
                }
            }
            if let Some(tu) = tu_opt {
                node_add_type(&node, tu);
            }
        }

        if nargs > 0
            && (args[nargs - 1].vtype == VariableType::Variadic || nargs < num_ops)
        {
            for i in (nargs - 1)..num_ops {
                if let Some(node) = node_get_operand(call, i) {
                    self.visit_argument(call, &node, i);
                }
            }
        }
    }

    fn visit_argument(&self, call: &NodeRef, arg: &NodeRef, index: usize) {
        match node_type(arg) {
            NodeType::DeclareLocal => {
                if let Some(lv) = local_value(arg) {
                    if node_type(&lv) == NodeType::Constant {
                        let const_val = constant_value(&lv);
                        let pc = local_pc(arg);
                        let global = {
                            let f = self.graph.file.borrow();
                            match f.lookup_global(const_val) {
                                Some(g) => Some(g),
                                None => f.lookup_variable(pc, const_val, Scope::Static),
                            }
                        };
                        if let Some(g) = global {
                            let is_state = g.borrow().statevar;
                            if !is_state {
                                node_replace_operand(call, index, Some(new_global(Some(g))));
                            }
                            return;
                        }
                        if self.graph.file.borrow().is_maybe_string(const_val) {
                            let s = self.graph.file.borrow().string_from_data(const_val);
                            node_replace_operand(call, index, Some(new_string(s)));
                        }
                    }
                }
                if let Some(var) = local_var(arg) {
                    let tu_opt = {
                        let vb = var.borrow();
                        TypeUnit::from_variable(&vb)
                    };
                    if let Some(tu) = tu_opt {
                        node_add_type(arg, tu);
                    }
                }
            }
            NodeType::DeclareStatic => {
                if let Some(var) = declare_static_var(arg) {
                    let tu_opt = {
                        let vb = var.borrow();
                        TypeUnit::from_variable(&vb)
                    };
                    if let Some(tu) = tu_opt {
                        node_add_type(arg, tu);
                    }
                }
            }
            NodeType::Constant => {
                let val = constant_value(arg);
                if self.graph.file.borrow().is_maybe_string(val) {
                    let s = self.graph.file.borrow().string_from_data(val);
                    node_replace_operand(call, index, Some(new_string(s)));
                }
            }
            _ => {}
        }
    }

    fn visit_binary(&self, binary: &NodeRef) {
        if binary_spop(binary) == SPOpcode::add && node_used_as_reference(binary) {
            if let Some(lhs) = node_get_operand(binary, 0) {
                node_set_used_as_reference(&lhs);
            }
        }
        if node_uses_len(binary) != 1 {
            return;
        }
        let lhs = node_get_operand(binary, 0).expect("null");
        let rhs = node_get_operand(binary, 1).expect("null");
        let local = if node_type(&lhs) == NodeType::DeclareLocal {
            lhs
        } else if node_type(&rhs) == NodeType::DeclareLocal {
            rhs
        } else {
            return;
        };
        if let Some(lv) = local_value(&local) {
            if node_type(&lv) == NodeType::Constant {
                let con = lv;
                if constant_value(&con) < 1000000000 {
                    return;
                }
                if node_type_set_num(&con) > 0 {
                    return;
                }
                let (use_node, _) = node_use_get(binary, 0);
                if node_type(&use_node) == NodeType::Store {
                    let store_lhs = node_get_operand(&use_node, 0).expect("null");
                    if node_type_set_num(&store_lhs) == 1 {
                        let unit = node_type_set_0(&store_lhs);
                        if unit.kind == TypeUnitKind::Reference
                            && unit.inner().ptype().ctype == CellType::Float
                        {
                            node_add_type(&con, TypeUnit::new_cell(PawnType::from_cell(CellType::Float)));
                        }
                    }
                }
            }
        }
    }

    fn visit_load(&self, block: &NodeBlockRef, load: &NodeRef) {
        let from = node_get_operand(load, 0).expect("null");
        node_set_used_as_reference(&from);
        if node_type_set_num(&from) == 1 {
            let tu = node_type_set_0(&from);
            if tu.kind == TypeUnitKind::Array {
                if node_type(&from) == NodeType::ArrayRef {
                    let abase = node_get_operand(&from, 0).expect("null");
                    if node_type(&abase) == NodeType::Global {
                        return;
                    }
                }
                let cv = new_constant(0, 0);
                let aref = new_array_ref(from.clone(), cv.clone(), 1);
                list_insert_after(&from, &cv);
                list_insert_after(&cv, &aref);
                node_replace_operand(load, 0, Some(aref));
            }
        }
        let _ = block;
    }
}
