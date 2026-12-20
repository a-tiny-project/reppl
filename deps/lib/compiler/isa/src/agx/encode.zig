const types = @import("types.zig");

pub const Reg = types.Reg;
pub const UniformReg = types.UniformReg;
pub const Slot = types.Slot;
pub const WaitMask = types.WaitMask;
pub const EncodeError = types.EncodeError;
pub const Encoded = types.Encoded;

pub const BinOp = struct {
    dst: Reg,
    a: Reg,
    b: Reg,
};

pub const UnaryOp = struct {
    dst: Reg,
    src: Reg,
};

pub const ShiftRegOp = struct {
    dst: Reg,
    a: Reg,
    shift: Reg,
};

pub const ShiftImmOp = struct {
    dst: Reg,
    a: Reg,
    shift: u5,
};

pub const FmaOp = struct {
    dst: Reg,
    a: Reg,
    b: Reg,
    c: Reg,
};

pub const FloatCmpSelImm = struct {
    dst: Reg,
    a: Reg,
    b: Reg,
    cmp: types.FloatCmp,
    true_imm: u7 = 1,
    false_imm: u7 = 0,
};

pub const FloatCmpSelReg = struct {
    dst: Reg,
    a: Reg,
    b: Reg,
    cmp: types.FloatCmp,
    true_reg: Reg,
    false_reg: Reg,
};

pub const UnaryFloatInst = struct {
    dst: Reg,
    src: Reg,
    op: types.UnaryFloatOp,
};

pub const Inst = union(enum) {
    stop,
    get_sr: struct {
        dst: Reg,
        sr: types.SpecialReg,
        slot: Slot = 0,
    },
    mov_imm: struct {
        dst: Reg,
        value: u32,
    },
    mov_zero_hi: struct {
        dst: Reg,
    },
    mov_unif: struct {
        dst: Reg,
        src: UniformReg,
    },
    iadd_rr: BinOp,
    isub_rr: BinOp,
    iadd_ru: struct {
        dst: Reg,
        u: UniformReg,
        b: Reg,
    },
    iadd_ri: struct {
        dst: Reg,
        a: Reg,
        imm: u7,
    },
    ineg: UnaryOp,
    isub64_rr: BinOp,
    imul: BinOp,
    imad: struct {
        dst: Reg,
        a: Reg,
        b: Reg,
        c: Reg,
    },
    umulhi: BinOp,
    smulhi: BinOp,
    umul_wide: BinOp,
    bitop: struct {
        dst: Reg,
        a: Reg,
        b: Reg,
        op: types.BitOp,
    },
    shl_rr: ShiftRegOp,
    lsr_rr: ShiftRegOp,
    asr_rr: ShiftRegOp,
    shl_ri: ShiftImmOp,
    lsr_ri: ShiftImmOp,
    asr_ri: ShiftImmOp,
    minmax: struct {
        dst: Reg,
        a: Reg,
        b: Reg,
        op: types.MinMaxOp,
    },
    icmpsel_imm: struct {
        dst: Reg,
        a: Reg,
        b: Reg,
        cmp: types.IntCmp,
        true_imm: u7 = 1,
        false_imm: u7 = 0,
    },
    icmpsel_rr: struct {
        dst: Reg,
        a: Reg,
        b: Reg,
        cmp: types.IntCmp,
        true_reg: Reg,
        false_reg: Reg,
    },
    fcmpsel_imm: FloatCmpSelImm,
    fcmpsel_rr: FloatCmpSelReg,
    fcmpsel_f16_imm: FloatCmpSelImm,
    fcmpsel_f16_rr: FloatCmpSelReg,
    fcmpsel_bf16_imm: FloatCmpSelImm,
    fcmpsel_bf16_rr: FloatCmpSelReg,
    fadd: BinOp,
    fsub: BinOp,
    fmul: BinOp,
    ffma: FmaOp,
    fadd_f16: BinOp,
    fsub_f16: BinOp,
    fmul_f16: BinOp,
    ffma_f16: FmaOp,
    minmax_f16: struct {
        dst: Reg,
        a: Reg,
        b: Reg,
        is_max: bool,
    },
    fadd_bf16: BinOp,
    fsub_bf16: BinOp,
    fmul_bf16: BinOp,
    ffma_bf16: FmaOp,
    funary: UnaryFloatInst,
    funary_f16: UnaryFloatInst,
    cvt_f32_s32: UnaryOp,
    cvt_f32_u32: UnaryOp,
    cvt_s32_f32: UnaryOp,
    cvt_u32_f32: UnaryOp,
    cvt_f16_f32: UnaryOp,
    cvt_f32_f16: UnaryOp,
    s32_to_f16: UnaryOp,
    u32_to_f16: UnaryOp,
    f16_to_s32: UnaryOp,
    f16_to_u32: UnaryOp,
    f32_to_bf16: UnaryOp,
    f16_to_bf16: UnaryOp,
    bf16_to_f16: UnaryOp,
    simd_shuffle_imm: struct {
        dst: Reg,
        src: Reg,
        lane: u5,
        mode: types.ShuffleMode,
        scope: types.ShuffleScope = .simd,
    },
    simd_shuffle_reg: struct {
        dst: Reg,
        src: Reg,
        lane: Reg,
        mode: types.ShuffleMode,
        scope: types.ShuffleScope = .simd,
    },
    simd_collective: struct {
        dst: Reg,
        src: Reg,
        op: types.SimdCollectiveOp,
    },
    stack_load: struct {
        dst: Reg,
        index: Reg,
        off4: u8 = 0,
        width: types.MemWidth,
        slot: Slot = 5,
        discard: bool = false,
    },
    stack_store: struct {
        val: Reg,
        index: Reg,
        off4: u8 = 0,
        width: types.MemWidth,
    },
    device_load_indexed: struct {
        dst: Reg,
        base_u: UniformReg,
        index: Reg,
        width: types.MemWidth,
        slot: Slot = 5,
    },
    device_store_indexed: struct {
        val: Reg,
        base_u: UniformReg,
        index: Reg,
        width: types.MemWidth,
    },
    device_load_ptr: struct {
        dst: Reg,
        base: Reg,
        width: types.MemWidth,
        slot: Slot = 5,
    },
    device_store_ptr: struct {
        val: Reg,
        base: Reg,
        width: types.MemWidth,
    },
    local_load: struct {
        dst: Reg,
        base_u_half: u8,
        index: Reg,
        width: types.MemWidth,
        slot: Slot = 5,
    },
    local_store: struct {
        val: Reg,
        base_u_half: u8,
        index: Reg,
        width: types.MemWidth,
    },
    barrier: struct {
        scope: types.BarrierScope,
    },
    device_atomic_ptr: struct {
        dst: Reg,
        base: Reg,
        val: Reg,
        op: types.AtomicOp,
        slot: Slot = 5,
    },
    local_atomic: struct {
        dst: Reg,
        base_u: UniformReg,
        val: Reg,
        index: Reg,
        op: types.AtomicOp,
        slot: Slot = 5,
    },
    cmp_zero_p0: struct {
        src: Reg,
    },
    if_exec: struct {
        invert: bool = true,
    },
    else_exec,
    push_loop,
    while_exec: struct {
        invert: bool = true,
    },
    pop_exec: struct {
        depth: u8,
    },
    jmp_exec_any: struct {
        rel_bytes: i32,
    },
    jmp_exec_none: struct {
        rel_bytes: i32,
    },
};

pub const WaitSupport = enum {
    none,
    full_mask,
    single_slot,
};

pub const RegList = struct {
    items: [8]Reg = @splat(0),
    len: u8 = 0,

    pub fn add(self: *RegList, reg: Reg) void {
        if (self.len < self.items.len) {
            self.items[self.len] = reg;
            self.len += 1;
        }
    }

    pub fn addPair(self: *RegList, reg: Reg) void {
        self.add(reg);
        self.add(reg + 1);
    }

    pub fn slice(self: *const RegList) []const Reg {
        return self.items[0..self.len];
    }
};

pub const Effects = struct {
    reads: RegList = .{},
    writes: RegList = .{},
    wait_support: WaitSupport = .none,
    produces_slot: ?Slot = null,
    drains_all: bool = false,
};

pub fn effects(inst: Inst) Effects {
    var eff: Effects = .{};
    switch (inst) {
        .stop => {
            eff.drains_all = true;
        },
        .get_sr => |op| {
            eff.writes.add(op.dst);
            eff.produces_slot = op.slot;
        },
        .mov_imm => |op| {
            eff.writes.add(op.dst);
        },
        .mov_zero_hi => |op| {
            eff.reads.add(op.dst);
            eff.writes.add(op.dst);
        },
        .mov_unif => |op| {
            eff.writes.add(op.dst);
        },
        .iadd_rr, .isub_rr => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .iadd_ru => |op| {
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .iadd_ri => |op| {
            eff.reads.add(op.a);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .ineg => |op| {
            eff.reads.add(op.src);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .isub64_rr => |op| {
            eff.reads.addPair(op.a);
            eff.reads.addPair(op.b);
            eff.writes.addPair(op.dst);
            eff.wait_support = .full_mask;
        },
        .imul => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .umulhi, .smulhi, .umul_wide => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.addPair(op.dst);
            eff.wait_support = .full_mask;
        },
        .imad => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.reads.add(op.c);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .bitop => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .none;
        },
        .shl_rr, .lsr_rr, .asr_rr => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.shift);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .shl_ri, .lsr_ri, .asr_ri => |op| {
            eff.reads.add(op.a);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .minmax => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .single_slot;
        },
        .icmpsel_imm => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .single_slot;
        },
        .icmpsel_rr => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.reads.add(op.true_reg);
            eff.reads.add(op.false_reg);
            eff.writes.add(op.dst);
            eff.wait_support = .single_slot;
        },
        .fcmpsel_imm => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .single_slot;
        },
        .fcmpsel_rr, .fcmpsel_f16_rr => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.reads.add(op.true_reg);
            eff.reads.add(op.false_reg);
            eff.writes.add(op.dst);
            eff.wait_support = .single_slot;
        },
        .fcmpsel_f16_imm => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .single_slot;
        },
        .fcmpsel_bf16_imm => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .none;
        },
        .fcmpsel_bf16_rr => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.reads.add(op.true_reg);
            eff.reads.add(op.false_reg);
            eff.writes.add(op.dst);
            eff.wait_support = .none;
        },
        .fadd, .fsub, .fmul, .fadd_f16, .fsub_f16, .fmul_f16 => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .single_slot;
        },
        .minmax_f16 => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .single_slot;
        },
        .ffma, .ffma_f16 => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.reads.add(op.c);
            eff.writes.add(op.dst);
            eff.wait_support = .single_slot;
        },
        .fadd_bf16, .fsub_bf16, .fmul_bf16 => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.writes.add(op.dst);
            eff.wait_support = .none;
        },
        .ffma_bf16 => |op| {
            eff.reads.add(op.a);
            eff.reads.add(op.b);
            eff.reads.add(op.c);
            eff.writes.add(op.dst);
            eff.wait_support = .none;
        },
        .funary, .funary_f16 => |op| {
            eff.reads.add(op.src);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .cvt_f32_s32, .cvt_f32_u32, .cvt_s32_f32, .cvt_u32_f32, .s32_to_f16, .u32_to_f16, .f16_to_s32, .f16_to_u32 => |op| {
            eff.reads.add(op.src);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .cvt_f16_f32, .cvt_f32_f16 => |op| {
            eff.reads.add(op.src);
            eff.writes.add(op.dst);
            eff.wait_support = .single_slot;
        },
        .f32_to_bf16, .f16_to_bf16, .bf16_to_f16 => |op| {
            eff.reads.add(op.src);
            eff.writes.add(op.dst);
            eff.wait_support = .none;
        },
        .simd_shuffle_imm => |op| {
            eff.reads.add(op.src);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .simd_shuffle_reg => |op| {
            eff.reads.add(op.src);
            eff.reads.add(op.lane);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .simd_collective => |op| {
            eff.reads.add(op.src);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
        },
        .stack_load => |op| {
            eff.reads.add(op.index);
            if (op.width == .u64) eff.writes.addPair(op.dst) else eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
            eff.produces_slot = op.slot;
        },
        .stack_store => |op| {
            if (op.width == .u64) eff.reads.addPair(op.val) else eff.reads.add(op.val);
            eff.reads.add(op.index);
            eff.wait_support = .full_mask;
        },
        .device_load_indexed => |op| {
            eff.reads.add(op.index);
            if (op.width == .u64) eff.writes.addPair(op.dst) else eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
            eff.produces_slot = op.slot;
        },
        .device_store_indexed => |op| {
            if (op.width == .u64) eff.reads.addPair(op.val) else eff.reads.add(op.val);
            eff.reads.add(op.index);
            eff.wait_support = .full_mask;
        },
        .device_load_ptr => |op| {
            eff.reads.addPair(op.base);
            if (op.width == .u64) eff.writes.addPair(op.dst) else eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
            eff.produces_slot = op.slot;
        },
        .device_store_ptr => |op| {
            if (op.width == .u64) eff.reads.addPair(op.val) else eff.reads.add(op.val);
            eff.reads.addPair(op.base);
            eff.wait_support = .full_mask;
        },
        .local_load => |op| {
            eff.reads.add(op.index);
            if (op.width == .u64) eff.writes.addPair(op.dst) else eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
            eff.produces_slot = op.slot;
        },
        .local_store => |op| {
            if (op.width == .u64) eff.reads.addPair(op.val) else eff.reads.add(op.val);
            eff.reads.add(op.index);
            eff.wait_support = .full_mask;
        },
        .barrier => {
            eff.drains_all = true;
        },
        .device_atomic_ptr => |op| {
            eff.reads.addPair(op.base);
            if (op.op == .cas) eff.reads.addPair(op.val) else eff.reads.add(op.val);
            eff.writes.add(op.dst);
            eff.wait_support = .none;
            eff.produces_slot = op.slot;
            eff.drains_all = true;
        },
        .local_atomic => |op| {
            eff.reads.add(op.index);
            if (op.op == .cas) eff.reads.addPair(op.val) else eff.reads.add(op.val);
            eff.writes.add(op.dst);
            eff.wait_support = .full_mask;
            eff.produces_slot = op.slot;
        },
        .cmp_zero_p0 => |op| {
            eff.reads.add(op.src);
            eff.wait_support = .single_slot;
        },
        .if_exec, .else_exec, .push_loop, .while_exec, .pop_exec, .jmp_exec_any, .jmp_exec_none => {
            eff.drains_all = true;
        },
    }
    return eff;
}

pub fn withSlot(inst: Inst, slot: Slot) Inst {
    var copy = inst;
    switch (copy) {
        .get_sr => |*op| op.slot = slot,
        .device_load_indexed => |*op| op.slot = slot,
        .device_load_ptr => |*op| op.slot = slot,
        .local_load => |*op| op.slot = slot,
        .stack_load => |*op| op.slot = slot,
        .device_atomic_ptr => |*op| op.slot = slot,
        .local_atomic => |*op| op.slot = slot,
        else => {},
    }
    return copy;
}

fn singleSlotWaitBits(wait_mask: WaitMask) EncodeError!u8 {
    if (wait_mask == 0) return 0;
    if (@popCount(wait_mask) != 1) return error.InvalidSlot;
    const slot: u3 = @intCast(@ctz(wait_mask));
    try types.checkSlot(slot);
    return (@as(u8, slot) + 1) << 5;
}

fn maskByte1(base_lo: u8, wait_mask: WaitMask) u8 {
    return ((@as(u8, wait_mask) & 0x0f) << 4) | (base_lo & 0x0f);
}

fn maskByte2(base: u8, wait_mask: WaitMask) u8 {
    return base | ((@as(u8, wait_mask) >> 4) & 0x03);
}

fn encodeIntCmpSpec(cmp: types.IntCmp) struct { eq_bit: u8, code: u8, swap_tf: bool } {
    return switch (cmp) {
        .eq => .{ .eq_bit = 0x06, .code = 0x07, .swap_tf = false },
        .ne => .{ .eq_bit = 0x06, .code = 0x07, .swap_tf = true },
        .ult => .{ .eq_bit = 0x02, .code = 0x05, .swap_tf = false },
        .ule => .{ .eq_bit = 0x02, .code = 0x04, .swap_tf = true },
        .ugt => .{ .eq_bit = 0x02, .code = 0x04, .swap_tf = false },
        .uge => .{ .eq_bit = 0x02, .code = 0x05, .swap_tf = true },
        .slt => .{ .eq_bit = 0x02, .code = 0x07, .swap_tf = false },
        .sle => .{ .eq_bit = 0x02, .code = 0x06, .swap_tf = true },
        .sgt => .{ .eq_bit = 0x02, .code = 0x06, .swap_tf = false },
        .sge => .{ .eq_bit = 0x02, .code = 0x07, .swap_tf = true },
    };
}

fn encodeFloatCmpSpec(cmp: types.FloatCmp) struct { eq_bit: u8, code: u8, swap_tf: bool } {
    return switch (cmp) {
        .eq => .{ .eq_bit = 0x06, .code = 0x00, .swap_tf = false },
        .ne => .{ .eq_bit = 0x06, .code = 0x00, .swap_tf = true },
        .lt => .{ .eq_bit = 0x02, .code = 0x03, .swap_tf = false },
        .le => .{ .eq_bit = 0x06, .code = 0x03, .swap_tf = false },
        .gt => .{ .eq_bit = 0x02, .code = 0x02, .swap_tf = false },
        .ge => .{ .eq_bit = 0x06, .code = 0x02, .swap_tf = false },
    };
}

const ShuffleSpec = struct {
    b0: u8,
    b1_lo: u8,
};

fn encodeShuffleSpec(scope: types.ShuffleScope, mode: types.ShuffleMode) ShuffleSpec {
    const b0: u8 = switch (mode) {
        .idx, .up => 0x47,
        .xor, .down => 0xc7,
    };
    const scope_bit: u8 = if (scope == .simd) 0x04 else 0x00;
    const dir_bit: u8 = if (mode == .up or mode == .down) 0x01 else 0x00;
    return .{ .b0 = b0, .b1_lo = scope_bit | dir_bit };
}

const CollectiveSpec = struct {
    b0: u8,
    b1_lo: u8,
    b6: u8,
    b7: u8,
};

fn encodeCollectiveSpec(op: types.SimdCollectiveOp) CollectiveSpec {
    return switch (op) {
        .and_u32 => .{ .b0 = 0x3f, .b1_lo = 0x00, .b6 = 0x16, .b7 = 0x01 },
        .or_u32 => .{ .b0 = 0xbf, .b1_lo = 0x00, .b6 = 0x16, .b7 = 0x01 },
        .xor_u32 => .{ .b0 = 0x3f, .b1_lo = 0x01, .b6 = 0x16, .b7 = 0x01 },
        .sum_i32 => .{ .b0 = 0xbf, .b1_lo = 0x01, .b6 = 0x16, .b7 = 0x01 },
        .smin_i32 => .{ .b0 = 0x3f, .b1_lo = 0x02, .b6 = 0x16, .b7 = 0x05 },
        .smax_i32 => .{ .b0 = 0xbf, .b1_lo = 0x02, .b6 = 0x16, .b7 = 0x05 },
        .umin_u32 => .{ .b0 = 0x3f, .b1_lo = 0x03, .b6 = 0x16, .b7 = 0x01 },
        .umax_u32 => .{ .b0 = 0xbf, .b1_lo = 0x03, .b6 = 0x16, .b7 = 0x01 },
        .min_f32 => .{ .b0 = 0xbf, .b1_lo = 0x05, .b6 = 0x0a, .b7 = 0x02 },
        .sum_f32 => .{ .b0 = 0x3f, .b1_lo = 0x06, .b6 = 0x16, .b7 = 0x02 },
        .prod_f32 => .{ .b0 = 0xbf, .b1_lo = 0x06, .b6 = 0x16, .b7 = 0x02 },
        .max_f32 => .{ .b0 = 0xbf, .b1_lo = 0x07, .b6 = 0x0a, .b7 = 0x02 },
        .prefix_inclusive_sum_u32 => .{ .b0 = 0xbf, .b1_lo = 0x01, .b6 = 0x16, .b7 = 0x09 },
        .prefix_inclusive_sum_f32 => .{ .b0 = 0x3f, .b1_lo = 0x06, .b6 = 0x16, .b7 = 0x22 },
    };
}

fn encodeJmpRel(opcode_b1: u8, rel_bytes: i32) Encoded {
    const ext: i64 = rel_bytes;
    const raw: u64 = @bitCast(ext);
    return Encoded.fromSlice(&.{
        0x0f,
        opcode_b1,
        0x54,
        @truncate(raw),
        @truncate(raw >> 8),
        @truncate(raw >> 16),
        @truncate(raw >> 24),
        @truncate(raw >> 32),
        @truncate(raw >> 40),
        0x00,
    });
}

pub fn patchBranchOffset(encoded: *Encoded, rel_bytes: i32) EncodeError!void {
    if (encoded.len != 10 or encoded.bytes[0] != 0x0f or encoded.bytes[2] != 0x54) {
        return error.UnsupportedForm;
    }
    const ext: i64 = rel_bytes;
    const raw: u64 = @bitCast(ext);
    encoded.bytes[3] = @truncate(raw);
    encoded.bytes[4] = @truncate(raw >> 8);
    encoded.bytes[5] = @truncate(raw >> 16);
    encoded.bytes[6] = @truncate(raw >> 24);
    encoded.bytes[7] = @truncate(raw >> 32);
    encoded.bytes[8] = @truncate(raw >> 40);
    encoded.bytes[9] = 0x00;
}

pub fn encode(inst: Inst, wait_mask: WaitMask) EncodeError!Encoded {
    switch (inst) {
        .stop => return Encoded.fromSlice(&.{ 0x0e, 0x00, 0x00, 0x00 }),
        .get_sr => |op| {
            try types.checkReg(op.dst);
            try types.checkSlot(op.slot);
            const lo: u8 = if (op.sr.is16Bit()) 0x04 else 0x0c;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | lo,
                @backingInt(op.sr),
                ((op.dst >> 4) << 6) | 0x10,
                (@as(u8, op.slot) << 5) | 0x06,
            });
        },
        .mov_imm => |op| {
            try types.checkReg(op.dst);
            const v = op.value;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x0c,
                0x80 | @as(u8, @truncate(v & 0x7f)),
                ((op.dst >> 4) << 6) | 0x02,
                @as(u8, @truncate((v >> 25) & 0x7f)) << 1,
                @as(u8, @truncate((v >> 7) & 0x0f)) << 1,
                @as(u8, @truncate((v >> 11) & 0x03)) << 2,
                @truncate((v >> 13) & 0xff),
                @truncate((v >> 21) & 0x0f),
            });
        },
        .mov_zero_hi => |op| {
            try types.checkReg(op.dst);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x03,
                0x00,
                (op.dst >> 4) << 6,
                0x01,
            });
        },
        .mov_unif => |op| {
            try types.checkReg(op.dst);
            try types.checkUniform(op.src);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x0b,
                op.src * 2,
                ((op.dst >> 4) << 6) | 0x01,
                0x08,
            });
        },
        .iadd_rr => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            return Encoded.fromSlice(&.{
                0x9f,
                maskByte1(0x01, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.b * 8,
                0xa8,
                0x11,
                0x05,
            });
        },
        .isub_rr => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            return Encoded.fromSlice(&.{
                0x1f,
                maskByte1(0x01, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.b * 8,
                0xa8,
                0x11,
                0x05,
            });
        },
        .iadd_ru => |op| {
            try types.checkReg(op.dst);
            try types.checkUniform(op.u);
            try types.checkReg(op.b);
            return Encoded.fromSlice(&.{
                0x9f,
                maskByte1(0x01, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x03,
                op.u * 4,
                op.b * 8,
                0xa8,
                0x13,
                0x04,
            });
        },
        .iadd_ri => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            return Encoded.fromSlice(&.{
                0x9f,
                maskByte1(0x01, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                @as(u8, op.imm) << 1,
                op.a * 8,
                0x88,
                0x11,
                0x04,
            });
        },
        .ineg => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                0x1f,
                maskByte1(0x01, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                0x00,
                op.src * 8,
                0x88,
                0x11,
                0x04,
            });
        },
        .isub64_rr => |op| {
            try types.checkRegPair(op.dst);
            try types.checkRegPair(op.a);
            try types.checkRegPair(op.b);
            return Encoded.fromSlice(&.{
                0x1f,
                maskByte1(0x01, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.b * 8,
                0x50,
                0x11,
                0x05,
            });
        },
        .imul => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            return Encoded.fromSlice(&.{
                0x9f,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.b * 8,
                0x00,
                0xd0,
                0x20,
                0x0a,
                0x00,
            });
        },
        .imad => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            try types.checkReg(op.c);
            const c_hreg: u16 = @as(u16, op.c) * 2;
            const c_shifted: u16 = c_hreg << 3;
            return Encoded.fromSlice(&.{
                0x9f,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.b * 8,
                @truncate(c_shifted),
                0xd0 | @as(u8, @truncate((c_shifted >> 8) & 0x07)),
                0x21,
                0x2a,
                0x00,
            });
        },
        .umulhi => |op| {
            try types.checkRegPair(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            return Encoded.fromSlice(&.{
                0x9f,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.b * 8,
                0x00,
                0xe0,
                0x20,
                0x0a,
                0x00,
            });
        },
        .smulhi => |op| {
            try types.checkRegPair(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            return Encoded.fromSlice(&.{
                0x9f,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.b * 8,
                0x00,
                0xe0,
                0x20,
                0x1e,
                0x00,
            });
        },
        .umul_wide => |op| {
            try types.checkRegPair(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            return Encoded.fromSlice(&.{
                0x9f,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.b * 8,
                0x00,
                0xe0,
                0x20,
                0x0a,
                0x00,
            });
        },
        .bitop => |op| {
            if (wait_mask != 0) return error.InvalidSlot;
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const lut: u4 = @backingInt(op.op);
            const t0: u8 = lut & 1;
            const t1: u8 = (lut >> 1) & 1;
            const t2: u8 = (lut >> 2) & 1;
            const t3: u8 = (lut >> 3) & 1;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x0b,
                0x80 | (op.a << 1) | 1,
                ((op.dst >> 4) << 6) | 0x06 | t3,
                0x80 | (op.b << 1) | 1,
                (t1 << 1) | t0,
                t2 << 3,
                0x00,
                0x00,
                0x00,
                0x00,
            });
        },
        .shl_rr => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.shift);
            return Encoded.fromSlice(&.{
                0x27,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.shift * 8,
                0x00,
                0xf0,
                0x10,
                0x05,
                0x00,
            });
        },
        .lsr_rr => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.shift);
            return Encoded.fromSlice(&.{
                0xa7,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.shift * 8,
                0x00,
                0xf0,
                0x10,
                0x05,
                0x00,
            });
        },
        .asr_rr => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.shift);
            return Encoded.fromSlice(&.{
                0xa7,
                maskByte1(0x01, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                op.shift * 8,
                0x18,
                0xe2,
                0x00,
            });
        },
        .shl_ri => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            return Encoded.fromSlice(&.{
                0x27,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                @as(u8, op.shift) << 2,
                0x00,
                0xf0,
                0x10,
                0x01,
                0x00,
            });
        },
        .lsr_ri => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            return Encoded.fromSlice(&.{
                0xa7,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                @as(u8, op.shift) << 2,
                0x00,
                0xf0,
                0x10,
                0x01,
                0x00,
            });
        },
        .asr_ri => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            return Encoded.fromSlice(&.{
                0xa7,
                maskByte1(0x01, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.a * 4,
                @as(u8, op.shift) << 2,
                0x38,
                0x62,
                0x00,
            });
        },
        .minmax => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x02,
                0x80 | (op.a << 1) | 1,
                ((op.dst >> 4) << 6) | 0x06,
                0x80 | (op.b << 1) | 1,
                @backingInt(op.op),
                wait_bits,
            });
        },
        .icmpsel_imm => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            const spec = encodeIntCmpSpec(op.cmp);
            const t_val = if (spec.swap_tf) op.false_imm else op.true_imm;
            const f_val = if (spec.swap_tf) op.true_imm else op.false_imm;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x02,
                0x80 | (op.a << 1) | 1,
                ((op.dst >> 4) << 6) | 0x07,
                0x80 | (op.b << 1) | 1,
                0x20 | spec.eq_bit,
                0x80 | @as(u8, t_val),
                spec.code,
                wait_bits,
                0x20,
                0x80 | @as(u8, f_val),
            });
        },
        .icmpsel_rr => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            try types.checkReg(op.true_reg);
            try types.checkReg(op.false_reg);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            const spec = encodeIntCmpSpec(op.cmp);
            const t_reg = if (spec.swap_tf) op.false_reg else op.true_reg;
            const f_reg = if (spec.swap_tf) op.true_reg else op.false_reg;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x02,
                0x80 | (op.a << 1) | 1,
                ((op.dst >> 4) << 6) | 0x07,
                0x80 | (op.b << 1) | 1,
                spec.eq_bit,
                0x80 | (t_reg * 2),
                spec.code,
                wait_bits,
                0x00,
                0x80 | (f_reg * 2),
            });
        },
        .fcmpsel_imm => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            const spec = encodeFloatCmpSpec(op.cmp);
            const t_val = if (spec.swap_tf) op.false_imm else op.true_imm;
            const f_val = if (spec.swap_tf) op.true_imm else op.false_imm;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x02,
                0x80 | (op.a << 1) | 1,
                ((op.dst >> 4) << 6) | 0x07,
                0x80 | (op.b << 1) | 1,
                0x20 | spec.eq_bit,
                0x80 | @as(u8, t_val),
                spec.code,
                wait_bits,
                0x20,
                0x80 | @as(u8, f_val),
            });
        },
        .fcmpsel_rr => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            try types.checkReg(op.true_reg);
            try types.checkReg(op.false_reg);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            const spec = encodeFloatCmpSpec(op.cmp);
            const t_reg = if (spec.swap_tf) op.false_reg else op.true_reg;
            const f_reg = if (spec.swap_tf) op.true_reg else op.false_reg;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x02,
                0x80 | (op.a << 1) | 1,
                ((op.dst >> 4) << 6) | 0x07,
                0x80 | (op.b << 1) | 1,
                spec.eq_bit,
                0x80 | (t_reg * 2),
                spec.code,
                wait_bits,
                0x00,
                0x80 | (f_reg * 2),
            });
        },
        .fcmpsel_f16_imm => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            const spec = encodeFloatCmpSpec(op.cmp);
            const t_val = if (spec.swap_tf) op.false_imm else op.true_imm;
            const f_val = if (spec.swap_tf) op.true_imm else op.false_imm;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x02,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x05,
                0x80 | (op.b * 2),
                0x20 | spec.eq_bit,
                0x80 | @as(u8, t_val),
                spec.code,
                wait_bits,
                0x20,
                0x80 | @as(u8, f_val),
            });
        },
        .fcmpsel_f16_rr => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            try types.checkReg(op.true_reg);
            try types.checkReg(op.false_reg);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            const spec = encodeFloatCmpSpec(op.cmp);
            const t_reg = if (spec.swap_tf) op.false_reg else op.true_reg;
            const f_reg = if (spec.swap_tf) op.true_reg else op.false_reg;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x02,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x05,
                0x80 | (op.b * 2),
                spec.eq_bit,
                0x80 | (t_reg * 2),
                spec.code,
                wait_bits,
                0x00,
                0x80 | (f_reg * 2),
            });
        },
        .fcmpsel_bf16_imm => |op| {
            if (wait_mask != 0) return error.InvalidSlot;
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const spec = encodeFloatCmpSpec(op.cmp);
            const t_val = if (spec.swap_tf) op.false_imm else op.true_imm;
            const f_val = if (spec.swap_tf) op.true_imm else op.false_imm;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x02,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x05,
                0x80 | (op.b * 2),
                0x21 | spec.eq_bit,
                0x80 | @as(u8, t_val),
                spec.code,
                0x00,
                0x20,
                0x80 | @as(u8, f_val),
                0x80,
                0x01,
                0x00,
                0x00,
            });
        },
        .fcmpsel_bf16_rr => |op| {
            if (wait_mask != 0) return error.InvalidSlot;
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            try types.checkReg(op.true_reg);
            try types.checkReg(op.false_reg);
            const spec = encodeFloatCmpSpec(op.cmp);
            const t_reg = if (spec.swap_tf) op.false_reg else op.true_reg;
            const f_reg = if (spec.swap_tf) op.true_reg else op.false_reg;
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x02,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x07,
                0x80 | (op.b * 2),
                0x01 | spec.eq_bit,
                0x80 | (t_reg * 2),
                spec.code,
                0x00,
                0x00,
                0x80 | (f_reg * 2),
                0x80,
                0x01,
                0x00,
                0x00,
            });
        },
        .fadd => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x09,
                0x80 | (op.a << 1) | 1,
                ((op.dst >> 4) << 6) | 0x04,
                0x80 | (op.b << 1) | 1,
                0x00,
                wait_bits,
            });
        },
        .fsub => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x09,
                0x80 | (op.a << 1) | 1,
                ((op.dst >> 4) << 6) | 0x04,
                0x80 | (op.b << 1) | 1,
                0x00,
                wait_bits | 0x08,
            });
        },
        .fmul => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x09,
                0x80 | (op.a << 1) | 1,
                ((op.dst >> 4) << 6) | 0x05,
                0x80 | (op.b << 1) | 1,
                0x00,
                wait_bits,
            });
        },
        .ffma => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            try types.checkReg(op.c);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x09,
                0x80 | (op.a << 1) | 1,
                ((op.dst >> 4) << 6) | 0x06,
                0x80 | (op.b << 1) | 1,
                0x01,
                0x80 | (op.c * 2),
                0x02,
                wait_bits,
            });
        },
        .fadd_f16 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x00,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x04,
                0x80 | (op.b * 2),
                0x00,
                wait_bits,
            });
        },
        .fsub_f16 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x00,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x04,
                0x80 | (op.b * 2),
                0x00,
                wait_bits | 0x08,
            });
        },
        .fmul_f16 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x00,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x05,
                0x80 | (op.b * 2),
                0x00,
                wait_bits,
            });
        },
        .ffma_f16 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            try types.checkReg(op.c);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x00,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x06,
                0x80 | (op.b * 2),
                0x01,
                op.c * 2,
                0x00,
                wait_bits,
            });
        },
        .minmax_f16 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x02,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x04,
                0x80 | (op.b * 2),
                if (op.is_max) 0x00 else 0x01,
                wait_bits,
            });
        },
        .fadd_bf16 => |op| {
            if (wait_mask != 0) return error.InvalidSlot;
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x01,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x04,
                0x80 | (op.b * 2),
                0x01,
                0x00,
                0xc0,
                0x01,
            });
        },
        .fsub_bf16 => |op| {
            if (wait_mask != 0) return error.InvalidSlot;
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x01,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x04,
                0x80 | (op.b * 2),
                0x01,
                0x08,
                0xc0,
                0x01,
            });
        },
        .fmul_bf16 => |op| {
            if (wait_mask != 0) return error.InvalidSlot;
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x01,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x05,
                0x80 | (op.b * 2),
                0x01,
                0x00,
                0xc0,
                0x01,
            });
        },
        .ffma_bf16 => |op| {
            if (wait_mask != 0) return error.InvalidSlot;
            try types.checkReg(op.dst);
            try types.checkReg(op.a);
            try types.checkReg(op.b);
            try types.checkReg(op.c);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x01,
                0x80 | (op.a * 2),
                ((op.dst >> 4) << 6) | 0x06,
                0x80 | (op.b * 2),
                0x06,
                0x80 | (op.c * 2),
                0x00,
                0x00,
                0xc0,
                0x01,
            });
        },
        .funary => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            const spec: struct { b0: u8, b1_lo: u8, b6: u8, b7: u8, b8: u8 } = switch (op.op) {
                .rint => .{ .b0 = 0x2f, .b1_lo = 0x00, .b6 = 0x92, .b7 = 0x40, .b8 = 0x00 },
                .floor => .{ .b0 = 0x2f, .b1_lo = 0x00, .b6 = 0x92, .b7 = 0x40, .b8 = 0x02 },
                .ceil => .{ .b0 = 0x2f, .b1_lo = 0x00, .b6 = 0x92, .b7 = 0x40, .b8 = 0x04 },
                .trunc => .{ .b0 = 0x2f, .b1_lo = 0x00, .b6 = 0x92, .b7 = 0x40, .b8 = 0x06 },
                .log2 => .{ .b0 = 0x2f, .b1_lo = 0x02, .b6 = 0x92, .b7 = 0x40, .b8 = 0x00 },
                .exp2 => .{ .b0 = 0xaf, .b1_lo = 0x02, .b6 = 0x92, .b7 = 0x40, .b8 = 0x00 },
                .rsqrt => .{ .b0 = 0xaf, .b1_lo = 0x01, .b6 = 0x92, .b7 = 0x40, .b8 = 0x00 },
                .sqrt_rsqrt => .{ .b0 = 0x2f, .b1_lo = 0x01, .b6 = 0x92, .b7 = 0x40, .b8 = 0x00 },
                .rcp => .{ .b0 = 0xaf, .b1_lo = 0x00, .b6 = 0x02, .b7 = 0x48, .b8 = 0x20 },
            };
            return Encoded.fromSlice(&.{
                spec.b0,
                maskByte1(spec.b1_lo, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                spec.b6,
                spec.b7,
                spec.b8,
                0x00,
            });
        },
        .funary_f16 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            const spec: struct { b0: u8, b1_lo: u8, b8: u8 } = switch (op.op) {
                .rint => .{ .b0 = 0x2f, .b1_lo = 0x00, .b8 = 0x00 },
                .floor => .{ .b0 = 0x2f, .b1_lo = 0x00, .b8 = 0x02 },
                .ceil => .{ .b0 = 0x2f, .b1_lo = 0x00, .b8 = 0x04 },
                .trunc => .{ .b0 = 0x2f, .b1_lo = 0x00, .b8 = 0x06 },
                .log2 => .{ .b0 = 0x2f, .b1_lo = 0x02, .b8 = 0x00 },
                .exp2 => .{ .b0 = 0xaf, .b1_lo = 0x02, .b8 = 0x00 },
                .rsqrt => .{ .b0 = 0xaf, .b1_lo = 0x01, .b8 = 0x00 },
                .sqrt_rsqrt, .rcp => return error.UnsupportedForm,
            };
            return Encoded.fromSlice(&.{
                spec.b0,
                maskByte1(spec.b1_lo, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                0x8e,
                0x60,
                spec.b8,
                0x00,
            });
        },
        .cvt_f32_s32 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                0xa7,
                maskByte1(0x07, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                0x8c,
                0x60,
            });
        },
        .cvt_f32_u32 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                0xa7,
                maskByte1(0x07, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                0x8c,
                0x20,
            });
        },
        .cvt_s32_f32 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                0x27,
                maskByte1(0x07, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                0x94,
                0x48,
                0x03,
                0x00,
            });
        },
        .cvt_u32_f32 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                0x27,
                maskByte1(0x07, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                0x94,
                0x08,
                0x02,
                0x00,
            });
        },
        .cvt_f16_f32 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x09,
                0x80 | (op.src << 1),
                ((op.dst >> 4) << 6) | 0x14,
                0x81,
                0x00,
                wait_bits | 0x02,
            });
        },
        .cvt_f32_f16 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x01,
                0x80 | (op.src << 1) | 1,
                ((op.dst >> 4) << 6) | 0x14,
                0x81,
                0x00,
                wait_bits | 0x02,
            });
        },
        .s32_to_f16 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                0xa7,
                maskByte1(0x07, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                0x88,
                0x60,
            });
        },
        .u32_to_f16 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                0xa7,
                maskByte1(0x07, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                0x88,
                0x20,
            });
        },
        .f16_to_s32 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                0x27,
                maskByte1(0x07, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                0x8e,
                0x48,
                0x03,
                0x00,
            });
        },
        .f16_to_u32 => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                0x27,
                maskByte1(0x07, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                0x8e,
                0x08,
                0x02,
                0x00,
            });
        },
        .f32_to_bf16 => |op| {
            if (wait_mask != 0) return error.InvalidSlot;
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x01,
                (op.src << 1) | 1,
                ((op.dst >> 4) << 6) | 0x14,
                0x81,
                0x01,
                0x02,
                0x40,
                0x00,
            });
        },
        .f16_to_bf16 => |op| {
            if (wait_mask != 0) return error.InvalidSlot;
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x01,
                op.src * 2,
                ((op.dst >> 4) << 6) | 0x14,
                0x81,
                0x01,
                0x02,
                0x40,
                0x00,
            });
        },
        .bf16_to_f16 => |op| {
            if (wait_mask != 0) return error.InvalidSlot;
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            return Encoded.fromSlice(&.{
                ((op.dst & 0x0f) << 4) | 0x01,
                op.src * 2,
                ((op.dst >> 4) << 6) | 0x14,
                0x81,
                0x01,
                0x02,
                0x80,
                0x00,
            });
        },
        .simd_shuffle_imm => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            const spec = encodeShuffleSpec(op.scope, op.mode);
            return Encoded.fromSlice(&.{
                spec.b0,
                maskByte1(spec.b1_lo, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                @as(u8, op.lane) * 2,
                0x2c,
                0x02,
                0x00,
            });
        },
        .simd_shuffle_reg => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            try types.checkReg(op.lane);
            const spec = encodeShuffleSpec(op.scope, op.mode);
            return Encoded.fromSlice(&.{
                spec.b0,
                maskByte1(spec.b1_lo, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                op.lane * 4,
                0x2e,
                0x12,
                0x00,
            });
        },
        .simd_collective => |op| {
            try types.checkReg(op.dst);
            try types.checkReg(op.src);
            const spec = encodeCollectiveSpec(op.op);
            return Encoded.fromSlice(&.{
                spec.b0,
                maskByte1(spec.b1_lo, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                0x02,
                op.src * 4,
                spec.b6,
                spec.b7,
            });
        },
        .stack_load => |op| {
            if (op.width == .u64) try types.checkRegPair(op.dst) else try types.checkReg(op.dst);
            try types.checkReg(op.index);
            try types.checkSlot(op.slot);
            const sh = op.width.stackLoadShiftPair(op.discard);
            return Encoded.fromSlice(&.{
                0x6f,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                op.index * 2,
                0x02,
                ((@as(u8, op.slot) & 0x03) << 6) | op.width.stackFmt(),
                (@as(u8, op.slot) >> 2) & 0x01,
                op.off4,
                sh[0],
                sh[1],
                0x00,
            });
        },
        .stack_store => |op| {
            if (op.width == .u64) try types.checkRegPair(op.val) else try types.checkReg(op.val);
            try types.checkReg(op.index);
            return Encoded.fromSlice(&.{
                0xef,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.val * 2,
                op.index * 2,
                0x02,
                op.width.stackFmt(),
                (op.off4 & 0x03) << 6,
                op.off4 >> 2,
                op.width.stackStoreShiftByte(),
            });
        },
        .device_load_indexed => |op| {
            if (op.width == .u64) try types.checkRegPair(op.dst) else try types.checkReg(op.dst);
            try types.checkUniformPair(op.base_u);
            try types.checkReg(op.index);
            try types.checkSlot(op.slot);
            return Encoded.fromSlice(&.{
                0x67,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                op.base_u / 2,
                op.index,
                0x20,
                0x00,
                ((@as(u8, op.slot) & 0x03) << 6) | op.width.deviceFmt(),
                (@as(u8, op.slot) >> 2) & 0x01,
                0x00,
                0x40,
                op.width.deviceLoadShiftByte(),
                0x00,
            });
        },
        .device_store_indexed => |op| {
            if (op.width == .u64) try types.checkRegPair(op.val) else try types.checkReg(op.val);
            try types.checkUniformPair(op.base_u);
            try types.checkReg(op.index);
            const sh = op.width.deviceStoreShiftPair();
            return Encoded.fromSlice(&.{
                0xe7,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.val * 2,
                op.base_u / 2,
                op.index,
                0x20,
                0x00,
                op.width.deviceFmt(),
                0x00,
                0x00,
                sh[0],
                sh[1],
                0x00,
            });
        },
        .device_load_ptr => |op| {
            if (op.width == .u64) try types.checkRegPair(op.dst) else try types.checkReg(op.dst);
            try types.checkRegPair(op.base);
            try types.checkSlot(op.slot);
            return Encoded.fromSlice(&.{
                0x67,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                op.base,
                0x00,
                0x00,
                0x00,
                ((@as(u8, op.slot) & 0x03) << 6) | op.width.deviceFmt(),
                0x04 | ((@as(u8, op.slot) >> 2) & 0x01),
                0x00,
                0x40,
                0x22,
                0x00,
            });
        },
        .device_store_ptr => |op| {
            if (op.width == .u64) try types.checkRegPair(op.val) else try types.checkReg(op.val);
            try types.checkRegPair(op.base);
            return Encoded.fromSlice(&.{
                0xe7,
                maskByte1(0x00, wait_mask),
                maskByte2(0x54, wait_mask),
                op.val * 2,
                op.base,
                0x00,
                0x00,
                0x00,
                op.width.deviceFmt(),
                0x01,
                0x00,
                0x90,
                0x08,
                0x00,
            });
        },
        .local_load => |op| {
            if (op.width == .u64) try types.checkRegPair(op.dst) else try types.checkReg(op.dst);
            if (op.base_u_half >= 128) return error.InvalidUniform;
            try types.checkReg(op.index);
            try types.checkSlot(op.slot);
            const lp = op.width.localLoadPair();
            return Encoded.fromSlice(&.{
                0x67,
                maskByte1(0x02, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst * 2,
                op.base_u_half,
                op.index * 4,
                op.width.localScaleByte(),
                0x00,
                op.width.localWidthByte(),
                0x08 | @as(u8, op.slot),
                0x00,
                lp[0],
                lp[1],
                0x00,
            });
        },
        .local_store => |op| {
            if (op.width == .u64) try types.checkRegPair(op.val) else try types.checkReg(op.val);
            if (op.base_u_half >= 128) return error.InvalidUniform;
            try types.checkReg(op.index);
            return Encoded.fromSlice(&.{
                0xe7,
                maskByte1(0x02, wait_mask),
                maskByte2(0x54, wait_mask),
                op.val * 2,
                op.base_u_half,
                op.index * 4,
                op.width.localScaleByte(),
                0x00,
                op.width.localWidthByte(),
                0x02,
                0x00,
                op.width.localStoreByte11(),
                0x02,
                0x00,
            });
        },
        .barrier => |op| {
            return switch (op.scope) {
                .threadgroup => Encoded.fromSlice(&.{ 0x07, 0x04, 0x54, 0x61, 0x09, 0x00 }),
                .device => Encoded.fromSlice(&.{ 0x07, 0x04, 0x54, 0x85, 0x08, 0x00 }),
            };
        },
        .device_atomic_ptr => |op| {
            try types.checkReg(op.dst);
            try types.checkRegPair(op.base);
            if (op.op == .cas) try types.checkRegPair(op.val) else try types.checkReg(op.val);
            try types.checkSlot(op.slot);
            const eff_wait = wait_mask | 0x01;
            return Encoded.fromSlice(&.{
                0x0b,
                0x00,
                0x00,
                0x02,
                0x67,
                maskByte1(0x01, eff_wait),
                maskByte2(0x54, eff_wait),
                0x00,
                0x00,
                ((op.val & 1) << 7) | op.base,
                op.val >> 1,
                0x00,
                0x00,
                0x22,
                0x00,
                0x00,
                0x20 | (@as(u8, @backingInt(op.op)) << 1),
                0x01,
                ((op.dst & 0x0f) << 4) | 0x0c,
                0x80,
                ((op.dst >> 4) << 6) | 0x09,
                (@as(u8, op.slot) << 5) | 0x07,
                0x00,
                0x20,
                0x00,
                0x00,
            });
        },
        .local_atomic => |op| {
            if (op.op == .fadd) return error.UnsupportedForm;
            try types.checkReg(op.dst);
            try types.checkUniform(op.base_u);
            if (op.op == .cas) try types.checkRegPair(op.val) else try types.checkReg(op.val);
            try types.checkReg(op.index);
            try types.checkSlot(op.slot);
            const op_word: u16 = 0x4c00 | (@as(u16, @backingInt(op.op)) << 6);
            return Encoded.fromSlice(&.{
                0x67,
                maskByte1(0x03, wait_mask),
                maskByte2(0x54, wait_mask),
                op.dst,
                op.base_u,
                op.val,
                op.index,
                0x00,
                0x10 | ((@as(u8, op.slot) + 1) << 1),
                0x00,
                @truncate(op_word),
                @truncate(op_word >> 8),
            });
        },
        .cmp_zero_p0 => |op| {
            try types.checkReg(op.src);
            const wait_bits = try singleSlotWaitBits(wait_mask);
            return Encoded.fromSlice(&.{
                0x0a,
                0x80 | (op.src << 1) | 1,
                0x23,
                0x80,
                0x06,
                0x00,
                0x07,
                wait_bits | 0x02,
                0x00,
                0x00,
            });
        },
        .if_exec => |op| {
            return Encoded.fromSlice(&.{ 0x0f, 0x05, 0x54, if (op.invert) 0x21 else 0x01 });
        },
        .else_exec => return Encoded.fromSlice(&.{ 0x0f, 0x04, 0x04, 0x19 }),
        .push_loop => return Encoded.fromSlice(&.{ 0x0f, 0x05, 0x54, 0x1a }),
        .while_exec => |op| {
            return Encoded.fromSlice(&.{ 0x8f, 0x04, 0x54, if (op.invert) 0x22 else 0x02 });
        },
        .pop_exec => |op| {
            if (op.depth == 0 or op.depth > 16) return error.InvalidPopDepth;
            return Encoded.fromSlice(&.{ 0x0f, 0x06, 0x04, op.depth, 0x00, 0x00 });
        },
        .jmp_exec_any => |op| return encodeJmpRel(0x00, op.rel_bytes),
        .jmp_exec_none => |op| return encodeJmpRel(0x01, op.rel_bytes),
    }
}
