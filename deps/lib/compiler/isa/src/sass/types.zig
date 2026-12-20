const std = @import("std");

pub const Reg = u8;
pub const rz: Reg = 255;

pub const UniformReg = u6;
pub const urz: UniformReg = 63;

pub const Pred = u3;
pub const pt: Pred = 7;

pub const BarrierReg = u4;

pub const Arch = enum(u8) {
    sm_80 = 80,
    sm_86 = 86,
    sm_89 = 89,
    sm_90 = 90,
    sm_100 = 100,
    sm_120 = 120,

    pub const all = [_]Arch{
        .sm_80,
        .sm_86,
        .sm_89,
        .sm_90,
        .sm_100,
        .sm_120,
    };

    pub fn fromSmVersion(sm_version: u8) ?Arch {
        return switch (sm_version) {
            80 => .sm_80,
            86 => .sm_86,
            89 => .sm_89,
            90 => .sm_90,
            100 => .sm_100,
            120 => .sm_120,
            else => null,
        };
    }

    pub fn smVersion(self: Arch) u8 {
        return @backingInt(self);
    }

    pub fn isHopperOrLater(self: Arch) bool {
        return switch (self) {
            .sm_90, .sm_100, .sm_120 => true,
            .sm_80, .sm_86, .sm_89 => false,
        };
    }

    pub fn isBlackwell(self: Arch) bool {
        return self == .sm_100 or self == .sm_120;
    }

    pub fn supportsQmma16832(self: Arch) bool {
        return self == .sm_89 or self == .sm_120;
    }

    pub fn supportsCbankAlu(self: Arch) bool {
        return !self.isBlackwell();
    }

    pub fn parameterBaseOffset(self: Arch) u16 {
        return switch (self) {
            .sm_80, .sm_86, .sm_89 => 0x160,
            .sm_90 => 0x210,
            .sm_100, .sm_120 => 0x380,
        };
    }

    pub fn stackPointerCbankOffset(self: Arch) u16 {
        return switch (self) {
            .sm_80, .sm_86, .sm_89, .sm_90 => 0x28,
            .sm_100, .sm_120 => 0x37c,
        };
    }

    pub fn globalDescCbankOffset(self: Arch) u16 {
        return switch (self) {
            .sm_80, .sm_86, .sm_89 => 0x118,
            .sm_90 => 0x208,
            .sm_100, .sm_120 => 0x358,
        };
    }

    pub fn blockDimCbankBase(self: Arch) u16 {
        return switch (self) {
            .sm_80, .sm_86, .sm_89, .sm_90 => 0x00,
            .sm_100, .sm_120 => 0x360,
        };
    }

    pub fn gridDimCbankBase(self: Arch) u16 {
        return switch (self) {
            .sm_80, .sm_86, .sm_89, .sm_90 => 0x0c,
            .sm_100, .sm_120 => 0x370,
        };
    }

    pub fn elfFlags(self: Arch) u32 {
        const abi_flag: u32 = if (self.isBlackwell()) 0x02 else 0x04;
        return (@as(u32, 0x06) << 24) | (@as(u32, self.smVersion()) << 8) | abi_flag;
    }
};

pub const EncodeError = error{
    UnsupportedArchitecture,
    InvalidRegister,
    UnalignedRegisterPair,
    UnalignedRegisterQuad,
    InvalidBarrier,
    InvalidControl,
    InvalidOffset,
    InvalidConstantOffset,
    InvalidImmediate,
    UnsupportedForm,
};

pub const Guard = struct {
    pred: Pred = pt,
    negated: bool = false,

    pub const always: Guard = .{ .pred = pt, .negated = false };

    pub fn ifTrue(pred: Pred) Guard {
        return .{ .pred = pred, .negated = false };
    }

    pub fn ifFalse(pred: Pred) Guard {
        return .{ .pred = pred, .negated = true };
    }

    pub fn bits(self: Guard) u4 {
        return (@as(u4, @intFromBool(self.negated)) << 3) | @as(u4, self.pred);
    }
};

pub const PredArg = struct {
    pred: Pred = pt,
    negated: bool = false,

    pub const true_pred: PredArg = .{ .pred = pt, .negated = false };
    pub const false_pred: PredArg = .{ .pred = pt, .negated = true };

    pub fn of(pred: Pred) PredArg {
        return .{ .pred = pred, .negated = false };
    }

    pub fn not(pred: Pred) PredArg {
        return .{ .pred = pred, .negated = true };
    }

    pub fn bits(self: PredArg) u4 {
        return (@as(u4, @intFromBool(self.negated)) << 3) | @as(u4, self.pred);
    }
};

pub const SpecialReg = enum(u8) {
    laneid = 0x00,
    tid_x = 0x21,
    tid_y = 0x22,
    tid_z = 0x23,
    ctaid_x = 0x25,
    ctaid_y = 0x26,
    ctaid_z = 0x27,
    ltmask = 0x39,
    clock_lo = 0x50,
    clock_hi = 0x51,
    globaltimer_lo = 0x52,
    globaltimer_hi = 0x53,
};

pub const Cbank = struct {
    bank: u5 = 0,
    offset: u16,

    pub fn encodeBits(self: Cbank) EncodeError!u32 {
        if ((self.offset & 3) != 0) return error.InvalidConstantOffset;
        const shifted_off: u32 = @as(u32, self.offset) << 6;
        const shifted_bank: u32 = @as(u32, self.bank) << 22;
        return shifted_bank | shifted_off;
    }

    pub fn encodeBitsLdcu(self: Cbank) EncodeError!u32 {
        if ((self.offset & 3) != 0) return error.InvalidConstantOffset;
        const shifted_off: u32 = @as(u32, self.offset) << 5;
        const shifted_bank: u32 = @as(u32, self.bank) << 22;
        return shifted_bank | shifted_off;
    }
};

pub const IntCmp = enum(u3) {
    f = 0,
    lt = 1,
    eq = 2,
    le = 3,
    gt = 4,
    ne = 5,
    ge = 6,
    t = 7,
};

pub const FloatCmp = enum(u4) {
    f = 0,
    lt = 1,
    eq = 2,
    le = 3,
    gt = 4,
    ne = 5,
    ge = 6,
    num = 7,
    nan = 8,
    ltu = 9,
    equ = 10,
    leu = 11,
    gtu = 12,
    neu = 13,
    geu = 14,
    t = 15,
};

pub const DoubleCmp = enum(u4) {
    min = 0,
    lt = 1,
    eq = 2,
    le = 3,
    gt = 4,
    ne = 5,
    ge = 6,
    num = 7,
    nan = 8,
    ltu = 9,
    equ = 10,
    leu = 11,
    gtu = 12,
    neu = 13,
    geu = 14,
    max = 15,
};

pub const BoolOp = enum(u2) {
    @"and" = 0,
    @"or" = 1,
    xor = 2,
};

pub const RoundMode = enum(u2) {
    rn = 0,
    rm = 1,
    rp = 2,
    rz = 3,
};

pub const FloatMod = struct {
    neg: bool = false,
    abs: bool = false,
};

pub const LdcWidth = enum(u3) {
    u8 = 0,
    s8 = 1,
    u16 = 2,
    s16 = 3,
    b32 = 4,
    b64 = 5,
};

pub const MemWidth = enum(u3) {
    u8 = 0,
    s8 = 1,
    u16 = 2,
    s16 = 3,
    b32 = 4,
    b64 = 5,
    b128 = 6,

    pub fn isStoreValid(self: MemWidth) bool {
        return switch (self) {
            .u8, .u16, .b32, .b64, .b128 => true,
            .s8, .s16 => false,
        };
    }

    pub fn regCount(self: MemWidth) u8 {
        return switch (self) {
            .u8, .s8, .u16, .s16, .b32 => 1,
            .b64 => 2,
            .b128 => 4,
        };
    }
};

pub const AtomicOp = enum(u4) {
    add = 0,
    min = 1,
    max = 2,
    inc = 3,
    dec = 4,
    @"and" = 5,
    @"or" = 6,
    xor = 7,
    exch = 8,
};

pub const AtomicType = enum(u2) {
    u32 = 0,
    s32 = 1,
    u64 = 2,
    f32_ftz_rn = 3,

    pub fn is64(self: AtomicType) bool {
        return self == .u64;
    }
};

pub const SharedAtomicType = enum(u2) {
    u32 = 0,
    s32 = 1,
    u64 = 2,

    pub fn is64(self: SharedAtomicType) bool {
        return self == .u64;
    }
};

pub const MufuOp = enum(u4) {
    cos = 0,
    sin = 1,
    ex2 = 2,
    lg2 = 3,
    rcp = 4,
    rsq = 5,
    rcp64h = 6,
    rsq64h = 7,
    sqrt = 8,
    tanh = 9,
};

pub const LdgstsWidth = enum(u2) {
    b32 = 0,
    b64 = 1,
    b128 = 2,

    pub fn toMemWidth(self: LdgstsWidth) MemWidth {
        return switch (self) {
            .b32 => .b32,
            .b64 => .b64,
            .b128 => .b128,
        };
    }
};

pub const HmmaMode = enum {
    m16n8k16_f16,
    m16n8k16_f32_f16,
    m16n8k16_f32_bf16,
    m16n8k8_f32_tf32,

    pub fn accRegCount(self: HmmaMode) u8 {
        return switch (self) {
            .m16n8k16_f16 => 2,
            .m16n8k16_f32_f16, .m16n8k16_f32_bf16, .m16n8k8_f32_tf32 => 4,
        };
    }
};

pub const QmmaMode = enum {
    m16n8k32_f16_e4m3_e4m3,
    m16n8k32_f16_e4m3_e5m2,
    m16n8k32_f16_e5m2_e4m3,
    m16n8k32_f16_e5m2_e5m2,
    m16n8k32_f32_e4m3_e4m3,
    m16n8k32_f32_e4m3_e5m2,
    m16n8k32_f32_e5m2_e4m3,
    m16n8k32_f32_e5m2_e5m2,

    pub fn accRegCount(self: QmmaMode) u8 {
        return switch (self) {
            .m16n8k32_f16_e4m3_e4m3,
            .m16n8k32_f16_e4m3_e5m2,
            .m16n8k32_f16_e5m2_e4m3,
            .m16n8k32_f16_e5m2_e5m2,
            => 2,
            .m16n8k32_f32_e4m3_e4m3,
            .m16n8k32_f32_e4m3_e5m2,
            .m16n8k32_f32_e5m2_e4m3,
            .m16n8k32_f32_e5m2_e5m2,
            => 4,
        };
    }

    pub fn modeBits(self: QmmaMode) u64 {
        return switch (self) {
            .m16n8k32_f16_e4m3_e4m3 => 0x0000_0c00,
            .m16n8k32_f16_e4m3_e5m2 => 0x0000_8c00,
            .m16n8k32_f16_e5m2_e4m3 => 0x0000_4c00,
            .m16n8k32_f16_e5m2_e5m2 => 0x0000_cc00,
            .m16n8k32_f32_e4m3_e4m3 => 0x0000_2c00,
            .m16n8k32_f32_e4m3_e5m2 => 0x0000_ac00,
            .m16n8k32_f32_e5m2_e4m3 => 0x0000_6c00,
            .m16n8k32_f32_e5m2_e5m2 => 0x0000_ec00,
        };
    }
};

pub const NarrowFloatCvt = enum {
    f32_to_f16,
    f32_to_bf16,
    f16_to_f32,
};

pub const ShflMode = enum(u2) {
    idx = 0,
    up = 1,
    down = 2,
    bfly = 3,
};

pub const VoteMode = enum(u2) {
    all = 0,
    any = 1,
    eq = 2,
};

pub const MembarScope = enum(u4) {
    sc_cta = 0x0,
    sc_gpu = 0x2,
    sc_sys = 0x3,
    all_gpu = 0xa,
};

pub const ShfMode = enum {
    l_u32,
    l_u64_hi,
    r_u32_hi,
    r_s32_hi,
    r_u64,
    r_s64,
};

pub const IntCvtKind = enum {
    s32,
    u32,
    s64,
    u64,

    pub fn is64(self: IntCvtKind) bool {
        return self == .s64 or self == .u64;
    }

    pub fn isSigned(self: IntCvtKind) bool {
        return self == .s32 or self == .s64;
    }
};

pub const FloatWidth = enum {
    f32,
    f64,
};

pub const FloatIntRound = enum {
    rn,
    floor,
    trunc,
};

pub const Control = struct {
    stall: u4 = 1,
    yield: bool = false,
    write_barrier: ?u3 = null,
    read_barrier: ?u3 = null,
    wait_mask: u6 = 0,
    reuse: u4 = 0,

    pub const default_nop: Control = .{
        .stall = 0,
        .yield = true,
    };

    pub fn toHiBits(self: Control) EncodeError!u64 {
        if (self.stall == 15 and !self.yield) return error.InvalidControl;
        const wr: u3 = if (self.write_barrier) |b| blk: {
            if (b >= 6) return error.InvalidBarrier;
            break :blk b;
        } else 7;
        const rd: u3 = if (self.read_barrier) |b| blk: {
            if (b >= 6) return error.InvalidBarrier;
            break :blk b;
        } else 7;
        const no_yield: u64 = @intFromBool(!self.yield);
        return (@as(u64, self.stall) << 41) |
            (no_yield << 45) |
            (@as(u64, wr) << 46) |
            (@as(u64, rd) << 49) |
            (@as(u64, self.wait_mask) << 52) |
            (@as(u64, self.reuse) << 58);
    }

    pub fn fromHiBits(hi: u64) Control {
        const wr: u3 = @truncate((hi >> 46) & 7);
        const rd: u3 = @truncate((hi >> 49) & 7);
        return .{
            .stall = @truncate((hi >> 41) & 0xf),
            .yield = ((hi >> 45) & 1) == 0,
            .write_barrier = if (wr < 6) wr else null,
            .read_barrier = if (rd < 6) rd else null,
            .wait_mask = @truncate((hi >> 52) & 0x3f),
            .reuse = @truncate((hi >> 58) & 0xf),
        };
    }
};

pub const control_hi_mask: u64 = ((@as(u64, 1) << 21) - 1) << 41;

pub const Encoded = struct {
    lo: u64,
    hi: u64,

    pub fn toBytes(self: Encoded) [16]u8 {
        var out: [16]u8 = undefined;
        std.mem.writeInt(u64, out[0..8], self.lo, .little);
        std.mem.writeInt(u64, out[8..16], self.hi, .little);
        return out;
    }

    pub fn fromBytes(bytes: [16]u8) Encoded {
        return .{
            .lo = std.mem.readInt(u64, bytes[0..8], .little),
            .hi = std.mem.readInt(u64, bytes[8..16], .little),
        };
    }

    pub fn withControl(self: Encoded, ctrl: Control) EncodeError!Encoded {
        return .{
            .lo = self.lo,
            .hi = (self.hi & ~control_hi_mask) | try ctrl.toHiBits(),
        };
    }

    pub fn control(self: Encoded) Control {
        return Control.fromHiBits(self.hi);
    }
};

pub fn checkPairReg(reg: Reg) EncodeError!void {
    if (reg == rz) return;
    if ((reg & 1) != 0 or reg >= 254) return error.UnalignedRegisterPair;
}

pub fn checkQuadReg(reg: Reg) EncodeError!void {
    if (reg == rz) return;
    if ((reg & 3) != 0 or reg >= 252) return error.UnalignedRegisterQuad;
}

pub fn checkMemReg(reg: Reg, width: MemWidth) EncodeError!void {
    return switch (width) {
        .u8, .s8, .u16, .s16, .b32 => {},
        .b64 => checkPairReg(reg),
        .b128 => checkQuadReg(reg),
    };
}

pub fn checkUniformPair(reg: UniformReg) EncodeError!void {
    if (reg == urz) return;
    if ((reg & 1) != 0 or reg >= 62) return error.UnalignedRegisterPair;
}
