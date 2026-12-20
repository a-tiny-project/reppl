const std = @import("std");
const types = @import("types.zig");

pub const Arch = types.Arch;
pub const Reg = types.Reg;
pub const rz = types.rz;
pub const UniformReg = types.UniformReg;
pub const urz = types.urz;
pub const Pred = types.Pred;
pub const pt = types.pt;
pub const BarrierReg = types.BarrierReg;
pub const Guard = types.Guard;
pub const PredArg = types.PredArg;
pub const SpecialReg = types.SpecialReg;
pub const Cbank = types.Cbank;
pub const IntCmp = types.IntCmp;
pub const FloatCmp = types.FloatCmp;
pub const DoubleCmp = types.DoubleCmp;
pub const BoolOp = types.BoolOp;
pub const RoundMode = types.RoundMode;
pub const FloatMod = types.FloatMod;
pub const LdcWidth = types.LdcWidth;
pub const MemWidth = types.MemWidth;
pub const AtomicOp = types.AtomicOp;
pub const AtomicType = types.AtomicType;
pub const SharedAtomicType = types.SharedAtomicType;
pub const MufuOp = types.MufuOp;
pub const LdgstsWidth = types.LdgstsWidth;
pub const HmmaMode = types.HmmaMode;
pub const QmmaMode = types.QmmaMode;
pub const NarrowFloatCvt = types.NarrowFloatCvt;
pub const ShflMode = types.ShflMode;
pub const VoteMode = types.VoteMode;
pub const MembarScope = types.MembarScope;
pub const ShfMode = types.ShfMode;
pub const IntCvtKind = types.IntCvtKind;
pub const FloatWidth = types.FloatWidth;
pub const FloatIntRound = types.FloatIntRound;
pub const Control = types.Control;
pub const Encoded = types.Encoded;
pub const EncodeError = types.EncodeError;

pub const Inst = union(enum) {
    nop: struct {
        guard: Guard = Guard.always,
    },
    exit: struct {
        guard: Guard = Guard.always,
    },
    trap: struct {
        guard: Guard = Guard.always,
    },
    bra: struct {
        guard: Guard = Guard.always,
        rel_bytes: i32,
    },
    bssy: struct {
        guard: Guard = Guard.always,
        bar: BarrierReg = 0,
        rel_bytes: i32,
    },
    bsync: struct {
        guard: Guard = Guard.always,
        bar: BarrierReg = 0,
    },
    mov_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
    },
    mov_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        imm: u32,
    },
    mov_cbank: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        cbank: Cbank,
    },
    ldc: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        base: Reg = rz,
        cbank: Cbank,
        width: LdcWidth = .b32,
    },
    uldc: struct {
        guard: Guard = Guard.always,
        dst: UniformReg,
        cbank: Cbank,
        is_64: bool = false,
    },
    s2r: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        sr: SpecialReg,
    },
    cs2r: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        sr: SpecialReg,
        is_64: bool = false,
    },
    iadd3_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        carry_out: Pred = pt,
        ra: Reg,
        rb: Reg,
        rc: Reg = rz,
        neg_ra: bool = false,
        neg_rb: bool = false,
        neg_rc: bool = false,
    },
    iadd3_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        carry_out: Pred = pt,
        ra: Reg,
        imm: u32,
        rc: Reg = rz,
        neg_ra: bool = false,
        neg_rc: bool = false,
    },
    iadd3_x_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        carry_out: Pred = pt,
        ra: Reg,
        rb: Reg,
        rc: Reg = rz,
        carry_in: PredArg,
        neg_ra: bool = false,
        neg_rb: bool = false,
        neg_rc: bool = false,
    },
    iadd3_x_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        carry_out: Pred = pt,
        ra: Reg,
        imm: u32,
        rc: Reg = rz,
        carry_in: PredArg,
        neg_ra: bool = false,
        neg_rc: bool = false,
    },
    imad_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        rc: Reg = rz,
        signed: bool = false,
    },
    imad_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        imm: u32,
        rc: Reg = rz,
        signed: bool = false,
    },
    imad_cbank: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        cbank: Cbank,
        rc: Reg = rz,
        signed: bool = false,
    },
    imad_wide_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        rc: Reg = rz,
        signed: bool = false,
    },
    imad_wide_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        imm: u32,
        rc: Reg = rz,
        signed: bool = false,
    },
    imad_wide_cbank: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        cbank: Cbank,
        signed: bool = false,
    },
    imad_hi_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        rc: Reg = rz,
        signed: bool = false,
    },
    iabs: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
    },
    imnmx: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        signed: bool,
        is_max: bool,
    },
    lop3_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        rc: Reg = rz,
        lut: u8,
    },
    lop3_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        imm: u32,
        rc: Reg = rz,
        lut: u8,
    },
    shf_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        shift: Reg,
        rc: Reg,
        mode: ShfMode,
    },
    shf_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        shift: u32,
        rc: Reg,
        mode: ShfMode,
    },
    popc: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
    },
    flo_u32: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
    },
    isetp_reg: struct {
        guard: Guard = Guard.always,
        pd0: Pred,
        pd1: Pred = pt,
        ra: Reg,
        rb: Reg,
        cmp: IntCmp,
        signed: bool = false,
        bool_op: BoolOp = .@"and",
        pc: PredArg = PredArg.true_pred,
        ex: ?PredArg = null,
    },
    isetp_imm: struct {
        guard: Guard = Guard.always,
        pd0: Pred,
        pd1: Pred = pt,
        ra: Reg,
        imm: u32,
        cmp: IntCmp,
        signed: bool = false,
        bool_op: BoolOp = .@"and",
        pc: PredArg = PredArg.true_pred,
        ex: ?PredArg = null,
    },
    isetp_cbank: struct {
        guard: Guard = Guard.always,
        pd0: Pred,
        pd1: Pred = pt,
        ra: Reg,
        cbank: Cbank,
        cmp: IntCmp,
        signed: bool = false,
        bool_op: BoolOp = .@"and",
        pc: PredArg = PredArg.true_pred,
        ex: ?PredArg = null,
    },
    plop3: struct {
        guard: Guard = Guard.always,
        pd0: Pred,
        pd1: Pred = pt,
        pa: PredArg = PredArg.true_pred,
        pb: PredArg = PredArg.true_pred,
        pc: PredArg = PredArg.true_pred,
        lut: u8,
    },
    sel_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        pred: PredArg,
    },
    sel_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        imm: u32,
        pred: PredArg,
    },
    fadd_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        mod_ra: FloatMod = .{},
        mod_rb: FloatMod = .{},
        round: RoundMode = .rn,
    },
    fadd_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        imm_bits: u32,
        mod_ra: FloatMod = .{},
        round: RoundMode = .rn,
    },
    fmul_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        mod_ra: FloatMod = .{},
        mod_rb: FloatMod = .{},
        round: RoundMode = .rn,
    },
    fmul_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        imm_bits: u32,
        mod_ra: FloatMod = .{},
        round: RoundMode = .rn,
    },
    ffma_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        rc: Reg,
        neg_rc: bool = false,
        round: RoundMode = .rn,
    },
    ffma_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        imm_bits: u32,
        rc: Reg,
        neg_rc: bool = false,
        round: RoundMode = .rn,
    },
    fmnmx: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        is_max: bool,
    },
    fsel_reg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        pred: PredArg,
    },
    fsel_imm: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        imm_bits: u32,
        pred: PredArg,
    },
    fsetp_reg: struct {
        guard: Guard = Guard.always,
        pd0: Pred,
        pd1: Pred = pt,
        ra: Reg,
        rb: Reg,
        cmp: FloatCmp,
        mod_ra: FloatMod = .{},
        mod_rb: FloatMod = .{},
        bool_op: BoolOp = .@"and",
        pc: PredArg = PredArg.true_pred,
    },
    fsetp_imm: struct {
        guard: Guard = Guard.always,
        pd0: Pred,
        pd1: Pred = pt,
        ra: Reg,
        imm_bits: u32,
        cmp: FloatCmp,
        mod_ra: FloatMod = .{},
        bool_op: BoolOp = .@"and",
        pc: PredArg = PredArg.true_pred,
    },
    mufu: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
        op: MufuOp,
    },
    dadd: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        mod_ra: FloatMod = .{},
        mod_rb: FloatMod = .{},
    },
    dmul: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        mod_ra: FloatMod = .{},
        mod_rb: FloatMod = .{},
    },
    dfma: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        rc: Reg,
        neg_rc: bool = false,
    },
    dsetp: struct {
        guard: Guard = Guard.always,
        pd0: Pred,
        pd1: Pred = pt,
        ra: Reg,
        rb: Reg,
        cmp: DoubleCmp,
        bool_op: BoolOp = .@"and",
        pc: PredArg = PredArg.true_pred,
    },
    i2fp_f32: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
        signed: bool,
    },
    i2f: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
        src_kind: IntCvtKind,
        dst_width: FloatWidth,
    },
    f2i: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
        src_width: FloatWidth,
        dst_kind: IntCvtKind,
        round: FloatIntRound = .trunc,
    },
    f2f: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
        src_width: FloatWidth,
        dst_width: FloatWidth,
    },
    frnd: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
        width: FloatWidth,
        round: FloatIntRound,
    },
    hadd2_f16_to_f32: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
    },
    f2fp_f32_to_f16: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
    },
    f2fp_pack: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        hi_src: Reg,
        lo_src: Reg,
        bf16: bool = false,
    },
    f2f_narrow: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        src: Reg,
        cvt: NarrowFloatCvt,
    },
    hmma: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        rc: Reg,
        mode: HmmaMode,
    },
    qmma: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        ra: Reg,
        rb: Reg,
        rc: Reg,
        mode: QmmaMode,
    },
    ldl: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        addr: Reg,
        offset: i24 = 0,
        width: MemWidth = .b32,
    },
    stl: struct {
        guard: Guard = Guard.always,
        addr: Reg,
        offset: i24 = 0,
        src: Reg,
        width: MemWidth = .b32,
    },
    ldgsts: struct {
        guard: Guard = Guard.always,
        dst_addr: Reg,
        src_addr: Reg,
        dst_offset: i20 = 0,
        src_offset: i12 = 0,
        width: LdgstsWidth = .b128,
        bypass: bool = false,
        desc: UniformReg = 4,
    },
    ldgdepbar: struct {
        guard: Guard = Guard.always,
        sb: u3 = 0,
    },
    depbar_le: struct {
        guard: Guard = Guard.always,
        sb: u3 = 0,
        count: u6 = 0,
    },
    ldg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        addr: Reg,
        offset: i24 = 0,
        width: MemWidth = .b32,
        strong_gpu: bool = false,
        desc: UniformReg = 4,
    },
    stg: struct {
        guard: Guard = Guard.always,
        addr: Reg,
        offset: i24 = 0,
        src: Reg,
        width: MemWidth = .b32,
        strong_gpu: bool = false,
        desc: UniformReg = 4,
    },
    lds: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        addr: Reg,
        offset: i24 = 0,
        width: MemWidth = .b32,
    },
    sts: struct {
        guard: Guard = Guard.always,
        addr: Reg,
        offset: i24 = 0,
        src: Reg,
        width: MemWidth = .b32,
    },
    atomg: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        addr: Reg,
        offset: i24 = 0,
        src: Reg,
        op: AtomicOp,
        ty: AtomicType,
        desc: UniformReg = 4,
    },
    atomg_cas: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        addr: Reg,
        offset: i24 = 0,
        expected: Reg,
        desired: Reg,
        is_64: bool = false,
    },
    redg: struct {
        guard: Guard = Guard.always,
        addr: Reg,
        offset: i24 = 0,
        src: Reg,
        op: AtomicOp,
        ty: AtomicType,
        desc: UniformReg = 4,
    },
    atoms: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        addr: Reg,
        offset: i24 = 0,
        src: Reg,
        op: AtomicOp,
        ty: SharedAtomicType,
    },
    atoms_cas: struct {
        guard: Guard = Guard.always,
        dst: Reg,
        addr: Reg,
        offset: i24 = 0,
        expected: Reg,
        desired: Reg,
        is_64: bool = false,
        spin: bool = false,
    },
    bar_sync: struct {
        guard: Guard = Guard.always,
        barrier_id: u4 = 0,
    },
    membar: struct {
        guard: Guard = Guard.always,
        scope: MembarScope = .sc_gpu,
    },
    cctl_ivall: struct {
        guard: Guard = Guard.always,
    },
    errbar: struct {
        guard: Guard = Guard.always,
    },
    warpsync_imm: struct {
        guard: Guard = Guard.always,
        mask: u32 = 0xffff_ffff,
    },
    warpsync_reg: struct {
        guard: Guard = Guard.always,
        mask: Reg,
    },
    shfl_reg_imm: struct {
        guard: Guard = Guard.always,
        mode: ShflMode,
        pred_dst: Pred = pt,
        dst: Reg,
        src: Reg,
        lane: Reg,
        clamp: u13,
    },
    shfl_imm_imm: struct {
        guard: Guard = Guard.always,
        mode: ShflMode,
        pred_dst: Pred = pt,
        dst: Reg,
        src: Reg,
        lane: u5,
        clamp: u13,
    },
    vote: struct {
        guard: Guard = Guard.always,
        mode: VoteMode,
        dst: Reg = rz,
        pred_dst: Pred = pt,
        pred_src: PredArg = PredArg.true_pred,
    },
};

fn baseLo(guard: Guard, opcode: u12, dst: u8, ra: u8, src2: u32) u64 {
    return @as(u64, opcode) |
        (@as(u64, guard.bits()) << 12) |
        (@as(u64, dst) << 16) |
        (@as(u64, ra) << 24) |
        (@as(u64, src2) << 32);
}

fn encodeBraWords(arch: Arch, guard: Guard, rel_bytes: i32) EncodeError!struct { lo: u64, hi_low: u64 } {
    if ((rel_bytes & 0xf) != 0) return error.InvalidOffset;
    const rel_u32: u32 = @bitCast(rel_bytes);
    const sign_ext_18: u64 = if (rel_bytes < 0) 0x3_ffff else 0;
    const hi_low: u64 = (0x7 << 23) | sign_ext_18;
    if (arch.isHopperOrLater()) {
        const rd: u8 = @truncate(rel_u32 >> 2);
        const hi_shifted: i32 = rel_bytes >> 10;
        const src2: u32 = @as(u32, @bitCast(hi_shifted)) << 2;
        return .{ .lo = baseLo(guard, 0x947, rd, 0, src2), .hi_low = hi_low };
    }
    return .{ .lo = baseLo(guard, 0x947, 0, 0, rel_u32), .hi_low = hi_low };
}

fn encodeBssyWords(arch: Arch, guard: Guard, bar: BarrierReg, rel_bytes: i32) EncodeError!struct { lo: u64, hi_low: u64 } {
    if ((rel_bytes & 0xf) != 0) return error.InvalidOffset;
    const rel_u32: u32 = @bitCast(rel_bytes);
    const sign_ext_18: u64 = if (!arch.isBlackwell() and rel_bytes < 0) 0x3_ffff else 0;
    return .{
        .lo = baseLo(guard, 0x945, bar, 0, rel_u32),
        .hi_low = (0x7 << 23) | sign_ext_18,
    };
}

fn encodeOffset24(offset: i24) u32 {
    return @as(u32, @as(u24, @bitCast(offset))) << 8;
}

fn encodeShfHi(rc: Reg, mode: ShfMode) u64 {
    const flags: u64 = switch (mode) {
        .l_u32 => 0x0000_0600,
        .l_u64_hi => 0x0001_0200,
        .r_u32_hi => 0x0001_1600,
        .r_s32_hi => 0x0001_1400,
        .r_u64 => 0x0000_1200,
        .r_s64 => 0x0000_1000,
    };
    return flags | @as(u64, rc);
}

fn encodeIsetpHi(
    pd0: Pred,
    pd1: Pred,
    cmp: IntCmp,
    signed: bool,
    bool_op: BoolOp,
    pc: PredArg,
    ex: ?PredArg,
) u64 {
    const ex_bit: u64 = if (ex != null) (@as(u64, 1) << 8) else 0;
    const ex_pred: u64 = @as(u64, (ex orelse PredArg.true_pred).bits()) << 4;
    return (@as(u64, pc.bits()) << 23) |
        (@as(u64, pd1) << 20) |
        (@as(u64, pd0) << 17) |
        (@as(u64, @backingInt(cmp)) << 12) |
        (@as(u64, @backingInt(bool_op)) << 10) |
        (@as(u64, @intFromBool(signed)) << 9) |
        ex_bit |
        ex_pred;
}

pub fn encode(inst: Inst, ctrl: Control) EncodeError!Encoded {
    return encodeArch(.sm_89, inst, ctrl);
}

pub fn encodeArch(arch: Arch, inst: Inst, ctrl: Control) EncodeError!Encoded {
    const ctrl_hi = try ctrl.toHiBits();
    return switch (inst) {
        .nop => |o| .{
            .lo = baseLo(o.guard, 0x918, 0, 0, 0),
            .hi = ctrl_hi,
        },
        .exit => |o| .{
            .lo = baseLo(o.guard, 0x94d, 0, 0, 0),
            .hi = ctrl_hi | (0x7 << 23),
        },
        .trap => |o| blk: {
            if (o.guard.pred != pt) return error.UnsupportedForm;
            break :blk .{
                .lo = baseLo(o.guard, 0x95c, 0, 0, 0x4),
                .hi = ctrl_hi | 0x0030_0000,
            };
        },
        .bra => |o| blk: {
            const b = try encodeBraWords(arch, o.guard, o.rel_bytes);
            break :blk .{ .lo = b.lo, .hi = ctrl_hi | b.hi_low };
        },
        .bssy => |o| blk: {
            const b = try encodeBssyWords(arch, o.guard, o.bar, o.rel_bytes);
            break :blk .{ .lo = b.lo, .hi = ctrl_hi | b.hi_low };
        },
        .bsync => |o| .{
            .lo = baseLo(o.guard, 0x941, o.bar, 0, 0),
            .hi = ctrl_hi | (0x7 << 23),
        },
        .mov_reg => |o| .{
            .lo = baseLo(o.guard, 0x202, o.dst, 0, o.src),
            .hi = ctrl_hi | 0x0000_0f00,
        },
        .mov_imm => |o| .{
            .lo = baseLo(o.guard, 0x802, o.dst, 0, o.imm),
            .hi = ctrl_hi | 0x0000_0f00,
        },
        .mov_cbank => |o| blk: {
            if (!arch.supportsCbankAlu()) return error.UnsupportedArchitecture;
            break :blk .{
                .lo = baseLo(o.guard, 0xa02, o.dst, 0, try o.cbank.encodeBits()),
                .hi = ctrl_hi | 0x0000_0f00,
            };
        },
        .ldc => |o| blk: {
            if (o.width == .b64) try types.checkPairReg(o.dst);
            break :blk .{
                .lo = baseLo(o.guard, 0xb82, o.dst, o.base, try o.cbank.encodeBits()),
                .hi = ctrl_hi | (@as(u64, @backingInt(o.width)) << 9),
            };
        },
        .uldc => |o| blk: {
            if (o.is_64) try types.checkUniformPair(o.dst);
            const width_bits: u64 = if (o.is_64) 0x0a00 else 0x0800;
            if (arch.isBlackwell()) {
                break :blk .{
                    .lo = baseLo(o.guard, 0x7ac, o.dst, rz, try o.cbank.encodeBitsLdcu()),
                    .hi = ctrl_hi | 0x0800_0000 | width_bits,
                };
            }
            break :blk .{
                .lo = baseLo(o.guard, 0xab9, o.dst, 0, try o.cbank.encodeBits()),
                .hi = ctrl_hi | width_bits,
            };
        },
        .s2r => |o| .{
            .lo = baseLo(o.guard, 0x919, o.dst, 0, 0),
            .hi = ctrl_hi | (@as(u64, @backingInt(o.sr)) << 8),
        },
        .cs2r => |o| blk: {
            if (o.is_64) {
                try types.checkPairReg(o.dst);
                if (o.sr != .clock_lo and o.sr != .globaltimer_lo) return error.UnsupportedForm;
            }
            const wide_bit: u64 = if (o.is_64) 0x0001_0000 else 0;
            break :blk .{
                .lo = baseLo(o.guard, 0x805, o.dst, 0, 0),
                .hi = ctrl_hi | wide_bit | (@as(u64, @backingInt(o.sr)) << 8),
            };
        },
        .iadd3_reg => |o| blk: {
            const neg_rb_bit: u64 = if (o.neg_rb) (@as(u64, 1) << 63) else 0;
            const hi_low: u64 = 0x07f1_e000 |
                (@as(u64, o.carry_out) << 17) |
                (@as(u64, @intFromBool(o.neg_ra)) << 8) |
                (@as(u64, @intFromBool(o.neg_rc)) << 11) |
                @as(u64, o.rc);
            break :blk .{
                .lo = baseLo(o.guard, 0x210, o.dst, o.ra, o.rb) | neg_rb_bit,
                .hi = ctrl_hi | hi_low,
            };
        },
        .iadd3_imm => |o| blk: {
            const hi_low: u64 = 0x07f1_e000 |
                (@as(u64, o.carry_out) << 17) |
                (@as(u64, @intFromBool(o.neg_ra)) << 8) |
                (@as(u64, @intFromBool(o.neg_rc)) << 11) |
                @as(u64, o.rc);
            break :blk .{
                .lo = baseLo(o.guard, 0x810, o.dst, o.ra, o.imm),
                .hi = ctrl_hi | hi_low,
            };
        },
        .iadd3_x_reg => |o| blk: {
            const neg_rb_bit: u64 = if (o.neg_rb) (@as(u64, 1) << 63) else 0;
            const hi_low: u64 = (@as(u64, o.carry_in.bits()) << 23) |
                (@as(u64, pt) << 20) |
                (@as(u64, o.carry_out) << 17) |
                0x0001_e400 |
                (@as(u64, @intFromBool(o.neg_ra)) << 8) |
                (@as(u64, @intFromBool(o.neg_rc)) << 11) |
                @as(u64, o.rc);
            break :blk .{
                .lo = baseLo(o.guard, 0x210, o.dst, o.ra, o.rb) | neg_rb_bit,
                .hi = ctrl_hi | hi_low,
            };
        },
        .iadd3_x_imm => |o| blk: {
            const hi_low: u64 = (@as(u64, o.carry_in.bits()) << 23) |
                (@as(u64, pt) << 20) |
                (@as(u64, o.carry_out) << 17) |
                0x0001_e400 |
                (@as(u64, @intFromBool(o.neg_ra)) << 8) |
                (@as(u64, @intFromBool(o.neg_rc)) << 11) |
                @as(u64, o.rc);
            break :blk .{
                .lo = baseLo(o.guard, 0x810, o.dst, o.ra, o.imm),
                .hi = ctrl_hi | hi_low,
            };
        },
        .imad_reg => |o| .{
            .lo = baseLo(o.guard, 0x224, o.dst, o.ra, o.rb),
            .hi = ctrl_hi | 0x078e_0000 | (@as(u64, @intFromBool(o.signed)) << 9) | @as(u64, o.rc),
        },
        .imad_imm => |o| .{
            .lo = baseLo(o.guard, 0x824, o.dst, o.ra, o.imm),
            .hi = ctrl_hi | 0x078e_0000 | (@as(u64, @intFromBool(o.signed)) << 9) | @as(u64, o.rc),
        },
        .imad_cbank => |o| blk: {
            if (!arch.supportsCbankAlu()) return error.UnsupportedArchitecture;
            break :blk .{
                .lo = baseLo(o.guard, 0xa24, o.dst, o.ra, try o.cbank.encodeBits()),
                .hi = ctrl_hi | 0x078e_0000 | (@as(u64, @intFromBool(o.signed)) << 9) | @as(u64, o.rc),
            };
        },
        .imad_wide_reg => |o| blk: {
            try types.checkPairReg(o.dst);
            try types.checkPairReg(o.rc);
            break :blk .{
                .lo = baseLo(o.guard, 0x225, o.dst, o.ra, o.rb),
                .hi = ctrl_hi | 0x078e_0000 | (@as(u64, @intFromBool(o.signed)) << 9) | @as(u64, o.rc),
            };
        },
        .imad_wide_imm => |o| blk: {
            try types.checkPairReg(o.dst);
            try types.checkPairReg(o.rc);
            break :blk .{
                .lo = baseLo(o.guard, 0x825, o.dst, o.ra, o.imm),
                .hi = ctrl_hi | 0x078e_0000 | (@as(u64, @intFromBool(o.signed)) << 9) | @as(u64, o.rc),
            };
        },
        .imad_wide_cbank => |o| blk: {
            if (!arch.supportsCbankAlu()) return error.UnsupportedArchitecture;
            try types.checkPairReg(o.dst);
            break :blk .{
                .lo = baseLo(o.guard, 0x625, o.dst, o.ra, try o.cbank.encodeBits()),
                .hi = ctrl_hi | 0x078e_0000 | (@as(u64, @intFromBool(o.signed)) << 9) | @as(u64, o.rb),
            };
        },
        .imad_hi_reg => |o| .{
            .lo = baseLo(o.guard, 0x227, o.dst, o.ra, o.rb),
            .hi = ctrl_hi | 0x078e_0000 | (@as(u64, @intFromBool(o.signed)) << 9) | @as(u64, o.rc),
        },
        .iabs => |o| .{
            .lo = baseLo(o.guard, 0x213, o.dst, 0, o.src),
            .hi = ctrl_hi,
        },
        .imnmx => |o| blk: {
            if (arch.isHopperOrLater()) {
                break :blk .{
                    .lo = baseLo(o.guard, 0x248, o.dst, o.ra, o.rb),
                    .hi = ctrl_hi |
                        (if (o.is_max) @as(u64, 0x07fe_0000) else @as(u64, 0x03fe_0000)) |
                        (@as(u64, @intFromBool(o.signed)) << 8),
                };
            }
            break :blk .{
                .lo = baseLo(o.guard, 0x217, o.dst, o.ra, o.rb),
                .hi = ctrl_hi |
                    (if (o.is_max) @as(u64, 0x0780_0000) else @as(u64, 0x0380_0000)) |
                    (@as(u64, @intFromBool(o.signed)) << 9),
            };
        },
        .lop3_reg => |o| .{
            .lo = baseLo(o.guard, 0x212, o.dst, o.ra, o.rb),
            .hi = ctrl_hi | 0x078e_0000 | (@as(u64, o.lut) << 8) | @as(u64, o.rc),
        },
        .lop3_imm => |o| .{
            .lo = baseLo(o.guard, 0x812, o.dst, o.ra, o.imm),
            .hi = ctrl_hi | 0x078e_0000 | (@as(u64, o.lut) << 8) | @as(u64, o.rc),
        },
        .shf_reg => |o| .{
            .lo = baseLo(o.guard, 0x219, o.dst, o.ra, o.shift),
            .hi = ctrl_hi | encodeShfHi(o.rc, o.mode),
        },
        .shf_imm => |o| .{
            .lo = baseLo(o.guard, 0x819, o.dst, o.ra, o.shift),
            .hi = ctrl_hi | encodeShfHi(o.rc, o.mode),
        },
        .popc => |o| .{
            .lo = baseLo(o.guard, 0x309, o.dst, 0, o.src),
            .hi = ctrl_hi,
        },
        .flo_u32 => |o| .{
            .lo = baseLo(o.guard, 0x300, o.dst, 0, o.src),
            .hi = ctrl_hi | 0x000e_0000,
        },
        .isetp_reg => |o| .{
            .lo = baseLo(o.guard, 0x20c, 0, o.ra, o.rb),
            .hi = ctrl_hi | encodeIsetpHi(o.pd0, o.pd1, o.cmp, o.signed, o.bool_op, o.pc, o.ex),
        },
        .isetp_imm => |o| .{
            .lo = baseLo(o.guard, 0x80c, 0, o.ra, o.imm),
            .hi = ctrl_hi | encodeIsetpHi(o.pd0, o.pd1, o.cmp, o.signed, o.bool_op, o.pc, o.ex),
        },
        .isetp_cbank => |o| blk: {
            if (!arch.supportsCbankAlu()) return error.UnsupportedArchitecture;
            break :blk .{
                .lo = baseLo(o.guard, 0xa0c, 0, o.ra, try o.cbank.encodeBits()),
                .hi = ctrl_hi | encodeIsetpHi(o.pd0, o.pd1, o.cmp, o.signed, o.bool_op, o.pc, o.ex),
            };
        },
        .plop3 => |o| blk: {
            const lut_hi: u64 = @as(u64, o.lut >> 3) << 8;
            const lut_lo: u64 = @as(u64, o.lut & 7);
            const hi_low: u64 = (@as(u64, o.pa.bits()) << 23) |
                (@as(u64, o.pd1) << 20) |
                (@as(u64, o.pd0) << 17) |
                (@as(u64, o.pb.bits()) << 13) |
                lut_hi |
                (@as(u64, o.pc.bits()) << 4) |
                lut_lo;
            break :blk .{
                .lo = baseLo(o.guard, 0x81c, 0, 0, 0),
                .hi = ctrl_hi | hi_low,
            };
        },
        .sel_reg => |o| .{
            .lo = baseLo(o.guard, 0x207, o.dst, o.ra, o.rb),
            .hi = ctrl_hi | (@as(u64, o.pred.bits()) << 23),
        },
        .sel_imm => |o| .{
            .lo = baseLo(o.guard, 0x807, o.dst, o.ra, o.imm),
            .hi = ctrl_hi | (@as(u64, o.pred.bits()) << 23),
        },
        .fadd_reg => |o| blk: {
            const mod_rb_lo: u64 = (@as(u64, @intFromBool(o.mod_rb.neg)) << 63) |
                (@as(u64, @intFromBool(o.mod_rb.abs)) << 62);
            const mod_ra_hi: u64 = (@as(u64, @intFromBool(o.mod_ra.neg)) << 8) |
                (@as(u64, @intFromBool(o.mod_ra.abs)) << 9);
            break :blk .{
                .lo = baseLo(o.guard, 0x221, o.dst, o.ra, o.rb) | mod_rb_lo,
                .hi = ctrl_hi | (@as(u64, @backingInt(o.round)) << 14) | mod_ra_hi,
            };
        },
        .fadd_imm => |o| blk: {
            const mod_ra_hi: u64 = (@as(u64, @intFromBool(o.mod_ra.neg)) << 8) |
                (@as(u64, @intFromBool(o.mod_ra.abs)) << 9);
            break :blk .{
                .lo = baseLo(o.guard, 0x421, o.dst, o.ra, o.imm_bits),
                .hi = ctrl_hi | (@as(u64, @backingInt(o.round)) << 14) | mod_ra_hi,
            };
        },
        .fmul_reg => |o| blk: {
            const mod_rb_lo: u64 = (@as(u64, @intFromBool(o.mod_rb.neg)) << 63) |
                (@as(u64, @intFromBool(o.mod_rb.abs)) << 62);
            const mod_ra_hi: u64 = (@as(u64, @intFromBool(o.mod_ra.neg)) << 8) |
                (@as(u64, @intFromBool(o.mod_ra.abs)) << 9);
            break :blk .{
                .lo = baseLo(o.guard, 0x220, o.dst, o.ra, o.rb) | mod_rb_lo,
                .hi = ctrl_hi | 0x0040_0000 | (@as(u64, @backingInt(o.round)) << 14) | mod_ra_hi,
            };
        },
        .fmul_imm => |o| blk: {
            const mod_ra_hi: u64 = (@as(u64, @intFromBool(o.mod_ra.neg)) << 8) |
                (@as(u64, @intFromBool(o.mod_ra.abs)) << 9);
            break :blk .{
                .lo = baseLo(o.guard, 0x820, o.dst, o.ra, o.imm_bits),
                .hi = ctrl_hi | 0x0040_0000 | (@as(u64, @backingInt(o.round)) << 14) | mod_ra_hi,
            };
        },
        .ffma_reg => |o| .{
            .lo = baseLo(o.guard, 0x223, o.dst, o.ra, o.rb),
            .hi = ctrl_hi | (@as(u64, @backingInt(o.round)) << 14) |
                (@as(u64, @intFromBool(o.neg_rc)) << 11) | @as(u64, o.rc),
        },
        .ffma_imm => |o| .{
            .lo = baseLo(o.guard, 0x823, o.dst, o.ra, o.imm_bits),
            .hi = ctrl_hi | (@as(u64, @backingInt(o.round)) << 14) |
                (@as(u64, @intFromBool(o.neg_rc)) << 11) | @as(u64, o.rc),
        },
        .fmnmx => |o| .{
            .lo = baseLo(o.guard, 0x209, o.dst, o.ra, o.rb),
            .hi = ctrl_hi | (if (o.is_max) @as(u64, 0x0780_0000) else @as(u64, 0x0380_0000)),
        },
        .fsel_reg => |o| .{
            .lo = baseLo(o.guard, 0x208, o.dst, o.ra, o.rb),
            .hi = ctrl_hi | (@as(u64, o.pred.bits()) << 23),
        },
        .fsel_imm => |o| .{
            .lo = baseLo(o.guard, 0x808, o.dst, o.ra, o.imm_bits),
            .hi = ctrl_hi | (@as(u64, o.pred.bits()) << 23),
        },
        .fsetp_reg => |o| blk: {
            const mod_rb_lo: u64 = (@as(u64, @intFromBool(o.mod_rb.neg)) << 63) |
                (@as(u64, @intFromBool(o.mod_rb.abs)) << 62);
            const mod_ra_hi: u64 = (@as(u64, @intFromBool(o.mod_ra.neg)) << 8) |
                (@as(u64, @intFromBool(o.mod_ra.abs)) << 9);
            const hi_low: u64 = (@as(u64, o.pc.bits()) << 23) |
                (@as(u64, o.pd1) << 20) |
                (@as(u64, o.pd0) << 17) |
                (@as(u64, @backingInt(o.cmp)) << 12) |
                (@as(u64, @backingInt(o.bool_op)) << 10) |
                mod_ra_hi;
            break :blk .{
                .lo = baseLo(o.guard, 0x20b, 0, o.ra, o.rb) | mod_rb_lo,
                .hi = ctrl_hi | hi_low,
            };
        },
        .fsetp_imm => |o| blk: {
            const mod_ra_hi: u64 = (@as(u64, @intFromBool(o.mod_ra.neg)) << 8) |
                (@as(u64, @intFromBool(o.mod_ra.abs)) << 9);
            const hi_low: u64 = (@as(u64, o.pc.bits()) << 23) |
                (@as(u64, o.pd1) << 20) |
                (@as(u64, o.pd0) << 17) |
                (@as(u64, @backingInt(o.cmp)) << 12) |
                (@as(u64, @backingInt(o.bool_op)) << 10) |
                mod_ra_hi;
            break :blk .{
                .lo = baseLo(o.guard, 0x80b, 0, o.ra, o.imm_bits),
                .hi = ctrl_hi | hi_low,
            };
        },
        .mufu => |o| .{
            .lo = baseLo(o.guard, 0x308, o.dst, 0, o.src),
            .hi = ctrl_hi | (@as(u64, @backingInt(o.op)) << 10),
        },
        .dadd => |o| blk: {
            try types.checkPairReg(o.dst);
            try types.checkPairReg(o.ra);
            try types.checkPairReg(o.rb);
            const hi_low: u64 = (@as(u64, @intFromBool(o.mod_ra.neg)) << 8) |
                (@as(u64, @intFromBool(o.mod_ra.abs)) << 9) |
                (@as(u64, @intFromBool(o.mod_rb.abs)) << 10) |
                (@as(u64, @intFromBool(o.mod_rb.neg)) << 11) |
                @as(u64, o.rb);
            break :blk .{
                .lo = baseLo(o.guard, 0x229, o.dst, o.ra, 0),
                .hi = ctrl_hi | hi_low,
            };
        },
        .dmul => |o| blk: {
            try types.checkPairReg(o.dst);
            try types.checkPairReg(o.ra);
            try types.checkPairReg(o.rb);
            const mod_rb_lo: u64 = (@as(u64, @intFromBool(o.mod_rb.neg)) << 63) |
                (@as(u64, @intFromBool(o.mod_rb.abs)) << 62);
            const mod_ra_hi: u64 = (@as(u64, @intFromBool(o.mod_ra.neg)) << 8) |
                (@as(u64, @intFromBool(o.mod_ra.abs)) << 9);
            break :blk .{
                .lo = baseLo(o.guard, 0x228, o.dst, o.ra, o.rb) | mod_rb_lo,
                .hi = ctrl_hi | mod_ra_hi,
            };
        },
        .dfma => |o| blk: {
            try types.checkPairReg(o.dst);
            try types.checkPairReg(o.ra);
            try types.checkPairReg(o.rb);
            try types.checkPairReg(o.rc);
            break :blk .{
                .lo = baseLo(o.guard, 0x22b, o.dst, o.ra, o.rb),
                .hi = ctrl_hi | (@as(u64, @intFromBool(o.neg_rc)) << 11) | @as(u64, o.rc),
            };
        },
        .dsetp => |o| blk: {
            try types.checkPairReg(o.ra);
            try types.checkPairReg(o.rb);
            const hi_low: u64 = (@as(u64, o.pc.bits()) << 23) |
                (@as(u64, o.pd1) << 20) |
                (@as(u64, o.pd0) << 17) |
                (@as(u64, @backingInt(o.cmp)) << 12) |
                (@as(u64, @backingInt(o.bool_op)) << 10);
            break :blk .{
                .lo = baseLo(o.guard, 0x22a, 0, o.ra, o.rb),
                .hi = ctrl_hi | hi_low,
            };
        },
        .i2fp_f32 => |o| .{
            .lo = baseLo(o.guard, if (arch == .sm_80) 0x306 else 0x245, o.dst, 0, o.src),
            .hi = ctrl_hi | (if (o.signed) @as(u64, 0x0020_1400) else @as(u64, 0x0020_1000)),
        },
        .i2f => |o| blk: {
            if (o.src_kind.is64()) try types.checkPairReg(o.src);
            if (o.dst_width == .f64) try types.checkPairReg(o.dst);
            const hi_low: u64 = switch (o.dst_width) {
                .f32 => switch (o.src_kind) {
                    .u64 => 0x0030_1000,
                    .s64 => 0x0030_1400,
                    .s32, .u32 => return error.UnsupportedForm,
                },
                .f64 => switch (o.src_kind) {
                    .u32 => 0x0020_1800,
                    .s32 => 0x0020_1c00,
                    .u64 => 0x0030_1800,
                    .s64 => 0x0030_1c00,
                },
            };
            break :blk .{
                .lo = baseLo(o.guard, 0x312, o.dst, 0, o.src),
                .hi = ctrl_hi | hi_low,
            };
        },
        .f2i => |o| blk: {
            if (o.src_width == .f64) try types.checkPairReg(o.src);
            if (o.dst_kind.is64()) try types.checkPairReg(o.dst);
            if (o.src_width == .f32 and !o.dst_kind.is64()) {
                const rnd: u64 = switch (o.round) {
                    .rn => 0x0020_3000,
                    .floor => 0x0020_7000,
                    .trunc => 0x0020_f000,
                };
                const sgn: u64 = if (o.dst_kind.isSigned()) 0x0100 else 0x0000;
                break :blk .{
                    .lo = baseLo(o.guard, 0x305, o.dst, 0, o.src),
                    .hi = ctrl_hi | rnd | sgn,
                };
            }
            if (o.round != .trunc) return error.UnsupportedForm;
            const hi_low: u64 = switch (o.src_width) {
                .f32 => switch (o.dst_kind) {
                    .u64 => 0x0020_d800,
                    .s64 => 0x0020_d900,
                    .s32, .u32 => unreachable,
                },
                .f64 => switch (o.dst_kind) {
                    .u32 => 0x0030_d000,
                    .s32 => 0x0030_d100,
                    .u64 => 0x0030_d800,
                    .s64 => 0x0030_d900,
                },
            };
            break :blk .{
                .lo = baseLo(o.guard, 0x311, o.dst, 0, o.src),
                .hi = ctrl_hi | hi_low,
            };
        },
        .f2f => |o| blk: {
            if (o.src_width == o.dst_width) return error.UnsupportedForm;
            if (o.src_width == .f64) try types.checkPairReg(o.src);
            if (o.dst_width == .f64) try types.checkPairReg(o.dst);
            const hi_low: u64 = if (o.dst_width == .f64) 0x0020_1800 else 0x0030_1000;
            break :blk .{
                .lo = baseLo(o.guard, 0x310, o.dst, 0, o.src),
                .hi = ctrl_hi | hi_low,
            };
        },
        .frnd => |o| blk: {
            if (o.width == .f64) {
                try types.checkPairReg(o.dst);
                try types.checkPairReg(o.src);
                const hi_low: u64 = switch (o.round) {
                    .rn => 0x0030_1800,
                    .floor => 0x0030_5800,
                    .trunc => 0x0030_d800,
                };
                break :blk .{
                    .lo = baseLo(o.guard, 0x313, o.dst, 0, o.src),
                    .hi = ctrl_hi | hi_low,
                };
            }
            const hi_low: u64 = switch (o.round) {
                .floor => 0x0020_5000,
                .trunc => 0x0020_d000,
                .rn => return error.UnsupportedForm,
            };
            break :blk .{
                .lo = baseLo(o.guard, 0x307, o.dst, 0, o.src),
                .hi = ctrl_hi | hi_low,
            };
        },
        .hadd2_f16_to_f32 => |o| .{
            .lo = baseLo(o.guard, 0x230, o.dst, rz, o.src) | (@as(u64, 1) << 61),
            .hi = ctrl_hi | 0x0000_4100,
        },
        .f2fp_f32_to_f16 => |o| .{
            .lo = baseLo(o.guard, 0x23e, o.dst, rz, o.src),
            .hi = ctrl_hi | 0x0000_00ff,
        },
        .f2fp_pack => |o| .{
            .lo = baseLo(o.guard, 0x23e, o.dst, o.hi_src, o.lo_src),
            .hi = ctrl_hi | (if (o.bf16) @as(u64, 0x0000_10ff) else @as(u64, 0x0000_00ff)),
        },
        .f2f_narrow => |o| blk: {
            const hi_low: u64 = switch (o.cvt) {
                .f32_to_f16 => 0x0020_0800,
                .f32_to_bf16 => 0x0020_2000,
                .f16_to_f32 => 0x0010_1000,
            };
            break :blk .{
                .lo = baseLo(o.guard, 0x304, o.dst, 0, o.src),
                .hi = ctrl_hi | hi_low,
            };
        },
        .hmma => |o| blk: {
            try types.checkQuadReg(o.ra);
            try types.checkPairReg(o.rb);
            if (o.mode.accRegCount() == 2) {
                try types.checkPairReg(o.dst);
                try types.checkPairReg(o.rc);
            } else {
                try types.checkQuadReg(o.dst);
                try types.checkQuadReg(o.rc);
            }
            const mode_bits: u64 = switch (o.mode) {
                .m16n8k16_f16 => 0x0000_0800,
                .m16n8k16_f32_f16 => 0x0000_1800,
                .m16n8k16_f32_bf16 => 0x0004_1800,
                .m16n8k8_f32_tf32 => 0x0008_1000,
            };
            break :blk .{
                .lo = baseLo(o.guard, 0x23c, o.dst, o.ra, o.rb),
                .hi = ctrl_hi | mode_bits | @as(u64, o.rc),
            };
        },
        .qmma => |o| blk: {
            if (!arch.supportsQmma16832()) return error.UnsupportedArchitecture;
            try types.checkQuadReg(o.ra);
            try types.checkPairReg(o.rb);
            if (o.mode.accRegCount() == 2) {
                try types.checkPairReg(o.dst);
                try types.checkPairReg(o.rc);
            } else {
                try types.checkQuadReg(o.dst);
                try types.checkQuadReg(o.rc);
            }
            break :blk .{
                .lo = baseLo(o.guard, 0x27a, o.dst, o.ra, o.rb),
                .hi = ctrl_hi | o.mode.modeBits() | @as(u64, o.rc),
            };
        },
        .ldl => |o| blk: {
            try types.checkMemReg(o.dst, o.width);
            const hi_low: u64 = 0x0010_0000 | (@as(u64, @backingInt(o.width)) << 9);
            break :blk .{
                .lo = baseLo(o.guard, 0x983, o.dst, o.addr, encodeOffset24(o.offset)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .stl => |o| blk: {
            if (!o.width.isStoreValid()) return error.UnsupportedForm;
            try types.checkMemReg(o.src, o.width);
            const hi_low: u64 = 0x0010_0000 | (@as(u64, @backingInt(o.width)) << 9);
            break :blk .{
                .lo = baseLo(o.guard, 0x387, 0, o.addr, encodeOffset24(o.offset) | @as(u32, o.src)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .ldgsts => |o| blk: {
            try types.checkPairReg(o.src_addr);
            try types.checkUniformPair(o.desc);
            if (o.bypass and o.width != .b128) return error.UnsupportedForm;
            const offsets: u32 = (@as(u32, @as(u20, @bitCast(o.dst_offset))) << 12) |
                @as(u32, @as(u12, @bitCast(o.src_offset)));
            const bypass_bit: u64 = if (o.bypass) 0 else 0x0002_0000;
            const hi_low: u64 = if (arch.isBlackwell())
                0x0b98_1000 | bypass_bit | (@as(u64, @backingInt(o.width)) << 10) | @as(u64, o.desc)
            else
                0x0b90_1040 | bypass_bit | (@as(u64, @backingInt(o.width.toMemWidth())) << 9) | @as(u64, o.desc);
            break :blk .{
                .lo = baseLo(o.guard, 0xfae, o.dst_addr, o.src_addr, offsets),
                .hi = ctrl_hi | hi_low,
            };
        },
        .ldgdepbar => |o| blk: {
            if (o.sb >= 6) return error.InvalidBarrier;
            break :blk .{
                .lo = baseLo(o.guard, 0x9af, 0, 0, 0),
                .hi = ctrl_hi,
            };
        },
        .depbar_le => |o| blk: {
            if (o.sb >= 6) return error.InvalidBarrier;
            const src2: u32 = 0x0000_8000 | (@as(u32, o.sb) << 12) | (@as(u32, o.count) << 6);
            break :blk .{
                .lo = baseLo(o.guard, 0x91a, 0, 0, src2),
                .hi = ctrl_hi,
            };
        },
        .ldg => |o| blk: {
            try types.checkPairReg(o.addr);
            try types.checkMemReg(o.dst, o.width);
            try types.checkUniformPair(o.desc);
            const scope_bits: u64 = if (o.strong_gpu) 0x0000_f000 else 0x0000_1000;
            const hi_low: u64 = 0x0c1e_0100 | scope_bits | (@as(u64, @backingInt(o.width)) << 9);
            break :blk .{
                .lo = baseLo(o.guard, 0x981, o.dst, o.addr, encodeOffset24(o.offset) | @as(u32, o.desc)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .stg => |o| blk: {
            if (!o.width.isStoreValid()) return error.UnsupportedForm;
            try types.checkPairReg(o.addr);
            try types.checkMemReg(o.src, o.width);
            try types.checkUniformPair(o.desc);
            const scope_bits: u64 = if (o.strong_gpu) 0x0000_f000 else 0x0000_1000;
            const hi_low: u64 = 0x0c10_0100 | scope_bits | (@as(u64, @backingInt(o.width)) << 9) | @as(u64, o.desc);
            break :blk .{
                .lo = baseLo(o.guard, 0x986, 0, o.addr, encodeOffset24(o.offset) | @as(u32, o.src)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .lds => |o| blk: {
            try types.checkMemReg(o.dst, o.width);
            const hi_low: u64 = @as(u64, @backingInt(o.width)) << 9;
            break :blk .{
                .lo = baseLo(o.guard, 0x984, o.dst, o.addr, encodeOffset24(o.offset)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .sts => |o| blk: {
            if (!o.width.isStoreValid()) return error.UnsupportedForm;
            try types.checkMemReg(o.src, o.width);
            const hi_low: u64 = @as(u64, @backingInt(o.width)) << 9;
            break :blk .{
                .lo = baseLo(o.guard, 0x388, 0, o.addr, encodeOffset24(o.offset) | @as(u32, o.src)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .atomg => |o| blk: {
            try types.checkPairReg(o.addr);
            try types.checkUniformPair(o.desc);
            if (o.ty == .f32_ftz_rn and o.op != .add) return error.UnsupportedForm;
            if (o.ty.is64()) {
                try types.checkPairReg(o.dst);
                try types.checkPairReg(o.src);
            }
            if (arch.isBlackwell()) {
                if (o.offset < -(1 << 22) or o.offset >= (1 << 22)) return error.InvalidOffset;
                const opcode: u12 = if (o.ty == .f32_ftz_rn) 0x9a3 else 0x9a8;
                const hi_low: u64 = if (o.ty == .f32_ftz_rn)
                    0x0c1e_f300 | @as(u64, o.desc)
                else
                    0x081e_f100 |
                        (@as(u64, @backingInt(o.op)) << 23) |
                        (@as(u64, @backingInt(o.ty)) << 9) |
                        @as(u64, o.desc);
                break :blk .{
                    .lo = (@as(u64, 1) << 63) | baseLo(o.guard, opcode, o.dst, o.addr, encodeOffset24(o.offset) | @as(u32, o.src)),
                    .hi = ctrl_hi | hi_low,
                };
            }
            if (arch == .sm_90 and o.ty == .f32_ftz_rn) {
                break :blk .{
                    .lo = baseLo(o.guard, 0x9a3, o.dst, o.addr, encodeOffset24(o.offset) | @as(u32, o.src)),
                    .hi = ctrl_hi | 0x081e_f3c0 | @as(u64, o.desc),
                };
            }
            const hi_low: u64 = 0x081e_e1c0 |
                (@as(u64, @backingInt(o.op)) << 23) |
                (@as(u64, @backingInt(o.ty)) << 9) |
                @as(u64, o.desc);
            break :blk .{
                .lo = baseLo(o.guard, 0x9a8, o.dst, o.addr, encodeOffset24(o.offset) | @as(u32, o.src)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .atomg_cas => |o| blk: {
            try types.checkPairReg(o.addr);
            if (o.is_64) {
                try types.checkPairReg(o.dst);
                try types.checkPairReg(o.expected);
                try types.checkPairReg(o.desired);
            }
            const type_bits: u64 = if (o.is_64) 0x0000_0400 else 0;
            const hi_low: u64 = 0x001e_e100 | type_bits | @as(u64, o.desired);
            break :blk .{
                .lo = baseLo(o.guard, 0x3a9, o.dst, o.addr, encodeOffset24(o.offset) | @as(u32, o.expected)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .redg => |o| blk: {
            if (o.op == .exch) return error.UnsupportedForm;
            if (o.ty == .f32_ftz_rn and o.op != .add) return error.UnsupportedForm;
            try types.checkPairReg(o.addr);
            try types.checkUniformPair(o.desc);
            if (o.ty.is64()) try types.checkPairReg(o.src);
            if (arch.isBlackwell()) {
                const opcode: u12 = if (o.ty == .f32_ftz_rn) 0x9a6 else 0x98e;
                const hi_low: u64 = if (o.ty == .f32_ftz_rn)
                    0x0c12_f300 | @as(u64, o.desc)
                else
                    0x0c12_e100 |
                        (@as(u64, @backingInt(o.op)) << 23) |
                        (@as(u64, @backingInt(o.ty)) << 9) |
                        @as(u64, o.desc);
                break :blk .{
                    .lo = baseLo(o.guard, opcode, 0, o.addr, encodeOffset24(o.offset) | @as(u32, o.src)),
                    .hi = ctrl_hi | hi_low,
                };
            }
            if (arch == .sm_90 and o.ty == .f32_ftz_rn) {
                break :blk .{
                    .lo = baseLo(o.guard, 0x9a6, 0, o.addr, encodeOffset24(o.offset) | @as(u32, o.src)),
                    .hi = ctrl_hi | 0x0c10_f380 | @as(u64, o.desc),
                };
            }
            const hi_low: u64 = 0x0c10_e180 |
                (@as(u64, @backingInt(o.op)) << 23) |
                (@as(u64, @backingInt(o.ty)) << 9) |
                @as(u64, o.desc);
            break :blk .{
                .lo = baseLo(o.guard, 0x98e, 0, o.addr, encodeOffset24(o.offset) | @as(u32, o.src)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .atoms => |o| blk: {
            if (o.ty.is64()) {
                if (o.op != .exch) return error.UnsupportedForm;
                try types.checkPairReg(o.dst);
                try types.checkPairReg(o.src);
            }
            const hi_low: u64 = (@as(u64, @backingInt(o.op)) << 23) |
                (@as(u64, @backingInt(o.ty)) << 9);
            break :blk .{
                .lo = baseLo(o.guard, 0x38c, o.dst, o.addr, encodeOffset24(o.offset) | @as(u32, o.src)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .atoms_cas => |o| blk: {
            if (o.is_64) {
                try types.checkPairReg(o.dst);
                try types.checkPairReg(o.expected);
                try types.checkPairReg(o.desired);
            }
            const hi_low: u64 = (if (o.spin) @as(u64, 0x0180_0000) else 0) |
                (if (o.is_64) @as(u64, 0x0000_0400) else 0) |
                @as(u64, o.desired);
            break :blk .{
                .lo = baseLo(o.guard, 0x38d, o.dst, o.addr, encodeOffset24(o.offset) | @as(u32, o.expected)),
                .hi = ctrl_hi | hi_low,
            };
        },
        .bar_sync => |o| .{
            .lo = baseLo(o.guard, 0xb1d, 0, 0, @as(u32, o.barrier_id) << 22),
            .hi = ctrl_hi | 0x0001_0000,
        },
        .membar => |o| .{
            .lo = baseLo(o.guard, 0x992, 0, 0, 0),
            .hi = ctrl_hi | (@as(u64, @backingInt(o.scope)) << 12),
        },
        .cctl_ivall => |o| .{
            .lo = baseLo(o.guard, 0x98f, 0, rz, 0),
            .hi = ctrl_hi | 0x0200_0000,
        },
        .errbar => |o| .{
            .lo = baseLo(o.guard, 0x9ab, 0, 0, 0),
            .hi = ctrl_hi,
        },
        .warpsync_imm => |o| .{
            .lo = baseLo(o.guard, 0x948, 0, 0, o.mask),
            .hi = ctrl_hi | (0x7 << 23),
        },
        .warpsync_reg => |o| .{
            .lo = if (arch.isHopperOrLater())
                baseLo(o.guard, 0x348, 0, o.mask, 0)
            else
                baseLo(o.guard, 0x348, 0, 0, o.mask),
            .hi = ctrl_hi | (0x7 << 23),
        },
        .shfl_reg_imm => |o| blk: {
            const src2: u32 = (@as(u32, @backingInt(o.mode)) << 26) |
                (@as(u32, o.clamp) << 8) |
                @as(u32, o.lane);
            break :blk .{
                .lo = baseLo(o.guard, 0x589, o.dst, o.src, src2),
                .hi = ctrl_hi | (@as(u64, o.pred_dst) << 17),
            };
        },
        .shfl_imm_imm => |o| blk: {
            const src2: u32 = (@as(u32, @backingInt(o.mode)) << 26) |
                (@as(u32, o.lane) << 21) |
                (@as(u32, o.clamp) << 8);
            break :blk .{
                .lo = baseLo(o.guard, 0xf89, o.dst, o.src, src2),
                .hi = ctrl_hi | (@as(u64, o.pred_dst) << 17),
            };
        },
        .vote => |o| .{
            .lo = baseLo(o.guard, 0x806, o.dst, 0, 0),
            .hi = ctrl_hi |
                (@as(u64, o.pred_src.bits()) << 23) |
                (@as(u64, o.pred_dst) << 17) |
                (@as(u64, @backingInt(o.mode)) << 8),
        },
    };
}

pub fn patchBranchOffset(encoded: *Encoded, rel_bytes: i32) EncodeError!void {
    return patchBranchOffsetArch(.sm_89, encoded, rel_bytes);
}

pub fn patchBranchOffsetArch(arch: Arch, encoded: *Encoded, rel_bytes: i32) EncodeError!void {
    if ((rel_bytes & 0xf) != 0) return error.InvalidOffset;
    const op: u12 = @truncate(encoded.lo);
    const rel_u32: u32 = @bitCast(rel_bytes);
    if (op == 0x947 and arch.isHopperOrLater()) {
        const rd: u8 = @truncate(rel_u32 >> 2);
        const hi_shifted: i32 = rel_bytes >> 10;
        const src2: u32 = @as(u32, @bitCast(hi_shifted)) << 2;
        const sign_ext_18: u64 = if (rel_bytes < 0) 0x3_ffff else 0;
        encoded.lo = (encoded.lo & 0x0000_0000_ff00_ffff) | (@as(u64, rd) << 16) | (@as(u64, src2) << 32);
        encoded.hi = (encoded.hi & ~@as(u64, 0x3_ffff)) | sign_ext_18;
        return;
    }
    const sign_ext_18: u64 = if ((op == 0x945 and arch.isBlackwell()) or rel_bytes >= 0) 0 else 0x3_ffff;
    encoded.lo = (encoded.lo & 0x0000_0000_ffff_ffff) | (@as(u64, rel_u32) << 32);
    encoded.hi = (encoded.hi & ~@as(u64, 0x3_ffff)) | sign_ext_18;
}

pub fn appendSectionTail(
    allocator: std.mem.Allocator,
    out: *std.ArrayListUnmanaged(Encoded),
) std.mem.Allocator.Error!void {
    return appendSectionTailArch(.sm_89, allocator, out);
}

pub fn appendSectionTailArch(
    arch: Arch,
    allocator: std.mem.Allocator,
    out: *std.ArrayListUnmanaged(Encoded),
) std.mem.Allocator.Error!void {
    const self_branch = encodeArch(arch, .{ .bra = .{ .rel_bytes = -16 } }, Control.default_nop) catch unreachable;
    const nop = encodeArch(arch, .{ .nop = .{} }, Control.default_nop) catch unreachable;
    try out.append(allocator, self_branch);
    try out.append(allocator, nop);
    while ((out.items.len % 8) != 0) {
        try out.append(allocator, nop);
    }
}

pub const BarrierClass = enum {
    fixed,
    var_write_read,
    var_read_only,
};

pub const RegList = struct {
    items: [16]Reg = @splat(rz),
    len: u8 = 0,

    pub fn add(self: *RegList, reg: Reg) void {
        if (reg == rz) return;
        for (self.items[0..self.len]) |existing| {
            if (existing == reg) return;
        }
        self.items[self.len] = reg;
        self.len += 1;
    }

    pub fn addPair(self: *RegList, reg: Reg) void {
        if (reg == rz) return;
        self.add(reg);
        if (reg < 254) self.add(reg + 1);
    }

    pub fn addQuad(self: *RegList, reg: Reg) void {
        if (reg == rz) return;
        var i: u8 = 0;
        while (i < 4) : (i += 1) {
            if (@as(u16, reg) + i < 255) self.add(reg + i);
        }
    }

    pub fn addWidth(self: *RegList, reg: Reg, width: MemWidth) void {
        if (reg == rz) return;
        const count = width.regCount();
        var i: u8 = 0;
        while (i < count) : (i += 1) {
            if (@as(u16, reg) + i < 255) self.add(reg + i);
        }
    }

    pub fn slice(self: *const RegList) []const Reg {
        return self.items[0..self.len];
    }
};

pub const PredList = struct {
    items: [4]Pred = @splat(pt),
    len: u8 = 0,

    pub fn add(self: *PredList, pred: Pred) void {
        if (pred == pt) return;
        for (self.items[0..self.len]) |existing| {
            if (existing == pred) return;
        }
        self.items[self.len] = pred;
        self.len += 1;
    }

    pub fn slice(self: *const PredList) []const Pred {
        return self.items[0..self.len];
    }
};

pub const UniformList = struct {
    items: [4]UniformReg = @splat(urz),
    len: u8 = 0,

    pub fn add(self: *UniformList, reg: UniformReg) void {
        if (reg == urz) return;
        for (self.items[0..self.len]) |existing| {
            if (existing == reg) return;
        }
        self.items[self.len] = reg;
        self.len += 1;
    }

    pub fn addPair(self: *UniformList, reg: UniformReg) void {
        if (reg == urz) return;
        self.add(reg);
        if (reg < 62) self.add(reg + 1);
    }

    pub fn slice(self: *const UniformList) []const UniformReg {
        return self.items[0..self.len];
    }
};

pub const Effects = struct {
    read_regs: RegList = .{},
    write_regs: RegList = .{},
    read_preds: PredList = .{},
    write_preds: PredList = .{},
    read_uniforms: UniformList = .{},
    write_uniforms: UniformList = .{},
    barrier_class: BarrierClass = .fixed,
    fixed_latency: u8 = 5,
    war_latency: u8 = 0,
    drains_all: bool = false,
    terminates_block: bool = false,
    is_exit: bool = false,
    barrier_id_used: ?u4 = null,
    async_commit_sb: ?u3 = null,
    async_wait_sb: ?u3 = null,
    guard_pred: ?Pred = null,
};

pub fn effects(inst: Inst) Effects {
    return effectsArch(.sm_89, inst);
}

pub fn effectsArch(arch: Arch, inst: Inst) Effects {
    var e: Effects = .{};
    switch (inst) {
        inline else => |o| {
            if (o.guard.pred != pt) e.guard_pred = o.guard.pred;
        },
    }
    switch (inst) {
        .nop => |o| {
            e.read_preds.add(o.guard.pred);
            e.fixed_latency = 1;
        },
        .exit => |o| {
            e.read_preds.add(o.guard.pred);
            e.drains_all = true;
            e.terminates_block = o.guard.pred == pt;
            e.is_exit = true;
            e.fixed_latency = 5;
        },
        .trap => |o| {
            e.read_preds.add(o.guard.pred);
            e.drains_all = true;
            e.terminates_block = o.guard.pred == pt;
            e.fixed_latency = 5;
        },
        .bra => |o| {
            e.read_preds.add(o.guard.pred);
            e.drains_all = true;
            e.terminates_block = o.guard.pred == pt;
            e.fixed_latency = 5;
        },
        .bssy => |o| {
            e.read_preds.add(o.guard.pred);
            e.fixed_latency = 2;
        },
        .bsync => |o| {
            e.read_preds.add(o.guard.pred);
            e.drains_all = true;
            e.fixed_latency = 5;
        },
        .mov_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .mov_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .mov_cbank => |o| {
            e.read_preds.add(o.guard.pred);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .ldc => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.base);
            if (o.width == .b64) e.write_regs.addPair(o.dst) else e.write_regs.add(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .uldc => |o| {
            e.read_preds.add(o.guard.pred);
            if (o.is_64) e.write_uniforms.addPair(o.dst) else e.write_uniforms.add(o.dst);
            if (arch.isBlackwell()) {
                e.barrier_class = .var_write_read;
                e.fixed_latency = 2;
            } else {
                e.fixed_latency = 12;
            }
        },
        .s2r => |o| {
            e.read_preds.add(o.guard.pred);
            e.write_regs.add(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .cs2r => |o| {
            e.read_preds.add(o.guard.pred);
            if (o.is_64) e.write_regs.addPair(o.dst) else e.write_regs.add(o.dst);
            e.fixed_latency = 8;
        },
        .iadd3_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.write_preds.add(o.carry_out);
            e.fixed_latency = 6;
        },
        .iadd3_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.write_preds.add(o.carry_out);
            e.fixed_latency = 6;
        },
        .iadd3_x_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.carry_in.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.write_preds.add(o.carry_out);
            e.fixed_latency = 6;
        },
        .iadd3_x_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.carry_in.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.write_preds.add(o.carry_out);
            e.fixed_latency = 6;
        },
        .imad_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .imad_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .imad_cbank => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .imad_wide_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.read_regs.addPair(o.rc);
            e.write_regs.addPair(o.dst);
            e.fixed_latency = 8;
        },
        .imad_wide_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.addPair(o.rc);
            e.write_regs.addPair(o.dst);
            e.fixed_latency = 8;
        },
        .imad_wide_cbank => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.write_regs.addPair(o.dst);
            e.fixed_latency = 8;
        },
        .imad_hi_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.fixed_latency = 8;
        },
        .iabs => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .imnmx => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .lop3_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .lop3_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .shf_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.shift);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .shf_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .popc => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.write_regs.add(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .flo_u32 => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.write_regs.add(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .isetp_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pc.pred);
            if (o.ex) |ex| e.read_preds.add(ex.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.write_preds.add(o.pd0);
            e.write_preds.add(o.pd1);
            e.fixed_latency = 6;
        },
        .isetp_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pc.pred);
            if (o.ex) |ex| e.read_preds.add(ex.pred);
            e.read_regs.add(o.ra);
            e.write_preds.add(o.pd0);
            e.write_preds.add(o.pd1);
            e.fixed_latency = 6;
        },
        .isetp_cbank => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pc.pred);
            if (o.ex) |ex| e.read_preds.add(ex.pred);
            e.read_regs.add(o.ra);
            e.write_preds.add(o.pd0);
            e.write_preds.add(o.pd1);
            e.fixed_latency = 6;
        },
        .plop3 => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pa.pred);
            e.read_preds.add(o.pb.pred);
            e.read_preds.add(o.pc.pred);
            e.write_preds.add(o.pd0);
            e.write_preds.add(o.pd1);
            e.fixed_latency = 6;
        },
        .sel_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pred.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .sel_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pred.pred);
            e.read_regs.add(o.ra);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .fadd_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .fadd_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .fmul_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .fmul_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .ffma_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .ffma_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rc);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .fmnmx => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .fsel_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pred.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .fsel_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pred.pred);
            e.read_regs.add(o.ra);
            e.write_regs.add(o.dst);
            e.fixed_latency = 6;
        },
        .fsetp_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pc.pred);
            e.read_regs.add(o.ra);
            e.read_regs.add(o.rb);
            e.write_preds.add(o.pd0);
            e.write_preds.add(o.pd1);
            e.fixed_latency = 6;
        },
        .fsetp_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pc.pred);
            e.read_regs.add(o.ra);
            e.write_preds.add(o.pd0);
            e.write_preds.add(o.pd1);
            e.fixed_latency = 6;
        },
        .mufu => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.write_regs.add(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .dadd => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.addPair(o.ra);
            e.read_regs.addPair(o.rb);
            e.write_regs.addPair(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .dmul => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.addPair(o.ra);
            e.read_regs.addPair(o.rb);
            e.write_regs.addPair(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .dfma => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.addPair(o.ra);
            e.read_regs.addPair(o.rb);
            e.read_regs.addPair(o.rc);
            e.write_regs.addPair(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .dsetp => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pc.pred);
            e.read_regs.addPair(o.ra);
            e.read_regs.addPair(o.rb);
            e.write_preds.add(o.pd0);
            e.write_preds.add(o.pd1);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .i2fp_f32 => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.write_regs.add(o.dst);
            if (arch == .sm_80) {
                e.barrier_class = .var_write_read;
                e.fixed_latency = 2;
            } else {
                e.fixed_latency = 8;
            }
        },
        .i2f => |o| {
            e.read_preds.add(o.guard.pred);
            if (o.src_kind.is64()) e.read_regs.addPair(o.src) else e.read_regs.add(o.src);
            if (o.dst_width == .f64) e.write_regs.addPair(o.dst) else e.write_regs.add(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .f2i => |o| {
            e.read_preds.add(o.guard.pred);
            if (o.src_width == .f64) e.read_regs.addPair(o.src) else e.read_regs.add(o.src);
            if (o.dst_kind.is64()) e.write_regs.addPair(o.dst) else e.write_regs.add(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .f2f => |o| {
            e.read_preds.add(o.guard.pred);
            if (o.src_width == .f64) e.read_regs.addPair(o.src) else e.read_regs.add(o.src);
            if (o.dst_width == .f64) e.write_regs.addPair(o.dst) else e.write_regs.add(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .frnd => |o| {
            e.read_preds.add(o.guard.pred);
            if (o.width == .f64) {
                e.read_regs.addPair(o.src);
                e.write_regs.addPair(o.dst);
            } else {
                e.read_regs.add(o.src);
                e.write_regs.add(o.dst);
            }
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .hadd2_f16_to_f32 => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.write_regs.add(o.dst);
            e.fixed_latency = 8;
        },
        .f2fp_f32_to_f16 => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.write_regs.add(o.dst);
            e.fixed_latency = 8;
        },
        .f2fp_pack => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.hi_src);
            e.read_regs.add(o.lo_src);
            e.write_regs.add(o.dst);
            e.fixed_latency = 8;
        },
        .f2f_narrow => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.write_regs.add(o.dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .hmma => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.addQuad(o.ra);
            e.read_regs.addPair(o.rb);
            if (o.mode.accRegCount() == 2) {
                e.read_regs.addPair(o.rc);
                e.write_regs.addPair(o.dst);
            } else {
                e.read_regs.addQuad(o.rc);
                e.write_regs.addQuad(o.dst);
            }
            e.barrier_class = .fixed;
            e.fixed_latency = if (arch == .sm_120) 30 else 24;
            e.war_latency = 8;
        },
        .qmma => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.addQuad(o.ra);
            e.read_regs.addPair(o.rb);
            if (o.mode.accRegCount() == 2) {
                e.read_regs.addPair(o.rc);
                e.write_regs.addPair(o.dst);
            } else {
                e.read_regs.addQuad(o.rc);
                e.write_regs.addQuad(o.dst);
            }
            e.barrier_class = .fixed;
            e.fixed_latency = if (arch == .sm_120) 30 else 24;
            e.war_latency = 8;
        },
        .ldl => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.addr);
            e.write_regs.addWidth(o.dst, o.width);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .stl => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.addr);
            e.read_regs.addWidth(o.src, o.width);
            e.barrier_class = .var_read_only;
            e.fixed_latency = 2;
        },
        .ldgsts => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.dst_addr);
            e.read_regs.addPair(o.src_addr);
            e.read_uniforms.addPair(o.desc);
            e.barrier_class = .var_read_only;
            e.fixed_latency = 2;
        },
        .ldgdepbar => |o| {
            e.read_preds.add(o.guard.pred);
            e.async_commit_sb = o.sb;
            e.fixed_latency = 2;
        },
        .depbar_le => |o| {
            e.read_preds.add(o.guard.pred);
            e.async_wait_sb = o.sb;
            e.fixed_latency = 4;
        },
        .ldg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.addPair(o.addr);
            e.read_uniforms.addPair(o.desc);
            e.write_regs.addWidth(o.dst, o.width);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .stg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.addPair(o.addr);
            e.read_regs.addWidth(o.src, o.width);
            e.read_uniforms.addPair(o.desc);
            e.barrier_class = .var_read_only;
            e.fixed_latency = 2;
        },
        .lds => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.addr);
            e.write_regs.addWidth(o.dst, o.width);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .sts => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.addr);
            e.read_regs.addWidth(o.src, o.width);
            e.barrier_class = .var_read_only;
            e.fixed_latency = 2;
        },
        .atomg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.addPair(o.addr);
            e.read_uniforms.addPair(o.desc);
            if (o.ty.is64()) {
                e.read_regs.addPair(o.src);
                e.write_regs.addPair(o.dst);
            } else {
                e.read_regs.add(o.src);
                e.write_regs.add(o.dst);
            }
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .atomg_cas => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.addPair(o.addr);
            if (o.is_64) {
                e.read_regs.addPair(o.expected);
                e.read_regs.addPair(o.desired);
                e.write_regs.addPair(o.dst);
            } else {
                e.read_regs.add(o.expected);
                e.read_regs.add(o.desired);
                e.write_regs.add(o.dst);
            }
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .redg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.addPair(o.addr);
            e.read_uniforms.addPair(o.desc);
            if (o.ty.is64()) e.read_regs.addPair(o.src) else e.read_regs.add(o.src);
            e.barrier_class = .var_read_only;
            e.fixed_latency = 2;
        },
        .atoms => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.addr);
            if (o.ty.is64()) {
                e.read_regs.addPair(o.src);
                e.write_regs.addPair(o.dst);
            } else {
                e.read_regs.add(o.src);
                e.write_regs.add(o.dst);
            }
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .atoms_cas => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.addr);
            if (o.is_64) {
                e.read_regs.addPair(o.expected);
                e.read_regs.addPair(o.desired);
                e.write_regs.addPair(o.dst);
            } else {
                e.read_regs.add(o.expected);
                e.read_regs.add(o.desired);
                e.write_regs.add(o.dst);
            }
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .bar_sync => |o| {
            e.read_preds.add(o.guard.pred);
            e.drains_all = true;
            e.barrier_id_used = o.barrier_id;
            e.fixed_latency = 6;
        },
        .membar => |o| {
            e.read_preds.add(o.guard.pred);
            e.drains_all = true;
            e.fixed_latency = 6;
        },
        .cctl_ivall => |o| {
            e.read_preds.add(o.guard.pred);
            e.drains_all = true;
            e.fixed_latency = 5;
        },
        .errbar => |o| {
            e.read_preds.add(o.guard.pred);
            e.drains_all = true;
            e.fixed_latency = 1;
        },
        .warpsync_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.drains_all = true;
            e.fixed_latency = 5;
        },
        .warpsync_reg => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.mask);
            e.drains_all = true;
            e.fixed_latency = 5;
        },
        .shfl_reg_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.read_regs.add(o.lane);
            e.write_regs.add(o.dst);
            e.write_preds.add(o.pred_dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .shfl_imm_imm => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_regs.add(o.src);
            e.write_regs.add(o.dst);
            e.write_preds.add(o.pred_dst);
            e.barrier_class = .var_write_read;
            e.fixed_latency = 2;
        },
        .vote => |o| {
            e.read_preds.add(o.guard.pred);
            e.read_preds.add(o.pred_src.pred);
            e.write_regs.add(o.dst);
            e.write_preds.add(o.pred_dst);
            e.fixed_latency = 8;
        },
    }
    return e;
}
