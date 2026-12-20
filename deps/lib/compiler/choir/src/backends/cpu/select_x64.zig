const std = @import("std");
pub const x64 = @import("x64.zig");
const convention = @import("convention.zig");
const ops = @import("x64_ops.zig");

const low = @import("low");
const abi = low.abi;
const mcfg = @import("mcfg");
const select = @import("select");
const Builder = mcfg.Builder;
const Succ = mcfg.function.Succ;
const Pat = select.Pat;
const any = select.any;
const konst = select.konst;
const slot = select.slot;
const node = select.node;
const exactly = select.exactly;

pub const Op = x64.Op;
pub const pack = x64.pack;
pub const target = &x64.target;

const Rule = select.Rule(Op);

const outer = @This();

pub const Ops = struct {
    pub const Op = x64.Op;
    pub const pack = x64.pack;

    pub fn params(comptime op: x64.Op) []const select.Fit {
        comptime {
            const widths = ops.params(op);
            var out: [widths.len]select.Fit = undefined;
            for (widths, &out) |p, *fit| fit.* = .{ .bits = p.bits, .signed = p.signed };
            const final = out;
            return &final;
        }
    }

    pub fn zero(comptime op: x64.Op) ?ops.Described {
        return ops.zero(op);
    }

    pub fn flags(op: x64.Op) mcfg.function.Flags {
        return if (op == .copy) .none else x64.describe(op).flags;
    }

    pub fn operandCount(comptime op: x64.Op) usize {
        comptime {
            if (op == .copy) return 2;
            return x64.describe(op).operands.len;
        }
    }

    pub fn class(t: low.Type) ?u8 {
        return switch (t) {
            .i1, .i8, .i16, .i32, .i64, .ptr => x64.gpr,
            .f32, .f64 => x64.xmm,
            else => if (t.isVector()) x64.xmm else null,
        };
    }

    pub fn condition(cond: low.op.IntCond) i64 {
        const c: x64.Condition = switch (cond) {
            .eq => .e,
            .ne => .ne,
            .slt => .l,
            .sle => .le,
            .sgt => .g,
            .sge => .ge,
            .ult => .b,
            .ule => .be,
            .ugt => .a,
            .uge => .ae,
        };
        return @backingInt(c);
    }

    pub fn zeroCondition(cond: low.op.IntCond) ?i64 {
        const c: x64.Condition = switch (cond) {
            .eq => .e,
            .ne => .ne,
            .slt => .s,
            .sge => .ns,
            else => return null,
        };
        return @backingInt(c);
    }

    pub fn inst(b: *Builder, block: u32, op: x64.Op, vregs: []const u32, imm: i64) select.Error!void {
        if (op == .copy) {
            if (b.vreg_classes.items[vregs[0]] != b.vreg_classes.items[vregs[1]]) return error.Unsupported;
            return x64.copy(b, block, vregs[0], vregs[1]);
        }
        for (x64.describe(op).operands, vregs) |slot_, v| if (slot_.class != b.vreg_classes.items[v]) return error.Unsupported;
        return x64.inst(b, block, op, vregs, imm);
    }

    pub fn terminate(b: *Builder, block: u32, op: x64.Op, vregs: []const u32, imm: i64, succs: []const Succ) select.Error!void {
        for (x64.describe(op).operands, vregs) |slot_, v| if (slot_.class != b.vreg_classes.items[v]) return error.Unsupported;
        return x64.terminate(b, block, op, vregs, imm, succs);
    }

    pub fn jump(b: *Builder, block: u32, succ: Succ) select.Error!void {
        return x64.terminate(b, block, .jump, &.{}, 0, &.{succ});
    }
};

pub fn Binding(comptime platform: *const abi.Target) type {
    return BindingProfile(platform, .x86_64_v2);
}

pub fn BindingProfile(comptime platform: *const abi.Target, comptime profile: x64.Profile) type {
    const hooks = convention.Hooks(MachineProfile(platform, profile));
    return struct {
        pub const frame_align_log2 = platform.data.stack_align_log2;
        pub const Op = Ops.Op;
        pub const pack = Ops.pack;
        pub const params = Ops.params;
        pub const operandCount = Ops.operandCount;
        pub const zero = Ops.zero;
        pub const flags = Ops.flags;
        pub const class = if (profile == .x86_64_v4) classV4 else Ops.class;
        pub const condition = Ops.condition;
        pub const zeroCondition = Ops.zeroCondition;
        pub const inst = Ops.inst;
        pub const terminate = Ops.terminate;
        pub const jump = Ops.jump;
        pub const State = hooks.State;
        pub const begin = hooks.begin;
        pub const entry = hooks.entry;
        pub const ret = hooks.ret;
        pub const call = hooks.call;
        pub const intrinsic = hooks.intrinsic;
        pub const canTailCall = hooks.canTailCall;
        pub const tailCall = hooks.tailCall;
        pub const tlsIntrinsic = hooks.tlsIntrinsic;

        pub fn pinnedRead(b: *Builder, block: u32, dst: u32) select.Error!void {
            if (b.vreg_classes.items[dst] != x64.gpr) return error.Unsupported;
            return x64.inst(b, block, .pinned_read, &.{dst}, 0);
        }

        pub fn pinnedLoad(b: *Builder, block: u32, dst: u32, size: u8, disp: i32) select.Error!void {
            if (b.vreg_classes.items[dst] != x64.gpr) return error.Unsupported;
            const op: x64.Op = switch (size) {
                1 => .pinned_load_1,
                2 => .pinned_load_2,
                4 => .pinned_load_4,
                8 => .pinned_load_8,
                else => return error.Unsupported,
            };
            return x64.inst(b, block, op, &.{dst}, x64.pack(op, &.{disp}));
        }

        pub fn pinnedCmpSp(b: *Builder, block: u32, disp: i32, cond: low.op.IntCond, succs: []const Succ) select.Error!void {
            return x64.terminate(b, block, .pinned_cmp_sp_jcc, &.{}, x64.pack(.pinned_cmp_sp_jcc, &.{ Ops.condition(cond), disp }), succs);
        }

        pub fn jumpTable(b: *Builder, block: u32, index: u32, succs: []const Succ) select.Error!void {
            if (b.vreg_classes.items[index] != x64.gpr) return error.Unsupported;
            return x64.terminate(b, block, .jump_table, &.{index}, @intCast(succs.len - 1), succs);
        }

        pub fn branch3(b: *Builder, block: u32, lhs: u32, threshold: i32, succs: []const Succ) select.Error!void {
            if (b.vreg_classes.items[lhs] != x64.gpr) return error.Unsupported;
            return x64.terminate(b, block, .cmp32_imm_jcc3, &.{lhs}, threshold, succs);
        }

        pub fn memRmw(b: *Builder, block: u32, base: u32, disp: i32, delta: i32, is_sub: bool, locked: bool) select.Error!void {
            if (b.vreg_classes.items[base] != x64.gpr) return error.Unsupported;
            const op: x64.Op = if (locked)
                (if (x64.byte(delta)) .lock_sub32_imm8 else .lock_sub32_imm32)
            else if (is_sub)
                (if (x64.byte(delta)) .msub32_imm8 else .msub32_imm32)
            else
                (if (x64.byte(delta)) .madd32_imm8 else .madd32_imm32);
            return x64.inst(b, block, op, &.{base}, x64.pack(op, &.{ disp, delta }));
        }

        pub fn cmpSpMem(b: *Builder, block: u32, base: u32, disp: i32, cond: low.op.IntCond, succs: []const Succ) select.Error!void {
            if (b.vreg_classes.items[base] != x64.gpr) return error.Unsupported;
            return x64.terminate(b, block, .cmp_sp_mem_jcc, &.{base}, x64.pack(.cmp_sp_mem_jcc, &.{ Ops.condition(cond), disp }), succs);
        }

        pub fn constDivRem(b: *Builder, block: u32, op: low.Op, ty: low.Type, dst: u32, lhs: u32, divisor: i64) select.Error!void {
            return emitConstDivRem(b, block, profile != .x86_64_v2, op, ty, dst, lhs, divisor);
        }

        pub fn emitCopy(b: *Builder, block: u32, dst: u32, src: u32) select.Error!void {
            return x64.copy(b, block, dst, src);
        }

        pub fn zeroExtends32(f: *const low.Function, v: low.Value) bool {
            if (f.ty(v) != .i32) return false;
            return switch (f.op(v)) {
                .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .clz, .ctz, .popcnt, .bswap, .rotl, .rotr => true,
                .load => !f.memFlags(v).sign,
                .zext => blk: {
                    const st = f.ty(f.a(v));
                    break :blk st == .i8 or st == .i16;
                },
                else => false,
            };
        }
    };
}

fn emitConstGpr(b: *Builder, block: u32, dst: u32, value: i64) select.Error!void {
    const op = x64.movImm(value);
    return x64.inst(b, block, op, &.{dst}, x64.pack(op, &.{value}));
}

fn emitMul32Const(b: *Builder, block: u32, dst: u32, val: u32, d: i32) select.Error!void {
    const op: x64.Op = if (x64.byte(d)) .imul32_imm8 else .imul32_imm32;
    return x64.inst(b, block, op, &.{ dst, val }, x64.pack(op, &.{d}));
}

fn emitMul64Const(b: *Builder, block: u32, dst: u32, val: u32, d: i64) select.Error!void {
    if (x64.byte(d)) return x64.inst(b, block, .imul_imm8, &.{ dst, val }, x64.pack(.imul_imm8, &.{d}));
    if (std.math.cast(i32, d) != null) return x64.inst(b, block, .imul_imm32, &.{ dst, val }, x64.pack(.imul_imm32, &.{d}));
    const dc = try b.vreg(x64.gpr);
    try emitConstGpr(b, block, dc, d);
    return x64.inst(b, block, .alu_imul, &.{ dst, val, dc }, 0);
}

fn emitConstDivRem(b: *Builder, block: u32, bmi2: bool, op: low.Op, ty: low.Type, dst: u32, lhs: u32, divisor: i64) select.Error!void {
    if (b.vreg_classes.items[dst] != x64.gpr or b.vreg_classes.items[lhs] != x64.gpr) return error.Unsupported;
    const is_rem = op == .srem or op == .urem;
    const is_signed = op == .sdiv or op == .srem;
    if (!is_signed) {
        if (ty == .i32) {
            const du: u32 = @truncate(@as(u64, @bitCast(divisor)));
            const d_i32: i32 = @bitCast(du);
            const plan = select.magic_div.planUnsigned(32, du) orelse return error.Unsupported;
            switch (plan) {
                .one => return if (is_rem) emitConstGpr(b, block, dst, 0) else x64.copy(b, block, dst, lhs),
                .pow2 => |k| {
                    if (!is_rem) return x64.inst(b, block, .shr32_imm, &.{ dst, lhs }, x64.pack(.shr32_imm, &.{k}));
                    const mask: i64 = (@as(i64, 1) << k) - 1;
                    const and_op: x64.Op = if (x64.byte(mask)) .alu32_imm8_and else .alu32_imm32_and;
                    return x64.inst(b, block, and_op, &.{ dst, lhs }, x64.pack(and_op, &.{mask}));
                },
                .ge_half => {
                    if (!is_rem) {
                        const cmp_op: x64.Op = if (x64.byte(d_i32)) .cmp32_imm8_set else .cmp32_imm32_set;
                        return x64.inst(b, block, cmp_op, &.{ dst, lhs }, x64.pack(cmp_op, &.{ Ops.condition(.uge), d_i32 }));
                    }
                    const diff = try b.vreg(x64.gpr);
                    const sub_op: x64.Op = if (x64.byte(d_i32)) .alu32_imm8_sub else .alu32_imm32_sub;
                    try x64.inst(b, block, sub_op, &.{ diff, lhs }, x64.pack(sub_op, &.{d_i32}));
                    const sel_op: x64.Op = if (x64.byte(d_i32)) .cmp32_imm8_select else .cmp32_imm32_select;
                    return x64.inst(b, block, sel_op, &.{ dst, lhs, diff, lhs }, x64.pack(sel_op, &.{ Ops.condition(.uge), d_i32 }));
                },
                .magic => |m| {
                    const q_dst = if (is_rem) try b.vreg(x64.gpr) else dst;
                    const n64 = try b.vreg(x64.gpr);
                    if (m.pre_shift > 0) {
                        try x64.inst(b, block, .shr32_imm, &.{ n64, lhs }, x64.pack(.shr32_imm, &.{m.pre_shift}));
                    } else {
                        try x64.inst(b, block, .zext32, &.{ n64, lhs }, 0);
                    }
                    const prod = try b.vreg(x64.gpr);
                    const mult_i64: i64 = @intCast(m.multiplier);
                    if (m.multiplier <= std.math.maxInt(i32)) {
                        try x64.inst(b, block, .imul_imm32, &.{ prod, n64 }, x64.pack(.imul_imm32, &.{mult_i64}));
                    } else {
                        const mc = try b.vreg(x64.gpr);
                        try emitConstGpr(b, block, mc, mult_i64);
                        try x64.inst(b, block, .alu_imul, &.{ prod, n64, mc }, 0);
                    }
                    if (!m.add) {
                        try x64.inst(b, block, .shr_imm, &.{ q_dst, prod }, x64.pack(.shr_imm, &.{@as(i64, 32) + m.post_shift}));
                    } else {
                        const t = try b.vreg(x64.gpr);
                        const sum = try b.vreg(x64.gpr);
                        try x64.inst(b, block, .shr_imm, &.{ t, prod }, x64.pack(.shr_imm, &.{32}));
                        try x64.inst(b, block, .alu_add, &.{ sum, t, n64 }, 0);
                        try x64.inst(b, block, .shr_imm, &.{ q_dst, sum }, x64.pack(.shr_imm, &.{m.post_shift}));
                    }
                    if (is_rem) {
                        const qd = try b.vreg(x64.gpr);
                        try emitMul32Const(b, block, qd, q_dst, d_i32);
                        try x64.inst(b, block, .alu32_sub, &.{ dst, lhs, qd }, 0);
                    }
                    return;
                },
            }
        }
        const du: u64 = @bitCast(divisor);
        const plan = select.magic_div.planUnsigned(64, du) orelse return error.Unsupported;
        switch (plan) {
            .one => return if (is_rem) emitConstGpr(b, block, dst, 0) else x64.copy(b, block, dst, lhs),
            .pow2 => |k| {
                if (!is_rem) return x64.inst(b, block, .shr_imm, &.{ dst, lhs }, x64.pack(.shr_imm, &.{k}));
                if (k <= 31) {
                    const mask: i64 = (@as(i64, 1) << k) - 1;
                    const and_op: x64.Op = if (x64.byte(mask)) .alu_imm8_and else .alu_imm32_and;
                    return x64.inst(b, block, and_op, &.{ dst, lhs }, x64.pack(and_op, &.{mask}));
                }
                const sh: i64 = 64 - @as(i64, k);
                const tmp = try b.vreg(x64.gpr);
                try x64.inst(b, block, .shl_imm, &.{ tmp, lhs }, x64.pack(.shl_imm, &.{sh}));
                return x64.inst(b, block, .shr_imm, &.{ dst, tmp }, x64.pack(.shr_imm, &.{sh}));
            },
            .ge_half => {
                const dv = try b.vreg(x64.gpr);
                try emitConstGpr(b, block, dv, divisor);
                if (!is_rem) return x64.inst(b, block, .cmp_set, &.{ dst, lhs, dv }, x64.pack(.cmp_set, &.{Ops.condition(.uge)}));
                const diff = try b.vreg(x64.gpr);
                try x64.inst(b, block, .alu_sub, &.{ diff, lhs, dv }, 0);
                return x64.inst(b, block, .cmp_select, &.{ dst, lhs, dv, diff, lhs }, x64.pack(.cmp_select, &.{Ops.condition(.uge)}));
            },
            .magic => |m| {
                const q_dst = if (is_rem) try b.vreg(x64.gpr) else dst;
                const cur = if (m.pre_shift > 0) blk: {
                    const s = try b.vreg(x64.gpr);
                    try x64.inst(b, block, .shr_imm, &.{ s, lhs }, x64.pack(.shr_imm, &.{m.pre_shift}));
                    break :blk s;
                } else lhs;
                const mc = try b.vreg(x64.gpr);
                try emitConstGpr(b, block, mc, @bitCast(m.multiplier));
                const lo_tmp = try b.vreg(x64.gpr);
                const hi = if (!m.add and m.post_shift == 0) q_dst else try b.vreg(x64.gpr);
                const mul_op: x64.Op = if (bmi2) .mulx_umulh else .umulh;
                try x64.inst(b, block, mul_op, &.{ hi, lo_tmp, cur, mc }, 0);
                if (!m.add) {
                    if (m.post_shift > 0) try x64.inst(b, block, .shr_imm, &.{ q_dst, hi }, x64.pack(.shr_imm, &.{m.post_shift}));
                } else {
                    const diff = try b.vreg(x64.gpr);
                    const half_diff = try b.vreg(x64.gpr);
                    try x64.inst(b, block, .alu_sub, &.{ diff, cur, hi }, 0);
                    try x64.inst(b, block, .shr_imm, &.{ half_diff, diff }, x64.pack(.shr_imm, &.{1}));
                    const sum = if (m.post_shift == 1) q_dst else try b.vreg(x64.gpr);
                    try x64.inst(b, block, .alu_add, &.{ sum, hi, half_diff }, 0);
                    if (m.post_shift > 1) try x64.inst(b, block, .shr_imm, &.{ q_dst, sum }, x64.pack(.shr_imm, &.{m.post_shift - 1}));
                }
                if (is_rem) {
                    const qd = try b.vreg(x64.gpr);
                    try emitMul64Const(b, block, qd, q_dst, divisor);
                    try x64.inst(b, block, .alu_sub, &.{ dst, lhs, qd }, 0);
                }
                return;
            },
        }
    }
    if (ty == .i32) {
        const d_i32: i32 = @truncate(divisor);
        const plan = select.magic_div.planSigned(32, d_i32, true) orelse return error.Unsupported;
        switch (plan) {
            .one => return if (is_rem) emitConstGpr(b, block, dst, 0) else x64.copy(b, block, dst, lhs),
            .neg_one => return if (is_rem) emitConstGpr(b, block, dst, 0) else x64.inst(b, block, .neg32, &.{ dst, lhs }, 0),
            .min_int => {
                if (!is_rem) return x64.inst(b, block, .cmp32_imm32_set, &.{ dst, lhs }, x64.pack(.cmp32_imm32_set, &.{ Ops.condition(.eq), std.math.minInt(i32) }));
                const z = try b.vreg(x64.gpr);
                try emitConstGpr(b, block, z, 0);
                return x64.inst(b, block, .cmp32_imm32_select, &.{ dst, lhs, z, lhs }, x64.pack(.cmp32_imm32_select, &.{ Ops.condition(.eq), std.math.minInt(i32) }));
            },
            .pow2 => |p| {
                const bias = try b.vreg(x64.gpr);
                if (p.shift == 1) {
                    try x64.inst(b, block, .shr32_imm, &.{ bias, lhs }, x64.pack(.shr32_imm, &.{31}));
                } else {
                    const s = try b.vreg(x64.gpr);
                    try x64.inst(b, block, .sar32_imm, &.{ s, lhs }, x64.pack(.sar32_imm, &.{31}));
                    try x64.inst(b, block, .shr32_imm, &.{ bias, s }, x64.pack(.shr32_imm, &.{32 - @as(i64, p.shift)}));
                }
                const biased = try b.vreg(x64.gpr);
                try x64.inst(b, block, .alu32_add, &.{ biased, lhs, bias }, 0);
                if (!is_rem) {
                    if (!p.negative) return x64.inst(b, block, .sar32_imm, &.{ dst, biased }, x64.pack(.sar32_imm, &.{p.shift}));
                    const q0 = try b.vreg(x64.gpr);
                    try x64.inst(b, block, .sar32_imm, &.{ q0, biased }, x64.pack(.sar32_imm, &.{p.shift}));
                    return x64.inst(b, block, .neg32, &.{ dst, q0 }, 0);
                }
                const mask: i64 = -(@as(i64, 1) << p.shift);
                const and_op: x64.Op = if (x64.byte(mask)) .alu32_imm8_and else .alu32_imm32_and;
                const rounded = try b.vreg(x64.gpr);
                try x64.inst(b, block, and_op, &.{ rounded, biased }, x64.pack(and_op, &.{mask}));
                return x64.inst(b, block, .alu32_sub, &.{ dst, lhs, rounded }, 0);
            },
            .magic => |m| {
                const q_dst = if (is_rem) try b.vreg(x64.gpr) else dst;
                const n64 = try b.vreg(x64.gpr);
                try x64.inst(b, block, .sext32, &.{ n64, lhs }, 0);
                const wide_mult: i64 = m.multiplier + @as(i64, m.add_sign) * (@as(i64, 1) << 32);
                const prod = try b.vreg(x64.gpr);
                if (std.math.cast(i32, wide_mult) != null) {
                    try x64.inst(b, block, .imul_imm32, &.{ prod, n64 }, x64.pack(.imul_imm32, &.{wide_mult}));
                } else {
                    const mc = try b.vreg(x64.gpr);
                    try emitConstGpr(b, block, mc, wide_mult);
                    try x64.inst(b, block, .alu_imul, &.{ prod, n64, mc }, 0);
                }
                const q_raw = try b.vreg(x64.gpr);
                try x64.inst(b, block, .sar_imm, &.{ q_raw, prod }, x64.pack(.sar_imm, &.{@as(i64, 32) + m.shift}));
                const sign_bit = try b.vreg(x64.gpr);
                if (d_i32 > 0) {
                    try x64.inst(b, block, .shr32_imm, &.{ sign_bit, lhs }, x64.pack(.shr32_imm, &.{31}));
                } else {
                    try x64.inst(b, block, .shr_imm, &.{ sign_bit, q_raw }, x64.pack(.shr_imm, &.{63}));
                }
                try x64.inst(b, block, .alu32_add, &.{ q_dst, q_raw, sign_bit }, 0);
                if (is_rem) {
                    const qd = try b.vreg(x64.gpr);
                    try emitMul32Const(b, block, qd, q_dst, d_i32);
                    try x64.inst(b, block, .alu32_sub, &.{ dst, lhs, qd }, 0);
                }
                return;
            },
        }
    }
    const plan = select.magic_div.planSigned(64, divisor, true) orelse return error.Unsupported;
    switch (plan) {
        .one => return if (is_rem) emitConstGpr(b, block, dst, 0) else x64.copy(b, block, dst, lhs),
        .neg_one => return if (is_rem) emitConstGpr(b, block, dst, 0) else x64.inst(b, block, .neg, &.{ dst, lhs }, 0),
        .min_int => {
            const mv = try b.vreg(x64.gpr);
            try emitConstGpr(b, block, mv, std.math.minInt(i64));
            if (!is_rem) return x64.inst(b, block, .cmp_set, &.{ dst, lhs, mv }, x64.pack(.cmp_set, &.{Ops.condition(.eq)}));
            const z = try b.vreg(x64.gpr);
            try emitConstGpr(b, block, z, 0);
            return x64.inst(b, block, .cmp_select, &.{ dst, lhs, mv, z, lhs }, x64.pack(.cmp_select, &.{Ops.condition(.eq)}));
        },
        .pow2 => |p| {
            const bias = try b.vreg(x64.gpr);
            if (p.shift == 1) {
                try x64.inst(b, block, .shr_imm, &.{ bias, lhs }, x64.pack(.shr_imm, &.{63}));
            } else {
                const s = try b.vreg(x64.gpr);
                try x64.inst(b, block, .sar_imm, &.{ s, lhs }, x64.pack(.sar_imm, &.{63}));
                try x64.inst(b, block, .shr_imm, &.{ bias, s }, x64.pack(.shr_imm, &.{64 - @as(i64, p.shift)}));
            }
            const biased = try b.vreg(x64.gpr);
            try x64.inst(b, block, .alu_add, &.{ biased, lhs, bias }, 0);
            if (!is_rem) {
                if (!p.negative) return x64.inst(b, block, .sar_imm, &.{ dst, biased }, x64.pack(.sar_imm, &.{p.shift}));
                const q0 = try b.vreg(x64.gpr);
                try x64.inst(b, block, .sar_imm, &.{ q0, biased }, x64.pack(.sar_imm, &.{p.shift}));
                return x64.inst(b, block, .neg, &.{ dst, q0 }, 0);
            }
            if (p.shift <= 31) {
                const mask: i64 = -(@as(i64, 1) << p.shift);
                const and_op: x64.Op = if (x64.byte(mask)) .alu_imm8_and else .alu_imm32_and;
                const rounded = try b.vreg(x64.gpr);
                try x64.inst(b, block, and_op, &.{ rounded, biased }, x64.pack(and_op, &.{mask}));
                return x64.inst(b, block, .alu_sub, &.{ dst, lhs, rounded }, 0);
            }
            const q0 = try b.vreg(x64.gpr);
            const rounded = try b.vreg(x64.gpr);
            try x64.inst(b, block, .sar_imm, &.{ q0, biased }, x64.pack(.sar_imm, &.{p.shift}));
            try x64.inst(b, block, .shl_imm, &.{ rounded, q0 }, x64.pack(.shl_imm, &.{p.shift}));
            return x64.inst(b, block, .alu_sub, &.{ dst, lhs, rounded }, 0);
        },
        .magic => |m| {
            const q_dst = if (is_rem) try b.vreg(x64.gpr) else dst;
            const mc = try b.vreg(x64.gpr);
            try emitConstGpr(b, block, mc, m.multiplier);
            const lo_tmp = try b.vreg(x64.gpr);
            const hi = try b.vreg(x64.gpr);
            try x64.inst(b, block, .smulh, &.{ hi, lo_tmp, lhs, mc }, 0);
            const t = if (m.add_sign > 0) blk: {
                const v = try b.vreg(x64.gpr);
                try x64.inst(b, block, .alu_add, &.{ v, hi, lhs }, 0);
                break :blk v;
            } else if (m.add_sign < 0) blk: {
                const v = try b.vreg(x64.gpr);
                try x64.inst(b, block, .alu_sub, &.{ v, hi, lhs }, 0);
                break :blk v;
            } else hi;
            const q_raw = if (m.shift > 0) blk: {
                const v = try b.vreg(x64.gpr);
                try x64.inst(b, block, .sar_imm, &.{ v, t }, x64.pack(.sar_imm, &.{m.shift}));
                break :blk v;
            } else t;
            const sign_bit = try b.vreg(x64.gpr);
            try x64.inst(b, block, .shr_imm, &.{ sign_bit, if (divisor > 0) lhs else q_raw }, x64.pack(.shr_imm, &.{63}));
            try x64.inst(b, block, .alu_add, &.{ q_dst, q_raw, sign_bit }, 0);
            if (is_rem) {
                const qd = try b.vreg(x64.gpr);
                try emitMul64Const(b, block, qd, q_dst, divisor);
                try x64.inst(b, block, .alu_sub, &.{ dst, lhs, qd }, 0);
            }
            return;
        },
    }
}

fn classV4(t: low.Type) ?u8 {
    return switch (t) {
        .i1, .i8, .i16, .i32, .i64, .ptr => x64.gpr,
        .f32, .f64 => x64.xmm,
        else => if (t.isVector()) (if (t.element() == .i1) x64.mask else x64.xmm) else null,
    };
}

pub fn For(comptime platform: *const abi.Target) type {
    return ForProfile(platform, .x86_64_v2);
}

pub const TlsModel = enum { local_exec, general_dynamic };

pub fn ForProfile(comptime platform: *const abi.Target, comptime profile: x64.Profile) type {
    return ForProfileTls(platform, profile, .local_exec);
}

pub fn ForProfileTls(comptime platform: *const abi.Target, comptime profile: x64.Profile, comptime tls: TlsModel) type {
    return ForProfileWith(platform, profile, tls, false);
}

const RuntimeMachine = struct {
    const Base = MachineProfile(&abi.x86_64.linux, .x86_64_v2);

    pub const Placed = x64.Placed;
    pub threadlocal var platform: *const abi.Target = &abi.x86_64.linux;
    pub threadlocal var profile: x64.Profile = .x86_64_v2;
    pub const gpr = x64.gpr;
    pub const vector = x64.xmm;

    pub const place = Base.place;
    pub const load = Base.load;
    pub const store = Base.store;
    pub const address = Base.address;

    pub fn loadVector(b: *Builder, block: u32, dst: u32, addr: u32, size: u32) select.Error!void {
        const op: x64.Op = switch (profile) {
            .x86_64_v2 => switch (size) {
                16 => .mload_i128,
                else => return error.Unsupported,
            },
            .x86_64_v3 => switch (size) {
                16 => .vex_mload_i128,
                32 => .mload_i256,
                else => return error.Unsupported,
            },
            .x86_64_v4 => switch (size) {
                16 => .evex_mload_i128,
                32 => .evex_mload_i256,
                64 => .evex_mload_i512,
                else => return error.Unsupported,
            },
        };
        return x64.inst(b, block, op, &.{ dst, addr }, x64.pack(op, &.{0}));
    }

    pub fn storeVector(b: *Builder, block: u32, value: u32, addr: u32, size: u32) select.Error!void {
        const op: x64.Op = switch (profile) {
            .x86_64_v2 => switch (size) {
                16 => .mstore_i128,
                else => return error.Unsupported,
            },
            .x86_64_v3 => switch (size) {
                16 => .vex_mstore_i128,
                32 => .mstore_i256,
                else => return error.Unsupported,
            },
            .x86_64_v4 => switch (size) {
                16 => .evex_mstore_i128,
                32 => .evex_mstore_i256,
                64 => .evex_mstore_i512,
                else => return error.Unsupported,
            },
        };
        return x64.inst(b, block, op, &.{ value, addr }, x64.pack(op, &.{0}));
    }
    pub const shiftLeft = Base.shiftLeft;
    pub const shiftRight = Base.shiftRight;
    pub const merge = Base.merge;
    pub const constant = Base.constant;
    pub const argsAt = Base.argsAt;
    pub const retAt = Base.retAt;
    pub const reserve = Base.reserve;
    pub const tailAt = Base.tailAt;
    pub const tailIndirectAt = Base.tailIndirectAt;
    pub const stackPtrAt = Base.stackPtrAt;
    pub const nopImm32At = Base.nopImm32At;
    pub const pauseAt = Base.pauseAt;

    pub fn toInteger(b: *Builder, block: u32, dst: u32, src: u32) select.Error!void {
        const op: x64.Op = switch (profile) {
            .x86_64_v2 => .movq_rx,
            .x86_64_v3 => .vex_movq_rx,
            .x86_64_v4 => .evex_movq_rx,
        };
        return x64.inst(b, block, op, &.{ dst, src }, x64.pack(op, &.{}));
    }

    pub fn toVector(b: *Builder, block: u32, dst: u32, src: u32) select.Error!void {
        const op: x64.Op = switch (profile) {
            .x86_64_v2 => .movq_xr,
            .x86_64_v3 => .vex_movq_xr,
            .x86_64_v4 => .evex_movq_xr,
        };
        return x64.inst(b, block, op, &.{ dst, src }, x64.pack(op, &.{}));
    }

    pub fn callAt(b: *Builder, block: u32, defs: []const x64.Placed, uses: []const x64.Placed, symbol: u32, float_bits: u16) select.Error!void {
        return x64.callAtProfile(b, block, .call_direct, defs, uses, symbol, float_bits, profile);
    }

    pub fn callAtTable(b: *Builder, block: u32, table: *const abi.ConvTable, defs: []const x64.Placed, uses: []const x64.Placed, symbol: u32, float_bits: u16) select.Error!void {
        return x64.callAtTableProfile(b, block, table, .call_direct, defs, uses, symbol, float_bits, profile);
    }

    pub fn callIndirectAt(b: *Builder, block: u32, defs: []const x64.Placed, uses: []const x64.Placed, callee: u32, float_bits: u16) select.Error!void {
        return x64.callIndirectAtProfile(b, block, defs, uses, callee, float_bits, profile);
    }

    pub fn callIndirectAtTable(b: *Builder, block: u32, table: *const abi.ConvTable, defs: []const x64.Placed, uses: []const x64.Placed, callee: u32, float_bits: u16) select.Error!void {
        return x64.callIndirectAtTableProfile(b, block, table, defs, uses, callee, float_bits, profile);
    }

    pub fn syscallAt(b: *Builder, block: u32, defs: []const x64.Placed, uses: []const x64.Placed, float_bits: u16) select.Error!void {
        if (platform != &abi.x86_64.linux) return error.Unsupported;
        return x64.systemCallAtProfile(b, block, platform.conventions[low.module.conv_syscall], defs, uses, float_bits, profile);
    }

    pub fn tlsLoadAt(b: *Builder, block: u32, dst: u32, disp: i32) select.Error!void {
        if (platform != &abi.x86_64.linux) return error.Unsupported;
        return x64.inst(b, block, .tls_load_fs, &.{dst}, x64.pack(.tls_load_fs, &.{disp}));
    }

    pub fn tlsIncAt(b: *Builder, block: u32, disp: i32) select.Error!void {
        if (platform != &abi.x86_64.linux) return error.Unsupported;
        return x64.inst(b, block, .tls_inc_fs, &.{}, x64.pack(.tls_inc_fs, &.{disp}));
    }
};

const RuntimeHooks = convention.Hooks(RuntimeMachine);

const Core = struct {
    pub const Config = struct {
        frame_align_log2: u8,
        platform: *const abi.Target,
        profile: x64.Profile,
    };

    pub const State = struct {
        hooks: RuntimeHooks.State = .{},
        cfg: Config,
    };

    pub const Op = Ops.Op;
    pub const pack = Ops.pack;
    pub const params = Ops.params;
    pub const operandCount = Ops.operandCount;
    pub const zero = Ops.zero;
    pub const flags = Ops.flags;
    pub const condition = Ops.condition;
    pub const zeroCondition = Ops.zeroCondition;
    pub const inst = Ops.inst;
    pub const terminate = Ops.terminate;
    pub const jump = Ops.jump;

    pub fn initState(cfg: Config) State {
        return .{ .cfg = cfg };
    }

    pub fn frameAlignLog2(state: *const State) u8 {
        return state.cfg.frame_align_log2;
    }

    pub fn classFor(state: *const State, t: low.Type) ?u8 {
        return if (state.cfg.profile == .x86_64_v4) classV4(t) else Ops.class(t);
    }

    pub fn begin(state: *State, f: *const low.Function) void {
        state.hooks = .{};
        RuntimeHooks.begin(&state.hooks, f);
    }

    pub fn entry(b: *Builder, state: *State, block: u32, m: *const low.Module, sig: low.SigId, ps: []const ?select.Arg, objects: u32) select.Error!void {
        return RuntimeHooks.entry(b, &state.hooks, block, m, sig, ps, objects);
    }

    fn deferIncomingLoads(b: *Builder) select.Error!void {
        const stream = b.stream.items;
        if (stream.len < 3 or stream[0].inst.opcode != @backingInt(x64.Op.args)) return;
        var end: usize = 1;
        while (end < stream.len) : (end += 1) {
            const load = stream[end].inst;
            switch (@as(x64.Op, @fromBackingInt(load.opcode))) {
                .incoming_load_1, .incoming_load_2, .incoming_load_4, .incoming_load_8 => {},
                else => break,
            }
            if (load.flags != .none or load.clobbers.len != 0) return;
        }
        if (end == 1 or end == stream.len or stream[0].inst.operands.len + end - 1 <= x64.caller_saved_gprs.len) return;
        for (b.operandsOf(stream[0].inst)) |arg| if (b.vreg_classes.items[arg.vreg] != x64.gpr) return;
        for (stream[end..]) |item| {
            if (item.inst.flags == .use or item.inst.clobbers.len != 0) return;
            switch (@as(x64.Op, @fromBackingInt(item.inst.opcode))) {
                .alu_add, .alu_sub, .alu_imul, .alu_and, .alu_or, .alu_xor, .alu32_add, .alu32_sub, .alu32_imul, .alu32_and, .alu32_or, .alu32_xor => {},
                else => return,
            }
        }

        const arena = b.arena_state.allocator();
        const loads = try arena.dupe(@TypeOf(stream[0]), stream[1..end]);
        const required = try arena.alloc(u32, b.vreg_classes.items.len);
        @memset(required, 0);
        for (loads, 1..) |load, i| required[b.operandsOf(load.inst)[0].vreg] = @intCast(i);

        var emitted: usize = 0;
        var out: usize = 1;
        for (stream[end..]) |item| {
            var need = emitted;
            for (b.operandsOf(item.inst)) |arg| {
                if (arg.kind == .use) need = @max(need, required[arg.vreg]);
            }
            @memcpy(stream[out..][0 .. need - emitted], loads[emitted..need]);
            out += need - emitted;
            emitted = need;
            stream[out] = item;
            out += 1;
        }
        @memcpy(stream[out..], loads[emitted..]);
    }

    pub fn ret(b: *Builder, state: *State, block: u32, m: *const low.Module, sig: low.SigId, values: []const select.Arg) select.Error!void {
        if (block == 0 and state.hooks.incoming != 0 and b.blocks.items.len == 1) try deferIncomingLoads(b);
        return RuntimeHooks.ret(b, &state.hooks, block, m, sig, values);
    }

    pub fn call(b: *Builder, state: *State, block: u32, m: *const low.Module, sig: low.SigId, callee: select.Callee, results: []const select.Arg, args: []const select.Arg) select.Error!void {
        return RuntimeHooks.call(b, &state.hooks, block, m, sig, callee, results, args);
    }

    pub fn intrinsic(b: *Builder, state: *State, block: u32, m: *const low.Module, name: []const u8, result: ?select.Arg, args: []const select.Arg) select.Error!void {
        return RuntimeHooks.intrinsic(b, &state.hooks, block, m, name, result, args);
    }

    pub const canTailCall = RuntimeHooks.canTailCall;

    pub fn tailCall(b: *Builder, state: *State, block: u32, m: *const low.Module, sig: low.SigId, callee: select.Callee, args: []const select.Arg) select.Error!void {
        return RuntimeHooks.tailCall(b, &state.hooks, block, m, sig, callee, args);
    }

    pub fn tlsIntrinsicFor(b: *Builder, state: *State, block: u32, is_inc: bool, result: ?select.Arg, disp: i32) select.Error!void {
        _ = state;
        return RuntimeHooks.tlsIntrinsic(b, block, is_inc, result, disp);
    }

    pub fn pinnedRead(b: *Builder, block: u32, dst: u32) select.Error!void {
        if (b.vreg_classes.items[dst] != x64.gpr) return error.Unsupported;
        return x64.inst(b, block, .pinned_read, &.{dst}, 0);
    }

    pub fn pinnedLoad(b: *Builder, block: u32, dst: u32, size: u8, disp: i32) select.Error!void {
        if (b.vreg_classes.items[dst] != x64.gpr) return error.Unsupported;
        const op: x64.Op = switch (size) {
            1 => .pinned_load_1,
            2 => .pinned_load_2,
            4 => .pinned_load_4,
            8 => .pinned_load_8,
            else => return error.Unsupported,
        };
        return x64.inst(b, block, op, &.{dst}, x64.pack(op, &.{disp}));
    }

    pub fn pinnedCmpSp(b: *Builder, block: u32, disp: i32, cond: low.op.IntCond, succs: []const Succ) select.Error!void {
        return x64.terminate(b, block, .pinned_cmp_sp_jcc, &.{}, x64.pack(.pinned_cmp_sp_jcc, &.{ Ops.condition(cond), disp }), succs);
    }

    pub fn jumpTable(b: *Builder, block: u32, index: u32, succs: []const Succ) select.Error!void {
        if (b.vreg_classes.items[index] != x64.gpr) return error.Unsupported;
        return x64.terminate(b, block, .jump_table, &.{index}, @intCast(succs.len - 1), succs);
    }

    pub fn branch3(b: *Builder, block: u32, lhs: u32, threshold: i32, succs: []const Succ) select.Error!void {
        if (b.vreg_classes.items[lhs] != x64.gpr) return error.Unsupported;
        return x64.terminate(b, block, .cmp32_imm_jcc3, &.{lhs}, threshold, succs);
    }

    pub fn memRmw(b: *Builder, block: u32, base: u32, disp: i32, delta: i32, is_sub: bool, locked: bool) select.Error!void {
        if (b.vreg_classes.items[base] != x64.gpr) return error.Unsupported;
        const op: x64.Op = if (locked)
            (if (x64.byte(delta)) .lock_sub32_imm8 else .lock_sub32_imm32)
        else if (is_sub)
            (if (x64.byte(delta)) .msub32_imm8 else .msub32_imm32)
        else
            (if (x64.byte(delta)) .madd32_imm8 else .madd32_imm32);
        return x64.inst(b, block, op, &.{base}, x64.pack(op, &.{ disp, delta }));
    }

    pub fn cmpSpMem(b: *Builder, block: u32, base: u32, disp: i32, cond: low.op.IntCond, succs: []const Succ) select.Error!void {
        if (b.vreg_classes.items[base] != x64.gpr) return error.Unsupported;
        return x64.terminate(b, block, .cmp_sp_mem_jcc, &.{base}, x64.pack(.cmp_sp_mem_jcc, &.{ Ops.condition(cond), disp }), succs);
    }

    pub fn constDivRemFor(b: *Builder, state: *const State, block: u32, op: low.Op, ty: low.Type, dst: u32, lhs: u32, divisor: i64) select.Error!void {
        return emitConstDivRem(b, block, state.cfg.profile != .x86_64_v2, op, ty, dst, lhs, divisor);
    }

    pub fn emitCopy(b: *Builder, block: u32, dst: u32, src: u32) select.Error!void {
        return x64.copy(b, block, dst, src);
    }

    pub fn zeroExtends32(f: *const low.Function, v: low.Value) bool {
        if (f.ty(v) != .i32) return false;
        return switch (f.op(v)) {
            .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .clz, .ctz, .popcnt, .bswap, .rotl, .rotr => true,
            .load => !f.memFlags(v).sign,
            .zext => blk: {
                const st = f.ty(f.a(v));
                break :blk st == .i8 or st == .i16;
            },
            else => false,
        };
    }
};

const X64Engine = select.Engine(Core);
const v2_table = select.compileTable(Ops, outer.rules);
const v3_table = select.compileTable(Ops, outer.v3_rules);
const v4_table = select.compileTable(Ops, outer.v4_rules);
const tls_local_exec_overlay = select.compileOverlay(Ops, &thread_addresses);
const tls_gd_overlay = select.compileOverlay(Ops, &thread_gd);
const tls_gd_v4_overlay = select.compileOverlay(Ops, &thread_gd_v4);
const tls_darwin_overlay = select.compileOverlay(Ops, &thread_descriptors);
const tls_darwin_v4_overlay = select.compileOverlay(Ops, &thread_descriptors_v4);

pub fn ForProfileWith(comptime platform: *const abi.Target, comptime profile: x64.Profile, comptime tls: TlsModel, comptime scalar_only: bool) type {
    const base_rules = switch (profile) {
        .x86_64_v2 => outer.rules,
        .x86_64_v3 => outer.v3_rules,
        .x86_64_v4 => outer.v4_rules,
    };
    const tls_rules: []const Rule = if (platform == &abi.x86_64.linux)
        (if (tls == .general_dynamic)
            (if (profile == .x86_64_v4) &thread_gd_v4 else &thread_gd)
        else
            &thread_addresses)
    else if (platform == &abi.x86_64.darwin)
        (if (profile == .x86_64_v4) &thread_descriptors_v4 else &thread_descriptors)
    else
        &[_]Rule{};
    const base_table: *const select.Table(Op) = switch (profile) {
        .x86_64_v2 => &v2_table,
        .x86_64_v3 => &v3_table,
        .x86_64_v4 => &v4_table,
    };
    const tls_overlay: ?*const select.RuleSet(Op) = if (platform == &abi.x86_64.linux)
        (if (tls == .general_dynamic)
            (if (profile == .x86_64_v4) &tls_gd_v4_overlay else &tls_gd_overlay)
        else
            &tls_local_exec_overlay)
    else if (platform == &abi.x86_64.darwin)
        (if (profile == .x86_64_v4) &tls_darwin_v4_overlay else &tls_darwin_overlay)
    else
        null;
    comptime {
        if (tls_overlay) |ov| {
            if ((base_table.set.ops_mask & ov.ops_mask) != 0) @compileError("tls overlay overlaps base rules");
        }
    }
    const core_config: Core.Config = .{
        .frame_align_log2 = platform.data.stack_align_log2,
        .platform = platform,
        .profile = profile,
    };
    const profile_row = if (scalar_only)
        low.legal.x86_64_v2
    else switch (profile) {
        .x86_64_v2 => if (platform == &abi.x86_64.uefi) low.legal.x86_64_v2 else low.legal.x86_64_v2_packed,
        .x86_64_v3 => low.legal.x86_64_v3_packed,
        .x86_64_v4 => low.legal.x86_64_v4_packed,
    };
    const profile_target = x64.targetFor(profile);
    return struct {
        pub const abi_target = platform;
        pub const row = profile_row;
        const own = base_rules ++ tls_rules;
        pub const rules = own;
        pub const legal_pairs = low.legal.pairs(profile_row);
        pub const pending = select.uncovered(BindingProfile(platform, profile), own, profile_row);
        pub const Selector = struct {
            pub const rule_count = own.len;

            pub fn names() [own.len][]const u8 {
                return select.Selector(Ops, own).names();
            }

            pub fn run(gpa: std.mem.Allocator, m: *const low.Module, f: *const low.Function, target_arg: *const mcfg.Target, refusal: *?select.Refusal) select.Error!mcfg.Function {
                const prev_platform = RuntimeMachine.platform;
                const prev_profile = RuntimeMachine.profile;
                RuntimeMachine.platform = core_config.platform;
                RuntimeMachine.profile = core_config.profile;
                defer {
                    RuntimeMachine.platform = prev_platform;
                    RuntimeMachine.profile = prev_profile;
                }
                return X64Engine.run(gpa, m, f, target_arg, base_table, tls_overlay, core_config, refusal);
            }
        };

        pub fn compile(gpa: std.mem.Allocator, m: *const low.Module, f: *const low.Function, refusal: *?select.Refusal) select.Error!mcfg.Function {
            return Selector.run(gpa, m, f, profile_target, refusal);
        }

        pub fn compileWithTarget(gpa: std.mem.Allocator, m: *const low.Module, f: *const low.Function, target_override: *const mcfg.Target, refusal: *?select.Refusal) select.Error!mcfg.Function {
            return Selector.run(gpa, m, f, target_override, refusal);
        }
    };
}

pub const v2_linux = ForProfile(&abi.x86_64.linux, .x86_64_v2);
pub const v2_linux_pic = ForProfileTls(&abi.x86_64.linux, .x86_64_v2, .general_dynamic);
pub const v2_linux_scalar = ForProfileWith(&abi.x86_64.linux, .x86_64_v2, .local_exec, true);
pub const v2_linux_scalar_pic = ForProfileWith(&abi.x86_64.linux, .x86_64_v2, .general_dynamic, true);
pub const v2_darwin = ForProfile(&abi.x86_64.darwin, .x86_64_v2);
pub const v2_uefi = ForProfile(&abi.x86_64.uefi, .x86_64_v2);
pub const v3_linux = ForProfile(&abi.x86_64.linux, .x86_64_v3);
pub const v3_linux_pic = ForProfileTls(&abi.x86_64.linux, .x86_64_v3, .general_dynamic);
pub const v3_darwin = ForProfile(&abi.x86_64.darwin, .x86_64_v3);
pub const v4_linux = ForProfile(&abi.x86_64.linux, .x86_64_v4);
pub const v4_linux_pic = ForProfileTls(&abi.x86_64.linux, .x86_64_v4, .general_dynamic);
pub const v4_darwin = ForProfile(&abi.x86_64.darwin, .x86_64_v4);

pub const linux = v2_linux;
pub const darwin = v2_darwin;
pub const uefi = v2_uefi;

fn MachineProfile(comptime platform_target: *const abi.Target, comptime profile: x64.Profile) type {
    return struct {
        pub const Placed = x64.Placed;
        pub const platform: *const abi.Target = platform_target;
        pub const gpr = x64.gpr;
        pub const vector = x64.xmm;

        pub fn place(r: abi.Reg) mcfg.Reg {
            return .{ .class = if (r.class == abi.int) x64.gpr else x64.xmm, .index = r.index };
        }

        fn emit(b: *Builder, block: u32, op: x64.Op, vregs: []const u32, values: []const i64) select.Error!void {
            return x64.inst(b, block, op, vregs, x64.pack(op, values));
        }

        fn sized(comptime prefix: []const u8, size: u32) select.Error!x64.Op {
            return switch (size) {
                1 => @field(x64.Op, prefix ++ "1"),
                2 => @field(x64.Op, prefix ++ "2"),
                4 => @field(x64.Op, prefix ++ "4"),
                8 => @field(x64.Op, prefix ++ "8"),
                else => error.Unsupported,
            };
        }

        pub fn load(b: *Builder, block: u32, dst: u32, at: convention.Base, disp: u32, size: u32) select.Error!void {
            return switch (at) {
                .pointer => |p| emit(b, block, try sized("mload_", size), &.{ dst, p }, &.{disp}),
                .incoming => emit(b, block, try sized("incoming_load_", size), &.{dst}, &.{x64.incoming_offset + @as(i64, disp)}),
                .outgoing, .frame => error.Unsupported,
            };
        }

        pub fn store(b: *Builder, block: u32, value: u32, at: convention.Base, disp: u32, size: u32) select.Error!void {
            return switch (at) {
                .pointer => |p| emit(b, block, try sized("mstore_", size), &.{ value, p }, &.{disp}),
                .outgoing => emit(b, block, try sized("outgoing_store_", size), &.{value}, &.{disp}),
                .incoming, .frame => error.Unsupported,
            };
        }

        pub fn loadVector(b: *Builder, block: u32, dst: u32, addr: u32, size: u32) select.Error!void {
            const op: x64.Op = switch (profile) {
                .x86_64_v2 => switch (size) {
                    16 => .mload_i128,
                    else => return error.Unsupported,
                },
                .x86_64_v3 => switch (size) {
                    16 => .vex_mload_i128,
                    32 => .mload_i256,
                    else => return error.Unsupported,
                },
                .x86_64_v4 => switch (size) {
                    16 => .evex_mload_i128,
                    32 => .evex_mload_i256,
                    64 => .evex_mload_i512,
                    else => return error.Unsupported,
                },
            };
            return emit(b, block, op, &.{ dst, addr }, &.{0});
        }

        pub fn storeVector(b: *Builder, block: u32, value: u32, addr: u32, size: u32) select.Error!void {
            const op: x64.Op = switch (profile) {
                .x86_64_v2 => switch (size) {
                    16 => .mstore_i128,
                    else => return error.Unsupported,
                },
                .x86_64_v3 => switch (size) {
                    16 => .vex_mstore_i128,
                    32 => .mstore_i256,
                    else => return error.Unsupported,
                },
                .x86_64_v4 => switch (size) {
                    16 => .evex_mstore_i128,
                    32 => .evex_mstore_i256,
                    64 => .evex_mstore_i512,
                    else => return error.Unsupported,
                },
            };
            return emit(b, block, op, &.{ value, addr }, &.{0});
        }

        pub fn address(b: *Builder, block: u32, dst: u32, at: convention.Base, disp: u32) select.Error!void {
            return switch (at) {
                .incoming => emit(b, block, .incoming_addr, &.{dst}, &.{x64.incoming_offset + @as(i64, disp)}),
                .frame => emit(b, block, .faddr, &.{dst}, &.{disp}),
                .outgoing => emit(b, block, .outgoing_addr, &.{dst}, &.{disp}),
                .pointer => error.Unsupported,
            };
        }

        pub fn shiftLeft(b: *Builder, block: u32, dst: u32, src: u32, amount: u32) select.Error!void {
            return emit(b, block, .shl_imm, &.{ dst, src }, &.{amount});
        }

        pub fn shiftRight(b: *Builder, block: u32, dst: u32, src: u32, amount: u32) select.Error!void {
            return emit(b, block, .shr_imm, &.{ dst, src }, &.{amount});
        }

        pub fn merge(b: *Builder, block: u32, dst: u32, x: u32, y: u32) select.Error!void {
            return emit(b, block, .alu_or, &.{ dst, x, y }, &.{});
        }

        pub fn toInteger(b: *Builder, block: u32, dst: u32, src: u32) select.Error!void {
            const op: x64.Op = switch (profile) {
                .x86_64_v2 => .movq_rx,
                .x86_64_v3 => .vex_movq_rx,
                .x86_64_v4 => .evex_movq_rx,
            };
            return emit(b, block, op, &.{ dst, src }, &.{});
        }

        pub fn toVector(b: *Builder, block: u32, dst: u32, src: u32) select.Error!void {
            const op: x64.Op = switch (profile) {
                .x86_64_v2 => .movq_xr,
                .x86_64_v3 => .vex_movq_xr,
                .x86_64_v4 => .evex_movq_xr,
            };
            return emit(b, block, op, &.{ dst, src }, &.{});
        }

        pub fn constant(b: *Builder, block: u32, dst: u32, value: i64) select.Error!void {
            return emit(b, block, x64.movImm(value), &.{dst}, &.{value});
        }

        pub fn argsAt(b: *Builder, block: u32, placed: []const x64.Placed, objects: u32) select.Error!void {
            return x64.argsAt(b, block, placed, objects);
        }

        pub fn retAt(b: *Builder, block: u32, placed: []const x64.Placed) select.Error!void {
            return x64.retAt(b, block, placed);
        }

        pub fn reserve(b: *Builder, block: u32, objects: u32, outgoing: u32) select.Error!void {
            return x64.reserve(b, block, objects, outgoing);
        }

        pub fn callAt(b: *Builder, block: u32, defs: []const x64.Placed, uses: []const x64.Placed, symbol: u32, float_bits: u16) select.Error!void {
            return x64.callAtProfile(b, block, .call_direct, defs, uses, symbol, float_bits, profile);
        }

        pub fn callAtTable(b: *Builder, block: u32, table: *const abi.ConvTable, defs: []const x64.Placed, uses: []const x64.Placed, symbol: u32, float_bits: u16) select.Error!void {
            return x64.callAtTableProfile(b, block, table, .call_direct, defs, uses, symbol, float_bits, profile);
        }

        pub fn callIndirectAt(b: *Builder, block: u32, defs: []const x64.Placed, uses: []const x64.Placed, callee: u32, float_bits: u16) select.Error!void {
            return x64.callIndirectAtProfile(b, block, defs, uses, callee, float_bits, profile);
        }

        pub fn callIndirectAtTable(b: *Builder, block: u32, table: *const abi.ConvTable, defs: []const x64.Placed, uses: []const x64.Placed, callee: u32, float_bits: u16) select.Error!void {
            return x64.callIndirectAtTableProfile(b, block, table, defs, uses, callee, float_bits, profile);
        }

        pub fn tailAt(b: *Builder, block: u32, uses: []const x64.Placed, symbol: u32) select.Error!void {
            return x64.jmpDirectAt(b, block, uses, symbol);
        }

        pub fn tailIndirectAt(b: *Builder, block: u32, uses: []const x64.Placed, callee: u32) select.Error!void {
            return x64.jmpIndirectAt(b, block, uses, callee);
        }

        pub fn syscallAt(b: *Builder, block: u32, defs: []const x64.Placed, uses: []const x64.Placed, float_bits: u16) select.Error!void {
            if (platform != &abi.x86_64.linux) return error.Unsupported;
            return x64.systemCallAtProfile(b, block, platform.conventions[low.module.conv_syscall], defs, uses, float_bits, profile);
        }

        pub fn stackPtrAt(b: *Builder, block: u32, dst: u32) select.Error!void {
            return emit(b, block, .mov_from_sp, &.{dst}, &.{});
        }

        pub fn nopImm32At(b: *Builder, block: u32, disp: i32) select.Error!void {
            return x64.inst(b, block, .nop_imm32, &.{}, disp);
        }

        pub fn pauseAt(b: *Builder, block: u32) select.Error!void {
            return x64.inst(b, block, .pause, &.{}, 0);
        }

        pub fn tlsLoadAt(b: *Builder, block: u32, dst: u32, disp: i32) select.Error!void {
            if (platform != &abi.x86_64.linux) return error.Unsupported;
            return emit(b, block, .tls_load_fs, &.{dst}, &.{disp});
        }

        pub fn tlsIncAt(b: *Builder, block: u32, disp: i32) select.Error!void {
            if (platform != &abi.x86_64.linux) return error.Unsupported;
            return emit(b, block, .tls_inc_fs, &.{}, &.{disp});
        }
    };
}
const g = x64.gpr;
const gprs = [_]low.Type{ .i1, .i32, .i64, .ptr };
const narrow = [_]low.Type{ .i8, .i16 };
const store_orders = [_]low.op.Ordering{ .plain, .relaxed, .acquire, .release, .acq_rel };
const load_orders = store_orders ++ [_]low.op.Ordering{.seq_cst};
const plain_loads = [_]low.op.Ordering{ .plain, .relaxed };

fn asNarrow(comptime T: type) fn (i64) i64 {
    return struct {
        fn f(v: i64) i64 {
            return @as(T, @truncate(v));
        }
    }.f;
}

fn isUnsignedOrEq(value: i64) bool {
    const c: low.op.IntCond = @fromBackingInt(@as(u8, @intCast(value)));
    return switch (c) {
        .eq, .ne, .ult, .ule, .ugt, .uge => true,
        else => false,
    };
}

fn powerOfTwoGe128(comptime max_shift: u6) fn (i64) bool {
    return struct {
        fn check(value: i64) bool {
            if (value < 128) return false;
            const u: u64 = @intCast(value);
            return std.math.isPowerOfTwo(u) and std.math.log2_int(u64, u) <= max_shift;
        }
    }.check;
}

fn powerOfTwo(value: i64) bool {
    return value >= 4 and std.math.isPowerOfTwo(value);
}

fn powerOfTwoU32(value: i64) bool {
    return value >= 2 and value <= 0x4000_0000 and std.math.isPowerOfTwo(@as(u64, @intCast(value)));
}

fn wholePower(value: i64) bool {
    return value >= 1 and std.math.isPowerOfTwo(value);
}

fn below(value: i64) i64 {
    return value - 1;
}

fn unsignedPower(comptime bits: u7) select.Bound {
    return .{ .capture = 1, .fit = .{ .bits = bits, .predicate = wholePower } };
}

fn log2(value: i64) i64 {
    return std.math.log2_int(u64, @intCast(value));
}

fn sign(value: i64) i64 {
    return 64 - log2(value);
}

fn isEqOrNe(value: i64) bool {
    return value == @backingInt(low.op.IntCond.eq) or value == @backingInt(low.op.IntCond.ne);
}

fn isSignedOrEq(value: i64) bool {
    const c: low.op.IntCond = @fromBackingInt(@as(u8, @intCast(value)));
    return switch (c) {
        .eq, .ne, .slt, .sle, .sgt, .sge => true,
        else => false,
    };
}

fn negated(value: i64) i64 {
    return -value;
}

fn within(comptime bits: u7) select.Bound {
    return .{ .capture = 1, .fit = .{ .bits = bits, .predicate = powerOfTwo } };
}

fn named(comptime name: []const u8) Op {
    return @field(Op, name);
}

fn fromMask(comptime op: low.Op, comptime ty: low.Type) Pat {
    return converts(op, ty, &.{ty.withElement(.i1)});
}

fn converts(comptime op: low.Op, comptime ty: low.Type, comptime of: []const low.Type) Pat {
    return .{ .node = .{ .op = op, .ty = ty, .of = of, .args = &.{any(0)} } };
}

const unary = &[_]select.Reg{ .result, .{ .cap = 0 } };
const binary = &[_]select.Reg{ .result, .{ .cap = 0 }, .{ .cap = 1 } };

fn preservesCount(comptime op: low.Op, comptime ty: low.Type) fn (i64) bool {
    const known = low.fact.IntFact.deriveUnary(op, ty, .top(ty));
    const bits = ty.mask() & ~known.bits.zero;
    return struct {
        fn check(mask: i64) bool {
            return @as(u64, @bitCast(mask)) & bits == bits;
        }
    }.check;
}

fn familyWith(comptime ty: low.Type, comptime of: []const low.Type, comptime x: []const u8, comptime float_prefix: []const u8, comptime bmi2: bool) []const Rule {
    const label = @tagName(ty) ++ " ";
    var out: []const Rule = &.{};
    for ([_]Rule{
        .{ .name = label ++ "leading zeros", .match = node(.clz, ty, &.{any(0)}), .emit = if (bmi2) named("lzcnt" ++ x) else named("clz" ++ x), .regs = if (bmi2) unary else &.{ .result, .{ .temp = g }, .{ .cap = 0 } } },
        .{ .name = label ++ "trailing zeros", .match = node(.ctz, ty, &.{any(0)}), .emit = if (bmi2) named("tzcnt" ++ x) else named("ctz" ++ x), .regs = if (bmi2) unary else &.{ .result, .{ .temp = g }, .{ .cap = 0 } } },
        .{ .name = label ++ "population count", .match = node(.popcnt, ty, &.{any(0)}), .emit = named("popcnt" ++ x), .regs = unary },
    }) |count| {
        var masked = count;
        masked.name = count.name ++ " preserving mask";
        masked.match = node(.@"and", ty, &.{ count.match, konst(1) });
        masked.fits = &.{.{ .capture = 1, .fit = .{ .predicate = preservesCount(count.match.node.op, ty) } }};
        out = out ++ &[_]Rule{ count, masked };
        if (ty == .i64) {
            masked.name = count.name ++ " truncated with preserving mask";
            masked.match = node(.@"and", .i32, &.{ node(.trunc, .i32, &.{count.match}), konst(1) });
            out = out ++ &[_]Rule{masked};
        }
    }
    for ([_]struct { low.Op, []const u8 }{ .{ .add, "add" }, .{ .sub, "sub" }, .{ .@"and", "and" }, .{ .@"or", "or" }, .{ .xor, "xor" } }) |a| out = out ++ &[_]Rule{
        .{ .name = label ++ a[1] ++ " constant 8", .match = node(a[0], ty, &.{ any(0), konst(1) }), .emit = named("alu" ++ x ++ "_imm8_" ++ a[1]), .regs = unary, .imms = &.{.{ .cap = 1 }}, .zero = .result },
        .{ .name = label ++ a[1] ++ " constant 32", .match = node(a[0], ty, &.{ any(0), konst(1) }), .emit = named("alu" ++ x ++ "_imm32_" ++ a[1]), .regs = unary, .imms = &.{.{ .cap = 1 }}, .zero = .result },
        .{ .name = label ++ a[1], .match = node(a[0], ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_" ++ a[1]), .regs = binary, .zero = .result },
    };
    if (bmi2) {
        out = out ++ &[_]Rule{
            .{ .name = label ++ "and-not", .match = node(.@"and", ty, &.{ any(0), node(.xor, ty, &.{ any(1), konst(2) }) }), .emit = named("andn" ++ x), .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 0 } }, .fits = &.{exactly(2, -1)}, .zero = .result },
        };
    }
    for ([_]struct { low.Op, []const u8, []const u8 }{ .{ .shl, "shl", "shlx" }, .{ .lshr, "shr", "shrx" }, .{ .ashr, "sar", "sarx" } }) |s| out = out ++ &[_]Rule{
        .{ .name = label ++ s[1] ++ " by constant", .match = node(s[0], ty, &.{ any(0), konst(1) }), .emit = named(s[1] ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .cap = 1 }} },
        .{ .name = label ++ s[1], .match = node(s[0], ty, &.{ any(0), any(1) }), .emit = if (bmi2) named(s[2] ++ x) else named(s[1] ++ x ++ "_cl"), .regs = binary },
    };
    const ovf_cond: select.Imm = .{ .lit = @backingInt(x64.Condition.o) };
    const carry_cond: select.Imm = .{ .lit = @backingInt(x64.Condition.b) };
    const imm_sep = if (x.len == 0) "" else x ++ "_";
    for ([_]struct { low.Op, low.Op, []const u8 }{ .{ .add, .saddo, "add" }, .{ .sub, .ssubo, "sub" } }) |o| {
        for ([_][]const u8{ "8", "32" }) |w| out = out ++ &[_]Rule{
            .{ .name = label ++ o[2] ++ " constant " ++ w ++ " with its overflow bit", .match = node(o[0], ty, &.{ any(0), konst(1) }), .partner = .{ .node = .{ .op = o[1], .of = &.{ty}, .args = &.{ any(0), konst(1) } } }, .emit = named("flagged_imm_" ++ o[2] ++ imm_sep ++ w), .regs = &.{ .result, .partner, .{ .cap = 0 } }, .imms = &.{.{ .cap = 1 }}, .leaves = .{ .who = .partner, .cond = ovf_cond }, .flag_only = .{ .emit = named("alu" ++ x ++ "_imm" ++ w ++ "_" ++ o[2]), .regs = unary, .imms = &.{.{ .cap = 1 }} } },
            .{ .name = label ++ o[2] ++ " constant " ++ w ++ " overflow bit", .match = .{ .node = .{ .op = o[1], .of = &.{ty}, .args = &.{ any(0), konst(1) } } }, .emit = named("flagged_imm_" ++ o[2] ++ imm_sep ++ w), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 } }, .imms = &.{.{ .cap = 1 }}, .leaves = .{ .who = .result, .cond = ovf_cond }, .flag_only = .{ .emit = named("alu" ++ x ++ "_imm" ++ w ++ "_" ++ o[2]), .regs = &.{ .{ .temp = g }, .{ .cap = 0 } }, .imms = &.{.{ .cap = 1 }} } },
        };
    }
    for ([_]struct { low.Op, low.Op, []const u8, []const u8 }{ .{ .add, .uaddo, "uadd", "add" }, .{ .sub, .usubo, "usub", "sub" } }) |o| {
        for ([_][]const u8{ "8", "32" }) |w| out = out ++ &[_]Rule{
            .{ .name = label ++ o[2] ++ " constant " ++ w ++ " with its carry", .match = node(o[0], ty, &.{ any(0), konst(1) }), .partner = .{ .node = .{ .op = o[1], .of = &.{ty}, .args = &.{ any(0), konst(1) } } }, .emit = named("flagged_imm_" ++ o[2] ++ imm_sep ++ w), .regs = &.{ .result, .partner, .{ .cap = 0 } }, .imms = &.{.{ .cap = 1 }}, .leaves = .{ .who = .partner, .cond = carry_cond }, .flag_only = .{ .emit = named("alu" ++ x ++ "_imm" ++ w ++ "_" ++ o[3]), .regs = unary, .imms = &.{.{ .cap = 1 }} } },
            .{ .name = label ++ o[2] ++ " constant " ++ w ++ " carry bit", .match = .{ .node = .{ .op = o[1], .of = &.{ty}, .args = &.{ any(0), konst(1) } } }, .emit = named("flagged_imm_" ++ o[2] ++ imm_sep ++ w), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 } }, .imms = &.{.{ .cap = 1 }}, .leaves = .{ .who = .result, .cond = carry_cond }, .flag_only = .{ .emit = named("alu" ++ x ++ "_imm" ++ w ++ "_" ++ o[3]), .regs = &.{ .{ .temp = g }, .{ .cap = 0 } }, .imms = &.{.{ .cap = 1 }} } },
        };
    }
    for ([_]struct { low.Op, low.Op, []const u8 }{ .{ .add, .saddo, "add" }, .{ .sub, .ssubo, "sub" }, .{ .mul, .smulo, "imul" } }) |o| out = out ++ &[_]Rule{
        .{ .name = label ++ o[2] ++ " with its overflow bit", .match = node(o[0], ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = o[1], .of = &.{ty}, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_" ++ o[2] ++ x), .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .partner, .cond = ovf_cond }, .flag_only = .{ .emit = named("alu" ++ x ++ "_" ++ o[2]), .regs = binary } },
        .{ .name = label ++ o[2] ++ " overflow bit", .match = .{ .node = .{ .op = o[1], .of = &.{ty}, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_" ++ o[2] ++ x), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = ovf_cond }, .flag_only = .{ .emit = named("alu" ++ x ++ "_" ++ o[2]), .regs = &.{ .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
    };
    return out ++ &[_]Rule{
        .{ .name = label ++ "mul constant 8", .match = node(.mul, ty, &.{ any(0), konst(1) }), .emit = named("imul" ++ x ++ "_imm8"), .regs = unary, .imms = &.{.{ .cap = 1 }} },
        .{ .name = label ++ "mul constant 32", .match = node(.mul, ty, &.{ any(0), konst(1) }), .emit = named("imul" ++ x ++ "_imm32"), .regs = unary, .imms = &.{.{ .cap = 1 }} },
        .{ .name = label ++ "mul", .match = node(.mul, ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_imul"), .regs = binary },
        .{ .name = label ++ "complement", .match = node(.xor, ty, &.{ any(0), konst(1) }), .emit = named("not" ++ x), .regs = unary, .fits = &.{exactly(1, -1)} },
        .{ .name = label ++ "negation", .match = node(.sub, ty, &.{ konst(1), any(0) }), .emit = named("neg" ++ x), .regs = unary, .fits = &.{exactly(1, 0)}, .zero = .result },
        .{ .name = label ++ "unsigned quotient by a power of two", .match = node(.udiv, ty, &.{ any(0), konst(1) }), .emit = named("shr" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = log2 } }}, .fits = &.{unsignedPower(64)} },
        .{ .name = label ++ "unsigned remainder by a power of two", .match = node(.urem, ty, &.{ any(0), konst(1) }), .emit = named("alu" ++ x ++ "_imm32_and"), .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = below } }}, .fits = &.{unsignedPower(32)}, .zero = .result },
        .{ .name = label ++ "signed quotient", .match = .{ .node = .{ .op = .sdiv, .ty = ty, .guarded = true, .args = &.{ any(0), any(1) } } }, .emit = named("idiv" ++ x), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } },
        .{ .name = label ++ "signed remainder", .match = .{ .node = .{ .op = .srem, .ty = ty, .guarded = true, .args = &.{ any(0), any(1) } } }, .emit = named("idiv" ++ x), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } } },
        .{ .name = label ++ "unsigned quotient", .match = .{ .node = .{ .op = .udiv, .ty = ty, .guarded = true, .args = &.{ any(0), any(1) } } }, .emit = named("udiv" ++ x), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } },
        .{ .name = label ++ "unsigned remainder", .match = .{ .node = .{ .op = .urem, .ty = ty, .guarded = true, .args = &.{ any(0), any(1) } } }, .emit = named("udiv" ++ x), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } } },
        .{ .name = label ++ "byte swap", .match = node(.bswap, ty, &.{any(0)}), .emit = named("bswap" ++ x), .regs = unary },
        .{ .name = label ++ "rotate left by constant", .match = node(.rotl, ty, &.{ any(0), konst(1) }), .emit = named("rol" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .cap = 1 }} },
        .{ .name = label ++ "rotate left", .match = node(.rotl, ty, &.{ any(0), any(1) }), .emit = named("rol" ++ x ++ "_cl"), .regs = binary },
        .{ .name = label ++ "rotate right by constant", .match = node(.rotr, ty, &.{ any(0), konst(1) }), .emit = if (bmi2) named("rorx" ++ x) else named("ror" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .cap = 1 }} },
        .{ .name = label ++ "rotate right", .match = node(.rotr, ty, &.{ any(0), any(1) }), .emit = named("ror" ++ x ++ "_cl"), .regs = binary },
        .{ .name = label ++ "add with its carry", .match = node(.add, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .uaddo, .of = &.{ty}, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_uadd" ++ x), .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .partner, .cond = carry_cond }, .flag_only = .{ .emit = named("alu" ++ x ++ "_add"), .regs = binary } },
        .{ .name = label ++ "carry of add", .match = .{ .node = .{ .op = .uaddo, .of = &.{ty}, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_uadd" ++ x), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = carry_cond }, .flag_only = .{ .emit = named("alu" ++ x ++ "_add"), .regs = &.{ .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
        .{ .name = label ++ "sub with its borrow", .match = node(.sub, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .usubo, .of = &.{ty}, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_usub" ++ x), .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .partner, .cond = carry_cond }, .flag_only = .{ .emit = named("alu" ++ x ++ "_sub"), .regs = binary } },
        .{ .name = label ++ "borrow of sub", .match = .{ .node = .{ .op = .usubo, .of = &.{ty}, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_usub" ++ x), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = carry_cond }, .flag_only = .{ .emit = named("alu" ++ x ++ "_sub"), .regs = &.{ .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
        .{ .name = label ++ "mul with its unsigned overflow", .match = node(.mul, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .umulo, .of = &.{ty}, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_mul" ++ x), .regs = &.{ .result, .partner, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .partner, .cond = ovf_cond }, .flag_only = .{ .emit = named("mul_ovf" ++ x), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
        .{ .name = label ++ "unsigned overflow of mul", .match = .{ .node = .{ .op = .umulo, .of = &.{ty}, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_mul" ++ x), .regs = &.{ .{ .temp = g }, .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = ovf_cond }, .flag_only = .{ .emit = named("mul_ovf" ++ x), .regs = &.{ .{ .temp = g }, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
        .{ .name = label ++ "compare with constant 8", .match = select.icmp(2, of, &.{ any(0), konst(1) }), .emit = named("cmp" ++ x ++ "_imm8_set"), .regs = unary, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .zero_read = .{ .value = 0, .constant = 1, .cond = 2, .emit = .setcc_r, .regs = &.{.result} }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = named("cmp" ++ x ++ "_imm8"), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }} } },
        .{ .name = label ++ "compare with constant 32", .match = select.icmp(2, of, &.{ any(0), konst(1) }), .emit = named("cmp" ++ x ++ "_imm32_set"), .regs = unary, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = named("cmp" ++ x ++ "_imm32"), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }} } },
        .{ .name = label ++ "compare", .match = select.icmp(2, of, &.{ any(0), any(1) }), .emit = named("cmp" ++ x ++ "_set"), .regs = binary, .imms = &.{.{ .cond = 2 }}, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = named("cmp" ++ x), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } } } },
        .{ .name = label ++ "branch on compare with constant 8", .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ any(0), konst(1) })}), .emit = named("cmp" ++ x ++ "_imm8_jcc"), .regs = &.{.{ .cap = 0 }}, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .zero_read = .{ .value = 0, .constant = 1, .cond = 2, .emit = .jcc } },
        .{ .name = label ++ "branch on compare with constant 32", .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ any(0), konst(1) })}), .emit = named("cmp" ++ x ++ "_imm32_jcc"), .regs = &.{.{ .cap = 0 }}, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } } },
        .{ .name = label ++ "branch on compare", .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ any(0), any(1) })}), .emit = named("cmp" ++ x ++ "_jcc"), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .cond = 2 }} },
    } ++ comparedSelects(label, of, x, float_prefix) ++ if (ty == .i64) common_folded_i64 else common_folded_i32;
}

const common_folded_i64 = foldedAluAndCmp(.i64, &.{ .i64, .ptr }, "");
const common_folded_i32 = foldedAluAndCmp(.i32, &.{.i32}, "32");

const MemPat = struct { name: []const u8, pat: Pat, regs: []const select.Reg, disp: select.Imm, fits: []const select.Bound, kind: enum { f, m, mi, mo } };
const folded_base = [_]MemPat{
    .{ .name = "frame", .pat = slot(0), .regs = &.{}, .disp = .{ .cap = 0 }, .fits = &.{}, .kind = .f },
    .{ .name = "frame displaced", .pat = node(.ptr_add, null, &.{ slot(0), konst(1) }), .regs = &.{}, .disp = .{ .sum = .{ 0, 1 } }, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 31 } }}, .kind = .f },
    .{ .name = "pointer", .pat = any(0), .regs = &.{.{ .cap = 0 }}, .disp = .{ .lit = 0 }, .fits = &.{}, .kind = .m },
    .{ .name = "pointer displaced", .pat = node(.ptr_add, null, &.{ any(0), konst(1) }), .regs = &.{.{ .cap = 0 }}, .disp = .{ .cap = 1 }, .fits = &.{}, .kind = .m },
    .{ .name = "pointer offset", .pat = node(.ptr_add, null, &.{ any(0), any(1) }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .disp = .{ .lit = 0 }, .fits = &.{}, .kind = .mo },
    .{ .name = "pointer displaced offset", .pat = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), konst(3) }), any(1) }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .disp = .{ .cap = 3 }, .fits = &.{}, .kind = .mo },
    .{ .name = "pointer outer-displaced offset", .pat = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), any(1) }), konst(3) }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .disp = .{ .cap = 3 }, .fits = &.{}, .kind = .mo },
};

fn foldedIndexes(comptime scale: i64) [3]MemPat {
    comptime {
        var out: [3]MemPat = undefined;
        for (scaledPointers(scale), &out) |at, *mp| {
            mp.* = .{ .name = at.name, .pat = at.pat, .regs = at.regs, .disp = at.disp, .fits = at.fits, .kind = .mi };
        }
        return out;
    }
}

fn foldedAluAndCmp(comptime ty: low.Type, comptime of: []const low.Type, comptime x: []const u8) []const Rule {
    comptime {
        @setEvalBranchQuota(100_000);
        const label = @tagName(ty) ++ " ";
        const bytes = ty.bytes();
        const scale: i64 = if (bytes == 8) 3 else 2;
        const loadOf = struct {
            fn single(comptime addr: Pat) Pat {
                return .{ .node = .{ .op = .load, .ty = ty, .width = bytes, .orders = &plain_loads, .args = &.{addr} } };
            }
            fn among(comptime addr: Pat) Pat {
                return .{ .node = .{ .op = .load, .among = of, .width = bytes, .orders = &plain_loads, .args = &.{addr} } };
            }
        };
        const mem_pats = folded_base ++ [_]MemPat{
            .{ .name = "pointer added-displaced offset", .pat = node(.ptr_add, null, &.{ any(0), node(.add, .i64, &.{ any(1), konst(3) }) }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .disp = .{ .cap = 3 }, .fits = &.{}, .kind = .mo },
        } ++ foldedIndexes(scale);
        var buf: [192]Rule = undefined;
        var len: usize = 0;
        for ([_]struct { low.Op, []const u8, bool }{ .{ .add, "add", true }, .{ .sub, "sub", true }, .{ .mul, "imul", true }, .{ .@"and", "and", false }, .{ .@"or", "or", false }, .{ .xor, "xor", false } }) |a| {
            const slice = if (a[2]) mem_pats[0..] else mem_pats[0..4];
            for (slice) |mp| {
                const stem = switch (mp.kind) {
                    .f => "_f_",
                    .m => "_m_",
                    .mi => "_mi_",
                    .mo => "_mo_",
                };
                buf[len] = .{
                    .name = label ++ a[1] ++ " folded " ++ mp.name,
                    .match = node(a[0], ty, &.{ any(4), loadOf.single(mp.pat) }),
                    .emit = named("alu" ++ x ++ stem ++ a[1]),
                    .regs = &[_]select.Reg{ .result, .{ .cap = 4 } } ++ mp.regs,
                    .imms = &.{mp.disp},
                    .fits = mp.fits,
                    .zero = if (a[0] == .mul) null else .result,
                };
                len += 1;
            }
        }
        const cmp_pats = mem_pats[0..4];
        for (cmp_pats) |mp| {
            const is_frame = mp.kind == .f;
            const rm_stem = if (is_frame) "_rf_" else "_rm_";
            const mr_stem = if (is_frame) "_fr_" else "_mr_";
            const imm_stem = if (is_frame) "_f_" else "_m_";
            const rm_fo = if (is_frame) "_rf" else "_rm";
            const mr_fo = if (is_frame) "_fr" else "_mr";
            const imm_fo = if (is_frame) "_f_imm8" else "_m_imm8";
            const added = [_]Rule{
                .{ .name = label ++ "branch on cmp reg, " ++ mp.name, .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ any(4), loadOf.among(mp.pat) })}), .emit = named("cmp" ++ x ++ rm_stem ++ "jcc"), .regs = &[_]select.Reg{.{ .cap = 4 }} ++ mp.regs, .imms = &.{ .{ .cond = 2 }, mp.disp }, .fits = mp.fits },
                .{ .name = label ++ "branch on cmp " ++ mp.name ++ ", reg", .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ loadOf.among(mp.pat), any(4) })}), .emit = named("cmp" ++ x ++ mr_stem ++ "jcc"), .regs = mp.regs ++ &[_]select.Reg{.{ .cap = 4 }}, .imms = &.{ .{ .cond = 2 }, mp.disp }, .fits = mp.fits },
                .{ .name = label ++ "cmp reg, " ++ mp.name, .match = select.icmp(2, of, &.{ any(4), loadOf.among(mp.pat) }), .emit = named("cmp" ++ x ++ rm_stem ++ "set"), .regs = &[_]select.Reg{ .result, .{ .cap = 4 } } ++ mp.regs, .imms = &.{ .{ .cond = 2 }, mp.disp }, .fits = mp.fits, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = named("cmp" ++ x ++ rm_fo), .regs = &[_]select.Reg{.{ .cap = 4 }} ++ mp.regs, .imms = &.{mp.disp} } },
                .{ .name = label ++ "cmp " ++ mp.name ++ ", reg", .match = select.icmp(2, of, &.{ loadOf.among(mp.pat), any(4) }), .emit = named("cmp" ++ x ++ mr_stem ++ "set"), .regs = &[_]select.Reg{.result} ++ mp.regs ++ &[_]select.Reg{.{ .cap = 4 }}, .imms = &.{ .{ .cond = 2 }, mp.disp }, .fits = mp.fits, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = named("cmp" ++ x ++ mr_fo), .regs = mp.regs ++ &[_]select.Reg{.{ .cap = 4 }}, .imms = &.{mp.disp} } },
                .{ .name = label ++ "branch on cmp " ++ mp.name ++ ", imm8", .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ loadOf.among(mp.pat), konst(3) })}), .emit = named("cmp" ++ x ++ imm_stem ++ "imm8_jcc"), .regs = mp.regs, .imms = &.{ .{ .cond = 2 }, mp.disp, .{ .cap = 3 } }, .fits = mp.fits },
                .{ .name = label ++ "cmp " ++ mp.name ++ ", imm8", .match = select.icmp(2, of, &.{ loadOf.among(mp.pat), konst(3) }), .emit = named("cmp" ++ x ++ imm_stem ++ "imm8_set"), .regs = &[_]select.Reg{.result} ++ mp.regs, .imms = &.{ .{ .cond = 2 }, mp.disp, .{ .cap = 3 } }, .fits = mp.fits, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = named("cmp" ++ x ++ imm_fo), .regs = mp.regs, .imms = &.{ mp.disp, .{ .cap = 3 } } } },
            };
            for (added) |r| {
                buf[len] = r;
                len += 1;
            }
        }
        buf[len] = .{ .name = label ++ "branch on cmp pointer, imm32", .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ loadOf.among(any(0)), konst(3) })}), .emit = named("cmp" ++ x ++ "_m0_imm32_jcc"), .regs = &.{.{ .cap = 0 }}, .imms = &.{ .{ .cond = 2 }, .{ .cap = 3 } } };
        len += 1;
        buf[len] = .{ .name = label ++ "cmp pointer, imm32", .match = select.icmp(2, of, &.{ loadOf.among(any(0)), konst(3) }), .emit = named("cmp" ++ x ++ "_m0_imm32_set"), .regs = &.{ .result, .{ .cap = 0 } }, .imms = &.{ .{ .cond = 2 }, .{ .cap = 3 } }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = named("cmp" ++ x ++ "_m0_imm32"), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 3 }} } };
        len += 1;
        for ([_]struct { u16, []const u8, u7, *const fn (i64) i64 }{ .{ 1, "8", 8, asNarrow(i8) }, .{ 2, "16", 16, asNarrow(i16) } }) |w| {
            const narrow_cond: select.Bound = .{ .capture = 4, .fit = .{ .bits = 4, .signed = false, .predicate = isUnsignedOrEq } };
            const narrow_imm: select.Bound = .{ .capture = 5, .fit = .{ .bits = w[2], .signed = false } };
            const narrow_pats = folded_base ++ (if (w[0] == 2) foldedIndexes(1) else [_]MemPat{});
            for (narrow_pats) |mp| {
                const narrow_load: Pat = .{ .node = .{ .op = .load, .ty = ty, .width = w[0], .sign = false, .orders = &plain_loads, .args = &.{mp.pat} } };
                const stem = "cmp" ++ w[1] ++ "_" ++ @tagName(mp.kind) ++ "_imm";
                const imm: select.Imm = .{ .map = .{ .capture = 5, .function = w[3] } };
                const fits = mp.fits ++ &[_]select.Bound{ narrow_cond, narrow_imm };
                const compare = select.icmp(4, of, &.{ narrow_load, konst(5) });
                const narrow_rules = [_]Rule{
                    .{ .name = label ++ "branch on cmp" ++ w[1] ++ " " ++ mp.name ++ ", imm", .match = node(.cond_br, null, &.{compare}), .emit = named(stem ++ "_jcc"), .regs = mp.regs, .imms = &.{ .{ .cond = 4 }, mp.disp, imm }, .fits = fits },
                    .{ .name = label ++ "cmp" ++ w[1] ++ " " ++ mp.name ++ ", imm", .match = compare, .emit = named(stem ++ "_set"), .regs = &[_]select.Reg{.result} ++ mp.regs, .imms = &.{ .{ .cond = 4 }, mp.disp, imm }, .fits = fits, .leaves = .{ .who = .result, .cond = .{ .cond = 4 } }, .flag_only = .{ .emit = named(stem), .regs = mp.regs, .imms = &.{ mp.disp, imm } } },
                };
                for (narrow_rules) |r| {
                    buf[len] = r;
                    len += 1;
                }
            }
        }
        const final = buf[0..len].*;
        return &final;
    }
}

fn comparedSelects(comptime label: []const u8, comptime of: []const low.Type, comptime x: []const u8, comptime float_prefix: []const u8) []const Rule {
    var out: []const Rule = &.{};
    for ([_]struct { []const u8, []const low.Type, []const u8, []const u8, select.Imm }{
        .{ "select on ", &gprs, "", "_select", .{ .cond = 4 } },
        .{ "select between floats on ", &.{ .f32, .f64 }, float_prefix, "_fselect", .{ .inverse = 4 } },
    }) |s| out = out ++ &[_]Rule{
        .{ .name = label ++ s[0] ++ "compare with constant 8", .match = .{ .node = .{ .op = .select, .among = s[1], .args = &.{ select.icmp(4, of, &.{ any(0), konst(1) }), any(2), any(3) } } }, .emit = named(s[2] ++ "cmp" ++ x ++ "_imm8" ++ s[3]), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{ s[4], .{ .cap = 1 } }, .zero_read = if (std.mem.eql(u8, s[3], "_select")) .{ .value = 0, .constant = 1, .cond = 4, .emit = .cmovcc_select, .regs = &.{ .result, .{ .cap = 2 }, .{ .cap = 3 } } } else null },
        .{ .name = label ++ s[0] ++ "compare with constant 32", .match = .{ .node = .{ .op = .select, .among = s[1], .args = &.{ select.icmp(4, of, &.{ any(0), konst(1) }), any(2), any(3) } } }, .emit = named(s[2] ++ "cmp" ++ x ++ "_imm32" ++ s[3]), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{ s[4], .{ .cap = 1 } } },
        .{ .name = label ++ s[0] ++ "compare", .match = .{ .node = .{ .op = .select, .among = s[1], .args = &.{ select.icmp(4, of, &.{ any(0), any(1) }), any(2), any(3) } } }, .emit = named(s[2] ++ "cmp" ++ x ++ s[3]), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{s[4]} },
    };
    return out;
}

const f32x4 = low.Type.vector(.f32, 4);
const f64x2 = low.Type.vector(.f64, 2);

const Lanes = struct {
    ty: low.Type,
    name: []const u8,
    spread: i64,
    reads: []const i64,
    inserts: []const struct { emit: Op, regs: []const select.Reg, imm: i64 },
};

const insert_lane = &[_]select.Reg{ .result, .{ .cap = 0 }, .{ .cap = 1 } };

const lanes = [_]Lanes{
    .{ .ty = f32x4, .name = "f32x4", .spread = 0x00, .reads = &.{ 0x00, 0x01, 0x02, 0x03 }, .inserts = &.{
        .{ .emit = .insert_f32x4, .regs = insert_lane, .imm = 0x00 },
        .{ .emit = .insert_f32x4, .regs = insert_lane, .imm = 0x10 },
        .{ .emit = .insert_f32x4, .regs = insert_lane, .imm = 0x20 },
        .{ .emit = .insert_f32x4, .regs = insert_lane, .imm = 0x30 },
    } },
    .{ .ty = f64x2, .name = "f64x2", .spread = 0x44, .reads = &.{ 0x44, 0xee }, .inserts = &.{
        .{ .emit = .blend_f64x2, .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 0 } }, .imm = 2 },
        .{ .emit = .blend_f64x2, .regs = insert_lane, .imm = 0 },
    } },
};

fn pshufd32(value: i64) i64 {
    const u: u64 = @bitCast(value);
    const m0 = (u >> 2) & 3;
    const m1 = (u >> 18) & 3;
    const m2 = (u >> 34) & 3;
    const m3 = (u >> 50) & 3;
    return @intCast(m0 | (m1 << 2) | (m2 << 4) | (m3 << 6));
}

fn pshufd64(value: i64) i64 {
    const u: u64 = @bitCast(value);
    const m0 = (u >> 3) & 1;
    const m1 = (u >> 35) & 1;
    return @intCast((2 * m0) | ((2 * m0 + 1) << 2) | ((2 * m1) << 4) | ((2 * m1 + 1) << 6));
}

fn isNonZero(value: i64) bool {
    return value != 0;
}

fn laneFamily(comptime v: Lanes) []const Rule {
    const n = v.name;
    const label = n ++ " ";
    var out: []const Rule = &.{
        .{ .name = label ++ "from one lane", .match = node(.splat, v.ty, &.{any(0)}), .emit = .lanes, .regs = unary, .imms = &.{.{ .lit = v.spread }} },
        .{ .name = label ++ "shuffle", .match = .{ .node = .{ .op = .shuffle, .ty = v.ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .lanes, .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = if (v.ty == f32x4) pshufd32 else pshufd64 } }} },
        .{ .name = label ++ "square root", .match = node(.fsqrt, v.ty, &.{any(0)}), .emit = named("sqrt_" ++ n), .regs = unary },
        .{ .name = label ++ "from its bits", .match = node(.bitcast, v.ty, &.{any(0)}), .emit = .copy, .regs = unary },
    };
    for (lane_predicates, 0..) |cond, predicate| out = out ++ &[_]Rule{.{
        .name = label ++ "lanes " ++ @tagName(cond),
        .match = select.fcmp(2, &.{v.ty}, &.{ any(0), any(1) }),
        .emit = named("cmp_" ++ n),
        .regs = binary,
        .imms = &.{.{ .lit = predicate }},
        .fits = &.{exactly(2, @backingInt(cond))},
    }};
    for ([_][]const u8{ "add", "sub", "mul", "div" }) |a| out = out ++ &[_]Rule{
        .{ .name = label ++ a, .match = node(@field(low.Op, "f" ++ a), v.ty, &.{ any(0), any(1) }), .emit = named(a ++ "_" ++ n), .regs = binary },
    };
    for (v.reads, 0..) |imm, k| out = out ++ &[_]Rule{if (k == 0) .{
        .name = label ++ "lane 0",
        .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
        .emit = .copy,
        .regs = unary,
        .fits = &.{exactly(1, 0)},
    } else .{
        .name = label ++ "lane " ++ std.fmt.comptimePrint("{d}", .{k}),
        .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
        .emit = .lanes,
        .regs = unary,
        .imms = &.{.{ .lit = imm }},
        .fits = &.{exactly(1, k)},
    }};
    for (v.inserts, 0..) |at, k| out = out ++ &[_]Rule{.{
        .name = label ++ "with lane " ++ std.fmt.comptimePrint("{d}", .{k}) ++ " replaced",
        .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } },
        .emit = at.emit,
        .regs = at.regs,
        .imms = &.{.{ .lit = at.imm }},
        .fits = &.{exactly(2, k)},
    }};
    for (laneAddresses(.{ .bytes = 16, .scale = 0, .name = "16" }, v.ty.element().bytes())) |at| out = out ++ &[_]Rule{
        .{ .name = "load " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = v.ty, .width = 16, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(at.prefix ++ "load" ++ indexed(at) ++ n), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
        .{ .name = "store " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = 16, .orders = &store_orders, .of = &.{v.ty}, .args = &.{ any(5), at.pat } } }, .emit = named(at.prefix ++ "store" ++ indexed(at) ++ n), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
    };
    return out;
}

const lane_predicates = [_]low.op.FloatCond{ .oeq, .olt, .ole, .uno, .une, .uge, .ugt, .ord };

const IntLanes = struct { ty: low.Type, name: []const u8, ops: []const low.Op, shifts: []const low.Op, temp: bool };

const int_lanes = [_]IntLanes{
    .{ .ty = low.Type.vector(.i8, 16), .name = "i8x16", .ops = &.{ .add, .sub, .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat, .smin, .smax, .umin, .umax }, .shifts = &.{}, .temp = true },
    .{ .ty = low.Type.vector(.i16, 8), .name = "i16x8", .ops = &.{ .add, .sub, .mul, .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat, .smin, .smax, .umin, .umax }, .shifts = &.{ .shl, .lshr, .ashr }, .temp = false },
    .{ .ty = low.Type.vector(.i32, 4), .name = "i32x4", .ops = &.{ .add, .sub, .mul, .smin, .smax, .umin, .umax }, .shifts = &.{ .shl, .lshr, .ashr }, .temp = false },
    .{ .ty = low.Type.vector(.i64, 2), .name = "i64x2", .ops = &.{ .add, .sub }, .shifts = &.{ .shl, .lshr }, .temp = false },
};

fn intLaneFamily(comptime v: IntLanes) []const Rule {
    comptime {
        const n = v.name;
        const label = n ++ " ";
        var out: []const Rule = &.{.{
            .name = label ++ "from one lane",
            .match = node(.splat, v.ty, &.{any(0)}),
            .emit = named("splat_" ++ n),
            .regs = if (v.temp) &.{ .result, .{ .cap = 0 }, .{ .temp = g } } else unary,
        }};
        if (v.ty == low.Type.vector(.i32, 4)) out = out ++ &[_]Rule{.{
            .name = label ++ "mul by power of two",
            .match = node(.mul, v.ty, &.{ any(0), node(.splat, v.ty, &.{konst(1)}) }),
            .emit = .shl_imm_i32x4,
            .regs = unary,
            .imms = &.{.{ .map = .{ .capture = 1, .function = log2 } }},
            .fits = &.{.{ .capture = 1, .fit = .{ .bits = 32, .signed = false, .predicate = powerOfTwoU32 } }},
        }};
        for (v.ops) |o| out = out ++ &[_]Rule{
            .{ .name = label ++ @tagName(o), .match = node(o, v.ty, &.{ any(0), any(1) }), .emit = named(@tagName(o) ++ "_" ++ n), .regs = binary },
        };
        if (v.shifts.len != 0) {
            const elem = v.ty.element();
            const mask_fn = if (elem == .i16) maskShift16 else if (elem == .i32) maskShift32 else maskShift64;
            for (v.shifts) |o| {
                const oname = @tagName(o);
                if (elem == .i16) out = out ++ &[_]Rule{
                    .{
                        .name = label ++ oname ++ " by truncated constant splat",
                        .match = node(o, v.ty, &.{ any(0), shiftSplat(v.ty, 1) }),
                        .emit = named(oname ++ "_imm_" ++ n),
                        .regs = unary,
                        .imms = &.{.{ .map = .{ .capture = 1, .function = mask_fn } }},
                    },
                    .{
                        .name = label ++ oname ++ " by truncated runtime splat",
                        .match = node(o, v.ty, &.{ any(0), node(.splat, v.ty, &.{node(.trunc, .i16, &.{any(1)})}) }),
                        .emit = named(oname ++ "_splat_" ++ n),
                        .regs = &.{ .result, .{ .temp = g }, .{ .temp = x64.xmm }, .{ .cap = 0 }, .{ .cap = 1 } },
                    },
                };
                out = out ++ &[_]Rule{
                    .{
                        .name = label ++ oname ++ " by constant splat",
                        .match = node(o, v.ty, &.{ any(0), node(.splat, v.ty, &.{konst(1)}) }),
                        .emit = named(oname ++ "_imm_" ++ n),
                        .regs = unary,
                        .imms = &.{.{ .map = .{ .capture = 1, .function = mask_fn } }},
                    },
                    .{
                        .name = label ++ oname ++ " by runtime splat",
                        .match = node(o, v.ty, &.{ any(0), node(.splat, v.ty, &.{any(1)}) }),
                        .emit = named(oname ++ "_splat_" ++ n),
                        .regs = &.{ .result, .{ .temp = g }, .{ .temp = x64.xmm }, .{ .cap = 0 }, .{ .cap = 1 } },
                    },
                    .{
                        .name = label ++ oname,
                        .match = node(o, v.ty, &.{ any(0), any(1) }),
                        .emit = named(oname ++ "_" ++ n),
                        .regs = &.{ .result, .{ .temp = g }, .{ .temp = x64.xmm }, .{ .cap = 0 }, .{ .cap = 1 } },
                    },
                };
            }
        }
        for ([_]struct { low.op.IntCond, []const u8 }{ .{ .eq, "cmpeq_" }, .{ .sgt, "cmpgt_" } }) |c| out = out ++ &[_]Rule{.{
            .name = label ++ "lanes " ++ @tagName(c[0]),
            .match = select.icmp(2, &.{v.ty}, &.{ any(0), any(1) }),
            .emit = named(c[1] ++ n),
            .regs = binary,
            .fits = &.{exactly(2, @backingInt(c[0]))},
        }};
        out = out ++ &[_]Rule{
            .{ .name = label ++ "from its mask", .match = fromMask(.sext, v.ty), .emit = .copy, .regs = unary },
            .{ .name = label ++ "from vector bitcast", .match = node(.bitcast, v.ty, &.{any(0)}), .emit = .copy, .regs = unary },
        };
        if (v.ty.element() == .i32 or v.ty.element() == .i64) {
            out = out ++ &[_]Rule{
                .{ .name = label ++ "shuffle", .match = .{ .node = .{ .op = .shuffle, .ty = v.ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .lanes, .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = if (v.ty.element() == .i32) pshufd32 else pshufd64 } }} },
            };
        } else {
            out = out ++ &[_]Rule{
                .{ .name = label ++ "shuffle", .match = .{ .node = .{ .op = .shuffle, .ty = v.ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .shuffle_i128, .regs = unary, .imms = &.{.{ .cap = 1 }} },
            };
        }
        if (v.ty == low.Type.vector(.i64, 2)) out = out ++ &[_]Rule{.{
            .name = label ++ "zero-high insert lane 0",
            .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ node(.splat, v.ty, &.{konst(0)}), any(1) } } },
            .emit = .movq_xr,
            .regs = &.{ .result, .{ .cap = 1 } },
            .fits = &.{ exactly(0, 0), exactly(2, 0) },
        }};
        out = out ++ &[_]Rule{
            .{
                .name = label ++ "one lane",
                .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                .emit = named("extract_" ++ n),
                .regs = unary,
                .imms = &.{.{ .cap = 1 }},
            },
            .{
                .name = label ++ "with one lane replaced",
                .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } },
                .emit = named("insert_" ++ n),
                .regs = binary,
                .imms = &.{.{ .cap = 2 }},
            },
        };
        return out;
    }
}

const int_vectors = [_]low.Type{ low.Type.vector(.i8, 16), low.Type.vector(.i16, 8), low.Type.vector(.i32, 4), low.Type.vector(.i64, 2) };

fn shiftSplat(comptime t: low.Type, comptime capture: u8) Pat {
    const imm = konst(capture);
    const count = if (t.element() == .i16) node(.trunc, .i16, &.{imm}) else imm;
    return node(.splat, t, &.{count});
}

fn rotateBytes(comptime bytes: u8, comptime shuffle: Op) []const Rule {
    var out: []const Rule = &.{};
    for ([_]low.Type{ .i16, .i32, .i64 }) |elem| {
        if (elem == .i16 and shuffle != .shuffle_i128) continue;
        const width = elem.bytes();
        const t = low.Type.vector(elem, bytes / width);
        const left = node(.shl, t, &.{ any(0), shiftSplat(t, 1) });
        const right = node(.lshr, t, &.{ any(0), shiftSplat(t, 2) });
        for (1..width) |n| {
            var mask: u64 = 0;
            for (0..16) |k| {
                const index = k / width * width + (k + n) % width;
                mask |= @as(u64, index) << @intCast(4 * k);
            }
            out = out ++ &[_]Rule{.{
                .name = std.fmt.comptimePrint("{s} rotate {d}-bit lanes right by {d} bytes", .{ @tagName(shuffle), 8 * width, n }),
                .match = node(.@"or", t, &.{ left, right }),
                .fits = &.{ exactly(1, 8 * (width - n)), exactly(2, 8 * n) },
                .emit = shuffle,
                .regs = unary,
                .imms = &.{.{ .lit = @bitCast(mask) }},
            }};
        }
    }
    return out;
}

fn constantSplats(comptime label: []const u8, comptime types: []const low.Type, comptime zero: Op, comptime ones: Op) []const Rule {
    const Fill = struct { name: []const u8, value: i64, op: Op };
    var out: []const Rule = &.{};
    for ([_]Fill{
        .{ .name = " zero", .value = 0, .op = zero },
        .{ .name = " ones", .value = -1, .op = ones },
    }) |fill| {
        for (select.laneConstant(0, fill.value)) |c| out = out ++ &[_]Rule{.{
            .name = label ++ fill.name ++ c.name,
            .match = .{ .node = .{ .op = .splat, .among = types, .args = &.{c.lane} } },
            .emit = fill.op,
            .regs = &.{.result},
            .fits = &.{c.fit},
        }};
    }
    return out;
}

fn intVectorFamily() []const Rule {
    comptime {
        var out: []const Rule = &.{};
        for ([_]low.Op{ .@"and", .@"or", .xor }) |o| out = out ++ &[_]Rule{
            .{ .name = "integer lanes " ++ @tagName(o), .match = .{ .node = .{ .op = o, .among = &int_vectors, .args = &.{ any(0), any(1) } } }, .emit = named(@tagName(o) ++ "_i128"), .regs = binary },
        };
        out = out ++ constantSplats("integer lanes", &int_vectors, .zero_i128, .ones_i128);
        for (select.ones(2)) |all| out = out ++ &[_]Rule{.{
            .name = "integer lanes and with the complement" ++ all.name,
            .match = .{ .node = .{ .op = .@"and", .among = &int_vectors, .args = &.{ any(0), node(.xor, null, &.{ any(1), node(.splat, null, &.{all.lane}) }) } } },
            .emit = .andn_i128,
            .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 0 } },
            .fits = &.{all.fit},
        }};
        for (laneAddresses(.{ .bytes = 16, .scale = 0, .name = "16" }, null)) |at| out = out ++ &[_]Rule{
            .{ .name = "load integer lanes, " ++ at.name, .match = .{ .node = .{ .op = .load, .among = &int_vectors, .width = 16, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(at.prefix ++ "load" ++ indexed(at) ++ "i128"), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
            .{ .name = "store integer lanes, " ++ at.name, .match = .{ .node = .{ .op = .store, .width = 16, .orders = &store_orders, .of = &int_vectors, .args = &.{ any(5), at.pat } } }, .emit = named(at.prefix ++ "store" ++ indexed(at) ++ "i128"), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
        };
        for (ops.widenings(128)) |item| {
            const wl = .{ .ty = widened(item), .bytes = item.bytes, .sign = item.sign, .name = item.name };
            for (laneAddresses(.{ .bytes = wl.bytes, .scale = 0, .name = std.fmt.comptimePrint("{d}", .{wl.bytes}) }, item.src_bits / 8)) |at| {
                out = out ++ &[_]Rule{
                    .{ .name = "load " ++ wl.name ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = wl.ty, .width = wl.bytes, .sign = wl.sign, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(at.prefix ++ "load" ++ indexed(at) ++ wl.name), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
                };
            }
        }
        out = out ++ narrowRules(&.{.{ "", 128, .sse }});
        out = out ++ blendRules(.sse);
        return out;
    }
}

const Float = struct { ty: low.Type, name: []const u8, sse: []const u8, bytes: u8, int: low.Type, other: low.Type };

const floats = [_]Float{
    .{ .ty = .f32, .name = "f32", .sse = "ss", .bytes = 4, .int = .i32, .other = .f64 },
    .{ .ty = .f64, .name = "f64", .sse = "sd", .bytes = 8, .int = .i64, .other = .f32 },
};

const Compare = struct { cond: low.op.FloatCond, swap: bool, cc: x64.Condition };

const compares = [_]Compare{
    .{ .cond = .ogt, .swap = false, .cc = .a },
    .{ .cond = .oge, .swap = false, .cc = .ae },
    .{ .cond = .olt, .swap = true, .cc = .a },
    .{ .cond = .ole, .swap = true, .cc = .ae },
    .{ .cond = .one, .swap = false, .cc = .ne },
    .{ .cond = .ueq, .swap = false, .cc = .e },
    .{ .cond = .ord, .swap = false, .cc = .np },
    .{ .cond = .uno, .swap = false, .cc = .p },
    .{ .cond = .ult, .swap = false, .cc = .b },
    .{ .cond = .ule, .swap = false, .cc = .be },
    .{ .cond = .ugt, .swap = true, .cc = .b },
    .{ .cond = .uge, .swap = true, .cc = .be },
};

fn floatFamily(comptime f: Float) []const Rule {
    const label = f.name ++ " ";
    const n = f.name;
    const masked = &[_]select.Reg{ .result, .{ .temp = g }, .{ .cap = 0 } };
    var out: []const Rule = &.{
        .{ .name = label ++ "zero", .match = select.valued(.fconst, f.ty, 0), .emit = .fzero_xmm, .regs = &.{.result}, .fits = &.{exactly(0, 0)} },
        .{ .name = label ++ "constant", .match = select.valued(.fconst, f.ty, 0), .emit = named("fconst_" ++ n), .regs = &.{ .result, .{ .temp = g } }, .imms = &.{.{ .cap = 0 }} },
        .{ .name = label ++ "square root", .match = node(.fsqrt, f.ty, &.{any(0)}), .emit = named("sqrt_" ++ n), .regs = unary },
        .{ .name = label ++ "floor", .match = node(.ffloor, f.ty, &.{any(0)}), .emit = named("ffloor_" ++ n), .regs = unary },
        .{ .name = label ++ "ceiling", .match = node(.fceil, f.ty, &.{any(0)}), .emit = named("fceil_" ++ n), .regs = unary },
        .{ .name = label ++ "truncation", .match = node(.ftrunc, f.ty, &.{any(0)}), .emit = named("ftrunc_" ++ n), .regs = unary },
        .{ .name = label ++ "nearest, ties to even", .match = node(.fnearest, f.ty, &.{any(0)}), .emit = named("fnearest_" ++ n), .regs = unary },
        .{ .name = label ++ "negation", .match = node(.fneg, f.ty, &.{any(0)}), .emit = named("fneg_" ++ n), .regs = masked },
        .{ .name = label ++ "magnitude", .match = node(.fabs, f.ty, &.{any(0)}), .emit = named("fabs_" ++ n), .regs = masked },
        .{ .name = label ++ "from " ++ @tagName(f.other), .match = converts(if (f.ty == .f64) .fpromote else .fdemote, f.ty, &.{f.other}), .emit = named("fconvert_" ++ @tagName(f.other)), .regs = unary },
        .{ .name = label ++ "from signed i32", .match = converts(.sitofp, f.ty, &.{.i32}), .emit = named("sitofp32_" ++ n), .regs = unary },
        .{ .name = label ++ "from signed i64", .match = converts(.sitofp, f.ty, &.{.i64}), .emit = named("sitofp64_" ++ n), .regs = unary },
        .{ .name = label ++ "from unsigned i32", .match = converts(.uitofp, f.ty, &.{.i32}), .emit = named("uitofp32_" ++ n), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 } } },
        .{ .name = "signed i32 from " ++ n, .match = converts(.fptosi, .i32, &.{f.ty}), .emit = named("fptosi32_" ++ n), .regs = unary },
        .{ .name = "signed i64 from " ++ n, .match = converts(.fptosi, .i64, &.{f.ty}), .emit = named("fptosi64_" ++ n), .regs = unary },
        .{ .name = "unsigned i32 from " ++ n, .match = converts(.fptoui, .i32, &.{f.ty}), .emit = named("fptosi64_" ++ n), .regs = unary },
        .{ .name = label ++ "bits of " ++ @tagName(f.int), .match = converts(.bitcast, f.ty, &.{f.int}), .emit = named("bits_to_" ++ n), .regs = unary },
        .{ .name = @tagName(f.int) ++ " bits of " ++ n, .match = converts(.bitcast, f.int, &.{f.ty}), .emit = named("bits_of_" ++ n), .regs = unary },
        .{ .name = label ++ "equal", .match = select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) }), .emit = named("fcmp_" ++ n ++ "_oeq"), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } }, .fits = &.{exactly(2, @backingInt(low.op.FloatCond.oeq))} },
        .{ .name = label ++ "unequal or unordered", .match = select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) }), .emit = named("fcmp_" ++ n ++ "_une"), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } }, .fits = &.{exactly(2, @backingInt(low.op.FloatCond.une))} },
    };
    for ([_][]const u8{ "add", "sub", "mul", "div" }) |a| out = out ++ &[_]Rule{
        .{ .name = label ++ a, .match = node(@field(low.Op, "f" ++ a), f.ty, &.{ any(0), any(1) }), .emit = named("sse_" ++ a ++ f.sse), .regs = binary },
    };
    out = out ++ if (f.ty == .f32) common_folded_f32 else common_folded_f64;
    for (compares) |c| out = out ++ &[_]Rule{
        .{ .name = label ++ "compare " ++ @tagName(c.cond), .match = select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) }), .emit = named("fcmp_" ++ n ++ "_set"), .regs = if (c.swap) &.{ .result, .{ .cap = 1 }, .{ .cap = 0 } } else binary, .imms = &.{.{ .lit = @backingInt(c.cc) }}, .fits = &.{exactly(2, @backingInt(c.cond))}, .leaves = .{ .who = .result, .cond = .{ .lit = @backingInt(c.cc) } } },
    };
    for ([_]low.Op{ .@"and", .@"or" }) |o| out = out ++ &[_]Rule{.{
        .name = label ++ "bits joined by " ++ @tagName(o),
        .match = node(.bitcast, f.ty, &.{node(o, f.int, &.{ node(.bitcast, f.int, &.{any(0)}), node(.bitcast, f.int, &.{any(1)}) })}),
        .emit = named(@tagName(o) ++ "_i128"),
        .regs = binary,
    }};
    for ([_]struct { []const u8, low.op.FloatCond, bool }{ .{ "min", .olt, false }, .{ "min", .ogt, true }, .{ "max", .ogt, false }, .{ "max", .olt, true } }) |m| out = out ++ &[_]Rule{.{
        .name = label ++ m[0] ++ " as a select on " ++ @tagName(m[1]),
        .match = .{ .node = .{ .op = .select, .ty = f.ty, .args = &.{ select.fcmp(2, &.{f.ty}, if (m[2]) &.{ any(1), any(0) } else &.{ any(0), any(1) }), any(0), any(1) } } },
        .emit = named("sse_" ++ m[0] ++ f.sse),
        .regs = binary,
        .fits = &.{exactly(2, @backingInt(m[1]))},
    }};
    for (compares) |c| {
        const x: select.Reg = .{ .cap = if (c.swap) 1 else 0 };
        const y: select.Reg = .{ .cap = if (c.swap) 0 else 1 };
        const holds = &[_]select.Bound{exactly(4, @backingInt(c.cond))};
        out = out ++ &[_]Rule{
            .{ .name = label ++ "branch on compare " ++ @tagName(c.cond), .match = node(.cond_br, null, &.{select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) })}), .emit = named("fcmp_" ++ n ++ "_jcc"), .regs = &.{ x, y }, .imms = &.{.{ .lit = @backingInt(c.cc) }}, .fits = &.{exactly(2, @backingInt(c.cond))} },
            .{ .name = label ++ "select on compare " ++ @tagName(c.cond), .match = .{ .node = .{ .op = .select, .among = &gprs, .args = &.{ select.fcmp(4, &.{f.ty}, &.{ any(0), any(1) }), any(2), any(3) } } }, .emit = named("fcmp_" ++ n ++ "_select"), .regs = &.{ .result, x, y, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{.{ .lit = @backingInt(c.cc) }}, .fits = holds },
            .{ .name = label ++ "select between floats on compare " ++ @tagName(c.cond), .match = .{ .node = .{ .op = .select, .among = &.{ .f32, .f64 }, .args = &.{ select.fcmp(4, &.{f.ty}, &.{ any(0), any(1) }), any(2), any(3) } } }, .emit = named("fcmp_" ++ n ++ "_fselect"), .regs = &.{ .result, x, y, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{.{ .lit = @backingInt(c.cc) ^ 1 }}, .fits = holds },
        };
    }
    for (accesses) |a| {
        if (a.bytes != f.bytes) continue;
        for (addresses(a)) |at| out = out ++ &[_]Rule{
            .{ .name = "load " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = f.ty, .width = a.bytes, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(at.prefix ++ "load" ++ indexed(at) ++ n), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
            .{ .name = "store " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = a.bytes, .orders = &store_orders, .of = &.{f.ty}, .args = &.{ any(5), at.pat } } }, .emit = named(at.prefix ++ "store" ++ indexed(at) ++ n), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
        };
    }
    const off_pats = [_]struct { []const u8, Pat, select.Imm }{
        .{ "offset", node(.ptr_add, null, &.{ any(0), any(1) }), .{ .lit = 0 } },
        .{ "displaced offset", node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), konst(3) }), any(1) }), .{ .cap = 3 } },
        .{ "outer-displaced offset", node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), any(1) }), konst(3) }), .{ .cap = 3 } },
    };
    for (off_pats) |p| out = out ++ &[_]Rule{
        .{ .name = "load " ++ n ++ ", " ++ p[0], .match = .{ .node = .{ .op = .load, .ty = f.ty, .width = f.bytes, .orders = &load_orders, .args = &.{p[1]} } }, .emit = named("mload_off_" ++ n), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{p[2]} },
        .{ .name = "store " ++ n ++ ", " ++ p[0], .match = .{ .node = .{ .op = .store, .width = f.bytes, .orders = &store_orders, .of = &.{f.ty}, .args = &.{ any(5), p[1] } } }, .emit = named("mstore_off_" ++ n), .regs = &.{ .{ .cap = 5 }, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{p[2]} },
    };
    return out;
}

const overflows = [_]struct { plain: low.Op, flag: low.Op, name: []const u8, emit: Op, gathered: Op }{
    .{ .plain = .add, .flag = .saddo, .name = "add", .emit = .flagged_add, .gathered = .flagged_or_add },
    .{ .plain = .sub, .flag = .ssubo, .name = "sub", .emit = .flagged_sub, .gathered = .flagged_or_sub },
    .{ .plain = .mul, .flag = .smulo, .name = "mul", .emit = .flagged_imul, .gathered = .flagged_or_imul },
};

const Access = struct { bytes: u8, scale: i64, name: []const u8 };

const accesses = [_]Access{
    .{ .bytes = 1, .scale = 0, .name = "1" },
    .{ .bytes = 2, .scale = 1, .name = "2" },
    .{ .bytes = 4, .scale = 2, .name = "4" },
    .{ .bytes = 8, .scale = 3, .name = "8" },
};

const Address = struct { name: []const u8, pat: Pat, regs: []const select.Reg, disp: select.Imm, fits: []const select.Bound, prefix: []const u8, scale: u2 = 0 };

const common_folded_f32 = foldedFloatRules(floats[0], "");
const common_folded_f64 = foldedFloatRules(floats[1], "");
const common_cross_scale = crossScaleLoadsStores();
const common_lea_rules = leaRules();

fn foldedFloatRules(comptime f: Float, comptime prefix: []const u8) []const Rule {
    comptime {
        @setEvalBranchQuota(100_000);
        const is_sse = prefix.len == 0;
        const label = prefix ++ f.name ++ " ";
        const scale: i64 = if (f.bytes == 8) 3 else 2;
        const loadF = struct {
            fn of(comptime addr: Pat) Pat {
                return .{ .node = .{ .op = .load, .ty = f.ty, .width = f.bytes, .orders = &plain_loads, .args = &.{addr} } };
            }
        }.of;
        const mem_pats = folded_base ++ foldedIndexes(scale);
        var buf: [64]Rule = undefined;
        var len: usize = 0;
        for ([_]struct { []const u8, bool, bool }{ .{ "add", true, true }, .{ "sub", false, true }, .{ "mul", true, true }, .{ "div", false, false } }) |a| {
            const fop = @field(low.Op, "f" ++ a[0]);
            const slice = if (a[2]) mem_pats[0..] else mem_pats[0..4];
            for (slice, 0..) |mp, idx| {
                const stem = switch (mp.kind) {
                    .f => "f_",
                    .m => "m_",
                    .mi => "mi_",
                    .mo => "mo_",
                };
                const op_name = if (is_sse) named("sse_" ++ stem ++ a[0] ++ f.sse) else named(prefix ++ stem ++ a[0] ++ "_" ++ f.name);
                buf[len] = .{
                    .name = label ++ a[0] ++ " folded " ++ mp.name,
                    .match = node(fop, f.ty, &.{ any(4), loadF(mp.pat) }),
                    .emit = op_name,
                    .regs = &[_]select.Reg{ .result, .{ .cap = 4 } } ++ mp.regs,
                    .imms = &.{mp.disp},
                    .fits = mp.fits,
                };
                len += 1;
                if (a[1] and (idx < 5 or idx == 7)) {
                    buf[len] = .{
                        .name = label ++ a[0] ++ " folded lhs " ++ mp.name,
                        .match = node(fop, f.ty, &.{ loadF(mp.pat), any(4) }),
                        .emit = op_name,
                        .regs = &[_]select.Reg{ .result, .{ .cap = 4 } } ++ mp.regs,
                        .imms = &.{mp.disp},
                        .fits = mp.fits,
                    };
                    len += 1;
                }
            }
        }
        const final = buf[0..len].*;
        return &final;
    }
}

fn pointerIndexes(comptime idx_shl: Pat, comptime scale: []const select.Bound) [3]Address {
    return .{
        .{ .name = "pointer indexed", .pat = node(.ptr_add, null, &.{ any(0), idx_shl }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .disp = .{ .lit = 0 }, .fits = scale, .prefix = "m" },
        .{ .name = "pointer displaced indexed", .pat = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), konst(3) }), idx_shl }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .disp = .{ .cap = 3 }, .fits = scale, .prefix = "m" },
        .{ .name = "pointer outer-displaced indexed", .pat = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), idx_shl }), konst(3) }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .disp = .{ .cap = 3 }, .fits = scale, .prefix = "m" },
    };
}

fn scaledPointers(comptime shift: i64) [3]Address {
    return pointerIndexes(node(.shl, .i64, &.{ any(1), konst(2) }), &.{exactly(2, shift)});
}

fn addresses(comptime a: Access) []const Address {
    comptime {
        const idx_shl: Pat = if (a.scale == 0) any(1) else node(.shl, .i64, &.{ any(1), konst(2) });
        const scale: []const select.Bound = if (a.scale == 0) &.{} else &.{exactly(2, a.scale)};
        const disp31 = &[_]select.Bound{.{ .capture = 3, .fit = .{ .bits = 31 } }};
        const base_addrs = [_]Address{
            .{ .name = "frame", .pat = slot(0), .regs = &.{}, .disp = .{ .cap = 0 }, .fits = &.{}, .prefix = "f" },
            .{ .name = "frame displaced", .pat = node(.ptr_add, null, &.{ slot(0), konst(1) }), .regs = &.{}, .disp = .{ .sum = .{ 0, 1 } }, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 31 } }}, .prefix = "f" },
            .{ .name = "frame indexed", .pat = node(.ptr_add, null, &.{ slot(0), idx_shl }), .regs = &.{.{ .cap = 1 }}, .disp = .{ .cap = 0 }, .fits = scale, .prefix = "f" },
            .{ .name = "frame displaced indexed", .pat = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ slot(0), konst(3) }), idx_shl }), .regs = &.{.{ .cap = 1 }}, .disp = .{ .sum = .{ 0, 3 } }, .fits = scale ++ disp31, .prefix = "f" },
            .{ .name = "frame outer-displaced indexed", .pat = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ slot(0), idx_shl }), konst(3) }), .regs = &.{.{ .cap = 1 }}, .disp = .{ .sum = .{ 0, 3 } }, .fits = scale ++ disp31, .prefix = "f" },
            .{ .name = "pointer", .pat = any(0), .regs = &.{.{ .cap = 0 }}, .disp = .{ .lit = 0 }, .fits = &.{}, .prefix = "m" },
            .{ .name = "pointer displaced", .pat = node(.ptr_add, null, &.{ any(0), konst(1) }), .regs = &.{.{ .cap = 0 }}, .disp = .{ .cap = 1 }, .fits = &.{}, .prefix = "m" },
        } ++ pointerIndexes(idx_shl, scale) ++ [_]Address{
            .{ .name = "pointer offset-displaced indexed", .pat = node(.ptr_add, null, &.{ any(0), node(.add, .i64, &.{ idx_shl, konst(3) }) }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .disp = .{ .cap = 3 }, .fits = scale, .prefix = "m" },
        };
        if (a.scale > 0) {
            const factor: i64 = @as(i64, 1) << @intCast(a.scale);
            const idx_mul: Pat = node(.mul, .i64, &.{ any(1), konst(2) });
            const mul_fit = &[_]select.Bound{exactly(2, factor)};
            const out = base_addrs ++ [_]Address{
                .{ .name = "pointer mul indexed", .pat = node(.ptr_add, null, &.{ any(0), idx_mul }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .disp = .{ .lit = 0 }, .fits = mul_fit, .prefix = "m" },
            };
            return &out;
        }
        return &base_addrs;
    }
}

fn laneAddresses(comptime a: Access, comptime elem: ?u8) []const Address {
    comptime {
        var out: []const Address = addresses(a);
        const scales: []const u2 = if (elem) |e| switch (e) {
            2 => &.{1},
            4 => &.{2},
            8 => &.{3},
            else => &.{},
        } else &.{ 1, 2, 3 };
        for (scales) |s| for (scaledPointers(s)) |at| {
            var scaled = at;
            scaled.scale = s;
            scaled.name = at.name ++ std.fmt.comptimePrint(" by {d}", .{@as(u8, 1) << s});
            out = out ++ &[_]Address{scaled};
        };
        return out;
    }
}

fn crossScaleLoadsStores() []const Rule {
    comptime {
        @setEvalBranchQuota(100_000);
        const Cross = struct { stem: []const u8, scale: i64, bytes: u8, bname: []const u8 };
        const items = [_]Cross{
            .{ .stem = "off", .scale = 0, .bytes = 2, .bname = "2" },
            .{ .stem = "off", .scale = 0, .bytes = 4, .bname = "4" },
            .{ .stem = "off", .scale = 0, .bytes = 8, .bname = "8" },
            .{ .stem = "idx4", .scale = 2, .bytes = 1, .bname = "1" },
            .{ .stem = "idx4", .scale = 2, .bytes = 2, .bname = "2" },
            .{ .stem = "idx4", .scale = 2, .bytes = 8, .bname = "8" },
            .{ .stem = "idx8", .scale = 3, .bytes = 1, .bname = "1" },
            .{ .stem = "idx8", .scale = 3, .bytes = 2, .bname = "2" },
            .{ .stem = "idx8", .scale = 3, .bytes = 4, .bname = "4" },
        };
        var buf: [320]Rule = undefined;
        var len: usize = 0;
        for (items) |it| {
            const Entry = struct { name: []const u8, pat: Pat, disp: select.Imm, fits: []const select.Bound };
            const pats: []const Entry = if (it.scale == 0) &.{
                .{ .name = "offset", .pat = node(.ptr_add, null, &.{ any(0), any(1) }), .disp = .{ .lit = 0 }, .fits = &.{} },
                .{ .name = "displaced offset", .pat = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), konst(3) }), any(1) }), .disp = .{ .cap = 3 }, .fits = &.{} },
                .{ .name = "outer-displaced offset", .pat = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), any(1) }), konst(3) }), .disp = .{ .cap = 3 }, .fits = &.{} },
                .{ .name = "added-displaced offset", .pat = node(.ptr_add, null, &.{ any(0), node(.add, .i64, &.{ any(1), konst(3) }) }), .disp = .{ .cap = 3 }, .fits = &.{} },
            } else blk: {
                const sh = node(.shl, .i64, &.{ any(1), konst(2) });
                const sf = &[_]select.Bound{exactly(2, it.scale)};
                break :blk &.{
                    .{ .name = "scaled", .pat = node(.ptr_add, null, &.{ any(0), sh }), .disp = .{ .lit = 0 }, .fits = sf },
                    .{ .name = "displaced scaled", .pat = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), konst(3) }), sh }), .disp = .{ .cap = 3 }, .fits = sf },
                    .{ .name = "outer-displaced scaled", .pat = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), sh }), konst(3) }), .disp = .{ .cap = 3 }, .fits = sf },
                };
            };
            for (pats) |p| {
                for ([_]low.Type{ .i8, .i32, .i64, .ptr }) |ty| {
                    if (it.bytes > ty.bytes() or (ty == .ptr and it.bytes != 8) or (ty == .i8 and it.bytes != 1)) continue;
                    const extends: ?bool = if (it.bytes < ty.bytes()) false else null;
                    if (it.bytes < ty.bytes() and it.bytes < 8) {
                        buf[len] = .{ .name = "load " ++ @tagName(ty) ++ " from " ++ it.bname ++ " sext, " ++ it.stem ++ " " ++ p.name, .match = .{ .node = .{ .op = .load, .ty = ty, .width = it.bytes, .sign = true, .orders = &load_orders, .args = &.{p.pat} } }, .emit = named("mload_" ++ it.stem ++ "_sext_" ++ it.bname), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{p.disp}, .fits = p.fits };
                        len += 1;
                    }
                    buf[len] = .{ .name = "load " ++ @tagName(ty) ++ " from " ++ it.bname ++ ", " ++ it.stem ++ " " ++ p.name, .match = .{ .node = .{ .op = .load, .ty = ty, .width = it.bytes, .sign = extends, .orders = &load_orders, .args = &.{p.pat} } }, .emit = named("mload_" ++ it.stem ++ "_" ++ it.bname), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{p.disp}, .fits = p.fits };
                    len += 1;
                }
                buf[len] = .{ .name = "store " ++ it.bname ++ ", " ++ it.stem ++ " " ++ p.name, .match = .{ .node = .{ .op = .store, .width = it.bytes, .orders = &store_orders, .of = &(gprs ++ narrow), .args = &.{ any(5), p.pat } } }, .emit = named("mstore_" ++ it.stem ++ "_" ++ it.bname), .regs = &.{ .{ .cap = 5 }, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{p.disp}, .fits = p.fits };
                len += 1;
            }
        }
        const final = buf[0..len].*;
        return &final;
    }
}

fn leaRules() []const Rule {
    comptime {
        @setEvalBranchQuota(100_000);
        var buf: [128]Rule = undefined;
        var len: usize = 0;
        const base_ptr = [_]Rule{
            .{ .name = "ptr_add base + disp + idx", .match = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), konst(3) }), any(1) }), .emit = .lea_add_disp, .regs = binary, .imms = &.{.{ .cap = 3 }} },
            .{ .name = "ptr_add base + idx + disp", .match = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), any(1) }), konst(3) }), .emit = .lea_add_disp, .regs = binary, .imms = &.{.{ .cap = 3 }} },
            .{ .name = "ptr_add base + (idx + disp)", .match = node(.ptr_add, null, &.{ any(0), node(.add, .i64, &.{ any(1), konst(3) }) }), .emit = .lea_add_disp, .regs = binary, .imms = &.{.{ .cap = 3 }} },
        };
        for (base_ptr) |r| {
            buf[len] = r;
            len += 1;
        }
        for ([_]struct { i64, []const u8 }{ .{ 1, "2" }, .{ 2, "4" }, .{ 3, "8" } }) |s| {
            const sh = node(.shl, .i64, &.{ any(1), konst(2) });
            const sf = &[_]select.Bound{exactly(2, s[0])};
            const op = named("lea_scale" ++ s[1]);
            for ([_]Rule{
                .{ .name = "ptr_add base + idx<<" ++ s[1], .match = node(.ptr_add, null, &.{ any(0), sh }), .emit = op, .regs = binary, .imms = &.{.{ .lit = 0 }}, .fits = sf },
                .{ .name = "ptr_add base + disp + idx<<" ++ s[1], .match = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), konst(3) }), sh }), .emit = op, .regs = binary, .imms = &.{.{ .cap = 3 }}, .fits = sf },
                .{ .name = "ptr_add base + idx<<" ++ s[1] ++ " + disp", .match = node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), sh }), konst(3) }), .emit = op, .regs = binary, .imms = &.{.{ .cap = 3 }}, .fits = sf },
                .{ .name = "ptr_add base + (idx<<" ++ s[1] ++ " + disp)", .match = node(.ptr_add, null, &.{ any(0), node(.add, .i64, &.{ sh, konst(3) }) }), .emit = op, .regs = binary, .imms = &.{.{ .cap = 3 }}, .fits = sf },
            }) |r| {
                buf[len] = r;
                len += 1;
            }
        }
        for ([_]struct { low.Type, []const u8, u6 }{ .{ .i64, "", 62 }, .{ .i32, "32", 30 } }) |w| {
            const ty = w[0];
            const x = w[1];
            const label = @tagName(ty) ++ " ";
            for ([_]Rule{
                .{ .name = label ++ "lea add disp inner", .match = node(.add, ty, &.{ node(.add, ty, &.{ any(0), any(1) }), konst(3) }), .emit = named("lea" ++ x ++ "_add_disp"), .regs = binary, .imms = &.{.{ .cap = 3 }} },
                .{ .name = label ++ "lea add disp outer", .match = node(.add, ty, &.{ node(.add, ty, &.{ any(0), konst(3) }), any(1) }), .emit = named("lea" ++ x ++ "_add_disp"), .regs = binary, .imms = &.{.{ .cap = 3 }} },
                .{ .name = label ++ "mul by 3", .match = node(.mul, ty, &.{ any(0), konst(1) }), .emit = named("lea" ++ x ++ "_mul3"), .regs = unary, .fits = &.{exactly(1, 3)} },
                .{ .name = label ++ "mul by 5", .match = node(.mul, ty, &.{ any(0), konst(1) }), .emit = named("lea" ++ x ++ "_mul5"), .regs = unary, .fits = &.{exactly(1, 5)} },
                .{ .name = label ++ "mul by 9", .match = node(.mul, ty, &.{ any(0), konst(1) }), .emit = named("lea" ++ x ++ "_mul9"), .regs = unary, .fits = &.{exactly(1, 9)} },
                .{ .name = label ++ "mul by large power of two", .match = node(.mul, ty, &.{ any(0), konst(1) }), .emit = named("shl" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = log2 } }}, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 64, .predicate = powerOfTwoGe128(w[2]) } }} },
            }) |r| {
                buf[len] = r;
                len += 1;
            }
            for (1..7) |k| {
                const factor: i64 = @as(i64, 1) << @intCast(k);
                buf[len] = .{
                    .name = label ++ "mul by " ++ std.fmt.comptimePrint("{d}", .{factor}),
                    .match = node(.mul, ty, &.{ any(0), konst(1) }),
                    .emit = named("shl" ++ x ++ "_imm"),
                    .regs = unary,
                    .imms = &.{.{ .lit = @intCast(k) }},
                    .fits = &.{exactly(1, factor)},
                };
                len += 1;
            }
            for ([_]struct { i64, []const u8 }{ .{ 1, "2" }, .{ 2, "4" }, .{ 3, "8" } }) |s| {
                const sh = node(.shl, ty, &.{ any(1), konst(2) });
                const sf = &[_]select.Bound{exactly(2, s[0])};
                const op = named("lea" ++ x ++ "_scale" ++ s[1]);
                for ([_]Rule{
                    .{ .name = label ++ "add idx<<" ++ s[1], .match = node(.add, ty, &.{ any(0), sh }), .emit = op, .regs = binary, .imms = &.{.{ .lit = 0 }}, .fits = sf },
                    .{ .name = label ++ "add disp + idx<<" ++ s[1], .match = node(.add, ty, &.{ node(.add, ty, &.{ any(0), konst(3) }), sh }), .emit = op, .regs = binary, .imms = &.{.{ .cap = 3 }}, .fits = sf },
                    .{ .name = label ++ "add idx<<" ++ s[1] ++ " + disp", .match = node(.add, ty, &.{ node(.add, ty, &.{ any(0), sh }), konst(3) }), .emit = op, .regs = binary, .imms = &.{.{ .cap = 3 }}, .fits = sf },
                }) |r| {
                    buf[len] = r;
                    len += 1;
                }
            }
        }
        const final = buf[0..len].*;
        return &final;
    }
}

fn indexed(comptime at: Address) []const u8 {
    if (at.scale != 0) return "_idx_s" ++ std.fmt.comptimePrint("{d}", .{@as(u8, 1) << at.scale}) ++ "_";
    return if (std.mem.endsWith(u8, at.name, "indexed")) "_idx_" else "_";
}

const every_order = [_]low.op.Ordering{ .plain, .relaxed, .acquire, .release, .acq_rel, .seq_cst };

fn atomics(comptime ty: low.Type, comptime x: []const u8) []const Rule {
    comptime {
        const label = @tagName(ty) ++ " ";
        var out: []const Rule = &.{};
        for ([_]struct { low.op.Rmw, []const u8 }{ .{ .xchg, "xchg" }, .{ .add, "add" }, .{ .sub, "sub" } }) |k| out = out ++ &[_]Rule{
            .{ .name = label ++ "atomic " ++ @tagName(k[0]), .match = .{ .node = .{ .op = .atomic_rmw, .ty = ty, .rmw = &.{k[0]}, .orders = &every_order, .args = &.{ any(0), any(1) } } }, .emit = named("atomic" ++ x ++ "_" ++ k[1]), .regs = binary },
        };
        out = out ++ &[_]Rule{
            .{ .name = label ++ "sequentially consistent store", .match = .{ .node = .{ .op = .store, .width = ty.bytes(), .orders = &.{.seq_cst}, .of = &(gprs ++ narrow), .args = &.{ any(5), any(0) } } }, .emit = named("store_sc" ++ x), .regs = &.{ .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 5 } } },
        };
        for (if (ty == .i64) [_]low.Type{ ty, .ptr } else [_]low.Type{ty}) |t| out = out ++ &[_]Rule{
            .{ .name = @tagName(t) ++ " compare and exchange", .match = .{ .node = .{ .op = .cmpxchg, .ty = t, .orders = &every_order, .args = &.{ any(0), any(1), any(2) } } }, .emit = named("cas" ++ x), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
        };
        return out;
    }
}

const thread_addresses = [_]Rule{
    .{ .name = "defined thread-local address", .match = .{ .node = .{ .op = .tls_addr, .value = 0, .defined = true } }, .emit = .thread_exec_addr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
    .{ .name = "imported thread-local address", .match = .{ .node = .{ .op = .tls_addr, .value = 0, .defined = false } }, .emit = .thread_initial_addr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
};

const thread_descriptors = [_]Rule{
    .{ .name = "thread-local address through its descriptor", .match = select.valued(.tls_addr, null, 0), .emit = .thread_call, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
};

const thread_descriptors_v4 = [_]Rule{
    .{ .name = "thread-local address through its descriptor", .match = select.valued(.tls_addr, null, 0), .emit = .thread_call_v4, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
};

const thread_gd = [_]Rule{
    .{ .name = "thread-local address through general dynamic", .match = select.valued(.tls_addr, null, 0), .emit = .thread_gd_call, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
};

const thread_gd_v4 = [_]Rule{
    .{ .name = "thread-local address through general dynamic", .match = select.valued(.tls_addr, null, 0), .emit = .thread_gd_call_v4, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
};

const fences = [_]Rule{
    .{ .name = "sequentially consistent fence", .match = .{ .node = .{ .op = .fence, .orders = &.{.seq_cst} } }, .emit = .mfence },
    .{ .name = "fence a total store order already keeps", .match = .{ .node = .{ .op = .fence, .orders = &.{ .acquire, .release, .acq_rel } } }, .emit = .fence_none },
};

fn widenRules(comptime widths: []const struct { []const u8, u16 }) []const Rule {
    var out: []const Rule = &.{};
    for (widths) |width| for (ops.widenings(width[1])) |item| {
        const wl = .{ .prefix = width[0], .ty = widened(item), .bytes = item.bytes, .sign = item.sign, .name = item.name };
        for (laneAddresses(.{ .bytes = wl.bytes, .scale = 0, .name = std.fmt.comptimePrint("{d}", .{wl.bytes}) }, item.src_bits / 8)) |at| {
            out = out ++ &[_]Rule{
                .{ .name = wl.prefix ++ "load " ++ wl.name ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = wl.ty, .width = wl.bytes, .sign = wl.sign, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(wl.prefix ++ at.prefix ++ "load" ++ indexed(at) ++ wl.name), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
            };
        }
        if (item.bytes >= 16) out = out ++ &[_]Rule{.{
            .name = wl.prefix ++ "extend " ++ wl.name,
            .match = converts(if (item.sign) .sext else .zext, wl.ty, &.{widened(.{ .dst_bits = item.src_bits, .src_bits = item.src_bits, .lanes = item.lanes, .bytes = item.bytes, .sign = item.sign, .name = item.name, .stem = item.stem })}),
            .emit = named(wl.prefix ++ "ext_" ++ wl.name),
            .regs = unary,
        }};
    };
    return out;
}

fn laneBytes(value: i64) i64 {
    const u: u64 = @bitCast(value);
    var out: u64 = 0;
    for (0..8) |k| out |= ((u >> @intCast(4 * k)) & 0xf) << @intCast(8 * k);
    return @bitCast(out);
}

fn permq(value: i64) i64 {
    const u: u64 = @bitCast(value);
    var out: u64 = 0;
    for (0..4) |k| out |= ((u >> @intCast(4 * k)) & 3) << @intCast(2 * k);
    return @bitCast(out);
}

fn blendRules(comptime enc: ops.Encoding) []const Rule {
    var out: []const Rule = &.{};
    for (ops.blends) |bl| {
        const prefix = switch (enc) {
            .sse => if (bl.sse.len == 0) continue else "",
            .vex => if (bl.vex.len == 0) continue else if (bl.bits == 128) "vex_" else "",
            .evex => "evex_",
        };
        const elem: low.Type = switch (bl.name[0]) {
            'f' => if (bl.name[1] == '3') .f32 else .f64,
            else => if (std.mem.startsWith(u8, bl.name, "i8")) .i8 else if (std.mem.startsWith(u8, bl.name, "i16")) .i16 else if (std.mem.startsWith(u8, bl.name, "i32")) .i32 else .i64,
        };
        const ty = low.Type.vector(elem, @intCast(bl.bits / elem.bits()));
        const regs: []const select.Reg = if (enc == .evex) &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .temp = g }, .{ .temp = x64.mask } } else &.{ .result, .{ .cap = 0 }, .{ .cap = 1 } };
        out = out ++ &[_]Rule{.{
            .name = prefix ++ "blend " ++ bl.name,
            .match = .{ .node = .{ .op = .shuffle, .ty = ty, .of = &.{ty}, .value = 2, .args = &.{ any(0), any(1) } } },
            .emit = named(prefix ++ "mix_" ++ bl.name),
            .regs = regs,
            .imms = &.{.{ .cap = 2 }},
        }};
    }
    return out;
}

fn permuteRules(comptime prefix: []const u8, comptime widest: u16) []const Rule {
    var out: []const Rule = &.{};
    for (ops.permutes) |p| {
        if (p.bits > widest) continue;
        const elem: low.Type = if (std.mem.startsWith(u8, p.name, "i32")) .i32 else if (std.mem.startsWith(u8, p.name, "f32")) .f32 else if (std.mem.startsWith(u8, p.name, "i64")) .i64 else .f64;
        const ty = low.Type.vector(elem, p.lanes);
        const imm = prefix.len == 0 and p.lanes == 4;
        const regs: []const select.Reg = if (imm) unary else &.{ .result, .{ .cap = 0 }, .{ .temp = g }, .{ .temp = x64.xmm }, .{ .temp = x64.xmm } };
        const imms: []const select.Imm = if (imm) &.{.{ .map = .{ .capture = 1, .function = permq } }} else &.{.{ .map = .{ .capture = 1, .function = laneBytes } }};
        out = out ++ &[_]Rule{.{
            .name = prefix ++ "permute " ++ p.name,
            .match = .{ .node = .{ .op = .shuffle, .ty = ty, .of = &.{ty}, .value = 1, .args = &.{ any(0), any(0) } } },
            .emit = named(prefix ++ "perm_" ++ p.name),
            .regs = regs,
            .imms = imms,
        }};
    }
    return out;
}

fn narrowRules(comptime widths: []const struct { []const u8, u16, ops.Encoding }) []const Rule {
    var out: []const Rule = &.{};
    for (widths) |width| for (ops.narrowings(width[1])) |item| {
        const src = widened(.{ .dst_bits = item.src_bits, .src_bits = item.src_bits, .lanes = item.lanes, .bytes = 0, .sign = false, .name = item.name, .stem = item.stem });
        const temps: []const select.Reg = switch (width[2]) {
            .evex => &.{},
            else => if (width[1] == 128) &.{ .{ .temp = g }, .{ .temp = x64.xmm }, .{ .temp = x64.xmm } } else &.{ .{ .temp = g }, .{ .temp = x64.xmm }, .{ .temp = x64.xmm }, .{ .temp = x64.xmm } },
        };
        for (laneAddresses(.{ .bytes = item.bytes, .scale = 0, .name = std.fmt.comptimePrint("{d}", .{item.bytes}) }, item.dst_bits / 8)) |at| out = out ++ &[_]Rule{.{
            .name = width[0] ++ "truncating store " ++ item.name ++ ", " ++ at.name,
            .match = .{ .node = .{ .op = .store, .width = item.bytes, .orders = &store_orders, .of = &.{src}, .args = &.{ any(5), at.pat } } },
            .emit = named(width[0] ++ at.prefix ++ "store" ++ indexed(at) ++ item.name),
            .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs ++ temps,
            .imms = &.{at.disp},
            .fits = at.fits,
        }};
    };
    return out;
}

fn widened(comptime item: ops.Widening) low.Type {
    const e: low.Type = switch (item.dst_bits) {
        8 => .i8,
        16 => .i16,
        32 => .i32,
        else => .i64,
    };
    return low.Type.vector(e, item.lanes);
}

fn prefetchKind(comptime flags: low.op.PrefetchFlags, comptime write_hint: bool) []const u8 {
    if (flags.write and write_hint) return "w";
    return switch (flags.locality) {
        .high => "t0",
        .moderate => "t1",
        .low => "t2",
        .none => "nta",
    };
}

fn prefetches(comptime write_hint: bool) []const Rule {
    comptime {
        @setEvalBranchQuota(1_000_000);
        var out: []const Rule = &.{};
        for (0..16) |bits| {
            const flags: low.op.PrefetchFlags = @bitCast(@as(u8, bits));
            const aux: i64 = bits;
            if (flags.instruction) {
                out = out ++ &[_]Rule{
                    .{ .name = "prefetch an instruction line " ++ std.fmt.comptimePrint("{d}", .{bits}), .match = .{ .node = .{ .op = .prefetch, .value = 4, .args = &.{any(0)} } }, .emit = .prefetch_none, .fits = &.{exactly(4, aux)} },
                };
                continue;
            }
            const k = prefetchKind(flags, write_hint);
            for (accesses) |a| for (addresses(a)) |at| {
                const is_indexed = std.mem.endsWith(u8, at.name, "indexed");
                if (a.scale != 0 and !is_indexed) continue;
                const form = if (!is_indexed) "_" else if (a.scale == 0) "_idx_" else "_idx" ++ a.name ++ "_";
                out = out ++ &[_]Rule{
                    .{ .name = "prefetch " ++ std.fmt.comptimePrint("{d}", .{bits}) ++ " as " ++ k ++ ", " ++ a.name ++ " " ++ at.name, .match = .{ .node = .{ .op = .prefetch, .value = 4, .args = &.{at.pat} } }, .emit = named(at.prefix ++ "prefetch" ++ form ++ k), .regs = at.regs, .imms = &.{at.disp}, .fits = at.fits ++ &[_]select.Bound{exactly(4, aux)} },
                };
            };
        }
        return out;
    }
}

fn scalarRules(comptime bmi2: bool, comptime float_prefix: []const u8) []const Rule {
    @setEvalBranchQuota(10_000_000);
    var out: []const Rule = &[_]Rule{
        .{ .name = "constant, unsigned 32", .match = select.valued(.iconst, null, 0), .emit = .mov_imm32, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "constant, signed 32", .match = select.valued(.iconst, null, 0), .emit = .mov_simm32, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "constant, 64", .match = select.valued(.iconst, null, 0), .emit = .mov_imm64, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "slot address", .match = select.valued(.slot_addr, null, 0), .emit = .faddr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "frame record address", .match = .{ .node = .{ .op = .frame_addr } }, .emit = .incoming_addr, .regs = &.{.result}, .imms = &.{.{ .lit = 0 }} },
        .{ .name = "imported symbol address", .match = .{ .node = .{ .op = .symbol_addr, .value = 0, .defined = false } }, .emit = .got_addr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "defined symbol address", .match = .{ .node = .{ .op = .symbol_addr, .value = 0, .defined = true } }, .emit = .global_addr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "pointer plus constant", .match = node(.ptr_add, null, &.{ any(0), konst(1) }), .emit = .lea_disp, .regs = unary, .imms = &.{.{ .cap = 1 }} },
        .{ .name = "pointer plus offset", .match = node(.ptr_add, null, &.{ any(0), any(1) }), .emit = .lea_add, .regs = binary },
        .{ .name = "branch on bit", .match = node(.cond_br, null, &.{any(0)}), .emit = .test_jnz, .regs = &.{.{ .cap = 0 }}, .flagged = .{ .capture = 0, .emit = .jcc, .when = .ne } },
        .{ .name = "branch on inverted bit", .match = node(.cond_br, null, &.{node(.xor, .i1, &.{ any(0), konst(1) })}), .emit = .test_jz, .regs = &.{.{ .cap = 0 }}, .fits = &.{exactly(1, 1)} },
        .{ .name = "select", .match = .{ .node = .{ .op = .select, .among = &gprs, .args = &.{ any(0), any(1), any(2) } } }, .emit = .select, .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } }, .flagged = .{ .capture = 0, .emit = .cmovcc_select, .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 2 } } } },
        .{ .name = float_prefix ++ "select between floats", .match = .{ .node = .{ .op = .select, .among = &.{ .f32, .f64 }, .args = &.{ any(0), any(1), any(2) } } }, .emit = named(float_prefix ++ "fselect"), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
        .{ .name = "bit to i32", .match = converts(.zext, .i32, &.{.i1}), .emit = .copy, .regs = unary },
        .{ .name = "bit to i64", .match = converts(.zext, .i64, &.{.i1}), .emit = .copy, .regs = unary },
        .{ .name = "bit to byte", .match = converts(.zext, .i8, &.{.i1}), .emit = .copy, .regs = unary },
        .{ .name = "i32 to i64, zeros", .match = converts(.zext, .i64, &.{.i32}), .emit = .zext32, .regs = unary },
        .{ .name = "i32 to i64, sign", .match = converts(.sext, .i64, &.{.i32}), .emit = .sext32, .regs = unary },
        .{ .name = "i64 to i32", .match = converts(.trunc, .i32, &.{.i64}), .emit = .copy, .regs = unary },
        .{ .name = "to bit", .match = node(.trunc, .i1, &.{any(0)}), .emit = .alu_imm8_and, .regs = unary, .imms = &.{.{ .lit = 1 }} },
        .{ .name = "pointer to word", .match = node(.ptr_to_int, null, &.{any(0)}), .emit = .copy, .regs = unary },
        .{ .name = "word to pointer", .match = node(.int_to_ptr, null, &.{any(0)}), .emit = .copy, .regs = unary },
        .{ .name = "bits as they are", .match = converts(.bitcast, .i64, &.{ .i64, .ptr }), .emit = .copy, .regs = unary },
        .{ .name = "bits as a pointer", .match = converts(.bitcast, .ptr, &.{ .i64, .ptr }), .emit = .copy, .regs = unary },
        .{ .name = "signed quotient by two", .match = node(.sdiv, .i64, &.{ any(0), konst(1) }), .emit = .div_pow2_1, .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 } }, .imms = &.{.{ .lit = 1 }}, .fits = &.{exactly(1, 2)} },
        .{ .name = "signed quotient by a power of two", .match = node(.sdiv, .i64, &.{ any(0), konst(1) }), .emit = .div_pow2, .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 } }, .imms = &.{ .{ .map = .{ .capture = 1, .function = sign } }, .{ .map = .{ .capture = 1, .function = log2 } } }, .fits = &.{within(32)} },
        .{ .name = "signed remainder by two", .match = node(.srem, .i64, &.{ any(0), konst(1) }), .emit = .rem_pow2_1_8, .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 } }, .imms = &.{.{ .lit = -2 }}, .fits = &.{exactly(1, 2)} },
        .{ .name = "signed remainder by a small power of two", .match = node(.srem, .i64, &.{ any(0), konst(1) }), .emit = .rem_pow2_8, .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 } }, .imms = &.{ .{ .map = .{ .capture = 1, .function = sign } }, .{ .map = .{ .capture = 1, .function = negated } } }, .fits = &.{within(9)} },
        .{ .name = "signed remainder by a power of two", .match = node(.srem, .i64, &.{ any(0), konst(1) }), .emit = .rem_pow2_32, .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 } }, .imms = &.{ .{ .map = .{ .capture = 1, .function = sign } }, .{ .map = .{ .capture = 1, .function = negated } } }, .fits = &.{within(32)} },
        .{ .name = "unsigned full product", .match = node(.mul, .i64, &.{ any(0), any(1) }), .partner = node(.umulh, .i64, &.{ any(0), any(1) }), .emit = if (bmi2) .mulx_umulh else .umulh, .regs = &.{ .partner, .result, .{ .cap = 0 }, .{ .cap = 1 } } },
        .{ .name = "signed full product", .match = node(.mul, .i64, &.{ any(0), any(1) }), .partner = node(.smulh, .i64, &.{ any(0), any(1) }), .emit = .smulh, .regs = &.{ .partner, .result, .{ .cap = 0 }, .{ .cap = 1 } } },
        .{ .name = "unsigned high product", .match = node(.umulh, .i64, &.{ any(0), any(1) }), .emit = if (bmi2) .mulx_umulh else .umulh, .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } },
        .{ .name = "signed high product", .match = node(.smulh, .i64, &.{ any(0), any(1) }), .emit = .smulh, .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } },
        .{ .name = "trap", .match = node(.trap, null, &.{}), .emit = .trap },
        .{ .name = "unreachable", .match = node(.@"unreachable", null, &.{}), .emit = .trap },
    };
    out = out ++ familyWith(.i64, &.{ .i64, .ptr }, "", float_prefix, bmi2) ++ familyWith(.i32, &.{.i32}, "32", float_prefix, bmi2);
    out = out ++ atomics(.i8, "8") ++ atomics(.i16, "16") ++ atomics(.i32, "32") ++ atomics(.i64, "") ++ &fences;
    for ([_]struct { low.Op, []const u8, Op }{ .{ .@"and", "and", .alu_and }, .{ .@"or", "or", .alu_or }, .{ .xor, "xor", .alu_xor } }) |a| out = out ++ &[_]Rule{
        .{ .name = a[1] ++ " of bits", .match = node(a[0], .i1, &.{ any(0), any(1) }), .emit = a[2], .regs = binary, .zero = .result },
    };
    out = out ++ &[_]Rule{
        .{ .name = "xor of bit with constant", .match = node(.xor, .i1, &.{ any(0), konst(1) }), .emit = .alu_imm8_xor, .regs = unary, .imms = &.{.{ .cap = 1 }}, .zero = .result },
    };
    for ([_]low.Type{ .i32, .i64 }) |ty| for ([_]struct { low.Type, Op, Op }{ .{ .i8, .zext8, .sext8 }, .{ .i16, .zext16, .sext16 } }) |n| {
        out = out ++ &[_]Rule{
            .{ .name = @tagName(n[0]) ++ " to " ++ @tagName(ty) ++ ", zeros", .match = converts(.zext, ty, &.{n[0]}), .emit = n[1], .regs = unary },
            .{ .name = @tagName(n[0]) ++ " to " ++ @tagName(ty) ++ ", sign", .match = converts(.sext, ty, &.{n[0]}), .emit = n[2], .regs = unary },
        };
    };
    for (narrow) |ty| out = out ++ &[_]Rule{
        .{ .name = "to " ++ @tagName(ty), .match = node(.trunc, ty, &.{any(0)}), .emit = .copy, .regs = unary },
    };
    for (overflows) |o| out = out ++ &[_]Rule{
        .{ .name = o.name ++ " with its overflow bit gathered", .match = node(.@"or", .i1, &.{ any(2), node(o.flag, null, &.{ any(0), any(1) }) }), .partner = node(o.plain, .i64, &.{ any(0), any(1) }), .emit = o.gathered, .regs = &.{ .partner, .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } }, .zero = .result },
    };
    for (accesses) |a| for (addresses(a)) |at| {
        const suffix = indexed(at) ++ a.name;
        for ([_]low.Type{ .i8, .i32, .i64, .ptr }) |ty| {
            if (a.bytes > ty.bytes() or (ty == .ptr and a.bytes != 8) or (ty == .i8 and a.bytes != 1)) continue;
            const extends: ?bool = if (a.bytes < ty.bytes()) false else null;
            if (a.bytes < ty.bytes() and a.bytes < 8) out = out ++ &[_]Rule{
                .{ .name = "load " ++ @tagName(ty) ++ " from " ++ a.name ++ " with its sign, " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = ty, .width = a.bytes, .sign = true, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(at.prefix ++ "load" ++ indexed(at) ++ "sext_" ++ a.name), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
            };
            out = out ++ &[_]Rule{
                .{ .name = "load " ++ @tagName(ty) ++ " from " ++ a.name ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = ty, .width = a.bytes, .sign = extends, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(at.prefix ++ "load" ++ suffix), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
            };
        }
        out = out ++ &[_]Rule{
            .{ .name = "store " ++ a.name ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = a.bytes, .orders = &store_orders, .of = &(gprs ++ narrow), .args = &.{ any(5), at.pat } } }, .emit = named(at.prefix ++ "store" ++ suffix), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
        };
    };
    const eq_or_ne: select.Bound = .{ .capture = 2, .fit = .{ .bits = 4, .signed = false, .predicate = isEqOrNe } };
    const signed_or_eq: select.Bound = .{ .capture = 2, .fit = .{ .bits = 4, .signed = false, .predicate = isSignedOrEq } };
    out = out ++ &[_]Rule{
        .{ .name = "i64 branch on test bit8", .match = node(.cond_br, null, &.{select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), konst(1) }), konst(3) })}), .emit = .test_imm8_jcc, .regs = &.{.{ .cap = 0 }}, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .fits = &.{ eq_or_ne, .{ .capture = 1, .fit = .{ .bits = 8, .signed = false } }, exactly(3, 0) } },
        .{ .name = "i64 branch on test imm32", .match = node(.cond_br, null, &.{select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), konst(1) }), konst(3) })}), .emit = .test_imm32_jcc, .regs = &.{.{ .cap = 0 }}, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .fits = &.{ eq_or_ne, exactly(3, 0) } },
        .{ .name = "i32 branch on test bit8", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ any(0), konst(1) }), konst(3) })}), .emit = .test_imm8_jcc, .regs = &.{.{ .cap = 0 }}, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .fits = &.{ eq_or_ne, .{ .capture = 1, .fit = .{ .bits = 8, .signed = false } }, exactly(3, 0) } },
        .{ .name = "i32 branch on test imm32", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ any(0), konst(1) }), konst(3) })}), .emit = .test32_imm32_jcc, .regs = &.{.{ .cap = 0 }}, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .fits = &.{ eq_or_ne, exactly(3, 0) } },
        .{ .name = "i64 branch on test", .match = node(.cond_br, null, &.{select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), any(1) }), konst(3) })}), .emit = .test_reg_jcc, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .cond = 2 }}, .fits = &.{ signed_or_eq, exactly(3, 0) } },
        .{ .name = "i32 branch on test", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ any(0), any(1) }), konst(3) })}), .emit = .test32_reg_jcc, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .cond = 2 }}, .fits = &.{ signed_or_eq, exactly(3, 0) } },
        .{ .name = "i64 test bit8", .match = select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), konst(1) }), konst(3) }), .emit = .test_imm8_set, .regs = unary, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .fits = &.{ eq_or_ne, .{ .capture = 1, .fit = .{ .bits = 8, .signed = false } }, exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = .test_imm8, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }} } },
        .{ .name = "i64 test imm32", .match = select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), konst(1) }), konst(3) }), .emit = .test_imm32_set, .regs = unary, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .fits = &.{ eq_or_ne, exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = .test_imm32, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }} } },
        .{ .name = "i32 test bit8", .match = select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ any(0), konst(1) }), konst(3) }), .emit = .test_imm8_set, .regs = unary, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .fits = &.{ eq_or_ne, .{ .capture = 1, .fit = .{ .bits = 8, .signed = false } }, exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = .test_imm8, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }} } },
        .{ .name = "i32 test imm32", .match = select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ any(0), konst(1) }), konst(3) }), .emit = .test32_imm32_set, .regs = unary, .imms = &.{ .{ .cond = 2 }, .{ .cap = 1 } }, .fits = &.{ eq_or_ne, exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = .test32_imm32, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }} } },
        .{ .name = "i64 test", .match = select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), any(1) }), konst(3) }), .emit = .test_reg_set, .regs = binary, .imms = &.{.{ .cond = 2 }}, .fits = &.{ signed_or_eq, exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = .test_reg, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } } } },
        .{ .name = "i32 test", .match = select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ any(0), any(1) }), konst(3) }), .emit = .test32_reg_set, .regs = binary, .imms = &.{.{ .cond = 2 }}, .fits = &.{ signed_or_eq, exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = .test32_reg, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } } } },
        .{ .name = "i32 branch on zero i8", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ converts(.zext, .i32, &.{.i8}), konst(3) })}), .emit = .test8_jcc, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cond = 2 }}, .fits = &.{ eq_or_ne, exactly(3, 0) } },
        .{ .name = "i64 branch on zero i8", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i64}, &.{ converts(.zext, .i64, &.{.i8}), konst(3) })}), .emit = .test8_jcc, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cond = 2 }}, .fits = &.{ eq_or_ne, exactly(3, 0) } },
        .{ .name = "i32 branch on zero i16", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ converts(.zext, .i32, &.{.i16}), konst(3) })}), .emit = .test16_jcc, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cond = 2 }}, .fits = &.{ eq_or_ne, exactly(3, 0) } },
        .{ .name = "i64 branch on zero i16", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i64}, &.{ converts(.zext, .i64, &.{.i16}), konst(3) })}), .emit = .test16_jcc, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cond = 2 }}, .fits = &.{ eq_or_ne, exactly(3, 0) } },
        .{ .name = "i64 branch on zero i32", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i64}, &.{ converts(.zext, .i64, &.{.i32}), konst(3) })}), .emit = .test32_jcc, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cond = 2 }}, .fits = &.{ eq_or_ne, exactly(3, 0) } },
    } ++ common_bit_test_rules ++ common_cross_scale ++ common_lea_rules;
    return out;
}

fn legacyRules() []const Rule {
    @setEvalBranchQuota(10_000_000);
    var out: []const Rule = scalarRules(false, "") ++ prefetches(false);
    for (floats) |f| out = out ++ floatFamily(f);
    for (lanes) |v| out = out ++ laneFamily(v);
    out = out ++ rotateBytes(16, .shuffle_i128) ++ intVectorFamily();
    for (int_lanes) |v| out = out ++ intLaneFamily(v);
    out = out ++ bitmaskRules(.x86_64_v2);
    return out;
}

fn bitmaskRule(comptime ty: low.Type, comptime of: low.Type, comptime emit: Op, comptime temp: bool) Rule {
    return .{
        .name = "bitmask of " ++ of.name() ++ " into " ++ @tagName(ty),
        .match = .{ .node = .{ .op = .bitmask, .ty = ty, .of = &.{of}, .args = &.{any(0)} } },
        .emit = emit,
        .regs = if (temp) &.{ .result, .{ .cap = 0 }, .{ .temp = x64.xmm } } else unary,
    };
}

fn bitmaskRules(comptime profile: x64.Profile) []const Rule {
    comptime {
        var out: []const Rule = &.{};
        const Pick = struct { of: low.Type, emit: []const u8, temp: bool };
        const picks: []const Pick = switch (profile) {
            .x86_64_v2 => &.{
                .{ .of = low.Type.vector(.i8, 16), .emit = "bitmask_i8x16", .temp = false },
                .{ .of = low.Type.vector(.i16, 8), .emit = "bitmask_i16x8", .temp = true },
                .{ .of = low.Type.vector(.i32, 4), .emit = "bitmask_i32x4", .temp = false },
                .{ .of = low.Type.vector(.i64, 2), .emit = "bitmask_i64x2", .temp = false },
            },
            .x86_64_v3 => &.{
                .{ .of = low.Type.vector(.i8, 16), .emit = "vex_bitmask_i8x16", .temp = false },
                .{ .of = low.Type.vector(.i16, 8), .emit = "vex_bitmask_i16x8", .temp = true },
                .{ .of = low.Type.vector(.i32, 4), .emit = "vex_bitmask_i32x4", .temp = false },
                .{ .of = low.Type.vector(.i64, 2), .emit = "vex_bitmask_i64x2", .temp = false },
                .{ .of = low.Type.vector(.i8, 32), .emit = "bitmask_i8x32", .temp = false },
                .{ .of = low.Type.vector(.i16, 16), .emit = "bitmask_i16x16", .temp = true },
                .{ .of = low.Type.vector(.i32, 8), .emit = "bitmask_i32x8", .temp = false },
                .{ .of = low.Type.vector(.i64, 4), .emit = "bitmask_i64x4", .temp = false },
            },
            .x86_64_v4 => &.{
                .{ .of = low.Type.vector(.i1, 8), .emit = "kbitmask8", .temp = false },
                .{ .of = low.Type.vector(.i1, 16), .emit = "kbitmask16", .temp = false },
                .{ .of = low.Type.vector(.i1, 32), .emit = "kbitmask32", .temp = false },
                .{ .of = low.Type.vector(.i1, 64), .emit = "kbitmask64", .temp = false },
            },
        };
        for (picks) |p| for ([_]low.Type{ .i32, .i64 }) |ty| {
            out = out ++ &[_]Rule{bitmaskRule(ty, p.of, named(p.emit), p.temp)};
        };
        if (profile == .x86_64_v4) for ([_]low.Type{ low.Type.vector(.i1, 2), low.Type.vector(.i1, 4) }) |of| for ([_]low.Type{ .i32, .i64 }) |ty| {
            out = out ++ &[_]Rule{.{
                .name = "bitmask of " ++ of.name() ++ " into " ++ @tagName(ty),
                .match = .{ .node = .{ .op = .bitmask, .ty = ty, .of = &.{of}, .args = &.{any(0)} } },
                .emit = .kbitmask_low,
                .regs = unary,
                .imms = &.{.{ .lit = (1 << of.lanes()) - 1 }},
            }};
        };
        return out;
    }
}

const common_bit_test_rules = [_]Rule{
    .{ .name = "i64 branch on bit test ne", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i64}, &.{ node(.@"and", .i64, &.{ node(.lshr, .i64, &.{ any(0), any(1) }), konst(4) }), konst(3) })}), .emit = .bt_jnz, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .fits = &.{ exactly(2, @backingInt(low.op.IntCond.ne)), exactly(3, 0), exactly(4, 1) } },
    .{ .name = "i64 branch on bit test eq", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i64}, &.{ node(.@"and", .i64, &.{ node(.lshr, .i64, &.{ any(0), any(1) }), konst(4) }), konst(3) })}), .emit = .bt_jz, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .fits = &.{ exactly(2, @backingInt(low.op.IntCond.eq)), exactly(3, 0), exactly(4, 1) } },
    .{ .name = "i32 branch on bit test ne", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ node(.lshr, .i32, &.{ any(0), any(1) }), konst(4) }), konst(3) })}), .emit = .bt32_jnz, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .fits = &.{ exactly(2, @backingInt(low.op.IntCond.ne)), exactly(3, 0), exactly(4, 1) } },
    .{ .name = "i32 branch on bit test eq", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ node(.lshr, .i32, &.{ any(0), any(1) }), konst(4) }), konst(3) })}), .emit = .bt32_jz, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .fits = &.{ exactly(2, @backingInt(low.op.IntCond.eq)), exactly(3, 0), exactly(4, 1) } },
};

pub const rules: []const Rule = legacyRules();

pub const row = low.legal.x86_64_v2_packed;
pub const legal_pairs = low.legal.pairs(row);
pub const pending = select.uncovered(Ops, rules, row);

comptime {
    @setEvalBranchQuota(1_000_000);
    var required: []const select.Covers = &.{
        .{ .op = .iconst, .ty = .i1 }, .{ .op = .iconst, .ty = .i32 }, .{ .op = .iconst, .ty = .i64 }, .{ .op = .iconst, .ty = .ptr },
        .{ .op = .slot_addr },         .{ .op = .symbol_addr },        .{ .op = .ptr_add },            .{ .op = .select },
        .{ .op = .cond_br },           .{ .op = .trap },               .{ .op = .@"unreachable" },     .{ .op = .icmp, .ty = .i32 },
        .{ .op = .icmp, .ty = .i64 },  .{ .op = .icmp, .ty = .ptr },   .{ .op = .load, .ty = .i32 },   .{ .op = .load, .ty = .i64 },
        .{ .op = .load, .ty = .ptr },  .{ .op = .store, .ty = .i1 },   .{ .op = .store, .ty = .i32 },  .{ .op = .store, .ty = .i64 },
        .{ .op = .store, .ty = .ptr }, .{ .op = .saddo, .ty = .i64 },  .{ .op = .ssubo, .ty = .i64 },  .{ .op = .smulo, .ty = .i64 },
        .{ .op = .umulh, .ty = .i64 }, .{ .op = .@"and", .ty = .i1 },  .{ .op = .@"or", .ty = .i1 },   .{ .op = .xor, .ty = .i1 },
        .{ .op = .trunc, .ty = .i1 },  .{ .op = .trunc, .ty = .i8 },   .{ .op = .trunc, .ty = .i16 },  .{ .op = .trunc, .ty = .i32 },
        .{ .op = .zext, .ty = .i32 },  .{ .op = .zext, .ty = .i64 },   .{ .op = .sext, .ty = .i32 },   .{ .op = .sext, .ty = .i64 },
    };
    for ([_]low.Type{ .i32, .i64 }) |ty| for ([_]low.Op{ .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .sdiv, .udiv, .srem, .urem }) |op| {
        required = required ++ &[_]select.Covers{.{ .op = op, .ty = ty }};
    };
    select.requireCoverage(Ops, rules, required);
}

fn inQuarter(comptime q: u8, comptime per_q: u8) fn (i64) bool {
    return struct {
        fn check(value: i64) bool {
            return value >= @as(i64, q) * per_q and value < @as(i64, q + 1) * per_q;
        }
    }.check;
}

fn laneInQuarter(comptime per_q: u8) fn (i64) i64 {
    return struct {
        fn map(value: i64) i64 {
            return @rem(value, per_q);
        }
    }.map;
}

const f32x8 = low.Type.vector(.f32, 8);
const f64x4 = low.Type.vector(.f64, 4);
const f32x16 = low.Type.vector(.f32, 16);
const f64x8 = low.Type.vector(.f64, 8);

const int_vectors_256 = [_]low.Type{
    low.Type.vector(.i8, 32),
    low.Type.vector(.i16, 16),
    low.Type.vector(.i32, 8),
    low.Type.vector(.i64, 4),
};

const int_vectors_512 = [_]low.Type{
    low.Type.vector(.i8, 64),
    low.Type.vector(.i16, 32),
    low.Type.vector(.i32, 16),
    low.Type.vector(.i64, 8),
};

const avx512_masks = [_]low.Type{
    low.Type.vector(.i1, 2),
    low.Type.vector(.i1, 4),
    low.Type.vector(.i1, 8),
    low.Type.vector(.i1, 16),
    low.Type.vector(.i1, 32),
    low.Type.vector(.i1, 64),
};

fn maskShift16(value: i64) i64 {
    return value & 15;
}

fn maskShift32(value: i64) i64 {
    return value & 31;
}

fn maskShift64(value: i64) i64 {
    return value & 63;
}

fn v3VectorRules() []const Rule {
    @setEvalBranchQuota(3_000_000);
    const xm = x64.xmm;
    var out: []const Rule = &.{};

    const VexFloat = struct { prefix: []const u8, ty: low.Type, name: []const u8, bytes: u8, wide: bool, is_f64: bool };
    for ([_]VexFloat{
        .{ .prefix = "vex_", .ty = f32x4, .name = "f32x4", .bytes = 16, .wide = false, .is_f64 = false },
        .{ .prefix = "vex_", .ty = f64x2, .name = "f64x2", .bytes = 16, .wide = false, .is_f64 = true },
        .{ .prefix = "", .ty = f32x8, .name = "f32x8", .bytes = 32, .wide = true, .is_f64 = false },
        .{ .prefix = "", .ty = f64x4, .name = "f64x4", .bytes = 32, .wide = true, .is_f64 = true },
    }) |v| {
        const p = v.prefix;
        const n = v.name;
        const label = "vex " ++ n ++ " ";
        if (v.ty == f64x2) {
            out = out ++ &[_]Rule{
                .{ .name = label ++ "from one lane", .match = node(.splat, v.ty, &.{any(0)}), .emit = .vex_lanes, .regs = unary, .imms = &.{.{ .lit = 0x44 }} },
            };
        } else {
            out = out ++ &[_]Rule{
                .{ .name = label ++ "from one lane", .match = node(.splat, v.ty, &.{any(0)}), .emit = named(p ++ "splat_" ++ n), .regs = unary },
            };
        }
        out = out ++ &[_]Rule{
            .{ .name = label ++ "square root", .match = node(.fsqrt, v.ty, &.{any(0)}), .emit = named(p ++ "sqrt_" ++ n), .regs = unary },
            .{ .name = label ++ "fma", .match = node(.fma, v.ty, &.{ any(0), any(1), any(2) }), .emit = named(p ++ "fma_" ++ n), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
            .{ .name = label ++ "from its bits", .match = node(.bitcast, v.ty, &.{any(0)}), .emit = .copy, .regs = unary },
        };
        for (lane_predicates, 0..) |cond, predicate| out = out ++ &[_]Rule{.{
            .name = label ++ "lanes " ++ @tagName(cond),
            .match = select.fcmp(2, &.{v.ty}, &.{ any(0), any(1) }),
            .emit = named(p ++ "cmp_" ++ n),
            .regs = binary,
            .imms = &.{.{ .lit = predicate }},
            .fits = &.{exactly(2, @backingInt(cond))},
        }};
        for ([_][]const u8{ "add", "sub", "mul", "div" }) |a| out = out ++ &[_]Rule{
            .{ .name = label ++ a, .match = node(@field(low.Op, "f" ++ a), v.ty, &.{ any(0), any(1) }), .emit = named(p ++ a ++ "_" ++ n), .regs = binary },
        };
        if (!v.wide) {
            out = out ++ &[_]Rule{
                .{ .name = label ++ "shuffle", .match = .{ .node = .{ .op = .shuffle, .ty = v.ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .vex_lanes, .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = if (!v.is_f64) pshufd32 else pshufd64 } }} },
            };
            if (!v.is_f64) {
                for (0..4) |k| {
                    out = out ++ &[_]Rule{
                        if (k == 0) .{
                            .name = label ++ "lane 0",
                            .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                            .emit = .copy,
                            .regs = unary,
                            .fits = &.{exactly(1, 0)},
                        } else .{
                            .name = label ++ "lane " ++ std.fmt.comptimePrint("{d}", .{k}),
                            .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                            .emit = .vex_lanes,
                            .regs = unary,
                            .imms = &.{.{ .lit = k }},
                            .fits = &.{exactly(1, k)},
                        },
                        .{
                            .name = label ++ "with lane " ++ std.fmt.comptimePrint("{d}", .{k}) ++ " replaced",
                            .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } },
                            .emit = .vex_insert_f32x4,
                            .regs = insert_lane,
                            .imms = &.{.{ .lit = k << 4 }},
                            .fits = &.{exactly(2, k)},
                        },
                    };
                }
            } else {
                out = out ++ &[_]Rule{
                    .{ .name = label ++ "lane 0", .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } }, .emit = .copy, .regs = unary, .fits = &.{exactly(1, 0)} },
                    .{ .name = label ++ "lane 1", .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } }, .emit = .vex_lanes, .regs = unary, .imms = &.{.{ .lit = 0xee }}, .fits = &.{exactly(1, 1)} },
                    .{ .name = label ++ "insert 0", .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } }, .emit = .vex_shuf_f64x2, .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 0 } }, .imms = &.{.{ .lit = 2 }}, .fits = &.{exactly(2, 0)} },
                    .{ .name = label ++ "insert 1", .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } }, .emit = .vex_shuf_f64x2, .regs = insert_lane, .imms = &.{.{ .lit = 0 }}, .fits = &.{exactly(2, 1)} },
                };
            }
        } else {
            out = out ++ &[_]Rule{
                .{ .name = label ++ "quarter 0", .match = .{ .node = .{ .op = .shuffle, .ty = if (v.is_f64) f64x2 else f32x4, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .copy, .regs = unary, .fits = &.{exactly(1, 0)} },
                .{ .name = label ++ "quarter 1", .match = .{ .node = .{ .op = .shuffle, .ty = if (v.is_f64) f64x2 else f32x4, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .extract_q1_f128, .regs = unary, .fits = &.{exactly(1, 1)} },
            };
            if (!v.is_f64) {
                for (0..8) |k| {
                    const q = k / 4;
                    const sub = k % 4;
                    const qs = std.fmt.comptimePrint("{d}", .{q});
                    out = out ++ &[_]Rule{
                        .{
                            .name = label ++ "lane " ++ std.fmt.comptimePrint("{d}", .{k}),
                            .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                            .emit = named("extract_f32x8_q" ++ qs),
                            .regs = unary,
                            .imms = &.{.{ .lit = sub }},
                            .fits = &.{exactly(1, k)},
                        },
                        .{
                            .name = label ++ "with lane " ++ std.fmt.comptimePrint("{d}", .{k}) ++ " replaced",
                            .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } },
                            .emit = named("insert_f32x8_q" ++ qs),
                            .regs = &.{ .result, .{ .temp = xm }, .{ .cap = 0 }, .{ .cap = 1 } },
                            .imms = &.{.{ .lit = sub << 4 }},
                            .fits = &.{exactly(2, k)},
                        },
                    };
                }
            } else {
                for (0..4) |k| {
                    const q = k / 2;
                    const sub = k % 2;
                    const qs = std.fmt.comptimePrint("{d}", .{q});
                    const shuf: i64 = if (sub == 0) 0x44 else 0xee;
                    const ins_op = if (sub == 0) named("insert_f64x4_lo_q" ++ qs) else named("insert_f64x4_hi_q" ++ qs);
                    out = out ++ &[_]Rule{
                        .{
                            .name = label ++ "lane " ++ std.fmt.comptimePrint("{d}", .{k}),
                            .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                            .emit = named("extract_f64x4_q" ++ qs),
                            .regs = unary,
                            .imms = &.{.{ .lit = shuf }},
                            .fits = &.{exactly(1, k)},
                        },
                        .{
                            .name = label ++ "with lane " ++ std.fmt.comptimePrint("{d}", .{k}) ++ " replaced",
                            .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } },
                            .emit = ins_op,
                            .regs = &.{ .result, .{ .temp = xm }, .{ .cap = 0 }, .{ .cap = 1 } },
                            .fits = &.{exactly(2, k)},
                        },
                    };
                }
            }
        }
        const bname = std.fmt.comptimePrint("{d}", .{v.bytes});
        for (laneAddresses(.{ .bytes = v.bytes, .scale = 0, .name = bname }, v.ty.element().bytes())) |at| out = out ++ &[_]Rule{
            .{ .name = "vex load " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = v.ty, .width = v.bytes, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(p ++ at.prefix ++ "load" ++ indexed(at) ++ n), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
            .{ .name = "vex store " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = v.bytes, .orders = &store_orders, .of = &.{v.ty}, .args = &.{ any(5), at.pat } } }, .emit = named(p ++ at.prefix ++ "store" ++ indexed(at) ++ n), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
        };
    }

    const VexRawGroup = struct { prefix: []const u8, bits: []const u8, bytes: u8, vecs: []const low.Type };
    for ([_]VexRawGroup{
        .{ .prefix = "vex_", .bits = "128", .bytes = 16, .vecs = &int_vectors },
        .{ .prefix = "", .bits = "256", .bytes = 32, .vecs = &int_vectors_256 },
    }) |grp| {
        const p = grp.prefix;
        const b = grp.bits;
        for ([_]low.Op{ .@"and", .@"or", .xor }) |o| out = out ++ &[_]Rule{
            .{ .name = "vex i" ++ b ++ " " ++ @tagName(o), .match = .{ .node = .{ .op = o, .among = grp.vecs, .args = &.{ any(0), any(1) } } }, .emit = named(p ++ @tagName(o) ++ "_i" ++ b), .regs = binary },
        };
        out = out ++ constantSplats("vex i" ++ b, grp.vecs, named(p ++ "zero_i" ++ b), named(p ++ "ones_i" ++ b));
        for (select.ones(2)) |all| out = out ++ &[_]Rule{.{
            .name = "vex i" ++ b ++ " andn" ++ all.name,
            .match = .{ .node = .{ .op = .@"and", .among = grp.vecs, .args = &.{ any(0), node(.xor, null, &.{ any(1), node(.splat, null, &.{all.lane}) }) } } },
            .emit = named(p ++ "andn_i" ++ b),
            .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 0 } },
            .fits = &.{all.fit},
        }};
        const bname = std.fmt.comptimePrint("{d}", .{grp.bytes});
        for (laneAddresses(.{ .bytes = grp.bytes, .scale = 0, .name = bname }, null)) |at| out = out ++ &[_]Rule{
            .{ .name = "vex load i" ++ b ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .among = grp.vecs, .width = grp.bytes, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(p ++ at.prefix ++ "load" ++ indexed(at) ++ "i" ++ b), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
            .{ .name = "vex store i" ++ b ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = grp.bytes, .orders = &store_orders, .of = grp.vecs, .args = &.{ any(5), at.pat } } }, .emit = named(p ++ at.prefix ++ "store" ++ indexed(at) ++ "i" ++ b), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
        };
    }
    out = out ++ widenRules(&.{ .{ "vex_", 128 }, .{ "", 256 } });
    out = out ++ narrowRules(&.{ .{ "vex_", 128, .vex }, .{ "", 256, .vex } });
    out = out ++ permuteRules("", 256);
    out = out ++ blendRules(.vex);

    const VexInt = struct { prefix: []const u8, ty: low.Type, name: []const u8, wide: bool, ops: []const low.Op, mul64: bool, shifts: []const low.Op, per_q: u8 };
    for ([_]VexInt{
        .{ .prefix = "vex_", .ty = low.Type.vector(.i8, 16), .name = "i8x16", .wide = false, .ops = &.{ .add, .sub, .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat, .smin, .smax, .umin, .umax }, .mul64 = false, .shifts = &.{}, .per_q = 16 },
        .{ .prefix = "vex_", .ty = low.Type.vector(.i16, 8), .name = "i16x8", .wide = false, .ops = &.{ .add, .sub, .mul, .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat, .smin, .smax, .umin, .umax }, .mul64 = false, .shifts = &.{}, .per_q = 8 },
        .{ .prefix = "vex_", .ty = low.Type.vector(.i32, 4), .name = "i32x4", .wide = false, .ops = &.{ .add, .sub, .mul, .smin, .smax, .umin, .umax }, .mul64 = false, .shifts = &.{ .shl, .lshr, .ashr }, .per_q = 4 },
        .{ .prefix = "vex_", .ty = low.Type.vector(.i64, 2), .name = "i64x2", .wide = false, .ops = &.{ .add, .sub }, .mul64 = true, .shifts = &.{ .shl, .lshr }, .per_q = 2 },
        .{ .prefix = "", .ty = low.Type.vector(.i8, 32), .name = "i8x32", .wide = true, .ops = &.{ .add, .sub, .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat, .smin, .smax, .umin, .umax }, .mul64 = false, .shifts = &.{}, .per_q = 16 },
        .{ .prefix = "", .ty = low.Type.vector(.i16, 16), .name = "i16x16", .wide = true, .ops = &.{ .add, .sub, .mul, .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat, .smin, .smax, .umin, .umax }, .mul64 = false, .shifts = &.{}, .per_q = 8 },
        .{ .prefix = "", .ty = low.Type.vector(.i32, 8), .name = "i32x8", .wide = true, .ops = &.{ .add, .sub, .mul, .smin, .smax, .umin, .umax }, .mul64 = false, .shifts = &.{ .shl, .lshr, .ashr }, .per_q = 4 },
        .{ .prefix = "", .ty = low.Type.vector(.i64, 4), .name = "i64x4", .wide = true, .ops = &.{ .add, .sub }, .mul64 = true, .shifts = &.{ .shl, .lshr }, .per_q = 2 },
    }) |v| {
        const p = v.prefix;
        const n = v.name;
        const label = "vex " ++ n ++ " ";
        out = out ++ &[_]Rule{
            .{ .name = label ++ "from one lane", .match = node(.splat, v.ty, &.{any(0)}), .emit = named(p ++ "splat_" ++ n), .regs = unary },
            .{ .name = label ++ "from its mask", .match = fromMask(.sext, v.ty), .emit = .copy, .regs = unary },
            .{ .name = label ++ "from vector bitcast", .match = node(.bitcast, v.ty, &.{any(0)}), .emit = .copy, .regs = unary },
        };
        for (v.ops) |o| out = out ++ &[_]Rule{
            .{ .name = label ++ @tagName(o), .match = node(o, v.ty, &.{ any(0), any(1) }), .emit = named(p ++ @tagName(o) ++ "_" ++ n), .regs = binary },
        };
        if (v.mul64) out = out ++ &[_]Rule{
            .{ .name = label ++ "mul", .match = node(.mul, v.ty, &.{ any(0), any(1) }), .emit = named(p ++ "mul_" ++ n), .regs = &.{ .result, .{ .temp = xm }, .{ .temp = xm }, .{ .cap = 0 }, .{ .cap = 1 } } },
        };
        const mask_fn = if (v.ty.element() == .i32) maskShift32 else maskShift64;
        for (v.shifts) |o| {
            const oname = @tagName(o);
            out = out ++ &[_]Rule{
                .{
                    .name = label ++ oname ++ " by constant splat",
                    .match = node(o, v.ty, &.{ any(0), node(.splat, v.ty, &.{konst(1)}) }),
                    .emit = named(p ++ oname ++ "_imm_" ++ n),
                    .regs = unary,
                    .imms = &.{.{ .map = .{ .capture = 1, .function = mask_fn } }},
                },
                .{
                    .name = label ++ oname,
                    .match = node(o, v.ty, &.{ any(0), any(1) }),
                    .emit = named(p ++ oname ++ "_" ++ n),
                    .regs = &.{ .result, .{ .temp = g }, .{ .temp = xm }, .{ .cap = 0 }, .{ .cap = 1 } },
                },
            };
        }
        for ([_]struct { low.op.IntCond, []const u8 }{ .{ .eq, "cmpeq_" }, .{ .sgt, "cmpgt_" } }) |c| out = out ++ &[_]Rule{.{
            .name = label ++ "lanes " ++ @tagName(c[0]),
            .match = select.icmp(2, &.{v.ty}, &.{ any(0), any(1) }),
            .emit = named(p ++ c[1] ++ n),
            .regs = binary,
            .fits = &.{exactly(2, @backingInt(c[0]))},
        }};
        if (!v.wide) {
            if (v.ty.element() == .i32 or v.ty.element() == .i64) {
                out = out ++ &[_]Rule{
                    .{ .name = label ++ "shuffle", .match = .{ .node = .{ .op = .shuffle, .ty = v.ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .vex_lanes, .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = if (v.ty.element() == .i32) pshufd32 else pshufd64 } }} },
                };
            } else {
                out = out ++ &[_]Rule{
                    .{ .name = label ++ "shuffle", .match = .{ .node = .{ .op = .shuffle, .ty = v.ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .vex_shuffle_i128, .regs = unary, .imms = &.{.{ .cap = 1 }} },
                };
            }
            if (v.ty == low.Type.vector(.i64, 2)) out = out ++ &[_]Rule{.{
                .name = label ++ "zero-high insert lane 0",
                .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ node(.splat, v.ty, &.{konst(0)}), any(1) } } },
                .emit = .vex_movq_xr,
                .regs = &.{ .result, .{ .cap = 1 } },
                .fits = &.{ exactly(0, 0), exactly(2, 0) },
            }};
            out = out ++ &[_]Rule{
                .{ .name = label ++ "extract", .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } }, .emit = named(p ++ "extract_" ++ n), .regs = unary, .imms = &.{.{ .cap = 1 }} },
                .{ .name = label ++ "insert", .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } }, .emit = named(p ++ "insert_" ++ n), .regs = binary, .imms = &.{.{ .cap = 2 }} },
            };
        } else {
            const half_ty = low.Type.vector(v.ty.element(), v.per_q);
            out = out ++ &[_]Rule{
                .{ .name = label ++ "quarter 0", .match = .{ .node = .{ .op = .shuffle, .ty = half_ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .copy, .regs = unary, .fits = &.{exactly(1, 0)} },
                .{ .name = label ++ "quarter 1", .match = .{ .node = .{ .op = .shuffle, .ty = half_ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .extract_q1_i128, .regs = unary, .fits = &.{exactly(1, 1)} },
            };
            for ([_]u8{ 0, 1 }) |q| {
                const qs = std.fmt.comptimePrint("{d}", .{q});
                out = out ++ &[_]Rule{
                    .{
                        .name = label ++ "extract q" ++ qs,
                        .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                        .emit = named("extract_" ++ n ++ "_q" ++ qs),
                        .regs = &.{ .result, .{ .temp = xm }, .{ .cap = 0 } },
                        .imms = &.{.{ .map = .{ .capture = 1, .function = laneInQuarter(v.per_q) } }},
                        .fits = &.{.{ .capture = 1, .fit = .{ .predicate = inQuarter(q, v.per_q) } }},
                    },
                    .{
                        .name = label ++ "insert q" ++ qs,
                        .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } },
                        .emit = named("insert_" ++ n ++ "_q" ++ qs),
                        .regs = &.{ .result, .{ .temp = xm }, .{ .cap = 0 }, .{ .cap = 1 } },
                        .imms = &.{.{ .map = .{ .capture = 2, .function = laneInQuarter(v.per_q) } }},
                        .fits = &.{.{ .capture = 2, .fit = .{ .predicate = inQuarter(q, v.per_q) } }},
                    },
                };
            }
        }
    }
    return out;
}

pub const v3_rules: []const Rule = blk: {
    @setEvalBranchQuota(10_000_000);
    var out: []const Rule = scalarRules(true, "vex_") ++ prefetches(false);
    for (floats) |f| out = out ++ vectorFloatFamily(f, "vex_");
    out = out ++ rotateBytes(16, .vex_shuffle_i128) ++ rotateBytes(32, .shuffle_i256) ++ v3VectorRules();
    out = out ++ bitmaskRules(.x86_64_v3);
    break :blk out;
};

fn vectorFloatFamily(comptime f: Float, comptime prefix: []const u8) []const Rule {
    const label = prefix ++ f.name ++ " ";
    const n = f.name;
    const masked = &[_]select.Reg{ .result, .{ .temp = g }, .{ .cap = 0 } };
    var out: []const Rule = &.{
        .{ .name = label ++ "zero", .match = select.valued(.fconst, f.ty, 0), .emit = named(prefix ++ "fzero_xmm"), .regs = &.{.result}, .fits = &.{exactly(0, 0)} },
        .{ .name = label ++ "constant", .match = select.valued(.fconst, f.ty, 0), .emit = named(prefix ++ "fconst_" ++ n), .regs = &.{ .result, .{ .temp = g } }, .imms = &.{.{ .cap = 0 }} },
        .{ .name = label ++ "square root", .match = node(.fsqrt, f.ty, &.{any(0)}), .emit = named(prefix ++ "sqrt_" ++ n), .regs = unary },
        .{ .name = label ++ "fma", .match = node(.fma, f.ty, &.{ any(0), any(1), any(2) }), .emit = named(prefix ++ "fma_" ++ n), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
        .{ .name = label ++ "floor", .match = node(.ffloor, f.ty, &.{any(0)}), .emit = named(prefix ++ "ffloor_" ++ n), .regs = unary },
        .{ .name = label ++ "ceiling", .match = node(.fceil, f.ty, &.{any(0)}), .emit = named(prefix ++ "fceil_" ++ n), .regs = unary },
        .{ .name = label ++ "truncation", .match = node(.ftrunc, f.ty, &.{any(0)}), .emit = named(prefix ++ "ftrunc_" ++ n), .regs = unary },
        .{ .name = label ++ "nearest, ties to even", .match = node(.fnearest, f.ty, &.{any(0)}), .emit = named(prefix ++ "fnearest_" ++ n), .regs = unary },
        .{ .name = label ++ "negation", .match = node(.fneg, f.ty, &.{any(0)}), .emit = named(prefix ++ "fneg_" ++ n), .regs = masked },
        .{ .name = label ++ "magnitude", .match = node(.fabs, f.ty, &.{any(0)}), .emit = named(prefix ++ "fabs_" ++ n), .regs = masked },
        .{ .name = label ++ "from " ++ @tagName(f.other), .match = converts(if (f.ty == .f64) .fpromote else .fdemote, f.ty, &.{f.other}), .emit = named(prefix ++ "fconvert_" ++ @tagName(f.other)), .regs = unary },
        .{ .name = label ++ "from signed i32", .match = converts(.sitofp, f.ty, &.{.i32}), .emit = named(prefix ++ "sitofp32_" ++ n), .regs = unary },
        .{ .name = label ++ "from signed i64", .match = converts(.sitofp, f.ty, &.{.i64}), .emit = named(prefix ++ "sitofp64_" ++ n), .regs = unary },
        .{ .name = label ++ "from unsigned i32", .match = converts(.uitofp, f.ty, &.{.i32}), .emit = named(prefix ++ "uitofp32_" ++ n), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 } } },
        .{ .name = prefix ++ "signed i32 from " ++ n, .match = converts(.fptosi, .i32, &.{f.ty}), .emit = named(prefix ++ "fptosi32_" ++ n), .regs = unary },
        .{ .name = prefix ++ "signed i64 from " ++ n, .match = converts(.fptosi, .i64, &.{f.ty}), .emit = named(prefix ++ "fptosi64_" ++ n), .regs = unary },
        .{ .name = prefix ++ "unsigned i32 from " ++ n, .match = converts(.fptoui, .i32, &.{f.ty}), .emit = named(prefix ++ "fptosi64_" ++ n), .regs = unary },
        .{ .name = label ++ "bits of " ++ @tagName(f.int), .match = converts(.bitcast, f.ty, &.{f.int}), .emit = named(prefix ++ "bits_to_" ++ n), .regs = unary },
        .{ .name = prefix ++ @tagName(f.int) ++ " bits of " ++ n, .match = converts(.bitcast, f.int, &.{f.ty}), .emit = named(prefix ++ "bits_of_" ++ n), .regs = unary },
        .{ .name = label ++ "equal", .match = select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) }), .emit = named(prefix ++ "fcmp_" ++ n ++ "_oeq"), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } }, .fits = &.{exactly(2, @backingInt(low.op.FloatCond.oeq))} },
        .{ .name = label ++ "unequal or unordered", .match = select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) }), .emit = named(prefix ++ "fcmp_" ++ n ++ "_une"), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } }, .fits = &.{exactly(2, @backingInt(low.op.FloatCond.une))} },
    };
    for ([_][]const u8{ "add", "sub", "mul", "div" }) |a| out = out ++ &[_]Rule{
        .{ .name = label ++ a, .match = node(@field(low.Op, "f" ++ a), f.ty, &.{ any(0), any(1) }), .emit = named(prefix ++ a ++ "_" ++ n), .regs = binary },
    };
    out = out ++ foldedFloatRules(f, prefix);
    for (compares) |c| out = out ++ &[_]Rule{
        .{ .name = label ++ "compare " ++ @tagName(c.cond), .match = select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) }), .emit = named(prefix ++ "fcmp_" ++ n ++ "_set"), .regs = if (c.swap) &.{ .result, .{ .cap = 1 }, .{ .cap = 0 } } else binary, .imms = &.{.{ .lit = @backingInt(c.cc) }}, .fits = &.{exactly(2, @backingInt(c.cond))}, .leaves = .{ .who = .result, .cond = .{ .lit = @backingInt(c.cc) } } },
    };
    for ([_]low.Op{ .@"and", .@"or" }) |o| out = out ++ &[_]Rule{.{
        .name = label ++ "bits joined by " ++ @tagName(o),
        .match = node(.bitcast, f.ty, &.{node(o, f.int, &.{ node(.bitcast, f.int, &.{any(0)}), node(.bitcast, f.int, &.{any(1)}) })}),
        .emit = named(prefix ++ @tagName(o) ++ "_i128"),
        .regs = binary,
    }};
    for ([_]struct { []const u8, low.op.FloatCond, bool }{ .{ "min", .olt, false }, .{ "min", .ogt, true }, .{ "max", .ogt, false }, .{ "max", .olt, true } }) |m| out = out ++ &[_]Rule{.{
        .name = label ++ m[0] ++ " as a select on " ++ @tagName(m[1]),
        .match = .{ .node = .{ .op = .select, .ty = f.ty, .args = &.{ select.fcmp(2, &.{f.ty}, if (m[2]) &.{ any(1), any(0) } else &.{ any(0), any(1) }), any(0), any(1) } } },
        .emit = named(prefix ++ m[0] ++ "_" ++ n),
        .regs = binary,
        .fits = &.{exactly(2, @backingInt(m[1]))},
    }};
    for (compares) |c| {
        const x: select.Reg = .{ .cap = if (c.swap) 1 else 0 };
        const y: select.Reg = .{ .cap = if (c.swap) 0 else 1 };
        const holds = &[_]select.Bound{exactly(4, @backingInt(c.cond))};
        out = out ++ &[_]Rule{
            .{ .name = label ++ "branch on compare " ++ @tagName(c.cond), .match = node(.cond_br, null, &.{select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) })}), .emit = named(prefix ++ "fcmp_" ++ n ++ "_jcc"), .regs = &.{ x, y }, .imms = &.{.{ .lit = @backingInt(c.cc) }}, .fits = &.{exactly(2, @backingInt(c.cond))} },
            .{ .name = label ++ "select on compare " ++ @tagName(c.cond), .match = .{ .node = .{ .op = .select, .among = &gprs, .args = &.{ select.fcmp(4, &.{f.ty}, &.{ any(0), any(1) }), any(2), any(3) } } }, .emit = named(prefix ++ "fcmp_" ++ n ++ "_select"), .regs = &.{ .result, x, y, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{.{ .lit = @backingInt(c.cc) }}, .fits = holds },
            .{ .name = label ++ "select between floats on compare " ++ @tagName(c.cond), .match = .{ .node = .{ .op = .select, .among = &.{ .f32, .f64 }, .args = &.{ select.fcmp(4, &.{f.ty}, &.{ any(0), any(1) }), any(2), any(3) } } }, .emit = named(prefix ++ "fcmp_" ++ n ++ "_fselect"), .regs = &.{ .result, x, y, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{.{ .lit = @backingInt(c.cc) ^ 1 }}, .fits = holds },
        };
    }
    for (accesses) |a| {
        if (a.bytes != f.bytes) continue;
        for (addresses(a)) |at| out = out ++ &[_]Rule{
            .{ .name = prefix ++ "load " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = f.ty, .width = a.bytes, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(prefix ++ at.prefix ++ "load" ++ indexed(at) ++ n), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
            .{ .name = prefix ++ "store " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = a.bytes, .orders = &store_orders, .of = &.{f.ty}, .args = &.{ any(5), at.pat } } }, .emit = named(prefix ++ at.prefix ++ "store" ++ indexed(at) ++ n), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
        };
    }
    const off_pats = [_]struct { []const u8, Pat, select.Imm }{
        .{ "offset", node(.ptr_add, null, &.{ any(0), any(1) }), .{ .lit = 0 } },
        .{ "displaced offset", node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), konst(3) }), any(1) }), .{ .cap = 3 } },
        .{ "outer-displaced offset", node(.ptr_add, null, &.{ node(.ptr_add, null, &.{ any(0), any(1) }), konst(3) }), .{ .cap = 3 } },
    };
    for (off_pats) |p| out = out ++ &[_]Rule{
        .{ .name = prefix ++ "load " ++ n ++ ", " ++ p[0], .match = .{ .node = .{ .op = .load, .ty = f.ty, .width = f.bytes, .orders = &load_orders, .args = &.{p[1]} } }, .emit = named(prefix ++ "mload_off_" ++ n), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{p[2]} },
        .{ .name = prefix ++ "store " ++ n ++ ", " ++ p[0], .match = .{ .node = .{ .op = .store, .width = f.bytes, .orders = &store_orders, .of = &.{f.ty}, .args = &.{ any(5), p[1] } } }, .emit = named(prefix ++ "mstore_off_" ++ n), .regs = &.{ .{ .cap = 5 }, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{p[2]} },
    };
    return out;
}

const evex_fcmp_predicates = [_]struct { cond: low.op.FloatCond, imm: i64 }{
    .{ .cond = .oeq, .imm = 0 },
    .{ .cond = .olt, .imm = 1 },
    .{ .cond = .ole, .imm = 2 },
    .{ .cond = .uno, .imm = 3 },
    .{ .cond = .une, .imm = 4 },
    .{ .cond = .uge, .imm = 5 },
    .{ .cond = .ugt, .imm = 6 },
    .{ .cond = .ord, .imm = 7 },
    .{ .cond = .ueq, .imm = 8 },
    .{ .cond = .ult, .imm = 9 },
    .{ .cond = .ule, .imm = 10 },
    .{ .cond = .one, .imm = 12 },
    .{ .cond = .oge, .imm = 13 },
    .{ .cond = .ogt, .imm = 14 },
};

const evex_scmp_predicates = [_]struct { cond: low.op.IntCond, imm: i64 }{
    .{ .cond = .eq, .imm = 0 },
    .{ .cond = .slt, .imm = 1 },
    .{ .cond = .sle, .imm = 2 },
    .{ .cond = .ne, .imm = 4 },
    .{ .cond = .sge, .imm = 5 },
    .{ .cond = .sgt, .imm = 6 },
};

const evex_ucmp_predicates = [_]struct { cond: low.op.IntCond, imm: i64 }{
    .{ .cond = .ult, .imm = 1 },
    .{ .cond = .ule, .imm = 2 },
    .{ .cond = .uge, .imm = 5 },
    .{ .cond = .ugt, .imm = 6 },
};

fn v4VectorAndMaskRules() []const Rule {
    @setEvalBranchQuota(3_000_000);
    const xm = x64.xmm;
    var out: []const Rule = &.{
        .{ .name = "mask and", .match = .{ .node = .{ .op = .@"and", .among = &avx512_masks, .args = &.{ any(0), any(1) } } }, .emit = .kand, .regs = binary },
        .{ .name = "mask or", .match = .{ .node = .{ .op = .@"or", .among = &avx512_masks, .args = &.{ any(0), any(1) } } }, .emit = .kor, .regs = binary },
        .{ .name = "mask xor", .match = .{ .node = .{ .op = .xor, .among = &avx512_masks, .args = &.{ any(0), any(1) } } }, .emit = .kxor, .regs = binary },
        .{ .name = "mask splat", .match = .{ .node = .{ .op = .splat, .among = &avx512_masks, .args = &.{any(0)} } }, .emit = .ksplat, .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 } } },
        .{ .name = "mask extract", .match = .{ .node = .{ .op = .extract, .of = &avx512_masks, .value = 1, .args = &.{any(0)} } }, .emit = .kextract, .regs = unary, .imms = &.{.{ .cap = 1 }} },
        .{ .name = "mask insert", .match = .{ .node = .{ .op = .insert, .among = &avx512_masks, .value = 2, .args = &.{ any(0), any(1) } } }, .emit = .kinsert, .regs = &.{ .result, .{ .temp = g }, .{ .temp = g }, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .cap = 2 }} },
    };

    const EvexFVec = struct { ty: low.Type, name: []const u8, bytes: u8, quarters: u8, is_f64: bool };
    for ([_]EvexFVec{
        .{ .ty = f32x4, .name = "f32x4", .bytes = 16, .quarters = 1, .is_f64 = false },
        .{ .ty = f64x2, .name = "f64x2", .bytes = 16, .quarters = 1, .is_f64 = true },
        .{ .ty = f32x8, .name = "f32x8", .bytes = 32, .quarters = 2, .is_f64 = false },
        .{ .ty = f64x4, .name = "f64x4", .bytes = 32, .quarters = 2, .is_f64 = true },
        .{ .ty = f32x16, .name = "f32x16", .bytes = 64, .quarters = 4, .is_f64 = false },
        .{ .ty = f64x8, .name = "f64x8", .bytes = 64, .quarters = 4, .is_f64 = true },
    }) |v| {
        const n = v.name;
        const label = "evex " ++ n ++ " ";
        if (v.ty == f64x2) {
            out = out ++ &[_]Rule{
                .{ .name = label ++ "from one lane", .match = node(.splat, v.ty, &.{any(0)}), .emit = .evex_lanes, .regs = unary, .imms = &.{.{ .lit = 0x44 }} },
            };
        } else {
            out = out ++ &[_]Rule{
                .{ .name = label ++ "from one lane", .match = node(.splat, v.ty, &.{any(0)}), .emit = named("evex_splat_" ++ n), .regs = unary },
            };
        }
        out = out ++ &[_]Rule{
            .{ .name = label ++ "square root", .match = node(.fsqrt, v.ty, &.{any(0)}), .emit = named("evex_sqrt_" ++ n), .regs = unary },
            .{ .name = label ++ "fma", .match = node(.fma, v.ty, &.{ any(0), any(1), any(2) }), .emit = named("evex_fma_" ++ n), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
            .{ .name = label ++ "select", .match = node(.select, v.ty, &.{ any(0), any(1), any(2) }), .emit = named("evex_blend_" ++ n), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 2 }, .{ .cap = 1 } } },
            .{ .name = label ++ "from its bits", .match = node(.bitcast, v.ty, &.{any(0)}), .emit = .copy, .regs = unary },
        };
        for ([_][]const u8{ "add", "sub", "mul", "div" }) |a| out = out ++ &[_]Rule{
            .{ .name = label ++ a, .match = node(@field(low.Op, "f" ++ a), v.ty, &.{ any(0), any(1) }), .emit = named("evex_" ++ a ++ "_" ++ n), .regs = binary },
        };
        for (evex_fcmp_predicates) |p| out = out ++ &[_]Rule{.{
            .name = label ++ "fcmp " ++ @tagName(p.cond),
            .match = select.fcmp(2, &.{v.ty}, &.{ any(0), any(1) }),
            .emit = named("evex_cmp_" ++ n),
            .regs = binary,
            .imms = &.{.{ .lit = p.imm }},
            .fits = &.{exactly(2, @backingInt(p.cond))},
        }};
        if (v.quarters == 1) {
            out = out ++ &[_]Rule{
                .{ .name = label ++ "shuffle", .match = .{ .node = .{ .op = .shuffle, .ty = v.ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .evex_lanes, .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = if (!v.is_f64) pshufd32 else pshufd64 } }} },
            };
            if (!v.is_f64) {
                for (0..4) |k| {
                    out = out ++ &[_]Rule{
                        if (k == 0) .{
                            .name = label ++ "lane 0",
                            .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                            .emit = .copy,
                            .regs = unary,
                            .fits = &.{exactly(1, 0)},
                        } else .{
                            .name = label ++ "lane " ++ std.fmt.comptimePrint("{d}", .{k}),
                            .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                            .emit = .evex_lanes,
                            .regs = unary,
                            .imms = &.{.{ .lit = k }},
                            .fits = &.{exactly(1, k)},
                        },
                        .{
                            .name = label ++ "with lane " ++ std.fmt.comptimePrint("{d}", .{k}) ++ " replaced",
                            .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } },
                            .emit = .evex_insert_f32x4,
                            .regs = insert_lane,
                            .imms = &.{.{ .lit = k << 4 }},
                            .fits = &.{exactly(2, k)},
                        },
                    };
                }
            } else {
                out = out ++ &[_]Rule{
                    .{ .name = label ++ "lane 0", .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } }, .emit = .copy, .regs = unary, .fits = &.{exactly(1, 0)} },
                    .{ .name = label ++ "lane 1", .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } }, .emit = .evex_lanes, .regs = unary, .imms = &.{.{ .lit = 0xee }}, .fits = &.{exactly(1, 1)} },
                    .{ .name = label ++ "insert 0", .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } }, .emit = .evex_shuf_f64x2, .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 0 } }, .imms = &.{.{ .lit = 2 }}, .fits = &.{exactly(2, 0)} },
                    .{ .name = label ++ "insert 1", .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } }, .emit = .evex_shuf_f64x2, .regs = insert_lane, .imms = &.{.{ .lit = 0 }}, .fits = &.{exactly(2, 1)} },
                };
            }
        } else {
            const q_dst = if (v.is_f64) f64x2 else f32x4;
            const ext_op: Op = if (v.quarters == 2) .evex_extract_q_f128_y else .evex_extract_q_f128_z;
            out = out ++ &[_]Rule{
                .{ .name = label ++ "quarter 0", .match = .{ .node = .{ .op = .shuffle, .ty = q_dst, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .copy, .regs = unary, .fits = &.{exactly(1, 0)} },
                .{ .name = label ++ "quarter hi", .match = .{ .node = .{ .op = .shuffle, .ty = q_dst, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = ext_op, .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 8, .signed = false, .predicate = isNonZero } }} },
            };
            const per_q: usize = if (v.is_f64) 2 else 4;
            const total: usize = @as(usize, v.quarters) * per_q;
            for (0..total) |k| {
                const q = k / per_q;
                const sub = k % per_q;
                const qs = std.fmt.comptimePrint("{d}", .{q});
                if (!v.is_f64) {
                    out = out ++ &[_]Rule{
                        .{ .name = label ++ "lane " ++ std.fmt.comptimePrint("{d}", .{k}), .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } }, .emit = named("evex_extract_" ++ n ++ "_q" ++ qs), .regs = unary, .imms = &.{.{ .lit = sub }}, .fits = &.{exactly(1, k)} },
                        .{ .name = label ++ "insert " ++ std.fmt.comptimePrint("{d}", .{k}), .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } }, .emit = named("evex_insert_" ++ n ++ "_q" ++ qs), .regs = &.{ .result, .{ .temp = xm }, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .lit = sub << 4 }}, .fits = &.{exactly(2, k)} },
                    };
                } else {
                    const shuf: i64 = if (sub == 0) 0x44 else 0xee;
                    const ins_op = if (sub == 0) named("evex_insert_" ++ n ++ "_lo_q" ++ qs) else named("evex_insert_" ++ n ++ "_hi_q" ++ qs);
                    out = out ++ &[_]Rule{
                        .{ .name = label ++ "lane " ++ std.fmt.comptimePrint("{d}", .{k}), .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } }, .emit = named("evex_extract_" ++ n ++ "_q" ++ qs), .regs = unary, .imms = &.{.{ .lit = shuf }}, .fits = &.{exactly(1, k)} },
                        .{ .name = label ++ "insert " ++ std.fmt.comptimePrint("{d}", .{k}), .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } }, .emit = ins_op, .regs = &.{ .result, .{ .temp = xm }, .{ .cap = 0 }, .{ .cap = 1 } }, .fits = &.{exactly(2, k)} },
                    };
                }
            }
        }
        const bname = std.fmt.comptimePrint("{d}", .{v.bytes});
        for (laneAddresses(.{ .bytes = v.bytes, .scale = 0, .name = bname }, v.ty.element().bytes())) |at| out = out ++ &[_]Rule{
            .{ .name = "evex load " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = v.ty, .width = v.bytes, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named("evex_" ++ at.prefix ++ "load" ++ indexed(at) ++ n), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
            .{ .name = "evex store " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = v.bytes, .orders = &store_orders, .of = &.{v.ty}, .args = &.{ any(5), at.pat } } }, .emit = named("evex_" ++ at.prefix ++ "store" ++ indexed(at) ++ n), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
        };
    }

    const RawIntGroup = struct { bits: []const u8, bytes: u8, vecs: []const low.Type };
    for ([_]RawIntGroup{
        .{ .bits = "128", .bytes = 16, .vecs = &int_vectors },
        .{ .bits = "256", .bytes = 32, .vecs = &int_vectors_256 },
        .{ .bits = "512", .bytes = 64, .vecs = &int_vectors_512 },
    }) |grp| {
        const b = grp.bits;
        for ([_]low.Op{ .@"and", .@"or", .xor }) |o| out = out ++ &[_]Rule{
            .{ .name = "evex i" ++ b ++ " " ++ @tagName(o), .match = .{ .node = .{ .op = o, .among = grp.vecs, .args = &.{ any(0), any(1) } } }, .emit = named("evex_" ++ @tagName(o) ++ "_i" ++ b), .regs = binary },
        };
        out = out ++ constantSplats("evex i" ++ b, grp.vecs, named("evex_zero_i" ++ b), named("evex_ones_i" ++ b));
        for (select.ones(2)) |all| out = out ++ &[_]Rule{.{
            .name = "evex i" ++ b ++ " andn" ++ all.name,
            .match = .{ .node = .{ .op = .@"and", .among = grp.vecs, .args = &.{ any(0), node(.xor, null, &.{ any(1), node(.splat, null, &.{all.lane}) }) } } },
            .emit = named("evex_andn_i" ++ b),
            .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 0 } },
            .fits = &.{all.fit},
        }};
        const bname = std.fmt.comptimePrint("{d}", .{grp.bytes});
        for (laneAddresses(.{ .bytes = grp.bytes, .scale = 0, .name = bname }, null)) |at| out = out ++ &[_]Rule{
            .{ .name = "evex load i" ++ b ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .among = grp.vecs, .width = grp.bytes, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named("evex_" ++ at.prefix ++ "load" ++ indexed(at) ++ "i" ++ b), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
            .{ .name = "evex store i" ++ b ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = grp.bytes, .orders = &store_orders, .of = grp.vecs, .args = &.{ any(5), at.pat } } }, .emit = named("evex_" ++ at.prefix ++ "store" ++ indexed(at) ++ "i" ++ b), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = &.{at.disp}, .fits = at.fits },
        };
    }

    const EvexIVec = struct { ty: low.Type, name: []const u8, has_mul: bool, quarters: u8, per_q: u8 };
    for ([_]EvexIVec{
        .{ .ty = low.Type.vector(.i8, 16), .name = "i8x16", .has_mul = false, .quarters = 1, .per_q = 16 },
        .{ .ty = low.Type.vector(.i16, 8), .name = "i16x8", .has_mul = true, .quarters = 1, .per_q = 8 },
        .{ .ty = low.Type.vector(.i32, 4), .name = "i32x4", .has_mul = true, .quarters = 1, .per_q = 4 },
        .{ .ty = low.Type.vector(.i64, 2), .name = "i64x2", .has_mul = true, .quarters = 1, .per_q = 2 },
        .{ .ty = low.Type.vector(.i8, 32), .name = "i8x32", .has_mul = false, .quarters = 2, .per_q = 16 },
        .{ .ty = low.Type.vector(.i16, 16), .name = "i16x16", .has_mul = true, .quarters = 2, .per_q = 8 },
        .{ .ty = low.Type.vector(.i32, 8), .name = "i32x8", .has_mul = true, .quarters = 2, .per_q = 4 },
        .{ .ty = low.Type.vector(.i64, 4), .name = "i64x4", .has_mul = true, .quarters = 2, .per_q = 2 },
        .{ .ty = low.Type.vector(.i8, 64), .name = "i8x64", .has_mul = false, .quarters = 4, .per_q = 16 },
        .{ .ty = low.Type.vector(.i16, 32), .name = "i16x32", .has_mul = true, .quarters = 4, .per_q = 8 },
        .{ .ty = low.Type.vector(.i32, 16), .name = "i32x16", .has_mul = true, .quarters = 4, .per_q = 4 },
        .{ .ty = low.Type.vector(.i64, 8), .name = "i64x8", .has_mul = true, .quarters = 4, .per_q = 2 },
    }) |v| {
        const n = v.name;
        const label = "evex " ++ n ++ " ";
        out = out ++ &[_]Rule{
            .{ .name = label ++ "from one lane", .match = node(.splat, v.ty, &.{any(0)}), .emit = named("evex_splat_" ++ n), .regs = unary },
            .{ .name = label ++ "add", .match = node(.add, v.ty, &.{ any(0), any(1) }), .emit = named("evex_add_" ++ n), .regs = binary },
            .{ .name = label ++ "sub", .match = node(.sub, v.ty, &.{ any(0), any(1) }), .emit = named("evex_sub_" ++ n), .regs = binary },
            .{ .name = label ++ "select", .match = node(.select, v.ty, &.{ any(0), any(1), any(2) }), .emit = named("evex_blend_" ++ n), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 2 }, .{ .cap = 1 } } },
            .{ .name = label ++ "sext from mask", .match = fromMask(.sext, v.ty), .emit = named("evex_sext_" ++ n), .regs = unary },
            .{ .name = label ++ "zext from mask", .match = fromMask(.zext, v.ty), .emit = named("evex_zext_" ++ n), .regs = &.{ .result, .{ .temp = xm }, .{ .cap = 0 } } },
            .{ .name = label ++ "from vector bitcast", .match = node(.bitcast, v.ty, &.{any(0)}), .emit = .copy, .regs = unary },
        };
        if (v.has_mul) out = out ++ &[_]Rule{
            .{ .name = label ++ "mul", .match = node(.mul, v.ty, &.{ any(0), any(1) }), .emit = named("evex_mul_" ++ n), .regs = binary },
        };
        for ([_]low.Op{ .smin, .smax, .umin, .umax }) |o| {
            out = out ++ &[_]Rule{.{ .name = label ++ @tagName(o), .match = node(o, v.ty, &.{ any(0), any(1) }), .emit = named("evex_" ++ @tagName(o) ++ "_" ++ n), .regs = binary }};
        }
        if (v.ty.element() == .i8 or v.ty.element() == .i16) for ([_]low.Op{ .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat }) |o| {
            out = out ++ &[_]Rule{.{ .name = label ++ @tagName(o), .match = node(o, v.ty, &.{ any(0), any(1) }), .emit = named("evex_" ++ @tagName(o) ++ "_" ++ n), .regs = binary }};
        };
        if (v.ty.element() == .i32 or v.ty.element() == .i64) {
            const mask_fn = if (v.ty.element() == .i32) maskShift32 else maskShift64;
            for ([_]low.Op{ .shl, .lshr, .ashr }) |o| {
                const oname = @tagName(o);
                out = out ++ &[_]Rule{
                    .{
                        .name = label ++ oname ++ " by constant splat",
                        .match = node(o, v.ty, &.{ any(0), node(.splat, v.ty, &.{konst(1)}) }),
                        .emit = named("evex_" ++ oname ++ "_imm_" ++ n),
                        .regs = unary,
                        .imms = &.{.{ .map = .{ .capture = 1, .function = mask_fn } }},
                    },
                    .{
                        .name = label ++ oname,
                        .match = node(o, v.ty, &.{ any(0), any(1) }),
                        .emit = named("evex_" ++ oname ++ "_" ++ n),
                        .regs = &.{ .result, .{ .temp = g }, .{ .temp = xm }, .{ .cap = 0 }, .{ .cap = 1 } },
                    },
                };
            }
        }
        for (evex_scmp_predicates) |p| out = out ++ &[_]Rule{.{
            .name = label ++ "icmp " ++ @tagName(p.cond),
            .match = select.icmp(2, &.{v.ty}, &.{ any(0), any(1) }),
            .emit = named("evex_scmp_" ++ n),
            .regs = binary,
            .imms = &.{.{ .lit = p.imm }},
            .fits = &.{exactly(2, @backingInt(p.cond))},
        }};
        for (evex_ucmp_predicates) |p| out = out ++ &[_]Rule{.{
            .name = label ++ "icmp " ++ @tagName(p.cond),
            .match = select.icmp(2, &.{v.ty}, &.{ any(0), any(1) }),
            .emit = named("evex_ucmp_" ++ n),
            .regs = binary,
            .imms = &.{.{ .lit = p.imm }},
            .fits = &.{exactly(2, @backingInt(p.cond))},
        }};
        if (v.quarters == 1) {
            if (v.ty.element() == .i32 or v.ty.element() == .i64) {
                out = out ++ &[_]Rule{
                    .{ .name = label ++ "shuffle", .match = .{ .node = .{ .op = .shuffle, .ty = v.ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .evex_lanes, .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = if (v.ty.element() == .i32) pshufd32 else pshufd64 } }} },
                };
            } else {
                out = out ++ &[_]Rule{
                    .{ .name = label ++ "shuffle", .match = .{ .node = .{ .op = .shuffle, .ty = v.ty, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .evex_shuffle_i128, .regs = unary, .imms = &.{.{ .cap = 1 }} },
                };
            }
            if (v.ty == low.Type.vector(.i64, 2)) out = out ++ &[_]Rule{.{
                .name = label ++ "zero-high insert lane 0",
                .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ node(.splat, v.ty, &.{konst(0)}), any(1) } } },
                .emit = .evex_movq_xr,
                .regs = &.{ .result, .{ .cap = 1 } },
                .fits = &.{ exactly(0, 0), exactly(2, 0) },
            }};
            out = out ++ &[_]Rule{
                .{ .name = label ++ "extract", .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } }, .emit = named("evex_extract_" ++ n), .regs = unary, .imms = &.{.{ .cap = 1 }} },
                .{ .name = label ++ "insert", .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } }, .emit = named("evex_insert_" ++ n), .regs = binary, .imms = &.{.{ .cap = 2 }} },
            };
        } else {
            const q_dst = low.Type.vector(v.ty.element(), v.per_q);
            const ext_op: Op = if (v.quarters == 2) .evex_extract_q_i128_y else .evex_extract_q_i128_z;
            out = out ++ &[_]Rule{
                .{ .name = label ++ "quarter 0", .match = .{ .node = .{ .op = .shuffle, .ty = q_dst, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = .copy, .regs = unary, .fits = &.{exactly(1, 0)} },
                .{ .name = label ++ "quarter hi", .match = .{ .node = .{ .op = .shuffle, .ty = q_dst, .of = &.{v.ty}, .value = 1, .args = &.{ any(0), any(0) } } }, .emit = ext_op, .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 8, .signed = false, .predicate = isNonZero } }} },
            };
            for (0..v.quarters) |q| {
                const qs = std.fmt.comptimePrint("{d}", .{q});
                out = out ++ &[_]Rule{
                    .{
                        .name = label ++ "extract q" ++ qs,
                        .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                        .emit = named("evex_extract_" ++ n ++ "_q" ++ qs),
                        .regs = &.{ .result, .{ .temp = xm }, .{ .cap = 0 } },
                        .imms = &.{.{ .map = .{ .capture = 1, .function = laneInQuarter(v.per_q) } }},
                        .fits = &.{.{ .capture = 1, .fit = .{ .predicate = inQuarter(@intCast(q), v.per_q) } }},
                    },
                    .{
                        .name = label ++ "insert q" ++ qs,
                        .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } },
                        .emit = named("evex_insert_" ++ n ++ "_q" ++ qs),
                        .regs = &.{ .result, .{ .temp = xm }, .{ .cap = 0 }, .{ .cap = 1 } },
                        .imms = &.{.{ .map = .{ .capture = 2, .function = laneInQuarter(v.per_q) } }},
                        .fits = &.{.{ .capture = 2, .fit = .{ .predicate = inQuarter(@intCast(q), v.per_q) } }},
                    },
                };
            }
        }
    }
    return out;
}

pub const v4_rules: []const Rule = blk: {
    @setEvalBranchQuota(10_000_000);
    var out: []const Rule = scalarRules(true, "evex_") ++ prefetches(true);
    for (floats) |f| out = out ++ vectorFloatFamily(f, "evex_");
    out = out ++ rotateBytes(16, .evex_shuffle_i128) ++ v4VectorAndMaskRules();
    out = out ++ widenRules(&.{ .{ "evex_", 128 }, .{ "evex_", 256 }, .{ "evex_", 512 } });
    out = out ++ narrowRules(&.{ .{ "evex_", 128, .evex }, .{ "evex_", 256, .evex }, .{ "evex_", 512, .evex } });
    out = out ++ permuteRules("evex_", 512);
    out = out ++ blendRules(.evex);
    out = out ++ bitmaskRules(.x86_64_v4);
    break :blk out;
};
