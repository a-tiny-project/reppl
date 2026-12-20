const std = @import("std");
pub const a64 = @import("a64.zig");
const ops = @import("a64_ops.zig");
const isa = @import("isa");

const low = @import("low");
const mcfg = @import("mcfg");
const select = @import("select");
const Builder = mcfg.Builder;
const Succ = mcfg.function.Succ;
const Pat = select.Pat;
const any = select.any;
const nonIconst = select.nonIconst;
const konst = select.konst;
const slot = select.slot;
const node = select.node;
const exactly = select.exactly;

pub const Op = a64.Op;
pub const pack = a64.pack;
pub const target = &a64.target;

const Rule = select.Rule(Op);

const outer = @This();

pub const Ops = struct {
    pub const Op = a64.Op;

    pub fn pack(op: a64.Op, values: []const i64) i64 {
        return if (op == .faddr or op == .incoming_addr) values[0] else a64.pack(op, values);
    }

    pub fn params(comptime op: a64.Op) []const select.Fit {
        comptime {
            if (op == .faddr or op == .incoming_addr) return &.{.{ .bits = 31 }};
            const widths = ops.params(op);
            var out: [widths.len]select.Fit = undefined;
            for (widths, &out) |p, *fit| fit.* = .{
                .bits = @min(64, @as(u8, p.bits) + p.scale),
                .signed = p.signed,
                .multiple = @as(u8, 1) << @intCast(p.scale),
                .predicate = p.predicate,
            };
            const final = out;
            return &final;
        }
    }

    pub fn zero(comptime op: a64.Op) ?ops.Described {
        return ops.zero(op);
    }

    pub fn flags(op: a64.Op) mcfg.function.Flags {
        return if (op == .copy) .none else a64.describe(op).flags;
    }

    pub fn operandCount(comptime op: a64.Op) usize {
        comptime {
            if (op == .copy) return 2;
            return a64.describe(op).operands.len;
        }
    }

    pub fn class(t: low.Type) ?u8 {
        return switch (t) {
            .i1, .i8, .i16, .i32, .i64, .ptr => a64.gpr,
            .f32, .f64 => a64.fpr,
            else => if (t.isVector()) a64.fpr else null,
        };
    }

    pub fn condition(cond: low.op.IntCond) i64 {
        const c: a64.Condition = switch (cond) {
            .eq => .eq,
            .ne => .ne,
            .slt => .lt,
            .sle => .le,
            .sgt => .gt,
            .sge => .ge,
            .ult => .cc,
            .ule => .ls,
            .ugt => .hi,
            .uge => .cs,
        };
        return a64.condition(c);
    }

    pub fn zeroCondition(cond: low.op.IntCond) ?i64 {
        const c: a64.Condition = switch (cond) {
            .eq => .eq,
            .ne => .ne,
            .slt => .mi,
            .sge => .pl,
            else => return null,
        };
        return a64.condition(c);
    }

    fn classesAgree(b: *Builder, op: a64.Op, vregs: []const u32) bool {
        for (a64.describe(op).operands, vregs) |slot_, v| if (slot_.class != b.vreg_classes.items[v]) return false;
        return true;
    }

    pub fn inst(b: *Builder, block: u32, op: a64.Op, vregs: []const u32, imm: i64) select.Error!void {
        if (op == .copy) {
            if (b.vreg_classes.items[vregs[0]] != b.vreg_classes.items[vregs[1]]) return error.Unsupported;
            return b.inst(block, .{ .opcode = @backingInt(a64.Op.copy), .copy = true, .operands = &.{ mcfg.Operand.def(vregs[0]), mcfg.Operand.useAny(vregs[1]) } });
        }
        if (!classesAgree(b, op, vregs)) return error.Unsupported;
        return a64.inst(b, block, op, vregs, imm);
    }

    pub fn terminate(b: *Builder, block: u32, op: a64.Op, vregs: []const u32, imm: i64, succs: []const Succ) select.Error!void {
        if (!classesAgree(b, op, vregs)) return error.Unsupported;
        return a64.terminate(b, block, op, vregs, imm, succs);
    }

    pub fn jump(b: *Builder, block: u32, succ: Succ) select.Error!void {
        return a64.terminate(b, block, .jump, &.{}, 0, &.{succ});
    }
};

pub fn Binding(comptime platform: *const low.abi.Target) type {
    const hooks = @import("convention.zig").Hooks(a64.Machine(platform));
    return struct {
        pub const frame_align_log2 = platform.data.stack_align_log2;
        pub const Op = Ops.Op;
        pub const pack = Ops.pack;
        pub const params = Ops.params;
        pub const operandCount = Ops.operandCount;
        pub const zero = Ops.zero;
        pub const flags = Ops.flags;
        pub const class = Ops.class;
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
            if (b.vreg_classes.items[dst] != a64.gpr) return error.Unsupported;
            return a64.inst(b, block, .pinned_read, &.{dst}, 0);
        }

        pub fn pinnedLoad(b: *Builder, block: u32, dst: u32, size: u8, disp: i32) select.Error!void {
            if (b.vreg_classes.items[dst] != a64.gpr) return error.Unsupported;
            const op: a64.Op = switch (size) {
                1 => .pinned_load_1,
                2 => .pinned_load_2,
                4 => .pinned_load_4,
                8 => .pinned_load_8,
                else => return error.Unsupported,
            };
            if (!ops.admits(op, 0, disp)) return error.Unsupported;
            return a64.inst(b, block, op, &.{dst}, a64.pack(op, &.{disp}));
        }

        pub fn pinnedLoadFits(size: u8, disp: i32) bool {
            const op: a64.Op = switch (size) {
                1 => .pinned_load_1,
                2 => .pinned_load_2,
                4 => .pinned_load_4,
                8 => .pinned_load_8,
                else => return false,
            };
            return ops.admits(op, 0, disp);
        }

        pub fn jumpTable(b: *Builder, block: u32, index: u32, succs: []const Succ) select.Error!void {
            if (b.vreg_classes.items[index] != a64.gpr) return error.Unsupported;
            return a64.terminate(b, block, .jump_table, &.{index}, @intCast(succs.len - 1), succs);
        }

        pub fn branch3(b: *Builder, block: u32, lhs: u32, threshold: i32, succs: []const Succ) select.Error!void {
            if (b.vreg_classes.items[lhs] != a64.gpr) return error.Unsupported;
            return a64.terminate(b, block, .cmp32_imm_jcc3, &.{lhs}, threshold, succs);
        }

        pub fn constDivRem(b: *Builder, block: u32, op: low.Op, ty: low.Type, dst: u32, lhs: u32, divisor: i64) select.Error!void {
            return emitConstDivRem(b, block, op, ty, dst, lhs, divisor);
        }

        pub fn emitCopy(b: *Builder, block: u32, dst: u32, src: u32) select.Error!void {
            return Ops.inst(b, block, .copy, &.{ dst, src }, 0);
        }

        pub fn zeroExtends32(f: *const low.Function, v: low.Value) bool {
            if (f.ty(v) != .i32) return false;
            return switch (f.op(v)) {
                .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .clz, .ctz, .popcnt, .bswap, .rotl, .rotr, .iconst => true,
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

fn signedPow2(
    comptime width: u7,
    b: *Builder,
    block: u32,
    dst: u32,
    lhs: u32,
    plan: @FieldType(select.magic_div.SignedPlan, "pow2"),
    is_rem: bool,
) select.Error!void {
    const shift = plan.shift;
    const asr: Op = if (width == 32) .sbfm32 else .sbfm;
    const add: Op = if (width == 32) .alu32_add_lsr else .alu_add_lsr;
    const top = width - 1;
    const sign = if (shift == 1) lhs else blk: {
        const mask = try b.vreg(a64.gpr);
        try a64.inst(b, block, asr, &.{ mask, lhs }, a64.pack(asr, &.{ top, top }));
        break :blk mask;
    };
    const biased = try b.vreg(a64.gpr);
    try a64.inst(b, block, add, &.{ biased, lhs, sign }, a64.pack(add, &.{width - shift}));
    const q = if (is_rem or plan.negative) try b.vreg(a64.gpr) else dst;
    try a64.inst(b, block, asr, &.{ q, biased }, a64.pack(asr, &.{ shift, top }));
    if (is_rem) {
        const sub: Op = if (width == 32) .alu32_sub_lsl else .alu_sub_lsl;
        try a64.inst(b, block, sub, &.{ dst, lhs, q }, a64.pack(sub, &.{shift}));
    } else if (plan.negative) {
        try a64.inst(b, block, if (width == 32) .neg32 else .neg, &.{ dst, q }, 0);
    }
}

fn emitConstDivRem(b: *Builder, block: u32, op: low.Op, ty: low.Type, dst: u32, lhs: u32, divisor: i64) select.Error!void {
    if (b.vreg_classes.items[dst] != a64.gpr or b.vreg_classes.items[lhs] != a64.gpr) return error.Unsupported;
    const is_rem = op == .srem or op == .urem;
    const is_signed = op == .sdiv or op == .srem;
    if (!is_signed) {
        if (ty == .i32) {
            const du: u32 = @truncate(@as(u64, @bitCast(divisor)));
            const plan = select.magic_div.planUnsigned(32, du) orelse return error.Unsupported;
            switch (plan) {
                .one => return if (is_rem) a64.load(b, block, dst, 0) else Ops.inst(b, block, .copy, &.{ dst, lhs }, 0),
                .pow2 => |k| {
                    if (!is_rem) return a64.inst(b, block, .ubfm32, &.{ dst, lhs }, a64.pack(.ubfm32, &.{ k, 31 }));
                    return a64.inst(b, block, .ubfm32, &.{ dst, lhs }, a64.pack(.ubfm32, &.{ 0, @as(i64, k) - 1 }));
                },
                .ge_half => {
                    const dv = try b.vreg(a64.gpr);
                    try a64.load(b, block, dv, du);
                    if (!is_rem) return a64.inst(b, block, .cmp32_set, &.{ dst, lhs, dv }, a64.pack(.cmp32_set, &.{a64.condition(.cc)}));
                    const diff = try b.vreg(a64.gpr);
                    try a64.inst(b, block, .alu32_sub, &.{ diff, lhs, dv }, 0);
                    return a64.inst(b, block, .cmp32_select, &.{ dst, lhs, dv, diff, lhs }, a64.pack(.cmp32_select, &.{a64.condition(.cs)}));
                },
                .magic => |m| {
                    const q_dst = if (is_rem) try b.vreg(a64.gpr) else dst;
                    const cur = if (m.pre_shift > 0) blk: {
                        const s = try b.vreg(a64.gpr);
                        try a64.inst(b, block, .ubfm32, &.{ s, lhs }, a64.pack(.ubfm32, &.{ m.pre_shift, 31 }));
                        break :blk s;
                    } else lhs;
                    const mc = try b.vreg(a64.gpr);
                    try a64.load(b, block, mc, @as(u32, @truncate(m.multiplier)));
                    const prod = try b.vreg(a64.gpr);
                    try a64.inst(b, block, .umull, &.{ prod, cur, mc }, 0);
                    if (!m.add) {
                        try a64.inst(b, block, .ubfm, &.{ q_dst, prod }, a64.pack(.ubfm, &.{ @as(i64, 32) + m.post_shift, 63 }));
                    } else {
                        const hi = try b.vreg(a64.gpr);
                        const diff = try b.vreg(a64.gpr);
                        const half_diff = try b.vreg(a64.gpr);
                        try a64.inst(b, block, .ubfm, &.{ hi, prod }, a64.pack(.ubfm, &.{ 32, 63 }));
                        try a64.inst(b, block, .alu32_sub, &.{ diff, cur, hi }, 0);
                        try a64.inst(b, block, .ubfm32, &.{ half_diff, diff }, a64.pack(.ubfm32, &.{ 1, 31 }));
                        const avg = if (m.post_shift == 1) q_dst else try b.vreg(a64.gpr);
                        try a64.inst(b, block, .alu32_add, &.{ avg, hi, half_diff }, 0);
                        if (m.post_shift > 1) try a64.inst(b, block, .ubfm32, &.{ q_dst, avg }, a64.pack(.ubfm32, &.{ @as(i64, m.post_shift) - 1, 31 }));
                    }
                    if (is_rem) {
                        const dv = try b.vreg(a64.gpr);
                        try a64.load(b, block, dv, du);
                        try a64.inst(b, block, .msub32, &.{ dst, q_dst, dv, lhs }, 0);
                    }
                    return;
                },
            }
        }
        const du: u64 = @bitCast(divisor);
        const plan = select.magic_div.planUnsigned(64, du) orelse return error.Unsupported;
        switch (plan) {
            .one => return if (is_rem) a64.load(b, block, dst, 0) else Ops.inst(b, block, .copy, &.{ dst, lhs }, 0),
            .pow2 => |k| {
                if (!is_rem) return a64.inst(b, block, .ubfm, &.{ dst, lhs }, a64.pack(.ubfm, &.{ k, 63 }));
                return a64.inst(b, block, .ubfm, &.{ dst, lhs }, a64.pack(.ubfm, &.{ 0, @as(i64, k) - 1 }));
            },
            .ge_half => {
                const dv = try b.vreg(a64.gpr);
                try a64.load(b, block, dv, divisor);
                if (!is_rem) return a64.inst(b, block, .cmp_set, &.{ dst, lhs, dv }, a64.pack(.cmp_set, &.{a64.condition(.cc)}));
                const diff = try b.vreg(a64.gpr);
                try a64.inst(b, block, .alu_sub, &.{ diff, lhs, dv }, 0);
                return a64.inst(b, block, .cmp_select, &.{ dst, lhs, dv, diff, lhs }, a64.pack(.cmp_select, &.{a64.condition(.cs)}));
            },
            .magic => |m| {
                const q_dst = if (is_rem) try b.vreg(a64.gpr) else dst;
                const cur = if (m.pre_shift > 0) blk: {
                    const s = try b.vreg(a64.gpr);
                    try a64.inst(b, block, .ubfm, &.{ s, lhs }, a64.pack(.ubfm, &.{ m.pre_shift, 63 }));
                    break :blk s;
                } else lhs;
                const mc = try b.vreg(a64.gpr);
                try a64.load(b, block, mc, @bitCast(m.multiplier));
                const hi = if (!m.add and m.post_shift == 0) q_dst else try b.vreg(a64.gpr);
                try a64.inst(b, block, .umulh, &.{ hi, cur, mc }, 0);
                if (!m.add) {
                    if (m.post_shift > 0) try a64.inst(b, block, .ubfm, &.{ q_dst, hi }, a64.pack(.ubfm, &.{ m.post_shift, 63 }));
                } else {
                    const diff = try b.vreg(a64.gpr);
                    const half_diff = try b.vreg(a64.gpr);
                    try a64.inst(b, block, .alu_sub, &.{ diff, cur, hi }, 0);
                    try a64.inst(b, block, .ubfm, &.{ half_diff, diff }, a64.pack(.ubfm, &.{ 1, 63 }));
                    const avg = if (m.post_shift == 1) q_dst else try b.vreg(a64.gpr);
                    try a64.inst(b, block, .alu_add, &.{ avg, hi, half_diff }, 0);
                    if (m.post_shift > 1) try a64.inst(b, block, .ubfm, &.{ q_dst, avg }, a64.pack(.ubfm, &.{ @as(i64, m.post_shift) - 1, 63 }));
                }
                if (is_rem) {
                    const dv = try b.vreg(a64.gpr);
                    try a64.load(b, block, dv, divisor);
                    try a64.inst(b, block, .msub, &.{ dst, q_dst, dv, lhs }, 0);
                }
                return;
            },
        }
    }
    if (ty == .i32) {
        const d_i32: i32 = @truncate(divisor);
        const plan = select.magic_div.planSigned(32, d_i32, true) orelse return error.Unsupported;
        switch (plan) {
            .one => return if (is_rem) a64.load(b, block, dst, 0) else Ops.inst(b, block, .copy, &.{ dst, lhs }, 0),
            .neg_one => return if (is_rem) a64.load(b, block, dst, 0) else a64.inst(b, block, .neg32, &.{ dst, lhs }, 0),
            .min_int => {
                const mv = try b.vreg(a64.gpr);
                try a64.load(b, block, mv, @as(u32, 0x80000000));
                if (!is_rem) return a64.inst(b, block, .cmp32_set, &.{ dst, lhs, mv }, a64.pack(.cmp32_set, &.{a64.condition(.ne)}));
                const z = try b.vreg(a64.gpr);
                try a64.load(b, block, z, 0);
                return a64.inst(b, block, .cmp32_select, &.{ dst, lhs, mv, z, lhs }, a64.pack(.cmp32_select, &.{a64.condition(.eq)}));
            },
            .pow2 => |p| return signedPow2(32, b, block, dst, lhs, p, is_rem),
            .magic => |m| {
                const q_dst = if (is_rem) try b.vreg(a64.gpr) else dst;
                const mc = try b.vreg(a64.gpr);
                try a64.load(b, block, mc, @as(u32, @bitCast(@as(i32, @truncate(m.multiplier)))));
                const prod = try b.vreg(a64.gpr);
                try a64.inst(b, block, .smull, &.{ prod, lhs, mc }, 0);
                const q_raw = if (m.add_sign == 0) blk: {
                    const v = try b.vreg(a64.gpr);
                    try a64.inst(b, block, .sbfm, &.{ v, prod }, a64.pack(.sbfm, &.{ @as(i64, 32) + m.shift, 63 }));
                    break :blk v;
                } else blk: {
                    const hi = try b.vreg(a64.gpr);
                    try a64.inst(b, block, .ubfm, &.{ hi, prod }, a64.pack(.ubfm, &.{ 32, 63 }));
                    const t = try b.vreg(a64.gpr);
                    if (m.add_sign > 0) {
                        try a64.inst(b, block, .alu32_add, &.{ t, hi, lhs }, 0);
                    } else {
                        try a64.inst(b, block, .alu32_sub, &.{ t, hi, lhs }, 0);
                    }
                    if (m.shift == 0) break :blk t;
                    const v = try b.vreg(a64.gpr);
                    try a64.inst(b, block, .sbfm32, &.{ v, t }, a64.pack(.sbfm32, &.{ m.shift, 31 }));
                    break :blk v;
                };
                const sign_bit = try b.vreg(a64.gpr);
                try a64.inst(b, block, .ubfm32, &.{ sign_bit, if (d_i32 > 0) lhs else q_raw }, a64.pack(.ubfm32, &.{ 31, 31 }));
                try a64.inst(b, block, .alu32_add, &.{ q_dst, q_raw, sign_bit }, 0);
                if (is_rem) {
                    const dv = try b.vreg(a64.gpr);
                    try a64.load(b, block, dv, @as(u32, @bitCast(d_i32)));
                    try a64.inst(b, block, .msub32, &.{ dst, q_dst, dv, lhs }, 0);
                }
                return;
            },
        }
    }
    const plan = select.magic_div.planSigned(64, divisor, true) orelse return error.Unsupported;
    switch (plan) {
        .one => return if (is_rem) a64.load(b, block, dst, 0) else Ops.inst(b, block, .copy, &.{ dst, lhs }, 0),
        .neg_one => return if (is_rem) a64.load(b, block, dst, 0) else a64.inst(b, block, .neg, &.{ dst, lhs }, 0),
        .min_int => {
            const mv = try b.vreg(a64.gpr);
            try a64.load(b, block, mv, std.math.minInt(i64));
            if (!is_rem) return a64.inst(b, block, .cmp_set, &.{ dst, lhs, mv }, a64.pack(.cmp_set, &.{a64.condition(.ne)}));
            const z = try b.vreg(a64.gpr);
            try a64.load(b, block, z, 0);
            return a64.inst(b, block, .cmp_select, &.{ dst, lhs, mv, z, lhs }, a64.pack(.cmp_select, &.{a64.condition(.eq)}));
        },
        .pow2 => |p| return signedPow2(64, b, block, dst, lhs, p, is_rem),
        .magic => |m| {
            const q_dst = if (is_rem) try b.vreg(a64.gpr) else dst;
            const mc = try b.vreg(a64.gpr);
            try a64.load(b, block, mc, m.multiplier);
            const hi = try b.vreg(a64.gpr);
            try a64.inst(b, block, .smulh, &.{ hi, lhs, mc }, 0);
            const t = if (m.add_sign > 0) blk: {
                const v = try b.vreg(a64.gpr);
                try a64.inst(b, block, .alu_add, &.{ v, hi, lhs }, 0);
                break :blk v;
            } else if (m.add_sign < 0) blk: {
                const v = try b.vreg(a64.gpr);
                try a64.inst(b, block, .alu_sub, &.{ v, hi, lhs }, 0);
                break :blk v;
            } else hi;
            const q_raw = if (m.shift > 0) blk: {
                const v = try b.vreg(a64.gpr);
                try a64.inst(b, block, .sbfm, &.{ v, t }, a64.pack(.sbfm, &.{ m.shift, 63 }));
                break :blk v;
            } else t;
            const sign_bit = try b.vreg(a64.gpr);
            try a64.inst(b, block, .ubfm, &.{ sign_bit, if (divisor > 0) lhs else q_raw }, a64.pack(.ubfm, &.{ 63, 63 }));
            try a64.inst(b, block, .alu_add, &.{ q_dst, q_raw, sign_bit }, 0);
            if (is_rem) {
                const dv = try b.vreg(a64.gpr);
                try a64.load(b, block, dv, divisor);
                try a64.inst(b, block, .msub, &.{ dst, q_dst, dv, lhs }, 0);
            }
            return;
        },
    }
}

const RuntimeMachine = struct {
    const Base = a64.Machine(&low.abi.aarch64.linux);

    pub const Placed = a64.Placed;
    pub threadlocal var platform: *const low.abi.Target = &low.abi.aarch64.linux;
    pub const gpr = a64.gpr;
    pub const vector = a64.fpr;

    pub const place = Base.place;
    pub const load = Base.load;
    pub const store = Base.store;
    pub const loadVector = Base.loadVector;
    pub const storeVector = Base.storeVector;
    pub const address = Base.address;
    pub const shiftLeft = Base.shiftLeft;
    pub const shiftRight = Base.shiftRight;
    pub const merge = Base.merge;
    pub const toInteger = Base.toInteger;
    pub const toVector = Base.toVector;
    pub const constant = Base.constant;
    pub const argsAt = Base.argsAt;
    pub const retAt = Base.retAt;
    pub const reserve = Base.reserve;
    pub const callAt = Base.callAt;
    pub const callIndirectAt = Base.callIndirectAt;
    pub const tailAt = Base.tailAt;
    pub const tailIndirectAt = Base.tailIndirectAt;
    pub const stackPtrAt = Base.stackPtrAt;

    pub fn syscallAt(b: *Builder, block: u32, defs: []const a64.Placed, uses: []const a64.Placed, float_bits: u16) select.Error!void {
        const table = platform.conventions[low.module.conv_syscall];
        return a64.systemCallAt(b, block, table, table == &low.abi.aarch64.darwin_syscall, defs, uses, float_bits);
    }
};

const RuntimeHooks = @import("convention.zig").Hooks(RuntimeMachine);

const Core = struct {
    pub const Config = struct {
        frame_align_log2: u8,
        platform: *const low.abi.Target,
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
    pub const class = Ops.class;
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

    pub fn begin(state: *State, f: *const low.Function) void {
        state.hooks = .{};
        RuntimeHooks.begin(&state.hooks, f);
    }

    pub fn entry(b: *Builder, state: *State, block: u32, m: *const low.Module, sig: low.SigId, ps: []const ?select.Arg, objects: u32) select.Error!void {
        return RuntimeHooks.entry(b, &state.hooks, block, m, sig, ps, objects);
    }

    pub fn ret(b: *Builder, state: *State, block: u32, m: *const low.Module, sig: low.SigId, values: []const select.Arg) select.Error!void {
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
        if (b.vreg_classes.items[dst] != a64.gpr) return error.Unsupported;
        return a64.inst(b, block, .pinned_read, &.{dst}, 0);
    }

    pub fn pinnedLoad(b: *Builder, block: u32, dst: u32, size: u8, disp: i32) select.Error!void {
        if (b.vreg_classes.items[dst] != a64.gpr) return error.Unsupported;
        const op: a64.Op = switch (size) {
            1 => .pinned_load_1,
            2 => .pinned_load_2,
            4 => .pinned_load_4,
            8 => .pinned_load_8,
            else => return error.Unsupported,
        };
        if (!ops.admits(op, 0, disp)) return error.Unsupported;
        return a64.inst(b, block, op, &.{dst}, a64.pack(op, &.{disp}));
    }

    pub fn pinnedLoadFits(size: u8, disp: i32) bool {
        const op: a64.Op = switch (size) {
            1 => .pinned_load_1,
            2 => .pinned_load_2,
            4 => .pinned_load_4,
            8 => .pinned_load_8,
            else => return false,
        };
        return ops.admits(op, 0, disp);
    }

    pub fn jumpTable(b: *Builder, block: u32, index: u32, succs: []const Succ) select.Error!void {
        if (b.vreg_classes.items[index] != a64.gpr) return error.Unsupported;
        return a64.terminate(b, block, .jump_table, &.{index}, @intCast(succs.len - 1), succs);
    }

    pub fn branch3(b: *Builder, block: u32, lhs: u32, threshold: i32, succs: []const Succ) select.Error!void {
        if (b.vreg_classes.items[lhs] != a64.gpr) return error.Unsupported;
        return a64.terminate(b, block, .cmp32_imm_jcc3, &.{lhs}, threshold, succs);
    }

    pub fn constDivRem(b: *Builder, block: u32, op: low.Op, ty: low.Type, dst: u32, lhs: u32, divisor: i64) select.Error!void {
        return emitConstDivRem(b, block, op, ty, dst, lhs, divisor);
    }

    pub fn emitCopy(b: *Builder, block: u32, dst: u32, src: u32) select.Error!void {
        return Ops.inst(b, block, .copy, &.{ dst, src }, 0);
    }

    pub fn zeroExtends32(f: *const low.Function, v: low.Value) bool {
        if (f.ty(v) != .i32) return false;
        return switch (f.op(v)) {
            .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .clz, .ctz, .popcnt, .bswap, .rotl, .rotr, .iconst => true,
            .load => !f.memFlags(v).sign,
            .zext => blk: {
                const st = f.ty(f.a(v));
                break :blk st == .i8 or st == .i16;
            },
            else => false,
        };
    }
};

const A64Engine = select.Engine(Core);
const base_table = select.compileTable(Ops, outer.rules);
const tls_darwin_overlay = select.compileOverlay(Ops, &thread_descriptors);
const tls_linux_overlay = select.compileOverlay(Ops, &thread_addresses);

pub fn For(comptime platform: *const low.abi.Target) type {
    const tls_overlay: *const select.RuleSet(Op) = if (platform == &low.abi.aarch64.darwin) &tls_darwin_overlay else &tls_linux_overlay;
    comptime {
        if ((base_table.set.ops_mask & tls_overlay.ops_mask) != 0) @compileError("tls overlay overlaps base rules");
    }
    const core_config: Core.Config = .{
        .frame_align_log2 = platform.data.stack_align_log2,
        .platform = platform,
    };
    return struct {
        pub const abi_target = platform;
        pub const row = outer.row;
        const own = outer.rules ++ if (platform == &low.abi.aarch64.darwin) &thread_descriptors else &thread_addresses;
        pub const rules = own;
        pub const legal_pairs = outer.legal_pairs;
        pub const pending = outer.pending;
        pub const Selector = struct {
            pub const rule_count = own.len;

            pub fn names() [own.len][]const u8 {
                return select.Selector(Ops, own).names();
            }

            pub fn run(gpa: std.mem.Allocator, m: *const low.Module, f: *const low.Function, target_arg: *const mcfg.Target, refusal: *?select.Refusal) select.Error!mcfg.Function {
                const prev_platform = RuntimeMachine.platform;
                RuntimeMachine.platform = core_config.platform;
                defer RuntimeMachine.platform = prev_platform;
                return A64Engine.run(gpa, m, f, target_arg, &base_table, tls_overlay, core_config, refusal);
            }
        };

        pub fn compile(gpa: std.mem.Allocator, m: *const low.Module, f: *const low.Function, refusal: *?select.Refusal) select.Error!mcfg.Function {
            return Selector.run(gpa, m, f, target, refusal);
        }

        pub fn compileWithTarget(gpa: std.mem.Allocator, m: *const low.Module, f: *const low.Function, target_override: *const mcfg.Target, refusal: *?select.Refusal) select.Error!mcfg.Function {
            return Selector.run(gpa, m, f, target_override, refusal);
        }
    };
}

const thread_descriptors = [_]Rule{
    .{ .name = "thread-local address through its descriptor", .match = select.valued(.tls_addr, null, 0), .emit = .thread_call, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
};

const thread_addresses = [_]Rule{
    .{ .name = "thread-local address", .match = select.valued(.tls_addr, null, 0), .emit = .thread_addr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
};

pub const linux = For(&low.abi.aarch64.linux);
pub const darwin = For(&low.abi.aarch64.darwin);

const g = a64.gpr;
const gprs = [_]low.Type{ .i1, .i32, .i64, .ptr };

const readers = [_]struct { []const u8, []const low.Type, []const u8 }{
    .{ "select on ", &gprs, "_select" },
    .{ "select between floats on ", &.{ .f32, .f64 }, "_fselect" },
};
const narrow = [_]low.Type{ .i8, .i16 };
const store_orders = [_]low.op.Ordering{ .plain, .relaxed };
const relaxed = [_]low.op.Ordering{ .plain, .relaxed };
const ordered = [_]low.op.Ordering{ .acquire, .release, .acq_rel, .seq_cst };
const load_orders = store_orders;

pub const row = low.legal.aarch64_v8_1_packed;

const unary = &[_]select.Reg{ .result, .{ .cap = 0 } };
const binary = &[_]select.Reg{ .result, .{ .cap = 0 }, .{ .cap = 1 } };

fn named(comptime name: []const u8) Op {
    return @field(Op, name);
}

fn converts(comptime op: low.Op, comptime ty: low.Type, comptime of: []const low.Type) Pat {
    return .{ .node = .{ .op = op, .ty = ty, .of = of, .args = &.{any(0)} } };
}

fn small(value: i64) bool {
    return value >= 0 and value < 4096;
}

fn smallNegative(value: i64) bool {
    return value < 0 and value > -4096;
}

fn smallShifted(value: i64) bool {
    return value >= 4096 and value <= 4095 * 4096 and (value & 0xfff) == 0;
}

fn smallNegativeShifted(value: i64) bool {
    return value <= -4096 and value >= -4095 * 4096 and ((-value) & 0xfff) == 0;
}

fn negated(value: i64) i64 {
    return -value;
}

fn shifted12(value: i64) i64 {
    return value >> 12;
}

fn negShifted12(value: i64) i64 {
    return (-value) >> 12;
}

fn low32(value: i64) i64 {
    return @as(u32, @truncate(@as(u64, @bitCast(value))));
}

fn mask32(value: i64) bool {
    return isa.aarch64.spec.bitmask32(low32(value));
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

const twelve: select.Fit = .{ .bits = 64, .predicate = small };
const minus_twelve: select.Fit = .{ .bits = 64, .predicate = smallNegative };
const shifted_twelve: select.Fit = .{ .bits = 64, .predicate = smallShifted };
const minus_shifted_twelve: select.Fit = .{ .bits = 64, .predicate = smallNegativeShifted };

fn HighRange(comptime bits: i64) type {
    return struct {
        const width_mask: u64 = if (bits == 64) std.math.maxInt(u64) else std.math.maxInt(u32);

        fn isPow2Minus1(value: i64) bool {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            return u >= 4096 and u < width_mask and ((u + 1) & u) == 0;
        }

        fn maskOfMinus1(value: i64) i64 {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            return @bitCast((~u) & width_mask);
        }

        fn isPow2(value: i64) bool {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            return u >= 4096 and (u & (u - 1)) == 0;
        }

        fn maskOfPow2(value: i64) i64 {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            return @bitCast((0 -% u) & width_mask);
        }
    };
}

fn Shift(comptime bits: i64) type {
    return struct {
        const width_mask: u64 = if (bits == 64) std.math.maxInt(u64) else std.math.maxInt(u32);

        fn within(value: i64) bool {
            return value >= 0 and value < bits;
        }
        fn rotate(value: i64) i64 {
            return @mod(bits - value, bits);
        }
        fn last(value: i64) i64 {
            return bits - 1 - value;
        }
        fn same(value: i64) i64 {
            return value;
        }
        fn top(_: i64) i64 {
            return bits - 1;
        }
        fn isLowMask(value: i64) bool {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            return u != 0 and u < width_mask and ((u + 1) & u) == 0;
        }
        fn ubfxEnd(shift: i64, mask: i64) i64 {
            const u: u64 = @as(u64, @bitCast(mask)) & width_mask;
            const w: i64 = @popCount(u);
            return @min(bits - 1, shift + w - 1);
        }
        fn ubfizEnd(shift: i64, mask: i64) i64 {
            const u: u64 = @as(u64, @bitCast(mask)) & width_mask;
            const w: i64 = @popCount(u);
            return @min(w, bits - shift) - 1;
        }
    };
}

fn ZextField(comptime dst_bits: i64, comptime src_bits: i64) type {
    return struct {
        fn ubfizEnd(shift: i64) i64 {
            return @min(src_bits, dst_bits - shift) - 1;
        }
        fn withinSrc(shift: i64) bool {
            return shift >= 0 and shift < src_bits;
        }
    };
}

fn Mul(comptime bits: i64) type {
    return struct {
        const width_mask: u64 = if (bits == 64) std.math.maxInt(u64) else std.math.maxInt(u32);

        fn isAdd1(value: i64) bool {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            return u >= 3 and std.math.isPowerOfTwo(u - 1);
        }
        fn add1Shift(value: i64) i64 {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            return @ctz(u - 1);
        }
        fn isAddShift(value: i64) bool {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            if (u == 0 or (u & 1) != 0) return false;
            const b: u6 = @intCast(@ctz(u));
            const odd = u >> b;
            return odd >= 3 and std.math.isPowerOfTwo(odd - 1);
        }
        fn addShiftInner(value: i64) i64 {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            const b: u6 = @intCast(@ctz(u));
            return @ctz((u >> b) - 1);
        }
        fn addShiftOuter(value: i64) i64 {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            return @ctz(u);
        }
        fn addShiftRot(value: i64) i64 {
            return @mod(bits - addShiftOuter(value), bits);
        }
        fn addShiftLast(value: i64) i64 {
            return bits - 1 - addShiftOuter(value);
        }
        fn isSubShift(value: i64) bool {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            if (u == 0) return false;
            const b: u6 = @intCast(@ctz(u));
            const odd = u >> b;
            if (odd < 7 or odd == width_mask) return false;
            if (!std.math.isPowerOfTwo(odd + 1)) return false;
            const a: u7 = @intCast(@ctz(odd + 1));
            return @as(i64, a) + @as(i64, b) < bits;
        }
        fn subShiftRot(value: i64) i64 {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            const b: u6 = @intCast(@ctz(u));
            const a: i64 = @ctz((u >> b) + 1);
            return @mod(bits - (a + @as(i64, b)), bits);
        }
        fn subShiftLast(value: i64) i64 {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            const b: u6 = @intCast(@ctz(u));
            const a: i64 = @ctz((u >> b) + 1);
            return bits - 1 - (a + @as(i64, b));
        }
        fn subShiftBase(value: i64) i64 {
            const u: u64 = @as(u64, @bitCast(value)) & width_mask;
            return @ctz(u);
        }
    };
}

fn Planned(comptime op: Op, comptime k: usize) type {
    return struct {
        fn is(value: i64) bool {
            return a64.constant(value).op == op;
        }
        fn param(value: i64) i64 {
            return ops.unpack(op, k, a64.constant(value).imm);
        }
    };
}

fn Planned32(comptime op: Op, comptime k: usize) type {
    return struct {
        fn is(value: i64) bool {
            return a64.constant(low32(value)).op == op;
        }
        fn param(value: i64) i64 {
            return ops.unpack(op, k, a64.constant(low32(value)).imm);
        }
    };
}

fn constants() []const Rule {
    comptime {
        var out: []const Rule = &.{};
        for ([_]Op{ .mov_bitmask, .movz_1, .movz_2 }) |op| {
            const count = ops.params(op).len;
            var imms: [count]select.Imm = undefined;
            for (0..count) |k| imms[k] = .{ .map = .{ .capture = 0, .function = Planned32(op, k).param } };
            const final = imms;
            out = out ++ &[_]Rule{.{
                .name = "i32 constant as " ++ @tagName(op),
                .match = select.valued(.iconst, .i32, 0),
                .emit = op,
                .regs = &.{.result},
                .imms = &final,
                .fits = &.{.{ .capture = 0, .fit = .{ .bits = 64, .predicate = Planned32(op, 0).is } }},
            }};
        }
        for ([_]Op{ .mov_bitmask, .movz_1, .movz_2, .movz_3, .movz_4, .movn_1, .movn_2, .movn_3, .movn_4 }) |op| {
            const count = ops.params(op).len;
            var imms: [count]select.Imm = undefined;
            for (0..count) |k| imms[k] = .{ .map = .{ .capture = 0, .function = Planned(op, k).param } };
            const final = imms;
            out = out ++ &[_]Rule{.{
                .name = "constant as " ++ @tagName(op),
                .match = .{ .node = .{ .op = .iconst, .among = &.{ .i1, .i64, .ptr }, .value = 0 } },
                .emit = op,
                .regs = &.{.result},
                .imms = &final,
                .fits = &.{.{ .capture = 0, .fit = .{ .bits = 64, .predicate = Planned(op, 0).is } }},
            }};
        }
        return out;
    }
}

fn Pow(comptime bits: i64) type {
    return struct {
        fn is(value: i64) bool {
            return value >= 2 and std.math.isPowerOfTwo(value) and log2(value) < bits - 1;
        }
        fn log2(value: i64) i64 {
            return std.math.log2_int(u64, @intCast(value));
        }
        fn rotateLog2(value: i64) i64 {
            return @mod(bits - log2(value), bits);
        }
        fn lastLog2(value: i64) i64 {
            return bits - 1 - log2(value);
        }
        fn mask(value: i64) i64 {
            return value - 1;
        }
        fn top(_: i64) i64 {
            return bits - 1;
        }
    };
}

fn extendShift(value: i64) bool {
    return value >= 0 and value <= 4;
}

fn extendPow(value: i64) bool {
    return value == 2 or value == 4 or value == 8 or value == 16;
}

fn extendLog2(value: i64) i64 {
    return std.math.log2_int(u64, @intCast(value));
}

fn guard(comptime op: low.Op) ?bool {
    return if (row.guarded(op)) true else null;
}

fn family(comptime ty: low.Type, comptime of: []const low.Type, comptime x: []const u8, comptime bits: i64) []const Rule {
    comptime {
        const label = @tagName(ty) ++ " ";
        const S = Shift(bits);
        var out: []const Rule = &.{};
        for ([_]struct { low.Op, []const u8, []const u8 }{ .{ .add, "add", "sub" }, .{ .sub, "sub", "add" } }) |a| out = out ++ &[_]Rule{
            .{ .name = label ++ a[1] ++ " constant", .match = node(a[0], ty, &.{ any(0), konst(1) }), .emit = named(a[1] ++ x ++ "_imm"), .regs = unary, .imms = &.{ .{ .cap = 1 }, .{ .lit = 0 } }, .fits = &.{.{ .capture = 1, .fit = twelve }}, .zero_emit = named(a[1] ++ "s" ++ x ++ "_imm") },
            .{ .name = label ++ a[1] ++ " negative constant", .match = node(a[0], ty, &.{ any(0), konst(1) }), .emit = named(a[2] ++ x ++ "_imm"), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = negated } }, .{ .lit = 0 } }, .fits = &.{.{ .capture = 1, .fit = minus_twelve }}, .zero_emit = named(a[2] ++ "s" ++ x ++ "_imm") },
            .{ .name = label ++ a[1] ++ " shifted constant", .match = node(a[0], ty, &.{ any(0), konst(1) }), .emit = named(a[1] ++ x ++ "_imm"), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = shifted12 } }, .{ .lit = 1 } }, .fits = &.{.{ .capture = 1, .fit = shifted_twelve }}, .zero_emit = named(a[1] ++ "s" ++ x ++ "_imm") },
            .{ .name = label ++ a[1] ++ " negative shifted constant", .match = node(a[0], ty, &.{ any(0), konst(1) }), .emit = named(a[2] ++ x ++ "_imm"), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = negShifted12 } }, .{ .lit = 1 } }, .fits = &.{.{ .capture = 1, .fit = minus_shifted_twelve }}, .zero_emit = named(a[2] ++ "s" ++ x ++ "_imm") },
            .{ .name = label ++ a[1], .match = node(a[0], ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_" ++ a[1]), .regs = binary, .zero_emit = named(a[1] ++ "s" ++ x) },
        };
        for ([_]struct { low.Op, []const u8 }{ .{ .@"and", "and" }, .{ .@"or", "orr" }, .{ .xor, "eor" } }) |a| {
            const z_imm: ?Op = if (a[0] == .@"and") named("ands" ++ x ++ "_imm") else null;
            const z_reg: ?Op = if (a[0] == .@"and") named("alu" ++ x ++ "_ands") else null;
            out = out ++ &[_]Rule{
                if (bits == 64)
                    .{ .name = label ++ a[1] ++ " mask", .match = node(a[0], ty, &.{ any(0), konst(1) }), .emit = named(a[1] ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .cap = 1 }}, .zero_emit = z_imm }
                else
                    .{ .name = label ++ a[1] ++ " mask", .match = node(a[0], ty, &.{ any(0), konst(1) }), .emit = named(a[1] ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = low32 } }}, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 64, .predicate = mask32 } }}, .zero_emit = z_imm },
                .{ .name = label ++ a[1], .match = node(a[0], ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_" ++ a[1]), .regs = binary, .zero_emit = z_reg },
            };
        }
        const amount: select.Bound = .{ .capture = 1, .fit = .{ .bits = 64, .predicate = S.within } };
        const shift2: select.Bound = .{ .capture = 2, .fit = .{ .bits = 64, .predicate = S.within } };
        const P = Pow(bits);
        const M = Mul(bits);
        const pow2_mul: select.Bound = .{ .capture = 1, .fit = .{ .bits = 64, .predicate = P.is } };
        const pow2_mul2: select.Bound = .{ .capture = 2, .fit = .{ .bits = 64, .predicate = P.is } };
        for ([_]struct { low.Op, []const u8 }{ .{ .add, "add" }, .{ .sub, "sub" }, .{ .@"and", "and" }, .{ .@"or", "orr" }, .{ .xor, "eor" } }) |a| {
            for ([_]struct { low.Op, []const u8 }{ .{ .shl, "lsl" }, .{ .lshr, "lsr" }, .{ .ashr, "asr" } }) |sh| {
                const z_sh: ?Op = if (a[0] == .add or a[0] == .sub or a[0] == .@"and") named(a[1] ++ "s" ++ x ++ "_" ++ sh[1]) else null;
                out = out ++ &[_]Rule{
                    .{ .name = label ++ a[1] ++ " shifted " ++ sh[1], .match = node(a[0], ty, &.{ any(0), node(sh[0], ty, &.{ any(1), konst(2) }) }), .emit = named("alu" ++ x ++ "_" ++ a[1] ++ "_" ++ sh[1]), .regs = binary, .imms = &.{.{ .cap = 2 }}, .fits = &.{shift2}, .zero_emit = z_sh },
                };
            }
        }
        out = out ++ &[_]Rule{
            .{ .name = label ++ "bitfield extract", .match = node(.@"and", ty, &.{ node(.lshr, ty, &.{ any(0), konst(1) }), konst(2) }), .emit = named("ubfm" ++ x), .regs = unary, .imms = &.{ .{ .cap = 1 }, .{ .map2 = .{ .a = 1, .b = 2, .function = S.ubfxEnd } } }, .fits = &.{ amount, .{ .capture = 2, .fit = .{ .bits = 64, .predicate = S.isLowMask } } } },
            .{ .name = label ++ "bitfield insert zero", .match = node(.shl, ty, &.{ node(.@"and", ty, &.{ any(0), konst(1) }), konst(2) }), .emit = named("ubfm" ++ x), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 2, .function = S.rotate } }, .{ .map2 = .{ .a = 2, .b = 1, .function = S.ubfizEnd } } }, .fits = &.{ .{ .capture = 1, .fit = .{ .bits = 64, .predicate = S.isLowMask } }, shift2 } },
            .{ .name = label ++ "add scaled by power of two", .match = node(.add, ty, &.{ any(0), node(.mul, ty, &.{ any(1), konst(2) }) }), .emit = named("alu" ++ x ++ "_add_lsl"), .regs = binary, .imms = &.{.{ .map = .{ .capture = 2, .function = P.log2 } }}, .fits = &.{pow2_mul2}, .zero_emit = named("adds" ++ x ++ "_lsl") },
            .{ .name = label ++ "sub scaled by power of two", .match = node(.sub, ty, &.{ any(0), node(.mul, ty, &.{ any(1), konst(2) }) }), .emit = named("alu" ++ x ++ "_sub_lsl"), .regs = binary, .imms = &.{.{ .map = .{ .capture = 2, .function = P.log2 } }}, .fits = &.{pow2_mul2}, .zero_emit = named("subs" ++ x ++ "_lsl") },
            .{ .name = label ++ "multiply add", .match = node(.add, ty, &.{ nonIconst(0), node(.mul, ty, &.{ nonIconst(1), nonIconst(2) }) }), .emit = named("madd" ++ x), .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 2 }, .{ .cap = 0 } } },
            .{ .name = label ++ "multiply subtract", .match = node(.sub, ty, &.{ nonIconst(0), node(.mul, ty, &.{ nonIconst(1), nonIconst(2) }) }), .emit = named("msub" ++ x), .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 2 }, .{ .cap = 0 } } },
            .{ .name = label ++ "mul by pow2 plus 1", .match = node(.mul, ty, &.{ any(0), konst(1) }), .emit = named("alu" ++ x ++ "_add_lsl"), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 0 } }, .imms = &.{.{ .map = .{ .capture = 1, .function = M.add1Shift } }}, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 64, .predicate = M.isAdd1 } }}, .zero_emit = named("adds" ++ x ++ "_lsl") },
            .{ .name = label ++ "mul by shifted pow2 plus 1", .match = node(.mul, ty, &.{ any(0), konst(1) }), .emit = named("mul" ++ x ++ "_add_lsl"), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = M.addShiftInner } }, .{ .map = .{ .capture = 1, .function = M.addShiftRot } }, .{ .map = .{ .capture = 1, .function = M.addShiftLast } } }, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 64, .predicate = M.isAddShift } }} },
            .{ .name = label ++ "mul by shifted pow2 minus 1", .match = node(.mul, ty, &.{ any(0), konst(1) }), .emit = named("mul" ++ x ++ "_sub_lsl"), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = M.subShiftRot } }, .{ .map = .{ .capture = 1, .function = M.subShiftLast } }, .{ .map = .{ .capture = 1, .function = M.subShiftBase } } }, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 64, .predicate = M.isSubShift } }} },
            .{ .name = label ++ "mul by power of two", .match = node(.mul, ty, &.{ any(0), konst(1) }), .emit = named("ubfm" ++ x), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = P.rotateLog2 } }, .{ .map = .{ .capture = 1, .function = P.lastLog2 } } }, .fits = &.{pow2_mul} },
            .{ .name = label ++ "shl by constant", .match = node(.shl, ty, &.{ any(0), konst(1) }), .emit = named("ubfm" ++ x), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = S.rotate } }, .{ .map = .{ .capture = 1, .function = S.last } } }, .fits = &.{amount} },
            .{ .name = label ++ "lshr by constant", .match = node(.lshr, ty, &.{ any(0), konst(1) }), .emit = named("ubfm" ++ x), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = S.same } }, .{ .map = .{ .capture = 1, .function = S.top } } }, .fits = &.{amount} },
            .{ .name = label ++ "ashr by constant", .match = node(.ashr, ty, &.{ any(0), konst(1) }), .emit = named("sbfm" ++ x), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = S.same } }, .{ .map = .{ .capture = 1, .function = S.top } } }, .fits = &.{amount} },
            .{ .name = label ++ "shl", .match = node(.shl, ty, &.{ any(0), any(1) }), .emit = named("lsl" ++ x), .regs = binary },
            .{ .name = label ++ "lshr", .match = node(.lshr, ty, &.{ any(0), any(1) }), .emit = named("lsr" ++ x), .regs = binary },
            .{ .name = label ++ "ashr", .match = node(.ashr, ty, &.{ any(0), any(1) }), .emit = named("asr" ++ x), .regs = binary },
            .{ .name = label ++ "mul", .match = node(.mul, ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_mul"), .regs = binary },
            .{ .name = label ++ "complement", .match = node(.xor, ty, &.{ any(0), konst(1) }), .emit = named("not" ++ x), .regs = unary, .fits = &.{exactly(1, -1)} },
            .{ .name = label ++ "negation", .match = node(.sub, ty, &.{ konst(1), any(0) }), .emit = named("neg" ++ x), .regs = unary, .fits = &.{exactly(1, 0)}, .zero_emit = named("negs" ++ x) },
            .{ .name = label ++ "signed quotient", .match = .{ .node = .{ .op = .sdiv, .ty = ty, .guarded = guard(.sdiv), .args = &.{ any(0), any(1) } } }, .emit = named("sdiv" ++ x), .regs = binary },
            .{ .name = label ++ "unsigned quotient", .match = .{ .node = .{ .op = .udiv, .ty = ty, .guarded = guard(.udiv), .args = &.{ any(0), any(1) } } }, .emit = named("udiv" ++ x), .regs = binary },
            .{ .name = label ++ "signed remainder", .match = .{ .node = .{ .op = .srem, .ty = ty, .guarded = guard(.srem), .args = &.{ any(0), any(1) } } }, .emit = named("srem" ++ x), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } },
            .{ .name = label ++ "unsigned remainder", .match = .{ .node = .{ .op = .urem, .ty = ty, .guarded = guard(.urem), .args = &.{ any(0), any(1) } } }, .emit = named("urem" ++ x), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } },
            .{ .name = label ++ "leading zeros", .match = node(.clz, ty, &.{any(0)}), .emit = named("clz" ++ x), .regs = unary },
            .{ .name = label ++ "trailing zeros", .match = node(.ctz, ty, &.{any(0)}), .emit = named("ctz" ++ x), .regs = unary },
            .{ .name = label ++ "population count", .match = node(.popcnt, ty, &.{any(0)}), .emit = named("popcnt" ++ x), .regs = &.{ .result, .{ .temp = a64.fpr }, .{ .cap = 0 } } },
            .{ .name = label ++ "byte swap", .match = node(.bswap, ty, &.{any(0)}), .emit = named("bswap" ++ x), .regs = unary },
            .{ .name = label ++ "rotate right by constant", .match = node(.rotr, ty, &.{ any(0), konst(1) }), .emit = named("ror" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{amount} },
            .{ .name = label ++ "rotate right", .match = node(.rotr, ty, &.{ any(0), any(1) }), .emit = named("ror" ++ x), .regs = binary },
            .{ .name = label ++ "add with its carry", .match = node(.add, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .uaddo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_uadd" ++ x), .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .partner, .cond = .{ .lit = a64.condition(.cs) } }, .flag_only = .{ .emit = named("adds" ++ x), .regs = binary } },
            .{ .name = label ++ "carry of add", .match = .{ .node = .{ .op = .uaddo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_uadd" ++ x), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = .{ .lit = a64.condition(.cs) } }, .flag_only = .{ .emit = named("adds" ++ x), .regs = &.{ .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
            .{ .name = label ++ "sub with its borrow", .match = node(.sub, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .usubo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_usub" ++ x), .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .partner, .cond = .{ .lit = a64.condition(.cc) } }, .flag_only = .{ .emit = named("subs" ++ x), .regs = binary } },
            .{ .name = label ++ "borrow of sub", .match = .{ .node = .{ .op = .usubo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_usub" ++ x), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = .{ .lit = a64.condition(.cc) } }, .flag_only = .{ .emit = named("subs" ++ x), .regs = &.{ .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
            .{ .name = label ++ "compare", .match = select.icmp(2, of, &.{ any(0), any(1) }), .emit = named("cmp" ++ x ++ "_set"), .regs = binary, .imms = &.{.{ .inverse = 2 }}, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = named("cmp" ++ x), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } } } },
            .{ .name = label ++ "branch on compare", .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ any(0), any(1) })}), .emit = named("cmp" ++ x ++ "_jcc"), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .cond = 2 }} },
        };
        for (readers) |s| out = out ++ &[_]Rule{
            .{ .name = label ++ s[0] ++ "compare", .match = .{ .node = .{ .op = .select, .among = s[1], .args = &.{ select.icmp(4, of, &.{ any(0), any(1) }), any(2), any(3) } } }, .emit = named("cmp" ++ x ++ s[2]), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{.{ .cond = 4 }} },
        };
        const power: select.Bound = .{ .capture = 1, .fit = .{ .bits = 64, .predicate = P.is } };
        out = out ++ &[_]Rule{
            .{ .name = label ++ "unsigned quotient by a power of two", .match = node(.udiv, ty, &.{ any(0), konst(1) }), .emit = named("ubfm" ++ x), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = P.log2 } }, .{ .map = .{ .capture = 1, .function = P.top } } }, .fits = &.{power} },
            .{ .name = label ++ "unsigned remainder by a power of two", .match = node(.urem, ty, &.{ any(0), konst(1) }), .emit = named("and" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = P.mask } }}, .fits = &.{power}, .zero_emit = named("ands" ++ x ++ "_imm") },
        };
        for ([_]struct { low.op.IntCond, []const u8 }{ .{ .eq, "cbz" }, .{ .ne, "cbnz" } }) |c| out = out ++ &[_]Rule{
            .{ .name = label ++ "branch on " ++ @tagName(c[0]) ++ " zero", .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ any(0), konst(1) })}), .emit = named(c[1] ++ x), .regs = &.{.{ .cap = 0 }}, .fits = &.{ exactly(1, 0), exactly(2, @backingInt(c[0])) } },
        };
        const vs_cond: select.Imm = .{ .lit = a64.condition(.vs) };
        const ne_cond: select.Imm = .{ .lit = a64.condition(.ne) };
        for ([_]struct { low.Op, low.Op, []const u8, []const u8, select.Fit, select.Imm, i64 }{
            .{ .add, .saddo, "add", "constant", twelve, .{ .cap = 1 }, 0 },
            .{ .sub, .ssubo, "sub", "constant", twelve, .{ .cap = 1 }, 0 },
            .{ .add, .saddo, "sub", "negative constant", minus_twelve, .{ .map = .{ .capture = 1, .function = negated } }, 0 },
            .{ .sub, .ssubo, "add", "negative constant", minus_twelve, .{ .map = .{ .capture = 1, .function = negated } }, 0 },
            .{ .add, .saddo, "add", "shifted constant", shifted_twelve, .{ .map = .{ .capture = 1, .function = shifted12 } }, 1 },
            .{ .sub, .ssubo, "sub", "shifted constant", shifted_twelve, .{ .map = .{ .capture = 1, .function = shifted12 } }, 1 },
            .{ .add, .saddo, "sub", "negative shifted constant", minus_shifted_twelve, .{ .map = .{ .capture = 1, .function = negShifted12 } }, 1 },
            .{ .sub, .ssubo, "add", "negative shifted constant", minus_shifted_twelve, .{ .map = .{ .capture = 1, .function = negShifted12 } }, 1 },
        }) |o| out = out ++ &[_]Rule{
            .{ .name = label ++ @tagName(o[0]) ++ " " ++ o[3] ++ " with its overflow bit", .match = node(o[0], ty, &.{ any(0), konst(1) }), .partner = .{ .node = .{ .op = o[1], .of = of, .args = &.{ any(0), konst(1) } } }, .emit = named("flagged_" ++ o[2] ++ x ++ "_imm"), .regs = &.{ .result, .partner, .{ .cap = 0 } }, .imms = &.{ o[5], .{ .lit = o[6] } }, .fits = &.{.{ .capture = 1, .fit = o[4] }}, .leaves = .{ .who = .partner, .cond = vs_cond }, .flag_only = .{ .emit = named(o[2] ++ "s" ++ x ++ "_imm"), .regs = unary, .imms = &.{ o[5], .{ .lit = o[6] } } } },
            .{ .name = label ++ @tagName(o[0]) ++ " " ++ o[3] ++ " overflow bit", .match = .{ .node = .{ .op = o[1], .of = of, .args = &.{ any(0), konst(1) } } }, .emit = named("flagged_" ++ o[2] ++ x ++ "_imm"), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 } }, .imms = &.{ o[5], .{ .lit = o[6] } }, .fits = &.{.{ .capture = 1, .fit = o[4] }}, .leaves = .{ .who = .result, .cond = vs_cond }, .flag_only = .{ .emit = named(o[2] ++ "s" ++ x ++ "_imm"), .regs = &.{ .{ .temp = g }, .{ .cap = 0 } }, .imms = &.{ o[5], .{ .lit = o[6] } } } },
        };
        for ([_]struct { low.Op, low.Op, []const u8, []const u8, a64.Condition }{
            .{ .add, .uaddo, "uadd", "adds", .cs },
            .{ .sub, .usubo, "usub", "subs", .cc },
        }) |o| {
            const cond: select.Imm = .{ .lit = a64.condition(o[4]) };
            for ([_]struct { []const u8, select.Fit, select.Imm, i64 }{
                .{ "constant", twelve, .{ .cap = 1 }, 0 },
                .{ "shifted constant", shifted_twelve, .{ .map = .{ .capture = 1, .function = shifted12 } }, 1 },
            }) |s| out = out ++ &[_]Rule{
                .{ .name = label ++ o[2] ++ " " ++ s[0] ++ " with its carry", .match = node(o[0], ty, &.{ any(0), konst(1) }), .partner = .{ .node = .{ .op = o[1], .of = of, .args = &.{ any(0), konst(1) } } }, .emit = named("flagged_" ++ o[2] ++ x ++ "_imm"), .regs = &.{ .result, .partner, .{ .cap = 0 } }, .imms = &.{ s[2], .{ .lit = s[3] } }, .fits = &.{.{ .capture = 1, .fit = s[1] }}, .leaves = .{ .who = .partner, .cond = cond }, .flag_only = .{ .emit = named(o[3] ++ x ++ "_imm"), .regs = unary, .imms = &.{ s[2], .{ .lit = s[3] } } } },
                .{ .name = label ++ o[2] ++ " " ++ s[0] ++ " carry bit", .match = .{ .node = .{ .op = o[1], .of = of, .args = &.{ any(0), konst(1) } } }, .emit = named("flagged_" ++ o[2] ++ x ++ "_imm"), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 } }, .imms = &.{ s[2], .{ .lit = s[3] } }, .fits = &.{.{ .capture = 1, .fit = s[1] }}, .leaves = .{ .who = .result, .cond = cond }, .flag_only = .{ .emit = named(o[3] ++ x ++ "_imm"), .regs = &.{ .{ .temp = g }, .{ .cap = 0 } }, .imms = &.{ s[2], .{ .lit = s[3] } } } },
            };
        }
        if (bits == 32) {
            for ([_]struct { low.Op, low.Op, []const u8, []const u8 }{ .{ .add, .saddo, "add", "adds32" }, .{ .sub, .ssubo, "sub", "subs32" } }) |o| out = out ++ &[_]Rule{
                .{ .name = label ++ o[2] ++ " with its overflow bit", .match = node(o[0], ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = o[1], .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_" ++ o[2] ++ x), .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .partner, .cond = vs_cond }, .flag_only = .{ .emit = named(o[3]), .regs = binary } },
                .{ .name = label ++ o[2] ++ " overflow bit", .match = .{ .node = .{ .op = o[1], .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_" ++ o[2] ++ x), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = vs_cond }, .flag_only = .{ .emit = named(o[3]), .regs = &.{ .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
            };
            out = out ++ &[_]Rule{
                .{ .name = label ++ "mul with its overflow bit", .match = node(.mul, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .smulo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = .flagged_mul32, .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .partner, .cond = ne_cond }, .flag_only = .{ .emit = .mul32_ovf, .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
                .{ .name = label ++ "mul overflow bit", .match = .{ .node = .{ .op = .smulo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = .flagged_mul32, .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = ne_cond }, .flag_only = .{ .emit = .mul32_ovf, .regs = &.{ .{ .temp = g }, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
                .{ .name = label ++ "umul with its overflow bit", .match = node(.mul, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .umulo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = .flagged_umul32, .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .partner, .cond = ne_cond }, .flag_only = .{ .emit = .umul32_ovf, .regs = binary } },
                .{ .name = label ++ "umul overflow bit", .match = .{ .node = .{ .op = .umulo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = .flagged_umul32, .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = ne_cond }, .flag_only = .{ .emit = .umul32_ovf, .regs = &.{ .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } } },
            };
        }
        for ([_]struct { []const u8, []const u8, select.Fit, select.Imm, i64 }{
            .{ "cmp", "constant", twelve, .{ .cap = 1 }, 0 },
            .{ "cmn", "negative constant", minus_twelve, .{ .map = .{ .capture = 1, .function = negated } }, 0 },
            .{ "cmp", "shifted constant", shifted_twelve, .{ .map = .{ .capture = 1, .function = shifted12 } }, 1 },
            .{ "cmn", "negative shifted constant", minus_shifted_twelve, .{ .map = .{ .capture = 1, .function = negShifted12 } }, 1 },
        }) |c| {
            const is_cmp_zero = std.mem.eql(u8, c[0], "cmp") and c[4] == 0;
            out = out ++ &[_]Rule{
                .{ .name = label ++ "compare with " ++ c[1], .match = select.icmp(2, of, &.{ any(0), konst(1) }), .emit = named(c[0] ++ x ++ "_imm_set"), .regs = unary, .imms = &.{ .{ .inverse = 2 }, c[3], .{ .lit = c[4] } }, .fits = &.{.{ .capture = 1, .fit = c[2] }}, .zero_read = if (is_cmp_zero) .{ .value = 0, .constant = 1, .cond = 2, .emit = .csinc_zr, .regs = &.{.result}, .invert = true } else null, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = named(c[0] ++ x ++ "_imm"), .regs = &.{.{ .cap = 0 }}, .imms = &.{ c[3], .{ .lit = c[4] } } } },
                .{ .name = label ++ "branch on compare with " ++ c[1], .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ any(0), konst(1) })}), .emit = named(c[0] ++ x ++ "_imm_jcc"), .regs = &.{.{ .cap = 0 }}, .imms = &.{ .{ .cond = 2 }, c[3], .{ .lit = c[4] } }, .fits = &.{.{ .capture = 1, .fit = c[2] }}, .zero_read = if (is_cmp_zero) .{ .value = 0, .constant = 1, .cond = 2, .emit = .b_cond } else null },
            } ++ blk: {
                var fused: []const Rule = &.{};
                for (readers) |s| {
                    const sel_op: Op = if (std.mem.eql(u8, s[2], "_select")) .csel else .fcsel;
                    fused = fused ++ &[_]Rule{
                        .{ .name = label ++ s[0] ++ "compare with " ++ c[1], .match = .{ .node = .{ .op = .select, .among = s[1], .args = &.{ select.icmp(4, of, &.{ any(0), konst(1) }), any(2), any(3) } } }, .emit = named(c[0] ++ x ++ "_imm" ++ s[2]), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{ .{ .cond = 4 }, c[3], .{ .lit = c[4] } }, .fits = &.{.{ .capture = 1, .fit = c[2] }}, .zero_read = if (is_cmp_zero) .{ .value = 0, .constant = 1, .cond = 4, .emit = sel_op, .regs = &.{ .result, .{ .cap = 2 }, .{ .cap = 3 } } } else null },
                    };
                }
                break :blk fused;
            };
        }
        const H = HighRange(bits);
        for ([_]struct { low.op.IntCond, []const u8, *const fn (i64) bool, *const fn (i64) i64, []const u8 }{
            .{ .ugt, "ne", H.isPow2Minus1, H.maskOfMinus1, "ugt pow2 minus 1" },
            .{ .ule, "eq", H.isPow2Minus1, H.maskOfMinus1, "ule pow2 minus 1" },
            .{ .uge, "ne", H.isPow2, H.maskOfPow2, "uge pow2" },
            .{ .ult, "eq", H.isPow2, H.maskOfPow2, "ult pow2" },
        }) |hr| out = out ++ &[_]Rule{
            .{
                .name = label ++ "branch on " ++ hr[4],
                .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ any(0), konst(1) })}),
                .emit = named("tst" ++ x ++ "_imm_" ++ hr[1]),
                .regs = &.{.{ .cap = 0 }},
                .imms = &.{.{ .map = .{ .capture = 1, .function = hr[3] } }},
                .fits = &.{ exactly(2, @backingInt(hr[0])), .{ .capture = 1, .fit = .{ .bits = 64, .predicate = hr[2] } } },
            },
        };
        return out;
    }
}

const overflows = [_]struct { plain: low.Op, flag: low.Op, name: []const u8, emit: Op, flag_only: Op, cond: a64.Condition, extra_temp: bool }{
    .{ .plain = .add, .flag = .saddo, .name = "add", .emit = .flagged_add, .flag_only = .adds, .cond = .vs, .extra_temp = false },
    .{ .plain = .sub, .flag = .ssubo, .name = "sub", .emit = .flagged_sub, .flag_only = .subs, .cond = .vs, .extra_temp = false },
    .{ .plain = .mul, .flag = .smulo, .name = "mul", .emit = .flagged_mul, .flag_only = .mul_ovf, .cond = .ne, .extra_temp = true },
    .{ .plain = .mul, .flag = .umulo, .name = "unsigned mul", .emit = .flagged_umul, .flag_only = .umul_ovf, .cond = .ne, .extra_temp = true },
};

const Access = struct { bytes: u8, scale: i64, name: []const u8 };

const accesses = [_]Access{
    .{ .bytes = 1, .scale = 0, .name = "1" },
    .{ .bytes = 2, .scale = 1, .name = "2" },
    .{ .bytes = 4, .scale = 2, .name = "4" },
    .{ .bytes = 8, .scale = 3, .name = "8" },
};

const Address = struct { name: []const u8, pat: Pat, regs: []const select.Reg, imms: []const select.Imm, fits: []const select.Bound, stem: []const u8 };

fn addresses(comptime a: Access) []const Address {
    comptime {
        const scaled_frame: Pat = if (a.scale == 0) node(.ptr_add, null, &.{ slot(0), any(1) }) else node(.ptr_add, null, &.{ slot(0), node(.shl, .i64, &.{ any(1), konst(2) }) });
        const scaled_mem: Pat = if (a.scale == 0) node(.ptr_add, null, &.{ any(0), any(1) }) else node(.ptr_add, null, &.{ any(0), node(.shl, .i64, &.{ any(1), konst(2) }) });
        const scale: []const select.Bound = if (a.scale == 0) &.{} else &.{exactly(2, a.scale)};
        var out: []const Address = &.{
            .{ .name = "frame", .pat = slot(0), .regs = &.{}, .imms = &.{.{ .cap = 0 }}, .fits = &.{}, .stem = "_" },
            .{ .name = "frame displaced", .pat = node(.ptr_add, null, &.{ slot(0), konst(1) }), .regs = &.{}, .imms = &.{.{ .sum = .{ 0, 1 } }}, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 31 } }}, .stem = "_" },
            .{ .name = "frame indexed", .pat = scaled_frame, .regs = &.{.{ .cap = 1 }}, .imms = &.{.{ .cap = 0 }}, .fits = scale, .stem = "_idx_" },
            .{ .name = "pointer", .pat = any(0), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .lit = 0 }}, .fits = &.{}, .stem = "_" },
            .{ .name = "pointer displaced", .pat = node(.ptr_add, null, &.{ any(0), konst(1) }), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }}, .fits = &.{}, .stem = "_" },
            .{ .name = "pointer indexed", .pat = scaled_mem, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{}, .fits = scale, .stem = "_idx_" },
        };
        if (a.scale != 0) {
            const factor: i64 = @as(i64, 1) << @intCast(a.scale);
            const mul_fit = &[_]select.Bound{exactly(2, factor)};
            out = out ++ &[_]Address{
                .{ .name = "frame mul indexed", .pat = node(.ptr_add, null, &.{ slot(0), node(.mul, .i64, &.{ any(1), konst(2) }) }), .regs = &.{.{ .cap = 1 }}, .imms = &.{.{ .cap = 0 }}, .fits = mul_fit, .stem = "_idx_" },
                .{ .name = "pointer mul indexed", .pat = node(.ptr_add, null, &.{ any(0), node(.mul, .i64, &.{ any(1), konst(2) }) }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{}, .fits = mul_fit, .stem = "_idx_" },
                .{ .name = "pointer plus offset", .pat = node(.ptr_add, null, &.{ any(0), any(1) }), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{}, .fits = &.{}, .stem = "_off_" },
            };
        }
        return out;
    }
}

const Float = struct { ty: low.Type, name: []const u8, bytes: u8, int: low.Type, other: low.Type, chunks: u8 };

const floats = [_]Float{
    .{ .ty = .f32, .name = "f32", .bytes = 4, .int = .i32, .other = .f64, .chunks = 2 },
    .{ .ty = .f64, .name = "f64", .bytes = 8, .int = .i64, .other = .f32, .chunks = 4 },
};

const Compare = struct { cond: low.op.FloatCond, cc: a64.Condition, otherwise: ?a64.Condition = null };

const compares = [_]Compare{
    .{ .cond = .oeq, .cc = .eq },
    .{ .cond = .ogt, .cc = .gt },
    .{ .cond = .oge, .cc = .ge },
    .{ .cond = .olt, .cc = .mi },
    .{ .cond = .ole, .cc = .ls },
    .{ .cond = .ord, .cc = .vc },
    .{ .cond = .uno, .cc = .vs },
    .{ .cond = .une, .cc = .ne },
    .{ .cond = .ugt, .cc = .hi },
    .{ .cond = .uge, .cc = .pl },
    .{ .cond = .ult, .cc = .lt },
    .{ .cond = .ule, .cc = .le },
    .{ .cond = .one, .cc = .mi, .otherwise = .le },
    .{ .cond = .ueq, .cc = .eq, .otherwise = .vc },
};

fn Chunk(comptime k: u6) type {
    return struct {
        fn of(value: i64) i64 {
            return @as(u16, @truncate(@as(u64, @bitCast(value)) >> (16 * k)));
        }
    };
}

fn floatFamily(comptime f: Float) []const Rule {
    comptime {
        const label = f.name ++ " ";
        const n = f.name;
        var chunks: [f.chunks]select.Imm = undefined;
        for (&chunks, 0..) |*c, k| c.* = .{ .map = .{ .capture = 0, .function = Chunk(k).of } };
        const final = chunks;
        var out: []const Rule = &.{
            .{ .name = label ++ "zero", .match = select.valued(.fconst, f.ty, 0), .emit = named("fzero_" ++ n), .regs = &.{.result}, .fits = &.{exactly(0, 0)} },
            .{ .name = label ++ "constant", .match = select.valued(.fconst, f.ty, 0), .emit = named("fconst_" ++ n), .regs = &.{ .result, .{ .temp = g } }, .imms = &final },
            .{ .name = label ++ "fused multiply-add", .match = node(.fma, f.ty, &.{ any(0), any(1), any(2) }), .emit = named("fma_" ++ n), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
            .{ .name = label ++ "square root", .match = node(.fsqrt, f.ty, &.{any(0)}), .emit = named("sqrt_" ++ n), .regs = unary },
            .{ .name = label ++ "floor", .match = node(.ffloor, f.ty, &.{any(0)}), .emit = named("ffloor_" ++ n), .regs = unary },
            .{ .name = label ++ "ceiling", .match = node(.fceil, f.ty, &.{any(0)}), .emit = named("fceil_" ++ n), .regs = unary },
            .{ .name = label ++ "truncation", .match = node(.ftrunc, f.ty, &.{any(0)}), .emit = named("ftrunc_" ++ n), .regs = unary },
            .{ .name = label ++ "nearest, ties to even", .match = node(.fnearest, f.ty, &.{any(0)}), .emit = named("fnearest_" ++ n), .regs = unary },
            .{ .name = label ++ "negation", .match = node(.fneg, f.ty, &.{any(0)}), .emit = named("fneg_" ++ n), .regs = unary },
            .{ .name = label ++ "magnitude", .match = node(.fabs, f.ty, &.{any(0)}), .emit = named("fabs_" ++ n), .regs = unary },
            .{ .name = label ++ "from " ++ @tagName(f.other), .match = converts(if (f.ty == .f64) .fpromote else .fdemote, f.ty, &.{f.other}), .emit = named("fconvert_" ++ n), .regs = unary },
            .{ .name = label ++ "bits of " ++ @tagName(f.int), .match = converts(.bitcast, f.ty, &.{f.int}), .emit = named("bits_to_" ++ n), .regs = unary },
            .{ .name = @tagName(f.int) ++ " bits of " ++ n, .match = converts(.bitcast, f.int, &.{f.ty}), .emit = named("bits_of_" ++ n), .regs = unary },
        };
        for ([_]struct { low.Type, []const u8 }{ .{ .i32, "32" }, .{ .i64, "64" } }) |i| out = out ++ &[_]Rule{
            .{ .name = label ++ "from signed " ++ @tagName(i[0]), .match = converts(.sitofp, f.ty, &.{i[0]}), .emit = named("sitofp" ++ i[1] ++ "_" ++ n), .regs = unary },
            .{ .name = label ++ "from unsigned " ++ @tagName(i[0]), .match = converts(.uitofp, f.ty, &.{i[0]}), .emit = named("uitofp" ++ i[1] ++ "_" ++ n), .regs = unary },
            .{ .name = "signed " ++ @tagName(i[0]) ++ " from " ++ n, .match = converts(.fptosi, i[0], &.{f.ty}), .emit = named("fptosi" ++ i[1] ++ "_" ++ n), .regs = unary },
            .{ .name = "unsigned " ++ @tagName(i[0]) ++ " from " ++ n, .match = converts(.fptoui, i[0], &.{f.ty}), .emit = named("fptoui" ++ i[1] ++ "_" ++ n), .regs = unary },
        };
        for ([_]struct { low.Type, []const u8 }{ .{ .i32, "32" }, .{ .i64, "64" } }) |i| out = out ++ &[_]Rule{
            .{ .name = "saturated signed " ++ @tagName(i[0]) ++ " from " ++ n, .match = converts(.fptosi_sat, i[0], &.{f.ty}), .emit = named("fptosi" ++ i[1] ++ "_" ++ n), .regs = unary },
            .{ .name = "saturated unsigned " ++ @tagName(i[0]) ++ " from " ++ n, .match = converts(.fptoui_sat, i[0], &.{f.ty}), .emit = named("fptoui" ++ i[1] ++ "_" ++ n), .regs = unary },
        };
        for ([_][]const u8{ "add", "sub", "mul", "div", "min", "max" }) |a| out = out ++ &[_]Rule{
            .{ .name = label ++ a, .match = node(@field(low.Op, "f" ++ a), f.ty, &.{ any(0), any(1) }), .emit = named("f" ++ a ++ "_" ++ n), .regs = binary },
        };
        for (compares) |c| {
            const exact = &[_]select.Bound{exactly(2, @backingInt(c.cond))};
            if (c.otherwise) |o| {
                out = out ++ &[_]Rule{
                    .{ .name = label ++ "compare " ++ @tagName(c.cond), .match = select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) }), .emit = named("fcmp_" ++ n ++ "_either"), .regs = binary, .imms = &.{ .{ .lit = a64.condition(c.cc.invert()) }, .{ .lit = a64.condition(o) } }, .fits = exact },
                };
                continue;
            }
            out = out ++ &[_]Rule{
                .{ .name = label ++ "compare " ++ @tagName(c.cond), .match = select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) }), .emit = named("fcmp_" ++ n ++ "_set"), .regs = binary, .imms = &.{.{ .lit = a64.condition(c.cc.invert()) }}, .fits = exact, .leaves = .{ .who = .result, .cond = .{ .lit = a64.condition(c.cc) } } },
                .{ .name = label ++ "branch on " ++ @tagName(c.cond), .match = node(.cond_br, null, &.{select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) })}), .emit = named("fcmp_" ++ n ++ "_jcc"), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .lit = a64.condition(c.cc) }}, .fits = exact },
                .{ .name = label ++ "select on " ++ @tagName(c.cond), .match = .{ .node = .{ .op = .select, .among = &gprs, .args = &.{ select.fcmp(4, &.{f.ty}, &.{ any(0), any(1) }), any(2), any(3) } } }, .emit = named("fcmp_" ++ n ++ "_select"), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{.{ .lit = a64.condition(c.cc) }}, .fits = &.{exactly(4, @backingInt(c.cond))} },
                .{ .name = label ++ "select between floats on " ++ @tagName(c.cond), .match = .{ .node = .{ .op = .select, .among = &.{ .f32, .f64 }, .args = &.{ select.fcmp(4, &.{f.ty}, &.{ any(0), any(1) }), any(2), any(3) } } }, .emit = named("fcmp_" ++ n ++ "_fselect"), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 }, .{ .cap = 3 } }, .imms = &.{.{ .lit = a64.condition(c.cc) }}, .fits = &.{exactly(4, @backingInt(c.cond))} },
            };
        }
        for (accesses) |a| {
            if (a.bytes != f.bytes) continue;
            for (addresses(a)) |at| out = out ++ &[_]Rule{
                .{ .name = "load " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = f.ty, .width = a.bytes, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(prefix(at) ++ "load" ++ at.stem ++ n), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = at.imms, .fits = at.fits },
                .{ .name = "store " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = a.bytes, .orders = &store_orders, .of = &.{f.ty}, .args = &.{ any(5), at.pat } } }, .emit = named(prefix(at) ++ "store" ++ at.stem ++ n), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = at.imms, .fits = at.fits },
            };
        }
        return out;
    }
}

const f32x4 = low.Type.vector(.f32, 4);
const f64x2 = low.Type.vector(.f64, 2);

const Lanes = struct { ty: low.Type, name: []const u8, count: u8 };

const lanes = [_]Lanes{
    .{ .ty = f32x4, .name = "f32x4", .count = 4 },
    .{ .ty = f64x2, .name = "f64x2", .count = 2 },
};

const IntLanes = struct { ty: low.Type, name: []const u8, ops: []const low.Op };

const int_lanes = [_]IntLanes{
    .{ .ty = low.Type.vector(.i8, 16), .name = "i8x16", .ops = &.{ .add, .sub, .mul } },
    .{ .ty = low.Type.vector(.i16, 8), .name = "i16x8", .ops = &.{ .add, .sub, .mul } },
    .{ .ty = low.Type.vector(.i32, 4), .name = "i32x4", .ops = &.{ .add, .sub, .mul } },
    .{ .ty = low.Type.vector(.i64, 2), .name = "i64x2", .ops = &.{ .add, .sub } },
};

fn masked(comptime mask: i64) *const fn (i64) i64 {
    return struct {
        fn f(value: i64) i64 {
            return value & mask;
        }
    }.f;
}

fn repeatedByte(comptime elem: low.Type, comptime period: u8) *const fn (i64) bool {
    const copies: u64 = std.math.maxInt(u64) / ((1 << period) - 1);
    return struct {
        fn fits(value: i64) bool {
            const lane = @as(u64, @bitCast(value)) & elem.mask();
            return lane == (lane & 0xff) * (copies & elem.mask());
        }
    }.fits;
}

fn shiftZero(comptime mask: i64) *const fn (i64) bool {
    return struct {
        fn f(value: i64) bool {
            return (value & mask) == 0;
        }
    }.f;
}

fn shiftNonZero(comptime mask: i64) *const fn (i64) bool {
    return struct {
        fn f(value: i64) bool {
            return (value & mask) != 0;
        }
    }.f;
}

fn intLaneFamily(comptime v: IntLanes) []const Rule {
    comptime {
        const n = v.name;
        const label = n ++ " ";
        const elem = v.ty.element();
        const mask: i64 = @as(i64, elem.bits()) - 1;
        const mask_fn = masked(mask);
        const zero_fit: select.Bound = .{ .capture = 1, .fit = .{ .bits = 64, .signed = true, .predicate = shiftZero(mask) } };
        const nonzero_fit: select.Bound = .{ .capture = 1, .fit = .{ .bits = 64, .signed = true, .predicate = shiftNonZero(mask) } };
        var out: []const Rule = &.{};
        for ([_]struct { period: u8, op: Op }{
            .{ .period = 8, .op = .movi_16b },
            .{ .period = 16, .op = .movi_8h },
            .{ .period = 32, .op = .movi_4s },
        }) |form| {
            if (form.period > elem.bits()) continue;
            const literal = if (elem == .i8 or elem == .i16) node(.trunc, elem, &.{konst(0)}) else konst(0);
            out = out ++ &[_]Rule{.{
                .name = label ++ @tagName(form.op),
                .match = node(.splat, v.ty, &.{literal}),
                .emit = form.op,
                .regs = &.{.result},
                .imms = &.{.{ .map = .{ .capture = 0, .function = masked(255) } }},
                .fits = &.{.{ .capture = 0, .fit = .{ .bits = 64, .signed = true, .predicate = repeatedByte(elem, form.period) } }},
            }};
        }
        out = out ++ &[_]Rule{
            .{ .name = label ++ "from one lane", .match = node(.splat, v.ty, &.{any(0)}), .emit = named("splat_" ++ n), .regs = unary },
        };
        for (v.ops) |o| out = out ++ &[_]Rule{
            .{ .name = label ++ @tagName(o), .match = node(o, v.ty, &.{ any(0), any(1) }), .emit = named(@tagName(o) ++ "_" ++ n), .regs = binary },
        };
        for ([_]low.Op{ .shl, .lshr, .ashr }) |o| {
            const oname = @tagName(o);
            if (elem == .i8 or elem == .i16) {
                const kpat = node(.splat, v.ty, &.{node(.trunc, elem, &.{konst(1)})});
                const rpat = node(.splat, v.ty, &.{node(.trunc, elem, &.{any(1)})});
                out = out ++ &[_]Rule{
                    .{
                        .name = label ++ oname ++ " by truncated zero splat",
                        .match = node(o, v.ty, &.{ any(0), kpat }),
                        .emit = .copy,
                        .regs = unary,
                        .fits = &.{zero_fit},
                    },
                    .{
                        .name = label ++ oname ++ " by truncated constant splat",
                        .match = node(o, v.ty, &.{ any(0), kpat }),
                        .emit = named(oname ++ "_imm_" ++ n),
                        .regs = unary,
                        .imms = &.{.{ .map = .{ .capture = 1, .function = mask_fn } }},
                        .fits = &.{nonzero_fit},
                    },
                    .{
                        .name = label ++ oname ++ " by truncated runtime splat",
                        .match = node(o, v.ty, &.{ any(0), rpat }),
                        .emit = named(oname ++ "_splat_" ++ n),
                        .regs = &.{ .result, .{ .temp = g }, .{ .temp = a64.fpr }, .{ .cap = 0 }, .{ .cap = 1 } },
                    },
                };
            }
            out = out ++ &[_]Rule{
                .{
                    .name = label ++ oname ++ " by zero splat",
                    .match = node(o, v.ty, &.{ any(0), node(.splat, v.ty, &.{konst(1)}) }),
                    .emit = .copy,
                    .regs = unary,
                    .fits = &.{zero_fit},
                },
                .{
                    .name = label ++ oname ++ " by constant splat",
                    .match = node(o, v.ty, &.{ any(0), node(.splat, v.ty, &.{konst(1)}) }),
                    .emit = named(oname ++ "_imm_" ++ n),
                    .regs = unary,
                    .imms = &.{.{ .map = .{ .capture = 1, .function = mask_fn } }},
                    .fits = &.{nonzero_fit},
                },
                .{
                    .name = label ++ oname ++ " by runtime splat",
                    .match = node(o, v.ty, &.{ any(0), node(.splat, v.ty, &.{any(1)}) }),
                    .emit = named(oname ++ "_splat_" ++ n),
                    .regs = &.{ .result, .{ .temp = g }, .{ .temp = a64.fpr }, .{ .cap = 0 }, .{ .cap = 1 } },
                },
                .{
                    .name = label ++ oname,
                    .match = node(o, v.ty, &.{ any(0), any(1) }),
                    .emit = named(oname ++ "_" ++ n),
                    .regs = &.{ .result, .{ .temp = g }, .{ .temp = a64.fpr }, .{ .cap = 0 }, .{ .cap = 1 } },
                },
            };
        }
        for ([_]struct { low.op.IntCond, []const u8 }{ .{ .eq, "cmeq_" }, .{ .sgt, "cmgt_" }, .{ .sge, "cmge_" }, .{ .ugt, "cmhi_" }, .{ .uge, "cmhs_" } }) |c| out = out ++ &[_]Rule{.{
            .name = label ++ "lanes " ++ @tagName(c[0]),
            .match = select.icmp(2, &.{v.ty}, &.{ any(0), any(1) }),
            .emit = named(c[1] ++ n),
            .regs = binary,
            .fits = &.{exactly(2, @backingInt(c[0]))},
        }};
        out = out ++ &[_]Rule{
            .{ .name = label ++ "from its mask", .match = node(.sext, v.ty, &.{any(0)}), .emit = .copy, .regs = unary },
            .{ .name = label ++ "from vector bitcast", .match = node(.bitcast, v.ty, &.{any(0)}), .emit = .copy, .regs = unary },
        };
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
        if (v.ty.element() != .i64) {
            for ([_]low.op.ReduceKind{ .add, .smin, .smax, .umin, .umax }) |kind| out = out ++ &[_]Rule{.{
                .name = label ++ "reduce " ++ @tagName(kind),
                .match = .{ .node = .{ .op = .reduce, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                .emit = named("reduce_" ++ @tagName(kind) ++ "_" ++ n),
                .regs = &.{ .result, .{ .temp = a64.fpr }, .{ .cap = 0 } },
                .fits = &.{exactly(1, @backingInt(kind))},
            }};
        }
        return out;
    }
}

const int_vectors = [_]low.Type{ low.Type.vector(.i8, 16), low.Type.vector(.i16, 8), low.Type.vector(.i32, 4), low.Type.vector(.i64, 2) };
const all_vectors = int_vectors ++ [_]low.Type{ f32x4, f64x2 };

fn vectorFamily() []const Rule {
    comptime {
        var shuffle_chunks: [4]select.Imm = undefined;
        for (&shuffle_chunks, 0..) |*c, k| c.* = .{ .map = .{ .capture = 1, .function = Chunk(k).of } };
        const final_shuffle_chunks = shuffle_chunks;
        var out: []const Rule = &.{};
        const bytes = low.Type.vector(.i8, 16);
        for (int_lanes) |v| {
            const width = v.ty.element().bytes();
            if (width == 1) continue;
            const op = named("bswap_" ++ v.name);
            var selection: u64 = 0;
            for (0..16) |i| selection |= @as(u64, i ^ (width - 1)) << @intCast(i * 4);
            const mask = selection;
            out = out ++ &[_]Rule{
                .{ .name = v.name ++ " byte swap", .match = node(.bswap, v.ty, &.{any(0)}), .emit = op, .regs = unary },
                .{
                    .name = v.name ++ " byte shuffle",
                    .match = .{ .node = .{ .op = .shuffle, .ty = bytes, .of = &.{bytes}, .value = 1, .args = &.{ any(0), any(0) } } },
                    .emit = op,
                    .regs = unary,
                    .fits = &.{exactly(1, @bitCast(mask))},
                },
            };
        }
        out = out ++ &[_]Rule{
            .{
                .name = "128-bit vector shuffle",
                .match = .{ .node = .{ .op = .shuffle, .among = &all_vectors, .value = 1, .args = &.{ any(0), any(0) } } },
                .emit = .shuffle_i128,
                .regs = &.{ .result, .{ .cap = 0 }, .{ .temp = g }, .{ .temp = g }, .{ .temp = a64.fpr }, .{ .temp = a64.fpr } },
                .imms = &final_shuffle_chunks,
            },
        };
        for ([_]low.Op{ .@"and", .@"or", .xor }) |o| out = out ++ &[_]Rule{
            .{ .name = "integer lanes " ++ @tagName(o), .match = .{ .node = .{ .op = o, .among = &int_vectors, .args = &.{ any(0), any(1) } } }, .emit = named(@tagName(o) ++ "_i128"), .regs = binary },
        };
        for (select.ones(3)) |all| out = out ++ &[_]Rule{
            .{
                .name = "integer lanes complement" ++ all.name,
                .match = .{ .node = .{ .op = .xor, .among = &int_vectors, .args = &.{ any(0), node(.splat, null, &.{all.lane}) } } },
                .emit = .not_i128,
                .regs = unary,
                .fits = &.{all.fit},
            },
            .{
                .name = "integer lanes and with the complement" ++ all.name,
                .match = .{ .node = .{ .op = .@"and", .among = &int_vectors, .args = &.{ any(0), node(.xor, null, &.{ any(1), node(.splat, null, &.{all.lane}) }) } } },
                .emit = .andn_i128,
                .regs = binary,
                .fits = &.{all.fit},
            },
            .{
                .name = "integer lanes chosen bit by bit" ++ all.name,
                .match = .{ .node = .{ .op = .@"or", .among = &int_vectors, .args = &.{
                    node(.@"and", null, &.{ any(0), any(1) }),
                    node(.@"and", null, &.{ any(2), node(.xor, null, &.{ any(1), node(.splat, null, &.{all.lane}) }) }),
                } } },
                .emit = .blend_i128,
                .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 0 }, .{ .cap = 2 } },
                .fits = &.{all.fit},
            },
        };
        const vector_addresses = addresses(.{ .bytes = 16, .scale = 4, .name = "16" }) ++ &[_]Address{
            .{ .name = "frame plus offset", .pat = node(.ptr_add, null, &.{ slot(0), any(1) }), .regs = &.{.{ .cap = 1 }}, .imms = &.{.{ .cap = 0 }}, .fits = &.{}, .stem = "_off_" },
        };
        for (vector_addresses) |at| out = out ++ &[_]Rule{
            .{ .name = "load 128-bit vector, " ++ at.name, .match = .{ .node = .{ .op = .load, .among = &all_vectors, .width = 16, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(prefix(at) ++ "load" ++ at.stem ++ "i128"), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = at.imms, .fits = at.fits },
            .{ .name = "store 128-bit vector, " ++ at.name, .match = .{ .node = .{ .op = .store, .width = 16, .orders = &store_orders, .of = &all_vectors, .args = &.{ any(5), at.pat } } }, .emit = named(prefix(at) ++ "store" ++ at.stem ++ "i128"), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = at.imms, .fits = at.fits },
        };
        return out;
    }
}

fn laneFamily(comptime v: Lanes) []const Rule {
    comptime {
        const n = v.name;
        const label = n ++ " ";
        var out: []const Rule = &.{
            .{ .name = label ++ "from one lane", .match = node(.splat, v.ty, &.{any(0)}), .emit = named("splat_" ++ n), .regs = unary },
            .{ .name = label ++ "square root", .match = node(.fsqrt, v.ty, &.{any(0)}), .emit = named("sqrt_" ++ n), .regs = unary },
            .{ .name = label ++ "from its bits", .match = node(.bitcast, v.ty, &.{any(0)}), .emit = .copy, .regs = unary },
        };
        for ([_]struct { low.op.FloatCond, []const u8 }{ .{ .oeq, "fcmeq_" }, .{ .ogt, "fcmgt_" }, .{ .oge, "fcmge_" } }) |c| out = out ++ &[_]Rule{.{
            .name = label ++ "lanes " ++ @tagName(c[0]),
            .match = select.fcmp(2, &.{v.ty}, &.{ any(0), any(1) }),
            .emit = named(c[1] ++ n),
            .regs = binary,
            .fits = &.{exactly(2, @backingInt(c[0]))},
        }};
        for ([_][]const u8{ "add", "sub", "mul", "div", "min", "max" }) |a| out = out ++ &[_]Rule{
            .{ .name = label ++ a, .match = node(@field(low.Op, "f" ++ a), v.ty, &.{ any(0), any(1) }), .emit = named("f" ++ a ++ "_" ++ n), .regs = binary },
        };
        for (0..v.count) |k| {
            const lane = std.fmt.comptimePrint("{d}", .{k});
            out = out ++ &[_]Rule{
                if (k == 0) .{
                    .name = label ++ "lane 0",
                    .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                    .emit = .copy,
                    .regs = unary,
                    .fits = &.{exactly(1, 0)},
                } else .{
                    .name = label ++ "lane " ++ lane,
                    .match = .{ .node = .{ .op = .extract, .of = &.{v.ty}, .value = 1, .args = &.{any(0)} } },
                    .emit = named("extract_" ++ n),
                    .regs = unary,
                    .imms = &.{.{ .lit = k }},
                    .fits = &.{exactly(1, k)},
                },
                .{
                    .name = label ++ "with lane " ++ lane ++ " replaced",
                    .match = .{ .node = .{ .op = .insert, .ty = v.ty, .value = 2, .args = &.{ any(0), any(1) } } },
                    .emit = named("insert_" ++ n),
                    .regs = binary,
                    .imms = &.{.{ .lit = k }},
                    .fits = &.{exactly(2, k)},
                },
            };
        }
        if (v.ty == f64x2) out = out ++ &[_]Rule{.{
            .name = label ++ "reduce add",
            .match = .{ .node = .{ .op = .reduce, .of = &.{f64x2}, .value = 1, .args = &.{any(0)} } },
            .emit = .reduce_add_f64x2,
            .regs = unary,
            .fits = &.{exactly(1, @backingInt(low.op.ReduceKind.add))},
        }};
        return out;
    }
}

fn prefix(comptime at: Address) []const u8 {
    return if (std.mem.startsWith(u8, at.name, "frame")) "f" else "m";
}

fn atomics(comptime ty: low.Type, comptime x: []const u8) []const Rule {
    comptime {
        const label = @tagName(ty) ++ " ";
        var out: []const Rule = &.{};
        for ([_]struct { []const low.op.Ordering, []const u8 }{ .{ &relaxed, "" }, .{ &ordered, "al" } }) |o| {
            for ([_]struct { low.op.Rmw, []const u8 }{
                .{ .xchg, "swp" },
                .{ .add, "ldadd" },
                .{ .@"or", "ldset" },
                .{ .xor, "ldeor" },
                .{ .smax, "ldsmax" },
                .{ .smin, "ldsmin" },
                .{ .umax, "ldumax" },
                .{ .umin, "ldumin" },
            }) |k| out = out ++ &[_]Rule{
                .{ .name = label ++ "atomic " ++ @tagName(k[0]) ++ " " ++ o[1], .match = .{ .node = .{ .op = .atomic_rmw, .ty = ty, .rmw = &.{k[0]}, .orders = o[0], .args = &.{ any(0), any(1) } } }, .emit = named("atomic" ++ x ++ "_" ++ k[1] ++ o[1]), .regs = binary },
            };
            for ([_]struct { low.op.Rmw, []const u8 }{ .{ .sub, "sub" }, .{ .@"and", "and" } }) |k| out = out ++ &[_]Rule{
                .{ .name = label ++ "atomic " ++ @tagName(k[0]) ++ " " ++ o[1], .match = .{ .node = .{ .op = .atomic_rmw, .ty = ty, .rmw = &.{k[0]}, .orders = o[0], .args = &.{ any(0), any(1) } } }, .emit = named("atomic" ++ x ++ "_" ++ k[1] ++ o[1]), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } },
            };
            for (if (ty == .i64) [_]low.Type{ ty, .ptr } else [_]low.Type{ty}) |t| out = out ++ &[_]Rule{
                .{ .name = @tagName(t) ++ " compare and exchange " ++ o[1], .match = .{ .node = .{ .op = .cmpxchg, .ty = t, .orders = o[0], .args = &.{ any(0), any(1), any(2) } } }, .emit = named("cas" ++ x ++ o[1]), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
            };
        }
        return out;
    }
}

fn orderedAccess(comptime ty: low.Type, comptime bits: []const u8) []const Rule {
    comptime {
        const bytes = ty.bytes();
        var out: []const Rule = &.{
            .{ .name = "store " ++ bits ++ " bits in order", .match = .{ .node = .{ .op = .store, .width = bytes, .orders = &ordered, .of = &(gprs ++ narrow), .args = &.{ any(5), any(0) } } }, .emit = named("store_release" ++ bits), .regs = &.{ .{ .cap = 5 }, .{ .cap = 0 } } },
        };
        for ([_]low.Type{ .i8, .i16, .i32, .i64, .ptr }) |to| {
            if (to.bytes() < bytes or (to == .ptr and bytes != 8) or (to.bytes() < 4 and to != ty)) continue;
            out = out ++ &[_]Rule{
                .{ .name = "load " ++ @tagName(to) ++ " from " ++ bits ++ " bits in order", .match = .{ .node = .{ .op = .load, .ty = to, .width = bytes, .sign = if (to.bytes() > bytes) false else null, .orders = &ordered, .args = &.{any(0)} } }, .emit = named("load_acquire" ++ bits), .regs = &.{ .result, .{ .cap = 0 } } },
            };
        }
        return out;
    }
}

fn prefetches() []const Rule {
    comptime {
        @setEvalBranchQuota(1_000_000);
        var out: []const Rule = &.{};
        for (0..16) |bits| {
            const flags: low.op.PrefetchFlags = @bitCast(@as(u8, bits));
            const level: i64 = switch (flags.locality) {
                .none, .high => 0,
                .moderate => 1,
                .low => 2,
            };
            const op: i64 = @as(i64, @intFromBool(flags.write)) << 4 | @as(i64, @intFromBool(flags.instruction)) << 3 | level << 1 | @intFromBool(flags.locality == .none);
            for ([_]Access{ accesses[0], accesses[3] }) |a| for (addresses(a)) |at| {
                if (a.scale != 0 and !std.mem.eql(u8, at.stem, "_idx_")) continue;
                if (std.mem.eql(u8, at.stem, "_off_")) continue;
                const form = if (std.mem.eql(u8, at.stem, "_idx_")) "_idx_" ++ a.name else "";
                out = out ++ &[_]Rule{
                    .{ .name = "prefetch " ++ std.fmt.comptimePrint("{d}", .{bits}) ++ ", " ++ a.name ++ " " ++ at.name, .match = .{ .node = .{ .op = .prefetch, .value = 4, .args = &.{at.pat} } }, .emit = named(prefix(at) ++ "prefetch" ++ form), .regs = at.regs, .imms = &[_]select.Imm{.{ .lit = op }} ++ at.imms, .fits = at.fits ++ &[_]select.Bound{exactly(4, bits)} },
                };
            };
        }
        return out;
    }
}

const fences = [_]Rule{
    .{ .name = "acquire fence", .match = .{ .node = .{ .op = .fence, .orders = &.{.acquire} } }, .emit = .fence_ishld },
    .{ .name = "fence", .match = .{ .node = .{ .op = .fence, .orders = &.{ .release, .acq_rel, .seq_cst } } }, .emit = .fence_ish },
};

pub const rules: []const Rule = blk: {
    @setEvalBranchQuota(10_000_000);
    var out: []const Rule = constants() ++ &[_]Rule{
        .{ .name = "slot address", .match = select.valued(.slot_addr, null, 0), .emit = .faddr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "frame record address", .match = .{ .node = .{ .op = .frame_addr } }, .emit = .incoming_addr, .regs = &.{.result}, .imms = &.{.{ .lit = 0 }} },
        .{ .name = "imported symbol address", .match = .{ .node = .{ .op = .symbol_addr, .value = 0, .defined = false } }, .emit = .got_addr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "defined symbol address", .match = .{ .node = .{ .op = .symbol_addr, .value = 0, .defined = true } }, .emit = .global_addr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "pointer plus constant", .match = node(.ptr_add, null, &.{ any(0), konst(1) }), .emit = .add_imm, .regs = unary, .imms = &.{ .{ .cap = 1 }, .{ .lit = 0 } }, .fits = &.{.{ .capture = 1, .fit = twelve }} },
        .{ .name = "pointer minus constant", .match = node(.ptr_add, null, &.{ any(0), konst(1) }), .emit = .sub_imm, .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = negated } }, .{ .lit = 0 } }, .fits = &.{.{ .capture = 1, .fit = minus_twelve }} },
        .{ .name = "pointer plus shifted constant", .match = node(.ptr_add, null, &.{ any(0), konst(1) }), .emit = .add_imm, .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = shifted12 } }, .{ .lit = 1 } }, .fits = &.{.{ .capture = 1, .fit = shifted_twelve }} },
        .{ .name = "pointer minus shifted constant", .match = node(.ptr_add, null, &.{ any(0), konst(1) }), .emit = .sub_imm, .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = negShifted12 } }, .{ .lit = 1 } }, .fits = &.{.{ .capture = 1, .fit = minus_shifted_twelve }} },
        .{ .name = "pointer plus shifted index", .match = node(.ptr_add, null, &.{ any(0), node(.shl, .i64, &.{ any(1), konst(2) }) }), .emit = .alu_add_lsl, .regs = binary, .imms = &.{.{ .cap = 2 }}, .fits = &.{.{ .capture = 2, .fit = .{ .bits = 64, .predicate = Shift(64).within } }} },
        .{ .name = "pointer plus scaled index", .match = node(.ptr_add, null, &.{ any(0), node(.mul, .i64, &.{ any(1), konst(2) }) }), .emit = .alu_add_lsl, .regs = binary, .imms = &.{.{ .map = .{ .capture = 2, .function = Pow(64).log2 } }}, .fits = &.{.{ .capture = 2, .fit = .{ .bits = 64, .predicate = Pow(64).is } }} },
        .{ .name = "pointer plus stride index", .match = node(.ptr_add, null, &.{ any(0), node(.mul, .i64, &.{ any(1), konst(2) }) }), .emit = .ptr_add_mul_add_lsl, .regs = binary, .imms = &.{ .{ .map = .{ .capture = 2, .function = Mul(64).addShiftInner } }, .{ .map = .{ .capture = 2, .function = Mul(64).addShiftOuter } } }, .fits = &.{.{ .capture = 2, .fit = .{ .bits = 64, .predicate = Mul(64).isAddShift } }} },
        .{ .name = "pointer plus zext i32", .match = node(.ptr_add, null, &.{ any(0), .{ .node = .{ .op = .zext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } } }), .emit = .add_uxtw, .regs = binary, .imms = &.{.{ .lit = 0 }} },
        .{ .name = "pointer plus sext i32", .match = node(.ptr_add, null, &.{ any(0), .{ .node = .{ .op = .sext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } } }), .emit = .add_sxtw, .regs = binary, .imms = &.{.{ .lit = 0 }} },
        .{ .name = "pointer plus shifted zext i32", .match = node(.ptr_add, null, &.{ any(0), node(.shl, .i64, &.{ .{ .node = .{ .op = .zext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } }, konst(2) }) }), .emit = .add_uxtw, .regs = binary, .imms = &.{.{ .cap = 2 }}, .fits = &.{.{ .capture = 2, .fit = .{ .bits = 64, .predicate = extendShift } }} },
        .{ .name = "pointer plus shifted sext i32", .match = node(.ptr_add, null, &.{ any(0), node(.shl, .i64, &.{ .{ .node = .{ .op = .sext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } }, konst(2) }) }), .emit = .add_sxtw, .regs = binary, .imms = &.{.{ .cap = 2 }}, .fits = &.{.{ .capture = 2, .fit = .{ .bits = 64, .predicate = extendShift } }} },
        .{ .name = "pointer plus scaled zext i32", .match = node(.ptr_add, null, &.{ any(0), node(.mul, .i64, &.{ .{ .node = .{ .op = .zext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } }, konst(2) }) }), .emit = .add_uxtw, .regs = binary, .imms = &.{.{ .map = .{ .capture = 2, .function = extendLog2 } }}, .fits = &.{.{ .capture = 2, .fit = .{ .bits = 64, .predicate = extendPow } }} },
        .{ .name = "pointer plus scaled sext i32", .match = node(.ptr_add, null, &.{ any(0), node(.mul, .i64, &.{ .{ .node = .{ .op = .sext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } }, konst(2) }) }), .emit = .add_sxtw, .regs = binary, .imms = &.{.{ .map = .{ .capture = 2, .function = extendLog2 } }}, .fits = &.{.{ .capture = 2, .fit = .{ .bits = 64, .predicate = extendPow } }} },
        .{ .name = "i64 add zext i32", .match = node(.add, .i64, &.{ any(0), .{ .node = .{ .op = .zext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } } }), .emit = .add_uxtw, .regs = binary, .imms = &.{.{ .lit = 0 }} },
        .{ .name = "i64 add sext i32", .match = node(.add, .i64, &.{ any(0), .{ .node = .{ .op = .sext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } } }), .emit = .add_sxtw, .regs = binary, .imms = &.{.{ .lit = 0 }} },
        .{ .name = "i64 sub zext i32", .match = node(.sub, .i64, &.{ any(0), .{ .node = .{ .op = .zext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } } }), .emit = .sub_uxtw, .regs = binary, .imms = &.{.{ .lit = 0 }} },
        .{ .name = "i64 sub sext i32", .match = node(.sub, .i64, &.{ any(0), .{ .node = .{ .op = .sext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } } }), .emit = .sub_sxtw, .regs = binary, .imms = &.{.{ .lit = 0 }} },
        .{ .name = "i64 add shifted zext i32", .match = node(.add, .i64, &.{ any(0), node(.shl, .i64, &.{ .{ .node = .{ .op = .zext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } }, konst(2) }) }), .emit = .add_uxtw, .regs = binary, .imms = &.{.{ .cap = 2 }}, .fits = &.{.{ .capture = 2, .fit = .{ .bits = 64, .predicate = extendShift } }} },
        .{ .name = "i64 add shifted sext i32", .match = node(.add, .i64, &.{ any(0), node(.shl, .i64, &.{ .{ .node = .{ .op = .sext, .ty = .i64, .of = &.{.i32}, .args = &.{any(1)} } }, konst(2) }) }), .emit = .add_sxtw, .regs = binary, .imms = &.{.{ .cap = 2 }}, .fits = &.{.{ .capture = 2, .fit = .{ .bits = 64, .predicate = extendShift } }} },
        .{ .name = "pointer plus offset", .match = node(.ptr_add, null, &.{ any(0), any(1) }), .emit = .alu_add, .regs = binary },
        .{ .name = "branch on bit", .match = node(.cond_br, null, &.{any(0)}), .emit = .cbnz, .regs = &.{.{ .cap = 0 }}, .flagged = .{ .capture = 0, .emit = .b_cond, .when = .ne } },
        .{ .name = "branch on inverted bit", .match = node(.cond_br, null, &.{node(.xor, .i1, &.{ any(0), konst(1) })}), .emit = .cbz, .regs = &.{.{ .cap = 0 }}, .fits = &.{exactly(1, 1)} },
        .{ .name = "select", .match = .{ .node = .{ .op = .select, .among = &gprs, .args = &.{ any(0), any(1), any(2) } } }, .emit = .select, .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } }, .flagged = .{ .capture = 0, .emit = .csel, .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 2 } } } },
        .{ .name = "select between floats", .match = .{ .node = .{ .op = .select, .among = &.{ .f32, .f64 }, .args = &.{ any(0), any(1), any(2) } } }, .emit = .fselect, .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } }, .flagged = .{ .capture = 0, .emit = .fcsel, .regs = &.{ .result, .{ .cap = 1 }, .{ .cap = 2 } } } },
        .{ .name = "bit to i32", .match = converts(.zext, .i32, &.{.i1}), .emit = .copy, .regs = unary },
        .{ .name = "bit to i64", .match = converts(.zext, .i64, &.{.i1}), .emit = .copy, .regs = unary },
        .{ .name = "i64 to i32", .match = converts(.trunc, .i32, &.{.i64}), .emit = .copy, .regs = unary },
        .{ .name = "to bit", .match = node(.trunc, .i1, &.{any(0)}), .emit = .ands_imm, .regs = unary, .imms = &.{.{ .lit = 1 }}, .zero = .result },
        .{ .name = "pointer to word", .match = node(.ptr_to_int, null, &.{any(0)}), .emit = .copy, .regs = unary },
        .{ .name = "word to pointer", .match = node(.int_to_ptr, null, &.{any(0)}), .emit = .copy, .regs = unary },
        .{ .name = "unsigned high product", .match = node(.umulh, .i64, &.{ any(0), any(1) }), .emit = .umulh, .regs = binary },
        .{ .name = "signed high product", .match = node(.smulh, .i64, &.{ any(0), any(1) }), .emit = .smulh, .regs = binary },
        .{ .name = "trap", .match = node(.trap, null, &.{}), .emit = .trap },
        .{ .name = "unreachable", .match = node(.@"unreachable", null, &.{}), .emit = .trap },
    };
    out = out ++ family(.i64, &.{ .i64, .ptr }, "", 64) ++ family(.i32, &.{.i32}, "32", 32);
    out = out ++ atomics(.i8, "8") ++ atomics(.i16, "16") ++ atomics(.i32, "32") ++ atomics(.i64, "") ++ &fences ++ prefetches();
    out = out ++ orderedAccess(.i8, "8") ++ orderedAccess(.i16, "16") ++ orderedAccess(.i32, "32") ++ orderedAccess(.i64, "64");
    out = out ++ &[_]Rule{
        .{ .name = "and of bits", .match = node(.@"and", .i1, &.{ any(0), any(1) }), .emit = .alu_ands, .regs = binary, .zero = .result },
        .{ .name = "xor of bit with 1", .match = node(.xor, .i1, &.{ any(0), konst(1) }), .emit = .eor_imm, .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{exactly(1, 1)} },
    };
    for ([_]struct { low.Op, []const u8, Op }{ .{ .@"or", "or", .alu_orr }, .{ .xor, "xor", .alu_eor } }) |a| out = out ++ &[_]Rule{
        .{ .name = a[1] ++ " of bits", .match = node(a[0], .i1, &.{ any(0), any(1) }), .emit = a[2], .regs = binary },
    };
    for ([_]struct { low.Type, i64 }{ .{ .i8, 7 }, .{ .i16, 15 }, .{ .i32, 31 } }) |n| for ([_]struct { low.Type, []const u8, i64 }{ .{ .i32, "32", 32 }, .{ .i64, "", 64 } }) |dst| {
        const ty = dst[0];
        if (n[0] == ty) continue;
        const S = Shift(dst[2]);
        const Z = ZextField(dst[2], n[1] + 1);
        out = out ++ &[_]Rule{
            .{ .name = @tagName(n[0]) ++ " to " ++ @tagName(ty) ++ ", zeros", .match = converts(.zext, ty, &.{n[0]}), .emit = .ubfm, .regs = unary, .imms = &.{ .{ .lit = 0 }, .{ .lit = n[1] } } },
            .{ .name = @tagName(n[0]) ++ " to " ++ @tagName(ty) ++ ", sign", .match = converts(.sext, ty, &.{n[0]}), .emit = .sbfm, .regs = unary, .imms = &.{ .{ .lit = 0 }, .{ .lit = n[1] } } },
            .{ .name = @tagName(ty) ++ " ubfiz from " ++ @tagName(n[0]), .match = node(.shl, ty, &.{ converts(.zext, ty, &.{n[0]}), konst(1) }), .emit = named("ubfm" ++ dst[1]), .regs = unary, .imms = &.{ .{ .map = .{ .capture = 1, .function = S.rotate } }, .{ .map = .{ .capture = 1, .function = Z.ubfizEnd } } }, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 64, .predicate = S.within } }} },
            .{ .name = @tagName(ty) ++ " ubfx from " ++ @tagName(n[0]), .match = node(.lshr, ty, &.{ converts(.zext, ty, &.{n[0]}), konst(1) }), .emit = named("ubfm" ++ dst[1]), .regs = unary, .imms = &.{ .{ .cap = 1 }, .{ .lit = n[1] } }, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 64, .predicate = Z.withinSrc } }} },
        };
    };
    for (narrow) |ty| out = out ++ &[_]Rule{
        .{ .name = "to " ++ @tagName(ty), .match = node(.trunc, ty, &.{any(0)}), .emit = .copy, .regs = unary },
    };
    for (overflows) |o| {
        const cond: select.Imm = .{ .lit = a64.condition(o.cond) };
        const paired_fo: []const select.Reg = if (o.extra_temp) &.{ .result, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } else binary;
        const single_fo: []const select.Reg = if (o.extra_temp) &.{ .{ .temp = g }, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } } else &.{ .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } };
        out = out ++ &[_]Rule{
            .{ .name = o.name ++ " with its overflow bit", .match = node(o.plain, .i64, &.{ any(0), any(1) }), .partner = node(o.flag, null, &.{ any(0), any(1) }), .emit = o.emit, .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .partner, .cond = cond }, .flag_only = .{ .emit = o.flag_only, .regs = paired_fo } },
            .{ .name = o.name ++ " overflow bit", .match = .{ .node = .{ .op = o.flag, .of = &.{.i64}, .args = &.{ any(0), any(1) } } }, .emit = o.emit, .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } }, .leaves = .{ .who = .result, .cond = cond }, .flag_only = .{ .emit = o.flag_only, .regs = single_fo } },
        };
    }
    for (accesses) |a| for (addresses(a)) |at| {
        const suffix = at.stem ++ a.name;
        for ([_]low.Type{ .i8, .i32, .i64, .ptr }) |ty| {
            if (a.bytes > ty.bytes() or (ty == .ptr and a.bytes != 8) or (ty == .i8 and a.bytes != 1)) continue;
            const extends: ?bool = if (a.bytes < ty.bytes()) false else null;
            if (a.bytes < ty.bytes() and a.bytes < 8) out = out ++ &[_]Rule{
                .{ .name = "load " ++ @tagName(ty) ++ " from " ++ a.name ++ " with its sign, " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = ty, .width = a.bytes, .sign = true, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(prefix(at) ++ "load" ++ at.stem ++ "sext_" ++ a.name), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = at.imms, .fits = at.fits },
            };
            out = out ++ &[_]Rule{
                .{ .name = "load " ++ @tagName(ty) ++ " from " ++ a.name ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = ty, .width = a.bytes, .sign = extends, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(prefix(at) ++ "load" ++ suffix), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = at.imms, .fits = at.fits },
            };
        }
        out = out ++ &[_]Rule{
            .{ .name = "clear " ++ a.name ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = a.bytes, .orders = &store_orders, .of = &(gprs ++ narrow), .args = &.{ konst(5), at.pat } } }, .emit = named(prefix(at) ++ "clear" ++ suffix), .regs = at.regs, .imms = at.imms, .fits = at.fits ++ &[_]select.Bound{exactly(5, 0)} },
            .{ .name = "store " ++ a.name ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = a.bytes, .orders = &store_orders, .of = &(gprs ++ narrow), .args = &.{ any(5), at.pat } } }, .emit = named(prefix(at) ++ "store" ++ suffix), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = at.imms, .fits = at.fits },
        };
    };
    for (floats) |f| out = out ++ floatFamily(f);
    for (lanes) |v| out = out ++ laneFamily(v);
    out = out ++ vectorFamily();
    for (int_lanes) |v| out = out ++ intLaneFamily(v);
    for ([_]struct { low.op.IntCond, []const u8 }{ .{ .eq, "eq" }, .{ .ne, "ne" } }) |c| out = out ++ &[_]Rule{
        .{ .name = "i64 branch on test mask " ++ c[1], .match = node(.cond_br, null, &.{select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), konst(1) }), konst(3) })}), .emit = named("tst_imm_" ++ c[1]), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }}, .fits = &.{ exactly(2, @backingInt(c[0])), exactly(3, 0) } },
        .{ .name = "i32 branch on test mask " ++ c[1], .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ any(0), konst(1) }), konst(3) })}), .emit = named("tst32_imm_" ++ c[1]), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .map = .{ .capture = 1, .function = low32 } }}, .fits = &.{ exactly(2, @backingInt(c[0])), .{ .capture = 1, .fit = .{ .bits = 64, .predicate = mask32 } }, exactly(3, 0) } },
    };
    const eq_or_ne: select.Bound = .{ .capture = 2, .fit = .{ .bits = 4, .signed = false, .predicate = isEqOrNe } };
    const signed_or_eq: select.Bound = .{ .capture = 2, .fit = .{ .bits = 4, .signed = false, .predicate = isSignedOrEq } };
    out = out ++ &[_]Rule{
        .{ .name = "i64 branch on test", .match = node(.cond_br, null, &.{select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), any(1) }), konst(3) })}), .emit = .tst_reg_jcc, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .cond = 2 }}, .fits = &.{ signed_or_eq, exactly(3, 0) } },
        .{ .name = "i32 branch on test", .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ any(0), any(1) }), konst(3) })}), .emit = .tst32_reg_jcc, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .cond = 2 }}, .fits = &.{ signed_or_eq, exactly(3, 0) } },
        .{ .name = "i64 test mask eq", .match = select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), konst(1) }), konst(3) }), .emit = .tst_imm_eq_set, .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{ exactly(2, @backingInt(low.op.IntCond.eq)), exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .lit = a64.condition(.eq) } }, .flag_only = .{ .emit = .tst_imm, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }} } },
        .{ .name = "i64 test mask ne", .match = select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), konst(1) }), konst(3) }), .emit = .tst_imm_ne_set, .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{ exactly(2, @backingInt(low.op.IntCond.ne)), exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .lit = a64.condition(.ne) } }, .flag_only = .{ .emit = .tst_imm, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }} } },
        .{ .name = "i32 test mask", .match = select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ any(0), konst(1) }), konst(3) }), .emit = .tst32_imm_set, .regs = unary, .imms = &.{ .{ .inverse = 2 }, .{ .map = .{ .capture = 1, .function = low32 } } }, .fits = &.{ eq_or_ne, .{ .capture = 1, .fit = .{ .bits = 64, .predicate = mask32 } }, exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = .tst32_imm, .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .map = .{ .capture = 1, .function = low32 } }} } },
        .{ .name = "i64 test", .match = select.icmp(2, &.{ .i64, .ptr }, &.{ node(.@"and", .i64, &.{ any(0), any(1) }), konst(3) }), .emit = .tst_reg_set, .regs = binary, .imms = &.{.{ .inverse = 2 }}, .fits = &.{ signed_or_eq, exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = .tst_reg, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } } } },
        .{ .name = "i32 test", .match = select.icmp(2, &.{.i32}, &.{ node(.@"and", .i32, &.{ any(0), any(1) }), konst(3) }), .emit = .tst32_reg_set, .regs = binary, .imms = &.{.{ .inverse = 2 }}, .fits = &.{ signed_or_eq, exactly(3, 0) }, .leaves = .{ .who = .result, .cond = .{ .cond = 2 } }, .flag_only = .{ .emit = .tst32_reg, .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } } } },
    };
    for ([_]struct { low.op.IntCond, []const u8, Op }{ .{ .eq, "eq", .cbz32 }, .{ .ne, "ne", .cbnz32 } }) |c| out = out ++ &[_]Rule{
        .{ .name = "i32 branch on zero i8 " ++ c[1], .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ converts(.zext, .i32, &.{.i8}), konst(3) })}), .emit = named("tst32_imm_" ++ c[1]), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .lit = 0xff }}, .fits = &.{ exactly(2, @backingInt(c[0])), exactly(3, 0) } },
        .{ .name = "i64 branch on zero i8 " ++ c[1], .match = node(.cond_br, null, &.{select.icmp(2, &.{.i64}, &.{ converts(.zext, .i64, &.{.i8}), konst(3) })}), .emit = named("tst32_imm_" ++ c[1]), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .lit = 0xff }}, .fits = &.{ exactly(2, @backingInt(c[0])), exactly(3, 0) } },
        .{ .name = "i32 branch on zero i16 " ++ c[1], .match = node(.cond_br, null, &.{select.icmp(2, &.{.i32}, &.{ converts(.zext, .i32, &.{.i16}), konst(3) })}), .emit = named("tst32_imm_" ++ c[1]), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .lit = 0xffff }}, .fits = &.{ exactly(2, @backingInt(c[0])), exactly(3, 0) } },
        .{ .name = "i64 branch on zero i16 " ++ c[1], .match = node(.cond_br, null, &.{select.icmp(2, &.{.i64}, &.{ converts(.zext, .i64, &.{.i16}), konst(3) })}), .emit = named("tst32_imm_" ++ c[1]), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .lit = 0xffff }}, .fits = &.{ exactly(2, @backingInt(c[0])), exactly(3, 0) } },
        .{ .name = "i64 branch on zero i32 " ++ c[1], .match = node(.cond_br, null, &.{select.icmp(2, &.{.i64}, &.{ converts(.zext, .i64, &.{.i32}), konst(3) })}), .emit = c[2], .regs = &.{.{ .cap = 0 }}, .fits = &.{ exactly(2, @backingInt(c[0])), exactly(3, 0) } },
    };
    break :blk out;
};

pub const legal_pairs = low.legal.pairs(row);
pub const pending = select.uncovered(Ops, rules, row);

comptime {
    @setEvalBranchQuota(2_000_000);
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
