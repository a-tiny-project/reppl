const std = @import("std");
pub const rv64 = @import("rv64.zig");
const ops = @import("rv64_ops.zig");

const low = @import("low");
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

pub const Op = rv64.Op;
pub const pack = rv64.pack;
pub const target = &rv64.target;

const Rule = select.Rule(Op);

const outer = @This();

pub const Ops = struct {
    pub const Op = rv64.Op;

    pub fn pack(op: rv64.Op, values: []const i64) i64 {
        return switch (op) {
            .faddr, .incoming_addr, .mov_i64, .fconst_f32, .fconst_f64, .amo8, .amo8_ord, .amo16, .amo16_ord => values[0],
            else => rv64.pack(op, values),
        };
    }

    pub fn params(comptime op: rv64.Op) []const select.Fit {
        comptime {
            return switch (op) {
                .faddr, .incoming_addr => &.{.{ .bits = 31 }},
                .mov_i64, .fconst_f32, .fconst_f64 => &.{.{ .bits = 64, .signed = true }},
                .amo8, .amo8_ord, .amo16, .amo16_ord => &.{.{ .bits = 4 }},
                else => blk: {
                    const widths = ops.params(op);
                    var out: [widths.len]select.Fit = undefined;
                    for (widths, &out) |p, *fit| fit.* = .{
                        .bits = @min(64, @as(u8, p.bits) + p.scale),
                        .signed = p.signed,
                        .multiple = @as(u8, 1) << @intCast(p.scale),
                        .predicate = p.predicate,
                    };
                    const final = out;
                    break :blk &final;
                },
            };
        }
    }

    pub fn zero(comptime op: rv64.Op) ?ops.Described {
        return ops.zero(op);
    }

    pub fn flags(op: rv64.Op) mcfg.function.Flags {
        return if (op == .copy) .none else rv64.describe(op).flags;
    }

    pub fn operandCount(comptime op: rv64.Op) usize {
        comptime {
            if (op == .copy) return 2;
            return rv64.describe(op).operands.len;
        }
    }

    pub fn class(t: low.Type) ?u8 {
        return switch (t) {
            .i1, .i8, .i16, .i32, .i64, .ptr => rv64.gpr,
            .f32, .f64 => rv64.fpr,
            else => null,
        };
    }

    pub fn condition(cond: low.op.IntCond) i64 {
        return @backingInt(cond);
    }

    fn classesAgree(b: *Builder, op: rv64.Op, vregs: []const u32) bool {
        for (rv64.describe(op).operands, vregs) |slot_, v| if (slot_.class != b.vreg_classes.items[v]) return false;
        return true;
    }

    pub fn inst(b: *Builder, block: u32, op: rv64.Op, vregs: []const u32, imm: i64) select.Error!void {
        if (op == .copy) {
            if (b.vreg_classes.items[vregs[0]] != b.vreg_classes.items[vregs[1]]) return error.Unsupported;
            return b.inst(block, .{
                .opcode = @backingInt(rv64.Op.copy),
                .copy = true,
                .operands = &.{ mcfg.Operand.def(vregs[0]), mcfg.Operand.useAny(vregs[1]) },
            });
        }
        if (!classesAgree(b, op, vregs)) return error.Unsupported;
        return rv64.inst(b, block, op, vregs, imm);
    }

    pub fn terminate(b: *Builder, block: u32, op: rv64.Op, vregs: []const u32, imm: i64, succs: []const Succ) select.Error!void {
        if (!classesAgree(b, op, vregs)) return error.Unsupported;
        return rv64.terminate(b, block, op, vregs, imm, succs);
    }

    pub fn jump(b: *Builder, block: u32, succ: Succ) select.Error!void {
        return rv64.terminate(b, block, .jump, &.{}, 0, &.{succ});
    }
};

pub fn Binding(comptime platform: *const low.abi.Target) type {
    const hooks = @import("convention.zig").Hooks(rv64.Machine(platform));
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
        pub const inst = Ops.inst;
        pub const terminate = Ops.terminate;
        pub const jump = Ops.jump;
        pub const State = hooks.State;
        pub const begin = hooks.begin;
        pub const entry = hooks.entry;
        pub const ret = hooks.ret;
        pub const call = hooks.call;
        pub const intrinsic = hooks.intrinsic;
        pub const tailCall = hooks.tailCall;
    };
}

pub fn For(comptime platform: *const low.abi.Target) type {
    return struct {
        pub const abi_target = platform;
        pub const row = outer.row;
        pub const rules = outer.rules;
        pub const legal_pairs = outer.legal_pairs;
        pub const pending = outer.pending;
        pub const Selector = select.Selector(Binding(platform), outer.rules);

        pub fn compile(gpa: std.mem.Allocator, m: *const low.Module, f: *const low.Function, refusal: *?select.Refusal) select.Error!mcfg.Function {
            return Selector.run(gpa, m, f, target, refusal);
        }
    };
}

pub const linux = For(&low.abi.riscv64.linux);

const g = rv64.gpr;
const gprs = [_]low.Type{ .i1, .i32, .i64, .ptr };
const narrow = [_]low.Type{ .i8, .i16 };
const load_orders = [_]low.op.Ordering{ .plain, .relaxed };
const store_orders = load_orders;
const relaxed = load_orders;
const ordered = [_]low.op.Ordering{ .acquire, .release, .acq_rel, .seq_cst };

pub const row = low.legal.riscv64_gc;

const unary = &[_]select.Reg{ .result, .{ .cap = 0 } };
const binary = &[_]select.Reg{ .result, .{ .cap = 0 }, .{ .cap = 1 } };

fn named(comptime name: []const u8) Op {
    return @field(Op, name);
}

fn converts(comptime op: low.Op, comptime ty: low.Type, comptime of: []const low.Type) Pat {
    return .{ .node = .{ .op = op, .ty = ty, .of = of, .args = &.{any(0)} } };
}

fn fitsSimm12(value: i64) bool {
    return value >= -2048 and value <= 2047;
}

fn fitsNegSimm12(value: i64) bool {
    return value >= -2047 and value <= 2048;
}

fn negated(value: i64) i64 {
    return -value;
}

fn sext32(value: i64) i64 {
    const low32: i32 = @bitCast(@as(u32, @truncate(@as(u64, @bitCast(value)))));
    return low32;
}

fn mask32FitsSimm12(value: i64) bool {
    return fitsSimm12(sext32(value));
}

const simm12: select.Fit = .{ .bits = 64, .signed = true, .predicate = fitsSimm12 };
const neg_simm12: select.Fit = .{ .bits = 64, .signed = true, .predicate = fitsNegSimm12 };

fn Shift(comptime bits: i64) type {
    return struct {
        fn within(value: i64) bool {
            return value >= 0 and value < bits;
        }
    };
}

fn guard(comptime op: low.Op) ?bool {
    return if (row.guarded(op)) true else null;
}

const int_conds = [_]struct { low.op.IntCond, []const u8 }{
    .{ .eq, "eq" },
    .{ .ne, "ne" },
    .{ .slt, "slt" },
    .{ .sle, "sle" },
    .{ .sgt, "sgt" },
    .{ .sge, "sge" },
    .{ .ult, "ult" },
    .{ .ule, "ule" },
    .{ .ugt, "ugt" },
    .{ .uge, "uge" },
};

fn intFamily(comptime ty: low.Type, comptime of: []const low.Type, comptime x: []const u8, comptime bits: i64) []const Rule {
    comptime {
        const label = @tagName(ty) ++ " ";
        const S = Shift(bits);
        const amount: select.Bound = .{ .capture = 1, .fit = .{ .bits = 64, .predicate = S.within } };
        const w_suffix = if (bits == 32) "32" else "64";
        var out: []const Rule = &.{
            .{ .name = label ++ "add constant", .match = node(.add, ty, &.{ any(0), konst(1) }), .emit = named("add" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{.{ .capture = 1, .fit = simm12 }} },
            .{ .name = label ++ "sub constant", .match = node(.sub, ty, &.{ any(0), konst(1) }), .emit = named("add" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .map = .{ .capture = 1, .function = negated } }}, .fits = &.{.{ .capture = 1, .fit = neg_simm12 }} },
            .{ .name = label ++ "add", .match = node(.add, ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_add"), .regs = binary },
            .{ .name = label ++ "negation", .match = node(.sub, ty, &.{ konst(1), any(0) }), .emit = named("neg" ++ x), .regs = unary, .fits = &.{exactly(1, 0)} },
            .{ .name = label ++ "sub", .match = node(.sub, ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_sub"), .regs = binary },
            .{ .name = label ++ "mul", .match = node(.mul, ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_mul"), .regs = binary },
            .{ .name = label ++ "complement", .match = node(.xor, ty, &.{ any(0), konst(1) }), .emit = .not, .regs = unary, .fits = &.{exactly(1, if (bits == 32) 0xffff_ffff else -1)} },
            .{ .name = label ++ "and constant", .match = node(.@"and", ty, &.{ any(0), konst(1) }), .emit = .and_imm, .regs = unary, .imms = &.{if (bits == 32) .{ .map = .{ .capture = 1, .function = sext32 } } else .{ .cap = 1 }}, .fits = &.{.{ .capture = 1, .fit = if (bits == 32) .{ .bits = 64, .signed = true, .predicate = mask32FitsSimm12 } else simm12 }} },
            .{ .name = label ++ "or constant", .match = node(.@"or", ty, &.{ any(0), konst(1) }), .emit = .or_imm, .regs = unary, .imms = &.{if (bits == 32) .{ .map = .{ .capture = 1, .function = sext32 } } else .{ .cap = 1 }}, .fits = &.{.{ .capture = 1, .fit = if (bits == 32) .{ .bits = 64, .signed = true, .predicate = mask32FitsSimm12 } else simm12 }} },
            .{ .name = label ++ "xor constant", .match = node(.xor, ty, &.{ any(0), konst(1) }), .emit = .xor_imm, .regs = unary, .imms = &.{if (bits == 32) .{ .map = .{ .capture = 1, .function = sext32 } } else .{ .cap = 1 }}, .fits = &.{.{ .capture = 1, .fit = if (bits == 32) .{ .bits = 64, .signed = true, .predicate = mask32FitsSimm12 } else simm12 }} },
            .{ .name = label ++ "and", .match = node(.@"and", ty, &.{ any(0), any(1) }), .emit = .alu_and, .regs = binary },
            .{ .name = label ++ "or", .match = node(.@"or", ty, &.{ any(0), any(1) }), .emit = .alu_or, .regs = binary },
            .{ .name = label ++ "xor", .match = node(.xor, ty, &.{ any(0), any(1) }), .emit = .alu_xor, .regs = binary },
            .{ .name = label ++ "shl by constant", .match = node(.shl, ty, &.{ any(0), konst(1) }), .emit = named("sll" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{amount} },
            .{ .name = label ++ "lshr by constant", .match = node(.lshr, ty, &.{ any(0), konst(1) }), .emit = named("srl" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{amount} },
            .{ .name = label ++ "ashr by constant", .match = node(.ashr, ty, &.{ any(0), konst(1) }), .emit = named("sra" ++ x ++ "_imm"), .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{amount} },
            .{ .name = label ++ "shl", .match = node(.shl, ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_sll"), .regs = binary },
            .{ .name = label ++ "lshr", .match = node(.lshr, ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_srl"), .regs = binary },
            .{ .name = label ++ "ashr", .match = node(.ashr, ty, &.{ any(0), any(1) }), .emit = named("alu" ++ x ++ "_sra"), .regs = binary },
            .{ .name = label ++ "rotate right", .match = node(.rotr, ty, &.{ any(0), any(1) }), .emit = named("rotr" ++ w_suffix), .regs = binary },
            .{ .name = label ++ "signed quotient", .match = .{ .node = .{ .op = .sdiv, .ty = ty, .guarded = guard(.sdiv), .args = &.{ any(0), any(1) } } }, .emit = named("sdiv" ++ x), .regs = binary },
            .{ .name = label ++ "unsigned quotient", .match = .{ .node = .{ .op = .udiv, .ty = ty, .guarded = guard(.udiv), .args = &.{ any(0), any(1) } } }, .emit = named("udiv" ++ x), .regs = binary },
            .{ .name = label ++ "signed remainder", .match = .{ .node = .{ .op = .srem, .ty = ty, .guarded = guard(.srem), .args = &.{ any(0), any(1) } } }, .emit = named("srem" ++ x), .regs = binary },
            .{ .name = label ++ "unsigned remainder", .match = .{ .node = .{ .op = .urem, .ty = ty, .guarded = guard(.urem), .args = &.{ any(0), any(1) } } }, .emit = named("urem" ++ x), .regs = binary },
            .{ .name = label ++ "leading zeros", .match = node(.clz, ty, &.{any(0)}), .emit = named("clz" ++ w_suffix), .regs = unary },
            .{ .name = label ++ "trailing zeros", .match = node(.ctz, ty, &.{any(0)}), .emit = named("ctz" ++ w_suffix), .regs = unary },
            .{ .name = label ++ "population count", .match = node(.popcnt, ty, &.{any(0)}), .emit = named("popcnt" ++ w_suffix), .regs = unary },
            .{ .name = label ++ "byte swap", .match = node(.bswap, ty, &.{any(0)}), .emit = named("bswap" ++ w_suffix), .regs = &.{ .result, .{ .temp = g }, .{ .cap = 0 } } },
            .{ .name = label ++ "add with carry", .match = node(.add, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .uaddo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_uadd" ++ w_suffix), .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } } },
            .{ .name = label ++ "carry of add", .match = .{ .node = .{ .op = .uaddo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_uadd" ++ w_suffix), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } } },
            .{ .name = label ++ "sub with borrow", .match = node(.sub, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .usubo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_usub" ++ w_suffix), .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } } },
            .{ .name = label ++ "borrow of sub", .match = .{ .node = .{ .op = .usubo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_usub" ++ w_suffix), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } } },
            .{ .name = label ++ "add with overflow", .match = node(.add, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .saddo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_sadd" ++ w_suffix), .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } } },
            .{ .name = label ++ "overflow of add", .match = .{ .node = .{ .op = .saddo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_sadd" ++ w_suffix), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } } },
            .{ .name = label ++ "sub with overflow", .match = node(.sub, ty, &.{ any(0), any(1) }), .partner = .{ .node = .{ .op = .ssubo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_ssub" ++ w_suffix), .regs = &.{ .result, .partner, .{ .cap = 0 }, .{ .cap = 1 } } },
            .{ .name = label ++ "overflow of sub", .match = .{ .node = .{ .op = .ssubo, .of = of, .args = &.{ any(0), any(1) } } }, .emit = named("flagged_ssub" ++ w_suffix), .regs = &.{ .{ .temp = g }, .result, .{ .cap = 0 }, .{ .cap = 1 } } },
        };
        for (int_conds) |c| {
            const exact = &[_]select.Bound{exactly(2, @backingInt(c[0]))};
            out = out ++ &[_]Rule{
                .{ .name = label ++ "compare " ++ c[1], .match = select.icmp(2, of, &.{ any(0), any(1) }), .emit = named("cmp_" ++ c[1]), .regs = binary, .fits = exact },
                .{ .name = label ++ "branch " ++ c[1], .match = node(.cond_br, null, &.{select.icmp(2, of, &.{ any(0), any(1) })}), .emit = named("br_" ++ c[1]), .regs = &.{ .{ .cap = 0 }, .{ .cap = 1 } }, .fits = exact },
            };
        }
        return out;
    }
}

const Access = struct { bytes: u8, name: []const u8 };

const accesses = [_]Access{
    .{ .bytes = 1, .name = "1" },
    .{ .bytes = 2, .name = "2" },
    .{ .bytes = 4, .name = "4" },
    .{ .bytes = 8, .name = "8" },
};

const Address = struct { name: []const u8, pat: Pat, regs: []const select.Reg, imms: []const select.Imm, fits: []const select.Bound };

fn addresses() []const Address {
    return &.{
        .{ .name = "frame", .pat = slot(0), .regs = &.{}, .imms = &.{.{ .cap = 0 }}, .fits = &.{} },
        .{ .name = "frame displaced", .pat = node(.ptr_add, null, &.{ slot(0), konst(1) }), .regs = &.{}, .imms = &.{.{ .sum = .{ 0, 1 } }}, .fits = &.{.{ .capture = 1, .fit = .{ .bits = 31 } }} },
        .{ .name = "pointer", .pat = any(0), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .lit = 0 }}, .fits = &.{} },
        .{ .name = "pointer displaced", .pat = node(.ptr_add, null, &.{ any(0), konst(1) }), .regs = &.{.{ .cap = 0 }}, .imms = &.{.{ .cap = 1 }}, .fits = &.{.{ .capture = 1, .fit = simm12 }} },
    };
}

fn prefix(comptime at: Address) []const u8 {
    return if (std.mem.startsWith(u8, at.name, "frame")) "f" else "m";
}

const FloatInfo = struct { ty: low.Type, name: []const u8, bytes: u8, int: low.Type, other: low.Type };

const floats = [_]FloatInfo{
    .{ .ty = .f32, .name = "f32", .bytes = 4, .int = .i32, .other = .f64 },
    .{ .ty = .f64, .name = "f64", .bytes = 8, .int = .i64, .other = .f32 },
};

const float_conds = [_]struct { low.op.FloatCond, []const u8 }{
    .{ .oeq, "oeq" },
    .{ .one, "one" },
    .{ .olt, "olt" },
    .{ .ole, "ole" },
    .{ .ogt, "ogt" },
    .{ .oge, "oge" },
    .{ .ord, "ord" },
    .{ .uno, "uno" },
    .{ .ueq, "ueq" },
    .{ .une, "une" },
    .{ .ult, "ult" },
    .{ .ule, "ule" },
    .{ .ugt, "ugt" },
    .{ .uge, "uge" },
};

fn floatFamily(comptime f: FloatInfo) []const Rule {
    comptime {
        const n = f.name;
        const label = n ++ " ";
        var out: []const Rule = &.{
            .{ .name = label ++ "constant", .match = select.valued(.fconst, f.ty, 0), .emit = named("fconst_" ++ n), .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
            .{ .name = label ++ "add", .match = node(.fadd, f.ty, &.{ any(0), any(1) }), .emit = named("fadd_" ++ n), .regs = binary },
            .{ .name = label ++ "sub", .match = node(.fsub, f.ty, &.{ any(0), any(1) }), .emit = named("fsub_" ++ n), .regs = binary },
            .{ .name = label ++ "mul", .match = node(.fmul, f.ty, &.{ any(0), any(1) }), .emit = named("fmul_" ++ n), .regs = binary },
            .{ .name = label ++ "div", .match = node(.fdiv, f.ty, &.{ any(0), any(1) }), .emit = named("fdiv_" ++ n), .regs = binary },
            .{ .name = label ++ "fma", .match = node(.fma, f.ty, &.{ any(0), any(1), any(2) }), .emit = named("fma_" ++ n), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
            .{ .name = label ++ "sqrt", .match = node(.fsqrt, f.ty, &.{any(0)}), .emit = named("fsqrt_" ++ n), .regs = unary },
            .{ .name = label ++ "neg", .match = node(.fneg, f.ty, &.{any(0)}), .emit = named("fneg_" ++ n), .regs = unary },
            .{ .name = label ++ "abs", .match = node(.fabs, f.ty, &.{any(0)}), .emit = named("fabs_" ++ n), .regs = unary },
            .{ .name = label ++ "copysign", .match = node(.fcopysign, f.ty, &.{ any(0), any(1) }), .emit = named("fcopysign_" ++ n), .regs = binary },
            .{ .name = label ++ "floor", .match = node(.ffloor, f.ty, &.{any(0)}), .emit = named("ffloor_" ++ n), .regs = unary },
            .{ .name = label ++ "ceil", .match = node(.fceil, f.ty, &.{any(0)}), .emit = named("fceil_" ++ n), .regs = unary },
            .{ .name = label ++ "trunc", .match = node(.ftrunc, f.ty, &.{any(0)}), .emit = named("ftrunc_" ++ n), .regs = unary },
            .{ .name = label ++ "nearest", .match = node(.fnearest, f.ty, &.{any(0)}), .emit = named("fnearest_" ++ n), .regs = unary },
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
        for (float_conds) |c| {
            out = out ++ &[_]Rule{
                .{ .name = label ++ "compare " ++ c[1], .match = select.fcmp(2, &.{f.ty}, &.{ any(0), any(1) }), .emit = named("fcmp_" ++ c[1] ++ "_" ++ n), .regs = binary, .fits = &.{exactly(2, @backingInt(c[0]))} },
            };
        }
        for (addresses()) |at| out = out ++ &[_]Rule{
            .{ .name = "load " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = f.ty, .width = f.bytes, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(prefix(at) ++ "load_" ++ n), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = at.imms, .fits = at.fits },
            .{ .name = "store " ++ n ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = f.bytes, .orders = &store_orders, .of = &.{f.ty}, .args = &.{ any(5), at.pat } } }, .emit = named(prefix(at) ++ "store_" ++ n), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = at.imms, .fits = at.fits },
        };
        return out;
    }
}

fn atomics() []const Rule {
    comptime {
        var out: []const Rule = &.{};
        const word_rmws = [_]struct { low.op.Rmw, []const u8 }{
            .{ .xchg, "xchg" },
            .{ .add, "add" },
            .{ .@"and", "and" },
            .{ .@"or", "or" },
            .{ .xor, "xor" },
            .{ .smin, "smin" },
            .{ .smax, "smax" },
            .{ .umin, "umin" },
            .{ .umax, "umax" },
        };
        for ([_]struct { []const low.op.Ordering, []const u8 }{ .{ &relaxed, "" }, .{ &ordered, "_ord" } }) |o| {
            for (word_rmws) |k| {
                out = out ++ &[_]Rule{
                    .{ .name = "i32 atomic " ++ k[1] ++ o[1], .match = .{ .node = .{ .op = .atomic_rmw, .ty = .i32, .rmw = &.{k[0]}, .orders = o[0], .args = &.{ any(0), any(1) } } }, .emit = named("amo32_" ++ k[1] ++ o[1]), .regs = binary },
                    .{ .name = "i64 atomic " ++ k[1] ++ o[1], .match = .{ .node = .{ .op = .atomic_rmw, .ty = .i64, .rmw = &.{k[0]}, .orders = o[0], .args = &.{ any(0), any(1) } } }, .emit = named("amo64_" ++ k[1] ++ o[1]), .regs = binary },
                    .{ .name = "i8 atomic " ++ k[1] ++ o[1], .match = .{ .node = .{ .op = .atomic_rmw, .ty = .i8, .rmw = &.{k[0]}, .orders = o[0], .args = &.{ any(0), any(1) } } }, .emit = named("amo8" ++ o[1]), .regs = &.{ .result, .{ .temp = g }, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .lit = @backingInt(k[0]) }} },
                    .{ .name = "i16 atomic " ++ k[1] ++ o[1], .match = .{ .node = .{ .op = .atomic_rmw, .ty = .i16, .rmw = &.{k[0]}, .orders = o[0], .args = &.{ any(0), any(1) } } }, .emit = named("amo16" ++ o[1]), .regs = &.{ .result, .{ .temp = g }, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 } }, .imms = &.{.{ .lit = @backingInt(k[0]) }} },
                };
            }
            out = out ++ &[_]Rule{
                .{ .name = "i32 cmpxchg" ++ o[1], .match = .{ .node = .{ .op = .cmpxchg, .ty = .i32, .orders = o[0], .args = &.{ any(0), any(1), any(2) } } }, .emit = named("cas32" ++ o[1]), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
                .{ .name = "i64 cmpxchg" ++ o[1], .match = .{ .node = .{ .op = .cmpxchg, .ty = .i64, .orders = o[0], .args = &.{ any(0), any(1), any(2) } } }, .emit = named("cas64" ++ o[1]), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
                .{ .name = "ptr cmpxchg" ++ o[1], .match = .{ .node = .{ .op = .cmpxchg, .ty = .ptr, .orders = o[0], .args = &.{ any(0), any(1), any(2) } } }, .emit = named("cas64" ++ o[1]), .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
                .{ .name = "i8 cmpxchg" ++ o[1], .match = .{ .node = .{ .op = .cmpxchg, .ty = .i8, .orders = o[0], .args = &.{ any(0), any(1), any(2) } } }, .emit = named("cas8" ++ o[1]), .regs = &.{ .result, .{ .temp = g }, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
                .{ .name = "i16 cmpxchg" ++ o[1], .match = .{ .node = .{ .op = .cmpxchg, .ty = .i16, .orders = o[0], .args = &.{ any(0), any(1), any(2) } } }, .emit = named("cas16" ++ o[1]), .regs = &.{ .result, .{ .temp = g }, .{ .temp = g }, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
            };
        }
        return out;
    }
}

fn orderedAccess(comptime ty: low.Type, comptime size_name: []const u8) []const Rule {
    comptime {
        const bytes = ty.bytes();
        var out: []const Rule = &.{
            .{ .name = "store " ++ size_name ++ " ordered", .match = .{ .node = .{ .op = .store, .width = bytes, .orders = &ordered, .of = &(gprs ++ narrow), .args = &.{ any(5), any(0) } } }, .emit = named("store_ord_" ++ size_name), .regs = &.{ .{ .cap = 5 }, .{ .cap = 0 } } },
        };
        for ([_]low.Type{ .i8, .i16, .i32, .i64, .ptr }) |to| {
            if (to.bytes() < bytes or (to == .ptr and bytes != 8) or (to.bytes() < 4 and to != ty)) continue;
            const use_signed = (to == .i32 and bytes == 4);
            const load_name = if (use_signed) "loads_ord_" ++ size_name else "load_ord_" ++ size_name;
            out = out ++ &[_]Rule{
                .{ .name = "load " ++ @tagName(to) ++ " from " ++ size_name ++ " ordered", .match = .{ .node = .{ .op = .load, .ty = to, .width = bytes, .sign = if (to.bytes() > bytes) false else null, .orders = &ordered, .args = &.{any(0)} } }, .emit = named(load_name), .regs = &.{ .result, .{ .cap = 0 } } },
            };
        }
        return out;
    }
}

const fences = [_]Rule{
    .{ .name = "acquire fence", .match = .{ .node = .{ .op = .fence, .orders = &.{.acquire} } }, .emit = .fence_acquire },
    .{ .name = "release fence", .match = .{ .node = .{ .op = .fence, .orders = &.{.release} } }, .emit = .fence_release },
    .{ .name = "full fence", .match = .{ .node = .{ .op = .fence, .orders = &.{ .acq_rel, .seq_cst } } }, .emit = .fence_full },
};

pub const rules: []const Rule = blk: {
    @setEvalBranchQuota(2_000_000);
    var out: []const Rule = &.{
        .{ .name = "i32 constant", .match = select.valued(.iconst, .i32, 0), .emit = .mov_i64, .regs = &.{.result}, .imms = &.{.{ .map = .{ .capture = 0, .function = sext32 } }} },
        .{ .name = "constant", .match = select.valued(.iconst, null, 0), .emit = .mov_i64, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "slot address", .match = select.valued(.slot_addr, null, 0), .emit = .faddr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "frame record address", .match = .{ .node = .{ .op = .frame_addr } }, .emit = .incoming_addr, .regs = &.{.result}, .imms = &.{.{ .lit = 0 }} },
        .{ .name = "imported symbol address", .match = .{ .node = .{ .op = .symbol_addr, .value = 0, .defined = false } }, .emit = .got_addr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "defined symbol address", .match = .{ .node = .{ .op = .symbol_addr, .value = 0, .defined = true } }, .emit = .global_addr, .regs = &.{.result}, .imms = &.{.{ .cap = 0 }} },
        .{ .name = "pointer plus constant", .match = node(.ptr_add, null, &.{ any(0), konst(1) }), .emit = .add_imm, .regs = unary, .imms = &.{.{ .cap = 1 }}, .fits = &.{.{ .capture = 1, .fit = simm12 }} },
        .{ .name = "pointer plus offset", .match = node(.ptr_add, null, &.{ any(0), any(1) }), .emit = .alu_add, .regs = binary },
        .{ .name = "branch on bit", .match = node(.cond_br, null, &.{any(0)}), .emit = .br_nz, .regs = &.{.{ .cap = 0 }} },
        .{ .name = "select", .match = .{ .node = .{ .op = .select, .among = &gprs, .args = &.{ any(0), any(1), any(2) } } }, .emit = .select, .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
        .{ .name = "select between floats", .match = .{ .node = .{ .op = .select, .among = &.{ .f32, .f64 }, .args = &.{ any(0), any(1), any(2) } } }, .emit = .fselect, .regs = &.{ .result, .{ .cap = 0 }, .{ .cap = 1 }, .{ .cap = 2 } } },
        .{ .name = "bit to i32", .match = converts(.zext, .i32, &.{.i1}), .emit = .copy, .regs = unary },
        .{ .name = "bit to i64", .match = converts(.zext, .i64, &.{.i1}), .emit = .copy, .regs = unary },
        .{ .name = "i64 to i32", .match = converts(.trunc, .i32, &.{.i64}), .emit = .sext_w, .regs = unary },
        .{ .name = "to bit", .match = node(.trunc, .i1, &.{any(0)}), .emit = .and_imm, .regs = unary, .imms = &.{.{ .lit = 1 }} },
        .{ .name = "pointer to word", .match = node(.ptr_to_int, null, &.{any(0)}), .emit = .copy, .regs = unary },
        .{ .name = "word to pointer", .match = node(.int_to_ptr, null, &.{any(0)}), .emit = .copy, .regs = unary },
        .{ .name = "unsigned high product", .match = node(.umulh, .i64, &.{ any(0), any(1) }), .emit = .umulh, .regs = binary },
        .{ .name = "signed high product", .match = node(.smulh, .i64, &.{ any(0), any(1) }), .emit = .smulh, .regs = binary },
        .{ .name = "trap", .match = node(.trap, null, &.{}), .emit = .trap },
        .{ .name = "unreachable", .match = node(.@"unreachable", null, &.{}), .emit = .trap },
        .{ .name = "and of bits", .match = node(.@"and", .i1, &.{ any(0), any(1) }), .emit = .alu_and, .regs = binary },
        .{ .name = "or of bits", .match = node(.@"or", .i1, &.{ any(0), any(1) }), .emit = .alu_or, .regs = binary },
        .{ .name = "xor of bits", .match = node(.xor, .i1, &.{ any(0), any(1) }), .emit = .alu_xor, .regs = binary },
        .{ .name = "i8 to i32 zero", .match = converts(.zext, .i32, &.{.i8}), .emit = .zext_i8, .regs = unary },
        .{ .name = "i8 to i64 zero", .match = converts(.zext, .i64, &.{.i8}), .emit = .zext_i8, .regs = unary },
        .{ .name = "i16 to i32 zero", .match = converts(.zext, .i32, &.{.i16}), .emit = .zext_i16, .regs = unary },
        .{ .name = "i16 to i64 zero", .match = converts(.zext, .i64, &.{.i16}), .emit = .zext_i16, .regs = unary },
        .{ .name = "i32 to i64 zero", .match = converts(.zext, .i64, &.{.i32}), .emit = .zext_i32, .regs = unary },
        .{ .name = "i8 to i32 sign", .match = converts(.sext, .i32, &.{.i8}), .emit = .sext_i8, .regs = unary },
        .{ .name = "i8 to i64 sign", .match = converts(.sext, .i64, &.{.i8}), .emit = .sext_i8, .regs = unary },
        .{ .name = "i16 to i32 sign", .match = converts(.sext, .i32, &.{.i16}), .emit = .sext_i16, .regs = unary },
        .{ .name = "i16 to i64 sign", .match = converts(.sext, .i64, &.{.i16}), .emit = .sext_i16, .regs = unary },
        .{ .name = "i32 to i64 sign", .match = converts(.sext, .i64, &.{.i32}), .emit = .sext_w, .regs = unary },
        .{ .name = "to i8", .match = node(.trunc, .i8, &.{any(0)}), .emit = .copy, .regs = unary },
        .{ .name = "to i16", .match = node(.trunc, .i16, &.{any(0)}), .emit = .copy, .regs = unary },
    };
    out = out ++ intFamily(.i64, &.{ .i64, .ptr }, "", 64) ++ intFamily(.i32, &.{.i32}, "32", 32);
    out = out ++ atomics() ++ &fences;
    out = out ++ orderedAccess(.i8, "1") ++ orderedAccess(.i16, "2") ++ orderedAccess(.i32, "4") ++ orderedAccess(.i64, "8");
    for (accesses) |a| for (addresses()) |at| {
        for ([_]low.Type{ .i8, .i16, .i32, .i64, .ptr }) |ty| {
            if (a.bytes > ty.bytes() or (ty == .ptr and a.bytes != 8) or (ty.bytes() < 4 and a.bytes != ty.bytes())) continue;
            const extends: ?bool = if (a.bytes < ty.bytes()) false else null;
            if (a.bytes < ty.bytes() and a.bytes < 8) out = out ++ &[_]Rule{
                .{ .name = "load " ++ @tagName(ty) ++ " from " ++ a.name ++ " with its sign, " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = ty, .width = a.bytes, .sign = true, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(prefix(at) ++ "loads_" ++ a.name), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = at.imms, .fits = at.fits },
            };
            const signed_load = (ty == .i32 and a.bytes == 4);
            const emit_name = prefix(at) ++ (if (signed_load) "loads_" else "load_") ++ a.name;
            out = out ++ &[_]Rule{
                .{ .name = "load " ++ @tagName(ty) ++ " from " ++ a.name ++ ", " ++ at.name, .match = .{ .node = .{ .op = .load, .ty = ty, .width = a.bytes, .sign = extends, .orders = &load_orders, .args = &.{at.pat} } }, .emit = named(emit_name), .regs = &[_]select.Reg{.result} ++ at.regs, .imms = at.imms, .fits = at.fits },
            };
        }
        out = out ++ &[_]Rule{
            .{ .name = "store " ++ a.name ++ ", " ++ at.name, .match = .{ .node = .{ .op = .store, .width = a.bytes, .orders = &store_orders, .of = &(gprs ++ narrow), .args = &.{ any(5), at.pat } } }, .emit = named(prefix(at) ++ "store_" ++ a.name), .regs = &[_]select.Reg{.{ .cap = 5 }} ++ at.regs, .imms = at.imms, .fits = at.fits },
        };
    };
    for (floats) |f| out = out ++ floatFamily(f);
    break :blk out;
};

pub const legal_pairs = low.legal.pairs(row);
pub const pending = select.uncovered(Ops, rules, row);

comptime {
    @setEvalBranchQuota(2_000_000);
    var required: []const select.Covers = &.{
        .{ .op = .iconst, .ty = .i1 },  .{ .op = .iconst, .ty = .i32 }, .{ .op = .iconst, .ty = .i64 }, .{ .op = .iconst, .ty = .ptr },
        .{ .op = .fconst, .ty = .f32 }, .{ .op = .fconst, .ty = .f64 }, .{ .op = .slot_addr },          .{ .op = .symbol_addr },
        .{ .op = .ptr_add },            .{ .op = .select },             .{ .op = .cond_br },            .{ .op = .trap },
        .{ .op = .@"unreachable" },     .{ .op = .icmp, .ty = .i32 },   .{ .op = .icmp, .ty = .i64 },   .{ .op = .icmp, .ty = .ptr },
        .{ .op = .fcmp, .ty = .f32 },   .{ .op = .fcmp, .ty = .f64 },   .{ .op = .load, .ty = .i32 },   .{ .op = .load, .ty = .i64 },
        .{ .op = .load, .ty = .ptr },   .{ .op = .load, .ty = .f32 },   .{ .op = .load, .ty = .f64 },   .{ .op = .store, .ty = .i1 },
        .{ .op = .store, .ty = .i32 },  .{ .op = .store, .ty = .i64 },  .{ .op = .store, .ty = .ptr },  .{ .op = .store, .ty = .f32 },
        .{ .op = .store, .ty = .f64 },  .{ .op = .umulh, .ty = .i64 },  .{ .op = .smulh, .ty = .i64 },  .{ .op = .@"and", .ty = .i1 },
        .{ .op = .@"or", .ty = .i1 },   .{ .op = .xor, .ty = .i1 },     .{ .op = .trunc, .ty = .i1 },   .{ .op = .trunc, .ty = .i8 },
        .{ .op = .trunc, .ty = .i16 },  .{ .op = .trunc, .ty = .i32 },  .{ .op = .zext, .ty = .i32 },   .{ .op = .zext, .ty = .i64 },
        .{ .op = .sext, .ty = .i32 },   .{ .op = .sext, .ty = .i64 },   .{ .op = .fence },
    };
    for ([_]low.Type{ .i32, .i64 }) |ty| for ([_]low.Op{ .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .rotr, .sdiv, .udiv, .srem, .urem, .clz, .ctz, .popcnt, .bswap, .uaddo, .saddo, .usubo, .ssubo }) |op| {
        required = required ++ &[_]select.Covers{.{ .op = op, .ty = ty }};
    };
    for ([_]low.Type{ .f32, .f64 }) |ty| for ([_]low.Op{ .fadd, .fsub, .fmul, .fdiv, .fma, .fsqrt, .fneg, .fabs, .fcopysign, .ffloor, .fceil, .ftrunc, .fnearest }) |op| {
        required = required ++ &[_]select.Covers{.{ .op = op, .ty = ty }};
    };
    select.requireCoverage(Ops, rules, required);
}
