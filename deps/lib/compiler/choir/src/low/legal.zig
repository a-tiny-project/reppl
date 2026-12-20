const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");

const Type = op_mod.Type;
const Op = op_mod.Op;
const Rmw = op_mod.Rmw;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const none = function_mod.none;

pub const Types = u256;

pub fn types(comptime list: []const Type) Types {
    var s: Types = 0;
    for (list) |t| s |= bit(t);
    return s;
}

fn bit(t: Type) Types {
    return @as(Types, 1) << @backingInt(t);
}

pub fn has(s: Types, t: Type) bool {
    return s & bit(t) != 0;
}

pub const Rmws = u16;

pub fn rmws(comptime list: []const Rmw) Rmws {
    var s: Rmws = 0;
    for (list) |r| s |= @as(Rmws, 1) << @backingInt(r);
    return s;
}

pub const Conds = u16;
pub const Reduces = u16;

pub fn conds(comptime list: anytype) Conds {
    var s: Conds = 0;
    for (list) |c| s |= @as(Conds, 1) << @intCast(@backingInt(c));
    return s;
}

pub fn holds(s: Conds, c: anytype) bool {
    return s & (@as(Conds, 1) << @intCast(@backingInt(c))) != 0;
}

pub const Vectors = struct {
    kept: Types = 0,
    icmp: Conds = 0,
    fcmp: Conds = 0,
    reduce: Reduces = 0,
    shuffle_two_source: bool = false,
    blends: Types = 0,
    uniform_shifts: Types = 0,
    widening_loads: bool = false,
    truncating_stores: bool = false,
};

pub fn isBits(t: Type) bool {
    return t.isVector() and t.element() == .i1;
}

pub const Target = struct {
    name: []const u8,
    values: Types,
    native: [Op.core_count]Types,
    guard: [Op.core_count]bool,
    rmw: Rmws,
    lane_icmp: Conds,
    lane_fcmp: Conds,
    lane_reduce: Reduces = 0,
    shuffle_two_source: bool = false,
    blends: Types = 0,
    uniform_shifts: Types = 0,
    widening_loads: bool = false,
    truncating_stores: bool = false,
    copy_inline_max: u32,
    pointer_bits: u8 = 64,
    stack_align_log2: u8 = 4,
    switch_bound: ?u32 = null,

    pub fn mask(self: *const Target, t: Type) ?Type {
        if (!isBits(t) or has(self.values, t)) return null;
        for ([_]Type{ .i8, .i16, .i32, .i64 }) |e| {
            if (!Type.admitsVector(e, t.lanes())) continue;
            const m = Type.vector(e, t.lanes());
            if (has(self.values, m)) return m;
        }
        return null;
    }

    pub fn maskOf(self: *const Target, operand: Type) ?Type {
        if (!operand.isVector()) return null;
        if (has(self.values, operand.withElement(.i1))) return null;
        const e: Type = switch (operand.element()) {
            .i8 => .i8,
            .i16 => .i16,
            .i32, .f32 => .i32,
            .i64, .f64 => .i64,
            else => return null,
        };
        if (!Type.admitsVector(e, operand.lanes())) return null;
        const m = Type.vector(e, operand.lanes());
        return if (has(self.values, m)) m else null;
    }

    pub fn held(self: *const Target, t: Type) bool {
        return self.keeps(t) or self.mask(t) != null;
    }

    pub fn through(self: *const Target, t: Type) Type {
        return self.mask(t) orelse t;
    }

    pub fn nativeAt(self: *const Target, o: Op, t: Type) bool {
        if (!o.isCore()) return true;
        return has(self.native[@backingInt(o)], t);
    }

    pub fn guarded(self: *const Target, o: Op) bool {
        return o.isCore() and self.guard[@backingInt(o)];
    }

    pub fn blendsAt(self: *const Target, t: Type) bool {
        return t.isVector() and has(self.blends, t);
    }

    pub fn uniformShiftOnly(self: *const Target, t: Type) bool {
        return t.isVector() and has(self.uniform_shifts, t);
    }

    pub fn keeps(self: *const Target, t: Type) bool {
        return t.isVector() and has(self.values, t);
    }

    pub fn acceptsTruncatingStore(self: *const Target, value: Type, mem: Type) bool {
        if (!self.truncating_stores or !self.keeps(value) or !self.nativeAt(.store, value)) return false;
        if (!mem.isVector() or !value.isVector() or mem.lanes() != value.lanes()) return false;
        const ve = value.element();
        const me = mem.element();
        return ve.isWideInt() and me.isWideInt() and me.bits() < ve.bits();
    }

    pub fn acceptsWideningLoad(self: *const Target, dst: Type, mem: Type, sign: bool) bool {
        _ = sign;
        if (!self.widening_loads or !self.keeps(dst) or !self.nativeAt(.load, dst)) return false;
        if (!mem.isVector() or mem.lanes() != dst.lanes()) return false;
        const de = dst.element();
        const me = mem.element();
        return de.isWideInt() and me.isWideInt() and me.bits() < de.bits();
    }
};

pub const Entry = struct { Op, Types };

const ints = types(&.{ .i32, .i64 });
const floats = types(&.{ .f32, .f64 });
const narrow = types(&.{ .i8, .i16 });
const values = types(&.{ .i1, .i32, .i64, .f32, .f64, .ptr });
const structural = values | narrow;

const common = [_]Entry{
    .{ .iconst, types(&.{ .i1, .i32, .i64, .ptr }) },
    .{ .fconst, floats },
    .{ .add, ints },
    .{ .sub, ints },
    .{ .mul, ints },
    .{ .udiv, ints },
    .{ .sdiv, ints },
    .{ .urem, ints },
    .{ .srem, ints },
    .{ .@"and", ints | types(&.{.i1}) },
    .{ .@"or", ints | types(&.{.i1}) },
    .{ .xor, ints | types(&.{.i1}) },
    .{ .shl, ints },
    .{ .lshr, ints },
    .{ .ashr, ints },
    .{ .rotr, ints },
    .{ .clz, ints },
    .{ .ctz, ints },
    .{ .popcnt, ints },
    .{ .bswap, ints },
    .{ .uaddo, ints },
    .{ .saddo, ints },
    .{ .usubo, ints },
    .{ .ssubo, ints },
    .{ .icmp, ints | types(&.{.ptr}) },
    .{ .fcmp, floats },
    .{ .select, values },
    .{ .zext, ints },
    .{ .sext, ints },
    .{ .trunc, types(&.{ .i1, .i8, .i16, .i32 }) },
    .{ .fpromote, types(&.{.f64}) },
    .{ .fdemote, types(&.{.f32}) },
    .{ .sitofp, ints },
    .{ .fptosi, ints },
    .{ .bitcast, ints | floats },
    .{ .ptr_to_int, types(&.{.i64}) },
    .{ .int_to_ptr, types(&.{.ptr}) },
    .{ .fadd, floats },
    .{ .fsub, floats },
    .{ .fmul, floats },
    .{ .fdiv, floats },
    .{ .fneg, floats },
    .{ .fabs, floats },
    .{ .fsqrt, floats },
    .{ .ffloor, floats },
    .{ .fceil, floats },
    .{ .ftrunc, floats },
    .{ .fnearest, floats },
    .{ .slot_addr, types(&.{.ptr}) },
    .{ .symbol_addr, types(&.{.ptr}) },
    .{ .tls_addr, types(&.{.ptr}) },
    .{ .frame_addr, types(&.{.ptr}) },
    .{ .ptr_add, types(&.{.ptr}) },
    .{ .load, values & ~types(&.{.i1}) },
    .{ .store, values },
    .{ .atomic_rmw, ints | narrow },
    .{ .cmpxchg, ints | narrow | types(&.{.ptr}) },
    .{ .fence, types(&.{.none}) },
    .{ .call, structural | types(&.{ .none, .multi }) },
    .{ .call_indirect, structural | types(&.{ .none, .multi }) },
    .{ .tail_call, types(&.{.none}) },
    .{ .tail_call_indirect, types(&.{.none}) },
    .{ .proj, values | narrow },
    .{ .param, values | narrow },
    .{ .br, types(&.{.none}) },
    .{ .cond_br, types(&.{.none}) },
    .{ .ret, types(&.{.none}) },
    .{ .trap, types(&.{.none}) },
    .{ .@"unreachable", types(&.{.none}) },
};

pub fn row(comptime name: []const u8, comptime lanes: Vectors, comptime extra: []const Entry, comptime rmw: []const Rmw, comptime copy_inline_max: u32) Target {
    @setEvalBranchQuota(200000);
    const vectors = lanes.kept;
    var t: Target = .{
        .name = name,
        .values = values | vectors,
        .native = @splat(0),
        .guard = @splat(false),
        .rmw = rmws(rmw),
        .lane_icmp = lanes.icmp,
        .lane_fcmp = lanes.fcmp,
        .lane_reduce = lanes.reduce,
        .shuffle_two_source = lanes.shuffle_two_source,
        .blends = lanes.blends,
        .uniform_shifts = lanes.uniform_shifts,
        .widening_loads = lanes.widening_loads,
        .truncating_stores = lanes.truncating_stores,
        .copy_inline_max = copy_inline_max,
    };
    for (common ++ extra) |e| t.native[@backingInt(e[0])] |= e[1];
    for (0..Op.core_count) |k| t.guard[k] = op_mod.guardable(@fromBackingInt(@intCast(k)));
    for (0..256) |k| {
        const v: Type = @fromBackingInt(k);
        if (vectors & bit(v) == 0) continue;
        if (!v.isVector()) @compileError("a row keeps only vector types beyond the scalars");
        for ([_]Op{ .param, .splat, .extract, .insert }) |o| {
            if (!t.nativeAt(o, v)) @compileError("a row that keeps a vector type states param, splat, extract and insert for it");
        }
        if (v.element() != .i1) {
            t.native[@backingInt(Op.call)] |= bit(v);
            t.native[@backingInt(Op.call_indirect)] |= bit(v);
            t.native[@backingInt(Op.proj)] |= bit(v);
        }
        if (v.element() == .i1) {
            if (!(t.nativeAt(.@"and", v) and t.nativeAt(.@"or", v) and t.nativeAt(.xor, v))) @compileError("a row that keeps mask vectors states and, or and xor for them");
        } else if (v.element().isInt()) {
            if (t.nativeAt(.icmp, v) != (lanes.icmp != 0)) @compileError("a row states the conditions of the vector icmp it has, and only those");
            if (t.nativeAt(.icmp, v) and !(holds(lanes.icmp, IntCond.eq) and (holds(lanes.icmp, IntCond.sgt) or holds(lanes.icmp, IntCond.slt)))) @compileError("every vector icmp condition is reached from eq and a strict signed order");
            if (t.nativeAt(.icmp, v) and !t.keeps(v.withElement(.i1)) and !(t.nativeAt(.sext, v) and t.nativeAt(.xor, v) and t.nativeAt(.@"or", v))) @compileError("a vector compare needs sext, xor and or at its mask type");
        } else {
            if (t.nativeAt(.fcmp, v) != (lanes.fcmp != 0)) @compileError("a row states the conditions of the vector fcmp it has, and only those");
            if (t.nativeAt(.fcmp, v) and !(holds(lanes.fcmp, FloatCond.oeq) and (holds(lanes.fcmp, FloatCond.olt) or holds(lanes.fcmp, FloatCond.ogt)) and (holds(lanes.fcmp, FloatCond.ole) or holds(lanes.fcmp, FloatCond.oge)))) @compileError("every vector fcmp condition is reached from oeq and the two ordered orders");
            if (t.nativeAt(.fcmp, v) and !t.keeps(v.withElement(.i1)) and t.maskOf(v) == null) @compileError("a vector fcmp needs the integer vector that holds its mask");
        }
    }
    return t;
}

const packed_floats = types(&.{ Type.vector(.f32, 4), Type.vector(.f64, 2) });

const packed_moves = [_]Entry{
    .{ .param, packed_floats },
    .{ .splat, packed_floats },
    .{ .extract, packed_floats },
    .{ .insert, packed_floats },
    .{ .load, packed_floats },
    .{ .store, packed_floats },
    .{ .fadd, packed_floats },
    .{ .fsub, packed_floats },
    .{ .fmul, packed_floats },
    .{ .fdiv, packed_floats },
    .{ .fsqrt, packed_floats },
};

const packed_ints = types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i64, 2) });

const packed_int_moves = [_]Entry{
    .{ .param, packed_ints },
    .{ .splat, packed_ints },
    .{ .extract, packed_ints },
    .{ .insert, packed_ints },
    .{ .load, packed_ints },
    .{ .store, packed_ints },
    .{ .add, packed_ints },
    .{ .sub, packed_ints },
    .{ .@"and", packed_ints },
    .{ .@"or", packed_ints },
    .{ .xor, packed_ints },
};

const x86_64_entries = [_]Entry{
    .{ .rotl, ints },
    .{ .umulh, types(&.{.i64}) },
    .{ .smulh, types(&.{.i64}) },
    .{ .umulo, ints },
    .{ .smulo, ints },
    .{ .uitofp, types(&.{.i32}) },
    .{ .fptoui, types(&.{.i32}) },
    .{ .prefetch, types(&.{.none}) },
};

const aarch64_entries = [_]Entry{
    .{ .umulh, types(&.{.i64}) },
    .{ .smulh, types(&.{.i64}) },
    .{ .umulo, ints },
    .{ .smulo, ints },
    .{ .uitofp, ints },
    .{ .fptoui, ints },
    .{ .fptosi_sat, ints },
    .{ .fptoui_sat, ints },
    .{ .fmin, floats },
    .{ .fmax, floats },
    .{ .fma, floats },
    .{ .prefetch, types(&.{.none}) },
};

const aarch64_packed = packed_moves ++ [_]Entry{
    .{ .bswap, types(&.{ Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i64, 2) }) },
    .{ .fmin, packed_floats },
    .{ .fmax, packed_floats },
};

const riscv64_entries = [_]Entry{
    .{ .umulh, types(&.{.i64}) },
    .{ .smulh, types(&.{.i64}) },
    .{ .uitofp, ints },
    .{ .fptoui, ints },
    .{ .fma, floats },
    .{ .fcopysign, floats },
};

const x86_64_rmw = [_]Rmw{ .xchg, .add, .sub };
const aarch64_rmw = [_]Rmw{ .xchg, .add, .sub, .@"and", .@"or", .xor, .umin, .umax, .smin, .smax };
const riscv64_rmw = [_]Rmw{ .xchg, .add, .@"and", .@"or", .xor, .umin, .umax, .smin, .smax };

const packed_masks = [_]Entry{
    .{ .icmp, packed_ints },
    .{ .fcmp, packed_floats },
    .{ .sext, packed_ints },
    .{ .bitcast, packed_floats | packed_ints },
};

const IntCond = op_mod.IntCond;
const FloatCond = op_mod.FloatCond;

const x86_64_v2_bitmask = types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i64, 2) });
const x86_64_v3_bitmask = x86_64_v2_bitmask | types(&.{ Type.vector(.i8, 32), Type.vector(.i16, 16), Type.vector(.i32, 8), Type.vector(.i64, 4) });

const x86_64_lanes: Vectors = .{
    .kept = packed_floats | packed_ints,
    .icmp = conds(&[_]IntCond{ .eq, .sgt }),
    .fcmp = conds(&[_]FloatCond{ .oeq, .olt, .ole, .uno, .une, .uge, .ugt, .ord }),
    .blends = types(&.{ Type.vector(.f32, 4), Type.vector(.i32, 4), Type.vector(.f64, 2), Type.vector(.i64, 2), Type.vector(.i16, 8) }),
    .uniform_shifts = types(&.{ Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i64, 2) }),
    .widening_loads = true,
    .truncating_stores = true,
};

const aarch64_lanes: Vectors = .{
    .kept = packed_floats | packed_ints,
    .icmp = conds(&[_]IntCond{ .eq, .sgt, .sge, .ugt, .uge }),
    .fcmp = conds(&[_]FloatCond{ .oeq, .ogt, .oge }),
    .reduce = conds(&[_]op_mod.ReduceKind{ .add, .smin, .smax, .umin, .umax }),
};

const wasm_entries = [_]Entry{
    .{ .rotl, ints },
    .{ .umulh, types(&.{.i64}) },
    .{ .smulh, types(&.{.i64}) },
    .{ .uitofp, ints },
    .{ .fptoui, ints },
    .{ .fptosi_sat, ints },
    .{ .fptoui_sat, ints },
    .{ .fmin, floats },
    .{ .fmax, floats },
    .{ .fcopysign, floats },
    .{ .@"switch", types(&.{.none}) },
};

const wasm_rmw = [_]Rmw{ .xchg, .add, .sub, .@"and", .@"or", .xor };

const wasm_lanes: Vectors = .{
    .kept = packed_floats | packed_ints,
    .icmp = conds(&[_]IntCond{ .eq, .ne, .slt, .sle, .sgt, .sge }),
    .fcmp = conds(&[_]FloatCond{ .oeq, .une, .olt, .ole, .ogt, .oge }),
    .shuffle_two_source = true,
    .uniform_shifts = packed_ints,
};

const wasm_simd_entries = packed_moves ++ packed_int_moves ++ packed_masks ++ [_]Entry{
    .{ .shuffle, packed_floats | packed_ints },
    .{ .mul, types(&.{ Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i64, 2) }) },
    .{ .shl, packed_ints },
    .{ .lshr, packed_ints },
    .{ .ashr, packed_ints },
    .{ .fmin, packed_floats },
    .{ .fmax, packed_floats },
    .{ .fneg, packed_floats },
    .{ .fabs, packed_floats },
    .{ .ffloor, packed_floats },
    .{ .fceil, packed_floats },
    .{ .ftrunc, packed_floats },
    .{ .fnearest, packed_floats },
};

pub const jump_table_bound: u32 = 4096;

fn withJumpTables(comptime base: Target) Target {
    var t = base;
    t.native[@backingInt(Op.@"switch")] |= types(&.{.none});
    t.switch_bound = jump_table_bound;
    return t;
}

fn rowWithPointerBits(comptime name: []const u8, comptime lanes: Vectors, comptime extra: []const Entry, comptime rmw: []const Rmw, comptime copy_inline_max: u32, comptime pointer_bits: u8) Target {
    var t = row(name, lanes, extra, rmw, copy_inline_max);
    t.pointer_bits = pointer_bits;
    return t;
}

const wide256_floats = types(&.{ Type.vector(.f32, 8), Type.vector(.f64, 4) });
const wide256_ints = types(&.{ Type.vector(.i8, 32), Type.vector(.i16, 16), Type.vector(.i32, 8), Type.vector(.i64, 4) });
const wide512_floats = types(&.{ Type.vector(.f32, 16), Type.vector(.f64, 8) });
const wide512_ints = types(&.{ Type.vector(.i8, 64), Type.vector(.i16, 32), Type.vector(.i32, 16), Type.vector(.i64, 8) });
const avx512_masks = types(&.{
    Type.vector(.i1, 2),
    Type.vector(.i1, 4),
    Type.vector(.i1, 8),
    Type.vector(.i1, 16),
    Type.vector(.i1, 32),
    Type.vector(.i1, 64),
});

const x86_64_v3_entries = x86_64_entries ++ [_]Entry{
    .{ .fma, floats },
};

const x86_64_v3_floats = packed_floats | wide256_floats;
const x86_64_v3_ints = packed_ints | wide256_ints;

const x86_64_v3_packed_entries = x86_64_v3_entries ++ [_]Entry{
    .{ .param, x86_64_v3_floats | x86_64_v3_ints },
    .{ .splat, x86_64_v3_floats | x86_64_v3_ints },
    .{ .extract, x86_64_v3_floats | x86_64_v3_ints },
    .{ .insert, x86_64_v3_floats | x86_64_v3_ints },
    .{ .load, x86_64_v3_floats | x86_64_v3_ints },
    .{ .store, x86_64_v3_floats | x86_64_v3_ints },
    .{ .fadd, x86_64_v3_floats },
    .{ .fsub, x86_64_v3_floats },
    .{ .fmul, x86_64_v3_floats },
    .{ .fdiv, x86_64_v3_floats },
    .{ .fsqrt, x86_64_v3_floats },
    .{ .fma, x86_64_v3_floats },
    .{ .add, x86_64_v3_ints },
    .{ .sub, x86_64_v3_ints },
    .{ .@"and", x86_64_v3_ints },
    .{ .@"or", x86_64_v3_ints },
    .{ .xor, x86_64_v3_ints },
    .{ .icmp, x86_64_v3_ints },
    .{ .fcmp, x86_64_v3_floats },
    .{ .sext, x86_64_v3_ints },
    .{ .zext, types(&.{ Type.vector(.i16, 16), Type.vector(.i32, 8), Type.vector(.i64, 4) }) },
    .{ .bitcast, x86_64_v3_floats | x86_64_v3_ints },
    .{ .mul, types(&.{ Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i64, 2), Type.vector(.i16, 16), Type.vector(.i32, 8), Type.vector(.i64, 4) }) },
    .{ .shl, types(&.{ Type.vector(.i32, 4), Type.vector(.i64, 2), Type.vector(.i32, 8), Type.vector(.i64, 4) }) },
    .{ .lshr, types(&.{ Type.vector(.i32, 4), Type.vector(.i64, 2), Type.vector(.i32, 8), Type.vector(.i64, 4) }) },
    .{ .ashr, types(&.{ Type.vector(.i32, 4), Type.vector(.i32, 8) }) },
    .{ .shuffle, packed_floats | packed_ints | types(&.{ Type.vector(.i32, 8), Type.vector(.f32, 8), Type.vector(.i64, 4), Type.vector(.f64, 4) }) },
    .{ .uadd_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i8, 32), Type.vector(.i16, 16) }) },
    .{ .sadd_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i8, 32), Type.vector(.i16, 16) }) },
    .{ .usub_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i8, 32), Type.vector(.i16, 16) }) },
    .{ .ssub_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i8, 32), Type.vector(.i16, 16) }) },
    .{ .smin, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i8, 32), Type.vector(.i16, 16), Type.vector(.i32, 8) }) },
    .{ .smax, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i8, 32), Type.vector(.i16, 16), Type.vector(.i32, 8) }) },
    .{ .umin, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i8, 32), Type.vector(.i16, 16), Type.vector(.i32, 8) }) },
    .{ .umax, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i8, 32), Type.vector(.i16, 16), Type.vector(.i32, 8) }) },
    .{ .bitmask, x86_64_v3_bitmask },
};

const x86_64_v3_lanes: Vectors = .{
    .kept = x86_64_v3_floats | x86_64_v3_ints,
    .icmp = conds(&[_]IntCond{ .eq, .sgt }),
    .fcmp = conds(&[_]FloatCond{ .oeq, .olt, .ole, .uno, .une, .uge, .ugt, .ord }),
    .blends = types(&.{ Type.vector(.f32, 4), Type.vector(.i32, 4), Type.vector(.f64, 2), Type.vector(.i64, 2), Type.vector(.i16, 8), Type.vector(.f32, 8), Type.vector(.i32, 8), Type.vector(.f64, 4), Type.vector(.i64, 4) }),
    .widening_loads = true,
    .truncating_stores = true,
};

const x86_64_v4_floats = x86_64_v3_floats | wide512_floats;
const x86_64_v4_ints = x86_64_v3_ints | wide512_ints;

const x86_64_v4_packed_entries = x86_64_v3_entries ++ [_]Entry{
    .{ .param, x86_64_v4_floats | x86_64_v4_ints | avx512_masks },
    .{ .splat, x86_64_v4_floats | x86_64_v4_ints | avx512_masks },
    .{ .extract, x86_64_v4_floats | x86_64_v4_ints | avx512_masks },
    .{ .insert, x86_64_v4_floats | x86_64_v4_ints | avx512_masks },
    .{ .load, x86_64_v4_floats | x86_64_v4_ints },
    .{ .store, x86_64_v4_floats | x86_64_v4_ints },
    .{ .fadd, x86_64_v4_floats },
    .{ .fsub, x86_64_v4_floats },
    .{ .fmul, x86_64_v4_floats },
    .{ .fdiv, x86_64_v4_floats },
    .{ .fsqrt, x86_64_v4_floats },
    .{ .fma, x86_64_v4_floats },
    .{ .add, x86_64_v4_ints },
    .{ .sub, x86_64_v4_ints },
    .{ .@"and", x86_64_v4_ints | avx512_masks },
    .{ .@"or", x86_64_v4_ints | avx512_masks },
    .{ .xor, x86_64_v4_ints | avx512_masks },
    .{ .icmp, x86_64_v4_ints },
    .{ .fcmp, x86_64_v4_floats },
    .{ .select, x86_64_v4_floats | x86_64_v4_ints },
    .{ .sext, x86_64_v4_ints },
    .{ .zext, x86_64_v4_ints },
    .{ .bitcast, x86_64_v4_floats | x86_64_v4_ints },
    .{ .mul, types(&.{ Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i64, 2), Type.vector(.i16, 16), Type.vector(.i32, 8), Type.vector(.i64, 4), Type.vector(.i16, 32), Type.vector(.i32, 16), Type.vector(.i64, 8) }) },
    .{ .shl, types(&.{ Type.vector(.i32, 4), Type.vector(.i64, 2), Type.vector(.i32, 8), Type.vector(.i64, 4), Type.vector(.i32, 16), Type.vector(.i64, 8) }) },
    .{ .lshr, types(&.{ Type.vector(.i32, 4), Type.vector(.i64, 2), Type.vector(.i32, 8), Type.vector(.i64, 4), Type.vector(.i32, 16), Type.vector(.i64, 8) }) },
    .{ .ashr, types(&.{ Type.vector(.i32, 4), Type.vector(.i64, 2), Type.vector(.i32, 8), Type.vector(.i64, 4), Type.vector(.i32, 16), Type.vector(.i64, 8) }) },
    .{ .shuffle, packed_floats | packed_ints | types(&.{ Type.vector(.i32, 8), Type.vector(.f32, 8), Type.vector(.i64, 4), Type.vector(.f64, 4), Type.vector(.i64, 8), Type.vector(.f64, 8) }) },
    .{ .uadd_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i8, 32), Type.vector(.i16, 16), Type.vector(.i8, 64), Type.vector(.i16, 32) }) },
    .{ .sadd_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i8, 32), Type.vector(.i16, 16), Type.vector(.i8, 64), Type.vector(.i16, 32) }) },
    .{ .usub_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i8, 32), Type.vector(.i16, 16), Type.vector(.i8, 64), Type.vector(.i16, 32) }) },
    .{ .ssub_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i8, 32), Type.vector(.i16, 16), Type.vector(.i8, 64), Type.vector(.i16, 32) }) },
    .{ .smin, x86_64_v4_ints },
    .{ .smax, x86_64_v4_ints },
    .{ .umin, x86_64_v4_ints },
    .{ .umax, x86_64_v4_ints },
    .{ .bitmask, avx512_masks },
};

const x86_64_v4_lanes: Vectors = .{
    .kept = x86_64_v4_floats | x86_64_v4_ints | avx512_masks,
    .icmp = conds(&[_]IntCond{ .eq, .ne, .ult, .ule, .ugt, .uge, .slt, .sle, .sgt, .sge }),
    .fcmp = conds(&[_]FloatCond{ .oeq, .one, .olt, .ole, .ogt, .oge, .ord, .uno, .ueq, .une, .ult, .ule, .ugt, .uge }),
    .blends = types(&.{ Type.vector(.f32, 4), Type.vector(.i32, 4), Type.vector(.f64, 2), Type.vector(.i64, 2), Type.vector(.i16, 8), Type.vector(.i8, 16), Type.vector(.f32, 8), Type.vector(.i32, 8), Type.vector(.f64, 4), Type.vector(.i64, 4), Type.vector(.f64, 8), Type.vector(.i64, 8) }),
    .widening_loads = true,
    .truncating_stores = true,
};

pub const x86_64_v2 = withJumpTables(row("x86_64-v2", .{}, &x86_64_entries, &x86_64_rmw, 64));
pub const x86_64_v2_packed = withJumpTables(row("x86_64-v2+packed", x86_64_lanes, &(x86_64_entries ++ packed_moves ++ packed_int_moves ++ packed_masks ++ [_]Entry{
    .{ .mul, types(&.{ Type.vector(.i16, 8), Type.vector(.i32, 4) }) },
    .{ .shl, types(&.{ Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i64, 2) }) },
    .{ .lshr, types(&.{ Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.i64, 2) }) },
    .{ .ashr, types(&.{ Type.vector(.i16, 8), Type.vector(.i32, 4) }) },
    .{ .shuffle, packed_floats | packed_ints },
    .{ .uadd_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8) }) },
    .{ .sadd_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8) }) },
    .{ .usub_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8) }) },
    .{ .ssub_sat, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8) }) },
    .{ .smin, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4) }) },
    .{ .smax, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4) }) },
    .{ .umin, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4) }) },
    .{ .umax, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4) }) },
    .{ .bitmask, x86_64_v2_bitmask },
}), &x86_64_rmw, 64));
pub const x86_64_v3 = withJumpTables(row("x86_64-v3", .{}, &x86_64_v3_entries, &x86_64_rmw, 64));
pub const x86_64_v3_packed = withJumpTables(row("x86_64-v3+packed", x86_64_v3_lanes, &x86_64_v3_packed_entries, &x86_64_rmw, 64));
pub const x86_64_v4 = withJumpTables(row("x86_64-v4", .{}, &x86_64_v3_entries, &x86_64_rmw, 64));
pub const x86_64_v4_packed = withJumpTables(row("x86_64-v4+packed", x86_64_v4_lanes, &x86_64_v4_packed_entries, &x86_64_rmw, 64));
pub const aarch64_v8_1 = withJumpTables(row("aarch64-v8.1", .{}, &aarch64_entries, &aarch64_rmw, 32));
pub const aarch64_v8_1_packed = withJumpTables(row("aarch64-v8.1+packed", aarch64_lanes, &(aarch64_entries ++ aarch64_packed ++ packed_int_moves ++ packed_masks ++ [_]Entry{
    .{ .mul, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4) }) },
    .{ .shl, packed_ints },
    .{ .lshr, packed_ints },
    .{ .ashr, packed_ints },
    .{ .shuffle, packed_floats | packed_ints },
    .{ .reduce, types(&.{ Type.vector(.i8, 16), Type.vector(.i16, 8), Type.vector(.i32, 4), Type.vector(.f64, 2) }) },
}), &aarch64_rmw, 32));
pub const riscv64_gc = row("riscv64-gc", .{}, &riscv64_entries, &riscv64_rmw, 32);
pub const wasm32 = rowWithPointerBits("wasm32", .{}, &wasm_entries, &wasm_rmw, 32, 32);
pub const wasm32_simd = rowWithPointerBits("wasm32+simd128", wasm_lanes, &(wasm_entries ++ wasm_simd_entries), &wasm_rmw, 32, 32);
pub const wasm64 = rowWithPointerBits("wasm64", .{}, &wasm_entries, &wasm_rmw, 32, 64);
pub const wasm64_simd = rowWithPointerBits("wasm64+simd128", wasm_lanes, &(wasm_entries ++ wasm_simd_entries), &wasm_rmw, 32, 64);

pub const Pair = struct { op: Op, ty: Type };

pub fn pairs(comptime target: Target) []const Pair {
    comptime {
        @setEvalBranchQuota(100000);
        var list: []const Pair = &.{};
        for (0..Op.core_count) |k| {
            for (0..256) |n| {
                if (target.native[k] & (@as(Types, 1) << n) != 0) list = list ++ [_]Pair{.{ .op = @fromBackingInt(k), .ty = @fromBackingInt(n) }};
            }
        }
        const out = list[0..list.len].*;
        return &out;
    }
}

pub const targets = [_]*const Target{ &x86_64_v2, &aarch64_v8_1, &riscv64_gc, &x86_64_v2_packed, &aarch64_v8_1_packed };
pub const wasm_targets = [_]*const Target{ &wasm32, &wasm32_simd, &wasm64, &wasm64_simd };

pub const Reason = enum {
    value_type,
    operation,
    unguarded,
    narrow_value,
    rmw,
    signature,
    intrinsic,
    slot_align,
};

pub const Refusal = struct {
    reason: Reason,
    symbol: SymbolId = none,
    inst: u32 = none,
};

pub const Result = union(enum) {
    legal,
    illegal: Refusal,
};

pub fn judged(f: *const Function, i: Value) Type {
    const o = f.op(i);
    if (!o.isCore()) return f.ty(i);
    return switch (o.family()) {
        .icmp, .fcmp, .overflow, .extract, .reduce, .bitmask => f.ty(f.a(i)),
        .store => f.ty(f.a(i)),
        else => switch (o) {
            .sitofp, .uitofp => f.ty(f.a(i)),
            else => f.ty(i),
        },
    };
}

pub fn isBlend(f: *const Function, i: Value) ?u64 {
    if (f.op(i) != .shuffle) return null;
    const vs = f.operandList(i);
    const t = f.ty(i);
    if (vs[0] == vs[1] or f.ty(vs[0]) != t or t.lanes() > 64) return null;
    const n = t.lanes();
    var bits: u64 = 0;
    for (0..n) |k| {
        const lane = f.shuffleLane(i, @intCast(k));
        if (lane == n + k) bits |= @as(u64, 1) << @intCast(k) else if (lane != k) return null;
    }
    return bits;
}

pub fn isQuarterSlice(f: *const Function, i: Value) ?u8 {
    if (f.op(i) != .shuffle) return null;
    const dst = f.ty(i);
    const vs = f.operandList(i);
    if (vs[0] != vs[1]) return null;
    const src = f.ty(vs[0]);
    if (dst.bytes() != 16 or src.bytes() <= 16 or src.bytes() % 16 != 0) return null;
    const m = dst.lanes();
    const first = f.shuffleLane(i, 0);
    if (first >= src.lanes() or first % m != 0) return null;
    for (1..m) |k| {
        if (f.shuffleLane(i, @intCast(k)) != first + k) return null;
    }
    return first / m;
}

pub fn makesMask(target: *const Target, f: *const Function, i: Value) bool {
    const o = f.op(i);
    if (o != .icmp and o != .fcmp) return false;
    if (target.keeps(f.ty(i))) return false;
    const m = target.maskOf(f.ty(f.a(i))) orelse return false;
    const set = if (o == .icmp) target.lane_icmp else target.lane_fcmp;
    if (f.aux(i) >= 16 or set & (@as(Conds, 1) << @intCast(f.aux(i))) == 0) return false;
    const next = i + 1;
    if (next >= f.instCount()) return false;
    return f.op(next) == .sext and f.a(next) == i and f.ty(next) == m;
}

fn isNarrow(t: Type) bool {
    return t == .i8 or t == .i16;
}

fn narrowAllowed(f: *const Function, i: Value) bool {
    if (!f.op(i).isCore()) return true;
    return switch (f.op(i)) {
        .atomic_rmw, .cmpxchg, .trunc, .call, .call_indirect, .proj, .ret, .splat, .extract, .insert, .reduce => true,
        .param => i < f.blocks[0].end(),
        .zext, .sext => !isNarrow(f.ty(i)),
        else => false,
    };
}

pub fn function(target: *const Target, symbol: SymbolId, f: *const Function) Result {
    for (f.slots) |s| if (s.align_log2 > target.stack_align_log2) return .{ .illegal = .{ .reason = .slot_align, .symbol = symbol } };
    for (0..f.instCount()) |k| {
        const i: Value = @intCast(k);
        const o = f.op(i);
        const t = f.ty(i);
        const refuse = struct {
            fn at(reason: Reason, s: SymbolId, inst: Value) Result {
                return .{ .illegal = .{ .reason = reason, .symbol = s, .inst = inst } };
            }
        }.at;
        const makes = makesMask(target, f, i);
        const made = o == .sext and i != 0 and f.a(i) == i - 1 and makesMask(target, f, i - 1);
        const narrowed = o == .store and t.isVector();
        if (narrowed and !target.acceptsTruncatingStore(f.ty(f.a(i)), t)) return refuse(.operation, symbol, i);
        if (t.isVector() and !target.keeps(t) and !makes and !narrowed) return refuse(.value_type, symbol, i);
        if (o.isCore() and o.shape() != .leaf and o.shape() != .br and o.shape() != .call) {
            for (0..f.operandCount(i)) |n| {
                const u = f.ty(f.operand(i, @intCast(n)));
                if (u.isVector() and !target.keeps(u) and !made) return refuse(.value_type, symbol, i);
            }
        }
        if (!makes and o != .store and t.isValue() and !has(target.values, t)) {
            if (!(isNarrow(t) and narrowAllowed(f, i))) return refuse(.narrow_value, symbol, i);
        }
        if (!made and o.isCore() and o.shape() != .leaf and o.shape() != .br and o.shape() != .call) {
            for (0..f.operandCount(i)) |n| {
                const u = f.ty(f.operand(i, @intCast(n)));
                if (u.isValue() and !has(target.values, u) and !(isNarrow(u) and narrowAllowed(f, i))) return refuse(.narrow_value, symbol, i);
            }
        }
        if (o == .mem_copy or o == .mem_set) return refuse(.operation, symbol, i);
        if (!target.nativeAt(o, judged(f, i))) return refuse(.operation, symbol, i);
        if ((o == .shl or o == .lshr or o == .ashr) and target.uniformShiftOnly(t)) {
            if (f.op(f.b(i)) != .splat) return refuse(.operation, symbol, i);
        }
        if (o == .load and t.isVector() and f.b(i) != 0) {
            if (!target.acceptsWideningLoad(t, f.memoryType(i), f.memFlags(i).sign)) return refuse(.operation, symbol, i);
        }
        if (o == .@"switch") if (target.switch_bound) |bound| {
            for (0..f.succCount(i) - 1) |c| if (f.caseValue(i, @intCast(c)) >= bound) return refuse(.operation, symbol, i);
        };
        if (o == .shuffle) {
            const vs = f.operandList(i);
            const src = f.ty(vs[0]);
            if (src == t) {
                if (!target.shuffle_two_source and !(target.blendsAt(t) and isBlend(f, i) != null)) {
                    if (vs[0] != vs[1]) return refuse(.operation, symbol, i);
                    for (0..t.lanes()) |m| {
                        if (f.shuffleLane(i, @intCast(m)) >= src.lanes()) return refuse(.operation, symbol, i);
                    }
                }
            } else {
                if (target.shuffle_two_source or !target.keeps(src) or isQuarterSlice(f, i) == null) return refuse(.operation, symbol, i);
            }
        }
        if (o == .reduce) {
            if (!holds(target.lane_reduce, f.reduceKind(i))) return refuse(.operation, symbol, i);
        }
        if ((o == .icmp or o == .fcmp) and t.isVector() and target.keeps(t)) {
            const set = if (o == .icmp) target.lane_icmp else target.lane_fcmp;
            if (f.aux(i) >= 16 or set & (@as(Conds, 1) << @intCast(f.aux(i))) == 0) return refuse(.operation, symbol, i);
        }
        if (o == .atomic_rmw) {
            const flags: op_mod.RmwFlags = @bitCast(f.aux(i));
            if (target.rmw & (@as(Rmws, 1) << @backingInt(flags.rmw)) == 0) return refuse(.rmw, symbol, i);
        }
        if (target.guarded(o) and !f.isGuarded(i)) return refuse(.unguarded, symbol, i);
    }
    return .legal;
}

fn legalParams(target: *const Target, params: []const module_mod.Param) bool {
    for (params) |p| {
        if (p.layout == none and p.ty.isValue() and !has(target.values | narrow, p.ty)) return false;
    }
    return true;
}

pub fn module(target: *const Target, m: *const Module) Result {
    for (m.signatures.items) |s| {
        if (!legalParams(target, s.params) or !legalParams(target, s.results)) return .{ .illegal = .{ .reason = .signature } };
    }
    for (m.intrinsics.items) |d| {
        for (d.operands) |t| if (!has(target.values | narrow, t)) return .{ .illegal = .{ .reason = .intrinsic } };
        if (d.result.isValue() and !has(target.values | narrow, d.result)) return .{ .illegal = .{ .reason = .intrinsic } };
    }
    for (m.symbols.items, 0..) |s, k| {
        if (s.kind != .function or s.def == none) continue;
        switch (function(target, @intCast(k), &m.bodies.items[s.def])) {
            .legal => {},
            .illegal => |r| return .{ .illegal = r },
        }
    }
    return .legal;
}
