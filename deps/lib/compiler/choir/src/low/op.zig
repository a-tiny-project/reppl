const std = @import("std");

pub const Type = enum(u8) {
    none = 0,
    i1 = 1,
    i8 = 2,
    i16 = 3,
    i32 = 4,
    i64 = 5,
    f32 = 6,
    f64 = 7,
    ptr = 8,
    multi = 15,
    _,

    pub fn isInt(t: Type) bool {
        return switch (t) {
            .i1, .i8, .i16, .i32, .i64 => true,
            else => false,
        };
    }

    pub fn isWideInt(t: Type) bool {
        return switch (t) {
            .i8, .i16, .i32, .i64 => true,
            else => false,
        };
    }

    pub fn isFloat(t: Type) bool {
        return t == .f32 or t == .f64;
    }

    pub fn isValue(t: Type) bool {
        return t.isScalar() or t.isVector();
    }

    pub fn isScalar(t: Type) bool {
        return t.isInt() or t.isFloat() or t == .ptr;
    }

    pub fn isVector(t: Type) bool {
        const raw = @backingInt(t);
        if (raw >= wide_first and raw <= wide_last) return true;
        const e = raw & 0xf;
        return raw >> 4 != 0 and e >= @backingInt(Type.i1) and e <= @backingInt(Type.f64);
    }

    pub fn admitsVector(e: Type, n: u8) bool {
        if (!(e.isInt() or e.isFloat())) return false;
        if (n >= 2 and n <= 16) return true;
        return (e == .i1 and (n == 32 or n == 64)) or (e == .i8 and (n == 32 or n == 64)) or (e == .i16 and n == 32);
    }

    pub fn vector(e: Type, n: u8) Type {
        std.debug.assert(admitsVector(e, n));
        if (n <= 16) return @fromBackingInt((n - 1) << 4 | @backingInt(e));
        return switch (e) {
            .i1 => @fromBackingInt(if (n == 32) wide_i1x32 else wide_i1x64),
            .i8 => @fromBackingInt(if (n == 32) wide_i8x32 else wide_i8x64),
            .i16 => @fromBackingInt(wide_i16x32),
            else => unreachable,
        };
    }

    pub fn lanes(t: Type) u8 {
        return switch (@backingInt(t)) {
            wide_i1x32, wide_i8x32, wide_i16x32 => 32,
            wide_i1x64, wide_i8x64 => 64,
            else => if (t.isVector()) (@backingInt(t) >> 4) + 1 else 1,
        };
    }

    pub fn element(t: Type) Type {
        return switch (@backingInt(t)) {
            wide_i1x32, wide_i1x64 => .i1,
            wide_i8x32, wide_i8x64 => .i8,
            wide_i16x32 => .i16,
            else => if (t.isVector()) @fromBackingInt(@backingInt(t) & 0xf) else t,
        };
    }

    pub fn withElement(t: Type, e: Type) Type {
        return if (t.isVector()) vector(e, t.lanes()) else e;
    }

    pub fn bits(t: Type) u8 {
        return switch (t) {
            .i1 => 1,
            .i8 => 8,
            .i16 => 16,
            .i32, .f32 => 32,
            .i64, .f64, .ptr => 64,
            else => 0,
        };
    }

    pub fn bytes(t: Type) u8 {
        if (t.isVector()) return t.lanes() * t.element().bytes();
        return (t.bits() + 7) / 8;
    }

    pub fn mask(t: Type) u64 {
        const n = t.bits();
        return if (n >= 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(n)) - 1;
    }

    pub fn name(t: Type) []const u8 {
        if (t.isVector()) return vector_names[@backingInt(t)];
        return switch (t) {
            .none => "none",
            .multi => "multi",
            .i1 => "i1",
            .i8 => "i8",
            .i16 => "i16",
            .i32 => "i32",
            .i64 => "i64",
            .f32 => "f32",
            .f64 => "f64",
            .ptr => "ptr",
            _ => "?",
        };
    }

    pub fn parse(text: []const u8) ?Type {
        inline for (.{ Type.i1, .i8, .i16, .i32, .i64, .f32, .f64, .ptr }) |t| {
            if (std.mem.eql(u8, text, @tagName(t))) return t;
        }
        const at = std.mem.indexOfScalar(u8, text, 'x') orelse return null;
        const e = parse(text[0..at]) orelse return null;
        if (e == .ptr) return null;
        const n = std.fmt.parseInt(u8, text[at + 1 ..], 10) catch return null;
        if (!admitsVector(e, n)) return null;
        return vector(e, n);
    }
};

const wide_i1x32: u8 = 9;
const wide_i1x64: u8 = 10;
const wide_i8x32: u8 = 11;
const wide_i8x64: u8 = 12;
const wide_i16x32: u8 = 13;
const wide_first: u8 = wide_i1x32;
const wide_last: u8 = wide_i16x32;

pub const max_lanes = 64;

const vector_names = blk: {
    @setEvalBranchQuota(100_000);
    var names_by_type: [256][]const u8 = @splat("?");
    for (2..17) |n| {
        for ([_]Type{ .i1, .i8, .i16, .i32, .i64, .f32, .f64 }) |e| {
            names_by_type[(n - 1) << 4 | @backingInt(e)] = @tagName(e) ++ "x" ++ std.fmt.comptimePrint("{d}", .{n});
        }
    }
    names_by_type[wide_i1x32] = "i1x32";
    names_by_type[wide_i1x64] = "i1x64";
    names_by_type[wide_i8x32] = "i8x32";
    names_by_type[wide_i8x64] = "i8x64";
    names_by_type[wide_i16x32] = "i16x32";
    break :blk names_by_type;
};

pub const Effect = enum(u3) { pure, traps, reads, writes, control };

pub const Shape = enum(u4) {
    leaf,
    unary,
    binary,
    list,
    call,
    proj,
    br,
    cond_br,
    switch_,
};

pub const Family = enum(u8) {
    iconst,
    fconst,
    int_binary,
    int_unary,
    overflow,
    icmp,
    fcmp,
    select,
    convert,
    float_binary,
    float_unary,
    fma,
    slot_addr,
    symbol_addr,
    tls_addr,
    frame_addr,
    ptr_add,
    load,
    store,
    atomic_rmw,
    cmpxchg,
    fence,
    mem_copy,
    mem_set,
    call,
    call_indirect,
    proj,
    param,
    br,
    cond_br,
    switch_,
    ret,
    trap,
    unreachable_,
    intrinsic,
    splat,
    extract,
    insert,
    shuffle,
    reduce,
    bitmask,
    prefetch,
};

pub const Info = struct {
    name: []const u8,
    family: Family,
    shape: Shape,
    effect: Effect,
};

pub const Op = enum(u16) {
    iconst,
    fconst,
    add,
    sub,
    mul,
    udiv,
    sdiv,
    urem,
    srem,
    @"and",
    @"or",
    xor,
    shl,
    lshr,
    ashr,
    rotl,
    rotr,
    umulh,
    smulh,
    clz,
    ctz,
    popcnt,
    bswap,
    uaddo,
    saddo,
    usubo,
    ssubo,
    umulo,
    smulo,
    icmp,
    fcmp,
    select,
    zext,
    sext,
    trunc,
    fpromote,
    fdemote,
    sitofp,
    uitofp,
    fptosi,
    fptoui,
    fptosi_sat,
    fptoui_sat,
    bitcast,
    ptr_to_int,
    int_to_ptr,
    fadd,
    fsub,
    fmul,
    fdiv,
    fmin,
    fmax,
    fcopysign,
    fneg,
    fabs,
    fsqrt,
    ffloor,
    fceil,
    ftrunc,
    fnearest,
    fma,
    slot_addr,
    symbol_addr,
    tls_addr,
    frame_addr,
    ptr_add,
    load,
    store,
    atomic_rmw,
    cmpxchg,
    fence,
    mem_copy,
    mem_set,
    call,
    call_indirect,
    tail_call,
    tail_call_indirect,
    proj,
    param,
    br,
    cond_br,
    @"switch",
    ret,
    trap,
    @"unreachable",
    splat,
    extract,
    insert,
    shuffle,
    reduce,
    uadd_sat,
    sadd_sat,
    usub_sat,
    ssub_sat,
    bitmask,
    prefetch,
    smin,
    smax,
    umin,
    umax,
    _,

    pub const core_count: u16 = @typeInfo(Op).@"enum".field_names.len;

    pub fn isCore(op: Op) bool {
        return @backingInt(op) < core_count;
    }

    pub fn info(op: Op) Info {
        return table[@backingInt(op)];
    }

    pub fn effect(op: Op) Effect {
        return op.info().effect;
    }

    pub fn family(op: Op) Family {
        return op.info().family;
    }

    pub fn shape(op: Op) Shape {
        return op.info().shape;
    }

    pub fn isTerminator(op: Op) bool {
        return op.isCore() and op.info().effect == .control;
    }

    pub fn fromName(text: []const u8) ?Op {
        inline for (0..core_count) |k| {
            if (std.mem.eql(u8, text, table[k].name)) return @fromBackingInt(@intCast(k));
        }
        return null;
    }
};

fn entry(comptime family: Family, comptime shape: Shape, comptime effect: Effect) struct { Family, Shape, Effect } {
    return .{ family, shape, effect };
}

fn classify(comptime op: Op) struct { Family, Shape, Effect } {
    return switch (op) {
        .iconst => entry(.iconst, .leaf, .pure),
        .fconst => entry(.fconst, .leaf, .pure),
        .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .rotl, .rotr, .umulh, .smulh, .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat, .smin, .smax, .umin, .umax => entry(.int_binary, .binary, .pure),
        .udiv, .sdiv, .urem, .srem => entry(.int_binary, .binary, .traps),
        .clz, .ctz, .popcnt, .bswap => entry(.int_unary, .unary, .pure),
        .uaddo, .saddo, .usubo, .ssubo, .umulo, .smulo => entry(.overflow, .binary, .pure),
        .icmp => entry(.icmp, .binary, .pure),
        .fcmp => entry(.fcmp, .binary, .pure),
        .select => entry(.select, .list, .pure),
        .zext, .sext, .trunc, .fpromote, .fdemote, .sitofp, .uitofp, .fptosi_sat, .fptoui_sat, .bitcast, .ptr_to_int, .int_to_ptr => entry(.convert, .unary, .pure),
        .fptosi, .fptoui => entry(.convert, .unary, .traps),
        .fadd, .fsub, .fmul, .fdiv, .fmin, .fmax, .fcopysign => entry(.float_binary, .binary, .pure),
        .fneg, .fabs, .fsqrt, .ffloor, .fceil, .ftrunc, .fnearest => entry(.float_unary, .unary, .pure),
        .fma => entry(.fma, .list, .pure),
        .slot_addr => entry(.slot_addr, .leaf, .pure),
        .symbol_addr => entry(.symbol_addr, .leaf, .pure),
        .tls_addr => entry(.tls_addr, .leaf, .pure),
        .frame_addr => entry(.frame_addr, .leaf, .pure),
        .ptr_add => entry(.ptr_add, .binary, .pure),
        .load => entry(.load, .unary, .reads),
        .store => entry(.store, .binary, .writes),
        .atomic_rmw => entry(.atomic_rmw, .binary, .writes),
        .cmpxchg => entry(.cmpxchg, .list, .writes),
        .fence => entry(.fence, .leaf, .writes),
        .mem_copy => entry(.mem_copy, .list, .writes),
        .mem_set => entry(.mem_set, .list, .writes),
        .call => entry(.call, .call, .writes),
        .call_indirect => entry(.call_indirect, .call, .writes),
        .tail_call => entry(.call, .call, .control),
        .tail_call_indirect => entry(.call_indirect, .call, .control),
        .proj => entry(.proj, .proj, .pure),
        .param => entry(.param, .leaf, .pure),
        .br => entry(.br, .br, .control),
        .cond_br => entry(.cond_br, .cond_br, .control),
        .@"switch" => entry(.switch_, .switch_, .control),
        .ret => entry(.ret, .list, .control),
        .trap => entry(.trap, .leaf, .control),
        .@"unreachable" => entry(.unreachable_, .leaf, .control),
        .splat => entry(.splat, .unary, .pure),
        .extract => entry(.extract, .unary, .pure),
        .insert => entry(.insert, .binary, .pure),
        .shuffle => entry(.shuffle, .list, .pure),
        .reduce => entry(.reduce, .unary, .pure),
        .bitmask => entry(.bitmask, .unary, .pure),
        .prefetch => entry(.prefetch, .unary, .reads),
        _ => unreachable,
    };
}

pub const table: [Op.core_count]Info = blk: {
    var t: [Op.core_count]Info = undefined;
    for (&t, 0..) |*slot, k| {
        const op: Op = @fromBackingInt(@intCast(k));
        const c = classify(op);
        slot.* = .{ .name = @tagName(op), .family = c[0], .shape = c[1], .effect = c[2] };
    }
    break :blk t;
};

pub fn arity(family: Family) ?u8 {
    return switch (family) {
        .select, .fma, .cmpxchg, .mem_copy, .mem_set => 3,
        .shuffle => 2,
        else => null,
    };
}

pub const ReduceKind = enum(u8) {
    add,
    mul,
    smin,
    smax,
    umin,
    umax,
    fmin,
    fmax,
    @"and",
    @"or",
    xor,
};

pub const IntCond = enum(u8) {
    eq,
    ne,
    ult,
    ule,
    ugt,
    uge,
    slt,
    sle,
    sgt,
    sge,

    pub fn swapped(c: IntCond) IntCond {
        return switch (c) {
            .eq, .ne => c,
            .ult => .ugt,
            .ule => .uge,
            .ugt => .ult,
            .uge => .ule,
            .slt => .sgt,
            .sle => .sge,
            .sgt => .slt,
            .sge => .sle,
        };
    }

    pub fn inverted(c: IntCond) IntCond {
        return switch (c) {
            .eq => .ne,
            .ne => .eq,
            .ult => .uge,
            .ule => .ugt,
            .ugt => .ule,
            .uge => .ult,
            .slt => .sge,
            .sle => .sgt,
            .sgt => .sle,
            .sge => .slt,
        };
    }
};

pub const FloatCond = enum(u8) {
    oeq,
    one,
    olt,
    ole,
    ogt,
    oge,
    ord,
    uno,
    ueq,
    une,
    ult,
    ule,
    ugt,
    uge,

    pub fn swapped(c: FloatCond) FloatCond {
        return switch (c) {
            .oeq, .one, .ord, .uno, .ueq, .une => c,
            .olt => .ogt,
            .ole => .oge,
            .ogt => .olt,
            .oge => .ole,
            .ult => .ugt,
            .ule => .uge,
            .ugt => .ult,
            .uge => .ule,
        };
    }

    pub fn inverted(c: FloatCond) FloatCond {
        return switch (c) {
            .oeq => .une,
            .une => .oeq,
            .one => .ueq,
            .ueq => .one,
            .olt => .uge,
            .uge => .olt,
            .ole => .ugt,
            .ugt => .ole,
            .ogt => .ule,
            .ule => .ogt,
            .oge => .ult,
            .ult => .oge,
            .ord => .uno,
            .uno => .ord,
        };
    }
};

pub const Ordering = enum(u3) {
    plain,
    relaxed,
    acquire,
    release,
    acq_rel,
    seq_cst,
    _,
};

pub const Rmw = enum(u4) {
    xchg,
    add,
    sub,
    @"and",
    @"or",
    xor,
    nand,
    umin,
    umax,
    smin,
    smax,
    _,
};

pub const MemFlags = packed struct(u8) {
    align_log2: u3 = 0,
    ordering: Ordering = .plain,
    @"volatile": bool = false,
    sign: bool = false,

    pub fn alignment(f: MemFlags) u32 {
        return @as(u32, 1) << f.align_log2;
    }

    pub fn lane(f: MemFlags, e: Type, k: usize) MemFlags {
        var out = f;
        if (k != 0) out.align_log2 = @min(f.align_log2, std.math.log2_int(u8, e.bytes()));
        return out;
    }
};

pub const RmwFlags = packed struct(u8) {
    rmw: Rmw,
    ordering: Ordering,
    reserved: u1 = 0,
};

pub const CasFlags = packed struct(u8) {
    success: Ordering,
    failure: Ordering,
    reserved: u2 = 0,
};

pub const Locality = enum(u2) { none, low, moderate, high };

pub const PrefetchFlags = packed struct(u8) {
    write: bool = false,
    locality: Locality = .high,
    instruction: bool = false,
    reserved: u4 = 0,
};

pub const CallFlags = packed struct(u8) {
    no_inline: bool = false,
    may_tail: bool = false,
    reserved: u6 = 0,
};

pub const guarded: u8 = 1;

pub fn guardable(op: Op) bool {
    return switch (op) {
        .udiv, .sdiv, .urem, .srem, .fptosi, .fptoui => true,
        else => false,
    };
}

pub const TrapCode = enum(u32) {
    divide_by_zero = 1,
    signed_overflow = 2,
    float_to_int = 3,
    _,

    pub const first_free: u32 = 16;
};

pub fn enumName(comptime E: type, value: E) ?[]const u8 {
    const info = @typeInfo(E).@"enum";
    inline for (info.field_names, info.field_values) |field, v| {
        if (@backingInt(value) == v) return field;
    }
    return null;
}

pub fn enumParse(comptime E: type, text: []const u8) ?E {
    const info = @typeInfo(E).@"enum";
    inline for (info.field_names, info.field_values) |field, v| {
        if (std.mem.eql(u8, text, field)) return @fromBackingInt(@intCast(v));
    }
    return null;
}
