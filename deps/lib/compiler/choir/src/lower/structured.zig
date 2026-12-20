const std = @import("std");
const alloc_arena = @import("alloc_arena");
const ir = @import("core");
const dialects = @import("dialects");
const low = @import("low");
const library = @import("library.zig");

pub const data_symbol_attr_names = struct {
    pub const name = "choir.backend.data_symbol.name";
    pub const bytes = "choir.backend.data_symbol.bytes";
    pub const alignment = "choir.backend.data_symbol.alignment";
};
const placed = data_symbol_attr_names;

const arith = dialects.ArithDialect;
const scf = dialects.ScfDialect;
const func = dialects.FuncDialect;
const memref = dialects.MemrefDialect;
const ScalarKind = dialects.arith.ScalarKind;
const CmpPredicate = dialects.arith.CmpPredicate;

const Allocator = std.mem.Allocator;
const Builder = low.Builder;
const Value = low.Value;
const Type = low.Type;
const BlockId = low.BlockId;

pub const invalid_shift_amount: u32 = low.op.TrapCode.first_free;

pub const Reason = enum { operation, type, shape, memory, callee, blocks };

pub const Options = struct {
    guards: bool = true,
};

pub const Refusal = struct {
    operation: []const u8,
    reason: Reason = .operation,
};

pub const Error = error{ OutOfMemory, Unsupported } || low.builder.Error || low.module.Error;

const Kind = enum {
    constant,
    add,
    sub,
    mul,
    div,
    rem,
    max,
    min,
    cmp,
    select,
    neg,
    abs,
    not,
    band,
    bor,
    bxor,
    shl,
    shr,
    ushr,
    cast,
    bitcast,
    fma,
    sqrt,
    floor,
    trunc,
    round,
    routine,
    popcount,
    umulhi,
    addo,
    subo,
    mulo,
    splat,
    extract,
    insert,
    shuffle,
    alloca,
    load,
    store,
    view,
    as_bytes,
    get_global,
    call,
    syscall,
    ret,
    for_loop,
    while_loop,
    if_else,
    yield,
    condition,
};

const kinds = std.StaticStringMap(Kind).initComptime(.{
    .{ "arith.constant", .constant },
    .{ "arith.add", .add },
    .{ "arith.sub", .sub },
    .{ "arith.mul", .mul },
    .{ "arith.div", .div },
    .{ "arith.rem", .rem },
    .{ "arith.max", .max },
    .{ "arith.min", .min },
    .{ "arith.cmp", .cmp },
    .{ "arith.vec_cmp", .cmp },
    .{ "arith.select", .select },
    .{ "arith.neg", .neg },
    .{ "arith.abs", .abs },
    .{ "arith.not", .not },
    .{ "arith.and", .band },
    .{ "arith.or", .bor },
    .{ "arith.xor", .bxor },
    .{ "arith.shl", .shl },
    .{ "arith.shr", .shr },
    .{ "arith.ushr", .ushr },
    .{ "arith.cast", .cast },
    .{ "arith.bitcast", .bitcast },
    .{ "arith.fma", .fma },
    .{ "arith.sqrt", .sqrt },
    .{ "arith.floor", .floor },
    .{ "arith.trunc", .trunc },
    .{ "arith.round", .round },
    .{ "arith.exp", .routine },
    .{ "arith.log", .routine },
    .{ "arith.log1p", .routine },
    .{ "arith.expm1", .routine },
    .{ "arith.sin", .routine },
    .{ "arith.cos", .routine },
    .{ "arith.tan", .routine },
    .{ "arith.tanh", .routine },
    .{ "arith.exp2", .routine },
    .{ "arith.log2", .routine },
    .{ "arith.pow", .routine },
    .{ "arith.atan2", .routine },
    .{ "arith.popcount", .popcount },
    .{ "arith.umulhi", .umulhi },
    .{ "arith.addo", .addo },
    .{ "arith.subo", .subo },
    .{ "arith.mulo", .mulo },
    .{ "arith.splat", .splat },
    .{ "arith.extract", .extract },
    .{ "arith.insert", .insert },
    .{ "arith.vec_shuffle", .shuffle },
    .{ memref.AllocaOp.operation_name, .alloca },
    .{ memref.LoadOp.operation_name, .load },
    .{ memref.StoreOp.operation_name, .store },
    .{ memref.ViewOp.operation_name, .view },
    .{ memref.AsBytesOp.operation_name, .as_bytes },
    .{ memref.GetGlobalOp.operation_name, .get_global },
    .{ func.CallOp.operation_name, .call },
    .{ func.SyscallOp.operation_name, .syscall },
    .{ func.ReturnOp.operation_name, .ret },
    .{ scf.ForOp.operation_name, .for_loop },
    .{ scf.WhileOp.operation_name, .while_loop },
    .{ scf.IfOp.operation_name, .if_else },
    .{ scf.YieldOp.operation_name, .yield },
    .{ scf.ConditionOp.operation_name, .condition },
});

pub fn scalarType(kind: ScalarKind) ?Type {
    return switch (kind) {
        .i8, .u8 => .i8,
        .i16, .u16 => .i16,
        .i32, .u32 => .i32,
        .i64, .u64, .index => .i64,
        .f32 => .f32,
        .f64 => .f64,
        .bool => .i1,
        .f16, .bf16 => null,
    };
}

pub fn lowType(t: ir.Type) ?Type {
    if (t.getDialectParamKey()) |key| {
        if (memref.parseMemrefParams(key)) |layout| return if (layout.addr_space == .host) .ptr else null;
    }
    const e = scalarType(elementKind(t) orelse return null) orelse return null;
    const name = t.getDialectTypeName() orelse return null;
    const shape = dialects.arith.parseVectorTypeName(name) orelse return e;
    if (shape.width < 2 or shape.width > low.op.max_lanes) return null;
    return Type.vector(e, @intCast(shape.width));
}

const elementKind = dialects.arith.elementKindFromType;

fn unsignedKind(kind: ScalarKind) bool {
    return kind == .bool or dialects.arith.scalarKindIsUnsignedInteger(kind);
}

const Element = struct {
    kind: ScalarKind,
    stored: Type,
    shift: u3,

    fn bytes(self: Element) u32 {
        return @as(u32, 1) << self.shift;
    }
};

fn elementOf(layout: memref.MemrefParams) ?Element {
    const kind = dialects.arith.scalarKindFromTypeName(layout.element_type_name) orelse return null;
    const value = scalarType(kind) orelse return null;
    const stored: Type = if (value == .i1) .i8 else value;
    return .{ .kind = kind, .stored = stored, .shift = @intCast(std.math.log2_int(u8, stored.bytes())) };
}

fn hostLayout(t: ir.Type) ?memref.MemrefParams {
    const key = t.getDialectParamKey() orelse return null;
    const layout = memref.parseMemrefParams(key) orelse return null;
    return if (layout.addr_space == .host) layout else null;
}

const Exit = union(enum) {
    function,
    for_yield: struct { header: BlockId, iv: Value, step: *ir.Value },
    yield_to: BlockId,
    condition: struct { after: BlockId, exit: BlockId },
};

const Lowerer = struct {
    gpa: Allocator,
    arena: Allocator,
    m: *low.Module,
    b: *Builder,
    refusal: *?Refusal,
    options: Options = .{},
    values: std.AutoHashMapUnmanaged(*ir.Value, Value) = .empty,
    passed: []const Value = &.{},
    shift_stop: ?BlockId = null,
    overflow_stop: ?BlockId = null,

    fn refuseNamed(self: *Lowerer, operation: []const u8, reason: Reason) Error {
        self.refusal.* = .{ .operation = operation, .reason = reason };
        return error.Unsupported;
    }

    fn refuse(self: *Lowerer, op: *ir.Operation, reason: Reason) Error {
        return self.refuseNamed(op.name.name, reason);
    }

    fn operand(op: *ir.Operation, index: usize) *ir.Value {
        return op.operands.items[index].value;
    }

    fn get(self: *Lowerer, op: *ir.Operation, value: *ir.Value) Error!Value {
        return self.values.get(value) orelse self.refuse(op, .shape);
    }

    fn put(self: *Lowerer, value: *ir.Value, v: Value) Error!void {
        try self.values.put(self.gpa, value, v);
    }

    fn getAll(self: *Lowerer, op: *ir.Operation, values: []const *ir.Value) Error![]Value {
        const out = try self.arena.alloc(Value, values.len);
        for (values, out) |value, *v| v.* = try self.get(op, value);
        return out;
    }

    fn kindOf(self: *Lowerer, op: *ir.Operation, value: *ir.Value) Error!ScalarKind {
        return elementKind(value.type) orelse self.refuse(op, .type);
    }

    fn typeOf(self: *Lowerer, op: *ir.Operation, value: *ir.Value) Error!Type {
        return lowType(value.type) orelse self.refuse(op, .type);
    }

    fn params(self: *Lowerer, op: *ir.Operation, values: []const *ir.Value) Error!void {
        for (values) |value| try self.put(value, try self.b.param(try self.typeOf(op, value)));
    }

    fn resultParams(self: *Lowerer, op: *ir.Operation) Error!void {
        for (op.results.items) |*result| try self.put(result, try self.b.param(try self.typeOf(op, result)));
    }

    fn widen(self: *Lowerer, op: *ir.Operation, value: *ir.Value) Error!Value {
        const v = try self.get(op, value);
        const kind = try self.kindOf(op, value);
        const t = scalarType(kind) orelse return self.refuse(op, .type);
        if (t == .i64) return v;
        if (!t.isInt()) return self.refuse(op, .type);
        return self.b.convert(if (unsignedKind(kind)) .zext else .sext, .i64, v);
    }

    fn splatBits(self: *Lowerer, t: Type, bits: u64) Error!Value {
        const c = try self.b.iconstBits(t.element(), bits);
        return if (t.isVector()) self.b.splat(t, c) else c;
    }

    fn splatFloatBits(self: *Lowerer, t: Type, bits: u64) Error!Value {
        const c = try self.b.fconstBits(t.element(), bits);
        return if (t.isVector()) self.b.splat(t, c) else c;
    }

    fn constant(self: *Lowerer, op: *ir.Operation) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        for ([_][]const u8{ placed.name, placed.bytes, placed.alignment }) |name| {
            if (op.getAttr(name) != null) return self.refuse(op, .shape);
        }
        const t = try self.typeOf(op, result);
        if (op.getAttrAs(ir.Attribute.BoolAttr, "value")) |attr| {
            if (t != .i1) return self.refuse(op, .type);
            return self.put(result, try self.b.iconst(.i1, @intFromBool(attr.getValue())));
        }
        const c = arith.ConstantOp{ .op = op };
        if (t.isFloat()) {
            const value = c.getFloatValue() orelse return self.refuse(op, .shape);
            if (t == .f32) return self.put(result, try self.b.fconstBits(t, dialects.arith.scalar.float32Bits(value)));
            return self.put(result, try self.b.fconst(t, value));
        }
        if (!t.isInt()) return self.refuse(op, .type);
        const value = c.getIntValue() orelse return self.refuse(op, .shape);
        try self.put(result, try self.b.iconst(t, value));
    }

    fn routine(self: *Lowerer, op: *ir.Operation, named: ?library.Function) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const t = try self.typeOf(op, result);
        const e = t.element();
        if (!e.isFloat()) return self.refuse(op, .type);
        const name = if (named) |f| switch (library.choose(f, if (e == .f32) .f32 else .f64, op.getContext().arithmetic_policy.library)) {
            .symbol => |chosen| chosen,
            .refused => return self.refuse(op, .operation),
        } else if (e == .f32) "roundf" else "round";
        const count = op.operands.items.len;
        if (count == 0 or count > 2) return self.refuse(op, .shape);
        const taken: [2]Type = @splat(e);
        const sig = try self.m.scalarSignature(taken[0..count], &.{e}, low.module.conv_c);
        const symbol = self.m.find(name) orelse try self.m.function(name, sig, .import);
        const held = self.m.symbol(symbol);
        if (held.kind != .function or held.sig != sig) return self.refuse(op, .callee);
        var whole: [2]Value = undefined;
        for (whole[0..count], 0..) |*v, k| v.* = try self.get(op, operand(op, k));
        if (!t.isVector()) return self.put(result, try self.b.call(symbol, whole[0..count]));
        var out: Value = undefined;
        for (0..t.lanes()) |lane| {
            var args: [2]Value = undefined;
            for (whole[0..count], args[0..count]) |v, *arg| arg.* = try self.b.extract(v, @intCast(lane));
            const one = try self.b.call(symbol, args[0..count]);
            out = if (lane == 0) try self.b.splat(t, one) else try self.b.insert(out, one, @intCast(lane));
        }
        try self.put(result, out);
    }

    fn binary(self: *Lowerer, op: *ir.Operation, int_op: ?low.Op, float_op: ?low.Op) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const t = try self.typeOf(op, result);
        const o = (if (t.element().isFloat()) float_op else if (t.element().isInt()) int_op else null) orelse return self.refuse(op, .type);
        const x = try self.get(op, operand(op, 0));
        const y = try self.get(op, operand(op, 1));
        try self.put(result, try self.b.binary(o, x, y));
    }

    fn shift(self: *Lowerer, op: *ir.Operation, o: low.Op) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const t = try self.typeOf(op, result);
        if (!t.element().isWideInt()) return self.refuse(op, .type);
        const x = try self.get(op, operand(op, 0));
        const y = try self.get(op, operand(op, 1));
        if (o == .ashr and !dialects.arith.admission.row(.shr).scalars.contains(try self.kindOf(op, result))) return self.refuse(op, .type);
        if (o != .umulh) try self.shiftInRange(t, y);
        try self.put(result, try self.b.binary(o, x, y));
    }

    fn shiftInRange(self: *Lowerer, t: Type, count: Value) Error!void {
        const width = t.element().bits();
        if (self.below(count, width)) return;
        var past: ?Value = null;
        for (0..self.tested(t, &.{count})) |at| {
            const one = try self.b.icmp(.uge, try self.laneOf(t, count, at), try self.b.iconst(t.element(), width));
            past = if (past) |some| try self.b.binary(.@"or", some, one) else one;
        }
        try self.stopWhen(past.?, &self.shift_stop, invalid_shift_amount);
    }

    fn remainderInRange(self: *Lowerer, t: Type, x: Value, y: Value) Error!void {
        const e = t.element();
        const least = @as(u64, 1) << @intCast(e.bits() - 1);
        if (self.knownBits(x)) |dividend| {
            if (dividend != least) return;
        }
        if (self.below(x, least) or self.below(y, e.mask())) return;
        var past: ?Value = null;
        for (0..self.tested(t, &.{ x, y })) |at| {
            const least_over = try self.b.icmp(.eq, try self.laneOf(t, x, at), try self.b.iconstBits(e, least));
            const minus_one = try self.b.icmp(.eq, try self.laneOf(t, y, at), try self.b.iconstBits(e, e.mask()));
            const one = try self.b.binary(.@"and", least_over, minus_one);
            past = if (past) |some| try self.b.binary(.@"or", some, one) else one;
        }
        try self.stopWhen(past.?, &self.overflow_stop, @backingInt(low.op.TrapCode.signed_overflow));
    }

    fn knownBits(self: *const Lowerer, v: Value) ?u64 {
        const insts = self.b.insts.slice();
        const source = if (insts.items(.op)[v] == .splat) insts.items(.a)[v] else v;
        if (insts.items(.op)[source] != .iconst) return null;
        return @as(u64, insts.items(.b)[source]) << 32 | insts.items(.a)[source];
    }

    fn below(self: *const Lowerer, v: Value, limit: u64) bool {
        const insts = self.b.insts.slice();
        return switch (insts.items(.op)[v]) {
            .iconst => (@as(u64, insts.items(.b)[v]) << 32 | insts.items(.a)[v]) < limit,
            .splat => self.below(insts.items(.a)[v], limit),
            .select => arms: {
                const picked = self.b.extra.items[insts.items(.a)[v]..][1..3];
                break :arms self.below(picked[0], limit) and self.below(picked[1], limit);
            },
            else => false,
        };
    }

    fn tested(self: *const Lowerer, t: Type, values: []const Value) usize {
        if (!t.isVector()) return 1;
        for (values) |v| {
            if (self.b.insts.items(.op)[v] != .splat) return t.lanes();
        }
        return 1;
    }

    fn laneOf(self: *Lowerer, t: Type, v: Value, at: usize) Error!Value {
        if (!t.isVector()) return v;
        if (self.b.insts.items(.op)[v] == .splat) return self.b.insts.items(.a)[v];
        return self.b.extract(v, @intCast(at));
    }

    fn stopWhen(self: *Lowerer, past: Value, held: *?BlockId, code: u32) Error!void {
        const after = try self.b.block();
        const stop = held.* orelse try self.b.block();
        try self.b.condBr(past, .{ .block = stop }, .{ .block = after });
        if (held.* == null) {
            held.* = stop;
            try self.b.start(stop);
            self.b.markCold(stop);
            try self.b.trap(code);
        }
        try self.b.start(after);
    }

    fn divide(self: *Lowerer, op: *ir.Operation, remainder: bool) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const t = try self.typeOf(op, result);
        const x = try self.get(op, operand(op, 0));
        const y = try self.get(op, operand(op, 1));
        if (t.element().isFloat()) {
            if (remainder) return self.refuse(op, .type);
            return self.put(result, try self.b.binary(.fdiv, x, y));
        }
        if (!t.element().isWideInt()) return self.refuse(op, .type);
        const is_unsigned = unsignedKind(try self.kindOf(op, result));
        const o: low.Op = if (remainder)
            (if (is_unsigned) .urem else .srem)
        else
            (if (is_unsigned) .udiv else .sdiv);
        if (o == .srem) try self.remainderInRange(t, x, y);
        try self.put(result, try self.b.binary(o, x, y));
    }

    fn numbered(self: *const Lowerer, v: Value) bool {
        const insts = self.b.insts.slice();
        return switch (insts.items(.op)[v]) {
            .fconst => number: {
                const bits = @as(u64, insts.items(.b)[v]) << 32 | insts.items(.a)[v];
                break :number if (insts.items(.ty)[v] == .f32) !std.math.isNan(@as(f32, @bitCast(@as(u32, @truncate(bits))))) else !std.math.isNan(@as(f64, @bitCast(bits)));
            },
            .splat => self.numbered(insts.items(.a)[v]),
            .sitofp, .uitofp => true,
            else => false,
        };
    }

    fn extreme(self: *Lowerer, op: *ir.Operation, maximum: bool) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const t = try self.typeOf(op, result);
        const x = try self.get(op, operand(op, 0));
        const y = try self.get(op, operand(op, 1));
        if (t.element().isFloat()) {
            const x_num = self.numbered(x);
            const y_num = self.numbered(y);
            const raw = try self.b.binary(if (maximum) .fmax else .fmin, x, y);
            if (x_num and y_num) return self.put(result, raw);
            if (x_num) return self.put(result, try self.b.select(try self.b.fcmp(.uno, y, y), x, raw));
            if (y_num) return self.put(result, try self.b.select(try self.b.fcmp(.uno, x, x), y, raw));
            const x_nan = try self.b.fcmp(.uno, x, x);
            const y_nan = try self.b.fcmp(.uno, y, y);
            const canonical = try self.splatFloatBits(t, dialects.arith.canonicalNanBits(if (t.element() == .f32) .f32 else .f64));
            const if_x_nan = try self.b.select(y_nan, canonical, y);
            const if_x_num = try self.b.select(y_nan, x, raw);
            return self.put(result, try self.b.select(x_nan, if_x_nan, if_x_num));
        }
        if (!t.element().isWideInt()) return self.refuse(op, .type);
        const is_unsigned = unsignedKind(try self.kindOf(op, result));
        const cond: low.op.IntCond = if (maximum)
            (if (is_unsigned) .uge else .sge)
        else
            (if (is_unsigned) .ule else .sle);
        const keep = try self.b.icmp(cond, x, y);
        try self.put(result, try self.b.select(keep, x, y));
    }

    fn unary(self: *Lowerer, op: *ir.Operation, kind: Kind) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const t = try self.typeOf(op, result);
        const x = try self.get(op, operand(op, 0));
        if (t.element().isFloat()) {
            const o: low.Op = switch (kind) {
                .neg => .fneg,
                .abs => .fabs,
                .sqrt => .fsqrt,
                .floor => .ffloor,
                .trunc => .ftrunc,
                else => return self.refuse(op, .type),
            };
            return self.put(result, try self.b.unary(o, x));
        }
        if (!t.element().isInt()) return self.refuse(op, .type);
        switch (kind) {
            .not => {
                const ones = try self.splatBits(t, t.element().mask());
                try self.put(result, try self.b.binary(.xor, x, ones));
            },
            .neg => {
                if (!t.element().isWideInt()) return self.refuse(op, .type);
                const zero = try self.splatBits(t, 0);
                try self.put(result, try self.b.binary(.sub, zero, x));
            },
            .abs => {
                if (!t.element().isWideInt()) return self.refuse(op, .type);
                if (unsignedKind(try self.kindOf(op, result))) return self.put(result, x);
                const zero = try self.splatBits(t, 0);
                const negative = try self.b.icmp(.slt, x, zero);
                const negated = try self.b.binary(.sub, zero, x);
                try self.put(result, try self.b.select(negative, negated, x));
            },
            .popcount => {
                if (!t.element().isWideInt()) return self.refuse(op, .type);
                try self.put(result, try self.b.unary(.popcnt, x));
            },
            else => return self.refuse(op, .type),
        }
    }

    fn intCond(predicate: CmpPredicate, is_unsigned: bool) low.op.IntCond {
        return switch (predicate) {
            .eq => .eq,
            .ne => .ne,
            .slt => .slt,
            .sle => .sle,
            .sgt => .sgt,
            .sge => .sge,
            .ult => .ult,
            .ule => .ule,
            .ugt => .ugt,
            .uge => .uge,
            .lt => if (is_unsigned) .ult else .slt,
            .le => if (is_unsigned) .ule else .sle,
            .gt => if (is_unsigned) .ugt else .sgt,
            .ge => if (is_unsigned) .uge else .sge,
        };
    }

    fn floatCond(predicate: CmpPredicate) ?low.op.FloatCond {
        return switch (predicate) {
            .eq => .oeq,
            .ne => .une,
            .lt => .olt,
            .le => .ole,
            .gt => .ogt,
            .ge => .oge,
            else => null,
        };
    }

    fn compare(self: *Lowerer, op: *ir.Operation) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const predicate = (arith.CmpOp{ .op = op }).getPredicate() orelse return self.refuse(op, .shape);
        const left = operand(op, 0);
        const t = try self.typeOf(op, left);
        const x = try self.get(op, left);
        const y = try self.get(op, operand(op, 1));
        const holds = if (t.element().isFloat())
            try self.b.fcmp(floatCond(predicate) orelse return self.refuse(op, .type), x, y)
        else if (t.element().isInt())
            try self.b.icmp(intCond(predicate, unsignedKind(try self.kindOf(op, left))), x, y)
        else
            return self.refuse(op, .type);
        const to = try self.typeOf(op, result);
        if (to.lanes() != t.lanes()) return self.refuse(op, .type);
        if (to.element() == .i1) return self.put(result, holds);
        if (to.element().bits() != t.element().bits()) return self.refuse(op, .type);
        const image = to.withElement(switch (to.element().bits()) {
            8 => .i8,
            16 => .i16,
            32 => .i32,
            64 => .i64,
            else => return self.refuse(op, .type),
        });
        const ones = try self.b.convert(.zext, image, holds);
        try self.put(result, if (to == image) ones else try self.b.convert(.bitcast, to, ones));
    }

    fn laneIndex(self: *Lowerer, op: *ir.Operation, of: Type) Error!u8 {
        const attr = op.getAttrAs(ir.Attribute.IntegerAttr, "index") orelse return self.refuse(op, .shape);
        const index = attr.getValue();
        if (!of.isVector() or index < 0 or index >= of.lanes()) return self.refuse(op, .shape);
        return @intCast(index);
    }

    fn shuffle(self: *Lowerer, op: *ir.Operation) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const to = try self.typeOf(op, result);
        const from = try self.typeOf(op, operand(op, 0));
        if (!to.isVector() or !from.isVector() or to.element() != from.element()) return self.refuse(op, .type);
        var buffer: [low.op.max_lanes]i64 = undefined;
        const indices = (arith.VecShuffleOp{ .op = op }).getIndices(&buffer) catch return self.refuse(op, .shape);
        if (indices.len != to.lanes()) return self.refuse(op, .shape);
        var same = to == from;
        for (indices, 0..) |index, k| {
            if (index < 0 or index >= from.lanes()) return self.refuse(op, .shape);
            if (index != k) same = false;
        }
        const x = try self.get(op, operand(op, 0));
        if (same) return self.put(result, x);
        var taken: [low.op.max_lanes]?Value = @splat(null);
        var out: Value = undefined;
        for (indices, 0..) |index, k| {
            const source: u8 = @intCast(index);
            if (k != 0 and index == indices[0]) continue;
            const one = taken[source] orelse try self.b.extract(x, source);
            taken[source] = one;
            out = if (k == 0) try self.b.splat(to, one) else try self.b.insert(out, one, @intCast(k));
        }
        try self.put(result, out);
    }

    fn cast(self: *Lowerer, op: *ir.Operation) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const source = operand(op, 0);
        const from_kind = try self.kindOf(op, source);
        const to_kind = try self.kindOf(op, result);
        const from = scalarType(from_kind) orelse return self.refuse(op, .type);
        const to = scalarType(to_kind) orelse return self.refuse(op, .type);
        const to_type = try self.typeOf(op, result);
        if ((try self.typeOf(op, source)).lanes() != to_type.lanes()) return self.refuse(op, .type);
        const x = try self.get(op, source);
        if (from == to) return self.put(result, x);
        if (to == .i1) return self.refuse(op, .type);
        const o: low.Op = if (from.isInt() and to.isInt())
            (if (to.bits() < from.bits()) .trunc else if (unsignedKind(from_kind)) .zext else .sext)
        else if (from.isInt() and to.isFloat())
            (if (from == .i1) return self.refuse(op, .type) else if (unsignedKind(from_kind)) .uitofp else .sitofp)
        else if (from.isFloat() and to.isInt())
            (if (unsignedKind(to_kind)) .fptoui else .fptosi)
        else if (from == .f32) .fpromote else .fdemote;
        try self.put(result, try self.b.convert(o, to_type, x));
    }

    fn fused(self: *Lowerer, op: *ir.Operation) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        if (op.operands.items.len != 3) return self.refuse(op, .shape);
        if (!(try self.typeOf(op, result)).element().isFloat()) return self.refuse(op, .type);
        const x = try self.get(op, operand(op, 0));
        const y = try self.get(op, operand(op, 1));
        const z = try self.get(op, operand(op, 2));
        try self.put(result, try self.b.fma(x, y, z));
    }

    fn bitcast(self: *Lowerer, op: *ir.Operation) Error!void {
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const to = try self.typeOf(op, result);
        const from = try self.typeOf(op, operand(op, 0));
        const x = try self.get(op, operand(op, 0));
        if (from == to) return self.put(result, x);
        if (from.isVector() or to.isVector() or from.bits() != to.bits() or from.isFloat() == to.isFloat()) return self.refuse(op, .type);
        if (!(if (from.isFloat()) to.isWideInt() else from.isWideInt())) return self.refuse(op, .type);
        try self.put(result, try self.b.convert(.bitcast, to, x));
    }

    fn overflowing(self: *Lowerer, op: *ir.Operation, plain: low.Op, flag: low.Op) Error!void {
        if (op.results.items.len != 2) return self.refuse(op, .shape);
        const sum = &op.results.items[0];
        if (try self.kindOf(op, sum) != .i64 or try self.typeOf(op, sum) != .i64) return self.refuse(op, .type);
        const x = try self.get(op, operand(op, 0));
        const y = try self.get(op, operand(op, 1));
        try self.put(sum, try self.b.binary(plain, x, y));
        try self.put(&op.results.items[1], try self.b.binary(flag, x, y));
    }

    fn staticCount(value: *ir.Value) ?u64 {
        const defining: *ir.Operation = @ptrCast(@alignCast(value.getDefiningOp() orelse return null));
        if (!std.mem.eql(u8, defining.name.name, arith.ConstantOp.operation_name)) return null;
        const count = (arith.ConstantOp{ .op = defining }).getIntValue() orelse return null;
        return std.math.cast(u64, count);
    }

    fn alloca(self: *Lowerer, op: *ir.Operation) Error!void {
        const a = memref.AllocaOp{ .op = op };
        const result = a.getResult();
        const layout = hostLayout(result.type) orelse return self.refuse(op, .memory);
        const element = elementOf(layout) orelse return self.refuse(op, .memory);
        const count = layout.size orelse count: {
            const dynamic = a.getDynamicSize() orelse return self.refuse(op, .memory);
            break :count staticCount(dynamic) orelse return self.refuse(op, .memory);
        };
        const size = std.math.mul(u64, count, element.bytes()) catch return self.refuse(op, .memory);
        const size32 = std.math.cast(u32, size) orelse return self.refuse(op, .memory);
        const alignment = layout.alignment orelse element.bytes();
        if (alignment == 0 or !std.math.isPowerOfTwo(alignment) or alignment > 4096) return self.refuse(op, .memory);
        const slot = try self.b.slot(size32, @intCast(std.math.log2_int(u64, alignment)));
        try self.put(result, try self.b.slotAddr(slot));
    }

    fn address(self: *Lowerer, op: *ir.Operation, base: *ir.Value, index: *ir.Value, element: Element) Error!Value {
        const p = try self.get(op, base);
        if (staticCount(index)) |known| {
            if (known == 0) return p;
            if (known < (1 << 28)) return self.b.ptrAdd(p, try self.b.iconst(.i64, known << element.shift));
        }
        const i = try self.widen(op, index);
        if (element.shift == 0) return self.b.ptrAdd(p, i);
        const amount = try self.b.iconst(.i64, element.shift);
        return self.b.ptrAdd(p, try self.b.binary(.shl, i, amount));
    }

    fn load(self: *Lowerer, op: *ir.Operation) Error!void {
        const l = memref.LoadOp{ .op = op };
        const layout = hostLayout(l.getMemref().type) orelse return self.refuse(op, .memory);
        const element = elementOf(layout) orelse return self.refuse(op, .memory);
        const result = op.getResult(0) orelse return self.refuse(op, .shape);
        const t = try self.typeOf(op, result);
        if (t.isVector() and (element.kind == .bool or t.element() != element.stored)) return self.refuse(op, .type);
        const at = try self.address(op, l.getMemref(), l.getIndex(), element);
        if (t.isVector()) return self.put(result, try self.b.load(t, at, .{ .align_log2 = element.shift }));
        const read = try self.b.load(element.stored, at, .{ .align_log2 = element.shift });
        if (element.kind == .bool) return self.put(result, try self.b.convert(.trunc, .i1, read));
        try self.put(result, read);
    }

    fn store(self: *Lowerer, op: *ir.Operation) Error!void {
        const s = memref.StoreOp{ .op = op };
        const layout = hostLayout(s.getMemref().type) orelse return self.refuse(op, .memory);
        const element = elementOf(layout) orelse return self.refuse(op, .memory);
        const t = try self.typeOf(op, s.getValue());
        if (t.isVector() and (element.kind == .bool or t.element() != element.stored)) return self.refuse(op, .type);
        var value = try self.get(op, s.getValue());
        if (element.kind == .bool) value = try self.b.convert(.zext, .i8, value);
        const at = try self.address(op, s.getMemref(), s.getIndex(), element);
        try self.b.store(value, at, .{ .align_log2 = element.shift });
    }

    fn view(self: *Lowerer, op: *ir.Operation) Error!void {
        const v = memref.ViewOp{ .op = op };
        const p = try self.get(op, v.getBase());
        const offset = try self.widen(op, v.getByteOffset());
        try self.put(v.getResult(), try self.b.ptrAdd(p, offset));
    }

    fn asBytes(self: *Lowerer, op: *ir.Operation) Error!void {
        const b = memref.AsBytesOp{ .op = op };
        if (hostLayout(b.getSource().type) == null or hostLayout(b.getResult().type) == null) return self.refuse(op, .memory);
        try self.put(b.getResult(), try self.get(op, b.getSource()));
    }

    fn global(self: *Lowerer, op: *ir.Operation) Error!void {
        const g = memref.GetGlobalOp{ .op = op };
        const name = g.getSymName() orelse return self.refuse(op, .shape);
        const symbol = self.m.find(name) orelse try self.m.importDataExtent(name, .data, extentOf(g.getResult().type) orelse 0);
        try self.put(g.getResult(), try self.b.symbolAddr(symbol));
    }

    fn call(self: *Lowerer, op: *ir.Operation) Error!void {
        const c = func.CallOp{ .op = op };
        const name = c.getCallee() orelse return self.refuse(op, .callee);
        const operands = c.getOperands();
        const args = try self.getAll(op, operands);
        const symbol = self.m.find(name) orelse symbol: {
            const param_types = try self.arena.alloc(Type, operands.len);
            for (operands, param_types) |value, *t| t.* = try self.typeOf(op, value);
            const result_types = try self.arena.alloc(Type, op.results.items.len);
            for (op.results.items, result_types) |*value, *t| t.* = try self.typeOf(op, value);
            const sig = try self.m.scalarSignature(param_types, result_types, low.module.conv_choir);
            break :symbol try self.m.function(name, sig, .import);
        };
        if (self.m.symbol(symbol).kind != .function) return self.refuse(op, .callee);
        const called = try self.b.call(symbol, args);
        for (op.results.items, 0..) |*result, k| try self.put(result, self.b.result(called, @intCast(k)));
    }

    fn syscall(self: *Lowerer, op: *ir.Operation) Error!void {
        const entered = func.SyscallOp{ .op = op };
        const operands = op.getOperandValues();
        const args = try self.arena.alloc(Value, operands.len);
        for (operands, args) |value, *arg| {
            const v = try self.get(op, value);
            arg.* = switch (try self.typeOf(op, value)) {
                .i64 => v,
                .ptr => try self.b.convert(.ptr_to_int, .i64, v),
                else => return self.refuse(op, .type),
            };
        }
        if (try self.typeOf(op, entered.getResult()) != .i64) return self.refuse(op, .type);
        var buffer: [16]u8 = undefined;
        const name = std.fmt.bufPrint(&buffer, "syscall.{d}", .{entered.getNumArguments()}) catch unreachable;
        const words: [func.SyscallOp.max_arguments + 1]Type = @splat(.i64);
        const o = self.m.findIntrinsic(name) orelse self.m.intrinsic(.{ .name = name, .operands = words[0..operands.len], .result = .i64, .effect = .writes }) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.DuplicateIntrinsic => unreachable,
        };
        try self.put(entered.getResult(), try self.b.intrinsic(o, args));
    }

    fn forLoop(self: *Lowerer, op: *ir.Operation) Error!void {
        const loop = scf.ForOp{ .op = op };
        const body = loop.getBodyBlock();
        if (body.arguments.items.len == 0) return self.refuse(op, .shape);
        const header = try self.b.block();
        const inner = try self.b.block();
        const exit = try self.b.block();
        const inits = try self.getAll(op, loop.getInitArgs());
        const entering = try self.arena.alloc(Value, 1 + inits.len);
        entering[0] = try self.get(op, loop.getLowerBound());
        @memcpy(entering[1..], inits);
        const upper = try self.get(op, loop.getUpperBound());
        try self.b.br(.{ .block = header, .args = entering });
        const bounds = counted(loop);

        try self.b.start(header);
        try self.params(op, body.arguments.items);
        const iv = try self.get(op, body.arguments.items[0]);
        if (bounds) |r| try self.b.fact(iv, .range(r.lo, r.reach));
        const carried = try self.getAll(op, body.arguments.items[1..]);
        const more = try self.b.icmp(.slt, iv, upper);
        try self.b.condBr(more, .{ .block = inner, .args = if (bounds != null) &.{iv} else &.{} }, .{ .block = exit, .args = carried });

        try self.b.start(inner);
        var current = iv;
        if (bounds != null) {
            current = try self.b.param(try self.typeOf(op, body.arguments.items[0]));
            try self.put(body.arguments.items[0], current);
        }
        try self.lowerBlock(body, .{ .for_yield = .{ .header = header, .iv = current, .step = loop.getStep() } });

        try self.b.start(exit);
        try self.resultParams(op);
    }

    const Count = struct { lo: u64, reach: u64 };

    fn counted(loop: scf.ForOp) ?Count {
        const lo = staticCount(loop.getLowerBound()) orelse return null;
        const hi = staticCount(loop.getUpperBound()) orelse return null;
        const step = staticCount(loop.getStep()) orelse return null;
        if (step == 0 or hi <= lo or hi > 1 << 40 or step > 1 << 40) return null;
        return .{ .lo = lo, .reach = hi - 1 + step };
    }

    fn whileLoop(self: *Lowerer, op: *ir.Operation) Error!void {
        const loop = scf.WhileOp{ .op = op };
        const before = try self.b.block();
        const after = try self.b.block();
        const exit = try self.b.block();
        try self.b.br(.{ .block = before, .args = try self.getAll(op, op.getOperandValues()) });

        try self.b.start(before);
        try self.params(op, loop.getBeforeBlock().arguments.items);
        try self.lowerBlock(loop.getBeforeBlock(), .{ .condition = .{ .after = after, .exit = exit } });
        const passed = self.passed;
        const after_arguments = loop.getAfterBlock().arguments.items;
        if (after_arguments.len != passed.len or op.results.items.len != passed.len) return self.refuse(op, .shape);
        for (after_arguments, passed) |argument, v| try self.put(argument, v);
        for (op.results.items, passed) |*result, v| try self.put(result, v);

        try self.b.start(after);
        try self.lowerBlock(loop.getAfterBlock(), .{ .yield_to = before });

        try self.b.start(exit);
    }

    fn ifElse(self: *Lowerer, op: *ir.Operation) Error!void {
        const choice = scf.IfOp{ .op = op };
        const then = try self.b.block();
        const otherwise: ?BlockId = if (choice.getElseBlock() != null) try self.b.block() else null;
        const merge = try self.b.block();
        if (otherwise == null and op.results.items.len != 0) return self.refuse(op, .shape);
        const c = try self.get(op, choice.getCondition());
        const guard = if (self.options.guards) guarded(choice.getCondition()) else null;
        const then_pass = try self.refined(guard, true, choice.getThenBlock());
        const else_pass = if (otherwise != null) try self.refined(guard, false, choice.getElseBlock().?) else &.{};
        try self.b.condBr(c, .{ .block = then, .args = try self.getAll(op, then_pass) }, .{ .block = otherwise orelse merge, .args = try self.getAll(op, else_pass) });

        try self.b.start(then);
        try self.arm(op, then_pass, choice.getThenBlock(), merge);
        if (otherwise) |block| {
            try self.b.start(block);
            try self.arm(op, else_pass, choice.getElseBlock().?, merge);
        }

        try self.b.start(merge);
        try self.resultParams(op);
    }

    const Guard = struct { compared: [2]?*ir.Value, cond: low.op.IntCond };

    fn guarded(condition: *ir.Value) ?Guard {
        const defining: *ir.Operation = @ptrCast(@alignCast(condition.getDefiningOp() orelse return null));
        if ((kinds.get(defining.name.name) orelse return null) != .cmp) return null;
        const left = operand(defining, 0);
        const right = operand(defining, 1);
        const kind = dialects.arith.scalarKindFromType(left.type) orelse return null;
        const t = scalarType(kind) orelse return null;
        if (!t.isInt()) return null;
        const predicate = (arith.CmpOp{ .op = defining }).getPredicate() orelse return null;
        return .{
            .compared = .{ if (constantValue(left)) null else left, if (left == right or constantValue(right)) null else right },
            .cond = intCond(predicate, unsignedKind(kind)),
        };
    }

    fn constantValue(value: *ir.Value) bool {
        const defining: *ir.Operation = @ptrCast(@alignCast(value.getDefiningOp() orelse return false));
        return std.mem.eql(u8, defining.name.name, arith.ConstantOp.operation_name);
    }

    fn usedWithin(value: *ir.Value, block: *ir.Block) bool {
        var uses = value.useIterator();
        while (uses.next()) |use| {
            var at: ?*ir.Operation = @ptrCast(@alignCast(use.owner));
            while (at) |o| : (at = o.getParentOp()) {
                if (o.getBlock() == block) return true;
            }
        }
        return false;
    }

    fn refined(self: *Lowerer, guard: ?Guard, taken: bool, block: *ir.Block) Error![]const *ir.Value {
        const g = guard orelse return &.{};
        if (g.cond == (if (taken) low.op.IntCond.ne else low.op.IntCond.eq)) return &.{};
        var out: std.ArrayList(*ir.Value) = .empty;
        for (g.compared) |compared| {
            const value = compared orelse continue;
            if (usedWithin(value, block)) try out.append(self.arena, value);
        }
        return out.items;
    }

    fn arm(self: *Lowerer, op: *ir.Operation, passed: []const *ir.Value, block: *ir.Block, merge: BlockId) Error!void {
        const outer = try self.getAll(op, passed);
        for (passed) |value| try self.put(value, try self.b.param(try self.typeOf(op, value)));
        try self.lowerBlock(block, .{ .yield_to = merge });
        for (passed, outer) |value, v| try self.put(value, v);
    }

    fn leave(self: *Lowerer, exit: Exit, yielded: []const Value) Error!void {
        switch (exit) {
            .for_yield => |loop| {
                const step = self.values.get(loop.step) orelse return self.refuseNamed("scf.for", .shape);
                const carried = try self.arena.alloc(Value, 1 + yielded.len);
                carried[0] = try self.b.binary(.add, loop.iv, step);
                @memcpy(carried[1..], yielded);
                try self.b.br(.{ .block = loop.header, .args = carried });
            },
            .yield_to => |target| try self.b.br(.{ .block = target, .args = yielded }),
            .function, .condition => return self.refuseNamed("unterminated block", .shape),
        }
    }

    fn located(self: *Lowerer, location: *const ir.Location) Error!low.Loc {
        return switch (location.*) {
            .unknown => 0,
            .file => |at| self.m.location(.{ .file = at.filename, .line = at.line, .column = at.column }),
            .file_range => |range| self.m.location(.{ .file = range.filename, .line = range.start.line, .column = range.start.column }),
            .name => |named| if (named.child) |child| self.located(child) else 0,
            .fused => |group| for (group.locations) |*member| {
                const loc = try self.located(member);
                if (loc != 0) break loc;
            } else 0,
            .call_site => |site| self.located(site.callee),
        };
    }

    fn lowerBlock(self: *Lowerer, block: *ir.Block, exit: Exit) Error!void {
        const outer = self.b.here;
        defer self.b.at(outer);
        var iterator = block.operations.head;
        while (iterator) |pointer| : (iterator = @as(*ir.Operation, @ptrCast(@alignCast(pointer))).next_op) {
            const op: *ir.Operation = @ptrCast(@alignCast(pointer));
            self.b.at(try self.located(&op.location));
            const kind = kinds.get(op.name.name) orelse return self.refuse(op, .operation);
            switch (kind) {
                .constant => try self.constant(op),
                .add => try self.binary(op, .add, .fadd),
                .sub => try self.binary(op, .sub, .fsub),
                .mul => try self.binary(op, .mul, .fmul),
                .band => try self.binary(op, .@"and", null),
                .bor => try self.binary(op, .@"or", null),
                .bxor => try self.binary(op, .xor, null),
                .umulhi => try self.shift(op, .umulh),
                .shl => try self.shift(op, .shl),
                .shr => try self.shift(op, .ashr),
                .ushr => try self.shift(op, .lshr),
                .div => try self.divide(op, false),
                .rem => try self.divide(op, true),
                .max => try self.extreme(op, true),
                .min => try self.extreme(op, false),
                .neg, .abs, .not, .sqrt, .floor, .trunc, .popcount => try self.unary(op, kind),
                .round => try self.routine(op, null),
                .routine => try self.routine(op, library.classify(op.name.name).?),
                .cmp => try self.compare(op),
                .select => {
                    const result = op.getResult(0) orelse return self.refuse(op, .shape);
                    _ = try self.typeOf(op, result);
                    const c = try self.get(op, operand(op, 0));
                    const x = try self.get(op, operand(op, 1));
                    const y = try self.get(op, operand(op, 2));
                    try self.put(result, try self.b.select(c, x, y));
                },
                .cast => try self.cast(op),
                .bitcast => try self.bitcast(op),
                .fma => try self.fused(op),
                .splat => {
                    const result = op.getResult(0) orelse return self.refuse(op, .shape);
                    const t = try self.typeOf(op, result);
                    if (!t.isVector()) return self.refuse(op, .type);
                    try self.put(result, try self.b.splat(t, try self.get(op, operand(op, 0))));
                },
                .extract => {
                    const result = op.getResult(0) orelse return self.refuse(op, .shape);
                    const from = try self.typeOf(op, operand(op, 0));
                    const at = try self.laneIndex(op, from);
                    if (try self.typeOf(op, result) != from.element()) return self.refuse(op, .type);
                    try self.put(result, try self.b.extract(try self.get(op, operand(op, 0)), at));
                },
                .insert => {
                    const result = op.getResult(0) orelse return self.refuse(op, .shape);
                    const t = try self.typeOf(op, result);
                    const at = try self.laneIndex(op, t);
                    if (try self.typeOf(op, operand(op, 0)) != t or try self.typeOf(op, operand(op, 1)) != t.element()) return self.refuse(op, .type);
                    try self.put(result, try self.b.insert(try self.get(op, operand(op, 0)), try self.get(op, operand(op, 1)), at));
                },
                .shuffle => try self.shuffle(op),
                .addo => try self.overflowing(op, .add, .saddo),
                .subo => try self.overflowing(op, .sub, .ssubo),
                .mulo => try self.overflowing(op, .mul, .smulo),
                .alloca => try self.alloca(op),
                .load => try self.load(op),
                .store => try self.store(op),
                .view => try self.view(op),
                .as_bytes => try self.asBytes(op),
                .get_global => try self.global(op),
                .call => try self.call(op),
                .syscall => try self.syscall(op),
                .for_loop => try self.forLoop(op),
                .while_loop => try self.whileLoop(op),
                .if_else => try self.ifElse(op),
                .yield => {
                    if (exit == .function or exit == .condition) return self.refuse(op, .shape);
                    return self.leave(exit, try self.getAll(op, (scf.YieldOp{ .op = op }).getOperands()));
                },
                .condition => {
                    if (exit != .condition) return self.refuse(op, .shape);
                    if (op.operands.items.len == 0) return self.refuse(op, .shape);
                    self.passed = try self.getAll(op, op.getOperandValues()[1..]);
                    const c = try self.get(op, operand(op, 0));
                    return self.b.condBr(c, .{ .block = exit.condition.after }, .{ .block = exit.condition.exit });
                },
                .ret => {
                    if (exit != .function) return self.refuse(op, .shape);
                    return self.b.ret(try self.getAll(op, op.getOperandValues()));
                },
            }
        }
        return self.leave(exit, &.{});
    }
};

pub fn signature(m: *low.Module, arena: Allocator, function_op: *ir.Operation, refusal: *?Refusal) Error!low.SigId {
    const f = func.FuncOp{ .op = function_op };
    const results = f.getResultTypes();
    const count = f.getNumArguments();
    const param_types = try arena.alloc(Type, count);
    const result_types = try arena.alloc(Type, results.len);
    const inputs: ?[]const ir.Type = if (f.hasBody()) null else f.getInputTypes();
    for (param_types, 0..) |*t, k| {
        const source: ?ir.Type = if (f.hasBody()) f.getArgument(k).type else if (inputs) |types| types[k] else null;
        t.* = lowType(source orelse {
            refusal.* = .{ .operation = function_op.name.name, .reason = .shape };
            return error.Unsupported;
        }) orelse {
            refusal.* = .{ .operation = function_op.name.name, .reason = .type };
            return error.Unsupported;
        };
    }
    for (results, result_types) |result, *t| t.* = lowType(result) orelse {
        refusal.* = .{ .operation = function_op.name.name, .reason = .type };
        return error.Unsupported;
    };
    const params = try arena.alloc(low.Param, count);
    for (params, param_types, 0..) |*p, t, k| {
        p.* = .scalar(t);
        const source: ?ir.Type = if (f.hasBody()) f.getArgument(k).type else if (inputs) |types| types[k] else null;
        p.extent = extentOf(source.?) orelse 0;
    }
    const result_params = try arena.alloc(low.Param, results.len);
    for (result_params, result_types) |*p, t| p.* = .scalar(t);
    return m.signature(.{ .params = params, .results = result_params, .conv = low.module.conv_choir });
}

fn extentOf(t: ir.Type) ?u32 {
    const layout = hostLayout(t) orelse return null;
    const count = layout.size orelse return null;
    const element = elementOf(layout) orelse return null;
    const size = std.math.mul(u64, count, element.bytes()) catch return null;
    return std.math.cast(u32, size);
}

pub fn stateProved(gpa: Allocator, m: *const low.Module, f: *low.Function) Allocator.Error!void {
    var checker = low.fact.Checker.init(gpa);
    defer checker.deinit();
    _ = try checker.function(m, f);
    var list: std.ArrayList(low.fact.Stated) = .empty;
    defer list.deinit(gpa);
    try list.appendSlice(gpa, f.facts);
    const before = list.items.len;
    for (0..f.instCount()) |k| {
        const i: Value = @intCast(k);
        const at = switch (f.op(i)) {
            .load => f.a(i),
            .store => f.b(i),
            else => continue,
        };
        const known = checker.known.items[at] orelse continue;
        if (known.kind != .mem or f.fact(at) != null) continue;
        if (@as(u128, known.hi) + f.memoryType(i).bytes() > low.fact.extent(m, f, known)) continue;
        try list.append(gpa, .{ .value = at, .fact = known });
    }
    if (list.items.len == before) return;
    std.mem.sort(low.fact.Stated, list.items, {}, struct {
        fn less(_: void, x: low.fact.Stated, y: low.fact.Stated) bool {
            return x.value < y.value;
        }
    }.less);
    var kept: usize = 0;
    for (list.items) |s| {
        if (kept != 0 and list.items[kept - 1].value == s.value) continue;
        list.items[kept] = s;
        kept += 1;
    }
    list.shrinkRetainingCapacity(kept);
    gpa.free(f.facts);
    f.facts = try list.toOwnedSlice(gpa);
}

pub fn declare(gpa: Allocator, m: *low.Module, function_op: *ir.Operation, linkage: low.module.Linkage, refusal: *?Refusal) Error!low.SymbolId {
    var arena_state = alloc_arena.Arena.init(gpa);
    defer arena_state.deinit();
    const f = func.FuncOp{ .op = function_op };
    const name = f.getName() orelse {
        refusal.* = .{ .operation = function_op.name.name, .reason = .shape };
        return error.Unsupported;
    };
    if (m.find(name)) |symbol| return symbol;
    const sig = try signature(m, arena_state.allocator(), function_op, refusal);
    return m.function(name, sig, if (f.hasBody()) linkage else .import);
}

pub fn global(m: *low.Module, global_op: *ir.Operation, linkage: low.module.Linkage, refusal: *?Refusal) Error!low.SymbolId {
    const g = memref.GlobalOp{ .op = global_op };
    described: {
        const name = g.getSymName() orelse break :described;
        const placement = g.getPlacement() orelse break :described;
        const size = extentOf(g.getType() orelse break :described) orelse break :described;
        const alignment = g.getAlignment() orelse break :described;
        if (!std.math.isPowerOfTwo(alignment)) break :described;
        const bytes: []const u8 = if (placement == .zeroed) &.{} else g.getInitial() orelse break :described;
        if (bytes.len > size) break :described;
        if (m.find(name)) |symbol| {
            const held = m.symbol(symbol);
            if (held.linkage == .import or held.kind != .data or held.def == low.module.none) break :described;
            const object = m.data.items[held.def];
            if (object.size != size or object.align_log2 != std.math.log2_int(u64, alignment)) break :described;
            if (object.writable != (placement != .read_only)) break :described;
            return symbol;
        }
        return m.dataObject(name, .data, linkage, .{
            .size = size,
            .align_log2 = std.math.log2_int(u64, alignment),
            .writable = placement != .read_only,
            .bytes = bytes,
            .relocs = &.{},
        });
    }
    refusal.* = .{ .operation = global_op.name.name, .reason = .shape };
    return error.Unsupported;
}

pub fn function(gpa: Allocator, m: *low.Module, b: *Builder, function_op: *ir.Operation, refusal: *?Refusal) Error!low.Function {
    return functionWith(gpa, m, b, function_op, .{}, refusal);
}

pub fn functionWith(gpa: Allocator, m: *low.Module, b: *Builder, function_op: *ir.Operation, options: Options, refusal: *?Refusal) Error!low.Function {
    var arena_state = alloc_arena.Arena.init(gpa);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const f = func.FuncOp{ .op = function_op };
    var l: Lowerer = .{ .gpa = gpa, .arena = arena, .m = m, .b = b, .refusal = refusal, .options = options };
    defer l.values.deinit(gpa);
    if (f.getBody().blocks.front() != f.getBody().blocks.back()) return l.refuse(function_op, .blocks);
    const sig = try signature(m, arena, function_op, refusal);
    b.begin(m, sig);
    const entry = try b.block();
    try b.start(entry);
    const body = f.getEntryBlock();
    try l.params(function_op, body.arguments.items);
    try l.lowerBlock(body, .function);
    var out = try b.finish();
    errdefer out.deinit(gpa);
    return out;
}

pub fn define(gpa: Allocator, m: *low.Module, b: *Builder, function_op: *ir.Operation, linkage: low.module.Linkage, refusal: *?Refusal) Error!low.SymbolId {
    return defineWith(gpa, m, b, function_op, linkage, .{}, refusal);
}

pub fn defineWith(gpa: Allocator, m: *low.Module, b: *Builder, function_op: *ir.Operation, linkage: low.module.Linkage, options: Options, refusal: *?Refusal) Error!low.SymbolId {
    const symbol = try declare(gpa, m, function_op, linkage, refusal);
    var lowered = try functionWith(gpa, m, b, function_op, options, refusal);
    errdefer lowered.deinit(gpa);
    try m.define(symbol, lowered);
    return symbol;
}
