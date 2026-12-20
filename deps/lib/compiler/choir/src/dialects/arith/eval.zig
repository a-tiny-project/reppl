const std = @import("std");
const ir = @import("core");
const admission = @import("admission.zig");
const predicate_mod = @import("predicate.zig");
const scalar = @import("scalar.zig");
const types = @import("types.zig");

const Operation = ir.Operation;
const Attribute = ir.Attribute;
const interfaces = ir.interfaces;
const EvalError = interfaces.EvalError;
const EvalContext = interfaces.EvalContext;
const CmpPredicate = predicate_mod.CmpPredicate;

const arith_prefix = "arith.";

const ArithOp = enum {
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
    sqrt,
    floor,
    round,
    trunc,
    fma,
    popcount,
    umulhi,
    addo,
    subo,
    mulo,
    splat,
    extract,
    insert,
    vec_cmp,
    vec_shuffle,
    vec_constant,
    any,
};

fn classify(op: *const Operation) ?ArithOp {
    const name = op.name.name;
    if (!std.mem.startsWith(u8, name, arith_prefix)) return null;
    const suffix = name[arith_prefix.len..];
    if (std.mem.eql(u8, suffix, "constant")) return .constant;
    if (std.mem.eql(u8, suffix, "add")) return .add;
    if (std.mem.eql(u8, suffix, "sub")) return .sub;
    if (std.mem.eql(u8, suffix, "mul")) return .mul;
    if (std.mem.eql(u8, suffix, "div")) return .div;
    if (std.mem.eql(u8, suffix, "rem")) return .rem;
    if (std.mem.eql(u8, suffix, "max")) return .max;
    if (std.mem.eql(u8, suffix, "min")) return .min;
    if (std.mem.eql(u8, suffix, "cmp")) return .cmp;
    if (std.mem.eql(u8, suffix, "select")) return .select;
    if (std.mem.eql(u8, suffix, "neg")) return .neg;
    if (std.mem.eql(u8, suffix, "abs")) return .abs;
    if (std.mem.eql(u8, suffix, "not")) return .not;
    if (std.mem.eql(u8, suffix, "and")) return .band;
    if (std.mem.eql(u8, suffix, "or")) return .bor;
    if (std.mem.eql(u8, suffix, "xor")) return .bxor;
    if (std.mem.eql(u8, suffix, "shl")) return .shl;
    if (std.mem.eql(u8, suffix, "shr")) return if (admitted(op)) .shr else null;
    if (std.mem.eql(u8, suffix, "ushr")) return .ushr;
    if (std.mem.eql(u8, suffix, "cast")) return .cast;
    if (std.mem.eql(u8, suffix, "bitcast")) return .bitcast;
    if (std.mem.eql(u8, suffix, "sqrt")) return .sqrt;
    if (std.mem.eql(u8, suffix, "floor")) return .floor;
    if (std.mem.eql(u8, suffix, "round")) return .round;
    if (std.mem.eql(u8, suffix, "trunc")) return .trunc;
    if (std.mem.eql(u8, suffix, "fma")) return .fma;
    if (std.mem.eql(u8, suffix, "popcount")) return .popcount;
    if (std.mem.eql(u8, suffix, "umulhi")) return .umulhi;
    if (std.mem.eql(u8, suffix, "splat")) return .splat;
    if (std.mem.eql(u8, suffix, "extract")) return .extract;
    if (std.mem.eql(u8, suffix, "insert")) return .insert;
    if (std.mem.eql(u8, suffix, "vec_cmp")) return .vec_cmp;
    if (std.mem.eql(u8, suffix, "vec_shuffle")) return .vec_shuffle;
    if (std.mem.eql(u8, suffix, "vec_constant")) return .vec_constant;
    if (std.mem.eql(u8, suffix, "any")) return .any;
    if (std.mem.eql(u8, suffix, "addo")) return .addo;
    if (std.mem.eql(u8, suffix, "subo")) return .subo;
    if (std.mem.eql(u8, suffix, "mulo")) return .mulo;
    return null;
}

fn intOperand(attr: Attribute) ?i64 {
    const int_attr = attr.cast(Attribute.IntegerAttr) orelse return null;
    return int_attr.getValue();
}

fn boolOperand(attr: Attribute) ?bool {
    if (attr.cast(Attribute.BoolAttr)) |value| return value.getValue();
    if (attr.cast(Attribute.IntegerAttr)) |value| return value.getValue() != 0;
    return null;
}

fn makeInt(ctx: *ir.Context, value: i64) EvalError!Attribute {
    return ctx.getI64Attr(value) catch error.OutOfMemory;
}

pub const canonicalInteger = admission.canonicalInteger;

pub fn canonicalFloat(value: f64, kind: types.ScalarKind) EvalError!f64 {
    if (std.math.isNan(value)) return switch (kind) {
        .f16 => scalar.nanCarrier(value, 10),
        .bf16 => scalar.nanCarrier(value, 7),
        .f32 => scalar.nanCarrier(value, 23),
        .f64 => value,
        else => error.UnsupportedOperation,
    };
    return switch (kind) {
        .f16 => scalar.float16Carrier(scalar.float16Bits(value)),
        .bf16 => scalar.bfloat16Carrier(scalar.bfloat16Bits(value)),
        .f32 => scalar.float32Carrier(scalar.float32Bits(value)),
        else => roundedFloat(value, kind),
    };
}

fn makeCanonicalInt(ctx: *ir.Context, value: i64, kind: types.ScalarKind) EvalError!Attribute {
    return makeInt(ctx, canonicalInteger(value, kind));
}

fn makeBool(ctx: *ir.Context, value: bool) EvalError!Attribute {
    return ctx.getBoolAttr(value) catch error.OutOfMemory;
}

fn cmpPredicate(op: *const Operation) ?CmpPredicate {
    const attr = op.getAttrAs(Attribute.DialectAttr, "predicate") orelse return null;
    inline for (
        @typeInfo(CmpPredicate).@"enum".field_names,
        std.meta.tags(CmpPredicate),
    ) |field_name, value| {
        if (std.mem.eql(u8, attr.payload, field_name)) return value;
    }
    return null;
}

fn absInt(value: i64, result_kind: types.ScalarKind) i64 {
    const bits = types.scalarBitWidth(result_kind);
    if (types.scalarKindIsUnsignedInteger(result_kind)) return scalar.unsignedResult(scalar.maskToBits(value, bits), bits);
    return scalar.absWrap(value, bits);
}

fn minMaxInt(kind: ArithOp, lhs: i64, rhs: i64, result_kind: types.ScalarKind) i64 {
    const bits = types.scalarBitWidth(result_kind);
    if (types.scalarKindIsUnsignedInteger(result_kind)) {
        const left = scalar.maskToBits(lhs, bits);
        const right = scalar.maskToBits(rhs, bits);
        const selected = switch (kind) {
            .max => if (left >= right) left else right,
            .min => if (left <= right) left else right,
            else => unreachable,
        };
        return scalar.unsignedResult(selected, bits);
    }

    const left = scalar.truncate(lhs, bits);
    const right = scalar.truncate(rhs, bits);
    return switch (kind) {
        .max => if (left >= right) left else right,
        .min => if (left <= right) left else right,
        else => unreachable,
    };
}

fn canEval(op_ptr: *const anyopaque) bool {
    const op: *const Operation = @ptrCast(@alignCast(op_ptr));
    const kind = classify(op) orelse return false;
    if (kind == .constant) return true;
    if (kind == .addo or kind == .subo or kind == .mulo) return overflowShape(op);
    if (op.getNumResults() != 1) return false;
    if (kind == .cmp) return op.getNumOperands() == 2;
    const result = op.results.items[0].type;
    if (kind == .extract or kind == .any or vectorOf(result) != null) return admitted(op);
    return types.scalarKindFromType(result) != null and kind != .vec_constant;
}

fn admitted(op: *const Operation) bool {
    const operation = std.meta.stringToEnum(admission.Operation, op.name.name[arith_prefix.len..]) orelse
        return false;
    return admission.refuse(operation, admission.OperationView{ .operation = op }) == null;
}

fn vectorOf(typ: ir.Type) ?VectorShape {
    const name = typ.getDialectTypeName() orelse return null;
    const info = types.parseVectorTypeName(name) orelse return null;
    const element = types.scalarKindFromTypeName(info.elem_type_name) orelse return null;
    return .{ .lanes = info.width, .element = element };
}

fn evaluate(
    op_ptr: *const anyopaque,
    operands: []const Attribute,
    eval_ctx: *const EvalContext,
) EvalError!Attribute {
    const layout = eval_ctx.index_layout;
    const op: *const Operation = @ptrCast(@alignCast(op_ptr));
    const kind = classify(op) orelse return error.UnsupportedOperation;
    const ctx = op.getContext();

    if (kind == .constant) return evaluateConstant(op, layout);

    if (kind == .addo or kind == .subo or kind == .mulo) {
        if (!overflowShape(op)) return error.UnsupportedOperation;
        if (operands.len != 2) return error.InvalidOperand;
        const lhs: i128 = intOperand(operands[0]) orelse return error.InvalidOperand;
        const rhs: i128 = intOperand(operands[1]) orelse return error.InvalidOperand;
        const exact = switch (kind) {
            .addo => lhs + rhs,
            .subo => lhs - rhs,
            .mulo => lhs * rhs,
            else => unreachable,
        };
        const wrapped: i64 = @truncate(exact);
        const overflow = exact < std.math.minInt(i64) or exact > std.math.maxInt(i64);
        return ctx.getArrayAttr(&.{
            try makeInt(ctx, wrapped),
            try makeBool(ctx, overflow),
        }) catch error.OutOfMemory;
    }

    if (op.getNumResults() != 1) return error.UnsupportedOperation;
    const operand_kind: ?types.ScalarKind = if (op.getNumOperands() == 0)
        null
    else
        types.scalarKindFromType(op.operands.items[0].value.type);
    if (kind == .extract or kind == .any or vectorOf(op.results.items[0].type) != null) {
        return evaluateVector(op, kind, operands, layout);
    }
    const result_kind = types.scalarKindFromType(op.results.items[0].type) orelse
        return error.UnsupportedOperation;
    return evaluateLane(.{
        .ctx = ctx,
        .kind = kind,
        .result = result_kind,
        .operand = operand_kind orelse result_kind,
        .layout = layout,
        .predicate = cmpPredicate(op),
    }, operands);
}

const Lane = struct {
    ctx: *ir.Context,
    kind: ArithOp,
    result: types.ScalarKind,
    operand: types.ScalarKind,
    predicate: ?CmpPredicate,
    layout: EvalContext.IndexLayout,
};

fn evaluateLane(lane: Lane, operands: []const Attribute) EvalError!Attribute {
    const ctx = lane.ctx;
    const operand = types.physicalKind(lane.operand, lane.layout);
    const result = types.physicalKind(lane.result, lane.layout);
    if (lane.kind == .cmp) {
        if (operands.len != 2) return error.InvalidOperand;
        if (types.scalarKindIsFloat(operand)) {
            return evaluateFloatCmp(ctx, lane.predicate, operands, operand);
        }
        if (operand == .bool) return evaluateBoolCmp(ctx, lane.predicate, operands);
        if (!types.scalarKindIsInteger(operand)) return error.UnsupportedOperation;
        const lhs = intOperand(operands[0]) orelse return error.InvalidOperand;
        const rhs = intOperand(operands[1]) orelse return error.InvalidOperand;
        const predicate = lane.predicate orelse return error.InvalidOperand;
        return makeBool(ctx, predicate_mod.holdsInteger(predicate, operand, lhs, rhs));
    }

    if (lane.kind == .cast) return evaluateCast(ctx, operand, result, operands);
    if (lane.kind == .bitcast) return evaluateBitcast(ctx, operand, result, operands);
    if (types.scalarKindIsFloat(result)) {
        return evaluateFloat(ctx, lane.kind, operands, result);
    }
    if (result == .bool) return evaluateBool(ctx, lane.kind, operands);
    if (!types.scalarKindIsInteger(result)) return error.UnsupportedOperation;
    return evaluateInteger(ctx, lane.kind, operands, result, lane.result);
}

const max_lanes = 16;

fn lanesOf(attr: Attribute, lanes: usize) EvalError![]const Attribute {
    const array = attr.cast(Attribute.ArrayAttr) orelse return error.InvalidOperand;
    const values = array.getValues();
    if (values.len != lanes) return error.InvalidOperand;
    return values;
}

fn movedLane(ctx: *ir.Context, attr: Attribute, kind: types.ScalarKind) EvalError!Attribute {
    if (kind == .bool) return makeBool(ctx, boolOperand(attr) orelse return error.InvalidOperand);
    if (types.scalarKindIsInteger(kind)) {
        return makeCanonicalInt(ctx, intOperand(attr) orelse return error.InvalidOperand, kind);
    }
    return switch (try floatRead(attr, kind)) {
        .exact => |value| makeFloat(ctx, try canonicalFloat(value, kind)),
        .unspecified => attr,
    };
}

fn maskLane(ctx: *ir.Context, holds: bool, kind: types.ScalarKind) EvalError!Attribute {
    if (kind == .bool) return makeBool(ctx, holds);
    if (types.scalarKindIsInteger(kind)) return makeInt(ctx, @intFromBool(holds));
    return switch (kind) {
        .f64 => makeFloat(ctx, @bitCast(@as(u64, @intFromBool(holds)))),
        .f32 => makeFloat(ctx, scalar.float32Carrier(@intFromBool(holds))),
        else => error.UnsupportedOperation,
    };
}

fn evaluateVector(
    op: *const Operation,
    kind: ArithOp,
    operands: []const Attribute,
    layout: EvalContext.IndexLayout,
) EvalError!Attribute {
    const ctx = op.getContext();
    if (kind == .extract) {
        if (operands.len != 1) return error.InvalidOperand;
        const source = try operandVector(op);
        const index = laneIndex(op, source.lanes) orelse return error.InvalidOperand;
        return movedLane(ctx, (try lanesOf(operands[0], source.lanes))[index], types.physicalKind(source.element, layout));
    }
    if (kind == .any) {
        if (operands.len != 1) return error.InvalidOperand;
        const mask = try operandVector(op);
        var holds = false;
        for (try lanesOf(operands[0], mask.lanes)) |lane| {
            holds = holds or (boolOperand(lane) orelse return error.InvalidOperand);
        }
        return makeBool(ctx, holds);
    }
    const shape = vectorOf(op.results.items[0].type).?;
    const element = types.physicalKind(shape.element, layout);
    std.debug.assert(shape.lanes <= max_lanes);
    var out: [max_lanes]Attribute = undefined;
    const lanes = out[0..shape.lanes];
    switch (kind) {
        .vec_constant => @memset(lanes, try evaluateConstantValue(op, element)),
        .splat => {
            if (operands.len != 1) return error.InvalidOperand;
            @memset(lanes, try movedLane(ctx, operands[0], element));
        },
        .insert => {
            if (operands.len != 2) return error.InvalidOperand;
            const index = laneIndex(op, shape.lanes) orelse return error.InvalidOperand;
            for (lanes, try lanesOf(operands[0], shape.lanes)) |*lane, source| {
                lane.* = try movedLane(ctx, source, element);
            }
            lanes[index] = try movedLane(ctx, operands[1], element);
        },
        .vec_shuffle => try shuffleLanes(op, operands, lanes, element),
        .select => try selectLanes(op, operands, lanes, element),
        else => {
            const source = try operandVector(op);
            if (source.lanes != lanes.len) return error.InvalidOperand;
            try laneWise(.{
                .ctx = ctx,
                .kind = if (kind == .vec_cmp) .cmp else kind,
                .result = shape.element,
                .operand = source.element,
                .predicate = if (kind == .vec_cmp) cmpPredicate(op) else null,
                .layout = layout,
            }, operands, lanes);
        },
    }
    return ctx.getArrayAttr(lanes) catch error.OutOfMemory;
}

const VectorShape = struct { lanes: usize, element: types.ScalarKind };

fn operandVector(op: *const Operation) EvalError!VectorShape {
    return vectorOf(op.operands.items[0].value.type) orelse error.UnsupportedOperation;
}

fn selectLanes(
    op: *const Operation,
    operands: []const Attribute,
    lanes: []Attribute,
    element: types.ScalarKind,
) EvalError!void {
    if (operands.len != 3) return error.InvalidOperand;
    const ctx = op.getContext();
    const yes = try lanesOf(operands[1], lanes.len);
    const no = try lanesOf(operands[2], lanes.len);
    if (vectorOf(op.operands.items[0].value.type) == null) {
        const condition = boolOperand(operands[0]) orelse return error.InvalidOperand;
        for (lanes, if (condition) yes else no) |*lane, source| {
            lane.* = try movedLane(ctx, source, element);
        }
        return;
    }
    const mask = try lanesOf(operands[0], lanes.len);
    for (lanes, mask, yes, no) |*lane, holds, left, right| {
        const condition = boolOperand(holds) orelse return error.InvalidOperand;
        lane.* = try movedLane(ctx, if (condition) left else right, element);
    }
}

fn shuffleLanes(
    op: *const Operation,
    operands: []const Attribute,
    lanes: []Attribute,
    element: types.ScalarKind,
) EvalError!void {
    if (operands.len != 1) return error.InvalidOperand;
    const source = try operandVector(op);
    const values = try lanesOf(operands[0], source.lanes);
    var indices: [max_lanes]i64 = undefined;
    const picked = shuffleIndices(op, &indices) orelse return error.InvalidOperand;
    if (picked.len != lanes.len) return error.InvalidOperand;
    for (lanes, picked) |*lane, index| {
        if (index < 0 or index >= source.lanes) return error.InvalidOperand;
        lane.* = try movedLane(op.getContext(), values[@intCast(index)], element);
    }
}

fn laneWise(rule: Lane, operands: []const Attribute, lanes: []Attribute) EvalError!void {
    if (operands.len == 0 or operands.len > 3) return error.InvalidOperand;
    var vectors: [3][]const Attribute = undefined;
    for (operands, vectors[0..operands.len]) |operand, *vector| {
        vector.* = try lanesOf(operand, lanes.len);
    }
    for (lanes, 0..) |*lane, index| {
        var row: [3]Attribute = undefined;
        for (vectors[0..operands.len], row[0..operands.len]) |vector, *cell| cell.* = vector[index];
        const value = try evaluateLane(rule, row[0..operands.len]);
        lane.* = if (rule.kind == .cmp)
            try maskLane(rule.ctx, boolOperand(value).?, rule.result)
        else
            value;
    }
}

fn laneIndex(op: *const Operation, lanes: usize) ?usize {
    const attr = op.getAttrAs(Attribute.IntegerAttr, "index") orelse return null;
    const index = attr.getValue();
    if (index < 0 or index >= lanes) return null;
    return @intCast(index);
}

fn shuffleIndices(op: *const Operation, out: *[max_lanes]i64) ?[]const i64 {
    const attr = op.getAttrAs(Attribute.StringAttr, "indices") orelse return null;
    var chunks = std.mem.splitScalar(u8, attr.value, ',');
    var count: usize = 0;
    while (chunks.next()) |chunk| {
        if (count == out.len) return null;
        out[count] = std.fmt.parseInt(i64, chunk, 10) catch return null;
        count += 1;
    }
    return out[0..count];
}

fn evaluateConstant(op: *const Operation, layout: EvalContext.IndexLayout) EvalError!Attribute {
    if (op.results.items.len != 1) return op.getAttr("value") orelse error.InvalidConstant;
    const kind = types.scalarKindFromType(op.results.items[0].type) orelse
        return op.getAttr("value") orelse error.InvalidConstant;
    return evaluateConstantValue(op, types.physicalKind(kind, layout));
}

fn evaluateConstantValue(op: *const Operation, kind: types.ScalarKind) EvalError!Attribute {
    const attr = op.getAttr("value") orelse return error.InvalidConstant;
    const ctx = op.getContext();
    if (kind == .bool) return makeBool(ctx, boolOperand(attr) orelse return attr);
    if (types.scalarKindIsInteger(kind)) {
        return makeCanonicalInt(ctx, intOperand(attr) orelse return attr, kind);
    }
    if (unspecifiedNanKind(attr) != null) return error.AbstractValueInConstant;
    const float = attr.cast(Attribute.FloatAttr) orelse return attr;
    return makeFloat(ctx, try canonicalFloat(float.getValue(), kind));
}

fn overflowShape(op: *const Operation) bool {
    if (op.getNumOperands() != 2 or op.getNumResults() != 2) return false;
    if (types.scalarKindFromType(op.results.items[0].type) != .i64) return false;
    if (types.scalarKindFromType(op.results.items[1].type) != .bool) return false;
    for (op.getOperandValues()) |operand| {
        if (types.scalarKindFromType(operand.type) != .i64) return false;
    }
    return op.regions.items.len == 0;
}

fn evaluateInteger(
    ctx: *ir.Context,
    kind: ArithOp,
    operands: []const Attribute,
    result_kind: types.ScalarKind,
    declared_kind: types.ScalarKind,
) EvalError!Attribute {
    const bits = types.scalarBitWidth(result_kind);

    if (kind == .select) {
        if (operands.len != 3) return error.InvalidOperand;
        const cond = boolOperand(operands[0]) orelse return error.InvalidOperand;
        const selected = intOperand(if (cond) operands[1] else operands[2]) orelse
            return error.InvalidOperand;
        return makeCanonicalInt(ctx, selected, result_kind);
    }

    switch (kind) {
        .neg, .abs, .not, .popcount => {
            if (operands.len != 1) return error.InvalidOperand;
            const value = intOperand(operands[0]) orelse return error.InvalidOperand;
            const folded: i64 = switch (kind) {
                .neg => scalar.negWrap(value, bits),
                .abs => absInt(value, result_kind),
                .not => scalar.bitNot(value, bits),
                .popcount => @intCast(@popCount(scalar.maskToBits(value, bits))),
                else => unreachable,
            };
            return makeCanonicalInt(ctx, folded, result_kind);
        },
        else => {},
    }

    if (operands.len != 2) return error.InvalidOperand;
    const lhs = intOperand(operands[0]) orelse return error.InvalidOperand;
    const rhs = intOperand(operands[1]) orelse return error.InvalidOperand;
    const folded: i64 = switch (kind) {
        .add => scalar.addWrap(lhs, rhs, bits),
        .sub => scalar.subWrap(lhs, rhs, bits),
        .mul => scalar.mulWrap(lhs, rhs, bits),
        .umulhi => scalar.unsignedResult(@intCast(
            (@as(u128, scalar.maskToBits(lhs, bits)) * scalar.maskToBits(rhs, bits)) >>
                @intCast(types.scalarBitWidth(declared_kind)),
        ), bits),
        .div, .rem => try divide(kind, lhs, rhs, result_kind),
        .max, .min => minMaxInt(kind, lhs, rhs, result_kind),
        .band => scalar.bitAnd(lhs, rhs, bits),
        .bor => scalar.bitOr(lhs, rhs, bits),
        .bxor => scalar.bitXor(lhs, rhs, bits),
        .shl, .shr, .ushr => blk: {
            const typed_count: i64 = @bitCast(scalar.maskToBits(rhs, bits));
            const count = scalar.shiftCount(typed_count, bits) orelse
                return error.InvalidShiftAmount;
            break :blk switch (kind) {
                .shl => scalar.shiftLeftWrap(lhs, count, bits),
                .shr => scalar.shiftRightArithmetic(lhs, count, bits),
                .ushr => scalar.shiftRightLogical(lhs, count, bits),
                else => unreachable,
            };
        },
        else => return error.UnsupportedOperation,
    };
    return makeCanonicalInt(ctx, folded, result_kind);
}

fn divide(kind: ArithOp, lhs: i64, rhs: i64, result_kind: types.ScalarKind) EvalError!i64 {
    const bits = types.scalarBitWidth(result_kind);
    if (scalar.maskToBits(rhs, bits) == 0) return error.DivisionByZero;
    if (types.scalarKindIsUnsignedInteger(result_kind)) return switch (kind) {
        .div => scalar.divTruncUnsignedChecked(lhs, rhs, bits).?,
        .rem => scalar.remTruncUnsignedChecked(lhs, rhs, bits).?,
        else => unreachable,
    };
    return switch (kind) {
        .div => scalar.divTruncChecked(lhs, rhs, bits),
        .rem => scalar.remTruncChecked(lhs, rhs, bits),
        else => unreachable,
    } orelse error.SignedDivisionOverflow;
}

fn floatOperand(attr: Attribute) EvalError!f64 {
    return (attr.cast(Attribute.FloatAttr) orelse return error.InvalidOperand).getValue();
}

const unspecified_nan_name = "arith.unspecified_nan";

pub fn unspecifiedNan(ctx: *ir.Context, kind: types.ScalarKind) EvalError!Attribute {
    std.debug.assert(types.scalarKindIsFloat(kind));
    return ctx.getDialectAttr(unspecified_nan_name, @tagName(kind)) catch error.OutOfMemory;
}

pub fn unspecifiedNanKind(attr: Attribute) ?types.ScalarKind {
    if (!std.mem.eql(u8, attr.abstract.name, unspecified_nan_name)) return null;
    const dialect = attr.cast(Attribute.DialectAttr) orelse return null;
    return std.meta.stringToEnum(types.ScalarKind, dialect.payload);
}

const Float = union(enum) { exact: f64, unspecified };

fn floatRead(attr: Attribute, kind: types.ScalarKind) EvalError!Float {
    if (unspecifiedNanKind(attr)) |held| {
        if (held != kind) return error.InvalidOperand;
        return .unspecified;
    }
    return .{ .exact = try floatOperand(attr) };
}

fn floatNumber(operand: Float, typ: types.ScalarKind) EvalError!?f64 {
    const value = switch (operand) {
        .exact => |value| value,
        .unspecified => return null,
    };
    if (std.math.isNan(value)) return null;
    return try canonicalFloat(value, typ);
}

fn minMaxNumber(kind: ArithOp, lhs: ?f64, rhs: ?f64, typ: types.ScalarKind) f64 {
    switch (kind) {
        .min, .max => {},
        else => unreachable,
    }
    const left = lhs orelse return rhs orelse canonicalNanCarrier(typ);
    const right = rhs orelse return left;
    if (left == right) {
        const left_negative = std.math.signbit(left);
        return if (left_negative == (kind == .min)) left else right;
    }
    const left_less = left < right;
    return if (left_less == (kind == .min)) left else right;
}

fn canonicalNanCarrier(typ: types.ScalarKind) f64 {
    const fraction_bits: u6 = switch (typ) {
        .f16 => 10,
        .bf16 => 7,
        .f32 => 23,
        .f64 => 52,
        else => unreachable,
    };
    const bits = types.canonicalNanBits(typ);
    const sign: u64 = (bits >> @intCast(types.scalarBitWidth(typ) - 1)) << 63;
    const fraction = bits & ((@as(u64, 1) << fraction_bits) - 1);
    const exponent: u64 = 0x7ff0_0000_0000_0000;
    return @bitCast(sign | exponent | (fraction << (52 - fraction_bits)));
}

fn makeFloat(ctx: *ir.Context, value: f64) EvalError!Attribute {
    return ctx.getF64Attr(value) catch error.OutOfMemory;
}

fn evaluateBool(ctx: *ir.Context, kind: ArithOp, operands: []const Attribute) EvalError!Attribute {
    if (kind == .select) {
        if (operands.len != 3) return error.InvalidOperand;
        const condition = boolOperand(operands[0]) orelse return error.InvalidOperand;
        const selected = operands[if (condition) @as(usize, 1) else 2];
        return makeBool(ctx, boolOperand(selected) orelse return error.InvalidOperand);
    }
    if (operands.len == 0) return error.InvalidOperand;
    const lhs = boolOperand(operands[0]) orelse return error.InvalidOperand;
    if (kind == .not and operands.len == 1) return makeBool(ctx, !lhs);
    if (operands.len != 2) return error.InvalidOperand;
    const rhs = boolOperand(operands[1]) orelse return error.InvalidOperand;
    return makeBool(ctx, switch (kind) {
        .band => lhs and rhs,
        .bor => lhs or rhs,
        .bxor => lhs != rhs,
        else => return error.UnsupportedOperation,
    });
}

fn evaluateBoolCmp(
    ctx: *ir.Context,
    predicate: ?CmpPredicate,
    operands: []const Attribute,
) EvalError!Attribute {
    const lhs = boolOperand(operands[0]) orelse return error.InvalidOperand;
    const rhs = boolOperand(operands[1]) orelse return error.InvalidOperand;
    const resolved = predicate orelse return error.InvalidPredicate;
    return makeBool(ctx, predicate_mod.holdsBool(resolved, lhs, rhs) orelse
        return error.InvalidPredicate);
}

fn evaluateFloatCmp(
    ctx: *ir.Context,
    predicate: ?CmpPredicate,
    operands: []const Attribute,
    kind: types.ScalarKind,
) EvalError!Attribute {
    if (!ctx.arithmetic_policy.permitsFloatingValues()) {
        return error.RequiresDynamicInfo;
    }
    const lhs = switch (try floatRead(operands[0], kind)) {
        .exact => |value| try roundedFloat(value, kind),
        .unspecified => std.math.nan(f64),
    };
    const rhs = switch (try floatRead(operands[1], kind)) {
        .exact => |value| try roundedFloat(value, kind),
        .unspecified => std.math.nan(f64),
    };
    const resolved = predicate orelse return error.InvalidPredicate;
    return makeBool(ctx, predicate_mod.holdsFloat(resolved, lhs, rhs) orelse
        return error.InvalidPredicate);
}

fn evaluateFloat(
    ctx: *ir.Context,
    kind: ArithOp,
    operands: []const Attribute,
    typ: types.ScalarKind,
) EvalError!Attribute {
    if (!ctx.arithmetic_policy.permitsFloatingValues()) {
        return error.RequiresDynamicInfo;
    }
    const sign_bit: u64 = 1 << 63;
    switch (kind) {
        .select => {
            if (operands.len != 3) return error.InvalidOperand;
            const condition = boolOperand(operands[0]) orelse return error.InvalidOperand;
            const selected = operands[if (condition) @as(usize, 1) else 2];
            return switch (try floatRead(selected, typ)) {
                .exact => |value| makeFloat(ctx, try canonicalFloat(value, typ)),
                .unspecified => selected,
            };
        },
        .neg, .abs => {
            if (operands.len != 1) return error.InvalidOperand;
            const operand = switch (try floatRead(operands[0], typ)) {
                .exact => |value| value,
                .unspecified => return operands[0],
            };
            const carried: u64 = @bitCast(try canonicalFloat(operand, typ));
            const moved = if (kind == .neg) carried ^ sign_bit else carried & ~sign_bit;
            return makeFloat(ctx, @bitCast(moved));
        },
        .min, .max => {
            if (operands.len != 2) return error.InvalidOperand;
            const lhs = try floatNumber(try floatRead(operands[0], typ), typ);
            const rhs = try floatNumber(try floatRead(operands[1], typ), typ);
            return makeFloat(ctx, minMaxNumber(kind, lhs, rhs, typ));
        },
        else => {},
    }
    const value = switch (typ) {
        .f16 => try floatArithmetic(f16, typ, kind, operands),
        .f32 => try floatArithmetic(f32, typ, kind, operands),
        .f64 => try floatArithmetic(f64, typ, kind, operands),
        else => return error.UnsupportedOperation,
    };
    return makeFloat(ctx, value orelse return unspecifiedNan(ctx, typ));
}

fn typedFloat(comptime T: type, typ: types.ScalarKind, attr: Attribute) EvalError!?T {
    const carried = switch (try floatRead(attr, typ)) {
        .exact => |value| value,
        .unspecified => return null,
    };
    if (T == f16) return @as(f16, @bitCast(scalar.float16Bits(carried)));
    if (T == f32) return @as(f32, @bitCast(scalar.float32Bits(carried)));
    return carried;
}

fn floatArithmetic(
    comptime T: type,
    typ: types.ScalarKind,
    kind: ArithOp,
    operands: []const Attribute,
) EvalError!?f64 {
    switch (kind) {
        .sqrt, .floor, .round, .trunc => {
            if (operands.len != 1) return error.InvalidOperand;
            const lhs = try typedFloat(T, typ, operands[0]) orelse return null;
            const result: T = if (T == f16) blk: {
                const wide: f64 = lhs;
                const done: f64 = switch (kind) {
                    .sqrt => @sqrt(wide),
                    .floor => @floor(wide),
                    .round => @round(wide),
                    .trunc => @trunc(wide),
                    else => unreachable,
                };
                break :blk @floatCast(done);
            } else switch (kind) {
                .sqrt => @sqrt(lhs),
                .floor => @floor(lhs),
                .round => @round(lhs),
                .trunc => @trunc(lhs),
                else => unreachable,
            };
            return if (std.math.isNan(result)) null else result;
        },
        .add, .sub, .mul, .div => {
            if (operands.len != 2) return error.InvalidOperand;
            const lhs = try typedFloat(T, typ, operands[0]);
            const rhs = try typedFloat(T, typ, operands[1]);
            const left = lhs orelse return null;
            const right = rhs orelse return null;
            const result: T = switch (kind) {
                .add => left + right,
                .sub => left - right,
                .mul => left * right,
                .div => left / right,
                else => unreachable,
            };
            return if (std.math.isNan(result)) null else result;
        },
        .fma => {
            if (operands.len != 3) return error.InvalidOperand;
            const a = try typedFloat(T, typ, operands[0]);
            const b = try typedFloat(T, typ, operands[1]);
            const c = try typedFloat(T, typ, operands[2]);
            const x = a orelse return null;
            const y = b orelse return null;
            const z = c orelse return null;
            const result: T = if (T == f16)
                @floatCast(@mulAdd(f64, @as(f64, x), @as(f64, y), @as(f64, z)))
            else
                @mulAdd(T, x, y, z);
            return if (std.math.isNan(result)) null else result;
        },
        else => return error.UnsupportedOperation,
    }
}

pub fn roundedFloat(value: f64, kind: types.ScalarKind) EvalError!f64 {
    return switch (kind) {
        .f16 => @as(f16, @floatCast(value)),
        .bf16 => scalar.roundBfloat(value),
        .f32 => @as(f32, @floatCast(value)),
        .f64 => value,
        else => error.UnsupportedOperation,
    };
}

fn integerValue(value: i64, kind: types.ScalarKind) i128 {
    const bits = types.scalarBitWidth(kind);
    return if (types.scalarKindIsUnsignedInteger(kind))
        scalar.maskToBits(value, bits)
    else
        scalar.truncate(value, bits);
}

fn integerFloat(value: i128, kind: types.ScalarKind) EvalError!f64 {
    return switch (kind) {
        .f16 => @as(f16, @floatFromInt(value)),
        .f32 => @as(f32, @floatFromInt(value)),
        .f64 => @floatFromInt(value),
        .bf16 => scalar.integerBfloat(value),
        else => error.UnsupportedOperation,
    };
}

fn evaluateCast(
    ctx: *ir.Context,
    source: types.ScalarKind,
    result: types.ScalarKind,
    operands: []const Attribute,
) EvalError!Attribute {
    if (operands.len != 1) return error.InvalidOperand;
    if (source == .bool or result == .bool) {
        if (source != result) return error.UnsupportedOperation;
        return makeBool(ctx, boolOperand(operands[0]) orelse return error.InvalidOperand);
    }
    if (types.scalarKindIsFloat(source) or types.scalarKindIsFloat(result)) {
        if (!ctx.arithmetic_policy.permitsFloatingValues()) {
            return error.RequiresDynamicInfo;
        }
    }
    if (types.scalarKindIsInteger(source)) {
        const raw = intOperand(operands[0]) orelse return error.InvalidOperand;
        const value = integerValue(raw, source);
        if (types.scalarKindIsFloat(result)) {
            return makeFloat(ctx, try integerFloat(value, result));
        }
        const bits: u64 = @truncate(@as(u128, @bitCast(value)));
        const narrowed = scalar.unsignedResult(bits, types.scalarBitWidth(result));
        const result_value = if (types.scalarKindIsUnsignedInteger(result))
            narrowed
        else
            scalar.truncate(narrowed, types.scalarBitWidth(result));
        return makeInt(ctx, result_value);
    }
    if (types.scalarKindIsFloat(source) and types.scalarKindIsInteger(result)) {
        const operand = switch (try floatRead(operands[0], source)) {
            .exact => |value| value,
            .unspecified => return error.InvalidFloatToInteger,
        };
        const value = try roundedFloat(operand, source);
        const integer = scalar.floatToInt(
            value,
            types.scalarBitWidth(result),
            types.scalarKindIsSignedInteger(result),
        ) orelse return error.InvalidFloatToInteger;
        return makeInt(ctx, integer);
    }
    if (types.scalarKindIsFloat(source) and types.scalarKindIsFloat(result)) {
        const operand = switch (try floatRead(operands[0], source)) {
            .exact => |value| value,
            .unspecified => return if (source == result) operands[0] else unspecifiedNan(ctx, result),
        };
        if (source == result) return makeFloat(ctx, try canonicalFloat(operand, source));
        const value = try roundedFloat(operand, source);
        if (std.math.isNan(value)) return unspecifiedNan(ctx, result);
        return makeFloat(ctx, try roundedFloat(value, result));
    }
    return error.UnsupportedOperation;
}

fn evaluateBitcast(
    ctx: *ir.Context,
    source: types.ScalarKind,
    result: types.ScalarKind,
    operands: []const Attribute,
) EvalError!Attribute {
    if (operands.len != 1) return error.InvalidOperand;
    if (types.scalarBitWidth(source) != types.scalarBitWidth(result)) return error.InvalidOperand;
    if (types.scalarKindIsFloat(source) or types.scalarKindIsFloat(result)) {
        if (!ctx.arithmetic_policy.permitsFloatingValues()) {
            return error.RequiresDynamicInfo;
        }
    }
    const bits: u64 = if (source == .bool)
        @intFromBool(boolOperand(operands[0]) orelse return error.InvalidOperand)
    else if (types.scalarKindIsInteger(source))
        scalar.maskToBits(intOperand(operands[0]) orelse return error.InvalidOperand, types.scalarBitWidth(source))
    else if (types.scalarKindIsFloat(source)) blk: {
        const operand = switch (try floatRead(operands[0], source)) {
            .exact => |value| value,
            .unspecified => return if (source == result) operands[0] else error.RequiresDynamicInfo,
        };
        break :blk switch (source) {
            .f16 => scalar.float16Bits(operand),
            .bf16 => scalar.bfloat16Bits(operand),
            .f32 => scalar.float32Bits(operand),
            .f64 => @bitCast(operand),
            else => return error.UnsupportedOperation,
        };
    } else return error.UnsupportedOperation;

    if (result == .bool) return makeBool(ctx, (bits & 1) != 0);
    if (types.scalarKindIsInteger(result)) return makeCanonicalInt(ctx, @bitCast(bits), result);
    return switch (result) {
        .f16 => makeFloat(ctx, scalar.float16Carrier(@truncate(bits))),
        .bf16 => makeFloat(ctx, scalar.bfloat16Carrier(@truncate(bits))),
        .f32 => makeFloat(ctx, scalar.float32Carrier(@truncate(bits))),
        .f64 => makeFloat(ctx, @bitCast(bits)),
        else => error.UnsupportedOperation,
    };
}

const evaluatable_vtable = interfaces.Evaluatable.VTable{
    .canEval = canEval,
    .evaluate = evaluate,
};

pub fn fallback(op: *const Operation) ?*const anyopaque {
    _ = op;
    return &evaluatable_vtable;
}
