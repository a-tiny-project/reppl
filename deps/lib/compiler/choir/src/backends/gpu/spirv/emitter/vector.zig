const choir = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
};
const scalar = @import("scalar.zig");
const SpirvOp = @import("ops.zig").SpirvOp;

const ir = choir.ir;
const arith = choir.dialects.arith;
const ArithDialect = arith.ArithDialect;

pub const min_lanes = 2;
pub const max_lanes = 4;

pub const Shape = struct {
    element: scalar.Kind,
    lanes: u32,
};

pub fn shapeOf(ty: ir.Type) ?Shape {
    const name = ty.getDialectTypeName() orelse return null;
    const info = arith.parseVectorTypeName(name) orelse return null;
    if (info.width < min_lanes or info.width > max_lanes) return null;
    const element = scalar.kindFromName(info.elem_type_name) orelse return null;
    return .{ .element = element, .lanes = info.width };
}

fn vectorType(self: anytype, value: *ir.Value) !struct { Shape, u32 } {
    const shape = shapeOf(value.type) orelse return error.UnsupportedType;
    return .{ shape, try self.getVectorType(shape.element, shape.lanes) };
}

fn lane(index: ?i64, lanes: u32) !u32 {
    const value = index orelse return error.MissingAttribute;
    if (value < 0 or value >= lanes) return error.InvalidModule;
    return @intCast(value);
}

pub fn emitSplat(self: anytype, op: *ir.Operation) !void {
    const result = op.getResult(0) orelse return error.UnsupportedOperation;
    const shape, const type_id = try vectorType(self, result);
    const input = op.getOperand(0) orelse return error.UnsupportedOperation;
    if (scalar.kindFromType(input.type) != shape.element) return error.UnsupportedType;
    const input_id = try self.getValue(input);
    const result_id = self.builder.newId();
    var words: [2 + max_lanes]u32 = undefined;
    words[0] = type_id;
    words[1] = result_id;
    @memset(words[2..][0..shape.lanes], input_id);
    const operands = words[0 .. 2 + shape.lanes];
    try self.builder.emit(&self.builder.functions, SpirvOp.CompositeConstruct, operands);
    try self.bindValue(result, result_id);
}

pub fn emitExtract(self: anytype, op: *ir.Operation) !void {
    const extract = ArithDialect.ExtractOp{ .op = op };
    const vector = extract.getVector();
    const shape = shapeOf(vector.type) orelse return error.UnsupportedType;
    const result = extract.getResult();
    if (scalar.kindFromType(result.type) != shape.element) return error.UnsupportedType;
    const index = try lane(extract.getIndex(), shape.lanes);
    const result_id = self.builder.newId();
    try self.builder.emit(&self.builder.functions, SpirvOp.CompositeExtract, &.{
        try self.getTypeForValue(result),
        result_id,
        try self.getValue(vector),
        index,
    });
    try self.bindValue(result, result_id);
}

pub fn emitInsert(self: anytype, op: *ir.Operation) !void {
    const insert = ArithDialect.InsertOp{ .op = op };
    const result = insert.getResult();
    const shape, const type_id = try vectorType(self, result);
    const lane_value = insert.getScalar();
    if (scalar.kindFromType(lane_value.type) != shape.element) return error.UnsupportedType;
    const index = try lane(insert.getIndex(), shape.lanes);
    const result_id = self.builder.newId();
    try self.builder.emit(&self.builder.functions, SpirvOp.CompositeInsert, &.{
        type_id,
        result_id,
        try self.getValue(lane_value),
        try self.getValue(insert.getVector()),
        index,
    });
    try self.bindValue(result, result_id);
}
