const artifact = @import("artifact/root.zig");

const Signature = artifact.Signature;
const ScalarType = artifact.ScalarType;
const ValueType = artifact.ValueType;
const VectorType = artifact.VectorType;

pub const Vector = struct {
    element: ScalarType,
    lanes: u8,
    bits: [VectorType.max_lanes]u64,
};

pub const Value = union(enum) {
    i8: i8,
    i16: i16,
    i32: i32,
    i64: i64,
    u8: u8,
    u16: u16,
    u32: u32,
    u64: u64,
    index: u64,
    bool: bool,
    f32: f32,
    f64: f64,
    memref: usize,
    vector: Vector,

    pub fn valueType(self: Value) ValueType {
        return switch (self) {
            .memref => .memref,
            .vector => |vector| .{
                .vector = .{ .element = vector.element, .lanes = vector.lanes },
            },
            inline else => |_, tag| .{ .scalar = @field(ScalarType, @tagName(tag)) },
        };
    }
};

pub fn check(
    signature: *const Signature,
    args: []const Value,
    results: []const Value,
) error{SignatureMismatch}!void {
    if (args.len != signature.parameter_count) return error.SignatureMismatch;
    if (results.len != signature.result_count) return error.SignatureMismatch;
    for (args, signature.parameters()) |arg, parameter| {
        if (!arg.valueType().eql(parameter)) return error.SignatureMismatch;
    }
}

pub fn agrees(signature: *const Signature, args: []const Value, results: []const Value) bool {
    check(signature, args, results) catch return false;
    return true;
}
