const std = @import("std");

pub const ScalarType = enum(u8) {
    i8 = 1,
    i16 = 2,
    i32 = 3,
    i64 = 4,
    u8 = 5,
    u16 = 6,
    u32 = 7,
    u64 = 8,
    index = 9,
    bool = 10,
    f32 = 11,
    f64 = 12,
};

pub const VectorType = struct {
    element: ScalarType,
    lanes: u8,

    pub const max_lanes = 16;
};

pub const ValueKind = enum(u8) {
    scalar = 1,
    memref = 2,
    vector = 3,
};

pub const ValueType = union(ValueKind) {
    scalar: ScalarType,
    memref,
    vector: VectorType,

    pub fn isValid(self: ValueType) bool {
        return switch (self) {
            .scalar, .memref => true,
            .vector => |vector| vector.lanes != 0 and vector.lanes <= VectorType.max_lanes,
        };
    }

    pub fn eql(self: ValueType, other: ValueType) bool {
        return std.meta.eql(self, other);
    }
};

pub const SignatureError = error{ TooManyParameters, TooManyResults, InvalidValueType };

pub const Signature = struct {
    parameter_count: u8 = 0,
    result_count: u8 = 0,
    parameter_types: [max_parameters]ValueType = @splat(.memref),
    result_types: [max_results]ValueType = @splat(.memref),

    pub const max_parameters = 64;
    pub const max_results = 16;

    comptime {
        std.debug.assert(max_parameters <= std.math.maxInt(u8));
        std.debug.assert(max_results <= std.math.maxInt(u8));
        std.debug.assert(VectorType.max_lanes <= std.math.maxInt(u8));
    }

    pub fn init(
        parameter_types: []const ValueType,
        result_types: []const ValueType,
    ) SignatureError!Signature {
        if (parameter_types.len > max_parameters) return error.TooManyParameters;
        if (result_types.len > max_results) return error.TooManyResults;
        for (parameter_types) |value_type| {
            if (!value_type.isValid()) return error.InvalidValueType;
        }
        for (result_types) |value_type| {
            if (!value_type.isValid()) return error.InvalidValueType;
        }
        var signature = Signature{
            .parameter_count = @intCast(parameter_types.len),
            .result_count = @intCast(result_types.len),
        };
        @memcpy(signature.parameter_types[0..parameter_types.len], parameter_types);
        @memcpy(signature.result_types[0..result_types.len], result_types);
        std.debug.assert(signature.parameters().len == parameter_types.len);
        std.debug.assert(signature.results().len == result_types.len);
        std.debug.assert(signature.isValid());
        return signature;
    }

    pub fn parameters(self: *const Signature) []const ValueType {
        std.debug.assert(self.parameter_count <= max_parameters);
        return self.parameter_types[0..self.parameter_count];
    }

    pub fn results(self: *const Signature) []const ValueType {
        std.debug.assert(self.result_count <= max_results);
        return self.result_types[0..self.result_count];
    }

    pub fn isValid(self: *const Signature) bool {
        if (self.parameter_count > max_parameters) return false;
        if (self.result_count > max_results) return false;
        for (self.parameter_types[0..self.parameter_count]) |value_type| {
            if (!value_type.isValid()) return false;
        }
        for (self.result_types[0..self.result_count]) |value_type| {
            if (!value_type.isValid()) return false;
        }
        return true;
    }

    pub fn eql(self: *const Signature, other: *const Signature) bool {
        return typesEql(self.parameters(), other.parameters()) and
            typesEql(self.results(), other.results());
    }
};

fn typesEql(left: []const ValueType, right: []const ValueType) bool {
    if (left.len != right.len) return false;
    for (left, right) |left_type, right_type| {
        if (!left_type.eql(right_type)) return false;
    }
    return true;
}
