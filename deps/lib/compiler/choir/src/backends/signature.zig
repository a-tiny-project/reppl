const std = @import("std");
const choir_load = @import("choir_load");
const ir = @import("core");
const dialects = @import("dialects");

const Signature = choir_load.artifact.Signature;
const ScalarType = choir_load.artifact.ScalarType;
const ValueType = choir_load.artifact.ValueType;

pub const Error = error{ TooManyParameters, TooManyResults, UnsupportedType };

pub fn ofFunction(func: *ir.Operation) Error!Signature {
    std.debug.assert(std.mem.eql(u8, func.name.name, dialects.FuncDialect.FuncOp.operation_name));
    const arguments = func.getRegion(0).?.getEntryBlock().?.arguments.items;
    const results = func.results.items;
    if (arguments.len > Signature.max_parameters) return error.TooManyParameters;
    if (results.len > Signature.max_results) return error.TooManyResults;
    var parameter_types: [Signature.max_parameters]ValueType = undefined;
    for (arguments, parameter_types[0..arguments.len]) |argument, *value_type| {
        value_type.* = try valueTypeOf(argument.type);
    }
    var result_types: [Signature.max_results]ValueType = undefined;
    for (results, result_types[0..results.len]) |result, *value_type| {
        value_type.* = try valueTypeOf(result.type);
    }
    const signature = Signature.init(
        parameter_types[0..arguments.len],
        result_types[0..results.len],
    ) catch unreachable;
    std.debug.assert(signature.parameters().len == arguments.len);
    std.debug.assert(signature.results().len == results.len);
    return signature;
}

pub fn valueTypeOf(ty: ir.Type) error{UnsupportedType}!ValueType {
    const name = ty.getDialectTypeName() orelse return error.UnsupportedType;
    if (std.mem.eql(u8, name, dialects.MemrefDialect.name)) return .memref;
    if (dialects.arith.parseVectorTypeName(name)) |vector| {
        const kind = dialects.arith.scalarKindFromTypeName(vector.elem_type_name).?;
        const lanes = std.math.cast(u8, vector.width) orelse return error.UnsupportedType;
        const element = try scalarOf(kind);
        const value_type = ValueType{ .vector = .{ .element = element, .lanes = lanes } };
        if (!value_type.isValid()) return error.UnsupportedType;
        return value_type;
    }
    const kind = dialects.arith.scalarKindFromTypeName(name) orelse return error.UnsupportedType;
    return .{ .scalar = try scalarOf(kind) };
}

fn scalarOf(kind: dialects.arith.ScalarKind) error{UnsupportedType}!ScalarType {
    return switch (kind) {
        .f16, .bf16 => error.UnsupportedType,
        inline else => |tag| @field(ScalarType, @tagName(tag)),
    };
}
