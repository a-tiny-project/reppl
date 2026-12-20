const std = @import("std");
const artifact = @import("artifact/root.zig");

const Signature = artifact.Signature;
const ValueType = artifact.ValueType;

pub fn ofZigFunction(comptime FunctionPointer: type) Signature {
    return comptime derive(FunctionPointer);
}

fn derive(comptime FunctionPointer: type) Signature {
    const name = @typeName(FunctionPointer);
    const function = switch (@typeInfo(FunctionPointer)) {
        .pointer => |pointer| switch (@typeInfo(pointer.child)) {
            .@"fn" => |function| function,
            else => @compileError(name ++ " does not point to a function"),
        },
        else => @compileError(name ++ " is not a function pointer"),
    };
    if (!function.attrs.@"callconv".eql(.c)) @compileError(name ++ " is not callconv(.c)");
    if (function.attrs.varargs) @compileError(name ++ " is variadic");
    if (function.is_generic) @compileError(name ++ " is generic");
    var parameter_types: [function.param_types.len]ValueType = undefined;
    for (function.param_types, &parameter_types) |parameter_type, *value_type| {
        value_type.* = zigValueType(parameter_type.?);
    }
    const Return = function.return_type.?;
    const result_types: []const ValueType = switch (@typeInfo(Return)) {
        .void => &.{},
        .@"struct" => &zigProductTypes(Return),
        else => &.{zigValueType(Return)},
    };
    return Signature.init(&parameter_types, result_types) catch |err| {
        @compileError(name ++ ": " ++ @errorName(err));
    };
}

fn zigValueType(comptime T: type) ValueType {
    const missing = @typeName(T) ++ " has no boundary type";
    if (T == usize) return .{ .scalar = .index };
    if (T == isize) @compileError(missing ++ "; use i64");
    return switch (@typeInfo(T)) {
        .bool => .{ .scalar = .bool },
        .int => |int| .{ .scalar = switch (int.bits) {
            8 => if (int.signedness == .signed) .i8 else .u8,
            16 => if (int.signedness == .signed) .i16 else .u16,
            32 => if (int.signedness == .signed) .i32 else .u32,
            64 => if (int.signedness == .signed) .i64 else .u64,
            else => @compileError(missing),
        } },
        .float => |float| .{ .scalar = switch (float.bits) {
            32 => .f32,
            64 => .f64,
            else => @compileError(missing),
        } },
        .pointer => |pointer| if (pointer.size == .slice) @compileError(missing) else .memref,
        .optional => |optional| switch (@typeInfo(optional.child)) {
            .pointer => |pointer| if (pointer.size == .slice) @compileError(missing) else .memref,
            else => @compileError(missing),
        },
        else => @compileError(missing),
    };
}

fn zigProductTypes(
    comptime Product: type,
) [@typeInfo(Product).@"struct".field_names.len]ValueType {
    if (comptime productLayoutError(Product)) |message| @compileError(message);
    const product = @typeInfo(Product).@"struct";
    var types: [product.field_names.len]ValueType = undefined;
    inline for (product.field_types, &types) |Field, *slot| slot.* = zigValueType(Field);
    return types;
}

fn productLayoutError(comptime Product: type) ?[]const u8 {
    const product = @typeInfo(Product).@"struct";
    const name = @typeName(Product);
    if (product.layout != .@"extern") return name ++ " is not extern";
    inline for (product.field_names, 0..) |field, index| {
        const offset = @offsetOf(Product, field);
        if (offset != 8 * index) return std.fmt.comptimePrint(
            "{s}.{s} starts at byte {d}, not {d}",
            .{ name, field, offset, 8 * index },
        );
    }
    const size = 8 * product.field_names.len;
    if (@sizeOf(Product) == size) return null;
    return std.fmt.comptimePrint("{s} spans {d} bytes, not {d}", .{ name, @sizeOf(Product), size });
}

const SampleProduct = extern struct {
    sum: i64,
    scale: f64,
    narrow: i32 align(8),
    below: bool align(8),
};

const OverAlignedProduct = extern struct {
    value: i64 align(32),
};
