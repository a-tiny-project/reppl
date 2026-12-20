const std = @import("std");
const gpu_abi = @import("gpu_abi");
const core = @import("accy_kernel_model").core;
const control = @import("../preparation/root.zig").control;

pub fn fromParameters(
    allocator: std.mem.Allocator,
    params: []const core.Param,
    suffix: []const gpu_abi.ScalarArgument,
) ![]control.Argument {
    return buildArguments(allocator, params, suffix, false);
}

pub fn fromTargetParameters(
    allocator: std.mem.Allocator,
    format: gpu_abi.ArtifactFormat,
    params: []const core.Param,
    suffix: []const gpu_abi.ScalarArgument,
) ![]control.Argument {
    return buildArguments(allocator, params, suffix, format.usesHostLoopLaunch());
}

fn buildArguments(
    allocator: std.mem.Allocator,
    params: []const core.Param,
    suffix: []const gpu_abi.ScalarArgument,
    banked: bool,
) ![]control.Argument {
    const count = try std.math.add(usize, params.len, suffix.len);
    const arguments = try allocator.alloc(control.Argument, count);
    errdefer allocator.free(arguments);
    try writeArguments(arguments, params, suffix, banked);
    return arguments;
}

pub fn writeTargetParameters(
    arguments: []control.Argument,
    format: gpu_abi.ArtifactFormat,
    params: []const core.Param,
    suffix: []const gpu_abi.ScalarArgument,
) !void {
    try writeArguments(arguments, params, suffix, format.usesHostLoopLaunch());
}

fn writeArguments(
    arguments: []control.Argument,
    params: []const core.Param,
    suffix: []const gpu_abi.ScalarArgument,
    banked: bool,
) !void {
    if (arguments.len != try std.math.add(usize, params.len, suffix.len)) {
        return error.InvalidArtifact;
    }
    var buffer_count: u32 = 0;
    for (params) |param| if (param == .buffer) {
        buffer_count += 1;
    };
    var buffers: u32 = 0;
    var scalars: u32 = 0;
    for (params, 0..) |param, index| {
        const position = if (banked) switch (param) {
            .buffer => buffers,
            .scalar => buffer_count + scalars,
        } else std.math.cast(u32, index) orelse return error.InvalidArtifact;
        arguments[position] = .{
            .argument_index = position,
            .bank = switch (param) {
                .buffer => .{ .buffer = buffers },
                .scalar => .{ .scalar = scalars },
            },
            .dtype = switch (param) {
                .buffer => |buffer| buffer.dtype,
                .scalar => |dtype| dtype,
            },
        };
        switch (param) {
            .buffer => buffers += 1,
            .scalar => scalars += 1,
        }
    }
    for (suffix, params.len..) |value, index| {
        arguments[index] = .{
            .argument_index = std.math.cast(u32, index) orelse return error.InvalidArtifact,
            .bank = .{ .scalar = scalars },
            .dtype = scalarType(value),
        };
        scalars += 1;
    }
}

pub fn scalarType(value: gpu_abi.ScalarArgument) gpu_abi.DType {
    return switch (value) {
        .i32 => .i32,
        .u32 => .u32,
        .i64 => .i64,
        .u64 => .u64,
        .f32 => .f32,
        .f64 => .f64,
    };
}

pub fn countScalar(dtype: gpu_abi.DType, value: u64) !gpu_abi.ScalarArgument {
    return switch (dtype) {
        .i32 => .{ .i32 = std.math.cast(i32, value) orelse
            return error.LaunchArgumentMismatch },
        .u32 => .{ .u32 = std.math.cast(u32, value) orelse
            return error.LaunchArgumentMismatch },
        else => error.InvalidArtifact,
    };
}

pub const ScalarInputs = struct {
    supplied: bool,
    runtime_count: u32,
    defaults: []const gpu_abi.ScalarArgument,
    static: []const gpu_abi.ScalarArgument,
    count: ?gpu_abi.ScalarArgument = null,
};

pub fn launchScalars(
    allocator: std.mem.Allocator,
    inputs: ScalarInputs,
) ![]control.ScalarBinding {
    const prefix: u32 = @intFromBool(inputs.count != null);
    const runtime_count = if (inputs.supplied) inputs.runtime_count else 0;
    const dynamic_count = try std.math.add(usize, prefix, runtime_count);
    const total = try std.math.add(usize, dynamic_count, inputs.static.len);
    const scalars = try allocator.alloc(control.ScalarBinding, total);
    errdefer allocator.free(scalars);
    if (inputs.count) |count| {
        scalars[0] = .{ .index = 0, .expression = .{ .literal = count } };
    }
    for (scalars[prefix..][0..runtime_count], 0..) |*scalar, bank| {
        scalar.* = .{
            .index = std.math.cast(u32, prefix + bank) orelse return error.InvalidArtifact,
            .expression = .{ .runtime_argument = .{
                .index = std.math.cast(u32, bank) orelse return error.InvalidArtifact,
                .default_value = if (bank < inputs.defaults.len) inputs.defaults[bank] else null,
            } },
        };
    }
    const start = dynamic_count;
    const static_bank = try std.math.add(u32, prefix, inputs.runtime_count);
    for (inputs.static, scalars[start..], static_bank..) |value, *scalar, bank| {
        scalar.* = .{
            .index = std.math.cast(u32, bank) orelse return error.InvalidArtifact,
            .expression = .{ .literal = value },
        };
    }
    return scalars;
}
