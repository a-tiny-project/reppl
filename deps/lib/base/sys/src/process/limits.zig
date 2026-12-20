const std = @import("std");
const builtin = @import("builtin");
const posix = std.posix;
const control = @import("control.zig");

const has_descriptor_limit = switch (builtin.os.tag) {
    .windows, .wasi, .freestanding => false,
    else => true,
};

const is_darwin = switch (builtin.os.tag) {
    .driverkit, .ios, .maccatalyst, .macos, .tvos, .visionos, .watchos => true,
    else => false,
};

pub const DescriptorLimits = struct {
    soft: u64,
    hard: u64,
    ceiling: u64,
};

pub const DescriptorLimitError = error{
    UnsupportedPlatform,
    CeilingUnavailable,
    LimitTooBig,
    PermissionDenied,
    Unexpected,
};

pub fn descriptorLimits() DescriptorLimitError!DescriptorLimits {
    if (comptime !has_descriptor_limit) return error.UnsupportedPlatform;
    const limits = try posix.getrlimit(.NOFILE);
    return .{
        .soft = limits.cur,
        .hard = limits.max,
        .ceiling = @min(limits.max, try perProcessMaximum()),
    };
}

pub fn setDescriptorSoftLimit(soft: u64) DescriptorLimitError!void {
    if (comptime !has_descriptor_limit) return error.UnsupportedPlatform;
    const limits = try descriptorLimits();
    if (soft > limits.ceiling) return error.LimitTooBig;
    try posix.setrlimit(.NOFILE, .{ .cur = soft, .max = limits.hard });
}

fn perProcessMaximum() DescriptorLimitError!u64 {
    if (comptime !is_darwin) return std.math.maxInt(u64);
    var value: c_int = 0;
    const size = control.systemControl("kern.maxfilesperproc", &value) catch
        return error.CeilingUnavailable;
    if (size != @sizeOf(c_int) or value <= 0) return error.CeilingUnavailable;
    return @intCast(value);
}
