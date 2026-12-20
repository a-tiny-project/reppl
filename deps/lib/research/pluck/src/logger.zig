const builtin = @import("builtin");

const std_log = if (builtin.os.tag == .freestanding) struct {
    pub fn warn(comptime fmt: []const u8, args: anytype) void {
        _ = fmt;
        _ = args;
    }

    pub fn err(comptime fmt: []const u8, args: anytype) void {
        _ = fmt;
        _ = args;
    }

    pub fn info(comptime fmt: []const u8, args: anytype) void {
        _ = fmt;
        _ = args;
    }
} else @import("std").log;

pub fn warn(comptime fmt: []const u8, args: anytype) void {
    std_log.warn(fmt, args);
}

pub fn err(comptime fmt: []const u8, args: anytype) void {
    std_log.err(fmt, args);
}

pub fn info(comptime fmt: []const u8, args: anytype) void {
    std_log.info(fmt, args);
}
