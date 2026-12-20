const std = @import("std");
const builtin = @import("builtin");

pub fn timestamp() i64 {
    return @intCast(@divTrunc(nanoTimestamp(), std.time.ns_per_s));
}

pub fn milliTimestamp() i64 {
    return @intCast(@divTrunc(nanoTimestamp(), std.time.ns_per_ms));
}

pub fn microTimestamp() i64 {
    return @intCast(@divTrunc(nanoTimestamp(), std.time.ns_per_us));
}

pub fn nanoTimestamp() i128 {
    if (comptime builtin.os.tag == .freestanding) return 0;
    return std.Io.Clock.real.now(std.Options.debug_io).nanoseconds;
}
