const std = @import("std");
const builtin = @import("builtin");

const linux = std.os.linux;
const native_os = builtin.os.tag;

pub const niceness_max: u8 = 19;
pub const niceness_min: i8 = -20;

pub const PriorityError = error{
    UnsupportedPlatform,
    Unexpected,
};

pub fn currentNiceness() PriorityError!i8 {
    switch (native_os) {
        .linux => {
            const rc = linux.syscall2(.getpriority, process_scope, 0);
            if (linux.errno(rc) != .SUCCESS) return error.Unexpected;
            const encoded: isize = @bitCast(rc);
            if (encoded < 1 or encoded > 40) return error.Unexpected;
            return @intCast(20 - encoded);
        },
        .macos => {
            std.c._errno().* = 0;
            const value = darwin.getpriority(process_scope, 0);
            if (std.c._errno().* != 0) return error.Unexpected;
            if (value < -20 or value > niceness_max) return error.Unexpected;
            return @intCast(value);
        },
        else => return error.UnsupportedPlatform,
    }
}

pub const NicenessError = error{
    UnsupportedPlatform,
    ProcessNotFound,
    AccessDenied,
    PermissionDenied,
    InvalidArgument,
    Unexpected,
};

pub fn nicenessOf(process_id: i32) NicenessError!i8 {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    const rc = linux.syscall2(.getpriority, process_scope, processArgument(process_id));
    try nicenessFailure(rc);
    const encoded: isize = @bitCast(rc);
    if (encoded < 1 or encoded > 40) return error.Unexpected;
    return @intCast(20 - encoded);
}

pub fn setNicenessOf(process_id: i32, niceness: i8) NicenessError!void {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    if (niceness < niceness_min or niceness > niceness_max) return error.InvalidArgument;
    const value: usize = @bitCast(@as(isize, niceness));
    try nicenessFailure(linux.syscall3(.setpriority, process_scope, processArgument(process_id), value));
}

fn processArgument(process_id: i32) usize {
    return @bitCast(@as(isize, process_id));
}

fn nicenessFailure(rc: usize) NicenessError!void {
    return switch (linux.errno(rc)) {
        .SUCCESS => {},
        .SRCH => error.ProcessNotFound,
        .ACCES => error.AccessDenied,
        .PERM => error.PermissionDenied,
        .INVAL => error.InvalidArgument,
        else => error.Unexpected,
    };
}

pub fn lowerPriority(niceness: u8) PriorityError!void {
    std.debug.assert(niceness <= niceness_max);
    const current = try currentNiceness();
    if (current >= niceness) return;
    switch (native_os) {
        .linux => {
            const rc = linux.syscall3(.setpriority, process_scope, 0, niceness);
            if (linux.errno(rc) != .SUCCESS) return error.Unexpected;
        },
        .macos => {
            if (darwin.setpriority(process_scope, 0, niceness) != 0) return error.Unexpected;
        },
        else => return error.UnsupportedPlatform,
    }
    std.debug.assert(try currentNiceness() == niceness);
}

pub fn backgroundThread() PriorityError!void {
    switch (native_os) {
        .linux => try lowerPriority(niceness_max),
        .macos => if (darwin.setpriority(darwin.thread_scope, 0, darwin.background) != 0) return error.Unexpected,
        else => return error.UnsupportedPlatform,
    }
}

const process_scope = 0;

const darwin = struct {
    const thread_scope = 3;
    const background = 0x1000;
    extern "c" fn getpriority(which: c_int, who: c_uint) c_int;
    extern "c" fn setpriority(which: c_int, who: c_uint, priority: c_int) c_int;
};

fn lowerAndFork(outcome: *anyerror!void) void {
    outcome.* = lowerAndForkChecked();
}

fn lowerAndForkChecked() !void {
    const before = try currentNiceness();
    if (before < 0 or before == niceness_max) return error.SkipZigTest;
    const target: u8 = @intCast(@min(@as(i16, before) + 3, niceness_max));
    try lowerPriority(target);
    try std.testing.expectEqual(@as(i8, @intCast(target)), try currentNiceness());
    try lowerPriority(@intCast(@max(before, 0)));
    try std.testing.expectEqual(@as(i8, @intCast(target)), try currentNiceness());
    const forked = std.posix.system.fork();
    if (std.posix.errno(forked) != .SUCCESS) return error.ForkFailed;
    if (forked == 0) {
        const observed = currentNiceness() catch linux.exit(255);
        linux.exit(observed);
    }
    var raw_status: i32 = 0;
    const waited = linux.wait4(@intCast(forked), &raw_status, 0, null);
    if (linux.errno(waited) != .SUCCESS) return error.WaitFailed;
    const status: u32 = @bitCast(raw_status);
    try std.testing.expect(linux.W.IFEXITED(status));
    try std.testing.expectEqual(target, linux.W.EXITSTATUS(status));
}

fn backgroundAndRead(seen: *anyerror!i8) void {
    backgroundThread() catch |err| {
        seen.* = err;
        return;
    };
    seen.* = currentNiceness();
}
