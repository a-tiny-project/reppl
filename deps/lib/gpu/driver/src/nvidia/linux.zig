const std = @import("std");
const builtin = @import("builtin");
const sys = @import("sys");
const memory = sys.memory;
const time = sys.time;

pub const supported = builtin.os.tag == .linux and builtin.cpu.arch == .x86_64;
pub const Descriptor = sys.fd.Descriptor;

pub const OpenError = error{
    Unavailable,
    PermissionDenied,
    OpenFailed,
};

pub const IoctlResult = union(enum) {
    ok,
    err: i32,
};

pub const DriverBranch = enum(u32) {
    r580 = 580,
    r620 = 620,

    pub fn fromVersion(version: DriverVersion) ?DriverBranch {
        return switch (version.major) {
            580 => .r580,
            620 => .r620,
            else => null,
        };
    }
};

pub const DriverVersion = struct {
    major: u32,
    minor: u32,
    patch: u32,

    pub fn packedNumeric(self: DriverVersion) u32 {
        return self.major * 1000 + self.minor;
    }

    pub fn branch(self: DriverVersion) error{DriverMismatch}!DriverBranch {
        return DriverBranch.fromVersion(self) orelse error.DriverMismatch;
    }
};

pub fn parseDriverVersion(raw: []const u8) error{DriverMismatch}!DriverVersion {
    const trimmed = std.mem.trim(u8, raw, " \t\r\n\x00");
    if (trimmed.len == 0) return error.DriverMismatch;
    var parts = std.mem.splitScalar(u8, trimmed, '.');
    const major_s = parts.next() orelse return error.DriverMismatch;
    const minor_s = parts.next() orelse return error.DriverMismatch;
    const patch_s = parts.next();
    if (parts.next() != null) return error.DriverMismatch;
    const major = std.fmt.parseInt(u32, major_s, 10) catch return error.DriverMismatch;
    const minor = std.fmt.parseInt(u32, minor_s, 10) catch return error.DriverMismatch;
    const patch = if (patch_s) |s| std.fmt.parseInt(u32, s, 10) catch return error.DriverMismatch else 0;
    return .{ .major = major, .minor = minor, .patch = patch };
}

pub fn driverBranch(version: DriverVersion) error{DriverMismatch}!DriverBranch {
    return version.branch();
}

pub fn isSupportedDriverVersion(version: DriverVersion) bool {
    return DriverBranch.fromVersion(version) != null;
}

pub fn openDevice(path: [*:0]const u8, read_only: bool) OpenError!i32 {
    if (comptime !supported) return error.Unavailable;
    const linux = std.os.linux;
    const flags: linux.O = .{
        .ACCMODE = if (read_only) .RDONLY else .RDWR,
        .CLOEXEC = true,
    };
    while (true) {
        const rc = linux.open(path, flags, 0);
        const code = linux.errno(rc);
        switch (code) {
            .SUCCESS => return @intCast(rc),
            .INTR => continue,
            .NOENT, .NODEV, .NXIO, .NOTDIR => return error.Unavailable,
            .ACCES, .PERM => return error.PermissionDenied,
            else => return error.OpenFailed,
        }
    }
}

pub fn closeFd(fd: i32) void {
    if (comptime !supported) return;
    if (fd < 0) return;
    _ = std.os.linux.close(fd);
}

pub fn readSmallFile(path: [*:0]const u8, buffer: []u8) OpenError![]const u8 {
    if (comptime !supported) return error.Unavailable;
    const fd = try openDevice(path, true);
    defer closeFd(fd);
    const linux = std.os.linux;
    var filled: usize = 0;
    while (filled < buffer.len) {
        const rc = linux.read(fd, buffer[filled..].ptr, buffer.len - filled);
        const code = linux.errno(rc);
        switch (code) {
            .SUCCESS => {
                if (rc == 0) break;
                filled += rc;
            },
            .INTR => continue,
            else => return error.OpenFailed,
        }
    }
    return buffer[0..filled];
}

pub fn ioctl(fd: i32, request: u32, argument: usize) IoctlResult {
    if (comptime !supported) return .{ .err = 38 };
    const linux = std.os.linux;
    while (true) {
        const rc = linux.ioctl(fd, request, argument);
        const code = linux.errno(rc);
        switch (code) {
            .SUCCESS => return .ok,
            .INTR => continue,
            else => return .{ .err = @intCast(@backingInt(code)) },
        }
    }
}

pub const PollResult = enum {
    ready,
    timeout,
    hangup,
    failed,
};

pub fn mapShared(fd: i32, len: usize) memory.MapError![]align(std.heap.page_size_min) u8 {
    if (comptime !supported) return error.UnsupportedPlatform;
    return memory.mapSharedFile(fd, len, .{ .read = true, .write = true }, 0);
}

pub fn mapAnonymous(len: usize) memory.MapError![]align(std.heap.page_size_min) u8 {
    if (comptime !supported) return error.UnsupportedPlatform;
    return memory.mapAnonymous(len, .{ .read = true, .write = true });
}

pub fn unmap(mapping: []align(std.heap.page_size_min) u8) void {
    if (comptime !supported) return;
    memory.unmap(mapping);
}

pub fn pageAlign(byte_count: usize) ?usize {
    return memory.pageAlign(byte_count);
}

pub fn awakeNow() error{ClockUnavailable}!time.AwakeInstant {
    return time.awakeNow() catch return error.ClockUnavailable;
}

pub fn monotonicNs() error{ClockUnavailable}!u64 {
    const instant = try awakeNow();
    return instant.asNanoseconds();
}

pub fn pollDescriptor(fd: i32, timeout_ns: ?u64) PollResult {
    if (comptime !supported) return .failed;
    const os = std.os.linux;
    var fds = [1]os.pollfd{.{
        .fd = fd,
        .events = os.POLL.IN | os.POLL.PRI,
        .revents = 0,
    }};
    var ts: os.timespec = undefined;
    const ts_ptr: ?*os.timespec = if (timeout_ns) |ns| blk: {
        ts = .{
            .sec = @intCast(ns / std.time.ns_per_s),
            .nsec = @intCast(ns % std.time.ns_per_s),
        };
        break :blk &ts;
    } else null;
    while (true) {
        const rc = os.ppoll(&fds, 1, ts_ptr, null);
        switch (os.errno(rc)) {
            .SUCCESS => {
                if (rc == 0) return .timeout;
                if ((fds[0].revents & (os.POLL.ERR | os.POLL.HUP | os.POLL.NVAL)) != 0 and
                    (fds[0].revents & (os.POLL.IN | os.POLL.PRI)) == 0)
                {
                    return .hangup;
                }
                return .ready;
            },
            .INTR => continue,
            else => return .failed,
        }
    }
}

pub inline fn sfence() void {
    if (comptime builtin.cpu.arch == .x86_64) {
        asm volatile ("sfence" ::: .{ .memory = true });
    }
}

pub inline fn lfence() void {
    if (comptime builtin.cpu.arch == .x86_64) {
        asm volatile ("lfence" ::: .{ .memory = true });
    }
}

pub inline fn pause() void {
    std.atomic.spinLoopHint();
}
