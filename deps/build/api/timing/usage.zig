const std = @import("std");
const builtin = @import("builtin");

pub const Snapshot = struct {
    observed: bool = false,
    user_ns: u64 = 0,
    system_ns: u64 = 0,
    voluntary_csw: u64 = 0,
    involuntary_csw: u64 = 0,

    pub fn cpuNs(self: Snapshot) u64 {
        return self.user_ns +| self.system_ns;
    }
};

pub const Delta = struct {
    observed: bool = false,
    cpu_ns: u64 = 0,
    off_cpu_ns: u64 = 0,
    voluntary_csw: u64 = 0,
    involuntary_csw: u64 = 0,
};

pub fn capture() Snapshot {
    if (comptime !supported()) return .{};
    const raw = std.posix.getrusage(comptime who());
    return .{
        .observed = true,
        .user_ns = timevalNs(raw.utime),
        .system_ns = timevalNs(raw.stime),
        .voluntary_csw = nonNegative(raw.nvcsw),
        .involuntary_csw = nonNegative(raw.nivcsw),
    };
}

pub fn diff(before: Snapshot, after: Snapshot, wall_ns: u64) Delta {
    if (!before.observed or !after.observed) return .{};
    const cpu_ns = after.cpuNs() -| before.cpuNs();
    return .{
        .observed = true,
        .cpu_ns = cpu_ns,
        .off_cpu_ns = wall_ns -| cpu_ns,
        .voluntary_csw = after.voluntary_csw -| before.voluntary_csw,
        .involuntary_csw = after.involuntary_csw -| before.involuntary_csw,
    };
}

fn supported() bool {
    return switch (builtin.os.tag) {
        .windows, .wasi, .freestanding => false,
        else => @hasDecl(std.posix, "getrusage") and @hasDecl(std.posix, "rusage"),
    };
}

fn who() i32 {
    if (comptime builtin.os.tag == .linux and @hasDecl(std.posix.rusage, "THREAD")) {
        return std.posix.rusage.THREAD;
    }
    return std.posix.rusage.SELF;
}

fn timevalNs(value: anytype) u64 {
    if (value.sec < 0 or value.usec < 0) return 0;
    const sec: u64 = @intCast(value.sec);
    const usec: u64 = @intCast(value.usec);
    return sec *| std.time.ns_per_s +| usec *| std.time.ns_per_us;
}

fn nonNegative(value: anytype) u64 {
    if (value < 0) return 0;
    return @intCast(value);
}
