const std = @import("std");
const Io = std.Io;
const testing = std.testing;
const recycler = @import("recycler.zig");
const usage = @import("usage.zig");

pub const Status = enum {
    ok,
    skip,
    fail,
    leak,
    fail_leak,
};

pub const Row = struct {
    name: []const u8,
    test_ns: i128,
    teardown_ns: i128,
    cpu_ns: u64 = 0,
    off_cpu_ns: u64 = 0,
    voluntary_csw: u64 = 0,
    involuntary_csw: u64 = 0,
    usage_observed: bool = false,
    status: Status,
    leaked: bool,
};

pub const Result = struct {
    test_ns: i128,
    teardown_ns: i128,
    cpu_ns: u64 = 0,
    off_cpu_ns: u64 = 0,
    voluntary_csw: u64 = 0,
    involuntary_csw: u64 = 0,
    usage_observed: bool = false,
    status: Status,
    leaked: bool,
    error_name: []const u8 = "",
    leak_message: []const u8 = "",
};

pub var backing: ?std.mem.Allocator = null;

pub fn selectBacking(allocator: std.mem.Allocator, environ: std.process.Environ) std.mem.Allocator {
    if (recycler.enabled(environ)) return backing orelse allocator;
    return allocator;
}

pub fn run(
    allocator: std.mem.Allocator,
    init: std.process.Init.Minimal,
    clock_io: std.Io,
    test_fn: anytype,
    guard: anytype,
    test_index: usize,
    repeat_index: usize,
) Result {
    const generation = if (guard) |active| active.arm(test_index, repeat_index) else 0;
    testing.allocator_instance = .init(selectBacking(allocator, init.environ), .{});
    testing.io_instance = .init(testing.allocator, .{
        .argv0 = .init(init.args),
        .environ = init.environ,
    });
    testing.log_level = .warn;
    testing.environ = init.environ;

    const usage_start = usage.capture();
    const t0 = Io.Clock.Timestamp.now(clock_io, .awake);
    const result = test_fn.func();
    if (result) |_| {} else |err| {
        if (err != error.SkipZigTest) {
            if (@errorReturnTrace()) |trace| std.debug.dumpErrorReturnTrace(trace);
        }
    }
    const t1 = Io.Clock.Timestamp.now(clock_io, .awake);

    testing.io_instance.deinit();
    const allocator_status = testing.allocator_instance.deinit();
    if (guard) |active| active.complete(generation);
    const leaked = allocator_status != 0;
    const t2 = Io.Clock.Timestamp.now(clock_io, .awake);
    const usage_end = usage.capture();

    const test_ns = t0.durationTo(t1).raw.nanoseconds;
    const teardown_ns = t1.durationTo(t2).raw.nanoseconds;
    const wall_ns: u64 = if (test_ns + teardown_ns > 0) @intCast(test_ns + teardown_ns) else 0;
    const delta = usage.diff(usage_start, usage_end, wall_ns);

    const timings = Result{
        .test_ns = test_ns,
        .teardown_ns = teardown_ns,
        .cpu_ns = delta.cpu_ns,
        .off_cpu_ns = delta.off_cpu_ns,
        .voluntary_csw = delta.voluntary_csw,
        .involuntary_csw = delta.involuntary_csw,
        .usage_observed = delta.observed,
        .status = .ok,
        .leaked = leaked,
    };

    if (result) |_| {
        if (!leaked) return timings;
        return .{
            .test_ns = timings.test_ns,
            .teardown_ns = timings.teardown_ns,
            .cpu_ns = timings.cpu_ns,
            .off_cpu_ns = timings.off_cpu_ns,
            .voluntary_csw = timings.voluntary_csw,
            .involuntary_csw = timings.involuntary_csw,
            .usage_observed = timings.usage_observed,
            .status = .leak,
            .leaked = true,
            .leak_message = "std.testing.allocator leaked during teardown",
        };
    } else |err| switch (err) {
        error.SkipZigTest => {
            if (!leaked) return .{
                .test_ns = timings.test_ns,
                .teardown_ns = timings.teardown_ns,
                .cpu_ns = timings.cpu_ns,
                .off_cpu_ns = timings.off_cpu_ns,
                .voluntary_csw = timings.voluntary_csw,
                .involuntary_csw = timings.involuntary_csw,
                .usage_observed = timings.usage_observed,
                .status = .skip,
                .leaked = false,
            };
            return .{
                .test_ns = timings.test_ns,
                .teardown_ns = timings.teardown_ns,
                .cpu_ns = timings.cpu_ns,
                .off_cpu_ns = timings.off_cpu_ns,
                .voluntary_csw = timings.voluntary_csw,
                .involuntary_csw = timings.involuntary_csw,
                .usage_observed = timings.usage_observed,
                .status = .leak,
                .leaked = true,
                .leak_message = "skipped test leaked during teardown",
            };
        },
        else => return .{
            .test_ns = timings.test_ns,
            .teardown_ns = timings.teardown_ns,
            .cpu_ns = timings.cpu_ns,
            .off_cpu_ns = timings.off_cpu_ns,
            .voluntary_csw = timings.voluntary_csw,
            .involuntary_csw = timings.involuntary_csw,
            .usage_observed = timings.usage_observed,
            .status = if (leaked) .fail_leak else .fail,
            .leaked = leaked,
            .error_name = @errorName(err),
            .leak_message = if (leaked) "failing test also leaked during teardown" else "",
        },
    }
}
