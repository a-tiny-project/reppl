const std = @import("std");
const builtin = @import("builtin");
const build_options = @import("build_options");
const diagnostics = @import("diagnostics.zig");
const heap = @import("heap.zig");
const process = @import("process.zig");

const Allocator = std.mem.Allocator;

pub const TestAllocatorMode = enum {
    fast,
    leak_check,
};

pub const test_allocator_mode: TestAllocatorMode = parseTestAllocatorMode();

pub fn longLivedProcessAllocator() Allocator {
    return platformProcessAllocator();
}

pub fn interactiveSessionAllocator(fallback: Allocator) Allocator {
    if (comptime builtin.is_test) return testAllocatorForMode(fallback);
    if (comptime diagnostics.config() != null) return platformProcessAllocator();
    if (comptime builtin.cpu.arch.isWasm()) return fallback;
    return platformProcessAllocator();
}

pub fn standaloneProcessAllocator() Allocator {
    if (comptime builtin.is_test) return testIntegrationAllocator();
    return platformProcessAllocator();
}

pub fn workerAllocator() Allocator {
    if (comptime builtin.is_test) return testIntegrationAllocator();
    return platformProcessAllocator();
}

pub fn threadedIoAllocator() Allocator {
    return workerAllocator();
}

pub fn temporaryScratchAllocator() Allocator {
    if (comptime builtin.is_test) return testIntegrationAllocator();
    return platformProcessAllocator();
}

pub fn testIntegrationAllocator() Allocator {
    if (comptime !builtin.is_test) @compileError("testIntegrationAllocator is test-only");
    return testAllocatorForMode(std.testing.allocator);
}

pub fn platformProcessAllocator() Allocator {
    if (comptime diagnostics.config()) |diagnostic_config| {
        if (@inComptime()) @compileError("allocator diagnostics require runtime allocator selection");
        return process.wrap(diagnostics.processAllocator(diagnostic_config));
    }
    if (comptime process.mode == .off) return heap.processHeapAllocator();
    if (@inComptime()) @compileError("allocator phase enforcement requires runtime allocator selection");
    return process.wrap(heap.processHeapAllocator());
}

pub fn sealProcessAllocatorPhase() void {
    if (comptime process.mode == .off) return;
    _ = platformProcessAllocator();
    process.seal();
}

pub fn beginProcessAllocatorTeardown() void {
    if (comptime process.mode == .off) return;
    _ = platformProcessAllocator();
    process.beginTeardown();
}

fn testAllocatorForMode(leak_allocator: Allocator) Allocator {
    if (comptime !builtin.is_test) @compileError("testAllocatorForMode is test-only");
    return switch (test_allocator_mode) {
        .fast => platformProcessAllocator(),
        .leak_check => leak_allocator,
    };
}

fn parseTestAllocatorMode() TestAllocatorMode {
    if (std.mem.eql(u8, build_options.test_allocator_mode, "fast")) return .fast;
    if (std.mem.eql(u8, build_options.test_allocator_mode, "leak_check")) return .leak_check;
    @compileError("unknown test allocator mode");
}
