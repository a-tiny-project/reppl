const std = @import("std");
const builtin = @import("builtin");
const capabilities = @import("../rt/capabilities.zig");
const memory = @import("memory.zig");

const Allocator = std.mem.Allocator;

pub const required_capabilities = capabilities.noLibc(&.{.allocator});

var process_allocator_override = std.atomic.Value(usize).init(0);
var process_allocator_readers = std.atomic.Value(usize).init(0);
var process_allocator_context: u8 = 0;

const transition_address = 1;

const process_allocator: Allocator = .{
    .ptr = &process_allocator_context,
    .vtable = &process_allocator_vtable,
};

pub const ProcessAllocatorOverride = struct {
    handle: *const Allocator,
    active: bool = true,

    pub fn deinit(self: *ProcessAllocatorOverride) void {
        if (!self.active) return;
        const address = @intFromPtr(self.handle);
        const previous = process_allocator_override.cmpxchgStrong(
            address,
            transition_address,
            .seq_cst,
            .seq_cst,
        );
        std.debug.assert(previous == null);
        while (process_allocator_readers.load(.seq_cst) != 0) {
            std.atomic.spinLoopHint();
        }
        std.debug.assert(process_allocator_override.load(.monotonic) == transition_address);
        process_allocator_override.store(0, .release);
        self.active = false;
    }
};

pub fn processAllocator() Allocator {
    return process_allocator;
}

pub fn observerControlAllocator() Allocator {
    return baseProcessAllocator();
}

pub fn installProcessAllocatorOverride(
    handle: *const Allocator,
) error{AlreadyInstalled}!ProcessAllocatorOverride {
    const address = @intFromPtr(handle);
    std.debug.assert(address > transition_address);
    if (process_allocator_override.cmpxchgStrong(
        0,
        address,
        .release,
        .monotonic,
    ) != null) {
        return error.AlreadyInstalled;
    }
    return .{ .handle = handle };
}

pub fn hostInteropAllocator() Allocator {
    return processAllocator();
}

pub fn hostInteropFreeRaw(ptr: ?*anyopaque) void {
    _ = ptr;
}

pub fn hostInteropRawFreeAvailable() bool {
    return false;
}

pub fn wasmHostAllocator(fallback: Allocator) Allocator {
    if (comptime builtin.cpu.arch.isWasm()) {
        return fallback;
    }
    return processAllocator();
}

pub fn hostOwnedAllocator() Allocator {
    if (comptime builtin.cpu.arch.isWasm() and builtin.os.tag == .freestanding) {
        return std.heap.wasm_allocator;
    }
    return hostInteropAllocator();
}

pub fn requiredHostInteropAllocator(comptime _: []const u8) Allocator {
    return hostInteropAllocator();
}

pub fn benchmarkAllocator() Allocator {
    return processAllocator();
}

pub fn moduleLocalAbiAllocator() Allocator {
    return processAllocator();
}

pub fn preloadBackingAllocator() Allocator {
    return processAllocator();
}

pub fn debugInfoScratchAllocator() Allocator {
    return memory.page_allocator;
}

pub fn isThreadSafe(allocator: Allocator) bool {
    std.debug.assert(@intFromPtr(allocator.vtable) != 0);
    if (comptime builtin.single_threaded or builtin.cpu.arch.isWasm()) return false;
    return allocator.vtable == process_allocator.vtable or
        allocator.vtable == std.heap.smp_allocator.vtable;
}

const ProcessAllocatorSelection = struct {
    allocator: Allocator,
    counted: bool,

    fn release(selection: @This()) void {
        if (!selection.counted) return;
        const previous = process_allocator_readers.fetchSub(1, .release);
        std.debug.assert(previous > 0);
    }
};

fn selectProcessAllocator() ProcessAllocatorSelection {
    while (true) {
        const address = process_allocator_override.load(.acquire);
        if (address == 0) return .{ .allocator = baseProcessAllocator(), .counted = false };
        if (address == transition_address) {
            std.atomic.spinLoopHint();
            continue;
        }
        _ = process_allocator_readers.fetchAdd(1, .seq_cst);
        if (process_allocator_override.load(.seq_cst) == address) {
            return .{
                .allocator = @as(*const Allocator, @ptrFromInt(address)).*,
                .counted = true,
            };
        }
        const previous = process_allocator_readers.fetchSub(1, .release);
        std.debug.assert(previous > 0);
    }
}

fn processAllocatorAlloc(
    _: *anyopaque,
    len: usize,
    alignment: std.mem.Alignment,
    return_address: usize,
) ?[*]u8 {
    const selected = selectProcessAllocator();
    defer selected.release();
    return selected.allocator.rawAlloc(len, alignment, return_address);
}

fn processAllocatorResize(
    _: *anyopaque,
    memory_slice: []u8,
    alignment: std.mem.Alignment,
    new_len: usize,
    return_address: usize,
) bool {
    const selected = selectProcessAllocator();
    defer selected.release();
    return selected.allocator.rawResize(
        memory_slice,
        alignment,
        new_len,
        return_address,
    );
}

fn processAllocatorRemap(
    _: *anyopaque,
    memory_slice: []u8,
    alignment: std.mem.Alignment,
    new_len: usize,
    return_address: usize,
) ?[*]u8 {
    const selected = selectProcessAllocator();
    defer selected.release();
    return selected.allocator.rawRemap(
        memory_slice,
        alignment,
        new_len,
        return_address,
    );
}

fn processAllocatorFree(
    _: *anyopaque,
    memory_slice: []u8,
    alignment: std.mem.Alignment,
    return_address: usize,
) void {
    const selected = selectProcessAllocator();
    defer selected.release();
    selected.allocator.rawFree(
        memory_slice,
        alignment,
        return_address,
    );
}

const process_allocator_vtable: Allocator.VTable = .{
    .alloc = processAllocatorAlloc,
    .resize = processAllocatorResize,
    .remap = processAllocatorRemap,
    .free = processAllocatorFree,
};

const freestanding_base_vtable: Allocator.VTable = .{
    .alloc = freestandingAlloc,
    .resize = Allocator.noResize,
    .remap = Allocator.noRemap,
    .free = freestandingFree,
};

fn freestandingAlloc(_: *anyopaque, _: usize, _: std.mem.Alignment, _: usize) ?[*]u8 {
    return null;
}

fn freestandingFree(_: *anyopaque, _: []u8, _: std.mem.Alignment, _: usize) void {}

var freestanding_base_context: u8 = 0;

const freestanding_base_allocator: Allocator = .{
    .ptr = &freestanding_base_context,
    .vtable = &freestanding_base_vtable,
};

fn baseProcessAllocator() Allocator {
    if (comptime builtin.cpu.arch.isWasm()) return std.heap.wasm_allocator;
    if (comptime builtin.os.tag == .freestanding) return freestanding_base_allocator;
    if (comptime builtin.single_threaded) return if (builtin.link_libc) std.heap.c_allocator else std.heap.page_allocator;
    return std.heap.smp_allocator;
}

fn expectSameAllocator(expected: Allocator, actual: Allocator) !void {
    try std.testing.expectEqual(expected.ptr, actual.ptr);
    try std.testing.expectEqual(expected.vtable, actual.vtable);
}

const HeldOverride = struct {
    inside: std.atomic.Value(bool) = .init(false),
    released: std.atomic.Value(bool) = .init(false),

    const vtable: Allocator.VTable = .{
        .alloc = alloc,
        .resize = resize,
        .remap = remap,
        .free = free,
    };

    fn allocator(self: *HeldOverride) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    fn alloc(
        context: *anyopaque,
        len: usize,
        alignment: std.mem.Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const self: *HeldOverride = @ptrCast(@alignCast(context));
        self.inside.store(true, .release);
        while (!self.released.load(.acquire)) std.atomic.spinLoopHint();
        return baseProcessAllocator().rawAlloc(len, alignment, return_address);
    }

    fn resize(
        _: *anyopaque,
        slice: []u8,
        alignment: std.mem.Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        return baseProcessAllocator().rawResize(slice, alignment, new_len, return_address);
    }

    fn remap(
        _: *anyopaque,
        slice: []u8,
        alignment: std.mem.Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        return baseProcessAllocator().rawRemap(slice, alignment, new_len, return_address);
    }

    fn free(_: *anyopaque, slice: []u8, alignment: std.mem.Alignment, return_address: usize) void {
        baseProcessAllocator().rawFree(slice, alignment, return_address);
    }
};

fn allocateOnce() void {
    const bytes = processAllocator().alloc(u8, 16) catch
        @panic("process allocator test allocation failed");
    processAllocator().free(bytes);
}

fn removeOverride(session: *ProcessAllocatorOverride, removed: *std.atomic.Value(bool)) void {
    session.deinit();
    removed.store(true, .release);
}
