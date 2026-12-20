const std = @import("std");
const builtin = @import("builtin");
const gpalloc = @import("gpalloc");
const sys = @import("sys");
const profile = @import("profile.zig");

const Allocator = std.mem.Allocator;

const process_heap_supported =
    builtin.os.tag != .freestanding and
    !builtin.cpu.arch.isWasm() and
    !(builtin.output_mode == .Lib and builtin.link_mode == .dynamic);

var process_heap_cell: std.atomic.Value(?*gpalloc.GpAllocator) = .init(null);
var process_heap_lock: sys.thread.Mutex = .{};
var toaster_heap_cell: std.atomic.Value(?*gpalloc.GpAllocator) = .init(null);
var toaster_heap_lock: sys.thread.Mutex = .{};

pub fn processHeapConfigForProfile(memory_profile: profile.MemoryProfile) gpalloc.Config {
    return switch (memory_profile) {
        .standard => .{
            .page_provider = .os,
            .retained_empty_page_policy = .discard_unused,
        },
        .toaster => gpalloc.Config.toaster.withPageProvider(.os),
    };
}

pub const ProcessHeapRetention = gpalloc.Retention;
pub const ProcessHeapTrimOptions = gpalloc.TrimOptions;
pub const ProcessHeapTrimReport = gpalloc.TrimReport;

pub fn processHeapAllocator() Allocator {
    if (comptime !process_heap_supported) return sys.allocator.processAllocator();
    return ensureProcessHeap().allocator();
}

pub fn toasterHeapAllocator() Allocator {
    if (comptime !process_heap_supported) return sys.allocator.processAllocator();
    return ensureToasterHeap().allocator();
}

pub fn processHeapRetention() ProcessHeapRetention {
    if (comptime !process_heap_supported) return .{};
    const existing = process_heap_cell.load(.acquire) orelse return .{};
    return existing.retention();
}

pub fn trimProcessHeap(options: ProcessHeapTrimOptions) ProcessHeapTrimReport {
    if (comptime !process_heap_supported) return .{};
    const existing = process_heap_cell.load(.acquire) orelse return .{};
    return existing.trim(options);
}

pub fn allocatorRetention(allocator: Allocator) ProcessHeapRetention {
    if (comptime !process_heap_supported) return .{};
    const direct = gpalloc.GpAllocator.fromAllocator(allocator) orelse return .{};
    return direct.retention();
}

pub fn trimAllocator(allocator: Allocator, options: ProcessHeapTrimOptions) ProcessHeapTrimReport {
    if (comptime !process_heap_supported) return .{};
    const direct = gpalloc.GpAllocator.fromAllocator(allocator) orelse return .{};
    return direct.trim(options);
}

fn ensureProcessHeap() *gpalloc.GpAllocator {
    if (process_heap_cell.load(.acquire)) |existing| return existing;
    if (profile.isToaster()) {
        const toaster = ensureToasterHeap();
        process_heap_lock.lock();
        defer process_heap_lock.unlock();
        if (process_heap_cell.load(.acquire)) |existing| return existing;
        process_heap_cell.store(toaster, .release);
        return toaster;
    }
    process_heap_lock.lock();
    defer process_heap_lock.unlock();
    if (process_heap_cell.load(.acquire)) |existing| return existing;
    const created = sys.allocator.processAllocator().create(gpalloc.GpAllocator) catch
        @panic("out of memory allocating process heap");
    created.initInPlace(sys.memory.page_allocator, processHeapConfigForProfile(.standard));
    process_heap_cell.store(created, .release);
    return created;
}

fn ensureToasterHeap() *gpalloc.GpAllocator {
    if (toaster_heap_cell.load(.acquire)) |existing| return existing;
    toaster_heap_lock.lock();
    defer toaster_heap_lock.unlock();
    if (toaster_heap_cell.load(.acquire)) |existing| return existing;
    const created = sys.allocator.processAllocator().create(gpalloc.GpAllocator) catch
        @panic("out of memory allocating toaster process heap");
    created.initInPlace(sys.memory.page_allocator, processHeapConfigForProfile(.toaster));
    toaster_heap_cell.store(created, .release);
    return created;
}
