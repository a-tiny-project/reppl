const std = @import("std");
const builtin = @import("builtin");
const block = @import("block.zig");

pub const supported = builtin.os.tag.isDarwin();

pub const Data = *opaque {};
pub const Queue = *opaque {};
pub const Semaphore = *opaque {};

pub const forever: u64 = std.math.maxInt(u64);

extern fn dispatch_data_create(
    buffer: *const anyopaque,
    size: usize,
    queue: ?Queue,
    destructor: ?*const anyopaque,
) ?Data;
extern fn dispatch_release(object: *anyopaque) void;
extern fn dispatch_queue_create(label: ?[*:0]const u8, attributes: ?*anyopaque) ?Queue;
extern fn dispatch_async(queue: Queue, work: *const anyopaque) void;
extern fn dispatch_semaphore_create(value: isize) ?Semaphore;
extern fn dispatch_semaphore_wait(semaphore: Semaphore, timeout: u64) isize;
extern fn dispatch_semaphore_signal(semaphore: Semaphore) isize;

pub fn copiedData(bytes: []const u8) ?Data {
    if (comptime !supported) return null;
    if (bytes.len == 0) return null;
    return dispatch_data_create(bytes.ptr, bytes.len, null, null);
}

pub fn release(data: Data) void {
    if (comptime !supported) unreachable;
    dispatch_release(@ptrCast(data));
}

pub fn serialQueue(label: [*:0]const u8) ?Queue {
    if (comptime !supported) return null;
    return dispatch_queue_create(label, null);
}

pub fn releaseQueue(queue: Queue) void {
    if (comptime !supported) unreachable;
    dispatch_release(@ptrCast(queue));
}

pub fn submit(queue: Queue, work: *const anyopaque) void {
    if (comptime !supported) unreachable;
    dispatch_async(queue, work);
}

pub fn semaphore(value: isize) ?Semaphore {
    if (comptime !supported) return null;
    return dispatch_semaphore_create(value);
}

pub fn releaseSemaphore(handle: Semaphore) void {
    if (comptime !supported) unreachable;
    dispatch_release(@ptrCast(handle));
}

pub fn wait(handle: Semaphore) void {
    if (comptime !supported) unreachable;
    _ = dispatch_semaphore_wait(handle, forever);
}

pub fn signal(handle: Semaphore) void {
    if (comptime !supported) unreachable;
    _ = dispatch_semaphore_signal(handle);
}

const Work = block.Literal(*const fn (*const anyopaque) callconv(.c) void);

const Probe = struct {
    done: Semaphore,
    value: u32 = 0,

    fn run(literal: *const anyopaque) callconv(.c) void {
        const self: *Probe = @ptrCast(@alignCast(Work.contextOf(literal).?));
        self.value = 42;
        signal(self.done);
    }
};
