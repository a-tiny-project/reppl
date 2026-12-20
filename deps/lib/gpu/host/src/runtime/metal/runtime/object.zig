const std = @import("std");
const sys = @import("sys");

const runtime = @import("root.zig");
const foundation = sys.apple.foundation;
const metal = sys.apple.metal;
const objc = sys.apple.objc;

const native_available = metal.available;
const max_completed_slots: usize = 32;

const CompletedSlot = struct {
    shared: *CompletedShared = undefined,
    in_use: bool = false,
    commit_ns: u64 = 0,
};

pub const CompletedShared = struct {
    allocator: std.mem.Allocator,
    mutex: sys.thread.Mutex = .{},
    refs: std.atomic.Value(u32) = .init(1),
    active: bool = true,
    slots: [max_completed_slots]CompletedSlot = @splat(.{}),

    pub fn create(allocator: std.mem.Allocator) runtime.Error!*CompletedShared {
        const self = allocator.create(CompletedShared) catch return error.OutOfMemory;
        self.* = .{ .allocator = allocator };
        for (&self.slots) |*slot| slot.shared = self;
        return self;
    }

    pub fn release(self: *CompletedShared) void {
        if (self.refs.fetchSub(1, .acq_rel) == 1) {
            const allocator = self.allocator;
            allocator.destroy(self);
        }
    }

    fn reserveSlot(self: *CompletedShared, commit_ns: u64) ?*CompletedSlot {
        self.mutex.lock();
        defer self.mutex.unlock();
        if (!self.active) return null;
        for (&self.slots) |*slot| {
            if (!slot.in_use) {
                slot.in_use = true;
                slot.commit_ns = commit_ns;
                _ = self.refs.fetchAdd(1, .acq_rel);
                return slot;
            }
        }
        return null;
    }

    fn cancelSlot(self: *CompletedShared, slot: *CompletedSlot) void {
        self.mutex.lock();
        slot.in_use = false;
        slot.commit_ns = 0;
        self.mutex.unlock();
        self.release();
    }

    pub fn attach(self: *CompletedShared, command_buffer: metal.CommandBuffer) void {
        if (comptime !native_available) return;
        if (!sys.thread.observe.isActive()) return;
        const now = sys.time.awakeNow() catch return;
        const slot = self.reserveSlot(now.asNanoseconds()) orelse return;
        const block = metal.CommandBufferCompletedBlock.init(onCompleted, slot);
        if (!metal.addCommandBufferCompletedHandler(command_buffer, &block)) {
            self.cancelSlot(slot);
        }
    }

    fn completeSlot(slot: *CompletedSlot, done_ns: u64, gpu_start_s: f64, gpu_end_s: f64) void {
        const self = slot.shared;
        self.mutex.lock();
        const active = self.active;
        const commit_ns = slot.commit_ns;
        slot.in_use = false;
        slot.commit_ns = 0;
        self.mutex.unlock();

        if (active) {
            sys.thread.observe.span("gpu.complete", done_ns -| commit_ns);
            if (gpu_end_s > gpu_start_s) {
                const exec_s = gpu_end_s - gpu_start_s;
                if (exec_s < 60.0) {
                    const exec_ns: u64 = @intFromFloat(@round(exec_s * @as(f64, std.time.ns_per_s)));
                    sys.thread.observe.span("gpu.exec", exec_ns);
                }
            }
        }

        self.release();
    }

    fn onCompleted(block_ptr: *const anyopaque, command_buffer: metal.CommandBuffer) callconv(.c) void {
        const slot: *CompletedSlot = @ptrCast(@alignCast(metal.CommandBufferCompletedBlock.contextOf(block_ptr).?));
        const done_ns = if (sys.time.awakeNow()) |now| now.asNanoseconds() else |_| slot.commit_ns;
        const gpu_start = if (comptime native_available) metal.commandBufferGpuStartTime(command_buffer) else 0;
        const gpu_end = if (comptime native_available) metal.commandBufferGpuEndTime(command_buffer) else 0;
        completeSlot(slot, done_ns, gpu_start, gpu_end);
    }

    pub fn deactivate(self: *CompletedShared) void {
        self.mutex.lock();
        self.active = false;
        self.mutex.unlock();
    }

    pub fn drainPendingBounded(self: *CompletedShared, max_wait_ms: u64) void {
        if (self.refs.load(.acquire) <= 1) return;
        const start = sys.time.awakeNow() catch {
            var spins: u64 = 0;
            while (self.refs.load(.acquire) > 1 and spins < max_wait_ms) : (spins += 1) {
                sys.time.sleepMilliseconds(1);
            }
            return;
        };
        const deadline = start.deadlineAfter(.fromMilliseconds(max_wait_ms));
        while (self.refs.load(.acquire) > 1) {
            const now = sys.time.awakeNow() catch break;
            if (now.reached(deadline)) break;
            sys.time.sleepMilliseconds(1);
        }
    }
};

pub const Stream = struct {
    command_queue: metal.CommandQueue,
    last_command_buffer: ?metal.CommandBuffer = null,
    failed: bool = false,

    pub fn init(device: metal.Device) runtime.Error!Stream {
        if (comptime !native_available) return error.UnsupportedPlatform;
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const command_queue = metal.newCommandQueue(device) orelse return error.RuntimeUnavailable;
        return .{ .command_queue = command_queue };
    }

    pub fn deinit(self: *Stream) void {
        if (comptime !native_available) return;
        if (self.last_command_buffer) |command_buffer| objc.release(command_buffer);
        objc.release(self.command_queue);
        self.* = undefined;
    }

    pub fn replaceLastCommandBuffer(self: *Stream, command_buffer: metal.CommandBuffer) void {
        const retained = objc.retain(command_buffer);
        if (self.last_command_buffer) |previous| objc.release(previous);
        self.last_command_buffer = retained;
    }

    pub fn synchronize(self: *Stream) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (self.failed) return error.LaunchFailed;
        const command_buffer = self.last_command_buffer orelse return;
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        metal.waitUntilCompleted(command_buffer);
        commandBufferResult(command_buffer) catch |err| {
            self.failed = true;
            return err;
        };
    }
};

const SignalSequence = struct {
    next: u64 = 1,

    fn reserve(self: *SignalSequence) runtime.Error!u64 {
        const value = self.next;
        self.next = std.math.add(u64, self.next, 1) catch return error.InvalidEvent;
        return value;
    }
};

pub const Event = struct {
    event: metal.SharedEvent,
    sequence: SignalSequence = .{},
    value: u64 = 0,
    command_buffer: ?metal.CommandBuffer = null,
    recorded: bool = false,

    pub fn init(device: metal.Device) runtime.Error!Event {
        if (comptime !native_available) return error.UnsupportedPlatform;
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const event = metal.newSharedEvent(device) orelse return error.RuntimeUnavailable;
        metal.setSignaledValue(event, 0);
        return .{ .event = event };
    }

    pub fn deinit(self: *Event) void {
        if (comptime !native_available) return;
        if (self.command_buffer) |command_buffer| objc.release(command_buffer);
        objc.release(self.event);
        self.* = undefined;
    }

    pub fn reserveSignal(self: *Event) runtime.Error!u64 {
        return self.sequence.reserve();
    }

    pub fn replaceCommandBuffer(self: *Event, command_buffer: metal.CommandBuffer) void {
        const retained = objc.retain(command_buffer);
        if (self.command_buffer) |previous| objc.release(previous);
        self.command_buffer = retained;
    }

    pub fn record(self: *Event, stream: *Stream) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (stream.failed) return error.LaunchFailed;
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const command_buffer = metal.commandBuffer(stream.command_queue) orelse return error.LaunchFailed;
        const signal_value = try self.reserveSignal();
        metal.encodeSignalEvent(command_buffer, self.event, signal_value);
        metal.commit(command_buffer);
        self.value = signal_value;
        self.recorded = true;
        stream.replaceLastCommandBuffer(command_buffer);
        self.replaceCommandBuffer(command_buffer);
    }

    pub fn synchronize(self: *Event) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (!self.recorded) return error.InvalidEvent;
        if (metal.signaledValue(self.event) >= self.value) return;
        const command_buffer = self.command_buffer orelse return error.InvalidEvent;
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        metal.waitUntilCompleted(command_buffer);
        try commandBufferResult(command_buffer);
        if (metal.signaledValue(self.event) < self.value) return error.LaunchFailed;
    }

    pub fn query(self: *Event) runtime.Error!bool {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (!self.recorded) return false;
        return metal.signaledValue(self.event) >= self.value;
    }
};

pub const LoadedKernel = struct {
    pipeline: metal.ComputePipelineState,
    argument_count: u32,

    pub fn deinit(self: *LoadedKernel) void {
        if (comptime !native_available) return;
        objc.release(self.pipeline);
        self.* = undefined;
    }
};

pub const DeviceBuffer = struct {
    buffer: metal.Buffer,
    byte_size: usize,

    pub fn deinit(self: *DeviceBuffer) void {
        if (comptime !native_available) return;
        objc.release(self.buffer);
        self.* = undefined;
    }

    pub fn mappedSlice(self: *DeviceBuffer) runtime.Error![]u8 {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (self.byte_size == 0) return &.{};
        const contents = metal.bufferContents(self.buffer) orelse return error.RuntimeUnavailable;
        const base: [*]u8 = @ptrCast(contents);
        return base[0..self.byte_size];
    }

    pub fn write(self: *DeviceBuffer, bytes: []const u8) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (bytes.len > self.byte_size) return error.InvalidBuffer;
        if (bytes.len == 0) return;
        const contents = metal.bufferContents(self.buffer) orelse return error.RuntimeUnavailable;
        const destination: [*]u8 = @ptrCast(contents);
        if (destination == bytes.ptr) return;
        @memcpy(destination[0..bytes.len], bytes);
    }

    pub fn read(self: *DeviceBuffer, bytes: []u8) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (bytes.len > self.byte_size) return error.InvalidBuffer;
        if (bytes.len == 0) return;
        const contents = metal.bufferContents(self.buffer) orelse return error.RuntimeUnavailable;
        const source: [*]const u8 = @ptrCast(contents);
        if (source == bytes.ptr) return;
        @memcpy(bytes, source[0..bytes.len]);
    }
};

pub fn commandBufferResult(command_buffer: metal.CommandBuffer) runtime.Error!void {
    if (comptime !native_available) return error.UnsupportedPlatform;
    if (metal.commandBufferStatus(command_buffer) == .completed) return;
    const native_error = metal.commandBufferError(command_buffer) orelse return error.LaunchFailed;
    return commandBufferErrorCode(foundation.errorCode(native_error));
}

fn commandBufferErrorCode(code: foundation.NSInteger) runtime.Error!void {
    if (code < 0) return error.LaunchFailed;
    const native_error: metal.CommandBufferError = @fromBackingInt(@intCast(@as(foundation.NSUInteger, @intCast(code))));
    return switch (native_error) {
        .access_revoked, .device_removed => error.DeviceLost,
        .out_of_memory => error.OutOfMemory,
        else => error.LaunchFailed,
    };
}
