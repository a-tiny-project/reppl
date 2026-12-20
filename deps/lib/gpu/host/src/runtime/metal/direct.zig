const std = @import("std");
const gpu_abi = @import("gpu_abi");
const gpu_driver = @import("gpu_driver");
const sys = @import("sys");
const contract = @import("gpu_core").contract;
const model = @import("runtime/model.zig");

const agx = gpu_driver.agx;
const iosurface = sys.apple.iosurface;
const Allocator = std.mem.Allocator;

pub const supported = agx.supported;
pub const max_kernel_args: usize = model.max_kernel_arguments;
pub const max_wait_events: usize = model.max_wait_events;
pub const max_capacity: usize = 65_536;
pub const default_code_bytes: u64 = 1024 * 1024;
pub const min_code_bytes: u64 = 64 * 1024;
pub const default_kernel_aux_bytes: usize = 512 * 1024;
pub const default_max_kernels: usize = 256;
pub const default_max_buffers: usize = 1024;
pub const default_max_streams: usize = 16;
pub const default_max_events: usize = 64;
pub const default_max_sequences: usize = 64;
pub const default_max_sequence_dispatches: usize = 8192;
pub const default_max_sequence_buffers: usize = 16_384;
pub const default_max_sequence_scalars: usize = 16_384;
pub const default_timeout_ms: u32 = 10_000;

const invalid_index: u32 = std.math.maxInt(u32);

pub const CapacityClass = enum {
    kernels,
    kernel_aux_bytes,
    buffers,
    streams,
    events,
    sequences,
    sequence_dispatches,
    sequence_buffers,
    sequence_scalars,
    code_bytes,
};

pub const CapacityDetail = struct {
    class: CapacityClass,
    limit: usize,
    used: usize,
    requested: usize,
};

pub const Limits = struct {
    code_bytes: u64 = default_code_bytes,
    kernel_aux_bytes: usize = default_kernel_aux_bytes,
    max_kernels: usize = default_max_kernels,
    max_buffers: usize = default_max_buffers,
    max_streams: usize = default_max_streams,
    max_events: usize = default_max_events,
    max_sequences: usize = default_max_sequences,
    max_sequence_dispatches: usize = default_max_sequence_dispatches,
    max_sequence_buffers: usize = default_max_sequence_buffers,
    max_sequence_scalars: usize = default_max_sequence_scalars,
    timeout_ms: u32 = default_timeout_ms,
};

pub const Requirements = struct {
    runtime_bytes: usize,
    kernel_table_bytes: usize,
    kernel_aux_bytes: usize,
    buffer_table_bytes: usize,
    stream_table_bytes: usize,
    event_table_bytes: usize,
    sequence_table_bytes: usize,
    sequence_dispatch_bytes: usize,
    sequence_buffer_bytes: usize,
    sequence_scalar_bytes: usize,
    sequence_scalar_offset_bytes: usize,
    span_table_bytes: usize,
    host_reserved_bytes: usize,
    code_device_bytes: u64,
    driver_private_bytes: enum { unmeasured } = .unmeasured,
};

pub const DirectError = agx.Error || Allocator.Error || error{
    CapacityExceeded,
    Overflow,
    InvalidBuffer,
    InvalidStream,
    InvalidEvent,
    InvalidArtifact,
    LaunchArgumentMismatch,
};

pub const DirectSequenceDispatch = struct {
    kernel: *DirectLoadedKernel,
    buffers_offset: usize,
    buffers_len: usize,
    scalars_offset: usize,
    scalars_len: usize,
    grid: [3]u32,
    threadgroup: [3]u32,
};

pub const SequenceDispatchInput = struct {
    kernel: *DirectLoadedKernel,
    buffers: []const *DirectBuffer,
    scalars: []const model.ScalarArgument,
    grid: [3]u32,
    threadgroup: [3]u32,
};

pub const ScrollCopy = struct {
    src_x: u32,
    src_y: u32,
    dst_x: u32,
    dst_y: u32,
    width: u32,
    height: u32,
};

const Span = struct {
    offset: usize = 0,
    len: usize = 0,
};

const ContiguousSpanPool = struct {
    spans: []Span = &.{},
    count: usize = 0,
    capacity: usize = 0,
    used: usize = 0,

    fn init(spans: []Span, capacity: usize) ContiguousSpanPool {
        var pool = ContiguousSpanPool{
            .spans = spans,
            .count = 0,
            .capacity = capacity,
            .used = 0,
        };
        if (capacity != 0 and spans.len != 0) {
            spans[0] = .{ .offset = 0, .len = capacity };
            pool.count = 1;
        }
        return pool;
    }

    fn alloc(self: *ContiguousSpanPool, len: usize) ?usize {
        if (len == 0) return 0;
        if (len > self.capacity - self.used) return null;
        var best_index: ?usize = null;
        var best_len: usize = std.math.maxInt(usize);
        for (self.spans[0..self.count], 0..) |span, idx| {
            if (span.len >= len and span.len < best_len) {
                best_index = idx;
                best_len = span.len;
                if (span.len == len) break;
            }
        }
        const idx = best_index orelse return null;
        const offset = self.spans[idx].offset;
        if (self.spans[idx].len == len) {
            var i = idx;
            while (i + 1 < self.count) : (i += 1) {
                self.spans[i] = self.spans[i + 1];
            }
            self.count -= 1;
        } else {
            self.spans[idx].offset += len;
            self.spans[idx].len -= len;
        }
        self.used += len;
        return offset;
    }

    fn free(self: *ContiguousSpanPool, offset: usize, len: usize) void {
        if (len == 0) return;
        std.debug.assert(offset <= self.capacity and len <= self.capacity - offset);
        std.debug.assert(len <= self.used);
        var idx: usize = 0;
        while (idx < self.count and self.spans[idx].offset < offset) : (idx += 1) {}
        const merge_left = idx > 0 and self.spans[idx - 1].offset + self.spans[idx - 1].len == offset;
        const merge_right = idx < self.count and offset + len == self.spans[idx].offset;
        if (merge_left and merge_right) {
            self.spans[idx - 1].len += len + self.spans[idx].len;
            var i = idx;
            while (i + 1 < self.count) : (i += 1) {
                self.spans[i] = self.spans[i + 1];
            }
            self.count -= 1;
        } else if (merge_left) {
            self.spans[idx - 1].len += len;
        } else if (merge_right) {
            self.spans[idx].offset = offset;
            self.spans[idx].len += len;
        } else {
            std.debug.assert(self.count < self.spans.len);
            var i = self.count;
            while (i > idx) : (i -= 1) {
                self.spans[i] = self.spans[i - 1];
            }
            self.spans[idx] = .{ .offset = offset, .len = len };
            self.count += 1;
        }
        self.used -= len;
    }
};

const KernelSlot = struct {
    occupied: bool = false,
    next_free: u32 = invalid_index,
    kernel: DirectLoadedKernel = undefined,
};

const BufferSlot = struct {
    occupied: bool = false,
    next_free: u32 = invalid_index,
    buffer: DirectBuffer = undefined,
};

const StreamSlot = struct {
    occupied: bool = false,
    next_free: u32 = invalid_index,
    stream: DirectStream = undefined,
};

const EventSlot = struct {
    occupied: bool = false,
    next_free: u32 = invalid_index,
    event: DirectEvent = undefined,
};

const SequenceSlot = struct {
    occupied: bool = false,
    next_free: u32 = invalid_index,
    sequence: DirectSequence = undefined,
};

pub fn requirements(limits: Limits) error{ Overflow, CapacityExceeded }!Requirements {
    if (limits.code_bytes < min_code_bytes or
        limits.max_kernels > max_capacity or
        limits.max_buffers > max_capacity or
        limits.max_streams > max_capacity or
        limits.max_events > max_capacity or
        limits.max_sequences > max_capacity or
        limits.timeout_ms == 0)
    {
        return error.CapacityExceeded;
    }
    const kernel_table_bytes = try std.math.mul(usize, limits.max_kernels, @sizeOf(KernelSlot));
    const buffer_table_bytes = try std.math.mul(usize, limits.max_buffers, @sizeOf(BufferSlot));
    const stream_table_bytes = try std.math.mul(usize, limits.max_streams, @sizeOf(StreamSlot));
    const event_table_bytes = try std.math.mul(usize, limits.max_events, @sizeOf(EventSlot));
    const sequence_table_bytes = try std.math.mul(usize, limits.max_sequences, @sizeOf(SequenceSlot));
    const sequence_dispatch_bytes = try std.math.mul(usize, limits.max_sequence_dispatches, @sizeOf(DirectSequenceDispatch));
    const sequence_buffer_bytes = try std.math.mul(usize, limits.max_sequence_buffers, @sizeOf(*DirectBuffer));
    const sequence_scalar_bytes = try std.math.mul(usize, limits.max_sequence_scalars, @sizeOf(model.ScalarArgument));
    const sequence_scalar_offset_bytes = try std.math.mul(usize, limits.max_sequence_scalars, @sizeOf(u32));

    const kernel_spans = if (limits.max_kernels != 0) try std.math.add(usize, limits.max_kernels, 1) else 0;
    const seq_spans = if (limits.max_sequences != 0) try std.math.add(usize, limits.max_sequences, 1) else 0;
    const total_spans = try std.math.add(usize, kernel_spans, try std.math.mul(usize, seq_spans, 6));
    const span_table_bytes = try std.math.mul(usize, total_spans, @sizeOf(Span));

    var host_reserved_bytes: usize = @sizeOf(DirectRuntime);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, kernel_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, limits.kernel_aux_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, buffer_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, stream_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, event_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, sequence_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, sequence_dispatch_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, sequence_buffer_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, sequence_scalar_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, sequence_scalar_offset_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, span_table_bytes);

    return .{
        .runtime_bytes = @sizeOf(DirectRuntime),
        .kernel_table_bytes = kernel_table_bytes,
        .kernel_aux_bytes = limits.kernel_aux_bytes,
        .buffer_table_bytes = buffer_table_bytes,
        .stream_table_bytes = stream_table_bytes,
        .event_table_bytes = event_table_bytes,
        .sequence_table_bytes = sequence_table_bytes,
        .sequence_dispatch_bytes = sequence_dispatch_bytes,
        .sequence_buffer_bytes = sequence_buffer_bytes,
        .sequence_scalar_bytes = sequence_scalar_bytes,
        .sequence_scalar_offset_bytes = sequence_scalar_offset_bytes,
        .span_table_bytes = span_table_bytes,
        .host_reserved_bytes = host_reserved_bytes,
        .code_device_bytes = limits.code_bytes,
    };
}

pub fn isAvailable() bool {
    if (comptime !supported) return false;
    const id = agx.probeIdentity() catch return false;
    return id.isQualified();
}

pub const DirectLoadedKernel = struct {
    runtime: *DirectRuntime,
    slot_index: u32,
    shader: agx.Shader,
    argument_count: u32,
    aux_offset: usize,
    aux_len: usize,

    pub fn deinit(self: *DirectLoadedKernel) void {
        self.runtime.unloadKernel(self);
    }
};

pub const DirectBuffer = struct {
    runtime: *DirectRuntime,
    slot_index: u32,
    hw: agx.Buffer,
    byte_size: usize,
    is_iosurface: bool,

    pub fn deinit(self: *DirectBuffer) void {
        self.runtime.destroyBuffer(self);
    }

    pub fn gpuAddress(self: *const DirectBuffer) u64 {
        return self.hw.gpu;
    }

    pub fn mappedSlice(self: *DirectBuffer) []u8 {
        if (self.byte_size == 0) return &.{};
        const raw = self.hw.bytes();
        return raw[0..self.byte_size];
    }

    pub fn bytesPerRow(self: *const DirectBuffer) u32 {
        return self.hw.bytes_per_row;
    }

    pub fn width(self: *const DirectBuffer) u32 {
        return self.hw.width;
    }

    pub fn height(self: *const DirectBuffer) u32 {
        return self.hw.height;
    }

    pub fn iosurfaceId(self: *const DirectBuffer) u32 {
        return self.hw.iosurface_id;
    }

    pub fn write(self: *DirectBuffer, bytes: []const u8) DirectError!void {
        if (bytes.len > self.byte_size) return error.InvalidBuffer;
        if (bytes.len == 0) return;
        const dst = self.mappedSlice();
        if (dst.ptr == bytes.ptr) return;
        @memcpy(dst[0..bytes.len], bytes);
    }

    pub fn read(self: *DirectBuffer, bytes: []u8) DirectError!void {
        if (bytes.len > self.byte_size) return error.InvalidBuffer;
        if (bytes.len == 0) return;
        const src = self.mappedSlice();
        if (src.ptr == bytes.ptr) return;
        @memcpy(bytes, src[0..bytes.len]);
    }
};

pub const DirectStream = struct {
    runtime: *DirectRuntime,
    slot_index: u32,
    is_default: bool,
    last_stamp: agx.Stamp = 0,

    pub fn synchronize(self: *DirectStream) DirectError!void {
        if (self.last_stamp == 0) return;
        const completion = try self.runtime.ctx.waitForStamp(self.last_stamp, self.runtime.limits.timeout_ms);
        self.runtime.observeStampCompleted(self.last_stamp, completion);
    }

    pub fn query(self: *DirectStream) DirectError!bool {
        if (self.last_stamp == 0) return true;
        return self.runtime.ctx.isCompleted(self.last_stamp);
    }
};

pub const DirectEvent = struct {
    runtime: *DirectRuntime,
    slot_index: u32,
    shared: agx.SharedEvent = .{},

    pub fn record(self: *DirectEvent, stream: *DirectStream) DirectError!void {
        if (stream.runtime != self.runtime) return error.InvalidStream;
        self.shared.record(&self.runtime.ctx.queue, stream.last_stamp);
    }

    pub fn recordStamp(self: *DirectEvent, stamp: agx.Stamp) void {
        self.shared.record(&self.runtime.ctx.queue, stamp);
    }

    pub fn synchronize(self: *DirectEvent) DirectError!void {
        if (!self.shared.recorded) return error.InvalidEvent;
        const completion = try self.shared.wait(self.runtime.limits.timeout_ms);
        self.runtime.observeStampCompleted(self.shared.stamp, completion);
    }

    pub fn query(self: *DirectEvent) DirectError!bool {
        return self.shared.isComplete();
    }

    pub fn isRecorded(self: *const DirectEvent) bool {
        return self.shared.recorded;
    }

    pub fn completedTimestamps(self: *const DirectEvent) [2]u64 {
        return self.shared.completed_timestamps;
    }
};

pub const DirectSequence = struct {
    runtime: *DirectRuntime,
    slot_index: u32,
    dispatches_offset: usize,
    dispatches_len: usize,
    buffers_offset: usize,
    buffers_len: usize,
    scalars_offset: usize,
    scalars_len: usize,
    baked_chain: agx.BakedChain = .{},
    helper_units_offset: usize = 0,
    helper_units_len: usize = 0,
    stream_units_offset: usize = 0,
    stream_units_len: usize = 0,
    data_units_offset: usize = 0,
    data_units_len: usize = 0,

    pub fn isHardwareChained(self: *const DirectSequence) bool {
        return self.baked_chain.isValid();
    }

    pub fn deinit(self: *DirectSequence) void {
        self.runtime.destroySequence(self);
    }
};

pub const DirectRuntime = struct {
    allocator: Allocator,
    limits: Limits,
    ctx: agx.ComputeContext,
    default_stream: DirectStream,
    device_name_buf: [128]u8 = @splat(0),
    device_name_len: usize = 0,
    capacity_detail: ?CapacityDetail = null,
    last_commit_ns: u64 = 0,
    last_observed_stamp: agx.Stamp = 0,

    kernels: []KernelSlot,
    kernel_free_head: u32,
    kernel_used: usize = 0,
    kernel_aux: []u8,
    kernel_aux_spans_buf: []Span,
    kernel_aux_spans: ContiguousSpanPool,

    buffers: []BufferSlot,
    buffer_free_head: u32,
    buffer_used: usize = 0,

    streams: []StreamSlot,
    stream_free_head: u32,
    stream_used: usize = 0,

    events: []EventSlot,
    event_free_head: u32,
    event_used: usize = 0,

    sequences: []SequenceSlot,
    sequence_free_head: u32,
    sequence_used: usize = 0,
    seq_dispatches: []DirectSequenceDispatch,
    seq_dispatch_spans_buf: []Span,
    seq_dispatch_spans: ContiguousSpanPool,
    seq_buffers: []*DirectBuffer,
    seq_buffer_spans_buf: []Span,
    seq_buffer_spans: ContiguousSpanPool,
    seq_scalars: []model.ScalarArgument,
    seq_scalar_data_offsets: []u32,
    seq_scalar_spans_buf: []Span,
    seq_scalar_spans: ContiguousSpanPool,
    seq_helper_buf: agx.Buffer = .{},
    seq_stream_buf: agx.Buffer = .{},
    seq_data_buf: agx.Buffer = .{},
    seq_helper_spans_buf: []Span,
    seq_helper_spans: ContiguousSpanPool,
    seq_stream_spans_buf: []Span,
    seq_stream_spans: ContiguousSpanPool,
    seq_data_spans_buf: []Span,
    seq_data_spans: ContiguousSpanPool,

    pub fn init(allocator: Allocator) DirectError!*DirectRuntime {
        return initWith(allocator, .{});
    }

    pub fn initWith(allocator: Allocator, limits: Limits) DirectError!*DirectRuntime {
        if (comptime !supported) return error.UnsupportedPlatform;
        _ = try requirements(limits);

        var ctx = try agx.ComputeContext.initWith(.{ .code_bytes = limits.code_bytes });
        errdefer ctx.deinit();

        const self = try allocator.create(DirectRuntime);
        errdefer allocator.destroy(self);

        const kernels = try allocator.alloc(KernelSlot, limits.max_kernels);
        errdefer allocator.free(kernels);
        const kernel_aux = try allocator.alloc(u8, limits.kernel_aux_bytes);
        errdefer allocator.free(kernel_aux);
        const kernel_span_cap = if (limits.max_kernels != 0) limits.max_kernels + 1 else 0;
        const kernel_aux_spans_buf = try allocator.alloc(Span, kernel_span_cap);
        errdefer allocator.free(kernel_aux_spans_buf);

        const buffers = try allocator.alloc(BufferSlot, limits.max_buffers);
        errdefer allocator.free(buffers);
        const streams = try allocator.alloc(StreamSlot, limits.max_streams);
        errdefer allocator.free(streams);
        const events = try allocator.alloc(EventSlot, limits.max_events);
        errdefer allocator.free(events);

        const sequences = try allocator.alloc(SequenceSlot, limits.max_sequences);
        errdefer allocator.free(sequences);
        const seq_dispatches = try allocator.alloc(DirectSequenceDispatch, limits.max_sequence_dispatches);
        errdefer allocator.free(seq_dispatches);
        const seq_buffers = try allocator.alloc(*DirectBuffer, limits.max_sequence_buffers);
        errdefer allocator.free(seq_buffers);
        const seq_scalars = try allocator.alloc(model.ScalarArgument, limits.max_sequence_scalars);
        errdefer allocator.free(seq_scalars);
        const seq_scalar_data_offsets = try allocator.alloc(u32, limits.max_sequence_scalars);
        errdefer allocator.free(seq_scalar_data_offsets);

        const seq_span_cap = if (limits.max_sequences != 0) limits.max_sequences + 1 else 0;
        const seq_dispatch_spans_buf = try allocator.alloc(Span, seq_span_cap);
        errdefer allocator.free(seq_dispatch_spans_buf);
        const seq_buffer_spans_buf = try allocator.alloc(Span, seq_span_cap);
        errdefer allocator.free(seq_buffer_spans_buf);
        const seq_scalar_spans_buf = try allocator.alloc(Span, seq_span_cap);
        errdefer allocator.free(seq_scalar_spans_buf);
        const seq_helper_spans_buf = try allocator.alloc(Span, seq_span_cap);
        errdefer allocator.free(seq_helper_spans_buf);
        const seq_stream_spans_buf = try allocator.alloc(Span, seq_span_cap);
        errdefer allocator.free(seq_stream_spans_buf);
        const seq_data_spans_buf = try allocator.alloc(Span, seq_span_cap);
        errdefer allocator.free(seq_data_spans_buf);

        var seq_helper_buf: agx.Buffer = .{};
        var seq_stream_buf: agx.Buffer = .{};
        var seq_data_buf: agx.Buffer = .{};
        errdefer {
            ctx.freeBuffer(&seq_data_buf);
            ctx.freeBuffer(&seq_stream_buf);
            ctx.freeBuffer(&seq_helper_buf);
        }
        if (limits.max_sequences != 0 and limits.max_sequence_dispatches != 0) {
            const helper_raw = std.math.mul(u64, limits.max_sequence_dispatches, 512) catch return error.Overflow;
            const helper_bytes = std.mem.alignForward(u64, @max(helper_raw, 0x10000), 0x4000);
            const stream_base = std.math.mul(u64, limits.max_sequence_dispatches, 48) catch return error.Overflow;
            const stream_pad = std.math.mul(u64, limits.max_sequences, 64) catch return error.Overflow;
            const stream_raw = std.math.add(u64, stream_base, stream_pad) catch return error.Overflow;
            const stream_bytes = std.mem.alignForward(u64, @max(stream_raw, 0x8000), 0x4000);
            const data_d = std.math.mul(u64, limits.max_sequence_dispatches, agx.compute.baked_dispatch_data_bytes) catch return error.Overflow;
            const data_s = std.math.mul(u64, limits.max_sequence_scalars, agx.compute.baked_scalar_stride) catch return error.Overflow;
            const data_raw = std.math.add(u64, data_d, data_s) catch return error.Overflow;
            const data_bytes = std.mem.alignForward(u64, @max(data_raw, 0x8000), 0x4000);
            seq_helper_buf = try ctx.allocHelperBuffer(helper_bytes);
            seq_stream_buf = try ctx.allocStreamBuffer(stream_bytes);
            seq_data_buf = try ctx.allocBuffer(data_bytes);
            @memset(seq_helper_buf.bytes(), 0);
            @memset(seq_stream_buf.bytes(), 0);
            @memset(seq_data_buf.bytes(), 0);
        }

        initFreeList(KernelSlot, kernels);
        initFreeList(BufferSlot, buffers);
        initFreeList(StreamSlot, streams);
        initFreeList(EventSlot, events);
        initFreeList(SequenceSlot, sequences);

        self.* = .{
            .allocator = allocator,
            .limits = limits,
            .ctx = ctx,
            .default_stream = undefined,
            .kernels = kernels,
            .kernel_free_head = if (kernels.len != 0) 0 else invalid_index,
            .kernel_aux = kernel_aux,
            .kernel_aux_spans_buf = kernel_aux_spans_buf,
            .kernel_aux_spans = ContiguousSpanPool.init(kernel_aux_spans_buf, kernel_aux.len),
            .buffers = buffers,
            .buffer_free_head = if (buffers.len != 0) 0 else invalid_index,
            .streams = streams,
            .stream_free_head = if (streams.len != 0) 0 else invalid_index,
            .events = events,
            .event_free_head = if (events.len != 0) 0 else invalid_index,
            .sequences = sequences,
            .sequence_free_head = if (sequences.len != 0) 0 else invalid_index,
            .seq_dispatches = seq_dispatches,
            .seq_dispatch_spans_buf = seq_dispatch_spans_buf,
            .seq_dispatch_spans = ContiguousSpanPool.init(seq_dispatch_spans_buf, seq_dispatches.len),
            .seq_buffers = seq_buffers,
            .seq_buffer_spans_buf = seq_buffer_spans_buf,
            .seq_buffer_spans = ContiguousSpanPool.init(seq_buffer_spans_buf, seq_buffers.len),
            .seq_scalars = seq_scalars,
            .seq_scalar_data_offsets = seq_scalar_data_offsets,
            .seq_scalar_spans_buf = seq_scalar_spans_buf,
            .seq_scalar_spans = ContiguousSpanPool.init(seq_scalar_spans_buf, seq_scalars.len),
            .seq_helper_buf = seq_helper_buf,
            .seq_stream_buf = seq_stream_buf,
            .seq_data_buf = seq_data_buf,
            .seq_helper_spans_buf = seq_helper_spans_buf,
            .seq_helper_spans = ContiguousSpanPool.init(seq_helper_spans_buf, @intCast(seq_helper_buf.size / 64)),
            .seq_stream_spans_buf = seq_stream_spans_buf,
            .seq_stream_spans = ContiguousSpanPool.init(seq_stream_spans_buf, @intCast(seq_stream_buf.size / 64)),
            .seq_data_spans_buf = seq_data_spans_buf,
            .seq_data_spans = ContiguousSpanPool.init(seq_data_spans_buf, @intCast(seq_data_buf.size / 16)),
        };
        self.default_stream = .{
            .runtime = self,
            .slot_index = invalid_index,
            .is_default = true,
            .last_stamp = 0,
        };
        self.populateDeviceName();
        return self;
    }

    pub fn deinit(self: *DirectRuntime) void {
        if (!self.ctx.queue.quarantined) {
            self.ctx.waitIdle(self.limits.timeout_ms) catch {};
        }
        for (self.buffers) |*slot| {
            if (slot.occupied) {
                self.ctx.freeBuffer(&slot.buffer.hw);
                slot.occupied = false;
            }
        }
        self.ctx.freeBuffer(&self.seq_data_buf);
        self.ctx.freeBuffer(&self.seq_stream_buf);
        self.ctx.freeBuffer(&self.seq_helper_buf);
        self.ctx.deinit();
        const allocator = self.allocator;
        allocator.free(self.seq_data_spans_buf);
        allocator.free(self.seq_stream_spans_buf);
        allocator.free(self.seq_helper_spans_buf);
        allocator.free(self.seq_scalar_spans_buf);
        allocator.free(self.seq_buffer_spans_buf);
        allocator.free(self.seq_dispatch_spans_buf);
        allocator.free(self.seq_scalar_data_offsets);
        allocator.free(self.seq_scalars);
        allocator.free(self.seq_buffers);
        allocator.free(self.seq_dispatches);
        allocator.free(self.sequences);
        allocator.free(self.events);
        allocator.free(self.streams);
        allocator.free(self.buffers);
        allocator.free(self.kernel_aux_spans_buf);
        allocator.free(self.kernel_aux);
        allocator.free(self.kernels);
        allocator.destroy(self);
    }

    pub fn deviceName(self: *const DirectRuntime) []const u8 {
        return self.device_name_buf[0..self.device_name_len];
    }

    pub fn capacityFailure(self: *const DirectRuntime) ?CapacityDetail {
        return self.capacity_detail;
    }

    pub fn defaultStream(self: *DirectRuntime) *DirectStream {
        return &self.default_stream;
    }

    pub fn loadArchive(
        self: *DirectRuntime,
        archive_bytes: []const u8,
        entry_name: []const u8,
        argument_count: u32,
    ) DirectError!*DirectLoadedKernel {
        self.capacity_detail = null;
        if (archive_bytes.len == 0 or entry_name.len == 0) return error.InvalidArtifact;
        if (argument_count > max_kernel_args) return error.LaunchArgumentMismatch;
        if (self.kernel_free_head == invalid_index) {
            self.capacity_detail = .{
                .class = .kernels,
                .limit = self.kernels.len,
                .used = self.kernel_used,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }

        const parsed = try agx.findKernel(archive_bytes, entry_name);
        const aux_needed = parsed.cp_code.len + parsed.pconst_data.len;
        const aux_offset = if (aux_needed != 0)
            self.kernel_aux_spans.alloc(aux_needed) orelse {
                self.capacity_detail = .{
                    .class = .kernel_aux_bytes,
                    .limit = self.kernel_aux.len,
                    .used = self.kernel_aux_spans.used,
                    .requested = aux_needed,
                };
                return error.CapacityExceeded;
            }
        else
            0;
        errdefer if (aux_needed != 0) self.kernel_aux_spans.free(aux_offset, aux_needed);

        var owned_image = parsed;
        if (parsed.cp_code.len != 0) {
            @memcpy(self.kernel_aux[aux_offset..][0..parsed.cp_code.len], parsed.cp_code);
            owned_image.cp_code = self.kernel_aux[aux_offset..][0..parsed.cp_code.len];
        } else {
            owned_image.cp_code = &.{};
        }
        if (parsed.pconst_data.len != 0) {
            const poff = aux_offset + parsed.cp_code.len;
            @memcpy(self.kernel_aux[poff..][0..parsed.pconst_data.len], parsed.pconst_data);
            owned_image.pconst_data = self.kernel_aux[poff..][0..parsed.pconst_data.len];
        } else {
            owned_image.pconst_data = &.{};
        }

        const full_code_len = if (parsed.code_bytes.len != 0) parsed.code_bytes.len else parsed.main_code.len;
        var shader = self.ctx.loadKernel(owned_image) catch |err| {
            if (err == error.OutOfCodeSpace) {
                self.capacity_detail = .{
                    .class = .code_bytes,
                    .limit = @intCast(self.limits.code_bytes),
                    .used = self.ctx.code_cursor,
                    .requested = full_code_len,
                };
            }
            return err;
        };
        const code_offset: usize = @intCast(shader.shader_gpu - self.ctx.code.gpu);
        const entry_off = if (parsed.code_bytes.len != 0) parsed.main_offset else 0;
        const base_offset = code_offset - entry_off;
        shader.image.code_bytes = self.ctx.code.bytes()[base_offset..][0..full_code_len];
        shader.image.main_offset = entry_off;
        shader.image.main_code = self.ctx.code.bytes()[code_offset..][0..parsed.main_code.len];

        const idx = self.kernel_free_head;
        const slot = &self.kernels[idx];
        self.kernel_free_head = slot.next_free;
        slot.next_free = invalid_index;
        slot.occupied = true;
        slot.kernel = .{
            .runtime = self,
            .slot_index = idx,
            .shader = shader,
            .argument_count = argument_count,
            .aux_offset = aux_offset,
            .aux_len = aux_needed,
        };
        self.kernel_used += 1;
        return &slot.kernel;
    }

    pub fn unloadKernel(self: *DirectRuntime, kernel: *DirectLoadedKernel) void {
        const idx = kernel.slot_index;
        if (idx >= self.kernels.len) return;
        const slot = &self.kernels[idx];
        if (!slot.occupied or &slot.kernel != kernel) return;
        if (kernel.aux_len != 0) {
            self.kernel_aux_spans.free(kernel.aux_offset, kernel.aux_len);
        }
        slot.occupied = false;
        slot.next_free = self.kernel_free_head;
        self.kernel_free_head = idx;
        self.kernel_used -= 1;
        if (self.kernel_used == 0) {
            if (!self.ctx.queue.quarantined and self.ctx.queue.pending_count > 0) {
                self.ctx.waitIdle(self.limits.timeout_ms) catch {};
            }
            self.ctx.code_cursor = 0x100;
        }
    }

    pub fn allocBuffer(self: *DirectRuntime, byte_size: usize) DirectError!*DirectBuffer {
        self.capacity_detail = null;
        if (byte_size == 0) return error.InvalidBuffer;
        if (self.buffer_free_head == invalid_index) {
            self.capacity_detail = .{
                .class = .buffers,
                .limit = self.buffers.len,
                .used = self.buffer_used,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }
        const hw = try self.ctx.allocBuffer(byte_size);
        const idx = self.buffer_free_head;
        const slot = &self.buffers[idx];
        self.buffer_free_head = slot.next_free;
        slot.next_free = invalid_index;
        slot.occupied = true;
        slot.buffer = .{
            .runtime = self,
            .slot_index = idx,
            .hw = hw,
            .byte_size = byte_size,
            .is_iosurface = false,
        };
        self.buffer_used += 1;
        return &slot.buffer;
    }

    pub fn importIOSurface(self: *DirectRuntime, surface: iosurface.Surface) DirectError!*DirectBuffer {
        self.capacity_detail = null;
        if (self.buffer_free_head == invalid_index) {
            self.capacity_detail = .{
                .class = .buffers,
                .limit = self.buffers.len,
                .used = self.buffer_used,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }
        const hw = try self.ctx.importIOSurface(surface);
        const idx = self.buffer_free_head;
        const slot = &self.buffers[idx];
        self.buffer_free_head = slot.next_free;
        slot.next_free = invalid_index;
        slot.occupied = true;
        slot.buffer = .{
            .runtime = self,
            .slot_index = idx,
            .hw = hw,
            .byte_size = @intCast(hw.size),
            .is_iosurface = true,
        };
        self.buffer_used += 1;
        return &slot.buffer;
    }

    pub fn destroyBuffer(self: *DirectRuntime, buffer: *DirectBuffer) void {
        const idx = buffer.slot_index;
        if (idx >= self.buffers.len) return;
        const slot = &self.buffers[idx];
        if (!slot.occupied or &slot.buffer != buffer) return;
        if (!self.ctx.queue.quarantined and self.ctx.queue.pending_count > 0) {
            self.ctx.waitIdle(self.limits.timeout_ms) catch {};
        }
        self.ctx.freeBuffer(&slot.buffer.hw);
        slot.occupied = false;
        slot.next_free = self.buffer_free_head;
        self.buffer_free_head = idx;
        self.buffer_used -= 1;
    }

    pub fn createStream(self: *DirectRuntime) DirectError!*DirectStream {
        self.capacity_detail = null;
        if (self.stream_free_head == invalid_index) {
            self.capacity_detail = .{
                .class = .streams,
                .limit = self.streams.len,
                .used = self.stream_used,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }
        const idx = self.stream_free_head;
        const slot = &self.streams[idx];
        self.stream_free_head = slot.next_free;
        slot.next_free = invalid_index;
        slot.occupied = true;
        slot.stream = .{
            .runtime = self,
            .slot_index = idx,
            .is_default = false,
            .last_stamp = 0,
        };
        self.stream_used += 1;
        return &slot.stream;
    }

    pub fn destroyStream(self: *DirectRuntime, stream: *DirectStream) void {
        if (stream.is_default) return;
        const idx = stream.slot_index;
        if (idx >= self.streams.len) return;
        const slot = &self.streams[idx];
        if (!slot.occupied or &slot.stream != stream) return;
        slot.occupied = false;
        slot.next_free = self.stream_free_head;
        self.stream_free_head = idx;
        self.stream_used -= 1;
    }

    pub fn createEvent(self: *DirectRuntime) DirectError!*DirectEvent {
        self.capacity_detail = null;
        if (self.event_free_head == invalid_index) {
            self.capacity_detail = .{
                .class = .events,
                .limit = self.events.len,
                .used = self.event_used,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }
        const idx = self.event_free_head;
        const slot = &self.events[idx];
        self.event_free_head = slot.next_free;
        slot.next_free = invalid_index;
        slot.occupied = true;
        slot.event = .{
            .runtime = self,
            .slot_index = idx,
            .shared = .{},
        };
        self.event_used += 1;
        return &slot.event;
    }

    pub fn destroyEvent(self: *DirectRuntime, event: *DirectEvent) void {
        const idx = event.slot_index;
        if (idx >= self.events.len) return;
        const slot = &self.events[idx];
        if (!slot.occupied or &slot.event != event) return;
        slot.occupied = false;
        slot.next_free = self.event_free_head;
        self.event_free_head = idx;
        self.event_used -= 1;
    }

    pub fn synchronize(self: *DirectRuntime) DirectError!void {
        try self.ctx.waitIdle(self.limits.timeout_ms);
    }

    pub fn copyBuffer(
        self: *DirectRuntime,
        src: *DirectBuffer,
        src_offset: u64,
        dst: *DirectBuffer,
        dst_offset: u64,
        byte_size: u64,
    ) DirectError!void {
        if (src_offset > src.byte_size or byte_size > src.byte_size - src_offset) return error.InvalidBuffer;
        if (dst_offset > dst.byte_size or byte_size > dst.byte_size - dst_offset) return error.InvalidBuffer;
        if (byte_size == 0) return;
        try self.synchronize();
        const src_off: usize = @intCast(src_offset);
        const dst_off: usize = @intCast(dst_offset);
        const len: usize = @intCast(byte_size);
        const src_bytes = src.mappedSlice()[src_off..][0..len];
        const dst_bytes = dst.mappedSlice()[dst_off..][0..len];
        if (src == dst and dst_off > src_off and dst_off < src_off + len) {
            std.mem.copyBackwards(u8, dst_bytes, src_bytes);
        } else {
            std.mem.copyForwards(u8, dst_bytes, src_bytes);
        }
    }

    pub fn applyScrollCopies(
        self: *DirectRuntime,
        fb: *DirectBuffer,
        fb_stride: u32,
        copies: []const ScrollCopy,
    ) DirectError!void {
        if (copies.len == 0) return;
        if (fb_stride == 0) return error.InvalidBuffer;
        const row_bytes: usize = @as(usize, fb_stride) * 4;
        for (copies) |copy| {
            if (copy.width == 0 or copy.height == 0) continue;
            if (@as(u64, copy.src_x) + copy.width > fb_stride) return error.InvalidBuffer;
            if (@as(u64, copy.dst_x) + copy.width > fb_stride) return error.InvalidBuffer;
            const max_y = @as(u64, @max(copy.src_y, copy.dst_y)) + copy.height;
            const needed = std.math.mul(u64, max_y, row_bytes) catch return error.InvalidBuffer;
            if (needed > fb.byte_size) return error.InvalidBuffer;
        }
        try self.synchronize();
        const mem = fb.mappedSlice();
        for (copies) |copy| {
            if (copy.width == 0 or copy.height == 0) continue;
            if (copy.src_x == copy.dst_x and copy.src_y == copy.dst_y) continue;
            const span_bytes: usize = @as(usize, copy.width) * 4;
            if (copy.dst_y > copy.src_y) {
                var row: usize = copy.height;
                while (row > 0) {
                    row -= 1;
                    const src_off = (@as(usize, copy.src_y) + row) * row_bytes + @as(usize, copy.src_x) * 4;
                    const dst_off = (@as(usize, copy.dst_y) + row) * row_bytes + @as(usize, copy.dst_x) * 4;
                    std.mem.copyForwards(u8, mem[dst_off..][0..span_bytes], mem[src_off..][0..span_bytes]);
                }
            } else if (copy.dst_y < copy.src_y) {
                for (0..copy.height) |row| {
                    const src_off = (@as(usize, copy.src_y) + row) * row_bytes + @as(usize, copy.src_x) * 4;
                    const dst_off = (@as(usize, copy.dst_y) + row) * row_bytes + @as(usize, copy.dst_x) * 4;
                    std.mem.copyForwards(u8, mem[dst_off..][0..span_bytes], mem[src_off..][0..span_bytes]);
                }
            } else {
                for (0..copy.height) |row| {
                    const src_off = (@as(usize, copy.src_y) + row) * row_bytes + @as(usize, copy.src_x) * 4;
                    const dst_off = (@as(usize, copy.dst_y) + row) * row_bytes + @as(usize, copy.dst_x) * 4;
                    if (dst_off > src_off) {
                        std.mem.copyBackwards(u8, mem[dst_off..][0..span_bytes], mem[src_off..][0..span_bytes]);
                    } else {
                        std.mem.copyForwards(u8, mem[dst_off..][0..span_bytes], mem[src_off..][0..span_bytes]);
                    }
                }
            }
        }
    }

    pub fn launch(
        self: *DirectRuntime,
        kernel: *DirectLoadedKernel,
        buffers: []const *DirectBuffer,
        scalars: []const model.ScalarArgument,
        stream: ?*DirectStream,
        wait_events: []const *DirectEvent,
        signal_event: ?*DirectEvent,
        grid: [3]u32,
        threadgroup: [3]u32,
    ) DirectError!void {
        const entry = [_]SequenceDispatchInput{.{
            .kernel = kernel,
            .buffers = buffers,
            .scalars = scalars,
            .grid = grid,
            .threadgroup = threadgroup,
        }};
        var failed_index: ?usize = null;
        return self.launchDispatches(&entry, stream, wait_events, signal_event, &.{}, &failed_index);
    }

    pub fn launchDispatches(
        self: *DirectRuntime,
        entries: []const SequenceDispatchInput,
        stream: ?*DirectStream,
        wait_events: []const *DirectEvent,
        signal_event: ?*DirectEvent,
        extra_signals: []const *DirectEvent,
        failed_index: *?usize,
    ) DirectError!void {
        failed_index.* = null;
        if (entries.len == 0) return error.InvalidArgument;
        if (wait_events.len > max_wait_events) return error.InvalidEvent;
        for (wait_events) |ev| {
            if (ev.runtime != self or !ev.shared.recorded) return error.InvalidEvent;
        }
        if (signal_event) |ev| {
            if (ev.runtime != self) return error.InvalidEvent;
        }
        for (extra_signals) |ev| {
            if (ev.runtime != self) return error.InvalidEvent;
        }
        const actual_stream = stream orelse &self.default_stream;
        if (actual_stream.runtime != self) return error.InvalidStream;

        for (entries, 0..) |entry, idx| {
            failed_index.* = idx;
            if (entry.kernel.runtime != self) return error.InvalidArtifact;
            const arg_count = entry.buffers.len + entry.scalars.len;
            if (arg_count != entry.kernel.argument_count or arg_count > max_kernel_args) {
                return error.LaunchArgumentMismatch;
            }
            for (entry.grid) |d| if (d == 0) return error.LaunchArgumentMismatch;
            for (entry.threadgroup) |d| if (d == 0) return error.LaunchArgumentMismatch;
            for (entry.buffers) |b| if (b.runtime != self or b.hw.handle == 0) return error.InvalidBuffer;
        }
        failed_index.* = null;

        const synchronize_after = stream == null and wait_events.len == 0 and signal_event == null and extra_signals.len == 0;
        const max_res_user = agx.abi.max_segment_resources - 5;

        var last_stamp: agx.Stamp = actual_stream.last_stamp;
        var cursor: usize = 0;
        while (cursor < entries.len) {
            sys.thread.observe.begin("gpu.encode");
            var encode_open = true;
            errdefer if (encode_open) sys.thread.observe.end("gpu.encode");

            var batch: [agx.abi.max_dispatches]agx.Dispatch = undefined;
            var batch_scalars: [agx.abi.max_dispatches][max_kernel_args]agx.InlineScalar = undefined;
            var resident: [agx.abi.max_segment_resources]agx.Buffer = undefined;
            var batch_len: usize = 0;
            var resident_len: usize = 0;

            while (cursor < entries.len and batch_len < agx.abi.max_dispatches) {
                const entry = entries[cursor];
                var added_handles: [max_kernel_args]u32 = undefined;
                var added_count: usize = 0;
                for (entry.buffers) |b| {
                    var seen = false;
                    for (resident[0..resident_len]) |r| {
                        if (r.handle == b.hw.handle) {
                            seen = true;
                            break;
                        }
                    }
                    if (!seen) {
                        for (added_handles[0..added_count]) |h| {
                            if (h == b.hw.handle) {
                                seen = true;
                                break;
                            }
                        }
                    }
                    if (!seen) {
                        added_handles[added_count] = b.hw.handle;
                        added_count += 1;
                    }
                }
                if (resident_len + added_count > max_res_user) {
                    if (batch_len == 0) return error.TooManyResources;
                    break;
                }

                var dd: agx.Dispatch = .{
                    .shader = entry.kernel.shader,
                    .groups = .{ .x = entry.grid[0], .y = entry.grid[1], .z = entry.grid[2] },
                    .threads_per_group = .{ .x = entry.threadgroup[0], .y = entry.threadgroup[1], .z = entry.threadgroup[2] },
                };
                for (entry.buffers, 0..) |b, i| {
                    dd.buffers[i] = b.hw.gpu;
                    var exists = false;
                    for (resident[0..resident_len]) |r| {
                        if (r.handle == b.hw.handle) {
                            exists = true;
                            break;
                        }
                    }
                    if (!exists) {
                        resident[resident_len] = b.hw;
                        resident_len += 1;
                    }
                }
                for (entry.scalars, 0..) |sc, i| {
                    batch_scalars[batch_len][i] = lowerInlineScalar(@intCast(entry.buffers.len + i), sc);
                }
                dd.inline_scalars = batch_scalars[batch_len][0..entry.scalars.len];
                batch[batch_len] = dd;
                batch_len += 1;
                cursor += 1;
            }

            sys.thread.observe.end("gpu.encode");
            encode_open = false;

            failed_index.* = cursor - batch_len;
            sys.thread.observe.begin("gpu.commit");
            defer sys.thread.observe.end("gpu.commit");
            last_stamp = try self.ctx.submitAsync(
                batch[0..batch_len],
                resident[0..resident_len],
                self.limits.timeout_ms,
            );
            self.last_commit_ns = observeNowNs();
            failed_index.* = null;
        }

        actual_stream.last_stamp = last_stamp;
        if (signal_event) |ev| ev.recordStamp(last_stamp);
        for (extra_signals) |ev| ev.recordStamp(last_stamp);
        if (synchronize_after) {
            const completion = try self.ctx.waitForStamp(last_stamp, self.limits.timeout_ms);
            self.observeStampCompleted(last_stamp, completion);
        }
    }

    fn observeStampCompleted(self: *DirectRuntime, stamp: agx.Stamp, completion: agx.Completion) void {
        if (stamp == 0 or stamp <= self.last_observed_stamp) return;
        self.last_observed_stamp = stamp;
        const done_ns = observeNowNs();
        const complete_ns = if (self.last_commit_ns != 0) done_ns -| self.last_commit_ns else 0;
        sys.thread.observe.span("gpu.complete", complete_ns);
        const raw_ticks: u64 = if (completion.timestamps0[1] > completion.timestamps0[0])
            completion.timestamps0[1] - completion.timestamps0[0]
        else if (completion.timestamps1[1] > completion.timestamps1[0])
            completion.timestamps1[1] - completion.timestamps1[0]
        else
            0;
        const hw_ns: u64 = if (raw_ticks != 0)
            @intCast(@min(std.math.maxInt(u64), (@as(u128, raw_ticks) * 125) / 3))
        else
            0;
        const exec_ns = if (hw_ns > 0) hw_ns else @max(@as(u64, 1), complete_ns);
        sys.thread.observe.span("gpu.exec", exec_ns);
    }

    pub const SequenceReservation = struct {
        dispatches_offset: usize,
        dispatches_len: usize,
        buffers_offset: usize,
        buffers_len: usize,
        scalars_offset: usize,
        scalars_len: usize,
    };

    pub fn reserveSequence(
        self: *DirectRuntime,
        dispatch_count: usize,
        buffer_count: usize,
        scalar_count: usize,
    ) DirectError!SequenceReservation {
        self.capacity_detail = null;
        if (dispatch_count == 0) return error.InvalidArgument;
        if (self.sequence_free_head == invalid_index) {
            self.capacity_detail = .{
                .class = .sequences,
                .limit = self.sequences.len,
                .used = self.sequence_used,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }
        const d_off = self.seq_dispatch_spans.alloc(dispatch_count) orelse {
            self.capacity_detail = .{
                .class = .sequence_dispatches,
                .limit = self.seq_dispatches.len,
                .used = self.seq_dispatch_spans.used,
                .requested = dispatch_count,
            };
            return error.CapacityExceeded;
        };
        errdefer self.seq_dispatch_spans.free(d_off, dispatch_count);

        const b_off = self.seq_buffer_spans.alloc(buffer_count) orelse {
            self.capacity_detail = .{
                .class = .sequence_buffers,
                .limit = self.seq_buffers.len,
                .used = self.seq_buffer_spans.used,
                .requested = buffer_count,
            };
            return error.CapacityExceeded;
        };
        errdefer self.seq_buffer_spans.free(b_off, buffer_count);

        const s_off = self.seq_scalar_spans.alloc(scalar_count) orelse {
            self.capacity_detail = .{
                .class = .sequence_scalars,
                .limit = self.seq_scalars.len,
                .used = self.seq_scalar_spans.used,
                .requested = scalar_count,
            };
            return error.CapacityExceeded;
        };
        return .{
            .dispatches_offset = d_off,
            .dispatches_len = dispatch_count,
            .buffers_offset = b_off,
            .buffers_len = buffer_count,
            .scalars_offset = s_off,
            .scalars_len = scalar_count,
        };
    }

    pub fn cancelSequenceReservation(self: *DirectRuntime, res: SequenceReservation) void {
        self.seq_dispatch_spans.free(res.dispatches_offset, res.dispatches_len);
        self.seq_buffer_spans.free(res.buffers_offset, res.buffers_len);
        self.seq_scalar_spans.free(res.scalars_offset, res.scalars_len);
    }

    pub fn commitSequenceReservation(self: *DirectRuntime, res: SequenceReservation) *DirectSequence {
        const slot_idx = self.sequence_free_head;
        const slot = &self.sequences[slot_idx];
        self.sequence_free_head = slot.next_free;
        slot.next_free = invalid_index;
        slot.occupied = true;
        slot.sequence = .{
            .runtime = self,
            .slot_index = slot_idx,
            .dispatches_offset = res.dispatches_offset,
            .dispatches_len = res.dispatches_len,
            .buffers_offset = res.buffers_offset,
            .buffers_len = res.buffers_len,
            .scalars_offset = res.scalars_offset,
            .scalars_len = res.scalars_len,
        };
        self.tryBakeSequence(&slot.sequence);
        self.sequence_used += 1;
        return &slot.sequence;
    }

    fn tryBakeSequence(self: *DirectRuntime, seq: *DirectSequence) void {
        if (seq.dispatches_len == 0 or
            self.seq_helper_buf.handle == 0 or
            self.seq_stream_buf.handle == 0 or
            self.seq_data_buf.handle == 0) return;

        const dispatches = self.seq_dispatches[seq.dispatches_offset..][0..seq.dispatches_len];
        var helper_bytes_needed: usize = 0;
        for (dispatches) |d| {
            const pbound = agx.encode.maxPreambleBytes(&d.kernel.shader.image) catch return;
            helper_bytes_needed = std.math.add(usize, helper_bytes_needed, pbound) catch return;
        }
        const stream_raw = std.math.add(
            usize,
            std.math.mul(usize, dispatches.len, @sizeOf(agx.abi.CdmDispatch)) catch return,
            4,
        ) catch return;
        const stream_bytes_needed = std.mem.alignForward(usize, stream_raw, 64);
        const data_d = std.math.mul(usize, dispatches.len, agx.compute.baked_dispatch_data_bytes) catch return;
        const data_s = std.math.mul(usize, seq.scalars_len, agx.compute.baked_scalar_stride) catch return;
        const data_bytes_needed = std.math.add(usize, data_d, data_s) catch return;

        const helper_units = helper_bytes_needed / 64;
        const stream_units = stream_bytes_needed / 64;
        const data_units = data_bytes_needed / 16;

        const h_off = self.seq_helper_spans.alloc(helper_units) orelse return;
        const s_off = self.seq_stream_spans.alloc(stream_units) orelse {
            self.seq_helper_spans.free(h_off, helper_units);
            return;
        };
        const d_off = self.seq_data_spans.alloc(data_units) orelse {
            self.seq_stream_spans.free(s_off, stream_units);
            self.seq_helper_spans.free(h_off, helper_units);
            return;
        };

        var builder = self.ctx.beginBakedChain(.{
            .helper_buffer = self.seq_helper_buf,
            .helper_offset = h_off * 64,
            .helper_len = helper_bytes_needed,
            .stream_buffer = self.seq_stream_buf,
            .stream_offset = s_off * 64,
            .stream_len = stream_bytes_needed,
            .data_buffer = self.seq_data_buf,
            .data_offset = d_off * 16,
            .data_len = data_bytes_needed,
        }) catch {
            self.seq_data_spans.free(d_off, data_units);
            self.seq_stream_spans.free(s_off, stream_units);
            self.seq_helper_spans.free(h_off, helper_units);
            return;
        };

        var inline_scalars: [max_kernel_args]agx.InlineScalar = undefined;
        var resident_bufs: [max_kernel_args]agx.Buffer = undefined;
        var scalar_offs: [max_kernel_args]usize = undefined;
        for (dispatches) |d| {
            const bufs = self.seq_buffers[d.buffers_offset..][0..d.buffers_len];
            const scs = self.seq_scalars[d.scalars_offset..][0..d.scalars_len];
            var dd: agx.Dispatch = .{
                .shader = d.kernel.shader,
                .groups = .{ .x = d.grid[0], .y = d.grid[1], .z = d.grid[2] },
                .threads_per_group = .{ .x = d.threadgroup[0], .y = d.threadgroup[1], .z = d.threadgroup[2] },
            };
            for (bufs, 0..) |b, i| {
                dd.buffers[i] = b.hw.gpu;
                resident_bufs[i] = b.hw;
            }
            for (scs, 0..) |sc, i| {
                inline_scalars[i] = lowerInlineScalar(@intCast(bufs.len + i), sc);
            }
            dd.inline_scalars = inline_scalars[0..scs.len];
            builder.push(dd, resident_bufs[0..bufs.len], scalar_offs[0..scs.len]) catch {
                self.seq_data_spans.free(d_off, data_units);
                self.seq_stream_spans.free(s_off, stream_units);
                self.seq_helper_spans.free(h_off, helper_units);
                return;
            };
            for (0..scs.len) |i| {
                self.seq_scalar_data_offsets[d.scalars_offset + i] = @intCast(scalar_offs[i]);
            }
        }
        const baked = builder.finish() catch {
            self.seq_data_spans.free(d_off, data_units);
            self.seq_stream_spans.free(s_off, stream_units);
            self.seq_helper_spans.free(h_off, helper_units);
            return;
        };
        seq.baked_chain = baked;
        seq.helper_units_offset = h_off;
        seq.helper_units_len = helper_units;
        seq.stream_units_offset = s_off;
        seq.stream_units_len = stream_units;
        seq.data_units_offset = d_off;
        seq.data_units_len = data_units;
    }

    pub fn recordSequence(
        self: *DirectRuntime,
        entries: []const SequenceDispatchInput,
    ) DirectError!*DirectSequence {
        self.capacity_detail = null;
        if (entries.len == 0) return error.InvalidArgument;

        var total_buffers: usize = 0;
        var total_scalars: usize = 0;
        for (entries) |entry| {
            if (entry.kernel.runtime != self) return error.InvalidArtifact;
            const arg_count = entry.buffers.len + entry.scalars.len;
            if (arg_count != entry.kernel.argument_count or arg_count > max_kernel_args) {
                return error.LaunchArgumentMismatch;
            }
            for (entry.grid) |d| if (d == 0) return error.LaunchArgumentMismatch;
            for (entry.threadgroup) |d| if (d == 0) return error.LaunchArgumentMismatch;
            for (entry.buffers) |b| if (b.runtime != self or b.hw.handle == 0) return error.InvalidBuffer;
            total_buffers += entry.buffers.len;
            total_scalars += entry.scalars.len;
        }

        const res = try self.reserveSequence(entries.len, total_buffers, total_scalars);
        var b_cur = res.buffers_offset;
        var s_cur = res.scalars_offset;
        for (entries, 0..) |entry, idx| {
            @memcpy(self.seq_buffers[b_cur..][0..entry.buffers.len], entry.buffers);
            @memcpy(self.seq_scalars[s_cur..][0..entry.scalars.len], entry.scalars);
            self.seq_dispatches[res.dispatches_offset + idx] = .{
                .kernel = entry.kernel,
                .buffers_offset = b_cur,
                .buffers_len = entry.buffers.len,
                .scalars_offset = s_cur,
                .scalars_len = entry.scalars.len,
                .grid = entry.grid,
                .threadgroup = entry.threadgroup,
            };
            b_cur += entry.buffers.len;
            s_cur += entry.scalars.len;
        }
        return self.commitSequenceReservation(res);
    }

    pub fn submitSequence(
        self: *DirectRuntime,
        sequence: *DirectSequence,
        stream: ?*DirectStream,
        wait_events: []const *DirectEvent,
        signal_event: ?*DirectEvent,
        scalar_patches: []const contract.SequenceScalarPatch,
        failed_index: *?usize,
    ) DirectError!void {
        if (sequence.runtime != self) return error.InvalidArtifact;
        failed_index.* = null;
        if (wait_events.len > max_wait_events) return error.InvalidEvent;
        for (wait_events) |ev| {
            if (ev.runtime != self or !ev.shared.recorded) return error.InvalidEvent;
        }
        if (signal_event) |ev| {
            if (ev.runtime != self) return error.InvalidEvent;
        }
        const actual_stream = stream orelse &self.default_stream;
        if (actual_stream.runtime != self) return error.InvalidStream;
        const sync_at_end = stream == null and wait_events.len == 0 and signal_event == null;

        const dispatches = self.seq_dispatches[sequence.dispatches_offset..][0..sequence.dispatches_len];
        if (scalar_patches.len != 0) {
            for (scalar_patches) |patch| {
                if (patch.dispatch_index >= dispatches.len) {
                    failed_index.* = patch.dispatch_index;
                    return error.LaunchArgumentMismatch;
                }
                const d = dispatches[patch.dispatch_index];
                if (patch.scalar_index >= d.scalars_len) {
                    failed_index.* = patch.dispatch_index;
                    return error.LaunchArgumentMismatch;
                }
                const replacement = lowerContractScalar(patch.value);
                if (self.seq_scalars[d.scalars_offset + patch.scalar_index].tag != replacement.tag) {
                    failed_index.* = patch.dispatch_index;
                    return error.LaunchArgumentMismatch;
                }
            }
        }

        if (sequence.baked_chain.isValid()) {
            if (scalar_patches.len != 0) {
                try self.ctx.waitBakedChainIdle(&sequence.baked_chain, self.limits.timeout_ms);
                const data_slice = sequence.baked_chain.dataSlice();
                for (scalar_patches) |patch| {
                    const d = dispatches[patch.dispatch_index];
                    const scalar_idx = d.scalars_offset + patch.scalar_index;
                    const replacement = lowerContractScalar(patch.value);
                    self.seq_scalars[scalar_idx] = replacement;
                    const inline_sc = lowerInlineScalar(0, replacement);
                    const off: usize = self.seq_scalar_data_offsets[scalar_idx];
                    @memset(data_slice[off..][0..agx.compute.baked_scalar_stride], 0);
                    @memcpy(data_slice[off..][0..inline_sc.len], inline_sc.bytes[0..inline_sc.len]);
                }
                agx.iokit.memoryBarrier();
            }

            sys.thread.observe.begin("gpu.commit");
            defer sys.thread.observe.end("gpu.commit");
            const last_stamp = try self.ctx.submitBakedChainAsync(&sequence.baked_chain, self.limits.timeout_ms);
            self.last_commit_ns = observeNowNs();
            actual_stream.last_stamp = last_stamp;
            if (signal_event) |ev| ev.recordStamp(last_stamp);
            if (sync_at_end) {
                const completion = try self.ctx.waitForStamp(last_stamp, self.limits.timeout_ms);
                self.observeStampCompleted(last_stamp, completion);
            }
            return;
        }

        if (scalar_patches.len != 0) {
            for (scalar_patches) |patch| {
                const d = dispatches[patch.dispatch_index];
                self.seq_scalars[d.scalars_offset + patch.scalar_index] = lowerContractScalar(patch.value);
            }
        }

        var chunk_inputs: [agx.abi.max_dispatches]SequenceDispatchInput = undefined;
        var pos: usize = 0;
        while (pos < dispatches.len) {
            const count = @min(dispatches.len - pos, agx.abi.max_dispatches);
            for (0..count) |i| {
                const d = dispatches[pos + i];
                chunk_inputs[i] = .{
                    .kernel = d.kernel,
                    .buffers = self.seq_buffers[d.buffers_offset..][0..d.buffers_len],
                    .scalars = self.seq_scalars[d.scalars_offset..][0..d.scalars_len],
                    .grid = d.grid,
                    .threadgroup = d.threadgroup,
                };
            }
            const is_last = pos + count == dispatches.len;
            var sub_failed: ?usize = null;
            self.launchDispatches(
                chunk_inputs[0..count],
                actual_stream,
                if (pos == 0) wait_events else &.{},
                if (is_last) signal_event else null,
                &.{},
                &sub_failed,
            ) catch |err| {
                if (sub_failed) |sf| failed_index.* = pos + sf;
                return err;
            };
            pos += count;
        }
        if (sync_at_end) {
            try actual_stream.synchronize();
        }
    }

    pub fn destroySequence(self: *DirectRuntime, sequence: *DirectSequence) void {
        const idx = sequence.slot_index;
        if (idx >= self.sequences.len) return;
        const slot = &self.sequences[idx];
        if (!slot.occupied or &slot.sequence != sequence) return;
        if (!self.ctx.queue.quarantined and self.ctx.queue.pending_count > 0) {
            self.ctx.waitIdle(self.limits.timeout_ms) catch {};
        }
        if (sequence.data_units_len != 0) {
            self.seq_data_spans.free(sequence.data_units_offset, sequence.data_units_len);
        }
        if (sequence.stream_units_len != 0) {
            self.seq_stream_spans.free(sequence.stream_units_offset, sequence.stream_units_len);
        }
        if (sequence.helper_units_len != 0) {
            self.seq_helper_spans.free(sequence.helper_units_offset, sequence.helper_units_len);
        }
        self.seq_dispatch_spans.free(sequence.dispatches_offset, sequence.dispatches_len);
        self.seq_buffer_spans.free(sequence.buffers_offset, sequence.buffers_len);
        self.seq_scalar_spans.free(sequence.scalars_offset, sequence.scalars_len);
        slot.occupied = false;
        slot.next_free = self.sequence_free_head;
        self.sequence_free_head = idx;
        self.sequence_used -= 1;
    }

    fn populateDeviceName(self: *DirectRuntime) void {
        if (comptime supported) {
            var tmp: [128]u8 = @splat(0);
            var sz: usize = tmp.len;
            if (sysctlbyname("machdep.cpu.brand_string", &tmp, &sz, null, 0) == 0) {
                const len = std.mem.indexOfScalar(u8, &tmp, 0) orelse sz;
                if (len != 0) {
                    const take = @min(self.device_name_buf.len, len);
                    @memcpy(self.device_name_buf[0..take], tmp[0..take]);
                    self.device_name_len = take;
                    return;
                }
            }
        }
        const fallback = self.ctx.queue.conn.identity.className();
        const take = @min(self.device_name_buf.len, fallback.len);
        @memcpy(self.device_name_buf[0..take], fallback[0..take]);
        self.device_name_len = take;
    }
};

extern fn sysctlbyname(
    name: [*:0]const u8,
    oldp: ?*anyopaque,
    oldlenp: *usize,
    newp: ?*const anyopaque,
    newlen: usize,
) callconv(.c) i32;

fn lowerContractScalar(arg: gpu_abi.ScalarArgument) model.ScalarArgument {
    return switch (arg) {
        .i32 => |v| .{ .tag = .i32, .bits = @as(u32, @bitCast(v)) },
        .u32 => |v| .{ .tag = .u32, .bits = v },
        .i64 => |v| .{ .tag = .i64, .bits = @bitCast(v) },
        .u64 => |v| .{ .tag = .u64, .bits = v },
        .f32 => |v| .{ .tag = .f32, .bits = @as(u32, @bitCast(v)) },
        .f64 => |v| .{ .tag = .f64, .bits = @bitCast(v) },
    };
}

fn lowerInlineScalar(buffer_index: u32, scalar: model.ScalarArgument) agx.InlineScalar {
    return switch (scalar.tag) {
        .i32, .u32, .f32 => agx.InlineScalar.fromU32(buffer_index, @truncate(scalar.bits)),
        .i64, .u64, .f64 => agx.InlineScalar.fromU64(buffer_index, scalar.bits),
    };
}

fn initFreeList(comptime Slot: type, slots: []Slot) void {
    for (slots, 0..) |*slot, idx| {
        slot.* = .{
            .occupied = false,
            .next_free = if (idx + 1 < slots.len) @intCast(idx + 1) else invalid_index,
        };
    }
}

fn observeNowNs() u64 {
    const now = sys.time.awakeNow() catch return 0;
    return now.asNanoseconds();
}
