const std = @import("std");
const gpu_abi = @import("gpu_abi");
const sys_gpu = @import("gpu_driver");

const nvidia = sys_gpu.nvidia;
const contract = @import("gpu_core").contract;
const cubin_format = @import("gpu_cache").cubin;
const runtime_mod = @import("runtime.zig");
const slab_mod = @import("slab.zig");

const Allocator = std.mem.Allocator;

pub const max_kernel_args: usize = nvidia.cubin.max_parameters;
pub const max_parameter_bytes: usize = 4096;
pub const max_entry_name_bytes: usize = 256;
pub const max_hardware_streams: usize = nvidia.context.max_compute_streams - 1;
pub const max_hardware_events: usize = nvidia.abi.max_semaphore_slots - nvidia.context.max_streams;
pub const max_staging_slots: usize = 64;
pub const min_staging_slot_bytes: usize = 4096;
pub const default_buffer_alignment: u64 = 256;

pub const default_max_kernels: usize = 512;
pub const default_max_streams: usize = max_hardware_streams;
pub const default_max_events: usize = max_hardware_events;
pub const default_max_sequences: usize = 64;
pub const default_max_sequence_dispatches: usize = 16_384;
pub const default_max_sequence_param_bytes: usize = 512 * 1024;
pub const default_max_sequence_scalars: usize = 32_768;
pub const default_staging_slots: usize = 4;
pub const default_staging_slot_bytes: usize = 2 * 1024 * 1024;

const invalid_index: u32 = std.math.maxInt(u32);

pub const CapacityClass = enum {
    kernels,
    streams,
    events,
    sequences,
    sequence_dispatches,
    sequence_param_bytes,
    sequence_scalars,
    slabs,
    ranges,
    allocations,
};

pub const CapacityDetail = struct {
    class: CapacityClass,
    limit: usize,
    used: usize,
    requested: usize,
};

pub const Limits = struct {
    max_kernels: usize = default_max_kernels,
    max_streams: usize = default_max_streams,
    max_events: usize = default_max_events,
    max_sequences: usize = default_max_sequences,
    max_sequence_dispatches: usize = default_max_sequence_dispatches,
    max_sequence_param_bytes: usize = default_max_sequence_param_bytes,
    max_sequence_scalars: usize = default_max_sequence_scalars,
    staging_slots: usize = default_staging_slots,
    staging_slot_bytes: usize = default_staging_slot_bytes,
    slab: slab_mod.Limits = .{},
};

pub const Requirements = struct {
    runtime_bytes: usize,
    kernel_table_bytes: usize,
    stream_table_bytes: usize,
    event_table_bytes: usize,
    sequence_table_bytes: usize,
    sequence_dispatch_bytes: usize,
    sequence_param_bytes: usize,
    sequence_scalar_bytes: usize,
    sequence_span_bytes: usize,
    slab_host_bytes: usize,
    host_reserved_bytes: usize,
    staging_device_bytes: usize,
    sequence_control_device_bytes: usize,
    slab_default_device_bytes: u64,
    driver_private_bytes: enum { unmeasured } = .unmeasured,
};

pub const DirectInitError = nvidia.Error || slab_mod.PoolError;
pub const DirectAllocError = nvidia.Error || slab_mod.PoolError;

pub const DirectLoadError = nvidia.Error || cubin_format.Error || error{
    ArtifactArchitectureMismatch,
    UnsupportedOperation,
    KernelArgumentLimitExceeded,
    InvalidArtifact,
    CapacityExceeded,
    Overflow,
};

pub const DirectLaunchError = nvidia.Error || error{
    LaunchArgumentMismatch,
    InvalidStream,
    InvalidEvent,
};

pub const DirectStreamCreateError = nvidia.Error || error{CapacityExceeded};
pub const DirectEventCreateError = nvidia.Error || error{CapacityExceeded};
pub const DirectSequenceReserveError = error{
    CapacityExceeded,
    Overflow,
    ContextPoisoned,
};

pub const DeviceSlabBacking = struct {
    pub const Context = nvidia.Context;
    pub const Error = nvidia.Error;
    pub const Slab = struct {
        buffer: nvidia.Buffer,
        gpu_address: u64,
        size: u64,
    };

    pub fn allocSlab(ctx: *Context, byte_size: u64, alignment: u64) Error!Slab {
        const page_size: nvidia.MemoryPageSize = if (alignment > 64 * 1024)
            .page_2m
        else if (alignment > 4096)
            .page_64k
        else
            .auto;
        const granule: u64 = switch (page_size) {
            .page_2m => 2 * 1024 * 1024,
            .page_64k => 64 * 1024,
            .page_4k => 4096,
            .auto => if (byte_size >= 2 * 1024 * 1024) 2 * 1024 * 1024 else 4096,
        };
        const rem = byte_size % granule;
        const aligned_u64 = if (rem == 0)
            byte_size
        else
            std.math.add(u64, byte_size, granule - rem) catch return error.InvalidAllocation;
        const aligned_bytes = std.math.cast(usize, aligned_u64) orelse return error.InvalidAllocation;
        const buffer = try ctx.allocWithOptions(aligned_bytes, .data_49bit, .{
            .kind = .device_local,
            .page_size = page_size,
        }, false);
        return .{
            .buffer = buffer,
            .gpu_address = buffer.gpu_address,
            .size = buffer.byte_size,
        };
    }

    pub fn freeSlab(ctx: *Context, slab: *Slab) void {
        ctx.free(&slab.buffer);
        slab.* = undefined;
    }
};

pub const DeviceSlabPool = slab_mod.SlabPool(DeviceSlabBacking);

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

const StagingSlot = struct {
    stream: nvidia.StreamId = .compute_0,
    seq: u64 = 0,
    busy: bool = false,
};

const KernelSlot = struct {
    occupied: bool = false,
    next_free: u32 = invalid_index,
    kernel: DirectLoadedKernel = undefined,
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
    baked_graph: nvidia.context.CommandGraph = .{},
    c0_offset: usize = 0,
    c0_len: usize = 0,
    pushbuf_offset: usize = 0,
    pushbuf_len: usize = 0,
};

fn computeSequenceC0Bytes(limits: Limits) error{Overflow}!usize {
    if (limits.max_sequences == 0 or limits.max_sequence_dispatches == 0) return 0;
    const per_dispatch = try std.math.mul(usize, limits.max_sequence_dispatches, 512);
    const base_with_params = try std.math.add(
        usize,
        try std.math.mul(usize, limits.max_sequence_dispatches, 384),
        limits.max_sequence_param_bytes,
    );
    const raw = @max(@max(per_dispatch, base_with_params), nvidia.abi.page_size_4k);
    const mask = nvidia.abi.page_size_4k - 1;
    const rounded = try std.math.add(usize, raw, mask);
    return rounded & ~mask;
}

fn computeSequenceDoneBytes(limits: Limits) error{Overflow}!usize {
    if (limits.max_sequences == 0 or limits.max_sequence_dispatches == 0) return 0;
    const raw = @max(try std.math.mul(usize, limits.max_sequences, 32), nvidia.abi.page_size_4k);
    const mask = nvidia.abi.page_size_4k - 1;
    const rounded = try std.math.add(usize, raw, mask);
    return rounded & ~mask;
}

fn computeSequencePushbufBytes(limits: Limits) error{Overflow}!usize {
    if (limits.max_sequences == 0 or limits.max_sequence_dispatches == 0) return 0;
    const per_dispatch = try std.math.mul(usize, limits.max_sequence_dispatches, 24);
    const per_sequence = try std.math.mul(usize, limits.max_sequences, 128);
    const raw = @max(try std.math.add(usize, per_dispatch, per_sequence), nvidia.abi.page_size_4k);
    const mask = nvidia.abi.page_size_4k - 1;
    const rounded = try std.math.add(usize, raw, mask);
    return rounded & ~mask;
}

pub fn requirements(limits: Limits) error{ Overflow, CapacityExceeded }!Requirements {
    if (limits.max_kernels > slab_mod.max_capacity or
        limits.max_streams > max_hardware_streams or
        limits.max_events > max_hardware_events or
        limits.max_sequences > slab_mod.max_capacity or
        limits.staging_slots == 0 or
        limits.staging_slots > max_staging_slots or
        limits.staging_slot_bytes < min_staging_slot_bytes or
        (limits.staging_slot_bytes % min_staging_slot_bytes) != 0)
    {
        return error.CapacityExceeded;
    }

    const slab_req = try DeviceSlabPool.requirements(limits.slab);
    const slab_host_bytes = slab_req.host_reserved_bytes - slab_req.pool_bytes;
    const kernel_table_bytes = try std.math.mul(usize, limits.max_kernels, @sizeOf(KernelSlot));
    const stream_table_bytes = try std.math.mul(usize, limits.max_streams, @sizeOf(StreamSlot));
    const event_table_bytes = try std.math.mul(usize, limits.max_events, @sizeOf(EventSlot));
    const sequence_table_bytes = try std.math.mul(usize, limits.max_sequences, @sizeOf(SequenceSlot));
    const sequence_dispatch_bytes = try std.math.mul(usize, limits.max_sequence_dispatches, @sizeOf(DirectSequenceDispatch));
    const sequence_param_bytes = limits.max_sequence_param_bytes;
    const sequence_scalar_bytes = try std.math.mul(usize, limits.max_sequence_scalars, @sizeOf(DirectSequenceScalar));
    const span_count: usize = if (limits.max_sequences != 0)
        try std.math.add(usize, limits.max_sequences, 1)
    else
        0;
    const one_span_table_bytes = try std.math.mul(usize, span_count, @sizeOf(Span));
    const sequence_span_bytes = try std.math.mul(usize, one_span_table_bytes, 5);
    const staging_device_bytes = try std.math.mul(usize, limits.staging_slots, limits.staging_slot_bytes);
    const seq_c0_bytes = try computeSequenceC0Bytes(limits);
    const seq_done_bytes = try computeSequenceDoneBytes(limits);
    const seq_pushbuf_bytes = try computeSequencePushbufBytes(limits);
    const seq_qmd_bytes: usize = if (limits.max_sequences != 0 and limits.max_sequence_dispatches != 0) blk: {
        const raw = try std.math.mul(usize, limits.max_sequence_dispatches, nvidia.qmd.Version.v3_0.slotStride());
        const mask = nvidia.abi.page_size_4k - 1;
        break :blk (try std.math.add(usize, @max(raw, nvidia.abi.page_size_4k), mask)) & ~mask;
    } else 0;
    const sequence_control_device_bytes = try std.math.add(
        usize,
        try std.math.add(
            usize,
            try std.math.add(usize, seq_qmd_bytes, seq_c0_bytes),
            seq_done_bytes,
        ),
        seq_pushbuf_bytes,
    );

    var host_reserved_bytes: usize = @sizeOf(DirectRuntime);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, kernel_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, stream_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, event_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, sequence_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, sequence_dispatch_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, sequence_param_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, sequence_scalar_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, sequence_span_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, slab_host_bytes);

    return .{
        .runtime_bytes = @sizeOf(DirectRuntime),
        .kernel_table_bytes = kernel_table_bytes,
        .stream_table_bytes = stream_table_bytes,
        .event_table_bytes = event_table_bytes,
        .sequence_table_bytes = sequence_table_bytes,
        .sequence_dispatch_bytes = sequence_dispatch_bytes,
        .sequence_param_bytes = sequence_param_bytes,
        .sequence_scalar_bytes = sequence_scalar_bytes,
        .sequence_span_bytes = sequence_span_bytes,
        .slab_host_bytes = slab_host_bytes,
        .host_reserved_bytes = host_reserved_bytes,
        .staging_device_bytes = staging_device_bytes,
        .sequence_control_device_bytes = sequence_control_device_bytes,
        .slab_default_device_bytes = limits.slab.default_slab_bytes,
    };
}

pub const DirectStream = struct {
    runtime: *DirectRuntime,
    stream_id: nvidia.StreamId,
    slot_index: u32,
    is_default: bool,
    poisoned: bool = false,
    last_event_slot: ?u32 = null,
    last_event_value: u64 = 0,
    pending_copy_seq: u64 = 0,
    has_unawaited_acquire: bool = false,

    pub fn streamId(self: *const DirectStream) nvidia.StreamId {
        return self.stream_id;
    }

    pub fn timelineSlot(self: *const DirectStream) u32 {
        return self.runtime.ctx.streamTimelineSlot(self.stream_id);
    }

    pub fn currentSequence(self: *const DirectStream) u64 {
        return self.runtime.ctx.streamSequence(self.stream_id);
    }

    pub fn completedSequence(self: *const DirectStream) u64 {
        return self.runtime.ctx.streamCompletedSequence(self.stream_id);
    }

    pub fn synchronize(self: *DirectStream) nvidia.Error!void {
        if (self.poisoned or self.runtime.ctx.poisoned) {
            self.poisoned = true;
            return error.ContextPoisoned;
        }
        const seq = self.runtime.ctx.streamSequence(self.stream_id);
        self.runtime.ctx.waitStream(self.stream_id, seq, .{}) catch |err| {
            self.runtime.markPoisonedIfFault(self, err);
            return err;
        };
        if (self.pending_copy_seq != 0) {
            const copy_seq = self.pending_copy_seq;
            self.runtime.ctx.waitStream(.copy, copy_seq, .{}) catch |err| {
                self.runtime.markPoisonedIfFault(self, err);
                return err;
            };
            self.runtime.releaseCompletedStagingSlots(.copy, copy_seq);
            self.pending_copy_seq = 0;
        }
        if (self.last_event_slot) |ev_slot| {
            if (self.runtime.ctx.semsurf.readValue(ev_slot) < self.last_event_value) {
                const fence_seq = self.runtime.ctx.enqueueFence(self.stream_id, .{}) catch |err| {
                    self.runtime.markPoisonedIfFault(self, err);
                    return err;
                };
                self.runtime.ctx.waitStream(self.stream_id, fence_seq, .{}) catch |err| {
                    self.runtime.markPoisonedIfFault(self, err);
                    return err;
                };
                self.has_unawaited_acquire = false;
            }
            self.last_event_slot = null;
            self.last_event_value = 0;
        }
    }

    pub fn query(self: *DirectStream) nvidia.Error!bool {
        if (self.poisoned or self.runtime.ctx.poisoned) {
            self.poisoned = true;
            return error.ContextPoisoned;
        }
        const seq = self.runtime.ctx.streamSequence(self.stream_id);
        const done = self.runtime.ctx.queryStream(self.stream_id, seq) catch |err| {
            self.runtime.markPoisonedIfFault(self, err);
            return err;
        };
        if (!done) return false;
        if (self.pending_copy_seq != 0) {
            const copy_done = self.runtime.ctx.queryStream(.copy, self.pending_copy_seq) catch |err| {
                self.runtime.markPoisonedIfFault(self, err);
                return err;
            };
            if (!copy_done) return false;
            self.runtime.releaseCompletedStagingSlots(.copy, self.pending_copy_seq);
            self.pending_copy_seq = 0;
        }
        if (self.last_event_slot) |ev_slot| {
            if (self.runtime.ctx.semsurf.readValue(ev_slot) < self.last_event_value) {
                return false;
            }
            self.last_event_slot = null;
            self.last_event_value = 0;
        }
        return true;
    }

    pub fn waitEvent(self: *DirectStream, event: *const DirectEvent) DirectLaunchError!void {
        if (self.poisoned or self.runtime.ctx.poisoned) {
            self.poisoned = true;
            return error.ContextPoisoned;
        }
        if (event.runtime != self.runtime or !event.hw.isValid()) return error.InvalidEvent;
        if (!event.hw.recorded) return;
        self.runtime.ctx.waitEvent(self.stream_id, &event.hw) catch |err| {
            self.runtime.markPoisonedIfFault(self, err);
            return err;
        };
        _ = self.runtime.ctx.enqueueFence(self.stream_id, .{}) catch |err| {
            self.runtime.markPoisonedIfFault(self, err);
            return err;
        };
    }

    pub fn armWait(self: *DirectStream) nvidia.Error!bool {
        if (self.poisoned or self.runtime.ctx.poisoned) {
            self.poisoned = true;
            return error.ContextPoisoned;
        }
        const seq = self.runtime.ctx.streamSequence(self.stream_id);
        if (seq != 0 and self.runtime.ctx.streamCompletedSequence(self.stream_id) < seq) {
            const done = self.runtime.ctx.armWait(self.stream_id, seq) catch |err| {
                self.runtime.markPoisonedIfFault(self, err);
                return err;
            };
            if (!done) return false;
        }
        if (self.pending_copy_seq != 0) {
            const done = self.runtime.ctx.armWait(.copy, self.pending_copy_seq) catch |err| {
                self.runtime.markPoisonedIfFault(self, err);
                return err;
            };
            if (!done) return false;
            self.runtime.releaseCompletedStagingSlots(.copy, self.pending_copy_seq);
            self.pending_copy_seq = 0;
        }
        if (self.last_event_slot) |ev_slot| {
            if (self.runtime.ctx.semsurf.readValue(ev_slot) >= self.last_event_value) {
                self.last_event_slot = null;
                self.last_event_value = 0;
            } else {
                const ev_view = self.pendingEventView(ev_slot);
                const done = self.runtime.ctx.armEventWait(&ev_view) catch |err| {
                    self.runtime.markPoisonedIfFault(self, err);
                    return err;
                };
                if (!done) return false;
                self.last_event_slot = null;
                self.last_event_value = 0;
            }
        }
        return true;
    }

    pub fn disarmWait(self: *DirectStream) void {
        const seq = self.runtime.ctx.streamSequence(self.stream_id);
        self.runtime.ctx.disarmWait(self.stream_id, seq);
        if (self.pending_copy_seq != 0) {
            self.runtime.ctx.disarmWait(.copy, self.pending_copy_seq);
        }
        if (self.last_event_slot) |ev_slot| {
            const ev_view = self.pendingEventView(ev_slot);
            self.runtime.ctx.disarmEventWait(&ev_view);
        }
    }

    fn pendingEventView(self: *const DirectStream, slot_index: u32) nvidia.Event {
        return .{
            .slot_index = slot_index,
            .target_value = self.last_event_value,
            .stream = self.stream_id,
            .recorded = true,
            .valid = true,
            .context_id = self.runtime.ctx.device.id,
        };
    }
};

pub const DirectEvent = struct {
    runtime: *DirectRuntime,
    hw: nvidia.Event,
    slot_index: u32,

    pub fn hardwareEvent(self: *const DirectEvent) *const nvidia.Event {
        return &self.hw;
    }

    pub fn record(self: *DirectEvent, stream: *DirectStream) DirectLaunchError!void {
        if (stream.runtime != self.runtime) return error.InvalidStream;
        if (stream.poisoned or self.runtime.ctx.poisoned) {
            stream.poisoned = true;
            return error.ContextPoisoned;
        }
        if (!self.hw.isValid()) return error.InvalidEvent;
        const val = self.runtime.ctx.recordEvent(stream.stream_id, &self.hw) catch |err| {
            self.runtime.markPoisonedIfFault(stream, err);
            return err;
        };
        stream.last_event_slot = self.hw.slot_index;
        stream.last_event_value = val;
    }

    pub fn synchronize(self: *DirectEvent) nvidia.Error!void {
        if (self.runtime.ctx.poisoned) return error.ContextPoisoned;
        if (!self.hw.isValid()) return error.InvalidAllocation;
        if (!self.hw.recorded) return;
        self.hw.wait(&self.runtime.ctx, .{}) catch |err| {
            self.runtime.markAllPoisonedIfFault(err);
            return err;
        };
    }

    pub fn query(self: *DirectEvent) nvidia.Error!bool {
        if (self.runtime.ctx.poisoned) return error.ContextPoisoned;
        if (!self.hw.isValid()) return error.InvalidAllocation;
        return self.hw.query(&self.runtime.ctx) catch |err| {
            self.runtime.markAllPoisonedIfFault(err);
            return err;
        };
    }

    pub fn timestampNs(self: *const DirectEvent) u64 {
        return self.hw.timestampNs(&self.runtime.ctx);
    }

    pub fn elapsedNs(self: *DirectEvent, start: *DirectEvent) DirectLaunchError!u64 {
        if (start.runtime != self.runtime or !start.hw.isValid() or !self.hw.isValid() or
            !start.hw.recorded or !self.hw.recorded)
        {
            return error.InvalidEvent;
        }
        if (!(try start.query()) or !(try self.query())) {
            return error.InvalidEvent;
        }
        return start.hw.elapsedGpuNs(&self.hw, &self.runtime.ctx);
    }

    pub fn armWait(self: *DirectEvent) nvidia.Error!bool {
        if (self.runtime.ctx.poisoned) return error.ContextPoisoned;
        if (!self.hw.isValid()) return error.InvalidAllocation;
        if (!self.hw.recorded) return true;
        if (self.runtime.ctx.semsurf.readValue(self.hw.slot_index) >= self.hw.target_value) {
            return self.query();
        }
        return self.runtime.ctx.armEventWait(&self.hw) catch |err| {
            self.runtime.markAllPoisonedIfFault(err);
            return err;
        };
    }

    pub fn disarmWait(self: *DirectEvent) void {
        self.runtime.ctx.disarmEventWait(&self.hw);
    }
};

pub const DirectBuffer = struct {
    runtime: *DirectRuntime,
    allocation: slab_mod.Allocation,
    bytes: usize,

    pub fn alloc(runtime: *DirectRuntime, byte_size: usize) DirectAllocError!DirectBuffer {
        return allocAligned(runtime, byte_size, default_buffer_alignment);
    }

    pub fn allocAligned(
        runtime: *DirectRuntime,
        byte_size: usize,
        alignment: u64,
    ) DirectAllocError!DirectBuffer {
        runtime.capacity_detail = null;
        if (runtime.ctx.poisoned) return error.ContextPoisoned;
        if (byte_size == 0) return error.InvalidSize;
        if (alignment != 0 and (!std.math.isPowerOfTwo(alignment) or alignment > slab_mod.max_alignment)) {
            return error.InvalidAlignment;
        }
        const effective_align = @max(alignment, default_buffer_alignment);
        const allocation = runtime.slab_pool.alloc(byte_size, effective_align) catch |err| blk: {
            if (err == error.CapacityExceeded) {
                if (runtime.slab_pool.capacityFailure()) |detail| {
                    if (detail.class == .slabs and runtime.slab_pool.reclaimEmptySlabs() != 0) {
                        break :blk runtime.slab_pool.alloc(byte_size, effective_align) catch |retry_err| {
                            if (retry_err == error.CapacityExceeded) {
                                if (runtime.slab_pool.capacityFailure()) |retry_detail| {
                                    runtime.capacity_detail = mapSlabCapacityDetail(retry_detail);
                                }
                            }
                            return retry_err;
                        };
                    }
                    runtime.capacity_detail = mapSlabCapacityDetail(detail);
                }
            }
            return err;
        };
        return .{
            .runtime = runtime,
            .allocation = allocation,
            .bytes = byte_size,
        };
    }

    pub fn deinit(self: *DirectBuffer) void {
        const rt = self.runtime;
        if (!rt.ctx.poisoned and rt.hasInFlightWork()) {
            rt.synchronize() catch {};
        }
        rt.slab_pool.free(self.allocation) catch unreachable;
        self.* = undefined;
    }

    pub fn devicePtr(self: *const DirectBuffer) u64 {
        return self.allocation.gpu_address;
    }

    pub fn gpuAddress(self: *const DirectBuffer) u64 {
        return self.allocation.gpu_address;
    }

    pub fn byteSize(self: *const DirectBuffer) usize {
        return self.bytes;
    }

    pub fn backingBuffer(self: *const DirectBuffer) ?*const nvidia.Buffer {
        const slab = self.runtime.slab_pool.slabBacking(self.allocation.slab_index) orelse return null;
        return &slab.buffer;
    }

    pub fn backingOffset(self: *const DirectBuffer) usize {
        return @intCast(self.allocation.offset);
    }

    pub fn copyFromHost(self: *DirectBuffer, src: []const u8) nvidia.Error!void {
        return self.copyRangeFromHost(0, src);
    }

    pub fn copyRangeFromHost(self: *DirectBuffer, byte_offset: usize, src: []const u8) nvidia.Error!void {
        if (byte_offset > self.bytes or src.len > self.bytes - byte_offset) {
            return error.InvalidAllocation;
        }
        const rt = self.runtime;
        if (rt.ctx.poisoned) return error.ContextPoisoned;
        if (src.len == 0) return;

        const dma_stream: nvidia.StreamId = if (rt.ctx.hasAsyncCopyStream()) .copy else .compute_0;
        if (dma_stream != .compute_0) {
            const seq0 = rt.ctx.streamSequence(.compute_0);
            if (seq0 > rt.ctx.streamCompletedSequence(.compute_0)) {
                rt.ctx.waitStreamOnGpu(dma_stream, .compute_0, seq0) catch |err| {
                    rt.markAllPoisonedIfFault(err);
                    return err;
                };
            }
        }

        const slot_bytes = rt.limits.staging_slot_bytes;
        var pos: usize = 0;
        var last_seq: u64 = 0;
        while (pos < src.len) {
            const chunk = @min(src.len - pos, slot_bytes);
            const slot_idx = rt.acquireStagingSlot() catch |err| {
                rt.markAllPoisonedIfFault(err);
                return err;
            };
            const staging_slice = rt.stagingSlotSlice(slot_idx)[0..chunk];
            @memcpy(staging_slice, src[pos..][0..chunk]);
            nvidia.linux.sfence();
            const seq = rt.ctx.enqueueCopy(
                dma_stream,
                self.gpuAddress() + byte_offset + pos,
                rt.stagingSlotGpuAddress(slot_idx),
                chunk,
                .{},
            ) catch |err| {
                rt.markAllPoisonedIfFault(err);
                return err;
            };
            rt.staging_slots[slot_idx] = .{
                .stream = dma_stream,
                .seq = seq,
                .busy = true,
            };
            last_seq = seq;
            pos += chunk;
        }

        rt.ctx.waitStream(dma_stream, last_seq, .{}) catch |err| {
            rt.markAllPoisonedIfFault(err);
            return err;
        };
        rt.releaseCompletedStagingSlots(dma_stream, last_seq);
    }

    pub fn copyFromHostOn(self: *DirectBuffer, stream: *DirectStream, src: []const u8) DirectLaunchError!void {
        return self.copyRangeFromHostOn(stream, 0, src);
    }

    pub fn copyRangeFromHostOn(
        self: *DirectBuffer,
        stream: *DirectStream,
        byte_offset: usize,
        src: []const u8,
    ) DirectLaunchError!void {
        if (stream.runtime != self.runtime) return error.InvalidStream;
        if (stream.poisoned or self.runtime.ctx.poisoned) {
            stream.poisoned = true;
            return error.ContextPoisoned;
        }
        if (byte_offset > self.bytes or src.len > self.bytes - byte_offset) {
            return error.InvalidAllocation;
        }
        if (src.len == 0) return;

        const rt = self.runtime;
        const dma_stream: nvidia.StreamId = if (rt.ctx.hasAsyncCopyStream()) .copy else stream.stream_id;
        if (dma_stream != stream.stream_id) {
            const prev_seq = rt.ctx.streamSequence(stream.stream_id);
            if (prev_seq > rt.ctx.streamCompletedSequence(stream.stream_id)) {
                rt.ctx.waitStreamOnGpu(dma_stream, stream.stream_id, prev_seq) catch |err| {
                    rt.markPoisonedIfFault(stream, err);
                    return err;
                };
            }
        }

        const slot_bytes = rt.limits.staging_slot_bytes;
        var pos: usize = 0;
        var last_seq: u64 = 0;
        while (pos < src.len) {
            const chunk = @min(src.len - pos, slot_bytes);
            const slot_idx = rt.acquireStagingSlot() catch |err| {
                rt.markPoisonedIfFault(stream, err);
                return err;
            };
            const staging_slice = rt.stagingSlotSlice(slot_idx)[0..chunk];
            @memcpy(staging_slice, src[pos..][0..chunk]);
            nvidia.linux.sfence();
            const seq = rt.ctx.enqueueCopy(
                dma_stream,
                self.gpuAddress() + byte_offset + pos,
                rt.stagingSlotGpuAddress(slot_idx),
                chunk,
                .{},
            ) catch |err| {
                rt.markPoisonedIfFault(stream, err);
                return err;
            };
            rt.staging_slots[slot_idx] = .{
                .stream = dma_stream,
                .seq = seq,
                .busy = true,
            };
            last_seq = seq;
            pos += chunk;
        }

        if (dma_stream != stream.stream_id) {
            rt.ctx.waitStreamOnGpu(stream.stream_id, dma_stream, last_seq) catch |err| {
                rt.markPoisonedIfFault(stream, err);
                return err;
            };
            stream.pending_copy_seq = @max(stream.pending_copy_seq, last_seq);
            stream.has_unawaited_acquire = true;
        }
    }

    pub fn copyRangeToHost(self: *const DirectBuffer, byte_offset: usize, dst: []u8) nvidia.Error!void {
        if (byte_offset > self.bytes or dst.len > self.bytes - byte_offset) {
            return error.InvalidAllocation;
        }
        const rt = self.runtime;
        if (rt.ctx.poisoned) return error.ContextPoisoned;
        if (dst.len == 0) return;

        const dma_stream: nvidia.StreamId = if (rt.ctx.hasAsyncCopyStream()) .copy else .compute_0;
        if (dma_stream != .compute_0) {
            const seq0 = rt.ctx.streamSequence(.compute_0);
            if (seq0 > rt.ctx.streamCompletedSequence(.compute_0)) {
                rt.ctx.waitStreamOnGpu(dma_stream, .compute_0, seq0) catch |err| {
                    rt.markAllPoisonedIfFault(err);
                    return err;
                };
            }
        }

        const slot_bytes = rt.limits.staging_slot_bytes;
        var pos: usize = 0;
        while (pos < dst.len) {
            const chunk = @min(dst.len - pos, slot_bytes);
            const slot_idx = rt.acquireStagingSlot() catch |err| {
                rt.markAllPoisonedIfFault(err);
                return err;
            };
            const seq = rt.ctx.enqueueCopy(
                dma_stream,
                rt.stagingSlotGpuAddress(slot_idx),
                self.gpuAddress() + byte_offset + pos,
                chunk,
                .{},
            ) catch |err| {
                rt.markAllPoisonedIfFault(err);
                return err;
            };
            rt.staging_slots[slot_idx] = .{
                .stream = dma_stream,
                .seq = seq,
                .busy = true,
            };
            rt.ctx.waitStream(dma_stream, seq, .{}) catch |err| {
                rt.markAllPoisonedIfFault(err);
                return err;
            };
            nvidia.linux.lfence();
            @memcpy(dst[pos..][0..chunk], rt.stagingSlotSlice(slot_idx)[0..chunk]);
            rt.staging_slots[slot_idx].busy = false;
            rt.staging_slots[slot_idx].seq = 0;
            pos += chunk;
        }
    }

    pub fn fillWordsOnStream(self: *DirectBuffer, stream: *DirectStream, pattern: u32) DirectLaunchError!void {
        return self.fillWordPrefixOnStream(stream, pattern, self.bytes);
    }

    pub fn fillWordPrefixOnStream(self: *DirectBuffer, stream: *DirectStream, pattern: u32, byte_size: usize) DirectLaunchError!void {
        if (stream.runtime != self.runtime) return error.InvalidStream;
        if (stream.poisoned or self.runtime.ctx.poisoned) {
            stream.poisoned = true;
            return error.ContextPoisoned;
        }
        if (byte_size == 0 or byte_size > self.bytes or byte_size % @sizeOf(u32) != 0) return error.InvalidAllocation;
        _ = self.runtime.ctx.enqueueFillU32(
            stream.stream_id,
            self.gpuAddress(),
            byte_size / @sizeOf(u32),
            pattern,
            .{},
        ) catch |err| {
            self.runtime.markPoisonedIfFault(stream, err);
            return err;
        };
    }
};

pub const DirectLoadedKernel = struct {
    runtime: *DirectRuntime,
    program: nvidia.Program,
    slot_index: u32,
    entry_name_buf: [max_entry_name_bytes]u8,
    entry_name_len: u16,
    code_bytes: u64,
    argument_count: u32,
    scalar_argument_count: u32,
    interface: gpu_abi.Interface,
    ref_count: usize = 1,

    pub fn entryName(self: *const DirectLoadedKernel) []const u8 {
        return self.entry_name_buf[0..self.entry_name_len];
    }

    pub fn retain(self: *DirectLoadedKernel) error{OutOfMemory}!*DirectLoadedKernel {
        if (self.ref_count == std.math.maxInt(usize)) return error.OutOfMemory;
        self.ref_count += 1;
        return self;
    }

    pub fn release(self: *DirectLoadedKernel) void {
        std.debug.assert(self.ref_count != 0);
        self.ref_count -= 1;
        if (self.ref_count != 0) return;
        const rt = self.runtime;
        if (!rt.ctx.poisoned and rt.hasInFlightWork()) {
            rt.synchronize() catch {};
        }
        rt.ctx.unloadProgram(&self.program);
        rt.releaseKernelSlot(self.slot_index);
    }

    pub fn resources(
        self: *const DirectLoadedKernel,
        block: [3]u32,
        dynamic_shared_bytes: u32,
    ) error{LaunchArgumentMismatch}!gpu_abi.body.Resources {
        const threads_xy = std.math.mul(u64, block[0], block[1]) catch return error.LaunchArgumentMismatch;
        const total_threads = std.math.mul(u64, threads_xy, block[2]) catch return error.LaunchArgumentMismatch;
        if (total_threads == 0 or total_threads > 1024) return error.LaunchArgumentMismatch;

        const info = &self.runtime.ctx.device.info;
        const optin_limit = info.dynamicSharedMemoryLimit();
        const static_shared = self.program.static_shared_bytes;
        const max_threads = self.program.max_threads;
        const active = computeAdaActiveBlocks(
            @intCast(total_threads),
            max_threads,
            self.program.registers,
            static_shared,
            dynamic_shared_bytes,
            optin_limit,
        );
        const drv = info.driver_version;
        const drv_version = std.math.add(
            u32,
            std.math.mul(u32, drv.major, 1000) catch 0,
            drv.minor,
        ) catch 0;
        const name = info.name();
        return .{
            .profile = .{
                .name = if (name.len == 0) "nvidia-direct" else name,
                .target = .cuda,
                .cuda_sm = info.sm_version,
                .driver_version = drv_version,
            },
            .registers_per_thread = self.program.registers,
            .local_bytes_per_thread = self.program.local_memory_per_thread,
            .static_shared_bytes = static_shared,
            .max_dynamic_shared_bytes = optin_limit -| static_shared,
            .constant_bytes = self.program.constant_bytes,
            .code_bytes = self.code_bytes,
            .max_threads_per_block = max_threads,
            .threads_per_block = @intCast(total_threads),
            .active_blocks_per_multiprocessor = active,
        };
    }

    pub fn packKernelArgs(
        self: *const DirectLoadedKernel,
        args: []const runtime_mod.KernelArg,
        out: []u8,
    ) error{LaunchArgumentMismatch}![]const u8 {
        const prog = &self.program;
        if (args.len != prog.parameter_count) return error.LaunchArgumentMismatch;
        if (prog.parameter_size > out.len) return error.LaunchArgumentMismatch;
        const dst = out[0..prog.parameter_size];
        @memset(dst, 0);
        for (prog.parameters[0..prog.parameter_count], 0..) |param, index| {
            const end = @as(usize, param.offset) + param.size;
            if (end > dst.len) return error.LaunchArgumentMismatch;
            const slot = dst[param.offset..end];
            switch (args[index]) {
                .i32 => |v| {
                    if (param.size != 4) return error.LaunchArgumentMismatch;
                    std.mem.writeInt(i32, slot[0..4], v, .little);
                },
                .u32 => |v| {
                    if (param.size != 4) return error.LaunchArgumentMismatch;
                    std.mem.writeInt(u32, slot[0..4], v, .little);
                },
                .f32 => |v| {
                    if (param.size != 4) return error.LaunchArgumentMismatch;
                    std.mem.writeInt(u32, slot[0..4], @bitCast(v), .little);
                },
                .i64 => |v| {
                    if (param.size != 8) return error.LaunchArgumentMismatch;
                    std.mem.writeInt(i64, slot[0..8], v, .little);
                },
                .u64 => |v| {
                    if (param.size != 8) return error.LaunchArgumentMismatch;
                    std.mem.writeInt(u64, slot[0..8], v, .little);
                },
                .f64 => |v| {
                    if (param.size != 8) return error.LaunchArgumentMismatch;
                    std.mem.writeInt(u64, slot[0..8], @bitCast(v), .little);
                },
                .device_ptr => |v| {
                    if (param.size != 8) return error.LaunchArgumentMismatch;
                    std.mem.writeInt(u64, slot[0..8], v, .little);
                },
            }
        }
        return dst;
    }

    pub fn packRawWords(
        self: *const DirectLoadedKernel,
        words: []const u64,
        out: []u8,
    ) error{LaunchArgumentMismatch}![]const u8 {
        const prog = &self.program;
        if (words.len != prog.parameter_count) return error.LaunchArgumentMismatch;
        if (prog.parameter_size > out.len) return error.LaunchArgumentMismatch;
        const dst = out[0..prog.parameter_size];
        @memset(dst, 0);
        for (prog.parameters[0..prog.parameter_count], 0..) |param, index| {
            const end = @as(usize, param.offset) + param.size;
            if (end > dst.len) return error.LaunchArgumentMismatch;
            const slot = dst[param.offset..end];
            switch (param.size) {
                4 => std.mem.writeInt(u32, slot[0..4], @truncate(words[index]), .little),
                8 => std.mem.writeInt(u64, slot[0..8], words[index], .little),
                else => return error.LaunchArgumentMismatch,
            }
        }
        return dst;
    }

    pub fn launchOnStream(
        self: *const DirectLoadedKernel,
        stream: *DirectStream,
        grid: [3]u32,
        block: [3]u32,
        shared_mem_bytes: u32,
        args: []const runtime_mod.KernelArg,
    ) DirectLaunchError!void {
        if (stream.runtime != self.runtime) return error.InvalidStream;
        if (stream.poisoned or self.runtime.ctx.poisoned) {
            stream.poisoned = true;
            return error.ContextPoisoned;
        }
        var param_buf: [max_parameter_bytes]u8 = undefined;
        const packed_args = try self.packKernelArgs(args, &param_buf);
        _ = self.runtime.ctx.enqueueLaunch(
            stream.stream_id,
            &self.program,
            .{ .x = grid[0], .y = grid[1], .z = grid[2] },
            .{ .x = block[0], .y = block[1], .z = block[2] },
            shared_mem_bytes,
            packed_args,
            .{ .host_coherent = false },
        ) catch |err| {
            self.runtime.markPoisonedIfFault(stream, err);
            return err;
        };
    }

    pub fn launchPreparedBytes(
        self: *const DirectLoadedKernel,
        stream: *DirectStream,
        grid: [3]u32,
        block: [3]u32,
        shared_mem_bytes: u32,
        packed_args: []const u8,
    ) DirectLaunchError!void {
        if (stream.runtime != self.runtime) return error.InvalidStream;
        if (stream.poisoned or self.runtime.ctx.poisoned) {
            stream.poisoned = true;
            return error.ContextPoisoned;
        }
        _ = self.runtime.ctx.enqueueLaunch(
            stream.stream_id,
            &self.program,
            .{ .x = grid[0], .y = grid[1], .z = grid[2] },
            .{ .x = block[0], .y = block[1], .z = block[2] },
            shared_mem_bytes,
            packed_args,
            .{ .host_coherent = false },
        ) catch |err| {
            self.runtime.markPoisonedIfFault(stream, err);
            return err;
        };
    }
};

pub const ScalarTag = std.meta.Tag(gpu_abi.ScalarArgument);

pub const DirectSequenceScalar = struct {
    param_offset: u16,
    size: u8,
    tag: ScalarTag,
};

pub const DirectSequenceDispatch = struct {
    kernel: *DirectLoadedKernel,
    grid: [3]u32,
    block: [3]u32,
    shared_mem_bytes: u32,
    param_offset: usize,
    param_size: usize,
    c0_slice_offset: usize = 0,
    scalar_offset: usize = 0,
    scalar_count: u16 = 0,
    wave_id: u32 = 0,
};

pub const SequenceReservation = struct {
    slot_index: u32,
    dispatch_offset: usize,
    dispatch_count: usize,
    param_offset: usize,
    param_len: usize,
    scalar_offset: usize,
    scalar_len: usize,
    dispatches: []DirectSequenceDispatch,
    params: []u8,
    scalars: []DirectSequenceScalar,
    wavefront_scheduled: bool = false,
};

fn encodeScalarBytes(value: gpu_abi.ScalarArgument, dst: *[8]u8) usize {
    switch (value) {
        .i32 => |v| {
            std.mem.writeInt(i32, dst[0..4], v, .little);
            return 4;
        },
        .u32 => |v| {
            std.mem.writeInt(u32, dst[0..4], v, .little);
            return 4;
        },
        .f32 => |v| {
            std.mem.writeInt(u32, dst[0..4], @bitCast(v), .little);
            return 4;
        },
        .i64 => |v| {
            std.mem.writeInt(i64, dst[0..8], v, .little);
            return 8;
        },
        .u64 => |v| {
            std.mem.writeInt(u64, dst[0..8], v, .little);
            return 8;
        },
        .f64 => |v| {
            std.mem.writeInt(u64, dst[0..8], @bitCast(v), .little);
            return 8;
        },
    }
}

pub const DirectSequence = struct {
    runtime: *DirectRuntime,
    slot_index: u32,
    dispatch_offset: usize,
    dispatch_count: usize,
    param_offset: usize,
    param_len: usize,
    scalar_offset: usize,
    scalar_len: usize,

    pub fn dispatches(self: *const DirectSequence) []const DirectSequenceDispatch {
        return self.runtime.sequence_dispatches[self.dispatch_offset..][0..self.dispatch_count];
    }

    pub fn paramBytes(self: *const DirectSequence) []const u8 {
        return self.runtime.sequence_params[self.param_offset..][0..self.param_len];
    }

    pub fn deinit(self: *DirectSequence) void {
        const rt = self.runtime;
        if (!rt.ctx.poisoned and rt.hasInFlightWork()) {
            rt.synchronize() catch {};
        }
        const items = rt.sequence_dispatches[self.dispatch_offset..][0..self.dispatch_count];
        for (items) |dispatch| {
            dispatch.kernel.release();
        }
        rt.releaseSequenceSlot(self);
    }

    pub fn isHardwareChained(self: *const DirectSequence) bool {
        const graph = &self.runtime.sequences[self.slot_index].baked_graph;
        return graph.isValid() and graph.mode != .empty;
    }

    pub fn isWavefrontParallel(self: *const DirectSequence) bool {
        const graph = &self.runtime.sequences[self.slot_index].baked_graph;
        return graph.isValid() and graph.mode == .indirect_gpfifo;
    }

    pub fn launch(self: *const DirectSequence, stream: *DirectStream) DirectLaunchError!void {
        return self.launchWithPatches(stream, &.{}, null);
    }

    pub fn validatePatches(
        self: *const DirectSequence,
        patches: []const contract.SequenceScalarPatch,
        failed_dispatch: ?*usize,
    ) error{LaunchArgumentMismatch}!void {
        if (patches.len == 0) return;
        const items = self.dispatches();
        const scalars_all = self.runtime.sequence_scalars[self.scalar_offset..][0..self.scalar_len];
        for (patches) |patch| {
            if (patch.dispatch_index >= items.len) {
                if (failed_dispatch) |out| out.* = patch.dispatch_index;
                return error.LaunchArgumentMismatch;
            }
            const dispatch = items[patch.dispatch_index];
            if (patch.scalar_index >= dispatch.scalar_count) {
                if (failed_dispatch) |out| out.* = patch.dispatch_index;
                return error.LaunchArgumentMismatch;
            }
            const sc = scalars_all[dispatch.scalar_offset + patch.scalar_index];
            if (std.meta.activeTag(patch.value) != sc.tag or patch.value.byteSize() != sc.size) {
                if (failed_dispatch) |out| out.* = patch.dispatch_index;
                return error.LaunchArgumentMismatch;
            }
        }
    }

    pub fn launchWithPatches(
        self: *const DirectSequence,
        stream: *DirectStream,
        patches: []const contract.SequenceScalarPatch,
        failed_dispatch: ?*usize,
    ) DirectLaunchError!void {
        if (stream.runtime != self.runtime) return error.InvalidStream;
        if (stream.poisoned or self.runtime.ctx.poisoned) {
            stream.poisoned = true;
            return error.ContextPoisoned;
        }
        const slot = &self.runtime.sequences[self.slot_index];
        const items = self.dispatches();
        if (patches.len != 0) {
            try self.validatePatches(patches, failed_dispatch);
            const scalars_all = self.runtime.sequence_scalars[self.scalar_offset..][0..self.scalar_len];
            if (slot.baked_graph.isValid()) {
                self.runtime.ctx.waitCommandGraphIdle(&slot.baked_graph, .{}) catch |err| {
                    self.runtime.markPoisonedIfFault(stream, err);
                    return err;
                };
            }
            const params_all = self.runtime.sequence_params[self.param_offset..][0..self.param_len];
            const c0_all: []u8 = if (slot.baked_graph.isValid()) slot.baked_graph.paramSlice() else &.{};
            for (patches) |patch| {
                const dispatch = items[patch.dispatch_index];
                const sc = scalars_all[dispatch.scalar_offset + patch.scalar_index];
                var raw: [8]u8 = undefined;
                const len = encodeScalarBytes(patch.value, &raw);
                @memcpy(params_all[dispatch.param_offset + sc.param_offset ..][0..len], raw[0..len]);
                if (c0_all.len != 0) {
                    const c0_off = dispatch.c0_slice_offset + dispatch.kernel.program.parameter_offset + sc.param_offset;
                    @memcpy(c0_all[c0_off..][0..len], raw[0..len]);
                }
            }
            if (c0_all.len != 0) {
                nvidia.context.flushDeviceWrites(c0_all);
            }
        }
        if (slot.baked_graph.isValid()) {
            _ = self.runtime.ctx.enqueueCommandGraph(stream.stream_id, &slot.baked_graph, .{}) catch |err| {
                self.runtime.markPoisonedIfFault(stream, err);
                return err;
            };
            return;
        }
        const params_all = self.paramBytes();
        for (items) |dispatch| {
            const params = params_all[dispatch.param_offset..][0..dispatch.param_size];
            try dispatch.kernel.launchPreparedBytes(
                stream,
                dispatch.grid,
                dispatch.block,
                dispatch.shared_mem_bytes,
                params,
            );
        }
    }
};

pub const DirectRuntime = struct {
    allocator: Allocator,
    limits: Limits,
    ctx: nvidia.Context,
    load_failure: ?runtime_mod.CubinFailure = null,
    capacity_detail: ?CapacityDetail = null,
    default_stream: DirectStream = undefined,
    kernels: []KernelSlot = &.{},
    streams: []StreamSlot = &.{},
    events: []EventSlot = &.{},
    sequences: []SequenceSlot = &.{},
    sequence_dispatches: []DirectSequenceDispatch = &.{},
    sequence_params: []u8 = &.{},
    sequence_scalars: []DirectSequenceScalar = &.{},
    dispatch_spans: []Span = &.{},
    param_spans: []Span = &.{},
    scalar_spans: []Span = &.{},
    c0_spans: []Span = &.{},
    pushbuf_spans: []Span = &.{},
    dispatch_pool: ContiguousSpanPool = .{},
    param_pool: ContiguousSpanPool = .{},
    scalar_pool: ContiguousSpanPool = .{},
    c0_pool: ContiguousSpanPool = .{},
    pushbuf_pool: ContiguousSpanPool = .{},
    free_kernel_head: u32 = invalid_index,
    free_stream_head: u32 = invalid_index,
    free_event_head: u32 = invalid_index,
    free_sequence_head: u32 = invalid_index,
    live_kernels: usize = 0,
    live_streams: usize = 0,
    live_events: usize = 0,
    live_sequences: usize = 0,
    slab_pool: DeviceSlabPool = undefined,
    staging_buffer: nvidia.Buffer = .{},
    sequence_qmd_buffer: nvidia.Buffer = .{},
    sequence_c0_buffer: nvidia.Buffer = .{},
    sequence_done_buffer: nvidia.Buffer = .{},
    sequence_pushbuf_buffer: nvidia.Buffer = .{},
    staging_slots: [max_staging_slots]StagingSlot = @splat(.{}),
    staging_cursor: usize = 0,

    pub fn init(allocator: Allocator, device_ordinal: i32) DirectInitError!*DirectRuntime {
        return initWith(allocator, device_ordinal, .{});
    }

    pub fn initWith(
        allocator: Allocator,
        device_ordinal: i32,
        limits: Limits,
    ) DirectInitError!*DirectRuntime {
        if (device_ordinal < 0) return error.InvalidDevice;
        const req = try requirements(limits);

        const self = allocator.create(DirectRuntime) catch return error.OutOfMemory;
        errdefer allocator.destroy(self);

        const kernels: []KernelSlot = if (limits.max_kernels != 0)
            allocator.alloc(KernelSlot, limits.max_kernels) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (kernels.len != 0) allocator.free(kernels);

        const streams: []StreamSlot = if (limits.max_streams != 0)
            allocator.alloc(StreamSlot, limits.max_streams) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (streams.len != 0) allocator.free(streams);

        const events: []EventSlot = if (limits.max_events != 0)
            allocator.alloc(EventSlot, limits.max_events) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (events.len != 0) allocator.free(events);

        const sequences: []SequenceSlot = if (limits.max_sequences != 0)
            allocator.alloc(SequenceSlot, limits.max_sequences) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (sequences.len != 0) allocator.free(sequences);

        const sequence_dispatches: []DirectSequenceDispatch = if (limits.max_sequence_dispatches != 0)
            allocator.alloc(DirectSequenceDispatch, limits.max_sequence_dispatches) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (sequence_dispatches.len != 0) allocator.free(sequence_dispatches);

        const sequence_params: []u8 = if (limits.max_sequence_param_bytes != 0)
            allocator.alloc(u8, limits.max_sequence_param_bytes) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (sequence_params.len != 0) allocator.free(sequence_params);

        const sequence_scalars: []DirectSequenceScalar = if (limits.max_sequence_scalars != 0)
            allocator.alloc(DirectSequenceScalar, limits.max_sequence_scalars) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (sequence_scalars.len != 0) allocator.free(sequence_scalars);

        const span_count: usize = if (limits.max_sequences != 0) limits.max_sequences + 1 else 0;
        const dispatch_spans: []Span = if (span_count != 0)
            allocator.alloc(Span, span_count) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (dispatch_spans.len != 0) allocator.free(dispatch_spans);

        const param_spans: []Span = if (span_count != 0)
            allocator.alloc(Span, span_count) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (param_spans.len != 0) allocator.free(param_spans);

        const scalar_spans: []Span = if (span_count != 0)
            allocator.alloc(Span, span_count) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (scalar_spans.len != 0) allocator.free(scalar_spans);

        const c0_spans: []Span = if (span_count != 0)
            allocator.alloc(Span, span_count) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (c0_spans.len != 0) allocator.free(c0_spans);

        const pushbuf_spans: []Span = if (span_count != 0)
            allocator.alloc(Span, span_count) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (pushbuf_spans.len != 0) allocator.free(pushbuf_spans);

        const seq_c0_bytes = try computeSequenceC0Bytes(limits);
        const seq_done_bytes = try computeSequenceDoneBytes(limits);
        const seq_pushbuf_bytes = try computeSequencePushbufBytes(limits);

        self.* = .{
            .allocator = allocator,
            .limits = limits,
            .ctx = .{},
            .kernels = kernels,
            .streams = streams,
            .events = events,
            .sequences = sequences,
            .sequence_dispatches = sequence_dispatches,
            .sequence_params = sequence_params,
            .sequence_scalars = sequence_scalars,
            .dispatch_spans = dispatch_spans,
            .param_spans = param_spans,
            .scalar_spans = scalar_spans,
            .c0_spans = c0_spans,
            .pushbuf_spans = pushbuf_spans,
            .dispatch_pool = ContiguousSpanPool.init(dispatch_spans, limits.max_sequence_dispatches),
            .param_pool = ContiguousSpanPool.init(param_spans, limits.max_sequence_param_bytes),
            .scalar_pool = ContiguousSpanPool.init(scalar_spans, limits.max_sequence_scalars),
            .c0_pool = ContiguousSpanPool.init(c0_spans, seq_c0_bytes),
            .pushbuf_pool = ContiguousSpanPool.init(pushbuf_spans, seq_pushbuf_bytes),
            .staging_buffer = .{},
        };

        self.slab_pool = try DeviceSlabPool.init(allocator, &self.ctx, limits.slab, null);
        errdefer self.slab_pool.deinit();

        self.ctx = try nvidia.Context.init(.{
            .device_ordinal = @intCast(device_ordinal),
        });
        errdefer self.ctx.deinit();

        self.staging_buffer = try self.ctx.allocSystem(req.staging_device_bytes);
        errdefer self.ctx.free(&self.staging_buffer);

        if (limits.max_sequences != 0 and limits.max_sequence_dispatches != 0) {
            const qmd_raw = try std.math.mul(usize, limits.max_sequence_dispatches, self.ctx.qmdSlotStride());
            const qmd_bytes = std.mem.alignForward(usize, @max(qmd_raw, nvidia.abi.page_size_4k), nvidia.abi.page_size_4k);
            self.sequence_qmd_buffer = try self.ctx.allocControlPreferredBar1(qmd_bytes);
            errdefer self.ctx.free(&self.sequence_qmd_buffer);
            self.sequence_c0_buffer = try self.ctx.allocControlPreferredBar1(seq_c0_bytes);
            errdefer self.ctx.free(&self.sequence_c0_buffer);
            self.sequence_done_buffer = try self.ctx.allocControl(seq_done_bytes);
            errdefer self.ctx.free(&self.sequence_done_buffer);
            self.sequence_pushbuf_buffer = try self.ctx.allocControlPreferredBar1(seq_pushbuf_bytes);
            errdefer self.ctx.free(&self.sequence_pushbuf_buffer);
        }

        self.default_stream = .{
            .runtime = self,
            .stream_id = .compute_0,
            .slot_index = invalid_index,
            .is_default = true,
        };

        self.initFreeLists();
        return self;
    }

    pub fn deinit(self: *DirectRuntime) void {
        if (self.live_streams != 0) {
            std.debug.panic(
                "DirectRuntime.deinit: {d} caller-created stream(s) still live",
                .{self.live_streams},
            );
        }
        if (!self.ctx.poisoned and self.hasInFlightWork()) {
            self.ctx.waitAll(.{}) catch {};
        }
        for (self.events) |*slot| {
            if (slot.occupied) {
                self.ctx.freeEvent(&slot.event.hw);
                slot.occupied = false;
            }
        }
        for (self.kernels) |*slot| {
            if (slot.occupied) {
                self.ctx.unloadProgram(&slot.kernel.program);
                slot.occupied = false;
            }
        }
        self.slab_pool.deinit();
        if (self.sequence_pushbuf_buffer.isValid()) {
            self.ctx.free(&self.sequence_pushbuf_buffer);
        }
        if (self.sequence_done_buffer.isValid()) {
            self.ctx.free(&self.sequence_done_buffer);
        }
        if (self.sequence_c0_buffer.isValid()) {
            self.ctx.free(&self.sequence_c0_buffer);
        }
        if (self.sequence_qmd_buffer.isValid()) {
            self.ctx.free(&self.sequence_qmd_buffer);
        }
        if (self.staging_buffer.isValid()) {
            self.ctx.free(&self.staging_buffer);
        }
        self.ctx.deinit();

        const allocator = self.allocator;
        if (self.pushbuf_spans.len != 0) allocator.free(self.pushbuf_spans);
        if (self.c0_spans.len != 0) allocator.free(self.c0_spans);
        if (self.scalar_spans.len != 0) allocator.free(self.scalar_spans);
        if (self.param_spans.len != 0) allocator.free(self.param_spans);
        if (self.dispatch_spans.len != 0) allocator.free(self.dispatch_spans);
        if (self.sequence_scalars.len != 0) allocator.free(self.sequence_scalars);
        if (self.sequence_params.len != 0) allocator.free(self.sequence_params);
        if (self.sequence_dispatches.len != 0) allocator.free(self.sequence_dispatches);
        if (self.sequences.len != 0) allocator.free(self.sequences);
        if (self.events.len != 0) allocator.free(self.events);
        if (self.streams.len != 0) allocator.free(self.streams);
        if (self.kernels.len != 0) allocator.free(self.kernels);
        allocator.destroy(self);
    }

    pub fn context(self: *DirectRuntime) *nvidia.Context {
        return &self.ctx;
    }

    pub fn constContext(self: *const DirectRuntime) *const nvidia.Context {
        return &self.ctx;
    }

    pub fn memoryInfo(self: *DirectRuntime) nvidia.Error!nvidia.device.MemoryInfo {
        return self.ctx.memoryInfo();
    }

    pub fn telemetry(self: *DirectRuntime) nvidia.Error!nvidia.device.Telemetry {
        return self.ctx.telemetry();
    }

    pub fn eventDescriptor(self: *const DirectRuntime) nvidia.Descriptor {
        return self.ctx.eventDescriptor();
    }

    pub fn lastFault(self: *const DirectRuntime) ?nvidia.FaultSyndrome {
        const fault = self.ctx.lastFault();
        return if (fault.valid) fault else null;
    }

    pub fn isPoisoned(self: *const DirectRuntime) bool {
        return self.ctx.poisoned;
    }

    pub fn slabObservation(self: *const DirectRuntime) slab_mod.Observation {
        return self.slab_pool.stats();
    }

    pub fn capacityFailure(self: *const DirectRuntime) ?CapacityDetail {
        return self.capacity_detail;
    }

    pub fn reclaimEmptySlabs(self: *DirectRuntime) usize {
        if (!self.ctx.poisoned and self.hasInFlightWork()) {
            self.synchronize() catch {};
        }
        return self.slab_pool.reclaimEmptySlabs();
    }

    pub fn streamCount(self: *const DirectRuntime) usize {
        return self.live_streams;
    }

    pub fn eventCount(self: *const DirectRuntime) usize {
        return self.live_events;
    }

    pub fn kernelCount(self: *const DirectRuntime) usize {
        return self.live_kernels;
    }

    pub fn sequenceCount(self: *const DirectRuntime) usize {
        return self.live_sequences;
    }

    pub fn deviceName(self: *const DirectRuntime) []const u8 {
        return self.ctx.device.info.name();
    }

    pub fn supportsTf32TensorOps(self: *const DirectRuntime) bool {
        return self.ctx.device.info.supportsTf32TensorOps();
    }

    pub fn dynamicSharedMemoryLimit(self: *const DirectRuntime) u32 {
        return self.ctx.device.info.dynamicSharedMemoryLimit();
    }

    pub fn hasInFlightWork(self: *const DirectRuntime) bool {
        if (self.ctx.poisoned) return false;
        for (&self.ctx.streams, 0..) |*st, idx| {
            if (!st.active) continue;
            const sid: nvidia.StreamId = @fromBackingInt(@intCast(idx));
            const submitted = self.ctx.streamSequence(sid);
            if (submitted == 0) continue;
            if (self.ctx.streamCompletedSequence(sid) < submitted) return true;
        }
        if (self.default_stream.last_event_slot) |ev_slot| {
            if (self.ctx.semsurf.readValue(ev_slot) < self.default_stream.last_event_value) return true;
        }
        for (self.streams) |*slot| {
            if (!slot.occupied) continue;
            if (slot.stream.last_event_slot) |ev_slot| {
                if (self.ctx.semsurf.readValue(ev_slot) < slot.stream.last_event_value) return true;
            }
        }
        return false;
    }

    pub fn synchronize(self: *DirectRuntime) nvidia.Error!void {
        if (self.ctx.poisoned) return error.ContextPoisoned;
        self.ctx.waitAll(.{}) catch |err| {
            self.markAllPoisonedIfFault(err);
            return err;
        };
        try self.default_stream.synchronize();
        for (self.streams) |*slot| {
            if (slot.occupied) try slot.stream.synchronize();
        }
    }

    pub fn defaultStream(self: *DirectRuntime) *DirectStream {
        return &self.default_stream;
    }

    pub fn createStream(self: *DirectRuntime) DirectStreamCreateError!*DirectStream {
        self.capacity_detail = null;
        if (self.ctx.poisoned) return error.ContextPoisoned;
        const slot_idx = self.free_stream_head;
        if (slot_idx == invalid_index) {
            self.capacity_detail = .{
                .class = .streams,
                .limit = self.limits.max_streams,
                .used = self.live_streams,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }
        const stream_id = self.ctx.createComputeStream() catch |err| {
            self.markAllPoisonedIfFault(err);
            return err;
        };
        const slot = &self.streams[slot_idx];
        self.free_stream_head = slot.next_free;
        slot.occupied = true;
        slot.next_free = invalid_index;
        slot.stream = .{
            .runtime = self,
            .stream_id = stream_id,
            .slot_index = slot_idx,
            .is_default = false,
            .poisoned = false,
        };
        self.live_streams += 1;
        return &slot.stream;
    }

    pub fn destroyStream(self: *DirectRuntime, stream: *DirectStream) void {
        std.debug.assert(!stream.is_default);
        const idx = stream.slot_index;
        if (idx >= self.streams.len or !self.streams[idx].occupied or &self.streams[idx].stream != stream) {
            std.debug.panic("DirectRuntime.destroyStream: unknown stream {*}", .{stream});
        }
        if (!self.ctx.poisoned and !stream.poisoned) {
            const needs_drain_fence = (stream.pending_copy_seq != 0) or
                (stream.last_event_slot != null) or
                stream.has_unawaited_acquire;
            stream.synchronize() catch {};
            if (needs_drain_fence and !self.ctx.poisoned and !stream.poisoned) {
                if (self.ctx.enqueueFence(stream.stream_id, .{})) |fence_seq| {
                    self.ctx.waitStream(stream.stream_id, fence_seq, .{}) catch {};
                } else |_| {}
                stream.has_unawaited_acquire = false;
            }
        }
        self.ctx.destroyComputeStream(stream.stream_id);
        self.streams[idx].occupied = false;
        self.streams[idx].stream = undefined;
        self.streams[idx].next_free = self.free_stream_head;
        self.free_stream_head = idx;
        self.live_streams -= 1;
    }

    pub fn createEvent(self: *DirectRuntime) DirectEventCreateError!*DirectEvent {
        self.capacity_detail = null;
        if (self.ctx.poisoned) return error.ContextPoisoned;
        const slot_idx = self.free_event_head;
        if (slot_idx == invalid_index) {
            self.capacity_detail = .{
                .class = .events,
                .limit = self.limits.max_events,
                .used = self.live_events,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }
        const hw = self.ctx.allocEvent() catch |err| blk: {
            if (err == error.OutOfMemory and self.hasInFlightWork()) {
                self.ctx.waitAll(.{}) catch |wait_err| {
                    self.markAllPoisonedIfFault(wait_err);
                    return wait_err;
                };
                break :blk self.ctx.allocEvent() catch |retry_err| {
                    self.markAllPoisonedIfFault(retry_err);
                    return retry_err;
                };
            }
            self.markAllPoisonedIfFault(err);
            return err;
        };
        const slot = &self.events[slot_idx];
        self.free_event_head = slot.next_free;
        slot.occupied = true;
        slot.next_free = invalid_index;
        slot.event = .{
            .runtime = self,
            .hw = hw,
            .slot_index = slot_idx,
        };
        self.live_events += 1;
        return &slot.event;
    }

    pub fn destroyEvent(self: *DirectRuntime, event: *DirectEvent) void {
        const idx = event.slot_index;
        if (idx >= self.events.len or !self.events[idx].occupied or &self.events[idx].event != event) {
            std.debug.panic("DirectRuntime.destroyEvent: unknown event {*}", .{event});
        }
        self.ctx.freeEvent(&event.hw);
        self.events[idx].occupied = false;
        self.events[idx].event = undefined;
        self.events[idx].next_free = self.free_event_head;
        self.free_event_head = idx;
        self.live_events -= 1;
    }

    pub fn loadCubin(
        self: *DirectRuntime,
        image: []const u8,
        entry_name: []const u8,
        argument_count: u32,
        scalar_argument_count: u32,
        interface: gpu_abi.Interface,
    ) DirectLoadError!*DirectLoadedKernel {
        self.load_failure = null;
        self.capacity_detail = null;
        if (self.ctx.poisoned) return error.ContextPoisoned;
        if (entry_name.len == 0 or entry_name.len > max_entry_name_bytes) {
            return error.InvalidArtifact;
        }

        const artifact_sm = try cubin_format.admit(image);
        const device_sm = self.ctx.device.info.sm_version;
        if (artifact_sm != device_sm) {
            self.load_failure = .{
                .artifact_sm = artifact_sm,
                .device_sm = device_sm,
            };
            return error.ArtifactArchitectureMismatch;
        }

        const parsed = nvidia.cubin.parse(image, entry_name) catch |err| {
            return switch (err) {
                error.UnsupportedArchitecture => blk: {
                    self.load_failure = .{ .artifact_sm = artifact_sm, .device_sm = device_sm };
                    break :blk error.ArtifactArchitectureMismatch;
                },
                error.UnsupportedAbiVersion,
                error.UnsupportedAllocatedSection,
                error.UnsupportedRelocation,
                error.UnsupportedLocalMemory,
                => error.UnsupportedOperation,
                error.UnsupportedParameterCount => error.KernelArgumentLimitExceeded,
                else => error.InvalidArtifact,
            };
        };

        const slot_idx = self.free_kernel_head;
        if (slot_idx == invalid_index) {
            self.capacity_detail = .{
                .class = .kernels,
                .limit = self.limits.max_kernels,
                .used = self.live_kernels,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }

        var program = self.ctx.loadProgram(&parsed) catch |err| {
            self.markAllPoisonedIfFault(err);
            return switch (err) {
                error.UnsupportedArchitecture => blk: {
                    self.load_failure = .{ .artifact_sm = parsed.sm_version, .device_sm = device_sm };
                    break :blk error.ArtifactArchitectureMismatch;
                },
                error.UnsupportedLocalMemory => error.UnsupportedOperation,
                else => err,
            };
        };
        errdefer self.ctx.unloadProgram(&program);

        const slot = &self.kernels[slot_idx];
        self.free_kernel_head = slot.next_free;
        slot.occupied = true;
        slot.next_free = invalid_index;
        var entry_buf: [max_entry_name_bytes]u8 = @splat(0);
        @memcpy(entry_buf[0..entry_name.len], entry_name);
        slot.kernel = .{
            .runtime = self,
            .program = program,
            .slot_index = slot_idx,
            .entry_name_buf = entry_buf,
            .entry_name_len = @intCast(entry_name.len),
            .code_bytes = if (parsed.total_code_bytes != 0) parsed.total_code_bytes else parsed.code.len,
            .argument_count = argument_count,
            .scalar_argument_count = scalar_argument_count,
            .interface = interface,
            .ref_count = 1,
        };
        self.live_kernels += 1;
        return &slot.kernel;
    }

    pub fn reserveSequence(
        self: *DirectRuntime,
        dispatch_count: usize,
        param_bytes: usize,
        scalar_count: usize,
    ) DirectSequenceReserveError!SequenceReservation {
        self.capacity_detail = null;
        if (self.ctx.poisoned) return error.ContextPoisoned;
        const slot_idx = self.free_sequence_head;
        if (slot_idx == invalid_index) {
            self.capacity_detail = .{
                .class = .sequences,
                .limit = self.limits.max_sequences,
                .used = self.live_sequences,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }
        const dispatch_offset = self.dispatch_pool.alloc(dispatch_count) orelse {
            self.capacity_detail = .{
                .class = .sequence_dispatches,
                .limit = self.limits.max_sequence_dispatches,
                .used = self.dispatch_pool.used,
                .requested = dispatch_count,
            };
            return error.CapacityExceeded;
        };
        const param_offset = self.param_pool.alloc(param_bytes) orelse {
            self.dispatch_pool.free(dispatch_offset, dispatch_count);
            self.capacity_detail = .{
                .class = .sequence_param_bytes,
                .limit = self.limits.max_sequence_param_bytes,
                .used = self.param_pool.used,
                .requested = param_bytes,
            };
            return error.CapacityExceeded;
        };
        const scalar_offset = self.scalar_pool.alloc(scalar_count) orelse {
            self.param_pool.free(param_offset, param_bytes);
            self.dispatch_pool.free(dispatch_offset, dispatch_count);
            self.capacity_detail = .{
                .class = .sequence_scalars,
                .limit = self.limits.max_sequence_scalars,
                .used = self.scalar_pool.used,
                .requested = scalar_count,
            };
            return error.CapacityExceeded;
        };
        const slot = &self.sequences[slot_idx];
        self.free_sequence_head = slot.next_free;
        slot.occupied = true;
        slot.next_free = invalid_index;
        self.live_sequences += 1;
        return .{
            .slot_index = slot_idx,
            .dispatch_offset = dispatch_offset,
            .dispatch_count = dispatch_count,
            .param_offset = param_offset,
            .param_len = param_bytes,
            .scalar_offset = scalar_offset,
            .scalar_len = scalar_count,
            .dispatches = self.sequence_dispatches[dispatch_offset..][0..dispatch_count],
            .params = self.sequence_params[param_offset..][0..param_bytes],
            .scalars = self.sequence_scalars[scalar_offset..][0..scalar_count],
        };
    }

    pub fn cancelSequenceReservation(
        self: *DirectRuntime,
        reservation: *const SequenceReservation,
        retained_count: usize,
    ) void {
        for (reservation.dispatches[0..retained_count]) |item| {
            item.kernel.release();
        }
        self.scalar_pool.free(reservation.scalar_offset, reservation.scalar_len);
        self.dispatch_pool.free(reservation.dispatch_offset, reservation.dispatch_count);
        self.param_pool.free(reservation.param_offset, reservation.param_len);
        const slot = &self.sequences[reservation.slot_index];
        std.debug.assert(slot.occupied);
        slot.baked_graph = .{};
        slot.c0_offset = 0;
        slot.c0_len = 0;
        slot.pushbuf_offset = 0;
        slot.pushbuf_len = 0;
        slot.occupied = false;
        slot.sequence = undefined;
        slot.next_free = self.free_sequence_head;
        self.free_sequence_head = reservation.slot_index;
        self.live_sequences -= 1;
    }

    pub fn commitSequence(self: *DirectRuntime, reservation: SequenceReservation) *DirectSequence {
        const slot = &self.sequences[reservation.slot_index];
        std.debug.assert(slot.occupied);
        slot.sequence = .{
            .runtime = self,
            .slot_index = reservation.slot_index,
            .dispatch_offset = reservation.dispatch_offset,
            .dispatch_count = reservation.dispatch_count,
            .param_offset = reservation.param_offset,
            .param_len = reservation.param_len,
            .scalar_offset = reservation.scalar_offset,
            .scalar_len = reservation.scalar_len,
        };
        slot.baked_graph = .{};
        slot.c0_offset = 0;
        slot.c0_len = 0;
        slot.pushbuf_offset = 0;
        slot.pushbuf_len = 0;

        if (reservation.dispatch_count != 0 and
            self.sequence_qmd_buffer.isValid() and
            self.sequence_c0_buffer.isValid() and
            self.sequence_done_buffer.isValid())
        {
            var c0_needed: usize = 0;
            var overflow = false;
            for (reservation.dispatches) |dispatch| {
                const slice_len = std.mem.alignForward(usize, dispatch.kernel.program.bank0_len, nvidia.qmd.param_slice_align);
                c0_needed = std.math.add(usize, c0_needed, slice_len) catch {
                    overflow = true;
                    break;
                };
            }
            if (!overflow) {
                if (self.c0_pool.alloc(c0_needed)) |c0_off| {
                    const qmd_stride = self.ctx.qmdSlotStride();
                    const qmd_off = reservation.dispatch_offset * qmd_stride;
                    const qmd_len = reservation.dispatch_count * qmd_stride;
                    const done_off = @as(usize, reservation.slot_index) * 32;
                    const scratch_off = done_off + 16;
                    const done_ptr: *volatile u64 = @ptrCast(@alignCast(self.sequence_done_buffer.bytes().ptr + done_off));
                    const scratch_ptr: *volatile u64 = @ptrCast(@alignCast(self.sequence_done_buffer.bytes().ptr + scratch_off));

                    var use_wavefront = false;
                    var max_wave: u32 = 0;
                    if (reservation.wavefront_scheduled and
                        reservation.dispatch_count >= 2 and
                        self.sequence_pushbuf_buffer.isValid())
                    {
                        for (reservation.dispatches) |dispatch| {
                            if (dispatch.wave_id > max_wave) max_wave = dispatch.wave_id;
                        }
                        if (@as(usize, max_wave) + 1 < reservation.dispatch_count) {
                            use_wavefront = true;
                        }
                    }

                    var baked_opt: ?nvidia.context.CommandGraph = null;
                    var pb_off: usize = 0;
                    var pb_len: usize = 0;
                    if (use_wavefront) {
                        if (nvidia.Context.measureWavefrontPushbufBytes(reservation.dispatch_count)) |raw_pb| {
                            const aligned_pb = std.mem.alignForward(usize, raw_pb, 16);
                            if (self.pushbuf_pool.alloc(aligned_pb)) |off| {
                                const wave_graph: ?nvidia.context.CommandGraph = blk: {
                                    var builder = self.ctx.beginWavefrontGraph(reservation.dispatch_count, .{
                                        .qmd_cpu = self.sequence_qmd_buffer.bytes()[qmd_off..][0..qmd_len],
                                        .qmd_gpu_address = self.sequence_qmd_buffer.gpu_address + qmd_off,
                                        .param_cpu = self.sequence_c0_buffer.bytes()[c0_off..][0..c0_needed],
                                        .param_gpu_address = self.sequence_c0_buffer.gpu_address + c0_off,
                                        .pushbuf_cpu = self.sequence_pushbuf_buffer.bytes()[off..][0..aligned_pb],
                                        .pushbuf_gpu_address = self.sequence_pushbuf_buffer.gpu_address + off,
                                        .done_cpu = done_ptr,
                                        .done_gpu_address = self.sequence_done_buffer.gpu_address + done_off,
                                        .scratch_cpu = scratch_ptr,
                                        .scratch_gpu_address = self.sequence_done_buffer.gpu_address + scratch_off,
                                    }) catch break :blk null;
                                    var w: u32 = 0;
                                    while (true) {
                                        var width: usize = 0;
                                        for (reservation.dispatches) |d| {
                                            if (d.wave_id == w) width += 1;
                                        }
                                        if (width != 0) {
                                            var next_width: usize = 0;
                                            if (w < max_wave) {
                                                var nw: u32 = w + 1;
                                                while (true) {
                                                    var c: usize = 0;
                                                    for (reservation.dispatches) |d| {
                                                        if (d.wave_id == nw) c += 1;
                                                    }
                                                    if (c != 0) {
                                                        next_width = c;
                                                        break;
                                                    }
                                                    if (nw == max_wave) break;
                                                    nw += 1;
                                                }
                                            }
                                            builder.beginWave(width, next_width == 0, next_width == 1) catch break :blk null;
                                            for (reservation.dispatches) |*dispatch| {
                                                if (dispatch.wave_id != w) continue;
                                                dispatch.c0_slice_offset = builder.nextParamOffset();
                                                const params = reservation.params[dispatch.param_offset..][0..dispatch.param_size];
                                                builder.push(.{
                                                    .program = &dispatch.kernel.program,
                                                    .grid = .{ .x = dispatch.grid[0], .y = dispatch.grid[1], .z = dispatch.grid[2] },
                                                    .block = .{ .x = dispatch.block[0], .y = dispatch.block[1], .z = dispatch.block[2] },
                                                    .dynamic_shared_bytes = dispatch.shared_mem_bytes,
                                                    .arguments = params,
                                                }) catch break :blk null;
                                            }
                                        }
                                        if (w == max_wave) break;
                                        w += 1;
                                    }
                                    break :blk builder.finish() catch null;
                                };
                                if (wave_graph) |graph| {
                                    baked_opt = graph;
                                    pb_off = off;
                                    pb_len = aligned_pb;
                                } else {
                                    self.pushbuf_pool.free(off, aligned_pb);
                                    self.ctx.device.last_error = .{};
                                }
                            }
                        } else |_| {}
                    }

                    if (baked_opt == null) {
                        const chain_opt: ?nvidia.context.BakedQmdChain = blk: {
                            var builder = self.ctx.beginQmdChain(reservation.dispatch_count, .{
                                .qmd_cpu = self.sequence_qmd_buffer.bytes()[qmd_off..][0..qmd_len],
                                .qmd_gpu_address = self.sequence_qmd_buffer.gpu_address + qmd_off,
                                .param_cpu = self.sequence_c0_buffer.bytes()[c0_off..][0..c0_needed],
                                .param_gpu_address = self.sequence_c0_buffer.gpu_address + c0_off,
                                .done_cpu = done_ptr,
                                .done_gpu_address = self.sequence_done_buffer.gpu_address + done_off,
                            }) catch break :blk null;
                            for (reservation.dispatches) |*dispatch| {
                                dispatch.c0_slice_offset = builder.nextParamOffset();
                                const params = reservation.params[dispatch.param_offset..][0..dispatch.param_size];
                                builder.push(.{
                                    .program = &dispatch.kernel.program,
                                    .grid = .{ .x = dispatch.grid[0], .y = dispatch.grid[1], .z = dispatch.grid[2] },
                                    .block = .{ .x = dispatch.block[0], .y = dispatch.block[1], .z = dispatch.block[2] },
                                    .dynamic_shared_bytes = dispatch.shared_mem_bytes,
                                    .arguments = params,
                                }) catch break :blk null;
                            }
                            break :blk builder.finish();
                        };
                        if (chain_opt) |chain| {
                            baked_opt = .{
                                .mode = .qmd_chain,
                                .qmd_chain = chain,
                                .param_cpu = chain.param_cpu,
                                .param_bytes_used = chain.param_bytes_used,
                                .done_gpu_address = chain.done_gpu_address,
                                .done_cpu = chain.done_cpu,
                                .uses_local_memory = chain.uses_local_memory,
                                .compute_count = chain.dispatch_count,
                                .op_count = chain.dispatch_count,
                                .context_id = self.ctx.device.id,
                            };
                        }
                    }

                    if (baked_opt) |baked| {
                        slot.baked_graph = baked;
                        slot.c0_offset = c0_off;
                        slot.c0_len = c0_needed;
                        slot.pushbuf_offset = pb_off;
                        slot.pushbuf_len = pb_len;
                    } else {
                        self.c0_pool.free(c0_off, c0_needed);
                        self.ctx.device.last_error = .{};
                    }
                }
            }
        }
        return &slot.sequence;
    }

    fn releaseKernelSlot(self: *DirectRuntime, slot_index: u32) void {
        std.debug.assert(slot_index < self.kernels.len and self.kernels[slot_index].occupied);
        self.kernels[slot_index].occupied = false;
        self.kernels[slot_index].kernel = undefined;
        self.kernels[slot_index].next_free = self.free_kernel_head;
        self.free_kernel_head = slot_index;
        self.live_kernels -= 1;
    }

    fn releaseSequenceSlot(self: *DirectRuntime, sequence: *DirectSequence) void {
        const idx = sequence.slot_index;
        std.debug.assert(idx < self.sequences.len and self.sequences[idx].occupied and &self.sequences[idx].sequence == sequence);
        if (self.sequences[idx].pushbuf_len != 0) {
            self.pushbuf_pool.free(self.sequences[idx].pushbuf_offset, self.sequences[idx].pushbuf_len);
        }
        if (self.sequences[idx].c0_len != 0) {
            self.c0_pool.free(self.sequences[idx].c0_offset, self.sequences[idx].c0_len);
        }
        self.scalar_pool.free(sequence.scalar_offset, sequence.scalar_len);
        self.dispatch_pool.free(sequence.dispatch_offset, sequence.dispatch_count);
        self.param_pool.free(sequence.param_offset, sequence.param_len);
        self.sequences[idx].baked_graph = .{};
        self.sequences[idx].c0_offset = 0;
        self.sequences[idx].c0_len = 0;
        self.sequences[idx].pushbuf_offset = 0;
        self.sequences[idx].pushbuf_len = 0;
        self.sequences[idx].occupied = false;
        self.sequences[idx].sequence = undefined;
        self.sequences[idx].next_free = self.free_sequence_head;
        self.free_sequence_head = idx;
        self.live_sequences -= 1;
    }

    fn initFreeLists(self: *DirectRuntime) void {
        for (self.kernels, 0..) |*slot, idx| {
            slot.* = .{
                .occupied = false,
                .next_free = if (idx + 1 < self.kernels.len) @intCast(idx + 1) else invalid_index,
            };
        }
        self.free_kernel_head = if (self.kernels.len != 0) 0 else invalid_index;

        for (self.streams, 0..) |*slot, idx| {
            slot.* = .{
                .occupied = false,
                .next_free = if (idx + 1 < self.streams.len) @intCast(idx + 1) else invalid_index,
            };
        }
        self.free_stream_head = if (self.streams.len != 0) 0 else invalid_index;

        for (self.events, 0..) |*slot, idx| {
            slot.* = .{
                .occupied = false,
                .next_free = if (idx + 1 < self.events.len) @intCast(idx + 1) else invalid_index,
            };
        }
        self.free_event_head = if (self.events.len != 0) 0 else invalid_index;

        for (self.sequences, 0..) |*slot, idx| {
            slot.* = .{
                .occupied = false,
                .next_free = if (idx + 1 < self.sequences.len) @intCast(idx + 1) else invalid_index,
            };
        }
        self.free_sequence_head = if (self.sequences.len != 0) 0 else invalid_index;
    }

    fn acquireStagingSlot(self: *DirectRuntime) nvidia.Error!usize {
        const count = self.limits.staging_slots;
        const idx = self.staging_cursor;
        self.staging_cursor = (idx + 1) % count;
        const slot = &self.staging_slots[idx];
        if (slot.busy) {
            if (self.ctx.streamCompletedSequence(slot.stream) < slot.seq) {
                try self.ctx.waitStream(slot.stream, slot.seq, .{});
            }
            slot.busy = false;
            slot.seq = 0;
        }
        return idx;
    }

    fn releaseCompletedStagingSlots(self: *DirectRuntime, stream: nvidia.StreamId, completed_seq: u64) void {
        for (self.staging_slots[0..self.limits.staging_slots]) |*slot| {
            if (slot.busy and slot.stream == stream and slot.seq <= completed_seq) {
                slot.busy = false;
                slot.seq = 0;
            }
        }
    }

    fn stagingSlotSlice(self: *const DirectRuntime, slot_idx: usize) []u8 {
        const slot_bytes = self.limits.staging_slot_bytes;
        return self.staging_buffer.bytes()[slot_idx * slot_bytes ..][0..slot_bytes];
    }

    fn stagingSlotGpuAddress(self: *const DirectRuntime, slot_idx: usize) u64 {
        const slot_bytes = self.limits.staging_slot_bytes;
        return self.staging_buffer.gpu_address + @as(u64, slot_idx) * @as(u64, slot_bytes);
    }

    fn markPoisonedIfFault(self: *DirectRuntime, stream: *DirectStream, err: nvidia.Error) void {
        if (isFaultError(err) or self.ctx.poisoned) {
            stream.poisoned = true;
            self.markAllPoisoned();
        }
    }

    fn markAllPoisonedIfFault(self: *DirectRuntime, err: nvidia.Error) void {
        if (isFaultError(err) or self.ctx.poisoned) {
            self.markAllPoisoned();
        }
    }

    fn markAllPoisoned(self: *DirectRuntime) void {
        self.default_stream.poisoned = true;
        for (self.streams) |*slot| {
            if (slot.occupied) slot.stream.poisoned = true;
        }
    }
};

fn isFaultError(err: nvidia.Error) bool {
    return err == error.ChannelFault or err == error.CompletionTimeout or err == error.ContextPoisoned;
}

fn mapSlabCapacityDetail(detail: slab_mod.CapacityDetail) CapacityDetail {
    return .{
        .class = switch (detail.class) {
            .slabs => .slabs,
            .ranges => .ranges,
            .allocations => .allocations,
        },
        .limit = detail.limit,
        .used = detail.used,
        .requested = detail.requested,
    };
}

fn computeAdaActiveBlocks(
    threads_per_block: u32,
    max_threads_per_block: u32,
    registers_per_thread: u32,
    static_shared_bytes: u32,
    dynamic_shared_bytes: u32,
    shared_limit: u32,
) u32 {
    if (threads_per_block == 0 or threads_per_block > max_threads_per_block) return 0;
    const total_shared = std.math.add(u32, static_shared_bytes, dynamic_shared_bytes) catch return 0;
    if (total_shared > shared_limit) return 0;

    const max_blocks_per_sm: u32 = 24;
    const max_warps_per_sm: u32 = 48;
    const warps_per_block = (threads_per_block + 31) / 32;
    const by_warps = max_warps_per_sm / warps_per_block;

    const by_regs: u32 = if (registers_per_thread == 0)
        max_blocks_per_sm
    else blk: {
        const reg_granule = (registers_per_thread * 32 + 255) & ~@as(u32, 255);
        const regs_per_block = reg_granule * warps_per_block;
        break :blk if (regs_per_block == 0) max_blocks_per_sm else 65536 / regs_per_block;
    };

    const aligned_shared = (total_shared + 127) & ~@as(u32, 127);
    const by_shared: u32 = if (aligned_shared == 0)
        max_blocks_per_sm
    else
        shared_limit / aligned_shared;

    return @min(@min(@min(max_blocks_per_sm, by_warps), by_regs), by_shared);
}
