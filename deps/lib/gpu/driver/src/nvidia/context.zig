// Portions derived from tinygrad's NVIDIA initialization sequence.
// Copyright (c) 2024, the tiny corp
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
// THE SOFTWARE.

const std = @import("std");
const abi = @import("abi.zig");
const cubin = @import("cubin.zig");
const device_mod = @import("device.zig");
const linux = @import("linux.zig");
const qmd = @import("qmd.zig");
const va = @import("va.zig");

pub const Error = device_mod.Error;
pub const ErrorDetail = device_mod.ErrorDetail;
pub const InitOptions = device_mod.InitOptions;
pub const DeviceInfo = device_mod.DeviceInfo;
pub const MemoryInfo = device_mod.MemoryInfo;
pub const Telemetry = device_mod.Telemetry;
pub const ClockCorrelation = device_mod.ClockCorrelation;
pub const FaultAccessKind = device_mod.FaultAccessKind;
pub const SemaphoreSurfaceInfo = device_mod.SemaphoreSurfaceInfo;

pub const max_compute_streams: usize = 8;
pub const copy_stream_index: usize = max_compute_streams;
pub const max_streams: usize = max_compute_streams + 1;
pub const upload_staging_bytes: usize = 256 * 1024;

pub const StreamId = enum(u8) {
    compute_0 = 0,
    compute_1 = 1,
    compute_2 = 2,
    compute_3 = 3,
    compute_4 = 4,
    compute_5 = 5,
    compute_6 = 6,
    compute_7 = 7,
    copy = 8,

    pub fn index(self: StreamId) usize {
        return @backingInt(self);
    }

    pub fn isCopy(self: StreamId) bool {
        return self == .copy;
    }
};

pub const Dimensions = struct {
    x: u32,
    y: u32,
    z: u32,
};

pub const WaitOptions = struct {
    spin_ns: u64 = abi.default_spin_ns,
    timeout_ns: ?u64 = null,
};

pub const SubmitOptions = struct {
    notify: bool = false,
};

pub const DispatchTiming = struct {
    start_event: *Event,
    end_event: *Event,
};

pub const LaunchOptions = struct {
    notify: bool = false,
    host_coherent: bool = false,
    invalidate_caches: bool = false,
    timing: ?DispatchTiming = null,
};

pub const Copy2dParams = struct {
    dst_gpu_address: u64,
    src_gpu_address: u64,
    src_pitch: u32,
    dst_pitch: u32,
    width_bytes: u32,
    height: u32,
    log2_block_height: u4 = 0,
    src_block_linear: bool = false,
    dst_block_linear: bool = false,
};

pub const GraphDispatch = struct {
    program: *const Program,
    grid: Dimensions,
    block: Dimensions,
    dynamic_shared_bytes: u32 = 0,
    arguments: []const u8 = &.{},
};

pub const QmdChainStorage = struct {
    qmd_cpu: []u8,
    qmd_gpu_address: u64,
    param_cpu: []u8,
    param_gpu_address: u64,
    done_cpu: *volatile u64,
    done_gpu_address: u64,
};

pub const BakedQmdChain = struct {
    qmd0_gpu_address: u64 = 0,
    done_gpu_address: u64 = 0,
    done_cpu: ?*volatile u64 = null,
    param_cpu: []u8 = &.{},
    dispatch_count: u32 = 0,
    param_bytes_used: usize = 0,
    submitted_replays: u64 = 0,
    last_stream: StreamId = .compute_0,
    last_stream_seq: u64 = 0,
    uses_local_memory: bool = false,
    context_id: u64 = 0,

    pub fn isValid(self: *const BakedQmdChain) bool {
        return self.context_id != 0;
    }

    pub fn isIdle(self: *const BakedQmdChain) bool {
        if (self.submitted_replays == 0) return true;
        const done = self.done_cpu orelse return true;
        return done.* >= self.submitted_replays;
    }

    pub fn paramSlice(self: *BakedQmdChain) []u8 {
        return self.param_cpu[0..self.param_bytes_used];
    }
};

pub const QmdChainBuilder = struct {
    ctx: *Context,
    storage: QmdChainStorage,
    qmd_stride: usize,
    total_count: usize,
    index: usize = 0,
    param_cursor: usize = 0,
    uses_local_memory: bool = false,

    pub fn nextParamOffset(self: *const QmdChainBuilder) usize {
        return self.param_cursor;
    }

    pub fn push(self: *QmdChainBuilder, dispatch: GraphDispatch) Error!void {
        if (self.index >= self.total_count) {
            return self.ctx.device.fail("QMD chain builder overflow", 0, 0, error.OutOfMemory);
        }
        const total_shared = try self.ctx.validateGraphDispatch(dispatch);
        const p_stride = std.mem.alignForward(usize, dispatch.program.bank0_len, qmd.param_slice_align);
        const next_param = std.math.add(usize, self.param_cursor, p_stride) catch {
            return self.ctx.device.fail("QMD param size overflow", 0, 0, error.OutOfMemory);
        };
        if (next_param > self.storage.param_cpu.len) {
            return self.ctx.device.fail("QMD param storage exceeded", 0, 0, error.OutOfMemory);
        }
        if ((self.storage.param_gpu_address + next_param) >> 40 != 0) {
            return self.ctx.device.fail("QMD params exceed 40-bit control VA", 0, 0, error.InvalidAllocation);
        }
        const q_off = self.index * self.qmd_stride;
        const next_va: ?u64 = if (self.index + 1 < self.total_count)
            self.storage.qmd_gpu_address + (self.index + 1) * self.qmd_stride
        else
            null;
        try self.ctx.writeBakedQmdNode(
            dispatch,
            total_shared,
            self.storage.qmd_cpu[q_off..][0..self.qmd_stride],
            self.storage.param_cpu[self.param_cursor..],
            self.storage.param_gpu_address + self.param_cursor,
            next_va,
            self.storage.done_gpu_address,
            true,
            0,
            true,
            true,
            true,
        );
        if (dispatch.program.local_memory_per_thread != 0) self.uses_local_memory = true;
        self.param_cursor = next_param;
        self.index += 1;
    }

    pub fn finish(self: *QmdChainBuilder) BakedQmdChain {
        std.debug.assert(self.index == self.total_count);
        if (self.total_count != 0) {
            flushDeviceWrites(self.storage.qmd_cpu[0 .. self.total_count * self.qmd_stride]);
            flushDeviceWrites(self.storage.param_cpu[0..self.param_cursor]);
        }
        self.storage.done_cpu.* = 0;
        linux.sfence();
        return .{
            .qmd0_gpu_address = if (self.total_count != 0) self.storage.qmd_gpu_address else 0,
            .done_gpu_address = self.storage.done_gpu_address,
            .done_cpu = self.storage.done_cpu,
            .param_cpu = self.storage.param_cpu[0..self.param_cursor],
            .dispatch_count = @intCast(self.total_count),
            .param_bytes_used = self.param_cursor,
            .submitted_replays = 0,
            .last_stream = .compute_0,
            .last_stream_seq = 0,
            .uses_local_memory = self.uses_local_memory,
            .context_id = self.ctx.device.id,
        };
    }
};

pub const WavefrontGraphBuilder = struct {
    ctx: *Context,
    storage: CommandGraphStorage,
    qmd_stride: usize,
    total_count: usize,
    index: usize = 0,
    param_cursor: usize = 0,
    pb_words: [*]u32,
    pb_cap_words: usize,
    pb_len: usize = 0,
    step_val: u64 = 0,
    in_singleton_chain: bool = false,
    wave_remaining: usize = 0,
    wave_width: usize = 0,
    wave_is_last: bool = false,
    wave_next_singleton: bool = false,
    uses_local_memory: bool = false,

    pub fn nextParamOffset(self: *const WavefrontGraphBuilder) usize {
        return self.param_cursor;
    }

    pub fn beginWave(
        self: *WavefrontGraphBuilder,
        width: usize,
        is_last_wave: bool,
        next_wave_is_singleton: bool,
    ) Error!void {
        if (width == 0 or self.wave_remaining != 0) {
            return self.ctx.device.fail("invalid wavefront state", 0, 0, error.InvalidLaunchDimensions);
        }
        if (width > self.total_count - self.index) {
            return self.ctx.device.fail("wavefront dispatch overflow", 0, 0, error.OutOfMemory);
        }
        if (width >= 2 and self.in_singleton_chain) {
            return self.ctx.device.fail("unterminated singleton chain", 0, 0, error.InvalidLaunchDimensions);
        }
        self.wave_width = width;
        self.wave_remaining = width;
        self.wave_is_last = is_last_wave;
        self.wave_next_singleton = !is_last_wave and next_wave_is_singleton;
        if (width >= 2 and is_last_wave) {
            self.step_val += width;
        }
    }

    pub fn push(self: *WavefrontGraphBuilder, dispatch: GraphDispatch) Error!void {
        if (self.wave_remaining == 0 or self.index >= self.total_count) {
            return self.ctx.device.fail("wavefront builder overflow", 0, 0, error.OutOfMemory);
        }
        const total_shared = try self.ctx.validateGraphDispatch(dispatch);
        const p_stride = std.mem.alignForward(usize, dispatch.program.bank0_len, qmd.param_slice_align);
        const next_param = std.math.add(usize, self.param_cursor, p_stride) catch {
            return self.ctx.device.fail("wavefront param size overflow", 0, 0, error.OutOfMemory);
        };
        if (next_param > self.storage.param_cpu.len) {
            return self.ctx.device.fail("wavefront param storage exceeded", 0, 0, error.OutOfMemory);
        }
        if ((self.storage.param_gpu_address + next_param) >> 40 != 0) {
            return self.ctx.device.fail("wavefront params exceed 40-bit control VA", 0, 0, error.InvalidAllocation);
        }

        const q_idx = self.index;
        const q_off = q_idx * self.qmd_stride;
        const q_va = self.storage.qmd_gpu_address + q_off;

        var next_va: ?u64 = null;
        var tail_release_va: ?u64 = null;
        var tail_reduction_add = false;
        var tail_const_val: u64 = 0;
        var tail_sysmembar = false;
        var emit_pcas = false;
        var emit_wfi = false;
        var emit_acq = false;
        var acq_val: u64 = 0;

        if (self.wave_width == 1) {
            if (!self.wave_is_last and self.wave_next_singleton) {
                next_va = self.storage.qmd_gpu_address + (q_idx + 1) * self.qmd_stride;
                emit_pcas = !self.in_singleton_chain;
                self.in_singleton_chain = true;
            } else if (self.wave_is_last) {
                self.step_val += 1;
                tail_release_va = self.storage.scratch_gpu_address;
                tail_const_val = self.step_val;
                tail_sysmembar = true;
                emit_pcas = !self.in_singleton_chain;
                emit_acq = true;
                acq_val = self.step_val;
                self.in_singleton_chain = false;
            } else if (self.in_singleton_chain) {
                self.step_val += 1;
                tail_release_va = self.storage.scratch_gpu_address;
                tail_const_val = self.step_val;
                emit_acq = true;
                acq_val = self.step_val;
                self.in_singleton_chain = false;
            } else {
                emit_pcas = true;
                emit_wfi = true;
            }
        } else {
            emit_pcas = true;
            if (self.wave_is_last) {
                tail_release_va = self.storage.scratch_gpu_address;
                tail_reduction_add = true;
                tail_sysmembar = true;
                if (self.wave_remaining == 1) {
                    emit_acq = true;
                    acq_val = self.step_val;
                }
            } else if (self.wave_remaining == 1) {
                emit_wfi = true;
            }
        }

        const is_parallel_wave = self.wave_width >= 2;
        const emit_wave_inv = is_parallel_wave and self.wave_remaining == self.wave_width;

        try self.ctx.writeBakedQmdNode(
            dispatch,
            total_shared,
            self.storage.qmd_cpu[q_off..][0..self.qmd_stride],
            self.storage.param_cpu[self.param_cursor..],
            self.storage.param_gpu_address + self.param_cursor,
            next_va,
            tail_release_va,
            tail_reduction_add,
            tail_const_val,
            tail_sysmembar,
            !is_parallel_wave,
            false,
        );

        if (emit_wave_inv) {
            const inv = abi.invalidateShaderCachesWords(abi.nvc9c0_invalidate_shader_caches_data);
            if (!appendPushbufWords(self.pb_words, self.pb_cap_words, &self.pb_len, &inv)) {
                return self.ctx.device.fail("wavefront pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
            }
        }
        if (emit_pcas) {
            const pcas = abi.qmdPcasWords(q_va);
            if (!appendPushbufWords(self.pb_words, self.pb_cap_words, &self.pb_len, &pcas)) {
                return self.ctx.device.fail("wavefront pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
            }
        }
        if (emit_wfi) {
            const wfi = abi.computeWaitForIdleWords();
            if (!appendPushbufWords(self.pb_words, self.pb_cap_words, &self.pb_len, &wfi)) {
                return self.ctx.device.fail("wavefront pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
            }
        }
        if (emit_acq) {
            const acq = abi.gpfifoAcquire64Words(self.storage.scratch_gpu_address, acq_val);
            if (!appendPushbufWords(self.pb_words, self.pb_cap_words, &self.pb_len, &acq)) {
                return self.ctx.device.fail("wavefront pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
            }
        }

        if (dispatch.program.local_memory_per_thread != 0) self.uses_local_memory = true;
        self.param_cursor = next_param;
        self.index += 1;
        self.wave_remaining -= 1;
    }

    pub fn finish(self: *WavefrontGraphBuilder) Error!CommandGraph {
        std.debug.assert(self.index == self.total_count);
        std.debug.assert(self.wave_remaining == 0);
        std.debug.assert(!self.in_singleton_chain);
        const pb_words_u21 = std.math.cast(u21, self.pb_len) orelse {
            return self.ctx.device.fail("wavefront pushbuffer exceeds GPFIFO word limit", 0, 0, error.OutOfMemory);
        };
        if (self.total_count != 0) {
            flushDeviceWrites(self.storage.qmd_cpu[0 .. self.total_count * self.qmd_stride]);
            flushDeviceWrites(self.storage.param_cpu[0..self.param_cursor]);
        }
        flushDeviceWrites(self.storage.pushbuf_cpu[0 .. self.pb_len * @sizeOf(u32)]);
        self.storage.done_cpu.* = 0;
        self.storage.scratch_cpu.?.* = 0;
        linux.sfence();
        _ = self.storage.scratch_cpu.?.*;
        linux.lfence();
        return .{
            .mode = .indirect_gpfifo,
            .param_cpu = self.storage.param_cpu[0..self.param_cursor],
            .param_bytes_used = self.param_cursor,
            .pushbuf_gpu_address = self.storage.pushbuf_gpu_address,
            .pushbuf_words = pb_words_u21,
            .done_gpu_address = self.storage.done_gpu_address,
            .done_cpu = self.storage.done_cpu,
            .submitted_replays = 0,
            .last_stream = .compute_0,
            .last_stream_seq = 0,
            .uses_local_memory = self.uses_local_memory,
            .compute_count = @intCast(self.total_count),
            .op_count = @intCast(self.total_count),
            .context_id = self.ctx.device.id,
        };
    }
};

fn appendPushbufWords(dst: [*]u32, cap: usize, len: *usize, src: []const u32) bool {
    if (len.* + src.len > cap) return false;
    @memcpy(dst[len.*..][0..src.len], src);
    len.* += src.len;
    return true;
}

pub const GraphFillU32 = struct {
    dst_gpu_address: u64,
    word_count: usize,
    pattern: u32,
};

pub const GraphCopy = struct {
    dst_gpu_address: u64,
    src_gpu_address: u64,
    byte_len: usize,
};

pub const GraphOp = union(enum) {
    compute: GraphDispatch,
    fill_u32: GraphFillU32,
    copy: GraphCopy,
    wait_event: *const Event,
};

pub const CommandGraphStorage = struct {
    qmd_cpu: []u8,
    qmd_gpu_address: u64,
    param_cpu: []u8,
    param_gpu_address: u64,
    pushbuf_cpu: []u8 = &.{},
    pushbuf_gpu_address: u64 = 0,
    done_cpu: *volatile u64,
    done_gpu_address: u64,
    scratch_cpu: ?*volatile u64 = null,
    scratch_gpu_address: u64 = 0,
    dispatch_param_offsets: ?[]usize = null,
};

pub const CommandGraphMode = enum {
    empty,
    qmd_chain,
    indirect_gpfifo,
};

pub const CommandGraph = struct {
    mode: CommandGraphMode = .empty,
    qmd_chain: BakedQmdChain = .{},
    param_cpu: []u8 = &.{},
    param_bytes_used: usize = 0,
    pushbuf_gpu_address: u64 = 0,
    pushbuf_words: u21 = 0,
    done_gpu_address: u64 = 0,
    done_cpu: ?*volatile u64 = null,
    submitted_replays: u64 = 0,
    last_stream: StreamId = .compute_0,
    last_stream_seq: u64 = 0,
    uses_local_memory: bool = false,
    compute_count: u32 = 0,
    op_count: u32 = 0,
    context_id: u64 = 0,

    pub fn isValid(self: *const CommandGraph) bool {
        return self.context_id != 0;
    }

    pub fn isIdle(self: *const CommandGraph) bool {
        return switch (self.mode) {
            .empty => true,
            .qmd_chain => self.qmd_chain.isIdle(),
            .indirect_gpfifo => blk: {
                if (self.submitted_replays == 0) break :blk true;
                const done = self.done_cpu orelse break :blk true;
                break :blk done.* >= self.submitted_replays;
            },
        };
    }

    pub fn paramSlice(self: *CommandGraph) []u8 {
        return switch (self.mode) {
            .empty => &.{},
            .qmd_chain => self.qmd_chain.paramSlice(),
            .indirect_gpfifo => self.param_cpu[0..self.param_bytes_used],
        };
    }
};

pub const Event = struct {
    slot_index: u32 = 0,
    target_value: u64 = 0,
    stream: StreamId = .compute_0,
    recorded: bool = false,
    valid: bool = false,
    context_id: u64 = 0,

    pub fn isValid(self: *const Event) bool {
        return self.valid;
    }

    pub fn query(self: *const Event, ctx: *Context) Error!bool {
        if (!self.valid or self.context_id != ctx.device.id) {
            return ctx.device.fail("invalid event", 0, 0, error.InvalidAllocation);
        }
        if (ctx.poisoned) return ctx.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (ctx.checkAllNotifiers()) |bad| return ctx.quarantineAndDecode(bad, false);
        if (!self.recorded) return true;
        return ctx.semsurf.readValue(self.slot_index) >= self.target_value;
    }

    pub fn wait(self: *const Event, ctx: *Context, options: WaitOptions) Error!void {
        if (!self.valid or self.context_id != ctx.device.id) {
            return ctx.device.fail("invalid event", 0, 0, error.InvalidAllocation);
        }
        if (!self.recorded) return;
        try ctx.waitSlot(self.stream, self.slot_index, self.target_value, options);
    }

    pub fn timestampNs(self: *const Event, ctx: *const Context) u64 {
        if (!self.valid or !self.recorded or self.context_id != ctx.device.id) return 0;
        return ctx.semsurf.readTimestampNs(self.slot_index);
    }

    pub fn elapsedGpuNs(start: *const Event, end: *const Event, ctx: *const Context) u64 {
        const t0 = start.timestampNs(ctx);
        const t1 = end.timestampNs(ctx);
        return t1 -| t0;
    }
};

pub const FaultSyndrome = struct {
    valid: bool = false,
    rc_error_class: abi.RcErrorClass = .none,
    rc_error_code: u32 = 0,
    fault_va: u64 = 0,
    access_kind: FaultAccessKind = .unknown,
    uvm_fault_type: u8 = 0,
    uvm_fatal_reason: u8 = 0,
    engine_id: u32 = 0,
    mmu_client_id: u16 = 0,
    mmu_client_type: u8 = 0,
    channel_handle: abi.NvHandle = 0,
    stream_index: u8 = 0,
    shader_pc: u64 = 0,
    fault_gpu_timestamp_ns: u64 = 0,
    last_completed_sequences: [max_streams]u64 = @splat(0),
    active_stream_mask: u16 = 0,
};

pub const Buffer = struct {
    mem: device_mod.PhysicalMemory = .{},
    cpu: device_mod.CpuMapping = .{},
    gpu: device_mod.GpuMapping = .{},
    gpu_address: u64 = 0,
    byte_size: usize = 0,
    va_domain: va.VaDomain = .data_49bit,
    context_id: u64 = 0,

    pub fn bytes(self: *const Buffer) []u8 {
        return self.cpu.bytes();
    }

    pub fn isValid(self: *const Buffer) bool {
        return self.mem.isValid();
    }

    pub fn isCpuMapped(self: *const Buffer) bool {
        return self.cpu.isMapped();
    }

    pub fn kind(self: *const Buffer) device_mod.MemoryKind {
        return self.mem.kind;
    }
};

pub const Program = struct {
    context_id: u64 = 0,
    code: Buffer = .{},
    global_init: Buffer = .{},
    global_bss: Buffer = .{},
    constant_banks: [cubin.max_constant_banks]?Buffer = @splat(null),
    bank0_template: [abi.param_slot_bytes]u8 = @splat(0),
    bank0_len: u16 = 0,
    base_qmd: qmd.Qmd = .{},
    registers: u32 = 0,
    barriers: u8 = 0,
    static_shared_bytes: u32 = 0,
    local_memory_per_thread: u32 = 0,
    constant_bytes: u32 = 0,
    parameter_offset: u16 = 0,
    parameter_size: u16 = 0,
    parameter_count: u32 = 0,
    parameters: [cubin.max_parameters]cubin.Parameter = @splat(.{}),
    max_threads: u32 = 0,
    has_extra_constants: bool = false,
};

pub const StreamState = struct {
    active: bool = false,
    is_copy: bool = false,
    engine_type: u32 = abi.nv2080_engine_type_graphics,
    timeline_slot: u32 = 0,
    channel: device_mod.Channel = .{},
    queue_buffer: Buffer = .{},
    userd_mem: device_mod.PhysicalMemory = .{},
    userd_cpu: device_mod.CpuMapping = .{},
    notifier_mem: device_mod.PhysicalMemory = .{},
    notifier_cpu: device_mod.CpuMapping = .{},
    rc_event_handle: abi.NvHandle = 0,
    cached_completed: u64 = 0,
    last_seq_put: u32 = 0,
    icache_epoch: u64 = 0,
    const_epoch: u64 = 0,
    applied_lmem_generation: u64 = 0,
    compute_tail: bool = false,
    uvm_channel_base: u64 = 0,

    pub fn notifierPtr(self: *const StreamState) *volatile abi.NvNotification {
        return @ptrCast(@alignCast(self.notifier_cpu.mapping.ptr));
    }

    pub fn userdPtr(self: *const StreamState) *volatile abi.AmpereAControlGpFifo {
        return @ptrCast(@alignCast(self.userd_cpu.mapping.ptr));
    }
};

pub const Context = struct {
    device: device_mod.Device = .{},
    info: DeviceInfo = .{},
    vaspace: device_mod.Vaspace = .{},
    group: device_mod.ChannelGroup = .{},
    copy_group: device_mod.ChannelGroup = .{},
    wake_group: device_mod.ChannelGroup = .{},
    streams: [max_streams]StreamState = @splat(.{}),
    wake_stream: StreamState = .{},
    has_async_copy_stream: bool = false,
    has_wake_stream: bool = false,
    semsurf: device_mod.SemaphoreSurface = .{},
    semsurf_va: u64 = 0,
    wait_event: device_mod.OsEvent = .{},
    uvm_fault_tracker: device_mod.UvmFaultTracker = .{},
    event_slot_mask: u128 = 0,
    event_slot_values: [abi.max_semaphore_slots]u64 = @splat(0),
    stream_slot_sequences: [max_streams]u64 = @splat(0),
    control_va: va.FixedVaAllocator(128) = .{},
    data_va: va.FixedVaAllocator(512) = .{},
    upload_staging: Buffer = .{},
    local_memory: Buffer = .{},
    local_memory_per_tpc_bytes: u64 = 0,
    local_memory_generation: u64 = 0,
    default_stack_bytes: u32 = abi.default_call_stack_bytes,
    code_epoch: u64 = 1,
    const_epoch: u64 = 1,
    timeout_ns: u64 = abi.default_timeout_ns,
    poisoned: bool = false,
    last_fault: FaultSyndrome = .{},

    pub fn init(options: InitOptions) Error!Context {
        var detail: ErrorDetail = .{};
        return initDiagnosed(options, &detail);
    }

    pub fn initDiagnosed(options: InitOptions, detail: *ErrorDetail) Error!Context {
        detail.* = .{};
        if (comptime !linux.supported) return error.UnsupportedPlatform;

        var ctx = Context{
            .timeout_ns = options.timeout_ns,
        };
        ctx.control_va = va.FixedVaAllocator(128).initControl() catch unreachable;
        ctx.data_va = va.FixedVaAllocator(512).initData() catch unreachable;
        errdefer {
            detail.* = ctx.device.last_error;
            ctx.deinit();
        }

        ctx.device = try device_mod.Device.initDiagnosed(options, detail);
        ctx.info = ctx.device.info;
        ctx.vaspace = try ctx.device.createVaspace();
        ctx.group = try ctx.device.createChannelGroup(&ctx.vaspace, abi.nv2080_engine_type_graphics);

        ctx.semsurf_va = try ctx.allocVa(.control_40bit, abi.semaphore_surface_size, abi.page_size_4k);
        ctx.semsurf = try ctx.device.createSemaphoreSurface(ctx.semsurf_va, abi.semaphore_surface_size);
        ctx.wait_event = try ctx.device.createOsEvent();
        ctx.uvm_fault_tracker = ctx.device.createUvmFaultTracker() catch blk: {
            ctx.device.last_error = .{};
            break :blk .{};
        };

        for (0..max_streams) |i| {
            ctx.event_slot_mask |= (@as(u128, 1) << @intCast(i));
        }

        try ctx.initStreamSlot(.compute_0, false, abi.nv2080_engine_type_graphics, &ctx.group);
        try ctx.group.schedule(&ctx.device);

        const compute_init = abi.computeInitWords(
            ctx.device.info.compute_class,
            ctx.device.info.copy_class,
            abi.local_memory_window,
            abi.shared_memory_window,
        );
        try ctx.pushRawWords(&ctx.streams[0], &compute_init, false);

        var async_ce_selected: ?u32 = null;
        if (ctx.device.selectAsyncCopyEngine()) |async_ce| {
            async_ce_selected = async_ce;
            ctx.copy_group = try ctx.device.createChannelGroup(&ctx.vaspace, async_ce);
            try ctx.initStreamSlot(.copy, true, async_ce, &ctx.copy_group);
            try ctx.copy_group.schedule(&ctx.device);
            const copy_init = abi.copyInitWords(ctx.device.info.copy_class);
            try ctx.pushRawWords(&ctx.streams[copy_stream_index], &copy_init, false);
            ctx.has_async_copy_stream = true;
        }

        if (ctx.device.selectWakeEngine(async_ce_selected)) |wake_ce| {
            ctx.wake_group = try ctx.device.createChannelGroup(&ctx.vaspace, wake_ce);
            try ctx.initStreamStateAt(&ctx.wake_stream, max_streams, true, wake_ce, &ctx.wake_group);
            try ctx.wake_group.schedule(&ctx.device);
            ctx.has_wake_stream = true;
        }

        ctx.upload_staging = try ctx.allocSystem(upload_staging_bytes);
        return ctx;
    }

    pub fn deinit(self: *Context) void {
        if (self.wake_stream.active) {
            self.deinitStreamState(&self.wake_stream);
            self.has_wake_stream = false;
        }
        for (&self.streams) |*st| {
            if (!st.active) continue;
            self.deinitStreamState(st);
        }
        if (self.local_memory.isValid()) {
            self.freeInternal(&self.local_memory);
        }
        if (self.upload_staging.isValid()) {
            self.freeInternal(&self.upload_staging);
        }
        self.wake_group.deinit(&self.device);
        self.copy_group.deinit(&self.device);
        self.group.deinit(&self.device);
        if (self.semsurf.isValid()) {
            if (!self.poisoned) {
                self.semsurf.deinit(&self.device);
            } else {
                self.semsurf.cpu.deinit();
                self.semsurf = .{};
            }
        }
        if (self.semsurf_va != 0) {
            self.freeVa(.control_40bit, self.semsurf_va, abi.semaphore_surface_size);
            self.semsurf_va = 0;
        }
        self.wait_event.deinit(&self.device);
        self.uvm_fault_tracker.deinit();
        self.vaspace.deinit(&self.device);
        self.device.deinit();
        self.* = .{};
    }

    pub fn deviceInfo(self: *const Context) DeviceInfo {
        return self.device.deviceInfo();
    }

    pub fn lastError(self: *const Context) ErrorDetail {
        return self.device.lastError();
    }

    pub fn lastFault(self: *const Context) FaultSyndrome {
        return self.last_fault;
    }

    pub fn eventDescriptor(self: *const Context) linux.Descriptor {
        return self.wait_event.descriptor();
    }

    pub fn semaphoreSurfaceInfo(self: *const Context) SemaphoreSurfaceInfo {
        return self.semsurf.info(&self.device);
    }

    pub fn streamTimelineSlot(self: *const Context, stream: StreamId) u32 {
        return self.streams[self.resolveStreamIndex(stream)].timeline_slot;
    }

    pub fn readPtimerNs(self: *const Context) u64 {
        return self.device.readPtimerNs();
    }

    pub fn correlateClock(self: *const Context) Error!ClockCorrelation {
        return self.device.correlateClock();
    }

    pub fn memoryInfo(self: *Context) Error!MemoryInfo {
        return self.device.memoryInfo();
    }

    pub fn telemetry(self: *Context) Error!Telemetry {
        return self.device.telemetry();
    }

    pub fn hasAsyncCopyStream(self: *const Context) bool {
        return self.has_async_copy_stream;
    }

    pub fn setStackSize(self: *Context, bytes: u32) void {
        self.default_stack_bytes = @min(bytes, cubin.max_local_memory_per_thread);
    }

    pub fn stackSize(self: *const Context) u32 {
        return self.default_stack_bytes;
    }

    pub fn ringSequence(self: *const Context) u64 {
        return self.streams[0].channel.ring.sequence;
    }

    pub fn ringSlot(self: *const Context) u32 {
        return self.streams[0].channel.ring.currentSlot();
    }

    pub fn streamSequence(self: *const Context, stream: StreamId) u64 {
        return self.streams[self.resolveStreamIndex(stream)].channel.ring.sequence;
    }

    pub fn streamCompletedSequence(self: *const Context, stream: StreamId) u64 {
        const st = &self.streams[self.resolveStreamIndex(stream)];
        if (!st.active) return 0;
        return self.semsurf.readValue(st.timeline_slot);
    }

    pub fn streamTimestampNs(self: *const Context, stream: StreamId) u64 {
        const st = &self.streams[self.resolveStreamIndex(stream)];
        if (!st.active) return 0;
        return self.semsurf.readTimestampNs(st.timeline_slot);
    }

    pub fn createComputeStream(self: *Context) Error!StreamId {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        var slot: usize = 1;
        while (slot < max_compute_streams) : (slot += 1) {
            if (!self.streams[slot].active) {
                const sid: StreamId = @fromBackingInt(@intCast(slot));
                try self.initStreamSlot(sid, false, abi.nv2080_engine_type_graphics, &self.group);
                errdefer self.deinitStreamState(&self.streams[slot]);
                try self.group.schedule(&self.device);
                const compute_init = abi.computeInitWords(
                    self.device.info.compute_class,
                    self.device.info.copy_class,
                    abi.local_memory_window,
                    abi.shared_memory_window,
                );
                try self.pushRawWords(&self.streams[slot], &compute_init, false);
                return sid;
            }
        }
        return self.device.fail("compute stream pool exhausted", 0, 0, error.OutOfMemory);
    }

    pub fn destroyComputeStream(self: *Context, stream: StreamId) void {
        const idx = stream.index();
        if (idx == 0 or idx >= max_compute_streams) return;
        const st = &self.streams[idx];
        if (!st.active) return;
        if (!self.poisoned and st.channel.ring.sequence > 0) {
            self.waitStream(stream, st.channel.ring.sequence, .{}) catch {};
        }
        self.deinitStreamState(st);
    }

    pub fn allocEvent(self: *Context) Error!Event {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        const total = self.semsurf.slotCount();
        var i: usize = max_streams;
        while (i < total and i < abi.max_semaphore_slots) : (i += 1) {
            const bit: u128 = @as(u128, 1) << @intCast(i);
            if ((self.event_slot_mask & bit) != 0) continue;
            const observed = self.semsurf.readValue(@intCast(i));
            if (observed < self.event_slot_values[i]) continue;
            self.event_slot_mask |= bit;
            self.event_slot_values[i] = @max(self.event_slot_values[i], observed);
            return .{
                .slot_index = @intCast(i),
                .target_value = self.event_slot_values[i],
                .stream = .compute_0,
                .recorded = false,
                .valid = true,
                .context_id = self.device.id,
            };
        }
        return self.device.fail("event semaphore slots exhausted", 0, 0, error.OutOfMemory);
    }

    pub fn freeEvent(self: *Context, event: *Event) void {
        if (!event.valid) return;
        std.debug.assert(event.context_id == self.device.id);
        std.debug.assert(event.slot_index >= max_streams and event.slot_index < abi.max_semaphore_slots);
        self.event_slot_mask &= ~(@as(u128, 1) << @intCast(event.slot_index));
        event.* = .{};
    }

    pub fn recordEvent(self: *Context, stream: StreamId, event: *Event) Error!u64 {
        return self.recordEventWithOptions(stream, event, .{});
    }

    pub fn recordEventWithOptions(
        self: *Context,
        stream: StreamId,
        event: *Event,
        options: SubmitOptions,
    ) Error!u64 {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (!event.valid or event.context_id != self.device.id) {
            return self.device.fail("invalid event", 0, 0, error.InvalidAllocation);
        }
        const st = try self.requireStream(stream);
        const next_val = self.event_slot_values[event.slot_index] + 1;

        const ev_va = self.semsurf.slotGpuAddress(event.slot_index);
        var words: [8]u32 = undefined;
        const rel = abi.gpfifoRelease64Words(ev_va, next_val, true);
        @memcpy(words[0..6], &rel);
        var len: usize = 6;
        if (options.notify) {
            const intr = abi.gpfifoNonStallInterruptWords();
            @memcpy(words[len..][0..2], &intr);
            len += 2;
        }
        try self.pushRawWords(st, words[0..len], false);
        self.event_slot_values[event.slot_index] = next_val;
        event.target_value = next_val;
        event.stream = stream;
        event.recorded = true;
        return next_val;
    }

    pub fn waitEvent(self: *Context, waiting_stream: StreamId, event: *const Event) Error!void {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (!event.valid or event.context_id != self.device.id) {
            return self.device.fail("invalid event", 0, 0, error.InvalidAllocation);
        }
        if (!event.recorded) return;
        const st = try self.requireStream(waiting_stream);
        const ev_va = self.semsurf.slotGpuAddress(event.slot_index);
        const acq = abi.gpfifoAcquire64Words(ev_va, event.target_value);
        try self.pushRawWords(st, &acq, false);
    }

    pub fn waitStreamOnGpu(
        self: *Context,
        waiting_stream: StreamId,
        target_stream: StreamId,
        target_seq: u64,
    ) Error!void {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (target_seq == 0) return;
        const wait_st = try self.requireStream(waiting_stream);
        const target_st = try self.requireStream(target_stream);
        const target_va = self.semsurf.slotGpuAddress(target_st.timeline_slot);
        const acq = abi.gpfifoAcquire64Words(target_va, target_seq);
        try self.pushRawWords(wait_st, &acq, false);
    }

    pub fn alloc(self: *Context, byte_size: usize) Error!Buffer {
        return self.allocBar1(byte_size);
    }

    pub fn allocDeviceLocal(self: *Context, byte_size: usize) Error!Buffer {
        return self.allocWithOptions(byte_size, .data_49bit, .{ .kind = .device_local }, false);
    }

    pub fn allocSystem(self: *Context, byte_size: usize) Error!Buffer {
        return self.allocWithOptions(byte_size, .data_49bit, .{ .kind = .system_cached_snooped }, true);
    }

    pub fn allocControl(self: *Context, byte_size: usize) Error!Buffer {
        return self.allocWithOptions(byte_size, .control_40bit, .{ .kind = .system_cached_snooped }, true);
    }

    pub fn allocControlPreferredBar1(self: *Context, byte_size: usize) Error!Buffer {
        return self.allocWithOptions(byte_size, .control_40bit, .{ .kind = .bar1_vram, .contiguous = false }, true) catch |err| {
            if (err != error.OutOfMemory) return err;
            self.device.last_error = .{};
            return self.allocWithOptions(byte_size, .control_40bit, .{ .kind = .system_cached_snooped, .contiguous = false }, true);
        };
    }

    pub fn qmdSlotStride(self: *const Context) usize {
        return self.device.arch_spec.qmd_version.slotStride();
    }

    pub fn allocBar1(self: *Context, byte_size: usize) Error!Buffer {
        return self.allocWithOptions(byte_size, .data_49bit, .{ .kind = .bar1_vram }, true);
    }

    pub fn allocWithOptions(
        self: *Context,
        byte_size: usize,
        domain: va.VaDomain,
        options: device_mod.MemoryOptions,
        map_cpu: bool,
    ) Error!Buffer {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (byte_size == 0) return self.device.fail("zero allocation", 0, 0, error.InvalidAllocation);
        if (map_cpu and options.kind == .device_local) {
            return self.device.fail("device_local memory cannot be CPU-mapped", 0, 0, error.InvalidAllocation);
        }

        var mem = try self.device.allocMemoryWithOptions(byte_size, options);
        errdefer mem.deinit(&self.device);

        const gpu_address = try self.allocVa(domain, mem.mapped_size, mem.page_size);
        errdefer self.freeVa(domain, gpu_address, mem.mapped_size);

        var gpu = try self.device.mapGpu(&mem, gpu_address);
        errdefer gpu.deinit(&self.device);

        var cpu: device_mod.CpuMapping = .{};
        if (map_cpu) {
            cpu = try self.device.mapCpu(&mem);
            @memset(cpu.mapping, 0);
            if (options.kind == .bar1_vram) {
                flushDeviceWrites(cpu.mapping);
            }
        }

        return .{
            .mem = mem,
            .cpu = cpu,
            .gpu = gpu,
            .gpu_address = gpu_address,
            .byte_size = byte_size,
            .va_domain = domain,
            .context_id = self.device.id,
        };
    }

    pub fn free(self: *Context, buffer: *Buffer) void {
        if (!buffer.isValid()) return;
        std.debug.assert(buffer.context_id == self.device.id);
        for (&self.streams) |*st| {
            if (st.active) std.debug.assert(buffer.mem.handle != st.queue_buffer.mem.handle);
        }
        if (self.has_wake_stream) {
            std.debug.assert(buffer.mem.handle != self.wake_stream.queue_buffer.mem.handle);
        }
        if (self.local_memory.isValid()) {
            std.debug.assert(buffer.mem.handle != self.local_memory.mem.handle);
        }
        std.debug.assert(buffer.mem.handle != self.upload_staging.mem.handle);
        self.freeInternal(buffer);
    }

    fn freeInternal(self: *Context, buffer: *Buffer) void {
        const domain = buffer.va_domain;
        const addr = buffer.gpu_address;
        const mapped_size = buffer.mem.mapped_size;
        if (!self.poisoned) {
            buffer.gpu.deinit(&self.device);
            buffer.mem.deinit(&self.device);
        } else {
            buffer.gpu = .{};
            buffer.mem = .{};
        }
        buffer.cpu.deinit();
        if (addr != 0 and mapped_size != 0) {
            self.freeVa(domain, addr, mapped_size);
        }
        buffer.* = .{};
    }

    pub fn loadProgram(self: *Context, image: *const cubin.KernelImage) Error!Program {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (image.sm_version != self.device.info.sm_version) {
            return self.device.fail("cubin architecture mismatch", image.sm_version, 0, error.UnsupportedArchitecture);
        }
        const bank0_bytes = image.constant_banks[0] orelse {
            return self.device.fail("missing constant bank 0", 0, 0, error.InvalidProgram);
        };
        if (image.code.len == 0 or
            image.registers == 0 or image.registers > 255 or
            image.barriers > 16 or
            image.code_section_count > cubin.max_code_sections or
            image.reloc_section_count > cubin.max_reloc_sections or
            image.parameter_count > cubin.max_parameters or
            bank0_bytes.len < cubin.parameter_base_offset or bank0_bytes.len > abi.param_slot_bytes or
            image.parameter_offset > bank0_bytes.len or
            image.parameter_size > bank0_bytes.len - image.parameter_offset)
        {
            return self.device.fail("invalid program image", 0, 0, error.InvalidProgram);
        }
        const total_code_len: usize = if (image.total_code_bytes != 0) image.total_code_bytes else image.code.len;
        for (image.code_sections[0..image.code_section_count]) |cs| {
            if (cs.packed_offset > total_code_len or cs.bytes.len > total_code_len - cs.packed_offset) {
                return self.device.fail("invalid code section layout", cs.section_index, 0, error.InvalidProgram);
            }
        }
        if (image.static_shared_bytes > self.device.info.dynamicSharedMemoryLimit()) {
            return self.device.fail("static shared memory exceeded", image.static_shared_bytes, 0, error.SharedMemoryExceeded);
        }

        const local_per_thread = image.requiredLocalMemoryPerThread(self.default_stack_bytes) catch {
            return self.device.fail("local memory size exceeded", image.local_memory_bytes, 0, error.UnsupportedLocalMemory);
        };
        if (local_per_thread != 0) {
            try self.ensureLocalMemory(local_per_thread);
        }

        const code_aligned = linux.pageAlign(total_code_len) orelse {
            return self.device.fail("code size overflow", 0, 0, error.InvalidProgram);
        };
        const code_alloc_bytes = std.math.add(usize, code_aligned, 0x1000) catch {
            return self.device.fail("code padding overflow", 0, 0, error.InvalidProgram);
        };

        var code_buf = try self.allocDeviceLocal(code_alloc_bytes);
        errdefer self.free(&code_buf);
        try self.fillU32(&code_buf, 0);

        var global_init_buf: Buffer = .{};
        errdefer if (global_init_buf.isValid()) self.free(&global_init_buf);
        if (image.global_init) |gi| {
            if (gi.len != 0) {
                global_init_buf = try self.allocDeviceLocal(gi.len);
            }
        }

        var global_bss_buf: Buffer = .{};
        errdefer if (global_bss_buf.isValid()) self.free(&global_bss_buf);
        if (image.global_bss_bytes != 0) {
            const bss_alloc = std.mem.alignForward(usize, image.global_bss_bytes, 4);
            global_bss_buf = try self.allocDeviceLocal(bss_alloc);
            try self.fillU32(&global_bss_buf, 0);
        }

        var constant_buffers: [cubin.max_constant_banks]?Buffer = @splat(null);
        errdefer for (&constant_buffers) |*maybe_buf| {
            if (maybe_buf.*) |*buf| self.free(buf);
        };

        var addrs = cubin.SectionAddresses{
            .code_base = code_buf.gpu_address,
            .global_init_base = global_init_buf.gpu_address,
            .global_bss_base = global_bss_buf.gpu_address,
        };

        var has_extra_constants = false;
        var total_constant_bytes: u32 = @intCast(bank0_bytes.len);
        for (image.constant_banks[1..], 1..) |maybe_bank, bank_index| {
            const src = maybe_bank orelse continue;
            if (src.len == 0) continue;
            if (src.len > 0x1_0000) {
                return self.device.fail("constant bank size exceeded", @intCast(bank_index), 0, error.InvalidProgram);
            }
            const buf = try self.allocDeviceLocal(src.len);
            constant_buffers[bank_index] = buf;
            addrs.constant_bases[bank_index] = buf.gpu_address;
            total_constant_bytes +|= @intCast(src.len);
            has_extra_constants = true;
        }

        if (image.code_section_count > 0) {
            for (image.code_sections[0..image.code_section_count]) |cs| {
                try self.uploadRelocatedSection(image, cs.section_index, cs.bytes, &code_buf, cs.packed_offset, addrs);
            }
        } else {
            try self.copyFromHost(&code_buf, 0, image.code);
        }

        if (image.global_init) |gi| {
            if (gi.len != 0) {
                const sec_idx = image.global_init_section orelse 0;
                try self.uploadRelocatedSection(image, sec_idx, gi, &global_init_buf, 0, addrs);
            }
        }

        for (image.constant_banks[1..], 1..) |maybe_bank, bank_index| {
            const src = maybe_bank orelse continue;
            if (src.len == 0) continue;
            const buf = &constant_buffers[bank_index].?;
            if (image.constant_section_indices[bank_index]) |sec_idx| {
                try self.uploadRelocatedSection(image, sec_idx, src, buf, 0, addrs);
            } else {
                try self.copyFromHost(buf, 0, src);
            }
        }

        var bank0_template: [abi.param_slot_bytes]u8 = @splat(0);
        @memcpy(bank0_template[0..bank0_bytes.len], bank0_bytes);
        if (image.constant_section_indices[0]) |sec0| {
            if (image.hasRelocationsForSection(sec0)) {
                image.applySectionRelocations(sec0, bank0_bytes, 0, bank0_template[0..bank0_bytes.len], addrs) catch {
                    return self.device.fail("apply constant bank 0 relocations", 0, 0, error.InvalidProgram);
                };
            }
        }
        const init_sp: u32 = if (local_per_thread != 0) local_per_thread else abi.initial_stack_pointer;
        std.mem.writeInt(u64, bank0_template[0x18..0x20], abi.shared_memory_window, .little);
        std.mem.writeInt(u64, bank0_template[0x20..0x28], abi.local_memory_window, .little);
        std.mem.writeInt(u32, bank0_template[0x28..0x2c], init_sp, .little);

        var base_qmd = qmd.Qmd.initBase(
            self.device.arch_spec.qmd_version,
            self.device.arch_spec.max_shared_memory_bytes,
            code_buf.gpu_address,
            total_code_len,
            image.registers,
            image.barriers,
            image.static_shared_bytes,
            0,
            self.device.arch_spec.sass_version,
        ) catch return self.device.fail("build QMD", 0, 0, error.InvalidProgram);

        if (local_per_thread != 0) {
            base_qmd.setLocalMemory(local_per_thread, 0) catch {
                return self.device.fail("configure QMD local memory", local_per_thread, 0, error.UnsupportedLocalMemory);
            };
        }

        for (image.constant_banks[1..], 1..) |maybe_bank, bank_index| {
            const src = maybe_bank orelse continue;
            const buf = constant_buffers[bank_index] orelse continue;
            base_qmd.setConstantBuffer(@intCast(bank_index), buf.gpu_address, src.len, false) catch {
                return self.device.fail("bind QMD constant bank", @intCast(bank_index), 0, error.InvalidProgram);
            };
        }

        self.code_epoch += 1;
        if (has_extra_constants) self.const_epoch += 1;

        return .{
            .context_id = self.device.id,
            .code = code_buf,
            .global_init = global_init_buf,
            .global_bss = global_bss_buf,
            .constant_banks = constant_buffers,
            .bank0_template = bank0_template,
            .bank0_len = @intCast(bank0_bytes.len),
            .base_qmd = base_qmd,
            .registers = image.registers,
            .barriers = image.barriers,
            .static_shared_bytes = image.static_shared_bytes,
            .local_memory_per_thread = local_per_thread,
            .constant_bytes = total_constant_bytes,
            .parameter_offset = image.parameter_offset,
            .parameter_size = image.parameter_size,
            .parameter_count = image.parameter_count,
            .parameters = image.parameters,
            .max_threads = image.maxThreadsPerBlock(),
            .has_extra_constants = has_extra_constants,
        };
    }

    pub fn unloadProgram(self: *Context, program: *Program) void {
        if (!program.code.isValid()) return;
        std.debug.assert(program.context_id == self.device.id);
        const had_constants = program.has_extra_constants;
        for (&program.constant_banks) |*maybe_buf| {
            if (maybe_buf.*) |*buf| self.free(buf);
            maybe_buf.* = null;
        }
        if (program.global_init.isValid()) self.free(&program.global_init);
        if (program.global_bss.isValid()) self.free(&program.global_bss);
        self.free(&program.code);
        self.code_epoch += 1;
        if (had_constants) self.const_epoch += 1;
        program.* = .{};
    }

    fn ensureLocalMemory(self: *Context, per_thread_bytes: u32) Error!void {
        const threads_per_tpc = self.info.threadsPerTpc();
        const raw_per_tpc = std.math.mul(u64, per_thread_bytes, threads_per_tpc) catch {
            return self.device.fail("local memory size overflow", per_thread_bytes, 0, error.UnsupportedLocalMemory);
        };
        const max_per_tpc: u64 = (@as(u64, 1) << 40) - abi.shader_local_memory_tpc_align;
        if (raw_per_tpc > max_per_tpc) {
            return self.device.fail("local memory per-TPC size exceeded", per_thread_bytes, 0, error.UnsupportedLocalMemory);
        }
        const per_tpc = std.mem.alignForward(u64, raw_per_tpc, abi.shader_local_memory_tpc_align);
        if (self.local_memory.isValid() and per_tpc <= self.local_memory_per_tpc_bytes) return;

        const tpc_slots: u64 = self.info.effectiveTpcSlots();
        const total_u64 = std.math.mul(u64, per_tpc, tpc_slots) catch {
            return self.device.fail("local memory backing overflow", per_thread_bytes, 0, error.UnsupportedLocalMemory);
        };
        const total_bytes = std.math.cast(usize, total_u64) orelse {
            return self.device.fail("local memory backing exceeds usize", per_thread_bytes, 0, error.UnsupportedLocalMemory);
        };

        if (self.local_memory.isValid()) {
            for (0..max_compute_streams) |i| {
                if (!self.streams[i].active) continue;
                const seq = self.streams[i].channel.ring.sequence;
                if (seq != 0) {
                    const sid: StreamId = @fromBackingInt(@intCast(i));
                    try self.waitStream(sid, seq, .{});
                }
            }
        }

        var new_buf = try self.allocDeviceLocal(total_bytes);
        errdefer self.freeInternal(&new_buf);

        if (self.local_memory.isValid()) {
            self.freeInternal(&self.local_memory);
        }
        self.local_memory = new_buf;
        self.local_memory_per_tpc_bytes = per_tpc;
        self.local_memory_generation += 1;
    }

    fn uploadRelocatedSection(
        self: *Context,
        image: *const cubin.KernelImage,
        target_section: u16,
        src: []const u8,
        dst: *const Buffer,
        dst_offset: usize,
        addrs: cubin.SectionAddresses,
    ) Error!void {
        if (src.len == 0) return;
        if (!image.hasRelocationsForSection(target_section)) {
            return self.copyFromHost(dst, dst_offset, src);
        }
        const stream: StreamId = if (self.has_async_copy_stream) .copy else .compute_0;
        var pos: usize = 0;
        while (pos < src.len) {
            const chunk = @min(src.len - pos, upload_staging_bytes);
            const staging_slice = self.upload_staging.bytes()[0..chunk];
            @memcpy(staging_slice, src[pos..][0..chunk]);
            image.applySectionRelocations(target_section, src, pos, staging_slice, addrs) catch {
                return self.device.fail("apply CUBIN relocations", target_section, 0, error.InvalidProgram);
            };
            linux.sfence();
            const seq = try self.enqueueCopy(
                stream,
                dst.gpu_address + dst_offset + pos,
                self.upload_staging.gpu_address,
                chunk,
                .{},
            );
            try self.waitStream(stream, seq, .{});
            pos += chunk;
        }
    }

    pub fn enqueueLaunch(
        self: *Context,
        stream: StreamId,
        program: *const Program,
        grid: Dimensions,
        block: Dimensions,
        dynamic_shared_bytes: u32,
        arguments: []const u8,
        options: LaunchOptions,
    ) Error!u64 {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (stream.isCopy()) return self.device.fail("cannot launch compute on copy stream", 0, 0, error.InvalidLaunchDimensions);
        if (program.context_id != self.device.id) return self.device.fail("foreign program", 0, 0, error.ForeignProgram);
        if (grid.x == 0 or grid.y == 0 or grid.z == 0 or
            grid.x > std.math.maxInt(i32) or grid.y > 65535 or grid.z > 65535 or
            block.x == 0 or block.y == 0 or block.z == 0 or
            block.x > 1024 or block.y > 1024 or block.z > 64)
        {
            return self.device.fail("invalid launch dimensions", 0, 0, error.InvalidLaunchDimensions);
        }
        const total_threads = @as(u64, block.x) * block.y * block.z;
        if (total_threads > 1024 or total_threads > program.max_threads) {
            return self.device.fail("thread count exceeded", @intCast(total_threads), 0, error.InvalidLaunchDimensions);
        }
        if (arguments.len != program.parameter_size) {
            return self.device.fail("argument size mismatch", @intCast(arguments.len), 0, error.InvalidArgumentSize);
        }
        const total_shared = std.math.add(u32, program.static_shared_bytes, dynamic_shared_bytes) catch {
            return self.device.fail("shared memory overflow", 0, 0, error.SharedMemoryExceeded);
        };
        if (total_shared > self.device.info.dynamicSharedMemoryLimit()) {
            return self.device.fail("shared memory exceeded", total_shared, 0, error.SharedMemoryExceeded);
        }

        const st = try self.requireStream(stream);
        if (program.local_memory_per_thread != 0 and st.applied_lmem_generation != self.local_memory_generation) {
            const lmem_words = abi.shaderLocalMemoryIdleWords(
                self.local_memory.gpu_address,
                self.local_memory_per_tpc_bytes,
                self.info.maxSmSlots(),
            );
            try self.pushRawWords(st, &lmem_words, false);
            st.applied_lmem_generation = self.local_memory_generation;
        }
        try self.ensureTimelineSlotSpace(stream, st);

        const next_seq = st.channel.ring.nextSequence();
        const ring_idx: usize = @intCast((next_seq - 1) & abi.ring_mask);
        const queue_base = st.queue_buffer.cpu.mapping;

        const param_off = abi.param_ring_offset + ring_idx * abi.param_slot_bytes;
        const param_slice = queue_base[param_off..][0..program.bank0_len];
        @memcpy(param_slice, program.bank0_template[0..program.bank0_len]);
        const dims = [6]u32{ block.x, block.y, block.z, grid.x, grid.y, grid.z };
        @memcpy(param_slice[0..24], std.mem.sliceAsBytes(&dims));
        if (arguments.len != 0) {
            @memcpy(param_slice[program.parameter_offset..][0..arguments.len], arguments);
        }
        const param_gpu_addr = st.queue_buffer.gpu_address + param_off;

        const timeline_va = self.semsurf.slotGpuAddress(st.timeline_slot);
        var local_qmd = program.base_qmd;
        const need_icache = (st.icache_epoch != self.code_epoch) or options.invalidate_caches;
        const need_const = (st.const_epoch != self.const_epoch) or options.invalidate_caches;
        local_qmd.setCacheInvalidation(.{
            .instruction = need_icache,
            .constant = need_const,
            .shader_data = true,
            .texture = options.invalidate_caches,
        });
        local_qmd.setCwdMembar(options.host_coherent);
        local_qmd.setConstantBuffer(0, param_gpu_addr, program.bank0_len, true) catch {
            return self.device.fail("bind per-dispatch constant bank 0", 0, 0, error.InvalidProgram);
        };
        local_qmd.setRelease0(timeline_va, next_seq, true, options.host_coherent, false) catch {
            return self.device.fail("configure QMD release0", 0, 0, error.InvalidProgram);
        };

        var words: [24]u32 = undefined;
        var nw: usize = 0;
        var timing_start_val: u64 = 0;
        var timing_end_val: u64 = 0;

        if (self.streamHasPendingWork(st)) {
            if (st.compute_tail) {
                const wfi = abi.computeWaitForIdleWords();
                @memcpy(words[nw..][0..wfi.len], &wfi);
                nw += wfi.len;
            } else {
                const acq = abi.gpfifoAcquire64Words(timeline_va, st.channel.ring.sequence);
                @memcpy(words[nw..][0..6], &acq);
                nw += 6;
            }
        }

        if (options.timing) |timing| {
            if (!timing.start_event.valid or timing.start_event.context_id != self.device.id or
                !timing.end_event.valid or timing.end_event.context_id != self.device.id or
                timing.start_event.slot_index == timing.end_event.slot_index)
            {
                return self.device.fail("invalid timing event", 0, 0, error.InvalidAllocation);
            }
            timing_start_val = self.event_slot_values[timing.start_event.slot_index] + 1;
            timing_end_val = self.event_slot_values[timing.end_event.slot_index] + 1;

            const start_va = self.semsurf.slotGpuAddress(timing.start_event.slot_index);
            const end_va = self.semsurf.slotGpuAddress(timing.end_event.slot_index);
            const start_rel = abi.gpfifoRelease64Words(start_va, timing_start_val, true);
            @memcpy(words[nw..][0..6], &start_rel);
            nw += 6;

            local_qmd.setRelease1(end_va, timing_end_val, true, options.host_coherent, false) catch {
                return self.device.fail("configure QMD release1", 0, 0, error.InvalidProgram);
            };
        }

        local_qmd.setLaunch(
            .{ grid.x, grid.y, grid.z },
            .{ block.x, block.y, block.z },
            total_shared,
            next_seq,
        ) catch |err| switch (err) {
            error.SharedMemoryExceeded => return self.device.fail("shared memory exceeded", total_shared, 0, error.SharedMemoryExceeded),
            else => return self.device.fail("QMD launch fields", 0, 0, error.InvalidLaunchDimensions),
        };

        const qmd_off = abi.qmd_ring_offset + ring_idx * abi.qmd_slot_bytes;
        const qmd_bytes = local_qmd.activeBytes();
        @memcpy(queue_base[qmd_off..][0..qmd_bytes.len], qmd_bytes);

        const qmd_gpu_addr = st.queue_buffer.gpu_address + qmd_off;
        const pcas = abi.qmdPcasWords(qmd_gpu_addr);
        @memcpy(words[nw..][0..pcas.len], &pcas);
        nw += pcas.len;

        if (options.notify) {
            const acq = abi.gpfifoAcquire64Words(timeline_va, next_seq);
            const intr = abi.gpfifoNonStallInterruptWords();
            @memcpy(words[nw..][0..6], &acq);
            nw += 6;
            @memcpy(words[nw..][0..2], &intr);
            nw += 2;
        }

        try self.pushRawWords(st, words[0..nw], true);
        st.compute_tail = true;
        st.icache_epoch = self.code_epoch;
        st.const_epoch = self.const_epoch;
        if (options.timing) |timing| {
            self.event_slot_values[timing.start_event.slot_index] = timing_start_val;
            self.event_slot_values[timing.end_event.slot_index] = timing_end_val;
            timing.start_event.target_value = timing_start_val;
            timing.start_event.stream = stream;
            timing.start_event.recorded = true;
            timing.end_event.target_value = timing_end_val;
            timing.end_event.stream = stream;
            timing.end_event.recorded = true;
        }
        return next_seq;
    }

    pub fn launch(
        self: *Context,
        program: *const Program,
        grid: Dimensions,
        block: Dimensions,
        dynamic_shared_bytes: u32,
        arguments: []const u8,
    ) Error!void {
        const seq = try self.enqueueLaunch(.compute_0, program, grid, block, dynamic_shared_bytes, arguments, .{
            .host_coherent = true,
        });
        try self.waitStream(.compute_0, seq, .{});
    }

    pub fn measureWavefrontPushbufBytes(dispatch_count: usize) Error!usize {
        if (dispatch_count == 0) return 0;
        const dispatch_words = std.math.mul(usize, dispatch_count, 6) catch return error.OutOfMemory;
        const total_words = std.math.add(usize, dispatch_words, 20) catch return error.OutOfMemory;
        return std.math.mul(usize, total_words, @sizeOf(u32)) catch return error.OutOfMemory;
    }

    pub fn measureQmdChainParamBytes(dispatches: []const GraphDispatch) Error!usize {
        var total: usize = 0;
        for (dispatches) |dispatch| {
            const aligned = std.mem.alignForward(usize, dispatch.program.bank0_len, qmd.param_slice_align);
            total = std.math.add(usize, total, aligned) catch return error.OutOfMemory;
        }
        return total;
    }

    fn validateGraphDispatch(self: *Context, dispatch: GraphDispatch) Error!u32 {
        const program = dispatch.program;
        if (program.context_id != self.device.id) return self.device.fail("foreign program", 0, 0, error.ForeignProgram);
        if (dispatch.grid.x == 0 or dispatch.grid.y == 0 or dispatch.grid.z == 0 or
            dispatch.grid.x > std.math.maxInt(i32) or dispatch.grid.y > 65535 or dispatch.grid.z > 65535 or
            dispatch.block.x == 0 or dispatch.block.y == 0 or dispatch.block.z == 0 or
            dispatch.block.x > 1024 or dispatch.block.y > 1024 or dispatch.block.z > 64)
        {
            return self.device.fail("invalid launch dimensions", 0, 0, error.InvalidLaunchDimensions);
        }
        const total_threads = @as(u64, dispatch.block.x) * dispatch.block.y * dispatch.block.z;
        if (total_threads > 1024 or total_threads > program.max_threads) {
            return self.device.fail("thread count exceeded", @intCast(total_threads), 0, error.InvalidLaunchDimensions);
        }
        if (dispatch.arguments.len != program.parameter_size) {
            return self.device.fail("argument size mismatch", @intCast(dispatch.arguments.len), 0, error.InvalidArgumentSize);
        }
        const total_shared = std.math.add(u32, program.static_shared_bytes, dispatch.dynamic_shared_bytes) catch {
            return self.device.fail("shared memory overflow", 0, 0, error.SharedMemoryExceeded);
        };
        if (total_shared > self.device.info.dynamicSharedMemoryLimit()) {
            return self.device.fail("shared memory exceeded", total_shared, 0, error.SharedMemoryExceeded);
        }
        return total_shared;
    }

    fn writeBakedQmdNode(
        self: *Context,
        dispatch: GraphDispatch,
        total_shared: u32,
        qmd_dst: []u8,
        param_dst: []u8,
        param_gpu_addr: u64,
        next_qmd_gpu_addr: ?u64,
        tail_release_va: ?u64,
        tail_reduction_add: bool,
        tail_const_val: u64,
        tail_sysmembar: bool,
        invalidate_shader_data: bool,
        invalidate_c0: bool,
    ) Error!void {
        const program = dispatch.program;
        const param_slice = param_dst[0..program.bank0_len];
        @memcpy(param_slice, program.bank0_template[0..program.bank0_len]);
        const dims = [6]u32{
            dispatch.block.x,
            dispatch.block.y,
            dispatch.block.z,
            dispatch.grid.x,
            dispatch.grid.y,
            dispatch.grid.z,
        };
        @memcpy(param_slice[0..24], std.mem.sliceAsBytes(&dims));
        if (dispatch.arguments.len != 0) {
            @memcpy(param_slice[program.parameter_offset..][0..dispatch.arguments.len], dispatch.arguments);
        }

        var local_qmd = program.base_qmd;
        local_qmd.setCacheInvalidation(.{
            .instruction = false,
            .constant = false,
            .shader_data = invalidate_shader_data,
            .texture = false,
        });
        local_qmd.setCwdMembar(next_qmd_gpu_addr == null and tail_sysmembar);
        local_qmd.setConstantBuffer(0, param_gpu_addr, program.bank0_len, invalidate_c0) catch {
            return self.device.fail("bind baked constant bank 0", 0, 0, error.InvalidProgram);
        };
        local_qmd.setDimensions(
            .{ dispatch.grid.x, dispatch.grid.y, dispatch.grid.z },
            .{ dispatch.block.x, dispatch.block.y, dispatch.block.z },
            total_shared,
        ) catch |err| switch (err) {
            error.SharedMemoryExceeded => return self.device.fail("shared memory exceeded", total_shared, 0, error.SharedMemoryExceeded),
            else => return self.device.fail("baked QMD launch fields", 0, 0, error.InvalidLaunchDimensions),
        };

        if (next_qmd_gpu_addr) |next_va| {
            local_qmd.clearRelease0();
            local_qmd.setDependentQmd0(next_va, qmd.dependent_qmd_action_invalidate_copy_schedule, true) catch {
                return self.device.fail("configure DEPENDENT_QMD0", 0, 0, error.InvalidProgram);
            };
        } else {
            local_qmd.clearDependentQmd0();
            if (tail_release_va) |rel_va| {
                if (tail_reduction_add) {
                    local_qmd.setRelease0ReductionAdd(
                        rel_va,
                        1,
                        true,
                        qmd.release0_structure_size_two_words,
                        tail_sysmembar,
                    ) catch {
                        return self.device.fail("configure tail QMD reduction release0", 0, 0, error.InvalidProgram);
                    };
                } else {
                    local_qmd.setRelease0(rel_va, tail_const_val, true, tail_sysmembar, false) catch {
                        return self.device.fail("configure tail QMD release0", 0, 0, error.InvalidProgram);
                    };
                }
            } else {
                local_qmd.clearRelease0();
            }
        }

        const qmd_bytes = local_qmd.activeBytes();
        @memcpy(qmd_dst[0..qmd_bytes.len], qmd_bytes);
    }

    pub fn beginQmdChain(
        self: *Context,
        dispatch_count: usize,
        storage: QmdChainStorage,
    ) Error!QmdChainBuilder {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        const qmd_stride = self.qmdSlotStride();
        if (dispatch_count != 0) {
            if ((storage.qmd_gpu_address & (qmd.qmd_align - 1)) != 0 or (storage.qmd_gpu_address >> 40) != 0) {
                return self.device.fail("invalid QMD chain GPU address", 0, 0, error.InvalidAllocation);
            }
            if ((storage.param_gpu_address & (qmd.param_slice_align - 1)) != 0 or (storage.param_gpu_address >> 40) != 0) {
                return self.device.fail("invalid QMD param GPU address", 0, 0, error.InvalidAllocation);
            }
            if ((storage.done_gpu_address & 0xf) != 0 or (storage.done_gpu_address >> 40) != 0) {
                return self.device.fail("invalid QMD done GPU address", 0, 0, error.InvalidAllocation);
            }
            const needed_qmd_bytes = std.math.mul(usize, dispatch_count, qmd_stride) catch {
                return self.device.fail("QMD chain size overflow", 0, 0, error.OutOfMemory);
            };
            if (needed_qmd_bytes > storage.qmd_cpu.len) {
                return self.device.fail("QMD chain storage exceeded", 0, 0, error.OutOfMemory);
            }
            if ((storage.qmd_gpu_address + needed_qmd_bytes) >> 40 != 0) {
                return self.device.fail("QMD chain exceeds 40-bit control VA", 0, 0, error.InvalidAllocation);
            }
        }
        return .{
            .ctx = self,
            .storage = storage,
            .qmd_stride = qmd_stride,
            .total_count = dispatch_count,
        };
    }

    pub fn bakeQmdChain(
        self: *Context,
        dispatches: []const GraphDispatch,
        storage: QmdChainStorage,
    ) Error!BakedQmdChain {
        var builder = try self.beginQmdChain(dispatches.len, storage);
        for (dispatches) |dispatch| {
            try builder.push(dispatch);
        }
        return builder.finish();
    }

    pub fn enqueueQmdChain(
        self: *Context,
        stream: StreamId,
        chain: *BakedQmdChain,
        options: SubmitOptions,
    ) Error!u64 {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (stream.isCopy()) return self.device.fail("cannot launch compute on copy stream", 0, 0, error.InvalidLaunchDimensions);
        if (!chain.isValid() or chain.context_id != self.device.id) {
            return self.device.fail("invalid QMD chain", 0, 0, error.InvalidAllocation);
        }
        if (chain.dispatch_count == 0) {
            return self.enqueueFence(stream, options);
        }

        const st = try self.requireStream(stream);
        if (chain.uses_local_memory and st.applied_lmem_generation != self.local_memory_generation) {
            const lmem_words = abi.shaderLocalMemoryIdleWords(
                self.local_memory.gpu_address,
                self.local_memory_per_tpc_bytes,
                self.info.maxSmSlots(),
            );
            try self.pushRawWords(st, &lmem_words, false);
            st.applied_lmem_generation = self.local_memory_generation;
        }
        try self.ensureTimelineSlotSpace(stream, st);

        const next_seq = st.channel.ring.nextSequence();
        const timeline_va = self.semsurf.slotGpuAddress(st.timeline_slot);
        const target_replay = chain.submitted_replays + 1;

        var words: [32]u32 = undefined;
        var nw: usize = 0;

        if (self.streamHasPendingWork(st)) {
            const acq_prev = abi.gpfifoAcquire64Words(timeline_va, st.channel.ring.sequence);
            @memcpy(words[nw..][0..6], &acq_prev);
            nw += 6;
        }

        if (chain.submitted_replays > 0 and chain.last_stream != stream) {
            const done_now = chain.done_cpu.?.*;
            if (done_now < chain.submitted_replays) {
                const acq_reuse = abi.gpfifoAcquire64Words(chain.done_gpu_address, chain.submitted_replays);
                @memcpy(words[nw..][0..6], &acq_reuse);
                nw += 6;
            }
        }

        var inv_flags: u32 = 0;
        if (st.icache_epoch != self.code_epoch) inv_flags |= abi.nvc9c0_invalidate_shader_caches_instruction;
        if (st.const_epoch != self.const_epoch) inv_flags |= abi.nvc9c0_invalidate_shader_caches_constant;
        if (inv_flags != 0) {
            const inv = abi.invalidateShaderCachesWords(inv_flags);
            @memcpy(words[nw..][0..2], &inv);
            nw += 2;
        }

        const pcas = abi.qmdPcasWords(chain.qmd0_gpu_address);
        @memcpy(words[nw..][0..4], &pcas);
        nw += 4;

        const acq_done = abi.gpfifoAcquire64Words(chain.done_gpu_address, target_replay);
        @memcpy(words[nw..][0..6], &acq_done);
        nw += 6;

        const rel_tl = abi.gpfifoRelease64Words(timeline_va, next_seq, false);
        @memcpy(words[nw..][0..6], &rel_tl);
        nw += 6;

        if (options.notify) {
            const intr = abi.gpfifoNonStallInterruptWords();
            @memcpy(words[nw..][0..2], &intr);
            nw += 2;
        }

        try self.pushRawWords(st, words[0..nw], true);
        chain.submitted_replays = target_replay;
        chain.last_stream = stream;
        chain.last_stream_seq = next_seq;
        st.icache_epoch = self.code_epoch;
        st.const_epoch = self.const_epoch;
        return next_seq;
    }

    pub fn waitQmdChainIdle(self: *Context, chain: *const BakedQmdChain, options: WaitOptions) Error!void {
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (!chain.isValid() or chain.context_id != self.device.id) {
            return self.device.fail("invalid QMD chain", 0, 0, error.InvalidAllocation);
        }
        if (chain.isIdle()) return;
        const idx = self.resolveStreamIndex(chain.last_stream);
        if (self.streams[idx].active and chain.last_stream_seq != 0) {
            try self.waitStream(chain.last_stream, chain.last_stream_seq, options);
        } else {
            try self.waitAll(options);
        }
    }

    pub fn patchQmdChainBytes(
        self: *Context,
        chain: *BakedQmdChain,
        slice_offset: usize,
        param_offset: usize,
        bytes: []const u8,
        options: WaitOptions,
    ) Error!void {
        if (bytes.len == 0) return;
        try self.waitQmdChainIdle(chain, options);
        const start = std.math.add(usize, slice_offset, param_offset) catch {
            return self.device.fail("QMD param patch offset overflow", 0, 0, error.InvalidAllocation);
        };
        const end = std.math.add(usize, start, bytes.len) catch {
            return self.device.fail("QMD param patch size overflow", 0, 0, error.InvalidAllocation);
        };
        const slice = chain.paramSlice();
        if (end > slice.len) {
            return self.device.fail("QMD param patch out of bounds", @truncate(end), 0, error.InvalidAllocation);
        }
        @memcpy(slice[start..end], bytes);
        flushDeviceWrites(slice[start..end]);
    }

    pub fn waitCommandGraphIdle(self: *Context, graph: *const CommandGraph, options: WaitOptions) Error!void {
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (!graph.isValid() or graph.context_id != self.device.id) {
            return self.device.fail("invalid command graph", 0, 0, error.InvalidAllocation);
        }
        switch (graph.mode) {
            .empty => return,
            .qmd_chain => return self.waitQmdChainIdle(&graph.qmd_chain, options),
            .indirect_gpfifo => {
                if (graph.isIdle()) return;
                const idx = self.resolveStreamIndex(graph.last_stream);
                if (self.streams[idx].active and graph.last_stream_seq != 0) {
                    try self.waitStream(graph.last_stream, graph.last_stream_seq, options);
                } else {
                    try self.waitAll(options);
                }
            },
        }
    }

    pub fn patchCommandGraphBytes(
        self: *Context,
        graph: *CommandGraph,
        slice_offset: usize,
        param_offset: usize,
        bytes: []const u8,
        options: WaitOptions,
    ) Error!void {
        if (bytes.len == 0) return;
        try self.waitCommandGraphIdle(graph, options);
        const start = std.math.add(usize, slice_offset, param_offset) catch {
            return self.device.fail("graph param patch offset overflow", 0, 0, error.InvalidAllocation);
        };
        const end = std.math.add(usize, start, bytes.len) catch {
            return self.device.fail("graph param patch size overflow", 0, 0, error.InvalidAllocation);
        };
        const slice = graph.paramSlice();
        if (end > slice.len) {
            return self.device.fail("graph param patch out of bounds", @truncate(end), 0, error.InvalidAllocation);
        }
        @memcpy(slice[start..end], bytes);
        flushDeviceWrites(slice[start..end]);
    }

    pub fn beginWavefrontGraph(
        self: *Context,
        dispatch_count: usize,
        storage: CommandGraphStorage,
    ) Error!WavefrontGraphBuilder {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (dispatch_count == 0) {
            return self.device.fail("empty wavefront graph", 0, 0, error.InvalidLaunchDimensions);
        }
        const qmd_stride = self.qmdSlotStride();
        if (storage.scratch_cpu == null or
            (@intFromPtr(storage.pushbuf_cpu.ptr) & 3) != 0 or
            (storage.pushbuf_gpu_address & 3) != 0 or (storage.pushbuf_gpu_address >> 40) != 0 or
            (storage.done_gpu_address & 0xf) != 0 or (storage.done_gpu_address >> 40) != 0 or
            (storage.scratch_gpu_address & 0xf) != 0 or (storage.scratch_gpu_address >> 40) != 0 or
            (storage.qmd_gpu_address & (qmd.qmd_align - 1)) != 0 or (storage.qmd_gpu_address >> 40) != 0 or
            (storage.param_gpu_address & (qmd.param_slice_align - 1)) != 0 or (storage.param_gpu_address >> 40) != 0)
        {
            return self.device.fail("invalid wavefront graph storage", 0, 0, error.InvalidAllocation);
        }
        const needed_qmd_bytes = std.math.mul(usize, dispatch_count, qmd_stride) catch {
            return self.device.fail("wavefront QMD size overflow", 0, 0, error.OutOfMemory);
        };
        if (needed_qmd_bytes > storage.qmd_cpu.len) {
            return self.device.fail("wavefront QMD storage exceeded", 0, 0, error.OutOfMemory);
        }
        if ((storage.qmd_gpu_address + needed_qmd_bytes) >> 40 != 0) {
            return self.device.fail("wavefront QMDs exceed 40-bit control VA", 0, 0, error.InvalidAllocation);
        }
        const pb_cap_words = storage.pushbuf_cpu.len / @sizeOf(u32);
        const pb_words: [*]u32 = @ptrCast(@alignCast(storage.pushbuf_cpu.ptr));
        var pb_len: usize = 0;
        const reset_rel = abi.gpfifoRelease64Words(storage.scratch_gpu_address, 0, false);
        const reset_acq = abi.gpfifoAcquireEqual64Words(storage.scratch_gpu_address, 0);
        const inv_const = abi.invalidateShaderCachesWords(abi.nvc9c0_invalidate_shader_caches_constant);
        if (!appendPushbufWords(pb_words, pb_cap_words, &pb_len, &reset_rel) or
            !appendPushbufWords(pb_words, pb_cap_words, &pb_len, &reset_acq) or
            !appendPushbufWords(pb_words, pb_cap_words, &pb_len, &inv_const))
        {
            return self.device.fail("wavefront pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
        }
        return .{
            .ctx = self,
            .storage = storage,
            .qmd_stride = qmd_stride,
            .total_count = dispatch_count,
            .pb_words = pb_words,
            .pb_cap_words = pb_cap_words,
            .pb_len = pb_len,
        };
    }

    pub fn bakeWavefrontGraph(
        self: *Context,
        dispatches: []const GraphDispatch,
        wave_ids: []const u32,
        storage: CommandGraphStorage,
    ) Error!CommandGraph {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (dispatches.len != wave_ids.len) {
            return self.device.fail("wavefront dispatch count mismatch", 0, 0, error.InvalidLaunchDimensions);
        }
        if (dispatches.len == 0) {
            return .{
                .mode = .empty,
                .done_gpu_address = storage.done_gpu_address,
                .done_cpu = storage.done_cpu,
                .context_id = self.device.id,
            };
        }
        if (storage.dispatch_param_offsets) |offsets| {
            if (offsets.len < dispatches.len) {
                return self.device.fail("graph param offset buffer too small", @truncate(offsets.len), 0, error.OutOfMemory);
            }
        }

        var max_wave: u32 = 0;
        for (wave_ids) |w| {
            if (w > max_wave) max_wave = w;
        }
        var has_parallel = false;
        var w_scan: u32 = 0;
        while (true) {
            var count: usize = 0;
            for (wave_ids) |w| {
                if (w == w_scan) count += 1;
            }
            if (count >= 2) {
                has_parallel = true;
                break;
            }
            if (w_scan == max_wave) break;
            w_scan += 1;
        }

        if (!has_parallel) {
            var builder = try self.beginQmdChain(dispatches.len, .{
                .qmd_cpu = storage.qmd_cpu,
                .qmd_gpu_address = storage.qmd_gpu_address,
                .param_cpu = storage.param_cpu,
                .param_gpu_address = storage.param_gpu_address,
                .done_cpu = storage.done_cpu,
                .done_gpu_address = storage.done_gpu_address,
            });
            var w: u32 = 0;
            while (true) {
                for (dispatches, wave_ids, 0..) |dispatch, wid, idx| {
                    if (wid != w) continue;
                    if (storage.dispatch_param_offsets) |offsets| {
                        offsets[idx] = builder.nextParamOffset();
                    }
                    try builder.push(dispatch);
                }
                if (w == max_wave) break;
                w += 1;
            }
            const chain = builder.finish();
            return .{
                .mode = .qmd_chain,
                .qmd_chain = chain,
                .param_cpu = chain.param_cpu,
                .param_bytes_used = chain.param_bytes_used,
                .done_gpu_address = chain.done_gpu_address,
                .done_cpu = chain.done_cpu,
                .uses_local_memory = chain.uses_local_memory,
                .compute_count = chain.dispatch_count,
                .op_count = chain.dispatch_count,
                .context_id = self.device.id,
            };
        }

        var builder = try self.beginWavefrontGraph(dispatches.len, storage);
        var w: u32 = 0;
        while (true) {
            var width: usize = 0;
            for (wave_ids) |wid| {
                if (wid == w) width += 1;
            }
            if (width != 0) {
                var next_width: usize = 0;
                if (w < max_wave) {
                    var nw: u32 = w + 1;
                    while (true) {
                        var c: usize = 0;
                        for (wave_ids) |wid| {
                            if (wid == nw) c += 1;
                        }
                        if (c != 0) {
                            next_width = c;
                            break;
                        }
                        if (nw == max_wave) break;
                        nw += 1;
                    }
                }
                try builder.beginWave(width, next_width == 0, next_width == 1);
                for (dispatches, wave_ids, 0..) |dispatch, wid, idx| {
                    if (wid != w) continue;
                    if (storage.dispatch_param_offsets) |offsets| {
                        offsets[idx] = builder.nextParamOffset();
                    }
                    try builder.push(dispatch);
                }
            }
            if (w == max_wave) break;
            w += 1;
        }
        return builder.finish();
    }

    pub fn bakeCommandGraph(
        self: *Context,
        ops: []const GraphOp,
        storage: CommandGraphStorage,
    ) Error!CommandGraph {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (ops.len == 0) {
            return .{
                .mode = .empty,
                .done_gpu_address = storage.done_gpu_address,
                .done_cpu = storage.done_cpu,
                .context_id = self.device.id,
            };
        }

        var pure_compute = true;
        var compute_count: usize = 0;
        var param_total: usize = 0;
        var uses_local_memory = false;
        for (ops) |op| {
            switch (op) {
                .compute => |dispatch| {
                    _ = try self.validateGraphDispatch(dispatch);
                    compute_count += 1;
                    const p_stride = std.mem.alignForward(usize, dispatch.program.bank0_len, qmd.param_slice_align);
                    param_total = std.math.add(usize, param_total, p_stride) catch {
                        return self.device.fail("graph param size overflow", 0, 0, error.OutOfMemory);
                    };
                    if (dispatch.program.local_memory_per_thread != 0) uses_local_memory = true;
                },
                .fill_u32 => |fill| {
                    pure_compute = false;
                    if ((fill.dst_gpu_address & 3) != 0) {
                        return self.device.fail("unaligned u32 fill", 0, 0, error.InvalidAllocation);
                    }
                },
                .copy => {
                    pure_compute = false;
                },
                .wait_event => |ev| {
                    pure_compute = false;
                    if (!ev.valid or ev.context_id != self.device.id) {
                        return self.device.fail("invalid event", 0, 0, error.InvalidAllocation);
                    }
                },
            }
        }

        if (pure_compute) {
            if ((storage.qmd_gpu_address & (qmd.qmd_align - 1)) != 0 or (storage.qmd_gpu_address >> 40) != 0 or
                (storage.param_gpu_address & (qmd.param_slice_align - 1)) != 0 or (storage.param_gpu_address >> 40) != 0 or
                (storage.done_gpu_address & 0xf) != 0 or (storage.done_gpu_address >> 40) != 0)
            {
                return self.device.fail("invalid graph control VA", 0, 0, error.InvalidAllocation);
            }
            const qmd_stride = self.qmdSlotStride();
            const needed_qmd_bytes = std.math.mul(usize, compute_count, qmd_stride) catch {
                return self.device.fail("graph QMD size overflow", 0, 0, error.OutOfMemory);
            };
            if (needed_qmd_bytes > storage.qmd_cpu.len or param_total > storage.param_cpu.len) {
                return self.device.fail("graph storage exceeded", 0, 0, error.OutOfMemory);
            }
            if (storage.dispatch_param_offsets) |offsets| {
                if (offsets.len < compute_count) {
                    return self.device.fail("graph param offset buffer too small", @truncate(offsets.len), 0, error.OutOfMemory);
                }
            }
            var p_off: usize = 0;
            for (ops, 0..) |op, idx| {
                const dispatch = op.compute;
                const total_shared = dispatch.program.static_shared_bytes + dispatch.dynamic_shared_bytes;
                const q_off = idx * qmd_stride;
                const next_va: ?u64 = if (idx + 1 < ops.len) storage.qmd_gpu_address + (idx + 1) * qmd_stride else null;
                if (storage.dispatch_param_offsets) |offsets| {
                    offsets[idx] = p_off;
                }
                try self.writeBakedQmdNode(
                    dispatch,
                    total_shared,
                    storage.qmd_cpu[q_off..][0..qmd_stride],
                    storage.param_cpu[p_off..],
                    storage.param_gpu_address + p_off,
                    next_va,
                    storage.done_gpu_address,
                    true,
                    0,
                    true,
                    true,
                    true,
                );
                p_off += std.mem.alignForward(usize, dispatch.program.bank0_len, qmd.param_slice_align);
            }
            flushDeviceWrites(storage.qmd_cpu[0..needed_qmd_bytes]);
            flushDeviceWrites(storage.param_cpu[0..param_total]);
            storage.done_cpu.* = 0;
            linux.sfence();
            return .{
                .mode = .qmd_chain,
                .qmd_chain = .{
                    .qmd0_gpu_address = storage.qmd_gpu_address,
                    .done_gpu_address = storage.done_gpu_address,
                    .done_cpu = storage.done_cpu,
                    .param_cpu = storage.param_cpu[0..param_total],
                    .dispatch_count = @intCast(compute_count),
                    .param_bytes_used = param_total,
                    .submitted_replays = 0,
                    .last_stream = .compute_0,
                    .last_stream_seq = 0,
                    .uses_local_memory = uses_local_memory,
                    .context_id = self.device.id,
                },
                .param_cpu = storage.param_cpu[0..param_total],
                .param_bytes_used = param_total,
                .done_gpu_address = storage.done_gpu_address,
                .done_cpu = storage.done_cpu,
                .uses_local_memory = uses_local_memory,
                .compute_count = @intCast(compute_count),
                .op_count = @intCast(ops.len),
                .context_id = self.device.id,
            };
        }

        if (storage.scratch_cpu == null or
            (storage.pushbuf_gpu_address & 3) != 0 or (storage.pushbuf_gpu_address >> 40) != 0 or
            (storage.done_gpu_address & 0xf) != 0 or (storage.done_gpu_address >> 40) != 0 or
            (storage.scratch_gpu_address & 0xf) != 0 or (storage.scratch_gpu_address >> 40) != 0)
        {
            return self.device.fail("invalid indirect graph storage", 0, 0, error.InvalidAllocation);
        }
        const qmd_stride = self.qmdSlotStride();
        if (compute_count != 0) {
            if ((storage.qmd_gpu_address & (qmd.qmd_align - 1)) != 0 or (storage.qmd_gpu_address >> 40) != 0 or
                (storage.param_gpu_address & (qmd.param_slice_align - 1)) != 0 or (storage.param_gpu_address >> 40) != 0)
            {
                return self.device.fail("invalid graph QMD storage", 0, 0, error.InvalidAllocation);
            }
            const needed_qmd_bytes = std.math.mul(usize, compute_count, qmd_stride) catch {
                return self.device.fail("graph QMD size overflow", 0, 0, error.OutOfMemory);
            };
            if (needed_qmd_bytes > storage.qmd_cpu.len or param_total > storage.param_cpu.len) {
                return self.device.fail("graph QMD storage exceeded", 0, 0, error.OutOfMemory);
            }
            if (storage.dispatch_param_offsets) |offsets| {
                if (offsets.len < compute_count) {
                    return self.device.fail("graph param offset buffer too small", @truncate(offsets.len), 0, error.OutOfMemory);
                }
            }
        }

        const pb_cap_words = storage.pushbuf_cpu.len / @sizeOf(u32);
        const pb_words: [*]u32 = @ptrCast(@alignCast(storage.pushbuf_cpu.ptr));
        var pb_len: usize = 0;

        const appendWords = struct {
            fn f(dst: [*]u32, cap: usize, len: *usize, src: []const u32) bool {
                if (len.* + src.len > cap) return false;
                @memcpy(dst[len.*..][0..src.len], src);
                len.* += src.len;
                return true;
            }
        }.f;

        const reset_rel = abi.gpfifoRelease64Words(storage.scratch_gpu_address, 0, false);
        const reset_acq = abi.gpfifoAcquireEqual64Words(storage.scratch_gpu_address, 0);
        if (!appendWords(pb_words, pb_cap_words, &pb_len, &reset_rel) or
            !appendWords(pb_words, pb_cap_words, &pb_len, &reset_acq))
        {
            return self.device.fail("indirect pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
        }

        var step_val: u64 = 0;
        var q_idx: usize = 0;
        var p_off: usize = 0;
        var op_idx: usize = 0;
        while (op_idx < ops.len) {
            switch (ops[op_idx]) {
                .compute => {
                    const run_start = op_idx;
                    while (op_idx < ops.len and ops[op_idx] == .compute) : (op_idx += 1) {}
                    const run_end = op_idx;
                    const run_first_q = q_idx;
                    step_val += 1;

                    var k = run_start;
                    while (k < run_end) : (k += 1) {
                        const dispatch = ops[k].compute;
                        const total_shared = dispatch.program.static_shared_bytes + dispatch.dynamic_shared_bytes;
                        const q_off = q_idx * qmd_stride;
                        const next_va: ?u64 = if (k + 1 < run_end)
                            storage.qmd_gpu_address + (q_idx + 1) * qmd_stride
                        else
                            null;
                        if (storage.dispatch_param_offsets) |offsets| {
                            offsets[q_idx] = p_off;
                        }
                        try self.writeBakedQmdNode(
                            dispatch,
                            total_shared,
                            storage.qmd_cpu[q_off..][0..qmd_stride],
                            storage.param_cpu[p_off..],
                            storage.param_gpu_address + p_off,
                            next_va,
                            storage.scratch_gpu_address,
                            false,
                            step_val,
                            k + 1 == ops.len,
                            true,
                            true,
                        );
                        q_idx += 1;
                        p_off += std.mem.alignForward(usize, dispatch.program.bank0_len, qmd.param_slice_align);
                    }

                    const head_qmd_va = storage.qmd_gpu_address + run_first_q * qmd_stride;
                    const pcas = abi.qmdPcasWords(head_qmd_va);
                    const acq = abi.gpfifoAcquire64Words(storage.scratch_gpu_address, step_val);
                    if (!appendWords(pb_words, pb_cap_words, &pb_len, &pcas) or
                        !appendWords(pb_words, pb_cap_words, &pb_len, &acq))
                    {
                        return self.device.fail("indirect pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
                    }
                },
                .fill_u32 => |fill| {
                    op_idx += 1;
                    var rem = fill.word_count;
                    var dst = fill.dst_gpu_address;
                    while (rem > 0) {
                        const chunk: usize = @min(rem, abi.max_dma_fill_chunk_words);
                        const is_last = chunk == rem;
                        var tmp: [16]u32 = undefined;
                        if (is_last) {
                            step_val += 1;
                            const nw = abi.buildDmaFillU32Words(&tmp, dst, @intCast(chunk), fill.pattern, storage.scratch_gpu_address, step_val, false);
                            const acq = abi.gpfifoAcquire64Words(storage.scratch_gpu_address, step_val);
                            if (!appendWords(pb_words, pb_cap_words, &pb_len, tmp[0..nw]) or
                                !appendWords(pb_words, pb_cap_words, &pb_len, &acq))
                            {
                                return self.device.fail("indirect pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
                            }
                        } else {
                            const nw = abi.buildDmaFillU32Words(&tmp, dst, @intCast(chunk), fill.pattern, null, 0, false);
                            if (!appendWords(pb_words, pb_cap_words, &pb_len, tmp[0..nw])) {
                                return self.device.fail("indirect pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
                            }
                        }
                        dst += @as(u64, chunk) * @sizeOf(u32);
                        rem -= chunk;
                    }
                },
                .copy => |cp| {
                    op_idx += 1;
                    var rem = cp.byte_len;
                    var src = cp.src_gpu_address;
                    var dst = cp.dst_gpu_address;
                    while (rem > 0) {
                        const chunk: usize = @min(rem, abi.max_dma_copy_chunk_bytes);
                        const is_last = chunk == rem;
                        var tmp: [16]u32 = undefined;
                        if (is_last) {
                            step_val += 1;
                            const nw = abi.buildDmaCopy1dWords(&tmp, dst, src, @intCast(chunk), storage.scratch_gpu_address, step_val, false);
                            const acq = abi.gpfifoAcquire64Words(storage.scratch_gpu_address, step_val);
                            if (!appendWords(pb_words, pb_cap_words, &pb_len, tmp[0..nw]) or
                                !appendWords(pb_words, pb_cap_words, &pb_len, &acq))
                            {
                                return self.device.fail("indirect pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
                            }
                        } else {
                            const nw = abi.buildDmaCopy1dWords(&tmp, dst, src, @intCast(chunk), null, 0, false);
                            if (!appendWords(pb_words, pb_cap_words, &pb_len, tmp[0..nw])) {
                                return self.device.fail("indirect pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
                            }
                        }
                        src += chunk;
                        dst += chunk;
                        rem -= chunk;
                    }
                },
                .wait_event => |ev| {
                    op_idx += 1;
                    if (ev.recorded) {
                        const ev_va = self.semsurf.slotGpuAddress(ev.slot_index);
                        const acq = abi.gpfifoAcquire64Words(ev_va, ev.target_value);
                        if (!appendWords(pb_words, pb_cap_words, &pb_len, &acq)) {
                            return self.device.fail("indirect pushbuffer capacity exceeded", 0, 0, error.OutOfMemory);
                        }
                    }
                },
            }
        }

        const pb_words_u21 = std.math.cast(u21, pb_len) orelse {
            return self.device.fail("indirect pushbuffer exceeds GPFIFO word limit", 0, 0, error.OutOfMemory);
        };
        if (compute_count != 0) {
            flushDeviceWrites(storage.qmd_cpu[0 .. compute_count * qmd_stride]);
            flushDeviceWrites(storage.param_cpu[0..p_off]);
        }
        flushDeviceWrites(storage.pushbuf_cpu[0 .. pb_len * @sizeOf(u32)]);
        storage.done_cpu.* = 0;
        storage.scratch_cpu.?.* = 0;
        linux.sfence();

        return .{
            .mode = .indirect_gpfifo,
            .param_cpu = storage.param_cpu[0..p_off],
            .param_bytes_used = p_off,
            .pushbuf_gpu_address = storage.pushbuf_gpu_address,
            .pushbuf_words = pb_words_u21,
            .done_gpu_address = storage.done_gpu_address,
            .done_cpu = storage.done_cpu,
            .submitted_replays = 0,
            .last_stream = .compute_0,
            .last_stream_seq = 0,
            .uses_local_memory = uses_local_memory,
            .compute_count = @intCast(compute_count),
            .op_count = @intCast(ops.len),
            .context_id = self.device.id,
        };
    }

    pub fn enqueueCommandGraph(
        self: *Context,
        stream: StreamId,
        graph: *CommandGraph,
        options: SubmitOptions,
    ) Error!u64 {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (stream.isCopy()) return self.device.fail("cannot launch command graph on copy stream", 0, 0, error.InvalidLaunchDimensions);
        if (!graph.isValid() or graph.context_id != self.device.id) {
            return self.device.fail("invalid command graph", 0, 0, error.InvalidAllocation);
        }
        switch (graph.mode) {
            .empty => return self.enqueueFence(stream, options),
            .qmd_chain => return self.enqueueQmdChain(stream, &graph.qmd_chain, options),
            .indirect_gpfifo => {},
        }

        const st = try self.requireStream(stream);
        if (graph.uses_local_memory and st.applied_lmem_generation != self.local_memory_generation) {
            const lmem_words = abi.shaderLocalMemoryIdleWords(
                self.local_memory.gpu_address,
                self.local_memory_per_tpc_bytes,
                self.info.maxSmSlots(),
            );
            try self.pushRawWords(st, &lmem_words, false);
            st.applied_lmem_generation = self.local_memory_generation;
        }
        try self.ensureTimelineSlotSpace(stream, st);

        const next_seq = st.channel.ring.nextSequence();
        const timeline_va = self.semsurf.slotGpuAddress(st.timeline_slot);
        const target_replay = graph.submitted_replays + 1;

        var prolog: [16]u32 = undefined;
        var prolog_len: usize = 0;

        if (self.streamHasPendingWork(st)) {
            const acq_prev = abi.gpfifoAcquire64Words(timeline_va, st.channel.ring.sequence);
            @memcpy(prolog[prolog_len..][0..6], &acq_prev);
            prolog_len += 6;
        }
        if (graph.submitted_replays > 0 and graph.last_stream != stream) {
            const done_now = graph.done_cpu.?.*;
            if (done_now < graph.submitted_replays) {
                const acq_reuse = abi.gpfifoAcquire64Words(graph.done_gpu_address, graph.submitted_replays);
                @memcpy(prolog[prolog_len..][0..6], &acq_reuse);
                prolog_len += 6;
            }
        }
        var inv_flags: u32 = 0;
        if (st.icache_epoch != self.code_epoch) inv_flags |= abi.nvc9c0_invalidate_shader_caches_instruction;
        if (st.const_epoch != self.const_epoch) inv_flags |= abi.nvc9c0_invalidate_shader_caches_constant;
        if (inv_flags != 0) {
            const inv = abi.invalidateShaderCachesWords(inv_flags);
            @memcpy(prolog[prolog_len..][0..2], &inv);
            prolog_len += 2;
        }

        var epilog: [16]u32 = undefined;
        var epilog_len: usize = 0;
        const rel_done = abi.gpfifoRelease64Words(graph.done_gpu_address, target_replay, false);
        @memcpy(epilog[epilog_len..][0..6], &rel_done);
        epilog_len += 6;
        const rel_tl = abi.gpfifoRelease64Words(timeline_va, next_seq, false);
        @memcpy(epilog[epilog_len..][0..6], &rel_tl);
        epilog_len += 6;
        if (options.notify) {
            const intr = abi.gpfifoNonStallInterruptWords();
            @memcpy(epilog[epilog_len..][0..2], &intr);
            epilog_len += 2;
        }

        try self.pushIndirectBatch(
            st,
            prolog[0..prolog_len],
            graph.pushbuf_gpu_address,
            graph.pushbuf_words,
            epilog[0..epilog_len],
        );
        graph.submitted_replays = target_replay;
        graph.last_stream = stream;
        graph.last_stream_seq = next_seq;
        st.icache_epoch = self.code_epoch;
        st.const_epoch = self.const_epoch;
        return next_seq;
    }

    pub fn enqueueFence(self: *Context, stream: StreamId, options: SubmitOptions) Error!u64 {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        const st = try self.requireStream(stream);
        try self.ensureTimelineSlotSpace(stream, st);
        const next_seq = st.channel.ring.nextSequence();
        const timeline_va = self.semsurf.slotGpuAddress(st.timeline_slot);
        var words: [8]u32 = undefined;
        const rel = abi.gpfifoRelease64Words(timeline_va, next_seq, true);
        @memcpy(words[0..6], &rel);
        var nw: usize = 6;
        if (options.notify) {
            const intr = abi.gpfifoNonStallInterruptWords();
            @memcpy(words[nw..][0..2], &intr);
            nw += 2;
        }
        try self.pushRawWords(st, words[0..nw], true);
        return next_seq;
    }

    pub fn fence(self: *Context) Error!void {
        const seq = try self.enqueueFence(.compute_0, .{});
        try self.waitStream(.compute_0, seq, .{});
    }

    pub fn enqueueCopy(
        self: *Context,
        stream: StreamId,
        dst_gpu_address: u64,
        src_gpu_address: u64,
        byte_len: usize,
        options: SubmitOptions,
    ) Error!u64 {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (byte_len == 0) return self.enqueueFence(stream, options);

        const st = try self.requireStream(stream);
        var remaining = byte_len;
        var src = src_gpu_address;
        var dst = dst_gpu_address;
        var last_seq: u64 = st.channel.ring.sequence;
        var first_chunk = true;

        while (remaining > 0) {
            const chunk: usize = @min(remaining, abi.max_dma_copy_chunk_bytes);
            const is_last = chunk == remaining;
            try self.ensureTimelineSlotSpace(stream, st);

            var words: [24]u32 = undefined;
            var prefix: usize = 0;
            if (first_chunk and !st.is_copy and self.streamHasPendingWork(st)) {
                const timeline_va = self.semsurf.slotGpuAddress(st.timeline_slot);
                const acq = abi.gpfifoAcquire64Words(timeline_va, st.channel.ring.sequence);
                @memcpy(words[0..6], &acq);
                prefix = 6;
            }
            first_chunk = false;
            if (is_last) {
                const next_seq = st.channel.ring.nextSequence();
                const timeline_va = self.semsurf.slotGpuAddress(st.timeline_slot);
                const nw = abi.buildDmaCopy1dWords(
                    words[prefix..],
                    dst,
                    src,
                    @intCast(chunk),
                    timeline_va,
                    next_seq,
                    options.notify,
                );
                try self.pushRawWords(st, words[0 .. prefix + nw], true);
                last_seq = next_seq;
            } else {
                const nw = abi.buildDmaCopy1dWords(
                    words[prefix..],
                    dst,
                    src,
                    @intCast(chunk),
                    null,
                    0,
                    false,
                );
                try self.pushRawWords(st, words[0 .. prefix + nw], false);
            }
            src += chunk;
            dst += chunk;
            remaining -= chunk;
        }
        return last_seq;
    }

    pub fn enqueueFillU32(
        self: *Context,
        stream: StreamId,
        dst_gpu_address: u64,
        word_count: usize,
        pattern: u32,
        options: SubmitOptions,
    ) Error!u64 {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if ((dst_gpu_address & 3) != 0) return self.device.fail("unaligned u32 fill", 0, 0, error.InvalidAllocation);
        if (word_count == 0) return self.enqueueFence(stream, options);

        const st = try self.requireStream(stream);
        var remaining = word_count;
        var dst = dst_gpu_address;
        var last_seq: u64 = st.channel.ring.sequence;
        var first_chunk = true;

        while (remaining > 0) {
            const chunk: usize = @min(remaining, abi.max_dma_fill_chunk_words);
            const is_last = chunk == remaining;
            try self.ensureTimelineSlotSpace(stream, st);

            var words: [24]u32 = undefined;
            var prefix: usize = 0;
            if (first_chunk and !st.is_copy and self.streamHasPendingWork(st)) {
                const timeline_va = self.semsurf.slotGpuAddress(st.timeline_slot);
                const acq = abi.gpfifoAcquire64Words(timeline_va, st.channel.ring.sequence);
                @memcpy(words[0..6], &acq);
                prefix = 6;
            }
            first_chunk = false;
            if (is_last) {
                const next_seq = st.channel.ring.nextSequence();
                const timeline_va = self.semsurf.slotGpuAddress(st.timeline_slot);
                const nw = abi.buildDmaFillU32Words(
                    words[prefix..],
                    dst,
                    @intCast(chunk),
                    pattern,
                    timeline_va,
                    next_seq,
                    options.notify,
                );
                try self.pushRawWords(st, words[0 .. prefix + nw], true);
                last_seq = next_seq;
            } else {
                const nw = abi.buildDmaFillU32Words(
                    words[prefix..],
                    dst,
                    @intCast(chunk),
                    pattern,
                    null,
                    0,
                    false,
                );
                try self.pushRawWords(st, words[0 .. prefix + nw], false);
            }
            dst += @as(u64, chunk) * @sizeOf(u32);
            remaining -= chunk;
        }
        return last_seq;
    }

    pub fn enqueueCopy2d(
        self: *Context,
        stream: StreamId,
        params: Copy2dParams,
        options: SubmitOptions,
    ) Error!u64 {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (params.width_bytes == 0 or params.height == 0) return self.enqueueFence(stream, options);

        const st = try self.requireStream(stream);
        try self.ensureTimelineSlotSpace(stream, st);
        const timeline_va = self.semsurf.slotGpuAddress(st.timeline_slot);
        const need_acq = !st.is_copy and self.streamHasPendingWork(st);
        const prev_seq = st.channel.ring.sequence;
        const next_seq = st.channel.ring.nextSequence();

        var words: [32]u32 = undefined;
        var copy_words: [32]u32 = undefined;
        const nw = abi.buildDmaCopy2dWords(
            &copy_words,
            params.dst_gpu_address,
            params.src_gpu_address,
            params.src_pitch,
            params.dst_pitch,
            params.width_bytes,
            params.height,
            params.log2_block_height,
            params.src_block_linear,
            params.dst_block_linear,
            timeline_va,
            next_seq,
            options.notify,
        );
        if (need_acq) {
            const acq = abi.gpfifoAcquire64Words(timeline_va, prev_seq);
            if (nw + 6 <= abi.cmd_slot_words) {
                @memcpy(words[0..6], &acq);
                @memcpy(words[6..][0..nw], copy_words[0..nw]);
                try self.pushRawWords(st, words[0 .. nw + 6], true);
            } else {
                try self.pushRawWords(st, &acq, false);
                try self.pushRawWords(st, copy_words[0..nw], true);
            }
        } else {
            try self.pushRawWords(st, copy_words[0..nw], true);
        }
        return next_seq;
    }

    pub fn copyFromHost(self: *Context, dst: *const Buffer, dst_offset: usize, src: []const u8) Error!void {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (!dst.isValid() or dst.context_id != self.device.id) {
            return self.device.fail("invalid destination buffer", 0, 0, error.InvalidAllocation);
        }
        if (dst_offset > dst.byte_size or src.len > dst.byte_size - dst_offset) {
            return self.device.fail("copy range out of bounds", 0, 0, error.InvalidAllocation);
        }
        if (src.len == 0) return;

        if (dst.kind() == .system_cached_snooped and dst.isCpuMapped()) {
            @memcpy(dst.bytes()[dst_offset..][0..src.len], src);
            linux.sfence();
            return;
        }

        const stream: StreamId = if (self.has_async_copy_stream) .copy else .compute_0;
        var pos: usize = 0;
        while (pos < src.len) {
            const chunk = @min(src.len - pos, upload_staging_bytes);
            @memcpy(self.upload_staging.bytes()[0..chunk], src[pos..][0..chunk]);
            linux.sfence();
            const seq = try self.enqueueCopy(
                stream,
                dst.gpu_address + dst_offset + pos,
                self.upload_staging.gpu_address,
                chunk,
                .{},
            );
            try self.waitStream(stream, seq, .{});
            pos += chunk;
        }
    }

    pub fn copyToHost(self: *Context, src: *const Buffer, src_offset: usize, dst: []u8) Error!void {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (!src.isValid() or src.context_id != self.device.id) {
            return self.device.fail("invalid source buffer", 0, 0, error.InvalidAllocation);
        }
        if (src_offset > src.byte_size or dst.len > src.byte_size - src_offset) {
            return self.device.fail("copy range out of bounds", 0, 0, error.InvalidAllocation);
        }
        if (dst.len == 0) return;

        if (src.kind() == .system_cached_snooped and src.isCpuMapped()) {
            linux.lfence();
            @memcpy(dst, src.bytes()[src_offset..][0..dst.len]);
            return;
        }

        const stream: StreamId = if (self.has_async_copy_stream) .copy else .compute_0;
        var pos: usize = 0;
        while (pos < dst.len) {
            const chunk = @min(dst.len - pos, upload_staging_bytes);
            const seq = try self.enqueueCopy(
                stream,
                self.upload_staging.gpu_address,
                src.gpu_address + src_offset + pos,
                chunk,
                .{},
            );
            try self.waitStream(stream, seq, .{});
            linux.lfence();
            @memcpy(dst[pos..][0..chunk], self.upload_staging.bytes()[0..chunk]);
            pos += chunk;
        }
    }

    pub fn copyDeviceToDevice(
        self: *Context,
        dst: *const Buffer,
        dst_offset: usize,
        src: *const Buffer,
        src_offset: usize,
        byte_len: usize,
    ) Error!void {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (!dst.isValid() or !src.isValid() or
            dst.context_id != self.device.id or src.context_id != self.device.id)
        {
            return self.device.fail("invalid buffer", 0, 0, error.InvalidAllocation);
        }
        if (dst_offset > dst.byte_size or byte_len > dst.byte_size - dst_offset or
            src_offset > src.byte_size or byte_len > src.byte_size - src_offset)
        {
            return self.device.fail("copy range out of bounds", 0, 0, error.InvalidAllocation);
        }
        if (byte_len == 0) return;
        const stream: StreamId = if (self.has_async_copy_stream) .copy else .compute_0;
        const seq = try self.enqueueCopy(
            stream,
            dst.gpu_address + dst_offset,
            src.gpu_address + src_offset,
            byte_len,
            .{},
        );
        try self.waitStream(stream, seq, .{});
    }

    pub fn fillU32(self: *Context, dst: *const Buffer, pattern: u32) Error!void {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (!dst.isValid() or dst.context_id != self.device.id) {
            return self.device.fail("invalid destination buffer", 0, 0, error.InvalidAllocation);
        }
        if ((dst.byte_size & 3) != 0) {
            return self.device.fail("buffer size not multiple of 4", 0, 0, error.InvalidAllocation);
        }
        if (dst.byte_size == 0) return;
        const stream: StreamId = if (self.has_async_copy_stream) .copy else .compute_0;
        const seq = try self.enqueueFillU32(stream, dst.gpu_address, dst.byte_size / 4, pattern, .{});
        try self.waitStream(stream, seq, .{});
    }

    pub fn queryStream(self: *Context, stream: StreamId, target_seq: u64) Error!bool {
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
        if (target_seq == 0) return true;
        const st = try self.requireStream(stream);
        const cur = self.semsurf.readValue(st.timeline_slot);
        if (cur > st.cached_completed) st.cached_completed = cur;
        return cur >= target_seq;
    }

    pub fn armWait(self: *Context, stream: StreamId, target_seq: u64) Error!bool {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
        if (target_seq == 0) return true;
        const st = try self.requireStream(stream);
        const res = try self.armSlotWait(st, st.timeline_slot, target_seq, true);
        return res.already_done;
    }

    pub fn disarmWait(self: *Context, stream: StreamId, target_seq: u64) void {
        if (target_seq == 0) return;
        const idx = self.resolveStreamIndex(stream);
        const st = &self.streams[idx];
        if (!st.active) return;
        self.semsurf.unregisterWaiter(&self.device, st.timeline_slot, target_seq, &self.wait_event);
    }

    pub fn armEventWait(self: *Context, event: *const Event) Error!bool {
        self.device.last_error = .{};
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (!event.valid or event.context_id != self.device.id) {
            return self.device.fail("invalid event", 0, 0, error.InvalidAllocation);
        }
        if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
        if (!event.recorded) return true;
        const st = try self.requireStream(event.stream);
        const res = try self.armSlotWait(st, event.slot_index, event.target_value, true);
        return res.already_done;
    }

    pub fn disarmEventWait(self: *Context, event: *const Event) void {
        if (!event.valid or !event.recorded or event.context_id != self.device.id) return;
        self.semsurf.unregisterWaiter(&self.device, event.slot_index, event.target_value, &self.wait_event);
    }

    pub fn waitStream(self: *Context, stream: StreamId, target_seq: u64, options: WaitOptions) Error!void {
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        if (target_seq == 0) {
            if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
            return;
        }
        const st = try self.requireStream(stream);
        try self.waitSlot(stream, st.timeline_slot, target_seq, options);
        if (target_seq > st.cached_completed) st.cached_completed = target_seq;
    }

    pub fn waitAll(self: *Context, options: WaitOptions) Error!void {
        if (self.poisoned) return self.device.fail("context poisoned", 0, 0, error.ContextPoisoned);
        for (&self.streams, 0..) |*st, idx| {
            if (!st.active) continue;
            const seq = st.channel.ring.sequence;
            if (seq == 0) continue;
            const sid: StreamId = @fromBackingInt(@intCast(idx));
            try self.waitStream(sid, seq, options);
        }
        if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
    }

    fn waitSlot(
        self: *Context,
        stream: StreamId,
        slot_index: u32,
        target_value: u64,
        options: WaitOptions,
    ) Error!void {
        const timeout_ns = options.timeout_ns orelse self.timeout_ns;

        var fast_iter: u32 = 0;
        while (fast_iter < 64) : (fast_iter += 1) {
            if (self.semsurf.readValue(slot_index) >= target_value) {
                linux.lfence();
                if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
                return;
            }
            if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
            linux.pause();
        }

        const start_ns = linux.monotonicNs() catch {
            return self.quarantineAndDecode(@intCast(self.resolveStreamIndex(stream)), true);
        };

        if (options.spin_ns > 0) {
            while (true) {
                var inner: u32 = 0;
                while (inner < 64) : (inner += 1) {
                    if (self.semsurf.readValue(slot_index) >= target_value) {
                        linux.lfence();
                        if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
                        return;
                    }
                    if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
                    linux.pause();
                }
                const now_ns = linux.monotonicNs() catch {
                    return self.quarantineAndDecode(@intCast(self.resolveStreamIndex(stream)), true);
                };
                const elapsed = now_ns -| start_ns;
                if (elapsed >= timeout_ns) {
                    return self.quarantineAndDecode(@intCast(self.resolveStreamIndex(stream)), true);
                }
                if (elapsed >= options.spin_ns) break;
            }
        }

        const st = try self.requireStream(stream);
        const arm_res = try self.armSlotWait(st, slot_index, target_value, true);
        if (arm_res.already_done) {
            linux.lfence();
            if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
            return;
        }
        defer self.semsurf.unregisterWaiter(&self.device, slot_index, target_value, &self.wait_event);

        while (true) {
            if (self.checkAllNotifiers()) |bad| {
                return self.quarantineAndDecode(bad, false);
            }
            if (self.semsurf.readValue(slot_index) >= target_value) {
                linux.lfence();
                if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
                return;
            }
            const now_ns = linux.monotonicNs() catch {
                return self.quarantineAndDecode(@intCast(self.resolveStreamIndex(stream)), true);
            };
            const elapsed = now_ns -| start_ns;
            if (elapsed >= timeout_ns) {
                return self.quarantineAndDecode(@intCast(self.resolveStreamIndex(stream)), true);
            }
            const remaining = timeout_ns - elapsed;
            const poll_slice = if (arm_res.capped_poll) @min(remaining, @as(u64, 1_000_000)) else remaining;
            switch (linux.pollDescriptor(self.wait_event.fd, poll_slice)) {
                .ready => {
                    _ = self.wait_event.drainEvents();
                },
                .timeout => {
                    if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
                    if (self.semsurf.readValue(slot_index) >= target_value) {
                        linux.lfence();
                        return;
                    }
                    if (arm_res.capped_poll) continue;
                    return self.quarantineAndDecode(@intCast(self.resolveStreamIndex(stream)), true);
                },
                .hangup, .failed => {
                    if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
                    return self.quarantineAndDecode(@intCast(self.resolveStreamIndex(stream)), true);
                },
            }
        }
    }

    const ArmResult = struct {
        already_done: bool,
        capped_poll: bool,
    };

    fn armSlotWait(
        self: *Context,
        st: *StreamState,
        slot_index: u32,
        target_value: u64,
        emit_interrupt: bool,
    ) Error!ArmResult {
        if (self.semsurf.readValue(slot_index) >= target_value) {
            return .{ .already_done = true, .capped_poll = false };
        }
        _ = self.wait_event.drainEvents();

        const reg = try self.semsurf.registerWaiter(&self.device, slot_index, target_value, &self.wait_event);
        if (reg == .already_signaled) {
            return .{ .already_done = true, .capped_poll = false };
        }
        errdefer self.semsurf.unregisterWaiter(&self.device, slot_index, target_value, &self.wait_event);

        if (self.semsurf.readValue(slot_index) >= target_value) {
            self.semsurf.unregisterWaiter(&self.device, slot_index, target_value, &self.wait_event);
            return .{ .already_done = true, .capped_poll = false };
        }

        const has_later_work = (slot_index != st.timeline_slot) or
            (target_value < st.channel.ring.sequence) or
            (st.channel.ring.put_index != st.last_seq_put);

        var capped_poll = false;
        if (emit_interrupt) {
            const slot_va = self.semsurf.slotGpuAddress(slot_index);
            var words: [8]u32 = undefined;
            const acq = abi.gpfifoAcquire64Words(slot_va, target_value);
            const intr = abi.gpfifoNonStallInterruptWords();
            @memcpy(words[0..6], &acq);
            @memcpy(words[6..8], &intr);

            if (has_later_work) {
                if (self.has_wake_stream) {
                    const wake_prior = self.wake_stream.channel.ring.inFlightEntries(self.wake_stream.userdPtr().gp_get);
                    const pushed = self.tryPushWakeWords(&self.wake_stream, &words, false);
                    capped_poll = (!pushed) or (wake_prior > 0);
                } else {
                    capped_poll = true;
                }
            } else {
                const pushed = self.tryPushWakeWords(st, &words, true);
                if (!pushed) {
                    if (self.has_wake_stream) {
                        const wake_prior = self.wake_stream.channel.ring.inFlightEntries(self.wake_stream.userdPtr().gp_get);
                        const wake_pushed = self.tryPushWakeWords(&self.wake_stream, &words, false);
                        capped_poll = (!wake_pushed) or (wake_prior > 0);
                    } else {
                        capped_poll = true;
                    }
                }
            }
        }
        return .{ .already_done = false, .capped_poll = capped_poll };
    }

    fn initStreamSlot(
        self: *Context,
        sid: StreamId,
        is_copy: bool,
        engine_type: u32,
        group: *const device_mod.ChannelGroup,
    ) Error!void {
        const idx = sid.index();
        try self.initStreamStateAt(&self.streams[idx], idx, is_copy, engine_type, group);
    }

    fn initStreamStateAt(
        self: *Context,
        out_state: *StreamState,
        idx: usize,
        is_copy: bool,
        engine_type: u32,
        group: *const device_mod.ChannelGroup,
    ) Error!void {
        const storage_size: usize = if (is_copy) abi.copy_queue_storage_size else abi.compute_queue_storage_size;

        var queue_buf = try self.allocWithOptions(
            storage_size,
            .control_40bit,
            .{ .kind = .system_cached_snooped, .contiguous = false },
            true,
        );
        errdefer self.freeInternal(&queue_buf);

        var userd_mem = try self.device.allocMemoryWithOptions(
            abi.page_size_4k,
            .{ .kind = .system_cached_snooped, .contiguous = true },
        );
        errdefer userd_mem.deinit(&self.device);

        var userd_cpu = try self.device.mapCpu(&userd_mem);
        errdefer userd_cpu.deinit();
        @memset(userd_cpu.mapping, 0);

        var notifier_mem = try self.device.allocMemoryWithOptions(
            abi.notifier_size,
            .{ .kind = .system_cached_snooped, .contiguous = true },
        );
        errdefer notifier_mem.deinit(&self.device);

        var notifier_cpu = try self.device.mapCpu(&notifier_mem);
        errdefer notifier_cpu.deinit();
        @memset(notifier_cpu.mapping, 0);

        const uvm_base = abi.uvm_channel_base + @as(u64, idx) * abi.uvm_channel_length;
        const ce_type: u32 = if (is_copy) engine_type else abi.nv2080_engine_type_copy0;
        var channel = try self.device.createChannel(group, .{
            .notifier_handle = notifier_mem.handle,
            .queue_memory_handle = queue_buf.mem.handle,
            .gpfifo_gpu_address = queue_buf.gpu_address,
            .gpfifo_entries = abi.ring_entries,
            .userd_memory_handle = userd_mem.handle,
            .userd_offset = 0,
            .engine_type = engine_type,
            .alloc_compute_class = !is_copy,
            .copy_engine_type = ce_type,
            .uvm_base = uvm_base,
            .uvm_length = abi.uvm_channel_length,
        });
        errdefer channel.deinit(&self.device);

        try self.semsurf.bindChannel(&self.device, channel.handle, engine_type);
        errdefer self.semsurf.unbindChannel(&self.device, channel.handle, engine_type);

        const rc_event_handle = try self.device.attachOsEvent(
            &self.wait_event,
            channel.handle,
            abi.nvc56f_notifiers_rc,
        );
        errdefer self.device.rmFreeObject(channel.handle, rc_event_handle);

        const initial_seq: u64 = if (idx < max_streams)
            @max(self.stream_slot_sequences[idx], self.semsurf.readValue(@intCast(idx)))
        else
            0;
        channel.ring.sequence = initial_seq;

        out_state.* = .{
            .active = true,
            .is_copy = is_copy,
            .engine_type = engine_type,
            .timeline_slot = @intCast(idx),
            .channel = channel,
            .queue_buffer = queue_buf,
            .userd_mem = userd_mem,
            .userd_cpu = userd_cpu,
            .notifier_mem = notifier_mem,
            .notifier_cpu = notifier_cpu,
            .rc_event_handle = rc_event_handle,
            .cached_completed = initial_seq,
            .last_seq_put = 0,
            .uvm_channel_base = uvm_base,
        };
    }

    fn deinitStreamState(self: *Context, st: *StreamState) void {
        if (!st.active) return;
        if (st.timeline_slot < max_streams) {
            const observed: u64 = if (!self.poisoned and self.semsurf.isValid())
                self.semsurf.readValue(st.timeline_slot)
            else
                0;
            self.stream_slot_sequences[st.timeline_slot] = @max(
                self.stream_slot_sequences[st.timeline_slot],
                @max(st.channel.ring.sequence, observed),
            );
        }
        if (!self.poisoned and self.semsurf.isValid()) {
            self.semsurf.unbindChannel(&self.device, st.channel.handle, st.engine_type);
        }
        if (st.rc_event_handle != 0 and st.channel.isValid()) {
            self.device.rmFreeObject(st.channel.handle, st.rc_event_handle);
            st.rc_event_handle = 0;
        }
        st.channel.deinit(&self.device);
        if (st.queue_buffer.isValid()) {
            self.freeInternal(&st.queue_buffer);
        }
        st.userd_cpu.deinit();
        if (!self.poisoned) {
            st.userd_mem.deinit(&self.device);
        } else {
            st.userd_mem = .{};
        }
        st.notifier_cpu.deinit();
        if (!self.poisoned) {
            st.notifier_mem.deinit(&self.device);
        } else {
            st.notifier_mem = .{};
        }
        st.* = .{};
    }

    fn resolveStreamIndex(self: *const Context, stream: StreamId) usize {
        if (stream == .copy and !self.has_async_copy_stream) return 0;
        return stream.index();
    }

    fn requireStream(self: *Context, stream: StreamId) Error!*StreamState {
        const idx = self.resolveStreamIndex(stream);
        if (idx >= max_streams or !self.streams[idx].active) {
            return self.device.fail("inactive stream", @intCast(idx), 0, error.InvalidDevice);
        }
        return &self.streams[idx];
    }

    fn streamHasPendingWork(self: *Context, st: *StreamState) bool {
        const prev_seq = st.channel.ring.sequence;
        if (prev_seq <= st.cached_completed) return false;
        const cur = self.semsurf.readValue(st.timeline_slot);
        if (cur > st.cached_completed) st.cached_completed = cur;
        return cur < prev_seq;
    }

    fn ensureTimelineSlotSpace(self: *Context, stream: StreamId, st: *StreamState) Error!void {
        const submitted = st.channel.ring.sequence;
        if (submitted -| st.cached_completed >= abi.max_user_in_flight_entries) {
            const cur = self.semsurf.readValue(st.timeline_slot);
            if (cur > st.cached_completed) st.cached_completed = cur;
            if (submitted -| st.cached_completed >= abi.max_user_in_flight_entries) {
                const wait_target = submitted - (abi.max_user_in_flight_entries - 1);
                try self.waitStream(stream, wait_target, .{});
            }
        }
        try self.ensureGpfifoSpace(st);
    }

    fn ensureGpfifoSpace(self: *Context, st: *StreamState) Error!void {
        return self.ensureGpfifoSpaceCount(st, 1);
    }

    fn ensureGpfifoSpaceCount(self: *Context, st: *StreamState, needed: u32) Error!void {
        const userd = st.userdPtr();
        if (st.channel.ring.inFlightEntries(userd.gp_get) + needed <= abi.max_user_in_flight_entries) return;

        const start_ns = linux.monotonicNs() catch {
            return self.quarantineAndDecode(@intCast(st.timeline_slot), true);
        };
        while (st.channel.ring.inFlightEntries(userd.gp_get) + needed > abi.max_user_in_flight_entries) {
            if (self.checkAllNotifiers()) |bad| return self.quarantineAndDecode(bad, false);
            const now_ns = linux.monotonicNs() catch {
                return self.quarantineAndDecode(@intCast(st.timeline_slot), true);
            };
            if (now_ns -| start_ns >= self.timeout_ns) {
                return self.quarantineAndDecode(@intCast(st.timeline_slot), true);
            }
            linux.pause();
        }
    }

    fn pushIndirectBatch(
        self: *Context,
        st: *StreamState,
        prolog: []const u32,
        indirect_gpu_addr: u64,
        indirect_words: u21,
        epilog: []const u32,
    ) Error!void {
        std.debug.assert(prolog.len <= abi.cmd_slot_words);
        std.debug.assert(epilog.len > 0 and epilog.len <= abi.cmd_slot_words);
        const total_entries: u32 = (if (prolog.len != 0) @as(u32, 1) else 0) + 2;
        try self.ensureGpfifoSpaceCount(st, total_entries);

        const base = st.queue_buffer.cpu.mapping;
        const ring_ptr: [*]volatile u64 = @ptrCast(@alignCast(base.ptr));

        if (prolog.len != 0) {
            const gp_slot = st.channel.ring.currentSlot();
            const cmd_off = abi.cmd_ring_offset + @as(usize, gp_slot) * abi.cmd_slot_bytes;
            const cmd_dst: [*]volatile u32 = @ptrCast(@alignCast(base.ptr + cmd_off));
            for (prolog, 0..) |w, i| cmd_dst[i] = w;
            const cmd_gpu_addr = st.queue_buffer.gpu_address + cmd_off;
            ring_ptr[gp_slot] = abi.gpfifoEntry(cmd_gpu_addr, @intCast(prolog.len)) catch {
                return self.device.fail("build prolog GPFIFO entry", 0, 0, error.InvalidLaunchDimensions);
            };
            _ = st.channel.ring.advancePut();
        }

        const mid_slot = st.channel.ring.currentSlot();
        ring_ptr[mid_slot] = abi.gpfifoEntry(indirect_gpu_addr, indirect_words) catch {
            return self.device.fail("build indirect GPFIFO entry", 0, 0, error.InvalidLaunchDimensions);
        };
        _ = st.channel.ring.advancePut();

        const epi_slot = st.channel.ring.currentSlot();
        const epi_off = abi.cmd_ring_offset + @as(usize, epi_slot) * abi.cmd_slot_bytes;
        const epi_dst: [*]volatile u32 = @ptrCast(@alignCast(base.ptr + epi_off));
        for (epilog, 0..) |w, i| epi_dst[i] = w;
        const epi_gpu_addr = st.queue_buffer.gpu_address + epi_off;
        ring_ptr[epi_slot] = abi.gpfifoEntry(epi_gpu_addr, @intCast(epilog.len)) catch {
            return self.device.fail("build epilog GPFIFO entry", 0, 0, error.InvalidLaunchDimensions);
        };
        linux.sfence();

        st.compute_tail = false;
        _ = st.channel.ring.advance();
        st.last_seq_put = st.channel.ring.put_index;
        st.userdPtr().gp_put = st.channel.ring.currentSlot();
        linux.sfence();
        self.device.ringDoorbell(st.channel.token);
    }

    fn tryPushWakeWords(self: *Context, st: *StreamState, words: []const u32, keep_seq_put_aligned: bool) bool {
        std.debug.assert(words.len > 0 and words.len <= abi.cmd_slot_words);
        const userd = st.userdPtr();
        if (st.channel.ring.inFlightEntries(userd.gp_get) >= abi.max_in_flight_entries) {
            return false;
        }
        const base = st.queue_buffer.cpu.mapping;
        const gp_slot = st.channel.ring.currentSlot();
        const cmd_off = abi.cmd_ring_offset + @as(usize, gp_slot) * abi.cmd_slot_bytes;
        const cmd_dst: [*]volatile u32 = @ptrCast(@alignCast(base.ptr + cmd_off));
        for (words, 0..) |w, i| cmd_dst[i] = w;

        const cmd_gpu_addr = st.queue_buffer.gpu_address + cmd_off;
        const entry = abi.gpfifoEntry(cmd_gpu_addr, @intCast(words.len)) catch return false;

        const ring_ptr: [*]volatile u64 = @ptrCast(@alignCast(base.ptr));
        ring_ptr[gp_slot] = entry;
        linux.sfence();

        const next_put = st.channel.ring.advancePut();
        if (keep_seq_put_aligned) st.last_seq_put = st.channel.ring.put_index;
        userd.gp_put = next_put;
        linux.sfence();
        self.device.ringDoorbell(st.channel.token);
        return true;
    }

    fn pushRawWords(self: *Context, st: *StreamState, words: []const u32, advance_sequence: bool) Error!void {
        std.debug.assert(words.len > 0 and words.len <= abi.cmd_slot_words);
        try self.ensureGpfifoSpace(st);

        const base = st.queue_buffer.cpu.mapping;
        const gp_slot = st.channel.ring.currentSlot();
        const cmd_off = abi.cmd_ring_offset + @as(usize, gp_slot) * abi.cmd_slot_bytes;
        const cmd_dst: [*]volatile u32 = @ptrCast(@alignCast(base.ptr + cmd_off));
        for (words, 0..) |w, i| cmd_dst[i] = w;

        const cmd_gpu_addr = st.queue_buffer.gpu_address + cmd_off;
        const entry = abi.gpfifoEntry(cmd_gpu_addr, @intCast(words.len)) catch {
            return self.device.fail("build GPFIFO entry", 0, 0, error.InvalidLaunchDimensions);
        };

        const ring_ptr: [*]volatile u64 = @ptrCast(@alignCast(base.ptr));
        ring_ptr[gp_slot] = entry;
        linux.sfence();

        const next_put = if (advance_sequence) blk: {
            st.compute_tail = false;
            _ = st.channel.ring.advance();
            st.last_seq_put = st.channel.ring.put_index;
            break :blk st.channel.ring.currentSlot();
        } else st.channel.ring.advancePut();

        st.userdPtr().gp_put = next_put;
        linux.sfence();
        self.device.ringDoorbell(st.channel.token);
    }

    fn checkAllNotifiers(self: *const Context) ?u8 {
        for (&self.streams, 0..) |*st, idx| {
            if (!st.active) continue;
            if (st.notifierPtr().status != 0) return @intCast(idx);
        }
        return null;
    }

    fn quarantineAndDecode(self: *Context, hint_stream: u8, is_timeout: bool) Error {
        self.poisoned = true;
        var syn: FaultSyndrome = .{ .valid = true };

        for (&self.streams, 0..) |*st, idx| {
            if (!st.active) continue;
            syn.active_stream_mask |= (@as(u16, 1) << @intCast(idx));
            syn.last_completed_sequences[idx] = self.semsurf.readValue(st.timeline_slot);
        }

        const faulty_idx: usize = if (self.checkAllNotifiers()) |bad| bad else @min(hint_stream, max_streams - 1);
        const st = &self.streams[faulty_idx];
        syn.stream_index = @intCast(faulty_idx);
        if (st.active) {
            syn.channel_handle = st.channel.handle;
            syn.engine_id = st.engine_type;
            const not_ptr = st.notifierPtr();
            if (not_ptr.status != 0) {
                syn.rc_error_code = not_ptr.info32;
                syn.rc_error_class = abi.RcErrorClass.fromCode(not_ptr.info32);
            }
        }

        var uvm_rec = self.uvm_fault_tracker.flushAndDrain();
        if (!uvm_rec.valid and self.uvm_fault_tracker.isValid()) {
            var retries: u32 = 0;
            while (retries < 50 and !uvm_rec.valid) : (retries += 1) {
                linux.pause();
                uvm_rec = self.uvm_fault_tracker.flushAndDrain();
            }
        }
        if (uvm_rec.valid) {
            syn.fault_va = uvm_rec.fault_va;
            syn.access_kind = uvm_rec.access_kind;
            syn.uvm_fault_type = uvm_rec.fault_type;
            syn.uvm_fatal_reason = uvm_rec.fatal_reason;
            syn.mmu_client_id = uvm_rec.client_id;
            syn.mmu_client_type = uvm_rec.client_type;
            syn.fault_gpu_timestamp_ns = uvm_rec.gpu_timestamp_ns;
        }

        if (st.active) {
            if (st.channel.getMmuFaultInfo(&self.device)) |rm_info| {
                const rm_va = (@as(u64, rm_info.addr_hi) << 32) | @as(u64, rm_info.addr_lo);
                if (syn.fault_va == 0 and rm_va != 0) {
                    syn.fault_va = rm_va;
                }
                syn.shader_pc = rm_info.shader_program_va[abi.nv906f_ctrl_mmu_fault_shader_type_compute];
            }
        }

        _ = self.wait_event.drainEvents();
        self.last_fault = syn;

        if (syn.rc_error_code != 0 or uvm_rec.valid or !is_timeout) {
            return self.device.fail("GPU channel fault", syn.rc_error_code, 0, error.ChannelFault);
        }
        return self.device.fail("GPU completion timeout", 0, 0, error.CompletionTimeout);
    }

    fn allocVa(self: *Context, domain: va.VaDomain, size: u64, alignment: u64) Error!u64 {
        const res = switch (domain) {
            .control_40bit => self.control_va.alloc(size, alignment),
            .data_49bit => self.data_va.alloc(size, alignment),
        };
        return res catch |err| switch (err) {
            error.AddressSpaceExhausted => self.device.fail("GPU VA range exhausted", 0, 0, error.AddressSpaceExhausted),
            error.AllocationLimitReached => self.device.fail("GPU VA live allocation limit reached", 0, 0, error.AddressSpaceExhausted),
            else => self.device.fail("invalid GPU VA request", 0, 0, error.InvalidAllocation),
        };
    }

    fn freeVa(self: *Context, domain: va.VaDomain, address: u64, size: u64) void {
        switch (domain) {
            .control_40bit => self.control_va.free(address, size) catch unreachable,
            .data_49bit => self.data_va.free(address, size) catch unreachable,
        }
    }
};

pub fn flushDeviceWrites(slice: []const u8) void {
    linux.sfence();
    if (slice.len != 0) {
        const tail: *const volatile u8 = &slice[slice.len - 1];
        _ = tail.*;
        linux.lfence();
    }
}
