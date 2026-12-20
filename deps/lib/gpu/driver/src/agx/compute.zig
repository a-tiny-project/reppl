const std = @import("std");
const abi = @import("abi.zig");
const archive = @import("archive.zig");
const encode = @import("encode.zig");
const iokit = @import("iokit.zig");
const memory = @import("memory.zig");
const queue_mod = @import("queue.zig");

pub const Error = abi.Error;
pub const Stamp = abi.Stamp;
pub const KernelImage = archive.KernelImage;
pub const Dimensions = encode.Dimensions;
pub const Buffer = memory.Buffer;
pub const IOSurface = memory.IOSurface;
pub const CommandQueue = queue_mod.CommandQueue;
pub const Completion = queue_mod.Completion;
pub const SharedEvent = queue_mod.SharedEvent;

pub const Shader = struct {
    image: KernelImage,
    shader_gpu: u64,
};

pub const InlineScalar = struct {
    buffer_index: u32,
    bytes: [16]u8 = @splat(0),
    len: u8 = 0,

    pub fn fromU32(buffer_index: u32, val: u32) InlineScalar {
        var s: InlineScalar = .{ .buffer_index = buffer_index, .len = 4 };
        std.mem.writeInt(u32, s.bytes[0..4], val, .little);
        return s;
    }

    pub fn fromU64(buffer_index: u32, val: u64) InlineScalar {
        var s: InlineScalar = .{ .buffer_index = buffer_index, .len = 8 };
        std.mem.writeInt(u64, s.bytes[0..8], val, .little);
        return s;
    }

    pub fn fromBytes(buffer_index: u32, data: []const u8) Error!InlineScalar {
        if (data.len == 0 or data.len > 16) return error.InvalidArgument;
        var s: InlineScalar = .{ .buffer_index = buffer_index, .len = @intCast(data.len) };
        @memcpy(s.bytes[0..data.len], data);
        return s;
    }
};

pub const Dispatch = struct {
    shader: Shader,
    buffers: [abi.max_bindings]u64 = @splat(0),
    inline_scalars: []const InlineScalar = &.{},
    groups: Dimensions = .{},
    threads_per_group: Dimensions = .{},
};

pub const Config = struct {
    code_bytes: u64 = 0x100000,
    label: []const u8 = "tiny-sys-agx",
};

pub const baked_arg_table_bytes: usize = 256;
pub const baked_sys_dim_bytes: usize = 32;
pub const baked_scalar_stride: usize = 16;
pub const baked_dispatch_data_bytes: usize = baked_arg_table_bytes + baked_sys_dim_bytes;
pub const max_baked_resident_buffers: usize = abi.max_segment_resources - 6;

pub const BakedChainStorage = struct {
    helper_buffer: Buffer,
    helper_offset: usize = 0,
    helper_len: usize,
    stream_buffer: Buffer,
    stream_offset: usize = 0,
    stream_len: usize,
    data_buffer: Buffer,
    data_offset: usize = 0,
    data_len: usize,
};

pub const BakedChain = struct {
    helper_handle: u32 = 0,
    stream_handle: u32 = 0,
    data_handle: u32 = 0,
    stream_start_gpu: u64 = 0,
    stream_end_gpu: u64 = 0,
    data_cpu: []u8 = &.{},
    helper_bytes_used: usize = 0,
    stream_bytes_used: usize = 0,
    data_bytes_used: usize = 0,
    dispatch_count: u32 = 0,
    resident_handles: [max_baked_resident_buffers]u32 = @splat(0),
    resident_count: u8 = 0,
    last_stamp: Stamp = 0,
    queue_handle: u32 = 0,

    pub fn isValid(self: *const BakedChain) bool {
        return self.queue_handle != 0 and self.stream_handle != 0 and self.dispatch_count != 0;
    }

    pub fn dataSlice(self: *BakedChain) []u8 {
        return self.data_cpu[0..self.data_bytes_used];
    }
};

pub const BakedChainBuilder = struct {
    code_gpu: u64,
    queue_handle: u32,
    helper_handle: u32,
    helper_gpu: u64,
    helper_cpu: []u8,
    helper_cursor: usize = 0,
    stream_handle: u32,
    stream_gpu: u64,
    stream_cpu: []u8,
    stream_cursor: usize = 0,
    data_handle: u32,
    data_gpu: u64,
    data_cpu: []u8,
    data_cursor: usize = 0,
    dispatch_count: u32 = 0,
    resident_handles: [max_baked_resident_buffers]u32 = @splat(0),
    resident_count: u8 = 0,

    pub fn init(code_gpu: u64, queue_handle: u32, storage: BakedChainStorage) Error!BakedChainBuilder {
        if (storage.helper_buffer.handle == 0 or
            storage.stream_buffer.handle == 0 or
            storage.data_buffer.handle == 0)
        {
            return error.InvalidArgument;
        }
        if ((storage.helper_offset & 63) != 0 or
            (storage.stream_offset & 63) != 0 or
            (storage.data_offset & 15) != 0)
        {
            return error.InvalidArgument;
        }
        const helper_all = storage.helper_buffer.bytes();
        const stream_all = storage.stream_buffer.bytes();
        const data_all = storage.data_buffer.bytes();
        if (storage.helper_offset > helper_all.len or storage.helper_len > helper_all.len - storage.helper_offset) {
            return error.BufferTooSmall;
        }
        if (storage.stream_offset > stream_all.len or storage.stream_len > stream_all.len - storage.stream_offset) {
            return error.BufferTooSmall;
        }
        if (storage.data_offset > data_all.len or storage.data_len > data_all.len - storage.data_offset) {
            return error.BufferTooSmall;
        }
        const helper_gpu = storage.helper_buffer.gpu + storage.helper_offset;
        if (helper_gpu < code_gpu or ((helper_gpu - code_gpu) & 63) != 0) {
            return error.InvalidArgument;
        }
        return .{
            .code_gpu = code_gpu,
            .queue_handle = queue_handle,
            .helper_handle = storage.helper_buffer.handle,
            .helper_gpu = helper_gpu,
            .helper_cpu = helper_all[storage.helper_offset..][0..storage.helper_len],
            .stream_handle = storage.stream_buffer.handle,
            .stream_gpu = storage.stream_buffer.gpu + storage.stream_offset,
            .stream_cpu = stream_all[storage.stream_offset..][0..storage.stream_len],
            .data_handle = storage.data_buffer.handle,
            .data_gpu = storage.data_buffer.gpu + storage.data_offset,
            .data_cpu = data_all[storage.data_offset..][0..storage.data_len],
        };
    }

    pub fn addResidentHandle(self: *BakedChainBuilder, handle: u32) Error!void {
        if (handle == 0) return error.InvalidArgument;
        if (handle == self.helper_handle or handle == self.stream_handle or handle == self.data_handle) return;
        for (self.resident_handles[0..self.resident_count]) |existing| {
            if (existing == handle) return;
        }
        if (self.resident_count >= max_baked_resident_buffers) return error.TooManyResources;
        self.resident_handles[self.resident_count] = handle;
        self.resident_count += 1;
    }

    pub fn push(
        self: *BakedChainBuilder,
        dd: Dispatch,
        resident_buffers: []const Buffer,
        scalar_offsets_out: ?[]usize,
    ) Error!void {
        if (dd.shader.shader_gpu == 0 or !dd.groups.valid() or !dd.threads_per_group.valid()) {
            return error.InvalidArgument;
        }
        if (scalar_offsets_out) |out| {
            if (out.len < dd.inline_scalars.len) return error.BufferTooSmall;
        }
        for (resident_buffers) |rb| {
            try self.addResidentHandle(rb.handle);
        }

        var bindings = dd.buffers;
        for (dd.inline_scalars, 0..) |sc, si| {
            if (sc.buffer_index >= abi.max_bindings or sc.len == 0 or sc.len > baked_scalar_stride) {
                return error.InvalidArgument;
            }
            if (self.data_cursor + baked_scalar_stride > self.data_cpu.len) return error.BufferTooSmall;
            @memset(self.data_cpu[self.data_cursor..][0..baked_scalar_stride], 0);
            @memcpy(self.data_cpu[self.data_cursor..][0..sc.len], sc.bytes[0..sc.len]);
            bindings[sc.buffer_index] = self.data_gpu + self.data_cursor;
            if (scalar_offsets_out) |out| out[si] = self.data_cursor;
            self.data_cursor += baked_scalar_stride;
        }

        if (self.data_cursor + baked_dispatch_data_bytes > self.data_cpu.len) return error.BufferTooSmall;
        const sys_dim_off = self.data_cursor;
        @memset(self.data_cpu[sys_dim_off..][0..baked_sys_dim_bytes], 0);
        std.mem.writeInt(u32, self.data_cpu[sys_dim_off + 0 ..][0..4], dd.groups.x, .little);
        std.mem.writeInt(u32, self.data_cpu[sys_dim_off + 4 ..][0..4], dd.groups.y, .little);
        std.mem.writeInt(u32, self.data_cpu[sys_dim_off + 8 ..][0..4], dd.groups.z, .little);
        std.mem.writeInt(u32, self.data_cpu[sys_dim_off + 16 ..][0..4], dd.threads_per_group.x, .little);
        std.mem.writeInt(u32, self.data_cpu[sys_dim_off + 20 ..][0..4], dd.threads_per_group.y, .little);
        std.mem.writeInt(u32, self.data_cpu[sys_dim_off + 24 ..][0..4], dd.threads_per_group.z, .little);
        bindings[abi.sys_buf_groups] = self.data_gpu + sys_dim_off;
        bindings[abi.sys_buf_tpg] = self.data_gpu + sys_dim_off + 16;
        self.data_cursor += baked_sys_dim_bytes;

        const arg_table_off = self.data_cursor;
        @memset(self.data_cpu[arg_table_off..][0..baked_arg_table_bytes], 0);
        for (dd.shader.image.buffers()) |b| {
            if (b.buffer_index >= abi.max_bindings) return error.UnsupportedKernel;
            if (b.word_offset > 62) return error.BufferTooSmall;
            const boff = @as(usize, b.word_offset) * 4;
            std.mem.writeInt(u64, self.data_cpu[arg_table_off + boff ..][0..8], bindings[b.buffer_index], .little);
        }
        self.data_cursor += baked_arg_table_bytes;

        if (self.helper_cursor >= self.helper_cpu.len) return error.BufferTooSmall;
        const pwritten = try encode.encodePreamble(
            self.helper_cpu[self.helper_cursor..],
            &dd.shader.image,
            dd.shader.shader_gpu,
            self.data_gpu + arg_table_off,
            &bindings,
        );
        const next_helper = (self.helper_cursor + pwritten + 63) & ~@as(usize, 63);
        if (next_helper > self.helper_cpu.len) return error.BufferTooSmall;
        if (next_helper > self.helper_cursor + pwritten) {
            @memset(self.helper_cpu[self.helper_cursor + pwritten .. next_helper], 0);
        }
        self.stream_cursor += try encode.encodeCdmDispatch(
            self.stream_cpu[self.stream_cursor..],
            &dd.shader.image,
            self.helper_gpu + self.helper_cursor,
            self.code_gpu,
            dd.groups,
            dd.threads_per_group,
        );
        self.helper_cursor = next_helper;
        self.dispatch_count += 1;
    }

    pub fn finish(self: *BakedChainBuilder) Error!BakedChain {
        if (self.dispatch_count == 0) return error.InvalidArgument;
        const term_len = try encode.encodeCdmTerminate(self.stream_cpu[self.stream_cursor..]);
        iokit.memoryBarrier();
        return .{
            .helper_handle = self.helper_handle,
            .stream_handle = self.stream_handle,
            .data_handle = self.data_handle,
            .stream_start_gpu = self.stream_gpu,
            .stream_end_gpu = self.stream_gpu + self.stream_cursor,
            .data_cpu = self.data_cpu[0..self.data_cursor],
            .helper_bytes_used = self.helper_cursor,
            .stream_bytes_used = self.stream_cursor + term_len,
            .data_bytes_used = self.data_cursor,
            .dispatch_count = self.dispatch_count,
            .resident_handles = self.resident_handles,
            .resident_count = self.resident_count,
            .last_stamp = 0,
            .queue_handle = self.queue_handle,
        };
    }
};

const SubmissionSlot = struct {
    aux: Buffer = .{},
    helper: Buffer = .{},
    stream: Buffer = .{},
    arg: Buffer = .{},

    fn init(conn: queue_mod.Connection) Error!SubmissionSlot {
        var slot: SubmissionSlot = .{};
        errdefer slot.free(conn);
        slot.aux = try Buffer.allocate(conn, 0x20000, .aux);
        slot.helper = try Buffer.allocate(conn, 0x8000, .helper);
        slot.stream = try Buffer.allocate(conn, 0x8000, .stream);
        slot.arg = try Buffer.allocate(conn, 0xa980, .arg);
        @memset(slot.aux.bytes(), 0);
        @memset(slot.helper.bytes(), 0);
        @memset(slot.stream.bytes(), 0);
        @memset(slot.arg.bytes(), 0);
        return slot;
    }

    fn free(self: *SubmissionSlot, conn: queue_mod.Connection) void {
        self.arg.free(conn);
        self.stream.free(conn);
        self.helper.free(conn);
        self.aux.free(conn);
        self.* = .{};
    }
};

pub const ComputeContext = struct {
    queue: CommandQueue = .{},
    code: Buffer = .{},
    slots: [abi.max_in_flight_slots]SubmissionSlot = @splat(.{}),
    code_cursor: usize = 0x100,

    pub fn init() Error!ComputeContext {
        return initWith(.{});
    }

    pub fn initWith(cfg: Config) Error!ComputeContext {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        if (cfg.code_bytes < 0x10000) return error.InvalidArgument;
        var ctx: ComputeContext = .{};
        ctx.queue = try CommandQueue.openWithLabel(cfg.label);
        errdefer ctx.deinit();

        ctx.code = try Buffer.allocate(ctx.queue.conn, cfg.code_bytes, .code_rx);
        @memset(ctx.code.bytes(), 0);
        for (0..abi.max_in_flight_slots) |i| {
            ctx.slots[i] = try SubmissionSlot.init(ctx.queue.conn);
        }
        ctx.code_cursor = 0x100;
        return ctx;
    }

    pub fn deinit(self: *ComputeContext) void {
        if (comptime !abi.supported) return;
        if (!self.queue.quarantined) {
            self.queue.waitIdle(5000) catch {};
        }
        if (self.queue.quarantined) return;
        if (self.queue.conn.port != 0) {
            for (0..abi.max_in_flight_slots) |i| {
                self.slots[i].free(self.queue.conn);
            }
            self.code.free(self.queue.conn);
        }
        self.queue.deinit();
        self.* = .{};
    }

    pub fn allocBuffer(self: *const ComputeContext, size: u64) Error!Buffer {
        if (self.queue.quarantined) return error.Quarantined;
        return Buffer.allocate(self.queue.conn, size, .data_rw);
    }

    pub fn allocHelperBuffer(self: *const ComputeContext, size: u64) Error!Buffer {
        if (self.queue.quarantined) return error.Quarantined;
        return Buffer.allocate(self.queue.conn, size, .helper);
    }

    pub fn allocStreamBuffer(self: *const ComputeContext, size: u64) Error!Buffer {
        if (self.queue.quarantined) return error.Quarantined;
        return Buffer.allocate(self.queue.conn, size, .stream);
    }

    pub fn allocAlias(self: *const ComputeContext, parent: Buffer, offset: u64) Error!Buffer {
        if (self.queue.quarantined) return error.Quarantined;
        return Buffer.allocateAlias(self.queue.conn, parent, offset);
    }

    pub fn importIOSurface(self: *const ComputeContext, surface: IOSurface) Error!Buffer {
        if (self.queue.quarantined) return error.Quarantined;
        return Buffer.fromIOSurface(self.queue.conn, surface);
    }

    pub fn freeBuffer(self: *const ComputeContext, buf: *Buffer) void {
        if (self.queue.quarantined) return;
        buf.free(self.queue.conn);
    }

    pub fn loadKernel(self: *ComputeContext, image: KernelImage) Error!Shader {
        if (self.queue.quarantined) return error.Quarantined;
        if (image.main_code.len == 0) return error.InvalidArgument;
        const full_code = if (image.code_bytes.len != 0) image.code_bytes else image.main_code;
        const entry_off = if (image.code_bytes.len != 0) image.main_offset else 0;
        if (entry_off > full_code.len or image.main_code.len > full_code.len - entry_off) {
            return error.InvalidArgument;
        }
        var base = (self.code_cursor + 63) & ~@as(usize, 63);
        const rem = (base + entry_off) & 63;
        if (rem != 0) base += 64 - rem;
        const code_bytes = self.code.bytes();
        if (base > code_bytes.len or full_code.len > code_bytes.len - base) {
            return error.OutOfCodeSpace;
        }
        @memcpy(code_bytes[base..][0..full_code.len], full_code);
        self.code_cursor = (base + full_code.len + 63) & ~@as(usize, 63);
        return .{
            .image = image,
            .shader_gpu = self.code.gpu + base + entry_off,
        };
    }

    pub fn submitAsync(
        self: *ComputeContext,
        dispatches: []const Dispatch,
        resident_buffers: []const Buffer,
        timeout_ms: u32,
    ) Error!Stamp {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        if (self.queue.quarantined) return error.Quarantined;
        if (dispatches.len == 0) return error.InvalidArgument;
        if (dispatches.len > abi.max_dispatches) return error.TooManyDispatches;

        const slot_idx = try self.queue.acquireSlot(timeout_ms);
        const slot = &self.slots[slot_idx];

        const arg_cpu = slot.arg.bytes();
        const helper_cpu = slot.helper.bytes();
        const stream_cpu = slot.stream.bytes();

        var helper_off: usize = 0;
        var arg_table_off: usize = 0x29a0;
        var sys_dim_off: usize = 0x49a0;
        var scalar_off: usize = 0x5000;
        var stream_off: usize = 0;

        for (dispatches) |dd| {
            if (dd.shader.shader_gpu == 0 or !dd.groups.valid() or !dd.threads_per_group.valid()) {
                return error.InvalidArgument;
            }
            var bindings = dd.buffers;
            if (sys_dim_off + 32 > 0x5000 or arg_table_off + 256 > 0x49a0) {
                return error.BufferTooSmall;
            }
            for (dd.inline_scalars) |sc| {
                if (sc.buffer_index >= abi.max_bindings or sc.len == 0 or sc.len > 16) {
                    return error.InvalidArgument;
                }
                if (scalar_off + 16 > arg_cpu.len) return error.BufferTooSmall;
                @memset(arg_cpu[scalar_off..][0..16], 0);
                @memcpy(arg_cpu[scalar_off..][0..sc.len], sc.bytes[0..sc.len]);
                bindings[sc.buffer_index] = slot.arg.gpu + scalar_off;
                scalar_off += 16;
            }
            std.mem.writeInt(u32, arg_cpu[sys_dim_off + 0 ..][0..4], dd.groups.x, .little);
            std.mem.writeInt(u32, arg_cpu[sys_dim_off + 4 ..][0..4], dd.groups.y, .little);
            std.mem.writeInt(u32, arg_cpu[sys_dim_off + 8 ..][0..4], dd.groups.z, .little);
            std.mem.writeInt(u32, arg_cpu[sys_dim_off + 16 ..][0..4], dd.threads_per_group.x, .little);
            std.mem.writeInt(u32, arg_cpu[sys_dim_off + 20 ..][0..4], dd.threads_per_group.y, .little);
            std.mem.writeInt(u32, arg_cpu[sys_dim_off + 24 ..][0..4], dd.threads_per_group.z, .little);
            bindings[abi.sys_buf_groups] = slot.arg.gpu + sys_dim_off;
            bindings[abi.sys_buf_tpg] = slot.arg.gpu + sys_dim_off + 16;
            sys_dim_off += 32;

            @memset(arg_cpu[arg_table_off..][0..256], 0);
            for (dd.shader.image.buffers()) |b| {
                if (b.buffer_index >= abi.max_bindings) return error.UnsupportedKernel;
                if (b.word_offset > 62) return error.BufferTooSmall;
                const boff = @as(usize, b.word_offset) * 4;
                std.mem.writeInt(u64, arg_cpu[arg_table_off + boff ..][0..8], bindings[b.buffer_index], .little);
            }

            if (helper_off >= helper_cpu.len) return error.BufferTooSmall;
            const pwritten = try encode.encodePreamble(
                helper_cpu[helper_off..],
                &dd.shader.image,
                dd.shader.shader_gpu,
                slot.arg.gpu + arg_table_off,
                &bindings,
            );
            const next_helper_off = (helper_off + pwritten + 63) & ~@as(usize, 63);
            if (next_helper_off > helper_cpu.len) return error.BufferTooSmall;
            if (next_helper_off > helper_off + pwritten) {
                @memset(helper_cpu[helper_off + pwritten .. next_helper_off], 0);
            }
            stream_off += try encode.encodeCdmDispatch(
                stream_cpu[stream_off..],
                &dd.shader.image,
                slot.helper.gpu + helper_off,
                self.code.gpu,
                dd.groups,
                dd.threads_per_group,
            );
            helper_off = next_helper_off;
            arg_table_off += 256;
        }
        _ = try encode.encodeCdmTerminate(stream_cpu[stream_off..]);

        var segs: [abi.max_segment_resources]abi.SegmentResource = undefined;
        segs[0] = .{ .handle = slot.helper.handle, .access = 0x20, .flags = 0x01 };
        segs[1] = .{ .handle = slot.stream.handle, .access = 0x20, .flags = 0x01 };
        segs[2] = .{ .handle = self.code.handle, .access = 0x40, .flags = 0x80 };
        segs[3] = .{ .handle = slot.arg.handle, .access = 0x30, .flags = 0x01 };
        segs[4] = .{ .handle = slot.aux.handle, .access = 0x80, .flags = 0x80 };
        var n_segs: usize = 5;
        for (resident_buffers) |rb| {
            if (rb.handle == 0) return error.InvalidArgument;
            var dup = false;
            for (segs[0..n_segs]) |existing| {
                if (existing.handle == rb.handle) {
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                if (n_segs >= abi.max_segment_resources) return error.TooManyResources;
                segs[n_segs] = .{ .handle = rb.handle, .access = 0x80, .flags = 0x03 };
                n_segs += 1;
            }
        }

        const ids = try self.queue.nextSubmissionIds();
        try encode.encodeSegmentList(
            self.queue.segmentBytesForSlot(slot_idx),
            ids.seg_id,
            ids.cmd_id,
            0x330,
            segs[0..n_segs],
        );
        encode.encodeComputeCommand(
            self.queue.commandBytesForSlot(slot_idx),
            ids.cmd_id,
            slot.stream.gpu,
            slot.stream.gpu + stream_off,
            slot.arg.gpu,
            slot.aux.gpu + 0x500,
        );
        return self.queue.submitSlotAsync(slot_idx);
    }

    pub fn submit(
        self: *ComputeContext,
        dispatches: []const Dispatch,
        resident_buffers: []const Buffer,
        timeout_ms: u32,
    ) Error!Completion {
        const stamp = try self.submitAsync(dispatches, resident_buffers, timeout_ms);
        return self.queue.waitForStamp(stamp, timeout_ms);
    }

    pub fn beginBakedChain(self: *const ComputeContext, storage: BakedChainStorage) Error!BakedChainBuilder {
        if (self.queue.quarantined) return error.Quarantined;
        if (self.code.handle == 0 or self.queue.handle == 0) return error.InvalidArgument;
        return BakedChainBuilder.init(self.code.gpu, self.queue.handle, storage);
    }

    pub fn bakeChain(
        self: *const ComputeContext,
        dispatches: []const Dispatch,
        resident_buffers: []const Buffer,
        storage: BakedChainStorage,
    ) Error!BakedChain {
        if (dispatches.len == 0) return error.InvalidArgument;
        var builder = try self.beginBakedChain(storage);
        for (resident_buffers) |rb| {
            try builder.addResidentHandle(rb.handle);
        }
        for (dispatches) |dd| {
            try builder.push(dd, &.{}, null);
        }
        return builder.finish();
    }

    pub fn waitBakedChainIdle(self: *ComputeContext, chain: *const BakedChain, timeout_ms: u32) Error!void {
        if (self.queue.quarantined) return error.Quarantined;
        if (!chain.isValid() or chain.queue_handle != self.queue.handle) return error.InvalidArgument;
        if (chain.last_stamp == 0) return;
        if (try self.isCompleted(chain.last_stamp)) return;
        _ = try self.waitForStamp(chain.last_stamp, timeout_ms);
    }

    pub fn patchBakedChainScalar(
        self: *ComputeContext,
        chain: *BakedChain,
        data_byte_offset: usize,
        bytes: []const u8,
        timeout_ms: u32,
    ) Error!void {
        if (bytes.len == 0 or bytes.len > baked_scalar_stride) return error.InvalidArgument;
        try self.waitBakedChainIdle(chain, timeout_ms);
        const slice = chain.dataSlice();
        if (data_byte_offset > slice.len or baked_scalar_stride > slice.len - data_byte_offset) {
            return error.BufferTooSmall;
        }
        @memset(slice[data_byte_offset..][0..baked_scalar_stride], 0);
        @memcpy(slice[data_byte_offset..][0..bytes.len], bytes);
        iokit.memoryBarrier();
    }

    pub fn submitBakedChainAsync(
        self: *ComputeContext,
        chain: *BakedChain,
        timeout_ms: u32,
    ) Error!Stamp {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        if (self.queue.quarantined) return error.Quarantined;
        if (!chain.isValid() or chain.queue_handle != self.queue.handle) return error.InvalidArgument;

        const slot_idx = try self.queue.acquireSlot(timeout_ms);
        const slot = &self.slots[slot_idx];

        var segs: [abi.max_segment_resources]abi.SegmentResource = undefined;
        segs[0] = .{ .handle = chain.helper_handle, .access = 0x20, .flags = 0x01 };
        segs[1] = .{ .handle = chain.stream_handle, .access = 0x20, .flags = 0x01 };
        segs[2] = .{ .handle = self.code.handle, .access = 0x40, .flags = 0x80 };
        segs[3] = .{ .handle = slot.arg.handle, .access = 0x30, .flags = 0x01 };
        segs[4] = .{ .handle = slot.aux.handle, .access = 0x80, .flags = 0x80 };
        segs[5] = .{ .handle = chain.data_handle, .access = 0x80, .flags = 0x03 };
        const user_count: usize = chain.resident_count;
        for (0..user_count) |i| {
            segs[6 + i] = .{ .handle = chain.resident_handles[i], .access = 0x80, .flags = 0x03 };
        }
        const n_segs = 6 + user_count;

        const ids = try self.queue.nextSubmissionIds();
        try encode.encodeSegmentList(
            self.queue.segmentBytesForSlot(slot_idx),
            ids.seg_id,
            ids.cmd_id,
            0x330,
            segs[0..n_segs],
        );
        encode.encodeComputeCommand(
            self.queue.commandBytesForSlot(slot_idx),
            ids.cmd_id,
            chain.stream_start_gpu,
            chain.stream_end_gpu,
            slot.arg.gpu,
            slot.aux.gpu + 0x500,
        );
        const stamp = try self.queue.submitSlotAsync(slot_idx);
        chain.last_stamp = stamp;
        return stamp;
    }

    pub fn submitBakedChain(
        self: *ComputeContext,
        chain: *BakedChain,
        timeout_ms: u32,
    ) Error!Completion {
        const stamp = try self.submitBakedChainAsync(chain, timeout_ms);
        return self.queue.waitForStamp(stamp, timeout_ms);
    }

    pub fn pollCompletions(self: *ComputeContext) Error!Stamp {
        return self.queue.pollCompletions();
    }

    pub fn isCompleted(self: *ComputeContext, stamp: Stamp) Error!bool {
        return self.queue.isStampCompleted(stamp);
    }

    pub fn waitForStamp(self: *ComputeContext, stamp: Stamp, timeout_ms: u32) Error!Completion {
        return self.queue.waitForStamp(stamp, timeout_ms);
    }

    pub fn waitIdle(self: *ComputeContext, timeout_ms: u32) Error!void {
        return self.queue.waitIdle(timeout_ms);
    }
};
