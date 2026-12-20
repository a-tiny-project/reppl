const std = @import("std");
const sys = @import("sys");
const sys_gpu = @import("gpu_driver");

const drm = sys.drm;
const nvidia = sys_gpu.nvidia;

pub const supported = drm.supported and nvidia.supported;

pub const max_images: u32 = 4;
pub const max_planes: u32 = 4;
pub const max_modifiers: u32 = 64;
pub const max_image_extent: u32 = 16384;
pub const linear_pitch_alignment: u32 = 256;
pub const block_linear_gob_width_bytes: u32 = 64;
pub const block_linear_gob_height_rows: u32 = 8;
pub const vram_alloc_alignment: usize = 65536;
pub const sysmem_alloc_alignment: usize = 4096;

const release_grace_ns: i64 = std.time.ns_per_s;
const fence_timeout_ms: u32 = 5000;

pub const Error = nvidia.Error || drm.Error || error{
    NoDmabufDevice,
    NoSharedModifier,
    InvalidDimensions,
    InvalidImageCount,
    InvalidStride,
    InvalidSourceBuffer,
    FrameAlreadyOpen,
    NoOpenFrame,
    FrameMismatch,
};

pub const Plane = struct {
    offset: u32,
    stride: u32,
};

pub const Dmabuf = struct {
    fd: i32,
    modifier: u64,
    planes: [max_planes]Plane,
    plane_count: u32,
};

pub const Frame = struct {
    index: u32,
    acquire_point: u64,
    release_point: u64,
};

pub const BackingMode = enum {
    auto,
    vram_scanout,
    vram_offscreen,
    sysmem,
};

pub const Desc = struct {
    width: u32,
    height: u32,
    bytes_per_pixel: u32 = 4,
    modifiers: []const u64,
    image_count: u32,
    device: ?drm.DeviceNumber = null,
    backing: BackingMode = .auto,
    prefer_linear: bool = false,
    attach_implicit_fence: bool = true,
};

pub const StreamDependency = struct {
    stream: nvidia.StreamId,
    seq: u64,
};

pub const SubmitOptions = struct {
    row_stride_pixels: u32 = 0,
    src_byte_offset: usize = 0,
    wait_stream: ?StreamDependency = null,
    wait_event: ?*const nvidia.Event = null,
    wait_sync_file: ?i32 = null,
};

pub const NegotiatedLayout = struct {
    modifier: u64,
    block_linear: bool,
    log2_block_height: u4,
    stride_bytes: u32,
    aligned_height: u32,
    pitch_in_blocks: u32,
    alloc_bytes: usize,
};

pub fn preferredLog2BlockHeight(height: u32) u4 {
    var h: u4 = 4;
    while (h > 0 and height <= (block_linear_gob_height_rows << (h - 1))) : (h -= 1) {}
    return h;
}

pub fn negotiateModifier(
    dev_info: drm.nvidia.DevInfo,
    width: u32,
    height: u32,
    bytes_per_pixel: u32,
    offered: []const u64,
    backing: BackingMode,
    prefer_linear: bool,
) Error!NegotiatedLayout {
    if (width == 0 or height == 0 or width > max_image_extent or height > max_image_extent) {
        return error.InvalidDimensions;
    }
    if (bytes_per_pixel == 0 or bytes_per_pixel > 16) {
        return error.InvalidDimensions;
    }
    if (offered.len == 0) return error.NoSharedModifier;

    const row_bytes = std.math.mul(u32, width, bytes_per_pixel) catch return error.InvalidDimensions;
    const allow_block_linear = dev_info.supports_alloc and backing != .sysmem;
    const has_linear = containsModifier(offered, drm.nvidia.linear_modifier);

    if (prefer_linear or backing == .sysmem) {
        if (has_linear) {
            return linearLayout(row_bytes, height, backing);
        }
        if (allow_block_linear) {
            if (selectBlockLinear(dev_info, offered, height)) |chosen| {
                return blockLinearLayout(row_bytes, height, chosen.modifier, chosen.log2_bh);
            }
        }
        return error.NoSharedModifier;
    }

    if (allow_block_linear) {
        if (selectBlockLinear(dev_info, offered, height)) |chosen| {
            return blockLinearLayout(row_bytes, height, chosen.modifier, chosen.log2_bh);
        }
    }
    if (has_linear) {
        return linearLayout(row_bytes, height, backing);
    }
    return error.NoSharedModifier;
}

fn containsModifier(offered: []const u64, wanted: u64) bool {
    for (offered) |mod| {
        if (mod == wanted) return true;
    }
    return false;
}

const ChosenBlockLinear = struct {
    modifier: u64,
    log2_bh: u4,
};

fn selectBlockLinear(
    dev_info: drm.nvidia.DevInfo,
    offered: []const u64,
    height: u32,
) ?ChosenBlockLinear {
    const pref = preferredLog2BlockHeight(height);
    var candidates: [6]u4 = undefined;
    var count: usize = 0;

    var down: i8 = @intCast(pref);
    while (down >= 0) : (down -= 1) {
        candidates[count] = @intCast(down);
        count += 1;
    }
    var up: u8 = @as(u8, pref) + 1;
    while (up <= 5) : (up += 1) {
        candidates[count] = @intCast(up);
        count += 1;
    }

    for (candidates[0..count]) |h| {
        const mod = dev_info.blockLinearModifier(h);
        if (containsModifier(offered, mod)) {
            return .{ .modifier = mod, .log2_bh = h };
        }
    }
    return null;
}

fn linearLayout(row_bytes: u32, height: u32, backing: BackingMode) Error!NegotiatedLayout {
    const stride_bytes = alignForwardU32(row_bytes, linear_pitch_alignment) orelse return error.InvalidDimensions;
    const raw_bytes = std.math.mul(u64, stride_bytes, height) catch return error.InvalidDimensions;
    const align_bytes: u64 = if (backing == .sysmem) sysmem_alloc_alignment else vram_alloc_alignment;
    const aligned_bytes = alignForwardU64(raw_bytes, align_bytes) orelse return error.InvalidDimensions;
    const alloc_bytes = std.math.cast(usize, aligned_bytes) orelse return error.InvalidDimensions;
    return .{
        .modifier = drm.nvidia.linear_modifier,
        .block_linear = false,
        .log2_block_height = 0,
        .stride_bytes = stride_bytes,
        .aligned_height = height,
        .pitch_in_blocks = 0,
        .alloc_bytes = alloc_bytes,
    };
}

fn blockLinearLayout(
    row_bytes: u32,
    height: u32,
    modifier: u64,
    log2_bh: u4,
) Error!NegotiatedLayout {
    const stride_bytes = alignForwardU32(row_bytes, block_linear_gob_width_bytes) orelse return error.InvalidDimensions;
    const block_rows = block_linear_gob_height_rows << log2_bh;
    const aligned_height = alignForwardU32(height, block_rows) orelse return error.InvalidDimensions;
    const raw_bytes = std.math.mul(u64, stride_bytes, aligned_height) catch return error.InvalidDimensions;
    const aligned_bytes = alignForwardU64(raw_bytes, vram_alloc_alignment) orelse return error.InvalidDimensions;
    const alloc_bytes = std.math.cast(usize, aligned_bytes) orelse return error.InvalidDimensions;
    return .{
        .modifier = modifier,
        .block_linear = true,
        .log2_block_height = log2_bh,
        .stride_bytes = stride_bytes,
        .aligned_height = aligned_height,
        .pitch_in_blocks = stride_bytes >> 6,
        .alloc_bytes = alloc_bytes,
    };
}

fn alignForwardU32(value: u32, alignment: u32) ?u32 {
    const mask = alignment - 1;
    const sum = std.math.add(u32, value, mask) catch return null;
    return sum & ~mask;
}

fn alignForwardU64(value: u64, alignment: u64) ?u64 {
    const mask = alignment - 1;
    const sum = std.math.add(u64, value, mask) catch return null;
    return sum & ~mask;
}

pub fn renderNodeForContext(ctx: *const nvidia.Context) Error!drm.DeviceNumber {
    if (comptime !supported) return error.NoDmabufDevice;
    const gpu_id = ctx.deviceInfo().gpu_id;
    if (gpu_id == 0) return error.NoDmabufDevice;
    const discovered = drm.nvidia.openForGpuId(gpu_id) catch |err| switch (err) {
        error.OpenFailed, error.DeviceMismatch => return error.NoDmabufDevice,
        else => return err,
    };
    defer discovered.node.close();
    return discovered.device;
}

pub fn listModifiersForContext(
    ctx: *const nvidia.Context,
    backing: BackingMode,
    out: *[max_modifiers]u64,
) Error![]const u64 {
    if (comptime !supported) return error.NoDmabufDevice;
    const gpu_id = ctx.deviceInfo().gpu_id;
    if (gpu_id == 0) return error.NoDmabufDevice;
    const discovered = drm.nvidia.openForGpuId(gpu_id) catch |err| switch (err) {
        error.OpenFailed, error.DeviceMismatch => return error.NoDmabufDevice,
        else => return err,
    };
    defer discovered.node.close();
    return listSupportedModifiers(discovered.dev_info, backing, out);
}

pub fn listSupportedModifiers(
    dev_info: drm.nvidia.DevInfo,
    backing: BackingMode,
    out: *[max_modifiers]u64,
) []const u64 {
    var count: usize = 0;
    if (dev_info.supports_alloc and backing != .sysmem) {
        var h: i8 = 4;
        while (h >= 0) : (h -= 1) {
            out[count] = dev_info.blockLinearModifier(@intCast(h));
            count += 1;
        }
        out[count] = dev_info.blockLinearModifier(5);
        count += 1;
    }
    out[count] = drm.nvidia.linear_modifier;
    count += 1;
    return out[0..count];
}

const Slot = struct {
    buffer: nvidia.Buffer = .{},
    gem: drm.GemHandle = .{ .handle = 0 },
    dmabuf: Dmabuf = .{
        .fd = -1,
        .modifier = 0,
        .planes = @splat(.{ .offset = 0, .stride = 0 }),
        .plane_count = 0,
    },
    timeline: drm.Syncobj = .{ .handle = 0 },
    timeline_fd: i32 = -1,
    uses: u64 = 0,
    last_copy_seq: u64 = 0,
};

pub const Target = struct {
    ctx: *nvidia.Context,
    node: drm.RenderNode,
    device: drm.DeviceNumber,
    dev_info: drm.nvidia.DevInfo,
    copy_stream: nvidia.StreamId,
    copy_fence_ctx: drm.nvidia.FenceContext,
    acquire_event: nvidia.Event,
    acquire_fence_ctx: drm.nvidia.FenceContext,
    acquire_value: u64,
    width: u32,
    height: u32,
    bytes_per_pixel: u32,
    layout: NegotiatedLayout,
    attach_implicit_fence: bool,
    slots: [max_images]Slot,
    count: u32,
    next: u32,
    open: ?Frame,

    pub fn create(ctx: *nvidia.Context, desc: Desc) Error!Target {
        if (comptime !supported) return error.NoDmabufDevice;
        if (desc.image_count == 0 or desc.image_count > max_images) return error.InvalidImageCount;
        if (desc.width == 0 or desc.height == 0 or desc.width > max_image_extent or desc.height > max_image_extent) {
            return error.InvalidDimensions;
        }
        if (desc.bytes_per_pixel == 0 or desc.bytes_per_pixel > 16) return error.InvalidDimensions;

        const gpu_id = ctx.deviceInfo().gpu_id;
        if (gpu_id == 0) return error.NoDmabufDevice;

        const opened = try openMatchingNode(gpu_id, desc.device);
        const node = opened.node;
        errdefer node.close();

        const dev_info = opened.dev_info;
        if (!dev_info.supports_sync_fd or !dev_info.supports_semsurf) return error.Unsupported;
        if (!(try drm.nvidia.dmabufSupported(node))) return error.Unsupported;
        if (!(try drm.nvidia.fenceSupported(node))) return error.Unsupported;

        const layout = try negotiateModifier(
            dev_info,
            desc.width,
            desc.height,
            desc.bytes_per_pixel,
            desc.modifiers,
            desc.backing,
            desc.prefer_linear,
        );

        const copy_stream: nvidia.StreamId = if (ctx.hasAsyncCopyStream()) .copy else .compute_0;
        const ss_info = ctx.semaphoreSurfaceInfo();
        if (ss_info.h_client == 0 or ss_info.h_semsurf == 0 or ss_info.size == 0) {
            return error.NoDmabufDevice;
        }

        const copy_slot = ctx.streamTimelineSlot(copy_stream);
        const copy_fence_ctx = try drm.nvidia.createSemsurfFenceCtx(
            node,
            copy_slot,
            ss_info.h_client,
            ss_info.h_semsurf,
            ss_info.size,
        );
        errdefer drm.nvidia.destroySemsurfFenceCtx(node, copy_fence_ctx);

        var acquire_event = try ctx.allocEvent();
        errdefer ctx.freeEvent(&acquire_event);

        const acquire_fence_ctx = try drm.nvidia.createSemsurfFenceCtx(
            node,
            acquire_event.slot_index,
            ss_info.h_client,
            ss_info.h_semsurf,
            ss_info.size,
        );
        errdefer drm.nvidia.destroySemsurfFenceCtx(node, acquire_fence_ctx);

        var target = Target{
            .ctx = ctx,
            .node = node,
            .device = opened.device,
            .dev_info = dev_info,
            .copy_stream = copy_stream,
            .copy_fence_ctx = copy_fence_ctx,
            .acquire_event = acquire_event,
            .acquire_fence_ctx = acquire_fence_ctx,
            .acquire_value = acquire_event.target_value,
            .width = desc.width,
            .height = desc.height,
            .bytes_per_pixel = desc.bytes_per_pixel,
            .layout = layout,
            .attach_implicit_fence = desc.attach_implicit_fence,
            .slots = @splat(.{}),
            .count = 0,
            .next = 0,
            .open = null,
        };
        errdefer {
            while (target.count > 0) {
                target.count -= 1;
                target.closeSlot(target.count);
            }
        }

        while (target.count < desc.image_count) {
            const index = target.count;
            target.slots[index] = try target.allocSlot(desc.backing);
            target.count += 1;
        }
        return target;
    }

    pub fn destroy(self: *Target) void {
        self.destroyWithGrace(release_grace_ns);
    }

    pub fn destroyWithGrace(self: *Target, grace_ns: i64) void {
        if (comptime !supported) unreachable;
        std.debug.assert(self.open == null);

        var max_copy_seq: u64 = 0;
        for (self.slots[0..self.count]) |slot| {
            if (slot.last_copy_seq > max_copy_seq) max_copy_seq = slot.last_copy_seq;
        }
        if (max_copy_seq != 0 and !self.ctx.poisoned) {
            self.ctx.waitStream(self.copy_stream, max_copy_seq, .{}) catch {};
        }

        const deadline = drm.monotonicNow() +| @max(grace_ns, 0);
        for (self.slots[0..self.count], 0..) |slot, index| {
            if (slot.uses != 0 and grace_ns > 0) {
                self.node.waitPoint(slot.timeline, 2 * slot.uses, deadline) catch {};
            }
            self.closeSlot(@intCast(index));
        }

        drm.nvidia.destroySemsurfFenceCtx(self.node, self.acquire_fence_ctx);
        drm.nvidia.destroySemsurfFenceCtx(self.node, self.copy_fence_ctx);
        self.ctx.freeEvent(&self.acquire_event);
        self.node.close();
        self.* = undefined;
    }

    pub fn dmabuf(self: *const Target, index: u32) Dmabuf {
        std.debug.assert(index < self.count);
        return self.slots[index].dmabuf;
    }

    pub fn timelineFd(self: *const Target, index: u32) i32 {
        std.debug.assert(index < self.count);
        return self.slots[index].timeline_fd;
    }

    pub fn signalledPoint(self: *const Target, index: u32) Error!u64 {
        std.debug.assert(index < self.count);
        return self.node.signalledPoint(self.slots[index].timeline);
    }

    pub fn nextIndex(self: *const Target) u32 {
        return self.next;
    }

    pub fn slotCount(self: *const Target) u32 {
        return self.count;
    }

    pub fn slotBuffer(self: *const Target, index: u32) *const nvidia.Buffer {
        std.debug.assert(index < self.count);
        return &self.slots[index].buffer;
    }

    pub fn slotLastCopySeq(self: *const Target, index: u32) u64 {
        std.debug.assert(index < self.count);
        return self.slots[index].last_copy_seq;
    }

    pub fn begin(self: *Target, deadline_ns: i64) Error!Frame {
        if (self.open != null) return error.FrameAlreadyOpen;
        const index = self.next;
        const slot = &self.slots[index];
        if (slot.uses != 0) try self.node.waitPoint(slot.timeline, 2 * slot.uses, deadline_ns);
        const frame = Frame{
            .index = index,
            .acquire_point = 2 * slot.uses + 1,
            .release_point = 2 * slot.uses + 2,
        };
        self.open = frame;
        return frame;
    }

    pub fn submitBufferCopy(
        self: *Target,
        frame: Frame,
        source: *const nvidia.Buffer,
        options: SubmitOptions,
    ) Error!void {
        const current = self.open orelse return error.NoOpenFrame;
        if (!std.meta.eql(current, frame)) return error.FrameMismatch;
        if (!source.isValid() or source.context_id != self.ctx.device.id) {
            return error.InvalidSourceBuffer;
        }

        const stride_px: u32 = if (options.row_stride_pixels == 0) self.width else options.row_stride_pixels;
        if (stride_px < self.width) return error.InvalidStride;

        const src_pitch = std.math.mul(u32, stride_px, self.bytes_per_pixel) catch return error.InvalidStride;
        const width_bytes = std.math.mul(u32, self.width, self.bytes_per_pixel) catch return error.InvalidDimensions;
        const row_span = std.math.mul(u64, src_pitch, self.height - 1) catch return error.InvalidStride;
        const required_u64 = std.math.add(u64, row_span, width_bytes) catch return error.InvalidStride;
        const required_bytes = std.math.cast(usize, required_u64) orelse return error.InvalidStride;
        if (options.src_byte_offset > source.byte_size or
            required_bytes > source.byte_size - options.src_byte_offset)
        {
            return error.InvalidSourceBuffer;
        }

        if (options.wait_sync_file) |sync_fd| {
            if (sync_fd < 0) return error.InvalidHandle;
        }

        if (options.wait_stream) |dep| {
            if (dep.seq != 0 and dep.stream != self.copy_stream) {
                try self.ctx.waitStreamOnGpu(self.copy_stream, dep.stream, dep.seq);
            }
        }
        if (options.wait_event) |ev| {
            try self.ctx.waitEvent(self.copy_stream, ev);
        }
        if (options.wait_sync_file) |sync_fd| {
            try self.waitSyncFileOnGpu(sync_fd);
        }

        const slot = &self.slots[frame.index];
        const copy_seq = try self.ctx.enqueueCopy2d(self.copy_stream, .{
            .dst_gpu_address = slot.buffer.gpu_address,
            .src_gpu_address = source.gpu_address + options.src_byte_offset,
            .src_pitch = src_pitch,
            .dst_pitch = self.layout.stride_bytes,
            .width_bytes = width_bytes,
            .height = self.height,
            .log2_block_height = self.layout.log2_block_height,
            .src_block_linear = false,
            .dst_block_linear = self.layout.block_linear,
        }, .{ .notify = true });
        slot.last_copy_seq = copy_seq;

        if (self.attach_implicit_fence) {
            try drm.nvidia.attachSemsurfFence(
                self.node,
                slot.gem,
                self.copy_fence_ctx,
                copy_seq,
                fence_timeout_ms,
                false,
            );
        }

        const fence_fd = try drm.nvidia.createSemsurfFence(
            self.node,
            self.copy_fence_ctx,
            copy_seq,
            fence_timeout_ms,
        );
        defer sys.fd.close(fence_fd);
        try self.node.importSyncFile(slot.timeline, frame.acquire_point, fence_fd);

        slot.uses += 1;
        self.next = (self.next + 1) % self.count;
        self.open = null;
    }

    pub fn waitSyncFileOnGpu(self: *Target, sync_file_fd: i32) Error!void {
        if (sync_file_fd < 0) return error.InvalidHandle;
        const pre_val = self.acquire_value;
        const post_val = pre_val + 1;
        try drm.nvidia.waitSemsurfFence(
            self.node,
            self.acquire_fence_ctx,
            sync_file_fd,
            pre_val,
            post_val,
        );
        self.acquire_value = post_val;
        self.ctx.event_slot_values[self.acquire_event.slot_index] = post_val;
        const wait_ev = nvidia.Event{
            .slot_index = self.acquire_event.slot_index,
            .target_value = post_val,
            .stream = self.copy_stream,
            .recorded = true,
            .valid = true,
            .context_id = self.ctx.device.id,
        };
        try self.ctx.waitEvent(self.copy_stream, &wait_ev);
    }

    pub fn readbackSlot(
        self: *Target,
        index: u32,
        dst: *const nvidia.Buffer,
        dst_row_stride_pixels: u32,
    ) Error!void {
        std.debug.assert(index < self.count);
        if (!dst.isValid() or dst.context_id != self.ctx.device.id) {
            return error.InvalidSourceBuffer;
        }
        const stride_px: u32 = if (dst_row_stride_pixels == 0) self.width else dst_row_stride_pixels;
        if (stride_px < self.width) return error.InvalidStride;
        const dst_pitch = std.math.mul(u32, stride_px, self.bytes_per_pixel) catch return error.InvalidStride;
        const width_bytes = std.math.mul(u32, self.width, self.bytes_per_pixel) catch return error.InvalidDimensions;
        const row_span = std.math.mul(u64, dst_pitch, self.height - 1) catch return error.InvalidStride;
        const required_u64 = std.math.add(u64, row_span, width_bytes) catch return error.InvalidStride;
        const required_bytes = std.math.cast(usize, required_u64) orelse return error.InvalidStride;
        if (required_bytes > dst.byte_size) return error.InvalidSourceBuffer;

        const slot = &self.slots[index];
        const seq = try self.ctx.enqueueCopy2d(self.copy_stream, .{
            .dst_gpu_address = dst.gpu_address,
            .src_gpu_address = slot.buffer.gpu_address,
            .src_pitch = self.layout.stride_bytes,
            .dst_pitch = dst_pitch,
            .width_bytes = width_bytes,
            .height = self.height,
            .log2_block_height = self.layout.log2_block_height,
            .src_block_linear = self.layout.block_linear,
            .dst_block_linear = false,
        }, .{ .notify = true });
        try self.ctx.waitStream(self.copy_stream, seq, .{});
    }

    pub fn reclaim(self: *Target, frame: Frame) Error!void {
        if (frame.index >= self.count) return error.FrameMismatch;
        if (frame.release_point == 0 or
            frame.release_point - 1 != frame.acquire_point or
            frame.release_point != 2 * self.slots[frame.index].uses)
        {
            return error.FrameMismatch;
        }
        try self.node.signalPoint(self.slots[frame.index].timeline, frame.release_point);
    }

    pub fn abandon(self: *Target, frame: Frame) Error!void {
        const current = self.open orelse return error.NoOpenFrame;
        if (!std.meta.eql(current, frame)) return error.FrameMismatch;
        self.open = null;
    }

    fn allocSlot(self: *Target, backing: BackingMode) Error!Slot {
        var buffer = try self.allocSlotBuffer(backing);
        errdefer self.ctx.free(&buffer);

        const surface_layout: drm.nvidia.SurfaceLayout = if (self.layout.block_linear) .{
            .block_linear = .{
                .log2_gobs_y = self.layout.log2_block_height,
                .pitch_in_blocks = self.layout.pitch_in_blocks,
                .generic_memory = true,
            },
        } else .pitch;

        const gem = blk: {
            const export_fd: i32 = @intCast(try self.ctx.device.exportObjectToFd(&buffer.mem));
            defer sys.fd.close(export_fd);
            break :blk try drm.nvidia.importNvkmsMemory(
                self.node,
                export_fd,
                buffer.mem.mapped_size,
                surface_layout,
            );
        };
        errdefer self.node.closeGem(gem);

        const dmabuf_fd = try self.node.primeHandleToFd(gem, .{ .read_write = true });
        errdefer sys.fd.close(dmabuf_fd);

        const timeline = try self.node.createSyncobj();
        errdefer self.node.destroySyncobj(timeline);

        const timeline_fd = try self.node.exportSyncobj(timeline);
        errdefer sys.fd.close(timeline_fd);

        var planes: [max_planes]Plane = @splat(.{ .offset = 0, .stride = 0 });
        planes[0] = .{
            .offset = 0,
            .stride = self.layout.stride_bytes,
        };

        return .{
            .buffer = buffer,
            .gem = gem,
            .dmabuf = .{
                .fd = dmabuf_fd,
                .modifier = self.layout.modifier,
                .planes = planes,
                .plane_count = 1,
            },
            .timeline = timeline,
            .timeline_fd = timeline_fd,
            .uses = 0,
            .last_copy_seq = 0,
        };
    }

    fn allocSlotBuffer(self: *Target, backing: BackingMode) nvidia.Error!nvidia.Buffer {
        if (backing == .sysmem) {
            return self.ctx.allocWithOptions(self.layout.alloc_bytes, .data_49bit, .{
                .kind = .system_cached_snooped,
                .surface_format = .linear,
                .exportable = true,
            }, false);
        }

        const format: nvidia.SurfaceFormat = if (self.layout.block_linear) .block_linear else .linear;
        switch (backing) {
            .vram_scanout => {
                return self.ctx.allocWithOptions(self.layout.alloc_bytes, .data_49bit, .{
                    .kind = .device_local,
                    .surface_format = format,
                    .scanout = true,
                    .exportable = true,
                }, false);
            },
            .vram_offscreen => {
                return self.ctx.allocWithOptions(self.layout.alloc_bytes, .data_49bit, .{
                    .kind = .device_local,
                    .surface_format = format,
                    .scanout = false,
                    .exportable = true,
                }, false);
            },
            .auto => {
                if (self.layout.block_linear) {
                    return self.ctx.allocWithOptions(self.layout.alloc_bytes, .data_49bit, .{
                        .kind = .device_local,
                        .surface_format = .block_linear,
                        .scanout = true,
                        .exportable = true,
                    }, false) catch |err| switch (err) {
                        error.RmFailed, error.OutOfMemory => self.ctx.allocWithOptions(self.layout.alloc_bytes, .data_49bit, .{
                            .kind = .device_local,
                            .surface_format = .block_linear,
                            .scanout = false,
                            .exportable = true,
                        }, false),
                        else => return err,
                    };
                }
                return self.ctx.allocWithOptions(self.layout.alloc_bytes, .data_49bit, .{
                    .kind = .device_local,
                    .surface_format = .linear,
                    .scanout = false,
                    .exportable = true,
                }, false);
            },
            .sysmem => unreachable,
        }
    }

    fn closeSlot(self: *Target, index: u32) void {
        var slot = &self.slots[index];
        if (slot.timeline_fd >= 0) {
            sys.fd.close(slot.timeline_fd);
            slot.timeline_fd = -1;
        }
        if (slot.timeline.handle != 0) {
            self.node.destroySyncobj(slot.timeline);
            slot.timeline = .{ .handle = 0 };
        }
        if (slot.dmabuf.fd >= 0) {
            sys.fd.close(slot.dmabuf.fd);
            slot.dmabuf.fd = -1;
        }
        if (slot.gem.handle != 0) {
            self.node.closeGem(slot.gem);
            slot.gem = .{ .handle = 0 };
        }
        if (slot.buffer.isValid()) {
            self.ctx.free(&slot.buffer);
        }
    }
};

fn openMatchingNode(gpu_id: u32, requested: ?drm.DeviceNumber) Error!drm.nvidia.DiscoveredNode {
    if (requested) |dev_num| {
        const node = try drm.RenderNode.open(dev_num);
        errdefer node.close();
        const dev_info = try drm.nvidia.getDevInfo(node);
        if (dev_info.gpu_id != gpu_id) return error.DeviceMismatch;
        return .{
            .node = node,
            .device = dev_num,
            .dev_info = dev_info,
        };
    }
    return drm.nvidia.openForGpuId(gpu_id) catch |err| switch (err) {
        error.OpenFailed, error.DeviceMismatch => error.NoDmabufDevice,
        else => err,
    };
}
