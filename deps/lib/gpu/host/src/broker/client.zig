const std = @import("std");
const builtin = @import("builtin");
const gpu_abi = @import("gpu_abi");
const gpu_core = @import("gpu_core");
const contract = gpu_core.contract;
const dmabuf_mod = @import("../vulkan/dmabuf.zig");
const observation = @import("../vulkan/observation.zig");
const runtime_root = @import("../runtime/root.zig");
const vulkan_mod = @import("../vulkan/root.zig");
const cuda_mod = @import("../cuda/root.zig");
const protocol = @import("protocol.zig");
const transport_mod = @import("transport.zig");

const Allocator = std.mem.Allocator;
const BackendObjectId = contract.BackendObjectId;
const ClientTransport = transport_mod.ClientTransport;
const Op = protocol.Op;
const Request = protocol.Request;
const ShmWriter = protocol.ShmWriter;
const ShmReader = protocol.ShmReader;

fn mapTransportBackendError(err: transport_mod.TransportError) contract.BackendError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.PeerDisconnected => error.DeviceLost,
        error.BrokerUnavailable, error.ProtocolError => error.RuntimeUnavailable,
    };
}

fn mapTransportDmabufError(err: transport_mod.TransportError) vulkan_mod.DmabufError {
    return mapTransportBackendError(err);
}

const CachedDmabufTarget = struct {
    count: u32,
    slots: [dmabuf_mod.max_images]vulkan_mod.DmabufImage,

    fn closeFds(self: *const CachedDmabufTarget) void {
        for (self.slots[0..self.count]) |slot| {
            transport_mod.closeDescriptor(slot.dmabuf.fd);
            transport_mod.closeDescriptor(slot.timeline_fd);
        }
    }
};

const CachedDmabufSurface = struct {
    generation: u64,
    count: u32,
    slots: [dmabuf_mod.max_images]vulkan_mod.DmabufSurfaceImage,

    fn closeFds(self: *const CachedDmabufSurface) void {
        for (self.slots[0..self.count]) |slot| {
            transport_mod.closeDescriptor(slot.dmabuf.fd);
            transport_mod.closeDescriptor(slot.timeline_fd);
        }
    }
};

pub const VulkanClient = struct {
    allocator: Allocator,
    transport: ClientTransport,
    observer: ?*observation.AllocationObservation = null,
    caps: ?contract.BackendCapabilities = null,
    name_buf: [256]u8 = @splat(0),
    driver_buf: [128]u8 = @splat(0),
    dmabuf_targets: std.AutoHashMapUnmanaged(BackendObjectId, CachedDmabufTarget) = .{},
    dmabuf_surfaces: std.AutoHashMapUnmanaged(BackendObjectId, CachedDmabufSurface) = .{},

    pub fn init(
        allocator: Allocator,
        device_ordinal: i32,
        diagnostic: *[]const u8,
        options: vulkan_mod.device.Runtime.InitOptions,
    ) contract.BackendError!*VulkanClient {
        var transport = ClientTransport.spawnWithAllocator(allocator) catch |err| {
            diagnostic.* = "BrokerUnavailable";
            return mapTransportBackendError(err);
        };
        errdefer transport.deinit();

        const self = allocator.create(VulkanClient) catch return error.OutOfMemory;
        errdefer allocator.destroy(self);
        self.* = .{
            .allocator = allocator,
            .transport = transport,
            .observer = options.observer,
        };

        self.transport.lock();
        defer self.transport.unlock();

        const app_name: []const u8 = if (options.application_name) |ptr| std.mem.span(ptr) else &.{};
        self.transport.ensureShmUnlocked(@max(app_name.len, @sizeOf(observation.AllocationObservation))) catch |err| {
            diagnostic.* = "BrokerUnavailable";
            return mapTransportBackendError(err);
        };
        if (app_name.len != 0) @memcpy(self.transport.shmSlice()[0..app_name.len], app_name);

        var req = Request{
            .op = @backingInt(Op.vk_init),
            .flags = if (options.observer != null) 1 else 0,
            .payload_len = app_name.len,
        };
        req.args[0] = @bitCast(@as(i64, device_ordinal));
        const resp = self.transport.callSimpleUnlocked(req) catch |err| {
            diagnostic.* = "BrokerUnavailable";
            return mapTransportBackendError(err);
        };
        if (options.observer) |obs| {
            if (resp.payload_len == @sizeOf(observation.AllocationObservation)) {
                @memcpy(std.mem.asBytes(obs), self.transport.shmSlice()[0..@sizeOf(observation.AllocationObservation)]);
            }
        }
        diagnostic.* = protocol.diagnosticText(resp.extra);
        try protocol.backendErrorFromWire(resp.status);
        return self;
    }

    pub fn deinit(self: *VulkanClient) void {
        var target_it = self.dmabuf_targets.iterator();
        while (target_it.next()) |entry| entry.value_ptr.closeFds();
        self.dmabuf_targets.deinit(self.allocator);

        var surface_it = self.dmabuf_surfaces.iterator();
        while (surface_it.next()) |entry| entry.value_ptr.closeFds();
        self.dmabuf_surfaces.deinit(self.allocator);

        self.transport.lock();
        const req = Request{
            .op = @backingInt(Op.vk_deinit),
            .flags = if (self.observer != null) 1 else 0,
        };
        if (self.transport.callSimpleUnlocked(req)) |resp| {
            if (self.observer) |obs| {
                if (resp.payload_len == @sizeOf(observation.AllocationObservation)) {
                    @memcpy(std.mem.asBytes(obs), self.transport.shmSlice()[0..@sizeOf(observation.AllocationObservation)]);
                }
            }
        } else |_| {}
        self.transport.unlock();

        self.transport.deinit();
        const allocator = self.allocator;
        allocator.destroy(self);
    }

    pub fn queryCapabilities(self: *VulkanClient) contract.BackendError!contract.BackendCapabilities {
        if (self.caps) |cached| return cached;
        self.transport.lock();
        defer self.transport.unlock();

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_query_capabilities),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RuntimeUnavailable;
        var reader = ShmReader.init(self.transport.shmSlice()[0..len]);
        const decoded = protocol.decodeCapabilities(&reader, &self.name_buf, &self.driver_buf) catch return error.RuntimeUnavailable;
        self.caps = decoded;
        return decoded;
    }

    pub fn loadArtifact(self: *VulkanClient, artifact: *const contract.KernelArtifact) contract.BackendError!contract.LoadedArtifact {
        if (artifact.backend != .vulkan) return error.CapabilityMismatch;
        if (artifact.format != .vulkan_spirv) return error.UnsupportedArtifactFormat;
        if (artifact.entry_name.len == 0) return error.InvalidArtifact;
        const buffer_argument_count = try artifact.bufferArgumentCount();
        if (buffer_argument_count > vulkan_mod.stream.max_buffers_per_set) return error.KernelArgumentLimitExceeded;
        const words = switch (artifact.payload) {
            .words_u32 => |w| w,
            else => return error.InvalidArtifact,
        };
        if (words.len == 0) return error.InvalidArtifact;

        self.transport.lock();
        defer self.transport.unlock();

        const word_bytes = std.mem.sliceAsBytes(words);
        const needed = 512 + artifact.entry_name.len + word_bytes.len;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u8, @backingInt(artifact.backend)) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(artifact.format)) catch return error.OutOfMemory;
        writer.writeBytes(artifact.entry_name) catch return error.OutOfMemory;
        writer.writeInt(u32, artifact.argument_count) catch return error.OutOfMemory;
        writer.writeInt(u32, artifact.scalar_argument_count) catch return error.OutOfMemory;
        protocol.encodeInterface(&writer, artifact.interface) catch return error.OutOfMemory;
        writer.writeBytes(word_bytes) catch return error.OutOfMemory;

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_load_artifact),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return .{
            .id = resp.values[0],
            .backend = .vulkan,
            .format = .vulkan_spirv,
        };
    }

    pub fn allocateBuffer(self: *VulkanClient, request: contract.BufferAllocation) contract.BackendError!contract.BufferHandle {
        if (request.byte_size == 0) return error.InvalidBuffer;
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.vk_allocate_buffer) };
        req.args[0] = request.byte_size;
        req.args[1] = request.alignment;
        req.args[2] = @backingInt(request.memory);
        req.args[3] = if (request.dtype != null) 1 else 0;
        req.args[4] = if (request.dtype) |d| @backingInt(d) else 0;
        req.args[5] = if (request.element_count != null) 1 else 0;
        req.args[6] = request.element_count orelse 0;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return .{
            .id = resp.values[0],
            .backend = .vulkan,
            .byte_size = std.math.cast(usize, resp.values[1]) orelse return error.OutOfMemory,
            .ownership = .backend,
        };
    }

    pub fn writeBuffer(self: *VulkanClient, request: contract.BufferWriteRequest) contract.BackendError!void {
        if (request.stream != null) return error.UnsupportedOperation;
        if (request.handle.backend != .vulkan) return error.InvalidBuffer;
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(request.bytes.len) catch |err| return mapTransportBackendError(err);
        if (request.bytes.len != 0) @memcpy(self.transport.shmSlice()[0..request.bytes.len], request.bytes);

        var req = Request{
            .op = @backingInt(Op.vk_write_buffer),
            .payload_len = request.bytes.len,
        };
        req.args[0] = request.handle.id;
        req.args[1] = request.handle.byte_size;
        req.args[2] = @backingInt(request.handle.ownership);
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn readBuffer(self: *VulkanClient, request: contract.BufferReadRequest) contract.BackendError!void {
        if (request.byte_offset != 0) return error.UnsupportedOperation;
        if (request.handle.backend != .vulkan) return error.InvalidBuffer;
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(request.bytes.len) catch |err| return mapTransportBackendError(err);

        var req = Request{ .op = @backingInt(Op.vk_read_buffer) };
        req.args[0] = request.handle.id;
        req.args[1] = request.handle.byte_size;
        req.args[2] = @backingInt(request.handle.ownership);
        req.args[3] = request.byte_offset;
        req.args[4] = request.bytes.len;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RuntimeUnavailable;
        if (len > request.bytes.len) return error.RuntimeUnavailable;
        if (len != 0) @memcpy(request.bytes[0..len], self.transport.shmSlice()[0..len]);
    }

    pub fn createStream(self: *VulkanClient) contract.BackendError!contract.StreamHandle {
        self.transport.lock();
        defer self.transport.unlock();

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_create_stream),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return .{ .id = resp.values[0], .backend = .vulkan };
    }

    pub fn createEvent(self: *VulkanClient) contract.BackendError!contract.EventHandle {
        self.transport.lock();
        defer self.transport.unlock();

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_create_event),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return .{ .id = resp.values[0], .backend = .vulkan };
    }

    pub fn launch(self: *VulkanClient, request: contract.LaunchRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        const needed = 512 + request.buffers.len * 64 + request.scalar_arguments.len * 16 +
            (if (request.argument_order) |o| o.len * 16 else 0) + request.wait_events.len * 16;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeLaunchBody(&writer, request) catch return error.OutOfMemory;
        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_launch),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn recordSequence(self: *VulkanClient, request: contract.SequenceRecordRequest) contract.BackendError!contract.SequenceHandle {
        const capacity = request.capacity;
        const per_dispatch = @sizeOf(vulkan_mod.sequence.Dispatch) + gpu_abi.max_push_constant_bytes + @sizeOf(vulkan_mod.sequence.RecordedDispatch);
        const dispatch_bytes = std.math.mul(usize, capacity.dispatches, per_dispatch) catch return error.Overflow;
        const per_arg = @sizeOf(vulkan_mod.launch.StorageBinding) + @sizeOf(std.meta.Tag(gpu_abi.ScalarArgument));
        const argument_bytes = std.math.mul(usize, capacity.arguments, per_arg) catch return error.Overflow;

        const dispatch_stage = self.allocator.alloc(u8, dispatch_bytes) catch
            return contract.refuseSequenceBytes(request, vulkan_mod.sequenceRequirements);
        defer self.allocator.free(dispatch_stage);
        const arg_stage = self.allocator.alloc(u8, argument_bytes) catch
            return contract.refuseSequenceBytes(request, vulkan_mod.sequenceRequirements);
        defer self.allocator.free(arg_stage);

        self.transport.lock();
        defer self.transport.unlock();

        var needed: usize = 64;
        for (request.dispatches) |dispatch| {
            needed += 256 + dispatch.launch.buffers.len * 64 + dispatch.launch.scalar_arguments.len * 16 +
                (if (dispatch.launch.argument_order) |o| o.len * 16 else 0) + dispatch.launch.wait_events.len * 16;
        }
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u32, capacity.dispatches) catch return error.OutOfMemory;
        writer.writeInt(u32, capacity.arguments) catch return error.OutOfMemory;
        writer.writeInt(u32, @intCast(request.dispatches.len)) catch return error.OutOfMemory;
        for (request.dispatches) |dispatch| {
            protocol.encodeLaunchBody(&writer, dispatch.launch) catch return error.OutOfMemory;
        }

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_record_sequence),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        if (resp.status != 0) {
            if (request.failure) |failure| {
                const idx: ?usize = if (resp.values[0] != 0) @intCast(resp.values[1]) else null;
                failure.* = .{
                    .stage = .record,
                    .dispatch_index = idx,
                    .dispatch_name = if (idx) |i| if (i < request.dispatches.len) request.dispatches[i].name else null else null,
                };
            }
            try protocol.backendErrorFromWire(resp.status);
        }
        return .{ .id = resp.values[0], .backend = .vulkan };
    }

    pub fn submitSequence(self: *VulkanClient, request: contract.SequenceSubmitRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        const needed = 128 + request.wait_events.len * 16 + request.scalar_patches.len * 24;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u64, request.sequence.id) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(request.sequence.backend)) catch return error.OutOfMemory;
        writer.writeBool(request.stream != null) catch return error.OutOfMemory;
        if (request.stream) |s| {
            writer.writeInt(u64, s.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(s.backend)) catch return error.OutOfMemory;
        }
        writer.writeInt(u32, @intCast(request.wait_events.len)) catch return error.OutOfMemory;
        for (request.wait_events) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }
        writer.writeBool(request.signal_event != null) catch return error.OutOfMemory;
        if (request.signal_event) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }
        writer.writeInt(u32, @intCast(request.scalar_patches.len)) catch return error.OutOfMemory;
        for (request.scalar_patches) |patch| {
            writer.writeInt(u32, patch.dispatch_index) catch return error.OutOfMemory;
            writer.writeInt(u32, patch.scalar_index) catch return error.OutOfMemory;
            protocol.encodeScalarArgument(&writer, patch.value) catch return error.OutOfMemory;
        }

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_submit_sequence),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        if (resp.status != 0) {
            if (request.failure) |f| {
                f.stage = .submit;
                if (resp.values[0] != 0) f.dispatch_index = @intCast(resp.values[1]);
            }
            try protocol.backendErrorFromWire(resp.status);
        }
    }

    pub fn synchronize(self: *VulkanClient, request: contract.SyncRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.vk_synchronize) };
        req.args[0] = @backingInt(request.scope);
        switch (request.scope) {
            .default_stream, .device => {},
            .stream => {
                const s = request.stream orelse return error.InvalidStream;
                req.args[1] = s.id;
                req.args[2] = @backingInt(s.backend);
            },
            .event => {
                const ev = request.event orelse return error.InvalidEvent;
                req.args[1] = ev.id;
                req.args[2] = @backingInt(ev.backend);
            },
        }
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn queryEvent(self: *VulkanClient, request: contract.EventQueryRequest) contract.BackendError!bool {
        if (request.event.backend != .vulkan) return error.InvalidEvent;
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.vk_query_event) };
        req.args[0] = request.event.id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return resp.values[0] != 0;
    }

    pub fn recordEvent(self: *VulkanClient, request: contract.EventRecordRequest) contract.BackendError!void {
        if (request.stream.backend != .vulkan) return error.InvalidStream;
        if (request.event.backend != .vulkan) return error.InvalidEvent;
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.vk_record_event) };
        req.args[0] = request.stream.id;
        req.args[1] = request.event.id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn elapsedEventNs(self: *VulkanClient, request: contract.EventElapsedRequest) contract.BackendError!u64 {
        if (request.start.backend != .vulkan or request.end.backend != .vulkan) return error.InvalidEvent;
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.vk_elapsed_event_ns) };
        req.args[0] = request.start.id;
        req.args[1] = request.end.id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return resp.values[0];
    }

    pub fn destroyObject(self: *VulkanClient, id: BackendObjectId) void {
        self.transport.lock();
        var req = Request{ .op = @backingInt(Op.vk_destroy_object) };
        req.args[0] = id;
        _ = self.transport.callSimpleUnlocked(req) catch {};
        self.transport.unlock();

        if (self.dmabuf_targets.fetchRemove(id)) |entry| entry.value.closeFds();
        if (self.dmabuf_surfaces.fetchRemove(id)) |entry| entry.value.closeFds();
    }

    pub fn allocateTexture(self: *VulkanClient, request: contract.TextureAllocation) contract.BackendError!contract.TextureHandle {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(256) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeTextureExtent(&writer, request.extent) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(request.format)) catch return error.OutOfMemory;
        protocol.encodeTextureUsage(&writer, request.usage) catch return error.OutOfMemory;
        writer.writeInt(u32, request.sample_count) catch return error.OutOfMemory;
        writer.writeInt(u32, request.mip_levels) catch return error.OutOfMemory;

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_allocate_texture),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RuntimeUnavailable;
        var reader = ShmReader.init(self.transport.shmSlice()[0..len]);
        return protocol.decodeTextureHandle(&reader) catch return error.RuntimeUnavailable;
    }

    pub fn destroyTexture(self: *VulkanClient, handle: contract.TextureHandle) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(128) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeTextureHandle(&writer, handle) catch return error.OutOfMemory;
        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_destroy_texture),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn writeTexture(self: *VulkanClient, request: contract.TextureWriteRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(128 + request.bytes.len) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeTextureHandle(&writer, request.texture) catch return error.OutOfMemory;
        writer.writeInt(u32, request.mip_level) catch return error.OutOfMemory;
        writer.writeBytes(request.bytes) catch return error.OutOfMemory;

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_write_texture),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn readTexture(self: *VulkanClient, request: contract.TextureReadRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(@max(@as(usize, 128), request.bytes.len)) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeTextureHandle(&writer, request.texture) catch return error.OutOfMemory;
        writer.writeInt(u32, request.mip_level) catch return error.OutOfMemory;
        writer.writeInt(u64, request.bytes.len) catch return error.OutOfMemory;

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_read_texture),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RuntimeUnavailable;
        if (len > request.bytes.len) return error.RuntimeUnavailable;
        if (len != 0) @memcpy(request.bytes[0..len], self.transport.shmSlice()[0..len]);
    }

    pub fn loadRenderArtifact(self: *VulkanClient, artifact: *const contract.RenderArtifact) contract.BackendError!contract.LoadedRenderArtifact {
        const words = switch (artifact.payload) {
            .words_u32 => |w| w,
            else => return error.InvalidRenderArtifact,
        };
        const word_bytes = std.mem.sliceAsBytes(words);

        self.transport.lock();
        defer self.transport.unlock();

        const needed = 512 + artifact.vertex_entry_name.len + artifact.fragment_entry_name.len +
            artifact.vertex_layouts.len * 32 + artifact.vertex_attributes.len * 16 +
            artifact.bindings.len * 16 + word_bytes.len;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u8, @backingInt(artifact.backend)) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(artifact.format)) catch return error.OutOfMemory;
        writer.writeBytes(artifact.vertex_entry_name) catch return error.OutOfMemory;
        writer.writeBytes(artifact.fragment_entry_name) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(artifact.target_format)) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(artifact.blend_mode)) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(artifact.cull)) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(artifact.topology)) catch return error.OutOfMemory;
        protocol.encodeRenderDepthState(&writer, artifact.depth) catch return error.OutOfMemory;
        writer.writeInt(u32, @intCast(artifact.vertex_layouts.len)) catch return error.OutOfMemory;
        for (artifact.vertex_layouts) |layout| {
            writer.writeInt(u32, layout.binding) catch return error.OutOfMemory;
            writer.writeInt(u32, layout.stride) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(layout.step_mode)) catch return error.OutOfMemory;
            writer.writeInt(u32, layout.attribute_start) catch return error.OutOfMemory;
            writer.writeInt(u32, layout.attribute_count) catch return error.OutOfMemory;
        }
        writer.writeInt(u32, @intCast(artifact.vertex_attributes.len)) catch return error.OutOfMemory;
        for (artifact.vertex_attributes) |attr| {
            writer.writeInt(u32, attr.location) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(attr.format)) catch return error.OutOfMemory;
            writer.writeInt(u32, attr.offset) catch return error.OutOfMemory;
        }
        writer.writeInt(u32, @intCast(artifact.bindings.len)) catch return error.OutOfMemory;
        for (artifact.bindings) |b| {
            writer.writeInt(u32, b.group) catch return error.OutOfMemory;
            writer.writeInt(u32, b.binding) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(b.kind)) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(b.access)) catch return error.OutOfMemory;
        }
        writer.writeInt(u32, artifact.push_constant_bytes) catch return error.OutOfMemory;
        writer.writeInt(u32, artifact.push_extent) catch return error.OutOfMemory;
        writer.writeBytes(word_bytes) catch return error.OutOfMemory;

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_load_render_artifact),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RuntimeUnavailable;
        var reader = ShmReader.init(self.transport.shmSlice()[0..len]);
        return protocol.decodeLoadedRenderArtifact(&reader) catch return error.RuntimeUnavailable;
    }

    pub fn createRenderBindings(self: *VulkanClient, request: contract.RenderBindingsRequest) contract.BackendError!contract.RenderBindings {
        self.transport.lock();
        defer self.transport.unlock();

        const needed = 256 + request.resources.len * 128;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeLoadedRenderArtifact(&writer, request.pipeline) catch return error.OutOfMemory;
        writer.writeInt(u32, @intCast(request.resources.len)) catch return error.OutOfMemory;
        for (request.resources) |res| {
            writer.writeInt(u8, @backingInt(std.meta.activeTag(res))) catch return error.OutOfMemory;
            switch (res) {
                .uniform_buffer, .storage_buffer => |buf| protocol.encodeBufferHandle(&writer, buf) catch return error.OutOfMemory,
                .sampled_texture => |sampled| {
                    protocol.encodeTextureHandle(&writer, sampled.texture) catch return error.OutOfMemory;
                    writer.writeInt(u8, @backingInt(sampled.sampler.filter)) catch return error.OutOfMemory;
                    writer.writeInt(u8, @backingInt(sampled.sampler.address)) catch return error.OutOfMemory;
                    writer.writeInt(u8, @backingInt(sampled.sampler.mip_filter)) catch return error.OutOfMemory;
                    writer.writeInt(u8, sampled.sampler.max_anisotropy) catch return error.OutOfMemory;
                    writer.writeFloat(f32, sampled.sampler.lod_bias) catch return error.OutOfMemory;
                },
                .storage_texture => |tex| protocol.encodeTextureHandle(&writer, tex) catch return error.OutOfMemory,
            }
        }

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_create_render_bindings),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return .{
            .id = resp.values[0],
            .backend = .vulkan,
            .pipeline = resp.values[1],
        };
    }

    pub fn render(self: *VulkanClient, request: contract.RenderRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        const needed = protocol.renderPassByteBound(request.pass) + 128 + request.wait_events.len * 16;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeRenderPass(&writer, request.pass) catch return error.OutOfMemory;
        writer.writeBool(request.stream != null) catch return error.OutOfMemory;
        if (request.stream) |s| {
            writer.writeInt(u64, s.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(s.backend)) catch return error.OutOfMemory;
        }
        writer.writeInt(u32, @intCast(request.wait_events.len)) catch return error.OutOfMemory;
        for (request.wait_events) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }
        writer.writeBool(request.signal_event != null) catch return error.OutOfMemory;
        if (request.signal_event) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_render),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn recordRenderBundle(self: *VulkanClient, pass: contract.RenderPass) contract.BackendError!contract.RenderBundle {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(protocol.renderPassByteBound(pass)) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeRenderPass(&writer, pass) catch return error.OutOfMemory;

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_record_render_bundle),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return .{
            .id = resp.values[0],
            .backend = .vulkan,
            .draw_count = @intCast(resp.values[1]),
        };
    }

    pub fn submitRenderBundle(self: *VulkanClient, request: contract.RenderBundleSubmit) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        const needed = 128 + request.wait_events.len * 16;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u64, request.bundle.id) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(request.bundle.backend)) catch return error.OutOfMemory;
        writer.writeInt(u32, request.bundle.draw_count) catch return error.OutOfMemory;
        writer.writeBool(request.stream != null) catch return error.OutOfMemory;
        if (request.stream) |s| {
            writer.writeInt(u64, s.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(s.backend)) catch return error.OutOfMemory;
        }
        writer.writeInt(u32, @intCast(request.wait_events.len)) catch return error.OutOfMemory;
        for (request.wait_events) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }
        writer.writeBool(request.signal_event != null) catch return error.OutOfMemory;
        if (request.signal_event) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_submit_render_bundle),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn placement(self: *VulkanClient, texture: contract.TextureHandle, buffer: contract.BufferHandle) contract.BackendError!vulkan_mod.Placement {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(256) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeTextureHandle(&writer, texture) catch return error.OutOfMemory;
        protocol.encodeBufferHandle(&writer, buffer) catch return error.OutOfMemory;

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_placement),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RuntimeUnavailable;
        var reader = ShmReader.init(self.transport.shmSlice()[0..len]);
        return protocol.decodePlacement(&reader) catch return error.RuntimeUnavailable;
    }

    pub fn recordFloor(self: *VulkanClient, pass: contract.RenderPass) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(protocol.renderPassByteBound(pass)) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeRenderPass(&writer, pass) catch return error.OutOfMemory;

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_record_floor),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn dmabufRenderNode(self: *VulkanClient) ?@FieldType(vulkan_mod.DmabufTargetDesc, "device") {
        self.transport.lock();
        defer self.transport.unlock();

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_dmabuf_render_node),
        }) catch return null;
        if (resp.status != 0 or resp.values[0] == 0) return null;
        return .{
            .major = @intCast(resp.values[1]),
            .minor = @intCast(resp.values[2]),
        };
    }

    pub fn dmabufColorModifiers(self: *VulkanClient, format: contract.TextureFormat, out: []u64) usize {
        if (out.len == 0) return 0;
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(out.len * @sizeOf(u64)) catch return 0;
        var req = Request{ .op = @backingInt(Op.vk_dmabuf_color_modifiers) };
        req.args[0] = @backingInt(format);
        req.args[1] = out.len;
        const resp = self.transport.callSimpleUnlocked(req) catch return 0;
        if (resp.status != 0) return 0;
        const count = @min(out.len, std.math.cast(usize, resp.values[0]) orelse 0);
        var reader = ShmReader.init(self.transport.shmSlice()[0 .. count * @sizeOf(u64)]);
        for (out[0..count]) |*slot| {
            slot.* = reader.readInt(u64) catch return 0;
        }
        return count;
    }

    pub fn createDmabufTarget(self: *VulkanClient, desc: vulkan_mod.DmabufTargetDesc) vulkan_mod.DmabufError!BackendObjectId {
        try self.dmabuf_targets.ensureUnusedCapacity(self.allocator, 1);

        self.transport.lock();
        defer self.transport.unlock();

        const needed = 256 + desc.modifiers.len * @sizeOf(u64);
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportDmabufError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u32, desc.width) catch return error.OutOfMemory;
        writer.writeInt(u32, desc.height) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(desc.format)) catch return error.OutOfMemory;
        writer.writeInt(u32, desc.image_count) catch return error.OutOfMemory;
        writer.writeInt(u32, desc.device.major) catch return error.OutOfMemory;
        writer.writeInt(u32, desc.device.minor) catch return error.OutOfMemory;
        writer.writeInt(u32, @intCast(desc.modifiers.len)) catch return error.OutOfMemory;
        for (desc.modifiers) |m| writer.writeInt(u64, m) catch return error.OutOfMemory;

        var rx_fds: [transport_mod.maximum_descriptors]transport_mod.Descriptor = undefined;
        var rx_fd_count: usize = 0;
        const resp = self.transport.callUnlocked(.{
            .op = @backingInt(Op.vk_create_dmabuf_target),
            .payload_len = writer.written(),
        }, &.{}, &rx_fds, &rx_fd_count) catch |err| return mapTransportDmabufError(err);
        errdefer transport_mod.closeDescriptors(rx_fds[0..rx_fd_count]);
        try protocol.dmabufErrorFromWire(resp.status);

        const target_id = resp.values[0];
        const image_count: u32 = @intCast(resp.values[1]);
        if (image_count == 0 or image_count > dmabuf_mod.max_images or rx_fd_count != @as(usize, image_count) * 2) {
            return error.RenderFailed;
        }
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RenderFailed;
        var reader = ShmReader.init(self.transport.shmSlice()[0..len]);
        var cached = CachedDmabufTarget{
            .count = image_count,
            .slots = undefined,
        };
        for (0..image_count) |i| {
            const tex = protocol.decodeTextureHandle(&reader) catch return error.RenderFailed;
            const dmabuf = protocol.decodeDmabufDesc(&reader, rx_fds[i * 2]) catch return error.RenderFailed;
            cached.slots[i] = .{
                .texture = tex,
                .dmabuf = dmabuf,
                .timeline_fd = rx_fds[i * 2 + 1],
            };
        }
        self.dmabuf_targets.putAssumeCapacity(target_id, cached);
        return target_id;
    }

    pub fn destroyDmabufTarget(self: *VulkanClient, id: BackendObjectId) vulkan_mod.DmabufError!void {
        self.transport.lock();
        var req = Request{ .op = @backingInt(Op.vk_destroy_dmabuf_target) };
        req.args[0] = id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| {
            self.transport.unlock();
            return mapTransportDmabufError(err);
        };
        self.transport.unlock();
        try protocol.dmabufErrorFromWire(resp.status);
        if (self.dmabuf_targets.fetchRemove(id)) |entry| entry.value.closeFds();
    }

    pub fn dmabufImage(self: *VulkanClient, id: BackendObjectId, index: u32) vulkan_mod.DmabufError!vulkan_mod.DmabufImage {
        const entry = self.dmabuf_targets.getPtr(id) orelse return error.InvalidTexture;
        if (index >= entry.count) return error.InvalidTexture;
        return entry.slots[index];
    }

    pub fn dmabufImageCount(self: *VulkanClient, id: BackendObjectId) vulkan_mod.DmabufError!u32 {
        const entry = self.dmabuf_targets.getPtr(id) orelse return error.InvalidTexture;
        return entry.count;
    }

    pub fn dmabufNextIndex(self: *VulkanClient, id: BackendObjectId) vulkan_mod.DmabufError!u32 {
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.vk_dmabuf_next_index) };
        req.args[0] = id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
        return @intCast(resp.values[0]);
    }

    pub fn dmabufSignalledPoint(self: *VulkanClient, id: BackendObjectId, index: u32) vulkan_mod.DmabufError!u64 {
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.vk_dmabuf_signalled_point) };
        req.args[0] = id;
        req.args[1] = index;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
        return resp.values[0];
    }

    pub fn beginDmabufFrame(self: *VulkanClient, id: BackendObjectId, deadline_ns: i64) vulkan_mod.DmabufError!vulkan_mod.DmabufFrame {
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.vk_begin_dmabuf_frame) };
        req.args[0] = id;
        req.args[1] = @bitCast(deadline_ns);
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RenderFailed;
        var reader = ShmReader.init(self.transport.shmSlice()[0..len]);
        return protocol.decodeDmabufFrame(&reader) catch return error.RenderFailed;
    }

    pub fn submitDmabufFrame(self: *VulkanClient, id: BackendObjectId, frame: vulkan_mod.DmabufFrame, pass: contract.RenderPass) vulkan_mod.DmabufError!void {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(128 + protocol.renderPassByteBound(pass)) catch |err| return mapTransportDmabufError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeDmabufFrame(&writer, frame) catch return error.OutOfMemory;
        protocol.encodeRenderPass(&writer, pass) catch return error.OutOfMemory;

        var req = Request{
            .op = @backingInt(Op.vk_submit_dmabuf_frame),
            .payload_len = writer.written(),
        };
        req.args[0] = id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
    }

    pub fn submitDmabufBufferCopy(
        self: *VulkanClient,
        id: BackendObjectId,
        frame: vulkan_mod.DmabufFrame,
        source: contract.BufferHandle,
        row_stride_pixels: u32,
    ) vulkan_mod.DmabufError!void {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(256) catch |err| return mapTransportDmabufError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeDmabufFrame(&writer, frame) catch return error.OutOfMemory;
        protocol.encodeBufferHandle(&writer, source) catch return error.OutOfMemory;

        var req = Request{
            .op = @backingInt(Op.vk_submit_dmabuf_buffer_copy),
            .payload_len = writer.written(),
        };
        req.args[0] = id;
        req.args[1] = row_stride_pixels;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
    }

    pub fn reclaimDmabufFrame(self: *VulkanClient, id: BackendObjectId, frame: vulkan_mod.DmabufFrame) vulkan_mod.DmabufError!void {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(128) catch |err| return mapTransportDmabufError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeDmabufFrame(&writer, frame) catch return error.OutOfMemory;

        var req = Request{
            .op = @backingInt(Op.vk_reclaim_dmabuf_frame),
            .payload_len = writer.written(),
        };
        req.args[0] = id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
    }

    pub fn abandonDmabufFrame(self: *VulkanClient, id: BackendObjectId, frame: vulkan_mod.DmabufFrame) vulkan_mod.DmabufError!void {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(128) catch |err| return mapTransportDmabufError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeDmabufFrame(&writer, frame) catch return error.OutOfMemory;

        var req = Request{
            .op = @backingInt(Op.vk_abandon_dmabuf_frame),
            .payload_len = writer.written(),
        };
        req.args[0] = id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
    }

    pub fn dmabufBridgeFloor(self: *VulkanClient, id: BackendObjectId) vulkan_mod.DmabufError!void {
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.vk_dmabuf_bridge_floor) };
        req.args[0] = id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
    }

    pub fn createDmabufSurface(self: *VulkanClient, desc: vulkan_mod.DmabufSurfaceDesc) vulkan_mod.DmabufError!contract.SurfaceHandle {
        try self.dmabuf_surfaces.ensureUnusedCapacity(self.allocator, 1);

        self.transport.lock();
        defer self.transport.unlock();

        const needed = 256 + desc.modifiers.len * @sizeOf(u64);
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportDmabufError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u8, @backingInt(desc.platform)) catch return error.OutOfMemory;
        writer.writeInt(u32, desc.width) catch return error.OutOfMemory;
        writer.writeInt(u32, desc.height) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(desc.format)) catch return error.OutOfMemory;
        writer.writeInt(u32, desc.image_count) catch return error.OutOfMemory;
        writer.writeInt(u32, desc.device.major) catch return error.OutOfMemory;
        writer.writeInt(u32, desc.device.minor) catch return error.OutOfMemory;
        writer.writeBool(desc.readable) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(desc.present_mode)) catch return error.OutOfMemory;
        writer.writeInt(u32, @intCast(desc.modifiers.len)) catch return error.OutOfMemory;
        for (desc.modifiers) |m| writer.writeInt(u64, m) catch return error.OutOfMemory;

        var rx_fds: [transport_mod.maximum_descriptors]transport_mod.Descriptor = undefined;
        var rx_fd_count: usize = 0;
        const resp = self.transport.callUnlocked(.{
            .op = @backingInt(Op.vk_create_dmabuf_surface),
            .payload_len = writer.written(),
        }, &.{}, &rx_fds, &rx_fd_count) catch |err| return mapTransportDmabufError(err);
        errdefer transport_mod.closeDescriptors(rx_fds[0..rx_fd_count]);
        try protocol.dmabufErrorFromWire(resp.status);

        const image_count: u32 = @intCast(resp.values[0]);
        if (image_count == 0 or image_count > dmabuf_mod.max_images or rx_fd_count != @as(usize, image_count) * 2) {
            return error.RenderFailed;
        }
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RenderFailed;
        var reader = ShmReader.init(self.transport.shmSlice()[0..len]);
        const handle = protocol.decodeSurfaceHandle(&reader) catch return error.RenderFailed;
        var cached = CachedDmabufSurface{
            .generation = handle.generation,
            .count = image_count,
            .slots = undefined,
        };
        for (0..image_count) |i| {
            const dmabuf = protocol.decodeDmabufDesc(&reader, rx_fds[i * 2]) catch return error.RenderFailed;
            cached.slots[i] = .{
                .dmabuf = dmabuf,
                .timeline_fd = rx_fds[i * 2 + 1],
            };
        }
        self.dmabuf_surfaces.putAssumeCapacity(handle.id, cached);
        return handle;
    }

    pub fn destroySurface(self: *VulkanClient, handle: contract.SurfaceHandle) contract.BackendError!void {
        self.transport.lock();
        self.transport.ensureShmUnlocked(128) catch |err| {
            self.transport.unlock();
            return mapTransportBackendError(err);
        };
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeSurfaceHandle(&writer, handle) catch {
            self.transport.unlock();
            return error.OutOfMemory;
        };
        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_destroy_surface),
            .payload_len = writer.written(),
        }) catch |err| {
            self.transport.unlock();
            return mapTransportBackendError(err);
        };
        self.transport.unlock();
        try protocol.backendErrorFromWire(resp.status);
        if (self.dmabuf_surfaces.fetchRemove(handle.id)) |entry| entry.value.closeFds();
    }

    pub fn dmabufSurfaceImage(self: *VulkanClient, surface_handle: contract.SurfaceHandle, index: u32) vulkan_mod.DmabufError!vulkan_mod.DmabufSurfaceImage {
        if (surface_handle.backend != .vulkan) return error.InvalidSurface;
        const entry = self.dmabuf_surfaces.getPtr(surface_handle.id) orelse return error.InvalidSurface;
        if (entry.generation != surface_handle.generation) return error.SurfaceFrameExpired;
        if (index >= entry.count) return error.InvalidTexture;
        return entry.slots[index];
    }

    pub fn dmabufSurfaceImageCount(self: *VulkanClient, surface_handle: contract.SurfaceHandle) vulkan_mod.DmabufError!u32 {
        if (surface_handle.backend != .vulkan) return error.InvalidSurface;
        const entry = self.dmabuf_surfaces.getPtr(surface_handle.id) orelse return error.InvalidSurface;
        if (entry.generation != surface_handle.generation) return error.SurfaceFrameExpired;
        return entry.count;
    }

    pub fn dmabufSurfaceNextIndex(self: *VulkanClient, surface_handle: contract.SurfaceHandle) vulkan_mod.DmabufError!u32 {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(128) catch |err| return mapTransportDmabufError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeSurfaceHandle(&writer, surface_handle) catch return error.OutOfMemory;
        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_dmabuf_surface_next_index),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
        return @intCast(resp.values[0]);
    }

    pub fn dmabufSurfaceLastFrame(self: *VulkanClient, surface_handle: contract.SurfaceHandle) vulkan_mod.DmabufError!?dmabuf_mod.Frame {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(128) catch |err| return mapTransportDmabufError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeSurfaceHandle(&writer, surface_handle) catch return error.OutOfMemory;
        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_dmabuf_surface_last_frame),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
        if (resp.values[0] == 0) return null;
        return .{
            .index = @intCast(resp.values[1]),
            .acquire_point = resp.values[2],
            .release_point = resp.values[3],
        };
    }

    pub fn reclaimDmabufSurfaceFrame(self: *VulkanClient, surface_handle: contract.SurfaceHandle, frame: dmabuf_mod.Frame) vulkan_mod.DmabufError!void {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(128) catch |err| return mapTransportDmabufError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeSurfaceHandle(&writer, surface_handle) catch return error.OutOfMemory;
        writer.writeInt(u32, frame.index) catch return error.OutOfMemory;
        writer.writeInt(u64, frame.acquire_point) catch return error.OutOfMemory;
        writer.writeInt(u64, frame.release_point) catch return error.OutOfMemory;
        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_reclaim_dmabuf_surface_frame),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportDmabufError(err);
        try protocol.dmabufErrorFromWire(resp.status);
    }

    pub fn acquireSurfaceFrame(self: *VulkanClient, request: contract.SurfaceFrameAcquireRequest) contract.BackendError!contract.SurfaceFrame {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(512) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeSurfaceHandle(&writer, request.surface) catch return error.OutOfMemory;
        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_acquire_surface_frame),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RuntimeUnavailable;
        var reader = ShmReader.init(self.transport.shmSlice()[0..len]);
        return protocol.decodeSurfaceFrame(&reader) catch return error.RuntimeUnavailable;
    }

    pub fn writeSurfaceFrame(self: *VulkanClient, request: contract.SurfaceFrameWriteRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        const needed = 512 + request.operations.len * 48 + request.wait_events.len * 16;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeSurfaceHandle(&writer, request.surface) catch return error.OutOfMemory;
        protocol.encodeSurfaceFrame(&writer, request.frame) catch return error.OutOfMemory;
        writer.writeInt(u32, @intCast(request.operations.len)) catch return error.OutOfMemory;
        for (request.operations) |op| {
            switch (op) {
                .clear => |c| {
                    writer.writeInt(u8, 0) catch return error.OutOfMemory;
                    writer.writeFloat(f32, c.r) catch return error.OutOfMemory;
                    writer.writeFloat(f32, c.g) catch return error.OutOfMemory;
                    writer.writeFloat(f32, c.b) catch return error.OutOfMemory;
                    writer.writeFloat(f32, c.a) catch return error.OutOfMemory;
                },
                .copy_buffer => |buf| {
                    writer.writeInt(u8, 1) catch return error.OutOfMemory;
                    protocol.encodeBufferHandle(&writer, buf) catch return error.OutOfMemory;
                },
            }
        }
        writer.writeInt(u32, @intCast(request.wait_events.len)) catch return error.OutOfMemory;
        for (request.wait_events) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }
        writer.writeBool(request.signal_event != null) catch return error.OutOfMemory;
        if (request.signal_event) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_write_surface_frame),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn readSurfaceFrame(self: *VulkanClient, request: contract.SurfaceFrameReadRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(512) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeSurfaceHandle(&writer, request.surface) catch return error.OutOfMemory;
        protocol.encodeSurfaceFrame(&writer, request.frame) catch return error.OutOfMemory;
        protocol.encodeBufferHandle(&writer, request.buffer) catch return error.OutOfMemory;

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_read_surface_frame),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn presentSurfaceFrame(self: *VulkanClient, request: contract.PresentRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        const needed = 512 + request.wait_events.len * 16;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeSurfaceHandle(&writer, request.surface) catch return error.OutOfMemory;
        protocol.encodeSurfaceFrame(&writer, request.frame) catch return error.OutOfMemory;
        writer.writeInt(u32, @intCast(request.wait_events.len)) catch return error.OutOfMemory;
        for (request.wait_events) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }
        writer.writeBool(request.signal_event != null) catch return error.OutOfMemory;
        if (request.signal_event) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.vk_present_surface_frame),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }
};

const CudaCachedKernel = struct {
    format: gpu_abi.ArtifactFormat,
    entry_name: []u8,
    argument_count: u32,
    scalar_argument_count: u32,
    interface: gpu_abi.Interface,
    image_len: usize,
    image_hash_lo: u64,
    image_hash_hi: u64,
};

const CudaCachedObject = union(enum) {
    kernel: CudaCachedKernel,
    buffer: usize,
    stream: void,
    event: void,
    sequence: void,
};

fn imageDigest(bytes: []const u8) struct { lo: u64, hi: u64 } {
    return .{
        .lo = std.hash.Wyhash.hash(0, bytes),
        .hi = std.hash.Wyhash.hash(0x9e37_79b9_7f4a_7c15, bytes),
    };
}

fn artifactImageBytes(artifact: *const contract.KernelArtifact) contract.BackendError![]const u8 {
    return switch (artifact.payload) {
        .text => |text| if (artifact.format == .cuda_ptx) text else error.InvalidArtifact,
        .bytes => |bytes| bytes,
        else => error.InvalidArtifact,
    };
}

pub const CudaClient = struct {
    allocator: Allocator,
    transport: ClientTransport,
    caps: contract.BackendCapabilities,
    device_handle: i32 = 0,
    compute_major: i32 = 0,
    compute_minor: i32 = 0,
    name_buf: [256]u8 = @splat(0),
    driver_buf: [128]u8 = @splat(0),
    body_name_buf: [256]u8 = @splat(0),
    objects: std.AutoHashMapUnmanaged(BackendObjectId, CudaCachedObject) = .{},
    staging_memfd: transport_mod.Descriptor = -1,
    staging_shm: ?[]align(std.heap.page_size_min) u8 = null,
    staging_next: usize = 0,
    staging_in_flight: u8 = 0,

    fn initStagingUnlocked(self: *CudaClient) void {
        if (comptime builtin.os.tag != .linux) return;
        const memfd = transport_mod.createMemfd("tiny-gpu-broker-cu-stage") catch return;
        transport_mod.truncateMemfd(memfd, protocol.cuda_staging_total_bytes) catch {
            transport_mod.closeDescriptor(memfd);
            return;
        };
        const shm = transport_mod.mapSharedMemfd(
            memfd,
            protocol.cuda_staging_total_bytes,
        ) catch {
            transport_mod.closeDescriptor(memfd);
            return;
        };

        var req = Request{ .op = @backingInt(Op.cu_init_staging) };
        req.args[0] = protocol.cuda_staging_total_bytes;
        var rx_fds: [transport_mod.maximum_descriptors]transport_mod.Descriptor = undefined;
        var rx_fd_count: usize = 0;
        const resp = self.transport.callUnlocked(req, &.{memfd}, &rx_fds, &rx_fd_count) catch {
            transport_mod.unmapShared(shm);
            transport_mod.closeDescriptor(memfd);
            return;
        };
        transport_mod.closeDescriptors(rx_fds[0..rx_fd_count]);
        if (resp.status != 0) {
            transport_mod.unmapShared(shm);
            transport_mod.closeDescriptor(memfd);
            return;
        }
        self.staging_memfd = memfd;
        self.staging_shm = shm;
    }

    pub fn init(allocator: Allocator, device_ordinal: i32) contract.BackendError!*CudaClient {
        var transport = ClientTransport.spawnWithAllocator(allocator) catch |err| return mapTransportBackendError(err);
        errdefer transport.deinit();

        const self = allocator.create(CudaClient) catch return error.OutOfMemory;
        errdefer allocator.destroy(self);
        self.* = .{
            .allocator = allocator,
            .transport = transport,
            .caps = undefined,
        };

        self.transport.lock();
        defer self.transport.unlock();

        var init_req = Request{ .op = @backingInt(Op.cu_init) };
        init_req.args[0] = @bitCast(@as(i64, device_ordinal));
        const init_resp = self.transport.callSimpleUnlocked(init_req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(init_resp.status);
        self.device_handle = @truncate(@as(i64, @bitCast(init_resp.values[0])));
        self.compute_major = @truncate(@as(i64, @bitCast(init_resp.values[1])));
        self.compute_minor = @truncate(@as(i64, @bitCast(init_resp.values[2])));

        const caps_resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.cu_query_capabilities),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(caps_resp.status);
        const len = std.math.cast(usize, caps_resp.payload_len) orelse return error.RuntimeUnavailable;
        var reader = ShmReader.init(self.transport.shmSlice()[0..len]);
        self.caps = protocol.decodeCapabilities(&reader, &self.name_buf, &self.driver_buf) catch return error.RuntimeUnavailable;
        self.initStagingUnlocked();
        return self;
    }

    pub fn deinit(self: *CudaClient) void {
        var it = self.objects.iterator();
        while (it.next()) |entry| {
            switch (entry.value_ptr.*) {
                .kernel => |k| self.allocator.free(k.entry_name),
                else => {},
            }
        }
        self.objects.deinit(self.allocator);

        self.transport.lock();
        _ = self.transport.callSimpleUnlocked(.{ .op = @backingInt(Op.cu_deinit) }) catch {};
        self.transport.unlock();

        if (self.staging_shm) |mapping| {
            transport_mod.unmapShared(mapping);
            self.staging_shm = null;
        }
        if (self.staging_memfd >= 0) {
            transport_mod.closeDescriptor(self.staging_memfd);
            self.staging_memfd = -1;
        }

        self.transport.deinit();
        const allocator = self.allocator;
        allocator.destroy(self);
    }

    pub fn capabilities(self: *const CudaClient) contract.BackendCapabilities {
        var out = self.caps;
        out.identity.name = self.name_buf[0..self.caps.identity.name.len];
        if (self.caps.identity.driver_version) |drv| {
            out.identity.driver_version = self.driver_buf[0..drv.len];
        }
        return out;
    }

    pub fn deviceName(self: *const CudaClient) []const u8 {
        return self.name_buf[0..self.caps.identity.name.len];
    }

    fn verifyKernelIdentity(
        self: *const CudaClient,
        loaded: contract.LoadedArtifact,
        artifact: *const contract.KernelArtifact,
    ) contract.BackendError!*const CudaCachedKernel {
        if (loaded.backend != .cuda or (loaded.format != .cuda_ptx and loaded.format != .cuda_cubin)) {
            return error.InvalidArtifact;
        }
        const entry = self.objects.getPtr(loaded.id) orelse return error.InvalidArtifact;
        const kernel = switch (entry.*) {
            .kernel => |*k| k,
            else => return error.InvalidArtifact,
        };
        const image = artifactImageBytes(artifact) catch return error.ArtifactIdentityMismatch;
        const digest = imageDigest(image);
        if (artifact.backend != .cuda or artifact.format != kernel.format or loaded.format != kernel.format or
            image.len != kernel.image_len or digest.lo != kernel.image_hash_lo or digest.hi != kernel.image_hash_hi or
            !std.mem.eql(u8, artifact.entry_name, kernel.entry_name) or
            artifact.argument_count != kernel.argument_count or
            artifact.scalar_argument_count != kernel.scalar_argument_count or
            !std.meta.eql(artifact.interface, kernel.interface))
        {
            return error.ArtifactIdentityMismatch;
        }
        return kernel;
    }

    pub fn loadArtifact(
        self: *CudaClient,
        artifact: *const contract.KernelArtifact,
        load_failure: *?contract.ArtifactLoadFailure,
    ) contract.BackendError!contract.LoadedArtifact {
        load_failure.* = null;
        if (artifact.backend != .cuda) return error.CapabilityMismatch;
        if (artifact.format != .cuda_ptx and artifact.format != .cuda_cubin) return error.UnsupportedArtifactFormat;
        if (artifact.entry_name.len == 0) return error.InvalidArtifact;
        if (artifact.argument_count > runtime_root.cuda.runtime.max_kernel_args) return error.KernelArgumentLimitExceeded;

        const image = try artifactImageBytes(artifact);
        if (image.len == 0) return error.InvalidArtifact;

        try self.objects.ensureUnusedCapacity(self.allocator, 1);
        const entry_name_copy = self.allocator.dupe(u8, artifact.entry_name) catch return error.OutOfMemory;
        errdefer self.allocator.free(entry_name_copy);

        self.transport.lock();
        defer self.transport.unlock();

        const needed = 512 + artifact.entry_name.len + image.len;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u8, @backingInt(artifact.backend)) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(artifact.format)) catch return error.OutOfMemory;
        writer.writeBytes(artifact.entry_name) catch return error.OutOfMemory;
        writer.writeInt(u32, artifact.argument_count) catch return error.OutOfMemory;
        writer.writeInt(u32, artifact.scalar_argument_count) catch return error.OutOfMemory;
        protocol.encodeInterface(&writer, artifact.interface) catch return error.OutOfMemory;
        writer.writeBytes(image) catch return error.OutOfMemory;

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.cu_load_artifact),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        if (resp.status != 0) {
            if (resp.values[0] != 0) {
                load_failure.* = .{
                    .artifact_sm = @intCast(resp.values[1]),
                    .device_sm = @intCast(resp.values[2]),
                };
            }
            try protocol.backendErrorFromWire(resp.status);
        }
        const id = resp.values[0];
        const digest = imageDigest(image);
        self.objects.putAssumeCapacity(id, .{
            .kernel = .{
                .format = artifact.format,
                .entry_name = entry_name_copy,
                .argument_count = artifact.argument_count,
                .scalar_argument_count = artifact.scalar_argument_count,
                .interface = artifact.interface,
                .image_len = image.len,
                .image_hash_lo = digest.lo,
                .image_hash_hi = digest.hi,
            },
        });
        return .{
            .id = id,
            .backend = .cuda,
            .format = artifact.format,
        };
    }

    pub fn validateLoadedArtifact(
        self: *CudaClient,
        artifact: *const contract.KernelArtifact,
        loaded: contract.LoadedArtifact,
    ) contract.BackendError!void {
        _ = try self.verifyKernelIdentity(loaded, artifact);
        const image = try artifactImageBytes(artifact);

        self.transport.lock();
        defer self.transport.unlock();

        const needed = 512 + artifact.entry_name.len + image.len;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u8, @backingInt(artifact.backend)) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(artifact.format)) catch return error.OutOfMemory;
        writer.writeBytes(artifact.entry_name) catch return error.OutOfMemory;
        writer.writeInt(u32, artifact.argument_count) catch return error.OutOfMemory;
        writer.writeInt(u32, artifact.scalar_argument_count) catch return error.OutOfMemory;
        protocol.encodeInterface(&writer, artifact.interface) catch return error.OutOfMemory;
        writer.writeBytes(image) catch return error.OutOfMemory;

        var req = Request{
            .op = @backingInt(Op.cu_validate_loaded_artifact),
            .payload_len = writer.written(),
        };
        req.args[0] = loaded.id;
        req.args[1] = @backingInt(loaded.format);
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn queryBodyResources(
        self: *CudaClient,
        loaded: contract.LoadedArtifact,
        geometry: gpu_abi.LaunchGeometry,
    ) contract.BackendError!gpu_core.body.Resources {
        if (loaded.backend != .cuda or (loaded.format != .cuda_ptx and loaded.format != .cuda_cubin)) {
            return error.InvalidArtifact;
        }
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_query_body_resources) };
        req.args[0] = loaded.id;
        req.args[1] = @backingInt(loaded.format);
        req.args[2] = geometry.grid[0];
        req.args[3] = geometry.grid[1];
        req.args[4] = geometry.grid[2];
        req.args[5] = geometry.threadgroup[0];
        req.args[6] = geometry.threadgroup[1];
        req.args[7] = geometry.threadgroup[2];
        req.args[8] = geometry.dynamic_shared_memory_bytes;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RuntimeUnavailable;
        var reader = ShmReader.init(self.transport.shmSlice()[0..len]);
        return protocol.decodeBodyResources(&reader, &self.body_name_buf) catch return error.RuntimeUnavailable;
    }

    pub fn allocateBuffer(self: *CudaClient, request: contract.BufferAllocation) contract.BackendError!contract.BufferHandle {
        if (request.byte_size == 0) return error.InvalidBuffer;
        try self.objects.ensureUnusedCapacity(self.allocator, 1);

        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_allocate_buffer) };
        req.args[0] = request.byte_size;
        req.args[1] = request.alignment;
        req.args[2] = @backingInt(request.memory);
        req.args[3] = if (request.dtype != null) 1 else 0;
        req.args[4] = if (request.dtype) |d| @backingInt(d) else 0;
        req.args[5] = if (request.element_count != null) 1 else 0;
        req.args[6] = request.element_count orelse 0;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const id = resp.values[0];
        const byte_size = std.math.cast(usize, resp.values[1]) orelse return error.OutOfMemory;
        self.objects.putAssumeCapacity(id, .{ .buffer = byte_size });
        return .{
            .id = id,
            .backend = .cuda,
            .byte_size = byte_size,
            .ownership = .backend,
        };
    }

    pub fn writeBuffer(self: *CudaClient, request: contract.BufferWriteRequest) contract.BackendError!void {
        if (request.handle.backend != .cuda) return error.InvalidBuffer;
        if (request.stream) |stream| if (stream.backend != .cuda) return error.InvalidStream;
        if (request.bytes.len > request.handle.byte_size) return error.InvalidBuffer;
        self.transport.lock();
        defer self.transport.unlock();

        if (request.stream) |stream| {
            if (self.staging_shm) |staging| {
                if (request.bytes.len != 0) {
                    var offset: usize = 0;
                    while (offset < request.bytes.len) {
                        const slot_idx = self.staging_next;
                        self.staging_next = (slot_idx + 1) % protocol.cuda_staging_slot_count;
                        const slot_bit: u8 = @as(u8, 1) << @intCast(slot_idx);
                        if ((self.staging_in_flight & slot_bit) != 0) {
                            var wait_req = Request{ .op = @backingInt(Op.cu_wait_staging_slot) };
                            wait_req.args[0] = slot_idx;
                            const wait_resp = self.transport.callSimpleUnlocked(wait_req) catch |err| return mapTransportBackendError(err);
                            try protocol.backendErrorFromWire(wait_resp.status);
                            const completed: u8 = @truncate(wait_resp.values[0]);
                            self.staging_in_flight &= ~(completed | slot_bit);
                        }
                        const chunk_len = @min(request.bytes.len - offset, protocol.cuda_staging_slot_bytes);
                        const slot_offset = slot_idx * protocol.cuda_staging_slot_bytes;
                        @memcpy(staging[slot_offset..][0..chunk_len], request.bytes[offset..][0..chunk_len]);

                        var req = Request{ .op = @backingInt(Op.cu_write_buffer_staged) };
                        req.args[0] = request.handle.id;
                        req.args[1] = request.handle.byte_size;
                        req.args[2] = @backingInt(request.handle.ownership);
                        req.args[3] = offset;
                        req.args[4] = chunk_len;
                        req.args[5] = stream.id;
                        req.args[6] = slot_idx;
                        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
                        try protocol.backendErrorFromWire(resp.status);
                        const completed: u8 = @truncate(resp.values[0]);
                        self.staging_in_flight = (self.staging_in_flight & ~completed) | slot_bit;
                        offset += chunk_len;
                    }
                    return;
                }
            }
        }

        self.transport.ensureShmUnlocked(request.bytes.len) catch |err| return mapTransportBackendError(err);
        if (request.bytes.len != 0) @memcpy(self.transport.shmSlice()[0..request.bytes.len], request.bytes);

        var req = Request{
            .op = @backingInt(Op.cu_write_buffer),
            .payload_len = request.bytes.len,
        };
        req.args[0] = request.handle.id;
        req.args[1] = request.handle.byte_size;
        req.args[2] = @backingInt(request.handle.ownership);
        req.args[3] = if (request.stream != null) 1 else 0;
        req.args[4] = if (request.stream) |s| s.id else 0;
        req.args[5] = if (request.stream) |s| @backingInt(s.backend) else 0;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn fillBuffer(self: *CudaClient, request: contract.BufferFillRequest) contract.BackendError!void {
        if (request.handle.backend != .cuda) return error.InvalidBuffer;
        if (try request.byteSize() != request.handle.byte_size) return error.UnsupportedOperation;
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_fill_buffer) };
        req.args[0] = request.handle.id;
        req.args[1] = request.handle.byte_size;
        req.args[2] = @backingInt(request.handle.ownership);
        req.args[3] = request.pattern;
        req.args[4] = if (request.stream != null) 1 else 0;
        req.args[5] = if (request.stream) |s| s.id else 0;
        req.args[6] = if (request.stream) |s| @backingInt(s.backend) else 0;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn readBuffer(self: *CudaClient, request: contract.BufferReadRequest) contract.BackendError!void {
        if (request.handle.backend != .cuda) return error.InvalidBuffer;
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(request.bytes.len) catch |err| return mapTransportBackendError(err);

        var req = Request{ .op = @backingInt(Op.cu_read_buffer) };
        req.args[0] = request.handle.id;
        req.args[1] = request.handle.byte_size;
        req.args[2] = @backingInt(request.handle.ownership);
        req.args[3] = request.byte_offset;
        req.args[4] = request.bytes.len;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const len = std.math.cast(usize, resp.payload_len) orelse return error.RuntimeUnavailable;
        if (len > request.bytes.len) return error.RuntimeUnavailable;
        if (len != 0) @memcpy(request.bytes[0..len], self.transport.shmSlice()[0..len]);
    }

    pub fn createStream(self: *CudaClient, request: contract.StreamAllocation) contract.BackendError!contract.StreamHandle {
        try self.objects.ensureUnusedCapacity(self.allocator, 1);
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_create_stream) };
        req.args[0] = if (request.non_blocking) 1 else 0;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const id = resp.values[0];
        self.objects.putAssumeCapacity(id, .{ .stream = {} });
        return .{ .id = id, .backend = .cuda };
    }

    pub fn createEvent(self: *CudaClient) contract.BackendError!contract.EventHandle {
        try self.objects.ensureUnusedCapacity(self.allocator, 1);
        self.transport.lock();
        defer self.transport.unlock();

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.cu_create_event),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        const id = resp.values[0];
        self.objects.putAssumeCapacity(id, .{ .event = {} });
        return .{ .id = id, .backend = .cuda };
    }

    pub fn launch(self: *CudaClient, request: contract.LaunchRequest) contract.BackendError!void {
        if (request.artifact.backend != .cuda or (request.artifact.format != .cuda_ptx and request.artifact.format != .cuda_cubin)) {
            return error.CapabilityMismatch;
        }
        const loaded_handle = request.loaded_artifact orelse return error.InvalidArtifact;
        _ = try self.verifyKernelIdentity(loaded_handle, request.artifact);

        self.transport.lock();
        defer self.transport.unlock();

        const needed = 512 + request.buffers.len * 64 + request.scalar_arguments.len * 16 +
            (if (request.argument_order) |o| o.len * 16 else 0) + request.wait_events.len * 16;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        protocol.encodeLaunchBody(&writer, request) catch return error.OutOfMemory;
        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.cu_launch),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn recordSequence(self: *CudaClient, request: contract.SequenceRecordRequest) contract.BackendError!contract.SequenceHandle {
        const capacity = request.capacity;
        const per_dispatch = @sizeOf(runtime_root.cuda.runtime.GraphDispatch) + @sizeOf(u32) + @sizeOf(u16);
        const dispatch_bytes = std.math.mul(usize, capacity.dispatches, per_dispatch) catch return error.Overflow;
        const per_arg = @sizeOf(runtime_root.cuda.runtime.KernelArg) + @sizeOf(u32);
        const argument_bytes = std.math.mul(usize, capacity.arguments, per_arg) catch return error.Overflow;

        const dispatch_stage = self.allocator.alloc(u8, dispatch_bytes) catch
            return contract.refuseSequenceBytes(request, cuda_mod.sequenceRequirements);
        defer self.allocator.free(dispatch_stage);
        const arg_stage = self.allocator.alloc(u8, argument_bytes) catch
            return contract.refuseSequenceBytes(request, cuda_mod.sequenceRequirements);
        defer self.allocator.free(arg_stage);

        self.objects.ensureUnusedCapacity(self.allocator, 1) catch |err|
            return contract.refuseRecordReservation(request, cuda_mod.sequenceRequirements, "object_table", err);

        for (request.dispatches, 0..) |dispatch, index| {
            if (request.failure) |failure| failure.* = .{
                .stage = .record,
                .dispatch_index = index,
                .dispatch_name = dispatch.name,
            };
            const loaded_handle = dispatch.launch.loaded_artifact orelse return error.InvalidArtifact;
            _ = try self.verifyKernelIdentity(loaded_handle, dispatch.launch.artifact);
        }

        self.transport.lock();
        defer self.transport.unlock();

        var needed: usize = 64;
        for (request.dispatches) |dispatch| {
            needed += 256 + dispatch.launch.buffers.len * 64 + dispatch.launch.scalar_arguments.len * 16 +
                (if (dispatch.launch.argument_order) |o| o.len * 16 else 0) + dispatch.launch.wait_events.len * 16;
        }
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u32, capacity.dispatches) catch return error.OutOfMemory;
        writer.writeInt(u32, capacity.arguments) catch return error.OutOfMemory;
        writer.writeInt(u32, @intCast(request.dispatches.len)) catch return error.OutOfMemory;
        for (request.dispatches) |dispatch| {
            protocol.encodeLaunchBody(&writer, dispatch.launch) catch return error.OutOfMemory;
        }

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.cu_record_sequence),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        if (resp.status != 0) {
            if (request.failure) |failure| {
                const idx: ?usize = if (resp.values[0] != 0) @intCast(resp.values[1]) else null;
                failure.* = .{
                    .stage = .record,
                    .dispatch_index = idx,
                    .dispatch_name = if (idx) |i| if (i < request.dispatches.len) request.dispatches[i].name else null else null,
                };
            }
            try protocol.backendErrorFromWire(resp.status);
        }
        const id = resp.values[0];
        self.objects.putAssumeCapacity(id, .{ .sequence = {} });
        return .{ .id = id, .backend = .cuda };
    }

    pub fn submitSequence(self: *CudaClient, request: contract.SequenceSubmitRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        const needed = 128 + request.wait_events.len * 16 + request.scalar_patches.len * 24;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);

        var writer = ShmWriter.init(self.transport.shmSlice());
        writer.writeInt(u64, request.sequence.id) catch return error.OutOfMemory;
        writer.writeInt(u8, @backingInt(request.sequence.backend)) catch return error.OutOfMemory;
        writer.writeBool(request.stream != null) catch return error.OutOfMemory;
        if (request.stream) |s| {
            writer.writeInt(u64, s.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(s.backend)) catch return error.OutOfMemory;
        }
        writer.writeInt(u32, @intCast(request.wait_events.len)) catch return error.OutOfMemory;
        for (request.wait_events) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }
        writer.writeBool(request.signal_event != null) catch return error.OutOfMemory;
        if (request.signal_event) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
            writer.writeInt(u8, @backingInt(ev.backend)) catch return error.OutOfMemory;
        }
        writer.writeInt(u32, @intCast(request.scalar_patches.len)) catch return error.OutOfMemory;
        for (request.scalar_patches) |patch| {
            writer.writeInt(u32, patch.dispatch_index) catch return error.OutOfMemory;
            writer.writeInt(u32, patch.scalar_index) catch return error.OutOfMemory;
            protocol.encodeScalarArgument(&writer, patch.value) catch return error.OutOfMemory;
        }

        const resp = self.transport.callSimpleUnlocked(.{
            .op = @backingInt(Op.cu_submit_sequence),
            .payload_len = writer.written(),
        }) catch |err| return mapTransportBackendError(err);
        if (resp.status != 0) {
            if (request.failure) |f| {
                f.stage = .submit;
                if (resp.values[0] != 0) f.dispatch_index = @intCast(resp.values[1]);
            }
            try protocol.backendErrorFromWire(resp.status);
        }
    }

    pub fn synchronize(self: *CudaClient, request: contract.SyncRequest) contract.BackendError!void {
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_synchronize) };
        req.args[0] = @backingInt(request.scope);
        switch (request.scope) {
            .default_stream, .device => {},
            .stream => {
                const s = request.stream orelse return error.InvalidStream;
                req.args[1] = s.id;
                req.args[2] = @backingInt(s.backend);
            },
            .event => {
                const ev = request.event orelse return error.InvalidEvent;
                req.args[1] = ev.id;
                req.args[2] = @backingInt(ev.backend);
            },
        }
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn queryEvent(self: *CudaClient, request: contract.EventQueryRequest) contract.BackendError!bool {
        if (request.event.backend != .cuda) return error.InvalidEvent;
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_query_event) };
        req.args[0] = request.event.id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return resp.values[0] != 0;
    }

    pub fn queryStream(self: *CudaClient, request: contract.StreamQueryRequest) contract.BackendError!bool {
        if (request.stream.backend != .cuda) return error.InvalidStream;
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_query_stream) };
        req.args[0] = request.stream.id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return resp.values[0] != 0;
    }

    pub fn recordEvent(self: *CudaClient, request: contract.EventRecordRequest) contract.BackendError!void {
        if (request.stream.backend != .cuda) return error.InvalidStream;
        if (request.event.backend != .cuda) return error.InvalidEvent;
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_record_event) };
        req.args[0] = request.stream.id;
        req.args[1] = request.event.id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn waitEvents(self: *CudaClient, request: contract.StreamWaitRequest) contract.BackendError!void {
        if (request.stream.backend != .cuda) return error.InvalidStream;
        for (request.wait_events) |ev| {
            if (ev.backend != .cuda) return error.InvalidEvent;
        }
        if (request.wait_events.len == 0) return;

        self.transport.lock();
        defer self.transport.unlock();

        const needed = std.math.mul(usize, request.wait_events.len, @sizeOf(u64)) catch return error.OutOfMemory;
        self.transport.ensureShmUnlocked(needed) catch |err| return mapTransportBackendError(err);
        var writer = ShmWriter.init(self.transport.shmSlice());
        for (request.wait_events) |ev| {
            writer.writeInt(u64, ev.id) catch return error.OutOfMemory;
        }

        var req = Request{
            .op = @backingInt(Op.cu_wait_events),
            .payload_len = writer.written(),
        };
        req.args[0] = request.stream.id;
        req.args[1] = request.wait_events.len;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
    }

    pub fn elapsedEventNs(self: *CudaClient, request: contract.EventElapsedRequest) contract.BackendError!u64 {
        if (request.start.backend != .cuda or request.end.backend != .cuda) return error.InvalidEvent;
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_elapsed_event_ns) };
        req.args[0] = request.start.id;
        req.args[1] = request.end.id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        try protocol.backendErrorFromWire(resp.status);
        return resp.values[0];
    }

    pub fn destroyObject(self: *CudaClient, id: BackendObjectId) void {
        self.transport.lock();
        var req = Request{ .op = @backingInt(Op.cu_destroy_object) };
        req.args[0] = id;
        _ = self.transport.callSimpleUnlocked(req) catch {};
        self.transport.unlock();

        if (self.objects.fetchRemove(id)) |entry| {
            switch (entry.value) {
                .kernel => |k| self.allocator.free(k.entry_name),
                else => {},
            }
        }
    }

    pub fn directInspect(self: *const CudaClient, kind: gpu_core.direct.ObjectKind, id: u64) gpu_core.direct.Error!gpu_core.direct.ObjectInfo {
        const object = self.objects.getPtr(id) orelse return error.StaleObject;
        switch (object.*) {
            .kernel => if (kind == .kernel) return .{},
            .stream => if (kind == .stream) return .{},
            .buffer => |bytes| if (kind == .buffer) return .{ .bytes = bytes },
            else => {},
        }
        return error.WrongObjectKind;
    }

    pub fn directPrepare(self: *const CudaClient, tuple: *gpu_core.direct.Tuple) gpu_core.direct.Error!void {
        const count = tuple.buffer_count + tuple.scalar_count;
        try self.capabilities().validateLaunchGeometry(tuple.geometry);
        const layout = try gpu_core.arguments.Layout.init(
            tuple.buffer_count,
            tuple.scalar_count,
            tuple.argument_order[0..count],
        );
        const object = self.objects.getPtr(tuple.loaded_kernel.id) orelse return error.StaleObject;
        const loaded = switch (object.*) {
            .kernel => |*k| k,
            else => return error.WrongObjectKind,
        };
        if (count != loaded.argument_count) return error.LaunchArgumentMismatch;
        var buffer_mask: u32 = 0;
        for (tuple.buffers[0..tuple.buffer_count], 0..) |buffer, index| {
            const slot = layout.buffers[index];
            tuple.words[slot] = buffer.object.id;
            buffer_mask |= @as(u32, 1) << @as(u5, @intCast(slot));
        }
        tuple.entry = buffer_mask;
        for (tuple.scalars[0..tuple.scalar_count], 0..) |scalar, index| {
            tuple.words[layout.scalars[index]] = switch (scalar) {
                .i32 => |value| @as(u32, @bitCast(value)),
                .u32 => |value| value,
                .i64 => |value| @bitCast(value),
                .u64 => |value| value,
                .f32 => |value| @as(u32, @bitCast(value)),
                .f64 => |value| @bitCast(value),
            };
        }
    }

    pub fn directLaunch(
        self: *CudaClient,
        tuple: *const gpu_core.direct.Tuple,
        stream_ref: ?gpu_core.direct.ObjectRef,
    ) gpu_core.direct.Effect {
        const count = tuple.buffer_count + tuple.scalar_count;
        self.transport.lock();
        defer self.transport.unlock();

        const payload_bytes = count * @sizeOf(u64);
        self.transport.ensureShmUnlocked(payload_bytes) catch |err| return .{
            .published = false,
            .failure = mapTransportBackendError(err),
            .stage = .preparation,
        };
        var writer = ShmWriter.init(self.transport.shmSlice());
        for (tuple.words[0..count]) |word| writer.writeInt(u64, word) catch return .{
            .published = false,
            .failure = error.OutOfMemory,
            .stage = .preparation,
        };

        var req = Request{
            .op = @backingInt(Op.cu_direct_launch),
            .payload_len = writer.written(),
        };
        req.args[0] = tuple.loaded_kernel.id;
        req.args[1] = stream_ref.?.id;
        req.args[2] = tuple.geometry.grid[0];
        req.args[3] = tuple.geometry.grid[1];
        req.args[4] = tuple.geometry.grid[2];
        req.args[5] = tuple.geometry.threadgroup[0];
        req.args[6] = tuple.geometry.threadgroup[1];
        req.args[7] = tuple.geometry.threadgroup[2];
        req.args[8] = tuple.geometry.dynamic_shared_memory_bytes;
        req.args[9] = count;
        req.args[10] = tuple.entry;

        const resp = self.transport.callSimpleUnlocked(req) catch |err| return .{
            .published = true,
            .failure = mapTransportBackendError(err),
        };
        const stage = std.enums.fromInt(gpu_core.direct.Stage, @as(u8, @truncate(resp.values[1]))) orelse .launch;
        return .{
            .published = resp.values[0] != 0,
            .failure = protocol.anyErrorFromWire(resp.status),
            .stage = stage,
        };
    }

    pub fn directFill(
        self: *CudaClient,
        object: gpu_core.direct.ObjectRef,
        pattern: u32,
        stream_ref: ?gpu_core.direct.ObjectRef,
    ) gpu_core.direct.Effect {
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_direct_fill) };
        req.args[0] = object.id;
        req.args[1] = pattern;
        req.args[2] = stream_ref.?.id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return .{
            .published = true,
            .failure = mapTransportBackendError(err),
            .stage = .fill,
        };
        const stage = std.enums.fromInt(gpu_core.direct.Stage, @as(u8, @truncate(resp.values[1]))) orelse .fill;
        return .{
            .published = resp.values[0] != 0,
            .failure = protocol.anyErrorFromWire(resp.status),
            .stage = stage,
        };
    }

    pub fn directWrite(
        self: *CudaClient,
        object: gpu_core.direct.ObjectRef,
        bytes: []const u8,
        stream_ref: ?gpu_core.direct.ObjectRef,
    ) gpu_core.direct.Effect {
        self.transport.lock();
        defer self.transport.unlock();

        self.transport.ensureShmUnlocked(bytes.len) catch |err| return .{
            .published = false,
            .failure = mapTransportBackendError(err),
            .stage = .transfer,
        };
        if (bytes.len != 0) @memcpy(self.transport.shmSlice()[0..bytes.len], bytes);

        var req = Request{
            .op = @backingInt(Op.cu_direct_write),
            .payload_len = bytes.len,
        };
        req.args[0] = object.id;
        req.args[1] = stream_ref.?.id;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return .{
            .published = true,
            .failure = mapTransportBackendError(err),
            .stage = .transfer,
        };
        const stage = std.enums.fromInt(gpu_core.direct.Stage, @as(u8, @truncate(resp.values[1]))) orelse .transfer;
        return .{
            .published = resp.values[0] != 0,
            .failure = protocol.anyErrorFromWire(resp.status),
            .stage = stage,
        };
    }

    pub fn directComplete(
        self: *CudaClient,
        stream_ref: ?gpu_core.direct.ObjectRef,
        had_writes: bool,
    ) anyerror!void {
        self.transport.lock();
        defer self.transport.unlock();

        var req = Request{ .op = @backingInt(Op.cu_direct_complete) };
        req.args[0] = stream_ref.?.id;
        req.args[1] = if (had_writes) 1 else 0;
        const resp = self.transport.callSimpleUnlocked(req) catch |err| return mapTransportBackendError(err);
        if (protocol.anyErrorFromWire(resp.status)) |err| return err;
    }
};

pub const EnumerateFilter = struct {
    cuda: bool = true,
    vulkan: bool = true,
};

pub fn isAvailable() bool {
    if (comptime builtin.os.tag != .linux) return false;
    var path_buf: [transport_mod.max_path_bytes]u8 = undefined;
    return transport_mod.resolveBrokerPath(&path_buf) != null;
}

pub fn enumerateDevices(out: []gpu_abi.DeviceDescriptor) gpu_core.enumerate.DeviceEnumeration {
    return enumerateDevicesFiltered(.{}, out);
}

pub fn enumerateDevicesFiltered(
    filter: EnumerateFilter,
    out: []gpu_abi.DeviceDescriptor,
) gpu_core.enumerate.DeviceEnumeration {
    if (comptime builtin.os.tag != .linux) return .{};
    if (!filter.cuda and !filter.vulkan) return .{};
    if (!isAvailable()) return .{};

    var transport = ClientTransport.spawn() catch return .{};
    defer transport.deinit();

    transport.lock();
    defer transport.unlock();

    var mask: u64 = 0;
    if (filter.cuda) mask |= 1;
    if (filter.vulkan) mask |= 2;

    var req = Request{ .op = @backingInt(Op.enumerate_devices) };
    req.args[0] = mask;
    const resp = transport.callSimpleUnlocked(req) catch return .{};
    if (resp.status != 0) return .{};

    const payload_len = std.math.cast(usize, resp.payload_len) orelse return .{};
    const shm = transport.shmSlice();
    if (payload_len > shm.len) return .{};

    var reader = ShmReader.init(shm[0..payload_len]);
    const count = reader.readInt(u32) catch return .{};
    const reported_total = std.math.cast(usize, resp.values[0]) orelse @as(usize, count);

    var written: usize = 0;
    for (0..count) |_| {
        const desc = protocol.decodeDeviceDescriptor(&reader) catch return .{};
        if (written < out.len) {
            out[written] = desc;
            written += 1;
        }
    }

    return .{
        .written = written,
        .total = @max(reported_total, @as(usize, count)),
    };
}
