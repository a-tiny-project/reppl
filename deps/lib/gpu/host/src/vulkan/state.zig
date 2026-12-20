const std = @import("std");
const builtin = @import("builtin");
const sys = @import("sys");
const contract = @import("gpu_core").contract;
const broker_mod = @import("../broker/root.zig");
const observation = @import("observation.zig");
const device_mod = @import("device.zig");
const stream_mod = @import("stream.zig");
const buffer_mod = @import("buffer.zig");
const raster_mod = @import("raster.zig");
const dmabuf_mod = @import("dmabuf.zig");
const objects = @import("objects.zig");
const errors = @import("errors.zig");
const capabilities = @import("capabilities.zig");
const compute = @import("compute.zig");
const render_mod = @import("render.zig");
const surface_mod = @import("surface.zig");

const Allocator = std.mem.Allocator;
const BackendObjectId = contract.BackendObjectId;
const Runtime = device_mod.Runtime;
const Object = objects.Object;
const ObjectTable = objects.ObjectTable;
const ObjectSlot = objects.ObjectSlot;
const AllocationObservation = observation.AllocationObservation;
const CapacityDetail = objects.CapacityDetail;
const Limits = objects.Limits;

pub const Requirements = struct {
    state_bytes: usize,
    object_table_bytes: usize,
    host_reserved_bytes: usize,
    driver_private_bytes: enum { unmeasured } = .unmeasured,
};

pub const Options = struct {
    limits: Limits = .{},
    object_slots: ?[]ObjectSlot = null,
};

pub const DeviceOptions = struct {
    limits: Limits = .{},
    object_slots: ?[]ObjectSlot = null,
    runtime: Runtime.InitOptions = .{},
};

pub fn requirements(limits: Limits) error{ Overflow, CapacityExceeded }!Requirements {
    if (limits.max_objects > objects.max_objects) return error.CapacityExceeded;
    const object_table_bytes = try ObjectTable.slotBytes(limits.max_objects);
    const host_reserved_bytes = try std.math.add(usize, @sizeOf(State), object_table_bytes);
    return .{
        .state_bytes = @sizeOf(State),
        .object_table_bytes = object_table_bytes,
        .host_reserved_bytes = host_reserved_bytes,
    };
}

pub const RuntimeStorage = union(enum) {
    none,
    borrowed: *Runtime,
    owned: Runtime,

    pub fn ptr(self: *RuntimeStorage) ?*Runtime {
        return switch (self.*) {
            .none => null,
            .borrowed => |runtime| runtime,
            .owned => |*runtime| runtime,
        };
    }

    pub fn deinit(self: *RuntimeStorage) void {
        switch (self.*) {
            .none, .borrowed => {},
            .owned => |*runtime| runtime.deinit(),
        }
        self.* = .none;
    }
};

pub const RasterSlot = union(enum) {
    untried,
    unavailable,
    ready: raster_mod.Raster,
};

pub const State = struct {
    allocator: Allocator,
    runtime: RuntimeStorage = .none,
    broker: ?*broker_mod.client.VulkanClient = null,
    objects: ObjectTable = .{},
    capacity_detail: ?CapacityDetail = null,
    raster: RasterSlot = .untried,
    caps: ?contract.BackendCapabilities = null,
    presenting: ?BackendObjectId = null,

    pub fn init(allocator: Allocator) contract.BackendError!State {
        return initWithOptions(allocator, .{});
    }

    pub fn initWithOptions(allocator: Allocator, options: Options) contract.BackendError!State {
        _ = try requirements(options.limits);
        const table = try objects.initObjectTable(allocator, options.limits.max_objects, options.object_slots);
        return .{
            .allocator = allocator,
            .objects = table,
        };
    }

    pub fn initDevice(allocator: Allocator, device_ordinal: i32) contract.BackendError!State {
        var diagnostic: []const u8 = "none";
        return initDeviceWith(allocator, device_ordinal, &diagnostic, .{});
    }

    pub fn initDeviceDiagnosed(allocator: Allocator, device_ordinal: i32, diagnostic: *[]const u8) contract.BackendError!State {
        return initDeviceWith(allocator, device_ordinal, diagnostic, .{});
    }

    pub fn initDeviceObserved(allocator: Allocator, device_ordinal: i32, diagnostic: *[]const u8, observer: *AllocationObservation) contract.BackendError!State {
        return initDeviceWith(allocator, device_ordinal, diagnostic, .{ .observer = observer });
    }

    pub fn initDeviceWith(allocator: Allocator, device_ordinal: i32, diagnostic: *[]const u8, options: Runtime.InitOptions) contract.BackendError!State {
        return initDeviceWithOptions(allocator, device_ordinal, diagnostic, .{ .runtime = options });
    }

    pub fn initDeviceWithOptions(
        allocator: Allocator,
        device_ordinal: i32,
        diagnostic: *[]const u8,
        options: DeviceOptions,
    ) contract.BackendError!State {
        _ = try requirements(options.limits);
        if (options.object_slots) |slots| {
            if (slots.len < options.limits.max_objects) return error.CapacityExceeded;
        }
        if (comptime builtin.os.tag == .linux and !builtin.link_libc) {
            if (options.limits.max_objects != objects.default_max_objects or options.object_slots != null) {
                return error.UnsupportedOperation;
            }
            const client = try broker_mod.client.VulkanClient.init(allocator, device_ordinal, diagnostic, options.runtime);
            return .{
                .allocator = allocator,
                .broker = client,
            };
        }
        var runtime = Runtime.initWith(allocator, device_ordinal, options.runtime) catch |err| {
            diagnostic.* = @errorName(err);
            return errors.mapRuntimeError(err);
        };
        errdefer runtime.deinit();
        const table = try objects.initObjectTable(allocator, options.limits.max_objects, options.object_slots);
        diagnostic.* = "none";
        return .{
            .allocator = allocator,
            .runtime = .{ .owned = runtime },
            .objects = table,
        };
    }

    pub fn initWithRuntime(allocator: Allocator, runtime: ?*Runtime) contract.BackendError!State {
        return initWithRuntimeOptions(allocator, runtime, .{});
    }

    pub fn initWithRuntimeOptions(allocator: Allocator, runtime: ?*Runtime, options: Options) contract.BackendError!State {
        _ = try requirements(options.limits);
        const table = try objects.initObjectTable(allocator, options.limits.max_objects, options.object_slots);
        return .{
            .allocator = allocator,
            .runtime = if (runtime) |rt| .{ .borrowed = rt } else .none,
            .objects = table,
        };
    }

    pub fn deinit(self: *State) void {
        if (self.broker) |client| {
            client.deinit();
            self.broker = null;
        }
        var it = self.objects.iterator();
        while (it.next()) |object| {
            self.deinitObject(object);
        }
        self.objects.deinit(self.allocator);
        switch (self.raster) {
            .ready => |*raster| raster.deinit(),
            .untried, .unavailable => {},
        }
        self.raster = .untried;
        self.caps = null;
        self.runtime.deinit();
    }

    pub fn deinitObject(self: *State, object: *Object) void {
        switch (object.*) {
            .loaded_artifact => |*loaded| {
                loaded.kernel.deinit();
                self.allocator.free(loaded.entry_name);
            },
            .sequence => |*sequence| sequence.deinit(),
            .image => |*texture| texture.image.destroy(self.liveRaster()),
            .render_pipeline => |*pipeline| pipeline.pipeline.destroy(self.liveRaster()),
            .render_bindings => |*bindings| bindings.set.destroy(self.liveRaster()),
            .render_bundle => |bundle| self.liveRaster().freeBundle(bundle.command_buffer),
            .dmabuf_target => |shared| {
                shared.target.destroy(self.liveRaster());
                self.allocator.destroy(shared);
            },
            .buffer => |*buffer| buffer.deinit(),
            .stream => |stream| stream._runtime.destroyStream(stream),
            .event => |event| event._runtime.destroyEvent(event),
            .surface => |surface| {
                const raster = self.liveRaster();
                if (surface.held_dmabuf) |held| {
                    surface.target.abandon(held);
                    surface.held_dmabuf = null;
                }
                const count = surface.target.count;
                surface.target.destroy(raster);
                for (surface.images[0..count]) |*img| img.destroy(raster);
                self.allocator.destroy(surface);
            },
            .texture, .surface_frame => {},
        }
        object.* = undefined;
    }

    pub fn capacityFailure(self: *const State) ?CapacityDetail {
        return self.capacity_detail;
    }

    pub fn objectCount(self: *const State) usize {
        return self.objects.count();
    }

    pub fn objectCapacity(self: *const State) usize {
        return self.objects.capacity();
    }

    pub fn ensureObjectCapacity(self: *State, needed: usize) contract.BackendError!void {
        self.capacity_detail = null;
        return self.objects.ensureUnusedCapacity(needed) catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .objects,
                    .limit = self.objects.capacity(),
                    .used = self.objects.count(),
                    .requested = needed,
                };
                return error.CapacityExceeded;
            },
            error.IdentityExhausted => return error.IdentityExhausted,
        };
    }

    pub fn rasterState(self: *State) contract.BackendError!*raster_mod.Raster {
        switch (self.raster) {
            .ready => |*raster| return raster,
            .unavailable => return error.CapabilityMismatch,
            .untried => {},
        }
        const rt = self.runtime.ptr() orelse return error.RuntimeUnavailable;
        const raster = raster_mod.Raster.init(rt) catch |err| switch (err) {
            error.FeatureNotPresent => {
                self.raster = .unavailable;
                return error.CapabilityMismatch;
            },
            else => return errors.mapRasterError(err, error.RuntimeUnavailable),
        };
        self.raster = .{ .ready = raster };
        return &self.raster.ready;
    }

    pub fn liveRaster(self: *State) *raster_mod.Raster {
        return &self.raster.ready;
    }

    pub fn handle(self: *State) contract.BackendHandle {
        return .{
            .ptr = self,
            .vtable = &vtable,
            .kind = .vulkan,
        };
    }

    pub fn putObject(self: *State, object: Object) contract.BackendError!BackendObjectId {
        self.capacity_detail = null;
        return self.objects.insert(object) catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .objects,
                    .limit = self.objects.capacity(),
                    .used = self.objects.count(),
                    .requested = 1,
                };
                return error.CapacityExceeded;
            },
            error.IdentityExhausted => return error.IdentityExhausted,
        };
    }

    pub fn getLoaded(self: *State, loaded: contract.LoadedArtifact) contract.BackendError!*objects.LoadedKernel {
        if (loaded.backend != .vulkan or loaded.format != .vulkan_spirv) return error.InvalidArtifact;
        const object = self.objects.getPtr(loaded.id) orelse return error.InvalidArtifact;
        return switch (object.*) {
            .loaded_artifact => |*kernel| kernel,
            else => error.InvalidArtifact,
        };
    }

    pub fn getBuffer(self: *State, buffer_handle: contract.BufferHandle) contract.BackendError!*buffer_mod.DeviceBuffer {
        if (buffer_handle.backend != .vulkan) return error.InvalidBuffer;
        const object = self.objects.getPtr(buffer_handle.id) orelse return error.InvalidBuffer;
        return switch (object.*) {
            .buffer => |*buffer| buffer,
            else => error.InvalidBuffer,
        };
    }

    pub fn getStream(self: *State, stream_handle: contract.StreamHandle) contract.BackendError!*stream_mod.Stream {
        if (stream_handle.backend != .vulkan) return error.InvalidStream;
        const object = self.objects.getPtr(stream_handle.id) orelse return error.InvalidStream;
        return switch (object.*) {
            .stream => |stream| stream,
            else => error.InvalidStream,
        };
    }

    pub fn getEvent(self: *State, event_handle: contract.EventHandle) contract.BackendError!*stream_mod.Event {
        if (event_handle.backend != .vulkan) return error.InvalidEvent;
        const object = self.objects.getPtr(event_handle.id) orelse return error.InvalidEvent;
        return switch (object.*) {
            .event => |event| event,
            else => error.InvalidEvent,
        };
    }

    pub fn getSurface(self: *State, surface_handle: contract.SurfaceHandle) contract.BackendError!*objects.VulkanSurface {
        if (surface_handle.backend != .vulkan) return error.InvalidSurface;
        const object = self.objects.getPtr(surface_handle.id) orelse return error.InvalidSurface;
        return switch (object.*) {
            .surface => |surface| surface,
            else => error.InvalidSurface,
        };
    }

    pub fn getLender(self: *State, texture_handle: contract.TextureHandle) contract.BackendError!*objects.VulkanSurface {
        const texture = try self.getTexture(texture_handle);
        if (!std.meta.eql(texture.handle, texture_handle)) return error.InvalidTexture;
        const object = self.objects.getPtr(texture.surface_id) orelse return error.InvalidTexture;
        const surface = switch (object.*) {
            .surface => |surface| surface,
            else => return error.InvalidTexture,
        };
        if (surface.acquired_texture != texture_handle.id) return error.SurfaceFrameExpired;
        return surface;
    }

    pub fn getTexture(self: *State, texture_handle: contract.TextureHandle) contract.BackendError!*objects.VulkanTexture {
        if (texture_handle.backend != .vulkan) return error.InvalidTexture;
        const object = self.objects.getPtr(texture_handle.id) orelse return error.InvalidTexture;
        return switch (object.*) {
            .texture => |*texture| texture,
            else => error.InvalidTexture,
        };
    }

    pub fn getImage(self: *State, texture_handle: contract.TextureHandle) contract.BackendError!*objects.VulkanImage {
        const image = try self.getAnyImage(texture_handle);
        if (image.target) |owner| if (self.presenting != owner) return error.InvalidTexture;
        return image;
    }

    pub fn getAnyImage(self: *State, texture_handle: contract.TextureHandle) contract.BackendError!*objects.VulkanImage {
        if (texture_handle.backend != .vulkan) return error.InvalidTexture;
        const object = self.objects.getPtr(texture_handle.id) orelse return error.InvalidTexture;
        return switch (object.*) {
            .image => |*image| if (std.meta.eql(image.handle, texture_handle)) image else error.InvalidTexture,
            else => error.InvalidTexture,
        };
    }

    pub fn getRenderPipeline(self: *State, loaded: contract.LoadedRenderArtifact) contract.BackendError!*objects.VulkanPipeline {
        if (loaded.backend != .vulkan) return error.InvalidRenderArtifact;
        const object = self.objects.getPtr(loaded.id) orelse return error.InvalidRenderArtifact;
        return switch (object.*) {
            .render_pipeline => |*pipeline| if (std.meta.eql(pipeline.loaded, loaded)) pipeline else error.InvalidRenderArtifact,
            else => error.InvalidRenderArtifact,
        };
    }

    pub fn getRenderBindings(self: *State, bindings: contract.RenderBindings) contract.BackendError!*objects.VulkanBindings {
        if (bindings.backend != .vulkan) return error.RenderArgumentMismatch;
        const object = self.objects.getPtr(bindings.id) orelse return error.RenderArgumentMismatch;
        return switch (object.*) {
            .render_bindings => |*set| if (set.pipeline_id == bindings.pipeline) set else error.RenderArgumentMismatch,
            else => error.RenderArgumentMismatch,
        };
    }

    pub fn getRenderBundle(self: *State, bundle: contract.RenderBundle) contract.BackendError!*objects.VulkanBundle {
        if (bundle.backend != .vulkan) return error.RenderArgumentMismatch;
        const object = self.objects.getPtr(bundle.id) orelse return error.RenderArgumentMismatch;
        return switch (object.*) {
            .render_bundle => |*recorded| if (recorded.draw_count == bundle.draw_count) recorded else error.RenderArgumentMismatch,
            else => error.RenderArgumentMismatch,
        };
    }

    pub fn getDmabufTarget(self: *State, id: BackendObjectId) contract.BackendError!*objects.VulkanDmabufTarget {
        const object = self.objects.getPtr(id) orelse return error.InvalidTexture;
        return switch (object.*) {
            .dmabuf_target => |shared| shared,
            else => error.InvalidTexture,
        };
    }

    pub fn getFrame(self: *State, frame_handle: contract.SurfaceFrame) contract.BackendError!*objects.VulkanSurfaceFrame {
        if (frame_handle.backend != .vulkan) return error.InvalidSurfaceFrame;
        const object = self.objects.getPtr(frame_handle.id) orelse return error.InvalidSurfaceFrame;
        return switch (object.*) {
            .surface_frame => |*frame| frame,
            else => error.InvalidSurfaceFrame,
        };
    }

    pub fn submitStream(self: *State, stream_handle: ?contract.StreamHandle) contract.BackendError!*stream_mod.Stream {
        if (stream_handle) |handle_value| return self.getStream(handle_value);
        const rt = self.runtime.ptr() orelse return error.RuntimeUnavailable;
        return rt.defaultStream() catch |err| errors.mapRuntimeError(err);
    }

    pub fn submitWaits(
        self: *State,
        handles: []const contract.EventHandle,
        events: *[raster_mod.max_wait_events]*stream_mod.Event,
        overflow_error: contract.BackendError,
    ) contract.BackendError![]const *stream_mod.Event {
        if (handles.len > raster_mod.max_wait_events) return overflow_error;
        for (handles, 0..) |event_handle, index| {
            const event = try self.getEvent(event_handle);
            if (!event.recorded) return error.InvalidEvent;
            events[index] = event;
        }
        return events[0..handles.len];
    }

    pub fn placement(self: *State, texture: contract.TextureHandle, buffer: contract.BufferHandle) contract.BackendError!render_mod.Placement {
        return render_mod.placement(self, texture, buffer);
    }

    pub fn recordFloor(self: *State, pass: contract.RenderPass) contract.BackendError!void {
        return render_mod.recordFloor(self, pass);
    }

    pub fn dmabufRenderNode(self: *State) ?sys.drm.DeviceNumber {
        return surface_mod.dmabufRenderNode(self);
    }

    pub fn dmabufColorModifiers(self: *State, format: contract.TextureFormat, out: []u64) usize {
        return surface_mod.dmabufColorModifiers(self, format, out);
    }

    pub fn createDmabufTarget(self: *State, desc: surface_mod.DmabufTargetDesc) surface_mod.DmabufError!BackendObjectId {
        return surface_mod.createDmabufTarget(self, desc);
    }

    pub fn destroyDmabufTarget(self: *State, id: BackendObjectId) surface_mod.DmabufError!void {
        return surface_mod.destroyDmabufTarget(self, id);
    }

    pub fn dmabufImage(self: *State, id: BackendObjectId, index: u32) surface_mod.DmabufError!surface_mod.DmabufImage {
        return surface_mod.dmabufImage(self, id, index);
    }

    pub fn dmabufImageCount(self: *State, id: BackendObjectId) surface_mod.DmabufError!u32 {
        return surface_mod.dmabufImageCount(self, id);
    }

    pub fn dmabufNextIndex(self: *State, id: BackendObjectId) surface_mod.DmabufError!u32 {
        return surface_mod.dmabufNextIndex(self, id);
    }

    pub fn dmabufSignalledPoint(self: *State, id: BackendObjectId, index: u32) surface_mod.DmabufError!u64 {
        return surface_mod.dmabufSignalledPoint(self, id, index);
    }

    pub fn abandonDmabufFrame(self: *State, id: BackendObjectId, frame: surface_mod.DmabufFrame) surface_mod.DmabufError!void {
        return surface_mod.abandonDmabufFrame(self, id, frame);
    }

    pub fn createDmabufSurface(self: *State, desc: surface_mod.DmabufSurfaceDesc) surface_mod.DmabufError!contract.SurfaceHandle {
        return surface_mod.createDmabufSurface(self, desc);
    }

    pub fn dmabufSurfaceImage(self: *State, surface_handle: contract.SurfaceHandle, index: u32) surface_mod.DmabufError!surface_mod.DmabufSurfaceImage {
        return surface_mod.dmabufSurfaceImage(self, surface_handle, index);
    }

    pub fn dmabufSurfaceImageCount(self: *State, surface_handle: contract.SurfaceHandle) surface_mod.DmabufError!u32 {
        return surface_mod.dmabufSurfaceImageCount(self, surface_handle);
    }

    pub fn dmabufSurfaceNextIndex(self: *State, surface_handle: contract.SurfaceHandle) surface_mod.DmabufError!u32 {
        return surface_mod.dmabufSurfaceNextIndex(self, surface_handle);
    }

    pub fn dmabufSurfaceLastFrame(self: *State, surface_handle: contract.SurfaceHandle) surface_mod.DmabufError!?dmabuf_mod.Frame {
        return surface_mod.dmabufSurfaceLastFrame(self, surface_handle);
    }

    pub fn reclaimDmabufSurfaceFrame(self: *State, surface_handle: contract.SurfaceHandle, frame: dmabuf_mod.Frame) surface_mod.DmabufError!void {
        return surface_mod.reclaimDmabufSurfaceFrame(self, surface_handle, frame);
    }

    pub fn beginDmabufFrame(self: *State, id: BackendObjectId, deadline_ns: i64) surface_mod.DmabufError!surface_mod.DmabufFrame {
        return surface_mod.beginDmabufFrame(self, id, deadline_ns);
    }

    pub fn submitDmabufFrame(self: *State, id: BackendObjectId, frame: surface_mod.DmabufFrame, pass: contract.RenderPass) surface_mod.DmabufError!void {
        return surface_mod.submitDmabufFrame(self, id, frame, pass);
    }

    pub fn submitDmabufBufferCopy(
        self: *State,
        id: BackendObjectId,
        frame: surface_mod.DmabufFrame,
        source: contract.BufferHandle,
        row_stride_pixels: u32,
    ) surface_mod.DmabufError!void {
        return surface_mod.submitDmabufBufferCopy(self, id, frame, source, row_stride_pixels);
    }

    pub fn reclaimDmabufFrame(self: *State, id: BackendObjectId, frame: surface_mod.DmabufFrame) surface_mod.DmabufError!void {
        return surface_mod.reclaimDmabufFrame(self, id, frame);
    }

    pub fn dmabufBridgeFloor(self: *State, id: BackendObjectId) surface_mod.DmabufError!void {
        return surface_mod.dmabufBridgeFloor(self, id);
    }
};

const vtable = contract.BackendVTable{
    .query_capabilities = capabilities.queryCapabilities,
    .create_artifact = compute.createArtifact,
    .load_artifact = compute.loadArtifact,
    .create_render_artifact = render_mod.createRenderArtifact,
    .load_render_artifact = render_mod.loadRenderArtifact,
    .allocate_buffer = compute.allocateBuffer,
    .allocate_texture = render_mod.allocateTexture,
    .create_surface = surface_mod.createSurface,
    .destroy_surface = surface_mod.destroySurface,
    .destroy_texture = surface_mod.destroyTexture,
    .acquire_surface_frame = surface_mod.acquireSurfaceFrame,
    .present_surface_frame = surface_mod.presentSurfaceFrame,
    .write_surface_frame = surface_mod.writeSurfaceFrame,
    .read_surface_frame = surface_mod.readSurfaceFrame,
    .create_stream = compute.createStream,
    .create_event = compute.createEvent,
    .write_buffer = compute.writeBuffer,
    .read_buffer = compute.readBuffer,
    .launch = compute.launch,
    .sequence_requirements = compute.sequenceRequirements,
    .record_sequence = compute.recordSequence,
    .submit_sequence = compute.submitSequence,
    .render = render_mod.render,
    .create_render_bindings = render_mod.createRenderBindings,
    .record_render_bundle = render_mod.recordRenderBundle,
    .submit_render_bundle = render_mod.submitRenderBundle,
    .write_texture = render_mod.writeTexture,
    .read_texture = render_mod.readTexture,
    .synchronize = compute.synchronize,
    .query_event = compute.queryEvent,
    .record_event = compute.recordEvent,
    .elapsed_event_ns = compute.elapsedEventNs,
    .destroy_object = compute.destroyObject,
    .deinit = compute.deinitHandle,
};
