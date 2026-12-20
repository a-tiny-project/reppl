const std = @import("std");
const sys = @import("sys");
const driver_mod = @import("gpu_driver").vulkan;
const contract = @import("gpu_core").contract;
const stream_mod = @import("stream.zig");
const buffer_mod = @import("buffer.zig");
const image_mod = @import("image.zig");
const raster_mod = @import("raster.zig");
const dmabuf_mod = @import("dmabuf.zig");
const objects = @import("objects.zig");
const errors = @import("errors.zig");
const render_mod = @import("render.zig");
const state_mod = @import("state.zig");

const BackendObjectId = contract.BackendObjectId;
const State = state_mod.State;

pub const DmabufError = errors.DmabufError;

pub const DmabufTargetDesc = struct {
    width: u32,
    height: u32,
    format: contract.TextureFormat,
    modifiers: []const u64,
    image_count: u32,
    device: sys.drm.DeviceNumber,
};

pub const DmabufImage = struct {
    texture: contract.TextureHandle,
    dmabuf: dmabuf_mod.Dmabuf,
    timeline_fd: i32,
};

pub const DmabufFrame = struct {
    index: u32,
    texture: contract.TextureHandle,
    acquire_point: u64,
    release_point: u64,
};

pub const DmabufSurfaceDesc = struct {
    platform: contract.SurfacePlatformKind,
    width: u32,
    height: u32,
    format: contract.TextureFormat,
    modifiers: []const u64,
    image_count: u32,
    device: sys.drm.DeviceNumber,
    readable: bool = false,
    present_mode: contract.PresentMode = .fifo,
};

pub const DmabufSurfaceImage = struct {
    dmabuf: dmabuf_mod.Dmabuf,
    timeline_fd: i32,
};

const dmabuf_surface_wait_ns: i64 = 2 * std.time.ns_per_s;

pub fn dmabufRenderNode(state: *State) ?sys.drm.DeviceNumber {
    if (state.broker) |client| return client.dmabufRenderNode();
    const rt = state.runtime.ptr() orelse return null;
    return rt.device.dmabufRenderNode();
}

pub fn dmabufColorModifiers(state: *State, format: contract.TextureFormat, out: []u64) usize {
    if (out.len == 0) return 0;
    if (state.broker) |client| return client.dmabufColorModifiers(format, out);
    const rt = state.runtime.ptr() orelse return 0;
    const vk_format = errors.vulkanFormat(format) catch return 0;
    var mod_props: [dmabuf_mod.max_modifiers]driver_mod.VkDrmFormatModifierPropertiesEXT = undefined;
    const listed = dmabuf_mod.listModifiers(rt, vk_format, &mod_props);
    var count: usize = 0;
    for (listed) |entry| {
        if (count == out.len) break;
        if (entry.drmFormatModifierTilingFeatures & driver_mod.VK_FORMAT_FEATURE_COLOR_ATTACHMENT_BIT == 0) continue;
        if (entry.drmFormatModifierPlaneCount == 0 or entry.drmFormatModifierPlaneCount > dmabuf_mod.max_planes) continue;
        out[count] = entry.drmFormatModifier;
        count += 1;
    }
    if (count == 0) {
        out[0] = 0;
        count = 1;
    }
    return count;
}

pub fn createDmabufTarget(state: *State, desc: DmabufTargetDesc) DmabufError!BackendObjectId {
    if (state.broker) |client| return client.createDmabufTarget(desc);
    const raster = try state.rasterState();
    if (desc.format.isDepth()) return error.CapabilityMismatch;
    if (desc.image_count > dmabuf_mod.max_images) return error.CapabilityMismatch;
    try state.ensureObjectCapacity(1 + desc.image_count);
    const shared = try state.allocator.create(objects.VulkanDmabufTarget);
    errdefer state.allocator.destroy(shared);
    var images: [dmabuf_mod.max_images]image_mod.Image = undefined;
    shared.* = .{
        .target = dmabuf_mod.Target.create(raster, .{
            .width = desc.width,
            .height = desc.height,
            .format = try errors.vulkanFormat(desc.format),
            .modifiers = desc.modifiers,
            .image_count = desc.image_count,
            .device = desc.device,
        }, &images) catch |err| return errors.mapDmabufError(err),
        .textures = undefined,
    };
    const id = state.putObject(.{ .dmabuf_target = shared }) catch unreachable;
    for (images[0..desc.image_count], shared.textures[0..desc.image_count]) |image, *texture| {
        texture.* = .{
            .id = 0,
            .backend = .vulkan,
            .extent = .{ .width = desc.width, .height = desc.height, .depth = 1 },
            .format = desc.format,
            .usage = .{ .color_attachment = true },
            .sample_count = 1,
            .ownership = .backend,
        };
        const tex_id = state.putObject(.{ .image = .{ .handle = texture.*, .image = image, .target = id } }) catch unreachable;
        texture.id = tex_id;
        state.objects.getPtr(tex_id).?.image.handle.id = tex_id;
    }
    return id;
}

pub fn destroyDmabufTarget(state: *State, id: BackendObjectId) DmabufError!void {
    if (state.broker) |client| return client.destroyDmabufTarget(id);
    const shared = try state.getDmabufTarget(id);
    if (shared.target.open != null) return error.RenderArgumentMismatch;
    const count = shared.target.count;
    const textures = shared.textures;
    var target = state.objects.remove(id).?;
    state.deinitObject(&target);
    for (textures[0..count]) |texture| {
        var image = state.objects.remove(texture.id).?;
        state.deinitObject(&image);
    }
}

pub fn dmabufImage(state: *State, id: BackendObjectId, index: u32) DmabufError!DmabufImage {
    if (state.broker) |client| return client.dmabufImage(id, index);
    const shared = try state.getDmabufTarget(id);
    if (index >= shared.target.count) return error.InvalidTexture;
    return .{
        .texture = shared.textures[index],
        .dmabuf = shared.target.dmabuf(index),
        .timeline_fd = shared.target.timelineFd(index),
    };
}

pub fn dmabufImageCount(state: *State, id: BackendObjectId) DmabufError!u32 {
    if (state.broker) |client| return client.dmabufImageCount(id);
    return (try state.getDmabufTarget(id)).target.count;
}

pub fn dmabufNextIndex(state: *State, id: BackendObjectId) DmabufError!u32 {
    if (state.broker) |client| return client.dmabufNextIndex(id);
    return (try state.getDmabufTarget(id)).target.nextIndex();
}

pub fn dmabufSignalledPoint(state: *State, id: BackendObjectId, index: u32) DmabufError!u64 {
    if (state.broker) |client| return client.dmabufSignalledPoint(id, index);
    const shared = try state.getDmabufTarget(id);
    if (index >= shared.target.count) return error.InvalidTexture;
    return shared.target.signalledPoint(index) catch |err| errors.mapDmabufError(err);
}

pub fn abandonDmabufFrame(state: *State, id: BackendObjectId, frame: DmabufFrame) DmabufError!void {
    if (state.broker) |client| return client.abandonDmabufFrame(id, frame);
    const shared = try state.getDmabufTarget(id);
    const inner = dmabuf_mod.Frame{
        .index = frame.index,
        .acquire_point = frame.acquire_point,
        .release_point = frame.release_point,
    };
    if (std.meta.eql(shared.target.open, inner)) {
        shared.target.abandon(inner);
    }
}

pub fn createDmabufSurface(state: *State, desc: DmabufSurfaceDesc) DmabufError!contract.SurfaceHandle {
    if (state.broker) |client| return client.createDmabufSurface(desc);
    const raster = try state.rasterState();
    if (desc.format.isDepth()) return error.CapabilityMismatch;
    if (desc.image_count == 0 or desc.image_count > dmabuf_mod.max_images) return error.CapabilityMismatch;
    try state.ensureObjectCapacity(1);
    const surface = try state.allocator.create(objects.VulkanSurface);
    errdefer state.allocator.destroy(surface);
    var images: [dmabuf_mod.max_images]image_mod.Image = undefined;
    var target = dmabuf_mod.Target.create(raster, .{
        .width = desc.width,
        .height = desc.height,
        .format = try errors.vulkanFormat(desc.format),
        .modifiers = desc.modifiers,
        .image_count = desc.image_count,
        .device = desc.device,
        .readable = desc.readable,
    }, &images) catch |err| return errors.mapDmabufError(err);
    errdefer {
        target.destroy(raster);
        for (images[0..desc.image_count]) |*img| img.destroy(raster);
    }
    surface.* = .{
        .target = target,
        .images = images,
        .handle = .{
            .id = 0,
            .backend = .vulkan,
            .platform = desc.platform,
            .extent = .{ .width = desc.width, .height = desc.height },
            .format = desc.format,
            .color_space = .srgb,
            .present_mode = desc.present_mode,
            .generation = 1,
        },
        .readable = desc.readable,
    };
    const id = state.putObject(.{ .surface = surface }) catch unreachable;
    surface.handle.id = id;
    return surface.handle;
}

pub fn dmabufSurfaceImage(state: *State, surface_handle: contract.SurfaceHandle, index: u32) DmabufError!DmabufSurfaceImage {
    if (state.broker) |client| return client.dmabufSurfaceImage(surface_handle, index);
    const surface = try state.getSurface(surface_handle);
    if (surface.handle.generation != surface_handle.generation) return error.SurfaceFrameExpired;
    if (index >= surface.target.count) return error.InvalidTexture;
    return .{
        .dmabuf = surface.target.dmabuf(index),
        .timeline_fd = surface.target.timelineFd(index),
    };
}

pub fn dmabufSurfaceImageCount(state: *State, surface_handle: contract.SurfaceHandle) DmabufError!u32 {
    if (state.broker) |client| return client.dmabufSurfaceImageCount(surface_handle);
    const surface = try state.getSurface(surface_handle);
    if (surface.handle.generation != surface_handle.generation) return error.SurfaceFrameExpired;
    return surface.target.count;
}

pub fn dmabufSurfaceNextIndex(state: *State, surface_handle: contract.SurfaceHandle) DmabufError!u32 {
    if (state.broker) |client| return client.dmabufSurfaceNextIndex(surface_handle);
    const surface = try state.getSurface(surface_handle);
    if (surface.handle.generation != surface_handle.generation) return error.SurfaceFrameExpired;
    return surface.target.nextIndex();
}

pub fn dmabufSurfaceLastFrame(state: *State, surface_handle: contract.SurfaceHandle) DmabufError!?dmabuf_mod.Frame {
    if (state.broker) |client| return client.dmabufSurfaceLastFrame(surface_handle);
    const surface = try state.getSurface(surface_handle);
    if (surface.handle.generation != surface_handle.generation) return error.SurfaceFrameExpired;
    return surface.last_presented;
}

pub fn reclaimDmabufSurfaceFrame(state: *State, surface_handle: contract.SurfaceHandle, frame: dmabuf_mod.Frame) DmabufError!void {
    if (state.broker) |client| return client.reclaimDmabufSurfaceFrame(surface_handle, frame);
    const surface = try state.getSurface(surface_handle);
    if (surface.handle.generation != surface_handle.generation) return error.SurfaceFrameExpired;
    if (frame.index >= surface.target.count) return error.RenderArgumentMismatch;
    if (frame.release_point != 2 * surface.target.slots[frame.index].uses) return error.RenderArgumentMismatch;
    surface.target.reclaim(frame) catch |err| return errors.mapDmabufError(err);
}

pub fn beginDmabufFrame(state: *State, id: BackendObjectId, deadline_ns: i64) DmabufError!DmabufFrame {
    if (state.broker) |client| return client.beginDmabufFrame(id, deadline_ns);
    const shared = try state.getDmabufTarget(id);
    if (shared.broken) return error.RenderFailed;
    if (shared.target.open != null) return error.RenderArgumentMismatch;
    sys.thread.observe.begin("gpu.acquire");
    defer sys.thread.observe.end("gpu.acquire");
    const frame = shared.target.begin(deadline_ns) catch |err| return errors.mapDmabufError(err);
    return .{
        .index = frame.index,
        .texture = shared.textures[frame.index],
        .acquire_point = frame.acquire_point,
        .release_point = frame.release_point,
    };
}

pub fn submitDmabufFrame(state: *State, id: BackendObjectId, frame: DmabufFrame, pass: contract.RenderPass) DmabufError!void {
    if (state.broker) |client| return client.submitDmabufFrame(id, frame, pass);
    const raster = try state.rasterState();
    const shared = try state.getDmabufTarget(id);
    const inner = dmabuf_mod.Frame{ .index = frame.index, .acquire_point = frame.acquire_point, .release_point = frame.release_point };
    if (!std.meta.eql(shared.target.open, inner)) return error.RenderArgumentMismatch;
    if (!std.meta.eql(pass.color.view.texture, shared.textures[frame.index])) return error.RenderArgumentMismatch;
    const stream = raster.runtime.defaultStream() catch |err| return errors.mapRuntimeError(err);
    const cb = raster_mod.beginStreamPass(stream) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    state.presenting = id;
    defer state.presenting = null;
    shared.target.recordAcquire(cb, inner);
    var lender: ?*objects.VulkanSurface = null;
    render_mod.recordPass(state, raster, cb, pass, &lender) catch |err| {
        stream_mod.retireStreamCommandBuffer(stream, cb, stream.counter);
        return err;
    };
    shared.target.recordRelease(cb, inner);
    const drv = &raster.runtime._driver;
    drv.fromResult(drv.vkEndCommandBuffer(cb)) catch |err| {
        stream_mod.retireStreamCommandBuffer(stream, cb, stream.counter);
        return errors.mapRasterError(err, error.RenderFailed);
    };
    raster_mod.submit(raster, .{
        .stream = stream,
        .cb = cb,
        .wait_events = &.{},
        .signal_event = null,
        .retire = true,
        .signal_semaphore = shared.target.semaphore,
    }) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    shared.target.finish(inner) catch |err| {
        shared.broken = true;
        return errors.mapDmabufError(err);
    };
}

pub fn submitDmabufBufferCopy(
    state: *State,
    id: BackendObjectId,
    frame: DmabufFrame,
    source: contract.BufferHandle,
    row_stride_pixels: u32,
) DmabufError!void {
    if (state.broker) |client| return client.submitDmabufBufferCopy(id, frame, source, row_stride_pixels);
    const raster = try state.rasterState();
    const shared = try state.getDmabufTarget(id);
    const inner = dmabuf_mod.Frame{ .index = frame.index, .acquire_point = frame.acquire_point, .release_point = frame.release_point };
    if (!std.meta.eql(shared.target.open, inner)) return error.RenderArgumentMismatch;
    const buffer = try state.getBuffer(source);
    const extent = shared.textures[frame.index].extent;
    const stride_px: u32 = if (row_stride_pixels == 0) extent.width else row_stride_pixels;
    if (stride_px < extent.width) return error.RenderArgumentMismatch;
    const required_bytes = @as(u64, stride_px) * @as(u64, extent.height) * 4;
    if (buffer.size < required_bytes) return error.InvalidBuffer;
    const stream = raster.runtime.defaultStream() catch |err| return errors.mapRuntimeError(err);
    sys.thread.observe.begin("gpu.encode");
    var encode_open = true;
    errdefer if (encode_open) sys.thread.observe.end("gpu.encode");
    const cb = raster_mod.beginStreamPass(stream) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    const drv = &raster.runtime._driver;
    state.presenting = id;
    defer state.presenting = null;
    shared.target.recordAcquireTransfer(cb, inner);
    const region = driver_mod.VkBufferImageCopy{
        .bufferOffset = 0,
        .bufferRowLength = if (stride_px == extent.width) 0 else stride_px,
        .bufferImageHeight = extent.height,
        .imageSubresource = .{
            .aspectMask = driver_mod.VK_IMAGE_ASPECT_COLOR_BIT,
            .mipLevel = 0,
            .baseArrayLayer = 0,
            .layerCount = 1,
        },
        .imageOffset = .{ .x = 0, .y = 0, .z = 0 },
        .imageExtent = .{ .width = extent.width, .height = extent.height, .depth = 1 },
    };
    drv.vkCmdCopyBufferToImage(
        cb,
        buffer._buffer,
        shared.target.slots[frame.index].image,
        driver_mod.VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
        1,
        @ptrCast(&region),
    );
    shared.target.recordReleaseTransfer(cb, inner);
    drv.fromResult(drv.vkEndCommandBuffer(cb)) catch |err| {
        stream_mod.retireStreamCommandBuffer(stream, cb, stream.counter);
        return errors.mapRasterError(err, error.RenderFailed);
    };
    sys.thread.observe.end("gpu.encode");
    encode_open = false;
    sys.thread.observe.begin("gpu.commit");
    defer sys.thread.observe.end("gpu.commit");
    raster_mod.submit(raster, .{
        .stream = stream,
        .cb = cb,
        .wait_events = &.{},
        .signal_event = null,
        .retire = true,
        .signal_semaphore = shared.target.semaphore,
    }) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    shared.target.finish(inner) catch |err| {
        shared.broken = true;
        return errors.mapDmabufError(err);
    };
}

pub fn reclaimDmabufFrame(state: *State, id: BackendObjectId, frame: DmabufFrame) DmabufError!void {
    if (state.broker) |client| return client.reclaimDmabufFrame(id, frame);
    const shared = try state.getDmabufTarget(id);
    if (frame.index >= shared.target.count) return error.RenderArgumentMismatch;
    if (frame.release_point != 2 * shared.target.slots[frame.index].uses) return error.RenderArgumentMismatch;
    shared.target.reclaim(.{ .index = frame.index, .acquire_point = frame.acquire_point, .release_point = frame.release_point }) catch |err|
        return errors.mapDmabufError(err);
}

pub fn dmabufBridgeFloor(state: *State, id: BackendObjectId) DmabufError!void {
    if (state.broker) |client| return client.dmabufBridgeFloor(id);
    const raster = try state.rasterState();
    const shared = try state.getDmabufTarget(id);
    if (shared.broken or shared.target.open != null) return error.RenderArgumentMismatch;
    const stream = raster.runtime.defaultStream() catch |err| return errors.mapRuntimeError(err);
    const cb = raster_mod.beginStreamPass(stream) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    const drv = &raster.runtime._driver;
    drv.fromResult(drv.vkEndCommandBuffer(cb)) catch |err| {
        stream_mod.retireStreamCommandBuffer(stream, cb, stream.counter);
        return errors.mapRasterError(err, error.RenderFailed);
    };
    raster_mod.submit(raster, .{
        .stream = stream,
        .cb = cb,
        .wait_events = &.{},
        .signal_event = null,
        .retire = true,
        .signal_semaphore = shared.target.semaphore,
    }) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    shared.target.bridgeScratch() catch |err| {
        shared.broken = true;
        return errors.mapDmabufError(err);
    };
}

pub fn createSurface(_: *anyopaque, _: contract.SurfaceCreationRequest) contract.BackendError!contract.SurfaceHandle {
    return error.CapabilityMismatch;
}

pub fn destroySurface(ptr: *anyopaque, handle: contract.SurfaceHandle) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.destroySurface(handle);
    const surface = try state.getSurface(handle);
    if (surface.handle.generation != handle.generation) return error.SurfaceFrameExpired;
    if (surface.acquired_frame != null) return error.SurfaceAlreadyAcquired;
    var object = state.objects.remove(handle.id) orelse return error.InvalidSurface;
    state.deinitObject(&object);
}

pub fn destroyTexture(ptr: *anyopaque, handle: contract.TextureHandle) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.destroyTexture(handle);
    if (state.getAnyImage(handle)) |image| {
        if (image.target != null) return error.InvalidTexture;
        var object = state.objects.remove(handle.id).?;
        state.deinitObject(&object);
        return;
    } else |_| {}
    _ = try state.getTexture(handle);
    var it = state.objects.iterator();
    while (it.next()) |object| {
        switch (object.*) {
            .surface => |surface| {
                if (surface.acquired_texture == handle.id) return error.SurfaceAlreadyAcquired;
            },
            else => {},
        }
    }
    var object = state.objects.remove(handle.id) orelse return error.InvalidTexture;
    state.deinitObject(&object);
}

pub fn acquireSurfaceFrame(
    ptr: *anyopaque,
    request: contract.SurfaceFrameAcquireRequest,
) contract.BackendError!contract.SurfaceFrame {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.acquireSurfaceFrame(request);
    const surface = try state.getSurface(request.surface);
    if (surface.handle.generation != request.surface.generation) return error.SurfaceFrameExpired;
    if (surface.acquired_frame != null) return error.SurfaceAlreadyAcquired;
    if (surface.broken) return error.SurfaceFrameExpired;
    try state.ensureObjectCapacity(2);

    const deadline = sys.drm.monotonicNow() + dmabuf_surface_wait_ns;
    const dmabuf_frame = blk: {
        sys.thread.observe.begin("gpu.acquire");
        defer sys.thread.observe.end("gpu.acquire");
        break :blk surface.target.begin(deadline) catch |err| return errors.mapDmabufSurfaceError(err);
    };
    const img = surface.images[dmabuf_frame.index];

    var texture = contract.TextureHandle{
        .id = 0,
        .backend = .vulkan,
        .extent = .{
            .width = img.width,
            .height = img.height,
            .depth = 1,
        },
        .format = request.surface.format,
        .usage = .{
            .copy_src = surface.readable,
            .copy_dst = true,
            .color_attachment = true,
            .present = true,
        },
        .sample_count = 1,
        .ownership = .acquired_surface,
    };
    const texture_id = state.putObject(.{ .texture = .{
        .handle = texture,
        .image_index = dmabuf_frame.index,
        .surface_id = request.surface.id,
    } }) catch unreachable;
    texture.id = texture_id;
    state.objects.getPtr(texture_id).?.texture.handle.id = texture_id;
    const frame_id = state.putObject(.{ .surface_frame = .{
        .surface_id = request.surface.id,
        .texture_id = texture_id,
        .image_index = dmabuf_frame.index,
        .generation = surface.handle.generation,
    } }) catch unreachable;

    const frame_surface = surface.handle;
    const view = contract.TextureView{
        .texture = texture,
        .format = texture.format,
    };
    const frame = contract.SurfaceFrame{
        .id = frame_id,
        .backend = .vulkan,
        .surface = frame_surface,
        .texture = texture,
        .view = view,
        .index = dmabuf_frame.index,
        .generation = surface.handle.generation,
        .token = img.image,
    };

    surface.acquired_frame = frame_id;
    surface.acquired_texture = texture_id;
    surface.held_dmabuf = dmabuf_frame;
    surface.held_acquired_on_device = false;
    surface.held_layout = driver_mod.VK_IMAGE_LAYOUT_UNDEFINED;
    surface.last_presented = null;
    surface.last_stream = null;
    return frame;
}

pub fn presentSurfaceFrame(ptr: *anyopaque, request: contract.PresentRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.presentSurfaceFrame(request);
    if (request.signal_event != null) return error.UnsupportedOperation;
    const surface = try state.getSurface(request.surface);
    const frame = try state.getFrame(request.frame);
    if (surface.handle.generation != request.surface.generation) return error.SurfaceFrameExpired;
    if (frame.generation != request.frame.generation) return error.SurfaceFrameExpired;
    if (frame.presented) return error.SurfaceFrameExpired;
    if (frame.surface_id != request.surface.id) return error.InvalidSurfaceFrame;
    if (frame.texture_id != request.frame.texture.id) return error.InvalidSurfaceFrame;
    if (surface.acquired_frame == null or surface.acquired_frame.? != request.frame.id) return error.InvalidSurfaceFrame;

    const dmabuf_frame = surface.held_dmabuf orelse return error.InvalidSurfaceFrame;
    const raster = try state.rasterState();
    const rt = raster.runtime;
    const drv = &rt._driver;
    var wait_storage: [raster_mod.max_wait_events]*stream_mod.Event = undefined;
    const waits = try state.submitWaits(request.wait_events, &wait_storage, error.RenderArgumentMismatch);
    const stream = surface.last_stream orelse (rt.defaultStream() catch |err| return errors.mapRuntimeError(err));
    sys.thread.observe.begin("gpu.encode");
    var encode_open = true;
    errdefer if (encode_open) sys.thread.observe.end("gpu.encode");
    const cb = raster_mod.beginStreamPass(stream) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    if (!surface.held_acquired_on_device) {
        surface.target.recordAcquireToLayout(
            cb,
            dmabuf_frame,
            driver_mod.VK_IMAGE_LAYOUT_GENERAL,
            driver_mod.VK_ACCESS_MEMORY_READ_BIT | driver_mod.VK_ACCESS_MEMORY_WRITE_BIT,
        );
        surface.target.recordReleaseFromLayout(
            cb,
            dmabuf_frame,
            driver_mod.VK_IMAGE_LAYOUT_GENERAL,
            driver_mod.VK_ACCESS_MEMORY_WRITE_BIT,
        );
    } else {
        surface.target.recordReleaseFromLayout(
            cb,
            dmabuf_frame,
            surface.held_layout,
            driver_mod.VK_ACCESS_MEMORY_WRITE_BIT,
        );
    }
    drv.fromResult(drv.vkEndCommandBuffer(cb)) catch |err| {
        stream_mod.retireStreamCommandBuffer(stream, cb, stream.counter);
        return errors.mapRasterError(err, error.RenderFailed);
    };
    sys.thread.observe.end("gpu.encode");
    encode_open = false;
    sys.thread.observe.begin("gpu.commit");
    defer sys.thread.observe.end("gpu.commit");
    raster_mod.submit(raster, .{
        .stream = stream,
        .cb = cb,
        .wait_events = waits,
        .signal_event = null,
        .retire = true,
        .signal_semaphore = surface.target.semaphore,
    }) catch |err| return errors.mapRasterError(err, error.RenderFailed);

    frame.presented = true;
    surface.acquired_frame = null;
    surface.acquired_texture = null;
    surface.held_dmabuf = null;
    surface.held_acquired_on_device = false;
    surface.held_layout = driver_mod.VK_IMAGE_LAYOUT_UNDEFINED;
    surface.last_stream = null;
    surface.target.finish(dmabuf_frame) catch |err| {
        surface.broken = true;
        return errors.mapDmabufSurfaceError(err);
    };
    surface.last_presented = dmabuf_frame;
}

fn liveFrame(
    state: *State,
    request_surface: contract.SurfaceHandle,
    request_frame: contract.SurfaceFrame,
) contract.BackendError!struct { *objects.VulkanSurface, *objects.VulkanSurfaceFrame, *objects.VulkanTexture } {
    const surface = try state.getSurface(request_surface);
    const frame = try state.getFrame(request_frame);
    if (surface.handle.generation != request_surface.generation) return error.SurfaceFrameExpired;
    if (frame.generation != request_frame.generation) return error.SurfaceFrameExpired;
    if (frame.presented) return error.SurfaceFrameExpired;
    if (frame.surface_id != request_surface.id) return error.InvalidSurfaceFrame;
    if (frame.texture_id != request_frame.texture.id) return error.InvalidSurfaceFrame;
    if (surface.acquired_frame == null or surface.acquired_frame.? != request_frame.id) return error.InvalidSurfaceFrame;
    return .{ surface, frame, try state.getTexture(request_frame.texture) };
}

pub fn writeSurfaceFrame(ptr: *anyopaque, request: contract.SurfaceFrameWriteRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.writeSurfaceFrame(request);
    const surface, const frame, const texture = try liveFrame(state, request.surface, request.frame);
    if (frame.written) return error.SurfaceFrameExpired;

    const dmabuf_frame = surface.held_dmabuf orelse return error.InvalidSurfaceFrame;
    const raster = try state.rasterState();
    const rt = raster.runtime;
    const drv = &rt._driver;
    const img = surface.images[texture.image_index];
    const expected_bytes = buffer_mod.surfacePixelBytes(.{ .width = img.width, .height = img.height }) catch return error.InvalidSurface;

    var wait_events: [raster_mod.max_wait_events]*stream_mod.Event = undefined;
    const waits = try state.submitWaits(request.wait_events, &wait_events, error.LaunchArgumentMismatch);
    const signal_event = if (request.signal_event) |event_handle| try state.getEvent(event_handle) else null;

    const ops = state.allocator.alloc(buffer_mod.SurfaceWriteOp, request.operations.len) catch return error.OutOfMemory;
    defer state.allocator.free(ops);
    for (request.operations, 0..) |op, index| {
        ops[index] = switch (op) {
            .clear => |color| .{ .clear = .{ .r = color.r, .g = color.g, .b = color.b, .a = color.a } },
            .copy_buffer => |buffer_handle| blk: {
                const buf = try state.getBuffer(buffer_handle);
                if (buf.size < expected_bytes) return error.InvalidBuffer;
                break :blk .{ .copy_buffer = buf };
            },
        };
    }

    const stream = surface.last_stream orelse (rt.defaultStream() catch |err| return errors.mapRuntimeError(err));
    sys.thread.observe.begin("gpu.encode");
    var encode_open = true;
    errdefer if (encode_open) sys.thread.observe.end("gpu.encode");
    const cb = raster_mod.beginStreamPass(stream) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    if (!surface.held_acquired_on_device) {
        surface.target.recordAcquireToLayout(
            cb,
            dmabuf_frame,
            driver_mod.VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
            driver_mod.VK_ACCESS_TRANSFER_WRITE_BIT,
        );
    } else if (surface.held_layout != driver_mod.VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL) {
        buffer_mod.transitionImage(
            drv,
            cb,
            img.image,
            surface.held_layout,
            driver_mod.VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
            driver_mod.VK_ACCESS_MEMORY_WRITE_BIT,
            driver_mod.VK_ACCESS_TRANSFER_WRITE_BIT,
            driver_mod.VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,
            driver_mod.VK_PIPELINE_STAGE_TRANSFER_BIT,
        );
    }

    const region = driver_mod.VkBufferImageCopy{
        .bufferOffset = 0,
        .bufferRowLength = 0,
        .bufferImageHeight = 0,
        .imageSubresource = .{
            .aspectMask = driver_mod.VK_IMAGE_ASPECT_COLOR_BIT,
            .mipLevel = 0,
            .baseArrayLayer = 0,
            .layerCount = 1,
        },
        .imageOffset = .{ .x = 0, .y = 0, .z = 0 },
        .imageExtent = .{ .width = img.width, .height = img.height, .depth = 1 },
    };
    const range = buffer_mod.colorRange();
    for (ops, 0..) |op, op_index| {
        if (op_index != 0) {
            buffer_mod.transitionImage(
                drv,
                cb,
                img.image,
                driver_mod.VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
                driver_mod.VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
                driver_mod.VK_ACCESS_TRANSFER_WRITE_BIT,
                driver_mod.VK_ACCESS_TRANSFER_WRITE_BIT,
                driver_mod.VK_PIPELINE_STAGE_TRANSFER_BIT,
                driver_mod.VK_PIPELINE_STAGE_TRANSFER_BIT,
            );
        }
        switch (op) {
            .clear => |color| {
                const value = driver_mod.VkClearColorValue{
                    .float32 = .{ color.r, color.g, color.b, color.a },
                };
                drv.vkCmdClearColorImage(
                    cb,
                    img.image,
                    driver_mod.VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
                    &value,
                    1,
                    @ptrCast(&range),
                );
            },
            .copy_buffer => |buf| {
                drv.vkCmdCopyBufferToImage(
                    cb,
                    buf._buffer,
                    img.image,
                    driver_mod.VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
                    1,
                    @ptrCast(&region),
                );
            },
        }
    }

    drv.fromResult(drv.vkEndCommandBuffer(cb)) catch |err| {
        stream_mod.retireStreamCommandBuffer(stream, cb, stream.counter);
        return errors.mapRasterError(err, error.RenderFailed);
    };
    sys.thread.observe.end("gpu.encode");
    encode_open = false;
    sys.thread.observe.begin("gpu.commit");
    defer sys.thread.observe.end("gpu.commit");
    raster_mod.submit(raster, .{
        .stream = stream,
        .cb = cb,
        .wait_events = waits,
        .signal_event = signal_event,
        .retire = true,
    }) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    surface.held_acquired_on_device = true;
    surface.held_layout = driver_mod.VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL;
    surface.last_stream = stream;
    frame.written = true;
}

pub fn readSurfaceFrame(ptr: *anyopaque, request: contract.SurfaceFrameReadRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.readSurfaceFrame(request);
    const surface, _, const texture = try liveFrame(state, request.surface, request.frame);
    if (!surface.readable) return error.CapabilityMismatch;
    const buffer = try state.getBuffer(request.buffer);
    const dmabuf_frame = surface.held_dmabuf orelse return error.InvalidSurfaceFrame;
    const raster = try state.rasterState();
    const rt = raster.runtime;
    const drv = &rt._driver;
    const img = surface.images[texture.image_index];
    const expected_bytes = buffer_mod.surfacePixelBytes(.{ .width = img.width, .height = img.height }) catch return error.InvalidSurface;
    if (buffer.size < expected_bytes) return error.InvalidBuffer;

    const stream = surface.last_stream orelse (rt.defaultStream() catch |err| return errors.mapRuntimeError(err));
    sys.thread.observe.begin("gpu.encode");
    var encode_open = true;
    errdefer if (encode_open) sys.thread.observe.end("gpu.encode");
    const cb = raster_mod.beginStreamPass(stream) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    if (!surface.held_acquired_on_device) {
        surface.target.recordAcquireToLayout(
            cb,
            dmabuf_frame,
            driver_mod.VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL,
            driver_mod.VK_ACCESS_TRANSFER_READ_BIT,
        );
    } else if (surface.held_layout != driver_mod.VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL) {
        buffer_mod.transitionImage(
            drv,
            cb,
            img.image,
            surface.held_layout,
            driver_mod.VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL,
            driver_mod.VK_ACCESS_MEMORY_WRITE_BIT,
            driver_mod.VK_ACCESS_TRANSFER_READ_BIT,
            driver_mod.VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,
            driver_mod.VK_PIPELINE_STAGE_TRANSFER_BIT,
        );
    }

    const region = driver_mod.VkBufferImageCopy{
        .bufferOffset = 0,
        .bufferRowLength = 0,
        .bufferImageHeight = 0,
        .imageSubresource = .{
            .aspectMask = driver_mod.VK_IMAGE_ASPECT_COLOR_BIT,
            .mipLevel = 0,
            .baseArrayLayer = 0,
            .layerCount = 1,
        },
        .imageOffset = .{ .x = 0, .y = 0, .z = 0 },
        .imageExtent = .{ .width = img.width, .height = img.height, .depth = 1 },
    };
    drv.vkCmdCopyImageToBuffer(
        cb,
        img.image,
        driver_mod.VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL,
        buffer._buffer,
        1,
        @ptrCast(&region),
    );
    buffer_mod.recordHostReadBarrier(drv, cb);
    drv.fromResult(drv.vkEndCommandBuffer(cb)) catch |err| {
        stream_mod.retireStreamCommandBuffer(stream, cb, stream.counter);
        return errors.mapRasterError(err, error.RenderFailed);
    };
    sys.thread.observe.end("gpu.encode");
    encode_open = false;
    sys.thread.observe.begin("gpu.commit");
    defer sys.thread.observe.end("gpu.commit");
    raster_mod.submit(raster, .{
        .stream = stream,
        .cb = cb,
        .wait_events = &.{},
        .signal_event = null,
        .retire = true,
    }) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    stream.synchronize() catch |err| return errors.mapRuntimeError(err);
    surface.held_acquired_on_device = true;
    surface.held_layout = driver_mod.VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL;
    surface.last_stream = stream;
}
