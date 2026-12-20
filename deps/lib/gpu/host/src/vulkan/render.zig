const std = @import("std");
const driver_mod = @import("gpu_driver").vulkan;
const contract = @import("gpu_core").contract;
const device_mod = @import("device.zig");
const memory_mod = @import("memory.zig");
const stream_mod = @import("stream.zig");
const image_mod = @import("image.zig");
const raster_mod = @import("raster.zig");
const objects = @import("objects.zig");
const errors = @import("errors.zig");
const state_mod = @import("state.zig");

const BackendObjectId = contract.BackendObjectId;
const State = state_mod.State;

pub const MemoryPlacement = struct {
    type_index: u32,
    property_flags: driver_mod.VkMemoryPropertyFlags,
    heap_bytes: u64,
};

pub const Placement = struct {
    queue_family: u32,
    graphics: bool,
    buffer_image_granularity: u64,
    image_memory: MemoryPlacement,
    buffer_memory: MemoryPlacement,
};

fn memoryPlacement(rt: *device_mod.Runtime, allocation: memory_mod.Allocation) MemoryPlacement {
    const index = rt._memory.memoryTypeIndex(allocation);
    const memory_type = rt._memory.properties.memoryTypes[index];
    return .{
        .type_index = index,
        .property_flags = memory_type.propertyFlags,
        .heap_bytes = rt._memory.properties.memoryHeaps[memory_type.heapIndex].size,
    };
}

pub fn placement(state: *State, texture: contract.TextureHandle, buffer: contract.BufferHandle) contract.BackendError!Placement {
    if (state.broker) |client| return client.placement(texture, buffer);
    const raster = try state.rasterState();
    const rt = raster.runtime;
    const image = try state.getImage(texture);
    const device_buffer = try state.getBuffer(buffer);
    return .{
        .queue_family = rt.device.queueFamilyIndex(),
        .graphics = rt.device.graphics(),
        .buffer_image_granularity = raster.buffer_image_granularity,
        .image_memory = switch (image.image.backing) {
            .pooled => |allocation| memoryPlacement(rt, allocation),
            .dedicated => return error.InvalidTexture,
        },
        .buffer_memory = memoryPlacement(rt, device_buffer._allocation),
    };
}

pub fn recordFloor(state: *State, pass: contract.RenderPass) contract.BackendError!void {
    if (state.broker) |client| return client.recordFloor(pass);
    if (pass.draws.len == 0) return error.RenderArgumentMismatch;
    const raster = try state.rasterState();
    const drv = &raster.runtime._driver;
    const cb = raster_mod.beginBundle(raster) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    defer raster.discardBundle(cb);
    var lender: ?*objects.VulkanSurface = null;
    const targets = try passTargets(state, pass, &lender);
    if (lender != null) return error.RenderArgumentMismatch;
    const first = pass.draws[0];
    const pipeline = try state.getRenderPipeline(first.pipeline);
    raster_mod.beginPass(drv, cb, targets);
    drv.vkCmdBindPipeline(cb, driver_mod.VK_PIPELINE_BIND_POINT_GRAPHICS, pipeline.pipeline.pipeline);
    if (first.bindings) |bindings| {
        const set = try state.getRenderBindings(bindings);
        drv.vkCmdBindDescriptorSets(cb, driver_mod.VK_PIPELINE_BIND_POINT_GRAPHICS, pipeline.pipeline.layout, 0, 1, @ptrCast(&set.set.set), 0, null);
    }
    for (first.vertex_buffers, pipeline.layouts[0..first.vertex_buffers.len]) |range, layout| {
        const buffer = try state.getBuffer(range.buffer);
        drv.vkCmdBindVertexBuffers(cb, layout.binding, 1, @ptrCast(&buffer._buffer), @ptrCast(&range.offset));
    }
    for (pass.draws) |draw| {
        if (draw.push_constants.len != 0) {
            const size: u32 = @intCast(draw.push_constants.len);
            drv.vkCmdPushConstants(cb, pipeline.pipeline.layout, raster_mod.push_constant_stages, 0, size, draw.push_constants.ptr);
        }
        drv.vkCmdDraw(cb, draw.range.vertex_count, draw.range.instance_count, draw.range.first_vertex, draw.range.first_instance);
    }
    raster_mod.endPass(drv, cb, targets);
    drv.fromResult(drv.vkEndCommandBuffer(cb)) catch |err| return errors.mapRasterError(err, error.RenderFailed);
}

pub fn allocateTexture(ptr: *anyopaque, request: contract.TextureAllocation) contract.BackendError!contract.TextureHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.allocateTexture(request);
    const raster = try state.rasterState();
    if (request.sample_count != 1 or request.extent.depth != 1) return error.CapabilityMismatch;
    if (request.usage.present or request.usage.storage) return error.CapabilityMismatch;
    const depth = request.format.isDepth();
    if (depth and request.usage.color_attachment) return error.CapabilityMismatch;
    if (!depth and request.usage.depth_attachment) return error.CapabilityMismatch;
    try state.ensureObjectCapacity(1);

    var image = image_mod.Image.create(raster, .{
        .width = request.extent.width,
        .height = request.extent.height,
        .format = try errors.vulkanFormat(request.format),
        .usage = errors.imageUsageFromTextureUsage(request.usage),
        .aspect = if (depth) driver_mod.VK_IMAGE_ASPECT_DEPTH_BIT else driver_mod.VK_IMAGE_ASPECT_COLOR_BIT,
        .texel_bytes = request.format.texelBytes(),
        .mip_levels = request.mip_levels,
    }) catch |err| return errors.mapRasterError(err, error.InvalidTexture);
    errdefer image.destroy(raster);

    var texture = contract.TextureHandle{
        .id = 0,
        .backend = .vulkan,
        .extent = request.extent,
        .format = request.format,
        .usage = request.usage,
        .sample_count = 1,
        .ownership = .backend,
        .mip_levels = request.mip_levels,
    };
    texture.id = try state.putObject(.{ .image = .{ .handle = texture, .image = image } });
    state.objects.getPtr(texture.id).?.image.handle.id = texture.id;
    return texture;
}

pub fn writeTexture(ptr: *anyopaque, request: contract.TextureWriteRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.writeTexture(request);
    const texture = try state.getImage(request.texture);
    texture.image.write(state.liveRaster(), request.bytes, request.mip_level) catch |err| return errors.mapRasterError(err, error.InvalidTexture);
}

pub fn readTexture(ptr: *anyopaque, request: contract.TextureReadRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.readTexture(request);
    const texture = try state.getImage(request.texture);
    texture.image.read(state.liveRaster(), request.bytes, request.mip_level) catch |err| return errors.mapRasterError(err, error.InvalidTexture);
}

fn samplerKey(sampler: contract.RenderSampler, levels: u32) raster_mod.SamplerKey {
    std.debug.assert(levels >= 1);
    return .{
        .filter = switch (sampler.filter) {
            .nearest => driver_mod.VK_FILTER_NEAREST,
            .linear => driver_mod.VK_FILTER_LINEAR,
        },
        .address = switch (sampler.address) {
            .clamp_to_edge => driver_mod.VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE,
            .repeat => driver_mod.VK_SAMPLER_ADDRESS_MODE_REPEAT,
        },
        .mipmap = switch (sampler.mip_filter) {
            .none, .nearest => driver_mod.VK_SAMPLER_MIPMAP_MODE_NEAREST,
            .linear => driver_mod.VK_SAMPLER_MIPMAP_MODE_LINEAR,
        },
        .max_lod = switch (sampler.mip_filter) {
            .none => 0,
            .nearest, .linear => @floatFromInt(levels - 1),
        },
        .anisotropy = sampler.max_anisotropy,
        .lod_bias = sampler.lod_bias,
    };
}

pub fn createRenderArtifact(ptr: *anyopaque, desc: contract.RenderPipelineDesc) contract.BackendError!contract.RenderArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (desc.format != .vulkan_spirv) return error.UnsupportedArtifactFormat;
    const words = switch (desc.payload) {
        .words_u32 => |words| words,
        else => return error.InvalidRenderArtifact,
    };
    if (words.len == 0) return error.InvalidRenderArtifact;
    var artifact = contract.RenderArtifact.init(state.allocator, .{
        .backend = .vulkan,
        .pipeline = desc,
    }) catch return error.OutOfMemory;
    errdefer artifact.deinit();
    try artifact.setOwnedWords(words);
    return artifact;
}

pub fn loadRenderArtifact(ptr: *anyopaque, artifact: *const contract.RenderArtifact) contract.BackendError!contract.LoadedRenderArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.loadRenderArtifact(artifact);
    if (artifact.backend != .vulkan) return error.CapabilityMismatch;
    if (artifact.format != .vulkan_spirv) return error.UnsupportedArtifactFormat;
    const words = switch (artifact.payload) {
        .words_u32 => |words| words,
        else => return error.InvalidRenderArtifact,
    };
    if (words.len == 0) return error.InvalidRenderArtifact;
    const raster = try state.rasterState();
    if (artifact.vertex_layouts.len > raster.max_vertex_buffers) return error.CapabilityMismatch;
    if (artifact.bindings.len > raster_mod.max_descriptors) return error.CapabilityMismatch;
    try state.ensureObjectCapacity(1);

    var object: objects.VulkanPipeline = .{
        .pipeline = undefined,
        .loaded = undefined,
        .layouts = undefined,
        .bindings = undefined,
    };
    var vertex_bindings: [raster_mod.max_vertex_buffers]driver_mod.VkVertexInputBindingDescription = undefined;
    var vertex_attributes: [raster_mod.max_vertex_attributes]driver_mod.VkVertexInputAttributeDescription = undefined;
    var attribute_count: usize = 0;
    var used_vertex_bindings: u32 = 0;
    for (artifact.vertex_layouts, 0..) |layout, index| {
        if (layout.binding >= raster_mod.max_vertex_buffers) return error.CapabilityMismatch;
        const bit = @as(u32, 1) << @intCast(layout.binding);
        if (used_vertex_bindings & bit != 0) return error.InvalidRenderArtifact;
        used_vertex_bindings |= bit;
        const per_instance = layout.step_mode == .instance;
        vertex_bindings[index] = .{
            .binding = layout.binding,
            .stride = layout.stride,
            .inputRate = if (per_instance) driver_mod.VK_VERTEX_INPUT_RATE_INSTANCE else driver_mod.VK_VERTEX_INPUT_RATE_VERTEX,
        };
        object.layouts[index] = .{ .binding = layout.binding, .stride = layout.stride, .per_instance = per_instance };
        const start: usize = layout.attribute_start;
        const count: usize = layout.attribute_count;
        if (start > artifact.vertex_attributes.len or count > artifact.vertex_attributes.len - start) return error.InvalidRenderArtifact;
        for (artifact.vertex_attributes[start..][0..count]) |attribute| {
            if (attribute_count == raster.max_vertex_attributes) return error.CapabilityMismatch;
            vertex_attributes[attribute_count] = .{
                .location = attribute.location,
                .binding = layout.binding,
                .format = errors.vertexFormat(attribute.format),
                .offset = attribute.offset,
            };
            attribute_count += 1;
        }
    }
    var descriptors: [raster_mod.max_descriptors]driver_mod.VkDescriptorSetLayoutBinding = undefined;
    var used_descriptor_bindings: u64 = 0;
    for (artifact.bindings, 0..) |binding, index| {
        if (binding.group != 0 or binding.binding >= 64) return error.CapabilityMismatch;
        const bit = @as(u64, 1) << @intCast(binding.binding);
        if (used_descriptor_bindings & bit != 0) return error.InvalidRenderArtifact;
        used_descriptor_bindings |= bit;
        descriptors[index] = .{
            .binding = binding.binding,
            .descriptorType = switch (binding.kind) {
                .uniform_buffer => driver_mod.VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER,
                .sampled_texture => driver_mod.VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER,
                .storage_buffer, .storage_texture => return error.CapabilityMismatch,
            },
            .descriptorCount = 1,
            .stageFlags = driver_mod.VK_SHADER_STAGE_VERTEX_BIT | driver_mod.VK_SHADER_STAGE_FRAGMENT_BIT,
            .pImmutableSamplers = null,
        };
        object.bindings[index] = binding;
    }

    const vertex_entry = state.allocator.dupeSentinel(u8, artifact.vertex_entry_name, 0) catch return error.OutOfMemory;
    defer state.allocator.free(vertex_entry);
    const fragment_entry = state.allocator.dupeSentinel(u8, artifact.fragment_entry_name, 0) catch return error.OutOfMemory;
    defer state.allocator.free(fragment_entry);
    const depth: ?raster_mod.DepthTest = if (artifact.depth) |depth_state| .{
        .format = try errors.vulkanFormat(depth_state.format),
        .compare = errors.vulkanCompare(depth_state.compare),
        .write = depth_state.write,
        .bias_constant = depth_state.bias.constant,
        .bias_slope = depth_state.bias.slope,
        .bias_clamp = depth_state.bias.clamp,
    } else null;
    if (artifact.push_constant_bytes > raster.max_push_constant_bytes) return error.CapabilityMismatch;
    if (depth) |test_state| {
        if (test_state.bias_clamp != 0 and !raster.runtime._depth_bias_clamp) return error.CapabilityMismatch;
    }
    object.pipeline = raster_mod.Pipeline.create(raster, .{
        .words = words,
        .vertex_entry = vertex_entry.ptr,
        .fragment_entry = fragment_entry.ptr,
        .color_format = try errors.vulkanFormat(artifact.target_format),
        .depth = depth,
        .blend = switch (artifact.blend_mode) {
            .replace => .replace,
            .alpha_premultiplied => .alpha_premultiplied,
            .alpha_straight => .alpha_straight,
            .additive => .additive,
        },
        .cull = switch (artifact.cull) {
            .none => driver_mod.VK_CULL_MODE_NONE,
            .back => driver_mod.VK_CULL_MODE_BACK_BIT,
            .front => driver_mod.VK_CULL_MODE_FRONT_BIT,
        },
        .topology = errors.vulkanTopology(artifact.topology),
        .vertex_bindings = vertex_bindings[0..artifact.vertex_layouts.len],
        .vertex_attributes = vertex_attributes[0..attribute_count],
        .descriptors = descriptors[0..artifact.bindings.len],
        .push_constant_bytes = artifact.push_constant_bytes,
    }) catch |err| return errors.mapRasterError(err, error.InvalidRenderArtifact);
    errdefer object.pipeline.destroy(raster);

    const id = try state.putObject(.{ .render_pipeline = object });
    const loaded = contract.LoadedRenderArtifact.describing(artifact, id);
    state.objects.getPtr(id).?.render_pipeline.loaded = loaded;
    return loaded;
}

pub fn createRenderBindings(ptr: *anyopaque, request: contract.RenderBindingsRequest) contract.BackendError!contract.RenderBindings {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.createRenderBindings(request);
    const raster = try state.rasterState();
    try state.ensureObjectCapacity(1);
    const pipeline = try state.getRenderPipeline(request.pipeline);
    const count: usize = pipeline.loaded.binding_count;
    if (request.resources.len != count) return error.RenderArgumentMismatch;
    var descriptors: [raster_mod.max_descriptors]raster_mod.Descriptor = undefined;
    for (request.resources, pipeline.bindings[0..count], 0..) |resource, binding, index| {
        if (std.meta.activeTag(resource) != binding.kind) return error.RenderArgumentMismatch;
        descriptors[index] = .{ .binding = binding.binding, .resource = switch (resource) {
            .uniform_buffer => |buffer_handle| .{ .buffer = .{
                .buffer = (try state.getBuffer(buffer_handle))._buffer,
                .kind = driver_mod.VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER,
            } },
            .sampled_texture => |sampled| blk: {
                const texture = try state.getImage(sampled.texture);
                if (!texture.handle.usage.sampled) return error.InvalidTexture;
                const key = samplerKey(sampled.sampler, texture.handle.mip_levels);
                const sampler = raster.sampler(key) catch |err| return errors.mapRasterError(err, error.RenderFailed);
                break :blk .{ .image = .{ .view = texture.image.view, .layout = texture.image.home, .sampler = sampler } };
            },
            .storage_buffer, .storage_texture => return error.CapabilityMismatch,
        } };
    }
    var set = raster_mod.BindingSet.create(raster, &pipeline.pipeline, descriptors[0..count]) catch |err| {
        return errors.mapRasterError(err, error.RenderFailed);
    };
    errdefer set.destroy(raster);
    const id = try state.putObject(.{ .render_bindings = .{ .set = set, .pipeline_id = request.pipeline.id } });
    return .{ .id = id, .backend = .vulkan, .pipeline = request.pipeline.id };
}

pub fn render(ptr: *anyopaque, request: contract.RenderRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.render(request);
    const raster = try state.rasterState();
    const stream = try state.submitStream(request.stream);
    var wait_storage: [raster_mod.max_wait_events]*stream_mod.Event = undefined;
    const waits = try state.submitWaits(request.wait_events, &wait_storage, error.RenderArgumentMismatch);
    const signal = if (request.signal_event) |event_handle| try state.getEvent(event_handle) else null;

    const cb = raster_mod.beginStreamPass(stream) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    var lender: ?*objects.VulkanSurface = null;
    recordPassAndEnd(state, raster, cb, request.pass, &lender) catch |err| {
        stream_mod.retireStreamCommandBuffer(stream, cb, stream.counter);
        return err;
    };
    raster_mod.submit(raster, .{
        .stream = stream,
        .cb = cb,
        .wait_events = waits,
        .signal_event = signal,
        .retire = true,
    }) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    if (lender) |surface| {
        surface.held_acquired_on_device = true;
        surface.held_layout = driver_mod.VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL;
        surface.last_stream = stream;
    }
}

pub fn recordRenderBundle(ptr: *anyopaque, pass: contract.RenderPass) contract.BackendError!contract.RenderBundle {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.recordRenderBundle(pass);
    const raster = try state.rasterState();
    try state.ensureObjectCapacity(1);
    const cb = raster_mod.beginBundle(raster) catch |err| return errors.mapRasterError(err, error.RenderFailed);
    errdefer raster.discardBundle(cb);
    var lender: ?*objects.VulkanSurface = null;
    try recordPassAndEnd(state, raster, cb, pass, &lender);
    if (lender != null) return error.RenderArgumentMismatch;
    const draw_count: u32 = @intCast(pass.draws.len);
    const id = try state.putObject(.{ .render_bundle = .{ .command_buffer = cb, .draw_count = draw_count } });
    return .{ .id = id, .backend = .vulkan, .draw_count = draw_count };
}

pub fn submitRenderBundle(ptr: *anyopaque, request: contract.RenderBundleSubmit) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.submitRenderBundle(request);
    const raster = try state.rasterState();
    const bundle = try state.getRenderBundle(request.bundle);
    const stream = try state.submitStream(request.stream);
    var wait_storage: [raster_mod.max_wait_events]*stream_mod.Event = undefined;
    const waits = try state.submitWaits(request.wait_events, &wait_storage, error.RenderArgumentMismatch);
    const signal = if (request.signal_event) |event_handle| try state.getEvent(event_handle) else null;
    raster_mod.submit(raster, .{
        .stream = stream,
        .cb = bundle.command_buffer,
        .wait_events = waits,
        .signal_event = signal,
        .retire = false,
    }) catch |err| return errors.mapRasterError(err, error.RenderFailed);
}

fn recordPassAndEnd(
    state: *State,
    raster: *raster_mod.Raster,
    cb: driver_mod.VkCommandBuffer,
    pass: contract.RenderPass,
    lender: *?*objects.VulkanSurface,
) contract.BackendError!void {
    try recordPass(state, raster, cb, pass, lender);
    const drv = &raster.runtime._driver;
    drv.fromResult(drv.vkEndCommandBuffer(cb)) catch |err| return errors.mapRasterError(err, error.RenderFailed);
}

const VertexSlot = struct {
    id: BackendObjectId,
    offset: u64,
    size: u64,
};

const IndexSlot = struct {
    id: BackendObjectId,
    offset: u64,
    size: u64,
    format: contract.RenderIndexFormat,
};

pub fn recordPass(
    state: *State,
    raster: *raster_mod.Raster,
    cb: driver_mod.VkCommandBuffer,
    pass: contract.RenderPass,
    lender: *?*objects.VulkanSurface,
) contract.BackendError!void {
    const drv = &raster.runtime._driver;
    const targets = try passTargets(state, pass, lender);
    if (lender.*) |surface| {
        if (!surface.held_acquired_on_device) {
            const dmabuf_frame = surface.held_dmabuf orelse return error.InvalidSurfaceFrame;
            surface.target.recordAcquire(cb, dmabuf_frame);
        }
    }
    raster_mod.beginPass(drv, cb, targets);
    var pipeline: ?*objects.VulkanPipeline = null;
    var bindings_id: ?BackendObjectId = null;
    var vertex_slots: [raster_mod.max_vertex_buffers]?VertexSlot = @splat(null);
    var index_slot: ?IndexSlot = null;
    for (pass.draws) |draw| {
        const current = if (pipeline != null and pipeline.?.loaded.id == draw.pipeline.id) pipeline.? else blk: {
            const next = try state.getRenderPipeline(draw.pipeline);
            if (next.loaded.target_format != pass.color.view.format) return error.RenderArgumentMismatch;
            if ((next.loaded.depth != null) != (pass.depth != null)) return error.RenderArgumentMismatch;
            drv.vkCmdBindPipeline(cb, driver_mod.VK_PIPELINE_BIND_POINT_GRAPHICS, next.pipeline.pipeline);
            bindings_id = null;
            pipeline = next;
            break :blk next;
        };
        if (draw.vertex_buffers.len != current.loaded.vertex_buffer_count) return error.RenderArgumentMismatch;
        if ((draw.bindings != null) != (current.loaded.binding_count != 0)) return error.RenderArgumentMismatch;
        if (draw.bindings) |bindings| if (bindings_id != bindings.id) {
            const set = try state.getRenderBindings(bindings);
            if (set.pipeline_id != current.loaded.id) return error.RenderArgumentMismatch;
            drv.vkCmdBindDescriptorSets(
                cb,
                driver_mod.VK_PIPELINE_BIND_POINT_GRAPHICS,
                current.pipeline.layout,
                0,
                1,
                @ptrCast(&set.set.set),
                0,
                null,
            );
            bindings_id = bindings.id;
        };
        if (draw.push_constants.len != current.loaded.push_constant_bytes) return error.RenderArgumentMismatch;
        if (draw.push_constants.len != 0) {
            const size: u32 = @intCast(draw.push_constants.len);
            drv.vkCmdPushConstants(cb, current.pipeline.layout, raster_mod.push_constant_stages, 0, size, draw.push_constants.ptr);
        }
        const indexed = draw.range.index_format != .none;
        for (draw.vertex_buffers, current.layouts[0..draw.vertex_buffers.len]) |range, layout| {
            const slot = &vertex_slots[layout.binding];
            const bound = if (slot.*) |existing| existing.id == range.buffer.id and existing.offset == range.offset else false;
            if (!bound) {
                const buffer = try state.getBuffer(range.buffer);
                if (range.offset >= buffer.size) return error.RenderArgumentMismatch;
                drv.vkCmdBindVertexBuffers(cb, layout.binding, 1, @ptrCast(&buffer._buffer), @ptrCast(&range.offset));
                slot.* = .{ .id = range.buffer.id, .offset = range.offset, .size = buffer.size };
            }
            const elements: u64 = if (layout.per_instance)
                @as(u64, draw.range.first_instance) + draw.range.instance_count
            else if (indexed)
                0
            else
                @as(u64, draw.range.first_vertex) + draw.range.vertex_count;
            if (elements * layout.stride > slot.*.?.size - slot.*.?.offset) return error.RenderArgumentMismatch;
        }
        if (!indexed) {
            if (draw.index_buffer != null) return error.RenderArgumentMismatch;
            drv.vkCmdDraw(cb, draw.range.vertex_count, draw.range.instance_count, draw.range.first_vertex, draw.range.first_instance);
            continue;
        }
        const range = draw.index_buffer orelse return error.RenderArgumentMismatch;
        const index_bytes: u64 = if (draw.range.index_format == .u16) 2 else 4;
        const bound = if (index_slot) |existing|
            existing.id == range.buffer.id and existing.offset == range.offset and existing.format == draw.range.index_format
        else
            false;
        if (!bound) {
            const buffer = try state.getBuffer(range.buffer);
            if (range.offset >= buffer.size or range.offset % index_bytes != 0) return error.RenderArgumentMismatch;
            const index_type = if (index_bytes == 2) driver_mod.VK_INDEX_TYPE_UINT16 else driver_mod.VK_INDEX_TYPE_UINT32;
            drv.vkCmdBindIndexBuffer(cb, buffer._buffer, range.offset, index_type);
            index_slot = .{ .id = range.buffer.id, .offset = range.offset, .size = buffer.size, .format = draw.range.index_format };
        }
        const indices = @as(u64, draw.range.first_index) + draw.range.index_count;
        if (indices * index_bytes > index_slot.?.size - index_slot.?.offset) return error.RenderArgumentMismatch;
        drv.vkCmdDrawIndexed(
            cb,
            draw.range.index_count,
            draw.range.instance_count,
            draw.range.first_index,
            draw.range.base_vertex,
            draw.range.first_instance,
        );
    }
    raster_mod.endPass(drv, cb, targets);
}

fn passTargets(state: *State, pass: contract.RenderPass, lender: *?*objects.VulkanSurface) contract.BackendError!raster_mod.Targets {
    lender.* = null;
    const clear: ?driver_mod.VkClearValue = switch (pass.color.load) {
        .load => null,
        .clear => |value| .{ .color = .{ .float32 = .{ value.r, value.g, value.b, value.a } } },
    };
    const texture = pass.color.view.texture;
    const color = if (texture.ownership == .acquired_surface) color: {
        const surface = try state.getLender(texture);
        const lent = try state.getTexture(texture);
        const img = surface.images[lent.image_index];
        if (img.view == 0) return error.InvalidTexture;
        lender.* = surface;
        break :color raster_mod.Attachment{
            .image = img.image,
            .view = img.view,
            .aspect = driver_mod.VK_IMAGE_ASPECT_COLOR_BIT,
            .width = img.width,
            .height = img.height,
            .before = if (surface.held_acquired_on_device) surface.held_layout else driver_mod.VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL,
            .after = driver_mod.VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL,
            .clear = clear,
        };
    } else (try state.getImage(texture)).image.attachment(clear);
    const depth = if (pass.depth) |attachment| depth: {
        const target = try state.getImage(attachment.view.texture);
        break :depth target.image.attachment(switch (attachment.load) {
            .load => null,
            .clear => |value| .{ .depthStencil = .{ .depth = value, .stencil = 0 } },
        });
    } else null;
    return .{
        .color = color,
        .depth = depth,
        .viewport = .{
            .x = pass.viewport.x,
            .y = pass.viewport.y,
            .width = pass.viewport.width,
            .height = pass.viewport.height,
            .minDepth = pass.viewport.min_depth,
            .maxDepth = pass.viewport.max_depth,
        },
        .scissor = .{
            .offset = .{ .x = @intCast(pass.scissor.x), .y = @intCast(pass.scissor.y) },
            .extent = .{ .width = pass.scissor.width, .height = pass.scissor.height },
        },
    };
}
