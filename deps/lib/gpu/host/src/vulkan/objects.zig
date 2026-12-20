const std = @import("std");
const gpu_abi = @import("gpu_abi");
const driver_mod = @import("gpu_driver").vulkan;
const object_table_mod = @import("gpu_core").object_table;
const contract = @import("gpu_core").contract;
const launch_mod = @import("launch.zig");
const sequence_mod = @import("sequence.zig");
const buffer_mod = @import("buffer.zig");
const stream_mod = @import("stream.zig");
const image_mod = @import("image.zig");
const raster_mod = @import("raster.zig");
const dmabuf_mod = @import("dmabuf.zig");

const Allocator = std.mem.Allocator;
const BackendObjectId = contract.BackendObjectId;

pub const ObjectTable = object_table_mod.ObjectTable(Object);
pub const ObjectSlot = ObjectTable.Slot;

pub const max_objects: usize = object_table_mod.max_capacity;
pub const default_max_objects: usize = 4096;

pub const CapacityClass = enum {
    objects,
};

pub const CapacityDetail = struct {
    class: CapacityClass,
    limit: usize,
    used: usize,
    requested: usize,
};

pub const Limits = struct {
    max_objects: usize = default_max_objects,
};

pub fn initObjectTable(
    allocator: Allocator,
    max_object_count: usize,
    borrowed_slots: ?[]ObjectSlot,
) contract.BackendError!ObjectTable {
    if (borrowed_slots) |slots| {
        if (slots.len < max_object_count) return error.CapacityExceeded;
        return ObjectTable.initBorrowed(slots[0..max_object_count]);
    }
    return ObjectTable.init(allocator, max_object_count);
}

pub const LoadedKernel = struct {
    kernel: launch_mod.Kernel,
    entry_name: [:0]u8,
    buffer_argument_count: u32,
    scalar_argument_count: u32,
    push_constants: gpu_abi.PushConstants,
};

pub const VulkanImage = struct {
    handle: contract.TextureHandle,
    image: image_mod.Image,
    target: ?BackendObjectId = null,
};

pub const VulkanDmabufTarget = struct {
    target: dmabuf_mod.Target,
    textures: [dmabuf_mod.max_images]contract.TextureHandle,
    broken: bool = false,
};

pub const VertexLayout = struct {
    binding: u32,
    stride: u32,
    per_instance: bool,
};

pub const VulkanPipeline = struct {
    pipeline: raster_mod.Pipeline,
    loaded: contract.LoadedRenderArtifact,
    layouts: [raster_mod.max_vertex_buffers]VertexLayout,
    bindings: [raster_mod.max_descriptors]contract.RenderBindingDesc,
};

pub const VulkanBindings = struct {
    set: raster_mod.BindingSet,
    pipeline_id: BackendObjectId,
};

pub const VulkanBundle = struct {
    command_buffer: driver_mod.VkCommandBuffer,
    draw_count: u32,
};

pub const VulkanSurface = struct {
    target: dmabuf_mod.Target,
    images: [dmabuf_mod.max_images]image_mod.Image,
    handle: contract.SurfaceHandle,
    readable: bool = false,
    broken: bool = false,
    acquired_frame: ?BackendObjectId = null,
    acquired_texture: ?BackendObjectId = null,
    held_dmabuf: ?dmabuf_mod.Frame = null,
    held_acquired_on_device: bool = false,
    held_layout: driver_mod.VkImageLayout = driver_mod.VK_IMAGE_LAYOUT_UNDEFINED,
    last_presented: ?dmabuf_mod.Frame = null,
    last_stream: ?*stream_mod.Stream = null,
};

pub const VulkanTexture = struct {
    handle: contract.TextureHandle,
    image_index: u32,
    surface_id: BackendObjectId,
};

pub const VulkanSurfaceFrame = struct {
    surface_id: BackendObjectId,
    texture_id: BackendObjectId,
    image_index: u32,
    generation: u64,
    written: bool = false,
    presented: bool = false,
};

pub const Object = union(enum) {
    loaded_artifact: LoadedKernel,
    sequence: sequence_mod.Sequence,
    buffer: buffer_mod.DeviceBuffer,
    stream: *stream_mod.Stream,
    event: *stream_mod.Event,
    surface: *VulkanSurface,
    texture: VulkanTexture,
    surface_frame: VulkanSurfaceFrame,
    image: VulkanImage,
    render_pipeline: VulkanPipeline,
    render_bindings: VulkanBindings,
    render_bundle: VulkanBundle,
    dmabuf_target: *VulkanDmabufTarget,
};
