const gpu_abi = @import("gpu_abi");
const driver_mod = @import("gpu_driver").vulkan;
const contract = @import("gpu_core").contract;
const device_mod = @import("device.zig");
const raster_mod = @import("raster.zig");
const errors = @import("errors.zig");
const state_mod = @import("state.zig");

const Runtime = device_mod.Runtime;
const State = state_mod.State;

pub fn staticCapabilities() contract.BackendCapabilities {
    return capabilitiesFrom(null, false);
}

pub fn capabilitiesFrom(caps: ?Runtime.Caps, has_runtime: bool) contract.BackendCapabilities {
    var dtypes = gpu_abi.DTypeSet.init(&.{ .i32, .u32, .f32 });
    if (caps) |actual| {
        if (actual.storage_buffer8) dtypes.insert(.i1);
        if (actual.shader_float16 and actual.storage_buffer16) dtypes.insert(.f16);
        if (actual.shader_float64) dtypes.insert(.f64);
        if (actual.shader_int8 and actual.storage_buffer8) {
            dtypes.insert(.i8);
            dtypes.insert(.u8);
        }
        if (actual.shader_int16 and actual.storage_buffer16) {
            dtypes.insert(.i16);
            dtypes.insert(.u16);
        }
        if (actual.shader_int64) {
            dtypes.insert(.i64);
            dtypes.insert(.u64);
        }
    } else {
        dtypes.insert(.i1);
    }

    const subgroup_size_reported = if (caps) |actual| actual.subgroup_size else 0;
    const subgroup_stages = if (caps) |actual| actual.subgroup_supported_stages else 0;
    const subgroup_operations = if (caps) |actual| actual.subgroup_supported_operations else 0;
    const subgroup_supported = subgroup_size_reported != 0 and
        hasAllBits(subgroup_stages, driver_mod.VK_SHADER_STAGE_COMPUTE_BIT) and
        hasAllBits(subgroup_operations, driver_mod.VK_SUBGROUP_FEATURE_BASIC_BIT);
    const subgroup_size = if (subgroup_supported) subgroup_size_reported else 0;
    return .{
        .identity = .{
            .backend = .vulkan,
            .family = .vulkan,
            .name = if (caps) |actual| actual.vendor_name else "vulkan",
            .vendor_id = if (caps) |actual| actual.vendor_id else null,
        },
        .memory = .{
            .max_storage_binding_bytes = if (caps) |actual| actual.max_storage_binding_bytes else null,
            .min_buffer_alignment = 16,
            .host_visible_device_memory = true,
        },
        .subgroup = .{
            .supported = subgroup_supported,
            .size_min = subgroup_size,
            .size_max = subgroup_size,
            .shuffle = subgroup_supported and hasAllBits(
                subgroup_operations,
                driver_mod.VK_SUBGROUP_FEATURE_SHUFFLE_BIT |
                    driver_mod.VK_SUBGROUP_FEATURE_SHUFFLE_RELATIVE_BIT,
            ),
            .ballot = subgroup_supported and
                hasAllBits(subgroup_operations, driver_mod.VK_SUBGROUP_FEATURE_BALLOT_BIT),
            .vote = subgroup_supported and
                hasAllBits(subgroup_operations, driver_mod.VK_SUBGROUP_FEATURE_VOTE_BIT),
            .arithmetic = subgroup_supported and
                hasAllBits(subgroup_operations, driver_mod.VK_SUBGROUP_FEATURE_ARITHMETIC_BIT),
            .scan = subgroup_supported and
                hasAllBits(subgroup_operations, driver_mod.VK_SUBGROUP_FEATURE_ARITHMETIC_BIT),
        },
        .threadgroup = .{
            .max_threads = 1024,
            .max_blocks = .{ 65_535, 65_535, 65_535 },
            .max_threads_per_dim = .{ 1024, 1024, 64 },
            .max_grid_per_dim = .{ 65_535, 65_535, 65_535 },
        },
        .dtypes = dtypes,
        .layouts = .{
            .row_major = true,
            .compact_strides = true,
            .broadcast_strides = true,
            .tiled = true,
            .opaque_backend_layouts = true,
        },
        .runtime = .{
            .driver_loaded = has_runtime,
            .device_context = has_runtime,
            .streams = true,
            .events = true,
            .timeline_events = true,
        },
        .features = .{
            .atomic_i32 = true,
            .atomic_u32 = true,
            .atomic_index = true,
        },
        .artifact_formats = gpu_abi.ArtifactFormatSet.init(&.{.vulkan_spirv}),
        .surfaces = .{
            .supported = false,
        },
    };
}

pub fn hasAllBits(actual: u32, required: u32) bool {
    return actual & required == required;
}

pub fn queryCapabilities(ptr: *anyopaque) contract.BackendError!contract.BackendCapabilities {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.queryCapabilities();
    if (state.caps) |caps| return caps;
    const rt = state.runtime.ptr() orelse return staticCapabilities();
    const runtime_caps = rt.queryCapabilities() catch |err| return errors.mapRuntimeError(err);
    var caps = capabilitiesFrom(runtime_caps, true);
    caps.float_controls = queryFloatControls(rt);
    if (state.rasterState()) |raster| {
        addRasterCapabilities(&caps, raster);
    } else |err| switch (err) {
        error.CapabilityMismatch => {},
        else => return err,
    }
    state.caps = caps;
    return caps;
}

const FloatProperties = extern struct {
    sType: driver_mod.VkStructureType = 1000197000,
    pNext: ?*anyopaque = null,
    denormBehaviorIndependence: u32 = 0,
    roundingModeIndependence: u32 = 0,
    shaderSignedZeroInfNanPreserveFloat16: driver_mod.VkBool32 = 0,
    shaderSignedZeroInfNanPreserveFloat32: driver_mod.VkBool32 = 0,
    shaderSignedZeroInfNanPreserveFloat64: driver_mod.VkBool32 = 0,
    shaderDenormPreserveFloat16: driver_mod.VkBool32 = 0,
    shaderDenormPreserveFloat32: driver_mod.VkBool32 = 0,
    shaderDenormPreserveFloat64: driver_mod.VkBool32 = 0,
    shaderDenormFlushToZeroFloat16: driver_mod.VkBool32 = 0,
    shaderDenormFlushToZeroFloat32: driver_mod.VkBool32 = 0,
    shaderDenormFlushToZeroFloat64: driver_mod.VkBool32 = 0,
    shaderRoundingModeRTEFloat16: driver_mod.VkBool32 = 0,
    shaderRoundingModeRTEFloat32: driver_mod.VkBool32 = 0,
    shaderRoundingModeRTEFloat64: driver_mod.VkBool32 = 0,
    shaderRoundingModeRTZFloat16: driver_mod.VkBool32 = 0,
    shaderRoundingModeRTZFloat32: driver_mod.VkBool32 = 0,
    shaderRoundingModeRTZFloat64: driver_mod.VkBool32 = 0,
};

fn queryFloatControls(rt: *Runtime) gpu_abi.FloatControlFacts {
    var float_props = FloatProperties{};
    var props = driver_mod.VkPhysicalDeviceProperties2{
        .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2,
        .pNext = @ptrCast(&float_props),
        .properties = undefined,
    };
    rt._driver.vkGetPhysicalDeviceProperties2(rt._physical_device, &props);
    return floatFactsFrom(float_props);
}

fn floatFactsFrom(float_props: FloatProperties) gpu_abi.FloatControlFacts {
    return .{
        .denorm_preserve = .{
            .f16 = float_props.shaderDenormPreserveFloat16 == driver_mod.VK_TRUE,
            .f32 = float_props.shaderDenormPreserveFloat32 == driver_mod.VK_TRUE,
            .f64 = float_props.shaderDenormPreserveFloat64 == driver_mod.VK_TRUE,
        },
        .signed_zero_inf_nan_preserve = .{
            .f16 = float_props.shaderSignedZeroInfNanPreserveFloat16 == driver_mod.VK_TRUE,
            .f32 = float_props.shaderSignedZeroInfNanPreserveFloat32 == driver_mod.VK_TRUE,
            .f64 = float_props.shaderSignedZeroInfNanPreserveFloat64 == driver_mod.VK_TRUE,
        },
        .rounding_rte = .{
            .f16 = float_props.shaderRoundingModeRTEFloat16 == driver_mod.VK_TRUE,
            .f32 = float_props.shaderRoundingModeRTEFloat32 == driver_mod.VK_TRUE,
            .f64 = float_props.shaderRoundingModeRTEFloat64 == driver_mod.VK_TRUE,
        },
        .denorm_behavior_independence = switch (float_props.denormBehaviorIndependence) {
            0 => .bit32_only,
            1 => .all,
            2 => .none,
            else => null,
        },
    };
}

const color_formats = [_]contract.TextureFormat{ .rgba8_unorm, .bgra8_unorm, .rgba8_srgb, .bgra8_srgb, .rgba16_float };

const color_features = driver_mod.VK_FORMAT_FEATURE_SAMPLED_IMAGE_BIT |
    driver_mod.VK_FORMAT_FEATURE_SAMPLED_IMAGE_FILTER_LINEAR_BIT |
    driver_mod.VK_FORMAT_FEATURE_COLOR_ATTACHMENT_BIT |
    driver_mod.VK_FORMAT_FEATURE_COLOR_ATTACHMENT_BLEND_BIT |
    driver_mod.VK_FORMAT_FEATURE_TRANSFER_SRC_BIT |
    driver_mod.VK_FORMAT_FEATURE_TRANSFER_DST_BIT;

const depth_features = driver_mod.VK_FORMAT_FEATURE_SAMPLED_IMAGE_BIT |
    driver_mod.VK_FORMAT_FEATURE_DEPTH_STENCIL_ATTACHMENT_BIT |
    driver_mod.VK_FORMAT_FEATURE_TRANSFER_SRC_BIT |
    driver_mod.VK_FORMAT_FEATURE_TRANSFER_DST_BIT;

fn addRasterCapabilities(caps: *contract.BackendCapabilities, raster: *const raster_mod.Raster) void {
    var targets: contract.TextureFormatSet = .{};
    for (color_formats) |format| {
        const vk_format = errors.vulkanFormat(format) catch unreachable;
        if (hasAllBits(raster.formatFeatures(vk_format), color_features)) targets.insert(format);
    }
    var depths: contract.TextureFormatSet = .{};
    if (hasAllBits(raster.formatFeatures(driver_mod.VK_FORMAT_D32_SFLOAT), depth_features)) depths.insert(.depth32_float);
    var formats = targets;
    formats.bits |= depths.bits;
    caps.textures = .{
        .supported = true,
        .formats = formats,
        .usages = .{
            .copy_src = true,
            .copy_dst = true,
            .sampled = true,
            .color_attachment = true,
            .depth_attachment = true,
        },
        .max_extent = .{ .width = raster.max_image_extent, .height = raster.max_image_extent, .depth = 1 },
        .max_sample_count = 1,
        .max_mip_levels = (contract.TextureExtent{ .width = raster.max_image_extent, .height = 1 }).mipLevels(),
    };
    caps.raster = .{
        .supported = true,
        .artifact_formats = contract.RenderArtifactFormatSet.init(&.{.vulkan_spirv}),
        .target_formats = targets,
        .depth_formats = depths,
        .blend_modes = contract.RenderBlendModeSet.init(&.{ .replace, .alpha_premultiplied, .alpha_straight, .additive }),
        .topologies = contract.RenderPrimitiveTopologySet.init(&.{ .triangle_list, .triangle_strip, .line_list, .line_strip }),
        .vertex_formats = contract.RenderVertexFormatSet.init(&.{ .float32, .float32x2, .float32x3, .float32x4, .uint32, .uint32x2, .uint32x4 }),
        .binding_kinds = contract.RenderBindingKindSet.init(&.{ .uniform_buffer, .sampled_texture }),
        .index_formats = contract.RenderIndexFormatSet.init(&.{ .none, .u16, .u32 }),
        .max_vertex_buffers = raster.max_vertex_buffers,
        .max_vertex_attributes = raster.max_vertex_attributes,
        .max_bindings = raster_mod.max_descriptors,
        .instancing = true,
        .max_push_constant_bytes = raster.max_push_constant_bytes,
        .depth_bias = true,
        .depth_bias_clamp = raster.runtime._depth_bias_clamp,
        .max_anisotropy = raster.max_anisotropy,
        .mip_lod_bias = true,
    };
}
