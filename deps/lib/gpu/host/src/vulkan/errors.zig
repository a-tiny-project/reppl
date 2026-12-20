const driver_mod = @import("gpu_driver").vulkan;
const contract = @import("gpu_core").contract;
const dmabuf_mod = @import("dmabuf.zig");
const raster_mod = @import("raster.zig");
const device_mod = @import("device.zig");
const launch_mod = @import("launch.zig");

pub const DmabufError = contract.BackendError || error{
    NoDmabufDevice,
    DeviceMismatch,
    NoSharedModifier,
    RenderNodeUnavailable,
    Timeout,
};

fn mapCommonDriverError(err: driver_mod.Error) ?contract.BackendError {
    return switch (err) {
        error.OutOfHostMemory, error.OutOfDeviceMemory, error.FragmentedPool, error.OutOfPoolMemory => error.OutOfMemory,
        error.DeviceLost => error.DeviceLost,
        error.DriverUnavailable,
        error.SymbolMissing,
        error.NoDevice,
        error.InvalidDevice,
        error.TimelineSemaphoreUnavailable,
        error.IncompatibleDriver,
        => error.RuntimeUnavailable,
        else => null,
    };
}

pub fn mapRasterError(err: raster_mod.Error, fallback: contract.BackendError) contract.BackendError {
    return switch (err) {
        error.TooManyObjects => error.OutOfMemory,
        error.StreamPoisoned => error.RenderFailed,
        error.FeatureNotPresent,
        error.FormatNotSupported,
        error.ExtensionNotPresent,
        error.LayerNotPresent,
        => error.CapabilityMismatch,
        else => mapCommonDriverError(err) orelse fallback,
    };
}

pub fn mapRuntimeError(err: device_mod.Error) contract.BackendError {
    return switch (err) {
        error.LayerNotPresent,
        error.ExtensionNotPresent,
        error.FeatureNotPresent,
        => error.CapabilityMismatch,
        error.StreamPoisoned => error.LaunchFailed,
        else => mapCommonDriverError(err) orelse error.RuntimeUnavailable,
    };
}

pub fn mapArtifactError(err: launch_mod.Error) contract.BackendError {
    return switch (err) {
        error.FormatNotSupported, error.InitializationFailed => error.InvalidArtifact,
        error.LayerNotPresent,
        error.ExtensionNotPresent,
        error.FeatureNotPresent,
        => error.CapabilityMismatch,
        else => mapCommonDriverError(err) orelse error.InvalidArtifact,
    };
}

pub fn mapAllocationError(err: device_mod.Error) contract.BackendError {
    return switch (err) {
        error.MemoryMapFailed, error.InitializationFailed => error.InvalidBuffer,
        else => mapCommonDriverError(err) orelse error.InvalidBuffer,
    };
}

pub fn mapLaunchError(err: launch_mod.Error) contract.BackendError {
    return switch (err) {
        error.StreamPoisoned => error.LaunchFailed,
        error.InitializationFailed => error.LaunchArgumentMismatch,
        else => mapCommonDriverError(err) orelse error.LaunchFailed,
    };
}

pub fn mapElapsedEventError(err: device_mod.Error) contract.BackendError {
    return switch (err) {
        error.FeatureNotPresent => error.UnsupportedOperation,
        error.InitializationFailed => error.InvalidEvent,
        error.StreamPoisoned => error.LaunchFailed,
        error.LayerNotPresent, error.ExtensionNotPresent => error.CapabilityMismatch,
        else => mapCommonDriverError(err) orelse error.RuntimeUnavailable,
    };
}

pub fn mapDmabufError(err: dmabuf_mod.Error) DmabufError {
    return switch (err) {
        error.NoDmabufDevice, error.UnsupportedPlatform, error.Unsupported => error.NoDmabufDevice,
        error.DeviceMismatch => error.DeviceMismatch,
        error.NoSharedModifier => error.NoSharedModifier,
        error.OpenFailed, error.AccessDenied => error.RenderNodeUnavailable,
        error.Timeout => error.Timeout,
        error.OutOfMemory, error.OutOfHostMemory, error.OutOfDeviceMemory => error.OutOfMemory,
        error.DeviceLost => error.DeviceLost,
        error.InvalidHandle, error.Failed => error.RenderFailed,
        else => |vulkan_err| mapRasterError(vulkan_err, error.RenderFailed),
    };
}

pub fn mapDmabufSurfaceError(err: dmabuf_mod.Error) contract.BackendError {
    return switch (err) {
        error.Timeout => error.SurfaceFrameExpired,
        error.NoDmabufDevice,
        error.UnsupportedPlatform,
        error.Unsupported,
        error.DeviceMismatch,
        error.NoSharedModifier,
        => error.CapabilityMismatch,
        error.OpenFailed, error.AccessDenied => error.RuntimeUnavailable,
        error.OutOfMemory, error.OutOfHostMemory, error.OutOfDeviceMemory => error.OutOfMemory,
        error.DeviceLost => error.DeviceLost,
        error.InvalidHandle, error.Failed => error.RenderFailed,
        else => |vulkan_err| mapRasterError(vulkan_err, error.RenderFailed),
    };
}

pub fn vulkanCompare(compare: contract.RenderCompare) driver_mod.VkCompareOp {
    return switch (compare) {
        .never => driver_mod.VK_COMPARE_OP_NEVER,
        .less => driver_mod.VK_COMPARE_OP_LESS,
        .equal => driver_mod.VK_COMPARE_OP_EQUAL,
        .less_equal => driver_mod.VK_COMPARE_OP_LESS_OR_EQUAL,
        .greater => driver_mod.VK_COMPARE_OP_GREATER,
        .not_equal => driver_mod.VK_COMPARE_OP_NOT_EQUAL,
        .greater_equal => driver_mod.VK_COMPARE_OP_GREATER_OR_EQUAL,
        .always => driver_mod.VK_COMPARE_OP_ALWAYS,
    };
}

pub fn vulkanTopology(topology: contract.RenderPrimitiveTopology) driver_mod.VkPrimitiveTopology {
    return switch (topology) {
        .triangle_list => driver_mod.VK_PRIMITIVE_TOPOLOGY_TRIANGLE_LIST,
        .triangle_strip => driver_mod.VK_PRIMITIVE_TOPOLOGY_TRIANGLE_STRIP,
        .line_list => driver_mod.VK_PRIMITIVE_TOPOLOGY_LINE_LIST,
        .line_strip => driver_mod.VK_PRIMITIVE_TOPOLOGY_LINE_STRIP,
    };
}

pub fn vertexFormat(format: contract.RenderVertexFormat) driver_mod.VkFormat {
    return switch (format) {
        .float32 => driver_mod.VK_FORMAT_R32_SFLOAT,
        .float32x2 => driver_mod.VK_FORMAT_R32G32_SFLOAT,
        .float32x3 => driver_mod.VK_FORMAT_R32G32B32_SFLOAT,
        .float32x4 => driver_mod.VK_FORMAT_R32G32B32A32_SFLOAT,
        .uint32 => driver_mod.VK_FORMAT_R32_UINT,
        .uint32x2 => driver_mod.VK_FORMAT_R32G32_UINT,
        .uint32x4 => driver_mod.VK_FORMAT_R32G32B32A32_UINT,
    };
}

pub fn vulkanFormat(format: contract.TextureFormat) contract.BackendError!driver_mod.VkFormat {
    return switch (format) {
        .rgba8_unorm => driver_mod.VK_FORMAT_R8G8B8A8_UNORM,
        .bgra8_unorm => driver_mod.VK_FORMAT_B8G8R8A8_UNORM,
        .rgba8_srgb => driver_mod.VK_FORMAT_R8G8B8A8_SRGB,
        .bgra8_srgb => driver_mod.VK_FORMAT_B8G8R8A8_SRGB,
        .depth32_float => driver_mod.VK_FORMAT_D32_SFLOAT,
        .rgba16_float => driver_mod.VK_FORMAT_R16G16B16A16_SFLOAT,
    };
}

pub fn imageUsageFromTextureUsage(usage: contract.TextureUsage) driver_mod.VkImageUsageFlags {
    var flags: driver_mod.VkImageUsageFlags = 0;
    if (usage.copy_src) flags |= driver_mod.VK_IMAGE_USAGE_TRANSFER_SRC_BIT;
    if (usage.copy_dst) flags |= driver_mod.VK_IMAGE_USAGE_TRANSFER_DST_BIT;
    if (usage.sampled) flags |= driver_mod.VK_IMAGE_USAGE_SAMPLED_BIT;
    if (usage.storage) flags |= driver_mod.VK_IMAGE_USAGE_STORAGE_BIT;
    if (usage.color_attachment) flags |= driver_mod.VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT;
    if (usage.depth_attachment) flags |= driver_mod.VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT;
    return flags;
}
