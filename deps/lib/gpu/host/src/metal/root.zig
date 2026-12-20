const gpu_abi = @import("gpu_abi");
const gpu_core = @import("gpu_core");

const common = @import("common.zig");
const framework_mode = @import("framework.zig");
const direct_mode = @import("direct.zig");

pub const ObjectSlot = common.ObjectSlot;
pub const RequiredCapabilities = common.RequiredCapabilities;
pub const resolveModeForCapabilities = common.resolveModeForCapabilities;
pub const resolveAgxDriverIdentity = common.resolveAgxDriverIdentity;
pub const env_metal_backend = common.env_metal_backend;
pub const max_objects = common.max_objects;
pub const default_max_objects = common.default_max_objects;
pub const default_agx_scratch_bytes = common.default_agx_scratch_bytes;
pub const max_agx_scratch_bytes = common.max_agx_scratch_bytes;
pub const max_agx_error_log_bytes = common.max_agx_error_log_bytes;
pub const BackendMode = common.BackendMode;
pub const parseBackendMode = common.parseBackendMode;
pub const resolveBackendMode = common.resolveBackendMode;
pub const isDirectAvailable = common.isDirectAvailable;
pub const CapacityClass = common.CapacityClass;
pub const CapacityDetail = common.CapacityDetail;
pub const Limits = common.Limits;
pub const DirectLimits = common.DirectLimits;
pub const Requirements = common.Requirements;
pub const DirectRequirements = common.DirectRequirements;
pub const DirectAgxPolicy = common.DirectAgxPolicy;
pub const DirectAgxCompilerOptions = common.DirectAgxCompilerOptions;
pub const Options = common.Options;
pub const DirectOptions = common.DirectOptions;
pub const requirements = common.requirements;
pub const directRequirements = common.directRequirements;
pub const ScrollCopy = common.ScrollCopy;
pub const DirtyRect = common.DirtyRect;
pub const PresentedCallback = common.PresentedCallback;
pub const SurfacePresentationStats = common.SurfacePresentationStats;
pub const BinaryArchiveStats = common.BinaryArchiveStats;
pub const SurfacePresentRequest = common.SurfacePresentRequest;
pub const PipelinedFrameRequest = common.PipelinedFrameRequest;
pub const PipelinedFrameResult = common.PipelinedFrameResult;
pub const stateFromHandle = common.stateFromHandle;
pub const State = common.State;
pub const sequenceRequirements = common.sequenceRequirements;
pub const staticCapabilities = common.staticCapabilities;

pub fn enumerateDevices(out: []gpu_abi.DeviceDescriptor) gpu_core.enumerate.DeviceEnumeration {
    if (comptime !common.native_available and !common.direct_mod.supported) return .{};

    const mode = resolveBackendMode(.auto);
    const direct_available = isDirectAvailable();

    if (mode == .direct) {
        const desc = direct_mode.probeDirectAgxDescriptor() orelse return .{};
        if (out.len != 0) out[0] = desc;
        return .{ .written = @min(out.len, 1), .total = 1 };
    }

    if (framework_mode.enumerateFrameworkDevices(mode, direct_available, out)) |result| {
        return result;
    }

    if (mode == .auto) {
        if (direct_mode.probeDirectAgxDescriptor()) |desc| {
            if (out.len != 0) out[0] = desc;
            return .{ .written = @min(out.len, 1), .total = 1 };
        }
    }

    return .{};
}
