const std = @import("std");
const dtype = @import("dtype.zig");
const errors = @import("errors.zig");
const features_mod = @import("features.zig");
const format_mod = @import("format.zig");
const launch = @import("launch.zig");
const numeric = @import("numeric.zig");

const DType = dtype.DType;
const DTypeSet = dtype.DTypeSet;
const Error = errors.Error;
const Features = features_mod.Features;
const SubgroupFacts = features_mod.SubgroupFacts;
const SubgroupRequirements = features_mod.SubgroupRequirements;
const ArtifactFormat = format_mod.ArtifactFormat;
const LaunchError = launch.LaunchError;
const LaunchGeometry = launch.LaunchGeometry;
const ThreadgroupFacts = launch.ThreadgroupFacts;
const MathTier = numeric.MathTier;

const target_file = @This();

pub const BackendKind = enum(u8) {
    cuda = 0,
    vulkan = 1,
    metal = 2,
    external = 3,
    webgpu = 4,
    cpu = 5,
    wasm = 6,
};

pub const default_cuda_sm: u8 = 89;

pub const MetalGpuFamily = enum(u8) {
    unknown = 0,
    g13 = 13,
    g14 = 14,
    g15 = 15,
    g16x = 16,
};

pub const default_metal_family: MetalGpuFamily = .g16x;

pub fn supportsNativeCudaCubin(cuda_sm: u8) bool {
    return switch (cuda_sm) {
        80, 86, 89, 90, 100, 120 => true,
        else => false,
    };
}

pub fn defaultCudaArtifactFormat(cuda_sm: u8) ArtifactFormat {
    return if (supportsNativeCudaCubin(cuda_sm)) .cuda_cubin else .cuda_ptx;
}

pub fn supportsNativeMetalAgx(family: MetalGpuFamily) bool {
    return family == .g16x;
}

pub fn defaultMetalArtifactFormat(family: MetalGpuFamily) ArtifactFormat {
    return if (supportsNativeMetalAgx(family)) .metal_agx else .metal_msl;
}

pub fn defaultArtifactFormatForTargets(
    kind: BackendKind,
    cuda_sm: u8,
    metal_family: MetalGpuFamily,
) ?ArtifactFormat {
    return switch (kind) {
        .cuda => defaultCudaArtifactFormat(cuda_sm),
        .vulkan => .vulkan_spirv,
        .metal => defaultMetalArtifactFormat(metal_family),
        .webgpu => .webgpu_wgsl,
        .cpu => .cpu_object,
        .wasm => .webassembly_module,
        .external => null,
    };
}

pub fn defaultArtifactFormatForTarget(kind: BackendKind, cuda_sm: u8) ?ArtifactFormat {
    return defaultArtifactFormatForTargets(kind, cuda_sm, default_metal_family);
}

pub fn defaultArtifactFormat(kind: BackendKind) ?ArtifactFormat {
    return defaultArtifactFormatForTargets(kind, default_cuda_sm, default_metal_family);
}

pub fn backendKindForArtifactFormat(format: ArtifactFormat) BackendKind {
    return switch (format) {
        .cuda_ptx, .cuda_cubin => .cuda,
        .vulkan_spirv => .vulkan,
        .metal_msl, .metal_metallib, .metal_agx => .metal,
        .webgpu_wgsl => .webgpu,
        .cpu_machine_code, .cpu_object => .cpu,
        .webassembly_module => .wasm,
        .external => .external,
    };
}

pub fn validateLaunchGeometry(
    threadgroup: ThreadgroupFacts,
    target_features: Features,
    geometry: LaunchGeometry,
) LaunchError!void {
    if (geometry.grid[0] == 0 or geometry.grid[1] == 0 or geometry.grid[2] == 0) {
        return error.LaunchArgumentMismatch;
    }
    if (geometry.threadgroup[0] == 0 or geometry.threadgroup[1] == 0 or geometry.threadgroup[2] == 0) {
        return error.LaunchArgumentMismatch;
    }

    const xy = std.math.mul(u64, geometry.threadgroup[0], geometry.threadgroup[1]) catch
        return error.CapabilityMismatch;
    const total_threads = std.math.mul(u64, xy, geometry.threadgroup[2]) catch
        return error.CapabilityMismatch;
    if (total_threads > threadgroup.max_threads) return error.CapabilityMismatch;

    for (geometry.threadgroup, threadgroup.max_threads_per_dim) |requested, limit| {
        if (requested > limit) return error.CapabilityMismatch;
    }
    for (geometry.grid, threadgroup.max_blocks) |requested, limit| {
        if (requested > limit) return error.CapabilityMismatch;
    }
    for (geometry.grid, threadgroup.max_grid_per_dim) |requested, limit| {
        if (requested > limit) return error.CapabilityMismatch;
    }
    if (geometry.dynamic_shared_memory_bytes != 0 and !target_features.dynamic_shared_memory) {
        return error.CapabilityMismatch;
    }
    if (geometry.dynamic_shared_memory_bytes > threadgroup.shared_memory_bytes) {
        return error.CapabilityMismatch;
    }
}

pub const TargetProfile = struct {
    backend_kind: BackendKind,
    artifact_format: ArtifactFormat,
    math_tier: MathTier = .exact,
    dtype_bits: u64 = 0,
    feature_bits: u64 = 0,
    subgroup: SubgroupFacts = .{},
    threadgroup: ThreadgroupFacts = .{},
    cuda_sm: u8 = default_cuda_sm,
    metal_family: MetalGpuFamily = default_metal_family,

    pub fn offline(kind: BackendKind, format: ArtifactFormat) TargetProfile {
        const default_dtypes = switch (kind) {
            .webgpu => DTypeSet.init(&.{ .i1, .i32, .u32, .f32 }),
            .wasm => DTypeSet.init(&.{ .i1, .i32, .u32, .i64, .u64, .f32, .f64 }),
            .cpu => DTypeSet.init(&.{ .i1, .i32, .u32, .i64, .u64, .f32, .f64 }),
            else => DTypeSet.init(&.{ .i1, .i32, .u32, .f16, .f32 }),
        };
        const subgroup_size: u32 = switch (kind) {
            .vulkan, .webgpu, .cpu, .wasm, .external => 0,
            .cuda, .metal => 32,
        };
        const default_features = Features{
            .atomic_i32 = kind != .webgpu and kind != .wasm and kind != .external,
            .atomic_u32 = kind != .webgpu and kind != .wasm and kind != .external,
            .atomic_u64 = kind == .cuda,
            .atomic_index = kind != .webgpu and kind != .wasm and kind != .external,
            .atomic_f32_add_device = kind == .cuda or kind == .metal,
            .atomic_f32_add_shared = kind == .cuda,
            .async_copy = kind == .metal,
            .dynamic_shared_memory = kind == .cuda,
        };
        return .{
            .backend_kind = kind,
            .artifact_format = format,
            .math_tier = .exact,
            .dtype_bits = default_dtypes.bits,
            .feature_bits = default_features.toBits(),
            .subgroup = if (subgroup_size == 0) .{} else .{
                .supported = true,
                .size_min = subgroup_size,
                .size_max = subgroup_size,
                .shuffle = true,
                .ballot = true,
                .vote = true,
                .arithmetic = true,
                .scan = kind == .cuda or kind == .metal,
            },
            .threadgroup = .{
                .max_threads = if (kind == .webgpu) 256 else 1024,
                .max_blocks = .{ 65_535, 65_535, 65_535 },
                .max_threads_per_dim = if (kind == .webgpu)
                    .{ 256, 256, 64 }
                else
                    .{ 1024, 1024, 64 },
                .max_grid_per_dim = .{ 65_535, 65_535, 65_535 },
                .shared_memory_bytes = if (kind == .cuda)
                    48 * 1024
                else if (kind == .webgpu)
                    16 * 1024
                else
                    0,
            },
            .cuda_sm = default_cuda_sm,
            .metal_family = default_metal_family,
        };
    }

    pub fn offlineDefault(kind: BackendKind) Error!TargetProfile {
        const format = defaultArtifactFormat(kind) orelse return error.UnsupportedOperation;
        return offline(kind, format);
    }

    pub fn offlineForCudaSm(cuda_sm: u8) TargetProfile {
        var profile = offline(.cuda, defaultCudaArtifactFormat(cuda_sm));
        profile.cuda_sm = cuda_sm;
        return profile;
    }

    pub fn offlineForMetalFamily(family: MetalGpuFamily) TargetProfile {
        var profile = offline(.metal, defaultMetalArtifactFormat(family));
        profile.metal_family = family;
        return profile;
    }

    pub fn dtypes(self: TargetProfile) DTypeSet {
        return .{ .bits = self.dtype_bits };
    }

    pub fn features(self: TargetProfile) Features {
        return Features.fromBits(@truncate(self.feature_bits));
    }

    pub fn supportsDType(self: TargetProfile, element_type: DType) bool {
        return self.dtypes().contains(element_type);
    }

    pub fn supportsDTypes(self: TargetProfile, required: DTypeSet) bool {
        return self.dtypes().containsAll(required);
    }

    pub fn supportsFeatures(self: TargetProfile, required: Features) bool {
        return self.features().containsAll(required);
    }

    pub fn supportsAtomicU32(self: TargetProfile) bool {
        return self.feature_bits & (Features{ .atomic_u32 = true }).toBits() != 0;
    }

    pub fn supportsSubgroup(self: TargetProfile, required: SubgroupRequirements) bool {
        return self.subgroup.satisfies(required);
    }

    pub fn mathTierSupported(self: TargetProfile) bool {
        return supportsMathTier(self.backend_kind, self.artifact_format, self.features(), self.math_tier);
    }

    pub fn supportsMathTier(
        backend_kind: BackendKind,
        artifact_format: ArtifactFormat,
        target_features: Features,
        math_tier: MathTier,
    ) bool {
        return switch (math_tier) {
            .exact => true,
            .tf32_tensor => backend_kind == .cuda and
                (artifact_format == .cuda_ptx or artifact_format == .cuda_cubin) and
                target_features.tensor_cores,
        };
    }

    pub fn validateLaunchGeometry(self: TargetProfile, geometry: LaunchGeometry) LaunchError!void {
        return target_file.validateLaunchGeometry(self.threadgroup, self.features(), geometry);
    }

    pub fn validateCompileRequirements(
        self: TargetProfile,
        requested_format: ArtifactFormat,
        required_dtypes: DTypeSet,
        required_features: Features,
        required_subgroup: SubgroupRequirements,
    ) Error!void {
        if (self.artifact_format != requested_format) return error.UnsupportedArtifactFormat;
        if (!self.mathTierSupported()) return error.CapabilityMismatch;
        if (!self.supportsDTypes(required_dtypes)) return error.CapabilityMismatch;
        if (!self.supportsFeatures(required_features)) return error.CapabilityMismatch;
        if (!self.supportsSubgroup(required_subgroup)) return error.CapabilityMismatch;
    }

    pub fn isSupportedByProfile(self: TargetProfile, available: TargetProfile) bool {
        if (self.artifact_format == .cuda_cubin and self.cuda_sm != available.cuda_sm) return false;
        if (self.artifact_format == .metal_agx and self.metal_family != available.metal_family) return false;
        return self.backend_kind == available.backend_kind and
            self.artifact_format == available.artifact_format and
            available.dtypes().containsAll(self.dtypes()) and
            (available.feature_bits & self.feature_bits) == self.feature_bits and
            supportsMathTier(
                available.backend_kind,
                available.artifact_format,
                available.features(),
                self.math_tier,
            );
    }

    pub fn eql(self: TargetProfile, other: TargetProfile) bool {
        return self.backend_kind == other.backend_kind and
            self.artifact_format == other.artifact_format and
            self.math_tier == other.math_tier and
            self.dtype_bits == other.dtype_bits and
            self.feature_bits == other.feature_bits and
            std.meta.eql(self.subgroup, other.subgroup) and
            std.meta.eql(self.threadgroup, other.threadgroup) and
            self.cuda_sm == other.cuda_sm and
            self.metal_family == other.metal_family;
    }
};
