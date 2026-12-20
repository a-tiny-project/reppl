const std = @import("std");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const artifact_model = @import("root.zig");
const preparation = @import("../../preparation/root.zig");
const control = preparation.control;
const kernelization = preparation.kernelization;
const ElementCountArgument = artifact_model.ElementCountArgument;
const KernelCallLaunch = artifact_model.KernelCallLaunch;

pub const CompilePlan = struct {
    body: ?gpu_abi.body.CompilationResources = null,
    entry_name: []const u8,
    entry_name_owned: ?[]u8 = null,
    argument_count: u32 = 0,
    payload: gpu.CompilePayload = .none,
    launch: CompileLaunchPlan = .generic,
    lowered_kernel: ?*const kernelization.LoweredKernel = null,
    required_dtypes: gpu_abi.DTypeSet = .{},
    required_features: gpu_abi.Features = .{},
    required_subgroup: gpu_abi.SubgroupRequirements = .{},
    push_constants: gpu_abi.PushConstants = .{},
    shape_family_fingerprint: ?u64 = null,
    element_count_argument: ?ElementCountArgument = null,
    runtime_scalar_argument_count: u32 = 0,
    control_arguments: []const control.Argument = &.{},
    runtime_scalar_defaults: []gpu_abi.ScalarArgument = &.{},
    static_arguments: []gpu_abi.ScalarArgument = &.{},
    host_loop_element_count: ?u64 = null,

    pub fn scalarArgumentCount(self: CompilePlan) gpu.BackendError!u32 {
        const static_count = std.math.cast(u32, self.static_arguments.len) orelse
            return error.InvalidArtifact;
        const dynamic_count = std.math.add(
            u32,
            self.runtime_scalar_argument_count,
            @intFromBool(self.element_count_argument == .scalar_u32),
        ) catch return error.InvalidArtifact;
        return std.math.add(u32, dynamic_count, static_count) catch error.InvalidArtifact;
    }

    pub fn deinit(self: *CompilePlan, allocator: std.mem.Allocator) void {
        if (self.entry_name_owned) |entry_name| allocator.free(entry_name);
        if (self.runtime_scalar_defaults.len != 0) allocator.free(self.runtime_scalar_defaults);
        if (self.static_arguments.len != 0) allocator.free(self.static_arguments);
        deinitCompilePayload(allocator, self.payload);
        self.* = undefined;
    }
};

pub const CompileLaunchPlan = union(enum) {
    generic,
    dot_general: DotGeneralLaunchPlan,
    reduction: ReductionLaunchPlan,
    kernel_call: KernelCallLaunch,
};

pub const PlannedKernelCompilePayload = enum {
    none,
    bytes,
    words_u32,
    text,
};

pub const PlannedKernelCompileLaunch = enum {
    authored,
    generic,
    dot_general,
    reduction,
    kernel_call,
};

pub const PlannedKernelCompileContract = struct {
    body: ?gpu_abi.body.CompilationResources = null,
    source: PlannedKernelSource,
    launch: PlannedKernelCompileLaunch,
    format: gpu_abi.ArtifactFormat,
    entry_name: []u8,
    argument_count: u32,
    required_dtypes: gpu_abi.DTypeSet,
    required_features: gpu_abi.Features = .{},
    required_subgroup: gpu_abi.SubgroupRequirements = .{},
    shape_family_fingerprint: ?u64 = null,
    payload: PlannedKernelCompilePayload,
    payload_byte_count: usize,

    pub fn init(
        allocator: std.mem.Allocator,
        source: PlannedKernelSource,
        launch: PlannedKernelCompileLaunch,
        format: gpu_abi.ArtifactFormat,
        entry_name: []const u8,
        argument_count: u32,
        required_dtypes: gpu_abi.DTypeSet,
        required_features: gpu_abi.Features,
        required_subgroup: gpu_abi.SubgroupRequirements,
        shape_family_fingerprint: ?u64,
        payload: gpu.CompilePayload,
    ) !PlannedKernelCompileContract {
        return .{
            .source = source,
            .launch = launch,
            .format = format,
            .entry_name = try allocator.dupe(u8, entry_name),
            .argument_count = argument_count,
            .required_dtypes = required_dtypes,
            .required_features = required_features,
            .required_subgroup = required_subgroup,
            .shape_family_fingerprint = shape_family_fingerprint,
            .payload = compilePayloadKind(payload),
            .payload_byte_count = try compilePayloadByteCount(payload),
        };
    }

    pub fn deinit(self: *PlannedKernelCompileContract, allocator: std.mem.Allocator) void {
        allocator.free(self.entry_name);
        self.* = undefined;
    }

    pub fn copy(
        self: PlannedKernelCompileContract,
        allocator: std.mem.Allocator,
    ) gpu.BackendError!PlannedKernelCompileContract {
        return .{
            .body = self.body,
            .source = self.source,
            .launch = self.launch,
            .format = self.format,
            .entry_name = allocator.dupe(u8, self.entry_name) catch return error.OutOfMemory,
            .argument_count = self.argument_count,
            .required_dtypes = self.required_dtypes,
            .required_features = self.required_features,
            .required_subgroup = self.required_subgroup,
            .shape_family_fingerprint = self.shape_family_fingerprint,
            .payload = self.payload,
            .payload_byte_count = self.payload_byte_count,
        };
    }
};

pub const DotGeneralLaunchPlan = struct {
    input_dtype: gpu_abi.DType,
    output_dtype: gpu_abi.DType,
    m: u32,
    n: u32,
    k: u32,
    batch: u32 = 1,
};

pub const ReductionLaunchPlan = struct {
    kind: LaunchReductionKind,
    input_dtype: gpu_abi.DType,
    output_dtype: gpu_abi.DType,
    input_rank: u8,
    axis: u8,
    input_element_count: u32,
    output_element_count: u32,
    reduction_extent: u32,
};

pub const PlannedKernelSource = enum {
    tensor,
    kernel_call,
    choir_kernel,
};

pub const LaunchReductionKind = enum {
    none,
    sum,
    max,
    min,
    prod,
};

fn compilePayloadKind(payload: gpu.CompilePayload) PlannedKernelCompilePayload {
    return switch (payload) {
        .none => .none,
        .bytes => .bytes,
        .words_u32 => .words_u32,
        .text => .text,
    };
}

fn compilePayloadByteCount(payload: gpu.CompilePayload) gpu.BackendError!usize {
    return switch (payload) {
        .none => 0,
        .bytes => |bytes| bytes.len,
        .words_u32 => |words| std.math.mul(usize, words.len, @sizeOf(
            u32,
        )) catch return error.CapabilityMismatch,
        .text => |text| text.len,
    };
}

pub fn deinitCompilePayload(allocator: std.mem.Allocator, payload: gpu.CompilePayload) void {
    switch (payload) {
        .bytes => |bytes| allocator.free(@constCast(bytes)),
        .words_u32 => |words| allocator.free(@constCast(words)),
        .text => |text| allocator.free(@constCast(text)),
        .none => {},
    }
}
