const gpu_abi = @import("gpu_abi");
const records = @import("root.zig");

pub const CompileOptions = struct {
    cpu_vector_width: ?u32 = null,
};

pub const BackendTargetProfile = gpu_abi.TargetProfile;

pub const Abi = struct {
    argument_count: u32,
    static_arguments: []const gpu_abi.ScalarArgument,
    launch: ?gpu_abi.LaunchGeometry,
    compile_options: CompileOptions,
};

pub const Kernel = struct {
    work_dtype: gpu_abi.DType,
    element_count: u64,
    abi: ?Abi,
};

pub fn requiredDTypes(kernel: Kernel, lowered: records.kernel.Lowered) gpu_abi.DTypeSet {
    var dtypes: gpu_abi.DTypeSet = .{};
    for (lowered.program.params) |param| {
        switch (param) {
            .scalar => |dtype| dtypes.insert(dtype),
            .buffer => |buffer| dtypes.insert(buffer.dtype),
        }
    }
    dtypes.insert(kernel.work_dtype);
    return dtypes;
}

pub fn runtimeScalarArgumentCount(lowered: records.kernel.Lowered) u32 {
    var count: u32 = 0;
    for (lowered.program.params) |param| {
        switch (param) {
            .scalar => count += 1,
            .buffer => {},
        }
    }
    return count;
}

pub const Record = struct {
    profile: ?BackendTargetProfile,
    math_tier: gpu_abi.MathTier,
    generated_scan_schedules: ?[]const u8,
    generated_row_pipeline_schedules: ?[]const u8,
    kernels: []const Kernel,
};

pub fn validate(value: Record, parent: records.kernel.Record) !void {
    if (value.kernels.len != parent.generated.kernels.len) return error.InvalidStageRecord;
    const tier = if (value.profile) |profile| profile.math_tier else .exact;
    if (value.math_tier != tier) return error.InvalidStageRecord;
    for (value.kernels, parent.generated.kernels) |kernel, lowered| {
        if ((value.profile == null) != (kernel.abi == null)) return error.InvalidStageRecord;
        if (kernel.abi) |abi| {
            if (abi.argument_count < lowered.argument_count or
                abi.static_arguments.len != abi.argument_count - lowered.argument_count)
            {
                return error.InvalidStageRecord;
            }
        }
    }
}
