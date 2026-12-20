const std = @import("std");
const choir = @import("choir");
const stage_owner = @import("stage.zig");
const run = @import("run.zig");
const target = @import("target.zig");
const accy_choir = @import("accy_choir");
const records = accy_choir.record;
const Stage = accy_choir.publication.Stage;
const Options = run.BackendPreparationRunOptions;
const library = @import("../kernel/library/root.zig");
const materialization = @import("accy_choir").record.materialization;
const schedule_policy = @import("policy.zig");

pub const identity = choir.work.Version{
    .name = "accy-stage-recipe",
    .version = 18,
};

pub const Policy = struct {
    max_threads: usize = 1,
    worker_allocator: ?void = null,
    verification: choir.ir.VerifyOptions = choir.ir.verify.default_options,
};

pub const policy = Policy{};

pub fn runOptions() choir.passes.PassManagerRunOptions {
    return .{ .max_threads = policy.max_threads, .worker_allocator = null };
}

pub fn pipelineName(comptime stage: Stage) []const u8 {
    return @field(stage_owner, @tagName(stage) ++ "_pipeline_name");
}

pub fn pipeline(comptime stage: Stage) []const choir.work.Version {
    const declarations = comptime stages(stage);
    const identities = comptime blk: {
        var result: [declarations.len]choir.work.Version = undefined;
        for (declarations, 0..) |entry, index| {
            result[index] = if (entry.pass.work_contract) |contract|
                contract.identity
            else
                .{ .name = entry.name, .version = 1 };
        }
        break :blk result;
    };
    return &identities;
}

fn stages(comptime stage: Stage) []const stage_owner.BackendPreparationStage {
    return switch (stage) {
        .semantic => &.{},
        .contract => &stage_owner.contract_stages,
        .tensor => &stage_owner.tensor_stages,
        .dispatch => &stage_owner.dispatch_stages,
        .memory => &stage_owner.memory_stages,
        .kernel => &stage_owner.kernel_stages,
        .target => &stage_owner.target_stages,
    };
}

pub fn configure(
    manager: *choir.passes.PassManager,
    comptime stage: Stage,
    options: *const Options,
) !void {
    manager.enableVerifierWithOptions(policy.verification);
    switch (stage) {
        .semantic => {},
        .contract => try stage_owner.addContractPipeline(manager),
        .tensor => try stage_owner.addTensorPipelineWithOptions(manager, &options.tensor),
        .dispatch => try stage_owner.addDispatchPipeline(manager),
        .memory => try stage_owner.addMemoryPipeline(manager),
        .kernel => try stage_owner.addKernelPipeline(manager),
        .target => try stage_owner.addTargetPipeline(manager),
    }
}

pub fn applyTargetProfile(root: *choir.ir.Operation, options: Options) !void {
    if (options.target_profile) |profile| try target.setBackendTargetProfile(root.context, root, profile);
    if (options.numerical_profile) |numerical| {
        try target.setNumericalProfile(root.context, root, numerical);
    }
    if (options.partition_fingerprint) |partition| {
        try target.setPartitionFingerprint(root.context, root, partition);
    }
}

pub fn applyTargetOptions(
    allocator: std.mem.Allocator,
    root: *choir.ir.Operation,
    options: Options,
) !void {
    try applyTargetProfile(root, options);
    if (options.generated_scan_schedules.len != 0) {
        try target.setGeneratedScanSchedules(
            allocator,
            root.context,
            root,
            options.generated_scan_schedules,
        );
    }
    if (options.generated_row_pipeline_schedules.len != 0) {
        try target.setGeneratedRowPipelineSchedules(
            allocator,
            root.context,
            root,
            options.generated_row_pipeline_schedules,
        );
    }
}

const Einsum = struct {
    strategy: accy_choir.einsum.Strategy,
    exact_state_limit: usize,
    beam_width: usize,
    auto_beam_width: usize,
    kernel_library: @import("library.zig").KernelLibraryLowering,
    schedules: schedule_policy.SchedulePolicyTable,
    matrix_product_tuning: ?library.linalg.MatrixProductScheduleReader = null,
    family_tuning: ?library.tuning.FamilyTuningReader = null,
};

const Indexing = struct {
    kernel_library: @import("library.zig").KernelLibraryLowering,
    limits: @import("../indexing.zig").Limits,
    schedules: schedule_policy.SchedulePolicyTable,
    family_tuning: ?library.tuning.FamilyTuningReader = null,
};

const Tensor = struct {
    activation: stage_owner.ActivationLoweringOptions,
    einsum: Einsum,
    indexing: Indexing,
    loss: stage_owner.LossLoweringOptions,
};

pub const DispatchInputs = struct {
    profile: ?target.BackendTargetProfile,
    numerical_profile: target.NumericalProfile,
    partition_fingerprint: ?u64,
    materialization: materialization.Control,
};

pub const TargetInputs = struct {
    profile: ?target.BackendTargetProfile,
    numerical_profile: target.NumericalProfile,
    partition_fingerprint: ?u64,
    generated_scan_schedules: ?[]const u8,
    generated_row_pipeline_schedules: ?[]const u8,
};

fn Lowering(comptime stage: Stage) type {
    return switch (stage) {
        .tensor => Tensor,
        .dispatch => DispatchInputs,
        .kernel, .target => TargetInputs,
        else => struct {},
    };
}

pub fn Record(comptime stage: Stage) type {
    return struct { execution: Policy, options: Lowering(stage) };
}

pub fn encode(
    allocator: std.mem.Allocator,
    comptime stage: Stage,
    root: *choir.ir.Operation,
    options: Options,
) ![]u8 {
    return encodeWithTarget(allocator, stage, .{
        .profile = target.readBackendTargetProfile(root),
        .numerical_profile = target.readNumericalProfile(root) orelse .reproducible,
        .partition_fingerprint = target.readPartitionFingerprint(root),
        .generated_scan_schedules = target.readGeneratedScanSchedules(root),
        .generated_row_pipeline_schedules = target.readGeneratedRowPipelineSchedules(root),
    }, options);
}

pub fn encodeWithTarget(
    allocator: std.mem.Allocator,
    comptime stage: Stage,
    inherited: TargetInputs,
    options: Options,
) ![]u8 {
    comptime classify();
    const scan = if ((stage == .kernel or stage == .target) and
        options.generated_scan_schedules.len != 0)
        try target.encodeGeneratedScanSchedules(allocator, options.generated_scan_schedules)
    else
        null;
    defer if (scan) |bytes| allocator.free(bytes);
    const row = if ((stage == .kernel or stage == .target) and
        options.generated_row_pipeline_schedules.len != 0)
        try target.encodeGeneratedRowPipelineSchedules(
            allocator,
            options.generated_row_pipeline_schedules,
        )
    else
        null;
    defer if (row) |bytes| allocator.free(bytes);
    var cuts = try materialization.normalize(allocator, if (stage == .dispatch) options.materialized_operations else &.{});
    defer cuts.deinit(allocator);
    const source = switch (stage) {
        .tensor => options.tensor,
        .dispatch => DispatchInputs{
            .profile = options.target_profile orelse inherited.profile,
            .numerical_profile = options.numerical_profile orelse inherited.numerical_profile,
            .partition_fingerprint = options.partition_fingerprint orelse inherited.partition_fingerprint,
            .materialization = cuts.control,
        },
        .kernel, .target => TargetInputs{
            .profile = options.target_profile orelse inherited.profile,
            .numerical_profile = options.numerical_profile orelse inherited.numerical_profile,
            .partition_fingerprint = options.partition_fingerprint orelse inherited.partition_fingerprint,
            .generated_scan_schedules = scan orelse inherited.generated_scan_schedules,
            .generated_row_pipeline_schedules = row orelse
                inherited.generated_row_pipeline_schedules,
        },
        else => Lowering(stage){},
    };
    var references = records.reference.Index{ .allocator = allocator, .limit = 0 };
    defer references.deinit();
    const effective = .{ .execution = policy, .options = source };
    const bytes = try records.codec.encode(allocator, Record(stage), stage, effective, &references);
    errdefer allocator.free(bytes);
    var decoded = try records.codec.decode(allocator, Record(stage), stage, bytes);
    defer decoded.deinit();
    try records.codec.compare(decoded.value, effective, &references);
    return bytes;
}

fn classify() void {
    const fields = choir.product.revision.record.requireFields;
    fields(Policy, &.{ "max_threads", "worker_allocator", "verification" });
    fields(choir.passes.PassManagerRunOptions, &.{
        "max_threads",
        "worker_allocator",
        "pool",
        "deal",
    });
    fields(choir.ir.VerifyOptions, &.{
        "check_terminators",     "require_terminators", "recursive", "check_use_def",
        "check_local_dominance", "check_cfg",           "max_depth",
    });
    fields(Options, &.{
        "timing",                  "failure",                  "target_profile",                   "numerical_profile", "partition_fingerprint",
        "materialized_operations", "generated_scan_schedules", "generated_row_pipeline_schedules", "tensor",            "now",
    });
    records.codec.coverage(stage_owner.TensorLoweringOptions, Tensor, &.{});
    records.codec.coverage(stage_owner.EinsumLoweringOptions, Einsum, &.{});
    records.codec.coverage(stage_owner.IndexingLoweringOptions, Indexing, &.{});
    fields(stage_owner.ActivationLoweringOptions, &.{"kernel_library"});
    fields(stage_owner.LossLoweringOptions, &.{
        "kernel_library", "schedules",
    });
    fields(target.BackendTargetProfile, &.{
        "backend_kind", "artifact_format", "math_tier", "dtype_bits", "feature_bits", "subgroup", "threadgroup", "cuda_sm", "metal_family",
    });
}
