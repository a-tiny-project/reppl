const std = @import("std");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const artifact = @import("root.zig");
const kernelization_model = @import("../preparation/kernelization/model/root.zig");
const model = @import("model/root.zig");
const target = @import("../target/root.zig");

const fingerprint_mod = artifact.fingerprint;
const plan = artifact.plan;

const ArtifactPlanOptions = model.ArtifactPlanOptions;
const BackendArtifactPlan = plan.BackendArtifactPlan;

pub const ArtifactJob = struct {
    allocator: std.mem.Allocator,
    artifact_plan: BackendArtifactPlan,

    pub fn init(
        allocator: std.mem.Allocator,
        artifact_plan: BackendArtifactPlan,
    ) !*ArtifactJob {
        const artifact_job = try allocator.create(ArtifactJob);
        errdefer allocator.destroy(artifact_job);
        artifact_job.* = .{
            .allocator = allocator,
            .artifact_plan = artifact_plan,
        };
        return artifact_job;
    }

    pub fn deinit(self: *ArtifactJob) void {
        self.artifact_plan.deinit();
        const allocator = self.allocator;
        allocator.destroy(self);
    }

    pub fn fingerprint(self: *const ArtifactJob) u64 {
        return fingerprint_mod.artifactPlan(&self.artifact_plan);
    }

    pub fn kernelCount(self: *const ArtifactJob) usize {
        return self.artifact_plan.kernelCount();
    }

    pub fn kernelSummary(
        self: *const ArtifactJob,
        kernel_index: usize,
    ) gpu.BackendError!artifact.KernelSummary {
        if (kernel_index >= self.artifact_plan.kernels.items.len) return error.InvalidArtifact;
        return try artifact.summarizePlannedKernel(self.artifact_plan.kernels.items[kernel_index]);
    }

    pub fn plannedKernelsForWork(
        self: *const ArtifactJob,
        work_item_id: usize,
    ) gpu.BackendError![]const artifact.PlannedKernel {
        const run = kernelization_model.workRun(
            artifact.PlannedKernel,
            self.artifact_plan.kernels.items,
            work_item_id,
        );
        if (run.len == 0) return error.InvalidArtifact;
        return run;
    }

    pub fn artifactPlan(self: *const ArtifactJob) *const BackendArtifactPlan {
        return &self.artifact_plan;
    }

    pub fn copyKernelSummaries(
        self: *const ArtifactJob,
        result_allocator: std.mem.Allocator,
    ) gpu.BackendError!artifact.KernelSummaries {
        const items = result_allocator.alloc(
            artifact.KernelSummary,
            self.artifact_plan.kernels.items.len,
        ) catch return error.OutOfMemory;
        var copied: usize = 0;
        errdefer {
            for (items[0..copied]) |summary| {
                result_allocator.free(summary.entry_name);
            }
            result_allocator.free(items);
        }

        for (items, self.artifact_plan.kernels.items) |*item, kernel| {
            item.* = try artifact.copyKernelSummary(
                result_allocator,
                try artifact.summarizePlannedKernel(kernel),
            );
            copied += 1;
        }

        return .{
            .allocator = result_allocator,
            .items = items,
        };
    }

    pub fn copyArtifactPlan(
        self: *const ArtifactJob,
        allocator: std.mem.Allocator,
    ) gpu.BackendError!BackendArtifactPlan {
        return try self.artifact_plan.copy(allocator);
    }
};

pub fn createArtifactJobFromTargetJob(
    allocator: std.mem.Allocator,
    profile: gpu_abi.TargetProfile,
    target_module: *target.TargetJob,
    options: ArtifactPlanOptions,
) !*ArtifactJob {
    var artifact_plan = try plan.createBackendArtifactPlanFromTargetJob(
        allocator,
        profile,
        target_module,
        options,
    );
    var plan_owned = true;
    errdefer if (plan_owned) artifact_plan.deinit();

    const artifact_job = try ArtifactJob.init(
        allocator,
        artifact_plan,
    );
    plan_owned = false;
    return artifact_job;
}
