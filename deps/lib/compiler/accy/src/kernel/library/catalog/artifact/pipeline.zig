const std = @import("std");

const artifact_product = @import("../../../../artifact/model/root.zig");
const kernel = @import("../../../root.zig");
const descriptor_mod = @import("../root.zig");
const entry = @import("../../root.zig").entry;
const scan = @import("../../root.zig").scan;
const indexing = @import("../../root.zig").indexing;
const sort_mod = @import("../../root.zig").sort;

const model = @import("model.zig");

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const OwnedKernelCallPipelinePackage = model.OwnedKernelCallPipelinePackage;

pub fn createOwnedKernelCallPipelinePackage(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    descriptor: OwnedDescriptor,
    options: entry.ArtifactOptions,
) !?OwnedKernelCallPipelinePackage {
    if (descriptor.recipe) |recipe| return if (!recipe.recordsThreads(
        descriptor.descriptor.metadata.specialization.launch,
    )) null else switch (recipe) {
        .device_scan => |instance| try createDeviceScanPipelinePackage(
            allocator,
            handle,
            instance,
            options,
        ),
        .scatter => |instance| try createScatterPipelinePackage(
            allocator,
            handle,
            instance,
            options,
        ),
        .scatter_add => |instance| try createScatterAddPipelinePackage(
            allocator,
            handle,
            instance,
            options,
        ),
        .radix_sort => |sort_recipe| switch (sort_recipe.structure) {
            .radix_split => try createRadixSplitPackage(
                allocator,
                handle,
                sort_recipe.instance,
                options,
            ),
            .radix_digit => try createRadixDigitPackage(
                allocator,
                handle,
                sort_recipe.instance,
                options,
            ),
        },
        else => null,
    };
    return null;
}

fn createScatterPipelinePackage(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: indexing.Scatter,
    options: entry.ArtifactOptions,
) !?OwnedKernelCallPipelinePackage {
    var pipeline = try indexing.scatterPipeline(allocator, instance);
    errdefer pipeline.deinit();
    const stages = @import("../../../indexing.zig").setStages(try instance.geometry());
    const artifacts = try allocator.alloc(kernel.OwnedKernelCallArtifact, stages.len);
    errdefer allocator.free(artifacts);
    var initialized: usize = 0;
    errdefer for (artifacts[0..initialized]) |*artifact| artifact.deinit();
    for (stages, artifacts) |stage, *artifact| {
        artifact.* = try indexing.createScatterStageArtifact(
            allocator,
            handle,
            instance,
            stage,
            options,
        );
        initialized += 1;
    }
    initialized = 0;
    return try finishPipelinePackage(allocator, artifacts, &pipeline);
}

fn createScatterAddPipelinePackage(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: indexing.ScatterAdd,
    options: entry.ArtifactOptions,
) !?OwnedKernelCallPipelinePackage {
    const caps = try handle.queryCapabilities();
    const format = options.format orelse caps.defaultArtifactFormat(
        handle.backendKind() orelse caps.identity.backend,
    ) orelse return error.UnsupportedOperation;
    var pipeline = try indexing.scatterAddPipeline(
        allocator,
        instance,
        format,
        options.indexing_limits,
    );
    errdefer pipeline.deinit();
    const stages = @import("../../../indexing.zig").addStages(
        try instance.geometry(),
        instance.dtype,
        format,
    );
    const artifacts = try allocator.alloc(kernel.OwnedKernelCallArtifact, stages.len);
    errdefer allocator.free(artifacts);
    var initialized: usize = 0;
    errdefer for (artifacts[0..initialized]) |*artifact| artifact.deinit();
    for (stages, artifacts) |stage, *artifact| {
        artifact.* = try indexing.createScatterAddStageArtifact(
            allocator,
            handle,
            instance,
            stage,
            options,
        );
        initialized += 1;
    }
    initialized = 0;
    return try finishPipelinePackage(allocator, artifacts, &pipeline);
}

fn createDeviceScanPipelinePackage(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: scan.DeviceScan,
    options: entry.ArtifactOptions,
) !?OwnedKernelCallPipelinePackage {
    var stage_artifacts = try scan.createDeviceScanPipelineArtifacts(
        allocator,
        handle,
        instance,
        options,
    );
    var stage_artifacts_owned = true;
    errdefer if (stage_artifacts_owned) stage_artifacts.deinit();

    var pipeline = try scan.deviceScanPipeline(allocator, instance);
    errdefer pipeline.deinit();

    const artifacts = allocator.alloc(
        kernel.OwnedKernelCallArtifact,
        3,
    ) catch return error.OutOfMemory;
    errdefer allocator.free(artifacts);
    artifacts[0] = stage_artifacts.block_scan;
    artifacts[1] = stage_artifacts.sums_scan;
    artifacts[2] = stage_artifacts.add_base;
    stage_artifacts_owned = false;

    return try finishPipelinePackage(allocator, artifacts, &pipeline);
}

fn createRadixSplitPackage(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: sort_mod.RadixSplit,
    options: entry.ArtifactOptions,
) !?OwnedKernelCallPipelinePackage {
    var stage_artifacts = try sort_mod.createRadixSplitPipelineArtifacts(
        allocator,
        handle,
        instance,
        options,
    );
    var stage_artifacts_owned = true;
    errdefer if (stage_artifacts_owned) stage_artifacts.deinit();

    var pipeline = try sort_mod.radixSplitPipeline(allocator, instance);
    errdefer pipeline.deinit();

    const artifacts = allocator.alloc(
        kernel.OwnedKernelCallArtifact,
        5,
    ) catch return error.OutOfMemory;
    errdefer allocator.free(artifacts);
    artifacts[0] = stage_artifacts.flags;
    artifacts[1] = stage_artifacts.block_scan;
    artifacts[2] = stage_artifacts.sums_scan;
    artifacts[3] = stage_artifacts.add_base;
    artifacts[4] = stage_artifacts.scatter;
    stage_artifacts_owned = false;

    return try finishPipelinePackage(allocator, artifacts, &pipeline);
}

fn createRadixDigitPackage(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: sort_mod.RadixSplit,
    options: entry.ArtifactOptions,
) !?OwnedKernelCallPipelinePackage {
    var stage_artifacts = try sort_mod.createRadixDigitPipelineArtifacts(
        allocator,
        handle,
        instance,
        options,
    );
    var stage_artifacts_owned = true;
    errdefer if (stage_artifacts_owned) stage_artifacts.deinit();

    var pipeline = try sort_mod.radixDigitPipeline(allocator, instance);
    errdefer pipeline.deinit();

    const artifacts = allocator.alloc(
        kernel.OwnedKernelCallArtifact,
        5,
    ) catch return error.OutOfMemory;
    errdefer allocator.free(artifacts);
    artifacts[0] = stage_artifacts.histogram;
    artifacts[1] = stage_artifacts.block_scan;
    artifacts[2] = stage_artifacts.sums_scan;
    artifacts[3] = stage_artifacts.add_base;
    artifacts[4] = stage_artifacts.rank_scatter;
    stage_artifacts_owned = false;

    return try finishPipelinePackage(allocator, artifacts, &pipeline);
}

fn finishPipelinePackage(
    allocator: std.mem.Allocator,
    artifacts: []kernel.OwnedKernelCallArtifact,
    pipeline: *artifact_product.OwnedKernelCallPipeline,
) !?OwnedKernelCallPipelinePackage {
    errdefer for (artifacts) |*artifact| artifact.deinit();

    const entries = allocator.alloc(
        artifact_product.KernelCallArtifact,
        artifacts.len,
    ) catch return error.OutOfMemory;
    errdefer allocator.free(entries);
    for (artifacts, entries) |*owned_artifact, *registry_entry| {
        registry_entry.* = owned_artifact.entry();
    }

    const index = try artifact_product.buildKernelCallRegistryIndex(allocator, entries);
    errdefer artifact_product.deinitKernelCallRegistryIndex(allocator, index);

    const registry_view = artifact_product.KernelCallRegistry{ .entries = entries, .index = index };
    try pipeline.value.validate(registry_view, entries[0].format);

    return .{
        .allocator = allocator,
        .artifacts = artifacts,
        .entries = entries,
        .index = index,
        .pipeline = pipeline.*,
    };
}
