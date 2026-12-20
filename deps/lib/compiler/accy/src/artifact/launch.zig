const std = @import("std");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const artifact_model = @import("model/root.zig");
const preparation = @import("../preparation/root.zig");
const kernelization = preparation.kernelization;
const schedule_planning = preparation.schedule;
const KernelCallDerivedLaunch = artifact_model.KernelCallDerivedLaunch;
const KernelCallLaunch = artifact_model.KernelCallLaunch;
const validateThreadgroup = artifact_model.validateThreadgroup;

const CompilePlan = artifact_model.compile.CompilePlan;
const DotGeneralLaunchPlan = artifact_model.compile.DotGeneralLaunchPlan;
const ReductionLaunchPlan = artifact_model.compile.ReductionLaunchPlan;
const LaunchReductionKind = artifact_model.compile.LaunchReductionKind;

pub const LaunchResourceClass = enum {
    unknown,
    memory_bound,
    balanced,
    compute_weighted,
};

pub const LaunchTileKind = enum {
    none,
    dot_general,
    reduction,
    elementwise_rank2,
};

pub const LaunchTilePlan = struct {
    kind: LaunchTileKind = .none,
    m: u32 = 0,
    n: u32 = 0,
    k: u32 = 0,
    batch: u32 = 1,
    input_dtype: ?gpu_abi.DType = null,
    output_dtype: ?gpu_abi.DType = null,
    input_tile_bytes: u32 = 0,
    output_tile_bytes: u32 = 0,
    scratch_memory_bytes: u32 = 0,
    reduction_kind: LaunchReductionKind = .none,
    reduction_rank: u32 = 0,
    reduction_axis: u32 = 0,
    reduction_extent: u32 = 0,

    pub fn active(self: LaunchTilePlan) bool {
        return self.kind != .none;
    }
};

pub const max_launch_resource_candidates = 8;

pub const LaunchResourceCandidate = struct {
    geometry: gpu_abi.LaunchGeometry = .{},
    score: u32 = std.math.maxInt(u32),
    estimated_static_bytes_per_threadgroup: u64 = 0,
    estimated_element_ops_per_threadgroup: u64 = 0,
    tile: LaunchTilePlan = .{},
};

pub const LaunchResourcePlan = struct {
    format: gpu_abi.ArtifactFormat,
    element_count: u64,
    geometry: gpu_abi.LaunchGeometry,
    subgroup_size: ?u32 = null,
    subgroup_aligned: bool = false,
    fixed_threadgroup: bool = false,
    resource_class: LaunchResourceClass = .unknown,
    element_ops_per_kib: u64 = 0,
    estimated_static_bytes_per_threadgroup: u64 = 0,
    estimated_element_ops_per_threadgroup: u64 = 0,
    static_bytes_complete: bool = false,
    tile: LaunchTilePlan = .{},
    candidate_count: usize = 0,
    candidates: [max_launch_resource_candidates]LaunchResourceCandidate = @as(
        [max_launch_resource_candidates]LaunchResourceCandidate,
        @splat(.{}),
    ),

    pub fn selectedCandidate(self: LaunchResourcePlan) ?LaunchResourceCandidate {
        if (self.candidate_count == 0) return null;
        return self.candidates[0];
    }
};

pub fn createLaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
) gpu.BackendError!LaunchResourcePlan {
    const subgroup_size = subgroupSizeFor(profile);
    const fixed_threadgroup = fixedThreadgroupSizeFor(format);
    const resource_class = classifyLaunchResources(resources);
    const candidates = if (fixed_threadgroup) |fixed|
        try fixedLaunchResourceCandidates(profile, format, resources, resource_class, fixed)
    else
        try dynamicLaunchResourceCandidates(profile, format, resources, resource_class, subgroup_size);
    if (candidates.count == 0) return error.CapabilityMismatch;
    const selected = candidates.items[0];
    const plan = LaunchResourcePlan{
        .format = format,
        .element_count = resources.element_count,
        .geometry = selected.geometry,
        .subgroup_size = subgroup_size,
        .subgroup_aligned = if (subgroup_size) |size| blk: {
            const thread_count = try threadgroupThreadCount(selected.geometry);
            break :blk thread_count >= size and thread_count % size == 0;
        } else false,
        .fixed_threadgroup = fixed_threadgroup != null,
        .resource_class = resource_class,
        .element_ops_per_kib = resources.elementOpsPerKiB(),
        .estimated_static_bytes_per_threadgroup = selected.estimated_static_bytes_per_threadgroup,
        .estimated_element_ops_per_threadgroup = selected.estimated_element_ops_per_threadgroup,
        .static_bytes_complete = resources.static_bytes_complete,
        .candidate_count = candidates.count,
        .candidates = candidates.items,
    };
    try profile.validateLaunchGeometry(plan.geometry);
    return plan;
}

pub fn createLaunchResourcePlanForWork(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    work: schedule_planning.ScheduleWorkItem,
    compile_plan: CompilePlan,
) gpu.BackendError!LaunchResourcePlan {
    const plan = switch (compile_plan.launch) {
        .dot_general => |dot| blk: {
            var resources = work.resources;
            if (compile_plan.host_loop_element_count) |count| resources.element_count = count;
            break :blk try createDotGeneralLaunchResourcePlan(
                profile,
                format,
                resources,
                dot,
                loweredKernelBody(compile_plan),
            );
        },
        .reduction => |reduction| blk: {
            var resources = work.resources;
            resources.element_count = work.element_count;
            break :blk try createReductionLaunchResourcePlan(
                profile,
                format,
                resources,
                reduction,
                loweredKernelBody(compile_plan),
            );
        },
        .kernel_call => |kernel_call| return createKernelCallLaunchResourcePlan(
            profile,
            format,
            work.resources,
            kernel_call,
        ),
        .generic => blk: {
            switch (loweredKernelBody(compile_plan)) {
                .row_pipeline => |pipeline| break :blk try createFixedLaunchResourcePlan(
                    profile,
                    format,
                    work.resources,
                    .{
                        .grid = .{ pipeline.rows, 1, 1 },
                        .threadgroup = .{ pipeline.threads, 1, 1 },
                    },
                ),
                .flash_attention => |flash| break :blk try createFixedLaunchResourcePlan(
                    profile,
                    format,
                    work.resources,
                    .{
                        .grid = .{ flash.seq / flash.br, 1, 1 },
                        .threadgroup = .{ flash.threads_x, flash.threads_y, 1 },
                    },
                ),
                .scan => |scan_plan| break :blk try createFixedLaunchResourcePlan(
                    profile,
                    format,
                    work.resources,
                    .{
                        .grid = .{ scan_plan.blocks, 1, 1 },
                        .threadgroup = .{ scan_plan.threads, 1, 1 },
                    },
                ),
                .elementwise_rank2 => |rank2| {
                    break :blk try createElementwiseRank2LaunchResourcePlan(
                        profile,
                        format,
                        work.resources,
                        rank2,
                    );
                },
                .elementwise_vector => |vector_plan| {
                    var resources = work.resources;
                    resources.element_count = vector_plan.quads;
                    break :blk try createLaunchResourcePlan(profile, format, resources);
                },
                else => {},
            }
            if (fixedThreadgroupSizeFor(format) != null) {
                if (compile_plan.lowered_kernel) |lowered| {
                    if (lowered.launchGeometry()) |geometry| {
                        break :blk try createFixedLaunchResourcePlan(
                            profile,
                            format,
                            work.resources,
                            geometry,
                        );
                    }
                }
            }
            break :blk try createLaunchResourcePlan(profile, format, work.resources);
        },
    };
    return attachGeneratedDynamicSharedMemory(profile, plan, compile_plan);
}

fn createKernelCallLaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    launch: KernelCallLaunch,
) gpu.BackendError!LaunchResourcePlan {
    return switch (launch) {
        .derived => |derived| blk: {
            try validateKernelCallDerivedLaunch(derived);
            break :blk createFixedLaunchResourcePlan(profile, format, resources, .{
                .threadgroup = derived.threadgroup,
                .dynamic_shared_memory_bytes = derived.dynamic_shared_memory_bytes,
            });
        },
        .fixed => |geometry| createFixedLaunchResourcePlan(profile, format, resources, geometry),
    };
}

fn createFixedLaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    geometry: gpu_abi.LaunchGeometry,
) gpu.BackendError!LaunchResourcePlan {
    try profile.validateLaunchGeometry(geometry);
    const thread_count = try threadgroupThreadCount(geometry);
    const subgroup_size = subgroupSizeFor(profile);
    const resource_class = classifyLaunchResources(resources);
    const candidate = LaunchResourceCandidate{
        .geometry = geometry,
        .score = 0,
        .estimated_static_bytes_per_threadgroup = scaleResourceToThreadgroup(
            resources.static_total_bytes,
            resources.element_count,
            thread_count,
        ),
        .estimated_element_ops_per_threadgroup = scaleResourceToThreadgroup(
            resources.estimated_element_ops,
            resources.element_count,
            thread_count,
        ),
    };
    var candidates = @as([max_launch_resource_candidates]LaunchResourceCandidate, @splat(.{}));
    candidates[0] = candidate;
    return .{
        .format = format,
        .element_count = resources.element_count,
        .geometry = geometry,
        .subgroup_size = subgroup_size,
        .subgroup_aligned = if (subgroup_size) |size|
            thread_count >= size and thread_count % size == 0
        else
            false,
        .fixed_threadgroup = true,
        .resource_class = resource_class,
        .element_ops_per_kib = resources.elementOpsPerKiB(),
        .estimated_static_bytes_per_threadgroup = candidate.estimated_static_bytes_per_threadgroup,
        .estimated_element_ops_per_threadgroup = candidate.estimated_element_ops_per_threadgroup,
        .static_bytes_complete = resources.static_bytes_complete,
        .candidate_count = 1,
        .candidates = candidates,
    };
}

fn loweredKernelBody(compile_plan: CompilePlan) kernelization.LoweredKernelBody {
    const lowered = compile_plan.lowered_kernel orelse return .generic;
    return lowered.body;
}

pub fn attachGeneratedDynamicSharedMemory(
    profile: gpu_abi.TargetProfile,
    plan_value: LaunchResourcePlan,
    compile_plan: CompilePlan,
) gpu.BackendError!LaunchResourcePlan {
    const bytes = generatedDynamicSharedMemoryBytes(compile_plan);
    if (bytes == 0) return plan_value;

    var plan = plan_value;
    plan.geometry.dynamic_shared_memory_bytes = bytes;
    try profile.validateLaunchGeometry(plan.geometry);
    var candidate_index: usize = 0;
    while (candidate_index < plan.candidate_count) : (candidate_index += 1) {
        plan.candidates[candidate_index].geometry.dynamic_shared_memory_bytes = bytes;
        try profile.validateLaunchGeometry(plan.candidates[candidate_index].geometry);
    }
    return plan;
}

fn generatedDynamicSharedMemoryBytes(compile_plan: CompilePlan) u32 {
    const lowered = compile_plan.lowered_kernel orelse return 0;
    return lowered.dynamic_shared_memory_bytes;
}

pub fn createElementwiseRank2LaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    rank2: kernelization.product.ElementwiseRank2Plan,
) gpu.BackendError!LaunchResourcePlan {
    const default_geometry = gpu_abi.LaunchGeometry{
        .grid = .{
            try gridSizeFor(rank2.cols, rank2.threads_x),
            try gridSizeFor(rank2.rows, rank2.threads_y),
            1,
        },
        .threadgroup = .{ rank2.threads_x, rank2.threads_y, 1 },
    };
    if (fixedThreadgroupSizeFor(format) != null) {
        var plan = try createFixedLaunchResourcePlan(profile, format, resources, default_geometry);
        plan.tile = elementwiseRank2TilePlan(rank2);
        plan.candidates[0].tile = plan.tile;
        return plan;
    }

    const resource_class = classifyLaunchResources(resources);
    const subgroup_size = subgroupSizeFor(profile);
    const target_thread_count = try threadgroupThreadCount(default_geometry);
    var candidates = LaunchCandidateBuffer{};
    try appendElementwiseRank2LaunchCandidate(
        &candidates,
        profile,
        resources,
        rank2,
        rank2.threads_x,
        rank2.threads_y,
        target_thread_count,
    );
    for (elementwise_rank2_launch_shapes) |shape| {
        try appendElementwiseRank2LaunchCandidate(
            &candidates,
            profile,
            resources,
            rank2,
            shape.x,
            shape.y,
            target_thread_count,
        );
    }
    if (candidates.count == 0) return error.CapabilityMismatch;

    const selected = candidates.items[0];
    return .{
        .format = format,
        .element_count = resources.element_count,
        .geometry = selected.geometry,
        .subgroup_size = subgroup_size,
        .subgroup_aligned = if (subgroup_size) |size| blk: {
            const thread_count = try threadgroupThreadCount(selected.geometry);
            break :blk thread_count >= size and thread_count % size == 0;
        } else false,
        .fixed_threadgroup = false,
        .resource_class = resource_class,
        .element_ops_per_kib = resources.elementOpsPerKiB(),
        .estimated_static_bytes_per_threadgroup = selected.estimated_static_bytes_per_threadgroup,
        .estimated_element_ops_per_threadgroup = selected.estimated_element_ops_per_threadgroup,
        .static_bytes_complete = resources.static_bytes_complete,
        .tile = selected.tile,
        .candidate_count = candidates.count,
        .candidates = candidates.items,
    };
}

const ElementwiseRank2LaunchShape = struct {
    x: u32,
    y: u32,
};

const elementwise_rank2_launch_shapes = [_]ElementwiseRank2LaunchShape{
    .{ .x = 16, .y = 16 },
    .{ .x = 8, .y = 32 },
    .{ .x = 64, .y = 4 },
    .{ .x = 128, .y = 2 },
    .{ .x = 256, .y = 1 },
    .{ .x = 32, .y = 4 },
    .{ .x = 16, .y = 8 },
};

fn appendElementwiseRank2LaunchCandidate(
    candidates: *LaunchCandidateBuffer,
    profile: gpu_abi.TargetProfile,
    resources: schedule_planning.ScheduleResourceEstimate,
    rank2: kernelization.product.ElementwiseRank2Plan,
    threads_x: u32,
    threads_y: u32,
    target_thread_count: u32,
) gpu.BackendError!void {
    if (candidates.count >= max_launch_resource_candidates) return;
    if (threads_x == 0 or threads_y == 0) return;
    const geometry = gpu_abi.LaunchGeometry{
        .grid = .{
            try gridSizeFor(rank2.cols, threads_x),
            try gridSizeFor(rank2.rows, threads_y),
            1,
        },
        .threadgroup = .{ threads_x, threads_y, 1 },
    };
    profile.validateLaunchGeometry(geometry) catch |err| switch (err) {
        error.CapabilityMismatch => return,
        else => return err,
    };
    for (candidates.items[0..candidates.count]) |existing| {
        if (sameLaunchGeometry(existing.geometry, geometry)) return;
    }
    const thread_count = try threadgroupThreadCount(geometry);
    candidates.items[candidates.count] = .{
        .geometry = geometry,
        .score = candidateScore(thread_count, target_thread_count),
        .estimated_static_bytes_per_threadgroup = scaleResourceToThreadgroup(
            resources.static_total_bytes,
            resources.element_count,
            thread_count,
        ),
        .estimated_element_ops_per_threadgroup = scaleResourceToThreadgroup(
            resources.estimated_element_ops,
            resources.element_count,
            thread_count,
        ),
        .tile = elementwiseRank2TilePlan(rank2),
    };
    candidates.count += 1;
}

fn elementwiseRank2TilePlan(rank2: kernelization.product.ElementwiseRank2Plan) LaunchTilePlan {
    return .{
        .kind = .elementwise_rank2,
        .m = rank2.rows,
        .n = rank2.cols,
    };
}

fn createDotGeneralLaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    dot: DotGeneralLaunchPlan,
    body: kernelization.LoweredKernelBody,
) gpu.BackendError!LaunchResourcePlan {
    if (format.usesHostLoopLaunch()) {
        return createDotGeneralHostLoopLaunchResourcePlan(profile, format, resources, dot);
    }
    switch (body) {
        .dot_block_tile => |block_tile| return createDotGeneralBlockTileLaunchResourcePlan(
            profile,
            format,
            resources,
            dot,
            block_tile,
        ),
        .dot_mma_tile => |mma_tile| return createDotGeneralMmaTileLaunchResourcePlan(
            profile,
            format,
            resources,
            dot,
            mma_tile,
        ),
        else => {},
    }
    var candidates = LaunchCandidateBuffer{};
    for (try dotGeneralTileShapes(format), 0..) |shape, index| {
        try appendDotGeneralLaunchCandidate(
            &candidates,
            profile,
            resources,
            dot,
            shape,
            @intCast(index),
        );
    }
    if (candidates.count == 0) return error.CapabilityMismatch;
    const candidate = candidates.items[0];
    return .{
        .format = format,
        .element_count = resources.element_count,
        .geometry = candidate.geometry,
        .fixed_threadgroup = true,
        .resource_class = classifyLaunchResources(resources),
        .element_ops_per_kib = resources.elementOpsPerKiB(),
        .estimated_static_bytes_per_threadgroup = candidate.estimated_static_bytes_per_threadgroup,
        .estimated_element_ops_per_threadgroup = candidate.estimated_element_ops_per_threadgroup,
        .static_bytes_complete = resources.static_bytes_complete,
        .tile = candidate.tile,
        .candidate_count = candidates.count,
        .candidates = candidates.items,
    };
}

fn createDotGeneralHostLoopLaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    dot: DotGeneralLaunchPlan,
) gpu.BackendError!LaunchResourcePlan {
    const geometry = gpu_abi.LaunchGeometry{
        .grid = .{ try gridSizeFor(resources.element_count, 1), 1, 1 },
        .threadgroup = .{ 1, 1, 1 },
    };
    try profile.validateLaunchGeometry(geometry);
    var candidates = LaunchCandidateBuffer{};
    candidates.items[0] = .{
        .geometry = geometry,
        .score = 0,
        .estimated_static_bytes_per_threadgroup = scaleResourceToThreadgroup(
            resources.static_total_bytes,
            resources.element_count,
            1,
        ),
        .estimated_element_ops_per_threadgroup = scaleResourceToThreadgroup(
            resources.estimated_element_ops,
            resources.element_count,
            1,
        ),
        .tile = try dotGeneralTilePlan(dot, .{ .m = 1, .n = 1 }),
    };
    candidates.count = 1;
    const candidate = candidates.items[0];
    return .{
        .format = format,
        .element_count = resources.element_count,
        .geometry = candidate.geometry,
        .fixed_threadgroup = true,
        .resource_class = classifyLaunchResources(resources),
        .element_ops_per_kib = resources.elementOpsPerKiB(),
        .estimated_static_bytes_per_threadgroup = candidate.estimated_static_bytes_per_threadgroup,
        .estimated_element_ops_per_threadgroup = candidate.estimated_element_ops_per_threadgroup,
        .static_bytes_complete = resources.static_bytes_complete,
        .tile = candidate.tile,
        .candidate_count = candidates.count,
        .candidates = candidates.items,
    };
}

fn createDotGeneralBlockTileLaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    dot: DotGeneralLaunchPlan,
    block_tile: kernelization.DotGeneralBlockTile,
) gpu.BackendError!LaunchResourcePlan {
    const geometry = gpu_abi.LaunchGeometry{
        .grid = .{
            try gridSizeFor(dot.n, block_tile.bn),
            try gridSizeFor(dot.m, block_tile.bm),
            dot.batch * block_tile.splits,
        },
        .threadgroup = .{ block_tile.threadsX(), block_tile.threadsY(), 1 },
    };
    try profile.validateLaunchGeometry(geometry);
    const thread_count = try threadgroupThreadCount(geometry);
    var candidates = LaunchCandidateBuffer{};
    candidates.items[0] = .{
        .geometry = geometry,
        .score = 0,
        .estimated_static_bytes_per_threadgroup = scaleResourceToThreadgroup(
            resources.static_total_bytes,
            resources.element_count,
            thread_count,
        ),
        .estimated_element_ops_per_threadgroup = scaleResourceToThreadgroup(
            resources.estimated_element_ops,
            resources.element_count,
            thread_count,
        ),
        .tile = try dotGeneralTilePlan(dot, .{ .m = block_tile.bm, .n = block_tile.bn }),
    };
    candidates.count = 1;
    const candidate = candidates.items[0];
    return .{
        .format = format,
        .element_count = resources.element_count,
        .geometry = candidate.geometry,
        .fixed_threadgroup = true,
        .resource_class = classifyLaunchResources(resources),
        .element_ops_per_kib = resources.elementOpsPerKiB(),
        .estimated_static_bytes_per_threadgroup = candidate.estimated_static_bytes_per_threadgroup,
        .estimated_element_ops_per_threadgroup = candidate.estimated_element_ops_per_threadgroup,
        .static_bytes_complete = resources.static_bytes_complete,
        .tile = candidate.tile,
        .candidate_count = candidates.count,
        .candidates = candidates.items,
    };
}

fn createDotGeneralMmaTileLaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    dot: DotGeneralLaunchPlan,
    mma_tile: kernelization.DotGeneralMmaTile,
) gpu.BackendError!LaunchResourcePlan {
    const geometry = gpu_abi.LaunchGeometry{
        .grid = .{
            try gridSizeFor(dot.n, mma_tile.bn),
            try gridSizeFor(dot.m, mma_tile.bm),
            dot.batch * mma_tile.splits,
        },
        .threadgroup = .{ 32, mma_tile.warps(), 1 },
    };
    try profile.validateLaunchGeometry(geometry);
    const thread_count = try threadgroupThreadCount(geometry);
    var candidates = LaunchCandidateBuffer{};
    candidates.items[0] = .{
        .geometry = geometry,
        .score = 0,
        .estimated_static_bytes_per_threadgroup = scaleResourceToThreadgroup(
            resources.static_total_bytes,
            resources.element_count,
            thread_count,
        ),
        .estimated_element_ops_per_threadgroup = scaleResourceToThreadgroup(
            resources.estimated_element_ops,
            resources.element_count,
            thread_count,
        ),
        .tile = try dotGeneralTilePlan(dot, .{ .m = mma_tile.bm, .n = mma_tile.bn }),
    };
    candidates.count = 1;
    const candidate = candidates.items[0];
    return .{
        .format = format,
        .element_count = resources.element_count,
        .geometry = candidate.geometry,
        .fixed_threadgroup = true,
        .resource_class = classifyLaunchResources(resources),
        .element_ops_per_kib = resources.elementOpsPerKiB(),
        .estimated_static_bytes_per_threadgroup = candidate.estimated_static_bytes_per_threadgroup,
        .estimated_element_ops_per_threadgroup = candidate.estimated_element_ops_per_threadgroup,
        .static_bytes_complete = resources.static_bytes_complete,
        .tile = candidate.tile,
        .candidate_count = candidates.count,
        .candidates = candidates.items,
    };
}

fn dotGeneralTilePlan(
    dot: DotGeneralLaunchPlan,
    shape: DotGeneralTileShape,
) gpu.BackendError!LaunchTilePlan {
    return .{
        .kind = .dot_general,
        .m = shape.m,
        .n = shape.n,
        .k = dot.k,
        .batch = dot.batch,
        .input_dtype = dot.input_dtype,
        .output_dtype = dot.output_dtype,
        .input_tile_bytes = try dotGeneralInputTileBytes(shape.m, shape.n, dot.k, dot.input_dtype),
        .output_tile_bytes = try dotGeneralOutputTileBytes(shape.m, shape.n, dot.output_dtype),
    };
}

const DotGeneralTileShape = struct {
    m: u32,
    n: u32,
};

const cuda_dot_general_tile_shapes = [_]DotGeneralTileShape{
    .{ .m = 16, .n = 16 },
    .{ .m = 8, .n = 32 },
    .{ .m = 32, .n = 8 },
    .{ .m = 8, .n = 8 },
};

const vulkan_dot_general_tile_shapes = [_]DotGeneralTileShape{
    .{ .m = 8, .n = 8 },
    .{ .m = 8, .n = 16 },
    .{ .m = 16, .n = 8 },
    .{ .m = 16, .n = 16 },
};

const metal_dot_general_tile_shapes = [_]DotGeneralTileShape{
    .{ .m = 8, .n = 8 },
    .{ .m = 8, .n = 16 },
    .{ .m = 16, .n = 8 },
    .{ .m = 16, .n = 16 },
};

fn dotGeneralTileShapes(
    format: gpu_abi.ArtifactFormat,
) gpu.BackendError![]const DotGeneralTileShape {
    return switch (format) {
        .cuda_ptx, .cuda_cubin => &cuda_dot_general_tile_shapes,
        .vulkan_spirv => &vulkan_dot_general_tile_shapes,
        .metal_msl, .metal_agx => &metal_dot_general_tile_shapes,
        else => error.UnsupportedArtifactFormat,
    };
}

fn appendDotGeneralLaunchCandidate(
    candidates: *LaunchCandidateBuffer,
    profile: gpu_abi.TargetProfile,
    resources: schedule_planning.ScheduleResourceEstimate,
    dot: DotGeneralLaunchPlan,
    shape: DotGeneralTileShape,
    score: u32,
) gpu.BackendError!void {
    if (candidates.count >= max_launch_resource_candidates) return;
    const geometry = gpu_abi.LaunchGeometry{
        .grid = .{ try gridSizeFor(dot.n, shape.n), try gridSizeFor(dot.m, shape.m), dot.batch },
        .threadgroup = .{ shape.n, shape.m, 1 },
    };
    profile.validateLaunchGeometry(geometry) catch |err| switch (err) {
        error.CapabilityMismatch => return,
        else => return err,
    };
    for (candidates.items[0..candidates.count]) |existing| {
        if (sameLaunchGeometry(existing.geometry, geometry)) return;
    }
    const thread_count = try threadgroupThreadCount(geometry);
    candidates.items[candidates.count] = .{
        .geometry = geometry,
        .score = score,
        .estimated_static_bytes_per_threadgroup = scaleResourceToThreadgroup(
            resources.static_total_bytes,
            resources.element_count,
            thread_count,
        ),
        .estimated_element_ops_per_threadgroup = scaleResourceToThreadgroup(
            resources.estimated_element_ops,
            resources.element_count,
            thread_count,
        ),
        .tile = try dotGeneralTilePlan(dot, shape),
    };
    candidates.count += 1;
}

fn dotGeneralInputTileBytes(
    m: u32,
    n: u32,
    k: u32,
    dtype: gpu_abi.DType,
) gpu.BackendError!u32 {
    const lhs_elements = std.math.mul(u32, m, k) catch return error.CapabilityMismatch;
    const rhs_elements = std.math.mul(u32, k, n) catch return error.CapabilityMismatch;
    const elements = std.math.add(
        u32,
        lhs_elements,
        rhs_elements,
    ) catch return error.CapabilityMismatch;
    return std.math.mul(u32, elements, @as(
        u32,
        dtype.sizeOf(),
    )) catch return error.CapabilityMismatch;
}

fn dotGeneralOutputTileBytes(
    m: u32,
    n: u32,
    dtype: gpu_abi.DType,
) gpu.BackendError!u32 {
    const elements = std.math.mul(u32, m, n) catch return error.CapabilityMismatch;
    return std.math.mul(u32, elements, @as(
        u32,
        dtype.sizeOf(),
    )) catch return error.CapabilityMismatch;
}

fn createReductionLaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    reduction: ReductionLaunchPlan,
    body: kernelization.LoweredKernelBody,
) gpu.BackendError!LaunchResourcePlan {
    try validateReductionLaunchPlan(resources, reduction);
    switch (body) {
        .reduction_atomic => |atomic_plan| return createFixedGeometryReductionLaunchResourcePlan(
            profile,
            format,
            resources,
            reduction,
            .{
                .grid = .{ atomic_plan.blocks, 1, 1 },
                .threadgroup = .{ atomic_plan.threads, 1, 1 },
            },
        ),
        .reduction_single_block => |threads| return createFixedGeometryReductionLaunchResourcePlan(
            profile,
            format,
            resources,
            reduction,
            .{
                .grid = .{ 1, 1, 1 },
                .threadgroup = .{ threads, 1, 1 },
            },
        ),
        .reduction_warp_rows => |warp_plan| {
            const lanes = std.math.mul(
                u32,
                warp_plan.rows,
                32,
            ) catch return error.CapabilityMismatch;
            return createFixedGeometryReductionLaunchResourcePlan(
                profile,
                format,
                resources,
                reduction,
                .{
                    .grid = .{ (lanes + warp_plan.threads - 1) / warp_plan.threads, 1, 1 },
                    .threadgroup = .{ warp_plan.threads, 1, 1 },
                },
            );
        },
        else => {},
    }
    var plan = try createLaunchResourcePlan(profile, format, resources);
    var kept: usize = 0;
    var candidate_index: usize = 0;
    while (candidate_index < plan.candidate_count) : (candidate_index += 1) {
        const tile = reductionTilePlan(
            reduction,
            plan.candidates[candidate_index].geometry.threadgroup[0],
        ) catch |err| switch (err) {
            error.CapabilityMismatch => continue,
            else => return err,
        };
        plan.candidates[kept] = plan.candidates[candidate_index];
        plan.candidates[kept].tile = tile;
        kept += 1;
    }
    if (kept == 0) return error.CapabilityMismatch;
    plan.candidate_count = kept;
    plan.geometry = plan.candidates[0].geometry;
    plan.tile = plan.candidates[0].tile;
    return plan;
}

fn createFixedGeometryReductionLaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    reduction: ReductionLaunchPlan,
    geometry: gpu_abi.LaunchGeometry,
) gpu.BackendError!LaunchResourcePlan {
    try profile.validateLaunchGeometry(geometry);
    var candidates = LaunchCandidateBuffer{};
    candidates.items[0] = .{
        .geometry = geometry,
        .score = 0,
        .estimated_static_bytes_per_threadgroup = resources.static_total_bytes,
        .estimated_element_ops_per_threadgroup = resources.estimated_element_ops,
        .tile = try reductionTilePlan(reduction, 1),
    };
    candidates.count = 1;
    const candidate = candidates.items[0];
    return .{
        .format = format,
        .element_count = resources.element_count,
        .geometry = candidate.geometry,
        .fixed_threadgroup = true,
        .resource_class = classifyLaunchResources(resources),
        .element_ops_per_kib = resources.elementOpsPerKiB(),
        .estimated_static_bytes_per_threadgroup = candidate.estimated_static_bytes_per_threadgroup,
        .estimated_element_ops_per_threadgroup = candidate.estimated_element_ops_per_threadgroup,
        .static_bytes_complete = resources.static_bytes_complete,
        .tile = candidate.tile,
        .candidate_count = candidates.count,
        .candidates = candidates.items,
    };
}

fn validateReductionLaunchPlan(
    resources: schedule_planning.ScheduleResourceEstimate,
    reduction: ReductionLaunchPlan,
) gpu.BackendError!void {
    if (resources.element_count != @as(u64, reduction.output_element_count)) {
        return error.InvalidArtifact;
    }
    const covered_elements = std.math.mul(
        u32,
        reduction.output_element_count,
        reduction.reduction_extent,
    ) catch return error.CapabilityMismatch;
    if (covered_elements != reduction.input_element_count) return error.InvalidArtifact;
}

fn reductionTilePlan(
    reduction: ReductionLaunchPlan,
    output_tile_elements: u32,
) gpu.BackendError!LaunchTilePlan {
    return .{
        .kind = .reduction,
        .m = output_tile_elements,
        .n = reduction.reduction_extent,
        .k = @intCast(reduction.axis),
        .batch = 1,
        .input_dtype = reduction.input_dtype,
        .output_dtype = reduction.output_dtype,
        .input_tile_bytes = try reductionInputTileBytes(
            output_tile_elements,
            reduction.reduction_extent,
            reduction.input_dtype,
        ),
        .output_tile_bytes = try reductionOutputTileBytes(
            output_tile_elements,
            reduction.output_dtype,
        ),
        .reduction_kind = reduction.kind,
        .reduction_rank = @intCast(reduction.input_rank),
        .reduction_axis = @intCast(reduction.axis),
        .reduction_extent = reduction.reduction_extent,
    };
}

fn reductionInputTileBytes(
    output_tile_elements: u32,
    reduction_extent: u32,
    dtype: gpu_abi.DType,
) gpu.BackendError!u32 {
    const elements = std.math.mul(
        u32,
        output_tile_elements,
        reduction_extent,
    ) catch return error.CapabilityMismatch;
    return std.math.mul(u32, elements, @as(
        u32,
        dtype.sizeOf(),
    )) catch return error.CapabilityMismatch;
}

fn reductionOutputTileBytes(
    output_tile_elements: u32,
    dtype: gpu_abi.DType,
) gpu.BackendError!u32 {
    return std.math.mul(
        u32,
        output_tile_elements,
        @as(u32, dtype.sizeOf()),
    ) catch return error.CapabilityMismatch;
}

fn threadgroupThreadCount(geometry: gpu_abi.LaunchGeometry) gpu.BackendError!u32 {
    const xy = std.math.mul(
        u32,
        geometry.threadgroup[0],
        geometry.threadgroup[1],
    ) catch return error.CapabilityMismatch;
    return std.math.mul(u32, xy, geometry.threadgroup[2]) catch return error.CapabilityMismatch;
}

fn fixedThreadgroupSizeFor(format: gpu_abi.ArtifactFormat) ?u32 {
    return switch (format) {
        .vulkan_spirv => 64,
        .cpu_machine_code, .cpu_object, .webassembly_module => 1,
        else => null,
    };
}

fn fixedThreadgroupSize(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    requested: u32,
) gpu.BackendError!u32 {
    switch (format) {
        .vulkan_spirv, .cpu_machine_code, .cpu_object, .webassembly_module => {},
        else => return error.UnsupportedArtifactFormat,
    }
    const max_threads = if (profile.threadgroup.max_threads == 0) 1 else profile.threadgroup.max_threads;
    const max_x = if (profile.threadgroup.max_threads_per_dim[0] == 0)
        1
    else
        profile.threadgroup.max_threads_per_dim[0];
    if (requested > max_threads or requested > max_x) return error.CapabilityMismatch;
    return requested;
}

const LaunchCandidateBuffer = struct {
    items: [max_launch_resource_candidates]LaunchResourceCandidate = @as(
        [max_launch_resource_candidates]LaunchResourceCandidate,
        @splat(.{}),
    ),
    count: usize = 0,
};

fn fixedLaunchResourceCandidates(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    resource_class: LaunchResourceClass,
    fixed_threadgroup: u32,
) gpu.BackendError!LaunchCandidateBuffer {
    const threadgroup_size = try fixedThreadgroupSize(profile, format, fixed_threadgroup);
    var candidates = LaunchCandidateBuffer{};
    try appendLaunchCandidate(
        &candidates,
        profile,
        resources,
        resource_class,
        threadgroup_size,
        threadgroup_size,
    );
    return candidates;
}

fn dynamicLaunchResourceCandidates(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resources: schedule_planning.ScheduleResourceEstimate,
    resource_class: LaunchResourceClass,
    subgroup_size: ?u32,
) gpu.BackendError!LaunchCandidateBuffer {
    const limit = try dynamicThreadgroupLimit(profile, format, resource_class);
    const target = dynamicThreadgroupTarget(resources, subgroup_size, limit);
    var candidates = LaunchCandidateBuffer{};
    try appendLaunchCandidate(&candidates, profile, resources, resource_class, target, target);

    const canonical = [_]u32{ 32, 64, 128, 256, 512, 1024, 16, 8, 4, 2, 1 };
    for (canonical) |candidate| {
        if (!candidateThreadgroupAllowed(candidate, subgroup_size, target)) continue;
        try appendLaunchCandidate(&candidates, profile, resources, resource_class, candidate, target);
    }
    try appendLaunchCandidate(&candidates, profile, resources, resource_class, limit, target);

    if (subgroup_size) |size| {
        if (size != 0 and limit >= size) {
            try appendLaunchCandidate(&candidates, profile, resources, resource_class, size, target);
            try appendLaunchCandidate(
                &candidates,
                profile,
                resources,
                resource_class,
                largestMultipleAtMost(limit, size),
                target,
            );
        }
    }

    return candidates;
}

fn dynamicThreadgroupLimit(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    resource_class: LaunchResourceClass,
) gpu.BackendError!u32 {
    const preferred = try preferredDynamicThreadgroupSize(format, resource_class);
    const max_threads = if (profile.threadgroup.max_threads == 0) 1 else profile.threadgroup.max_threads;
    const max_x = if (profile.threadgroup.max_threads_per_dim[0] == 0)
        1
    else
        profile.threadgroup.max_threads_per_dim[0];
    const limit = @min(@min(preferred, max_threads), max_x);
    if (limit == 0) return error.CapabilityMismatch;

    return limit;
}

fn dynamicThreadgroupTarget(
    resources: schedule_planning.ScheduleResourceEstimate,
    subgroup_size: ?u32,
    limit: u32,
) u32 {
    var target = elementThreadTarget(resources.element_count, limit);
    if (subgroup_size) |size| {
        target = alignThreadgroupToSubgroup(target, size, limit);
    }
    return @max(target, 1);
}

fn appendLaunchCandidate(
    candidates: *LaunchCandidateBuffer,
    profile: gpu_abi.TargetProfile,
    resources: schedule_planning.ScheduleResourceEstimate,
    resource_class: LaunchResourceClass,
    threadgroup_size: u32,
    target_threadgroup_size: u32,
) gpu.BackendError!void {
    if (threadgroup_size == 0) return;
    const geometry = gpu_abi.LaunchGeometry{
        .grid = .{ try gridSizeFor(resources.element_count, threadgroup_size), 1, 1 },
        .threadgroup = .{ threadgroup_size, 1, 1 },
    };
    const candidate = LaunchResourceCandidate{
        .geometry = geometry,
        .score = candidateScore(threadgroup_size, target_threadgroup_size),
        .estimated_static_bytes_per_threadgroup = scaleResourceToThreadgroup(
            resources.static_total_bytes,
            resources.element_count,
            threadgroup_size,
        ),
        .estimated_element_ops_per_threadgroup = scaleResourceToThreadgroup(
            resources.estimated_element_ops,
            resources.element_count,
            threadgroup_size,
        ),
    };
    profile.validateLaunchGeometry(candidate.geometry) catch return;
    for (candidates.items[0..candidates.count]) |existing| {
        if (sameLaunchGeometry(existing.geometry, candidate.geometry)) return;
    }

    var insert_index: usize = 0;
    while (insert_index < candidates.count and !candidateSortsBefore(
        candidate,
        candidates.items[insert_index],
        resource_class,
    )) {
        insert_index += 1;
    }
    if (insert_index >= max_launch_resource_candidates) return;

    if (candidates.count < max_launch_resource_candidates) candidates.count += 1;
    var index = candidates.count - 1;
    while (index > insert_index) : (index -= 1) {
        candidates.items[index] = candidates.items[index - 1];
    }
    candidates.items[insert_index] = candidate;
}

fn sameLaunchGeometry(lhs: gpu_abi.LaunchGeometry, rhs: gpu_abi.LaunchGeometry) bool {
    return lhs.grid[0] == rhs.grid[0] and
        lhs.grid[1] == rhs.grid[1] and
        lhs.grid[2] == rhs.grid[2] and
        lhs.threadgroup[0] == rhs.threadgroup[0] and
        lhs.threadgroup[1] == rhs.threadgroup[1] and
        lhs.threadgroup[2] == rhs.threadgroup[2] and
        lhs.dynamic_shared_memory_bytes == rhs.dynamic_shared_memory_bytes;
}

fn candidateThreadgroupAllowed(
    candidate: u32,
    subgroup_size: ?u32,
    target: u32,
) bool {
    if (candidate == 0) return false;
    if (subgroup_size) |size| {
        if (size <= 1) return true;
        if (target < size) return true;
        return candidate >= size and candidate % size == 0;
    }
    return true;
}

fn candidateSortsBefore(
    lhs: LaunchResourceCandidate,
    rhs: LaunchResourceCandidate,
    resource_class: LaunchResourceClass,
) bool {
    const lhs_threadgroup = lhs.geometry.threadgroup[0];
    const rhs_threadgroup = rhs.geometry.threadgroup[0];
    if (lhs.score != rhs.score) return lhs.score < rhs.score;
    return switch (resource_class) {
        .memory_bound => lhs_threadgroup > rhs_threadgroup,
        .compute_weighted => lhs_threadgroup < rhs_threadgroup,
        else => lhs_threadgroup < rhs_threadgroup,
    };
}

fn candidateScore(candidate: u32, target: u32) u32 {
    return if (candidate >= target) candidate - target else target - candidate;
}

fn preferredDynamicThreadgroupSize(
    format: gpu_abi.ArtifactFormat,
    resource_class: LaunchResourceClass,
) gpu.BackendError!u32 {
    return switch (format) {
        .cuda_ptx, .cuda_cubin, .metal_msl, .metal_agx, .webgpu_wgsl => switch (resource_class) {
            .compute_weighted => 128,
            else => 256,
        },
        else => error.UnsupportedArtifactFormat,
    };
}

fn classifyLaunchResources(
    resources: schedule_planning.ScheduleResourceEstimate,
) LaunchResourceClass {
    if (!resources.static_bytes_complete) return .unknown;
    if (resources.static_total_bytes == 0) return .unknown;
    if (resources.estimated_element_ops == 0) return .unknown;
    const ops_per_kib = resources.elementOpsPerKiB();
    if (ops_per_kib <= 256) return .memory_bound;
    if (ops_per_kib <= 1024) return .balanced;
    return .compute_weighted;
}

fn subgroupSizeFor(profile: gpu_abi.TargetProfile) ?u32 {
    if (!profile.subgroup.supported) return null;
    if (profile.subgroup.size_max != 0) return profile.subgroup.size_max;
    if (profile.subgroup.size_min != 0) return profile.subgroup.size_min;
    return null;
}

fn elementThreadTarget(element_count: u64, limit: u32) u32 {
    if (element_count == 0) return 1;
    if (element_count >= limit) return limit;
    const count: u32 = @intCast(element_count);
    return std.math.ceilPowerOfTwo(u32, count) catch limit;
}

fn alignThreadgroupToSubgroup(target: u32, subgroup_size: u32, limit: u32) u32 {
    if (subgroup_size <= 1 or limit < subgroup_size) return target;
    const rounded = roundUpToMultiple(target, subgroup_size);
    if (rounded <= limit) return rounded;
    return largestMultipleAtMost(limit, subgroup_size);
}

fn roundUpToMultiple(value: u32, multiple: u32) u32 {
    const remainder = value % multiple;
    if (remainder == 0) return value;
    return value + (multiple - remainder);
}

fn largestMultipleAtMost(value: u32, multiple: u32) u32 {
    return value - (value % multiple);
}

fn gridSizeFor(element_count: u64, threads: u32) gpu.BackendError!u32 {
    if (threads == 0) return error.CapabilityMismatch;
    const grid = if (element_count == 0)
        1
    else
        ((element_count - 1) / @as(u64, threads)) + 1;
    if (grid > std.math.maxInt(u32)) return error.LaunchArgumentMismatch;
    return @intCast(grid);
}

fn scaleResourceToThreadgroup(total: u64, element_count: u64, threads: u32) u64 {
    if (total == 0 or element_count == 0 or threads == 0) return 0;
    return ceilDivSaturated(saturatedMul(total, threads), element_count);
}

fn ceilDivSaturated(numerator: u64, denominator: u64) u64 {
    if (denominator == 0) return 0;
    return (numerator / denominator) + @intFromBool(numerator % denominator != 0);
}

fn saturatedMul(lhs: u64, rhs: u64) u64 {
    return std.math.mul(u64, lhs, rhs) catch std.math.maxInt(u64);
}

pub fn validateKernelCallDerivedLaunch(launch: KernelCallDerivedLaunch) gpu.BackendError!void {
    _ = try validateThreadgroup(launch.threadgroup);
    for (launch.grid) |axis| {
        switch (axis) {
            .fixed => |value| if (value == 0) return error.InvalidArtifact,
            .runtime_u32_ceil_div, .runtime_i32_ceil_div => |runtime| {
                if (runtime.divisor == 0) return error.InvalidArtifact;
            },
        }
    }
}
