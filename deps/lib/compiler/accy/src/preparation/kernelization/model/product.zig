const records = @import("accy_choir").record;
const std = @import("std");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const choir = @import("choir");
const kernel_program = @import("accy_kernel_model").program;
const kernel_schedule = @import("accy_kernel_model").core.schedule;
const control = @import("../../root.zig").control;

const ir = choir.ir;
const dialects = choir.dialects;
const MemrefDialect = dialects.MemrefDialect;
const accounting = choir.passes.pass.work;

pub const ElementwiseKernel = enum {
    add,
    sub,
    mul,
    div,
    min,
    max,
    neg,
    abs,
    sqrt,
    exp,
    log,
    tanh,
    exp2,
    log2,
    sin,
    cos,
    tan,
    floor,
    round,
    trunc,
    pow,
    atan2,
    convert,
    compare,
    select,
    rem,
    @"and",
    @"or",
    xor,
    shl,
    shr,
    ushr,
    umulhi,
    not,
    bitcast,
    unstack,
    stack,
};

pub const ShapeKernel = enum {
    broadcast_in_dim,
    iota,
    reshape,
    transpose,
    slice,
    pad,
    concatenate,
    gather,
    scatter,
    scatter_add,
};

pub const GeneratedScheduleKind = records.kernel.GeneratedScheduleKind;

pub const GeneratedSchedule = records.kernel.GeneratedSchedule;

pub const GeneratedKernelProgram = @import("artifact.zig").Artifact;
pub const Budget = @import("budget.zig");

pub const GeneratedKernelSummary = struct {
    work_item_id: usize,
    entry_name: []const u8,
    argument_count: u32,
    body_fingerprint: u64,
    dynamic_shared_memory_bytes: u32 = 0,
    schedule: GeneratedSchedule,
    launch_geometry: ?gpu_abi.LaunchGeometry,
};

pub const GeneratedKernelSummaries = struct {
    allocator: std.mem.Allocator,
    items: []GeneratedKernelSummary,

    pub fn deinit(self: *GeneratedKernelSummaries) void {
        for (self.items) |item| {
            self.allocator.free(item.entry_name);
        }
        self.allocator.free(self.items);
        self.* = undefined;
    }

    pub fn len(self: *const GeneratedKernelSummaries) usize {
        return self.items.len;
    }

    pub fn summary(
        self: *const GeneratedKernelSummaries,
        kernel_index: usize,
    ) !GeneratedKernelSummary {
        if (kernel_index >= self.items.len) return error.InvalidIndex;
        return self.items[kernel_index];
    }

    pub fn summariesForWork(
        self: *const GeneratedKernelSummaries,
        work_item_id: usize,
    ) ![]const GeneratedKernelSummary {
        const run = workRun(GeneratedKernelSummary, self.items, work_item_id);
        if (run.len == 0) return error.MissingKernelization;
        return run;
    }
};

pub fn workRun(comptime Item: type, items: []const Item, work_item_id: usize) []const Item {
    const start = for (items, 0..) |item, index| {
        if (item.work_item_id == work_item_id) break index;
    } else return items[0..0];
    var end = start + 1;
    while (end < items.len and items[end].work_item_id == work_item_id) end += 1;
    for (items[end..]) |item| std.debug.assert(item.work_item_id != work_item_id);
    return items[start..end];
}

pub const RowPipelinePlan = records.kernel.RowPipelinePlan;

pub const FlashAttentionPlan = records.kernel.FlashAttentionPlan;

pub const ScanPlan = records.kernel.ScanPlan;

pub const ElementwiseRank2Plan = records.kernel.ElementwiseRank2Plan;

pub const LoweredKernelBody = records.kernel.LoweredKernelBody;

pub const ElementwiseVectorPlan = records.kernel.ElementwiseVectorPlan;

pub const ReductionWarpRowsPlan = records.kernel.ReductionWarpRowsPlan;

pub const BuildingKernel = Kernel(kernel_program.Program);
pub const LoweredKernel = Kernel(GeneratedKernelProgram);

fn Kernel(comptime Program: type) type {
    return struct {
        const Self = @This();
        work_item_id: usize,
        entry_name: []u8,
        program: Program,
        argument_count: u32,
        body_fingerprint: u64,
        dynamic_shared_memory_bytes: u32 = 0,
        schedule: GeneratedSchedule,
        launch: ?kernel_schedule.Launch = null,
        output_fill_pattern: ?u32 = null,
        scratch_fill_pattern: ?u32 = null,
        pipeline_binding: ?@import("accy_kernel_model").core.pipeline.StageBinding = null,
        body: LoweredKernelBody = .generic,
        control_arguments: []control.Argument = &.{},
        control_offsets: []control.BufferOffset = &.{},
        control_stores: []control.Store = &.{},
        control_inputs: []control.Input = &.{},

        pub fn deinit(self: *Self, allocator: std.mem.Allocator) void {
            if (self.control_arguments.len != 0) allocator.free(self.control_arguments);
            if (self.control_offsets.len != 0) allocator.free(self.control_offsets);
            control.freeStores(allocator, self.control_stores);
            if (self.control_inputs.len != 0) allocator.free(self.control_inputs);
            self.program.deinit();
            if (self.pipeline_binding) |binding| allocator.free(binding.buffers);
            allocator.free(self.entry_name);
            self.* = undefined;
        }

        pub fn runtimeScalarArgumentCount(self: *const Self) u32 {
            var count: u32 = 0;
            for (self.program.params()) |param| {
                switch (param) {
                    .scalar => count += 1,
                    .buffer => {},
                }
            }
            return count;
        }

        pub fn requiredDTypes(self: *const Self) gpu_abi.DTypeSet {
            var dtypes: gpu_abi.DTypeSet = .{};
            for (self.program.params()) |param| {
                switch (param) {
                    .scalar => |dtype| dtypes.insert(dtype),
                    .buffer => |buffer| dtypes.insert(buffer.dtype),
                }
            }
            return dtypes;
        }

        pub fn launchGeometry(self: *const Self) ?gpu_abi.LaunchGeometry {
            const launch_value = self.launch orelse return null;
            return .{
                .grid = launch_value.grid,
                .threadgroup = launch_value.block,
                .dynamic_shared_memory_bytes = self.dynamic_shared_memory_bytes,
            };
        }

        pub fn summary(self: *const Self) GeneratedKernelSummary {
            return .{
                .work_item_id = self.work_item_id,
                .entry_name = self.entry_name,
                .argument_count = self.argument_count,
                .body_fingerprint = self.body_fingerprint,
                .dynamic_shared_memory_bytes = self.dynamic_shared_memory_bytes,
                .schedule = self.schedule,
                .launch_geometry = self.launchGeometry(),
            };
        }
    };
}

pub const KernelRun = struct {
    start: u32,
    len: u32,
};

pub const KernelizationRefusal = records.kernel.KernelizationRefusal;

pub const CapacityRefusal = struct {
    pub const Scope = enum { initialization, construction, kernel_containers, control_source };
    scope: Scope = .construction,
    work_item_id: ?usize,
    kernel_index: usize,
    resource: enum { aggregate, body, qualification },
    segment: ?ir.Context.Segment = null,
    reservation: usize,
    quota: usize,
    actual_allocation: usize,
    request: usize,
    term: Budget.Term = .transient,
    reason: @FieldType(Budget.Refusal, "reason") = .quota,
    retained_reservation: usize = 0,
    transient_reservation: usize = 0,

    pub fn fromBudget(refusal: Budget.Refusal, scope: Scope, work_item_id: ?usize, kernel_index: usize) CapacityRefusal {
        return .{ .scope = scope, .work_item_id = work_item_id, .kernel_index = kernel_index, .resource = .aggregate, .reservation = refusal.reservation, .quota = refusal.quota, .actual_allocation = refusal.actual_allocation, .request = refusal.request, .term = refusal.term, .reason = refusal.reason, .retained_reservation = refusal.retained_reservation, .transient_reservation = refusal.transient_reservation };
    }

    pub fn cause(self: CapacityRefusal, root: *ir.Operation) choir.passes.PassCause {
        var text: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&text, "kernelization policy {s} {s}/{s} {s} work={?d} kernel={d} reservation={d} quota={d} actual allocation={d} request={d} retained={d} transient={d} bytes", .{ @tagName(self.scope), @tagName(self.resource), if (self.segment) |segment| @tagName(segment) else "charged", @tagName(self.term), self.work_item_id, self.kernel_index, self.reservation, self.quota, self.actual_allocation, self.request, self.retained_reservation, self.transient_reservation }) catch unreachable;
        var bound_bytes: [64]u8 = undefined;
        const bound = std.fmt.bufPrint(&bound_bytes, "kernelization/{s}/{s} bytes", .{ @tagName(self.term), if (self.segment) |segment| @tagName(segment) else @tagName(self.reason) }) catch unreachable;
        return choir.passes.PassCause.of(.{ .err = error.KernelContextCapacity, .operation = root, .message = message, .excess = .{ .bound = bound, .limit = self.quota, .in_use = self.actual_allocation, .request = self.request } });
    }
};

pub const InitReport = struct {
    stage: enum { metadata, owner, context_header, context, dialect_registration } = .metadata,
    err: ?anyerror = null,
    refusal: ?Budget.Refusal = null,

    pub fn cause(self: InitReport, root: *ir.Operation) ?choir.passes.PassCause {
        const refusal = self.refusal orelse return null;
        const err = self.err orelse return null;
        var result = CapacityRefusal.fromBudget(refusal, .initialization, null, 0).cause(root);
        var text: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&text, "kernelization init {s} {s} {s}/{s} R={d} Q={d} U={d} request={d} retained={d} transient={d}", .{ @tagName(self.stage), @errorName(err), @tagName(refusal.term), @tagName(refusal.reason), refusal.reservation, refusal.quota, refusal.actual_allocation, refusal.request, refusal.retained_reservation, refusal.transient_reservation }) catch unreachable;
        result.message = .of(message);
        return result;
    }
};

pub const KernelizationAnalysis = struct {
    allocator: std.mem.Allocator,
    budget: *Budget.Owner,
    context: *ir.Context,
    context_live: bool = true,
    arithmetic: choir.product.recipe.ArithmeticPolicy = .{},
    kernels: std.ArrayListUnmanaged(LoweredKernel),
    work_to_kernels: std.AutoHashMap(usize, KernelRun),
    refusals: std.ArrayListUnmanaged(KernelizationRefusal) = .empty,
    failure: ?CapacityRefusal = null,
    failure_cause: ?choir.passes.PassCause = null,
    decode_refusal: ?records.program.CaptureRefusal = null,

    pub fn baseStorageBound(limits: Budget.Limits, kernel_count: u64) !u64 {
        const capacity = try Budget.Capacity.derive(try budgetLimits(limits));
        _ = try accounting.arrayListGrowth(LoweredKernel, kernel_count);
        _ = try accounting.hashMapGrowth(usize, KernelRun, kernel_count);
        return capacity.bytes;
    }

    fn budgetLimits(limits: Budget.Limits) !Budget.Limits {
        var result = limits;
        result.external_bytes = std.math.add(usize, limits.external_bytes, @sizeOf(KernelizationAnalysis)) catch return error.WorkOverflow;
        result.external_alignment = .fromByteUnits(@max(limits.external_alignment.toByteUnits(), @alignOf(KernelizationAnalysis)));
        return result;
    }

    pub fn reserveKernelCapacity(self: *KernelizationAnalysis, count: usize) !void {
        const map_count = std.math.cast(u32, count) orelse return error.InvalidArtifact;
        try self.kernels.ensureTotalCapacity(self.allocator, count);
        try self.work_to_kernels.ensureTotalCapacity(map_count);
    }

    pub fn init(backing: std.mem.Allocator, limits: Budget.Limits, report: ?*InitReport) !KernelizationAnalysis {
        var result: InitReport = .{};
        const analysis = initWithReport(backing, limits, &result) catch |err| {
            result.err = err;
            if (report) |output| output.* = result;
            return err;
        };
        if (report) |output| output.* = .{};
        return analysis;
    }

    fn initWithReport(backing: std.mem.Allocator, limits: Budget.Limits, result: *InitReport) !KernelizationAnalysis {
        const charged_limits = try budgetLimits(limits);
        _ = Budget.Capacity.derive(charged_limits) catch |err| {
            if (err == error.WorkExhausted) {
                const metadata = try Budget.Capacity.overhead(charged_limits);
                result.refusal = .{ .reservation = 0, .quota = limits.bytes, .actual_allocation = 0, .request = metadata.reservation };
            }
            return err;
        };
        result.stage = .owner;
        const budget = try Budget.Owner.create(backing, charged_limits);
        errdefer budget.destroy();
        errdefer result.refusal = budget.refusal;
        const allocator = budget.allocator();
        result.stage = .context_header;
        const context = try allocator.create(ir.Context);
        errdefer allocator.destroy(context);
        result.stage = .context;
        context.* = try ir.Context.initGrowing(budget.bodyAllocator(), ir.Context.Limits.standard.resource_schemas);
        errdefer context.deinit(budget.bodyAllocator());
        result.stage = .dialect_registration;
        dialects.registerChoirDialect(context) catch |err| {
            return if (err == error.OutOfMemory) error.WorkExhausted else err;
        };
        return .{
            .allocator = allocator,
            .budget = budget,
            .context = context,
            .kernels = .empty,
            .work_to_kernels = std.AutoHashMap(usize, KernelRun).init(allocator),
        };
    }

    pub fn deinit(self: *KernelizationAnalysis) void {
        for (self.kernels.items) |*kernel| {
            kernel.deinit(self.allocator);
        }
        self.kernels.deinit(self.allocator);
        self.work_to_kernels.deinit();
        self.refusals.deinit(self.allocator);
        if (self.context_live) self.context.deinit(self.budget.bodyAllocator());
        self.allocator.destroy(self.context);
        self.budget.destroy();
        self.* = undefined;
    }

    pub fn constructionContext(self: *KernelizationAnalysis, arithmetic: choir.product.recipe.ArithmeticPolicy) !*ir.Context {
        if (!self.budget.in_flight) self.budget.beginBody();
        if (!self.context_live) {
            self.context.* = try ir.Context.initGrowing(self.budget.bodyAllocator(), ir.Context.Limits.standard.resource_schemas);
            self.context_live = true;
            try dialects.registerChoirDialect(self.context);
        }
        self.arithmetic = arithmetic;
        self.context.arithmetic_policy = arithmetic;
        return self.context;
    }

    pub fn releaseContext(self: *KernelizationAnalysis) void {
        if (!self.context_live) return;
        self.context.deinit(self.budget.bodyAllocator());
        self.context_live = false;
    }

    pub fn captureCapacityRefusal(self: *KernelizationAnalysis, work_item_id: ?usize) bool {
        if (self.budget.refusal) |refusal| {
            self.failure = CapacityRefusal.fromBudget(refusal, .construction, work_item_id, self.kernels.items.len);
            return true;
        }
        if (self.decode_refusal) |refusal| {
            self.failure = .{ .work_item_id = work_item_id, .kernel_index = self.kernels.items.len, .resource = .qualification, .segment = refusal.segment, .reservation = refusal.reservation, .quota = refusal.reservation, .actual_allocation = refusal.actual_allocation, .request = refusal.request };
            return true;
        }
        if (self.context_live) if (self.context.exhaustion()) |exhausted| {
            const usage = self.context.capacityUsage().get(exhausted.segment);
            self.failure = .{ .work_item_id = work_item_id, .kernel_index = self.kernels.items.len, .resource = .body, .segment = exhausted.segment, .reservation = usage.reserved_bytes, .quota = usage.reserved_bytes, .actual_allocation = usage.frontier_bytes, .request = exhausted.requested_bytes };
            return true;
        };
        return false;
    }

    pub fn captureSetupRefusal(self: *KernelizationAnalysis, scope: CapacityRefusal.Scope) bool {
        if (!self.captureCapacityRefusal(null)) return false;
        self.failure.?.scope = scope;
        self.releaseContext();
        self.budget.cancelBody();
        return true;
    }

    pub fn refusalForWork(self: *const KernelizationAnalysis, work_item_id: usize) ?KernelizationRefusal {
        for (self.refusals.items) |refusal| {
            if (refusal.work_item_id == work_item_id) return refusal;
        }
        return null;
    }

    pub fn kernelCount(self: KernelizationAnalysis) usize {
        return self.kernels.items.len;
    }

    pub fn runForWork(
        self: *const KernelizationAnalysis,
        work_item_id: usize,
    ) ?[]const LoweredKernel {
        const run = self.work_to_kernels.get(work_item_id) orelse return null;
        std.debug.assert(run.len > 0);
        std.debug.assert(@as(u64, run.start) + run.len <= self.kernels.items.len);
        return self.kernels.items[run.start..][0..run.len];
    }

    pub fn kernelSummary(
        self: *const KernelizationAnalysis,
        kernel_index: usize,
    ) !GeneratedKernelSummary {
        const kernel_value = try self.kernelAt(kernel_index);
        return kernel_value.summary();
    }

    pub fn kernelProgram(
        self: *const KernelizationAnalysis,
        kernel_index: usize,
    ) !*const GeneratedKernelProgram {
        const kernel_value = try self.kernelAt(kernel_index);
        return &kernel_value.program;
    }

    pub fn copyKernelSummaries(
        self: *const KernelizationAnalysis,
        result_allocator: std.mem.Allocator,
    ) !GeneratedKernelSummaries {
        const items = try result_allocator.alloc(GeneratedKernelSummary, self.kernels.items.len);
        var copied: usize = 0;
        errdefer {
            for (items[0..copied]) |summary| {
                result_allocator.free(summary.entry_name);
            }
            result_allocator.free(items);
        }

        for (items, self.kernels.items) |*item, *kernel_value| {
            item.* = kernel_value.summary();
            item.entry_name = try result_allocator.dupe(u8, kernel_value.entry_name);
            copied += 1;
        }

        return .{
            .allocator = result_allocator,
            .items = items,
        };
    }

    fn kernelAt(
        self: *const KernelizationAnalysis,
        kernel_index: usize,
    ) !*const LoweredKernel {
        if (kernel_index >= self.kernels.items.len) return error.InvalidIndex;
        return &self.kernels.items[kernel_index];
    }
};

pub const DotGeneralStaticDims = records.kernel.DotGeneralStaticDims;

pub const DotGeneralDescription = struct {
    input_dtype: gpu_abi.DType,
    output_dtype: gpu_abi.DType,
    dims: DotGeneralStaticDims,
};

pub const DotGeneralBlockTile = records.kernel.DotGeneralBlockTile;

pub const reduction_single_block_threads: u32 = 256;
const reduction_single_block_min_extent: u32 = 256;
pub const reduction_warp_rows_threads: u32 = 256;
const reduction_warp_rows_min_cols: u32 = 128;

pub fn reductionWarpRowsThreads(dims: ReductionStaticDims) ?u32 {
    if (dims.input_rank != 2 or dims.axis != 1) return null;
    if (dims.cols < reduction_warp_rows_min_cols) return null;
    return reduction_warp_rows_threads;
}

pub fn reductionSingleBlockThreads(dims: ReductionStaticDims) ?u32 {
    if (dims.output_element_count != 1) return null;
    if (dims.input_element_count < reduction_single_block_min_extent) return null;
    return reduction_single_block_threads;
}

pub const ReductionAtomicPlan = records.kernel.ReductionAtomicPlan;

const reduction_atomic_min_extent: u32 = 4096;
const reduction_atomic_max_blocks: u32 = 512;
const reduction_atomic_target_chain: u32 = 32;

pub fn reductionAtomicPlanFor(
    dims: ReductionStaticDims,
    kind: ReductionKind,
    input_dtype: gpu_abi.DType,
    init_is_constant: bool,
) ?ReductionAtomicPlan {
    if (dims.output_element_count != 1) return null;
    if (dims.input_element_count < reduction_atomic_min_extent) return null;
    if (kind != .sum) return null;
    if (!init_is_constant) return null;
    switch (input_dtype) {
        .f32, .i32, .u32 => {},
        else => return null,
    }
    const threads = reduction_single_block_threads;
    const per_block = @as(u64, threads) * reduction_atomic_target_chain;
    const wanted = (dims.input_element_count + per_block - 1) / per_block;
    const blocks: u32 = @intCast(@min(@max(wanted, 1), reduction_atomic_max_blocks));
    return .{ .threads = threads, .blocks = blocks };
}

pub const DotGeneralMmaTile = records.kernel.DotGeneralMmaTile;

const mma_pipeline_max_blocks = 512;

pub fn dotGeneralMmaTileFor(desc: DotGeneralDescription) ?DotGeneralMmaTile {
    if (desc.input_dtype != .f32 or desc.output_dtype != .f32) return null;
    var tile = DotGeneralMmaTile{};
    if (!tile.exact(desc.dims)) return null;
    const blocks = @as(u64, desc.dims.batch) * (desc.dims.m / tile.bm) * (desc.dims.n / tile.bn);
    if (blocks < mma_pipeline_max_blocks) {
        tile.stages = 2;
    }
    if (desc.dims.batch == 1 and blocks < 32) {
        while (tile.splits < split_k_max) {
            const doubled = tile.splits * 2;
            if (blocks * tile.splits >= 128) break;
            if (desc.dims.k % doubled != 0) break;
            const chunk = desc.dims.k / doubled;
            if (chunk % (2 * @as(u64, tile.bk)) != 0 or chunk < 4 * @as(u64, tile.bk)) break;
            tile.splits = doubled;
        }
    }
    return tile;
}

const block_tile_min_blocks = 64;
const wide_block_tile_min_blocks = 128;

const wide_block_tile = DotGeneralBlockTile{ .bm = 128, .bn = 128, .bk = 16, .tm = 8, .tn = 8 };

const split_k_target_blocks = 256;
const split_k_max = 8;

pub fn dotGeneralBlockTileFor(desc: DotGeneralDescription) ?DotGeneralBlockTile {
    if (desc.input_dtype != .f32 or desc.output_dtype != .f32) return null;
    if (desc.dims.k >= 128 and blockTileFits(
        wide_block_tile,
        desc.dims,
        wide_block_tile_min_blocks,
    )) return wide_block_tile;
    var tile = DotGeneralBlockTile{ .stages = 4 };
    if (!blockTileFits(tile, desc.dims, block_tile_min_blocks)) return null;
    if (desc.dims.batch == 1) {
        const tiles = (desc.dims.m / tile.bm) * (desc.dims.n / tile.bn);
        while (tile.splits < split_k_max) {
            const doubled = tile.splits * 2;
            if (tiles * tile.splits >= split_k_target_blocks) break;
            if (desc.dims.k % doubled != 0) break;
            const chunk = desc.dims.k / doubled;
            if (chunk % tile.bk != 0 or chunk < 2 * tile.bk) break;
            tile.splits = doubled;
        }
    }
    return tile;
}

fn blockTileFits(tile: DotGeneralBlockTile, dims: DotGeneralStaticDims, min_blocks: u64) bool {
    if (dims.m < tile.bm or dims.n < tile.bn) return false;
    if (dims.k < tile.bk) return false;
    const threads = @as(u64, tile.threadsX()) * tile.threadsY();
    if ((@as(u64, tile.bm) * tile.bk) % threads != 0) return false;
    if ((@as(u64, tile.bk) * tile.bn) % threads != 0) return false;
    const tiles_m = (dims.m + tile.bm - 1) / tile.bm;
    const tiles_n = (dims.n + tile.bn - 1) / tile.bn;
    const blocks = @as(u64, dims.batch) * tiles_m * tiles_n;
    return blocks >= min_blocks;
}

pub const ReductionStaticDims = struct {
    input_rank: u8,
    axis: u8,
    input_element_count: u32,
    output_element_count: u32,
    rows: u32 = 1,
    cols: u32 = 1,
    inner: u32 = 1,
};

pub const ReductionKind = enum {
    sum,
    max,
    min,
    prod,
};

pub const ReductionInitValue = union(gpu_abi.DType) {
    i1: bool,
    i8: i8,
    i16: i16,
    i32: i32,
    i64: i64,
    u8: u8,
    u16: u16,
    u32: u32,
    u64: u64,
    f16: f16,
    bf16: u16,
    f32: f32,
    f64: f64,
};

pub const ReductionInit = union(enum) {
    constant: ReductionInitValue,
    input_buffer,
};

pub const ReductionDescription = struct {
    kind: ReductionKind,
    input_dtype: gpu_abi.DType,
    output_dtype: gpu_abi.DType,
    dims: ReductionStaticDims,
    init: ReductionInit,
};

pub fn addKernel(analysis: *KernelizationAnalysis, building: BuildingKernel) !void {
    var artifact = try GeneratedKernelProgram.captureReporting(analysis.budget.bodyAllocator(), &building.program, &analysis.decode_refusal);
    errdefer artifact.deinit();
    var kernel: LoweredKernel = undefined;
    inline for (@typeInfo(LoweredKernel).@"struct".field_names) |name| {
        @field(kernel, name) = if (comptime std.mem.eql(u8, name, "program")) artifact else @field(building, name);
    }
    try retainKernel(analysis, kernel);
    var program = building.program;
    program.deinit();
    analysis.releaseContext();
    analysis.kernels.items[analysis.kernels.items.len - 1].program.memory = analysis.budget.finishBody();
}

pub fn retainKernel(analysis: *KernelizationAnalysis, kernel: LoweredKernel) !void {
    const index = std.math.cast(u32, analysis.kernels.items.len) orelse return error.InvalidArtifact;
    const previous = try extendRun(&analysis.work_to_kernels, kernel.work_item_id, index);
    errdefer restoreRun(&analysis.work_to_kernels, kernel.work_item_id, previous);
    try analysis.kernels.append(analysis.allocator, kernel);
}

fn extendRun(
    runs: *std.AutoHashMap(usize, KernelRun),
    work_item_id: usize,
    index: u32,
) !?KernelRun {
    const entry = try runs.getOrPut(work_item_id);
    if (!entry.found_existing) {
        entry.value_ptr.* = .{ .start = index, .len = 1 };
        return null;
    }
    const previous = entry.value_ptr.*;
    if (previous.start + previous.len != index) return error.InvalidArtifact;
    entry.value_ptr.len += 1;
    return previous;
}

fn restoreRun(
    runs: *std.AutoHashMap(usize, KernelRun),
    work_item_id: usize,
    previous: ?KernelRun,
) void {
    if (previous) |run| {
        runs.getPtr(work_item_id).?.* = run;
    } else {
        _ = runs.remove(work_item_id);
    }
}

pub fn dynamicSharedMemoryBytes(module: *ir.Operation) gpu.BackendError!u32 {
    var state = DynamicSharedMemoryState{};
    _ = module.walk(
        .{ .order = .pre_order },
        &state,
        DynamicSharedMemoryState.visit,
    ) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.InvalidArtifact => return error.InvalidArtifact,
        else => return error.InvalidArtifact,
    };
    return state.bytes;
}

const DynamicSharedMemoryState = struct {
    bytes: u32 = 0,

    fn visit(self: *@This(), op: *ir.Operation) gpu.BackendError!ir.Operation.WalkResult {
        if (!std.mem.eql(u8, op.name.name, MemrefDialect.AllocOp.operation_name)) return .advance;
        const alloc = MemrefDialect.AllocOp{ .op = op };
        if (alloc.getDynamicSize() == null) return .advance;
        const result = alloc.getResult();
        const params = dynamicSharedMemrefParams(result.type) orelse return error.InvalidArtifact;
        if (params.addr_space != .shared) return .advance;
        const size = params.size orelse return error.InvalidArtifact;
        const element_bytes = try dynamicSharedElementByteSize(params.element_type_name);
        const bytes = std.math.mul(u64, size, element_bytes) catch return error.InvalidArtifact;
        const end = std.math.add(
            u64,
            try dynamicSharedByteOffset(op),
            bytes,
        ) catch return error.InvalidArtifact;
        self.bytes = @max(self.bytes, std.math.cast(u32, end) orelse return error.InvalidArtifact);
        return .advance;
    }
};

fn dynamicSharedMemrefParams(typ: ir.Type) ?MemrefDialect.MemrefParams {
    const name = typ.getDialectTypeName() orelse return null;
    if (!std.mem.eql(u8, name, MemrefDialect.name)) return null;
    return MemrefDialect.parseMemrefParams(typ.getDialectParamKey() orelse return null);
}

fn dynamicSharedByteOffset(op: *ir.Operation) gpu.BackendError!u32 {
    const attr_name = choir.dialects.gpu.attr_names.dynamic_shared_byte_offset;
    const attr = op.getAttrAs(ir.Attribute.IntegerAttr, attr_name) orelse return 0;
    const value = attr.getValue();
    if (value < 0) return error.InvalidArtifact;
    return std.math.cast(u32, value) orelse return error.InvalidArtifact;
}

fn dynamicSharedElementByteSize(type_name: []const u8) gpu.BackendError!u32 {
    const kind = dialects.arith.scalarKindFromTypeName(type_name) orelse
        return error.InvalidArtifact;
    return choir.backends.gpu.layout.scalarByteSize(.ptx, kind);
}

fn checkAnalysisStorage(count: usize) !void {
    const policy: Budget.Limits = .{};
    const bound = try KernelizationAnalysis.baseStorageBound(policy, count);
    const bytes = try std.testing.allocator.alloc(u8, @intCast(bound));
    defer std.testing.allocator.free(bytes);
    var buffer = std.heap.FixedBufferAllocator.init(bytes);
    const base = buffer.allocator();
    const vtable: std.mem.Allocator.VTable = .{
        .alloc = base.vtable.alloc,
        .resize = std.mem.Allocator.noResize,
        .remap = std.mem.Allocator.noRemap,
        .free = std.mem.Allocator.noFree,
    };
    const allocator: std.mem.Allocator = .{ .ptr = base.ptr, .vtable = &vtable };
    const analysis = try allocator.create(KernelizationAnalysis);
    defer allocator.destroy(analysis);
    analysis.* = try KernelizationAnalysis.init(allocator, policy, null);
    defer analysis.deinit();
    try analysis.reserveKernelCapacity(count);
    try std.testing.expect(analysis.kernels.capacity >= count);
    try std.testing.expect(analysis.work_to_kernels.capacity() >= count);
    const reserved = buffer.end_index;
    for (0..count) |index| {
        try analysis.work_to_kernels.put(index, .{ .start = @intCast(index), .len = 1 });
    }
    try analysis.reserveKernelCapacity(count);
    try std.testing.expectEqual(reserved, buffer.end_index);
    try std.testing.expectEqual(count, analysis.work_to_kernels.count());
    try std.testing.expect(buffer.end_index <= bound);
    try std.testing.expect(analysis.context.exhaustedSegment() == null);
}

fn testAnalysisReservation(allocator: std.mem.Allocator) !void {
    var analysis = try KernelizationAnalysis.init(allocator, .{ .bytes = 32 * 1024 * 1024 }, null);
    defer analysis.deinit();
    try analysis.reserveKernelCapacity(257);
    try std.testing.expect(analysis.kernels.capacity >= 257);
    try std.testing.expect(analysis.work_to_kernels.capacity() >= 257);
}

fn testAnalysisContext(allocator: std.mem.Allocator) !void {
    var analysis = try KernelizationAnalysis.init(allocator, .{}, null);
    defer analysis.deinit();
    try std.testing.expectEqual(@as(usize, 0), analysis.kernelCount());
    try std.testing.expect(analysis.context.capacityUsage().operation_storage.reserved_bytes < 8 * 1024 * 1024);
    try std.testing.expect(analysis.budget.peak_reservation <= analysis.budget.capacity.bytes);
    try std.testing.expectEqual(
        @as(?ir.Context.Segment, null),
        analysis.context.exhaustedSegment(),
    );
}
