const std = @import("std");
const gpu_abi = @import("gpu_abi");
const choir = @import("choir");
const lowering = @import("root.zig");
const preparation = @import("../../root.zig");
const product_mod = @import("../model/root.zig");
const common = lowering.common;
const elementwise = lowering.elementwise;
const shape_lowering = lowering.shape_lowering;
const dot = lowering.dot;
const reduction = lowering.reduction;
const row_pipeline = lowering.row_pipeline;
const iterate_lowering = lowering.iterate_lowering;
const flash_attention = lowering.flash_attention;
const scan_lowering = lowering.scan_lowering;
const ir = choir.ir;
const passes = choir.passes;
const bufferization = preparation.bufferization;
const kernel_outlining = preparation.outlining;
const schedule_planning = preparation.schedule;
const shape_analysis = preparation.shape;
const KernelizationAnalysis = product_mod.KernelizationAnalysis;
const LoweredKernel = product_mod.BuildingKernel;

pub const kernelization_analysis_name = "accy-choir-kernelization-plan";
pub const kernelization_pass_name = "accy-choir-plan-kernelization";
pub const kernelization_pass_description =
    "Lower scheduled Accy tensor work to kernel-language programs";

pub const kernelization_analysis_descriptor = passes.AnalysisDescriptor{
    .id = passes.analysisId(kernelization_analysis_name),
    .name = kernelization_analysis_name,
    .work_contract = .{
        .identity = .{ .name = kernelization_analysis_name, .version = 21 },
        .estimate = lowering.work.analysis,
    },
};

pub fn getKernelizationAnalysis(
    pass_ctx: *passes.PassContext,
    op: *ir.Operation,
) !*KernelizationAnalysis {
    const analysis = try cachedAnalysis(pass_ctx, op);
    if (analysis.failure != null) return error.KernelContextCapacity;
    return analysis;
}

fn cachedAnalysis(pass_ctx: *passes.PassContext, op: *ir.Operation) !*KernelizationAnalysis {
    return analysisWithCompute(pass_ctx, op, computeKernelizationAnalysis);
}

fn analysisWithCompute(pass_ctx: *passes.PassContext, op: *ir.Operation, compute: *const fn (*passes.PassContext, *ir.Operation) anyerror!*anyopaque) !*KernelizationAnalysis {
    const ptr = try pass_ctx.getAnalysis(
        op,
        &kernelization_analysis_descriptor,
        compute,
        cleanupKernelizationAnalysis,
    );
    return @ptrCast(@alignCast(ptr));
}

pub fn kernelizationPass() passes.Pass {
    return .{
        .name = .of(kernelization_pass_name),
        .description = kernelization_pass_description,
        .run_fn = runKernelizationPass,
        .work_contract = .{
            .identity = .{ .name = kernelization_pass_name, .version = 21 },
            .estimate = lowering.work.pass,
        },
    };
}

fn runKernelizationPass(pass_ctx: *passes.PassContext) passes.PassResult {
    return runKernelizationPassWithCompute(pass_ctx, computeKernelizationAnalysis);
}

fn runKernelizationPassWithCompute(pass_ctx: *passes.PassContext, compute: *const fn (*passes.PassContext, *ir.Operation) anyerror!*anyopaque) passes.PassResult {
    const analysis = analysisWithCompute(pass_ctx, pass_ctx.op, compute) catch |err|
        return pass_ctx.fail(err, null, "kernelizing the scheduled plan");
    if (analysis.failure) |failure| {
        const plan = schedule_planning.getSchedulePlanAnalysis(pass_ctx, pass_ctx.op) catch |err| return pass_ctx.fail(err, null, "reading the refused kernel's work item");
        const operation = if (failure.work_item_id) |id| (workItemById(plan, id) orelse return pass_ctx.fail(error.MissingScheduleWorkItem, null, "reading the refused work item")).root else pass_ctx.op;
        analysis.failure_cause = failure.cause(operation);
        const cause = &analysis.failure_cause.?;
        const excess = &cause.excess.?;
        return pass_ctx.failExceeding(cause.err, operation, cause.message.slice(), .{ .bound = excess.bound.slice(), .limit = excess.limit, .in_use = excess.in_use, .request = excess.request });
    }
    if (targetPolicy(pass_ctx.op).math_tier != .exact and analysis.refusals.items.len != 0) {
        const refusal = &analysis.refusals.items[0];
        const plan = schedule_planning.getSchedulePlanAnalysis(pass_ctx, pass_ctx.op) catch |err|
            return pass_ctx.fail(err, null, "reading the refused kernel's work item");
        const work = workItemById(plan, refusal.work_item_id).?;
        if (refusal.excess) |*excess| return pass_ctx.failExceeding(refusal.kind.err(), work.root, refusal.message.slice(), .{
            .bound = excess.bound.slice(),
            .limit = excess.limit,
            .in_use = excess.in_use,
            .request = excess.request,
        });
        return pass_ctx.fail(refusal.kind.err(), work.root, refusal.message.slice());
    }
    pass_ctx.preserveAllAnalyses();
    return .success;
}

fn computeKernelizationAnalysis(
    pass_ctx: *passes.PassContext,
    op: *ir.Operation,
) anyerror!*anyopaque {
    return computeKernelizationAnalysisWithLimits(pass_ctx, op, .{});
}

fn computeKernelizationAnalysisWithLimits(pass_ctx: *passes.PassContext, op: *ir.Operation, limits: product_mod.Budget.Limits) anyerror!*anyopaque {
    if (op.context != pass_ctx.ir_ctx) return error.InvalidArtifact;
    const schedule_plan = try schedule_planning.getSchedulePlanAnalysis(pass_ctx, op);
    const outline_plan = try kernel_outlining.getKernelOutlinePlanAnalysis(pass_ctx, op);
    const buffer_plan = try bufferization.getBufferPlanAnalysis(pass_ctx, op);
    const shape_plan = try shape_analysis.getShapeLayoutAnalysis(pass_ctx, op);
    const proofs = try preparation.requirements.getIfRequired(pass_ctx, op);
    const policy = targetPolicy(op);
    try preparation.target.validateNumericalProfile(
        preparation.readBackendTargetProfile(op),
        policy.numerical_profile,
        pass_ctx.ir_ctx.arithmetic_policy,
    );
    const scan_schedules = preparation.target.readGeneratedScanSchedules(op);
    const row_pipeline_schedules = preparation.target.readGeneratedRowPipelineSchedules(op);

    const analysis = try pass_ctx.allocator.create(KernelizationAnalysis);
    var report: product_mod.InitReport = .{};
    analysis.* = KernelizationAnalysis.init(
        pass_ctx.allocator,
        limits,
        &report,
    ) catch |err| {
        pass_ctx.allocator.destroy(analysis);
        if (report.cause(op)) |cause| return pass_ctx.reportAnalysisFailure(op, cause);
        return common.mapKernelBuildError(err);
    };
    errdefer {
        analysis.deinit();
        pass_ctx.allocator.destroy(analysis);
    }

    analysis.arithmetic = pass_ctx.ir_ctx.arithmetic_policy;

    var kernel_capacity = outline_plan.kernels.items.len;
    for (outline_plan.kernels.items) |outline| {
        const work = workItemById(schedule_plan, outline.work_item_id) orelse
            return error.MissingScheduleWorkItem;
        if (outline.kind == .shape and
            shape_lowering.isScatterKernel(shape_lowering.kernelForOperation(work.ops[0])))
        {
            kernel_capacity += @import("../../../kernel/root.zig").indexing.max_stage_count - 1;
        }
    }
    analysis.reserveKernelCapacity(kernel_capacity) catch |err| {
        if (analysis.captureSetupRefusal(.kernel_containers)) return @ptrCast(analysis);
        return err;
    };
    const source_allocator = analysis.allocator;
    var control_source = createControlSource(source_allocator, op, buffer_plan, outline_plan) catch |err| {
        if (analysis.captureSetupRefusal(.control_source)) return @ptrCast(analysis);
        return err;
    };
    defer if (control_source) |*source| source.deinit();

    for (outline_plan.kernels.items) |outline| {
        const work = workItemById(schedule_plan, outline.work_item_id) orelse
            return error.MissingScheduleWorkItem;
        analysis.budget.refusal = null;
        analysis.decode_refusal = null;
        var refusal: ?passes.PassCause = null;
        var failure_detail: ?lowering.builder.FailureDetail = null;
        lowerScheduledWork(
            analysis.budget.bodyAllocator(),
            analysis,
            outline,
            work.*,
            buffer_plan,
            shape_plan,
            proofs,
            policy.format,
            policy.math_tier,
            policy.numerical_profile,
            scan_schedules,
            row_pipeline_schedules,
            if (control_source) |*source| source else null,
            &refusal,
            &failure_detail,
        ) catch |err| {
            if (analysis.captureCapacityRefusal(work.id)) {
                analysis.releaseContext();
                analysis.budget.cancelBody();
                break;
            }
            analysis.releaseContext();
            analysis.budget.cancelBody();
            switch (err) {
                error.UnsupportedOperation, error.UnsupportedArtifactFormat, error.CapabilityMismatch => try analysis.refusals.append(analysis.allocator, .of(work.id, refusal orelse refusalCause(err, outline, work.*, policy.format, failure_detail))),
                else => return pass_ctx.reportAnalysisFailure(
                    work.root,
                    refusal orelse refusalCause(err, outline, work.*, policy.format, failure_detail),
                ),
            }
        };
    }

    return @ptrCast(analysis);
}

fn createControlSource(
    allocator: std.mem.Allocator,
    root: *ir.Operation,
    buffers: *const bufferization.BufferPlanAnalysis,
    outlines: *const product_mod.KernelOutlinePlanAnalysis,
) !?preparation.control.source.Product {
    if (!try preparation.control.source.containsControlled(root)) return null;
    return try preparation.control.source.build(allocator, root, buffers, outlines.kernels.items);
}

const TargetPolicy = struct {
    format: ?gpu_abi.ArtifactFormat,
    math_tier: gpu_abi.MathTier,
    numerical_profile: preparation.NumericalProfile,
};

fn targetPolicy(op: *ir.Operation) TargetPolicy {
    const numerical_profile = preparation.readNumericalProfile(op) orelse .reproducible;
    const profile = preparation.readBackendTargetProfile(op) orelse
        return .{ .format = null, .math_tier = .exact, .numerical_profile = numerical_profile };
    return .{
        .format = profile.artifact_format,
        .math_tier = profile.math_tier,
        .numerical_profile = numerical_profile,
    };
}

fn lowerControlBatch(
    allocator: std.mem.Allocator,
    analysis: *KernelizationAnalysis,
    work: schedule_planning.ScheduleWorkItem,
) !void {
    std.debug.assert(work.kind == .control_store);
    const capacity = preparation.target.controlStoreBatchCapacity();
    std.debug.assert(capacity > 0);
    var start: usize = 0;
    while (start < work.copies.len) {
        const count = @min(capacity, work.copies.len - start);
        var owned = try lowering.control_store.lower(
            allocator,
            try analysis.constructionContext(analysis.arithmetic),
            work,
            start,
            count,
        );
        var transferred = false;
        errdefer if (!transferred) owned.deinit(allocator);
        try product_mod.addKernel(analysis, owned);
        transferred = true;
        start += count;
    }
    std.debug.assert(start == work.copies.len);
}

fn lowerControlAddresses(
    allocator: std.mem.Allocator,
    kernel: *product_mod.BuildingKernel,
    work: schedule_planning.ScheduleWorkItem,
    outline: product_mod.KernelOutline,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    source: ?*const preparation.control.source.Product,
) !void {
    const product = source orelse return;
    var buffers: usize = 0;
    for (kernel.program.params()) |param| buffers += @intFromBool(param == .buffer);
    const moving = try allocator.alloc(bool, buffers);
    defer allocator.free(moving);
    if (kernel.pipeline_binding) |stage| {
        if (stage.buffers.len > moving.len) return error.InvalidArtifact;
        @memset(moving, false);
        for (stage.buffers, 0..) |reference, bank| {
            const slot = try preparation.control.source.pipelineSlot(outline, work, buffer_plan, reference);
            moving[bank] = product.moving[slot];
        }
    } else {
        product.movingBanks(outline.id, kernel.control_inputs, moving);
    }
    if (std.mem.indexOfScalar(bool, moving, true) == null) {
        if (kernel.pipeline_binding != null) return;
        var parent = work.root.getParentOp();
        while (parent) |ancestor| : (parent = ancestor.getParentOp()) {
            if (preparation.control.source.isControlled(ancestor)) break;
        } else return;
    }
    lowering.address.lower(
        allocator,
        kernel,
        outline.output_slot_id,
        if (kernel.pipeline_binding == null) product.row_stores else &.{},
        moving,
    ) catch |err| switch (err) {
        error.StaticControlBuffer,
        error.UnsupportedControlAccess,
        error.UnsupportedControlOutput,
        error.UnsupportedControlStoreAtomic,
        => return error.UnsupportedOperation,
        else => return common.mapKernelBuildError(err),
    };
}

fn cleanupKernelizationAnalysis(ptr: *anyopaque, allocator: std.mem.Allocator) void {
    const analysis: *KernelizationAnalysis = @ptrCast(@alignCast(ptr));
    analysis.deinit();
    allocator.destroy(analysis);
}

fn refusalCause(
    err: anyerror,
    outline: product_mod.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    format: ?gpu_abi.ArtifactFormat,
    failure_detail: ?lowering.builder.FailureDetail,
) passes.PassCause {
    var buffer: [384]u8 = undefined;
    const target_name = if (format) |value| @tagName(value) else "an unspecified target";
    const message = if (failure_detail) |detail| blk: {
        if (detail.raw_error != err) {
            break :blk std.fmt.bufPrint(&buffer, "{s} kernel of {s}: {s} ({s}: {s}) while lowering for {s}", .{
                @tagName(outline.kind),
                @tagName(work.dtype),
                @errorName(err),
                @tagName(detail.stage),
                @errorName(detail.raw_error),
                target_name,
            }) catch buffer[0..];
        }
        break :blk std.fmt.bufPrint(&buffer, "{s} kernel of {s}: {s} ({s}) while lowering for {s}", .{
            @tagName(outline.kind),
            @tagName(work.dtype),
            @errorName(err),
            @tagName(detail.stage),
            target_name,
        }) catch buffer[0..];
    } else std.fmt.bufPrint(&buffer, "{s} kernel of {s}: {s} while lowering for {s}", .{
        @tagName(outline.kind),
        @tagName(work.dtype),
        @errorName(err),
        target_name,
    }) catch buffer[0..];
    return passes.PassCause.of(.{ .err = err, .operation = work.root, .message = message });
}

fn lowerScheduledWork(
    allocator: std.mem.Allocator,
    analysis: *KernelizationAnalysis,
    outline: product_mod.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    shape_plan: *const shape_analysis.ShapeLayoutAnalysis,
    proofs: ?*const preparation.requirements.Analysis,
    format: ?gpu_abi.ArtifactFormat,
    math_tier: gpu_abi.MathTier,
    numerical_profile: preparation.NumericalProfile,
    scan_schedules: ?[]const u8,
    row_pipeline_schedules: ?[]const u8,
    control_source: ?*const preparation.control.source.Product,
    refusal: *?passes.PassCause,
    failure_detail: ?*?lowering.builder.FailureDetail,
) !void {
    _ = try analysis.constructionContext(analysis.arithmetic);
    const start = analysis.kernels.items.len;
    errdefer {
        for (analysis.kernels.items[start..]) |*kernel| kernel.deinit(allocator);
        analysis.kernels.shrinkRetainingCapacity(start);
        _ = analysis.work_to_kernels.remove(work.id);
    }
    const shape_kind = if (outline.kind == .shape)
        shape_lowering.kernelForOperation(work.ops[0])
    else
        null;
    if (shape_kind == .scatter or shape_kind == .scatter_add) {
        const indexing_body = @import("../../../kernel/root.zig").indexing;
        const geometry = try shape_lowering.scatterGeometry(work, buffer_plan);
        const stages = if (shape_kind == .scatter)
            indexing_body.setStages(geometry)
        else
            indexing_body.addStages(geometry, work.dtype, format);
        for (stages) |stage| {
            var owned = try shape_lowering.lowerStage(
                allocator,
                try analysis.constructionContext(analysis.arithmetic),
                outline,
                work,
                buffer_plan,
                geometry,
                stage,
                format,
            );
            var transferred = false;
            errdefer if (!transferred) owned.deinit(allocator);
            try lowerControlAddresses(allocator, &owned, work, outline, buffer_plan, control_source);
            try product_mod.addKernel(analysis, owned);
            transferred = true;
        }
        return;
    }
    if (work.kind == .control_store) {
        try lowerControlBatch(allocator, analysis, work);
        return;
    }
    var owned = try lowerKernelStrict(
        allocator,
        analysis.context,
        outline,
        work,
        buffer_plan,
        shape_plan,
        proofs,
        format,
        math_tier,
        numerical_profile,
        scan_schedules,
        row_pipeline_schedules,
        refusal,
        failure_detail,
    );
    var transferred = false;
    errdefer if (!transferred) owned.deinit(allocator);
    try lowerControlAddresses(allocator, &owned, work, outline, buffer_plan, control_source);
    try product_mod.addKernel(analysis, owned);
    transferred = true;
}

fn lowerKernelStrict(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    outline: product_mod.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    shape_plan: *const shape_analysis.ShapeLayoutAnalysis,
    proofs: ?*const preparation.requirements.Analysis,
    format: ?gpu_abi.ArtifactFormat,
    math_tier: gpu_abi.MathTier,
    numerical_profile: preparation.NumericalProfile,
    scan_schedules: ?[]const u8,
    row_pipeline_schedules: ?[]const u8,
    refusal: *?passes.PassCause,
    failure_detail: ?*?lowering.builder.FailureDetail,
) common.LoweringError!LoweredKernel {
    return switch (outline.kind) {
        .control_store => unreachable,
        .elementwise => elementwise.lower(
            allocator,
            ir_ctx,
            outline,
            work,
            buffer_plan,
            shape_plan,
            proofs,
            format,
            failure_detail,
        ),
        .shape => shape_lowering.lower(allocator, ir_ctx, outline, work, buffer_plan),
        .dot_general => dot.lower(allocator, ir_ctx, outline, work, buffer_plan, format, math_tier, numerical_profile, failure_detail),
        .reduction => reduction.lower(allocator, ir_ctx, outline, work, buffer_plan, format, numerical_profile, refusal, failure_detail),
        .row_pipeline => row_pipeline.lower(
            allocator,
            ir_ctx,
            outline,
            work,
            buffer_plan,
            format,
            numerical_profile,
            row_pipeline_schedules,
            failure_detail,
        ),
        .iterate => iterate_lowering.lower(allocator, ir_ctx, outline, work, buffer_plan),
        .flash_attention => flash_attention.lower(
            allocator,
            ir_ctx,
            outline,
            work,
            buffer_plan,
            format,
            failure_detail,
        ),
        .scan => scan_lowering.lower(
            allocator,
            ir_ctx,
            outline,
            work,
            buffer_plan,
            format,
            numerical_profile,
            scan_schedules,
            refusal,
        ),
        .kernel_call => error.UnsupportedOperation,
    };
}

fn workItemById(
    schedule_plan: *const schedule_planning.SchedulePlanAnalysis,
    work_item_id: usize,
) ?*const schedule_planning.ScheduleWorkItem {
    if (work_item_id < schedule_plan.work_items.items.len) {
        const work = &schedule_plan.work_items.items[work_item_id];
        if (work.id == work_item_id) return work;
    }
    for (schedule_plan.work_items.items) |*work| {
        if (work.id == work_item_id) return work;
    }
    return null;
}

fn testInitializationRefusal(comptime registration: bool) !void {
    const Callback = struct {
        fn quota() !usize {
            const charged_limits: product_mod.Budget.Limits = .{
                .external_bytes = @sizeOf(KernelizationAnalysis),
                .external_alignment = .fromByteUnits(@alignOf(KernelizationAnalysis)),
            };
            if (!registration) return (try product_mod.Budget.Capacity.overhead(charged_limits)).reservation;
            const budget = try product_mod.Budget.Owner.create(std.testing.allocator, charged_limits);
            defer budget.destroy();
            const context = try budget.allocator().create(ir.Context);
            defer budget.allocator().destroy(context);
            context.* = try ir.Context.initGrowing(budget.bodyAllocator(), ir.Context.Limits.standard.resource_schemas);
            defer context.deinit(budget.bodyAllocator());
            return budget.reservation;
        }

        fn compute(ctx: *passes.PassContext, root: *ir.Operation) anyerror!*anyopaque {
            return computeKernelizationAnalysisWithLimits(ctx, root, .{ .bytes = try quota() });
        }
    };
    const allocator = std.testing.allocator;
    const semantic = @import("accy_choir").semantic;
    var builder = try semantic.Builder.init(allocator, .standard);
    defer builder.deinit();
    const scalar = try builder.tensor(.f32, &.{});
    var function = try builder.beginFunction("init_quota", &.{scalar}, &.{scalar});
    try function.return_(&.{try function.neg(function.parameter(0))});
    try function.finish();
    const module = try builder.finish();
    defer module.deinit();
    var cache = passes.AnalysisCache.init(allocator, null);
    var cache_live = true;
    defer if (cache_live) cache.deinit();
    var context = passes.PassContext.init(module.choir_module, module.context(), allocator, &cache);
    defer context.deinit();
    var report: product_mod.InitReport = .{};
    var unexpected: ?KernelizationAnalysis = KernelizationAnalysis.init(allocator, .{ .bytes = try Callback.quota() }, &report) catch null;
    if (unexpected) |*analysis| {
        analysis.deinit();
        return error.TestExpectedRefusal;
    }
    const expected = report.cause(module.choir_module).?;
    const failure = failure: {
        _ = context.getAnalysis(module.choir_module, &kernelization_analysis_descriptor, Callback.compute, cleanupKernelizationAnalysis) catch |err| break :failure switch (context.fail(err, module.choir_module, "kernelizing the scheduled plan")) {
            .failure => |value| passes.PassCause.of(value),
            else => return error.TestExpectedRefusal,
        };
        return error.TestExpectedRefusal;
    };
    const cached_failure = switch (runKernelizationPassWithCompute(&context, Callback.compute)) {
        .failure => |value| passes.PassCause.of(value),
        else => return error.TestExpectedRefusal,
    };
    cache.deinit();
    cache_live = false;
    try std.testing.expectEqual(error.KernelContextCapacity, failure.err);
    try std.testing.expectEqualDeep(expected, failure);
    try std.testing.expectEqualDeep(expected, cached_failure);
    try std.testing.expect(!failure.message.truncated);
    try std.testing.expect(std.mem.indexOf(u8, failure.message.slice(), @tagName(report.stage)) != null);
    try std.testing.expect(std.mem.indexOf(u8, failure.message.slice(), @errorName(report.err.?)) != null);
    try std.testing.expect(failure.excess != null);
    try std.testing.expectEqual(try Callback.quota(), failure.excess.?.limit);
    if (registration) {
        try std.testing.expectEqual(.dialect_registration, report.stage);
        try std.testing.expectEqual(product_mod.Budget.Term.transient, report.refusal.?.term);
    } else {
        try std.testing.expectEqual(@sizeOf(ir.Context), failure.excess.?.request);
    }
}
