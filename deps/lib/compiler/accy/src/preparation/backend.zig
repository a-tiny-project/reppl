const std = @import("std");
const choir = @import("choir");
const bufferization = @import("bufferization/root.zig");
const accy_choir = @import("accy_choir");
const kernelization_model = @import("kernelization/model/root.zig");
const kernel_outlining = @import("outlining/root.zig");
const target_profile = @import("target.zig");

const ir = choir.ir;
const passes = choir.passes;
const accounting = passes.pass.work;

pub const backend_legalization_analysis_name = "accy-choir-backend-legalization";
pub const backend_legalization_pass_name = "accy-choir-legalize-backend";
pub const backend_legalization_pass_description =
    "Validate Accy Choir kernel candidates for backend artifact planning";

pub const BackendKernelStatus = enum {
    legal,
    missing_input_slot,
    missing_output_slot,
    dynamic_input_slot,
    dynamic_output_slot,
    illegal_output_role,
    unsupported_dtype,
};

pub const BackendKernelLegalization = struct {
    kernel_id: usize,
    status: BackendKernelStatus,
    input_count: usize,
    output_slot_id: usize,
    static_bytes: u64 = 0,

    pub fn isLegal(self: BackendKernelLegalization) bool {
        return self.status == .legal;
    }
};

pub const BackendLegalizationAnalysis = struct {
    allocator: std.mem.Allocator,
    kernels: std.ArrayListUnmanaged(BackendKernelLegalization),
    target: ?target_profile.BackendTargetProfile = null,
    legal_kernel_count: usize = 0,
    illegal_kernel_count: usize = 0,
    total_static_bytes: u64 = 0,

    pub fn init(
        allocator: std.mem.Allocator,
        target: ?target_profile.BackendTargetProfile,
    ) BackendLegalizationAnalysis {
        return .{
            .allocator = allocator,
            .kernels = .empty,
            .target = target,
        };
    }

    pub fn deinit(self: *BackendLegalizationAnalysis) void {
        self.kernels.deinit(self.allocator);
        self.* = undefined;
    }

    pub fn kernelCount(self: BackendLegalizationAnalysis) usize {
        return self.kernels.items.len;
    }

    pub fn isLegal(self: BackendLegalizationAnalysis) bool {
        return self.illegal_kernel_count == 0;
    }

    pub fn hasPipelineFailure(self: BackendLegalizationAnalysis) bool {
        return self.firstPipelineFailure() != null;
    }

    pub fn firstPipelineFailure(self: BackendLegalizationAnalysis) ?BackendKernelLegalization {
        for (self.kernels.items) |kernel| {
            if (kernel.status != .legal and kernel.status != .unsupported_dtype) return kernel;
        }
        return null;
    }

    fn addKernel(self: *BackendLegalizationAnalysis, result: BackendKernelLegalization) !void {
        const total = try accounting.add(
            self.total_static_bytes,
            if (result.isLegal()) result.static_bytes else 0,
        );
        try self.kernels.append(self.allocator, result);
        if (result.isLegal()) {
            self.legal_kernel_count += 1;
            self.total_static_bytes = total;
        } else {
            self.illegal_kernel_count += 1;
        }
    }

    pub fn firstIllegalStatus(self: BackendLegalizationAnalysis) ?BackendKernelStatus {
        for (self.kernels.items) |kernel| {
            if (!kernel.isLegal()) return kernel.status;
        }
        return null;
    }
};

const BackendWork = struct {
    input: accounting.Census,

    fn bounds(self: BackendWork) !accounting.Bounds {
        const count = self.input.operations;
        const storage = try accounting.add(
            @sizeOf(BackendLegalizationAnalysis) + @alignOf(BackendLegalizationAnalysis),
            try accounting.arrayListGrowth(BackendKernelLegalization, count),
        );
        if (storage > std.math.maxInt(usize)) return error.WorkOverflow;
        const input_units = try accounting.add(self.input.atoms, self.input.input_bytes);
        const units = try accounting.add(input_units, 1);
        const checks = try accounting.multiply(
            try accounting.add(count, 1),
            try accounting.add(self.input.values, 1),
        );
        const visits = try accounting.multiply(64, try accounting.multiply(units, checks));
        return .{
            .work = .{
                .input_bytes = self.input.input_bytes,
                .structural_visits = visits,
                .analysis_computations = 1,
                .allocation_capacity = storage,
            },
            .workspace = storage,
            .retained_storage = storage,
        };
    }
};

fn backendAnalysisWork(input: accounting.Input) !accounting.Bounds {
    if (input.options.max_threads != 1 or input.options.worker_allocator != null) {
        return error.MissingWorkContract;
    }
    return (BackendWork{ .input = try accounting.Census.inspect(input.operation) }).bounds();
}

fn backendPassWork(input: accounting.Input) !accounting.Bounds {
    const counts = try accounting.Census.inspect(input.operation);
    return .{ .work = .{ .structural_visits = try accounting.add(counts.operations, 1) } };
}

pub const backend_legalization_analysis_descriptor = passes.AnalysisDescriptor{
    .id = passes.analysisId(backend_legalization_analysis_name),
    .name = backend_legalization_analysis_name,
    .work_contract = .{
        .identity = .{ .name = backend_legalization_analysis_name, .version = 1 },
        .estimate = backendAnalysisWork,
    },
};

pub fn getBackendLegalizationAnalysis(
    pass_ctx: *passes.PassContext,
    op: *ir.Operation,
) !*BackendLegalizationAnalysis {
    const ptr = try pass_ctx.getAnalysis(
        op,
        &backend_legalization_analysis_descriptor,
        computeBackendLegalizationAnalysis,
        cleanupBackendLegalizationAnalysis,
    );
    return @ptrCast(@alignCast(ptr));
}

pub fn backendLegalizationPass() passes.Pass {
    return .{
        .name = .of(backend_legalization_pass_name),
        .description = backend_legalization_pass_description,
        .run_fn = runBackendLegalizationPass,
        .work_contract = .{
            .identity = .{ .name = backend_legalization_pass_name, .version = 1 },
            .estimate = backendPassWork,
        },
    };
}

fn runBackendLegalizationPass(pass_ctx: *passes.PassContext) passes.PassResult {
    const analysis = getBackendLegalizationAnalysis(pass_ctx, pass_ctx.op) catch |err|
        return pass_ctx.fail(err, null, "legalizing kernels for the backend");
    if (analysis.firstPipelineFailure()) |kernel|
        return pass_ctx.fail(backendKernelStatusError(kernel.status), null, backendKernelStatusMessage(kernel.status));
    pass_ctx.preserveAllAnalyses();
    return .success;
}

fn computeBackendLegalizationAnalysis(
    pass_ctx: *passes.PassContext,
    op: *ir.Operation,
) anyerror!*anyopaque {
    const outline_plan = try kernel_outlining.getKernelOutlinePlanAnalysis(pass_ctx, op);
    const buffer_plan = try bufferization.getBufferPlanAnalysis(pass_ctx, op);

    const analysis = try pass_ctx.allocator.create(BackendLegalizationAnalysis);
    const target = target_profile.readBackendTargetProfile(op);
    analysis.* = BackendLegalizationAnalysis.init(pass_ctx.allocator, target);
    errdefer {
        analysis.deinit();
        pass_ctx.allocator.destroy(analysis);
    }

    try addLegalizedKernels(pass_ctx, analysis, outline_plan, buffer_plan);

    return @ptrCast(analysis);
}

fn cleanupBackendLegalizationAnalysis(ptr: *anyopaque, allocator: std.mem.Allocator) void {
    const analysis: *BackendLegalizationAnalysis = @ptrCast(@alignCast(ptr));
    analysis.deinit();
    allocator.destroy(analysis);
}

pub fn backendKernelStatusError(status: BackendKernelStatus) anyerror {
    return switch (status) {
        .unsupported_dtype => error.CapabilityMismatch,
        else => error.IllegalKernel,
    };
}

pub fn backendKernelStatusMessage(status: BackendKernelStatus) []const u8 {
    return switch (status) {
        .legal => "legalizing a kernel the backend admits",
        .missing_input_slot => "legalizing a kernel whose input has no buffer slot",
        .missing_output_slot => "legalizing a kernel whose output has no buffer slot",
        .dynamic_input_slot => "legalizing a kernel whose input slot is dynamic",
        .dynamic_output_slot => "legalizing a kernel whose output slot is dynamic",
        .illegal_output_role => "legalizing a kernel whose output plays an illegal role",
        .unsupported_dtype => "legalizing a kernel whose element type the backend lacks",
    };
}

pub fn legalizeKernel(
    kernel: kernelization_model.KernelOutline,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    target: ?target_profile.BackendTargetProfile,
) !BackendKernelLegalization {
    var result = BackendKernelLegalization{
        .kernel_id = kernel.id,
        .status = .legal,
        .input_count = kernel.inputCount(),
        .output_slot_id = kernel.output_slot_id,
    };

    const output_slot = slotById(buffer_plan, kernel.output_slot_id) orelse {
        result.status = .missing_output_slot;
        return result;
    };
    if (!output_slot.hasStaticSize()) {
        result.status = .dynamic_output_slot;
        return result;
    }
    if (!outputSlotRoleIsLegal(output_slot.role)) {
        result.status = .illegal_output_role;
        return result;
    }
    if (target) |profile| {
        if (!profile.supportsDType(output_slot.dtype)) {
            result.status = .unsupported_dtype;
            return result;
        }
    }
    result.static_bytes = try accounting.add(result.static_bytes, output_slot.byte_size.?);

    for (kernel.input_slot_ids) |slot_id| {
        const input_slot = slotById(buffer_plan, slot_id) orelse {
            result.status = .missing_input_slot;
            return result;
        };
        if (!input_slot.hasStaticSize()) {
            result.status = .dynamic_input_slot;
            return result;
        }
        if (target) |profile| {
            if (!profile.supportsDType(input_slot.dtype)) {
                result.status = .unsupported_dtype;
                return result;
            }
        }
        result.static_bytes = try accounting.add(result.static_bytes, input_slot.byte_size.?);
    }

    return result;
}

fn addLegalizedKernels(
    pass_ctx: *passes.PassContext,
    analysis: *BackendLegalizationAnalysis,
    outline_plan: *const kernelization_model.KernelOutlinePlanAnalysis,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) !void {
    const kernels = outline_plan.kernels.items;
    if (pass_ctx.workerCount(kernels.len) > 1) {
        return try addLegalizedKernelsParallel(pass_ctx, analysis, kernels, buffer_plan);
    }
    for (kernels) |kernel| {
        try analysis.addKernel(try legalizeKernel(kernel, buffer_plan, analysis.target));
    }
}

const BackendLegalizationSlot = struct {
    result: ?(anyerror!BackendKernelLegalization) = null,
};

const BackendLegalizationBatch = struct {
    kernels: []const kernelization_model.KernelOutline,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    target: ?target_profile.BackendTargetProfile,
    slots: []BackendLegalizationSlot,
};

fn addLegalizedKernelsParallel(
    pass_ctx: *passes.PassContext,
    analysis: *BackendLegalizationAnalysis,
    kernels: []const kernelization_model.KernelOutline,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) !void {
    const slots = try pass_ctx.allocator.alloc(BackendLegalizationSlot, kernels.len);
    defer pass_ctx.allocator.free(slots);
    for (slots) |*slot| slot.* = .{};

    var batch = BackendLegalizationBatch{
        .kernels = kernels,
        .buffer_plan = buffer_plan,
        .target = analysis.target,
        .slots = slots,
    };

    try ir.threading.parallelForEachIndex(
        pass_ctx.run_options,
        kernels.len,
        &batch,
        legalizeKernelAt,
    );

    for (slots) |slot| {
        try analysis.addKernel(try (slot.result orelse unreachable));
    }
}

fn legalizeKernelAt(batch: *BackendLegalizationBatch, index: usize) void {
    batch.slots[index].result = legalizeKernel(
        batch.kernels[index],
        batch.buffer_plan,
        batch.target,
    );
}

fn slotById(
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    slot_id: usize,
) ?*const bufferization.BufferSlot {
    if (slot_id >= buffer_plan.slots.items.len) return null;
    const slot = &buffer_plan.slots.items[slot_id];
    if (slot.id != slot_id) return null;
    return slot;
}

fn outputSlotRoleIsLegal(role: bufferization.BufferRole) bool {
    return role.output or role.temporary;
}

const testing = std.testing;
const semantic = accy_choir.semantic;

fn backendTestLedger(pass: bool, visits: u64) !*choir.work.AccountingV1 {
    var allowance = choir.work.WorkVector.uniform(std.math.maxInt(u64));
    allowance.structural_visits = visits;
    const pipeline = [_]choir.work.Version{
        .{ .name = backend_legalization_pass_name, .version = 1 },
    };
    return choir.work.AccountingV1.create(testing.allocator, .{
        .allowance = allowance,
        .workspace = std.math.maxInt(u64),
        .events = 32,
    }, if (pass) &pipeline else &.{});
}

fn buildBackendModule(
    builder: *semantic.Builder,
    count: usize,
    extent: i64,
    alias: bool,
) !*semantic.SemanticModule {
    const typ = try builder.tensor(.f32, &.{extent});
    const types = try testing.allocator.alloc(ir.Type, count);
    defer testing.allocator.free(types);
    @memset(types, typ);
    const results = try testing.allocator.alloc(*ir.Value, count);
    defer testing.allocator.free(results);
    var function = try builder.beginFunction(
        "backend_work",
        if (alias) &.{typ} else &.{ typ, typ },
        types,
    );
    for (results) |*result| {
        if (alias) {
            const call = try @import("root.zig").call.kernelCall(&function, &.{function.parameter(0)}, &.{typ}, .{
                .target = "update_f32",
                .operand_effects = &.{.read_write},
                .result_aliases = &.{0},
            });
            result.* = call.getFirstResult();
        } else {
            result.* = try function.add(function.parameter(0), function.parameter(1));
        }
    }
    try function.return_(results);
    try function.finish();
    return builder.finish();
}

fn checkBackendStorage(
    op: *ir.Operation,
    ctx: *ir.Context,
    cache: *passes.AnalysisCache,
    expected: *const BackendLegalizationAnalysis,
) !void {
    const bounds = try backendAnalysisWork(.{ .operation = op });
    const fixed = @import("alloc_fixed");
    const bytes = try testing.allocator.alignedAlloc(u8, .@"64", @intCast(bounds.workspace));
    defer testing.allocator.free(bytes);
    var backing = fixed.Tracked.init(bytes);
    var retained = fixed.Monotonic.init(backing.allocator(), @max(1, bytes.len));
    const allocator = retained.allocator();
    var ctx_fixed = passes.PassContext.init(op, ctx, allocator, cache);
    defer ctx_fixed.deinit();
    const ptr = try computeBackendLegalizationAnalysis(&ctx_fixed, op);
    defer cleanupBackendLegalizationAnalysis(ptr, allocator);
    const actual: *BackendLegalizationAnalysis = @ptrCast(@alignCast(ptr));
    try testing.expectEqual(expected.legal_kernel_count, actual.legal_kernel_count);
    try testing.expectEqual(expected.illegal_kernel_count, actual.illegal_kernel_count);
    try testing.expectEqual(expected.total_static_bytes, actual.total_static_bytes);
    try testing.expectEqualDeep(expected.target, actual.target);
    try testing.expectEqualDeep(expected.kernels.items, actual.kernels.items);
    const used = if (retained.current) |*current| fixed.used(current) else 0;
    try testing.expect(!backing.exhausted);
    try testing.expect(used >= @sizeOf(BackendLegalizationAnalysis));
    try testing.expect(used <= bounds.workspace);
}

fn checkBackendBytes(count: usize, extent: i64, alias: bool, parallel: bool) !void {
    if (parallel and !choir.work.parallel.threadsSupported()) return error.SkipZigTest;
    var builder = try semantic.Builder.init(
        testing.allocator,
        semantic.Builder.ContextLimits.standard,
    );
    defer builder.deinit();
    const module = try buildBackendModule(&builder, count, extent, alias);
    defer module.deinit();
    const ledger = if (parallel) null else try backendTestLedger(false, std.math.maxInt(u64));
    defer if (ledger) |value| value.destroy();
    var cache = if (ledger) |value|
        try passes.AnalysisCache.initAccounted(testing.allocator, null, value, .{}, 8)
    else
        passes.AnalysisCache.init(testing.allocator, null);
    defer cache.deinit();
    var ctx = passes.PassContext.initWithOptions(
        module.choir_module,
        module.context(),
        testing.allocator,
        &cache,
        .{ .max_threads = if (parallel) 2 else 1 },
    );
    defer ctx.deinit();
    const outlines = try kernel_outlining.getKernelOutlinePlanAnalysis(&ctx, module.choir_module);
    const buffers = try bufferization.getBufferPlanAnalysis(&ctx, module.choir_module);
    try testing.expectEqual(count, outlines.kernelCount());
    try testing.expect(buffers.total_static_bytes > 0);
    const entries = cache.entries.count();
    const total: u128 = @as(u128, @intCast(extent)) * 4 * count * @as(u128, if (alias) 2 else 3);
    if (total <= std.math.maxInt(u64)) {
        const result = try getBackendLegalizationAnalysis(&ctx, module.choir_module);
        try testing.expectEqual(@as(u64, @intCast(total)), result.total_static_bytes);
        try testing.expectEqual(count, result.legal_kernel_count);
        if (ledger) |value| try value.producersComplete();
    } else {
        try testing.expectError(
            error.WorkOverflow,
            getBackendLegalizationAnalysis(&ctx, module.choir_module),
        );
        try testing.expectEqual(entries, cache.entries.count());
        if (ledger) |value| {
            try testing.expectEqual(.exhausted, value.view().outcome);
            try testing.expectError(
                error.TerminalWorkOutcome,
                getBackendLegalizationAnalysis(&ctx, module.choir_module),
            );
        }
    }
}

fn checkBackendAllowance(module: *semantic.SemanticModule, visits: u64, success: bool) !u64 {
    const ledger = try backendTestLedger(true, visits);
    defer ledger.destroy();
    var cache = try passes.AnalysisCache.initAccounted(
        testing.allocator,
        null,
        ledger,
        .{},
        8,
    );
    defer cache.deinit();
    var manager = passes.PassManager.init(testing.allocator);
    defer manager.deinit();
    try manager.addPass(backendLegalizationPass());
    const result = manager.runWithAnalysisCache(module.choir_module, module.context(), &cache, .{});
    var ctx = passes.PassContext.init(
        module.choir_module,
        module.context(),
        testing.allocator,
        &cache,
    );
    defer ctx.deinit();
    if (success) {
        try testing.expect(result == .success);
        try ledger.producersComplete();
        const before = ledger.view().charged;
        const analysis = try getBackendLegalizationAnalysis(&ctx, module.choir_module);
        try testing.expectEqual(@as(usize, 2), analysis.kernelCount());
        try testing.expectEqualDeep(before, ledger.view().charged);
    } else {
        try testing.expect(result == .failure);
        try testing.expectEqual(.exhausted, ledger.view().outcome);
        try testing.expectError(
            error.TerminalWorkOutcome,
            getBackendLegalizationAnalysis(&ctx, module.choir_module),
        );
    }
    return ledger.view().charged.structural_visits;
}

fn buildSharedDagModule(builder: *semantic.Builder, steps: usize) !*semantic.SemanticModule {
    const typ = try builder.tensor(.f64, &.{4});
    const flag = try builder.tensor(.i1, &.{4});
    var function = try builder.beginFunction("shared_dag", &.{ typ, typ, typ }, &.{ typ, typ });
    const values = try testing.allocator.alloc(*ir.Value, steps + 3);
    defer testing.allocator.free(values);
    for (0..3) |index| values[index] = function.parameter(index);
    for (0..steps) |step| {
        const at = step + 3;
        const a = values[at - 1];
        const b = values[at - 1 - (step * 7) % (at - 1)];
        const c = values[at - 1 - (step * 3) % @min(at - 1, 5)];
        var bytes: [4]f64 = @splat(@as(f64, @floatFromInt(step)) + 0.5);
        const literal = try function.constant(typ, std.mem.sliceAsBytes(&bytes));
        const condition = try function.compare(a, literal, flag, .lt);
        values[at] = try function.select(
            condition,
            try function.add(b, literal),
            try function.mul(c, a),
        );
    }
    try function.return_(&.{ values[steps + 2], values[steps + 1] });
    try function.finish();
    return builder.finish();
}

fn sharedDagOutlines(module: *semantic.SemanticModule) !usize {
    var cache = passes.AnalysisCache.init(testing.allocator, null);
    defer cache.deinit();
    var ctx = passes.PassContext.init(
        module.choir_module,
        module.context(),
        testing.allocator,
        &cache,
    );
    defer ctx.deinit();
    const outlines = try kernel_outlining.getKernelOutlinePlanAnalysis(&ctx, module.choir_module);
    return outlines.kernelCount();
}
