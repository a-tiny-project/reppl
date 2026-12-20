const choir = struct {
    pub const backends = @import("../root.zig");
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
    pub const passes = @import("passes");
};
const gpu = @import("dialects").gpu;
const spirv = @import("spirv/root.zig");
const nvptx = @import("nvptx/root.zig");

const ir = choir.ir;
const rewrite = ir.rewrite;
const passes = choir.passes;
const backends = choir.backends;

pub const gpu_to_spirv_pipeline_name = "gpu-to-spirv-pipeline";
pub const gpu_to_spirv_pipeline_description = "Lower the GPU dialect to the SPIR-V target dialect";

pub const gpu_to_nvptx_pipeline_name = "gpu-to-nvptx-pipeline";
pub const gpu_to_nvptx_pipeline_description = "Lower the GPU dialect to the NVPTX target dialect";

pub const target_lowering_pipeline_name = "gpu-target-lowering";

pub const TargetLowering = enum {
    spirv,
    nvptx,
};

pub fn conversionPatternSpec(root_op_name: []const u8) rewrite.RewritePatternSpec {
    return .{
        .name = root_op_name,
        .root_op_name = root_op_name,
    };
}

pub fn conversionPatternSpecs(comptime entries: anytype) [entries.len]rewrite.RewritePatternSpec {
    comptime {
        var out: [entries.len]rewrite.RewritePatternSpec = undefined;
        for (entries, 0..) |entry, index| {
            out[index] = entry.spec;
        }
        return out;
    }
}

pub fn containsIllegalOps(op: *ir.Operation, target: *const passes.ConversionTarget) bool {
    if (target.isIllegal(op)) return true;
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |child| {
                if (containsIllegalOps(child, target)) return true;
                current = child.next_op;
            }
        }
    }
    return false;
}

pub fn getDimensionAttr(op: *const ir.Operation) ?gpu.Dimension {
    const dialect_attr = op.getAttrAs(ir.Attribute.DialectAttr, "dim") orelse return null;
    return gpu.Dimension.fromString(dialect_attr.payload);
}

pub fn getScopeAttr(op: *const ir.Operation) ?gpu.Scope {
    const dialect_attr = op.getAttrAs(ir.Attribute.DialectAttr, "scope") orelse return null;
    return gpu.Scope.fromString(dialect_attr.payload);
}

pub fn runTargetConversion(
    ctx: *passes.PassContext,
    comptime dialect_spec: ir.dialects.DialectSpec,
    target_spec: backends.TargetSpec,
    entries: []const backends.ConversionPatternEntry,
    load_msg: []const u8,
    legality_msg: []const u8,
    pattern_msg: []const u8,
) passes.PassResult {
    ir.dialects.loadDialectSpec(ctx.ir_ctx, dialect_spec) catch |err|
        return ctx.fail(err, null, load_msg);

    var target = passes.ConversionTarget.init(ctx.allocator);
    defer target.deinit();
    target_spec.applyLegality(&target) catch |err|
        return ctx.fail(err, null, legality_msg);

    const had_illegal_ops = containsIllegalOps(ctx.op, &target);

    var patterns = rewrite.RewritePatternSet.init(ctx.allocator);
    defer patterns.deinit();

    for (entries) |entry| {
        patterns.add(rewrite.RewritePattern.init(entry.spec, entry.rewrite)) catch |err|
            return ctx.fail(err, null, pattern_msg);
    }

    const result = passes.conversion.applyFullConversion(ctx.allocator, ctx.ir_ctx, ctx.op, &target, &patterns);
    if (result == .failure) return result;

    if (had_illegal_ops) ctx.markModified();
    return .success;
}

pub fn recordPassFailure(
    module: *ir.Operation,
    pm: *const passes.PassManager,
    failure: passes.PipelineFailure,
    default_pass_name: []const u8,
    out_cause: ?*?passes.PassCause,
) void {
    if (out_cause) |slot| {
        if (failure.cause) |cause| {
            slot.* = cause;
        } else {
            const target_name = failure.target_op_name.slice();
            const pass_name = if (failure.pass_name) |*name| name.slice() else default_pass_name;
            var cause = passes.PassCause.named(
                failure.verifier_error orelse error.CompilationFailed,
                pass_name,
            );
            if (target_name.len != 0) cause.operation_name = .of(target_name);
            slot.* = cause;
        }
    }
    const reproducer = pm.getLastFailureReproducer();
    const pipeline_text = if (reproducer) |captured| captured.pipeline else target_lowering_pipeline_name;
    const pass_name = if (failure.pass_name) |*name| name.slice() else "dependency preparation";
    const cause_op = if (failure.cause) |*cause|
        if (cause.operation_name) |*name| name.slice() else "-"
    else
        "-";
    const cause_message = if (failure.cause) |*cause|
        cause.message.slice()
    else
        "GPU target lowering failed";
    const error_name: ?[]const u8 = if (failure.cause) |cause|
        @errorName(cause.err)
    else if (failure.verifier_error) |err|
        @errorName(err)
    else
        null;
    const metadata = [_]ir.diagnostics.Metadata{
        .{ .name = "pipeline", .value = pipeline_text },
        .{ .name = "kind", .value = @tagName(failure.kind) },
        .{ .name = "pass", .value = pass_name },
        .{ .name = "target", .value = failure.target_op_name.slice() },
        .{ .name = "at", .value = cause_op },
        .{ .name = "ir", .value = if (reproducer) |captured| captured.ir else "-" },
    };
    var diagnostic = module.getContext().emitDiagnostic(.{
        .severity = .err,
        .location = module.getLoc(),
        .operation = module,
        .message = cause_message,
        .error_name = error_name,
        .metadata = &metadata,
    });
    defer diagnostic.deinit();
    _ = diagnostic.emit() catch {};
}

const Stage = struct {
    lowering: TargetLowering,
    target_spec: backends.TargetSpec,
    pass_registration: passes.PassRegistration,
    pipeline_registration: passes.PipelineRegistration,
};

fn buildGpuToSpirvPipeline(pm: *passes.OpPassManager) anyerror!void {
    try pm.addPass(spirv.createGpuToSpirvPass());
}

fn buildGpuToNvptxPipeline(pm: *passes.OpPassManager) anyerror!void {
    try pm.addPass(nvptx.createGpuToNvptxPass());
}

pub const gpu_to_spirv_pipeline_registration = passes.PipelineRegistration{
    .name = gpu_to_spirv_pipeline_name,
    .description = gpu_to_spirv_pipeline_description,
    .build = buildGpuToSpirvPipeline,
};

pub const gpu_to_nvptx_pipeline_registration = passes.PipelineRegistration{
    .name = gpu_to_nvptx_pipeline_name,
    .description = gpu_to_nvptx_pipeline_description,
    .build = buildGpuToNvptxPipeline,
};

fn targetSpecWithPipeline(
    spec: backends.TargetSpec,
    pipeline_registration: passes.PipelineRegistration,
) backends.TargetSpec {
    var target_spec = spec;
    target_spec.pipeline_name = pipeline_registration.name;
    target_spec.pipeline_description = pipeline_registration.description;
    return target_spec;
}

const stages = [_]Stage{
    .{
        .lowering = .spirv,
        .target_spec = targetSpecWithPipeline(spirv.target_spec, gpu_to_spirv_pipeline_registration),
        .pass_registration = spirv.pass_registration,
        .pipeline_registration = gpu_to_spirv_pipeline_registration,
    },
    .{
        .lowering = .nvptx,
        .target_spec = targetSpecWithPipeline(nvptx.target_spec, gpu_to_nvptx_pipeline_registration),
        .pass_registration = nvptx.pass_registration,
        .pipeline_registration = gpu_to_nvptx_pipeline_registration,
    },
};

fn passRegistrations() [stages.len]passes.PassRegistration {
    comptime {
        var registrations: [stages.len]passes.PassRegistration = undefined;
        for (stages, 0..) |stage, index| {
            registrations[index] = stage.pass_registration;
        }
        return registrations;
    }
}

fn pipelineRegistrations() [stages.len]passes.PipelineRegistration {
    comptime {
        var registrations: [stages.len]passes.PipelineRegistration = undefined;
        for (stages, 0..) |stage, index| {
            registrations[index] = stage.pipeline_registration;
        }
        return registrations;
    }
}

fn stageFor(lowering: TargetLowering) Stage {
    return switch (lowering) {
        .spirv => stages[0],
        .nvptx => stages[1],
    };
}

fn specs() [stages.len]backends.TargetSpec {
    comptime {
        var registrations: [stages.len]backends.TargetSpec = undefined;
        for (stages, 0..) |stage, index| {
            registrations[index] = stage.target_spec;
        }
        return registrations;
    }
}

pub const pass_registrations = passRegistrations();
pub const pipeline_registrations = pipelineRegistrations();
pub const target_specs = specs();
pub const spirv_target_spec = target_specs[0];
pub const nvptx_target_spec = target_specs[1];
pub const target_lowering_stage_count = stages.len;
pub const target_spec_count = target_specs.len;
pub const target_lowering_pass_count = pass_registrations.len;
pub const target_lowering_pipeline_count = pipeline_registrations.len;

pub fn targetLoweringPassName(index: usize) []const u8 {
    return stages[index].pass_registration.name;
}

pub fn targetLoweringPipelineName(index: usize) []const u8 {
    return stages[index].pipeline_registration.name;
}

pub fn targetLoweringTargetDialectName(index: usize) []const u8 {
    return stages[index].target_spec.target_dialect_name;
}

pub fn targetLoweringSpec(index: usize) backends.TargetSpec {
    return target_specs[index];
}

pub fn addGpuToSpirvPipeline(pm: *passes.PassManager) !void {
    try gpu_to_spirv_pipeline_registration.addTo(&pm.root);
}

pub fn addGpuToNvptxPipeline(pm: *passes.PassManager) !void {
    try gpu_to_nvptx_pipeline_registration.addTo(&pm.root);
}

pub fn addTargetLoweringPipeline(pm: *passes.PassManager, lowering: TargetLowering) !void {
    try stageFor(lowering).pipeline_registration.addTo(&pm.root);
}
