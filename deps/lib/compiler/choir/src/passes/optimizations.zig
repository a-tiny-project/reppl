const std = @import("std");
const ir = @import("core");
const rewrite = ir.rewrite;
const pass_mod = @import("pass/root.zig");
const registry_mod = @import("pipeline.zig");
const canonicalization = @import("canonicalization.zig");
const cse = @import("cse/root.zig");
const effects = @import("effects.zig");
const dialects = @import("dialects");
const promotion = @import("promotion.zig");

const PatternRewriter = rewrite.PatternRewriter;
const Pass = pass_mod.Pass;
const PassContext = pass_mod.PassContext;
const PassResult = pass_mod.PassResult;

const arith = dialects.ArithDialect;

pub const dead_code_elimination_pass_name = "choir-dce";
pub const dead_code_elimination_pass_description =
    "Dead code elimination for trivially dead operations";
pub const common_subexpression_elimination_pass_name = cse.common_subexpression_elimination_pass_name;
pub const common_subexpression_elimination_pass_description = cse.common_subexpression_elimination_pass_description;
pub const constant_folding_pass_name = "choir-const-fold";
pub const constant_folding_pass_description =
    "Constant folding for scalar arith operations";
pub const equality_saturation_pass_name = "choir-eqsat-arith";
pub const equality_saturation_pass_description =
    "Equality saturation over pure scalar arith operations";
pub const default_optimization_pipeline_name = "choir-cleanup";
pub const default_optimization_pipeline_description =
    "Run the standard Choir canonicalization and cleanup optimization pipeline";

pub fn createDeadCodeEliminationPass() Pass {
    return .{
        .name = .of(dead_code_elimination_pass_name),
        .description = dead_code_elimination_pass_description,
        .run_fn = runDeadCodeElimination,
        .mutation_scope = .isolated,
    };
}

pub const createCommonSubexpressionEliminationPass = cse.createCommonSubexpressionEliminationPass;
pub const createMemoryPromotionPass = promotion.createMemoryPromotionPass;
pub const memory_promotion_pass_name = promotion.memory_promotion_pass_name;

pub fn createConstantFoldingPass() Pass {
    return .{
        .name = .of(constant_folding_pass_name),
        .description = constant_folding_pass_description,
        .run_fn = runConstantFolding,
        .mutation_scope = .isolated,
    };
}

pub const dead_code_elimination_pass_registration = registry_mod.PassRegistration{
    .name = dead_code_elimination_pass_name,
    .description = dead_code_elimination_pass_description,
    .pass = createDeadCodeEliminationPass(),
};

pub const common_subexpression_elimination_pass_registration = cse.common_subexpression_elimination_pass_registration;

pub const constant_folding_pass_registration = registry_mod.PassRegistration{
    .name = constant_folding_pass_name,
    .description = constant_folding_pass_description,
    .pass = createConstantFoldingPass(),
};

const ArithEqualitySaturationPass = @import("saturation.zig").EGraphPass(.{
    .name = equality_saturation_pass_name,
    .description = equality_saturation_pass_description,
    .populate_rules = @import("egraph").arith.populateRules,
});

pub fn createEqualitySaturationPass() Pass {
    return ArithEqualitySaturationPass.create();
}

pub const equality_saturation_pass_registration = registry_mod.PassRegistration{
    .name = equality_saturation_pass_name,
    .description = equality_saturation_pass_description,
    .pass = createEqualitySaturationPass(),
};

pub const optimization_pass_registrations = [_]registry_mod.PassRegistration{
    canonicalization.canonicalization_pass_registration,
    constant_folding_pass_registration,
    common_subexpression_elimination_pass_registration,
    promotion.memory_promotion_pass_registration,
    equality_saturation_pass_registration,
    dead_code_elimination_pass_registration,
};

pub const default_optimization_pipeline_registration = registry_mod.PipelineRegistration{
    .name = default_optimization_pipeline_name,
    .description = default_optimization_pipeline_description,
    .build = buildDefaultOptimizationPipeline,
};

pub const optimization_pipeline_registrations = [_]registry_mod.PipelineRegistration{
    default_optimization_pipeline_registration,
};

pub fn addDefaultOptimizationPipeline(pm: *pass_mod.PassManager) !void {
    try default_optimization_pipeline_registration.addTo(&pm.root);
}

pub fn buildDefaultOptimizationPipeline(pm: *pass_mod.OpPassManager) anyerror!void {
    try pm.addPass(promotion.createMemoryPromotionPass());
    try pm.addPass(createConstantFoldingPass());
    try pm.addPass(canonicalization.createCanonicalizationPass());
    try pm.addPass(createCommonSubexpressionEliminationPass());
    try pm.addPass(createDeadCodeEliminationPass());
}

pub fn registerOptimizationPassEntries(registry: *registry_mod.PassRegistry) !void {
    for (optimization_pass_registrations) |registration| {
        try registry.registerPass(registration);
    }
    for (optimization_pipeline_registrations) |registration| {
        try registry.registerPipeline(registration);
    }
}

fn runDeadCodeElimination(ctx: *PassContext) PassResult {
    const modified = canonicalization.eliminateDeadOps(ctx);
    if (modified) {
        ctx.markModified();
    } else {
        ctx.preserveAllAnalyses();
    }
    return .success;
}

fn runConstantFolding(ctx: *PassContext) PassResult {
    var rewriter = PatternRewriter.init(ctx.allocator, ctx.ir_ctx);
    defer rewriter.deinit();

    var modified = false;
    constantFoldOnOp(ctx.op, ctx.ir_ctx, &rewriter, &modified);
    rewriter.finalize(ctx.op);

    if (modified) {
        ctx.markModified();
    } else {
        ctx.preserveAllAnalyses();
    }
    return .success;
}

fn constantFoldOnOp(
    op: *ir.Operation,
    ir_ctx: *ir.Context,
    rewriter: *PatternRewriter,
    modified: *bool,
) void {
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |current_op| {
                const next = current_op.next_op;

                if (current_op.regions.items.len > 0) {
                    constantFoldOnOp(current_op, ir_ctx, rewriter, modified);
                }

                if (tryFoldEvaluatableOp(current_op, ir_ctx, rewriter)) {
                    modified.* = true;
                } else if (tryFoldRegisteredAttributeOp(current_op, ir_ctx, rewriter)) {
                    modified.* = true;
                }

                current = next;
            }
        }
    }
}

pub const ConstValue = union(enum) {
    int: i64,
    float: f64,
    bool: bool,
};

const ScalarKind = enum {
    int,
    float,
    bool,
    other,
};

fn classifyType(ty: ir.Type) ScalarKind {
    const kind = dialects.arith.scalarKindFromType(ty) orelse return .other;
    return switch (kind) {
        .bool => .bool,
        .f16, .bf16, .f32, .f64 => .float,
        .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64, .index => .int,
    };
}

pub fn constantFromValue(value: *ir.Value) ?ConstValue {
    const def_any = value.getDefiningOp() orelse return null;
    const def_op: *ir.Operation = @ptrCast(@alignCast(def_any));
    if (!def_op.isOp(arith.ConstantOp)) return null;

    if (def_op.getAttrAs(ir.Attribute.IntegerAttr, "value")) |int_attr| {
        return .{ .int = int_attr.getValue() };
    }
    if (def_op.getAttrAs(ir.Attribute.FloatAttr, "value")) |float_attr| {
        return .{ .float = float_attr.getValue() };
    }
    if (def_op.getAttrAs(ir.Attribute.BoolAttr, "value")) |bool_attr| {
        return .{ .bool = bool_attr.getValue() };
    }
    return null;
}

fn constantFromAttribute(attr: ir.Attribute) ?ConstValue {
    if (arith.getIntValue(attr)) |int_val| return .{ .int = int_val };
    if (arith.getFloatValue(attr)) |float_val| return .{ .float = float_val };
    if (arith.getBoolValue(attr)) |bool_val| return .{ .bool = bool_val };
    return null;
}

fn inferConstant(op: *ir.Operation) ?ConstValue {
    if (!effects.permitsRepeatableExpression(op)) return null;
    return evaluateConstant(op) catch null;
}

fn evaluateConstant(op: *ir.Operation) error{OutOfMemory}!?ConstValue {
    if (op.isOp(arith.ConstantOp)) return null;
    if (op.getNumResults() != 1) return null;
    const iface = op.interface(ir.interfaces.Evaluatable) orelse return null;
    if (!iface.call(.canEval, .{})) return null;
    var evaluator = @import("eval").Evaluator.init(op.allocator, op.getContext());
    defer evaluator.deinit();
    for (op.getOperandValues()) |operand| {
        const value = constantFromValue(operand) orelse return null;
        const context = op.getContext();
        const attr = constantAttrForType(context, operand.type, value) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
        try evaluator.setValue(operand, attr);
    }
    const result = evaluator.evaluate(op) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return null,
    };
    return constantFromAttribute(result);
}

fn tryFoldEvaluatableOp(op: *ir.Operation, ir_ctx: *ir.Context, rewriter: *PatternRewriter) bool {
    if (!effects.permitsRepeatableExpression(op)) return false;
    const folded = inferConstant(op) orelse return false;
    return replaceWithConstant(op, ir_ctx, rewriter, folded);
}

fn tryFoldRegisteredAttributeOp(op: *ir.Operation, ir_ctx: *ir.Context, rewriter: *PatternRewriter) bool {
    if (!effects.permitsRepeatableExpression(op)) return false;
    const iface = op.interface(ir.interfaces.FoldOpInterface) orelse return false;

    const result_count = op.getNumResults();
    var inline_results: [1]ir.interfaces.FoldResult = undefined;
    const result_storage = if (result_count <= inline_results.len)
        inline_results[0..result_count]
    else
        rewriter.allocator.alloc(ir.interfaces.FoldResult, result_count) catch return false;
    defer if (result_count > inline_results.len) rewriter.allocator.free(result_storage);

    var folded = ir.interfaces.FoldResults.init(result_storage);
    iface.call(.fold, .{&folded}) catch return false;
    const folded_results = folded.slice();

    if (folded_results.len == 0) return false;
    if (folded_results.len != result_count) return false;

    var inline_values: [1]*ir.Value = undefined;
    const values = if (result_count <= inline_values.len)
        inline_values[0..result_count]
    else
        rewriter.allocator.alloc(*ir.Value, result_count) catch return false;
    defer if (result_count > inline_values.len) rewriter.allocator.free(values);

    for (folded_results, 0..) |folded_result, index| {
        const op_result = op.getResult(index) orelse return false;
        const constant = switch (folded_result) {
            .attribute => |attr| constantFromAttribute(attr) orelse return false,
            .value => return false,
        };
        values[index] = createConstantValue(ir_ctx, rewriter, op, op_result.type, constant) orelse return false;
    }

    rewriter.replaceOp(op, values) catch return false;
    return true;
}

fn replaceWithConstant(
    op: *ir.Operation,
    ir_ctx: *ir.Context,
    rewriter: *PatternRewriter,
    value: ConstValue,
) bool {
    const result_type = op.getResultTypes()[0];
    const result = createConstantValue(ir_ctx, rewriter, op, result_type, value) orelse return false;
    rewriter.replaceOpWithValue(op, result) catch return false;
    return true;
}

fn createConstantValue(
    ir_ctx: *ir.Context,
    rewriter: *PatternRewriter,
    before: *ir.Operation,
    result_type: ir.Type,
    value: ConstValue,
) ?*ir.Value {
    const attr = constantAttrForType(ir_ctx, result_type, value) catch return null;

    rewriter.setInsertionPointBefore(before);
    var state = ir.Operation.State.init(arith.ConstantOp.operation_name, before.location);
    state.addTypes(&.{result_type});
    const uses_properties = state.setPropertiesAttrIfRegistered(ir_ctx, attr) catch return null;
    const const_op = rewriter.create(state) catch return null;
    if (!uses_properties) const_op.setAttr("value", attr) catch return null;
    return const_op.getResult(0);
}

fn constantAttrForType(
    ir_ctx: *ir.Context,
    ty: ir.Type,
    value: ConstValue,
) !ir.Attribute {
    return switch (classifyType(ty)) {
        .int => switch (value) {
            .int => |v| try arith.getIntAttr(ir_ctx, v),
            else => error.InvalidConstant,
        },
        .float => switch (value) {
            .float => |v| try arith.getFloatAttr(ir_ctx, v),
            else => error.InvalidConstant,
        },
        .bool => switch (value) {
            .bool => |v| try arith.getBoolAttr(ir_ctx, v),
            else => error.InvalidConstant,
        },
        else => error.InvalidConstant,
    };
}
