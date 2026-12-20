const std = @import("std");
const ir = @import("core");
const egraph = @import("root.zig");
const arith = @import("dialects").arith;
const ArithDialect = arith.ArithDialect;

const folds = arith.folds.Folds(ArithDialect);

fn classifyEGraphType(ty: ir.Type) egraph.TypeClass {
    if (folds.isBoolType(ty)) return .boolean;
    if (folds.isIntegerLikeType(ty)) return .integer;
    const type_name = ty.getDialectTypeName() orelse return .other;
    if (std.mem.eql(u8, type_name, arith.type_names.float16) or
        std.mem.eql(u8, type_name, arith.type_names.float32) or
        std.mem.eql(u8, type_name, arith.type_names.float64))
    {
        return .float;
    }
    return .other;
}

pub fn constantModel() egraph.ConstantModel {
    return .{
        .op_name = ArithDialect.ConstantOp.operation_name,
        .classify = classifyEGraphType,
        .storage = .properties,
    };
}

pub fn costModel() egraph.CostModel {
    return .{
        .operation = 4,
        .constant = 1,
        .constant_op_name = ArithDialect.ConstantOp.operation_name,
        .overrides = &.{
            .{ .name = ArithDialect.ShlOp.operation_name, .cost = 2 },
            .{ .name = ArithDialect.ShrOp.operation_name, .cost = 2 },
            .{ .name = ArithDialect.UshrOp.operation_name, .cost = 2 },
            .{ .name = ArithDialect.AndOp.operation_name, .cost = 2 },
            .{ .name = ArithDialect.OrOp.operation_name, .cost = 2 },
            .{ .name = ArithDialect.XorOp.operation_name, .cost = 2 },
            .{ .name = ArithDialect.NotOp.operation_name, .cost = 2 },
            .{ .name = ArithDialect.NegOp.operation_name, .cost = 2 },
            .{ .name = ArithDialect.MulOp.operation_name, .cost = 5 },
            .{ .name = ArithDialect.DivOp.operation_name, .cost = 16 },
            .{ .name = ArithDialect.RemOp.operation_name, .cost = 16 },
        },
    };
}

const integer_only: []const egraph.TypeClass = &.{.integer};
const boolean_only: []const egraph.TypeClass = &.{.boolean};
const integer_or_boolean: []const egraph.TypeClass = &.{ .integer, .boolean };
const integer_or_float: []const egraph.TypeClass = &.{ .integer, .float };

pub const pattern_rules = [_]egraph.PatternRule{
    .{
        .name = "arith-add-zero",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.AddOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 0 } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-sub-zero",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.SubOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 0 } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-sub-self",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.SubOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .variable = 0 } } },
        .rhs = .{ .constant = .{ .int = 0 } },
    },
    .{
        .name = "arith-mul-one",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.MulOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 1 } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-mul-zero",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.MulOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 0 } } } },
        .rhs = .{ .constant = .{ .int = 0 } },
    },
    .{
        .name = "arith-div-one",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.DivOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 1 } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-rem-one",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.RemOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 1 } } } },
        .rhs = .{ .constant = .{ .int = 0 } },
    },
    .{
        .name = "arith-shl-zero",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.ShlOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 0 } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-shr-zero",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.ShrOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 0 } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-ushr-zero",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.UshrOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 0 } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-and-self",
        .classes = integer_or_boolean,
        .lhs = .{ .name = ArithDialect.AndOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .variable = 0 } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-or-self",
        .classes = integer_or_boolean,
        .lhs = .{ .name = ArithDialect.OrOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .variable = 0 } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-xor-self",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.XorOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .variable = 0 } } },
        .rhs = .{ .constant = .{ .int = 0 } },
    },
    .{
        .name = "arith-xor-self-bool",
        .classes = boolean_only,
        .lhs = .{ .name = ArithDialect.XorOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .variable = 0 } } },
        .rhs = .{ .constant = .{ .boolean = false } },
    },
    .{
        .name = "arith-and-zero",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.AndOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 0 } } } },
        .rhs = .{ .constant = .{ .int = 0 } },
    },
    .{
        .name = "arith-or-zero",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.OrOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 0 } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-xor-zero",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.XorOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 0 } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-and-true",
        .classes = boolean_only,
        .lhs = .{ .name = ArithDialect.AndOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .boolean = true } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-and-false",
        .classes = boolean_only,
        .lhs = .{ .name = ArithDialect.AndOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .boolean = false } } } },
        .rhs = .{ .constant = .{ .boolean = false } },
    },
    .{
        .name = "arith-or-true",
        .classes = boolean_only,
        .lhs = .{ .name = ArithDialect.OrOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .boolean = true } } } },
        .rhs = .{ .constant = .{ .boolean = true } },
    },
    .{
        .name = "arith-or-false",
        .classes = boolean_only,
        .lhs = .{ .name = ArithDialect.OrOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .boolean = false } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-xor-false",
        .classes = boolean_only,
        .lhs = .{ .name = ArithDialect.XorOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .boolean = false } } } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-not-not",
        .classes = integer_or_boolean,
        .lhs = .{ .name = ArithDialect.NotOp.operation_name, .operands = &.{
            .{ .operation = .{ .name = ArithDialect.NotOp.operation_name, .operands = &.{.{ .variable = 0 }} } },
        } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-neg-neg",
        .classes = integer_or_float,
        .lhs = .{ .name = ArithDialect.NegOp.operation_name, .operands = &.{
            .{ .operation = .{ .name = ArithDialect.NegOp.operation_name, .operands = &.{.{ .variable = 0 }} } },
        } },
        .rhs = .{ .variable = 0 },
    },
    .{
        .name = "arith-mul-two-shl",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.MulOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 2 } } } },
        .rhs = .{ .operation = .{ .name = ArithDialect.ShlOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 1 } } } } },
    },
    .{
        .name = "arith-mul-four-shl",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.MulOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 4 } } } },
        .rhs = .{ .operation = .{ .name = ArithDialect.ShlOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 2 } } } } },
    },
    .{
        .name = "arith-mul-eight-shl",
        .classes = integer_only,
        .lhs = .{ .name = ArithDialect.MulOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 8 } } } },
        .rhs = .{ .operation = .{ .name = ArithDialect.ShlOp.operation_name, .operands = &.{ .{ .variable = 0 }, .{ .constant = .{ .int = 3 } } } } },
    },
};

pub fn populateRules(rule_set: *egraph.RewriteSet) anyerror!void {
    rule_set.setConstantModel(constantModel());
    rule_set.setCostModel(costModel());
    try rule_set.addPatterns(&pattern_rules);
}

fn evalArithOp(op: *ir.Operation, operand_attrs: []const ir.Attribute, allocator: std.mem.Allocator) !ir.Attribute {
    const vtable: *const ir.interfaces.Evaluatable.VTable = @ptrCast(@alignCast(arith.eval.fallback(op).?));
    const Stub = struct {
        fn emitDiagnostic(_: *anyopaque, _: ir.interfaces.DiagnosticKind, _: []const u8) ir.interfaces.EvalError!void {}
        fn evaluateRegion(_: *anyopaque, _: *const anyopaque) ir.interfaces.EvalError!ir.Attribute {
            return error.UnsupportedOperation;
        }
        fn evaluateRegionWithArgs(_: *anyopaque, _: *const anyopaque, _: []const ir.Attribute) ir.interfaces.EvalError!ir.Attribute {
            return error.UnsupportedOperation;
        }
        fn evaluateSymbol(_: *anyopaque, _: []const u8, _: []const ir.Attribute) ir.interfaces.EvalError!ir.Attribute {
            return error.UnsupportedOperation;
        }
        fn consumeFuel(_: *anyopaque) ir.interfaces.EvalError!void {}
        fn allocHandle(_: *anyopaque, _: i64) ir.interfaces.EvalError!i64 {
            return error.UnsupportedOperation;
        }
        fn handleOp(_: *anyopaque, _: i64) ir.interfaces.EvalError!i64 {
            return error.UnsupportedOperation;
        }
        fn dropHandle(_: *anyopaque, _: i64) ir.interfaces.EvalError!void {
            return error.UnsupportedOperation;
        }
        fn createRewriteBuilder(_: *anyopaque, _: *ir.Operation) ir.interfaces.EvalError!*anyopaque {
            return error.UnsupportedOperation;
        }
    };
    var dummy: u8 = 0;
    const eval_ctx = ir.interfaces.EvalContext{
        .state = &dummy,
        .allocator = allocator,
        .emitDiagnostic = Stub.emitDiagnostic,
        .evaluateRegion = Stub.evaluateRegion,
        .evaluateRegionWithArgs = Stub.evaluateRegionWithArgs,
        .evaluateSymbol = Stub.evaluateSymbol,
        .consumeBranchFuel = Stub.consumeFuel,
        .consumeIterationFuel = Stub.consumeFuel,
        .allocHandle = Stub.allocHandle,
        .borrowHandle = Stub.handleOp,
        .borrowMutHandle = Stub.handleOp,
        .moveHandle = Stub.handleOp,
        .dropHandle = Stub.dropHandle,
        .createRewriteBuilder = Stub.createRewriteBuilder,
    };
    return vtable.evaluate(op, operand_attrs, &eval_ctx);
}

fn saturateAll(
    graph: *egraph.Graph,
    ir_ctx: *ir.Context,
    rules: *const egraph.RewriteSet,
) !void {
    const model = rules.constant_model orelse return;
    var iter: usize = 0;
    while (iter < 8) : (iter += 1) {
        var changed = false;
        const class_count = graph.classCount();
        var class_index: u32 = 0;
        while (class_index < class_count) : (class_index += 1) {
            const class_id = egraph.ClassId{ .index = class_index };
            const canonical = graph.find(class_id);
            if (!canonical.eql(class_id)) continue;
            var node_index: usize = 0;
            while (node_index < graph.nodes(canonical).len) : (node_index += 1) {
                const node_snapshot = graph.nodes(canonical)[node_index];
                for (rules.patterns.items) |*rule| {
                    if (try egraph.pattern.applyRule(graph, ir_ctx, &model, rule, canonical, &node_snapshot)) {
                        changed = true;
                    }
                }
            }
        }
        if (!changed) break;
        _ = try graph.rebuild();
    }
}

fn evalGraphValue(
    value: *ir.Value,
    allocator: std.mem.Allocator,
) anyerror!ir.Attribute {
    const def_any = value.getDefiningOp() orelse return error.MissingDefiningOp;
    const op: *ir.Operation = @ptrCast(@alignCast(def_any));
    var operand_attrs: [4]ir.Attribute = undefined;
    const count = op.operands.items.len;
    for (0..count) |i| {
        operand_attrs[i] = try evalGraphValue(op.operands.items[i].value, allocator);
    }
    return evalArithOp(op, operand_attrs[0..count], allocator);
}
