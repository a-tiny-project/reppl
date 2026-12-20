const std = @import("std");
const builtin = @import("builtin");
const ir = @import("core");
const arith = @import("dialects").arith;
const facts = ir.interfaces.effects;
const PassCause = @import("passes").PassCause;

const layout = @import("layout.zig");
pub const Target = layout.Target;
pub const Error = error{ RequirementFactsIncomplete, RequirementUndischarged, RecipeBudgetExceeded, ArithmeticShiftUnsupported, WorkOverflow };
pub const numeric_proof = @import("numeric_proof.zig");
pub const max_recipe_nodes = numeric_proof.max_recipe_nodes;

pub const Entry = enum {
    ptx,
    msl_compute,
    msl_render,
    wgsl,
    spirv_codegen_words,
    spirv_dialect,
    pub fn target(self: Entry) Target {
        return switch (self) {
            .ptx => .ptx,
            .msl_compute, .msl_render => .metal,
            .wgsl => .wgsl,
            else => .spirv,
        };
    }
};
pub const Capture = std.EnumSet(Entry);
pub threadlocal var capture: ?*Capture = null;

pub fn enter(module: *ir.Operation, entry: Entry) Error!void {
    return enterRecording(module, entry, null);
}

pub fn enterRecording(module: *ir.Operation, entry: Entry, cause: ?*?PassCause) Error!void {
    if (builtin.is_test) if (capture) |seen| seen.insert(entry);
    return gateRecording(module, entry.target(), cause);
}

pub fn gate(module: *ir.Operation, target: Target) Error!void {
    return gateRecording(module, target, null);
}

pub fn gateRecording(module: *ir.Operation, target: Target, cause: ?*?PassCause) Error!void {
    if (cause) |slot| slot.* = null;
    if (module.getContext().arithmetic_policy.shader == .target_native_stage) return;
    const generation = numeric_proof.freshGeneration() catch {
        if (cause) |slot| slot.* = PassCause.of(.{ .err = error.WorkOverflow, .operation = module, .message = "numerical proof generation exhausted" });
        return error.WorkOverflow;
    };
    var check = Check{ .target = target, .cause = cause, .generation = generation };
    _ = module.walk(.{ .order = .pre_order }, &check, Check.visit) catch |err| return switch (err) {
        error.RequirementUndischarged => error.RequirementUndischarged,
        error.ArithmeticShiftUnsupported => error.ArithmeticShiftUnsupported,
        error.RecipeBudgetExceeded => error.RecipeBudgetExceeded,
        else => error.RequirementFactsIncomplete,
    };
}

pub const Expansion = enum { msl_signed_rem, spirv_signed_rem, msl_grid_dim };
pub fn expansion(op: *ir.Operation, which: Expansion) Error!void {
    const name = if (which == .msl_grid_dim) "gpu.grid_dim" else "arith.rem";
    if (!std.mem.eql(u8, op.name.name, name)) return error.RequirementFactsIncomplete;
    if (which != .msl_grid_dim) try gate(op, if (which == .msl_signed_rem) .metal else .spirv);
}

const Check = struct {
    target: Target,
    cause: ?*?PassCause,
    generation: u64,

    fn record(self: *Check, op: *ir.Operation, err: Error, message: []const u8) void {
        const slot = self.cause orelse return;
        if (slot.* == null) slot.* = PassCause.of(.{ .err = err, .operation = op, .message = message });
    }

    fn visit(self: *Check, op: *ir.Operation) Error!ir.WalkResult {
        return self.check(op) catch |err| {
            self.record(op, err, @errorName(err));
            return err;
        };
    }

    fn check(self: *Check, op: *ir.Operation) Error!ir.WalkResult {
        const name = op.name.name;
        const arithmetic = std.mem.startsWith(u8, name, "arith.");
        const division = is(name, "spirv", &.{ "sdiv", "udiv" });
        if (!arithmetic and !division) return .advance;
        const partial = division or is(name, "arith", &.{ "div", "rem", "shl", "shr", "ushr", "cast" });
        if (!partial) return .advance;
        const result = op.getResult(0) orelse return error.RequirementFactsIncomplete;
        const result_kind = kind(result.type) orelse return error.RequirementFactsIncomplete;
        if (is(name, "arith", &.{"shr"}) and !arith.admission.row(.shr).scalars.contains(result_kind)) return error.ArithmeticShiftUnsupported;
        var storage: [16]facts.Fact = undefined;
        const declared = facts.collectInto(op, &storage) catch return error.RequirementFactsIncomplete;
        if (!declared.complete) return error.RequirementFactsIncomplete;
        if ((division or is(name, "arith", &.{ "div", "rem" })) and arith.scalarKindIsInteger(result_kind)) {
            try self.require(op, .nonzero);
            const signed = if (division) is(name, "spirv", &.{"sdiv"}) else arith.scalarKindIsSignedInteger(result_kind);
            if (signed) try self.require(op, .quotient_representable);
        } else if (is(name, "arith", &.{ "shl", "shr", "ushr" })) {
            try self.require(op, .in_bounds);
        } else if (is(name, "arith", &.{"cast"}) and arith.scalarKindIsInteger(result_kind)) {
            const source = op.getOperand(0) orelse return error.RequirementFactsIncomplete;
            if (arith.scalarKindIsFloat(kind(source.type) orelse return error.RequirementFactsIncomplete)) {
                try self.require(op, .conversion_representable);
            }
        }
        return .advance;
    }
    fn require(self: *Check, op: *ir.Operation, requirement: facts.RequirementKind) Error!void {
        const domain = domainFor(op, requirement, self.target) orelse return error.RequirementFactsIncomplete;
        self.prove(op, domain) catch |err| {
            var buffer: [192]u8 = undefined;
            const message = std.fmt.bufPrint(&buffer, "{s}: requirement={s} target={s} source={s} bits={d} signed={}", .{ @errorName(err), @tagName(requirement), @tagName(self.target), if (domain.source) |source| @tagName(source) else "none", domain.bits, domain.signed }) catch unreachable;
            self.record(op, err, message);
            return err;
        };
    }

    fn prove(self: *const Check, op: *ir.Operation, domain: Domain) Error!void {
        const requirement = domain.requirement;
        const index: usize = if (requirement == .conversion_representable) 0 else 1;
        const operand = op.getOperand(index) orelse return error.RequirementFactsIncomplete;
        var recipe: numeric_proof.Recipe = .{};
        if (try numeric_proof.Solver(ScalarLanguage).prove(operand, domain, &recipe)) return;
        const destination = if (requirement == .conversion_representable) kind((op.getResult(0) orelse return error.RequirementFactsIncomplete).type) orelse return error.RequirementFactsIncomplete else null;
        const goal: numeric_proof.Goal = switch (requirement) {
            .nonzero => .nonzero,
            .quotient_representable => .{ .quotient_representable = .{ .dividend = domain.dividend.?, .signed = domain.signed } },
            .in_bounds => .{ .shift_count = .{ .width = domain.bits } },
            .conversion_representable => .{ .conversion_representable = .{ .destination = destination.? } },
            else => return error.RequirementFactsIncomplete,
        };
        const query = numeric_proof.Query{
            .goal = goal,
            .value = operand,
            .source = kind(operand.type) orelse return error.RequirementFactsIncomplete,
            .destination = destination,
            .profile = op.context.arithmetic_policy.canonicalBytes(),
            .target_index_bits = @intCast(arith.scalarBitWidth(layout.indexKind(self.target))),
            .root = op,
            .index_context = .whole_tensor,
            .control = op.getBlock() orelse return error.RequirementUndischarged,
            .generation = self.generation,
        };
        if (try numeric_proof.Solver(ScalarLanguage).proveTypedQuery(query, &recipe)) return;
        return error.RequirementUndischarged;
    }
};

fn kind(typ: ir.Type) ?arith.ScalarKind {
    return arith.scalarKindFromType(typ);
}
fn is(name: []const u8, comptime dialect: []const u8, comptime names: []const []const u8) bool {
    inline for (names) |suffix| if (std.mem.eql(u8, name, dialect ++ "." ++ suffix)) return true;
    return false;
}
const Domain = numeric_proof.Domain;
fn domainFor(op: *ir.Operation, requirement: facts.RequirementKind, target: Target) ?Domain {
    const result_kind = kind((op.getResult(0) orelse return null).type) orelse return null;
    var domain = Domain{
        .requirement = requirement,
        .bits = @intCast(arith.scalarBitWidth(if (result_kind == .index) layout.indexKind(target) else result_kind)),
        .signed = arith.scalarKindIsSignedInteger(result_kind),
    };
    if (is(op.name.name, "spirv", &.{"udiv"})) domain.signed = false;
    if (is(op.name.name, "spirv", &.{"sdiv"})) domain.signed = true;
    switch (requirement) {
        .nonzero, .in_bounds => {},
        .quotient_representable => domain.dividend = op.getOperand(0) orelse return null,
        .conversion_representable => domain.source = kind((op.getOperand(0) orelse return null).type) orelse return null,
        else => return null,
    }
    return domain;
}

fn defining(value: *ir.Value) ?*ir.Operation {
    return if (value.getDefiningOp()) |op| @ptrCast(@alignCast(op)) else null;
}

fn readInt(value: *ir.Value) numeric_proof.Error!?numeric_proof.Evidence(i64) {
    const op = defining(value) orelse return null;
    if (!is(op.name.name, "arith", &.{"constant"}) and !is(op.name.name, "spirv", &.{"constant"})) {
        return null;
    }
    var result = numeric_proof.Evidence(i64){ .value = (op.getAttrAs(ir.Attribute.IntegerAttr, "value") orelse return null).getValue() };
    try result.dependencies.add(value);
    return result;
}

fn readFloat(value: *ir.Value) numeric_proof.Error!?numeric_proof.Evidence(f64) {
    const op = defining(value) orelse return null;
    if (is(op.name.name, "arith", &.{"bitcast"}) or is(op.name.name, "spirv", &.{"bitcast"})) {
        if (op.getNumOperands() != 1) return null;
        const source = op.getOperand(0) orelse return null;
        const source_kind = kind(source.type) orelse return null;
        const result_kind = kind(value.type) orelse return null;
        if (source_kind == .index or !arith.scalarKindIsInteger(source_kind) or
            arith.scalarBitWidth(source_kind) != arith.scalarBitWidth(result_kind)) return null;
        const integer = (try readInt(source)) orelse return null;
        const bits: u64 = @bitCast(integer.value);
        const number: f64 = switch (result_kind) {
            .f16 => @as(f16, @bitCast(@as(u16, @truncate(bits)))),
            .bf16 => @as(f32, @bitCast(@as(u32, @as(u16, @truncate(bits))) << 16)),
            .f32 => @as(f32, @bitCast(@as(u32, @truncate(bits)))),
            .f64 => @as(f64, @bitCast(bits)),
            else => return null,
        };
        var result = numeric_proof.Evidence(f64){ .value = number, .dependencies = integer.dependencies };
        try result.dependencies.add(value);
        return result;
    }
    if (!is(op.name.name, "arith", &.{"constant"}) and !is(op.name.name, "spirv", &.{"constant"})) {
        return null;
    }
    const raw = (op.getAttrAs(ir.Attribute.FloatAttr, "value") orelse return null).getValue();
    var result = numeric_proof.Evidence(f64){ .value = arith.eval.roundedFloat(raw, kind(value.type) orelse return null) catch return null };
    try result.dependencies.add(value);
    return result;
}

const ScalarLanguage = struct {
    pub const kind = arith.scalarKindFromType;
    pub const int = readInt;
    pub const float = readFloat;
    pub const is = matches;
    pub fn predicate(op: *ir.Operation) ?arith.CmpPredicate {
        return (arith.ArithDialect.CmpOp{ .op = op }).getPredicate();
    }
    pub fn transparent(_: *ir.Value) ?*ir.Value {
        return null;
    }
    pub fn validMapping(_: *ir.Value, _: u7) bool {
        return true;
    }
    pub fn numericalZero(_: *ir.Value) numeric_proof.Error!?numeric_proof.Recipe {
        return null;
    }
    pub fn iota(_: *ir.Value, _: u7) numeric_proof.Error!?numeric_proof.ranges.Integer {
        return null;
    }
};

fn matches(name: []const u8, comptime dialect: []const u8, comptime names: []const []const u8) bool {
    return is(name, dialect, names);
}

fn checkRecipeReplay(comptime typ: []const u8, comptime body: []const u8, requirement: facts.RequirementKind) !void {
    const allocator = std.testing.allocator;
    var ctx = try ir.Context.init(allocator, .testing);
    defer ctx.deinit(allocator);
    try @import("root.zig").prepareCompilationDialects(&ctx);
    const module = try ir.parse.operation(&ctx, "builtin.module() {\n^bb0(%0: !arith." ++ typ ++ ", %1: !arith." ++ typ ++ "):\n" ++ body ++ "\n}");
    defer module.erase();
    const block = module.getRegion(0).?.getEntryBlock().?;
    var ops = block.getOperations();
    var root: *ir.Operation = undefined;
    while (ops.next()) |op| root = op;
    const operand_index: usize = if (requirement == .conversion_representable) 0 else 1;
    var recipe: numeric_proof.Recipe = .{};
    try std.testing.expect(try numeric_proof.Solver(ScalarLanguage).prove(root.getOperand(operand_index).?, domainFor(root, requirement, .ptx).?, &recipe));
    var materialized: std.AutoHashMapUnmanaged(*ir.Value, *ir.Value) = .empty;
    defer materialized.deinit(allocator);
    const nodes = try allocator.alloc(*ir.Operation, recipe.len + 1);
    defer allocator.free(nodes);
    nodes[0] = root;
    for (recipe.interior(), nodes[1..]) |value, *node| node.* = defining(value).?;
    for (nodes) |op| {
        for (0..op.getNumOperands()) |index| {
            const value = op.getOperand(index).?;
            if (recipe.contains(value)) continue;
            const entry = try materialized.getOrPut(allocator, value);
            if (!entry.found_existing) entry.value_ptr.* = try block.addArgument(value.type, .unknown);
            op.setOperandValue(@intCast(index), entry.value_ptr.*);
        }
    }
    var replay: numeric_proof.Recipe = .{};
    try std.testing.expect(try numeric_proof.Solver(ScalarLanguage).prove(root.getOperand(operand_index).?, domainFor(root, requirement, .ptx).?, &replay));
}

fn checkContextualScalar(comptime typ: []const u8, comptime body: []const u8, goal: numeric_proof.Goal, accepted: bool) !void {
    return checkContextualScalarPolicy(typ, body, goal, accepted, .{});
}

fn checkContextualScalarPolicy(comptime typ: []const u8, comptime body: []const u8, goal: numeric_proof.Goal, accepted: bool, policy: ir.interfaces.effects.ArithmeticPolicy) !void {
    return checkContextualScalarModel(typ, body, goal, accepted, policy, 64);
}

fn checkContextualScalarModel(comptime typ: []const u8, comptime body: []const u8, goal: numeric_proof.Goal, accepted: bool, policy: ir.interfaces.effects.ArithmeticPolicy, index_bits: u7) !void {
    const allocator = std.testing.allocator;
    var ctx = try ir.Context.init(allocator, .testing);
    defer ctx.deinit(allocator);
    ctx.arithmetic_policy = policy;
    try @import("root.zig").prepareCompilationDialects(&ctx);
    const module = try ir.parse.operation(&ctx, "builtin.module() {\n^bb0(%0: !arith." ++ typ ++ ", %1: !arith." ++ typ ++ ", %99: !arith.index):\n" ++ body ++ "\n}");
    defer module.erase();
    const block = module.getRegion(0).?.getEntryBlock().?;
    var operations = block.getOperations();
    var root: *ir.Operation = undefined;
    while (operations.next()) |op| root = op;
    const value = root.getOperand(0).?;
    const query = numeric_proof.Query{
        .goal = goal,
        .value = value,
        .source = kind(value.type).?,
        .destination = switch (goal) {
            .conversion_representable => |item| item.destination,
            .exact_integer_to_float => |item| item.destination,
            else => null,
        },
        .profile = ctx.arithmetic_policy.canonicalBytes(),
        .target_index_bits = index_bits,
        .root = root,
        .index_context = .{ .scalar = .{ .index = if (comptime std.mem.eql(u8, typ, "index")) block.arguments.items[0] else block.arguments.items[2], .mapping = 1 } },
        .control = block,
        .generation = 1,
    };
    var recipe: numeric_proof.Recipe = .{};
    try std.testing.expectEqual(accepted, try numeric_proof.Solver(ScalarLanguage).proveQuery(query, &recipe));
    if (!accepted) {
        try std.testing.expectEqual(@as(usize, 0), recipe.len);
        return;
    }
    try replayContextualScalar(query, recipe);
}

fn replayContextualScalar(original: numeric_proof.Query, original_recipe: numeric_proof.Recipe) !void {
    const allocator = std.testing.allocator;
    var query = original;
    var recipe = original_recipe;
    const root = query.root;
    var mapping: std.AutoHashMapUnmanaged(*ir.Value, *ir.Value) = .empty;
    defer mapping.deinit(allocator);
    const nodes = try allocator.alloc(*ir.Operation, recipe.len + 1);
    defer allocator.free(nodes);
    nodes[0] = root;
    for (recipe.interior(), nodes[1..]) |member, *op| op.* = defining(member).?;
    for (nodes) |op| {
        for (0..op.getNumOperands()) |index| {
            const operand = op.getOperand(index).?;
            if (recipe.contains(operand)) continue;
            const entry = try mapping.getOrPut(allocator, operand);
            if (!entry.found_existing) entry.value_ptr.* = try (if (defining(operand)) |producer| producer.getBlock().? else @as(*ir.Block, @ptrCast(@alignCast(operand.getOwnerBlock().?)))).addArgument(operand.type, .unknown);
            op.setOperandValue(@intCast(index), entry.value_ptr.*);
        }
    }
    if (mapping.get(query.value)) |value| query.value = value;
    query.generation += 1;
    if (mapping.get(query.index_context.scalar.index)) |index| query.index_context.scalar.index = index;
    try std.testing.expect(try numeric_proof.Solver(ScalarLanguage).proveQuery(query, &recipe));
}

fn checkGuardedCoordinate(comptime typ: []const u8, bits: u7, branch: usize, other_value: bool, loaded_bound: bool, signed_compare: bool) !void {
    const allocator = std.testing.allocator;
    var context = try ir.Context.init(allocator, .testing);
    defer context.deinit(allocator);
    try @import("root.zig").prepareCompilationDialects(&context);
    const module = try ir.parse.operation(&context, "builtin.module() {\n^bb0(%0: !arith." ++ typ ++ ", %1: !arith." ++ typ ++ "):\n" ++
        " %2 = arith.constant() properties(16384:i64) : !arith." ++ typ ++ "\n" ++
        " %3 = arith.cmp(%0, %2) {predicate = #attr<arith.predicate>(\"ult\")} : !arith.bool\n" ++
        " scf.if(%3) {\n ^bb0:\n" ++
        "  %4 = arith.cast(%0) : !arith.f32\n" ++
        "  %5 = arith.cast(%4) : !arith.i32\n" ++
        "  scf.yield()\n" ++
        " } {\n ^bb0:\n" ++
        "  %6 = arith.cast(%0) : !arith.f32\n" ++
        "  %7 = arith.cast(%6) : !arith.i32\n" ++
        "  scf.yield()\n" ++
        " }\n}");
    defer module.erase();
    const block = module.getRegion(0).?.getEntryBlock().?;
    var operations = block.getOperations();
    _ = operations.next();
    const compare = operations.next().?;
    const conditional = operations.next().?;
    if (loaded_bound) compare.setOperandValue(1, block.arguments.items[1]);
    if (signed_compare) try compare.setAttr("predicate", try context.getDialectAttr("arith.predicate", "lt"));
    const control = conditional.getRegion(branch).?.getEntryBlock().?;
    var body = control.getOperations();
    const cast = body.next().?;
    if (other_value) cast.setOperandValue(0, block.arguments.items[1]);
    const root = body.next().?;
    const query = numeric_proof.Query{
        .goal = .{ .conversion_representable = .{ .destination = .i32 } },
        .value = root.getOperand(0).?,
        .source = .f32,
        .destination = .i32,
        .profile = context.arithmetic_policy.canonicalBytes(),
        .target_index_bits = bits,
        .root = root,
        .index_context = .{ .scalar = .{ .index = block.arguments.items[0], .mapping = 1 } },
        .control = control,
        .generation = 1,
    };
    var recipe: numeric_proof.Recipe = .{};
    const accepted = branch == 0 and !other_value and !loaded_bound and !signed_compare;
    try std.testing.expectEqual(accepted, try numeric_proof.Solver(ScalarLanguage).proveQuery(query, &recipe));
    if (accepted) {
        try std.testing.expect(recipe.contains(compare.getResult(0).?));
        try replayContextualScalar(query, recipe);
    } else try std.testing.expectEqual(@as(usize, 0), recipe.len);
}

fn checkScalarGateSource(comptime typ: []const u8, comptime body: []const u8, target: Target, accepted: bool) !void {
    var context = try ir.Context.init(std.testing.allocator, .testing);
    defer context.deinit(std.testing.allocator);
    try @import("root.zig").prepareCompilationDialects(&context);
    const module = try ir.parse.operation(&context, "builtin.module() {\n^bb0(%0: !arith." ++ typ ++ "):\n" ++ body ++ "\n}");
    defer module.erase();
    if (accepted) {
        try gate(module, target);
    } else {
        var cause: ?PassCause = null;
        try std.testing.expectError(error.RequirementUndischarged, gateRecording(module, target, &cause));
        try std.testing.expectEqual(error.RequirementUndischarged, cause.?.err);
        try std.testing.expect(cause.?.operation_name != null);
        try std.testing.expect(std.mem.indexOf(u8, cause.?.message.slice(), "requirement=") != null);
    }
}
