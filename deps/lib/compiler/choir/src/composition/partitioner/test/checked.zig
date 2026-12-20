const std = @import("std");
const ir = @import("core");
const dialects = @import("dialects");
const bytecode = @import("bytecode");
const eval = @import("eval");
const records_fixture = @import("../../fixture/root.zig");
const api = @import("../root.zig");
const fixture = @import("../test.zig");
const effects = ir.interfaces.effects;
const builtin_dialect = dialects.BuiltinDialect;
const func = dialects.FuncDialect;
const arith = dialects.ArithDialect;
const testing = std.testing;

fn evaluateValue(op_ptr: *const anyopaque, operands: []const ir.Attribute, _: *const ir.interfaces.EvalContext) ir.interfaces.EvalError!ir.Attribute {
    const op: *const ir.Operation = @ptrCast(@alignCast(op_ptr));
    if (std.mem.eql(u8, op.name.name, "fixture.fail")) {
        if (operands[0].cast(ir.Attribute.IntegerAttr).?.getValue() == 0) return error.DivisionByZero;
    }
    const base = if (operands.len == 0) 0 else operands[0].cast(ir.Attribute.IntegerAttr).?.getValue();
    const k = if (op.getAttrAs(ir.Attribute.IntegerAttr, "k")) |attribute| attribute.getValue() else 0;
    return op.getContext().getI64Attr(base + k) catch error.OutOfMemory;
}
fn canEvaluate(_: *const anyopaque) bool {
    return true;
}
const value_entry = effects.EffectOpInterface.entryFor(.{
    .complete = true,
    .capacity = .{ .per_result = 1 },
    .enumerate = fixture.valueFacts,
});

pub fn registerEvaluation(ctx: *ir.Context) !void {
    const evaluatable = ir.interfaces.Evaluatable.entryFor(canEvaluate, evaluateValue);
    _ = try ctx.registerOperation("host.pure", .{});
    try ctx.registerOperationInterface("host.pure", value_entry);
    try ctx.registerOperationInterface("host.pure", evaluatable);
    _ = try ctx.registerOperation("fixture.load", .{});
    try ctx.registerOperationInterface("fixture.load", effects.EffectOpInterface.entryFor(.{
        .complete = true,
        .facts = &.{
            .{ .event = .{ .kind = .read } },
            .{ .result = .{ .index = 0, .ownership = .none } },
        },
    }));
    try ctx.registerOperationInterface("fixture.load", evaluatable);
    _ = try ctx.registerOperation("fixture.emit", .{});
    try ctx.registerOperationInterface("fixture.emit", effects.EffectOpInterface.entryFor(.{
        .complete = true,
        .facts = &.{
            .{ .event = .{ .kind = .write } },
            .{ .result = .{ .index = 0, .ownership = .none } },
        },
    }));
    try ctx.registerOperationInterface("fixture.emit", evaluatable);
    _ = try ctx.registerOperation("fixture.fail", .{});
    try ctx.registerOperationInterface("fixture.fail", effects.EffectOpInterface.entryFor(.{
        .complete = true,
        .facts = &.{
            .{ .event = .{ .kind = .diverge } },
            .{ .result = .{ .index = 0, .ownership = .none } },
        },
    }));
    try ctx.registerOperationInterface("fixture.fail", evaluatable);
    _ = try ctx.registerOperation("host.br", .{ .is_terminator = true });
    try ctx.registerOperationInterface("host.br", effects.EffectOpInterface.entryFor(.{ .complete = true }));
    inline for (.{ "fixture.a", "fixture.b" }) |name| {
        try ctx.registerOperationInterface(name, evaluatable);
    }
}

const Builder = struct {
    ctx: *ir.Context,
    ty: ir.Type,
    block: *ir.Block,

    fn add(self: Builder, name: []const u8, operands: []const *ir.Value, results: usize, k: ?i64, event: ?i64) !*ir.Operation {
        var state = ir.Operation.State.init(name, .unknown);
        state.operands = operands;
        const types = [_]ir.Type{self.ty};
        state.result_types = types[0..results];
        const op = try self.ctx.createOperation(state);
        if (k) |value| try op.setAttr("k", try self.ctx.getI64Attr(value));
        if (event) |value| try op.setAttr("event", try self.ctx.getI64Attr(value));
        try self.block.addOperation(op);
        return op;
    }
};
const Source = struct {
    module: builtin_dialect.ModuleOp,
    builder: Builder,
    argument: *ir.Value,
};
fn begin(ctx: *ir.Context) !Source {
    const ty = try arith.getScalarType(ctx, .i64);
    const module = try builtin_dialect.ModuleOp.create(ctx, .unknown);
    const main = try func.FuncOp.create(ctx, .unknown, "main", &.{ty}, &.{ ty, ty, ty, ty });
    try module.getBodyBlock().addOperation(main.op);
    return .{
        .module = module,
        .builder = .{ .ctx = ctx, .ty = ty, .block = main.getEntryBlock() },
        .argument = main.getArgument(0),
    };
}
fn finish(source: Source, returned: []const *ir.Value) !void {
    const ret = try func.ReturnOp.create(source.builder.ctx, .unknown, returned);
    try source.builder.block.addOperation(ret.op);
    try ir.verifyOperation(source.module.op, ir.verify.default_options);
    source.builder.ctx.seal();
}
fn mixed(ctx: *ir.Context) !builtin_dialect.ModuleOp {
    const source = try begin(ctx);
    const x = source.argument;
    const a = try source.builder.add("fixture.a", &.{x}, 1, 1, 1);
    const h = try source.builder.add("host.pure", &.{a.getResult(0).?}, 1, 10, null);
    const b = try source.builder.add("fixture.b", &.{x}, 1, 100, 2);
    const c = try source.builder.add("fixture.a", &.{h.getResult(0).?}, 1, 1000, 3);
    try finish(source, &.{ c.getResult(0).?, b.getResult(0).?, x, h.getResult(0).? });
    return source.module;
}
fn options(records: records_fixture.Records, mutation: ?*const fn (api.draft.Mutation) anyerror!void) api.draft.Options {
    var result = fixture.draftOptions(records);
    result.mutation = mutation;
    return result;
}
fn expectRefused(comptime build: fn (*ir.Context) anyerror!builtin_dialect.ModuleOp, mutation: *const fn (api.draft.Mutation) anyerror!void, reason: ?[]const u8) !void {
    var ctx = try fixture.context();
    defer ctx.deinit(testing.allocator);
    const module = try build(&ctx);
    const route_set = fixture.routes(true);
    var diagnostic: ?api.Refusal = null;
    const analysis = try api.analyze(testing.allocator, module.op, fixture.request(&route_set), &diagnostic);
    defer analysis.deinit();
    const records = try records_fixture.Records.init(testing.allocator);
    defer records.deinit();
    const draft = try api.products(testing.allocator, analysis, module.op, fixture.request(&route_set), options(records, mutation), &diagnostic);
    defer draft.deinit();
    try testing.expectError(error.PartitionRefused, api.check(draft, &diagnostic));
    if (reason) |expected| {
        try testing.expectEqual(api.Refusal.Code.PreservationViolated, diagnostic.?.code);
        try testing.expectEqualStrings(expected, diagnostic.?.reason.?);
    }
}
fn expectChecked(module: *ir.Operation, request: api.Request) !void {
    var diagnostic: ?api.Refusal = null;
    const analysis = try api.analyze(testing.allocator, module, request, &diagnostic);
    defer analysis.deinit();
    const records = try records_fixture.Records.init(testing.allocator);
    defer records.deinit();
    const draft = try api.products(testing.allocator, analysis, module, request, fixture.draftOptions(records), &diagnostic);
    errdefer draft.deinit();
    const checked = try api.check(draft, &diagnostic);
    defer checked.deinit();
    try checked.revalidate(&diagnostic);
}
fn body(module: *const ir.Operation) *ir.Block {
    const raw = (builtin_dialect.ModuleOp{ .op = @constCast(module) }).getBodyBlock();
    var ops = raw.getOperations();
    while (ops.next()) |op| {
        const function = op.interface(ir.interfaces.FunctionOpInterface) orelse continue;
        if (function.call(.hasBody, .{})) return function.call(.getEntryBlock, .{}).?;
    }
    unreachable;
}
fn named(block: *ir.Block, name: []const u8) *ir.Operation {
    var ops = block.getOperations();
    while (ops.next()) |op| if (std.mem.eql(u8, op.name.name, name)) return op;
    unreachable;
}

fn swapOutputs(m: api.draft.Mutation) !void {
    if (m.phase != .products) return;
    const ret = named(body(m.arrays[0]), "func.return");
    const first = ret.getOperand(0).?;
    ret.setOperandValue(0, ret.getOperand(1).?);
    ret.setOperandValue(1, first);
}
fn twoOutputs(ctx: *ir.Context) anyerror!builtin_dialect.ModuleOp {
    const source = try begin(ctx);
    const x = source.argument;
    const a = try source.builder.add("fixture.a", &.{x}, 1, 1, 1);
    const b = try source.builder.add("fixture.b", &.{x}, 1, 2, 2);
    try finish(source, &.{ a.getResult(0).?, b.getResult(0).?, x, a.getResult(0).? });
    return source.module;
}
fn claimPure(m: api.draft.Mutation) anyerror!void {
    if (m.phase == .descriptors) for (m.module.partitions.items) |*partition| {
        partition.effect = .none;
    };
}
fn claimWrites(m: api.draft.Mutation) anyerror!void {
    if (m.phase == .descriptors) for (m.module.partitions.items) |*partition| {
        partition.effect = .read_write;
    };
}
fn moved(m: api.draft.Mutation) anyerror!void {
    if (m.phase == .descriptors) m.module.partitions.items[0].provenance.line = 99;
}
fn undeclared(ctx: *ir.Context) anyerror!builtin_dialect.ModuleOp {
    const source = try begin(ctx);
    const x = source.argument;
    const a = try source.builder.add("fixture.a", &.{x}, 1, 1, 1);
    const h = try source.builder.add("host.undeclared", &.{a.getResult(0).?}, 1, 10, null);
    const value = h.getResult(0).?;
    try finish(source, &.{ value, value, value, value });
    return source.module;
}

fn duplicate(m: api.draft.Mutation) !void {
    if (m.phase != .products) return;
    const block = body(m.arrays[0]);
    var ops = block.getOperations();
    const a = ops.next().?;
    var state = ir.Operation.State.init(a.name.name, .unknown);
    state.operands = a.operand_values;
    state.result_types = a.result_types;
    try block.insertBefore(try a.getContext().createOperation(state), a);
}

fn alias(m: api.draft.Mutation) !void {
    if (m.phase != .products) return;
    const block = body(m.arrays[0]);
    const a = named(block, "fixture.a");
    const b = named(block, "fixture.b");
    b.getResult(0).?.replaceAllUsesWith(a.getResult(0).?);
    var state = ir.Operation.State.init("fixture.b", .unknown);
    state.operands = a.operand_values;
    state.result_types = a.result_types;
    const replacement = try a.getContext().createOperation(state);
    try block.insertBefore(replacement, b);
    for (m.operations) |*row| if (row.operation == b) {
        row.operation = replacement;
    };
    b.erase();
}

fn dropped(ctx: *ir.Context) anyerror!builtin_dialect.ModuleOp {
    const source = try begin(ctx);
    const x = source.argument;
    const a = try source.builder.add("fixture.a", &.{x}, 1, 1, 1);
    _ = try source.builder.add("fixture.b", &.{x}, 1, 2, 2);
    try finish(source, &.{ a.getResult(0).?, a.getResult(0).?, x, a.getResult(0).? });
    return source.module;
}
fn weaken(m: api.draft.Mutation) !void {
    if (m.phase != .products) return;
    const b = named(body(m.arrays[0]), "fixture.b");
    _ = b.removeAttr("k");
}

fn loadOverStore(ctx: *ir.Context) anyerror!builtin_dialect.ModuleOp {
    const source = try begin(ctx);
    const x = source.argument;
    const load = try source.builder.add("fixture.load", &.{x}, 1, null, null);
    const write = try source.builder.add("fixture.emit", &.{x}, 1, null, null);
    try finish(source, &.{ load.getResult(0).?, write.getResult(0).?, x, load.getResult(0).? });
    return source.module;
}
fn moveLoad(m: api.draft.Mutation) !void {
    if (m.phase != .products) return;
    const block = body(m.arrays[0]);
    try named(block, "fixture.emit").moveBefore(named(block, "fixture.load"));
}

fn acrossBarrier(ctx: *ir.Context) anyerror!builtin_dialect.ModuleOp {
    const source = try begin(ctx);
    const x = source.argument;
    const a = try source.builder.add("fixture.emit", &.{x}, 1, null, 1001);
    _ = try source.builder.add("host.barrier", &.{}, 0, null, null);
    const b = try source.builder.add("fixture.a", &.{x}, 1, 1, 1);
    try finish(source, &.{ a.getResult(0).?, b.getResult(0).?, x, a.getResult(0).? });
    return source.module;
}

fn callback(ctx: *ir.Context) anyerror!builtin_dialect.ModuleOp {
    return fixture.callbackProgram(ctx, false);
}
fn alterNested(m: api.draft.Mutation) !void {
    if (m.phase != .products) return;
    const region = named(body(m.arrays[0]), "fixture.region");
    const nested = region.getRegion(0).?.getEntryBlock().?;
    const call = named(nested, "func.call");
    try call.setAttr("corrupt", try call.getContext().getI64Attr(1));
}

fn branches(ctx: *ir.Context) anyerror!builtin_dialect.ModuleOp {
    const source = try begin(ctx);
    const x = source.argument;
    var state = ir.Operation.State.init("host.region", .unknown);
    state.num_regions = 1;
    state.operands = &.{x};
    const host = try ctx.createOperation(state);
    try source.builder.block.addOperation(host);
    const region = host.getRegion(0).?;
    const first = try region.addBlock();
    _ = try first.addArgument(source.builder.ty, .unknown);
    const second = try region.addBlock();
    const third = try region.addBlock();
    const branch = try ctx.createOperation(ir.Operation.State.init("host.br", .unknown));
    try first.addOperation(branch);
    try branch.setSuccessors(&.{second});
    try second.addOperation(try ctx.createOperation(ir.Operation.State.init("host.yield", .unknown)));
    try third.addOperation(try ctx.createOperation(ir.Operation.State.init("host.yield", .unknown)));
    try finish(source, &.{ x, x, x, x });
    return source.module;
}
fn redirect(m: api.draft.Mutation) !void {
    if (m.phase != .products) return;
    const region = named(body(m.hosts[0]), "host.region").getRegion(0).?;
    var blocks = region.getBlocks();
    const first = blocks.next().?;
    _ = blocks.next().?;
    const third = blocks.next().?;
    try named(first, "host.br").setSuccessors(&.{third});
}

fn forgeForward(m: api.draft.Mutation) !void {
    if (m.phase != .descriptors) return;
    const forwards = @constCast(m.linkage.?.data.forwards);
    std.mem.swap(@TypeOf(forwards[0].source), &forwards[0].source, &forwards[1].source);
}

fn swapFirst(comptime T: type, items: []const T) void {
    const mutable = @constCast(items);
    std.mem.swap(T, &mutable[0], &mutable[1]);
}
fn forgeOutputPorts(m: api.draft.Mutation) !void {
    if (m.phase != .descriptors) return;
    const partition = m.module.partitions.items[1];
    const site = m.module.call_sites.items[0];
    swapFirst(@TypeOf(partition.outputs[0]), partition.outputs);
    if (site.outputs.ptr != partition.outputs.ptr) swapFirst(@TypeOf(site.outputs[0]), site.outputs);
    for (m.linkage.?.data.ports) |row| {
        const matches = switch (row.owner) {
            .partition => |id| id.value == partition.id.value,
            .call => |id| id.value == site.id.value,
        };
        if (matches) swapFirst(u32, row.outputs);
    }
}

fn ghostDeclaration(m: api.draft.Mutation) !void {
    if (m.phase != .products) return;
    const module = m.arrays[0];
    const ty = try arith.getScalarType(module.getContext(), .i64);
    const declaration = try func.FuncOp.createDeclaration(module.getContext(), .unknown, "ghost", &.{ty}, &.{ty});
    try (builtin_dialect.ModuleOp{ .op = module }).getBodyBlock().addOperation(declaration.op);
}

fn eventOf(op: *const ir.Operation) ?u64 {
    const attribute = op.getAttrAs(ir.Attribute.IntegerAttr, "event") orelse return null;
    return @intCast(attribute.getValue());
}
const Outcome = struct {
    values: [4]i64 = undefined,
    failure: ?anyerror = null,
    events: [16]u64 = undefined,
    used: usize = 0,
    overflowed: bool = false,
};
fn run(ctx: *ir.Context, root: *ir.Operation, argument: i64) !Outcome {
    var evaluator = eval.Evaluator.init(testing.allocator, ctx);
    defer evaluator.deinit();
    try evaluator.setRootOperation(root);
    var outcome = Outcome{};
    var sink = eval.Evaluator.Observation{ .identify = eventOf, .events = &outcome.events };
    evaluator.observation = &sink;
    const input = [_]ir.Attribute{try ctx.getI64Attr(argument)};
    const result = evaluator.evaluateSymbol("main", &input) catch |err| {
        outcome.failure = err;
        outcome.used = sink.used;
        outcome.overflowed = sink.overflowed;
        return outcome;
    };
    const elements = result.interface(ir.interfaces.AttributeArrayInterface).?;
    for (&outcome.values, 0..) |*value, i| {
        value.* = elements.call(.getElement, .{i}).?.cast(ir.Attribute.IntegerAttr).?.getValue();
    }
    outcome.used = sink.used;
    outcome.overflowed = sink.overflowed;
    return outcome;
}
fn link(ctx: *ir.Context, rows: []const api.draft.Product, decoded: []bytecode.DecodedModule) !*ir.Operation {
    for (rows, decoded) |row, *slot| slot.* = try bytecode.decodeModule(testing.allocator, ctx, row.key.record.view().image);
    const root = decoded[0].module;
    const target = (builtin_dialect.ModuleOp{ .op = root }).getBodyBlock();
    for (decoded) |*slot| {
        var next = (builtin_dialect.ModuleOp{ .op = slot.module }).getBodyBlock().operations.head;
        while (next) |raw| {
            const op: *ir.Operation = @ptrCast(@alignCast(raw));
            next = op.next_op;
            const function = op.interface(ir.interfaces.FunctionOpInterface) orelse continue;
            if (!function.call(.hasBody, .{})) op.erase() else if (slot.module != root) try op.moveToEnd(target);
        }
    }
    return root;
}
fn expectSameEvents(left: Outcome, right: Outcome) !void {
    try testing.expect(!left.overflowed and !right.overflowed);
    try testing.expectEqual(left.used, right.used);
    var first: [16]u64 = undefined;
    var second: [16]u64 = undefined;
    @memcpy(first[0..left.used], left.events[0..left.used]);
    @memcpy(second[0..right.used], right.events[0..right.used]);
    std.mem.sort(u64, first[0..left.used], {}, std.sort.asc(u64));
    std.mem.sort(u64, second[0..right.used], {}, std.sort.asc(u64));
    try testing.expectEqualSlices(u64, first[0..left.used], second[0..right.used]);
    var j: usize = 0;
    for (left.events[0..left.used]) |event| {
        if (event < 1000) continue;
        while (right.events[j] < 1000) j += 1;
        try testing.expectEqual(event, right.events[j]);
        j += 1;
    }
}
fn observed(ctx: *ir.Context) !builtin_dialect.ModuleOp {
    const source = try begin(ctx);
    const x = source.argument;
    const helper = try fixture.scalarFunction(ctx, source.module, "helper", null, false);
    const first = try source.builder.add("fixture.emit", &.{x}, 1, 1, 1001);
    const a = try source.builder.add("fixture.a", &.{x}, 1, 2, 1);
    const call = try func.CallOp.create(ctx, .unknown, "helper", &.{a.getResult(0).?}, &.{source.builder.ty});
    try source.builder.block.addOperation(call.op);
    _ = helper;
    const h = try source.builder.add("host.pure", &.{call.op.getResult(0).?}, 1, 10, null);
    const b = try source.builder.add("fixture.b", &.{x}, 1, 100, 2);
    const failing = try source.builder.add("fixture.fail", &.{x}, 1, 1000, 1002);
    const last = try source.builder.add("fixture.emit", &.{h.getResult(0).?}, 1, 5, 1003);
    try finish(source, &.{ failing.getResult(0).?, b.getResult(0).?, last.getResult(0).?, first.getResult(0).? });
    return source.module;
}
