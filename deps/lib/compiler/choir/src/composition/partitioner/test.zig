const std = @import("std");
const ir = @import("core");
const dialects = @import("dialects");
const api = @import("root.zig");
const effects = ir.interfaces.effects;
const builtin_dialect = dialects.BuiltinDialect;
const func = dialects.FuncDialect;
const arith = dialects.ArithDialect;

fn hostSelect(op: *const ir.Operation) bool {
    return !std.mem.startsWith(u8, op.name.name, "fixture.");
}
fn arraySelect(op: *const ir.Operation) bool {
    return std.mem.startsWith(u8, op.name.name, "fixture.");
}
fn accepts(_: *const ir.Operation) ?[]const u8 {
    return null;
}
fn scalar(_: ir.Type, _: *api.Dimensions) api.Crossing {
    return .{ .value = .{ .dtype = .i64, .dimensions = &.{}, .byte_size = 8 } };
}
pub fn routes(law: bool) [2]api.Route {
    return .{
        .{
            .pipeline = .{ .name = "fixture.host", .version = 1 },
            .product_stage = "host",
            .kind = .host,
            .selects = hostSelect,
            .contains = accepts,
            .crossing = scalar,
            .value_law = true,
        },
        .{
            .pipeline = .{ .name = "fixture.array", .version = 1 },
            .product_stage = "array",
            .kind = .array,
            .selects = arraySelect,
            .contains = accepts,
            .crossing = scalar,
            .value_law = law,
        },
    };
}
pub fn context() !ir.Context {
    var ctx = try ir.Context.init(std.testing.allocator, ir.Context.Limits.testing);
    errdefer ctx.deinit(std.testing.allocator);
    try registerFixture(&ctx);
    return ctx;
}
pub fn registerFixture(ctx: *ir.Context) !void {
    try ctx.allowUnregistered();
    try ir.dialects.loadDialectSpec(ctx, .{ .name = "fixture" });
    try ir.dialects.loadDialectSpec(ctx, .{ .name = "host" });
    try ir.dialects.loadDialectSpec(ctx, builtin_dialect.spec);
    try ir.dialects.loadDialectSpec(ctx, func.spec);
    try ir.dialects.loadDialectSpec(ctx, dialects.arith.spec);
    inline for (.{ "fixture.a", "fixture.b" }) |name| {
        _ = try ctx.registerOperation(name, .{});
        try ctx.registerOperationInterface(name, effects.EffectOpInterface.entryFor(.{
            .complete = true,
            .capacity = .{ .per_result = 1 },
            .enumerate = valueFacts,
        }));
    }
    try @import("test/checked.zig").registerEvaluation(ctx);
    _ = try ctx.registerOperation("fixture.unknown", .{});
    _ = try ctx.registerOperation("fixture.alias", .{});
    try ctx.registerOperationInterface("fixture.alias", effects.EffectOpInterface.entryFor(.{
        .complete = true,
        .facts = &.{.{ .result = .{ .index = 0, .alias = .{ .operand = 0 }, .ownership = .none } }},
    }));
    _ = try ctx.registerOperation("fixture.region", .{});
    try ctx.registerOperationInterface("fixture.region", effects.EffectOpInterface.entryFor(.{
        .complete = true,
        .facts = &.{
            .{ .region = .{ .index = 0, .execution = .immediate, .may_diverge = false } },
            .{ .binding = .{ .region = 0, .argument = 0, .source = .{ .operand = 0 } } },
            .{ .result = .{ .index = 0, .ownership = .none } },
        },
    }));
    _ = try ctx.registerOperation("fixture.yield", .{ .is_terminator = true });
    try ctx.registerOperationInterface(
        "fixture.yield",
        effects.EffectOpInterface.entryFor(.{ .complete = true }),
    );
    _ = try ctx.registerOperation("fixture.write", .{});
    try ctx.registerOperationInterface("fixture.write", effects.EffectOpInterface.entryFor(.{
        .complete = true,
        .facts = &.{
            .{ .event = .{ .kind = .write, .resource = .{ .subject = .{ .operand = 0 } } } },
        },
    }));
    _ = try ctx.registerOperation("fixture.store", .{});
    try ctx.registerOperationInterface("fixture.store", effects.EffectOpInterface.entryFor(.{
        .complete = true,
        .facts = &.{.{ .event = .{ .kind = .write } }},
    }));
    _ = try ctx.registerOperation("host.yield", .{ .is_terminator = true });
    try ctx.registerOperationInterface(
        "host.yield",
        effects.EffectOpInterface.entryFor(.{ .complete = true }),
    );
    _ = try ctx.registerOperation("host.barrier", .{});
    try ctx.registerOperationInterface("host.barrier", effects.EffectOpInterface.entryFor(.{
        .complete = true,
        .facts = &.{.{ .event = .{ .kind = .diverge } }},
    }));
    _ = try ctx.registerOperation("host.region", .{});
    try ctx.registerOperationInterface("host.region", effects.EffectOpInterface.entryFor(.{
        .complete = true,
        .facts = &.{
            .{ .region = .{ .index = 0, .execution = .immediate, .may_diverge = true } },
            .{ .binding = .{ .region = 0, .argument = 0, .source = .{ .operand = 0 } } },
        },
    }));
}
pub fn valueFacts(subject: effects.EffectSubject, collector: *effects.Collector) void {
    for (0..subject.resultCount()) |i| {
        collector.append(.{ .result = .{ .index = i, .ownership = .none } });
    }
}
pub const Program = struct {
    module: builtin_dialect.ModuleOp,
    function: func.FuncOp,
    a: *ir.Operation,
    b: *ir.Operation,
};
pub fn program(ctx: *ir.Context, name: []const u8) !Program {
    const ty = try arith.getScalarType(ctx, .i64);
    const module = try builtin_dialect.ModuleOp.create(ctx, .unknown);
    errdefer module.op.erase();
    const function = try func.FuncOp.create(ctx, .unknown, "main", &.{ty}, &.{ty});
    try module.getBodyBlock().addOperation(function.op);
    var state = ir.Operation.State.init(name, .unknown);
    state.operands = &.{function.getArgument(0)};
    state.result_types = &.{ty};
    const a = try ctx.createOperation(state);
    try function.getEntryBlock().addOperation(a);
    state = ir.Operation.State.init("fixture.b", .unknown);
    state.operands = &.{a.getResult(0).?};
    state.result_types = &.{ty};
    const b = try ctx.createOperation(state);
    try function.getEntryBlock().addOperation(b);
    const ret = try func.ReturnOp.create(ctx, .unknown, &.{b.getResult(0).?});
    try function.getEntryBlock().addOperation(ret.op);
    try ir.verifyOperation(module.op, ir.verify.default_options);
    ctx.seal();
    return .{ .module = module, .function = function, .a = a, .b = b };
}
pub fn request(route_set: []const api.Route) api.Request {
    return .{ .routes = route_set, .entry_values = &.{
        .{ .owner = 1, .index = 0, .kind = .argument },
    } };
}

fn helperProgram(ctx: *ir.Context, producer: ?[]const u8, body: []const u8) !builtin_dialect.ModuleOp {
    const ty = try arith.getScalarType(ctx, .i64);
    const module = try builtin_dialect.ModuleOp.create(ctx, .unknown);
    errdefer module.op.erase();
    const main = try func.FuncOp.create(ctx, .unknown, "main", &.{ty}, &.{ty});
    try module.getBodyBlock().addOperation(main.op);
    var actual = main.getArgument(0);
    if (producer) |name| {
        var state = ir.Operation.State.init(name, .unknown);
        state.operands = &.{actual};
        state.result_types = &.{ty};
        const op = try ctx.createOperation(state);
        try main.getEntryBlock().addOperation(op);
        actual = op.getResult(0).?;
    }
    const call = try func.CallOp.create(ctx, .unknown, "helper", &.{actual}, &.{ty});
    try main.getEntryBlock().addOperation(call.op);
    const main_ret = try func.ReturnOp.create(ctx, .unknown, &.{call.op.getResult(0).?});
    try main.getEntryBlock().addOperation(main_ret.op);
    try appendHelper(ctx, module, "helper", body);
    return module;
}

fn appendHelper(ctx: *ir.Context, module: builtin_dialect.ModuleOp, name: []const u8, body: []const u8) !void {
    const ty = try arith.getScalarType(ctx, .i64);
    const helper = try func.FuncOp.create(ctx, .unknown, name, &.{ty}, &.{ty});
    try module.getBodyBlock().addOperation(helper.op);
    try ir.SymbolTable.setSymbolVisibility(helper.op, .private);
    var state = ir.Operation.State.init(body, .unknown);
    state.operands = &.{helper.getArgument(0)};
    state.result_types = &.{ty};
    const op = try ctx.createOperation(state);
    try helper.getEntryBlock().addOperation(op);
    const ret = try func.ReturnOp.create(ctx, .unknown, &.{op.getResult(0).?});
    try helper.getEntryBlock().addOperation(ret.op);
}

fn expectHelperRefusal(ctx: *ir.Context, module: builtin_dialect.ModuleOp, code: api.Refusal.Code, law: bool) !void {
    ctx.seal();
    const route_set = routes(law);
    var diagnostic: ?api.Refusal = null;
    try std.testing.expectError(
        error.PartitionRefused,
        api.analyze(std.testing.allocator, module.op, request(&route_set), &diagnostic),
    );
    try std.testing.expectEqual(code, diagnostic.?.code);
}

fn callFromHelper(ctx: *ir.Context, module: builtin_dialect.ModuleOp, helper: []const u8, callee: []const u8) !void {
    const ty = try arith.getScalarType(ctx, .i64);
    const op = ir.SymbolTable.lookupSymbolIn(module.op, helper).?;
    const block = op.interface(ir.interfaces.FunctionOpInterface).?.call(.getEntryBlock, .{}).?;
    const call = try func.CallOp.create(ctx, .unknown, callee, &.{block.getArgument(0).?}, &.{ty});
    const first: *ir.Operation = @ptrCast(@alignCast(block.operations.head.?));
    try block.insertBefore(call.op, first);
}

fn rejectRoot(op: *const ir.Operation) ?[]const u8 {
    return if (std.mem.eql(u8, op.name.name, "fixture.a")) "root refused" else null;
}
fn reference(_: ir.Type, _: *api.Dimensions) api.Crossing {
    return .{ .reference = scalar(undefined, undefined).value };
}
fn handle(_: ir.Type, _: *api.Dimensions) api.Crossing {
    return .{ .handle = .{ .name = "fixture.handle", .version = 1 } };
}
fn unviewed(_: ir.Type, _: *api.Dimensions) api.Crossing {
    return .none;
}

fn allocationFailure(
    allocator: std.mem.Allocator,
    source: *ir.Operation,
    options: api.Request,
) !void {
    var diagnostic: ?api.Refusal = null;
    const analysis = try api.analyze(allocator, source, options, &diagnostic);
    defer analysis.deinit();
    try analysis.validate(source, options, &diagnostic);
}

fn rejectAlias(op: *const ir.Operation) ?[]const u8 {
    return if (std.mem.eql(u8, op.name.name, "fixture.alias")) "nested alias refused" else null;
}

fn nestedProgram(ctx: *ir.Context, write: bool, second_block: bool) !builtin_dialect.ModuleOp {
    const ty = try arith.getScalarType(ctx, .i64);
    const module = try builtin_dialect.ModuleOp.create(ctx, .unknown);
    errdefer module.op.erase();
    const function = try func.FuncOp.create(ctx, .unknown, "binding", &.{ty}, &.{});
    try module.getBodyBlock().addOperation(function.op);
    var state = ir.Operation.State.init("host.region", .unknown);
    state.num_regions = 1;
    state.operands = &.{function.getArgument(0)};
    const host = try ctx.createOperation(state);
    try function.getEntryBlock().addOperation(host);
    var body = try host.regions.items[0].addBlock();
    _ = try body.addArgument(ty, .unknown);
    if (second_block) {
        try body.addOperation(
            try ctx.createOperation(ir.Operation.State.init("host.yield", .unknown)),
        );
        body = try host.regions.items[0].addBlock();
        _ = try body.addArgument(ty, .unknown);
    }
    state = ir.Operation.State.init(if (write) "fixture.write" else "fixture.a", .unknown);
    state.operands = &.{body.getArgument(0).?};
    try body.addOperation(try ctx.createOperation(state));
    try body.addOperation(try ctx.createOperation(ir.Operation.State.init("host.yield", .unknown)));
    const ret = try func.ReturnOp.create(ctx, .unknown, &.{});
    try function.getEntryBlock().addOperation(ret.op);
    try ir.verifyOperation(module.op, ir.verify.default_options);
    ctx.seal();
    return module;
}

fn opaqueHost(_: ir.Type, _: *api.Dimensions) api.Crossing {
    return .none;
}

pub fn registerDraft(ctx: *ir.Context) !void {
    try registerFixture(ctx);
}

pub fn draftOptions(records: @import("../fixture/root.zig").Records) api.draft.Options {
    return .{ .register = registerDraft, .store = records.owner, .compiler_manifest = "draft-test", .compilation_inputs = "test-options" };
}

pub fn scalarFunction(ctx: *ir.Context, module: builtin_dialect.ModuleOp, name: []const u8, callee: ?[]const u8, public: bool) !func.FuncOp {
    const ty = try arith.getScalarType(ctx, .i64);
    const function = try func.FuncOp.create(ctx, .unknown, name, &.{ty}, &.{ty});
    try module.getBodyBlock().addOperation(function.op);
    if (!public) try ir.SymbolTable.setSymbolVisibility(function.op, .private);
    var value = function.getArgument(0);
    if (callee) |target| {
        const call = try func.CallOp.create(ctx, .unknown, target, &.{value}, &.{ty});
        try function.getEntryBlock().addOperation(call.op);
        value = call.op.getResult(0).?;
    }
    const ret = try func.ReturnOp.create(ctx, .unknown, &.{value});
    try function.getEntryBlock().addOperation(ret.op);
    return function;
}

fn scalarHost(ty: ir.Type, dimensions: *api.Dimensions) api.Crossing {
    return if (ty.getDialectTypeName()) |name|
        if (std.mem.eql(u8, name, "fixture.tensor")) .none else scalar(ty, dimensions)
    else
        .none;
}

pub fn callbackProgram(ctx: *ir.Context, reenters: bool) !builtin_dialect.ModuleOp {
    const ty = try arith.getScalarType(ctx, .i64);
    const module = try builtin_dialect.ModuleOp.create(ctx, .unknown);
    const main = try func.FuncOp.create(ctx, .unknown, "main", &.{ty}, &.{ty});
    try module.getBodyBlock().addOperation(main.op);
    _ = try scalarFunction(ctx, module, "callback", if (reenters) "main" else null, false);
    var state = ir.Operation.State.init("fixture.region", .unknown);
    state.operands = &.{main.getArgument(0)};
    state.result_types = &.{ty};
    state.addRegion();
    const region = try ctx.createOperation(state);
    try main.getEntryBlock().addOperation(region);
    const block = try region.getRegion(0).?.addBlock();
    const argument = try block.addArgument(ty, .unknown);
    const call = try func.CallOp.create(ctx, .unknown, "callback", &.{argument}, &.{ty});
    try block.addOperation(call.op);
    state = ir.Operation.State.init("fixture.yield", .unknown);
    state.operands = &.{call.op.getResult(0).?};
    try block.addOperation(try ctx.createOperation(state));
    const ret = try func.ReturnOp.create(ctx, .unknown, &.{region.getResult(0).?});
    try main.getEntryBlock().addOperation(ret.op);
    ctx.seal();
    return module;
}
