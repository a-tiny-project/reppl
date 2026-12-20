const std = @import("std");
const gpu_abi = @import("gpu_abi");
const ir = @import("core");
const arith = @import("dialects").arith;
const composition = @import("../root.zig");
const api = @import("root.zig");

pub const route = api.Route{
    .pipeline = composition.pipeline.host,
    .product_stage = "host.input",
    .kind = .host,
    .selects = selects,
    .contains = contains,
    .crossing = crossing,
    .value_law = true,
};

fn selects(op: *const ir.Operation) bool {
    const namespace = op.name.getDialectNamespace();
    for ([_][]const u8{ "builtin", "func", "arith", "scf", "memref", "rc" }) |core| {
        if (std.mem.eql(u8, namespace, core)) return true;
    }
    return false;
}

fn contains(_: *const ir.Operation) ?[]const u8 {
    return null;
}

pub fn crossing(ty: ir.Type, _: *api.Dimensions) api.Crossing {
    const name = ty.getDialectTypeName() orelse return .none;
    if (std.mem.startsWith(u8, name, "memref")) {
        return .{ .reference = composition.module.linkage.signature.reference_view };
    }
    const dtype: gpu_abi.DType = switch (arith.types.scalarKindFromType(ty) orelse return .none) {
        .index => return .none,
        .bool => .i1,
        inline else => |kind| @field(gpu_abi.DType, @tagName(kind)),
    };
    return .{ .value = .{ .dtype = dtype, .dimensions = &.{}, .byte_size = dtype.sizeOf() } };
}

fn selectsFixture(op: *const ir.Operation) bool {
    return std.mem.startsWith(u8, op.name.name, "fixture.");
}
fn fixtureAdmits(_: *const ir.Operation) ?[]const u8 {
    return null;
}
const array_route = api.Route{
    .pipeline = .{ .name = "fixture.array", .version = 1 },
    .product_stage = "array",
    .kind = .array,
    .selects = selectsFixture,
    .contains = fixtureAdmits,
    .crossing = crossing,
    .value_law = true,
};
const routes = [_]api.Route{ route, array_route };
const dialects = @import("dialects");
const fixture = @import("test.zig");

fn registerWithMemref(ctx: *ir.Context) !void {
    try fixture.registerFixture(ctx);
    try ir.dialects.loadDialectSpec(ctx, dialects.MemrefDialect.spec);
}

fn program(ctx: *ir.Context, array_reads_buffer: bool) !dialects.BuiltinDialect.ModuleOp {
    try registerWithMemref(ctx);
    const scalar = try dialects.ArithDialect.getScalarType(ctx, .i64);
    const buffer = try dialects.MemrefDialect.getMemrefTypeDynamic(ctx, scalar, .host);
    const module = try dialects.BuiltinDialect.ModuleOp.create(ctx, .unknown);
    const helper = try dialects.FuncDialect.FuncOp.create(ctx, .unknown, "keep", &.{buffer}, &.{});
    try module.getBodyBlock().addOperation(helper.op);
    try ir.SymbolTable.setSymbolVisibility(helper.op, .private);
    try helper.getEntryBlock().addOperation((try dialects.FuncDialect.ReturnOp.create(ctx, .unknown, &.{})).op);
    const main = try dialects.FuncDialect.FuncOp.create(ctx, .unknown, "sample", &.{ buffer, scalar }, &.{scalar});
    try module.getBodyBlock().addOperation(main.op);
    const block = main.getEntryBlock();
    try block.addOperation((try dialects.FuncDialect.CallOp.create(ctx, .unknown, "keep", &.{main.getArgument(0)}, &.{})).op);
    var state = ir.Operation.State.init("fixture.a", .unknown);
    const operands = [_]*ir.Value{main.getArgument(if (array_reads_buffer) 0 else 1)};
    state.operands = &operands;
    const types = [_]ir.Type{scalar};
    state.result_types = &types;
    const op = try ctx.createOperation(state);
    try block.addOperation(op);
    try block.addOperation((try dialects.FuncDialect.ReturnOp.create(ctx, .unknown, &.{op.getResult(0).?})).op);
    try ir.verifyOperation(module.op, ir.verify.default_options);
    ctx.seal();
    return module;
}
