const std = @import("std");
const choir = struct {
    pub const ir = @import("core");
    pub const passes = @import("passes");
};
const backends_gpu = @import("../root.zig");

const lowering = backends_gpu.lowering;
const registration = backends_gpu.registration;

const ir = choir.ir;
const testing = std.testing;

pub fn parse(ctx: *ir.Context, source: []const u8) !*ir.Operation {
    std.debug.assert(source.len > 0);
    const module = try ir.parse.operation(ctx, source);
    errdefer module.erase();
    try ir.verifyOperation(module, .{});
    const printed = try ir.dump.operationAlloc(testing.allocator, module);
    defer testing.allocator.free(printed);
    try testing.expectEqualStrings(source, printed);
    return module;
}

pub fn lower(
    ctx: *ir.Context,
    source: []const u8,
    target: ?lowering.TargetLowering,
) !*ir.Operation {
    const module = try parse(ctx, source);
    errdefer module.erase();
    if (target) |target_lowering| {
        var pm = choir.passes.PassManager.init(testing.allocator);
        defer pm.deinit();
        pm.enableVerifier();
        try lowering.addTargetLoweringPipeline(&pm, target_lowering);
        try testing.expect(pm.run(module, ctx) == .success);
    }
    return module;
}

pub fn emitText(
    source: []const u8,
    entry_name: []const u8,
    target: ?lowering.TargetLowering,
    comptime emit: anytype,
) ![]u8 {
    return emitTextUnder(.{}, source, entry_name, target, emit);
}

pub fn emitTextUnder(
    policy: ir.interfaces.effects.ArithmeticPolicy,
    source: []const u8,
    entry_name: []const u8,
    target: ?lowering.TargetLowering,
    comptime emit: anytype,
) ![]u8 {
    std.debug.assert(entry_name.len > 0);
    var ctx = try ir.Context.init(testing.allocator, ir.Context.Limits.testing);
    defer ctx.deinit(testing.allocator);
    ctx.arithmetic_policy = policy;
    try registration.prepareCompilationDialects(&ctx);
    const module = try lower(&ctx, source, target);
    defer module.erase();
    return emit(testing.allocator, entry_name, module, null);
}

pub fn expectContains(text: []const u8, needle: []const u8) !void {
    std.debug.assert(needle.len > 0);
    if (std.mem.indexOf(u8, text, needle) == null) return error.TestExpectedContains;
}

pub fn expectAbsent(text: []const u8, needle: []const u8) !void {
    std.debug.assert(needle.len > 0);
    if (std.mem.indexOf(u8, text, needle) != null) return error.TestUnexpectedContains;
}
