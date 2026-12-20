const std = @import("std");
const choir = @import("choir");
const dialect = @import("dialect.zig");
const max_components = @import("signature.zig").max_components;

const ir = choir.ir;
const BuiltinDialect = choir.dialects.BuiltinDialect;

fn nearestDouble(numerator: i64, denominator: i64) f64 {
    std.debug.assert(denominator > 0);
    std.debug.assert(@abs(numerator) <= 1 << 53);
    std.debug.assert(denominator <= 1 << 53);
    return @as(f64, @floatFromInt(numerator)) / @as(f64, @floatFromInt(denominator));
}

pub fn buildSampler(ctx: *ir.Context, numerator: i64, denominator: i64) !*ir.Operation {
    const loc = ir.Location.getUnknown();
    const church = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "bool");
    const interval = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "interval");

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    const block = try builder.createBlockWithLoc(&body, &.{}, loc);

    const draw = try dialect.ChurchDialect.UniformOp.leaf.createLeaf(ctx, loc, &.{}, &.{interval});
    try block.addOperation(draw.op);

    const threshold = try dialect.ChurchDialect.IntervalOp.leaf.createLeaf(
        ctx,
        loc,
        &.{},
        &.{interval},
    );
    try dialect.setReal(threshold.op, nearestDouble(numerator, denominator));
    try block.addOperation(threshold.op);

    const compare = try dialect.ChurchDialect.RealLtOp.leaf.createLeaf(
        ctx,
        loc,
        &.{ draw.op.getResult(0).?, threshold.op.getResult(0).? },
        &.{church},
    );
    try block.addOperation(compare.op);

    const returned = try dialect.ChurchDialect.RetOp.leaf.createLeaf(
        ctx,
        loc,
        &.{compare.op.getResult(0).?},
        &.{church},
    );
    try block.addOperation(returned.op);

    const yielded = try dialect.ChurchDialect.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{returned.op.getResult(0).?},
        &.{},
    );
    try block.addOperation(yielded.op);

    var regions = [_]*ir.Region{&body};
    const program = try dialect.ChurchDialect.ProgramOp.leaf.createOperation(
        ctx,
        loc,
        &.{},
        &.{church},
        &regions,
        &.{},
    );

    const module = try BuiltinDialect.ModuleOp.create(ctx, loc);
    errdefer module.op.erase();
    try module.getBodyBlock().addOperation(program.op);
    return module.op;
}

pub const sum_literals: usize = 512;

pub fn sumLiteral(term: usize) i64 {
    return @intCast((term - 1) % sum_literals + 1);
}

pub fn buildSum(ctx: *ir.Context, terms: usize) !*ir.Operation {
    std.debug.assert(terms > 0);
    const loc = ir.Location.getUnknown();
    const real = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "real");
    const church = dialect.ChurchDialect;

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    const block = try builder.createBlockWithLoc(&body, &.{}, loc);

    var sum: ?*ir.Value = null;
    for (1..terms + 1) |term| {
        const literal = try church.RealOp.leaf.createLeaf(ctx, loc, &.{}, &.{real});
        try dialect.setReal(literal.op, nearestDouble(sumLiteral(term), 1));
        try block.addOperation(literal.op);
        const value = literal.op.getResult(0).?;
        sum = if (sum) |left| added: {
            const add = try church.RealAddOp.leaf.createLeaf(ctx, loc, &.{ left, value }, &.{real});
            try block.addOperation(add.op);
            break :added add.op.getResult(0).?;
        } else value;
    }

    const returned = try church.RetOp.leaf.createLeaf(ctx, loc, &.{sum.?}, &.{real});
    try block.addOperation(returned.op);
    const yielded = try church.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{returned.op.getResult(0).?},
        &.{},
    );
    try block.addOperation(yielded.op);

    var regions = [_]*ir.Region{&body};
    const program = try church.ProgramOp.leaf.createOperation(
        ctx,
        loc,
        &.{},
        &.{real},
        &regions,
        &.{},
    );
    const module = try BuiltinDialect.ModuleOp.create(ctx, loc);
    errdefer module.op.erase();
    try module.getBodyBlock().addOperation(program.op);
    return module.op;
}

pub const Writer = struct {
    ctx: *ir.Context,
    block: *ir.Block,

    pub fn typ(self: Writer, key: []const u8) !ir.Type {
        return self.ctx.getDialectTypeFromNameWithKey(dialect.type_name, key);
    }

    pub fn leaf(
        self: Writer,
        comptime Op: type,
        operands: []const *ir.Value,
        key: []const u8,
    ) !*ir.Value {
        const op = try Op.leaf.createLeaf(
            self.ctx,
            ir.Location.getUnknown(),
            operands,
            &.{try self.typ(key)},
        );
        try self.block.addOperation(op.op);
        return op.op.getResult(0).?;
    }

    pub fn rational(
        self: Writer,
        comptime Op: type,
        key: []const u8,
        numerator: i64,
        denominator: i64,
    ) !*ir.Value {
        const op = try Op.leaf.createLeaf(
            self.ctx,
            ir.Location.getUnknown(),
            &.{},
            &.{try self.typ(key)},
        );
        try dialect.setReal(op.op, nearestDouble(numerator, denominator));
        try self.block.addOperation(op.op);
        return op.op.getResult(0).?;
    }

    pub fn natural(self: Writer, value: i64) !*ir.Value {
        const church = dialect.ChurchDialect;
        const op = try church.NatOp.leaf.createLeaf(
            self.ctx,
            ir.Location.getUnknown(),
            &.{},
            &.{try self.typ("nat")},
        );
        try church.NatOp.leaf.setI64Attr(op, "value", value);
        try self.block.addOperation(op.op);
        return op.op.getResult(0).?;
    }

    pub fn boolean(self: Writer, value: bool) !*ir.Value {
        const church = dialect.ChurchDialect;
        const op = try church.BoolOp.leaf.createLeaf(
            self.ctx,
            ir.Location.getUnknown(),
            &.{},
            &.{try self.typ("bool")},
        );
        try church.BoolOp.leaf.setBoolAttr(op, "value", value);
        try self.block.addOperation(op.op);
        return op.op.getResult(0).?;
    }

    pub fn atom(self: Writer, name: []const u8) !*ir.Value {
        const church = dialect.ChurchDialect;
        const op = try church.AtomOp.leaf.createLeaf(
            self.ctx,
            ir.Location.getUnknown(),
            &.{},
            &.{try self.typ("atom")},
        );
        try church.AtomOp.leaf.setStringAttr(op, "value", name);
        try self.block.addOperation(op.op);
        return op.op.getResult(0).?;
    }

    pub fn finish(self: Writer, value: *ir.Value) !void {
        const yielded = try dialect.ChurchDialect.YieldOp.leaf.createTerminator(
            self.ctx,
            ir.Location.getUnknown(),
            &.{value},
            &.{},
        );
        try self.block.addOperation(yielded.op);
    }

    pub fn nested(
        self: Writer,
        comptime Op: type,
        operands: []const *ir.Value,
        key: []const u8,
        arguments: []const ?[]const u8,
        bodies: anytype,
    ) !*ir.Value {
        return (try self.nestedOperation(Op, operands, key, arguments, bodies)).op.getResult(0).?;
    }

    pub fn nestedOperation(
        self: Writer,
        comptime Op: type,
        operands: []const *ir.Value,
        key: []const u8,
        arguments: []const ?[]const u8,
        bodies: anytype,
    ) !Op {
        const loc = ir.Location.getUnknown();
        var storage: [bodies.len]ir.Region = undefined;
        var regions: [bodies.len]*ir.Region = undefined;
        inline for (bodies, 0..) |body, index| {
            storage[index] = ir.context.initRegion(self.ctx);
            regions[index] = &storage[index];
            var builder = ir.OperationBuilder.init(self.ctx);
            var typed: [1]ir.Type = undefined;
            var count: usize = 0;
            if (arguments[index]) |argument| {
                typed[0] = try self.typ(argument);
                count = 1;
            }
            const types = typed[0..count];
            const block = try builder.createBlockWithLoc(regions[index], types, loc);
            const inner = Writer{ .ctx = self.ctx, .block = block };
            const argument: ?*ir.Value = if (types.len == 1) block.arguments.items[0] else null;
            try inner.finish(try body.fill(inner, argument));
        }
        defer for (storage[0..bodies.len]) |*region| region.deinit();
        const op = try Op.leaf.createOperation(
            self.ctx,
            loc,
            operands,
            &.{try self.typ(key)},
            regions[0..bodies.len],
            &.{},
        );
        try self.block.addOperation(op.op);
        return op;
    }
};

pub fn buildProgram(
    ctx: *ir.Context,
    argument: []const u8,
    answer: []const u8,
    body: anytype,
) !*ir.Operation {
    const loc = ir.Location.getUnknown();
    const church = dialect.ChurchDialect;
    var region = ir.context.initRegion(ctx);
    defer region.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    const outer = Writer{ .ctx = ctx, .block = undefined };
    const block = try builder.createBlockWithLoc(&region, &.{try outer.typ(argument)}, loc);
    const writer = Writer{ .ctx = ctx, .block = block };
    const value = try body.fill(writer, block.arguments.items[0]);
    try writer.finish(try writer.leaf(church.RetOp, &.{value}, answer));
    var regions = [_]*ir.Region{&region};
    const program = try church.ProgramOp.leaf.createOperation(
        ctx,
        loc,
        &.{},
        &.{try outer.typ(answer)},
        &regions,
        &.{},
    );
    const module = try BuiltinDialect.ModuleOp.create(ctx, loc);
    errdefer module.op.erase();
    try module.getBodyBlock().addOperation(program.op);
    return module.op;
}

fn buildCoinAttempt(ctx: *ir.Context, inner: *ir.Block) !void {
    const loc = ir.Location.getUnknown();
    const unit = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "unit");
    const boolean = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "bool");
    const outcome = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "sum(unit,unit)");
    const interval = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "interval");
    const church = dialect.ChurchDialect;
    const draw = try church.UniformOp.leaf.createLeaf(ctx, loc, &.{}, &.{interval});
    try inner.addOperation(draw.op);
    const half = try church.IntervalOp.leaf.createLeaf(ctx, loc, &.{}, &.{interval});
    try dialect.setReal(half.op, 0.5);
    try inner.addOperation(half.op);
    const below = try church.RealLtOp.leaf.createLeaf(
        ctx,
        loc,
        &.{ draw.op.getResult(0).?, half.op.getResult(0).? },
        &.{boolean},
    );
    try inner.addOperation(below.op);
    const nothing = try church.UnitOp.leaf.createLeaf(ctx, loc, &.{}, &.{unit});
    try inner.addOperation(nothing.op);
    const accepted = try church.InrOp.leaf.createLeaf(
        ctx,
        loc,
        &.{nothing.op.getResult(0).?},
        &.{outcome},
    );
    try inner.addOperation(accepted.op);
    const rejected = try church.InlOp.leaf.createLeaf(
        ctx,
        loc,
        &.{nothing.op.getResult(0).?},
        &.{outcome},
    );
    try inner.addOperation(rejected.op);
    const chosen = try church.SelectOp.leaf.createLeaf(
        ctx,
        loc,
        &.{ below.op.getResult(0).?, accepted.op.getResult(0).?, rejected.op.getResult(0).? },
        &.{outcome},
    );
    try inner.addOperation(chosen.op);
    const returned = try church.RetOp.leaf.createLeaf(
        ctx,
        loc,
        &.{chosen.op.getResult(0).?},
        &.{outcome},
    );
    try inner.addOperation(returned.op);
    const yielded = try church.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{returned.op.getResult(0).?},
        &.{},
    );
    try inner.addOperation(yielded.op);
}

pub fn buildLoop(ctx: *ir.Context, bound: i64) !*ir.Operation {
    return buildCoinLoop(ctx, bound);
}

/// Repeat the coin experiment until an attempt succeeds, with no bound on the
/// number of attempts.
pub fn buildExactLoop(ctx: *ir.Context) !*ir.Operation {
    return buildCoinLoop(ctx, null);
}

fn buildCoinLoop(ctx: *ir.Context, bound: ?i64) !*ir.Operation {
    const loc = ir.Location.getUnknown();
    const unit = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "unit");
    const church = dialect.ChurchDialect;

    var attempt = ir.context.initRegion(ctx);
    defer attempt.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    try buildCoinAttempt(ctx, try builder.createBlockWithLoc(&attempt, &.{unit}, loc));

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    const outer = try builder.createBlockWithLoc(&body, &.{}, loc);
    var attempts = [_]*ir.Region{&attempt};
    const initial = try church.UnitOp.leaf.createLeaf(ctx, loc, &.{}, &.{unit});
    try outer.addOperation(initial.op);
    const loop = try church.StateLoopOp.leaf.createOperation(
        ctx,
        loc,
        &.{initial.op.getResult(0).?},
        &.{unit},
        &attempts,
        &.{},
    );
    if (bound) |count| try church.StateLoopOp.leaf.setI64Attr(loop, "bound", count);
    try outer.addOperation(loop.op);
    const finished = try church.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{loop.op.getResult(0).?},
        &.{},
    );
    try outer.addOperation(finished.op);

    var regions = [_]*ir.Region{&body};
    const program = try church.ProgramOp.leaf.createOperation(
        ctx,
        loc,
        &.{},
        &.{unit},
        &regions,
        &.{},
    );
    const module = try BuiltinDialect.ModuleOp.create(ctx, loc);
    errdefer module.op.erase();
    try module.getBodyBlock().addOperation(program.op);
    return module.op;
}

fn buildRejectingAttempt(ctx: *ir.Context, inner: *ir.Block) !void {
    const loc = ir.Location.getUnknown();
    const unit = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "unit");
    const outcome = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "sum(unit,unit)");
    const church = dialect.ChurchDialect;
    const nothing = try church.UnitOp.leaf.createLeaf(ctx, loc, &.{}, &.{unit});
    try inner.addOperation(nothing.op);
    const rejected = try church.InlOp.leaf.createLeaf(
        ctx,
        loc,
        &.{nothing.op.getResult(0).?},
        &.{outcome},
    );
    try inner.addOperation(rejected.op);
    const returned = try church.RetOp.leaf.createLeaf(
        ctx,
        loc,
        &.{rejected.op.getResult(0).?},
        &.{outcome},
    );
    try inner.addOperation(returned.op);
    const yielded = try church.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{returned.op.getResult(0).?},
        &.{},
    );
    try inner.addOperation(yielded.op);
}

pub fn buildNestedLoop(ctx: *ir.Context, bound: i64, starved: bool) !*ir.Operation {
    const loc = ir.Location.getUnknown();
    const unit = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "unit");
    const church = dialect.ChurchDialect;
    var builder = ir.OperationBuilder.init(ctx);

    var inner_attempt = ir.context.initRegion(ctx);
    defer inner_attempt.deinit();
    const inner_block = try builder.createBlockWithLoc(&inner_attempt, &.{unit}, loc);
    if (starved) try buildRejectingAttempt(ctx, inner_block) else try buildCoinAttempt(ctx, inner_block);

    var attempt = ir.context.initRegion(ctx);
    defer attempt.deinit();
    const attempt_block = try builder.createBlockWithLoc(&attempt, &.{unit}, loc);
    var inner_regions = [_]*ir.Region{&inner_attempt};
    const inner_initial = try church.UnitOp.leaf.createLeaf(ctx, loc, &.{}, &.{unit});
    try attempt_block.addOperation(inner_initial.op);
    const inner = try church.StateLoopOp.leaf.createOperation(
        ctx,
        loc,
        &.{inner_initial.op.getResult(0).?},
        &.{unit},
        &inner_regions,
        &.{},
    );
    try church.StateLoopOp.leaf.setI64Attr(inner, "bound", bound);
    try attempt_block.addOperation(inner.op);
    try buildCoinAttempt(ctx, attempt_block);

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    const outer = try builder.createBlockWithLoc(&body, &.{}, loc);
    var attempts = [_]*ir.Region{&attempt};
    const initial = try church.UnitOp.leaf.createLeaf(ctx, loc, &.{}, &.{unit});
    try outer.addOperation(initial.op);
    const loop = try church.StateLoopOp.leaf.createOperation(
        ctx,
        loc,
        &.{initial.op.getResult(0).?},
        &.{unit},
        &attempts,
        &.{},
    );
    try church.StateLoopOp.leaf.setI64Attr(loop, "bound", bound);
    try outer.addOperation(loop.op);
    const finished = try church.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{loop.op.getResult(0).?},
        &.{},
    );
    try outer.addOperation(finished.op);

    var regions = [_]*ir.Region{&body};
    const program = try church.ProgramOp.leaf.createOperation(
        ctx,
        loc,
        &.{},
        &.{unit},
        &regions,
        &.{},
    );
    const module = try BuiltinDialect.ModuleOp.create(ctx, loc);
    errdefer module.op.erase();
    try module.getBodyBlock().addOperation(program.op);
    return module.op;
}

pub fn wideKey(buffer: []u8, lanes: usize) []const u8 {
    std.debug.assert(lanes > 0);
    var writer = std.Io.Writer.fixed(buffer);
    for (1..lanes) |_| writer.writeAll("product(real,") catch unreachable;
    writer.writeAll("real") catch unreachable;
    for (1..lanes) |_| writer.writeAll(")") catch unreachable;
    return writer.buffered();
}

pub const wide_lane: f64 = 3.0 / 8.0;

pub fn buildWideLoop(ctx: *ir.Context, lanes: usize) !*ir.Operation {
    std.debug.assert(lanes > 0 and lanes <= max_components);
    const loc = ir.Location.getUnknown();
    const church = dialect.ChurchDialect;
    const unit = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "unit");
    var key_buffer: [16 * max_components]u8 = undefined;
    const key = wideKey(&key_buffer, lanes);
    const payload_type = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, key);

    var attempt = ir.context.initRegion(ctx);
    defer attempt.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    const inner = try builder.createBlockWithLoc(&attempt, &.{unit}, loc);
    try fillWideAttempt(ctx, inner, lanes);

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    const outer = try builder.createBlockWithLoc(&body, &.{}, loc);
    var attempts = [_]*ir.Region{&attempt};
    const initial = try church.UnitOp.leaf.createLeaf(ctx, loc, &.{}, &.{unit});
    try outer.addOperation(initial.op);
    const loop = try church.StateLoopOp.leaf.createOperation(
        ctx,
        loc,
        &.{initial.op.getResult(0).?},
        &.{payload_type},
        &attempts,
        &.{},
    );
    try church.StateLoopOp.leaf.setI64Attr(loop, "bound", 1);
    try outer.addOperation(loop.op);
    const finished = try church.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{loop.op.getResult(0).?},
        &.{},
    );
    try outer.addOperation(finished.op);

    var regions = [_]*ir.Region{&body};
    const program = try church.ProgramOp.leaf.createOperation(
        ctx,
        loc,
        &.{},
        &.{payload_type},
        &regions,
        &.{},
    );
    const module = try BuiltinDialect.ModuleOp.create(ctx, loc);
    errdefer module.op.erase();
    try module.getBodyBlock().addOperation(program.op);
    return module.op;
}

fn fillWideAttempt(ctx: *ir.Context, inner: *ir.Block, lanes: usize) !void {
    const loc = ir.Location.getUnknown();
    const church = dialect.ChurchDialect;
    var key_buffer: [16 * max_components]u8 = undefined;
    var sum_buffer: [16 * max_components + 16]u8 = undefined;
    const key = wideKey(&key_buffer, lanes);
    const sum_key = try std.fmt.bufPrint(&sum_buffer, "sum(unit,{s})", .{key});
    const outcome = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, sum_key);
    const real = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "real");
    const literal = try church.RealOp.leaf.createLeaf(ctx, loc, &.{}, &.{real});
    try dialect.setReal(literal.op, 0.375);
    try inner.addOperation(literal.op);
    const lane = literal.op.getResult(0).?;
    var payload = lane;
    for (2..lanes + 1) |width| {
        const nested = try ctx.getDialectTypeFromNameWithKey(
            dialect.type_name,
            wideKey(&key_buffer, width),
        );
        const pair = try church.PairOp.leaf.createLeaf(ctx, loc, &.{ lane, payload }, &.{nested});
        try inner.addOperation(pair.op);
        payload = pair.op.getResult(0).?;
    }
    const accepted = try church.InrOp.leaf.createLeaf(ctx, loc, &.{payload}, &.{outcome});
    try inner.addOperation(accepted.op);
    const returned = try church.RetOp.leaf.createLeaf(
        ctx,
        loc,
        &.{accepted.op.getResult(0).?},
        &.{outcome},
    );
    try inner.addOperation(returned.op);
    const ended = try church.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{returned.op.getResult(0).?},
        &.{},
    );
    try inner.addOperation(ended.op);
}

pub const state_start: f64 = 3.0 / 8.0;

pub fn buildStateLoop(ctx: *ir.Context, bound: i64) !*ir.Operation {
    const loc = ir.Location.getUnknown();
    const real = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "real");
    const outcome = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "sum(real,real)");
    const church = dialect.ChurchDialect;

    var step = ir.context.initRegion(ctx);
    defer step.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    const inner = try builder.createBlockWithLoc(&step, &.{real}, loc);
    const answered = try church.InrOp.leaf.createLeaf(
        ctx,
        loc,
        &.{inner.arguments.items[0]},
        &.{outcome},
    );
    try inner.addOperation(answered.op);
    const returned = try church.RetOp.leaf.createLeaf(
        ctx,
        loc,
        &.{answered.op.getResult(0).?},
        &.{outcome},
    );
    try inner.addOperation(returned.op);
    const ended = try church.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{returned.op.getResult(0).?},
        &.{},
    );
    try inner.addOperation(ended.op);

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    const outer = try builder.createBlockWithLoc(&body, &.{}, loc);
    const start = try church.RealOp.leaf.createLeaf(ctx, loc, &.{}, &.{real});
    try dialect.setReal(start.op, state_start);
    try outer.addOperation(start.op);
    var steps = [_]*ir.Region{&step};
    const loop = try church.StateLoopOp.leaf.createOperation(
        ctx,
        loc,
        &.{start.op.getResult(0).?},
        &.{real},
        &steps,
        &.{},
    );
    try church.StateLoopOp.leaf.setI64Attr(loop, "bound", bound);
    try outer.addOperation(loop.op);
    const finished = try church.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{loop.op.getResult(0).?},
        &.{},
    );
    try outer.addOperation(finished.op);

    var regions = [_]*ir.Region{&body};
    const program = try church.ProgramOp.leaf.createOperation(
        ctx,
        loc,
        &.{},
        &.{real},
        &regions,
        &.{},
    );
    const module = try BuiltinDialect.ModuleOp.create(ctx, loc);
    errdefer module.op.erase();
    try module.getBodyBlock().addOperation(program.op);
    return module.op;
}

pub const Fail = struct {
    key: []const u8,

    pub fn fill(self: Fail, w: Writer, _: ?*ir.Value) !*ir.Value {
        return w.leaf(dialect.ChurchDialect.FailOp, &.{}, self.key);
    }
};

pub const Answer = struct {
    key: []const u8,

    pub fn fill(self: Answer, w: Writer, argument: ?*ir.Value) !*ir.Value {
        return w.leaf(dialect.ChurchDialect.RetOp, &.{argument.?}, self.key);
    }
};

pub const Cast = struct {
    floor: enum { none, before, after } = .none,

    pub fn fill(self: Cast, w: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const x = argument.?;
        if (self.floor == .before) _ = try w.leaf(church.NatFloorOp, &.{x}, "nat");
        const classified = try w.leaf(church.RealClassifyOp, &.{x}, "sum(unit,positive)");
        const arms = .{ Fail{ .key = "positive" }, Answer{ .key = "positive" } };
        const sides: []const ?[]const u8 = &.{ "unit", "positive" };
        const cast = try w.nested(church.CaseOp, &.{classified}, "positive", sides, arms);
        if (self.floor == .after) _ = try w.leaf(church.NatFloorOp, &.{x}, "nat");
        return cast;
    }
};

pub const walk_start: f64 = 2;

const FailingStep = struct {
    pub fn fill(_: FailingStep, w: Writer, state: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const outcome = "sum(real,real)";
        _ = try w.leaf(church.UniformOp, &.{}, "interval");
        const cast = try Cast.fill(.{}, w, state);
        const real = try w.leaf(church.RealWidenOp, &.{cast}, "real");
        const one = try w.rational(church.RealOp, "real", 1, 1);
        const next = try w.leaf(church.RealSubOp, &.{ real, one }, "real");
        const again = try w.leaf(church.InlOp, &.{next}, outcome);
        return w.leaf(church.RetOp, &.{again}, outcome);
    }
};

const FailingWalk = struct {
    bound: i64,

    pub fn fill(self: FailingWalk, w: Writer, _: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const start = try w.rational(church.RealOp, "real", @intFromFloat(walk_start), 1);
        const steps = .{FailingStep{}};
        const state: []const ?[]const u8 = &.{"real"};
        const loop = try w.nestedOperation(church.StateLoopOp, &.{start}, "real", state, steps);
        try church.StateLoopOp.leaf.setI64Attr(loop, "bound", self.bound);
        return loop.op.getResult(0).?;
    }
};

pub fn buildFailingWalk(ctx: *ir.Context, bound: i64) !*ir.Operation {
    return buildProgram(ctx, "unit", "real", FailingWalk{ .bound = bound });
}

pub fn buildIdentity(ctx: *ir.Context, key: []const u8) !*ir.Operation {
    const loc = ir.Location.getUnknown();
    const typ = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, key);
    const church = dialect.ChurchDialect;

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    const block = try builder.createBlockWithLoc(&body, &.{typ}, loc);
    const returned = try church.RetOp.leaf.createLeaf(ctx, loc, &.{block.arguments.items[0]}, &.{typ});
    try block.addOperation(returned.op);
    const yielded = try church.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{returned.op.getResult(0).?},
        &.{},
    );
    try block.addOperation(yielded.op);

    var regions = [_]*ir.Region{&body};
    const program = try church.ProgramOp.leaf.createOperation(
        ctx,
        loc,
        &.{},
        &.{typ},
        &regions,
        &.{},
    );
    const module = try BuiltinDialect.ModuleOp.create(ctx, loc);
    errdefer module.op.erase();
    try module.getBodyBlock().addOperation(program.op);
    return module.op;
}

pub const written_tensor = "tensor(3,real)";
const written_list = "data(0,sorts(sort(ctor(unit,children()),ctor(unit,children(0)))))";
const written_layer = "sum(unit,product(unit," ++ written_list ++ "))";
const written_turn = "sum(unit,product(unit," ++ written_tensor ++ "))";

const WrittenEntry = struct {
    held: *ir.Value,

    pub fn fill(self: WrittenEntry, writer: Writer, position: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const entry = try writer.leaf(church.TensorIndexOp, &.{ self.held, position.? }, "real");
        const two = try writer.rational(church.RealOp, "real", 2, 1);
        const one = try writer.rational(church.RealOp, "real", 1, 1);
        const doubled = try writer.leaf(church.RealMulOp, &.{ entry, two }, "real");
        return writer.leaf(church.RealAddOp, &.{ doubled, one }, "real");
    }
};

const WrittenStart = struct {
    start: *ir.Value,

    pub fn fill(self: WrittenStart, _: Writer, _: ?*ir.Value) !*ir.Value {
        return self.start;
    }
};

const WrittenStep = struct {
    pub fn fill(_: WrittenStep, writer: Writer, cell: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const held = try writer.leaf(church.SecondOp, &.{cell.?}, written_tensor);
        const index = [_]?[]const u8{"index(3)"};
        return writer.nested(church.TabulateOp, &.{}, written_tensor, &index, .{WrittenEntry{ .held = held }});
    }
};

const WrittenAlgebra = struct {
    start: *ir.Value,

    pub fn fill(self: WrittenAlgebra, writer: Writer, layer: ?*ir.Value) !*ir.Value {
        const sides = [_]?[]const u8{ "unit", "product(unit," ++ written_tensor ++ ")" };
        return writer.nested(
            dialect.ChurchDialect.ValueCaseOp,
            &.{layer.?},
            written_tensor,
            &sides,
            .{ WrittenStart{ .start = self.start }, WrittenStep{} },
        );
    }
};

const WrittenFold = struct {
    count: usize,

    pub fn fill(self: WrittenFold, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const unit = try writer.leaf(church.UnitOp, &.{}, "unit");
        var list = try writer.leaf(church.DataRollOp, &.{try writer.leaf(church.InlOp, &.{unit}, written_layer)}, written_list);
        for (0..self.count) |_| {
            const cell = try writer.leaf(church.PairOp, &.{ unit, list }, "product(unit," ++ written_list ++ ")");
            list = try writer.leaf(church.DataRollOp, &.{try writer.leaf(church.InrOp, &.{cell}, written_layer)}, written_list);
        }
        const turn = [_]?[]const u8{written_turn};
        const algebra = try writer.nested(
            church.LamOp,
            &.{},
            "arrow(" ++ written_turn ++ "," ++ written_tensor ++ ")",
            &turn,
            .{WrittenAlgebra{ .start = argument.? }},
        );
        return writer.leaf(church.DataFoldOp, &.{ algebra, list }, written_tensor);
    }
};

/// Build a list of `count` units and fold it from the right. Each step maps the
/// three entries of the state `v` to `2 v + 1`.
pub fn buildWrittenFold(ctx: *ir.Context, count: usize) !*ir.Operation {
    return buildProgram(ctx, written_tensor, written_tensor, WrittenFold{ .count = count });
}

pub const given_list = "data(0,sorts(sort(ctor(unit,children()),ctor(real,children(0)))))";
pub const given_argument = "product(" ++ written_tensor ++ "," ++ given_list ++ ")";
const given_step = "product(unit,product(real," ++ written_tensor ++ "))";

const GivenEntry = struct {
    state: *ir.Value,
    element: *ir.Value,

    pub fn fill(self: GivenEntry, writer: Writer, position: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const entry = try writer.leaf(church.TensorIndexOp, &.{ self.state, position.? }, "real");
        const two = try writer.rational(church.RealOp, "real", 2, 1);
        const doubled = try writer.leaf(church.RealMulOp, &.{ entry, two }, "real");
        return writer.leaf(church.RealAddOp, &.{ doubled, self.element }, "real");
    }
};

const GivenStep = struct {
    pub fn fill(_: GivenStep, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const cell = try writer.leaf(church.SecondOp, &.{argument.?}, "product(real," ++ written_tensor ++ ")");
        const element = try writer.leaf(church.FirstOp, &.{cell}, "real");
        const state = try writer.leaf(church.SecondOp, &.{cell}, written_tensor);
        const index = [_]?[]const u8{"index(3)"};
        return writer.nested(church.TabulateOp, &.{}, written_tensor, &index, .{GivenEntry{ .state = state, .element = element }});
    }
};

const GivenChain = struct {
    pub fn fill(_: GivenChain, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const start = try writer.leaf(church.FirstOp, &.{argument.?}, written_tensor);
        const list = try writer.leaf(church.SecondOp, &.{argument.?}, given_list);
        const unit = try writer.leaf(church.UnitOp, &.{}, "unit");
        const step = [_]?[]const u8{given_step};
        return writer.nested(church.DataChainOp, &.{ list, start, unit }, written_tensor, &step, .{GivenStep{}});
    }
};

/// Fold a list of reals from the left, updating a state of three reals by `s ↦
/// 2 s + x` for each element `x`. Reserve `capacity` words for the input
/// records.
pub fn buildGivenChain(ctx: *ir.Context, capacity: i64) !*ir.Operation {
    const module = try buildProgram(ctx, given_argument, written_tensor, GivenChain{});
    errdefer module.erase();
    const program = try @import("signature.zig").programOf(module);
    try program.setAttr("data_arena_words", try ctx.getI64Attr(capacity));
    try program.setAttr("data_input_words", try ctx.getI64Attr(capacity));
    return module;
}

pub const drawn_pair = "product(interval,interval)";
pub const drawn_chain_argument = "product(" ++ drawn_pair ++ "," ++ given_list ++ ")";
const drawn_turn = "sum(unit,product(unit," ++ drawn_pair ++ "))";

fn drawnShift(writer: Writer, state: *ir.Value) !*ir.Value {
    const church = dialect.ChurchDialect;
    const later = try writer.leaf(church.SecondOp, &.{state}, "interval");
    const drawn = try writer.leaf(church.UniformOp, &.{}, "interval");
    return writer.leaf(church.PairOp, &.{ later, drawn }, drawn_pair);
}

const DrawnChainStep = struct {
    pub fn fill(_: DrawnChainStep, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const cell = try writer.leaf(church.SecondOp, &.{argument.?}, "product(real," ++ drawn_pair ++ ")");
        return drawnShift(writer, try writer.leaf(church.SecondOp, &.{cell}, drawn_pair));
    }
};

const DrawnChain = struct {
    pub fn fill(_: DrawnChain, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const start = try writer.leaf(church.FirstOp, &.{argument.?}, drawn_pair);
        const list = try writer.leaf(church.SecondOp, &.{argument.?}, given_list);
        const unit = try writer.leaf(church.UnitOp, &.{}, "unit");
        const step = [_]?[]const u8{"product(unit,product(real," ++ drawn_pair ++ "))"};
        return writer.nested(church.DataChainOp, &.{ list, start, unit }, drawn_pair, &step, .{DrawnChainStep{}});
    }
};

/// Fold the input list from the left. For each element draw a fresh `u` and
/// replace the pair `s` by `(s.2, u)`.
pub fn buildDrawnChain(ctx: *ir.Context, capacity: i64) !*ir.Operation {
    const module = try buildProgram(ctx, drawn_chain_argument, drawn_pair, DrawnChain{});
    errdefer module.erase();
    const program = try @import("signature.zig").programOf(module);
    try program.setAttr("data_arena_words", try ctx.getI64Attr(capacity));
    try program.setAttr("data_input_words", try ctx.getI64Attr(capacity));
    return module;
}

const DrawnStart = struct {
    start: *ir.Value,

    pub fn fill(self: DrawnStart, _: Writer, _: ?*ir.Value) !*ir.Value {
        return self.start;
    }
};

const DrawnFoldStep = struct {
    pub fn fill(_: DrawnFoldStep, writer: Writer, cell: ?*ir.Value) !*ir.Value {
        return drawnShift(writer, try writer.leaf(dialect.ChurchDialect.SecondOp, &.{cell.?}, drawn_pair));
    }
};

const DrawnAlgebra = struct {
    start: *ir.Value,

    pub fn fill(self: DrawnAlgebra, writer: Writer, layer: ?*ir.Value) !*ir.Value {
        const sides = [_]?[]const u8{ "unit", "product(unit," ++ drawn_pair ++ ")" };
        return writer.nested(dialect.ChurchDialect.ValueCaseOp, &.{layer.?}, drawn_pair, &sides, .{ DrawnStart{ .start = self.start }, DrawnFoldStep{} });
    }
};

const DrawnFold = struct {
    count: usize,

    pub fn fill(self: DrawnFold, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const unit = try writer.leaf(church.UnitOp, &.{}, "unit");
        var list = try writer.leaf(church.DataRollOp, &.{try writer.leaf(church.InlOp, &.{unit}, written_layer)}, written_list);
        for (0..self.count) |_| {
            const cell = try writer.leaf(church.PairOp, &.{ unit, list }, "product(unit," ++ written_list ++ ")");
            list = try writer.leaf(church.DataRollOp, &.{try writer.leaf(church.InrOp, &.{cell}, written_layer)}, written_list);
        }
        const turn = [_]?[]const u8{drawn_turn};
        const algebra = try writer.nested(church.LamOp, &.{}, "arrow(" ++ drawn_turn ++ "," ++ drawn_pair ++ ")", &turn, .{DrawnAlgebra{ .start = argument.? }});
        return writer.leaf(church.DataFoldOp, &.{ algebra, list }, drawn_pair);
    }
};

/// Build a list of `count` units and fold it from the right. Each step draws a
/// fresh `u` and replaces the pair `s` by `(s.2, u)`.
pub fn buildDrawnFold(ctx: *ir.Context, count: usize) !*ir.Operation {
    return buildProgram(ctx, drawn_pair, drawn_pair, DrawnFold{ .count = count });
}

pub const table_argument = "product(" ++ written_tensor ++ ",real)";

const TableScale = struct {
    scales: *ir.Value,
    position: *ir.Value,

    pub fn fill(self: TableScale, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const scale = try writer.leaf(church.TensorIndexOp, &.{ self.scales, self.position }, "real");
        return writer.leaf(church.RealMulOp, &.{ scale, argument.? }, "real");
    }
};

const TableEntry = struct {
    scales: *ir.Value,

    pub fn fill(self: TableEntry, writer: Writer, position: ?*ir.Value) !*ir.Value {
        const real = [_]?[]const u8{"real"};
        return writer.nested(dialect.ChurchDialect.LamOp, &.{}, "arrow(real,real)", &real, .{TableScale{ .scales = self.scales, .position = position.? }});
    }
};

const TableApplied = struct {
    table: *ir.Value,
    given: *ir.Value,

    pub fn fill(self: TableApplied, writer: Writer, position: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const function = try writer.leaf(church.TensorIndexOp, &.{ self.table, position.? }, "arrow(real,real)");
        const once = try writer.leaf(church.AppOp, &.{ function, self.given }, "real");
        return writer.leaf(church.AppOp, &.{ function, once }, "real");
    }
};

const TableOfFunctions = struct {
    pub fn fill(_: TableOfFunctions, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const scales = try writer.leaf(church.FirstOp, &.{argument.?}, written_tensor);
        const given = try writer.leaf(church.SecondOp, &.{argument.?}, "real");
        const index = [_]?[]const u8{"index(3)"};
        const table = try writer.nested(church.TabulateOp, &.{}, "tensor(3,arrow(real,real))", &index, .{TableEntry{ .scales = scales }});
        return writer.nested(church.TabulateOp, &.{}, written_tensor, &index, .{TableApplied{ .table = table, .given = given }});
    }
};

/// Form a tensor of three functions `f[i](y) = t[i] * y`. Apply each function
/// twice to `x` and return the three results.
pub fn buildTableOfFunctions(ctx: *ir.Context) !*ir.Operation {
    return buildProgram(ctx, table_argument, written_tensor, TableOfFunctions{});
}

pub const wide_row = "tensor(4096,real)";
pub const wide_table_argument = "product(tensor(3," ++ wide_row ++ "),real)";

const WideScale = struct {
    rows: *ir.Value,
    position: *ir.Value,

    pub fn fill(self: WideScale, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const row = try writer.leaf(church.TensorIndexOp, &.{ self.rows, self.position }, wide_row);
        const scale = try writer.leaf(church.ReduceSumOp, &.{row}, "real");
        return writer.leaf(church.RealMulOp, &.{ scale, argument.? }, "real");
    }
};

const WideEntry = struct {
    rows: *ir.Value,

    pub fn fill(self: WideEntry, writer: Writer, position: ?*ir.Value) !*ir.Value {
        const real = [_]?[]const u8{"real"};
        return writer.nested(dialect.ChurchDialect.LamOp, &.{}, "arrow(real,real)", &real, .{WideScale{ .rows = self.rows, .position = position.? }});
    }
};

const WideTable = struct {
    pub fn fill(_: WideTable, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const rows = try writer.leaf(church.FirstOp, &.{argument.?}, "tensor(3," ++ wide_row ++ ")");
        const given = try writer.leaf(church.SecondOp, &.{argument.?}, "real");
        const index = [_]?[]const u8{"index(3)"};
        const table = try writer.nested(church.TabulateOp, &.{}, "tensor(3,arrow(real,real))", &index, .{WideEntry{ .rows = rows }});
        return writer.nested(church.TabulateOp, &.{}, written_tensor, &index, .{TableApplied{ .table = table, .given = given }});
    }
};

/// For each row `i`, apply `f[i](y) = (∑ t[i]) * y` twice to `x`. Each function
/// reads a row of 4,096 reals. Together the rows exceed the 64 KiB available in
/// the closure heap.
pub fn buildWideTable(ctx: *ir.Context) !*ir.Operation {
    return buildProgram(ctx, wide_table_argument, written_tensor, WideTable{});
}

pub const Echo = struct {
    pub fn fill(_: Echo, _: Writer, argument: ?*ir.Value) !*ir.Value {
        return argument.?;
    }
};

pub fn Tabulate(comptime Body: type) type {
    return struct {
        key: []const u8,
        index: []const u8,
        body: Body,

        pub fn fill(self: @This(), writer: Writer, _: ?*ir.Value) !*ir.Value {
            const index = [_]?[]const u8{self.index};
            return writer.nested(
                dialect.ChurchDialect.TabulateOp,
                &.{},
                self.key,
                &index,
                .{self.body},
            );
        }
    };
}

const One = struct {
    pub fn fill(_: One, writer: Writer, _: ?*ir.Value) !*ir.Value {
        return writer.rational(dialect.ChurchDialect.RealOp, "real", 1, 1);
    }
};

const Same = struct {
    pub fn fill(_: Same, _: Writer, argument: ?*ir.Value) !*ir.Value {
        return argument.?;
    }
};

const TabulatedSum = struct {
    tensor: []const u8,
    index: []const u8,
    mapped: bool,

    pub fn fill(self: TabulatedSum, writer: Writer, _: ?*ir.Value) !*ir.Value {
        const tabulate = Tabulate(One){ .key = self.tensor, .index = self.index, .body = .{} };
        const ones = try tabulate.fill(writer, null);
        if (!self.mapped) return writer.leaf(dialect.ChurchDialect.ReduceSumOp, &.{ones}, "real");
        const element = [_]?[]const u8{"real"};
        const mapped = try writer.nested(
            dialect.ChurchDialect.VmapOp,
            &.{ones},
            self.tensor,
            &element,
            .{Same{}},
        );
        return writer.leaf(dialect.ChurchDialect.ReduceSumOp, &.{mapped}, "real");
    }
};

pub fn buildTabulatedSum(ctx: *ir.Context, count: u64) !*ir.Operation {
    std.debug.assert(count < 8);
    return buildOnes(ctx, count, true);
}

pub const dot_real = "product(tensor(4,real),tensor(4,real))";
pub const dot_nnreal = "product(tensor(4,nnreal),tensor(4,nnreal))";

fn DotTerm(comptime scalar: []const u8, comptime Multiply: type) type {
    return struct {
        argument: *ir.Value,

        pub fn fill(self: @This(), writer: Writer, position: ?*ir.Value) !*ir.Value {
            const church = dialect.ChurchDialect;
            const row = "tensor(4," ++ scalar ++ ")";
            const left = try writer.leaf(church.FirstOp, &.{self.argument}, row);
            const right = try writer.leaf(church.SecondOp, &.{self.argument}, row);
            const a = try writer.leaf(church.TensorIndexOp, &.{ left, position.? }, scalar);
            const b = try writer.leaf(church.TensorIndexOp, &.{ right, position.? }, scalar);
            return writer.leaf(Multiply, &.{ a, b }, scalar);
        }
    };
}

fn DotProduct(comptime scalar: []const u8, comptime Multiply: type) type {
    return struct {
        pub fn fill(_: @This(), writer: Writer, argument: ?*ir.Value) !*ir.Value {
            const church = dialect.ChurchDialect;
            const index = [_]?[]const u8{"index(4)"};
            const terms = try writer.nested(
                church.TabulateOp,
                &.{},
                "tensor(4," ++ scalar ++ ")",
                &index,
                .{DotTerm(scalar, Multiply){ .argument = argument.? }},
            );
            const total = try writer.leaf(church.ReduceSumOp, &.{terms}, scalar);
            if (std.mem.eql(u8, scalar, "real")) return total;
            return writer.leaf(church.RealWidenOp, &.{total}, "real");
        }
    };
}

pub fn buildDotProduct(ctx: *ir.Context, real: bool) !*ir.Operation {
    const church = dialect.ChurchDialect;
    if (real) {
        return buildProgram(ctx, dot_real, "real", DotProduct("real", church.RealMulOp){});
    }
    return buildProgram(ctx, dot_nnreal, "real", DotProduct("nnreal", church.RealMulOp){});
}

pub fn buildSumOfOnes(ctx: *ir.Context, count: u64) !*ir.Operation {
    return buildOnes(ctx, count, false);
}

fn buildOnes(ctx: *ir.Context, count: u64, mapped: bool) !*ir.Operation {
    var tensor: [48]u8 = undefined;
    var index: [48]u8 = undefined;
    return buildProgram(ctx, "unit", "real", TabulatedSum{
        .tensor = try std.fmt.bufPrint(&tensor, "tensor({d},real)", .{count}),
        .index = try std.fmt.bufPrint(&index, "index({d})", .{count}),
        .mapped = mapped,
    });
}

const Copy = struct {
    weights: *ir.Value,

    pub fn fill(self: Copy, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        return writer.leaf(dialect.ChurchDialect.TensorIndexOp, &.{ self.weights, argument.? }, "nnreal");
    }
};

const ChildDraws = struct {
    weights: *ir.Value,
    tensor: []const u8,
    index: []const u8,
    draws: usize,

    pub fn fill(self: ChildDraws, writer: Writer, _: ?*ir.Value) !*ir.Value {
        var lane: *ir.Value = undefined;
        for (0..self.draws) |_| {
            const copied = try (Tabulate(Copy){
                .key = self.tensor,
                .index = self.index,
                .body = .{ .weights = self.weights },
            }).fill(writer, null);
            lane = try writer.leaf(dialect.ChurchDialect.CategoricalOp, &.{copied}, self.index);
        }
        return lane;
    }
};

const Ancestors = struct {
    tensor: []const u8,
    index: []const u8,
    parents: []const u8,
    draws: usize,
    maps: usize = 1,

    pub fn fill(self: Ancestors, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        std.debug.assert(self.maps > 0);
        var answer: *ir.Value = undefined;
        for (0..self.maps) |_| {
            const identity = try (Tabulate(Echo){
                .key = self.parents,
                .index = self.index,
                .body = .{},
            }).fill(writer, null);
            const element = [_]?[]const u8{self.index};
            answer = try writer.nested(dialect.ChurchDialect.VmapOp, &.{identity}, self.parents, &element, .{ChildDraws{
                .weights = argument.?,
                .tensor = self.tensor,
                .index = self.index,
                .draws = self.draws,
            }});
        }
        return answer;
    }
};

pub fn buildAncestors(ctx: *ir.Context, count: u64, draws: usize) !*ir.Operation {
    return buildAncestorMaps(ctx, count, draws, 1);
}

pub fn buildAncestorMaps(ctx: *ir.Context, count: u64, draws: usize, maps: usize) !*ir.Operation {
    var tensor: [48]u8 = undefined;
    var index: [48]u8 = undefined;
    var parents: [64]u8 = undefined;
    const ancestors = Ancestors{
        .tensor = try std.fmt.bufPrint(&tensor, "tensor({d},nnreal)", .{count}),
        .index = try std.fmt.bufPrint(&index, "index({d})", .{count}),
        .parents = try std.fmt.bufPrint(&parents, "tensor({d},index({d}))", .{ count, count }),
        .draws = draws,
        .maps = maps,
    };
    return buildProgram(ctx, ancestors.tensor, ancestors.parents, ancestors);
}

const NatToRealReject = struct {
    pub fn fill(_: NatToRealReject, writer: Writer, _: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const unit = try writer.leaf(church.UnitOp, &.{}, "unit");
        return writer.leaf(church.InlOp, &.{unit}, "sum(unit,nat)");
    }
};

pub const NatToReal = struct {
    exhausted: bool = false,

    pub fn fill(self: NatToReal, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const natural = if (self.exhausted) loop: {
            const state = try writer.leaf(church.UnitOp, &.{}, "unit");
            const op = try writer.nestedOperation(
                church.StateLoopOp,
                &.{state},
                "nat",
                &.{"unit"},
                .{NatToRealReject{}},
            );
            try church.StateLoopOp.leaf.setI64Attr(op, "bound", 1);
            break :loop op.op.getResult(0).?;
        } else argument.?;
        return writer.leaf(church.NatToRealOp, &.{natural}, "real");
    }
};

const IndexReject = struct {
    outcome: []const u8,

    pub fn fill(self: IndexReject, writer: Writer, _: ?*ir.Value) !*ir.Value {
        const unit = try writer.leaf(dialect.ChurchDialect.UnitOp, &.{}, "unit");
        return writer.leaf(dialect.ChurchDialect.InlOp, &.{unit}, self.outcome);
    }
};

pub const IndexArithmetic = struct {
    add: bool,
    first: []const u8,
    second: []const u8,
    checked: []const u8,
    exhausted: ?[]const u8 = null,

    pub fn fill(self: IndexArithmetic, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const left = if (self.exhausted) |outcome| loop: {
            const state = try writer.leaf(church.UnitOp, &.{}, "unit");
            const op = try writer.nestedOperation(
                church.StateLoopOp,
                &.{state},
                self.first,
                &.{"unit"},
                .{IndexReject{ .outcome = outcome }},
            );
            try church.StateLoopOp.leaf.setI64Attr(op, "bound", 1);
            break :loop op.op.getResult(0).?;
        } else try writer.leaf(church.FirstOp, &.{argument.?}, self.first);
        const right = try writer.leaf(church.SecondOp, &.{argument.?}, self.second);
        return if (self.add)
            writer.leaf(church.IndexAddOp, &.{ left, right }, self.checked)
        else
            writer.leaf(church.IndexSubOp, &.{ left, right }, self.checked);
    }
};

pub const LiteralWords = struct {
    values: []const i64,

    pub fn fill(self: LiteralWords, writer: Writer, _: ?*ir.Value) !*ir.Value {
        const cap = @import("signature.zig").max_literal_lanes;
        std.debug.assert(self.values.len <= cap);
        var attrs: [cap]ir.Attribute = undefined;
        for (self.values, attrs[0..self.values.len]) |value, *attr| {
            attr.* = try writer.ctx.getI64Attr(value);
        }
        var key_bytes: ["tensor(,nat)".len + 20]u8 = undefined;
        const key = try std.fmt.bufPrint(&key_bytes, "tensor({d},nat)", .{self.values.len});
        const op = try dialect.ChurchDialect.TensorOp.leaf.createLeaf(
            writer.ctx,
            ir.Location.getUnknown(),
            &.{},
            &.{try writer.typ(key)},
        );
        try op.op.setAttr("entries", try writer.ctx.getArrayAttr(attrs[0..self.values.len]));
        try writer.block.addOperation(op.op);
        return op.op.getResult(0).?;
    }
};

pub const ChildMean = enum { plain, latching_ahead, drawn };

const Copied = struct {
    values: *ir.Value,
    element: []const u8,

    pub fn fill(self: Copied, writer: Writer, position: ?*ir.Value) !*ir.Value {
        return writer.leaf(dialect.ChurchDialect.TensorIndexOp, &.{ self.values, position.? }, self.element);
    }
};

const ChildMeanBody = struct {
    values: *ir.Value,
    tensor: []const u8,
    index: []const u8,
    element: []const u8,
    count: u64,
    shape: ChildMean,

    pub fn fill(self: ChildMeanBody, writer: Writer, position: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const own = try writer.leaf(church.TensorIndexOp, &.{ self.values, position.? }, self.element);
        const scaled = if (self.shape == .latching_ahead)
            try writer.leaf(church.RealMulOp, &.{ own, own }, self.element)
        else
            own;
        const entries = try (Tabulate(Copied){
            .key = self.tensor,
            .index = self.index,
            .body = .{ .values = self.values, .element = self.element },
        }).fill(writer, null);
        const total = try writer.leaf(church.ReduceSumOp, &.{entries}, self.element);
        const denominator: i64 = @intCast(@max(self.count, 1));
        const scale = if (std.mem.eql(u8, self.element, "real"))
            try writer.rational(church.RealOp, "real", 1, denominator)
        else
            try writer.rational(church.NnrealOp, "nnreal", 1, denominator);
        const mean = try writer.leaf(church.RealMulOp, &.{ scale, total }, self.element);
        return writer.leaf(church.RealMulOp, &.{ scaled, mean }, self.element);
    }
};

const ChildMeans = struct {
    tensor: []const u8,
    index: []const u8,
    element: []const u8,
    count: u64,
    shape: ChildMean,

    pub fn fill(self: ChildMeans, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const means = try (Tabulate(ChildMeanBody){
            .key = self.tensor,
            .index = self.index,
            .body = .{
                .values = argument.?,
                .tensor = self.tensor,
                .index = self.index,
                .element = self.element,
                .count = self.count,
                .shape = self.shape,
            },
        }).fill(writer, null);
        if (self.shape != .drawn) return means;
        return writer.leaf(dialect.ChurchDialect.CategoricalOp, &.{means}, self.index);
    }
};

pub fn buildChildMeans(ctx: *ir.Context, count: u64, shape: ChildMean) !*ir.Operation {
    const element = if (shape == .drawn) "nnreal" else "real";
    var tensor: [48]u8 = undefined;
    var index: [48]u8 = undefined;
    const tensor_key = try std.fmt.bufPrint(&tensor, "tensor({d},{s})", .{ count, element });
    const index_key = try std.fmt.bufPrint(&index, "index({d})", .{count});
    return buildProgram(ctx, tensor_key, if (shape == .drawn) index_key else tensor_key, ChildMeans{
        .tensor = tensor_key,
        .index = index_key,
        .element = element,
        .count = count,
        .shape = shape,
    });
}

pub fn sumsInMaps(module: *ir.Operation) !usize {
    const signature = @import("signature.zig");
    var walk = signature.Walk.init(try signature.programBlock(try signature.programOf(module)));
    var inside: usize = 0;
    while (true) {
        const step = try walk.next() orelse return inside;
        const op = switch (step) {
            .visit => |op| op,
            .leave => continue,
        };
        if (!std.mem.eql(u8, op.name.name, "church.reduce_sum")) continue;
        var block = op.parent_block;
        while (block) |current| {
            const parent = current.getParentOperation() orelse break;
            if (std.mem.eql(u8, parent.name.name, "church.tabulate") or
                std.mem.eql(u8, parent.name.name, "church.vmap"))
            {
                inside += 1;
                break;
            }
            block = parent.parent_block;
        }
    }
}
