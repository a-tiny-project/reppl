//! Programs built without the Lean writer, the one real producer of `church`
//! modules: the smallest that reach each path of the conversion, built once
//! for the package's tests on both sides of the byte boundary.

const std = @import("std");
const choir = @import("choir");
const dialect = @import("dialect.zig");
const max_components = @import("signature.zig").max_components;

const ir = choir.ir;
const BuiltinDialect = choir.dialects.BuiltinDialect;

/// `numerator / denominator` as the writer rounds it, for fixtures that build
/// a literal without a container. Both convert exactly below 2^53, so the one
/// division rounds once, to the nearest double, as the writer does.
fn nearestDouble(numerator: i64, denominator: i64) f64 {
    std.debug.assert(denominator > 0);
    std.debug.assert(@abs(numerator) <= 1 << 53);
    std.debug.assert(denominator <= 1 << 53);
    return @as(f64, @floatFromInt(numerator)) / @as(f64, @floatFromInt(denominator));
}

/// Build the module a sampler of one Uniform draw against one threshold lowers
/// This is a fixture rather than a code path: the Lean writer is the only real
/// producer of `church` modules. It is public because the package's own tests
/// on both sides of the byte boundary need the same shape, and building it
/// twice would let the two copies drift.
///
/// to: `builtin.module` holding `church.program` holding `uniform`, `interval`,
/// `interval_lt`, `ret`, `yield`. This is the shape the Lean writer produces
/// for the Alarm sampler, built here so the conversion is exercised without a
/// container.
pub fn buildSampler(ctx: *ir.Context, numerator: i64, denominator: i64) !*ir.Operation {
    const loc = ir.Location.getUnknown();
    const church = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "bool");

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    const block = try builder.createBlockWithLoc(&body, &.{}, loc);

    const draw = try dialect.ChurchDialect.UniformOp.leaf.createLeaf(ctx, loc, &.{}, &.{church});
    try block.addOperation(draw.op);

    const threshold = try dialect.ChurchDialect.IntervalOp.leaf.createLeaf(
        ctx,
        loc,
        &.{},
        &.{church},
    );
    try dialect.setReal(threshold.op, nearestDouble(numerator, denominator));
    try block.addOperation(threshold.op);

    const compare = try dialect.ChurchDialect.IntervalLtOp.leaf.createLeaf(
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

/// The literals `buildSum` cycles through: its `term`th literal is
/// `sumLiteral(term)`, so a sum of any length interns at most this many
/// distinct attributes.
pub const sum_literals: usize = 512;

pub fn sumLiteral(term: usize) i64 {
    return @intCast((term - 1) % sum_literals + 1);
}

/// Build `church.program` answering the sum of `terms` real literals,
/// `sumLiteral(1), ..., sumLiteral(terms)`, each added to the running sum in
/// turn. A fixture like `buildSampler`, whose size grows with `terms` and
/// nothing else: it holds `2 * terms + 1` source operations, so a caller can
/// state how large a module must be to exhaust a region.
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

/// Operations appended to one block, for the tensor fixtures: each by its
/// operation type, its operands, and its result's type key. The Lean writer is
/// the one real producer of these modules; these are the smallest programs
/// that reach each path of the conversion.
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

    /// A literal of `Op`, a `church.real` or a `church.interval`, as the
    /// double nearest `numerator / denominator`.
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

    /// End the block with `value`.
    pub fn finish(self: Writer, value: *ir.Value) !void {
        const yielded = try dialect.ChurchDialect.YieldOp.leaf.createTerminator(
            self.ctx,
            ir.Location.getUnknown(),
            &.{value},
            &.{},
        );
        try self.block.addOperation(yielded.op);
    }

    /// An operation of `Op` with one region per body, each taking an argument
    /// of the matching key, or none when the key is null. A body is a value
    /// with `fill(Writer, ?*ir.Value) !*ir.Value`.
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
        var storage: [2]ir.Region = undefined;
        var regions: [2]*ir.Region = undefined;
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

/// Build `church.program` whose entry takes one argument of type `argument`
/// and answers what `body.fill` builds from it, of type `answer`.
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

/// The fixture loop's attempt, into `inner`: draw, compare the draw with one
/// half, and answer `inr ()` below it and `inl ()` above.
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
    const below = try church.IntervalLtOp.leaf.createLeaf(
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

/// Build a module ending in a guarded loop: each attempt draws, compares the
/// draw with one half, and answers `inr ()` below it and `inl ()` above. The
/// payload is `unit`, so the converted function returns one lane, the tag. A
/// fixture like `buildSampler`, shared by the tests on both sides of the
/// sampler.
pub fn buildLoop(ctx: *ir.Context, bound: i64) !*ir.Operation {
    const loc = ir.Location.getUnknown();
    const unit = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "unit");
    const church = dialect.ChurchDialect;

    var attempt = ir.context.initRegion(ctx);
    defer attempt.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    try buildCoinAttempt(ctx, try builder.createBlockWithLoc(&attempt, &.{}, loc));

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    const outer = try builder.createBlockWithLoc(&body, &.{}, loc);
    var attempts = [_]*ir.Region{&attempt};
    const loop = try church.LoopOp.leaf.createOperation(ctx, loc, &.{}, &.{unit}, &attempts, &.{});
    try church.LoopOp.leaf.setI64Attr(loop, "bound", bound);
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

/// Build an attempt that rejects without drawing: it answers `inl ()`.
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

/// Build a module whose one loop's attempt first runs an inner loop, then
/// flips `buildLoop`'s coin. The inner loop flips the same coin, or, when
/// `starved`, rejects every attempt, so it always exhausts. Both loops carry
/// `bound`, and the payloads are `unit`.
pub fn buildNestedLoop(ctx: *ir.Context, bound: i64, starved: bool) !*ir.Operation {
    const loc = ir.Location.getUnknown();
    const unit = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "unit");
    const church = dialect.ChurchDialect;
    var builder = ir.OperationBuilder.init(ctx);

    var inner_attempt = ir.context.initRegion(ctx);
    defer inner_attempt.deinit();
    const inner_block = try builder.createBlockWithLoc(&inner_attempt, &.{}, loc);
    if (starved) try buildRejectingAttempt(ctx, inner_block) else try buildCoinAttempt(ctx, inner_block);

    var attempt = ir.context.initRegion(ctx);
    defer attempt.deinit();
    const attempt_block = try builder.createBlockWithLoc(&attempt, &.{}, loc);
    var inner_regions = [_]*ir.Region{&inner_attempt};
    const inner = try church.LoopOp.leaf.createOperation(ctx, loc, &.{}, &.{unit}, &inner_regions, &.{});
    try church.LoopOp.leaf.setI64Attr(inner, "bound", bound);
    try attempt_block.addOperation(inner.op);
    try buildCoinAttempt(ctx, attempt_block);

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    const outer = try builder.createBlockWithLoc(&body, &.{}, loc);
    var attempts = [_]*ir.Region{&attempt};
    const loop = try church.LoopOp.leaf.createOperation(ctx, loc, &.{}, &.{unit}, &attempts, &.{});
    try church.LoopOp.leaf.setI64Attr(loop, "bound", bound);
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

/// The key of `lanes` reals as a right-nested product, `real` at one lane.
pub fn wideKey(buffer: []u8, lanes: usize) []const u8 {
    std.debug.assert(lanes > 0);
    var writer = std.Io.Writer.fixed(buffer);
    for (1..lanes) |_| writer.writeAll("product(real,") catch unreachable;
    writer.writeAll("real") catch unreachable;
    for (1..lanes) |_| writer.writeAll(")") catch unreachable;
    return writer.buffered();
}

/// Build a module whose one loop accepts at its first attempt with a payload
/// of `lanes` reals, each `wide_lane`, and answers it. The payload holds no
/// tensor, so its `scf.while` carries `lanes + 2` values. A fixture like
/// `buildLoop`, sized by the payload and nothing else.
pub fn buildWideLoop(ctx: *ir.Context, lanes: usize) !*ir.Operation {
    std.debug.assert(lanes > 0 and lanes <= max_components);
    const loc = ir.Location.getUnknown();
    const church = dialect.ChurchDialect;
    var key_buffer: [16 * max_components]u8 = undefined;
    const key = wideKey(&key_buffer, lanes);
    const payload_type = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, key);

    var attempt = ir.context.initRegion(ctx);
    defer attempt.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    const inner = try builder.createBlockWithLoc(&attempt, &.{}, loc);
    try fillWideAttempt(ctx, inner, lanes);

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    const outer = try builder.createBlockWithLoc(&body, &.{}, loc);
    var attempts = [_]*ir.Region{&attempt};
    const loop = try church.LoopOp.leaf.createOperation(
        ctx,
        loc,
        &.{},
        &.{payload_type},
        &attempts,
        &.{},
    );
    try church.LoopOp.leaf.setI64Attr(loop, "bound", 1);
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

/// Fill a loop attempt that accepts at once with `lanes` reals, each
/// `wide_lane`, as a right-nested product.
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

/// Build `church.program` whose entry region takes one argument of type `key`
/// and returns it. A fixture like `buildSampler`: the identity at a structured
/// type is the check that loading and storing agree with the layout rule at
/// every lane kind.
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

/// A body that answers its argument.
pub const Echo = struct {
    pub fn fill(_: Echo, _: Writer, argument: ?*ir.Value) !*ir.Value {
        return argument.?;
    }
};

/// A body that tabulates `body` at the tensor type `key` over indexes `index`.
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

/// A body that answers the real one.
const One = struct {
    pub fn fill(_: One, writer: Writer, _: ?*ir.Value) !*ir.Value {
        return writer.rational(dialect.ChurchDialect.RealOp, "real", 1, 1);
    }
};

/// A body that sums a tabulate of four ones.
const TabulatedSum = struct {
    tensor: []const u8,
    index: []const u8,

    pub fn fill(self: TabulatedSum, writer: Writer, _: ?*ir.Value) !*ir.Value {
        const tabulate = Tabulate(One){ .key = self.tensor, .index = self.index, .body = .{} };
        const ones = try tabulate.fill(writer, null);
        return writer.leaf(dialect.ChurchDialect.ReduceSumOp, &.{ones}, "real");
    }
};

/// Build `church.program` answering the sum of a tabulate of `count` ones: an
/// answer of one lane and a workspace of `8 * count` bytes. A fixture like
/// `buildSampler`, for the runtime's budget and code-size tests.
pub fn buildTabulatedSum(ctx: *ir.Context, count: u64) !*ir.Operation {
    var tensor: [48]u8 = undefined;
    var index: [48]u8 = undefined;
    return buildProgram(ctx, "unit", "real", TabulatedSum{
        .tensor = try std.fmt.bufPrint(&tensor, "tensor({d},real)", .{count}),
        .index = try std.fmt.bufPrint(&index, "index({d})", .{count}),
    });
}

/// A body that reads entry `argument` of `weights`.
const Copy = struct {
    weights: *ir.Value,

    pub fn fill(self: Copy, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        return writer.leaf(dialect.ChurchDialect.TensorIndexOp, &.{ self.weights, argument.? }, "nnreal");
    }
};

/// One child's draws, as SMC's `ancestorDraw` writes them: `draws` times,
/// copy the parent weights into a tensor of their own and draw a lane from
/// it. It answers the last lane drawn.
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

/// Every child's ancestor from the weights argument: a `vmap` of
/// `ChildDraws` over the identity parents.
const Ancestors = struct {
    tensor: []const u8,
    index: []const u8,
    parents: []const u8,
    draws: usize,
    /// How many such maps run one after another. The answer is the last.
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

/// Build `church.program` from `count` weights to `count` ancestors, each
/// drawn `draws` times from its own copy of the weights. A fixture for the
/// runtime's tests of the categorical draw.
pub fn buildAncestors(ctx: *ir.Context, count: u64, draws: usize) !*ir.Operation {
    return buildAncestorMaps(ctx, count, draws, 1);
}

/// `buildAncestors` with `maps` such maps one after another, each drawing
/// with prefix sums of its own. It answers the last map's ancestors. A
/// fixture for the engine region's refusal, since one map holds at most
/// `max_prefix_sums` draws.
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

/// Convert an argument natural, or the zero payload of an exhausted loop.
pub const NatToReal = struct {
    exhausted: bool = false,

    pub fn fill(self: NatToReal, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const natural = if (self.exhausted) loop: {
            const op = try writer.nestedOperation(
                church.LoopOp,
                &.{},
                "nat",
                &.{null},
                .{NatToRealReject{}},
            );
            try church.LoopOp.leaf.setI64Attr(op, "bound", 1);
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

/// Checked arithmetic on two argument indices, optionally after exhaustion.
pub const IndexArithmetic = struct {
    add: bool,
    first: []const u8,
    second: []const u8,
    checked: []const u8,
    exhausted: ?[]const u8 = null,

    pub fn fill(self: IndexArithmetic, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const left = if (self.exhausted) |outcome| loop: {
            const op = try writer.nestedOperation(
                church.LoopOp,
                &.{},
                self.first,
                &.{null},
                .{IndexReject{ .outcome = outcome }},
            );
            try church.LoopOp.leaf.setI64Attr(op, "bound", 1);
            break :loop op.op.getResult(0).?;
        } else try writer.leaf(church.FirstOp, &.{argument.?}, self.first);
        const right = try writer.leaf(church.SecondOp, &.{argument.?}, self.second);
        return if (self.add)
            writer.leaf(church.IndexAddOp, &.{ left, right }, self.checked)
        else
            writer.leaf(church.IndexSubOp, &.{ left, right }, self.checked);
    }
};

/// Natural words whose byte patterns witness table relocation and ownership.
pub const LiteralWords = struct {
    values: []const i64,

    pub fn fill(self: LiteralWords, writer: Writer, _: ?*ir.Value) !*ir.Value {
        const cap = @import("signature.zig").max_literal_lanes;
        std.debug.assert(self.values.len <= cap);
        // Capacity claim: one handle per admitted word, at most 512 handles.
        var attrs: [cap]ir.Attribute = undefined;
        for (self.values, attrs[0..self.values.len]) |value, *attr| {
            attr.* = try writer.ctx.getI64Attr(value);
        }
        // Capacity claim: fixed spelling plus 20 decimal digits of a u64.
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
