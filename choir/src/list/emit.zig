//! Bounded list records as core operations over buffers of 64-bit words.
//!
//! A record is one length word followed by its elements, as `Layout` states.
//! Every operation here writes `arith`, `memref` and `scf` operations into a
//! block the caller names. This owner reserves and allocates nothing: a
//! destination is a disjoint record the caller placed.
//!
//! A copy moves the header and the live payload only, so its work follows the
//! length rather than the capacity, and inactive words keep what they held.
//! Words move as words, so a real element keeps its bits. A borrowed tail is
//! a `Span`: a view of the payload past the first element and one less than
//! the length, with no header written at that element. A tail that escapes is
//! materialized into its own record.
//!
//! Nothing here checks a length against a capacity or an offset against a
//! buffer. The caller owes reserved offsets from checked sums and products,
//! and lengths under the admitted `Policy`'s ceiling, which `Layout.derive`
//! alone does not give a zero-width element. An accepted program's lengths
//! fit by its admission, and raw ingress owes
//! `length <= input_bound <= capacity` before any payload is addressed.

const std = @import("std");
const choir = @import("choir");
const church = @import("../root.zig");
const Layout = @import("layout.zig").Layout;
const Words = church.words.Words;

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const MemrefDialect = choir.dialects.MemrefDialect;
const ScfDialect = choir.dialects.ScfDialect;

pub const Error = church.words.Error;

pub const View = church.words.View;
/// A live payload: `length` elements from word `offset` of `buffer`.
pub const Span = struct { buffer: *ir.Value, offset: *ir.Value, length: *ir.Value };
/// A list taken apart. `head` and `tail` mean something only where `nonempty`
/// holds; where it does not, the tail's length is zero.
pub const Viewed = struct { nonempty: *ir.Value, head: View, tail: Span };

pub const Emit = struct {
    words: Words,

    /// How many words `length` elements of `layout` take, as an index.
    fn extent(self: Emit, target: *ir.Block, layout: Layout, length: *ir.Value) Error!*ir.Value {
        std.debug.assert(length.type.eql(self.words.natural));
        const loc = ir.Location.getUnknown();
        const count = try Words.place(target, (ArithDialect.CastOp.create(
            self.words.ctx,
            loc,
            length,
            self.words.index,
        ) catch return Error.OutOfMemory).op);
        const width = try self.words.constant(target, self.words.index, layout.element_lanes);
        const product = ArithDialect.MulOp.create(self.words.ctx, loc, count, width) catch
            return Error.OutOfMemory;
        return Words.place(target, product.op);
    }

    /// Copy `words` words, a run-time count, from `from` to `to`, which do not
    /// overlap. The loop tests before it moves a word, so a zero count loads
    /// and stores nothing. It carries its position alone.
    pub fn copyLive(
        self: Emit,
        target: *ir.Block,
        from: View,
        to: View,
        words: *ir.Value,
    ) Error!void {
        std.debug.assert(words.type.eql(self.words.index));
        const ctx = self.words.ctx;
        const loc = ir.Location.getUnknown();
        const start = try self.words.constant(target, self.words.index, 0);
        const loop = ScfDialect.WhileOp.create(ctx, loc, &.{start}, &.{self.words.index}) catch
            return Error.OutOfMemory;
        target.addOperation(loop.op) catch return Error.OutOfMemory;
        const before = loop.getBeforeBlock();
        const after = loop.getAfterBlock();
        if (before.arguments.items.len != 1 or after.arguments.items.len != 1) {
            return Error.MalformedModule;
        }
        const reached = before.arguments.items[0];
        const short = try Words.place(before, (ArithDialect.CmpOp.create(
            self.words.ctx,
            loc,
            .ult,
            reached,
            words,
        ) catch return Error.OutOfMemory).op);
        before.addOperation((ScfDialect.ConditionOp.create(ctx, loc, short, &.{reached}) catch
            return Error.OutOfMemory).op) catch return Error.OutOfMemory;
        const position = after.arguments.items[0];
        const word = try self.words.load(after, .{
            .buffer = from.buffer,
            .offset = try self.words.sum(after, from.offset, position),
        });
        try self.words.store(after, word, .{
            .buffer = to.buffer,
            .offset = try self.words.sum(after, to.offset, position),
        });
        const one = try self.words.constant(after, self.words.index, 1);
        const next = try self.words.sum(after, position, one);
        after.addOperation((ScfDialect.YieldOp.create(ctx, loc, &.{next}) catch
            return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    }

    /// The empty list at `to`: a zero header. No payload word is written.
    pub fn nil(self: Emit, target: *ir.Block, to: View) Error!void {
        try self.words.store(target, try self.words.constant(target, self.words.natural, 0), to);
    }

    /// The live payload of the record at `record`. Reads its header.
    pub fn span(self: Emit, target: *ir.Block, record: View) Error!Span {
        const payload = try self.words.past(target, record, 1);
        return .{
            .buffer = payload.buffer,
            .offset = payload.offset,
            .length = try self.words.load(target, record),
        };
    }

    /// Where element `position` of `list` is, counted from its head. Reads
    /// nothing. The caller owes `position < list.length` before it loads.
    pub fn element(
        self: Emit,
        target: *ir.Block,
        layout: Layout,
        list: Span,
        position: *ir.Value,
    ) Error!View {
        const before = try self.extent(target, layout, position);
        return .{ .buffer = list.buffer, .offset = try self.words.sum(target, list.offset, before) };
    }

    /// Take `list` apart. The length decreases by one where it is nonzero and
    /// by zero elsewhere, so an empty list never underflows. No payload word
    /// is read.
    pub fn view(self: Emit, target: *ir.Block, layout: Layout, list: Span) Error!Viewed {
        const loc = ir.Location.getUnknown();
        const zero = try self.words.constant(target, self.words.natural, 0);
        const nonempty = try Words.place(target, (ArithDialect.CmpOp.create(
            self.words.ctx,
            loc,
            .ne,
            list.length,
            zero,
        ) catch return Error.OutOfMemory).op);
        const step = try Words.place(target, (ArithDialect.SelectOp.create(
            self.words.ctx,
            loc,
            nonempty,
            try self.words.constant(target, self.words.natural, 1),
            zero,
        ) catch return Error.OutOfMemory).op);
        const rest = try Words.place(target, (ArithDialect.SubOp.create(
            self.words.ctx,
            loc,
            list.length,
            step,
        ) catch return Error.OutOfMemory).op);
        const head: View = .{ .buffer = list.buffer, .offset = list.offset };
        const tail = try self.words.past(target, head, layout.element_lanes);
        return .{
            .nonempty = nonempty,
            .head = head,
            .tail = .{ .buffer = tail.buffer, .offset = tail.offset, .length = rest },
        };
    }

    /// Write `list` to the record at `to`: its length, then its live payload.
    /// This is how a borrowed tail escapes, and how a copy gets its own record.
    /// The caller owes `list.length <= layout.capacity`, and a record at `to`
    /// that overlaps no word of `list`.
    pub fn materialize(
        self: Emit,
        target: *ir.Block,
        layout: Layout,
        list: Span,
        to: View,
    ) Error!void {
        try self.words.store(target, list.length, to);
        try self.copyLive(
            target,
            .{ .buffer = list.buffer, .offset = list.offset },
            try self.words.past(target, to, 1),
            try self.extent(target, layout, list.length),
        );
    }

    /// The empty list at `to`, as the span a later operation reads: a zero
    /// header written, and a length that is the constant zero, so nothing
    /// is loaded.
    pub fn empty(self: Emit, target: *ir.Block, to: View) Error!Span {
        const zero = try self.words.constant(target, self.words.natural, 0);
        try self.words.store(target, zero, to);
        const payload = try self.words.past(target, to, 1);
        return .{ .buffer = payload.buffer, .offset = payload.offset, .length = zero };
    }

    /// Write the list one longer than `tail` to the record at `to`, all but
    /// its first element: the header, then `tail`'s live payload after the
    /// first element's words. Answers the list and where its first element
    /// goes. The caller writes `layout.element_lanes` words there before the
    /// list is read, and owes `tail.length < layout.capacity` and a record at
    /// `to`, header included, that overlaps no word of `tail`.
    pub fn prepend(
        self: Emit,
        target: *ir.Block,
        layout: Layout,
        tail: Span,
        to: View,
    ) Error!struct { head: View, list: Span } {
        std.debug.assert(layout.capacity > 0);
        const one = try self.words.constant(target, self.words.natural, 1);
        const longer = try self.words.sum(target, tail.length, one);
        try self.words.store(target, longer, to);
        const first = try self.words.past(target, to, 1);
        try self.copyLive(
            target,
            .{ .buffer = tail.buffer, .offset = tail.offset },
            try self.words.past(target, first, layout.element_lanes),
            try self.extent(target, layout, tail.length),
        );
        return .{
            .head = first,
            .list = .{ .buffer = first.buffer, .offset = first.offset, .length = longer },
        };
    }

    /// Write `head` in front of `tail` to the record at `to`, in source
    /// order. Beyond what `prepend` owes, the caller owes
    /// `layout.element_lanes` readable words at `head` that the record at
    /// `to` does not overlap.
    pub fn cons(
        self: Emit,
        target: *ir.Block,
        layout: Layout,
        head: View,
        tail: Span,
        to: View,
    ) Error!void {
        const placed = try self.prepend(target, layout, tail, to);
        try self.copyLive(
            target,
            head,
            placed.head,
            try self.words.constant(target, self.words.index, layout.element_lanes),
        );
    }
};

const engine = church.engine;
const sample = "sample";
const Build = fn (Emit, *ir.Block, View, View, View) Error!void;
const Built = struct { module: *ir.Operation, entry: *ir.Block };

/// A three-buffer function whose body `build` writes with the helpers above.
fn construct(ctx: *ir.Context, comptime build: Build) !Built {
    const loc = ir.Location.getUnknown();
    try choir.dialects.registerAllDialects(ctx);
    const natural = try ArithDialect.getScalarType(ctx, .u64);
    const index = try ArithDialect.getIndexType(ctx);
    const emit: Emit = .{ .words = .{ .ctx = ctx, .natural = natural, .index = index } };
    const words = try MemrefDialect.getMemrefTypeDynamic(ctx, natural, .host);
    const module = try choir.dialects.BuiltinDialect.ModuleOp.create(ctx, loc);
    errdefer module.op.erase();
    const function = try choir.dialects.FuncDialect.FuncOp.create(
        ctx,
        loc,
        sample,
        &.{ words, words, words },
        &.{},
    );
    try module.getBodyBlock().addOperation(function.op);
    const entry = function.getEntryBlock();
    const start = try emit.words.constant(entry, emit.words.index, 0);
    const buffers = entry.arguments.items;
    try build(
        emit,
        entry,
        .{ .buffer = buffers[0], .offset = start },
        .{ .buffer = buffers[1], .offset = start },
        .{ .buffer = buffers[2], .offset = start },
    );
    try entry.addOperation((try choir.dialects.FuncDialect.ReturnOp.create(ctx, loc, &.{})).op);
    return .{ .module = module.op, .entry = entry };
}

/// Compile what `build` writes and call it once. These controls witness
/// record operations. No Church module is admitted by them.
fn run(comptime build: Build, input: []const u64, output: []u64, work: []u64) !void {
    if (!engine.supports_execution) return error.SkipZigTest;
    const allocator = std.testing.allocator;
    var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
    defer ctx.deinit(allocator);
    const built = try construct(&ctx, build);
    defer built.module.erase();
    var machine = try engine.Engine.init(allocator);
    defer machine.deinit();
    const handle = try machine.compile(built.module);
    defer machine.release(handle) catch {};
    (try machine.resolve(handle, sample))(input.ptr, output.ptr, work.ptr);
}

const sentinel: u64 = 0xA5A5_A5A5_A5A5_A5A5;

fn buildGrowth(emit: Emit, block: *ir.Block, in: View, out: View, work: View) Error!void {
    const layout = try Layout.derive(2, 1);
    const one = try emit.words.past(block, work, layout.lanes);
    try emit.nil(block, work);
    const empty = try emit.span(block, work);
    try emit.cons(block, layout, in, empty, one);
    try emit.cons(block, layout, try emit.words.past(block, in, 1), try emit.span(block, one), out);
    const emptied = try emit.view(block, layout, empty);
    const full = try emit.view(block, layout, try emit.span(block, out));
    try emit.words.store(block, emptied.tail.length, try emit.words.past(block, out, 3));
    try emit.words.store(block, full.tail.length, try emit.words.past(block, out, 4));
    try emit.materialize(block, layout, full.tail, try emit.words.past(block, out, 5));
}

fn buildWide(emit: Emit, block: *ir.Block, in: View, out: View, work: View) Error!void {
    const layout = try Layout.derive(4, 2);
    const list = try emit.span(block, try emit.words.past(block, in, 2));
    try emit.cons(block, layout, in, list, work);
    const viewed = try emit.view(block, layout, try emit.span(block, work));
    try emit.materialize(block, layout, viewed.tail, out);
    try emit.copyLive(
        block,
        viewed.head,
        try emit.words.past(block, out, layout.lanes),
        try emit.words.constant(block, emit.words.index, layout.element_lanes),
    );
}

fn buildChildren(emit: Emit, block: *ir.Block, in: View, out: View, work: View) Error!void {
    const layout = try Layout.derive(3, 1);
    const parent = try emit.span(block, try emit.words.past(block, in, 1));
    const second = try emit.words.past(block, work, layout.lanes);
    try emit.materialize(block, layout, parent, work);
    try emit.materialize(block, layout, parent, second);
    try emit.cons(block, layout, in, try emit.span(block, work), out);
}

fn buildExhausted(emit: Emit, block: *ir.Block, in: View, out: View, work: View) Error!void {
    const layout = try Layout.derive(4, 2);
    // The zero header is the buffer's last word: there is no payload to read.
    const empty = try emit.span(block, try emit.words.past(block, in, 2));
    const viewed = try emit.view(block, layout, empty);
    try emit.materialize(block, layout, viewed.tail, work);
    try emit.materialize(block, layout, empty, try emit.words.past(block, work, 1));
    try emit.cons(block, layout, in, empty, out);
}

fn buildUnits(emit: Emit, block: *ir.Block, in: View, out: View, work: View) Error!void {
    const layout = try Layout.derive(5, 0);
    try emit.cons(block, layout, work, try emit.span(block, in), out);
    const viewed = try emit.view(block, layout, try emit.span(block, out));
    try emit.materialize(block, layout, viewed.tail, try emit.words.past(block, out, 1));
}
