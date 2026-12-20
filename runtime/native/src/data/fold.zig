const std = @import("std");
const choir = @import("choir");
const church = @import("../root.zig");
const layout = @import("layout.zig");
const arena_owner = @import("arena.zig");
const Ops = @import("ops.zig").Ops;
const Chain = @import("ops.zig").Chain;
const signature = church.signature;

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;

const Arena = arena_owner.Arena;
const Constructor = layout.Constructor;
const Declaration = layout.Declaration;
pub const View = church.words.View;
pub const Error = arena_owner.Error;

fn widestNode(declaration: *const Declaration) u64 {
    var widest: u64 = 0;
    for (declaration.slice()) |*constructor| widest = @max(widest, constructor.child_count);
    return widest;
}

pub fn turnWords(declaration: *const Declaration, arena_words: u64, result_lanes: u64) Error!u64 {
    std.debug.assert(arena_words <= arena_owner.max_words);
    if (!declaration.branching) return signature.product(2, result_lanes);
    const offsets = try signature.total(1, arena_words);
    const memo = try signature.product(offsets, result_lanes);
    var most = try signature.total(offsets, widestNode(declaration));
    most = try signature.total(most, memo);
    most = try signature.total(most, (offsets >> 6) + 1);
    _ = try signature.total(most, arena_words);
    return result_lanes;
}

const expanded_bit: u64 = @as(u64, 1) << 63;
comptime {
    std.debug.assert(arena_owner.max_words < expanded_bit);
}

const Frame = struct { stack: View, memo: View, marks: View };

pub const Folded = struct { result: View, live: *ir.Value };

pub const Children = union(enum) { path: View, memo: View };

pub const Node = struct {
    walk: *const Walk,
    sort: u8,
    tag: *ir.Value,
    at: View,
    out: View,
    children: Children,
    step: *ir.Value,
    turns: ?*ir.Value = null,

    pub fn constructors(self: Node) struct { first: u8, items: []const Constructor } {
        const tags = self.walk.declaration.tagsOf(self.sort);
        return .{
            .first = tags.first,
            .items = self.walk.declaration.slice()[tags.first..tags.end],
        };
    }

    pub fn result(
        self: Node,
        target: *ir.Block,
        constructor: *const Constructor,
        index: usize,
    ) Error!View {
        std.debug.assert(index < constructor.child_count);
        switch (self.children) {
            .path => |child| return child,
            .memo => |memo| {
                const offset = try self.walk.arena.child(target, constructor, self.at, index);
                return self.walk.memoAt(self.walk.ops(target), memo, offset);
            },
        }
    }
};

pub const Walk = struct {
    arena: Arena,
    declaration: *const Declaration,
    result_lanes: u64,
    turns: View,

    fn ops(self: *const Walk, block: *ir.Block) Ops {
        return .{ .words = self.arena.words, .block = block };
    }

    pub fn emit(
        self: *const Walk,
        target: *ir.Block,
        root: *ir.Value,
        live: ?*ir.Value,
        step: anytype,
    ) Error!Folded {
        std.debug.assert(self.declaration.root != layout.empty_sort);
        if (self.declaration.branching) return self.postorder(self.ops(target), root, live, step);
        return self.path(self.ops(target), root, live, step);
    }

    fn path(
        self: *const Walk,
        o: Ops,
        root: *ir.Value,
        live: ?*ir.Value,
        step: anytype,
    ) Error!Folded {
        const natural = o.words.natural;
        const start = live orelse try o.flag(true);
        const entry = try o.load(self.arena.ceiling);
        const room = try self.arena.room(o.block, try o.load(self.arena.base), entry);
        const descent = try o.loop(
            &.{ try o.nat(0), root, start },
            &.{ natural, natural, start.type },
        );
        const going = o.in(descent.getBeforeBlock());
        const asked = going.block.arguments.items;
        try going.condition(
            try going.op(ArithDialect.AndOp, asked[2], try going.cmp(.ult, asked[0], room)),
            asked,
        );
        const down = o.in(descent.getAfterBlock());
        const depth = down.block.arguments.items[0];
        const offset = down.block.arguments.items[1];
        const pushed = try down.op(ArithDialect.SubOp, try down.minus(entry, 1), depth);
        try down.store(offset, try self.arena.node(down.block, pushed));
        const at = try self.arena.node(down.block, offset);
        const tag = try self.arena.tag(down.block, at);
        const stop = try down.flag(false);
        var chain: Chain = .{ .ops = down };
        for (self.declaration.slice(), 0..) |*constructor, index| {
            if (constructor.child_count != 1) continue;
            const then = try chain.open(try chain.ops.is(tag, index), &.{ natural, start.type });
            try then.yield(&.{
                try self.arena.child(then.block, constructor, at, 0),
                try then.flag(true),
            });
        }
        const next = try chain.close(&.{ offset, stop });
        try down.yield(&.{ try down.plus(depth, 1), next[0], next[1] });
        const reached = descent.op.getResult(0).?;
        const stopped = descent.op.getResult(2).?;
        const fitted = try o.pick(stopped, try o.flag(false), start);
        const short = try o.branch(stopped, &.{});
        const cold = o.in(short.getThenBlock());
        try cold.store(try cold.nat(self.arena.capacity + 1), self.arena.exhausted);
        try cold.yield(&.{});
        try o.in(short.getElseBlock() orelse return Error.MalformedModule).yield(&.{});
        try o.store(try o.op(ArithDialect.SubOp, entry, reached), self.arena.ceiling);
        const ascent = try o.loop(&.{ reached, fitted }, &.{ natural, start.type });
        const popping = o.in(ascent.getBeforeBlock());
        const held = popping.block.arguments.items;
        const left = try popping.cmp(.ne, held[0], try popping.nat(0));
        try popping.condition(try popping.op(ArithDialect.AndOp, left, held[1]), held);
        const up = o.in(ascent.getAfterBlock());
        const below = try up.minus(up.block.arguments.items[0], 1);
        const freed = try up.op(ArithDialect.SubOp, entry, below);
        const node = try self.arena.node(
            up.block,
            try up.load(try self.arena.node(up.block, try up.minus(freed, 1))),
        );
        try up.store(freed, self.arena.ceiling);
        const even = try up.is(try up.op(ArithDialect.AndOp, below, try up.nat(1)), 0);
        const first = self.turns;
        const second = try up.past(first, self.result_lanes);
        const out: View = .{
            .buffer = first.buffer,
            .offset = try up.pick(even, first.offset, second.offset),
        };
        const child: View = .{
            .buffer = first.buffer,
            .offset = try up.pick(even, second.offset, first.offset),
        };
        const alive = up.block.arguments.items[1];
        const step_index = try up.op(ArithDialect.SubOp, try up.minus(reached, 1), below);
        const stepped = try self.dispatch(up, node, out, .{ .path = child }, alive, step_index, reached, step);
        try up.yield(&.{ below, stepped });
        try o.store(entry, self.arena.ceiling);
        return .{ .result = first, .live = ascent.op.getResult(1).? };
    }

    fn postorder(
        self: *const Walk,
        o: Ops,
        root: *ir.Value,
        live: ?*ir.Value,
        step: anytype,
    ) Error!Folded {
        const natural = o.words.natural;
        const start = live orelse try o.flag(true);
        const entry = try o.load(self.arena.ceiling);
        const top = try o.load(self.arena.base);
        const offsets = try o.plus(root, 1);
        const stack = try o.plus(offsets, widestNode(self.declaration));
        const memo = try o.op(ArithDialect.MulOp, offsets, try o.nat(self.result_lanes));
        const marks = try o.plus(try o.op(ArithDialect.UshrOp, root, try o.nat(6)), 1);
        const unmarked = try o.op(ArithDialect.AddOp, stack, memo);
        const words = try o.op(ArithDialect.AddOp, unmarked, marks);
        const fits = try o.cmp(.ule, words, try self.arena.room(o.block, top, entry));
        const taken = try o.op(ArithDialect.AndOp, start, fits);
        const low = try o.op(ArithDialect.SubOp, entry, words);
        const at = try self.arena.node(o.block, low);
        const held_memo = try o.at(at, stack);
        const frame: Frame = .{
            .stack = at,
            .memo = held_memo,
            .marks = try o.at(held_memo, memo),
        };
        const enter = try o.branch(taken, &.{});
        const inside = o.in(enter.getThenBlock());
        try inside.store(low, self.arena.ceiling);
        try clearMarks(inside, frame.marks, marks);
        try inside.store(root, frame.stack);
        try inside.yield(&.{});
        const other = o.in(enter.getElseBlock() orelse return Error.MalformedModule);
        const running = try other.branch(start, &.{});
        const cold = other.in(running.getThenBlock());
        const frames = try cold.op(ArithDialect.SubOp, try cold.nat(self.arena.capacity), entry);
        const taken_before = try cold.op(ArithDialect.AddOp, top, frames);
        const asked = try cold.op(ArithDialect.AddOp, taken_before, words);
        try cold.store(asked, self.arena.exhausted);
        try cold.yield(&.{});
        try other.in(running.getElseBlock() orelse return Error.MalformedModule).yield(&.{});
        try other.yield(&.{});
        const first = try o.pick(taken, try o.nat(1), try o.nat(0));
        const loop = try o.loop(&.{ first, taken, try o.nat(0) }, &.{ natural, start.type, natural });
        const before = o.in(loop.getBeforeBlock());
        const held = before.block.arguments.items;
        const left = try before.cmp(.ne, held[0], try before.nat(0));
        try before.condition(try before.op(ArithDialect.AndOp, left, held[1]), held);
        const after = o.in(loop.getAfterBlock());
        const now = after.block.arguments.items[1];
        const visited = after.block.arguments.items[2];
        const depth = try after.minus(after.block.arguments.items[0], 1);
        const popped = try after.load(try after.at(frame.stack, depth));
        const visit = try after.branch(
            try after.cmp(.uge, popped, try after.nat(expanded_bit)),
            &.{ natural, start.type, natural },
        );
        const then = o.in(visit.getThenBlock());
        const offset = try then.op(ArithDialect.AndOp, popped, try then.nat(~expanded_bit));
        const stepped = try self.dispatch(
            then,
            try self.arena.node(then.block, offset),
            try self.memoAt(then, frame.memo, offset),
            .{ .memo = frame.memo },
            now,
            visited,
            null,
            step,
        );
        try then.yield(&.{ depth, stepped, try then.plus(visited, 1) });
        const otherwise = o.in(visit.getElseBlock() orelse return Error.MalformedModule);
        try otherwise.yield(&.{ try self.expand(otherwise, frame, depth, popped), now, visited });
        try after.yield(&.{ visit.op.getResult(0).?, visit.op.getResult(1).?, visit.op.getResult(2).? });
        const finished = loop.op.getResult(1).?;
        const keep = try o.branch(finished, &.{});
        const kept = o.in(keep.getThenBlock());
        const from = try self.memoAt(kept, frame.memo, root);
        for (0..try signature.hostSize(self.result_lanes)) |lane| try kept.store(
            try kept.load(try kept.past(from, lane)),
            try kept.past(self.turns, lane),
        );
        try kept.yield(&.{});
        try o.in(keep.getElseBlock() orelse return Error.MalformedModule).yield(&.{});
        try o.store(entry, self.arena.ceiling);
        return .{ .result = self.turns, .live = finished };
    }

    fn clearMarks(o: Ops, marks: View, words: *ir.Value) Error!void {
        const clear = try o.loop(&.{try o.nat(0)}, &.{o.words.natural});
        const before = o.in(clear.getBeforeBlock());
        const held = before.block.arguments.items;
        try before.condition(try before.cmp(.ult, held[0], words), held);
        const after = o.in(clear.getAfterBlock());
        const index = after.block.arguments.items[0];
        try after.store(try after.nat(0), try after.at(marks, index));
        try after.yield(&.{try after.plus(index, 1)});
    }

    fn expand(
        self: *const Walk,
        o: Ops,
        frame: Frame,
        depth: *ir.Value,
        offset: *ir.Value,
    ) Error!*ir.Value {
        const natural = o.words.natural;
        const word_at = try o.at(
            frame.marks,
            try o.op(ArithDialect.UshrOp, offset, try o.nat(6)),
        );
        const word = try o.load(word_at);
        const position = try o.op(ArithDialect.AndOp, offset, try o.nat(63));
        const bit = try o.op(ArithDialect.ShlOp, try o.nat(1), position);
        const seen = try o.cmp(.ne, try o.op(ArithDialect.AndOp, word, bit), try o.nat(0));
        const fresh = try o.branch(seen, &.{natural});
        try o.in(fresh.getThenBlock()).yield(&.{depth});
        const body = o.in(fresh.getElseBlock() orelse return Error.MalformedModule);
        try body.store(try body.op(ArithDialect.OrOp, word, bit), word_at);
        const marked = try body.op(ArithDialect.OrOp, offset, try body.nat(expanded_bit));
        try body.store(marked, try body.at(frame.stack, depth));
        const above = try body.plus(depth, 1);
        const at = try self.arena.node(body.block, offset);
        const tag = try self.arena.tag(body.block, at);
        var chain: Chain = .{ .ops = body };
        for (self.declaration.slice(), 0..) |*constructor, index| {
            if (constructor.child_count == 0) continue;
            const then = try chain.open(try chain.ops.is(tag, index), &.{natural});
            for (0..constructor.child_count) |child| {
                const place = try then.at(frame.stack, try then.plus(above, child));
                try then.store(try self.arena.child(then.block, constructor, at, child), place);
            }
            try then.yield(&.{try then.plus(above, constructor.child_count)});
        }
        try body.yield(&.{(try chain.close(&.{above}))[0]});
        return fresh.op.getResult(0).?;
    }

    fn dispatch(
        self: *const Walk,
        o: Ops,
        at: View,
        out: View,
        children: Children,
        live: *ir.Value,
        step_index: *ir.Value,
        turns: ?*ir.Value,
        step: anytype,
    ) Error!*ir.Value {
        const tag = try self.arena.tag(o.block, at);
        var now = live;
        for (0..self.declaration.sort_count) |index| {
            const sort: u8 = @intCast(index);
            const tags = self.declaration.tagsOf(sort);
            if (tags.first == tags.end) continue;
            var inside = try o.cmp(.ult, tag, try o.nat(tags.end));
            if (tags.first > 0) inside = try o.op(
                ArithDialect.AndOp,
                inside,
                try o.cmp(.uge, tag, try o.nat(tags.first)),
            );
            const branch = try o.branch(inside, &.{live.type});
            const otherwise = branch.getElseBlock() orelse return Error.MalformedModule;
            try o.in(otherwise).yield(&.{now});
            try step.apply(branch.getThenBlock(), .{
                .walk = self,
                .sort = sort,
                .tag = tag,
                .at = at,
                .out = out,
                .children = children,
                .step = step_index,
                .turns = turns,
            }, now);
            now = branch.op.getResult(0) orelse return Error.MalformedModule;
        }
        return now;
    }

    fn memoAt(self: *const Walk, o: Ops, memo: View, offset: *ir.Value) Error!View {
        const scaled = try o.op(ArithDialect.MulOp, offset, try o.nat(self.result_lanes));
        return o.at(memo, scaled);
    }
};
