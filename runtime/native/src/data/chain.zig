const std = @import("std");
const choir = @import("choir");
const church = @import("../root.zig");
const layout = @import("layout.zig");
const arena_owner = @import("arena.zig");
const Ops = @import("ops.zig").Ops;

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
pub const View = church.words.View;
pub const Error = arena_owner.Error || error{
    DataChainBranchingRefused,
    DataChainRegionsMalformed,
    DataChainRegionRefused,
    DataChainEmptyRefused,
};

pub const Region = struct {
    argument: []const u8,
    result: []const u8,
    admitted: bool,
};

pub const Plan = struct {
    declaration: layout.Declaration,
    state: church.signature.Layout,
    capture: church.signature.Layout,

    pub fn init(allocator: std.mem.Allocator, root: []const u8, state: []const u8, capture: []const u8, regions: []const ?Region) Error!Plan {
        return initIn(allocator, root, state, capture, regions, .linear);
    }

    fn carried(allocator: std.mem.Allocator, key: []const u8, mode: church.signature.Mode) Error!church.signature.Layout {
        return church.signature.layoutIn(allocator, key, mode);
    }

    pub fn initIn(allocator: std.mem.Allocator, root: []const u8, state: []const u8, capture: []const u8, regions: []const ?Region, mode: church.signature.Mode) Error!Plan {
        const declaration = try layout.Declaration.parseIn(allocator, root, mode);
        errdefer declaration.deinit(allocator);
        if (declaration.branching) return Error.DataChainBranchingRefused;
        if (declaration.root == layout.empty_sort) return Error.DataChainEmptyRefused;
        if (regions.len != declaration.constructor_count) return Error.DataChainRegionsMalformed;
        const state_layout = try carried(allocator, state, mode);
        errdefer state_layout.deinit(allocator);
        const capture_layout = try carried(allocator, capture, mode);
        errdefer capture_layout.deinit(allocator);
        const result: Plan = .{ .declaration = declaration, .state = state_layout, .capture = capture_layout };
        for (declaration.slice(), regions) |constructor, region| {
            if (constructor.child_count == 0) {
                if (region != null) return Error.DataChainRegionsMalformed;
                continue;
            }
            const body = region orelse return Error.DataChainRegionsMalformed;
            const field = try fieldOf(allocator, body, state, capture, mode);
            if (!std.mem.eql(u8, field, constructor.field)) return Error.DataChainRegionsMalformed;
        }
        return result;
    }

    pub fn deinit(self: *const Plan, allocator: std.mem.Allocator) void {
        self.capture.deinit(allocator);
        self.state.deinit(allocator);
        self.declaration.deinit(allocator);
    }
};

/// The field a step region reads: its argument is the captures, then that
/// field and the state, and it answers the state.
fn fieldOf(allocator: std.mem.Allocator, body: Region, state: []const u8, capture: []const u8, mode: church.signature.Mode) Error![]const u8 {
    if (!body.admitted) return Error.DataChainRegionRefused;
    if (!std.mem.eql(u8, body.result, state)) return Error.DataChainRegionsMalformed;
    const argument = try church.signature.layoutIn(allocator, body.argument, mode);
    defer argument.deinit(allocator);
    const outer = church.signature.Root.of(body.argument) catch
        return Error.DataChainRegionsMalformed;
    if (!outer.is(.product)) return Error.DataChainRegionsMalformed;
    const inner = church.signature.Root.of(outer.children[1]) catch
        return Error.DataChainRegionsMalformed;
    if (!inner.is(.product)) return Error.DataChainRegionsMalformed;
    if (!std.mem.eql(u8, outer.children[0], capture) or
        !std.mem.eql(u8, inner.children[1], state)) return Error.DataChainRegionsMalformed;
    return inner.children[0];
}

/// What a fold over a shape's positions is checked against and laid out from:
/// the shape its step's index names, and the cons record of the list of that
/// shape's indices, which no declaration spells and no arena holds.
pub const Positions = struct {
    shape: church.signature.Shape,
    cell: layout.Constructor,
    state: church.signature.Layout,
    capture: church.signature.Layout,

    /// The cons constructor's tag in the list's declaration.
    pub const tag: u8 = 1;

    pub fn initIn(allocator: std.mem.Allocator, state: []const u8, capture: []const u8, region: Region, mode: church.signature.Mode) Error!Positions {
        const field = try fieldOf(allocator, region, state, capture, mode);
        const shape = try church.signature.indexOf(allocator, field) orelse return Error.DataChainRegionsMalformed;
        errdefer shape.deinit(allocator);
        const lanes = try church.signature.lanesOf(allocator, field);
        if (lanes != shape.rank) return Error.MalformedModule;
        const state_layout = try church.signature.layoutIn(allocator, state, mode);
        errdefer state_layout.deinit(allocator);
        const capture_layout = try church.signature.layoutIn(allocator, capture, mode);
        return .{
            .shape = shape,
            .cell = .{
                .field = field,
                .field_lanes = lanes,
                .sort = 0,
                .children = &.{0},
                .child_count = 1,
                .width = try church.signature.total(2, lanes),
            },
            .state = state_layout,
            .capture = capture_layout,
        };
    }
};

pub const Node = struct {
    tag: u8,
    constructor: *const layout.Constructor,
    field: View,
    state: View,
    captures: View,
    step: *ir.Value,
};

pub const Answer = struct { result: View, live: *ir.Value };

/// The shape whose positions a declaration lists: its root sort is an
/// empty constructor and one that holds an index and the rest.
pub fn shapeOf(allocator: std.mem.Allocator, declaration: *const layout.Declaration) Error!church.signature.Shape {
    const tags = declaration.tagsOf(declaration.root);
    if (tags.end - tags.first != 2) return Error.MalformedModule;
    const empty = &declaration.slice()[tags.first];
    const cell = &declaration.slice()[tags.first + 1];
    if (empty.child_count != 0 or empty.field_lanes != 0) return Error.MalformedModule;
    if (cell.child_count != 1 or cell.kids()[0] != declaration.root) return Error.MalformedModule;
    const shape = try church.signature.indexOf(allocator, cell.field) orelse return Error.MalformedModule;
    errdefer shape.deinit(allocator);
    if (cell.field_lanes != shape.rank) return Error.MalformedModule;
    return shape;
}

/// The fold over a shape's positions. The step runs once an index, first
/// index first, as `Walk` runs it over the records of the list `positions`
/// gives, with the index's coordinates written to `field` before each step.
/// It reads no arena.
pub const Count = struct {
    words: church.words.Words,
    positions: *const Positions,
    field: View,
    state: View,
    captures: View,

    pub fn emit(self: *const Count, target: *ir.Block, live: ?*ir.Value, step: anytype) Error!Answer {
        const o: Ops = .{ .words = self.words, .block = target };
        const shape = self.positions.shape;
        const rank = shape.rank;
        const width = 3 + rank;
        const start = live orelse try o.flag(true);
        const entries = shape.entries();
        const values = try target.allocator.alloc(*ir.Value, width);
        defer target.allocator.free(values);
        const types = try target.allocator.alloc(ir.Type, width);
        defer target.allocator.free(types);
        values[0] = try o.nat(entries);
        values[1] = if (entries == 0) try o.flag(false) else start;
        values[2] = start;
        for (values[3..width]) |*coordinate| coordinate.* = try o.nat(0);
        for (types[0..width], values[0..width]) |*held, value| held.* = value.type;
        const loop = try o.loop(values[0..width], types[0..width]);
        const before = o.in(loop.getBeforeBlock());
        const asked = before.block.arguments.items;
        try before.condition(try before.op(ArithDialect.AndOp, asked[1], asked[2]), asked);
        const inside = o.in(loop.getAfterBlock());
        const held = inside.block.arguments.items;
        for (held[3..width], 0..) |coordinate, axis| {
            try inside.store(coordinate, try inside.past(self.field, axis));
        }
        const step_index = try inside.op(ArithDialect.SubOp, try inside.nat(entries), held[0]);
        const effect = try inside.branch(held[2], &.{start.type});
        try inside.in(effect.getElseBlock() orelse return Error.MalformedModule).yield(&.{held[2]});
        try step.apply(effect.getThenBlock(), Node{
            .tag = Positions.tag,
            .constructor = &self.positions.cell,
            .field = self.field,
            .state = self.state,
            .captures = self.captures,
            .step = step_index,
        }, held[2]);
        const alive = effect.getResult(0) orelse return Error.MalformedModule;
        const next = try target.allocator.alloc(*ir.Value, width);
        defer target.allocator.free(next);
        next[0] = try inside.minus(held[0], 1);
        next[1] = try inside.op(ArithDialect.AndOp, alive, try inside.cmp(.ne, next[0], try inside.nat(0)));
        next[2] = alive;
        var carry = try inside.flag(true);
        var axis = rank;
        while (axis > 0) {
            axis -= 1;
            const digit = held[3 + axis];
            const last = try inside.is(digit, shape.axes()[axis] -| 1);
            const stepped = try inside.pick(last, try inside.nat(0), try inside.plus(digit, 1));
            next[3 + axis] = try inside.pick(carry, stepped, digit);
            carry = try inside.op(ArithDialect.AndOp, carry, last);
        }
        try inside.yield(next[0..width]);
        return .{ .result = self.state, .live = loop.op.getResult(2) orelse return Error.MalformedModule };
    }
};

pub const Walk = struct {
    arena: arena_owner.Arena,
    plan: *const Plan,
    state: View,
    captures: View,

    pub fn emit(self: *const Walk, target: *ir.Block, root: *ir.Value, live: ?*ir.Value, step: anytype) Error!Answer {
        const o: Ops = .{ .words = self.arena.words, .block = target };
        const natural = o.words.natural;
        const start = live orelse try o.flag(true);
        const loop = try o.loop(
            &.{ root, try o.nat(self.plan.declaration.root), start, start, try o.nat(0) },
            &.{ natural, natural, start.type, start.type, natural },
        );
        const before = o.in(loop.getBeforeBlock());
        const asked = before.block.arguments.items;
        try before.condition(try before.op(ArithDialect.AndOp, asked[2], asked[3]), asked);
        const inside = o.in(loop.getAfterBlock());
        const held = inside.block.arguments.items;
        const at = try self.arena.node(inside.block, held[0]);
        const tag = try self.arena.tag(inside.block, at);
        var next: [5]*ir.Value = .{ held[0], held[1], try inside.flag(false), try inside.flag(false), held[4] };
        for (self.plan.declaration.slice(), 0..) |*constructor, index| {
            const selected = try inside.op(
                ArithDialect.AndOp,
                try inside.is(tag, index),
                try inside.is(held[1], constructor.sort),
            );
            const branch = try inside.branch(selected, &.{ natural, natural, start.type, start.type, natural });
            const no = inside.in(branch.getElseBlock() orelse return Error.MalformedModule);
            try no.yield(&next);
            const yes = inside.in(branch.getThenBlock());
            if (constructor.child_count == 0) {
                try yes.yield(&.{ held[0], held[1], try yes.flag(false), held[3], held[4] });
            } else {
                const field = try yes.past(at, 1);
                const effect = try yes.branch(held[3], &.{start.type});
                try yes.in(effect.getElseBlock() orelse return Error.MalformedModule).yield(&.{held[3]});
                try step.apply(effect.getThenBlock(), Node{
                    .tag = @intCast(index),
                    .constructor = constructor,
                    .field = field,
                    .state = self.state,
                    .captures = self.captures,
                    .step = held[4],
                }, held[3]);
                const alive = effect.getResult(0) orelse return Error.MalformedModule;
                const follow = try yes.branch(alive, &.{natural});
                const go = yes.in(follow.getThenBlock());
                try go.yield(&.{try self.arena.child(go.block, constructor, at, 0)});
                const stop = yes.in(follow.getElseBlock() orelse return Error.MalformedModule);
                try stop.yield(&.{held[0]});
                try yes.yield(&.{ follow.getResult(0).?, try yes.nat(constructor.kids()[0]), alive, alive, try yes.plus(held[4], 1) });
            }
            for (&next, 0..) |*value, position| value.* = branch.getResult(position).?;
        }
        try inside.yield(&next);
        return .{ .result = self.state, .live = loop.op.getResult(3).? };
    }
};
