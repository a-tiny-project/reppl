const std = @import("std");
const ir = @import("choir").ir;
const hoist = @import("../hoist.zig");
const weight = @import("../weight.zig");
const internal_layout = @import("../internal_layout.zig");
const signature = @import("../signature.zig");
const Op = ir.Operation;
const Value = ir.Value;
const Block = ir.Block;

pub const Write = struct {
    pair: ?*Op,
    first: Update,
    second: ?Update = null,
    projected: ?*Op = null,
};

const Update = struct {
    table: *Op,
    state: *Value,
    source: ?*Op,
    coordinate: ?*Value,
    shape: signature.Shape,
    projection: ?*Op,
    value: *Value,
    element: []const u8,
};

fn opOf(value: ?*Value, body: *Block, kind: weight.Mnemonic) ?*Op {
    const result = value orelse return null;
    if (!result.isOpResult()) return null;
    const op: *Op = @ptrCast(@alignCast(result.getDefiningOp() orelse return null));
    if (op.parent_block != body or weight.parseMnemonic(op.name.name) != kind) return null;
    return op;
}

fn fieldOf(value: *Value, lane: *Block, parent: *Block, field: weight.Mnemonic) ?*Op {
    return opOf(value, lane, field) orelse opOf(value, parent, field);
}

fn projections(value: *Value, first: ?*Op, second: ?*Op) bool {
    var uses = value.useIterator();
    while (uses.next()) |use| {
        const reader: *Op = @ptrCast(@alignCast(use.owner));
        switch (weight.parseMnemonic(reader.name.name) orelse return false) {
            .first => if (first != null and reader != first) return false,
            .second => if (second != null and reader != second) return false,
            else => return false,
        }
    }
    return true;
}

fn usesOnly(block: *Block, from: ?*Op, allowed: []const ?*Op) bool {
    var reached = from == null;
    var iter = block.getOperations();
    while (iter.next()) |op| {
        if (op == from) {
            reached = true;
            continue;
        }
        if (!reached or weight.parseMnemonic(op.name.name) == .yield) continue;
        if (std.mem.indexOfScalar(?*Op, allowed, op) == null) return false;
    }
    return reached;
}

fn yielded(body: *Block) ?*Value {
    const end: *Op = @ptrCast(@alignCast(body.getTerminator() orelse return null));
    if (weight.parseMnemonic(end.name.name) != .yield) return null;
    return end.getOperand(0);
}

fn update(
    allocator: std.mem.Allocator,
    body: *Block,
    position_field: ?[]const u8,
    key: []const u8,
    table: *Op,
    field: ?weight.Mnemonic,
    next: ?*Op,
) signature.Error!?Update {
    const tensor = try signature.tensorOf(allocator, key) orelse return null;
    if (table.getNumRegions() != 1) return null;
    const region = table.getRegion(0) orelse return null;
    if (!region.hasOneBlock()) return null;
    const lane = region.getEntryBlock() orelse return null;
    if (lane.arguments.items.len != 1 or body.arguments.items.len != 1) return null;
    const index = lane.arguments.items[0];
    const select = opOf(yielded(lane), lane, .select) orelse return null;
    const same = opOf(select.getOperand(0), lane, .index_eq) orelse return null;
    const read = opOf(select.getOperand(2), lane, .tensor_index) orelse return null;
    if (read.getOperand(1) != index) return null;
    const earlier = same.getOperand(0) orelse return null;
    const later = same.getOperand(1) orelse return null;
    const destination = if (earlier == index) later else if (later == index) earlier else return null;
    if (!try hoist.outside(destination, null, lane)) return null;
    const index_key = try signature.keyOf(index);
    if (!std.mem.eql(u8, index_key, try signature.keyOf(destination))) return null;
    const shape = try signature.indexOf(allocator, index_key) orelse return null;
    if (!std.mem.eql(u64, tensor.shape.axes(), shape.axes())) return null;

    const previous = read.getOperand(0) orelse return null;
    const head = if (field) |part| fieldOf(previous, lane, body, part) orelse return null else null;
    const state = if (head) |part| part.getOperand(0) orelse return null else previous;
    const carried = opOf(state, body, .second) orelse return null;
    const rest = carried.getOperand(0) orelse return null;
    const tuple = opOf(rest, body, .second) orelse return null;
    if (tuple.getOperand(0) != body.arguments.items[0] or !projections(body.arguments.items[0], null, tuple)) return null;
    const current = if (opOf(destination, body, .first)) |op| position_field != null and op.getOperand(0) == rest else false;
    if (!projections(rest, null, carried)) return null;
    if (field == .first and !projections(state, head, null)) return null;
    if (!previous.hasOneUse()) return null;
    if (current and !std.mem.eql(u8, index_key, position_field.?)) return null;

    const selected = select.getOperand(1) orelse return null;
    const front = if (next != null) fieldOf(selected, lane, body, .first) orelse return null else null;
    if (next) |tail| if (tail.getOperand(0) != front.?.getOperand(0)) return null;
    if (!try hoist.outside(if (front) |part| part.getOperand(0).? else selected, null, lane)) return null;
    if (!std.mem.eql(u8, try signature.keyOf(previous), key) or
        !std.mem.eql(u8, try signature.keyOf(table.getResult(0).?), key) or
        !std.mem.eql(u8, try signature.keyOf(selected), tensor.element)) return null;
    if (!usesOnly(lane, null, &.{ same, head, front, read, select })) return null;
    return .{
        .table = table,
        .state = state,
        .source = head,
        .coordinate = if (current) null else destination,
        .shape = shape,
        .projection = if (front != null and front.?.parent_block == lane) front else null,
        .value = selected,
        .element = tensor.element,
    };
}

pub fn find(allocator: std.mem.Allocator, body: *Block, position_field: ?[]const u8, state_key: []const u8) signature.Error!?Write {
    const result = opOf(yielded(body), body, .ret) orelse return null;
    const pair = opOf(result.getOperand(0), body, .pair) orelse {
        const table = opOf(result.getOperand(0), body, .tabulate) orelse return null;
        if (!usesOnly(body, table, &.{result})) return null;
        return .{ .pair = null, .first = try update(allocator, body, position_field, state_key, table, null, null) orelse return null };
    };
    if (position_field == null) return null;
    const parts = try signature.split(state_key, .product);
    if (opOf(pair.getOperand(0), body, .tabulate)) |left| {
        const right = opOf(pair.getOperand(1), body, .tabulate) orelse return null;
        const first = try update(allocator, body, position_field, parts[0], left, .first, null) orelse return null;
        const second = try update(allocator, body, position_field, parts[1], right, .second, null) orelse return null;
        if (first.state != second.state) return null;
        if (!left.getResult(0).?.hasOneUse()) return null;
        if (!usesOnly(body, right, &.{ pair, result })) return null;
        return .{ .pair = pair, .first = first, .second = second };
    }
    const ret = opOf(pair.getOperand(0), body, .ret) orelse return null;
    const table = opOf(ret.getOperand(0), body, .tabulate) orelse return null;
    const next = opOf(pair.getOperand(1), body, .second) orelse return null;
    if (!usesOnly(body, table, &.{ ret, next, pair, result })) return null;
    const first = try update(allocator, body, position_field, parts[0], table, .first, next) orelse return null;
    const single = Write{ .pair = pair, .first = first };
    const both = next.getOperand(0) orelse return single;
    const returned = opOf(both, body, .ret) orelse return single;
    const joined = opOf(returned.getOperand(0), body, .pair) orelse return single;
    const right = opOf(joined.getOperand(1), body, .tabulate) orelse return single;
    const second = try update(allocator, body, position_field, parts[1], right, .second, null) orelse return single;
    if (first.state != second.state) return single;
    const layout = try internal_layout.layoutIn(allocator, first.element, .wide);
    defer layout.deinit(allocator);
    if (layout.bearing() or layout.holdsData()) return single;
    const flat = try layout.flat();
    for (0..flat.len) |i| if (flat.wide(i)) return single;
    if (!joined.getResult(0).?.hasOneUse() or !right.getResult(0).?.hasOneUse()) return single;
    const front = first.projection orelse opOf(first.value, body, .first) orelse return single;
    if (!projections(both, front, next)) return single;
    if (!usesOnly(body, right, &.{ joined, returned, front, first.source, table, ret, next, pair, result })) return single;
    return .{ .pair = pair, .first = first, .second = second, .projected = joined };
}
