const std = @import("std");
const signature = @import("../root.zig").signature;
const closure = @import("closure.zig");
const image = @import("image.zig");
const arena = @import("arena.zig");

pub const Error = image.Error || arena.PolicyError;

const none: u64 = std.math.maxInt(u64);

pub const Scratch = struct {
    held_at: []u64,
    owner: []u8,
    reached: []bool,

    pub fn words(segment_words: u64, argument_lanes: u64) Error!u64 {
        const nodes = segment_words -| 1;
        const bytes = try signature.product(nodes, @sizeOf(u8) + @sizeOf(bool));
        const marks = bytes / @sizeOf(u64) + @intFromBool(bytes % @sizeOf(u64) != 0);
        return signature.total(try signature.total(nodes, argument_lanes), marks);
    }

    pub fn placeIn(workspace: []u64, segment_words: usize, argument_lanes: usize) struct { marks: Scratch, rebased: []u64 } {
        const nodes = segment_words -| 1;
        const bytes = std.mem.sliceAsBytes(workspace[nodes + argument_lanes ..]);
        return .{
            .marks = .{
                .held_at = workspace[0..nodes],
                .owner = bytes[0..nodes],
                .reached = @as([*]bool, @ptrCast(bytes[nodes..].ptr))[0..nodes],
            },
            .rebased = workspace[nodes..][0..argument_lanes],
        };
    }
};

fn widen(ctor: *const closure.Ctor, source: []const u64, into: []u64) void {
    if (!ctor.paired) {
        @memcpy(into, source);
        return;
    }
    for (source, 0..) |word, i| {
        const dest = ctor.place(i);
        into[dest.index] = word;
        if (dest.paired) into[dest.index + 1] = 0;
    }
}

const Check = struct {
    table: *const closure.Closure,
    nodes: []const u64,
    scratch: Scratch,
    limit: u64,
    words: closure.Words,
    target: ?[]u64 = null,
    target_words: closure.Words = undefined,

    pub fn lane(self: Check, at: u64, owner: closure.Owner) closure.WalkError!void {
        const word = self.words.words[self.words.lane(at)];
        try self.expect(word, owner);
        if (self.target) |target| target[self.target_words.lane(at)] = self.scratch.held_at[@intCast(word)];
    }

    fn expect(self: Check, word: u64, owner: closure.Owner) closure.WalkError!void {
        if (word >= self.limit or self.scratch.held_at[@intCast(word)] == none or
            self.scratch.owner[@intCast(word)] != owner.entry)
        {
            return signature.refuse(error.DataImageMalformed, self.limit, word);
        }
        const entry = &self.table.entries[owner.entry];
        const ctor = self.table.ctor(owner.entry, self.nodes[@intCast(word)] - entry.base).?;
        if (ctor.linear.sort != owner.sort) return signature.refuse(error.DataImageMalformed, self.limit, word);
    }
};

const Reach = struct {
    words: closure.Words,
    scratch: Scratch,
    limit: usize,

    pub fn lane(self: Reach, at: u64, _: closure.Owner) closure.WalkError!void {
        const word = self.words.words[self.words.lane(at)];
        if (word < self.limit and self.scratch.held_at[@intCast(word)] != none) {
            self.scratch.reached[@intCast(word)] = true;
        }
    }
};

const Rebase = struct {
    lanes: []u64,
    held_at: []const u64,

    pub fn lane(self: Rebase, at: u64, _: closure.Owner) closure.WalkError!void {
        self.lanes[@intCast(at)] = self.held_at[@intCast(self.lanes[@intCast(at)])];
    }
};

pub fn rebase(table: *const closure.Closure, lanes: []u64, held_at: []const u64) void {
    table.outer.each(.{ .words = lanes }, Rebase{ .lanes = lanes, .held_at = held_at }) catch unreachable;
}

pub fn place(
    table: *const closure.Closure,
    lanes: []const u64,
    segment: []const u64,
    input_words: ?u64,
    region: []u64,
    scratch: Scratch,
) Error!u64 {
    if (segment.len == 0 or region.len == 0 or lanes.len != table.outer.layout.lanes) return Error.DataImageMalformed;
    const used = segment[0];
    if (used != segment.len - 1) {
        return signature.refuse(Error.DataImageMalformed, segment.len - 1, used);
    }
    if (input_words) |bound| if (used > bound) {
        return signature.refuse(Error.DataInputBoundExceeded, bound, used - bound);
    };
    const nodes = segment[1..];
    const room: u64 = region.len - 1;
    std.debug.assert(scratch.held_at.len >= nodes.len);
    @memset(scratch.held_at[0..nodes.len], none);
    @memset(scratch.reached[0..nodes.len], false);
    var at: u64 = 0;
    var top: u64 = 0;
    while (at < nodes.len) {
        const tag = nodes[@intCast(at)];
        const index = table.owner(tag) orelse return signature.refuse(Error.DataImageMalformed, at, tag);
        const entry = &table.entries[index];
        const local: usize = @intCast(tag - entry.base);
        const ctor = table.ctor(index, local).?;
        const flat = &ctor.linear;
        const held = &ctor.held;
        if (flat.width > nodes.len - at) {
            return signature.refuse(Error.DataImageMalformed, nodes.len, at + flat.width);
        }
        const field = nodes[@intCast(at + 1)..][0..@intCast(flat.field_lanes)];
        if (!ctor.field.layout.admits(field)) {
            return signature.refuse(Error.DataImageRefused, at, tag);
        }
        if (held.width > room - top) {
            return signature.refuse(Error.DataInputBoundExceeded, room, top + held.width);
        }
        const record = region[@intCast(1 + top)..][0..@intCast(held.width)];
        record[0] = local;
        widen(ctor, field, record[1..][0..@intCast(held.field_lanes)]);
        const target = record[1..][0..@intCast(held.field_lanes)];
        const check: Check = .{
            .table = table,
            .nodes = nodes,
            .scratch = scratch,
            .limit = at,
            .words = ctor.words(field, false),
            .target = target,
            .target_words = ctor.words(target, true),
        };
        try ctor.field.each(check.words, check);
        for (flat.kids(), 0..) |sort, child| {
            const word = nodes[@intCast(at + flat.childAt(child))];
            try check.expect(word, .{ .entry = @intCast(index), .sort = sort });
            record[@intCast(held.childAt(child))] = scratch.held_at[@intCast(word)];
        }
        scratch.held_at[@intCast(at)] = top;
        scratch.owner[@intCast(at)] = @intCast(index);
        top += held.width;
        at += flat.width;
    }
    const outer_words: closure.Words = .{ .words = lanes };
    try table.outer.each(outer_words, Reach{ .words = outer_words, .scratch = scratch, .limit = nodes.len });
    var back: u64 = nodes.len;
    while (back > 0) {
        back -= 1;
        if (scratch.held_at[@intCast(back)] == none) continue;
        if (!scratch.reached[@intCast(back)]) {
            return signature.refuse(Error.DataImageMalformed, back, nodes[@intCast(back)]);
        }
        const entry = &table.entries[scratch.owner[@intCast(back)]];
        const ctor = table.ctor(scratch.owner[@intCast(back)], nodes[@intCast(back)] - entry.base).?;
        const flat = &ctor.linear;
        const field = nodes[@intCast(back + 1)..][0..@intCast(flat.field_lanes)];
        const words = ctor.words(field, false);
        try ctor.field.each(words, Reach{ .words = words, .scratch = scratch, .limit = nodes.len });
        for (0..flat.child_count) |child| {
            scratch.reached[@intCast(nodes[@intCast(back + flat.childAt(child))])] = true;
        }
    }
    try table.outer.each(outer_words, Check{ .table = table, .nodes = nodes, .scratch = scratch, .limit = nodes.len, .words = outer_words });
    region[0] = top;
    return top;
}

const testing = std.testing;
const list_key = "data(0,sorts(sort(ctor(unit,children()),ctor(nat,children(0)))))";
const nnreal_list = "data(0,sorts(sort(ctor(unit,children()),ctor(nnreal,children(0)))))";

fn run(
    keys: []const []const u8,
    ats: []const u64,
    segment: []const u64,
    bound: ?u64,
    region: []u64,
    mode: signature.Mode,
) Error![8]u64 {
    var key_buffer: [signature.key_excerpt_bytes]u8 = undefined;
    var key: []const u8 = "unit";
    if (keys.len == 1) key = keys[0] else if (keys.len == 2) {
        key = std.fmt.bufPrint(&key_buffer, "product({s},{s})", .{ keys[0], keys[1] }) catch unreachable;
    }
    var parsed = std.heap.ArenaAllocator.init(testing.allocator);
    defer parsed.deinit();
    const memory = try parsed.allocator().alloc(u64, (try closure.workspaceBytes(key)) / @sizeOf(u64));
    var table: closure.Closure = .{};
    try table.init(key, mode, false, std.mem.sliceAsBytes(memory));
    var held: [64]u64 = undefined;
    var owner: [64]u8 = undefined;
    var reached: [64]bool = undefined;
    _ = try place(&table, ats, segment, bound, region, .{
        .held_at = &held,
        .owner = &owner,
        .reached = &reached,
    });
    var out: [8]u64 = @splat(0);
    @memcpy(out[0..ats.len], ats);
    rebase(&table, out[0..ats.len], &held);
    return out;
}

const inner = "data(0,sorts(sort(ctor(nat,children()),ctor(unit,children()))))";
const outer = "data(0,sorts(sort(ctor(" ++ inner ++ ",children()),ctor(unit,children(0,0)))))";
const argument = "product(sum(unit," ++ outer ++ ")," ++ inner ++ ")";
const entries = "product(" ++ outer ++ ",tensor(2," ++ inner ++ "))";

fn typed(key: []const u8, lanes: []u64, segment: []const u64, mode: signature.Mode, region: []u64) Error!void {
    var parsed = std.heap.ArenaAllocator.init(testing.allocator);
    defer parsed.deinit();
    const memory = try parsed.allocator().alloc(u64, (try closure.workspaceBytes(key)) / @sizeOf(u64));
    var table: closure.Closure = .{};
    try table.init(key, mode, false, std.mem.sliceAsBytes(memory));
    var held: [256]u64 = undefined;
    var owner: [256]u8 = undefined;
    var reached: [256]bool = undefined;
    _ = try place(&table, lanes, segment, null, region, .{ .held_at = held[0 .. segment.len - 1], .owner = &owner, .reached = &reached });
    rebase(&table, lanes, &held);
}
