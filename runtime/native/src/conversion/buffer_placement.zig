const std = @import("std");
const choir = @import("choir");
const conv_types = @import("types.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const ScfDialect = choir.dialects.ScfDialect;

const Error = conv_types.Error;
const Environment = conv_types.Environment;

pub fn enlarged(comptime T: type, allocator: std.mem.Allocator, held: []T, least: usize) Error![]T {
    if (held.len >= least) return held;
    const doubled = std.math.mul(usize, held.len, 2) catch return Error.OutOfMemory;
    return allocator.realloc(held, @max(least, doubled, 16)) catch Error.OutOfMemory;
}

pub const max_held = 4;

pub const Holds = struct {
    slots: [max_held]u32 = undefined,
    len: u8 = 0,

    pub fn one(slot: u32) Holds {
        var holds: Holds = .{};
        holds.slots[0] = slot;
        holds.len = 1;
        return holds;
    }

    pub fn slice(self: *const Holds) []const u32 {
        return self.slots[0..self.len];
    }

    pub fn merge(self: *Holds, other: Holds, placement: *Placement) void {
        for (other.slice()) |slot| {
            if (std.mem.indexOfScalar(u32, self.slice(), slot) != null) continue;
            if (self.len == max_held) {
                placement.pin(slot);
                continue;
            }
            self.slots[self.len] = slot;
            self.len += 1;
        }
        std.debug.assert(self.len <= max_held);
    }
};

pub const Slot = struct {
    word: u64,
    words: u64,
    base: ?*ir.Value = null,
    holders: u32 = 0,
    state: enum { fresh, held, pinned, free } = .fresh,
};

pub const Extent = struct { word: u64, words: u64 };

pub const Placed = struct { word: u64, slot: ?u32 };

pub const Placement = struct {
    slots: []Slot = &.{},
    slot_count: u32 = 0,
    free: []Extent = &.{},
    free_count: u32 = 0,
    allocator: std.mem.Allocator = undefined,
    top: u64 = 0,
    high: u64 = 0,
    fresh_from: u32 = 0,
    context_op: ?*ir.Operation = null,
    context_environment: Environment = null,
    context_holds: ?Holds = null,
    reuse: bool = true,

    pub fn open(self: *Placement, allocator: std.mem.Allocator) void {
        self.* = .{ .allocator = allocator };
    }

    pub fn close(self: *Placement) void {
        self.allocator.free(self.slots);
        self.allocator.free(self.free);
        self.slots = &.{};
        self.free = &.{};
    }

    pub fn reset(self: *Placement, reuse: bool) void {
        self.reuse = reuse;
        self.slot_count = 0;
        self.free_count = 0;
        self.top = 0;
        self.high = 0;
        self.fresh_from = 0;
        self.context_op = null;
        self.context_environment = null;
        self.context_holds = null;
    }

    pub fn begin(self: *Placement, op: *ir.Operation, environment: Environment) void {
        self.fresh_from = self.slot_count;
        self.context_op = op;
        self.context_environment = environment;
        self.context_holds = null;
    }

    pub fn freshAt(self: *const Placement, base: *ir.Value) ?u32 {
        for (self.fresh_from..self.slot_count) |index| {
            const slot = self.slots[index];
            if (slot.base == base) {
                if (slot.state == .pinned) return null;
                std.debug.assert(slot.state == .fresh or slot.state == .held);
                return @intCast(index);
            }
        }
        return null;
    }

    pub fn take(self: *Placement, words: u64) ?u64 {
        std.debug.assert(words > 0);
        if (!self.reuse) return null;
        var best: ?usize = null;
        for (self.free[0..self.free_count], 0..) |extent, index| {
            if (extent.words < words) continue;
            if (best == null or extent.words < self.free[best.?].words) best = index;
            if (extent.words == words) break;
        }
        const index = best orelse return null;
        const extent = self.free[index];
        if (extent.words == words) {
            std.mem.copyForwards(
                Extent,
                self.free[index .. self.free_count - 1],
                self.free[index + 1 .. self.free_count],
            );
            self.free_count -= 1;
        } else {
            self.free[index] = .{ .word = extent.word + words, .words = extent.words - words };
        }
        std.debug.assert(extent.word + words <= self.top);
        return extent.word;
    }

    pub fn grow(self: *Placement, words: u64) u64 {
        std.debug.assert(words > 0);
        const word = self.top;
        self.top += words;
        self.high = @max(self.high, self.top);
        return word;
    }

    pub fn retire(self: *Placement) void {
        self.top = self.high;
        self.free_count = 0;
    }

    pub fn record(self: *Placement, word: u64, words: u64) Error!u32 {
        std.debug.assert(word + words <= self.top);
        if (self.slot_count == std.math.maxInt(u32)) return Error.OutOfMemory;
        const index = self.slot_count;
        self.slots = try enlarged(Slot, self.allocator, self.slots, index + 1);
        self.free = try enlarged(Extent, self.allocator, self.free, self.slots.len);
        self.slots[index] = .{ .word = word, .words = words };
        self.slot_count += 1;
        return index;
    }

    pub fn hold(self: *Placement, slot: u32) void {
        const held = &self.slots[slot];
        std.debug.assert(held.state != .free);
        held.holders += 1;
        if (held.state == .fresh) held.state = .held;
    }

    pub fn drop(self: *Placement, slot: u32) void {
        const held = &self.slots[slot];
        std.debug.assert(held.holders > 0);
        held.holders -= 1;
        if (held.holders > 0 or held.state != .held) return;
        if (!self.reuse) {
            held.state = .pinned;
            return;
        }
        held.state = .free;
        self.release(held.word, held.words);
    }

    pub fn pin(self: *Placement, slot: u32) void {
        std.debug.assert(self.slots[slot].state != .free);
        self.slots[slot].state = .pinned;
    }

    pub fn release(self: *Placement, word: u64, words: u64) void {
        std.debug.assert(words > 0);
        std.debug.assert(word + words <= self.top);
        var at: usize = 0;
        while (at < self.free_count and self.free[at].word < word) at += 1;
        var joined: Extent = .{ .word = word, .words = words };
        var first = at;
        var last = at;
        if (at > 0 and self.free[at - 1].word + self.free[at - 1].words == word) {
            first = at - 1;
            joined = .{ .word = self.free[first].word, .words = self.free[first].words + words };
        }
        if (at < self.free_count and word + words == self.free[at].word) {
            joined.words += self.free[at].words;
            last = at + 1;
        }
        const keep: usize = if (joined.word + joined.words == self.top) 0 else 1;
        if (keep == 0) self.top = joined.word;
        const removed = last - first;
        std.debug.assert(self.free_count - removed + keep <= self.free.len);
        if (keep > removed) {
            std.mem.copyBackwards(
                Extent,
                self.free[first + 1 .. self.free_count + 1],
                self.free[first..self.free_count],
            );
        } else if (removed > keep) {
            std.mem.copyForwards(
                Extent,
                self.free[first + keep .. self.free_count - (removed - keep)],
                self.free[last..self.free_count],
            );
        }
        if (keep == 1) self.free[first] = joined;
        self.free_count = @intCast(self.free_count - removed + keep);
        if (self.free_count > 0) {
            const highest = self.free[self.free_count - 1];
            std.debug.assert(highest.word + highest.words < self.top);
        }
    }
};

pub fn offsetMayReach(offset: *ir.Value, base: *ir.Value) bool {
    return offsetReaches(offset, base, max_offset_depth);
}

pub fn offsetReaches(offset: *ir.Value, base: *ir.Value, depth: usize) bool {
    if (offset == base or depth == 0) return true;
    const op = offsetOperation(offset) orelse {
        const block_any = offset.getOwnerBlock() orelse return true;
        const block: *ir.Block = @ptrCast(@alignCast(block_any));
        const parent = block.getParentOperation() orelse return true;
        return !std.mem.eql(u8, parent.name.name, ScfDialect.ForOp.operation_name) or
            block.arguments.items.len == 0 or block.arguments.items[0] != offset;
    };
    const name = op.name.name;
    if (std.mem.eql(u8, name, ArithDialect.ConstantOp.operation_name) or
        std.mem.eql(u8, name, ArithDialect.CastOp.operation_name)) return false;
    const summed = std.mem.eql(u8, name, ArithDialect.AddOp.operation_name) or
        std.mem.eql(u8, name, ArithDialect.MulOp.operation_name);
    if (summed) {
        return offsetReaches(op.getOperand(0) orelse return true, base, depth - 1) or
            offsetReaches(op.getOperand(1) orelse return true, base, depth - 1);
    }
    if (std.mem.eql(u8, name, ArithDialect.SelectOp.operation_name)) {
        return offsetReaches(op.getOperand(1) orelse return true, base, depth - 1) or
            offsetReaches(op.getOperand(2) orelse return true, base, depth - 1);
    }
    return true;
}

pub fn offsetOperation(offset: *ir.Value) ?*ir.Operation {
    const defining = offset.getDefiningOp() orelse return null;
    return @ptrCast(@alignCast(defining));
}

pub const max_offset_depth = 32;
