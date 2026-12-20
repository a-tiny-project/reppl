const std = @import("std");
const spec = @import("root.zig");

const Value = spec.Value;

pub fn values(op: spec.Operand, gpa: std.mem.Allocator) !std.ArrayList(Value) {
    var out: std.ArrayList(Value) = .empty;
    switch (op.kind) {
        .register, .register_or_memory => for ([_]u5{ 0, 1, 17, 30, 31 }) |r| try out.append(gpa, .{ .reg = r }),
        .immediate, .relative => {
            const r = op.range();
            const step = @as(i64, 1) << r.scale;
            var list: std.ArrayList(i64) = .empty;
            defer list.deinit(gpa);
            try list.appendSlice(gpa, &.{ r.min, r.min +| step, -step, 0, step, 2 * step, 127 * step, 128 * step, r.max -| step, r.max });
            if (op.field == .bitmask) try list.appendSlice(gpa, &.{ 1, 0xff, 0x5555_5555, 0x0f0f_0f0f, 0x7fff_ffff, 0xffff_fffe, -2, 0x5555_5555_5555_5555, 0x00ff_00ff_00ff_00ff, std.math.maxInt(i64), std.math.minInt(i64) });
            if (op.field.rightShiftWidth()) |w| try list.appendSlice(gpa, &.{ 1, @as(i64, w) - 1, w });
            for (list.items) |v| if (r.contains(v)) {
                const value: Value = if (op.kind == .immediate) .{ .imm = v } else .{ .rel = v };
                var seen = false;
                for (out.items) |o| if (std.meta.eql(o, value)) {
                    seen = true;
                };
                if (!seen) try out.append(gpa, value);
            };
        },
        .condition => for (0..16) |c| try out.append(gpa, .{ .cond = @fromBackingInt(@as(u4, @intCast(c))) }),
        .memory => {
            const r = spec.displacement(op);
            const step = @as(i64, 1) << r.scale;
            for ([_]u5{ 0, 17, 31 }) |base| {
                if (op.field == .indexed) {
                    for ([_]u5{ 0, 30, 31 }) |index| for ([_]bool{ false, true }) |shift| {
                        if (shift and op.bits == 8) continue;
                        try out.append(gpa, .{ .mem = .{ .base = base, .index = index, .shift = shift } });
                    };
                } else {
                    for ([_]i64{ r.min, -step, 0, step, r.max }) |offset| if (r.contains(offset)) {
                        try out.append(gpa, .{ .mem = .{ .base = base, .offset = offset } });
                    };
                }
            }
        },
    }
    return out;
}

pub const Iterator = struct {
    id: spec.Id,
    len: usize,
    lists: [spec.max_operands]std.ArrayList(Value),
    counters: [spec.max_operands]usize = @splat(0),
    done: bool = false,

    pub fn init(id: spec.Id, gpa: std.mem.Allocator) !Iterator {
        const e = spec.describe(id).*;
        var self: Iterator = .{
            .id = id,
            .len = e.operands.len,
            .lists = @splat(.empty),
        };
        errdefer self.deinit(gpa);
        for (e.operands, 0..) |op, k| self.lists[k] = try values(op, gpa);
        return self;
    }

    pub fn deinit(self: *Iterator, gpa: std.mem.Allocator) void {
        for (&self.lists) |*l| l.deinit(gpa);
    }

    pub fn next(self: *Iterator) ?spec.Inst {
        while (self.step()) |inst| {
            if (spec.predictable(inst)) return inst;
        }
        return null;
    }

    fn step(self: *Iterator) ?spec.Inst {
        if (self.done) return null;
        var inst: spec.Inst = .{ .id = self.id };
        for (0..self.len) |k| inst.operands[k] = self.lists[k].items[self.counters[k]];
        var k: usize = 0;
        while (k < self.len) : (k += 1) {
            self.counters[k] += 1;
            if (self.counters[k] < self.lists[k].items.len) break;
            self.counters[k] = 0;
        }
        if (k == self.len) self.done = true;
        return inst;
    }
};

pub fn Combinations(comptime id: spec.Id) type {
    return struct {
        const e = spec.entry(id);
        lists: [e.operands.len]std.ArrayList(Value),
        counters: [e.operands.len]usize = @splat(0),
        done: bool = false,

        const Self = @This();

        pub fn init(gpa: std.mem.Allocator) !Self {
            var self: Self = .{ .lists = @splat(.empty) };
            inline for (e.operands, 0..) |op, k| self.lists[k] = try values(op, gpa);
            return self;
        }

        pub fn deinit(self: *Self, gpa: std.mem.Allocator) void {
            for (&self.lists) |*l| l.deinit(gpa);
        }

        pub fn next(self: *Self) ?spec.Inst {
            while (self.step()) |inst| {
                if (spec.predictable(inst)) return inst;
            }
            return null;
        }

        fn step(self: *Self) ?spec.Inst {
            if (self.done) return null;
            var inst: spec.Inst = .{ .id = id };
            for (0..e.operands.len) |k| inst.operands[k] = self.lists[k].items[self.counters[k]];
            var k: usize = 0;
            while (k < e.operands.len) : (k += 1) {
                self.counters[k] += 1;
                if (self.counters[k] < self.lists[k].items.len) break;
                self.counters[k] = 0;
            }
            if (k == e.operands.len) self.done = true;
            return inst;
        }
    };
}
