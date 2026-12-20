const std = @import("std");
const function = @import("function.zig");

const Allocator = std.mem.Allocator;
const Location = function.Location;
const Reg = function.Reg;

pub const Source = union(enum) {
    reg: Reg,
    slot: u32,
    remat: function.InstId,

    pub fn fromLocation(loc: Location) Source {
        return switch (loc) {
            .reg => |r| .{ .reg = r },
            .slot => |k| .{ .slot = k },
        };
    }

    pub fn toLocation(self: Source) Location {
        return switch (self) {
            .reg => |r| .{ .reg = r },
            .slot => |k| .{ .slot = k },
            .remat => unreachable,
        };
    }

    pub fn eql(a: Source, b: Source) bool {
        return switch (a) {
            .reg => |r| b == .reg and r.eql(b.reg),
            .slot => |k| b == .slot and k == b.slot,
            .remat => |i| b == .remat and i == b.remat,
        };
    }

    pub fn eqlLoc(self: Source, loc: Location) bool {
        return switch (self) {
            .reg => |r| loc == .reg and r.eql(loc.reg),
            .slot => |k| loc == .slot and k == loc.slot,
            .remat => false,
        };
    }
};

pub const Move = struct {
    src: Source,
    dst: Location,
};

pub const Scratch = struct {
    class: u8,
    free: []const u8,
    victims: []const u8,
    cycle_slot: u32,
    victim_slot: u32,
};

pub const Error = error{ OutOfMemory, InvalidParallelMove, NoVictimRegister };

pub fn resolve(
    gpa: Allocator,
    parallel: []const Move,
    scratch: Scratch,
    out: *std.ArrayList(Move),
) Error!void {
    var pending: std.ArrayList(Move) = .empty;
    defer pending.deinit(gpa);
    for (parallel) |move| {
        if (move.src.eqlLoc(move.dst)) continue;
        var duplicate = false;
        for (pending.items) |existing| {
            if (existing.dst.eql(move.dst)) {
                if (!existing.src.eql(move.src)) return error.InvalidParallelMove;
                duplicate = true;
                break;
            }
        }
        if (!duplicate) try pending.append(gpa, move);
    }
    if (pending.items.len == 0) return;

    const cycle_temp: Location = if (scratch.free.len != 0)
        .{ .reg = .{ .class = scratch.class, .index = scratch.free[0] } }
    else
        .{ .slot = scratch.cycle_slot };
    const copy_temp: ?Reg = if (scratch.free.len > 1)
        .{ .class = scratch.class, .index = scratch.free[1] }
    else
        null;

    var copied: std.ArrayList(Move) = .empty;
    defer copied.deinit(gpa);
    var cycle_held = false;
    while (pending.items.len != 0) {
        if (nextReady(pending.items)) |index| {
            var move = pending.orderedRemove(index);
            if (move.src.eqlLoc(cycle_temp)) {
                cycle_held = false;
            } else if (move.src == .slot or move.src == .remat) {
                for (copied.items) |held| {
                    if (held.src.eql(move.src)) {
                        move.src = Source.fromLocation(held.dst);
                        break;
                    }
                }
            }
            if ((move.src == .slot or move.src == .remat) and move.dst == .reg) try copied.append(gpa, move);
            try emit(gpa, out, move, scratch, copy_temp, cycle_temp, cycle_held);
            continue;
        }
        const saved = for (pending.items) |m| {
            if (m.src == .remat) continue;
            const blocks_any = for (pending.items) |other| {
                if (m.src.eqlLoc(other.dst)) break true;
            } else false;
            if (blocks_any) break m.src;
        } else for (pending.items) |m| {
            if (m.src != .remat) break m.src;
        } else unreachable;
        try emit(gpa, out, .{ .src = saved, .dst = cycle_temp }, scratch, copy_temp, cycle_temp, false);
        cycle_held = true;
        for (pending.items) |*move| {
            if (move.src.eql(saved)) move.src = Source.fromLocation(cycle_temp);
        }
    }
}

fn nextReady(pending: []const Move) ?usize {
    var ready: ?usize = null;
    for (pending, 0..) |candidate, index| {
        const blocked = for (pending) |other| {
            if (other.src.eqlLoc(candidate.dst)) break true;
        } else false;
        if (blocked) continue;
        if (candidate.dst == .reg) return index;
        if (ready == null) ready = index;
    }
    return ready;
}

fn emit(
    gpa: Allocator,
    out: *std.ArrayList(Move),
    move: Move,
    scratch: Scratch,
    copy_temp: ?Reg,
    cycle_temp: Location,
    cycle_held: bool,
) Error!void {
    if (move.dst != .slot or move.src == .reg) {
        try out.append(gpa, move);
        return;
    }
    if (copy_temp) |temp| {
        try out.append(gpa, .{ .src = move.src, .dst = .{ .reg = temp } });
        try out.append(gpa, .{ .src = .{ .reg = temp }, .dst = move.dst });
        return;
    }
    var victim: ?Reg = null;
    for (scratch.victims) |index| {
        const candidate: Reg = .{ .class = scratch.class, .index = index };
        if (cycle_held and cycle_temp == .reg and cycle_temp.reg.eql(candidate)) continue;
        victim = candidate;
        break;
    }
    const temp = victim orelse return error.NoVictimRegister;
    const parked: Location = .{ .slot = scratch.victim_slot };
    try out.append(gpa, .{ .src = .{ .reg = temp }, .dst = parked });
    try out.append(gpa, .{ .src = move.src, .dst = .{ .reg = temp } });
    try out.append(gpa, .{ .src = .{ .reg = temp }, .dst = move.dst });
    try out.append(gpa, .{ .src = Source.fromLocation(parked), .dst = .{ .reg = temp } });
}

pub fn usesSlot(moves: []const Move, slot: u32) bool {
    for (moves) |move| {
        if (move.src == .slot and move.src.slot == slot) return true;
        if (move.dst == .slot and move.dst.slot == slot) return true;
    }
    return false;
}

fn locIndex(loc: Location, regs: u32) u32 {
    return switch (loc) {
        .reg => |r| r.index,
        .slot => |k| regs + k,
    };
}

fn randomLoc(random: std.Random, regs: u32, slots: u32) Location {
    const pick = random.uintLessThan(u32, regs + slots);
    if (pick < regs) return .{ .reg = .{ .class = 0, .index = @intCast(pick) } };
    return .{ .slot = pick - regs };
}
