const std = @import("std");

const IndexSet = @import("index_set.zig").IndexSet;

pub const Group = []align(1) const i64;

pub const Failure = enum {
    out_of_range,
    duplicate,
};

fn appearsInPriorGroup(
    groups: []const Group,
    group_index: usize,
    axis: i64,
) bool {
    for (groups[0..group_index]) |prior| {
        for (prior) |seen| {
            if (seen == axis) return true;
        }
    }
    return false;
}

pub fn check(
    rank: usize,
    groups: []const Group,
) ?Failure {
    var used: IndexSet = .{};
    for (groups, 0..) |group, group_index| {
        for (group, 0..) |axis, axis_index| {
            const index = std.math.cast(usize, axis) orelse
                return .out_of_range;
            if (index >= rank) return .out_of_range;
            if (index <= std.math.maxInt(u8)) {
                if (!used.insert(@intCast(index))) return .duplicate;
                continue;
            }
            if (appearsInPriorGroup(groups, group_index, axis)) {
                return .duplicate;
            }
            for (group[0..axis_index]) |seen| {
                if (seen == axis) return .duplicate;
            }
        }
    }
    return null;
}

pub fn groupsOverlap(groups: []const []const i64) bool {
    for (groups, 0..) |group, group_index| {
        for (group) |axis| {
            if (appearsInPriorGroup(groups, group_index, axis)) return true;
        }
    }
    return false;
}
