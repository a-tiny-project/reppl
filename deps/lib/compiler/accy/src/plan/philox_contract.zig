const std = @import("std");
const wire = @import("wire.zig");

pub const target_prefix = "accy.rng.philox.";
pub const version: u32 = 1;
pub const operand_count: usize = 4;
pub const absorb_rounds: u8 = 2;
pub const final_rounds: u8 = 10;
pub const domain_word0: u32 = 0x41434359;
pub const domain_word1: u32 = 0x524E4731;
pub const max_axis_coords: usize = 32;

pub const Distribution = enum(u8) {
    bits = 0,
    bits4 = 1,
    uniform = 2,
    normal = 3,
    word0 = 4,
    word1 = 5,
    word2 = 6,
    word3 = 7,

    pub fn parse(text: []const u8) ?Distribution {
        return std.meta.stringToEnum(Distribution, text);
    }

    pub fn name(self: Distribution) []const u8 {
        return @tagName(self);
    }

    pub fn wordLane(self: Distribution) ?u2 {
        return switch (self) {
            .bits, .word0 => 0,
            .word1 => 1,
            .word2 => 2,
            .word3 => 3,
            .bits4, .uniform, .normal => null,
        };
    }
};

pub const AxisCoord = struct {
    axis: []const u8,
    offset: u64 = 0,

    pub fn lessThan(_: void, lhs: AxisCoord, rhs: AxisCoord) bool {
        return std.mem.order(u8, lhs.axis, rhs.axis) == .lt;
    }
};

pub const ParsedTarget = struct {
    distribution: Distribution,
    lane_axis: ?[]const u8 = null,
    coords: [max_axis_coords]AxisCoord = undefined,
    coord_count: usize = 0,

    pub fn coordSlice(self: *const ParsedTarget) []const AxisCoord {
        return self.coords[0..self.coord_count];
    }

    pub fn findCoord(self: *const ParsedTarget, axis: []const u8) ?u64 {
        for (self.coordSlice()) |entry| {
            if (std.mem.eql(u8, entry.axis, axis)) return entry.offset;
        }
        return null;
    }
};

pub const TargetError = error{
    InvalidPhiloxTarget,
    DuplicateAxis,
    AxisNameEmpty,
    TooManyAxes,
    OutOfMemory,
};

pub fn isPhiloxTarget(target: []const u8) bool {
    return std.mem.startsWith(u8, target, target_prefix);
}

pub fn axisNameHash(name: []const u8) u64 {
    var hasher = wire.Fnv1a64{};
    hasher.updateBytes("accy.rng.philox.axis\x00");
    hasher.updateLengthPrefixedBytes(name);
    return hasher.finish();
}

pub fn formatTarget(
    allocator: std.mem.Allocator,
    distribution: Distribution,
    lane_axis: ?[]const u8,
    coords: []const AxisCoord,
) TargetError![]u8 {
    if (distribution == .bits4) {
        const lane = lane_axis orelse return error.InvalidPhiloxTarget;
        if (lane.len == 0) return error.AxisNameEmpty;
    } else if (lane_axis != null) {
        return error.InvalidPhiloxTarget;
    }
    if (coords.len > max_axis_coords) return error.TooManyAxes;

    var sorted: [max_axis_coords]AxisCoord = undefined;
    for (coords, 0..) |entry, index| {
        if (entry.axis.len == 0) return error.AxisNameEmpty;
        if (lane_axis) |lane| {
            if (std.mem.eql(u8, lane, entry.axis)) return error.DuplicateAxis;
        }
        sorted[index] = entry;
    }
    const items = sorted[0..coords.len];
    std.mem.sort(AxisCoord, items, {}, AxisCoord.lessThan);
    for (items, 0..) |entry, index| {
        if (index > 0 and std.mem.eql(u8, items[index - 1].axis, entry.axis)) {
            return error.DuplicateAxis;
        }
    }

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);
    try out.appendSlice(allocator, target_prefix);
    try out.appendSlice(allocator, distribution.name());
    if (lane_axis) |lane| {
        var len_buf: [32]u8 = undefined;
        const header = std.fmt.bufPrint(&len_buf, ";lane={d}:", .{lane.len}) catch unreachable;
        try out.appendSlice(allocator, header);
        try out.appendSlice(allocator, lane);
    }
    for (items) |entry| {
        var len_buf: [32]u8 = undefined;
        const header = std.fmt.bufPrint(&len_buf, ";coord={d}:", .{entry.axis.len}) catch unreachable;
        try out.appendSlice(allocator, header);
        try out.appendSlice(allocator, entry.axis);
        var val_buf: [32]u8 = undefined;
        const val = std.fmt.bufPrint(&val_buf, "={d}", .{entry.offset}) catch unreachable;
        try out.appendSlice(allocator, val);
    }
    return out.toOwnedSlice(allocator);
}

pub fn parseTarget(target: []const u8) TargetError!ParsedTarget {
    if (!isPhiloxTarget(target)) return error.InvalidPhiloxTarget;
    var rest = target[target_prefix.len..];
    const dist_end = std.mem.indexOfScalar(u8, rest, ';') orelse rest.len;
    const dist = Distribution.parse(rest[0..dist_end]) orelse return error.InvalidPhiloxTarget;
    rest = rest[dist_end..];

    var result = ParsedTarget{ .distribution = dist };
    while (rest.len > 0) {
        if (std.mem.startsWith(u8, rest, ";lane=")) {
            if (dist != .bits4 or result.lane_axis != null or result.coord_count != 0) {
                return error.InvalidPhiloxTarget;
            }
            rest = rest[";lane=".len..];
            const colon = std.mem.indexOfScalar(u8, rest, ':') orelse return error.InvalidPhiloxTarget;
            const len = std.fmt.parseInt(usize, rest[0..colon], 10) catch return error.InvalidPhiloxTarget;
            if (len == 0) return error.AxisNameEmpty;
            rest = rest[colon + 1 ..];
            if (rest.len < len) return error.InvalidPhiloxTarget;
            result.lane_axis = rest[0..len];
            rest = rest[len..];
            continue;
        }
        if (std.mem.startsWith(u8, rest, ";coord=")) {
            if (result.coord_count >= max_axis_coords) return error.TooManyAxes;
            rest = rest[";coord=".len..];
            const colon = std.mem.indexOfScalar(u8, rest, ':') orelse return error.InvalidPhiloxTarget;
            const len = std.fmt.parseInt(usize, rest[0..colon], 10) catch return error.InvalidPhiloxTarget;
            if (len == 0) return error.AxisNameEmpty;
            rest = rest[colon + 1 ..];
            if (rest.len < len + 2 or rest[len] != '=') return error.InvalidPhiloxTarget;
            const axis = rest[0..len];
            if (result.lane_axis) |lane| {
                if (std.mem.eql(u8, lane, axis)) return error.DuplicateAxis;
            }
            if (result.coord_count > 0) {
                const prev = result.coords[result.coord_count - 1].axis;
                switch (std.mem.order(u8, prev, axis)) {
                    .lt => {},
                    .eq => return error.DuplicateAxis,
                    .gt => return error.InvalidPhiloxTarget,
                }
            }
            rest = rest[len + 1 ..];
            const next_semi = std.mem.indexOfScalar(u8, rest, ';') orelse rest.len;
            const offset = std.fmt.parseInt(u64, rest[0..next_semi], 10) catch return error.InvalidPhiloxTarget;
            result.coords[result.coord_count] = .{ .axis = axis, .offset = offset };
            result.coord_count += 1;
            rest = rest[next_semi..];
            continue;
        }
        return error.InvalidPhiloxTarget;
    }

    if (dist == .bits4 and result.lane_axis == null) return error.InvalidPhiloxTarget;
    return result;
}
