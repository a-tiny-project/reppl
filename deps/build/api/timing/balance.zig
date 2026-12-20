const std = @import("std");

pub const header = "tiny-timing-weights-v1";
pub const default_weight_us: u64 = 1_000;
pub const outlier_threshold_us: u64 = 50_000;
pub const max_tests: usize = 16 * 1024;
pub const max_shards: usize = 32;
pub const max_name_bytes: usize = 1024;
pub const max_table_bytes: usize = max_tests * (max_name_bytes + 22) + 64;

pub const Table = struct {
    shard_us: u64 = 0,
    names: []const []const u8 = &.{},
    micros: []const u64 = &.{},

    pub fn find(self: *const Table, name: []const u8) ?u64 {
        std.debug.assert(self.names.len == self.micros.len);
        std.debug.assert(self.names.len <= max_tests);
        var low: usize = 0;
        var high: usize = self.names.len;
        while (low < high) {
            const middle = low + (high - low) / 2;
            switch (std.mem.order(u8, self.names[middle], name)) {
                .eq => return self.micros[middle],
                .lt => low = middle + 1,
                .gt => high = middle,
            }
        }
        std.debug.assert(low == high);
        return null;
    }

    pub fn fallback(self: *const Table) u64 {
        std.debug.assert(self.names.len == self.micros.len);
        return default_weight_us;
    }

    pub fn weight(self: *const Table, name: []const u8) u64 {
        return self.find(name) orelse self.fallback();
    }
};

pub const ParseError = error{
    MissingHeader,
    InvalidHeader,
    InvalidRow,
    NameTooLong,
    Unsorted,
    TooManyRows,
};

pub fn parse(
    text: []const u8,
    names_storage: [][]const u8,
    micros_storage: []u64,
) ParseError!Table {
    std.debug.assert(names_storage.len == micros_storage.len);
    std.debug.assert(names_storage.len <= max_tests);
    var lines = std.mem.splitScalar(u8, text, '\n');
    const first = lines.next().?;
    if (first.len == 0) return error.MissingHeader;
    const first_tab = std.mem.indexOfScalar(u8, first, '\t') orelse return error.InvalidHeader;
    if (!std.mem.eql(u8, first[0..first_tab], header)) return error.InvalidHeader;
    const shard_us = std.fmt.parseUnsigned(u64, first[first_tab + 1 ..], 10) catch
        return error.InvalidHeader;
    var count: usize = 0;
    while (lines.next()) |line| {
        if (line.len == 0) {
            if (lines.peek() == null) break;
            return error.InvalidRow;
        }
        const tab = std.mem.lastIndexOfScalar(u8, line, '\t') orelse return error.InvalidRow;
        const name = line[0..tab];
        if (name.len == 0) return error.InvalidRow;
        if (name.len > max_name_bytes) return error.NameTooLong;
        const micros = std.fmt.parseUnsigned(u64, line[tab + 1 ..], 10) catch
            return error.InvalidRow;
        if (count == names_storage.len) return error.TooManyRows;
        if (count != 0 and std.mem.order(u8, names_storage[count - 1], name) != .lt)
            return error.Unsorted;
        std.debug.assert(count < names_storage.len);
        names_storage[count] = name;
        micros_storage[count] = micros;
        count += 1;
    }
    return .{
        .shard_us = shard_us,
        .names = names_storage[0..count],
        .micros = micros_storage[0..count],
    };
}

pub const Scratch = struct {
    order: []u32,
    weights: []u64,
};

const Heaviest = struct {
    names: []const []const u8,
    weights: []const u64,

    fn before(self: Heaviest, a: u32, b: u32) bool {
        std.debug.assert(a < self.weights.len);
        std.debug.assert(b < self.weights.len);
        if (self.weights[a] != self.weights[b]) return self.weights[a] > self.weights[b];
        return std.mem.order(u8, self.names[a], self.names[b]) == .lt;
    }
};

pub fn assign(
    table: *const Table,
    names: []const []const u8,
    count: usize,
    index: usize,
    scratch: Scratch,
    out: []u32,
) []const u32 {
    std.debug.assert(count > 0);
    std.debug.assert(count <= max_shards);
    std.debug.assert(index < count);
    std.debug.assert(names.len <= max_tests);
    std.debug.assert(scratch.order.len >= names.len);
    std.debug.assert(scratch.weights.len >= names.len);
    std.debug.assert(out.len >= names.len);
    const order = scratch.order[0..names.len];
    const weights = scratch.weights[0..names.len];
    for (names, order, weights, 0..) |name, *slot, *value, ordinal| {
        slot.* = @intCast(ordinal);
        value.* = table.weight(name);
    }
    std.sort.pdq(u32, order, Heaviest{ .names = names, .weights = weights }, Heaviest.before);
    var loads: [max_shards]u64 = @splat(0);
    var assigned: usize = 0;
    for (order) |ordinal| {
        var lightest: usize = 0;
        for (loads[1..count], 1..) |load, shard| {
            if (load < loads[lightest]) lightest = shard;
        }
        std.debug.assert(lightest < count);
        loads[lightest] +|= weights[ordinal];
        if (lightest != index) continue;
        out[assigned] = ordinal;
        assigned += 1;
    }
    std.debug.assert(assigned <= names.len);
    return out[0..assigned];
}

fn expectAssignment(
    table: *const Table,
    names: []const []const u8,
    count: usize,
    expected: []const []const u32,
) !void {
    var order: [16]u32 = undefined;
    var weights: [16]u64 = undefined;
    var out: [16]u32 = undefined;
    const scratch = Scratch{ .order = &order, .weights = &weights };
    for (expected, 0..) |shard, index| {
        const actual = assign(table, names, count, index, scratch, &out);
        try std.testing.expectEqualSlices(u32, shard, actual);
    }
}
