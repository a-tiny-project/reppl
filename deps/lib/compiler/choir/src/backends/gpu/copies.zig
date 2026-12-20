const std = @import("std");

pub const Step = union(enum) {
    save: u32,
    move: u32,
    restore: struct { destination: u32, temporary: u32 },
};

pub fn schedule(allocator: std.mem.Allocator, reads: []const ?u32) error{OutOfMemory}![]Step {
    const steps = try allocator.alloc(Step, reads.len * 2);
    errdefer allocator.free(steps);
    const readers = try allocator.alloc(u32, reads.len);
    defer allocator.free(readers);
    const saved = try allocator.alloc(?u32, reads.len);
    defer allocator.free(saved);
    const pending = try allocator.alloc(bool, reads.len);
    defer allocator.free(pending);
    @memset(readers, 0);
    @memset(saved, null);
    var remaining: usize = 0;
    for (reads, pending, 0..) |read, *is_pending, position| {
        is_pending.* = read == null or read.? != position;
        if (!is_pending.*) continue;
        remaining += 1;
        if (read) |destination| readers[destination] += 1;
    }
    var count: usize = 0;
    var temporaries: u32 = 0;
    while (remaining != 0) {
        var progressed = false;
        for (pending, readers, 0..) |*is_pending, reader_count, position| {
            if (!is_pending.* or reader_count != 0) continue;
            const read = reads[position];
            steps[count] = if (read != null and saved[read.?] != null)
                .{ .restore = .{ .destination = @intCast(position), .temporary = saved[read.?].? } }
            else
                .{ .move = @intCast(position) };
            count += 1;
            is_pending.* = false;
            remaining -= 1;
            if (read) |destination| {
                if (saved[destination] == null) readers[destination] -= 1;
            }
            progressed = true;
        }
        if (progressed) continue;
        const first = std.mem.indexOfScalar(bool, pending, true).?;
        steps[count] = .{ .save = @intCast(first) };
        count += 1;
        saved[first] = temporaries;
        temporaries += 1;
        readers[first] = 0;
    }
    return allocator.realloc(steps, count);
}

pub fn assign(
    comptime Value: type,
    allocator: std.mem.Allocator,
    sink: anytype,
    destinations: []const Value,
    sources: []const Value,
) !void {
    std.debug.assert(destinations.len == sources.len);
    const reads = try allocator.alloc(?u32, sources.len);
    defer allocator.free(reads);
    for (sources, reads) |source, *read| {
        read.* = null;
        for (destinations, 0..) |destination, index| {
            if (sink.same(source, destination)) read.* = @intCast(index);
        }
    }
    const steps = try schedule(allocator, reads);
    defer allocator.free(steps);
    var temporaries: std.ArrayListUnmanaged(Value) = .empty;
    defer {
        if (comptime std.meta.hasMethod(@TypeOf(sink), "release")) {
            for (temporaries.items) |temporary| sink.release(temporary);
        }
        temporaries.deinit(allocator);
    }
    for (steps) |step| switch (step) {
        .save => |destination| {
            try temporaries.ensureUnusedCapacity(allocator, 1);
            temporaries.appendAssumeCapacity(try sink.saved(destinations[destination]));
        },
        .move => |position| try sink.copy(destinations[position], sources[position]),
        .restore => |restore| try sink.copy(
            destinations[restore.destination],
            temporaries.items[restore.temporary],
        ),
    };
}

const Machine = struct {
    memory: [12]u32,
    next_temporary: u32,
    temporaries_used: u32 = 0,
    released: [12]bool = @splat(false),

    pub fn same(_: *Machine, a: u32, b: u32) bool {
        return a == b;
    }

    pub fn saved(self: *Machine, value: u32) !u32 {
        const temporary = self.next_temporary;
        self.next_temporary += 1;
        self.temporaries_used += 1;
        self.memory[temporary] = self.memory[value];
        return temporary;
    }

    pub fn release(self: *Machine, temporary: u32) void {
        std.debug.assert(!self.released[temporary]);
        self.released[temporary] = true;
    }

    pub fn copy(self: *Machine, to: u32, from: u32) !void {
        self.memory[to] = self.memory[from];
    }
};

fn scheduled(reads: []const ?u32, expected: []const Step) !void {
    const steps = try schedule(std.testing.allocator, reads);
    defer std.testing.allocator.free(steps);
    try std.testing.expectEqualSlices(Step, expected, steps);
}
