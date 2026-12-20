const std = @import("std");

pub const Counters = struct {
    word_work: usize = 0,
    checks: usize = 0,
    merges: usize = 0,
    sweeps: usize = 0,
};

pub const Graph = struct {
    allocator: std.mem.Allocator,
    size: usize,
    width: usize,
    reach: []u64,
    incoming: []u64,
    active: []u64,
    representative: []usize,
    counters: Counters = .{},
    work_limit: usize,
    rejected_work: usize = 0,

    pub fn bytes(size: usize) !usize {
        const width = try std.math.divCeil(usize, size, 64);
        const matrix = try std.math.mul(usize, try std.math.mul(usize, size, width), 16);
        return std.math.add(usize, matrix, try std.math.add(
            usize,
            try std.math.mul(usize, width, 8),
            try std.math.mul(usize, size, @sizeOf(usize)),
        ));
    }

    pub fn init(allocator: std.mem.Allocator, size: usize, work_limit: usize) !Graph {
        _ = try bytes(size);
        const width = try std.math.divCeil(usize, size, 64);
        const reach = try allocator.alloc(u64, size * width);
        errdefer allocator.free(reach);
        const incoming = try allocator.alloc(u64, size * width);
        errdefer allocator.free(incoming);
        const active = try allocator.alloc(u64, width);
        errdefer allocator.free(active);
        const representative = try allocator.alloc(usize, size);
        @memset(reach, 0);
        @memset(incoming, 0);
        @memset(active, 0);
        var graph = Graph{
            .allocator = allocator,
            .size = size,
            .width = width,
            .reach = reach,
            .incoming = incoming,
            .active = active,
            .representative = representative,
            .work_limit = work_limit,
        };
        for (0..size) |i| {
            representative[i] = i;
            graph.active[i / 64] |= bit(i);
            graph.edge(i, i);
        }
        return graph;
    }

    pub fn reset(self: *Graph, size: usize, work_limit: usize) void {
        const width = (size + 63) / 64;
        std.debug.assert(size * width <= self.reach.len and width <= self.active.len);
        self.size = size;
        self.width = width;
        self.work_limit = work_limit;
        self.counters = .{};
        @memset(self.reach[0 .. size * width], 0);
        @memset(self.incoming[0 .. size * width], 0);
        @memset(self.active[0..width], 0);
        for (0..size) |i| {
            self.representative[i] = i;
            self.active[i / 64] |= bit(i);
            self.edge(i, i);
        }
    }

    pub fn deinit(self: *Graph) void {
        self.allocator.free(self.reach);
        self.allocator.free(self.incoming);
        self.allocator.free(self.active);
        self.allocator.free(self.representative);
    }

    fn bit(index: usize) u64 {
        return @as(u64, 1) << @as(u6, @intCast(index % 64));
    }

    fn row(self: *const Graph, matrix: []u64, index: usize) []u64 {
        return matrix[index * self.width ..][0..self.width];
    }

    pub fn live(self: *const Graph, index: usize) bool {
        return self.active[index / 64] & bit(index) != 0;
    }

    pub fn edge(self: *Graph, from: usize, to: usize) void {
        self.row(self.reach, from)[to / 64] |= bit(to);
        self.row(self.incoming, to)[from / 64] |= bit(from);
    }

    pub fn reaches(self: *const Graph, from: usize, to: usize) bool {
        return self.row(self.reach, from)[to / 64] & bit(to) != 0;
    }

    fn charge(self: *Graph, count: usize) !void {
        if (count > self.work_limit - self.counters.word_work) {
            self.rejected_work = count;
            return error.PartitionWorkExhausted;
        }
        self.counters.word_work += count;
    }

    pub fn close(self: *Graph) !void {
        try self.charge(try std.math.mul(usize, self.size, self.size));
        var i = self.size;
        while (i > 0) {
            i -= 1;
            for (i + 1..self.size) |j| {
                if (!self.reaches(i, j)) continue;
                try self.charge(self.width);
                for (self.row(self.reach, i), self.row(self.reach, j)) |*left, right| {
                    left.* |= right;
                }
            }
        }
        try self.charge(try std.math.mul(usize, self.size, self.size));
        @memset(self.incoming[0 .. self.size * self.width], 0);
        for (0..self.size) |from| for (0..self.size) |to| {
            if (self.reaches(from, to)) self.row(self.incoming, to)[from / 64] |= bit(from);
        };
    }

    pub fn legal(self: *Graph, a: usize, b: usize) !bool {
        std.debug.assert(a != b and self.live(a) and self.live(b));
        self.counters.checks += 1;
        try self.charge(try std.math.mul(usize, self.width, 2));
        for (0..self.width) |word| {
            var mask = self.active[word];
            if (a / 64 == word) mask &= ~bit(a);
            if (b / 64 == word) mask &= ~bit(b);
            if (((self.row(self.reach, a)[word] & self.row(self.incoming, b)[word]) |
                (self.row(self.reach, b)[word] & self.row(self.incoming, a)[word])) & mask !=
                0) return false;
        }
        return true;
    }

    pub fn merge(self: *Graph, a: usize, b: usize) !void {
        std.debug.assert(a < b and self.live(a) and self.live(b));
        try self.charge(try std.math.mul(usize, 3 * self.size + 2, self.width));
        for (self.row(self.reach, a), self.row(self.reach, b)) |*left, right| left.* |= right;
        for (self.row(self.incoming, a), self.row(self.incoming, b)) |*left, right| left.* |= right;
        for (0..self.size) |i| {
            if (!self.live(i) or i == a or i == b) continue;
            if (self.row(self.incoming, a)[i / 64] & bit(i) != 0)
                for (self.row(self.reach, i), self.row(self.reach, a)) |*left, right| {
                    left.* |= right;
                };
            if (self.row(self.reach, a)[i / 64] & bit(i) != 0)
                for (self.row(self.incoming, i), self.row(self.incoming, a)) |*left, right| {
                    left.* |= right;
                };
        }
        self.active[b / 64] &= ~bit(b);
        for (self.representative[0..self.size]) |*rep| if (rep.* == b) {
            rep.* = a;
        };
        self.counters.merges += 1;
    }

    pub fn contract(self: *Graph, routes: []const ?u8) !void {
        std.debug.assert(routes.len == self.size);
        try self.charge(try std.math.mul(usize, self.size, self.size));
        for (routes, 0..) |route, member| {
            if (route == null) continue;
            for (0..member) |prior| {
                if (!self.live(prior) or routes[prior] != route) continue;
                if (!try self.legal(prior, member)) continue;
                try self.merge(prior, member);
                break;
            }
        }
        try self.maximize(routes);
    }

    pub fn maximize(self: *Graph, routes: []const ?u8) !void {
        for (0..self.size + 1) |_| {
            try self.charge(try std.math.mul(usize, self.size, self.size));
            self.counters.sweeps += 1;
            const before = self.counters.merges;
            for (routes, 0..) |route, a| {
                if (route == null or !self.live(a)) continue;
                for (a + 1..self.size) |b| {
                    if (!self.live(b) or routes[b] != route) continue;
                    if (try self.legal(a, b)) try self.merge(a, b);
                }
            }
            if (before == self.counters.merges) return;
        }
        unreachable;
    }

    pub fn order(self: *Graph, output: []usize, emitted: []bool, indegree: []usize) !usize {
        std.debug.assert(
            output.len >= self.size and emitted.len >= self.size and indegree.len >= self.size,
        );
        @memset(emitted[0..self.size], false);
        try self.charge(try std.math.mul(usize, self.size, self.size * 3));
        for (0..self.size) |i| {
            indegree[i] = 0;
            if (!self.live(i)) continue;
            for (0..self.size) |j| if (j != i and self.live(j) and self.reaches(j, i)) {
                indegree[i] += 1;
            };
        }
        var used: usize = 0;
        for (0..self.size) |_| {
            var selected: ?usize = null;
            for (0..self.size) |i| {
                if (self.live(i) and !emitted[i] and indegree[i] == 0) {
                    selected = i;
                    break;
                }
            }
            const next = selected orelse break;
            output[used] = next;
            used += 1;
            emitted[next] = true;
            for (0..self.size) |i| if (i != next and self.live(i) and !emitted[i] and
                self.reaches(next, i))
            {
                indegree[i] -= 1;
            };
        }
        for (0..self.size) |i| if (self.live(i) and !emitted[i]) return error.CyclicQuotient;
        return used;
    }
};
