const std = @import("std");
const radix = @import("data/radix.zig");
const runtime = @import("runtime.zig");

pub const Error = runtime.Error || radix.Error || std.mem.Allocator.Error || error{
    InvalidStreamPlan,
    InvalidTableIndex,
    InvalidStreamRange,
    StreamStageExhausted,
    StreamFailed,
    StreamInUse,
    StreamCapacityExceeded,
};

const Op = enum(u64) {
    call,
    lookup,
    lookup_default,
    edit,
    summary,
    select,
    gather,
    before,
    missing,
    range,
};

const Step = struct {
    op: Op,
    arg: u64,
    size: usize,
    input: usize,
    output: usize,
};

fn add(a: usize, b: usize) Error!usize {
    return std.math.add(usize, a, b) catch error.StreamCapacityExceeded;
}

fn mul(a: usize, b: usize) Error!usize {
    return std.math.mul(usize, a, b) catch error.StreamCapacityExceeded;
}

const Shape = struct {
    lanes: usize = 0,
    work: usize = 0,
    tables: usize = 0,
    gather: usize = 0,
    calls: usize = 0,

    fn parse(self: *Shape, ops: []Step, words: []const u64, handles: []const runtime.Handle, width: usize, readonly: bool) Error!usize {
        var size = width;
        self.lanes = @max(self.lanes, width);
        for (ops, 0..) |*step, i| {
            const spec = words[3 * i ..][0..3];
            if (spec[0] > @backingInt(Op.range)) return error.InvalidStreamPlan;
            const op: Op = @fromBackingInt(@intCast(spec[0]));
            const arg = spec[1];
            const n = std.math.cast(usize, spec[2]) orelse return error.InvalidStreamPlan;
            if (readonly and (op == .gather or op == .edit)) return error.InvalidStreamPlan;
            if (op != .call) {
                const table = std.math.cast(usize, arg) orelse return error.InvalidTableIndex;
                self.tables = @max(self.tables, try add(table, if (op == .gather) n else 1));
            }
            const next: usize = switch (op) {
                .call => blk: {
                    if (n > 1 or arg != self.calls or arg >= handles.len) return error.InvalidStreamPlan;
                    self.calls += 1;
                    const handle = handles[self.calls - 1];
                    if (try runtime.streamInput(handle) != size) return error.InvalidStreamPlan;
                    const info = try runtime.needs(handle);
                    const result = std.math.cast(usize, info.answer_lanes) orelse return error.StreamCapacityExceeded;
                    const work = std.math.cast(usize, info.workspace_bytes) orelse return error.StreamCapacityExceeded;
                    if (result < n or work % 8 != 0) return error.InvalidStreamPlan;
                    self.lanes = @max(self.lanes, result);
                    self.work = @max(self.work, work / 8);
                    break :blk result - n;
                },
                .lookup, .lookup_default => blk: {
                    if (n > size) return error.InvalidStreamPlan;
                    break :blk if (op == .lookup) try add(size, n) else size;
                },
                .range => blk: {
                    if (size == 0) return error.InvalidStreamPlan;
                    break :blk try add(size - 1, n);
                },
                .edit => blk: {
                    const edits = try mul(4, n);
                    if (edits > size) return error.InvalidStreamPlan;
                    break :blk size - edits;
                },
                .summary, .select, .before, .missing => blk: {
                    if (size < (if (op == .summary or op == .before) @as(usize, 1) else 2) or n > 64 or n % 4 != 0)
                        return error.InvalidStreamPlan;
                    break :blk if (op == .missing) size else try add(size, 1);
                },
                .gather => blk: {
                    if (n > size) return error.InvalidStreamPlan;
                    self.gather = @max(self.gather, n);
                    break :blk size - n;
                },
            };
            step.* = .{ .op = op, .arg = if (op == .call) handles[self.calls - 1] else arg, .size = n, .input = size, .output = next };
            size = next;
            self.lanes = @max(self.lanes, size);
        }
        return size;
    }
};

pub const Workspace = struct {
    allocator: std.mem.Allocator,
    busy: std.atomic.Value(bool) = .init(false),
    failed: bool = false,
    processed: u64 = 0,
    collections: u64 = 0,
    ops: []Step,
    boundary: usize,
    query_width: usize,
    state: []u64,
    chain: [4]u64,
    roots: []radix.Root,
    tmp: []radix.Root,
    arena: radix.Arena,
    scratch: []u64,
    work: []u64,
    registers: [2][]u64,

    pub fn init(allocator: std.mem.Allocator, handles: []const runtime.Handle, plan: []const u64, initial: []const u64, chain: [4]u64, capacity: usize) Error!Workspace {
        if (plan.len == 0 or (plan.len - 1) % 3 != 0 or plan[0] > (plan.len - 1) / 3 or
            capacity > std.math.maxInt(usize) / @sizeOf(u64)) return error.InvalidStreamPlan;
        const boundary: usize = @intCast(plan[0]);
        const ops = try allocator.alloc(Step, (plan.len - 1) / 3);
        errdefer allocator.free(ops);
        var shape: Shape = .{};
        const size = try shape.parse(ops[0..boundary], plan[1..], handles, try add(initial.len, 1), false);
        if (size != initial.len) return error.InvalidStreamPlan;
        const query_lanes = try shape.parse(ops[boundary..], plan[1 + 3 * boundary ..], handles, initial.len, true);
        if (shape.calls != handles.len) return error.InvalidStreamPlan;
        return allocate(allocator, ops, boundary, query_lanes, shape, initial, chain, capacity);
    }

    fn allocate(allocator: std.mem.Allocator, ops: []Step, boundary: usize, query_lanes: usize, shape: Shape, initial: []const u64, chain: [4]u64, capacity: usize) Error!Workspace {
        const roots = try allocator.alloc(radix.Root, shape.tables);
        errdefer allocator.free(roots);
        @memset(roots, .empty);
        const tmp = try allocator.alloc(radix.Root, shape.gather);
        errdefer allocator.free(tmp);
        const state = try allocator.dupe(u64, initial);
        errdefer allocator.free(state);
        const words = try allocator.alloc(u64, capacity);
        errdefer allocator.free(words);
        const scratch = try allocator.alloc(u64, radix.Arena.scratchWords(capacity));
        errdefer allocator.free(scratch);
        const work = try allocator.alloc(u64, shape.work);
        errdefer allocator.free(work);
        const first = try allocator.alloc(u64, shape.lanes);
        errdefer allocator.free(first);
        const second = try allocator.alloc(u64, shape.lanes);
        return .{
            .allocator = allocator,
            .ops = ops,
            .boundary = boundary,
            .query_width = query_lanes,
            .state = state,
            .chain = chain,
            .roots = roots,
            .tmp = tmp,
            .arena = .{ .words = words },
            .scratch = scratch,
            .work = work,
            .registers = .{ first, second },
        };
    }

    pub fn deinit(self: *Workspace) void {
        const allocator = self.allocator;
        allocator.free(self.ops);
        allocator.free(self.state);
        allocator.free(self.roots);
        allocator.free(self.tmp);
        allocator.free(self.arena.words);
        allocator.free(self.scratch);
        allocator.free(self.work);
        for (self.registers) |memory| allocator.free(memory);
        self.* = undefined;
    }

    pub fn acquire(self: *Workspace) Error!void {
        if (self.busy.cmpxchgStrong(false, true, .acquire, .monotonic) != null) return error.StreamInUse;
        if (self.failed) {
            self.release();
            return error.StreamFailed;
        }
    }

    pub fn release(self: *Workspace) void {
        self.busy.store(false, .release);
    }

    pub fn snapshot(self: *const Workspace) Error!Workspace {
        const ops = try self.allocator.dupe(Step, self.ops);
        errdefer self.allocator.free(ops);
        const shape: Shape = .{ .lanes = self.registers[0].len, .work = self.work.len, .tables = self.roots.len, .gather = self.tmp.len };
        var copy = try allocate(self.allocator, ops, self.boundary, self.query_width, shape, self.state, self.chain, self.arena.words.len);
        @memcpy(copy.roots, self.roots);
        @memcpy(copy.arena.words[0..self.arena.used], self.arena.words[0..self.arena.used]);
        copy.arena.used = self.arena.used;
        copy.arena.pinned = self.arena.pinned;
        copy.processed = self.processed;
        copy.collections = self.collections;
        return copy;
    }

    fn set(self: *Workspace, table: usize, key: u64, value: ?u64) Error!void {
        self.arena.set(&self.roots[table], key, value) catch |err| switch (err) {
            error.ArenaFull => {
                try self.arena.compact(self.roots, self.scratch);
                self.collections += 1;
                try self.arena.set(&self.roots[table], key, value);
            },
            else => return err,
        };
    }

    fn submap(self: *Workspace, table: usize, key: u64, suffix: usize) radix.Root {
        return if (suffix == 64) self.roots[table] else self.arena.prefix(self.roots[table], key, @intCast(suffix));
    }

    fn execute(self: *Workspace, ops: []const Step, chain: *[4]u64) Error![]const u64 {
        var current: u1 = 0;
        @memcpy(self.registers[0][0..self.state.len], self.state);
        for (ops) |step| {
            const lanes = self.registers[current];
            const n = step.size;
            const size = step.input;
            const arg: usize = @intCast(step.arg);
            switch (step.op) {
                .call => {
                    current ^= 1;
                    const answer = self.registers[current];
                    const written = try runtime.callChain(step.arg, lanes[0..size], answer, self.work, chain);
                    if (written != step.output + n) return error.InvalidStreamPlan;
                    if (n != 0) {
                        if (answer[0] != 1) return error.StreamStageExhausted;
                        std.mem.copyForwards(u64, answer[0..step.output], answer[1..written]);
                    }
                },
                .range => try self.arena.range(self.roots[arg], lanes[size - 1], lanes[size - 1 ..][0..n]),
                .lookup => {
                    var i = n;
                    while (i != 0) {
                        i -= 1;
                        const value = self.arena.get(self.roots[arg], lanes[size - n + i]);
                        lanes[size - n + i * 2 ..][0..2].* = .{ @intFromBool(value != null), value orelse 0 };
                    }
                },
                .lookup_default => {
                    for (lanes[size - n .. size]) |*lane| lane.* = self.arena.get(self.roots[arg], lane.*) orelse 0;
                },
                .edit => {
                    for (0..n) |i| {
                        const change = lanes[step.output + 4 * i ..][0..4];
                        if (change[0] == 0) continue;
                        if (change[0] != 1 or change[2] > 1) return error.InvalidStreamPlan;
                        try self.set(arg, change[1], if (change[2] == 1) change[3] else null);
                    }
                },
                .summary, .before => {
                    const key = lanes[size - 1];
                    const root = self.submap(arg, key, n);
                    const value = if (step.op == .summary) self.arena.summary(root) else self.arena.before(root, key);
                    lanes[size - 1 ..][0..2].* = .{ value.count, value.mass };
                },
                .missing => {
                    const key = self.arena.missing(self.roots[arg], lanes[size - 2], @intCast(n), lanes[size - 1]);
                    lanes[size - 2 ..][0..2].* = .{ @intFromBool(key != null), key orelse 0 };
                },
                .select => {
                    const entry = self.arena.select(self.submap(arg, lanes[size - 2], n), lanes[size - 1]);
                    lanes[size - 2 ..][0..3].* = if (entry) |e| .{ 1, e.key, e.value } else .{ 0, 0, 0 };
                },
                .gather => {
                    const roots = self.roots[arg..][0..n];
                    var changed = false;
                    for (lanes[step.output..size], 0..) |index, i| {
                        if (index >= n) return error.InvalidTableIndex;
                        self.tmp[i] = roots[@intCast(index)];
                        changed = changed or self.tmp[i] != roots[i];
                    }
                    if (changed) {
                        self.arena.fork();
                        @memcpy(roots, self.tmp[0..n]);
                    }
                },
            }
        }
        return self.registers[current];
    }

    pub fn query(self: *Workspace, output: []u64) Error!void {
        if (output.len != self.query_width) return error.InvalidStreamRange;
        var rng = self.chain;
        const answer = try self.execute(self.ops[self.boundary..], &rng);
        @memcpy(output, answer[0..output.len]);
    }

    pub fn feed(self: *Workspace, bytes: []const u8, skip: usize, output: []u64) Error!void {
        if (skip > bytes.len or output.len != try mul(bytes.len - skip, self.query_width) or
            bytes.len > std.math.maxInt(u64) - self.processed) return error.InvalidStreamRange;
        errdefer self.failed = true;
        var offset: usize = 0;
        for (bytes, 0..) |byte, i| {
            if (i >= skip) {
                try self.query(output[offset..][0..self.query_width]);
                offset += self.query_width;
            }
            self.registers[0][self.state.len] = byte;
            const result = try self.execute(self.ops[0..self.boundary], &self.chain);
            @memcpy(self.state, result[0..self.state.len]);
            self.processed += 1;
        }
    }
};
