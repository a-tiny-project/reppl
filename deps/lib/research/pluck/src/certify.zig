const std = @import("std");
const pretty = @import("pretty");
const bdd = @import("bdd/root.zig");
const limits_owner = @import("limits.zig");

const Allocator = std.mem.Allocator;
const Bdd = bdd.Bdd;
const Manager = bdd.Manager;

pub const schema = "reppl.certificate/v3";
pub const Limits = limits_owner.Certify;

pub const Order = enum { strict, reverse, creation, topo, min_fill, auto };
pub const Capacity = enum {
    certify_nodes_max,
    certify_claims_max,
    certify_operations_max,
    certify_variables_max,
    certify_ite_calls_max,
};

pub const CapacityOverflow = struct {
    capacity: Capacity,
    limit: usize,
    used: usize,
    requested: usize,
    used_bytes: usize,
    requested_bytes: usize,
};

pub const Outcome = union(enum) {
    success,
    overflow: CapacityOverflow,
};

const Request = struct {
    variables: u32,
    operations: []const [4]u32,
    root: u32,
    order: ?Order = null,
    capacity: RequestCapacity = .{},
};

const RequestCapacity = struct {
    nodes: ?usize = null,
    claims: ?usize = null,
    ite_calls: ?usize = null,

    fn over(self: RequestCapacity, caller: Limits) Limits {
        var limits = caller;
        if (self.nodes) |nodes| limits.nodes_max = nodes;
        if (self.claims) |claims| limits.claims_max = claims;
        if (self.ite_calls) |ite_calls| limits.ite_calls_max = ite_calls;
        return limits;
    }
};

const Statement = struct {
    condition: u32,
    when_true: u32,
    when_false: u32,
    result: u32,
};

const ClaimFrame = struct {
    statement: Statement,
    stage: enum { enter, low_done, high_done } = .enter,
    key: u32 = 0,
    low: Statement = undefined,
    high: Statement = undefined,
};

const ExpandFrame = struct {
    reference: Bdd,
    exit: bool = false,
};

const Work = struct {
    allocator: Allocator,
    limits: Limits,
    overflow: ?CapacityOverflow = null,
    nodes: std.ArrayList([3]u32) = .empty,
    claims: std.ArrayList([8]u32) = .empty,
    claim_memo: std.AutoHashMapUnmanaged(Statement, u32) = .{},
    expanded: []?u32 = &.{},
    expand_stack: std.ArrayList(ExpandFrame) = .empty,
    claim_stack: std.ArrayList(ClaimFrame) = .empty,
    order: []u32 = &.{},
    position: []u32 = &.{},

    fn failCapacity(self: *Work, capacity: Capacity, limit: usize, used: usize, requested: usize, bytes_per_item: usize) error{CapacityExceeded} {
        self.overflow = .{
            .capacity = capacity,
            .limit = limit,
            .used = used,
            .requested = requested,
            .used_bytes = used *| bytes_per_item,
            .requested_bytes = requested *| bytes_per_item,
        };
        return error.CapacityExceeded;
    }

    fn appendNode(self: *Work, item: [3]u32) !u32 {
        const used = self.nodes.items.len;
        if (used >= self.limits.nodes_max) return self.failCapacity(.certify_nodes_max, self.limits.nodes_max, used, 1, @sizeOf([3]u32));
        try self.nodes.append(self.allocator, item);
        return @intCast(used + 2);
    }

    fn appendClaim(self: *Work, claim: [8]u32, statement: Statement) !u32 {
        const used = self.claims.items.len;
        if (used >= self.limits.claims_max) return self.failCapacity(.certify_claims_max, self.limits.claims_max, used, 1, @sizeOf([8]u32));
        try self.claims.append(self.allocator, claim);
        try self.claim_memo.put(self.allocator, statement, @intCast(used));
        return @intCast(used);
    }

    fn pushExpand(self: *Work, frame: ExpandFrame) !void {
        const used = self.expand_stack.items.len;
        const limit = self.limits.nodes_max *| 2;
        if (used >= limit) return self.failCapacity(.certify_nodes_max, limit, used, 1, @sizeOf(ExpandFrame));
        try self.expand_stack.append(self.allocator, frame);
    }

    fn pushClaim(self: *Work, statement: Statement) !void {
        const used = self.claim_stack.items.len;
        if (used >= self.limits.claims_max) return self.failCapacity(.certify_claims_max, self.limits.claims_max, used, 1, @sizeOf(ClaimFrame));
        try self.claim_stack.append(self.allocator, .{ .statement = statement });
    }

    fn memoIndex(reference: Bdd) usize {
        return @as(usize, reference.index) * 2 + @intFromBool(reference.complement);
    }

    fn expandedRef(self: *const Work, reference: Bdd) u32 {
        if (reference.isFalse()) return 0;
        if (reference.isTrue()) return 1;
        return self.expanded[memoIndex(reference)].?;
    }

    fn expand(self: *Work, manager: *const Manager, root: Bdd) !u32 {
        if (root.isConst()) return if (root.isTrue()) 1 else 0;
        try self.pushExpand(.{ .reference = root });
        while (self.expand_stack.items.len > 0) {
            const frame = self.expand_stack.pop().?;
            const reference = frame.reference;
            if (reference.isConst() or self.expanded[memoIndex(reference)] != null) continue;
            const source_node = manager.nodes.items[reference.index];
            const low = if (reference.complement) source_node.low.neg() else source_node.low;
            const high = if (reference.complement) source_node.high.neg() else source_node.high;
            if (!frame.exit) {
                try self.pushExpand(.{ .reference = reference, .exit = true });
                if (!high.isConst() and self.expanded[memoIndex(high)] == null) try self.pushExpand(.{ .reference = high });
                if (!low.isConst() and self.expanded[memoIndex(low)] == null) try self.pushExpand(.{ .reference = low });
            } else {
                const result = try self.appendNode(.{ source_node.var_label, self.expandedRef(low), self.expandedRef(high) });
                self.expanded[memoIndex(reference)] = result;
            }
        }
        return self.expandedRef(root);
    }

    fn node(self: *const Work, reference: u32) ?[3]u32 {
        if (reference < 2) return null;
        return self.nodes.items[reference - 2];
    }

    fn cofactor(self: *const Work, reference: u32, key: u32, branch: bool) u32 {
        const current = self.node(reference) orelse return reference;
        if (current[0] != key) return reference;
        return current[if (branch) 2 else 1];
    }

    fn cofactorStatement(self: *const Work, statement: Statement, key: u32, branch: bool) Statement {
        return .{
            .condition = self.cofactor(statement.condition, key, branch),
            .when_true = self.cofactor(statement.when_true, key, branch),
            .when_false = self.cofactor(statement.when_false, key, branch),
            .result = self.cofactor(statement.result, key, branch),
        };
    }

    fn terminal(statement: Statement) bool {
        return (statement.condition == 0 and statement.result == statement.when_false) or
            (statement.condition == 1 and statement.result == statement.when_true) or
            (statement.when_true == statement.when_false and statement.result == statement.when_true) or
            (statement.result == statement.condition and
                (statement.when_true == 1 or statement.when_true == statement.condition) and
                (statement.when_false == 0 or statement.when_false == statement.condition));
    }

    fn topLabel(self: *const Work, statement: Statement) ?u32 {
        const refs = [_]u32{ statement.condition, statement.when_true, statement.when_false, statement.result };
        var position = self.order.len;
        var key: ?u32 = null;
        for (refs) |reference| {
            const candidate = self.node(reference) orelse continue;
            const candidate_position = self.position[candidate[0]];
            if (candidate_position < position) {
                position = candidate_position;
                key = candidate[0];
            }
        }
        return key;
    }

    fn prove(self: *Work, statement: Statement) !u32 {
        if (self.claim_memo.get(statement)) |previous| return previous;
        try self.pushClaim(statement);
        while (self.claim_stack.items.len > 0) {
            const index = self.claim_stack.items.len - 1;
            const frame = self.claim_stack.items[index];
            if (self.claim_memo.get(frame.statement) != null) {
                _ = self.claim_stack.pop();
                continue;
            }
            if (terminal(frame.statement)) {
                const s = frame.statement;
                _ = try self.appendClaim(.{ s.condition, s.when_true, s.when_false, s.result, 0, 0, 0, 0 }, s);
                _ = self.claim_stack.pop();
                continue;
            }
            switch (frame.stage) {
                .enter => {
                    const key = self.topLabel(frame.statement) orelse return error.CertificationFailed;
                    const low = self.cofactorStatement(frame.statement, key, false);
                    const high = self.cofactorStatement(frame.statement, key, true);
                    self.claim_stack.items[index].key = key;
                    self.claim_stack.items[index].low = low;
                    self.claim_stack.items[index].high = high;
                    self.claim_stack.items[index].stage = .low_done;
                    if (self.claim_memo.get(low) == null) try self.pushClaim(low);
                },
                .low_done => {
                    self.claim_stack.items[index].stage = .high_done;
                    if (self.claim_memo.get(frame.high) == null) try self.pushClaim(frame.high);
                },
                .high_done => {
                    const low_claim = self.claim_memo.get(frame.low) orelse return error.CertificationFailed;
                    const high_claim = self.claim_memo.get(frame.high) orelse return error.CertificationFailed;
                    const s = frame.statement;
                    _ = try self.appendClaim(.{ s.condition, s.when_true, s.when_false, s.result, 1, frame.key, low_claim, high_claim }, s);
                    _ = self.claim_stack.pop();
                },
            }
        }
        return self.claim_memo.get(statement) orelse error.CertificationFailed;
    }
};

fn validate(request: Request) !void {
    if (request.root >= request.operations.len) return error.InvalidRequest;
    for (request.operations, 0..) |operation, index| {
        switch (operation[0]) {
            0, 1 => if (operation[1] != 0 or operation[2] != 0 or operation[3] != 0) return error.InvalidRequest,
            2 => if (operation[1] >= request.variables or operation[2] != 0 or operation[3] != 0) return error.InvalidRequest,
            3 => if (operation[1] >= index or operation[2] >= index or operation[3] >= index) return error.InvalidRequest,
            else => return error.InvalidRequest,
        }
    }
}

fn fillPositions(allocator: Allocator, request: Request, mode: Order, positions: []u32) !void {
    const count = positions.len;
    if (mode == .reverse) {
        for (positions, 0..) |*position, label| position.* = @intCast(count - label - 1);
        return;
    }
    if (mode != .creation and mode != .topo) {
        for (positions, 0..) |*position, label| position.* = @intCast(label);
        return;
    }
    const seen = try allocator.alloc(bool, count);
    @memset(seen, false);
    var next: u32 = 0;
    for (request.operations) |operation| {
        if (operation[0] == 2 and !seen[operation[1]]) {
            seen[operation[1]] = true;
            positions[operation[1]] = next;
            next += 1;
        }
    }
    for (seen, 0..) |present, label| {
        if (!present) {
            positions[label] = next;
            next += 1;
        }
    }
}

fn writeCertificate(writer: *std.Io.Writer, work: *const Work, roots: []const u32, steps: []const u32) !void {
    var stream = pretty.json.Writer.init(writer, .minified);
    const object = try stream.object();
    try object.field("schema", schema);
    const order = try object.array("order");
    for (work.order) |label| try order.element(label);
    try order.end();
    const nodes = try object.array("nodes");
    for (work.nodes.items) |node| try nodes.element(node);
    try nodes.end();
    const roots_json = try object.array("roots");
    for (roots) |root| try roots_json.element(root);
    try roots_json.end();
    const claims = try object.array("claims");
    for (work.claims.items) |claim| try claims.element(claim);
    try claims.end();
    const steps_json = try object.array("steps");
    for (steps) |step| try steps_json.element(step);
    try steps_json.end();
    try object.endLine();
}

pub fn compile(allocator: Allocator, input: []const u8, mode: Order, caller_limits: Limits, writer: *std.Io.Writer) !Outcome {
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    var parsed = try std.json.parseFromSlice(Request, arena.allocator(), input, .{ .allocate = .alloc_always });
    defer parsed.deinit();
    const request = parsed.value;
    try validate(request);
    const limits = request.capacity.over(caller_limits);
    if (request.operations.len > limits.operations_max) return .{ .overflow = .{
        .capacity = .certify_operations_max,
        .limit = limits.operations_max,
        .used = 0,
        .requested = request.operations.len,
        .used_bytes = 0,
        .requested_bytes = request.operations.len *| @sizeOf([4]u32),
    } };
    if (request.variables > limits.variables_max) return .{ .overflow = .{
        .capacity = .certify_variables_max,
        .limit = limits.variables_max,
        .used = 0,
        .requested = request.variables,
        .used_bytes = 0,
        .requested_bytes = @as(usize, request.variables) *| @sizeOf(Bdd),
    } };
    if (limits.nodes_max > std.math.maxInt(u32) - 2 or limits.claims_max > std.math.maxInt(u32)) return error.InvalidLimits;
    const order = request.order orelse mode;
    if (order != .auto) return compileOrdered(allocator, request, order, limits, writer, null);
    return compileEither(allocator, request, limits, writer);
}

const first_ite_budget: usize = 4096;

const Attempt = struct {
    text: std.Io.Writer.Allocating,
    outcome: Outcome,
    size: usize = 0,

    fn run(allocator: Allocator, request: Request, order: Order, limits: Limits) !Attempt {
        var attempt = Attempt{ .text = std.Io.Writer.Allocating.init(allocator), .outcome = .success };
        errdefer attempt.text.deinit();
        attempt.outcome = try compileOrdered(allocator, request, order, limits, &attempt.text.writer, &attempt.size);
        return attempt;
    }

    fn settled(self: *const Attempt) bool {
        return switch (self.outcome) {
            .success => true,
            .overflow => |overflow| overflow.capacity != .certify_ite_calls_max,
        };
    }
};

fn compileEither(allocator: Allocator, request: Request, limits: Limits, writer: *std.Io.Writer) !Outcome {
    var budget: usize = @min(limits.ite_calls_max, first_ite_budget);
    var reverse: ?Attempt = null;
    defer if (reverse) |*attempt| attempt.text.deinit();
    var strict: ?Attempt = null;
    defer if (strict) |*attempt| attempt.text.deinit();
    while (true) {
        var bounded = limits;
        bounded.ite_calls_max = budget;
        if (reverse == null or !reverse.?.settled()) {
            if (reverse) |*attempt| attempt.text.deinit();
            reverse = null;
            reverse = try Attempt.run(allocator, request, .reverse, bounded);
        }
        if (strict == null or !strict.?.settled()) {
            if (strict) |*attempt| attempt.text.deinit();
            strict = null;
            strict = try Attempt.run(allocator, request, .strict, bounded);
        }
        const reverse_done = reverse.?.outcome == .success;
        const strict_done = strict.?.outcome == .success;
        if (reverse_done or strict_done) {
            const chosen = if (strict_done and (!reverse_done or strict.?.size < reverse.?.size)) &strict.? else &reverse.?;
            try writer.writeAll(chosen.text.written());
            return .success;
        }
        if (budget >= limits.ite_calls_max or (reverse.?.settled() and strict.?.settled())) return strict.?.outcome;
        budget = @min(limits.ite_calls_max, budget *| 4);
    }
}

fn compileOrdered(allocator: Allocator, request: Request, order: Order, limits: Limits, writer: *std.Io.Writer, size: ?*usize) !Outcome {
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const scratch = arena.allocator();

    var work = Work{ .allocator = scratch, .limits = limits };
    var manager = try Manager.init(scratch);
    const positions = try scratch.alloc(u32, request.variables);
    try fillPositions(scratch, request, order, positions);
    const variables = try scratch.alloc(Bdd, request.variables);
    const fenwick_counts = try scratch.alloc(u32, @as(usize, request.variables) + 1);
    @memset(fenwick_counts, 0);
    for (positions, 0..) |position, label| {
        var insertion: u32 = 0;
        var prefix: usize = position;
        while (prefix > 0) : (prefix -= prefix & (~prefix +% 1)) insertion += fenwick_counts[prefix];
        variables[label] = try manager.newVarAtPosition(insertion, true);
        var rank_index: usize = @as(usize, position) + 1;
        while (rank_index < fenwick_counts.len) : (rank_index += rank_index & (~rank_index +% 1)) fenwick_counts[rank_index] += 1;
    }
    manager.startIteLimit(@intCast(limits.ite_calls_max));
    const source_roots = try scratch.alloc(Bdd, request.operations.len);
    for (request.operations, 0..) |operation, index| {
        source_roots[index] = switch (operation[0]) {
            0 => Bdd.FALSE,
            1 => Bdd.TRUE,
            2 => variables[operation[1]],
            3 => try manager.ite(source_roots[operation[1]], source_roots[operation[2]], source_roots[operation[3]]),
            else => unreachable,
        };
        if (manager.iteLimitExceeded()) {
            const used: usize = @intCast(manager.numRecursiveCalls());
            return .{ .overflow = .{
                .capacity = .certify_ite_calls_max,
                .limit = limits.ite_calls_max,
                .used = used,
                .requested = 1,
                .used_bytes = used *| @sizeOf(Bdd),
                .requested_bytes = @sizeOf(Bdd),
            } };
        }
        const calls = manager.numRecursiveCalls();
        if (calls > limits.ite_calls_max) return .{ .overflow = .{
            .capacity = .certify_ite_calls_max,
            .limit = limits.ite_calls_max,
            .used = @intCast(calls - 1),
            .requested = 1,
            .used_bytes = @as(usize, @intCast(calls - 1)) *| @sizeOf(Bdd),
            .requested_bytes = @sizeOf(Bdd),
        } };
    }
    work.order = try scratch.alloc(u32, request.variables);
    work.position = try scratch.alloc(u32, request.variables);
    for (work.position, 0..) |*position, label| {
        position.* = manager.getVarPosition(@intCast(label));
        work.order[position.*] = @intCast(label);
    }
    work.expanded = try scratch.alloc(?u32, manager.nodes.items.len * 2);
    @memset(work.expanded, null);
    const roots = try scratch.alloc(u32, request.operations.len);
    for (source_roots, 0..) |reference, index| {
        roots[index] = work.expand(&manager, reference) catch |err| switch (err) {
            error.CapacityExceeded => return .{ .overflow = work.overflow.? },
            else => return err,
        };
    }
    const steps = try scratch.alloc(u32, request.operations.len);
    @memset(steps, 0);
    for (request.operations, 0..) |operation, index| {
        if (operation[0] != 3) continue;
        const statement = Statement{ .condition = roots[operation[1]], .when_true = roots[operation[2]], .when_false = roots[operation[3]], .result = roots[index] };
        steps[index] = work.prove(statement) catch |err| switch (err) {
            error.CapacityExceeded => return .{ .overflow = work.overflow.? },
            else => return err,
        };
    }
    try writeCertificate(writer, &work, roots, steps);
    if (size) |measured| measured.* = work.nodes.items.len + work.claims.items.len;
    return .success;
}

const TestCertificate = struct {
    schema: []const u8,
    order: []const u32,
    nodes: []const [3]u32,
    roots: []const u32,
    claims: []const [8]u32,
    steps: []const u32,
};

fn testEval(nodes: []const [3]u32, start: u32, assignment: u64) bool {
    var reference = start;
    while (reference >= 2) {
        const current = nodes[reference - 2];
        const branch = ((assignment >> @intCast(current[0])) & 1) != 0;
        reference = current[if (branch) 2 else 1];
    }
    return reference == 1;
}

fn testCofactor(nodes: []const [3]u32, reference: u32, key: u32, branch: bool) u32 {
    if (reference < 2) return reference;
    const current = nodes[reference - 2];
    if (current[0] != key) return reference;
    return current[if (branch) 2 else 1];
}

fn testReplay(certificate: TestCertificate) !void {
    for (certificate.claims, 0..) |claim, index| {
        if (claim[4] == 0) {
            try std.testing.expect(claim[5] == 0 and claim[6] == 0 and claim[7] == 0);
            try std.testing.expect((claim[0] == 0 and claim[3] == claim[2]) or
                (claim[0] == 1 and claim[3] == claim[1]) or
                (claim[1] == claim[2] and claim[3] == claim[1]) or
                (claim[3] == claim[0] and (claim[1] == 1 or claim[1] == claim[0]) and (claim[2] == 0 or claim[2] == claim[0])));
        } else {
            try std.testing.expectEqual(@as(u32, 1), claim[4]);
            try std.testing.expect(claim[6] < index and claim[7] < index);
            const low = certificate.claims[claim[6]];
            const high = certificate.claims[claim[7]];
            for (0..4) |field| {
                try std.testing.expectEqual(testCofactor(certificate.nodes, claim[field], claim[5], false), low[field]);
                try std.testing.expectEqual(testCofactor(certificate.nodes, claim[field], claim[5], true), high[field]);
            }
        }
    }
}

fn chainRequest(allocator: Allocator, steps: usize, tail: []const u8) ![]u8 {
    var text = std.Io.Writer.Allocating.init(allocator);
    errdefer text.deinit();
    try text.writer.print("{{\"variables\":{d},\"operations\":[[0,0,0,0],[2,0,0,0]", .{2 * steps + 1});
    var state: usize = 1;
    var next: usize = 2;
    for (0..steps) |step| {
        try text.writer.print(",[2,{d},0,0],[2,{d},0,0],[3,{d},{d},{d}]", .{ 2 * step + 1, 2 * step + 2, state, next, next + 1 });
        state = next + 2;
        next += 3;
    }
    try text.writer.print("],\"root\":{d}{s}}}", .{ state, tail });
    return text.toOwnedSlice();
}

fn tableRequest(allocator: Allocator, rows: usize, tail: []const u8) ![]u8 {
    var text = std.Io.Writer.Allocating.init(allocator);
    errdefer text.deinit();
    const bits = std.math.log2_int_ceil(usize, rows);
    try text.writer.print("{{\"variables\":{d},\"operations\":[", .{bits + rows});
    for (0..bits + rows) |label| try text.writer.print("{s}[2,{d},0,0]", .{ if (label == 0) "" else ",", label });
    var level: std.ArrayList(usize) = .empty;
    defer level.deinit(allocator);
    for (0..rows) |row| try level.append(allocator, bits + row);
    var next: usize = bits + rows;
    var bit: usize = bits;
    while (bit > 0) {
        bit -= 1;
        var paired: usize = 0;
        var index: usize = 0;
        while (index < level.items.len) : (index += 2) {
            if (index + 1 == level.items.len) {
                level.items[paired] = level.items[index];
            } else {
                try text.writer.print(",[3,{d},{d},{d}]", .{ bit, level.items[index + 1], level.items[index] });
                level.items[paired] = next;
                next += 1;
            }
            paired += 1;
        }
        level.shrinkRetainingCapacity(paired);
    }
    try text.writer.print("],\"root\":{d}{s}}}", .{ level.items[0], tail });
    return text.toOwnedSlice();
}
