const std = @import("std");
const builtin = @import("builtin");
const fixed = @import("alloc_fixed");
const ir = @import("core");
const dialects = @import("dialects");
const schema = @import("schema");
const api = @import("root.zig");
const facts = ir.interfaces.effects;

fn isHostTensorLoad(op: *const ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, dialects.MemrefDialect.LoadTensorOp.operation_name);
}

fn isHostTensorStore(op: *const ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, dialects.MemrefDialect.StoreTensorOp.operation_name);
}

const Effect = @import("../root.zig").source.partition.Effect;
const Node = struct {
    op: *ir.Operation,
    revision: []usize,
    local: facts.Facts,
    folded: facts.Facts = .{},
    parent: ?u32,
    block: ?u32,
    end: u32 = 0,
    route: ?u8 = null,
    partition: ?u32 = null,
    atomic: bool = false,
};
const Block = struct { block: *ir.Block, parent: u32, ordinal: u32 };
const Index = struct {
    pointer: usize,
    ordinal: u32,
    fn less(_: void, a: Index, b: Index) bool {
        return a.pointer < b.pointer;
    }
    fn find(items: []const Index, pointer: anytype) ?u32 {
        const key = @intFromPtr(pointer);
        var lo: usize = 0;
        var hi = items.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (items[mid].pointer < key) lo = mid + 1 else hi = mid;
        }
        return if (lo < items.len and items[lo].pointer == key) items[lo].ordinal else null;
    }
};

pub const Capacity = struct {
    operations: usize = 0,
    blocks: usize = 0,
    operands: usize = 0,
    results: usize = 0,
    arguments: usize = 0,
    regions: usize = 0,
    revision_words: usize = 0,
    fact_records: usize = 0,
    fact_bytes: usize = 0,
    fold_records: usize = 0,
    max_members: usize = 0,
    max_depth: usize = 0,
    bytes: usize = 0,
    cut_records: usize = 0,
    census_scratch_bytes: usize = 0,
    census_work: usize = 0,

    pub fn ownedBytes(self: Capacity) !usize {
        return std.math.add(usize, self.bytes, @sizeOf(State));
    }

    fn add(self: *Capacity, comptime T: type, count: usize) !void {
        self.bytes = try std.math.add(usize, self.bytes, @alignOf(T) - 1);
        self.bytes = try std.math.add(
            usize,
            self.bytes,
            try std.math.mul(usize, @sizeOf(T), count),
        );
    }

    pub fn derive(
        allocator: std.mem.Allocator,
        source: *ir.Operation,
        request: api.Request,
        diagnostic: *?api.Refusal,
    ) !Capacity {
        var scan = Census{
            .allocator = allocator,
            .root = source,
            .limits = request.limits,
            .diagnostic = diagnostic,
        };
        scan.work.limit = request.limits.work;
        _ = source.walk(.{ .order = .pre_order }, &scan, Census.visit) catch |err| {
            if (err == error.PartitionWorkExhausted) return workRefusal(diagnostic, scan.work);
            return err;
        };
        var result = scan.capacity;
        result.census_work = scan.work.used;
        result.cut_records = try std.math.add(usize, result.operands, result.results);
        result.fold_records = try std.math.mul(
            usize,
            result.fact_records + result.operations + result.regions,
            result.max_depth + 1,
        );
        try result.add(Node, result.operations);
        try result.add(Block, result.blocks);
        try result.add(Index, result.operations);
        try result.add(Index, result.blocks);
        try result.add(usize, result.revision_words);
        try result.add(facts.Fact, result.fact_records);
        try result.add(facts.Fact, result.fold_records);
        try result.add(u8, result.fact_bytes);
        try result.add(
            u8,
            try std.math.mul(
                usize,
                result.operations,
                @alignOf(usize) + 2 * @alignOf(facts.Fact) - 3,
            ),
        );
        try result.add(api.Route, request.routes.len);
        for (request.routes) |route| {
            try result.add(u8, route.pipeline.name.len + route.product_stage.len);
        }
        try result.add(api.ValueKey, request.entry_values.len);
        try result.add(api.Partition, result.operations);
        try result.add(api.Order, result.operations);
        try result.add(api.Cut, result.cut_records);
        try result.add(u64, try std.math.mul(
            usize,
            result.cut_records,
            2 * @import("../root.zig").source.boundary.max_rank,
        ));
        result.bytes = try std.math.add(
            usize,
            result.bytes,
            try api.graph.Graph.bytes(result.max_members),
        );
        try result.add(u8, 4 * (@alignOf(usize) - 1));
        try result.add(u32, result.max_members);
        try result.add(?u8, result.max_members);
        try result.add(usize, result.max_members);
        try result.add(usize, result.max_members);
        try result.add(bool, result.max_members);
        try budget(diagnostic, .FactsLimit, request.limits.facts, @max(
            result.fact_records,
            result.fold_records,
        ));
        try budget(
            diagnostic,
            .SnapshotLimit,
            request.limits.snapshot_bytes,
            try result.ownedBytes(),
        );
        try budget(
            diagnostic,
            .GraphLimit,
            request.limits.graph_bytes,
            try api.graph.Graph.bytes(result.max_members),
        );
        try budget(diagnostic, .CutLimit, request.limits.cuts, result.cut_records);
        return result;
    }
};

fn budget(diagnostic: *?api.Refusal, code: api.Refusal.Code, limit: usize, requested: usize) !void {
    if (requested <= limit) return;
    diagnostic.* = .{ .code = code, .limit = limit, .used = 0, .requested = requested };
    return error.PartitionRefused;
}

fn declarationWork(records: usize) !usize {
    return std.math.add(
        usize,
        try std.math.mul(usize, records, 4),
        (try std.math.mul(usize, records, records + 1)) / 2,
    );
}

fn workRefusal(diagnostic: *?api.Refusal, work: ir.revision.Work) error{PartitionRefused} {
    diagnostic.* = .{
        .code = .PartitionWorkExhausted,
        .limit = work.limit,
        .used = work.used,
        .requested = work.rejected,
    };
    return error.PartitionRefused;
}

pub const PhaseWork = struct {
    census: usize = 0,
    construction: usize = 0,
    grouping: usize = 0,
    crossings: usize = 0,
    validation: usize = 0,
    total: usize = 0,
};

const Census = struct {
    allocator: std.mem.Allocator,
    root: *ir.Operation,
    limits: api.Limits,
    diagnostic: *?api.Refusal,
    capacity: Capacity = .{},
    work: ir.revision.Work = .{},
    fn visit(self: *Census, op: *ir.Operation) !ir.WalkResult {
        try self.work.charge(1);
        var depth: usize = 0;
        var parent = op;
        while (parent != self.root) {
            try budget(self.diagnostic, .CensusLimit, self.limits.depth, depth + 1);
            try self.work.charge(1);
            parent = parent.getParentOp() orelse return error.CensusLimit;
            depth += 1;
        }
        try budget(
            self.diagnostic,
            .CensusLimit,
            self.limits.operations,
            self.capacity.operations + 1,
        );
        self.capacity.operations += 1;
        self.capacity.max_depth = @max(self.capacity.max_depth, depth);
        self.capacity.operands = try std.math.add(
            usize,
            self.capacity.operands,
            op.getNumOperands(),
        );
        self.capacity.results = try std.math.add(usize, self.capacity.results, op.getNumResults());
        var location_failure: ?ir.revision.Exhaustion = null;
        const words = ir.revision.countBounded(
            op,
            self.limits.revision,
            &self.work,
            &location_failure,
        ) catch |err| {
            if (location_failure) |failure| {
                self.diagnostic.* = .{
                    .code = .SnapshotLimit,
                    .location = op.location,
                    .limit = failure.limit,
                    .used = failure.used,
                    .requested = failure.requested,
                };
                return error.PartitionRefused;
            }
            if (err == error.SnapshotUnsupported) {
                self.diagnostic.* = .{ .code = .SnapshotUnsupported, .location = op.location };
                return error.PartitionRefused;
            }
            return err;
        };
        self.capacity.revision_words = try std.math.add(usize, self.capacity.revision_words, words);
        const count = if (op.getInterface(facts.EffectOpInterface)) |vtable|
            vtable.capacity.count(
                op.getNumOperands(),
                op.getNumResults(),
                op.getNumRegions(),
            ) orelse {
                self.diagnostic.* = .{
                    .code = .FactsLimit,
                    .limit = self.limits.facts,
                    .requested = std.math.maxInt(usize),
                    .location = op.location,
                };
                return error.PartitionRefused;
            }
        else
            0;
        try budget(self.diagnostic, .FactsLimit, self.limits.facts, count);
        const bytes = try std.math.mul(usize, count, @sizeOf(facts.Fact));
        try budget(self.diagnostic, .SnapshotLimit, self.limits.snapshot_bytes, bytes);
        self.capacity.census_scratch_bytes = @max(self.capacity.census_scratch_bytes, bytes);
        try self.work.charge(try declarationWork(count));
        const storage = try self.allocator.alloc(facts.Fact, count);
        defer self.allocator.free(storage);
        const collected = api.declarations.collectBounded(op, storage, &self.work) catch |err| {
            if (err == error.FactsExhausted) {
                self.diagnostic.* = .{
                    .code = .FactsLimit,
                    .limit = count,
                    .used = count,
                    .requested = 1,
                    .location = op.location,
                };
                return error.PartitionRefused;
            }
            return err;
        };
        const declaration = facts.Declaration{ .storage = storage, .facts = collected };
        if (declaration.exhausted) {
            self.diagnostic.* = .{
                .code = .FactsLimit,
                .limit = count,
                .used = count,
                .requested = 1,
            };
            return error.PartitionRefused;
        }
        self.capacity.fact_records = try std.math.add(
            usize,
            self.capacity.fact_records,
            declaration.storage.len,
        );
        for (declaration.facts.records) |fact| {
            const bytes_in_fact = try api.declarations.textBytes(facts.Fact, fact);
            try self.work.charge(bytes_in_fact);
            self.capacity.fact_bytes = try std.math.add(
                usize,
                self.capacity.fact_bytes,
                bytes_in_fact,
            );
        }
        self.capacity.regions = try std.math.add(usize, self.capacity.regions, op.getNumRegions());
        for (op.regions.items) |*region| {
            var blocks = region.getBlocks();
            while (blocks.next()) |block| {
                try self.work.charge(block.arguments.items.len + 1);
                self.capacity.blocks += 1;
                self.capacity.arguments = try std.math.add(
                    usize,
                    self.capacity.arguments,
                    block.arguments.items.len,
                );
                var members: usize = 0;
                var ops = block.getOperations();
                while (ops.next() != null) {
                    try self.work.charge(1);
                    members += 1;
                }
                self.capacity.max_members = @max(self.capacity.max_members, members);
            }
        }
        return .advance;
    }
};

const max_transported_formals = 64;

const State = struct {
    references: usize = 1,
    allocator: std.mem.Allocator,
    buffer: []u8,
    fixed: fixed.FixedBuffer,
    capacity: Capacity,
    source: *ir.Operation,
    context: *ir.Context,
    release_epoch: u64,
    creation_boundary: u31,
    request: api.Request,
    source_routes: []const api.Route,
    diagnostic: *?api.Refusal,
    nodes: []Node,
    blocks: []Block,
    op_index: []Index,
    block_index: []Index,
    partitions: []api.Partition,
    partition_count: usize = 0,
    cuts: []api.Cut,
    cut_count: usize = 0,
    order: []api.Order,
    order_count: usize = 0,
    graph: api.graph.Graph,
    members: []u32,
    routes: []?u8,
    ordered: []usize,
    indegree: []usize,
    emitted: []bool,
    work: ir.revision.Work,
    phases: PhaseWork = .{},
    graph_counters: api.graph.Counters = .{},

    fn fail(
        self: *State,
        code: api.Refusal.Code,
        op: ?u32,
        route: ?u8,
        reason: ?[]const u8,
    ) error{PartitionRefused} {
        self.diagnostic.* = .{ .code = code, .operation = op, .route = route, .reason = reason };
        if (op) |key| {
            self.diagnostic.*.?.location = self.nodes[key].op.location;
            self.diagnostic.*.?.operation_name = self.nodes[key].op.name.name;
        }
        if (route) |id| for (self.source_routes) |candidate| {
            if (candidate.pipeline.eql(self.request.routes[id].pipeline)) {
                self.diagnostic.*.?.route_identity = candidate.pipeline;
                break;
            }
        };
        return error.PartitionRefused;
    }
    fn charge(self: *State, count: usize) !void {
        self.work.charge(count) catch return workRefusal(self.diagnostic, self.work);
    }

    fn chargePhase(self: *State, count: usize) !void {
        const used = self.work.used + self.graph.counters.word_work;
        if (count > self.work.limit - used) {
            self.diagnostic.* = .{
                .code = .PartitionWorkExhausted,
                .limit = self.work.limit,
                .used = used,
                .requested = count,
            };
            return error.PartitionRefused;
        }
        self.work.used += count;
        self.graph.work_limit = self.work.limit - self.work.used;
    }

    fn opKey(self: *const State, op: *ir.Operation) u32 {
        return Index.find(self.op_index, op).?;
    }
    fn blockKey(self: *const State, block: *ir.Block) u32 {
        return Index.find(self.block_index, block).?;
    }
    fn valueKey(self: *const State, value: *ir.Value) api.ValueKey {
        return switch (value.kind) {
            .op_result => |info| .{
                .owner = self.opKey(@ptrCast(@alignCast(info.owner))),
                .index = info.result_number,
                .kind = .result,
            },
            .block_argument => |info| .{
                .owner = self.blockKey(@ptrCast(@alignCast(info.owner))),
                .index = info.arg_number,
                .kind = .argument,
            },
        };
    }

    fn initialize(self: *State) !void {
        const allocator = self.fixed.allocator();
        const n = self.capacity.operations + self.capacity.blocks + self.request.routes.len;
        try self.charge(try std.math.add(
            usize,
            self.capacity.fact_bytes,
            try std.math.mul(usize, n, 16 * (@as(usize, std.math.log2_int(usize, @max(n, 1))) + 1)),
        ));
        const Collect = struct {
            state: *State,
            node: usize = 0,
            block: usize = 0,
            fn visit(collect: *@This(), op: *ir.Operation) !ir.WalkResult {
                const state = collect.state;
                const scratch = state.fixed.allocator();
                var failure: ?ir.revision.Exhaustion = null;
                const words = try scratch.alloc(usize, try ir.revision.countBounded(
                    op,
                    state.request.limits.revision,
                    &state.work,
                    &failure,
                ));
                try ir.revision.writeBounded(op, words, state.request.limits.revision, &state.work);
                const capacity = if (op.getInterface(facts.EffectOpInterface)) |vtable|
                    vtable.capacity.count(
                        op.getNumOperands(),
                        op.getNumResults(),
                        op.getNumRegions(),
                    ).?
                else
                    0;
                const records = try scratch.alloc(facts.Fact, capacity);
                try state.charge(try declarationWork(capacity));
                const local = try api.declarations.collectBounded(op, records, &state.work);
                for (records[0..local.records.len]) |*fact| {
                    fact.* = try api.declarations.owned(facts.Fact, scratch, fact.*);
                }
                state.nodes[collect.node] = .{ .op = op, .revision = words, .local = .{
                    .complete = local.complete,
                    .records = records[0..local.records.len],
                }, .parent = null, .block = null };
                state.op_index[collect.node] = .{
                    .pointer = @intFromPtr(op),
                    .ordinal = @intCast(collect.node),
                };
                for (op.regions.items) |*region| {
                    var blocks = region.getBlocks();
                    while (blocks.next()) |block| {
                        state.blocks[collect.block] = .{
                            .block = block,
                            .parent = @intCast(collect.node),
                            .ordinal = @intCast(collect.block),
                        };
                        state.block_index[collect.block] = .{
                            .pointer = @intFromPtr(block),
                            .ordinal = @intCast(collect.block),
                        };
                        collect.block += 1;
                    }
                }
                collect.node += 1;
                return .advance;
            }
        };
        var collect = Collect{ .state = self };
        _ = try self.source.walk(.{ .order = .pre_order }, &collect, Collect.visit);
        std.debug.assert(collect.node == self.nodes.len and collect.block == self.blocks.len);
        std.mem.sortUnstable(Index, self.op_index, {}, Index.less);
        std.mem.sortUnstable(Index, self.block_index, {}, Index.less);
        for (self.nodes, 0..) |*node, key| {
            if (node.op != self.source) node.parent = self.opKey(node.op.getParentOp().?);
            if (node.op.getBlock()) |block| node.block = Index.find(self.block_index, block);
            node.end = @intCast(key + 1);
        }
        var key = self.nodes.len;
        while (key > 0) {
            key -= 1;
            const node = &self.nodes[key];
            if (node.parent) |parent| {
                self.nodes[parent].end = @max(self.nodes[parent].end, node.end);
            }
        }
        var route_bytes: usize = 0;
        for (self.request.routes) |route| {
            route_bytes = try std.math.add(
                usize,
                route_bytes,
                route.pipeline.name.len + route.product_stage.len,
            );
        }
        try self.charge(try std.math.mul(usize, route_bytes, self.request.routes.len + 3));
        const routes = try allocator.dupe(api.Route, self.request.routes);
        for (routes) |*route| {
            try schema.validate(route.pipeline);
            route.pipeline.name = try allocator.dupe(u8, route.pipeline.name);
            route.product_stage = try allocator.dupe(u8, route.product_stage);
        }
        std.mem.sortUnstable(api.Route, routes, {}, struct {
            fn less(_: void, a: api.Route, b: api.Route) bool {
                const order = std.mem.order(u8, a.pipeline.name, b.pipeline.name);
                return if (order == .eq) a.pipeline.version < b.pipeline.version else order == .lt;
            }
        }.less);
        self.request.routes = routes;
        self.request.entry_values = try allocator.dupe(api.ValueKey, self.request.entry_values);
    }

    fn classify(self: *State) !void {
        var hosts: usize = 0;
        for (self.request.routes, 0..) |route, i| {
            if (route.kind == .host) hosts += 1;
            if (i > 0 and route.pipeline.eql(self.request.routes[i - 1].pipeline)) {
                return self.fail(.DuplicateRoute, null, @intCast(i), null);
            }
        }
        if (hosts != 1) return self.fail(.HostRouteCount, null, null, null);
        var has_entry = false;
        for (self.nodes, 0..) |*node, index| {
            if (node.parent) |parent| if (self.nodes[parent].atomic) {
                node.atomic = true;
                node.route = self.nodes[parent].route;
                continue;
            };
            if (node.op.hasInterface(ir.interfaces.FunctionOpInterface)) {
                const function = node.op.interface(ir.interfaces.FunctionOpInterface).?;
                has_entry = has_entry or
                    (function.call(.hasBody, .{}) and
                        ir.SymbolTable.getSymbolVisibility(node.op) == .public);
                continue;
            }
            if (index == 0) continue;
            var chosen: ?u8 = null;
            for (self.request.routes, 0..) |route, route_index| {
                try self.charge(1);
                if (!try route.matches(node.op, &self.work)) continue;
                if (chosen != null) {
                    return self.fail(.AmbiguousRoute, @intCast(index), @intCast(route_index), null);
                }
                chosen = @intCast(route_index);
            }
            node.route = chosen orelse return self.fail(
                .Unpartitionable,
                @intCast(index),
                null,
                null,
            );
            const route = self.request.routes[node.route.?];
            if (route.kind == .array and node.op.hasInterface(ir.interfaces.CallOpInterface))
                return self.fail(
                    .RegionNotCompilable,
                    @intCast(index),
                    node.route,
                    "top-level calls belong to the host route",
                );
            if (route.kind == .array and node.op.hasTrait("is_terminator")) return self.fail(
                .RegionNotCompilable,
                @intCast(index),
                node.route,
                "terminator selected as an array member",
            );
            const end = if (route.kind == .array) node.end else index + 1;
            for (self.nodes[index..end], index..) |nested, nested_key| {
                try self.charge(1);
                if (try route.admit(nested.op, &self.work)) |reason| return self.fail(
                    .RegionNotCompilable,
                    @intCast(nested_key),
                    node.route,
                    reason,
                );
            }
            node.atomic = route.kind == .array;
        }
        if (!has_entry) return self.fail(.NoEntry, null, null, null);
        for (self.nodes, 0..) |node, key| {
            if (node.op.interface(ir.interfaces.FunctionOpInterface)) |function| {
                const entry = function.call(.hasBody, .{}) and
                    ir.SymbolTable.getSymbolVisibility(node.op) == .public;
                if (!entry) {
                    inline for (.{ true, false }) |argument| {
                        const count = if (argument)
                            function.call(.getArgumentCount, .{})
                        else
                            function.call(.getResultCount, .{});
                        for (0..count) |index| {
                            try self.charge(64);
                            const ty = (if (argument)
                                function.call(.getArgumentType, .{index})
                            else
                                function.call(.getResultType, .{index})) orelse
                                return self.fail(
                                    .Unpartitionable,
                                    @intCast(key),
                                    null,
                                    "missing function signature type",
                                );
                            if (try opaqueValue(self.request.routes, ty, &self.work))
                                return self.fail(
                                    .OpaqueValueInCall,
                                    @intCast(key),
                                    null,
                                    "non-entry opaque signature",
                                );
                        }
                    }
                }
            }
            const call = node.op.interface(ir.interfaces.CallOpInterface) orelse continue;
            for (node.op.operands.items) |operand| if (try opaqueValue(
                self.request.routes,
                operand.value.type,
                &self.work,
            ))
                return self.fail(.OpaqueValueInCall, @intCast(key), node.route, null);
            for (node.op.results.items) |value| if (try opaqueValue(
                self.request.routes,
                value.type,
                &self.work,
            ))
                return self.fail(.OpaqueValueInCall, @intCast(key), node.route, null);
            if (call.call(.getCalleeValue, .{}) != null) {
                return self.fail(.UnresolvedCallTarget, @intCast(key), node.route, null);
            }
            const symbol = call.call(.getCalleeSymbol, .{}) orelse return self.fail(
                .UnresolvedCallTarget,
                @intCast(key),
                node.route,
                null,
            );
            const target = try ir.SymbolTable.lookupNearestSymbolFromBounded(
                node.op,
                symbol,
                &self.work,
            ) orelse
                return self.fail(.UnresolvedCallTarget, @intCast(key), node.route, null);
            _ = Index.find(self.op_index, target) orelse return self.fail(
                .UnresolvedCallTarget,
                @intCast(key),
                node.route,
                null,
            );
            const function = target.interface(ir.interfaces.FunctionOpInterface) orelse
                return self.fail(.UnresolvedCallTarget, @intCast(key), node.route, null);
            if (!function.call(.hasBody, .{})) {
                if (!self.request.allow_external_host_calls or node.partition != null) {
                    return self.fail(.UnresolvedCallTarget, @intCast(key), node.route, null);
                }
            }
        }
    }

    fn fold(self: *State) !void {
        try self.charge(
            try std.math.mul(usize, self.capacity.fold_records + self.capacity.operations, 4),
        );
        var key = self.nodes.len;
        while (key > 0) {
            key -= 1;
            const node = &self.nodes[key];
            var capacity = node.local.records.len + node.op.getNumRegions();
            for (node.op.regions.items) |*region| {
                var blocks = region.getBlocks();
                while (blocks.next()) |block| {
                    var ops = block.getOperations();
                    while (ops.next()) |op| capacity = try std.math.add(
                        usize,
                        capacity,
                        self.nodes[self.opKey(op)].folded.records.len + 1,
                    );
                }
            }
            const storage = try self.fixed.allocator().alloc(facts.Fact, capacity);
            var used: usize = 0;
            var complete = node.local.complete;
            for (node.local.records) |fact| {
                if (fact != .region and fact != .binding) {
                    storage[used] = fact;
                    used += 1;
                }
            }
            for (node.op.regions.items, 0..) |*region, region_index| {
                var mode: facts.Execution = .unknown;
                var may_diverge = true;
                for (node.local.records) |fact| if (fact == .region and
                    fact.region.index == region_index)
                {
                    mode = fact.region.execution;
                    may_diverge = fact.region.may_diverge;
                };
                if (mode == .latent) continue;
                if (mode == .unknown) complete = false;
                if (mode == .repeated or may_diverge) {
                    storage[used] = .{ .event = .{ .kind = .diverge } };
                    used += 1;
                }
                var blocks = region.getBlocks();
                while (blocks.next()) |block| {
                    var ops = block.getOperations();
                    while (ops.next()) |op| {
                        const child = self.nodes[self.opKey(op)].folded;
                        complete = complete and child.complete;
                        for (child.records) |fact| {
                            storage[used] = conservative(fact);
                            used += 1;
                        }
                    }
                }
            }
            node.folded = .{ .records = storage[0..used], .complete = complete };
        }
    }

    fn ownerInBlock(self: *const State, op: *ir.Operation, block: u32) ?u32 {
        var key = Index.find(self.op_index, op) orelse return null;
        for (0..self.request.limits.depth + 1) |_| {
            const node = self.nodes[key];
            if (node.block == block) return key;
            key = node.parent orelse return null;
        }
        return null;
    }

    fn group(self: *State) !void {
        for (self.blocks) |block| {
            const parent = self.nodes[block.parent];
            if (block.parent == 0 or parent.atomic) continue;
            var count: usize = 0;
            var ops = block.block.getOperations();
            while (ops.next()) |op| {
                const key = self.opKey(op);
                self.members[count] = key;
                const route = self.nodes[key].route orelse
                    return self.fail(.Unpartitionable, key, null, null);
                self.routes[count] = if (self.request.routes[route].kind == .array) route else null;
                count += 1;
            }
            try self.charge(2 * count * ((count + 63) / 64) + 2 * count);
            self.graph.reset(count, self.work.limit - self.work.used);
            for (self.members[0..count], 0..) |key, i| {
                for (self.nodes[key..self.nodes[key].end]) |nested| {
                    for (nested.op.operands.items) |operand| {
                        try self.chargePhase(count + self.request.limits.depth + 1);
                        const raw = operand.value.getDefiningOp() orelse continue;
                        const producer: *ir.Operation = @ptrCast(@alignCast(raw));
                        const owner = self.ownerInBlock(producer, block.ordinal) orelse continue;
                        for (self.members[0..count], 0..) |candidate, j| if (candidate == owner and
                            j != i)
                        {
                            if (j > i) return error.NonForwardDependency;
                            self.graph.edge(j, i);
                        };
                    }
                }
            }
            try self.graph.close();
            for (self.members[0..count], 0..) |a, i| for (i + 1..count) |j| {
                const b = self.members[j];
                try self.chargePhase(try std.math.mul(
                    usize,
                    self.nodes[a].folded.records.len + 1,
                    self.nodes[b].folded.records.len + 1,
                ));
                const corrupt = if (builtin.is_test) self.request.corrupt_fold else false;
                const empty = facts.Facts{ .complete = true };
                if (!facts.reorder(if (corrupt) empty else self.nodes[a].folded, if (corrupt) empty else self.nodes[b].folded, .{
                    .no_dependencies = !self.graph.reaches(i, j),
                    .concurrency_exclusive = self.request.concurrency_exclusive,
                })) self.graph.edge(i, j);
            };
            try self.graph.close();
            try self.graph.contract(self.routes[0..count]);
            const ordered = try self.graph.order(self.ordered, self.emitted, self.indegree);
            for (self.members[0..count], 0..) |key, i| {
                if (self.routes[i] == null or !self.graph.live(i)) continue;
                const id: u32 = @intCast(self.partition_count);
                self.partitions[id] = .{
                    .route = self.routes[i].?,
                    .block = block.ordinal,
                    .first = key,
                };
                self.partition_count += 1;
                for (self.members[0..count], 0..) |member, j| if (self.graph.representative[j] ==
                    i)
                {
                    for (self.nodes[member..self.nodes[member].end]) |*nested| {
                        nested.partition = id;
                    }
                };
            }
            for (self.ordered[0..ordered]) |i| {
                const key = self.members[i];
                self.order[self.order_count] = .{
                    .block = block.ordinal,
                    .operation = key,
                    .partition = self.nodes[key].partition,
                };
                self.order_count += 1;
            }
            try self.charge(self.graph.counters.word_work);
            self.graph_counters.word_work += self.graph.counters.word_work;
            self.graph_counters.checks += self.graph.counters.checks;
            self.graph_counters.merges += self.graph.counters.merges;
            self.graph_counters.sweeps += self.graph.counters.sweeps;
        }
    }

    fn crossing(self: *State, value: *ir.Value, partition: u32, dimensions: *api.Dimensions) !@import("../root.zig").View {
        const route_id = self.partitions[partition].route;
        const route = self.request.routes[route_id];
        const description = try route.view(value.type, &self.work, dimensions);
        const key = self.valueKey(value);
        switch (description) {
            .reference => return self.fail(.ReferenceCrossesPartition, null, route_id, null),
            .handle => return self.fail(.HandleCrossesPartition, null, route_id, null),
            .none => return self.fail(.BoundaryTypeNotViewed, null, route_id, null),
            .value => |view| {
                if (view.dimensions.len > @import("../root.zig").source.boundary.max_rank or
                    (view.byte_strides != null and view.byte_strides.?.len != view.dimensions.len))
                    return self.fail(.BoundaryTypeNotViewed, null, route_id, "invalid view shape");
                var host: ?api.Route = null;
                for (self.request.routes) |candidate| if (candidate.kind == .host) {
                    host = candidate;
                };
                var other_dimensions: api.Dimensions = undefined;
                const other = try host.?.view(value.type, &self.work, &other_dimensions);
                if (other == .value and !view.eql(other.value)) {
                    return self.fail(.BoundaryViewMismatch, null, route_id, null);
                }
                if (other == .reference or other == .handle) {
                    return self.fail(.BoundaryViewMismatch, null, route_id, null);
                }
                if (key.kind == .result) {
                    const definition = self.nodes[key.owner];
                    if (definition.partition) |producer| {
                        const producer_route = self.request.routes[self.partitions[producer].route];
                        var producer_dimensions: api.Dimensions = undefined;
                        const producer_view = try producer_route.view(value.type, &self.work, &producer_dimensions);
                        if (producer_view != .value or !view.eql(producer_view.value)) {
                            return self.fail(.BoundaryViewMismatch, key.owner, route_id, null);
                        }
                    } else if (other != .value and
                        (definition.op.getNumRegions() != 0 or
                            definition.op.hasInterface(ir.interfaces.CallOpInterface)))
                    {
                        return self.fail(if (definition.op.getNumRegions() != 0)
                            .OpaqueValueInControl
                        else
                            .OpaqueValueInCall, key.owner, route_id, null);
                    }
                }
                if (key.kind == .argument) {
                    const block = self.blocks[key.owner];
                    const owner = self.nodes[block.parent].op;
                    var entry = false;
                    if (owner.interface(ir.interfaces.FunctionOpInterface)) |function| {
                        entry = function.call(.getEntryBlock, .{}) == block.block and
                            ir.SymbolTable.getSymbolVisibility(owner) == .public;
                    }
                    if (entry) {
                        var found = false;
                        for (self.request.entry_values) |premise| if (std.meta.eql(key, premise)) {
                            found = true;
                        };
                        if (!found) return self.fail(.ValueEvidenceMissing, null, route_id, null);
                    } else if (try self.isPrivateFormal(value, route_id)) {
                        if (other != .value) {
                            return self.fail(.OpaqueValueInCall, null, route_id, null);
                        }
                    } else {
                        if (other != .value) {
                            return self.fail(.OpaqueValueInControl, null, route_id, null);
                        }
                        if (!route.value_law) return self.fail(
                            .ValueEvidenceMissing,
                            null,
                            route_id,
                            "incoming control sources not established",
                        );
                    }
                }
                const origin = (try self.resolve(value)) orelse return self.fail(
                    .ValueEvidenceMissing,
                    null,
                    route_id,
                    "incoming value sources not established",
                );
                if (try self.isPrivateFormal(origin, route_id)) {
                    try self.formalEvidence(origin, route_id, view);
                } else {
                    try self.evidence(origin, try self.originLaw(origin, route_id, view));
                }
                return view;
            },
        }
    }

    fn isPrivateFormal(self: *State, value: *ir.Value, route_id: u8) !bool {
        if (value.kind != .block_argument) return false;
        const block = self.blocks[self.valueKey(value).owner];
        const owner = self.nodes[block.parent].op;
        const function = owner.interface(ir.interfaces.FunctionOpInterface) orelse return false;
        if (function.call(.getEntryBlock, .{}) != block.block) {
            return self.fail(.ValueEvidenceMissing, block.parent, route_id, null);
        }
        return ir.SymbolTable.getSymbolVisibility(owner) != .public;
    }

    fn originLaw(self: *State, origin: *ir.Value, route_id: u8, view: anytype) !bool {
        const route = self.request.routes[route_id];
        const key = self.valueKey(origin);
        if (key.kind == .argument) {
            const block = self.blocks[key.owner];
            const owner = self.nodes[block.parent].op;
            const function = owner.interface(ir.interfaces.FunctionOpInterface) orelse
                return self.fail(.ValueEvidenceMissing, block.parent, route_id, null);
            if (function.call(.getEntryBlock, .{}) != block.block or
                ir.SymbolTable.getSymbolVisibility(owner) != .public)
                return self.fail(.ValueEvidenceMissing, block.parent, route_id, null);
            for (self.request.entry_values) |premise| {
                if (std.meta.eql(key, premise)) return route.value_law;
            }
            return self.fail(.ValueEvidenceMissing, block.parent, route_id, null);
        }
        const producer_route = self.nodes[key.owner].route orelse return false;
        if (isHostTensorLoad(self.nodes[key.owner].op)) return route.value_law;
        const owner_route = self.request.routes[producer_route];
        var owner_dimensions: api.Dimensions = undefined;
        const owner_view = try owner_route.view(origin.type, &self.work, &owner_dimensions);
        return owner_route.value_law and owner_view == .value and view.eql(owner_view.value);
    }

    fn formalEvidence(self: *State, formal: *ir.Value, route_id: u8, view: anytype) !void {
        const route = self.request.routes[route_id];
        var formals: [max_transported_formals]*ir.Value = undefined;
        formals[0] = formal;
        var count: usize = 1;
        var next: usize = 0;
        var law = route.value_law;
        var grounded = false;
        while (next < count) : (next += 1) {
            const key = self.valueKey(formals[next]);
            const owner_key = self.blocks[key.owner].parent;
            const owner = self.nodes[owner_key].op;
            for (self.nodes) |node| {
                try self.charge(1);
                const call = node.op.interface(ir.interfaces.CallOpInterface) orelse continue;
                const symbol = call.call(.getCalleeSymbol, .{}) orelse continue;
                const target = try ir.SymbolTable.lookupNearestSymbolFromBounded(
                    node.op,
                    symbol,
                    &self.work,
                );
                if (target != owner) continue;
                const actuals = call.call(.getArgumentValues, .{});
                if (key.index >= actuals.len) {
                    return self.fail(.ValueEvidenceMissing, owner_key, route_id, null);
                }
                const actual = actuals[key.index];
                var actual_dimensions: api.Dimensions = undefined;
                const actual_view = try route.view(actual.type, &self.work, &actual_dimensions);
                if (actual_view != .value or !view.eql(actual_view.value)) {
                    return self.fail(.BoundaryViewMismatch, owner_key, route_id, null);
                }
                const origin = (try self.resolve(actual)) orelse return self.fail(
                    .ValueEvidenceMissing,
                    owner_key,
                    route_id,
                    "incoming call sources not established",
                );
                if (try self.isPrivateFormal(origin, route_id)) {
                    for (formals[0..count]) |seen| {
                        if (seen == origin) break;
                    } else {
                        if (count == formals.len) return self.fail(
                            .ValueEvidenceMissing,
                            owner_key,
                            route_id,
                            "too many private formals to transport",
                        );
                        formals[count] = origin;
                        count += 1;
                    }
                } else {
                    const origin_law = try self.originLaw(origin, route_id, view);
                    try self.evidence(origin, origin_law);
                    law = law and origin_law;
                    grounded = true;
                }
            }
        }
        if (!grounded) {
            return self.fail(.ValueEvidenceMissing, null, route_id, "formal has no grounded call");
        }
        for (formals[0..count]) |transported| try self.evidence(transported, law);
    }

    fn resolve(self: *State, original: *ir.Value) !?*ir.Value {
        var value = original;
        for (0..self.request.limits.depth + 1) |_| {
            try self.charge(2 + @as(usize, std.math.log2_int(usize, @max(self.nodes.len, 1))));
            if (value.kind == .op_result) return value;
            const key = self.valueKey(value);
            const block = self.blocks[key.owner];
            const owner = self.nodes[block.parent];
            if (owner.op.hasInterface(ir.interfaces.FunctionOpInterface)) return value;
            var source: ?*ir.Value = null;
            try self.charge(owner.local.records.len);
            for (owner.local.records) |fact| {
                if (fact != .binding or fact.binding.argument != key.index) continue;
                const region = &owner.op.regions.items[fact.binding.region];
                if (region != block.block.getParentRegion() or
                    region.getEntryBlock() != block.block)
                {
                    continue;
                }
                source = switch (fact.binding.source) {
                    .operand => |index| owner.op.getOperand(@intCast(index)),
                    .result => |index| owner.op.getResult(@intCast(index)),
                    else => null,
                };
            }
            value = source orelse return null;
        }
        return null;
    }

    fn evidence(self: *State, value: *ir.Value, law: bool) !void {
        const key = self.valueKey(value);
        if (key.kind == .result) {
            const definition = self.nodes[key.owner];
            const local = definition.local;
            if (!law and definition.op.getNumRegions() != 0) return self.fail(
                .ValueEvidenceMissing,
                key.owner,
                null,
                "control result sources not established",
            );
            var positive = false;
            for (local.records) |fact| if (fact == .result and fact.result.index == key.index) {
                if (fact.result.alias != null) return self.fail(if (law)
                    .RouteValueLawBroken
                else
                    .AliasBearingCrossing, key.owner, null, null);
                if (fact.result.fresh_identity or fact.result.ownership == .borrowed or
                    fact.result.ownership == .owned or
                    fact.result.ownership == .transferred)
                    return self.fail(if (law)
                        .RouteValueLawBroken
                    else
                        .ResourceBearingCrossing, key.owner, null, null);
                positive = fact.result.ownership == .none;
            };
            if (!law and (!local.complete or !positive)) {
                return self.fail(.ValueEvidenceMissing, key.owner, null, null);
            }
        }
        for (self.nodes, 0..) |node, node_key| {
            try self.charge(
                try std.math.mul(usize, node.local.records.len + 1, self.request.limits.depth + 1),
            );
            if (!law and node_key != 0 and !node.op.hasInterface(
                ir.interfaces.FunctionOpInterface,
            ) and !node.local.complete) return self.fail(
                .ValueEvidenceMissing,
                @intCast(node_key),
                null,
                null,
            );
            for (node.local.records) |fact| {
                if (fact == .result) {
                    if (fact.result.alias) |alias| {
                        const aliased: ?*ir.Value = switch (alias) {
                            .operand => |index| node.op.getOperand(@intCast(index)),
                            .result => |index| node.op.getResult(@intCast(index)),
                            else => null,
                        };
                        if (aliased != null and
                            (try self.resolve(aliased.?)) == value) return self.fail(
                            if (law) .RouteValueLawBroken else .AliasBearingCrossing,
                            @intCast(node_key),
                            null,
                            null,
                        );
                        if (!law and (aliased == null or (try self.resolve(aliased.?)) == null)) {
                            return self.fail(.ValueEvidenceMissing, @intCast(node_key), null, null);
                        }
                    }
                    continue;
                }
                if (fact != .event) continue;
                const subject = fact.event.resource.subject;
                const subject_value: ?*ir.Value = switch (subject) {
                    .operand => |index| node.op.getOperand(@intCast(index)),
                    .result => |index| node.op.getResult(@intCast(index)),
                    else => null,
                };
                if (subject_value == null or (try self.resolve(subject_value.?)) == null) {
                    if (!law) {
                        return self.fail(.ValueEvidenceMissing, @intCast(node_key), null, null);
                    }
                    continue;
                }
                if ((try self.resolve(subject_value.?)) == value and
                    (fact.event.kind == .write or fact.event.kind == .free))
                    return self.fail(if (law)
                        .RouteValueLawBroken
                    else
                        .AliasBearingCrossing, @intCast(node_key), null, null);
            }
        }
    }

    fn addCut(self: *State, partition: u32, direction: api.Direction, value: *ir.Value) !void {
        const key = self.valueKey(value);
        for (self.cuts[0..self.cut_count]) |cut| {
            try self.charge(1);
            if (cut.partition == partition and cut.direction == direction and
                std.meta.eql(cut.value, key)) return;
        }
        if (self.cut_count == self.cuts.len) return self.fail(.CutLimit, null, null, null);
        var dimensions: api.Dimensions = undefined;
        const view = try self.crossing(value, partition, &dimensions);
        const allocator = self.fixed.allocator();
        var owned = view;
        owned.dimensions = try allocator.dupe(u64, view.dimensions);
        if (view.byte_strides) |strides| owned.byte_strides = try allocator.dupe(u64, strides);
        self.cuts[self.cut_count] = .{
            .partition = partition,
            .direction = direction,
            .value = key,
            .view = owned,
            .host_value = try hostValue(self.request.routes, value.type, &self.work),
        };
        self.cut_count += 1;
    }

    fn definitionOrder(self: *const State, value: api.ValueKey) u32 {
        if (value.kind == .result) return value.owner;
        const block = self.blocks[value.owner];
        var ops = block.block.getOperations();
        return if (ops.next()) |first| self.opKey(first) else self.nodes[block.parent].end;
    }

    fn externalUse(self: *State, value: *ir.Value, user: *ir.Operation) !void {
        if (try hostValue(self.request.routes, value.type, &self.work)) return;
        const key = self.opKey(user);
        if (user.hasInterface(ir.interfaces.CallOpInterface))
            return self.fail(.OpaqueValueInCall, key, self.nodes[key].route, null);
        if (self.nodes[key].partition != null) {
            return;
        }
        if (isHostTensorStore(user) and user.getOperand(0) == value) {
            return;
        }
        if (user.getNumRegions() != 0)
            return self.fail(.OpaqueValueInControl, key, self.nodes[key].route, null);
        if (user.hasInterface(ir.interfaces.YieldOpInterface)) {
            if (user.getParentOp()) |parent| {
                if (parent.hasInterface(ir.interfaces.FunctionOpInterface) and
                    ir.SymbolTable.getSymbolVisibility(parent) == .public and
                    user.successors.items.len == 0)
                    return;
            }
        }
        return self.fail(if (user.hasTrait("is_terminator"))
            .OpaqueValueInControl
        else
            .OpaqueValueUsed, key, self.nodes[key].route, null);
    }

    fn boundaries(self: *State) !void {
        for (self.nodes) |node| {
            if (node.partition != null or node.op.hasInterface(ir.interfaces.FunctionOpInterface)) {
                continue;
            }
            for (node.op.operands.items) |operand| {
                if (try opaqueValue(self.request.routes, operand.value.type, &self.work))
                    try self.externalUse(operand.value, node.op);
            }
            for (node.op.results.items) |value| {
                if (try opaqueValue(self.request.routes, value.type, &self.work)) {
                    if (isHostTensorLoad(node.op)) continue;
                    return self.fail(
                        .OpaqueValueUsed,
                        self.opKey(node.op),
                        node.route,
                        "host-defined opaque value",
                    );
                }
            }
        }
        try self.charge(try std.math.mul(
            usize,
            self.capacity.operands + self.capacity.results + 1,
            16 * (@as(usize, std.math.log2_int(usize, @max(self.capacity.cut_records, 1))) + 1),
        ));
        for (self.nodes) |node| {
            const partition = node.partition orelse continue;
            for (node.op.operands.items) |operand| {
                const key = self.valueKey(operand.value);
                const producer = if (key.kind == .result)
                    self.nodes[key.owner].partition
                else blk: {
                    const parent = self.blocks[key.owner].parent;
                    break :blk self.nodes[parent].partition;
                };
                if (producer != partition) try self.addCut(partition, .input, operand.value);
            }
            for (node.op.results.items) |*value| {
                var uses = value.useIterator();
                while (uses.next()) |use| {
                    const user: *ir.Operation = @ptrCast(@alignCast(use.owner));
                    if (self.nodes[self.opKey(user)].partition != partition) {
                        try self.externalUse(value, user);
                        try self.addCut(partition, .output, value);
                    }
                }
            }
        }
        std.mem.sortUnstable(api.Cut, self.cuts[0..self.cut_count], self, struct {
            fn less(state: *State, a: api.Cut, b: api.Cut) bool {
                if (a.partition != b.partition) return a.partition < b.partition;
                if (a.direction != b.direction) {
                    return @backingInt(a.direction) < @backingInt(b.direction);
                }
                const left = state.definitionOrder(a.value);
                const right = state.definitionOrder(b.value);
                if (left != right) return left < right;
                if (a.value.kind != b.value.kind) return a.value.kind == .argument;
                if (a.value.owner != b.value.owner) return a.value.owner < b.value.owner;
                return a.value.index < b.value.index;
            }
        }.less);
    }
};

fn conservative(fact: facts.Fact) facts.Fact {
    var result = fact;
    switch (result) {
        .event => |*event| event.resource.subject = .operation,
        .requirement => |*requirement| {
            requirement.subject = .operation;
            if (requirement.related != null) requirement.related = .operation;
        },
        .result => |*value| if (value.alias != null) {
            value.alias = .operation;
        },
        else => {},
    }
    return result;
}

fn opaqueValue(routes: []const api.Route, ty: ir.Type, work: *ir.revision.Work) !bool {
    if (try hostValue(routes, ty, work)) return false;
    for (routes) |route| {
        var dimensions: api.Dimensions = undefined;
        if (route.kind == .array and try route.view(ty, work, &dimensions) == .value) return true;
    }
    return false;
}

fn hostValue(routes: []const api.Route, ty: ir.Type, work: *ir.revision.Work) !bool {
    try work.charge(routes.len);
    var dimensions: api.Dimensions = undefined;
    for (routes) |route| if (route.kind == .host) return try route.view(ty, work, &dimensions) == .value;
    unreachable;
}

fn keysEqual(a: []const api.ValueKey, b: []const api.ValueKey) bool {
    if (a.len != b.len) return false;
    for (a, b) |left, right| if (!std.meta.eql(left, right)) return false;
    return true;
}

pub const Analysis = opaque {
    fn state(self: *const Analysis) *State {
        return @ptrCast(@alignCast(@constCast(self)));
    }
    pub fn deinit(self: *Analysis) void {
        const s = self.state();
        std.debug.assert(s.references > 0);
        s.references -= 1;
        if (s.references != 0) return;
        const allocator = s.allocator;
        allocator.free(s.buffer);
        allocator.destroy(s);
    }
    pub fn retain(self: *Analysis) error{Overflow}!*Analysis {
        const s = self.state();
        s.references = try std.math.add(usize, s.references, 1);
        return self;
    }
    pub fn configuration(self: *const Analysis) api.Request {
        return self.state().request;
    }
    pub fn partitions(self: *const Analysis) []const api.Partition {
        const s = self.state();
        return s.partitions[0..s.partition_count];
    }
    pub fn cuts(self: *const Analysis) []const api.Cut {
        const s = self.state();
        return s.cuts[0..s.cut_count];
    }
    pub fn order(self: *const Analysis) []const api.Order {
        const s = self.state();
        return s.order[0..s.order_count];
    }
    pub fn capacity(self: *const Analysis) Capacity {
        return self.state().capacity;
    }
    pub fn counters(self: *const Analysis) api.graph.Counters {
        return self.state().graph_counters;
    }
    pub fn partitionOf(self: *const Analysis, operation: u32) ?u32 {
        return self.state().nodes[operation].partition;
    }
    pub fn partitionEffect(self: *const Analysis, partition: u32) Effect {
        var effect: Effect = .none;
        for (self.state().nodes) |node| if (node.partition == partition) {
            effect = api.declarations.joinEffect(effect, api.declarations.effectOf(node.folded));
        };
        return effect;
    }
    pub fn functionEffect(self: *const Analysis, operation: u32) Effect {
        const s = self.state();
        var effect: Effect = .none;
        for (s.nodes[operation + 1 .. s.nodes[operation].end]) |node| {
            if (!api.declarations.publishesEffect(node.op)) continue;
            effect = api.declarations.joinEffect(effect, api.declarations.effectOf(node.folded));
        }
        return effect;
    }
    pub fn phaseWork(self: *const Analysis) PhaseWork {
        return self.state().phases;
    }
    pub fn sourceOperation(self: *const Analysis, ordinal: u32) *ir.Operation {
        return self.state().nodes[ordinal].op;
    }
    pub fn sourceBlock(self: *const Analysis, ordinal: u32) *ir.Block {
        return self.state().blocks[ordinal].block;
    }
    pub fn sourceOwner(self: *const Analysis, key: api.ValueKey) *ir.Operation {
        const s = self.state();
        if (key.kind == .result) return s.nodes[key.owner].op;
        return s.nodes[s.blocks[key.owner].parent].op;
    }
    pub fn sourceValue(self: *const Analysis, key: api.ValueKey) *ir.Value {
        const s = self.state();
        return if (key.kind == .result) s.nodes[key.owner].op.getResult(key.index).? else s.blocks[key.owner].block.getArgument(key.index).?;
    }
    pub fn selectedRoute(self: *const Analysis, ordinal: u8) api.Route {
        return self.state().request.routes[ordinal];
    }
    pub fn operationKey(self: *const Analysis, op: *const ir.Operation) ?u32 {
        return Index.find(self.state().op_index, op);
    }
    pub fn validate(
        self: *const Analysis,
        source: *ir.Operation,
        request: api.Request,
        diagnostic: *?api.Refusal,
    ) !void {
        diagnostic.* = null;
        var work = ir.revision.Work{ .limit = request.limits.work };
        self.validateWork(source, request, &work, diagnostic) catch |err| {
            if (err == error.PartitionWorkExhausted) return workRefusal(diagnostic, work);
            return err;
        };
    }
    fn validateWork(
        self: *const Analysis,
        source: *ir.Operation,
        request: api.Request,
        work: *ir.revision.Work,
        diagnostic: *?api.Refusal,
    ) !void {
        const s = self.state();
        if (s.context.operationReleaseEpoch() != s.release_epoch or source != s.source) {
            return error.StaleAnalysis;
        }
        try work.charge(s.capacity.operations + request.routes.len * request.routes.len +
            request.entry_values.len);
        if (request.concurrency_exclusive != s.request.concurrency_exclusive or
            request.allow_external_host_calls != s.request.allow_external_host_calls or
            request.allow_recursive_generated_calls != s.request.allow_recursive_generated_calls or
            !std.meta.eql(request.limits, s.request.limits) or
            request.routes.len != s.request.routes.len or
            !keysEqual(request.entry_values, s.request.entry_values)) return error.StaleAnalysis;
        for (s.request.routes) |recorded| {
            var matched = false;
            for (request.routes) |route| {
                try work.charge(recorded.pipeline.name.len + route.pipeline.name.len +
                    recorded.product_stage.len + route.product_stage.len);
                if (recorded.pipeline.eql(route.pipeline) and
                    std.mem.eql(
                        u8,
                        recorded.product_stage,
                        route.product_stage,
                    ) and recorded.kind == route.kind and
                    recorded.selects == route.selects and recorded.contains == route.contains and
                    recorded.crossing == route.crossing and
                    recorded.value_law == route.value_law and
                    recorded.demand == route.demand and
                    recorded.callback_work == route.callback_work)
                {
                    matched = true;
                }
            }
            if (!matched) return error.StaleAnalysis;
        }
        for (s.nodes) |node| {
            if (!s.context.containsOperation(node.op) or
                !node.op.createdBefore(s.creation_boundary)) return error.StaleAnalysis;
            var failure: ?ir.revision.Exhaustion = null;
            const current = ir.revision.matchesBounded(
                node.op,
                node.revision,
                s.request.limits.revision,
                work,
                &failure,
            ) catch |err| {
                if (failure) |bound| {
                    diagnostic.* = .{
                        .code = .SnapshotLimit,
                        .location = node.op.location,
                        .limit = bound.limit,
                        .used = bound.used,
                        .requested = bound.requested,
                    };
                    return error.StaleAnalysis;
                }
                if (err == error.SnapshotUnsupported) {
                    diagnostic.* = .{ .code = .SnapshotUnsupported, .location = node.op.location };
                    return error.StaleAnalysis;
                }
                return err;
            };
            if (!current) return error.StaleAnalysis;
            try work.charge(try std.math.add(
                usize,
                try declarationWork(node.local.records.len),
                try api.declarations.recordsBytes(node.local.records),
            ));
            if (!try api.declarations.current(node.op, node.local, work)) {
                return error.StaleAnalysis;
            }
        }
        for (s.nodes) |node| {
            const selected = node.route orelse continue;
            if (try s.request.routes[selected].admit(node.op, work) != null) {
                return error.StaleAnalysis;
            }
            if (node.parent != null and s.nodes[node.parent.?].atomic) continue;
            var matches: usize = 0;
            for (s.request.routes, 0..) |route, id| if (try route.matches(node.op, work)) {
                if (id != selected) return error.StaleAnalysis;
                matches += 1;
            };
            if (matches != 1) return error.StaleAnalysis;
        }
        for (s.cuts[0..s.cut_count]) |cut| {
            const value = if (cut.value.kind == .result)
                s.nodes[cut.value.owner].op.getResult(cut.value.index).?
            else
                s.blocks[cut.value.owner].block.getArgument(cut.value.index).?;
            var dimensions: api.Dimensions = undefined;
            const view =
                try s.request.routes[s.partitions[cut.partition].route].view(value.type, work, &dimensions);
            if (view != .value or !view.value.eql(cut.view) or
                (try hostValue(s.request.routes, value.type, work)) !=
                    cut.host_value) return error.StaleAnalysis;
        }
    }
};

pub fn analyze(
    allocator: std.mem.Allocator,
    source: *ir.Operation,
    request: api.Request,
    diagnostic: *?api.Refusal,
) !*Analysis {
    diagnostic.* = null;
    if (request.routes.len > @min(request.limits.routes, 256) or request.routes.len == 0) {
        diagnostic.* = .{
            .code = .CensusLimit,
            .limit = @min(request.limits.routes, 256),
            .reason = if (request.routes.len == 0) "at least one route is required" else null,
            .requested = request.routes.len,
        };
        return error.PartitionRefused;
    }
    if (!source.getContext().isSealed()) {
        diagnostic.* = .{ .code = .RegistryUnsealed };
        return error.PartitionRefused;
    }
    const capacity = try Capacity.derive(allocator, source, request, diagnostic);
    var initial_work = ir.revision.Work{
        .limit = request.limits.work,
        .used = capacity.census_work,
    };
    initial_work.charge(
        try capacity.ownedBytes(),
    ) catch return workRefusal(diagnostic, initial_work);
    const s = try allocator.create(State);
    errdefer allocator.destroy(s);
    const buffer = try allocator.alloc(u8, capacity.bytes);
    errdefer allocator.free(buffer);
    s.* = .{
        .allocator = allocator,
        .buffer = buffer,
        .fixed = fixed.FixedBuffer.init(buffer),
        .capacity = capacity,
        .source = source,
        .context = source.getContext(),
        .release_epoch = source.getContext().operationReleaseEpoch(),
        .creation_boundary = source.getContext().operationCreationBoundary(),
        .request = request,
        .source_routes = request.routes,
        .diagnostic = diagnostic,
        .work = initial_work,
        .phases = .{ .census = capacity.census_work },
        .nodes = undefined,
        .blocks = undefined,
        .op_index = undefined,
        .block_index = undefined,
        .partitions = undefined,
        .cuts = undefined,
        .order = undefined,
        .graph = undefined,
        .members = undefined,
        .routes = undefined,
        .ordered = undefined,
        .indegree = undefined,
        .emitted = undefined,
    };
    const scratch = s.fixed.allocator();
    s.nodes = try scratch.alloc(Node, capacity.operations);
    s.blocks = try scratch.alloc(Block, capacity.blocks);
    s.op_index = try scratch.alloc(Index, capacity.operations);
    s.block_index = try scratch.alloc(Index, capacity.blocks);
    s.partitions = try scratch.alloc(api.Partition, capacity.operations);
    s.cuts = try scratch.alloc(api.Cut, capacity.cut_records);
    s.order = try scratch.alloc(api.Order, capacity.operations);
    s.graph = try api.graph.Graph.init(scratch, capacity.max_members, request.limits.work);
    s.members = try scratch.alloc(u32, capacity.max_members);
    s.routes = try scratch.alloc(?u8, capacity.max_members);
    s.ordered = try scratch.alloc(usize, capacity.max_members);
    s.indegree = try scratch.alloc(usize, capacity.max_members);
    s.emitted = try scratch.alloc(bool, capacity.max_members);
    finishAnalysis(s, source, request) catch |err| {
        if (err == error.PartitionWorkExhausted) return workRefusal(diagnostic, s.work);
        return err;
    };
    return @ptrCast(s);
}

fn finishAnalysis(s: *State, source: *ir.Operation, request: api.Request) !void {
    try s.initialize();
    try s.classify();
    try s.fold();
    s.phases.construction = s.work.used - s.phases.census;
    s.group() catch |err| {
        if (err == error.PartitionWorkExhausted) {
            s.work.rejected = s.graph.rejected_work;
            s.work.used += s.graph.counters.word_work;
            return err;
        }
        return err;
    };
    s.phases.grouping = s.work.used - s.phases.census - s.phases.construction;
    const before_cuts = s.work.used;
    try s.boundaries();
    s.phases.crossings = s.work.used - before_cuts;
    const before_validation = s.work.used;
    const result: *Analysis = @ptrCast(s);
    try result.validateWork(source, request, &s.work, s.diagnostic);
    s.phases.validation = s.work.used - before_validation;
    s.phases.total = s.work.used;
}
