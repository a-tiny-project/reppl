const std = @import("std");
const ir = @import("core");
const api = @import("root.zig");

pub const Function = struct {
    operation: u32,
    symbol: []const u8,
    entry: bool,
    generated: bool = false,
    generated_reachable: bool = false,
    takes_frame: bool = false,
    reaches_generated_call: bool = false,
    component: u32 = 0,
};
pub const Edge = struct {
    caller: u32,
    callee: u32,
    operation: u32,
    callback: bool,
};
pub const Reference = struct { operation: u32, function: u32 };
pub const External = struct { operation: u32, symbol: []const u8 };
pub const ExternalReference = struct { operation: u32, external: u32 };
pub const Graph = struct {
    functions: []Function,
    edges: []Edge,
    references: []Reference = &.{},
    externals: []External = &.{},
    external_references: []ExternalReference = &.{},

    pub fn functionOf(self: Graph, analysis: *const api.Analysis, operation: *const ir.Operation) ?u32 {
        var current: ?*const ir.Operation = operation;
        for (0..analysis.capacity().max_depth + 1) |_| {
            const op = current orelse return null;
            for (self.functions, 0..) |function, i| {
                if (analysis.sourceOperation(function.operation) == op) return @intCast(i);
            }
            current = op.getParentOp();
        }
        return null;
    }
};

pub fn fail(diagnostic: *?api.Refusal, code: api.Refusal.Code, operation: ?u32) error{PartitionRefused} {
    diagnostic.* = .{ .code = code, .operation = operation };
    return error.PartitionRefused;
}

pub fn derive(
    allocator: std.mem.Allocator,
    analysis: *const api.Analysis,
    work: *ir.revision.Work,
    diagnostic: *?api.Refusal,
) !Graph {
    const n = analysis.capacity().operations;
    const allow_external = analysis.configuration().allow_external_host_calls;
    var function_count: usize = 0;
    var external_count: usize = 0;
    var edge_count: usize = 0;
    for (0..n) |i| {
        try work.charge(1);
        const op = analysis.sourceOperation(@intCast(i));
        if (op.interface(ir.interfaces.FunctionOpInterface)) |function| {
            if (function.call(.hasBody, .{})) {
                function_count += 1;
            } else if (allow_external) {
                external_count += 1;
            }
        }
        if (op.hasInterface(ir.interfaces.CallOpInterface)) edge_count += 1;
    }
    const functions = try allocator.alloc(Function, function_count);
    const externals = try allocator.alloc(External, external_count);
    const edges = try allocator.alloc(Edge, edge_count);
    var graph = Graph{ .functions = functions, .edges = edges, .externals = externals };
    var f: usize = 0;
    var ext_i: usize = 0;
    for (0..n) |i| {
        const op = analysis.sourceOperation(@intCast(i));
        const function = op.interface(ir.interfaces.FunctionOpInterface) orelse continue;
        const has_body = function.call(.hasBody, .{});
        if (!has_body and !allow_external) continue;
        const symbol = ir.SymbolTable.getSymbolName(op) orelse
            return fail(diagnostic, .SymbolCaptureUnsupported, @intCast(i));
        try work.charge(symbol.len);
        if (has_body) {
            functions[f] = .{
                .operation = @intCast(i),
                .symbol = try allocator.dupe(u8, symbol),
                .entry = ir.SymbolTable.getSymbolVisibility(op) == .public,
            };
            f += 1;
        } else {
            externals[ext_i] = .{
                .operation = @intCast(i),
                .symbol = try allocator.dupe(u8, symbol),
            };
            ext_i += 1;
        }
    }
    try work.charge(try std.math.mul(usize, n, try std.math.mul(
        usize,
        function_count + 1,
        analysis.capacity().max_depth + 1,
    )));
    for (analysis.partitions()) |partition| {
        const owner = graph.functionOf(analysis, analysis.sourceOperation(partition.first)) orelse
            return fail(diagnostic, .Unpartitionable, partition.first);
        functions[owner].generated = true;
    }
    var e: usize = 0;
    for (0..n) |i| {
        const op = analysis.sourceOperation(@intCast(i));
        const call = op.interface(ir.interfaces.CallOpInterface) orelse continue;
        if (call.call(.getCalleeValue, .{}) != null) {
            return fail(diagnostic, .UnresolvedCallTarget, @intCast(i));
        }
        const name = call.call(.getCalleeSymbol, .{}) orelse
            return fail(diagnostic, .UnresolvedCallTarget, @intCast(i));
        const target = try ir.SymbolTable.lookupNearestSymbolFromBounded(@constCast(op), name, work) orelse
            return fail(diagnostic, .UnresolvedCallTarget, @intCast(i));
        const caller = graph.functionOf(analysis, op) orelse
            return fail(diagnostic, .UnresolvedCallTarget, @intCast(i));
        var callee: ?u32 = null;
        for (functions, 0..) |function, j| {
            if (analysis.sourceOperation(function.operation) == target) callee = @intCast(j);
        }
        if (callee == null and allow_external and analysis.partitionOf(@intCast(i)) == null) {
            var is_external = false;
            for (externals) |ext| {
                if (analysis.sourceOperation(ext.operation) == target) {
                    is_external = true;
                    break;
                }
            }
            if (is_external) continue;
        }
        edges[e] = .{
            .caller = caller,
            .callee = callee orelse return fail(diagnostic, .UnresolvedCallTarget, @intCast(i)),
            .operation = @intCast(i),
            .callback = analysis.partitionOf(@intCast(i)) != null,
        };
        e += 1;
    }
    graph.edges = edges[0..e];
    var uses = try ir.SymbolTable.collectSymbolUsesAcrossTables(allocator, analysis.sourceOperation(0));
    defer uses.deinit(allocator);
    const references = try allocator.alloc(Reference, uses.items().len);
    const external_references = try allocator.alloc(ExternalReference, if (allow_external) uses.items().len else 0);
    var r: usize = 0;
    var er: usize = 0;
    for (uses.items()) |use| {
        const ordinal = analysis.operationKey(use.user).?;
        const target = try ir.SymbolTable.lookupNearestSymbolRefFromBounded(use.user, use.symbol_ref, work) orelse
            return fail(diagnostic, .UnresolvedCallTarget, ordinal);
        var function_index: ?u32 = null;
        try work.charge(functions.len);
        for (functions, 0..) |function, index| {
            if (analysis.sourceOperation(function.operation) == target) function_index = @intCast(index);
        }
        if (function_index) |found| {
            references[r] = .{ .operation = ordinal, .function = found };
            r += 1;
            continue;
        }
        if (allow_external and analysis.partitionOf(ordinal) == null) {
            var external_index: ?u32 = null;
            try work.charge(externals.len);
            for (externals, 0..) |ext, index| {
                if (analysis.sourceOperation(ext.operation) == target) external_index = @intCast(index);
            }
            if (external_index) |found| {
                external_references[er] = .{ .operation = ordinal, .external = found };
                er += 1;
                continue;
            }
        }
        return fail(diagnostic, .SymbolCaptureUnsupported, ordinal);
    }
    graph.references = references[0..r];
    graph.external_references = external_references[0..er];
    for (functions) |*function| {
        function.generated_reachable = function.generated;
        function.takes_frame = function.entry or function.generated;
        function.reaches_generated_call = function.entry or function.generated;
    }
    for (0..function_count) |_| {
        var changed = false;
        for (graph.edges) |edge| {
            try work.charge(1);
            if (edge.callback) continue;
            const to = functions[edge.callee];
            const from = &functions[edge.caller];
            if (to.generated_reachable and !from.generated_reachable) {
                from.generated_reachable = true;
                changed = true;
            }
            if (to.takes_frame and !from.takes_frame) {
                from.takes_frame = true;
                changed = true;
            }
            if (to.reaches_generated_call and !from.reaches_generated_call) {
                from.reaches_generated_call = true;
                changed = true;
            }
        }
        if (!changed) break;
    }
    try components(allocator, graph, work);
    const sizes = try allocator.alloc(usize, function_count);
    @memset(sizes, 0);
    for (functions) |function| sizes[function.component] += 1;
    for (graph.edges) |edge| {
        try work.charge(1);
        if (edge.callback) {
            if (functions[edge.callee].reaches_generated_call) {
                return fail(diagnostic, .CallbackReenters, edge.operation);
            }
            continue;
        }
        if (!analysis.configuration().allow_recursive_generated_calls and
            functions[edge.caller].component == functions[edge.callee].component and
            (sizes[functions[edge.caller].component] > 1 or edge.caller == edge.callee) and
            functions[edge.caller].generated_reachable)
        {
            return fail(diagnostic, .GeneratedCallInRecursion, edge.operation);
        }
    }
    return graph;
}

fn components(allocator: std.mem.Allocator, graph: Graph, work: *ir.revision.Work) !void {
    const n = graph.functions.len;
    const heads = try allocator.alloc(?usize, n);
    const reverse = try allocator.alloc(?usize, n);
    const next = try allocator.alloc(?usize, graph.edges.len);
    const previous = try allocator.alloc(?usize, graph.edges.len);
    @memset(heads, null);
    @memset(reverse, null);
    for (graph.edges, 0..) |edge, i| {
        next[i] = heads[edge.caller];
        previous[i] = reverse[edge.callee];
        if (edge.callback) continue;
        heads[edge.caller] = i;
        reverse[edge.callee] = i;
    }
    const seen = try allocator.alloc(bool, n);
    @memset(seen, false);
    const finish = try allocator.alloc(u32, n);
    const Frame = struct { vertex: u32, edge: ?usize };
    const stack = try allocator.alloc(Frame, n);
    var count: usize = 0;
    for (0..n) |root| {
        if (seen[root]) continue;
        seen[root] = true;
        var depth: usize = 1;
        stack[0] = .{ .vertex = @intCast(root), .edge = heads[root] };
        while (depth > 0) {
            try work.charge(1);
            const top = &stack[depth - 1];
            if (top.edge) |edge| {
                top.edge = next[edge];
                const vertex = graph.edges[edge].callee;
                if (seen[vertex]) continue;
                seen[vertex] = true;
                stack[depth] = .{ .vertex = vertex, .edge = heads[vertex] };
                depth += 1;
            } else {
                finish[count] = top.vertex;
                count += 1;
                depth -= 1;
            }
        }
    }
    @memset(seen, false);
    var component: u32 = 0;
    while (count > 0) {
        count -= 1;
        const root = finish[count];
        if (seen[root]) continue;
        seen[root] = true;
        var depth: usize = 1;
        stack[0] = .{ .vertex = root, .edge = null };
        while (depth > 0) {
            try work.charge(1);
            depth -= 1;
            const vertex = stack[depth].vertex;
            graph.functions[vertex].component = component;
            var cursor = reverse[vertex];
            while (cursor) |edge| : (cursor = previous[edge]) {
                try work.charge(1);
                const from = graph.edges[edge].caller;
                if (seen[from]) continue;
                seen[from] = true;
                stack[depth] = .{ .vertex = from, .edge = null };
                depth += 1;
            }
        }
        component += 1;
    }
}
