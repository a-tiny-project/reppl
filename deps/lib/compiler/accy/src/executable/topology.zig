const std = @import("std");
const gpu = @import("gpu");
const plan = @import("plan.zig");

pub const none: usize = std.math.maxInt(usize);

pub const Error = error{
    OutOfMemory,
    Overflow,
    InvalidArtifact,
    LaunchTopologyMismatch,
    LaunchRunSplitAcrossLanes,
    LaunchLoopsAcrossLanes,
    LaunchLanesExceeded,
    LaunchLanesNeedOwnedQueues,
};

pub const Refusal = union(enum) {
    run_split: struct { work_item: usize, lane: usize, other_lane: usize },
    loops_across_lanes: struct { lane_count: usize },
    lanes_exceeded: struct { limit: usize },
    lanes_need_owned_queues: struct { backend: gpu.BackendKind, lane_count: usize },
};

pub const Topology = struct {
    allocator: std.mem.Allocator,
    lane_count: usize,
    event_count: usize,
    upload_event: usize,
    node_lane: []usize,
    wait_offsets: []usize,
    wait_events: []usize,
    node_signal: []usize,
    edge_visits: usize,

    pub fn init(allocator: std.mem.Allocator, work_items: []const usize, graph: plan.LaunchGraphPlan, template: ?plan.LaunchGraphPlan, uploads: bool, refusal: ?*Refusal) Error!Topology {
        const node_count = graph.nodes.len;
        const node_lane = try allocator.alloc(usize, node_count);
        errdefer allocator.free(node_lane);
        const lane_count = try assignLanes(node_lane, graph, template, refusal);

        const node_run = try allocator.alloc(usize, node_count);
        defer allocator.free(node_run);
        var run_count: usize = 0;
        for (graph.nodes, 0..) |node, index| {
            if (node.kernel_index >= work_items.len) return error.InvalidArtifact;
            const work = work_items[node.kernel_index];
            const continues = index != 0 and work_items[graph.nodes[index - 1].kernel_index] == work;
            if (continues and node_lane[index] != node_lane[index - 1]) {
                if (refusal) |cited| cited.* = .{ .run_split = .{ .work_item = work, .lane = node_lane[index - 1], .other_lane = node_lane[index] } };
                return error.LaunchRunSplitAcrossLanes;
            }
            if (!continues) run_count += 1;
            node_run[index] = run_count - 1;
        }
        const run_first = try allocator.alloc(usize, run_count);
        defer allocator.free(run_first);
        const run_last = try allocator.alloc(usize, run_count);
        defer allocator.free(run_last);
        for (node_run, 0..) |run, index| {
            if (index == 0 or node_run[index - 1] != run) run_first[run] = index;
            run_last[run] = index;
        }

        var edge_visits: usize = 0;
        const bucket_offsets = try allocator.alloc(usize, run_count + 1);
        defer allocator.free(bucket_offsets);
        @memset(bucket_offsets, 0);
        for (graph.dependencies) |dependency| {
            edge_visits += 1;
            _, const consumer = try runsOf(dependency, node_run, node_lane) orelse continue;
            bucket_offsets[consumer + 1] += 1;
        }
        for (1..run_count + 1) |run| bucket_offsets[run] += bucket_offsets[run - 1];
        const buckets = try allocator.alloc(usize, bucket_offsets[run_count]);
        defer allocator.free(buckets);
        const fill = try allocator.dupe(usize, bucket_offsets[0..run_count]);
        defer allocator.free(fill);
        const signals = try allocator.alloc(bool, run_count);
        defer allocator.free(signals);
        @memset(signals, false);
        for (graph.dependencies) |dependency| {
            edge_visits += 1;
            const producer, const consumer = try runsOf(dependency, node_run, node_lane) orelse continue;
            if (producer >= consumer) return error.InvalidArtifact;
            buckets[fill[consumer]] = producer;
            fill[consumer] += 1;
            signals[producer] = true;
        }

        const run_event = try allocator.alloc(usize, run_count);
        defer allocator.free(run_event);
        var event_count: usize = 0;
        for (signals, run_event) |signal, *event| {
            event.* = if (signal) event_count else none;
            event_count += @intFromBool(signal);
        }
        const upload_event: usize = if (uploads and lane_count > 1) event_count else none;
        if (upload_event != none) event_count += 1;

        const wait_offsets = try allocator.alloc(usize, node_count + 1);
        errdefer allocator.free(wait_offsets);
        const seen = try allocator.alloc(usize, run_count);
        defer allocator.free(seen);
        @memset(seen, none);
        var wait_count: usize = 0;
        for (0..run_count) |run| {
            const start = if (run == 0) 0 else fill[run - 1];
            for (buckets[start..fill[run]]) |producer| {
                edge_visits += 1;
                if (seen[producer] == run) continue;
                seen[producer] = run;
                buckets[wait_count] = producer;
                wait_count += 1;
            }
            bucket_offsets[run + 1] = wait_count;
        }
        var lane_opened: [max_lanes]bool = @splat(false);
        const run_needs_upload = try allocator.alloc(bool, run_count);
        defer allocator.free(run_needs_upload);
        var extra_waits: usize = 0;
        for (0..run_count) |run| {
            const lane = node_lane[run_first[run]];
            const needs = upload_event != none and lane != 0 and !lane_opened[lane];
            lane_opened[lane] = true;
            run_needs_upload[run] = needs;
            extra_waits += @intFromBool(needs);
        }
        const wait_events = try allocator.alloc(usize, wait_count + extra_waits);
        errdefer allocator.free(wait_events);
        var write_cursor: usize = 0;
        var dep_start: usize = 0;
        for (0..run_count) |run| {
            const dep_end = bucket_offsets[run + 1];
            if (run_needs_upload[run]) {
                wait_events[write_cursor] = upload_event;
                write_cursor += 1;
            }
            for (buckets[dep_start..dep_end]) |producer| {
                wait_events[write_cursor] = run_event[producer];
                write_cursor += 1;
            }
            dep_start = dep_end;
            bucket_offsets[run + 1] = write_cursor;
        }
        const node_signal = try allocator.alloc(usize, node_count);
        errdefer allocator.free(node_signal);
        var cursor: usize = 0;
        for (0..node_count) |index| {
            const run = node_run[index];
            wait_offsets[index] = cursor;
            if (run_first[run] == index) cursor = bucket_offsets[run + 1];
            node_signal[index] = if (run_last[run] == index) run_event[run] else none;
        }
        wait_offsets[node_count] = cursor;
        std.debug.assert(cursor == wait_events.len);
        return .{
            .allocator = allocator,
            .lane_count = lane_count,
            .event_count = event_count,
            .upload_event = upload_event,
            .node_lane = node_lane,
            .wait_offsets = wait_offsets,
            .wait_events = wait_events,
            .node_signal = node_signal,
            .edge_visits = edge_visits,
        };
    }

    pub fn deinit(self: *Topology) void {
        self.allocator.free(self.node_lane);
        self.allocator.free(self.wait_offsets);
        self.allocator.free(self.wait_events);
        self.allocator.free(self.node_signal);
        self.* = undefined;
    }

    pub fn metadataBytes(self: *const Topology) error{Overflow}!usize {
        var count = try std.math.add(usize, self.node_lane.len, self.wait_offsets.len);
        count = try std.math.add(usize, count, self.wait_events.len);
        count = try std.math.add(usize, count, self.node_signal.len);
        return std.math.mul(usize, count, @sizeOf(usize));
    }

    pub fn waits(self: *const Topology, node: usize) []const usize {
        return self.wait_events[self.wait_offsets[node]..self.wait_offsets[node + 1]];
    }
};

fn assignLanes(node_lane: []usize, graph: plan.LaunchGraphPlan, template: ?plan.LaunchGraphPlan, refusal: ?*Refusal) Error!usize {
    const shape = template orelse {
        @memset(node_lane, 0);
        return @intFromBool(node_lane.len != 0);
    };
    if (shape.nodes.len != graph.nodes.len) return error.LaunchTopologyMismatch;
    var keys: [max_lanes]?gpu.BackendObjectId = undefined;
    var lane_count: usize = 0;
    for (shape.nodes, graph.nodes, node_lane) |shaped, node, *lane| {
        if (shaped.kernel_index != node.kernel_index) return error.LaunchTopologyMismatch;
        const key: ?gpu.BackendObjectId = if (shaped.stream) |stream| stream.id else null;
        lane.* = for (keys[0..lane_count], 0..) |seen, index| {
            if (sameStream(seen, key)) break index;
        } else found: {
            if (lane_count == max_lanes) {
                if (refusal) |cited| cited.* = .{ .lanes_exceeded = .{ .limit = max_lanes } };
                return error.LaunchLanesExceeded;
            }
            keys[lane_count] = key;
            lane_count += 1;
            break :found lane_count - 1;
        };
    }
    return lane_count;
}

fn sameStream(lhs: ?gpu.BackendObjectId, rhs: ?gpu.BackendObjectId) bool {
    const left = lhs orelse return rhs == null;
    const right = rhs orelse return false;
    return left == right;
}

pub const max_lanes = 16;

fn runsOf(dependency: plan.LaunchGraphDependency, node_run: []const usize, node_lane: []const usize) Error!?struct { usize, usize } {
    if (dependency.producer_node_index >= node_run.len or dependency.consumer_node_index >= node_run.len) return error.InvalidArtifact;
    if (node_lane[dependency.producer_node_index] == node_lane[dependency.consumer_node_index]) return null;
    return .{ node_run[dependency.producer_node_index], node_run[dependency.consumer_node_index] };
}

fn testGraph(nodes: []plan.LaunchGraphNode, dependencies: []const plan.LaunchGraphDependency) plan.LaunchGraphPlan {
    for (nodes, 0..) |*node, index| node.* = .{ .kernel_index = index };
    return .{ .nodes = nodes, .dependencies = dependencies };
}

fn testStreams(nodes: []plan.LaunchGraphNode, lanes: []const u64) void {
    for (nodes, lanes) |*node, lane| node.stream = .{ .id = lane, .backend = .cuda };
}
