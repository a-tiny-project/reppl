const std = @import("std");

const descriptor_mod = @import("../root.zig");
const geometry = @import("../../root.zig").geometry;
const spatial_mod = @import("../../root.zig").spatial;
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const SpatialQuery = query_mod.SpatialQuery;

pub const SpatialCandidateDescriptors = struct {
    count: usize = 0,
    items: [geometry.max_thread_candidates]OwnedDescriptor = undefined,

    pub fn slice(self: *const SpatialCandidateDescriptors) []const OwnedDescriptor {
        return self.items[0..self.count];
    }

    pub fn deinit(self: *SpatialCandidateDescriptors) void {
        for (self.items[0..self.count]) |*descriptor| descriptor.deinit();
        self.* = undefined;
    }
};

pub fn selectSpatial(
    backing_allocator: std.mem.Allocator,
    query: SpatialQuery,
) !?OwnedDescriptor {
    return descriptor_mod.admitSchedule(try selectSpatialUnadmitted(backing_allocator, query), query.schedule);
}

fn selectSpatialUnadmitted(backing_allocator: std.mem.Allocator, query: SpatialQuery) !?OwnedDescriptor {
    if (!canonicalSpatial(query)) return null;
    const threads = spatialQueryThreads(query) orelse return null;
    return try spatialDescriptorForThreads(backing_allocator, query, threads);
}

pub fn selectSpatialCandidates(
    backing_allocator: std.mem.Allocator,
    query: SpatialQuery,
) !SpatialCandidateDescriptors {
    var result = SpatialCandidateDescriptors{};
    errdefer result.deinit();

    if (!canonicalSpatial(query)) return result;
    if (query.schedule != null) {
        if (try selectSpatial(backing_allocator, query)) |descriptor| {
            result.items[result.count] = descriptor;
            result.count += 1;
        }
        return result;
    }

    const thread_candidates = spatial_mod.spatialThreadCandidatesForCount(query.count);
    for (thread_candidates.slice()) |threads| {
        if (result.count >= result.items.len) break;
        if (try spatialDescriptorForThreads(backing_allocator, query, threads)) |descriptor| {
            result.items[result.count] = descriptor;
            result.count += 1;
        }
    }
    return result;
}

fn canonicalSpatial(query: SpatialQuery) bool {
    if (query.count == 0) return false;
    return switch (query.kind) {
        .grid_cells => query.dtype == .f32,
        .grid_count => |facts| query.dtype == .i32 and facts.cells != 0,
        .grid_neighbor_count => |facts| query.dtype == .f32 and
            facts.cells != 0 and facts.stride != 0,
    };
}

fn spatialQueryThreads(query: SpatialQuery) ?u32 {
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                if (threads == 0) return null;
                return threads;
            },
        }
    }
    return spatial_mod.spatialThreadsForCount(query.count);
}

fn spatialDescriptorForThreads(
    backing_allocator: std.mem.Allocator,
    query: SpatialQuery,
    threads: u32,
) !?OwnedDescriptor {
    switch (query.kind) {
        .grid_cells => {
            const instance = spatial_mod.GridCells{ .count = query.count, .threads = threads };
            if (!spatial_mod.gridCellsInstanceValid(instance)) return null;
            return try (Recipe{ .grid_cells = instance }).describe(backing_allocator);
        },
        .grid_count => |facts| {
            const instance = spatial_mod.GridCount{
                .count = query.count,
                .cells = facts.cells,
                .threads = threads,
            };
            if (!spatial_mod.gridCountInstanceValid(instance)) return null;
            return try (Recipe{ .grid_count = instance }).describe(backing_allocator);
        },
        .grid_neighbor_count => |facts| {
            const offsets_extent = @as(u64, facts.cells) * facts.stride;
            const instance = spatial_mod.GridNeighborCount{
                .count = query.count,
                .offsets_extent = offsets_extent,
                .threads = threads,
            };
            if (!spatial_mod.gridNeighborCountInstanceValid(instance)) return null;
            return try (Recipe{ .grid_neighbor_count = instance }).describe(backing_allocator);
        },
    }
}
