const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const geometry = @import("../../../root.zig").geometry;
const indexing = @import("../../../root.zig").indexing;
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const ScatterQuery = query_mod.ScatterQuery;

pub const ScatterCandidateDescriptors = struct {
    count: usize = 0,
    items: [geometry.max_thread_candidates]OwnedDescriptor = undefined,

    pub fn slice(self: *const ScatterCandidateDescriptors) []const OwnedDescriptor {
        return self.items[0..self.count];
    }

    pub fn deinit(self: *ScatterCandidateDescriptors) void {
        for (self.items[0..self.count]) |*descriptor| descriptor.deinit();
        self.* = undefined;
    }
};

pub fn selectScatter(backing_allocator: std.mem.Allocator, query: ScatterQuery) !?OwnedDescriptor {
    if (!canonicalScatter(query)) return null;
    const instance = scatterFamilyInstance(query) orelse return null;
    return try (Recipe{ .scatter = instance }).describe(backing_allocator);
}

pub fn selectScatterCandidates(
    backing_allocator: std.mem.Allocator,
    query: ScatterQuery,
) !ScatterCandidateDescriptors {
    var result = ScatterCandidateDescriptors{};
    errdefer result.deinit();

    if (!canonicalScatter(query)) return result;
    if (query.schedule != null) {
        if (try selectScatter(backing_allocator, query)) |descriptor| {
            result.items[result.count] = descriptor;
            result.count += 1;
        }
        return result;
    }

    const seed = scatterFamilyInstance(query) orelse return result;
    const thread_candidates = indexing.scatterThreadCandidatesForTotal(seed.total());
    for (thread_candidates.slice()) |threads| {
        var instance = seed;
        instance.threads = threads;
        result.items[result.count] = try (Recipe{ .scatter = instance }).describe(backing_allocator);
        result.count += 1;
    }
    return result;
}

fn canonicalScatter(query: ScatterQuery) bool {
    const instance = scatterFamilyInstance(query) orelse return false;
    return indexing.scatterInstanceValid(instance);
}

fn scatterFamilyInstance(query: ScatterQuery) ?indexing.Scatter {
    var instance = indexing.Scatter{
        .batches = query.batches,
        .index_dtype = query.index_dtype,
        .outer = query.outer,
        .axis_size = query.axis_size,
        .updates = query.updates,
        .inner = query.inner,
        .dtype = query.dtype,
    };
    instance.threads = indexing.scatterThreadsForTotal(instance.total());
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                if (threads == 0) return null;
                if (@as(u64, threads) > instance.total()) return null;
                instance.threads = threads;
            },
        }
    }
    if (!indexing.scatterInstanceValid(instance)) return null;
    return instance;
}
