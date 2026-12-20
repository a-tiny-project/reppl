const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const geometry = @import("../../../root.zig").geometry;
const indexing = @import("../../../root.zig").indexing;
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const ScatterAddQuery = query_mod.ScatterAddQuery;

pub const ScatterAddCandidateDescriptors = struct {
    count: usize = 0,
    items: [geometry.max_thread_candidates]OwnedDescriptor = undefined,

    pub fn slice(self: *const ScatterAddCandidateDescriptors) []const OwnedDescriptor {
        return self.items[0..self.count];
    }

    pub fn deinit(self: *ScatterAddCandidateDescriptors) void {
        for (self.items[0..self.count]) |*descriptor| descriptor.deinit();
        self.* = undefined;
    }
};

pub fn selectScatterAdd(
    backing_allocator: std.mem.Allocator,
    query: ScatterAddQuery,
) !?OwnedDescriptor {
    if (!canonicalScatterAdd(query)) return null;
    const instance = scatterAddFamilyInstance(query) orelse return null;
    return try (Recipe{ .scatter_add = instance }).describe(backing_allocator);
}

pub fn selectScatterAddCandidates(
    backing_allocator: std.mem.Allocator,
    query: ScatterAddQuery,
) !ScatterAddCandidateDescriptors {
    var result = ScatterAddCandidateDescriptors{};
    errdefer result.deinit();

    if (!canonicalScatterAdd(query)) return result;
    if (query.schedule != null) {
        if (try selectScatterAdd(backing_allocator, query)) |descriptor| {
            result.items[result.count] = descriptor;
            result.count += 1;
        }
        return result;
    }

    const query_total = scatterAddQueryTotal(query) orelse return result;
    const thread_candidates = indexing.scatterAddThreadCandidatesForTotal(query_total);
    for (thread_candidates.slice()) |threads| {
        var instance = scatterAddFamilyInstance(query) orelse return result;
        instance.threads = threads;
        result.items[result.count] = try (Recipe{ .scatter_add = instance }).describe(backing_allocator);
        result.count += 1;
    }
    return result;
}

fn canonicalScatterAdd(query: ScatterAddQuery) bool {
    const instance = scatterAddFamilyInstance(query) orelse return false;
    return indexing.scatterAddInstanceValid(instance);
}

fn scatterAddFamilyInstance(query: ScatterAddQuery) ?indexing.ScatterAdd {
    var instance = indexing.ScatterAdd{
        .batches = query.batches,
        .index_dtype = query.index_dtype,
        .outer = query.outer,
        .axis_size = query.axis_size,
        .updates = query.updates,
        .inner = query.inner,
        .dtype = query.dtype,
        .threads = indexing.scatterAddThreadsForTotal(
            scatterAddQueryTotal(query) orelse return null,
        ),
    };
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                if (threads == 0) return null;
                if (@as(u64, threads) > instance.total()) return null;
                instance.threads = threads;
            },
        }
    }
    if (!indexing.scatterAddInstanceValid(instance)) return null;
    return instance;
}

fn scatterAddQueryTotal(query: ScatterAddQuery) ?u64 {
    const instance = indexing.ScatterAdd{
        .batches = query.batches,
        .outer = query.outer,
        .axis_size = query.axis_size,
        .updates = query.updates,
        .inner = query.inner,
        .dtype = query.dtype,
        .index_dtype = query.index_dtype,
    };
    const checked = instance.geometry() catch return null;
    return @max(checked.data_count, checked.gathered_count);
}
