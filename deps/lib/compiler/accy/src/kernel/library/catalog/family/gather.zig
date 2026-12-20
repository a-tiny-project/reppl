const std = @import("std");

const descriptor_mod = @import("../root.zig");
const geometry = @import("../../root.zig").geometry;
const indexing = @import("../../root.zig").indexing;
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const GatherQuery = query_mod.GatherQuery;

pub const GatherCandidateDescriptors = struct {
    count: usize = 0,
    items: [geometry.max_thread_candidates]OwnedDescriptor = undefined,

    pub fn slice(self: *const GatherCandidateDescriptors) []const OwnedDescriptor {
        return self.items[0..self.count];
    }

    pub fn deinit(self: *GatherCandidateDescriptors) void {
        for (self.items[0..self.count]) |*descriptor| descriptor.deinit();
        self.* = undefined;
    }
};

pub fn selectGather(backing_allocator: std.mem.Allocator, query: GatherQuery) !?OwnedDescriptor {
    if (!canonicalGather(query)) return null;
    const instance = gatherFamilyInstance(query) orelse return null;
    return try (Recipe{ .gather = instance }).describe(backing_allocator);
}

pub fn selectGatherCandidates(
    backing_allocator: std.mem.Allocator,
    query: GatherQuery,
) !GatherCandidateDescriptors {
    var result = GatherCandidateDescriptors{};
    errdefer result.deinit();

    if (!canonicalGather(query)) return result;
    if (query.schedule != null) {
        if (try selectGather(backing_allocator, query)) |descriptor| {
            result.items[result.count] = descriptor;
            result.count += 1;
        }
        return result;
    }

    const total = query.batches * query.outer * query.gathered * query.inner;
    const thread_candidates = indexing.gatherThreadCandidatesForTotal(total);
    for (thread_candidates.slice()) |threads| {
        const instance = indexing.Gather{
            .batches = query.batches,
            .index_dtype = query.index_dtype,
            .outer = query.outer,
            .axis_size = query.axis_size,
            .gathered = query.gathered,
            .inner = query.inner,
            .dtype = query.dtype,
            .threads = threads,
        };
        result.items[result.count] = try (Recipe{ .gather = instance }).describe(backing_allocator);
        result.count += 1;
    }
    return result;
}

fn canonicalGather(query: GatherQuery) bool {
    if (query.batches == 0 or query.outer == 0 or query.axis_size == 0 or query.gathered == 0 or
        query.inner == 0) return false;
    const instance = indexing.Gather{
        .batches = query.batches,
        .outer = query.outer,
        .axis_size = query.axis_size,
        .gathered = query.gathered,
        .inner = query.inner,
        .dtype = query.dtype,
        .index_dtype = query.index_dtype,
    };
    const checked = instance.geometry() catch return false;
    _ = checked.spans(query.dtype, query.index_dtype) catch return false;
    if (!(query.index_dtype.isSignedInt() or query.index_dtype.isUnsignedInt())) return false;
    return true;
}

fn gatherFamilyInstance(query: GatherQuery) ?indexing.Gather {
    const total = query.batches * query.outer * query.gathered * query.inner;
    var instance = indexing.Gather{
        .batches = query.batches,
        .index_dtype = query.index_dtype,
        .outer = query.outer,
        .axis_size = query.axis_size,
        .gathered = query.gathered,
        .inner = query.inner,
        .dtype = query.dtype,
        .threads = indexing.gatherThreadsForTotal(total),
    };
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                if (threads == 0) return null;
                if (@as(u64, threads) > total) return null;
                instance.threads = threads;
            },
        }
    }
    return instance;
}
