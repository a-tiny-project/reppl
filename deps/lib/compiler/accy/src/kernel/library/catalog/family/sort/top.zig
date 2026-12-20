const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const sort_mod = @import("../../../root.zig").sort;
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const SortQuery = query_mod.SortQuery;

pub fn selectTopKBlock(
    backing_allocator: std.mem.Allocator,
    query: SortQuery,
) !?OwnedDescriptor {
    return descriptor_mod.admitSchedule(try selectTopKBlockUnadmitted(backing_allocator, query), query.schedule);
}

fn selectTopKBlockUnadmitted(backing_allocator: std.mem.Allocator, query: SortQuery) !?OwnedDescriptor {
    if (query.dtype != .i32) return null;
    if (query.k == 0 or query.k > query.extent) return null;
    const structure = query.structure orelse .top_k_block;
    return switch (structure) {
        .top_k_block => selectTopKBlockKeys(backing_allocator, query),
        .top_k_block_pairs => selectTopKBlockPairs(backing_allocator, query),
        .radix_split, .radix_digit, .bitonic_block => null,
    };
}

fn selectTopKBlockKeys(backing_allocator: std.mem.Allocator, query: SortQuery) !?OwnedDescriptor {
    var instance = sort_mod.TopKBlock{
        .extent = query.extent,
        .k = query.k,
        .threads = sort_mod.bitonicBlockThreadsForExtent(query.extent) orelse return null,
    };
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                instance.threads = threads;
            },
        }
    }
    if (!sort_mod.topKBlockInstanceValid(instance)) return null;
    return try (Recipe{ .top_k_block = instance }).describe(backing_allocator);
}

fn selectTopKBlockPairs(backing_allocator: std.mem.Allocator, query: SortQuery) !?OwnedDescriptor {
    var instance = sort_mod.TopKBlockPairs{
        .extent = query.extent,
        .k = query.k,
        .threads = sort_mod.bitonicBlockThreadsForExtent(query.extent) orelse return null,
    };
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                instance.threads = threads;
            },
        }
    }
    if (!sort_mod.topKBlockPairsInstanceValid(instance)) return null;
    return try (Recipe{ .top_k_block_pairs = instance }).describe(backing_allocator);
}
