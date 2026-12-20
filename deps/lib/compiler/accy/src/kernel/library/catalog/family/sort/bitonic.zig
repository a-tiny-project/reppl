const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const sort_mod = @import("../../../root.zig").sort;
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const SortQuery = query_mod.SortQuery;

pub fn selectBitonicBlockSort(
    backing_allocator: std.mem.Allocator,
    query: SortQuery,
) !?OwnedDescriptor {
    var instance = sort_mod.BitonicBlock{
        .extent = query.extent,
        .threads = sort_mod.bitonicBlockThreadsForExtent(query.extent) orelse return null,
    };
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                instance.threads = threads;
            },
        }
    }
    if (!sort_mod.bitonicBlockInstanceValid(instance)) return null;
    return try (Recipe{ .bitonic_block = instance }).describe(backing_allocator);
}
