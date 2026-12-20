const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const sort_mod = @import("../../../root.zig").sort;
const tuning_mod = @import("../../../root.zig").tuning;
const query_mod = descriptor_mod;

const bitonic = @import("bitonic.zig");

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const SortQuery = query_mod.SortQuery;

pub fn selectRadixSortWithTuning(
    backing_allocator: std.mem.Allocator,
    query: SortQuery,
    reader: tuning_mod.FamilyTuningReader,
) !?OwnedDescriptor {
    if (query.structure != null) return selectRadixSort(backing_allocator, query);
    if (query.dtype != .i32 or query.kind != .radix_ascending) return null;
    const threads = sort_mod.radixSplitThreadsForExtent(query.extent) orelse return null;
    var instance = sort_mod.RadixSplit{ .extent = query.extent, .threads = threads };
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |requested_threads| instance.threads = requested_threads,
        }
    }
    const resolved = try sort_mod.resolveRadixSplitStructure(backing_allocator, reader, instance);
    var tuned = query;
    tuned.structure = if (resolved) |structure| switch (structure) {
        .radix_split => .radix_split,
        .radix_digit => .radix_digit,
    } else null;
    return selectRadixSort(backing_allocator, tuned);
}

pub fn selectRadixSort(backing_allocator: std.mem.Allocator, query: SortQuery) !?OwnedDescriptor {
    if (query.dtype != .i32) return null;
    if (query.kind != .radix_ascending) return null;
    const structure = query.structure orelse .radix_digit;
    switch (structure) {
        .bitonic_block => return bitonic.selectBitonicBlockSort(backing_allocator, query),
        .radix_split, .radix_digit => {},
        .top_k_block, .top_k_block_pairs => return null,
    }
    var instance = sort_mod.RadixSplit{
        .extent = query.extent,
        .threads = sort_mod.radixSplitThreadsForExtent(query.extent) orelse return null,
    };
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                instance.threads = threads;
            },
        }
    }
    if (!sort_mod.radixSplitInstanceValid(instance)) return null;
    return try (Recipe{ .radix_sort = .{
        .instance = instance,
        .structure = if (structure == .radix_split) .radix_split else .radix_digit,
    } }).describe(backing_allocator);
}
