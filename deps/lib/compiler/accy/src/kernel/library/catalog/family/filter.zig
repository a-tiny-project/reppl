const std = @import("std");

const descriptor_mod = @import("../root.zig");
const entry = @import("../../root.zig").entry;
const compaction = @import("../../root.zig").compaction;
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const FilterQuery = query_mod.FilterQuery;

pub const FilterCandidateDescriptors = struct {
    count: usize = 0,
    items: [8]OwnedDescriptor = undefined,

    pub fn slice(self: *const FilterCandidateDescriptors) []const OwnedDescriptor {
        return self.items[0..self.count];
    }

    pub fn deinit(self: *FilterCandidateDescriptors) void {
        for (self.items[0..self.count]) |*descriptor| descriptor.deinit();
        self.* = undefined;
    }
};

pub fn selectFilter(
    backing_allocator: std.mem.Allocator,
    query: FilterQuery,
) !?OwnedDescriptor {
    return descriptor_mod.admitSchedule(try selectFilterUnadmitted(backing_allocator, query), query.schedule);
}

fn selectFilterUnadmitted(backing_allocator: std.mem.Allocator, query: FilterQuery) !?OwnedDescriptor {
    if (!canonicalFilter(query)) return null;
    const instance = filterFamilyInstance(query) orelse return null;
    if (!compaction.filterInstanceValid(instance)) return null;
    return try (Recipe{ .filter = instance }).describe(backing_allocator);
}

pub fn selectFilterCandidates(
    backing_allocator: std.mem.Allocator,
    query: FilterQuery,
) !FilterCandidateDescriptors {
    var result = FilterCandidateDescriptors{};
    errdefer result.deinit();

    if (!canonicalFilter(query)) return result;
    if (query.schedule != null) {
        if (try selectFilter(backing_allocator, query)) |descriptor| {
            result.items[result.count] = descriptor;
            result.count += 1;
        }
        return result;
    }

    const thread_candidates = compaction.filterThreadCandidatesForExtent(query.extent);
    for (thread_candidates.slice()) |threads| {
        const instance = compaction.Filter{
            .extent = query.extent,
            .dtype = query.dtype,
            .predicate = filterInstancePredicate(query.predicate),
            .threads = threads,
        };
        if (!compaction.filterInstanceValid(instance)) continue;
        result.items[result.count] = try (Recipe{ .filter = instance }).describe(backing_allocator);
        result.count += 1;
    }
    return result;
}

fn filterInstancePredicate(predicate: query_mod.CompactionPredicateKind) entry.CompactionPredicate {
    return switch (predicate) {
        .nonzero => .nonzero,
        .greater_than => .greater_than,
    };
}

fn canonicalFilter(query: FilterQuery) bool {
    if (!compaction.filterDTypeSupported(query.dtype)) return false;
    return query.extent != 0;
}

fn filterFamilyInstance(query: FilterQuery) ?compaction.Filter {
    var instance = compaction.Filter{
        .extent = query.extent,
        .dtype = query.dtype,
        .predicate = filterInstancePredicate(query.predicate),
        .threads = compaction.filterThreadsForExtent(query.extent),
    };
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                if (threads == 0) return null;
                instance.threads = threads;
            },
        }
    }
    return instance;
}
