const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const random = @import("../../../root.zig").random;
const query_mod = descriptor_mod;

const candidate_mod = @import("candidate.zig");

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const RandomCandidateDescriptors = candidate_mod.RandomCandidateDescriptors;
const RandomQuery = query_mod.RandomQuery;
const Recipe = descriptor_mod.Recipe;

pub fn effectiveRounds(query: RandomQuery) u32 {
    if (query.rounds != 0) return query.rounds;
    return switch (query.algorithm) {
        .philox => random.philox_default_rounds,
        .threefry => random.threefry_default_rounds,
        .squares => 4,
    };
}

fn Provider(comptime Instance: type, comptime family: anytype) type {
    return struct {
        pub fn select(backing_allocator: std.mem.Allocator, query: RandomQuery) !?OwnedDescriptor {
            const instance = familyInstance(query) orelse return null;
            return try @unionInit(Recipe, family.tag, instance).describe(backing_allocator);
        }

        pub fn appendCandidates(
            backing_allocator: std.mem.Allocator,
            query: RandomQuery,
            result: *RandomCandidateDescriptors,
        ) !void {
            const thread_candidates = family.threadCandidatesForCount(query.count);
            for (thread_candidates.slice()) |threads| {
                const instance = family.instance(query, threads);
                result.items[result.count] =
                    try @unionInit(Recipe, family.tag, instance).describe(backing_allocator);
                result.count += 1;
            }
        }

        fn familyInstance(query: RandomQuery) ?Instance {
            var instance = family.instance(query, family.threadsForCount(query.count));
            if (query.schedule) |requested| {
                switch (requested) {
                    .thread_blocks => |threads| {
                        if (threads == 0) return null;
                        if (@as(u64, threads) > instance.generators()) return null;
                        instance.threads = threads;
                    },
                }
            }
            return instance;
        }
    };
}

pub const philox = Provider(random.Philox, .{
    .instance = philoxInstance,
    .threadsForCount = random.philoxThreadsForCount,
    .threadCandidatesForCount = random.philoxThreadCandidatesForCount,
    .tag = "philox",
});

pub const threefry = Provider(random.Threefry, .{
    .instance = threefryInstance,
    .threadsForCount = random.threefryThreadsForCount,
    .threadCandidatesForCount = random.threefryThreadCandidatesForCount,
    .tag = "threefry",
});

pub const squares = Provider(random.Squares, .{
    .instance = squaresInstance,
    .threadsForCount = random.squaresThreadsForCount,
    .threadCandidatesForCount = random.squaresThreadCandidatesForCount,
    .tag = "squares",
});

fn philoxInstance(query: RandomQuery, threads: u32) random.Philox {
    return .{
        .count = query.count,
        .rounds = effectiveRounds(query),
        .dtype = query.dtype,
        .threads = threads,
    };
}

fn threefryInstance(query: RandomQuery, threads: u32) random.Threefry {
    return .{
        .count = query.count,
        .rounds = effectiveRounds(query),
        .dtype = query.dtype,
        .threads = threads,
    };
}

fn squaresInstance(query: RandomQuery, threads: u32) random.Squares {
    return .{
        .count = query.count,
        .dtype = query.dtype,
        .threads = threads,
    };
}
