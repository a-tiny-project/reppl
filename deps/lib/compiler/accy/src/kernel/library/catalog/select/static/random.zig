const descriptor_mod = @import("../../root.zig");
const family = @import("../../family/random/root.zig").provider;
const random = @import("../../../root.zig").random;
const query_mod = descriptor_mod;

const Descriptor = descriptor_mod.Descriptor;
const RandomQuery = query_mod.RandomQuery;

pub fn select(query: RandomQuery) ?Descriptor {
    return switch (query.algorithm) {
        .philox => matching(query, random.philox_8_f32, random.Philox8F32),
        .threefry => matching(query, random.threefry_8_f32, random.Threefry8F32),
        .squares => null,
    };
}

fn matching(query: RandomQuery, instance: anytype, comptime Entry: type) ?Descriptor {
    if (query.dtype != instance.dtype or query.count != instance.count or
        family.effectiveRounds(query) != instance.rounds) return null;
    if (query.schedule) |requested| switch (requested) {
        .thread_blocks => |threads| if (threads != instance.threads) return null,
    };
    return .{ .name = Entry.name, .metadata = Entry.metadata };
}
