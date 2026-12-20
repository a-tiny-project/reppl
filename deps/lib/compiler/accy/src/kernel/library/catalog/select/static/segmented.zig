const descriptor_mod = @import("../../root.zig");
const segmented = @import("../../../root.zig").segmented;
const query_mod = descriptor_mod;

const Descriptor = descriptor_mod.Descriptor;
const SegmentedQuery = query_mod.SegmentedQuery;

pub fn select(query: SegmentedQuery) ?Descriptor {
    const instance = segmented.segment_sum_4_f32;
    if (query.dtype != instance.dtype or query.segments != instance.segments or
        query.total != instance.total) return null;
    if (query.schedule) |requested| switch (requested) {
        .thread_blocks => |threads| if (threads != instance.threads) return null,
        .warp_blocks => return null,
    };
    return .{
        .name = segmented.SegmentSum4F32.name,
        .metadata = segmented.SegmentSum4F32.metadata,
    };
}
