const descriptor_mod = @import("../../root.zig");
const indexing = @import("../../../root.zig").indexing;
const query_mod = descriptor_mod;

const Descriptor = descriptor_mod.Descriptor;
const GatherQuery = query_mod.GatherQuery;

pub fn select(query: GatherQuery) ?Descriptor {
    const instance = indexing.gather_8_f32;
    if (query.dtype != instance.dtype or query.index_dtype != instance.index_dtype or
        query.batches != instance.batches or query.outer != instance.outer or
        query.axis_size != instance.axis_size or query.gathered != instance.gathered or
        query.inner != instance.inner) return null;
    if (query.schedule) |requested| switch (requested) {
        .thread_blocks => |threads| if (threads != instance.threads) return null,
    };
    return .{ .name = indexing.Gather8F32.name, .metadata = indexing.Gather8F32.metadata };
}
