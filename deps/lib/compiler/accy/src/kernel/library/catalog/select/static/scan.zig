const descriptor_mod = @import("../../root.zig");
const scan = @import("../../../root.zig").scan;
const query_mod = descriptor_mod;

const Descriptor = descriptor_mod.Descriptor;
const ScanQuery = query_mod.ScanQuery;

pub fn select(query: ScanQuery) ?Descriptor {
    const instance = scan.prefix_sum_8_f32;
    if (query.dtype != instance.dtype or query.extent != instance.extent) return null;
    if (scan.PrefixSumMode.fromOperation(query.kind) != instance.mode) return null;
    if (query.schedule) |requested| switch (requested) {
        .thread_blocks => |threads| if (threads != instance.threads) return null,
    };
    return .{ .name = scan.PrefixSum8F32.name, .metadata = scan.PrefixSum8F32.metadata };
}
