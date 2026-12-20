const descriptor_mod = @import("../../root.zig");
const stencil = @import("../../../root.zig").stencil;
const query_mod = descriptor_mod;

const Descriptor = descriptor_mod.Descriptor;
const StencilQuery = query_mod.StencilQuery;

pub fn select(query: StencilQuery) ?Descriptor {
    const instance = stencil.window_2x3_r1_f32;
    if (query.kind != .window or query.dtype != instance.dtype or
        query.rows != instance.rows or query.cols != instance.cols or
        query.radius != instance.radius) return null;
    if (query.schedule) |requested| switch (requested) {
        .thread_blocks => |threads| if (threads.x != instance.threads.x or
            threads.y != instance.threads.y) return null,
    };
    return .{
        .name = stencil.Window2x3R1F32.name,
        .metadata = stencil.Window2x3R1F32.metadata,
    };
}
