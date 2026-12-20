const gpu_abi = @import("gpu_abi");
const law = @import("../indexing.zig");
const model = @import("accy_kernel_model");
const domain = @import("library/domain.zig");

const Value = model.Value;
const DType = gpu_abi.DType;

pub const Layout = struct {
    outer: Value,
    n: Value,
    u: Value,
    inner: Value,
};

pub fn copyElement(
    k: anytype,
    source: Value,
    destination: Value,
    source_index: Value,
    destination_index: Value,
) !void {
    try k.storeIndex(try k.loadIndex(source, source_index), destination, destination_index);
}

pub fn staticLayout(k: anytype, geometry: @import("../indexing.zig").Geometry) !Layout {
    return .{
        .outer = try k.constantIndex(@intCast(geometry.o)),
        .n = try k.constantIndex(@intCast(geometry.n)),
        .u = try k.constantIndex(@intCast(geometry.u)),
        .inner = try k.constantIndex(@intCast(geometry.i)),
    };
}

pub fn clampIndex(k: anytype, loaded: Value, dtype: DType, n: Value) !Value {
    const upper = try originalUpperBound(k, dtype, n);
    const zero = try k.constantInt(dtype, 0);
    const nonnegative = if (dtype.isSignedInt())
        try k.select(try k.compare(.sge, loaded, zero), loaded, zero)
    else
        loaded;
    const clamped = try k.select(try k.compare(if (dtype.isUnsignedInt())
        .ugt
    else
        .sgt, nonnegative, upper), upper, nonnegative);
    return k.castIndex(clamped);
}

pub fn validIndex(k: anytype, loaded: Value, dtype: DType, n: Value) !Value {
    const false_value = try k.constantBool(false);
    const nonempty = try k.compare(.ugt, n, try k.constantIndex(0));
    const upper = try originalUpperBound(k, dtype, n);
    const in_upper = try k.compare(if (dtype.isUnsignedInt()) .ule else .sle, loaded, upper);
    const nonnegative = if (dtype.isSignedInt())
        try k.compare(.sge, loaded, try k.constantInt(dtype, 0))
    else
        try k.constantBool(true);
    return k.select(nonempty, try k.select(nonnegative, in_upper, false_value), false_value);
}

fn originalUpperBound(k: anytype, dtype: DType, n: Value) !Value {
    const maximum: i64 = @intCast(@min(try law.indexMaximum(dtype), law.address_element_limit));
    if (n.literalInt()) |extent| {
        if (extent >= 0) return k.constantInt(dtype, @min(@max(extent - 1, 0), maximum));
    }
    const last = try k.sub(n, try k.constantIndex(1));
    const nonnegative = try k.select(
        try k.compare(.ugt, n, try k.constantIndex(0)),
        last,
        try k.constantIndex(0),
    );
    const saturated = try k.min(nonnegative, try k.constantIndex(maximum));
    return k.cast(saturated, dtype);
}

pub const GatherPosition = struct {
    po: Value,
    update: Value,
    within: Value,
    index_offset: Value,

    pub fn init(k: anytype, element: Value, layout: Layout) !GatherPosition {
        const row = try domain.quotientIndex(k, element, layout.inner);
        const po = try domain.quotientIndex(k, row, layout.u);
        const u = try domain.remainderIndex(k, row, po, layout.u);
        const p = try domain.quotientIndex(k, po, layout.outer);
        return .{
            .po = po,
            .update = u,
            .within = try domain.remainderIndex(k, element, row, layout.inner),
            .index_offset = try domain.sumIndex(k, try domain.productIndex(k, p, layout.u), u),
        };
    }

    pub fn sourceRow(self: GatherPosition, k: anytype, selected: Value, layout: Layout) !Value {
        return domain.sumIndex(k, try domain.productIndex(k, self.po, layout.n), selected);
    }

    pub fn source(self: GatherPosition, k: anytype, selected: Value, layout: Layout) !Value {
        return domain.sumIndex(k, try domain.productIndex(k, try self.sourceRow(k, selected, layout), layout.inner), self.within);
    }
};

pub fn gatherSourceIndex(
    k: anytype,
    element: Value,
    indices: Value,
    index_dtype: DType,
    layout: Layout,
) !Value {
    const position = try GatherPosition.init(k, element, layout);
    const loaded = try k.loadIndex(indices, position.index_offset);
    return position.source(k, try clampIndex(k, loaded, index_dtype, layout.n), layout);
}

pub const Destination = struct {
    po: Value,
    p: Value,
    axis: Value,
    within: Value,

    pub fn init(k: anytype, element: Value, layout: Layout) !Destination {
        const row = try domain.quotientIndex(k, element, layout.inner);
        const po = try domain.quotientIndex(k, row, layout.n);
        return .{
            .po = po,
            .p = try domain.quotientIndex(k, po, layout.outer),
            .axis = try domain.remainderIndex(k, row, po, layout.n),
            .within = try domain.remainderIndex(k, element, row, layout.inner),
        };
    }

    pub fn indexOffset(self: Destination, k: anytype, update: Value, layout: Layout) !Value {
        return domain.sumIndex(k, try domain.productIndex(k, self.p, layout.u), update);
    }

    pub fn updateOffset(self: Destination, k: anytype, update: Value, layout: Layout) !Value {
        const row = try domain.sumIndex(k, try domain.productIndex(k, self.po, layout.u), update);
        return domain.sumIndex(k, try domain.productIndex(k, row, layout.inner), self.within);
    }
};

pub const AddMode = enum { copy, unique, fold };

pub const Stage = enum { copy, unique, fold, updates, clear, elect, write };
pub const UpdateAccess = enum { sequential, atomic };
pub const max_stage_count: u64 = 4;
pub const add_threads_attr_name = "accy.scatter_add.threads";
pub const set_threads_attr_name = "accy.scatter.threads";

pub fn setStages(geometry: law.Geometry) []const Stage {
    if (geometry.u == 0) return &.{.copy};
    return &.{ .copy, .clear, .elect, .write };
}

pub fn addStages(
    geometry: law.Geometry,
    dtype: DType,
    format: ?gpu_abi.ArtifactFormat,
) []const Stage {
    if (geometry.u == 0) return &.{.copy};
    if (geometry.u == 1) return &.{.unique};
    if (format != null and (dtype == .i32 or dtype == .u32)) return &.{ .copy, .updates };
    return &.{.fold};
}

pub fn stageStorageDType(stage: Stage, dtype: DType) DType {
    if ((stage == .copy or stage == .write) and (dtype == .f16 or dtype == .bf16)) return .u16;
    return dtype;
}

pub fn stageBinding(geometry: law.Geometry, stage: Stage) model.core.pipeline.StageBinding {
    const winner: model.core.pipeline.ValueRef = .{ .intermediate = 0 };
    return switch (stage) {
        .copy => .{
            .buffers = &.{ .{ .result = 0 }, .{ .operand = 0 } },
            .element_count = geometry.data_count,
            .output_access = .write_only,
        },
        .unique, .fold => .{
            .buffers = &.{ .{ .result = 0 }, .{ .operand = 0 }, .{ .operand = 1 }, .{ .operand = 2 } },
            .element_count = geometry.data_count,
            .output_access = .write_only,
        },
        .updates => .{
            .buffers = &.{ .{ .result = 0 }, .{ .operand = 1 }, .{ .operand = 2 } },
            .element_count = geometry.gathered_count,
            .output_access = .read_write,
        },
        .clear => .{
            .buffers = &.{winner},
            .element_count = geometry.winnerCount(),
            .output_access = .write_only,
        },
        .elect => .{
            .buffers = &.{ winner, .{ .operand = 1 } },
            .element_count = geometry.electionCount(),
            .output_access = .read_write,
        },
        .write => .{
            .buffers = &.{ .{ .result = 0 }, .{ .operand = 1 }, .{ .operand = 2 }, winner },
            .element_count = geometry.gathered_count,
            .output_access = .read_write,
        },
    };
}

pub const max_stage_buffer_count = 4;

pub const StageBuffers = struct {
    storage: [max_stage_buffer_count]DType,
    count: usize,

    pub fn slice(self: *const StageBuffers) []const DType {
        return self.storage[0..self.count];
    }
};

pub fn stageBuffers(stage: Stage, dtype: DType, index_dtype: DType) StageBuffers {
    const value = stageStorageDType(stage, dtype);
    return switch (stage) {
        .copy => .{ .storage = .{ value, value, undefined, undefined }, .count = 2 },
        .unique, .fold => .{ .storage = .{ value, value, index_dtype, value }, .count = 4 },
        .updates => .{ .storage = .{ value, index_dtype, value, undefined }, .count = 3 },
        .clear => .{ .storage = .{ .u32, undefined, undefined, undefined }, .count = 1 },
        .elect => .{ .storage = .{ .u32, index_dtype, undefined, undefined }, .count = 2 },
        .write => .{ .storage = .{ value, index_dtype, value, .u32 }, .count = 4 },
    };
}

pub fn emitStageElement(
    k: anytype,
    stage: Stage,
    element: Value,
    destination: Value,
    inputs: anytype,
    layout_source: anytype,
    dtype: DType,
    index_dtype: DType,
    access: UpdateAccess,
) !void {
    switch (stage) {
        .copy => try copyElement(k, inputs[0], destination, element, element),
        .clear => try k.storeIndex(try k.constantInt(.u32, 0), destination, element),
        .updates => try scatterAddUpdate(
            k,
            element,
            destination,
            inputs[0],
            inputs[1],
            index_dtype,
            try layout_source.layout(k),
            access,
        ),
        .unique, .fold => try k.storeIndex(try scatterAddValue(
            k,
            element,
            inputs[0],
            inputs[1],
            inputs[2],
            dtype,
            index_dtype,
            try layout_source.layout(k),
            if (stage == .unique) .unique else .fold,
        ), destination, element),
        .elect => try scatterElect(
            k,
            element,
            destination,
            inputs[0],
            index_dtype,
            try layout_source.layout(k),
            access,
        ),
        .write => try scatterWrite(
            k,
            element,
            destination,
            inputs[0],
            inputs[1],
            inputs[2],
            index_dtype,
            try layout_source.layout(k),
        ),
    }
}

fn winnerOrdinal(k: anytype, update: Value) !Value {
    return k.add(try k.cast(update, .u32), try k.constantInt(.u32, 1));
}

pub fn scatterElect(
    k: anytype,
    element: Value,
    winner: Value,
    indices: Value,
    index_dtype: DType,
    layout: Layout,
    access: UpdateAccess,
) !void {
    var rows = layout;
    rows.inner = try k.constantIndex(1);
    const position = try GatherPosition.init(k, element, rows);
    const loaded = try k.loadIndex(indices, position.index_offset);
    try k.guardDo(try validIndex(k, loaded, index_dtype, layout.n), .{
        .position = position,
        .loaded = loaded,
        .layout = layout,
        .index_dtype = index_dtype,
        .winner = winner,
        .access = access,
    }, struct {
        fn emit(inner: anytype, ctx: anytype) !void {
            const selected = try clampIndex(inner, ctx.loaded, ctx.index_dtype, ctx.layout.n);
            const row = try ctx.position.sourceRow(inner, selected, ctx.layout);
            const ordinal = try winnerOrdinal(inner, ctx.position.update);
            switch (ctx.access) {
                .atomic => _ = try inner.atomicRmw(.max, ordinal, ctx.winner, row),
                .sequential => {
                    const current = try inner.loadIndex(ctx.winner, row);
                    const higher = try inner.compare(.ugt, ordinal, current);
                    try inner.storeIndex(
                        try inner.select(higher, ordinal, current),
                        ctx.winner,
                        row,
                    );
                },
            }
        }
    }.emit);
}

pub fn scatterWrite(
    k: anytype,
    element: Value,
    destination: Value,
    indices: Value,
    updates: Value,
    winner: Value,
    index_dtype: DType,
    layout: Layout,
) !void {
    const position = try GatherPosition.init(k, element, layout);
    const loaded = try k.loadIndex(indices, position.index_offset);
    try k.guardDo(try validIndex(k, loaded, index_dtype, layout.n), .{
        .position = position,
        .loaded = loaded,
        .layout = layout,
        .index_dtype = index_dtype,
        .destination = destination,
        .updates = updates,
        .winner = winner,
        .element = element,
    }, struct {
        fn emit(inner: anytype, ctx: anytype) !void {
            const selected = try clampIndex(inner, ctx.loaded, ctx.index_dtype, ctx.layout.n);
            const row = try ctx.position.sourceRow(inner, selected, ctx.layout);
            const elected = try inner.loadIndex(ctx.winner, row);
            const ordinal = try winnerOrdinal(inner, ctx.position.update);
            try inner.guardDo(try inner.compare(.eq, elected, ordinal), .{
                .address = try ctx.position.source(inner, selected, ctx.layout),
                .updates = ctx.updates,
                .destination = ctx.destination,
                .element = ctx.element,
            }, struct {
                fn store(guarded: anytype, write: anytype) !void {
                    try copyElement(
                        guarded,
                        write.updates,
                        write.destination,
                        write.element,
                        write.address,
                    );
                }
            }.store);
        }
    }.emit);
}

pub fn scatterAddValue(
    k: anytype,
    element: Value,
    data: Value,
    indices: Value,
    updates: Value,
    dtype: DType,
    index_dtype: DType,
    layout: Layout,
    mode: AddMode,
) !Value {
    const base = try k.loadIndex(data, element);
    if (mode == .copy) return base;
    const widened = dtype == .f16 or dtype == .bf16;
    const initial = if (widened) try k.cast(base, .f32) else base;
    const context = .{
        .layout = layout,
        .destination = try Destination.init(k, element, layout),
        .indices = indices,
        .updates = updates,
        .index_dtype = index_dtype,
        .widened = widened,
    };
    const zero = try k.constantIndex(0);
    const result = if (mode == .unique)
        try AddFold.apply(k, zero, initial, context)
    else
        try k.fold(zero, layout.u, try k.constantIndex(1), initial, context, AddFold.apply);
    return if (widened) k.cast(result, dtype) else result;
}

const AddFold = struct {
    fn apply(k: anytype, position: Value, current: Value, ctx: anytype) !Value {
        const offset = try ctx.destination.indexOffset(k, position, ctx.layout);
        const loaded = try k.loadIndex(ctx.indices, offset);
        const valid = try validIndex(k, loaded, ctx.index_dtype, ctx.layout.n);
        const target = try clampIndex(k, loaded, ctx.index_dtype, ctx.layout.n);
        const matches = try k.select(
            valid,
            try k.compare(.eq, target, ctx.destination.axis),
            try k.constantBool(false),
        );
        const update_offset = try ctx.destination.updateOffset(k, position, ctx.layout);
        const update = try k.loadIndex(ctx.updates, update_offset);
        const candidate = if (ctx.widened) try k.cast(update, .f32) else update;
        const sum = try k.add(current, candidate);
        return k.select(matches, sum, current);
    }
};

pub fn scatterAddUpdate(
    k: anytype,
    element: Value,
    destination: Value,
    indices: Value,
    updates: Value,
    index_dtype: DType,
    layout: Layout,
    access: UpdateAccess,
) !void {
    const position = try GatherPosition.init(k, element, layout);
    const loaded = try k.loadIndex(indices, position.index_offset);
    const valid = try validIndex(k, loaded, index_dtype, layout.n);
    try k.guardDo(valid, .{
        .position = position,
        .loaded = loaded,
        .layout = layout,
        .index_dtype = index_dtype,
        .destination = destination,
        .updates = updates,
        .element = element,
        .access = access,
    }, struct {
        fn emit(inner: anytype, ctx: anytype) !void {
            const selected = try clampIndex(inner, ctx.loaded, ctx.index_dtype, ctx.layout.n);
            const address = try ctx.position.source(inner, selected, ctx.layout);
            const value = try inner.loadIndex(ctx.updates, ctx.element);
            switch (ctx.access) {
                .atomic => _ = try inner.atomicRmw(.add, value, ctx.destination, address),
                .sequential => {
                    const current = try inner.loadIndex(ctx.destination, address);
                    try inner.storeIndex(try inner.add(current, value), ctx.destination, address);
                },
            }
        }
    }.emit);
}
