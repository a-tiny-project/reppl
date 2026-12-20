const std = @import("std");
const gpu_abi = @import("gpu_abi");
const common = @import("common.zig");
const product_mod = @import("../model/root.zig");

const ElementwiseKernel = product_mod.ElementwiseKernel;
const ShapeKernel = product_mod.ShapeKernel;
const DotGeneralDescription = product_mod.DotGeneralDescription;
const ReductionDescription = product_mod.ReductionDescription;

pub const maximum_storage_bytes =
    common.kernel_root.Builder.Limits.borrowed_standard.kernel_name_bytes;

pub const max_spelled_ops = 8;

const NameBuffer = struct {
    bytes: [maximum_storage_bytes]u8 = undefined,
    len: usize = 0,

    fn print(self: *NameBuffer, comptime format: []const u8, args: anytype) void {
        const written = std.fmt.bufPrint(self.bytes[self.len..], format, args) catch unreachable;
        self.len += written.len;
    }

    fn finish(self: *const NameBuffer, allocator: std.mem.Allocator) ![]u8 {
        return allocator.dupe(u8, self.bytes[0..self.len]);
    }
};

fn formatName(allocator: std.mem.Allocator, comptime format: []const u8, args: anytype) ![]u8 {
    var name: NameBuffer = .{};
    name.print(format, args);
    return name.finish(allocator);
}

const elementwise_prefix = "accy_choir_elementwise";
const spelled_count_format = "_n{d}";
const work_item_format = "_{d}";
const vector_suffix = "_v4";

pub fn elementwiseVector(
    allocator: std.mem.Allocator,
    kinds: []const ElementwiseKernel,
    work_item_id: usize,
) common.LoweringError![]u8 {
    var name = try elementwiseName(kinds, work_item_id);
    name.print(vector_suffix, .{});
    return name.finish(allocator);
}

pub fn elementwise(
    allocator: std.mem.Allocator,
    kinds: []const ElementwiseKernel,
    work_item_id: usize,
) common.LoweringError![]u8 {
    const name = try elementwiseName(kinds, work_item_id);
    return name.finish(allocator);
}

fn elementwiseName(kinds: []const ElementwiseKernel, work_item_id: usize) !NameBuffer {
    if (kinds.len == 0) return error.UnsupportedOperation;
    var name: NameBuffer = .{};
    name.print(elementwise_prefix, .{});
    for (kinds[0..@min(kinds.len, max_spelled_ops)]) |kind| name.print("_{s}", .{@tagName(kind)});
    if (kinds.len > max_spelled_ops) name.print(spelled_count_format, .{kinds.len});
    name.print(work_item_format, .{work_item_id});
    return name;
}

const shape_format = "accy_choir_shape_{s}_{d}";

pub fn shape(
    allocator: std.mem.Allocator,
    kind: ShapeKernel,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(allocator, shape_format, .{ @tagName(kind), work_item_id });
}

const dot_format = "accy_choir_dot_general_{s}_{d}x{d}x{d}_{d}";

pub fn dotGeneral(
    allocator: std.mem.Allocator,
    desc: DotGeneralDescription,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        dot_format,
        .{ @tagName(desc.input_dtype), desc.dims.m, desc.dims.n, desc.dims.k, work_item_id },
    );
}

const dot_fused_prefix = "accy_choir_dot_general";
const dot_fused_tiled_prefix_format = "accy_choir_dot_general_tiled{d}x{d}x{d}";
const dot_fused_mma_prefix_format = "accy_choir_dot_general_tf32mma{d}x{d}x{d}";
const dot_fused_suffix_format = "_{s}_{d}x{d}x{d}_{d}";

pub fn dotGeneralFused(
    allocator: std.mem.Allocator,
    desc: DotGeneralDescription,
    work: anytype,
    tile: ?product_mod.DotGeneralBlockTile,
    work_item_id: usize,
) common.LoweringError![]u8 {
    var name: NameBuffer = .{};
    if (tile) |value| {
        name.print(dot_fused_tiled_prefix_format, .{ value.bm, value.bn, value.bk });
    } else {
        name.print(dot_fused_prefix, .{});
    }
    try appendFused(&name, desc, work, work_item_id);
    return name.finish(allocator);
}

fn appendFused(
    name: *NameBuffer,
    desc: DotGeneralDescription,
    work: anytype,
    work_item_id: usize,
) !void {
    const epilogue = work.ops[1..];
    for (epilogue[0..@min(epilogue.len, max_spelled_ops)]) |op| {
        const mnemonic = op.name.name;
        const start = if (std.mem.lastIndexOfScalar(u8, mnemonic, '.')) |dot| dot + 1 else 0;
        const kind = std.meta.stringToEnum(ElementwiseKernel, mnemonic[start..]) orelse
            return error.UnsupportedOperation;
        name.print("_{s}", .{@tagName(kind)});
    }
    if (epilogue.len > max_spelled_ops) name.print(spelled_count_format, .{epilogue.len});
    name.print(
        dot_fused_suffix_format,
        .{ @tagName(desc.input_dtype), desc.dims.m, desc.dims.n, desc.dims.k, work_item_id },
    );
}

const dot_tiled_format = "accy_choir_dot_general_tiled{d}x{d}x{d}_{s}_{d}x{d}x{d}_{d}";

pub fn dotGeneralTiled(
    allocator: std.mem.Allocator,
    desc: DotGeneralDescription,
    tile: product_mod.DotGeneralBlockTile,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        dot_tiled_format,
        .{
            tile.bm,
            tile.bn,
            tile.bk,
            @tagName(desc.input_dtype),
            desc.dims.m,
            desc.dims.n,
            desc.dims.k,
            work_item_id,
        },
    );
}

const reduction_fused_format = "accy_choir_reduction_{s}_fused{d}_rank{d}_axis{d}_{s}_{d}";

pub fn reductionFused(
    allocator: std.mem.Allocator,
    desc: ReductionDescription,
    prologue_ops: usize,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        reduction_fused_format,
        .{
            @tagName(desc.kind),
            prologue_ops,
            desc.dims.input_rank,
            desc.dims.axis,
            @tagName(desc.input_dtype),
            work_item_id,
        },
    );
}

const reduction_warp_rows_format = "accy_choir_reduction_{s}_warprows_fused{d}_{s}_{d}";

pub fn reductionWarpRows(
    allocator: std.mem.Allocator,
    desc: ReductionDescription,
    prologue_ops: usize,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        reduction_warp_rows_format,
        .{ @tagName(desc.kind), prologue_ops, @tagName(desc.input_dtype), work_item_id },
    );
}

const iterate_format = "accy_choir_iterate{d}_cap{d}_f32_{d}";

pub fn iterate(
    allocator: std.mem.Allocator,
    carry_count: usize,
    max_iters: i64,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(allocator, iterate_format, .{ carry_count, max_iters, work_item_id });
}

const scan_lookback_format = "accy_choir_scan_lookback_{d}x{d}_{s}_{d}";

pub fn scanLookback(
    allocator: std.mem.Allocator,
    total: u64,
    blocks: u32,
    dtype: gpu_abi.DType,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(allocator, scan_lookback_format, .{ total, blocks, @tagName(dtype), work_item_id });
}

const scan_serial_format = "accy_choir_scan_serial_{d}_{s}_{d}";

pub fn scanSerial(
    allocator: std.mem.Allocator,
    total: u64,
    dtype: gpu_abi.DType,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(allocator, scan_serial_format, .{ total, @tagName(dtype), work_item_id });
}

const flash_attention_format = "accy_choir_flash_attention_{d}x{d}_f32_{d}";

pub fn flashAttention(
    allocator: std.mem.Allocator,
    seq: u32,
    head_dim: u32,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(allocator, flash_attention_format, .{ seq, head_dim, work_item_id });
}

const flash_attention_serial_format = "accy_choir_flash_attention_serial_{d}x{d}_f32_{d}";

pub fn flashAttentionSerial(
    allocator: std.mem.Allocator,
    seq: u32,
    head_dim: u32,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(allocator, flash_attention_serial_format, .{ seq, head_dim, work_item_id });
}

const row_pipeline_format = "accy_choir_row_pipeline{d}_t{d}_ops{d}_f32_{d}";

pub fn rowPipeline(
    allocator: std.mem.Allocator,
    reduce_count: usize,
    threads: u32,
    op_count: usize,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        row_pipeline_format,
        .{ reduce_count, threads, op_count, work_item_id },
    );
}

const row_pipeline_serial_format = "accy_choir_row_pipeline_serial{d}_ops{d}_f32_{d}";

pub fn rowPipelineSerial(
    allocator: std.mem.Allocator,
    reduce_count: usize,
    op_count: usize,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        row_pipeline_serial_format,
        .{ reduce_count, op_count, work_item_id },
    );
}

const reduction_concat_format = "accy_choir_reduction_concat{d}_warprows_{s}_{d}";

pub fn reductionConcat(
    allocator: std.mem.Allocator,
    desc: ReductionDescription,
    group: usize,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        reduction_concat_format,
        .{ group, @tagName(desc.input_dtype), work_item_id },
    );
}

const dot_mma_format = "accy_choir_dot_general_tf32mma{d}x{d}x{d}_{s}_{d}x{d}x{d}_{d}";

pub fn dotGeneralMma(
    allocator: std.mem.Allocator,
    desc: DotGeneralDescription,
    tile: product_mod.DotGeneralMmaTile,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        dot_mma_format,
        .{
            tile.bm,
            tile.bn,
            tile.bk,
            @tagName(desc.input_dtype),
            desc.dims.m,
            desc.dims.n,
            desc.dims.k,
            work_item_id,
        },
    );
}

pub fn dotGeneralFusedMma(
    allocator: std.mem.Allocator,
    desc: DotGeneralDescription,
    work: anytype,
    tile: product_mod.DotGeneralMmaTile,
    work_item_id: usize,
) common.LoweringError![]u8 {
    var name: NameBuffer = .{};
    name.print(dot_fused_mma_prefix_format, .{ tile.bm, tile.bn, tile.bk });
    try appendFused(&name, desc, work, work_item_id);
    return name.finish(allocator);
}

const reduction_format = "accy_choir_reduction_{s}_rank{d}_axis{d}_{s}_{d}";

pub fn reduction(
    allocator: std.mem.Allocator,
    desc: ReductionDescription,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        reduction_format,
        .{
            @tagName(desc.kind),
            desc.dims.input_rank,
            desc.dims.axis,
            @tagName(desc.input_dtype),
            work_item_id,
        },
    );
}

const reduction_single_block_format = "accy_choir_reduction_block{d}_{s}_{d}_{s}_{d}";

pub fn reductionSingleBlock(
    allocator: std.mem.Allocator,
    desc: ReductionDescription,
    threads: u32,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        reduction_single_block_format,
        .{
            threads,
            @tagName(desc.kind),
            desc.dims.input_element_count,
            @tagName(desc.input_dtype),
            work_item_id,
        },
    );
}

const reduction_atomic_format = "accy_choir_reduction_atomic{d}x{d}_{s}_{d}_{s}_{d}";

pub fn reductionAtomic(
    allocator: std.mem.Allocator,
    desc: ReductionDescription,
    plan: product_mod.ReductionAtomicPlan,
    work_item_id: usize,
) common.LoweringError![]u8 {
    return formatName(
        allocator,
        reduction_atomic_format,
        .{
            plan.blocks,
            plan.threads,
            @tagName(desc.kind),
            desc.dims.input_element_count,
            @tagName(desc.input_dtype),
            work_item_id,
        },
    );
}

fn widest(comptime T: type) T {
    return switch (@typeInfo(T).int.signedness) {
        .signed => std.math.minInt(T),
        .unsigned => std.math.maxInt(T),
    };
}

fn repeated(comptime text: []const u8, comptime count: usize) []const u8 {
    comptime var bytes: [text.len * count]u8 = undefined;
    inline for (0..count) |index| @memcpy(bytes[index * text.len ..][0..text.len], text);
    const final = bytes;
    return &final;
}

fn longestTag(comptime E: type) []const u8 {
    comptime var len: usize = 0;
    inline for (std.meta.fieldNames(E)) |field| len = @max(len, field.len);
    return repeated("x", len);
}

const spelled_ops_bytes = max_spelled_ops * ("_".len + longestTag(ElementwiseKernel).len) +
    std.fmt.count(spelled_count_format, .{widest(usize)});

fn fieldType(comptime T: type, comptime path: []const []const u8) type {
    var current = T;
    for (path) |field| current = @FieldType(current, field);
    return current;
}

fn widestField(comptime T: type, comptime path: []const []const u8) fieldType(T, path) {
    return widest(fieldType(T, path));
}

fn longestField(comptime T: type, comptime path: []const []const u8) []const u8 {
    return longestTag(fieldType(T, path));
}

const work_item = widest(usize);
const dot_dtype = longestField(DotGeneralDescription, &.{"input_dtype"});
const dot_m = widestField(DotGeneralDescription, &.{ "dims", "m" });
const dot_n = widestField(DotGeneralDescription, &.{ "dims", "n" });
const dot_k = widestField(DotGeneralDescription, &.{ "dims", "k" });
const block_bm = widestField(product_mod.DotGeneralBlockTile, &.{"bm"});
const block_bn = widestField(product_mod.DotGeneralBlockTile, &.{"bn"});
const block_bk = widestField(product_mod.DotGeneralBlockTile, &.{"bk"});
const mma_bm = widestField(product_mod.DotGeneralMmaTile, &.{"bm"});
const mma_bn = widestField(product_mod.DotGeneralMmaTile, &.{"bn"});
const mma_bk = widestField(product_mod.DotGeneralMmaTile, &.{"bk"});
const reduce_kind = longestField(ReductionDescription, &.{"kind"});
const reduce_dtype = longestField(ReductionDescription, &.{"input_dtype"});
const reduce_rank = widestField(ReductionDescription, &.{ "dims", "input_rank" });
const reduce_axis = widestField(ReductionDescription, &.{ "dims", "axis" });
const reduce_elements = widestField(ReductionDescription, &.{ "dims", "input_element_count" });
const atomic_blocks = widestField(product_mod.ReductionAtomicPlan, &.{"blocks"});
const atomic_threads = widestField(product_mod.ReductionAtomicPlan, &.{"threads"});
const dot_suffix = .{ dot_dtype, dot_m, dot_n, dot_k, work_item };

comptime {
    const longest = [_]usize{
        elementwise_prefix.len + spelled_ops_bytes +
            std.fmt.count(work_item_format, .{work_item}) + vector_suffix.len,
        std.fmt.count(shape_format, .{ longestTag(ShapeKernel), work_item }),
        std.fmt.count(dot_format, dot_suffix),
        @max(
            dot_fused_prefix.len,
            std.fmt.count(dot_fused_tiled_prefix_format, .{ block_bm, block_bn, block_bk }),
            std.fmt.count(dot_fused_mma_prefix_format, .{ mma_bm, mma_bn, mma_bk }),
        ) + spelled_ops_bytes + std.fmt.count(dot_fused_suffix_format, dot_suffix),
        std.fmt.count(dot_tiled_format, .{ block_bm, block_bn, block_bk } ++ dot_suffix),
        std.fmt.count(dot_mma_format, .{ mma_bm, mma_bn, mma_bk } ++ dot_suffix),
        std.fmt.count(
            reduction_fused_format,
            .{ reduce_kind, widest(usize), reduce_rank, reduce_axis, reduce_dtype, work_item },
        ),
        std.fmt.count(
            reduction_warp_rows_format,
            .{ reduce_kind, widest(usize), reduce_dtype, work_item },
        ),
        std.fmt.count(
            reduction_concat_format,
            .{ widest(usize), reduce_dtype, work_item },
        ),
        std.fmt.count(
            reduction_format,
            .{ reduce_kind, reduce_rank, reduce_axis, reduce_dtype, work_item },
        ),
        std.fmt.count(
            reduction_single_block_format,
            .{ widest(u32), reduce_kind, reduce_elements, reduce_dtype, work_item },
        ),
        std.fmt.count(
            reduction_atomic_format,
            .{
                atomic_blocks, atomic_threads, reduce_kind, reduce_elements, reduce_dtype,
                work_item,
            },
        ),
        std.fmt.count(iterate_format, .{ widest(usize), widest(i64), work_item }),
        std.fmt.count(scan_lookback_format, .{ widest(u64), widest(u32), longestTag(gpu_abi.DType), work_item }),
        std.fmt.count(scan_serial_format, .{ widest(u64), longestTag(gpu_abi.DType), work_item }),
        std.fmt.count(flash_attention_format, .{ widest(u32), widest(u32), work_item }),
        std.fmt.count(flash_attention_serial_format, .{ widest(u32), widest(u32), work_item }),
        std.fmt.count(
            row_pipeline_format,
            .{ widest(usize), widest(u32), widest(usize), work_item },
        ),
        std.fmt.count(row_pipeline_serial_format, .{ widest(usize), widest(usize), work_item }),
    };
    for (longest) |bytes| std.debug.assert(bytes <= maximum_storage_bytes);
}

const testing = std.testing;
const test_dot: DotGeneralDescription = .{
    .input_dtype = .f32,
    .output_dtype = .f32,
    .dims = .{ .m = 4, .n = 8, .k = 16 },
};
const test_reduction: ReductionDescription = .{
    .kind = .sum,
    .input_dtype = .f32,
    .output_dtype = .f32,
    .dims = .{ .input_rank = 2, .axis = 1, .input_element_count = 32, .output_element_count = 4 },
    .init = .{ .constant = .{ .f32 = 0 } },
};
const TestOp = struct { name: struct { name: []const u8 } };

fn checkName(comptime make: anytype, args: anytype, expected: []const u8) !void {
    var counter = testing.FailingAllocator.init(testing.allocator, .{});
    const normal = try @call(.auto, make, .{counter.allocator()} ++ args);
    defer counter.allocator().free(normal);
    try testing.expectEqualStrings(expected, normal);
    try testing.expectEqual(@as(usize, 1), counter.allocations);
    try testing.expectEqual(expected.len, counter.allocated_bytes);

    var bytes: [maximum_storage_bytes]u8 = undefined;
    var buffer = std.heap.FixedBufferAllocator.init(bytes[0..expected.len]);
    const base = buffer.allocator();
    const vtable: std.mem.Allocator.VTable = .{
        .alloc = base.vtable.alloc,
        .resize = std.mem.Allocator.noResize,
        .remap = std.mem.Allocator.noRemap,
        .free = std.mem.Allocator.noFree,
    };
    const allocator: std.mem.Allocator = .{ .ptr = base.ptr, .vtable = &vtable };
    const bounded = try @call(.auto, make, .{allocator} ++ args);
    try testing.expectEqualStrings(expected, bounded);
    try testing.expectEqual(expected.len, buffer.end_index);
    var failing = testing.FailingAllocator.init(testing.allocator, .{ .fail_index = 0 });
    try testing.expectError(error.OutOfMemory, @call(.auto, make, .{failing.allocator()} ++ args));
}
