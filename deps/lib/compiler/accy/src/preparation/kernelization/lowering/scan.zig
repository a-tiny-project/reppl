const std = @import("std");
const choir = @import("choir");
const gpu_abi = @import("gpu_abi");
const alloc_fixed = @import("alloc_fixed");
const generated_abi = @import("abi.zig");
const generated_builder = @import("builder.zig");
const common = @import("common.zig");
const generated_guard = @import("guard.zig");
const generated_name = @import("name.zig");
const generated_schedule = @import("schedule.zig");
const preparation = @import("../../root.zig");

const ir = common.ir;
const dialect_mod = common.dialect_mod;
const kernel_root = common.kernel_root;
const bufferization = common.bufferization;
const kernelization_model = @import("../model/root.zig");
const schedule_planning = common.schedule_planning;
const target_facts = preparation.target;
const bufferSlotById = common.bufferSlotById;
const externalInputIndex = common.externalInputIndex;
const isName = common.isName;

const LoweredKernel = kernelization_model.BuildingKernel;
const Schedule = target_facts.GeneratedScanSchedule;

const block_schedules = target_facts.generated_scan_block_schedules;

pub const schedule_version: u32 = 3;
pub const max_schedule_candidates = block_schedules.len;

pub fn scheduleCandidates(
    total: u64,
    dtype: gpu_abi.DType,
    format: ?gpu_abi.ArtifactFormat,
    buffer: *[max_schedule_candidates]Schedule,
) []const Schedule {
    if (target_facts.generatedScanBlockProgress(format) != .resident_ticket_order) {
        return buffer[0..0];
    }
    var count: usize = 0;
    for ([_]bool{ true, false }) |exact| {
        for (block_schedules) |schedule| {
            if (!scheduleViable(schedule, total, dtype)) continue;
            if ((total % target_facts.generatedScanTile(schedule) == 0) != exact) continue;
            buffer[count] = schedule;
            count += 1;
        }
    }
    return buffer[0..count];
}

const tile_shared_bytes_max: u64 = 32 * 1024;

fn scheduleViable(schedule: Schedule, total: u64, dtype: gpu_abi.DType) bool {
    const tile = target_facts.generatedScanTile(schedule);
    if (total < tile) return false;
    if (tile * target_facts.generatedScanElementBytes(dtype) > tile_shared_bytes_max) return false;
    const blocks = std.math.divCeil(u64, total, tile) catch unreachable;
    return std.math.cast(u32, blocks) != null;
}

const ScanDescription = struct {
    dtype: gpu_abi.DType,
    total: u64,
    blocks: u32,
    input: *ir.Value,
    scratch: ?*ir.Value,
    scratch_words: u64,
};

const BlockPass = enum { lookback, aggregate, rescan };

const BlockScanContext = struct {
    abi: generated_abi.Flat,
    dtype: gpu_abi.DType,
    total: u64,
    blocks: u32,
    input_index: usize,
    scratch_index: ?usize,
};

fn BlockScanBodyType(
    comptime scan_threads: u32,
    comptime scan_items: u32,
    comptime pass: BlockPass,
) type {
    return struct {
        fn emit(logical: anytype, ctx: BlockScanContext) !void {
            try emitBlockScanBodyScheduled(scan_threads, scan_items, pass, logical, ctx);
        }
    };
}

pub fn lower(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    format: ?gpu_abi.ArtifactFormat,
    numerical_profile: target_facts.NumericalProfile,
    scan_schedules: ?[]const u8,
    refusal: *?choir.passes.PassCause,
) common.LoweringError!LoweredKernel {
    const desc = try scanDescriptionForWork(work, refusal);

    const input_dtypes = allocator.alloc(
        gpu_abi.DType,
        outline.inputCount(),
    ) catch return error.OutOfMemory;
    defer allocator.free(input_dtypes);
    for (outline.input_slot_ids, 0..) |slot_id, index| {
        const slot = bufferSlotById(buffer_plan, slot_id) orelse return error.InvalidArtifact;
        input_dtypes[index] = slot.dtype;
    }

    var abi = try generated_abi.flatTyped(allocator, desc.dtype, input_dtypes);
    defer abi.deinit(allocator);

    const block_scan_allowed = !desc.dtype.isFloat() or
        numerical_profile.permitsReductionOrder(.topology_ring_or_tree);
    if (block_scan_allowed and target_facts.generatedScanBlockProgress(format) == .resident_ticket_order) {
        if (scan_schedules) |encoded| {
            if (try target_facts.resolveGeneratedScanSchedule(encoded, desc.total)) |schedule| {
                if (scheduleViable(schedule, desc.total, desc.dtype)) {
                    if (try lowerBlockScanSchedule(
                        schedule,
                        allocator,
                        ir_ctx,
                        outline,
                        work,
                        buffer_plan,
                        desc,
                        abi,
                    )) |lowered| {
                        return lowered;
                    }
                }
            }
        }
        var candidate_buffer: [max_schedule_candidates]Schedule = undefined;
        for (scheduleCandidates(desc.total, desc.dtype, format, &candidate_buffer)) |schedule| {
            if (try lowerBlockScanSchedule(
                schedule,
                allocator,
                ir_ctx,
                outline,
                work,
                buffer_plan,
                desc,
                abi,
            )) |lowered| {
                return lowered;
            }
        }
    }

    const entry_name = try generated_name.scanSerial(allocator, desc.total, desc.dtype, work.id);
    errdefer allocator.free(entry_name);
    return generated_builder.withoutLaunch(
        allocator,
        ir_ctx,
        work.id,
        entry_name,
        abi.params(),
        generated_schedule.flat(),
        .{
            .abi = abi,
            .allocator = allocator,
            .desc = desc,
            .outline = outline,
            .buffer_plan = buffer_plan,
        },
        emitSerialScanBody,
    );
}

fn scanDescriptionForWork(
    work: schedule_planning.ScheduleWorkItem,
    refusal: *?choir.passes.PassCause,
) common.LoweringError!ScanDescription {
    if (work.kind != .scan) return error.UnsupportedOperation;
    if (work.ops.len != 1) return error.UnsupportedOperation;
    const op = work.ops[0];
    if (!isName(op.name.name, dialect_mod.AccyDialect.CumsumOp.operation_name)) {
        return error.UnsupportedOperation;
    }

    const axis_attr = op.getAttrAs(ir.Attribute.IntegerAttr, "axis") orelse
        return error.InvalidArtifact;
    if (axis_attr.getValue() != 0) return error.UnsupportedOperation;

    const input = op.getOperand(0) orelse return error.InvalidArtifact;
    var dims_arena_buffer: [256]u8 = undefined;
    var dims_arena = alloc_fixed.FixedBuffer.init(dims_arena_buffer[0..]);
    const input_type = dialect_mod.decodeTensorType(
        dims_arena.allocator(),
        input.type,
    ) catch return error.InvalidArtifact;
    switch (input_type.dtype) {
        .f32, .f64, .i32, .u32, .i64, .u64 => {},
        else => {
            var buffer: [192]u8 = undefined;
            const message = std.fmt.bufPrint(&buffer, "scan of {s}: scan lowering admits f32, f64, i32, u32, i64 and u64", .{@tagName(input_type.dtype)}) catch unreachable;
            refusal.* = choir.passes.PassCause.of(.{ .err = error.CapabilityMismatch, .operation = op, .message = message });
            return error.CapabilityMismatch;
        },
    }
    if (input_type.dims.len != 1) return error.UnsupportedOperation;
    if (input_type.dims[0] < 1) return error.UnsupportedOperation;
    const dtype = input_type.dtype;
    const total: u64 = @intCast(input_type.dims[0]);
    const scratch = op.getOperand(1);
    var scratch_words: u64 = 0;
    if (scratch) |scratch_value| {
        dims_arena.reset();
        const scratch_type = dialect_mod.decodeTensorType(
            dims_arena.allocator(),
            scratch_value.type,
        ) catch return error.InvalidArtifact;
        if (scratch_type.dtype != target_facts.generatedScanScratchDType(dtype) or
            scratch_type.dims.len != 1)
        {
            return error.InvalidArtifact;
        }
        scratch_words = std.math.cast(u64, scratch_type.dims[0]) orelse
            return error.InvalidArtifact;
    }
    return .{
        .dtype = dtype,
        .total = total,
        .blocks = 0,
        .input = input,
        .scratch = scratch,
        .scratch_words = scratch_words,
    };
}

fn lowerBlockScanSchedule(
    schedule: Schedule,
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    desc: ScanDescription,
    abi: generated_abi.Flat,
) common.LoweringError!?LoweredKernel {
    inline for (block_schedules) |candidate| {
        if (candidate.threads == schedule.threads and candidate.items == schedule.items) {
            return lowerBlockScan(
                candidate.threads,
                candidate.items,
                BlockScanBodyType(candidate.threads, candidate.items, .lookback).emit,
                allocator,
                ir_ctx,
                outline,
                work,
                buffer_plan,
                desc,
                abi,
            );
        }
    }
    return null;
}

fn lowerBlockScan(
    comptime scan_threads: u32,
    comptime scan_items: u32,
    comptime emit_body: anytype,
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    desc: ScanDescription,
    abi: generated_abi.Flat,
) common.LoweringError!?LoweredKernel {
    const scan_tile = scan_threads * scan_items;
    const block_count = std.math.divCeil(u64, desc.total, scan_tile) catch unreachable;
    const blocks = std.math.cast(u32, block_count) orelse return error.UnsupportedOperation;
    var scheduled_desc = desc;
    scheduled_desc.blocks = blocks;
    if (blocks == 1) {
        scheduled_desc.scratch = null;
    } else if (scheduled_desc.scratch == null) {
        return null;
    } else {
        const needed = target_facts.generatedScanScratchWordsForBlocks(blocks);
        if (scheduled_desc.scratch_words < needed) return error.InvalidArtifact;
    }

    const input_slot = buffer_plan.getSlot(desc.input) orelse return error.UnsupportedOperation;
    const input_index = externalInputIndex(outline, input_slot.id) orelse
        return error.UnsupportedOperation;
    var scratch_index: ?usize = null;
    if (scheduled_desc.scratch) |scratch_ir| {
        const scratch_slot = buffer_plan.getSlot(scratch_ir) orelse
            return error.UnsupportedOperation;
        scratch_index = externalInputIndex(outline, scratch_slot.id) orelse
            return error.UnsupportedOperation;
    }

    const entry_name = try generated_name.scanLookback(
        allocator,
        scheduled_desc.total,
        scheduled_desc.blocks,
        scheduled_desc.dtype,
        work.id,
    );
    errdefer allocator.free(entry_name);
    var lowered = try generated_builder.withoutLaunch(
        allocator,
        ir_ctx,
        work.id,
        entry_name,
        abi.params(),
        generated_schedule.flatThreads(scan_threads),
        BlockScanContext{
            .abi = abi,
            .dtype = scheduled_desc.dtype,
            .total = scheduled_desc.total,
            .blocks = scheduled_desc.blocks,
            .input_index = input_index,
            .scratch_index = scratch_index,
        },
        emit_body,
    );
    lowered.body = .{ .scan = .{
        .blocks = scheduled_desc.blocks,
        .threads = scan_threads,
        .items = scan_items,
    } };
    if (scheduled_desc.scratch != null) lowered.scratch_fill_pattern = 0;
    return lowered;
}

fn claim_scan_block(inner: anytype, guard_ctx: anytype) !void {
    const bid = try inner.atomicRmw(
        .add,
        guard_ctx.one,
        guard_ctx.scratch,
        guard_ctx.zero,
    );
    try inner.storeIndex(bid, guard_ctx.bid_share, guard_ctx.zero);
}

fn initialize_single_scan_block(inner: anytype, guard_ctx: anytype) !void {
    try inner.storeIndex(guard_ctx.zero_u, guard_ctx.bid_share, guard_ctx.zero);
}

fn store_scan_warp_sum(inner: anytype, guard_ctx: anytype) !void {
    try inner.storeIndex(guard_ctx.value, guard_ctx.warp_sums, guard_ctx.warp);
}

fn store_scan_aggregate(inner: anytype, guard_ctx: anytype) !void {
    try inner.storeIndex(guard_ctx.bits, guard_ctx.scratch, guard_ctx.index);
}

fn publish_scan_lookback(inner: anytype, guard_ctx: anytype) !void {
    const total_bits = try toWord(inner, guard_ctx.block_total, guard_ctx.dtype);
    try inner.storeIndex(
        total_bits,
        guard_ctx.scratch,
        try inner.add(guard_ctx.partial_base, guard_ctx.bid),
    );
    try inner.fence(.device);
    _ = try inner.atomicRmw(
        .add,
        guard_ctx.one_u,
        guard_ctx.scratch,
        try inner.add(guard_ctx.status_base, guard_ctx.bid),
    );

    const index_type = guard_ctx.bid.valueType();
    const prefix_type = guard_ctx.zero_f.valueType();
    const one = try inner.constantIndex(1);
    var find = try inner.whileScope(
        &.{ guard_ctx.bid, guard_ctx.zero, guard_ctx.zero_f },
        &.{ index_type, index_type, prefix_type },
    );
    errdefer find.abort();
    const remaining = find.beforeArg(0) orelse return error.UnsupportedOperation;
    const start = find.beforeArg(1) orelse return error.UnsupportedOperation;
    const base = find.beforeArg(2) orelse return error.UnsupportedOperation;
    const keep_going = try inner.compare(.gt, remaining, guard_ctx.zero);
    try find.condition(keep_going, &.{ remaining, start, base });

    const body_remaining = find.afterArg(0) orelse return error.UnsupportedOperation;
    const body_start = find.afterArg(1) orelse return error.UnsupportedOperation;
    const body_base = find.afterArg(2) orelse return error.UnsupportedOperation;
    const body_j = try inner.sub(body_remaining, one);
    const status_index = try inner.add(guard_ctx.status_base, body_j);

    var spin = try inner.whileScope(&.{guard_ctx.zero_u}, &.{guard_ctx.zero_u.valueType()});
    errdefer spin.abort();
    _ = spin.beforeArg(0) orelse return error.UnsupportedOperation;
    const observed = try inner.atomicRmw(.add, guard_ctx.zero_u, guard_ctx.scratch, status_index);
    const still_waiting = try inner.compare(.eq, observed, guard_ctx.zero_u);
    try spin.condition(still_waiting, &.{observed});
    const spin_after = spin.afterArg(0) orelse return error.UnsupportedOperation;
    try spin.leave(&.{spin_after});
    const status = spin.result(0) orelse return error.UnsupportedOperation;

    try inner.fence(.device);
    const done = try inner.compare(.eq, status, try inner.constantInt(guard_ctx.word, 2));
    const inclusive_bits = try inner.loadIndex(
        guard_ctx.scratch,
        try inner.add(guard_ctx.inclusive_base, body_j),
    );
    const inclusive = try fromWord(inner, inclusive_bits, guard_ctx.dtype);
    const next_remaining = try inner.select(done, guard_ctx.zero, body_j);
    const next_start = try inner.select(done, body_remaining, body_start);
    const next_base = try inner.select(done, inclusive, body_base);
    try find.leave(&.{ next_remaining, next_start, next_base });

    const fold_start = find.result(1) orelse return error.UnsupportedOperation;
    const fold_base = find.result(2) orelse return error.UnsupportedOperation;
    var fold = try inner.forScope(fold_start, guard_ctx.bid, one, &.{fold_base}, &.{prefix_type});
    errdefer fold.abort();
    const m = fold.inductionVar();
    const running = fold.iterArg(0) orelse return error.UnsupportedOperation;
    const partial_bits = try inner.loadIndex(
        guard_ctx.scratch,
        try inner.add(guard_ctx.partial_base, m),
    );
    const folded = try inner.add(running, try fromWord(inner, partial_bits, guard_ctx.dtype));
    try fold.leave(&.{folded});
    const exclusive_prefix = fold.result(0) orelse return error.UnsupportedOperation;

    const inclusive_total = try inner.add(exclusive_prefix, guard_ctx.block_total);
    const inclusive_total_bits = try toWord(inner, inclusive_total, guard_ctx.dtype);
    try inner.storeIndex(
        inclusive_total_bits,
        guard_ctx.scratch,
        try inner.add(guard_ctx.inclusive_base, guard_ctx.bid),
    );
    try inner.fence(.device);
    _ = try inner.atomicRmw(
        .add,
        guard_ctx.one_u,
        guard_ctx.scratch,
        try inner.add(guard_ctx.status_base, guard_ctx.bid),
    );

    try inner.storeIndex(exclusive_prefix, guard_ctx.prefix_share, guard_ctx.zero);
}

fn emitBlockScanBodyScheduled(
    comptime scan_threads: u32,
    comptime scan_items: u32,
    comptime pass: BlockPass,
    logical: anytype,
    ctx: BlockScanContext,
) !void {
    const scan_tile = scan_threads * scan_items;
    const scan_warp_count = scan_threads / 32;
    const dtype = ctx.dtype;
    const word = target_facts.generatedScanScratchDType(dtype);
    const has_tail = ctx.total % scan_tile != 0;
    const lanes = transferLanes(dtype, has_tail);
    const chunks = scan_items / lanes;

    _ = try logical.index1D("lane", @as(u64, ctx.blocks) * scan_threads);
    const tid = try logical.threadId(.x);

    const input = ctx.abi.input(logical, ctx.input_index);
    const out = ctx.abi.output(logical);
    var scratch_value: ?kernel_root.Value = null;
    if (ctx.scratch_index) |scratch_index| scratch_value = ctx.abi.input(logical, scratch_index);
    if (pass != .lookback and scratch_value == null) return error.UnsupportedOperation;

    const warp_sums = try logical.sharedBuffer(dtype, scan_warp_count);
    const tile_share = try logical.sharedBuffer(dtype, scan_tile);

    const zero_index = try logical.constantIndex(0);
    const one_word = try logical.constantInt(word, 1);
    const zero_word = try logical.constantInt(word, 0);
    const zero_f = try scanZero(logical, dtype);

    const tid_zero = try logical.compare(.eq, tid, zero_index);
    const blocks_extent = try logical.constantIndex(ctx.blocks);
    const status_base = try logical.constantIndex(target_facts.generated_scan_scratch_header_words);
    const partial_base = try logical.add(status_base, blocks_extent);
    const inclusive_base = try logical.add(partial_base, blocks_extent);

    const bid = switch (pass) {
        .lookback => lookback_bid: {
            const share = try logical.sharedBuffer(word, 1);
            if (scratch_value) |scratch| {
                try logical.guardDo(
                    tid_zero,
                    .{ .scratch = scratch, .bid_share = share, .one = one_word, .zero = zero_index },
                    claim_scan_block,
                );
            } else {
                try logical.guardDo(
                    tid_zero,
                    .{ .bid_share = share, .zero = zero_index, .zero_u = zero_word },
                    initialize_single_scan_block,
                );
            }
            try logical.barrier(.block);
            break :lookback_bid try logical.castIndex(try logical.loadIndex(share, zero_index));
        },
        .aggregate, .rescan => try logical.blockId(.x),
    };

    const tile_extent = try logical.constantIndex(scan_tile);
    const items_extent = try logical.constantIndex(scan_items);

    const tile_base = try logical.mul(bid, tile_extent);
    const total_extent = try logical.constantIndex(@intCast(ctx.total));
    const lane_extent = try logical.constantIndex(lanes);
    {
        var chunk: u32 = 0;
        while (chunk < chunks) : (chunk += 1) {
            const flat = try logical.mul(try logical.add(
                try logical.constantIndex(@as(i64, chunk) * scan_threads),
                tid,
            ), lane_extent);
            const element = try logical.add(tile_base, flat);
            const loaded = if (has_tail) padded: {
                const present = try logical.compare(.lt, element, total_extent);
                const last = try logical.constantIndex(@intCast(ctx.total - 1));
                const at = try logical.select(present, element, last);
                break :padded try logical.select(present, try logical.loadIndex(input, at), zero_f);
            } else try loadLanes(logical, input, element, lanes);
            try logical.storeIndex(loaded, tile_share, flat);
        }
    }
    try logical.barrier(.block);

    var values: [scan_items]kernel_root.Value = undefined;
    {
        const local_base = try logical.mul(tid, items_extent);
        var chunk: u32 = 0;
        while (chunk < chunks) : (chunk += 1) {
            const loaded = try loadLanes(logical, tile_share, try logical.add(
                local_base,
                try logical.constantIndex(@as(i64, chunk) * lanes),
            ), lanes);
            for (0..lanes) |lane_index| {
                values[chunk * lanes + lane_index] = if (lanes == 1)
                    loaded
                else
                    try logical.extractLane(loaded, @intCast(lane_index), dtype);
            }
        }
    }

    var running: [scan_items]kernel_root.Value = undefined;
    running[0] = values[0];
    for (1..scan_items) |i| {
        running[i] = try logical.add(running[i - 1], values[i]);
    }
    const thread_total = running[scan_items - 1];

    const warp_inclusive = try logical.warpScan(.add, .inclusive, thread_total);
    const warp_exclusive = try logical.sub(warp_inclusive, thread_total);

    const warp_extent = try logical.constantIndex(32);
    const warp = try logical.div(tid, warp_extent);
    const lane = try logical.sub(tid, try logical.mul(warp, warp_extent));
    const lane_last = try logical.compare(.eq, lane, try logical.constantIndex(31));
    try logical.guardDo(
        lane_last,
        .{ .warp_sums = warp_sums, .warp = warp, .value = warp_inclusive },
        store_scan_warp_sum,
    );
    try logical.barrier(.block);

    var warp_offset = zero_f;
    var block_total = zero_f;
    for (0..scan_warp_count) |w| {
        const w_extent = try logical.constantIndex(@as(i64, @intCast(w)));
        const w_sum = try logical.loadIndex(warp_sums, w_extent);
        if (pass != .aggregate) {
            const before = try logical.compare(.lt, w_extent, warp);
            const contribution = try logical.select(before, w_sum, zero_f);
            warp_offset = try logical.add(warp_offset, contribution);
        }
        block_total = try logical.add(block_total, w_sum);
    }

    var block_prefix = zero_f;
    switch (pass) {
        .lookback => if (scratch_value) |scratch| {
            const prefix_share = try logical.sharedBuffer(dtype, 1);
            try logical.guardDo(tid_zero, .{
                .scratch = scratch,
                .prefix_share = prefix_share,
                .bid = bid,
                .block_total = block_total,
                .status_base = status_base,
                .partial_base = partial_base,
                .inclusive_base = inclusive_base,
                .one_u = one_word,
                .zero_u = zero_word,
                .zero = zero_index,
                .zero_f = zero_f,
                .dtype = dtype,
                .word = word,
            }, publish_scan_lookback);
            try logical.barrier(.block);
            block_prefix = try logical.loadIndex(prefix_share, zero_index);
        },
        .aggregate => {
            try logical.guardDo(tid_zero, .{
                .scratch = scratch_value.?,
                .bits = try toWord(logical, block_total, dtype),
                .index = try logical.add(partial_base, bid),
            }, store_scan_aggregate);
            return;
        },
        .rescan => {
            const below_inclusive = try logical.constantIndex(@intCast(
                target_facts.generated_scan_scratch_header_words + 2 * @as(u64, ctx.blocks) - 1,
            ));
            const prior_bits = try logical.loadIndex(
                scratch_value.?,
                try logical.add(below_inclusive, bid),
            );
            const first_block = try logical.compare(.eq, bid, zero_index);
            block_prefix = try logical.select(
                first_block,
                zero_f,
                try fromWord(logical, prior_bits, dtype),
            );
        },
    }

    const base_value = try logical.add(block_prefix, try logical.add(warp_offset, warp_exclusive));
    try logical.barrier(.block);
    {
        const local_base = try logical.mul(tid, items_extent);
        var chunk: u32 = 0;
        while (chunk < chunks) : (chunk += 1) {
            const stored = if (lanes == 1)
                try logical.add(base_value, running[chunk])
            else stored: {
                var sums: [4]kernel_root.Value = undefined;
                for (0..4) |lane_index| {
                    sums[lane_index] = try logical.add(base_value, running[chunk * 4 + lane_index]);
                }
                break :stored try logical.packVector(sums);
            };
            try logical.storeIndex(stored, tile_share, try logical.add(
                local_base,
                try logical.constantIndex(@as(i64, chunk) * lanes),
            ));
        }
    }
    try logical.barrier(.block);
    {
        var chunk: u32 = 0;
        while (chunk < chunks) : (chunk += 1) {
            const flat = try logical.mul(try logical.add(
                try logical.constantIndex(@as(i64, chunk) * scan_threads),
                tid,
            ), lane_extent);
            const element = try logical.add(tile_base, flat);
            if (has_tail) {
                try logical.guardDo(try logical.compare(.lt, element, total_extent), .{
                    .tile_share = tile_share,
                    .flat = flat,
                    .out = out,
                    .element = element,
                }, store_present_scan_element);
            } else {
                const stored = try loadLanes(logical, tile_share, flat, lanes);
                try logical.storeIndex(stored, out, element);
            }
        }
    }
}

fn transferLanes(dtype: gpu_abi.DType, has_tail: bool) u32 {
    return if (dtype == .f32 and !has_tail) 4 else 1;
}

fn scanZero(builder: anytype, dtype: gpu_abi.DType) !kernel_root.Value {
    return switch (dtype) {
        .f32, .f64 => builder.constantFloat(dtype, 0.0),
        else => builder.constantInt(dtype, 0),
    };
}

fn toWord(builder: anytype, value: kernel_root.Value, dtype: gpu_abi.DType) !kernel_root.Value {
    const word = target_facts.generatedScanScratchDType(dtype);
    return if (word == dtype) value else builder.bitcast(value, word);
}

fn fromWord(builder: anytype, value: kernel_root.Value, dtype: gpu_abi.DType) !kernel_root.Value {
    return if (target_facts.generatedScanScratchDType(dtype) == dtype)
        value
    else
        builder.bitcast(value, dtype);
}

fn loadLanes(logical: anytype, buffer: anytype, index: anytype, lanes: u32) !kernel_root.Value {
    return if (lanes == 1) logical.loadIndex(buffer, index) else logical.loadVector(buffer, index, 4);
}

fn store_present_scan_element(inner: anytype, guard_ctx: anytype) !void {
    const value = try inner.loadIndex(guard_ctx.tile_share, guard_ctx.flat);
    try inner.storeIndex(value, guard_ctx.out, guard_ctx.element);
}

const fold_threads: u32 = 256;
const fold_chunk_words: u32 = 2048;
const fold_group_words: u32 = 16;

comptime {
    std.debug.assert(fold_chunk_words % fold_threads == 0);
    std.debug.assert(fold_chunk_words % fold_group_words == 0);
    std.debug.assert(fold_group_words % 4 == 0);
}

fn emitFoldBody(logical: anytype, ctx: BlockScanContext) !void {
    _ = try logical.index1D("lane", fold_threads);
    const tid = try logical.threadId(.x);
    const scratch = ctx.abi.input(logical, ctx.scratch_index orelse
        return error.UnsupportedOperation);

    const dtype = ctx.dtype;
    const chunk_share = try logical.sharedBuffer(dtype, fold_chunk_words);
    const running_share = try logical.sharedBuffer(dtype, 1);

    const zero_index = try logical.constantIndex(0);
    const one_index = try logical.constantIndex(1);
    const zero_f = try scanZero(logical, dtype);
    const tid_zero = try logical.compare(.eq, tid, zero_index);
    const blocks_extent = try logical.constantIndex(ctx.blocks);
    const last_block = try logical.constantIndex(ctx.blocks - 1);
    const header = target_facts.generated_scan_scratch_header_words;
    const partial_base = try logical.constantIndex(@intCast(header + @as(u64, ctx.blocks)));
    const inclusive_base = try logical.constantIndex(@intCast(header + 2 * @as(u64, ctx.blocks)));
    const chunk_extent = try logical.constantIndex(fold_chunk_words);
    const chunk_count = std.math.divCeil(u32, ctx.blocks, fold_chunk_words) catch unreachable;

    try logical.guardDo(tid_zero, .{
        .running_share = running_share,
        .value = zero_f,
        .zero = zero_index,
    }, store_fold_running);
    try logical.barrier(.block);

    var chunks = try logical.forScope(
        zero_index,
        try logical.constantIndex(chunk_count),
        one_index,
        &.{},
        &.{},
    );
    errdefer chunks.abort();
    const chunk_base = try logical.mul(chunks.inductionVar(), chunk_extent);

    var staged: [fold_chunk_words / fold_threads]kernel_root.Value = undefined;
    for (&staged, 0..) |*block, round| {
        const slot = try logical.add(
            try logical.constantIndex(@as(i64, @intCast(round)) * fold_threads),
            tid,
        );
        block.* = try logical.add(chunk_base, slot);
        const in_range = try logical.compare(.lt, block.*, blocks_extent);
        const clamped = try logical.select(in_range, block.*, last_block);
        const bits = try logical.loadIndex(scratch, try logical.add(partial_base, clamped));
        try logical.storeIndex(try fromWord(logical, bits, dtype), chunk_share, slot);
    }
    try logical.barrier(.block);

    try logical.guardDo(tid_zero, .{
        .chunk_share = chunk_share,
        .running_share = running_share,
        .zero = zero_index,
        .one = one_index,
        .dtype = dtype,
    }, fold_staged_chunk);
    try logical.barrier(.block);

    for (staged, 0..) |block, round| {
        const slot = try logical.add(
            try logical.constantIndex(@as(i64, @intCast(round)) * fold_threads),
            tid,
        );
        try logical.guardDo(try logical.compare(.lt, block, blocks_extent), .{
            .scratch = scratch,
            .chunk_share = chunk_share,
            .slot = slot,
            .index = try logical.add(inclusive_base, block),
            .dtype = dtype,
        }, store_fold_prefix);
    }
    try logical.barrier(.block);
    try chunks.leave(&.{});
}

fn store_fold_running(inner: anytype, guard_ctx: anytype) !void {
    try inner.storeIndex(guard_ctx.value, guard_ctx.running_share, guard_ctx.zero);
}

fn store_fold_prefix(inner: anytype, guard_ctx: anytype) !void {
    const prefix = try inner.loadIndex(guard_ctx.chunk_share, guard_ctx.slot);
    try inner.storeIndex(try toWord(inner, prefix, guard_ctx.dtype), guard_ctx.scratch, guard_ctx.index);
}

fn fold_staged_chunk(inner: anytype, guard_ctx: anytype) !void {
    const start = try inner.loadIndex(guard_ctx.running_share, guard_ctx.zero);
    var groups = try inner.forScope(
        guard_ctx.zero,
        try inner.constantIndex(fold_chunk_words / fold_group_words),
        guard_ctx.one,
        &.{start},
        &.{start.valueType()},
    );
    errdefer groups.abort();
    const group_base = try inner.mul(
        groups.inductionVar(),
        try inner.constantIndex(fold_group_words),
    );
    var running = groups.iterArg(0) orelse return error.UnsupportedOperation;

    const lanes = transferLanes(guard_ctx.dtype, false);
    var groups_of_lanes: [fold_group_words]kernel_root.Value = undefined;
    const loaded = groups_of_lanes[0 .. fold_group_words / lanes];
    for (loaded, 0..) |*value, index| {
        value.* = try loadLanes(inner, guard_ctx.chunk_share, try inner.add(
            group_base,
            try inner.constantIndex(@as(i64, @intCast(index)) * lanes),
        ), lanes);
    }
    for (loaded, 0..) |value, index| {
        const stored = if (lanes == 1) one: {
            running = try inner.add(running, value);
            break :one running;
        } else quad: {
            var sums: [4]kernel_root.Value = undefined;
            for (&sums, 0..) |*sum, lane_index| {
                const lane = try inner.extractLane(value, @intCast(lane_index), guard_ctx.dtype);
                running = try inner.add(running, lane);
                sum.* = running;
            }
            break :quad try inner.packVector(sums);
        };
        try inner.storeIndex(stored, guard_ctx.chunk_share, try inner.add(
            group_base,
            try inner.constantIndex(@as(i64, @intCast(index)) * lanes),
        ));
    }
    try groups.leave(&.{running});
    const end = groups.result(0) orelse return error.UnsupportedOperation;
    try inner.storeIndex(end, guard_ctx.running_share, guard_ctx.zero);
}

pub const StandaloneScanKernels = struct {
    blocks: u32,
    lookback: LoweredKernel,
    aggregate: LoweredKernel,
    fold: LoweredKernel,
    rescan: LoweredKernel,

    pub fn deinit(self: *StandaloneScanKernels, allocator: std.mem.Allocator) void {
        self.rescan.deinit(allocator);
        self.fold.deinit(allocator);
        self.aggregate.deinit(allocator);
        self.lookback.deinit(allocator);
        self.* = undefined;
    }
};

pub const standalone = struct {
    pub const fold_chunk_aggregates = fold_chunk_words;

    pub const Kernels = StandaloneScanKernels;

    pub fn prepareContext(ctx: *ir.Context) !void {
        try choir.dialects.registerChoirDialect(ctx);
    }

    pub fn build(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        total: u64,
        schedule: Schedule,
    ) common.LoweringError!Kernels {
        inline for (block_schedules) |candidate| {
            if (candidate.threads == schedule.threads and candidate.items == schedule.items) {
                return buildScheduled(candidate.threads, candidate.items, allocator, ctx, total);
            }
        }
        return error.UnsupportedOperation;
    }

    fn buildScheduled(
        comptime scan_threads: u32,
        comptime scan_items: u32,
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        total: u64,
    ) common.LoweringError!Kernels {
        const tile: u64 = scan_threads * scan_items;
        if (total % tile != 0) return error.UnsupportedOperation;
        const blocks = std.math.cast(u32, total / tile) orelse return error.UnsupportedOperation;
        if (blocks < 2) return error.UnsupportedOperation;

        var abi = try generated_abi.flatTyped(allocator, .f32, &.{ .f32, .u32 });
        defer abi.deinit(allocator);
        const context = BlockScanContext{
            .abi = abi,
            .dtype = .f32,
            .total = total,
            .blocks = blocks,
            .input_index = 0,
            .scratch_index = 1,
        };
        const plan = generated_schedule.flatThreads(scan_threads);

        var lookback = try buildKernel(
            allocator,
            ctx,
            "lookback",
            total,
            blocks,
            plan,
            context,
            BlockScanBodyType(scan_threads, scan_items, .lookback).emit,
        );
        errdefer lookback.deinit(allocator);
        var aggregate = try buildKernel(
            allocator,
            ctx,
            "aggregate",
            total,
            blocks,
            plan,
            context,
            BlockScanBodyType(scan_threads, scan_items, .aggregate).emit,
        );
        errdefer aggregate.deinit(allocator);
        var fold = try buildKernel(
            allocator,
            ctx,
            "fold",
            total,
            blocks,
            generated_schedule.flatThreads(fold_threads),
            context,
            emitFoldBody,
        );
        errdefer fold.deinit(allocator);
        const rescan = try buildKernel(
            allocator,
            ctx,
            "rescan",
            total,
            blocks,
            plan,
            context,
            BlockScanBodyType(scan_threads, scan_items, .rescan).emit,
        );
        return .{
            .blocks = blocks,
            .lookback = lookback,
            .aggregate = aggregate,
            .fold = fold,
            .rescan = rescan,
        };
    }

    fn buildKernel(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        comptime role: []const u8,
        total: u64,
        blocks: u32,
        plan: anytype,
        context: BlockScanContext,
        comptime body: anytype,
    ) common.LoweringError!LoweredKernel {
        const entry_name = std.fmt.allocPrint(
            allocator,
            "accy_choir_scan_" ++ role ++ "_{d}x{d}_f32",
            .{ total, blocks },
        ) catch return error.OutOfMemory;
        errdefer allocator.free(entry_name);
        return generated_builder.withoutLaunch(
            allocator,
            ctx,
            0,
            entry_name,
            context.abi.params(),
            plan,
            context,
            body,
        );
    }
};

fn emit_serial_scan_index(
    inner: anytype,
    domain_index: kernel_root.Index1D,
    guard_ctx: anytype,
) !void {
    _ = domain_index;
    const desc_inner: ScanDescription = guard_ctx.desc;
    const input_slot = guard_ctx.buffer_plan.getSlot(desc_inner.input) orelse
        return error.UnsupportedOperation;
    const input_index = externalInputIndex(guard_ctx.outline, input_slot.id) orelse
        return error.UnsupportedOperation;
    const input = guard_ctx.abi.input(inner, input_index);
    const out = guard_ctx.abi.output(inner);

    const zero_f = try scanZero(inner, desc_inner.dtype);
    const total_extent = try inner.constantIndex(@as(i64, @intCast(desc_inner.total)));
    const one = try inner.constantIndex(1);
    var scope = try inner.forScope(
        try inner.constantIndex(0),
        total_extent,
        one,
        &.{zero_f},
        &.{zero_f.valueType()},
    );
    errdefer scope.abort();
    const j = scope.inductionVar();
    const running = scope.iterArg(0) orelse return error.UnsupportedOperation;
    const value = try inner.loadIndex(input, j);
    const next = try inner.add(running, value);
    try inner.storeIndex(next, out, j);
    try scope.leave(&.{next});
}

fn emitSerialScanBody(logical: anytype, ctx: anytype) !void {
    const desc: ScanDescription = ctx.desc;
    const domain = try logical.index1D("row", 1);
    try generated_guard.countIndexDo(logical, domain, ctx.abi.count(logical), .{
        .abi = ctx.abi,
        .desc = desc,
        .outline = ctx.outline,
        .buffer_plan = ctx.buffer_plan,
    }, emit_serial_scan_index);
}
