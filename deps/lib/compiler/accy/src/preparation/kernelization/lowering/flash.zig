const std = @import("std");
const gpu_abi = @import("gpu_abi");
const alloc_fixed = @import("alloc_fixed");
const generated_abi = @import("abi.zig");
const generated_builder = @import("builder.zig");
const common = @import("common.zig");
const generated_guard = @import("guard.zig");
const generated_name = @import("name.zig");
const generated_schedule = @import("schedule.zig");

const ir = common.ir;
const dialect_mod = common.dialect_mod;
const kernel_root = common.kernel_root;
const bufferization = common.bufferization;
const kernelization_model = @import("../model/root.zig");
const target = @import("../../root.zig").target;
const schedule_planning = common.schedule_planning;
const bufferSlotById = common.bufferSlotById;
const externalInputIndex = common.externalInputIndex;
const isName = common.isName;

const LoweredKernel = kernelization_model.BuildingKernel;

const block_rows = 32;
const block_cols = 32;
const dim = 64;
const threads_x = 16;
const threads_y = 8;
const rows_per_thread = block_rows / threads_y;
const score_cols_per_thread = block_cols / threads_x;
const acc_cols_per_thread = dim / threads_x;
const serial_dim_tile: u32 = 32;

pub fn serialTemporaryCount(head_dim: u32, dim_tile: u32) usize {
    if (dim_tile == 0 or head_dim % dim_tile != 0) unreachable;
    return 2 + @as(usize, dim_tile);
}

pub fn blockTemporaryCount(br: u32, head_dim: u32, tx: u32, ty: u32) usize {
    if (tx == 0 or ty == 0 or br % ty != 0 or head_dim % tx != 0) unreachable;
    const rows_per_t = @as(usize, br / ty);
    const acc_cols_per_t = @as(usize, head_dim / tx);
    return 2 * rows_per_t + rows_per_t * acc_cols_per_t;
}

comptime {
    const limits = kernel_root.Builder.Limits.borrowed_standard;
    const serial_temps = serialTemporaryCount(dim, serial_dim_tile);
    const block_temps = blockTemporaryCount(block_rows, dim, threads_x, threads_y);
    std.debug.assert(serial_temps <= limits.temporary_values);
    std.debug.assert(serial_temps <= limits.temporary_types);
    std.debug.assert(block_temps <= limits.temporary_values);
    std.debug.assert(block_temps <= limits.temporary_types);
}

const FlashDescription = struct {
    seq: u32,
    scale: f32,
    q: *ir.Value,
    kt: *ir.Value,
    v: *ir.Value,
};

pub fn lower(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    format: ?gpu_abi.ArtifactFormat,
    failure_detail: ?*?generated_builder.FailureDetail,
) common.LoweringError!LoweredKernel {
    const desc = try flashDescriptionForWork(work);

    const input_dtypes = allocator.alloc(
        gpu_abi.DType,
        outline.inputCount(),
    ) catch return error.OutOfMemory;
    defer allocator.free(input_dtypes);
    for (outline.input_slot_ids, 0..) |slot_id, index| {
        const slot = bufferSlotById(buffer_plan, slot_id) orelse return error.InvalidArtifact;
        input_dtypes[index] = slot.dtype;
    }

    var abi = try generated_abi.flatTyped(allocator, .f32, input_dtypes);
    defer abi.deinit(allocator);

    if (target.supportsSharedMemoryTiling(format) and desc.seq % block_rows == 0 and desc.seq % block_cols == 0) {
        const entry_name = try generated_name.flashAttention(allocator, desc.seq, dim, work.id);
        errdefer allocator.free(entry_name);
        var lowered = try generated_builder.withoutLaunchReporting(
            allocator,
            ir_ctx,
            work.id,
            entry_name,
            abi.params(),
            generated_schedule.matrixThreads(threads_x, threads_y),
            .{
                .abi = abi,
                .allocator = allocator,
                .desc = desc,
                .outline = outline,
                .buffer_plan = buffer_plan,
                .format = format,
            },
            emitBlockFlashBody,
            failure_detail,
        );
        lowered.body = .{ .flash_attention = .{
            .seq = desc.seq,
            .dim = dim,
            .br = block_rows,
            .bc = block_cols,
            .threads_x = threads_x,
            .threads_y = threads_y,
        } };
        return lowered;
    }

    const entry_name = try generated_name.flashAttentionSerial(allocator, desc.seq, dim, work.id);
    errdefer allocator.free(entry_name);
    return generated_builder.withoutLaunchReporting(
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
            .format = format,
        },
        emitSerialFlashBody,
        failure_detail,
    );
}

fn flashDescriptionForWork(
    work: schedule_planning.ScheduleWorkItem,
) common.LoweringError!FlashDescription {
    if (work.kind != .flash_attention) return error.UnsupportedOperation;
    if (work.ops.len < 7) return error.UnsupportedOperation;
    const dot1 = work.ops[0];
    const dot2 = work.ops[work.ops.len - 1];
    if (!isName(dot1.name.name, dialect_mod.AccyDialect.DotGeneralOp.operation_name)) {
        return error.UnsupportedOperation;
    }
    if (!isName(dot2.name.name, dialect_mod.AccyDialect.DotGeneralOp.operation_name)) {
        return error.UnsupportedOperation;
    }

    const q = dot1.getOperand(0) orelse return error.InvalidArtifact;
    const kt = dot1.getOperand(1) orelse return error.InvalidArtifact;
    const v = dot2.getOperand(1) orelse return error.InvalidArtifact;

    var dims_arena_buffer: [256]u8 = undefined;
    var dims_arena = alloc_fixed.FixedBuffer.init(dims_arena_buffer[0..]);
    const q_type = dialect_mod.decodeTensorType(
        dims_arena.allocator(),
        q.type,
    ) catch return error.InvalidArtifact;
    if (q_type.dtype != .f32 or q_type.dims.len != 2) return error.UnsupportedOperation;
    if (q_type.dims[1] != dim) return error.UnsupportedOperation;
    const seq = std.math.cast(u32, q_type.dims[0]) orelse return error.UnsupportedOperation;

    const scores = dot1.getResult(0) orelse return error.InvalidArtifact;
    const chain = try softmaxChain(scores, dot2);

    return .{
        .seq = seq,
        .scale = chain.scale,
        .q = q,
        .kt = kt,
        .v = v,
    };
}

pub const SoftmaxChain = struct {
    scale: f32,
};

pub fn softmaxChain(scores: *ir.Value, dot2: *ir.Operation) common.LoweringError!SoftmaxChain {
    var scale: f32 = 1.0;
    var scaled: *ir.Value = scores;

    var use = scores.first_use orelse return error.UnsupportedOperation;
    var user: *ir.Operation = @ptrCast(@alignCast(use.owner));
    if (isName(user.name.name, dialect_mod.AccyDialect.MulOp.operation_name)) {
        if (use.next_use != null) return error.UnsupportedOperation;
        scale = splatOtherOperandScalar(user, scores) orelse return error.UnsupportedOperation;
        scaled = user.getResult(0) orelse return error.InvalidArtifact;
    } else if (!isName(user.name.name, dialect_mod.AccyDialect.ReduceOp.operation_name) and
        !isName(user.name.name, dialect_mod.AccyDialect.SubOp.operation_name))
    {
        return error.UnsupportedOperation;
    }

    var max_reduce: ?*ir.Operation = null;
    var sub_op: ?*ir.Operation = null;
    use = scaled.first_use orelse return error.UnsupportedOperation;
    while (true) {
        user = @ptrCast(@alignCast(use.owner));
        if (isName(user.name.name, dialect_mod.AccyDialect.ReduceOp.operation_name)) {
            if (max_reduce != null) return error.UnsupportedOperation;
            max_reduce = user;
        } else if (isName(user.name.name, dialect_mod.AccyDialect.SubOp.operation_name)) {
            if (sub_op != null) return error.UnsupportedOperation;
            sub_op = user;
        } else {
            return error.UnsupportedOperation;
        }
        use = use.next_use orelse break;
    }
    const max_op = max_reduce orelse return error.UnsupportedOperation;
    const shifted_op = sub_op orelse return error.UnsupportedOperation;
    if (!reduceHasKind(max_op, "max")) return error.UnsupportedOperation;
    if (max_op.getOperand(0) != scaled) return error.UnsupportedOperation;
    const max_result = max_op.getResult(0) orelse return error.InvalidArtifact;
    if (!hasSingleUse(max_result)) return error.UnsupportedOperation;
    if (shifted_op.getOperand(0) != scaled) return error.UnsupportedOperation;
    const max_bcast = shifted_op.getOperand(1) orelse return error.UnsupportedOperation;
    if (!isBroadcastOf(max_bcast, max_result) or !hasSingleUse(max_bcast)) {
        return error.UnsupportedOperation;
    }

    const shifted = shifted_op.getResult(0) orelse return error.InvalidArtifact;
    const exp_use = shifted.first_use orelse return error.UnsupportedOperation;
    if (exp_use.next_use != null) return error.UnsupportedOperation;
    const exp_op: *ir.Operation = @ptrCast(@alignCast(exp_use.owner));
    if (!isName(exp_op.name.name, dialect_mod.AccyDialect.ExpOp.operation_name)) {
        return error.UnsupportedOperation;
    }
    const exps = exp_op.getResult(0) orelse return error.InvalidArtifact;

    var sum_reduce: ?*ir.Operation = null;
    var normalization_op: ?*ir.Operation = null;
    var exp_walk = exps.first_use orelse return error.UnsupportedOperation;
    while (true) {
        user = @ptrCast(@alignCast(exp_walk.owner));
        if (isName(user.name.name, dialect_mod.AccyDialect.ReduceOp.operation_name)) {
            if (sum_reduce != null) return error.UnsupportedOperation;
            sum_reduce = user;
        } else if (isName(user.name.name, dialect_mod.AccyDialect.DivOp.operation_name) or
            isName(user.name.name, dialect_mod.AccyDialect.MulOp.operation_name))
        {
            if (normalization_op != null) return error.UnsupportedOperation;
            normalization_op = user;
        } else {
            return error.UnsupportedOperation;
        }
        exp_walk = exp_walk.next_use orelse break;
    }
    const sum_op = sum_reduce orelse return error.UnsupportedOperation;
    const terminal = normalization_op orelse return error.UnsupportedOperation;
    if (!reduceHasKind(sum_op, "sum")) return error.UnsupportedOperation;
    if (sum_op.getOperand(0) != exps) return error.UnsupportedOperation;
    const sum_result = sum_op.getResult(0) orelse return error.InvalidArtifact;
    if (!hasSingleUse(sum_result)) return error.UnsupportedOperation;
    if (isName(terminal.name.name, dialect_mod.AccyDialect.DivOp.operation_name)) {
        if (terminal.getOperand(0) != exps) return error.UnsupportedOperation;
        const sum_bcast = terminal.getOperand(1) orelse return error.UnsupportedOperation;
        if (!isBroadcastOf(sum_bcast, sum_result) or !hasSingleUse(sum_bcast)) {
            return error.UnsupportedOperation;
        }
    } else if (!isReciprocalNormalization(exps, sum_op, terminal)) {
        return error.UnsupportedOperation;
    }

    const probs = terminal.getResult(0) orelse return error.InvalidArtifact;
    const probs_use = probs.first_use orelse return error.UnsupportedOperation;
    if (probs_use.next_use != null) return error.UnsupportedOperation;
    const consumer: *ir.Operation = @ptrCast(@alignCast(probs_use.owner));
    if (consumer != dot2 or dot2.getOperand(0) != probs) return error.UnsupportedOperation;

    return .{ .scale = scale };
}

fn hasSingleUse(value: *ir.Value) bool {
    const first = value.first_use orelse return false;
    return first.next_use == null;
}

fn isBroadcastOf(value: *ir.Value, source: *ir.Value) bool {
    const def_any = value.getDefiningOp() orelse return false;
    const def_op: *ir.Operation = @ptrCast(@alignCast(def_any));
    if (!isName(def_op.name.name, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name) and
        !isName(def_op.name.name, dialect_mod.AccyDialect.BroadcastOp.operation_name))
    {
        return false;
    }
    if (def_op.getNumOperands() != 1) return false;
    return def_op.getOperand(0) == source;
}

fn reduceHasKind(op: *ir.Operation, kind: []const u8) bool {
    const attr = op.getAttrAs(ir.Attribute.DialectAttr, "reducer_kind") orelse
        op.getAttrAs(
            ir.Attribute.DialectAttr,
            dialect_mod.AccyDialect.ReduceOp.dialectAttrName("reducer_kind"),
        ) orelse return false;
    return std.mem.eql(u8, attr.payload, kind);
}

fn splatOtherOperandScalar(mul: *ir.Operation, input: *ir.Value) ?f32 {
    if (mul.getNumOperands() != 2) return null;
    const lhs = mul.getOperand(0) orelse return null;
    const rhs = mul.getOperand(1) orelse return null;
    const other = if (lhs == input)
        rhs
    else if (rhs == input)
        lhs
    else
        return null;
    return splatValueScalar(other);
}

fn isReciprocalNormalization(exps: *ir.Value, sum_op: *ir.Operation, mul: *ir.Operation) bool {
    const lhs = mul.getOperand(0) orelse return false;
    const rhs = mul.getOperand(1) orelse return false;
    const normalization = if (lhs == exps)
        rhs
    else if (rhs == exps)
        lhs
    else
        return false;
    if (!hasSingleUse(normalization)) return false;

    const broadcast_any = normalization.getDefiningOp() orelse return false;
    const broadcast: *ir.Operation = @ptrCast(@alignCast(broadcast_any));
    if (!isName(broadcast.name.name, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name) and
        !isName(broadcast.name.name, dialect_mod.AccyDialect.BroadcastOp.operation_name))
    {
        return false;
    }
    const reciprocal = broadcast.getOperand(0) orelse return false;
    if (!hasSingleUse(reciprocal)) return false;
    const div_any = reciprocal.getDefiningOp() orelse return false;
    const div: *ir.Operation = @ptrCast(@alignCast(div_any));
    if (!isName(div.name.name, dialect_mod.AccyDialect.DivOp.operation_name)) return false;
    const numerator = div.getOperand(0) orelse return false;
    const denominator = div.getOperand(1) orelse return false;
    const sum = sum_op.getResult(0) orelse return false;
    if (denominator != sum) return false;
    const scalar = splatValueScalar(numerator) orelse return false;
    return scalar == 1.0;
}

fn splatValueScalar(value: *ir.Value) ?f32 {
    const def_any = value.getDefiningOp() orelse return null;
    const def_op: *ir.Operation = @ptrCast(@alignCast(def_any));
    var source = def_op;
    if (isName(def_op.name.name, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name) or
        isName(def_op.name.name, dialect_mod.AccyDialect.BroadcastOp.operation_name))
    {
        const inner = def_op.getOperand(0) orelse return null;
        const inner_any = inner.getDefiningOp() orelse return null;
        source = @ptrCast(@alignCast(inner_any));
    }
    if (!isName(source.name.name, dialect_mod.AccyDialect.ConstantOp.operation_name)) return null;
    const constant = dialect_mod.AccyDialect.ConstantOp{ .op = source };
    const payload = constant.getPayload() orelse return null;
    if (payload.len < @sizeOf(f32) or payload.len % @sizeOf(f32) != 0) return null;
    var first: f32 = undefined;
    @memcpy(std.mem.asBytes(&first), payload[0..@sizeOf(f32)]);
    var offset: usize = @sizeOf(f32);
    while (offset < payload.len) : (offset += @sizeOf(f32)) {
        if (!std.mem.eql(u8, payload[offset..][0..@sizeOf(f32)], payload[0..@sizeOf(f32)])) {
            return null;
        }
    }
    return first;
}

const FlashInputs = struct {
    q: kernel_root.Value,
    kt: kernel_root.Value,
    v: kernel_root.Value,
    out: kernel_root.Value,
};

fn flashInputs(builder: anytype, ctx: anytype) !FlashInputs {
    const desc: FlashDescription = ctx.desc;
    const q_slot = ctx.buffer_plan.getSlot(desc.q) orelse return error.UnsupportedOperation;
    const kt_slot = ctx.buffer_plan.getSlot(desc.kt) orelse return error.UnsupportedOperation;
    const v_slot = ctx.buffer_plan.getSlot(desc.v) orelse return error.UnsupportedOperation;
    const q_index = externalInputIndex(ctx.outline, q_slot.id) orelse
        return error.UnsupportedOperation;
    const kt_index = externalInputIndex(ctx.outline, kt_slot.id) orelse
        return error.UnsupportedOperation;
    const v_index = externalInputIndex(ctx.outline, v_slot.id) orelse
        return error.UnsupportedOperation;
    return .{
        .q = ctx.abi.input(builder, q_index),
        .kt = ctx.abi.input(builder, kt_index),
        .v = ctx.abi.input(builder, v_index),
        .out = ctx.abi.output(builder),
    };
}

const RowReduceOp = enum {
    max,
    add,
};

fn emitFlashExp(
    builder: anytype,
    value: kernel_root.Value,
    format: ?gpu_abi.ArtifactFormat,
) !kernel_root.Value {
    if (target.lowersElementaryViaBase2(format)) {
        const log2e = try builder.constantFloat(.f32, std.math.log2e);
        return builder.exp2(try builder.mul(value, log2e));
    }
    return builder.exp(value);
}

fn emitRowReduce(
    comptime op: RowReduceOp,
    logical: anytype,
    value: kernel_root.Value,
    reduce_s: ?kernel_root.Value,
    tx: kernel_root.Value,
    ty_base: kernel_root.Value,
    flat: kernel_root.Value,
) !kernel_root.Value {
    if (reduce_s == null) {
        var acc = value;
        inline for ([_]u32{ 8, 4, 2, 1 }) |offset| {
            const other = try logical.shuffleSync(
                .xor,
                acc,
                try logical.constantInt(.i32, @as(i32, @intCast(offset))),
            );
            acc = switch (op) {
                .max => try logical.max(acc, other),
                .add => try logical.add(acc, other),
            };
        }
        return acc;
    }

    const scratch = reduce_s.?;
    try logical.storeIndex(value, scratch, flat);
    try logical.barrier(.block);
    inline for ([_]u32{ 8, 4, 2, 1 }) |offset| {
        const offset_idx = try logical.constantIndex(@as(i64, offset));
        const active = try logical.compare(.lt, tx, offset_idx);
        try logical.guardDo(active, .{
            .scratch = scratch,
            .flat = flat,
            .partner = try logical.add(flat, offset_idx),
        }, struct {
            fn run(inner: anytype, guard_ctx: anytype) !void {
                const left = try inner.loadIndex(guard_ctx.scratch, guard_ctx.flat);
                const right = try inner.loadIndex(guard_ctx.scratch, guard_ctx.partner);
                const combined = switch (op) {
                    .max => try inner.max(left, right),
                    .add => try inner.add(left, right),
                };
                try inner.storeIndex(combined, guard_ctx.scratch, guard_ctx.flat);
            }
        }.run);
        try logical.barrier(.block);
    }
    const result = try logical.loadIndex(scratch, ty_base);
    try logical.barrier(.block);
    return result;
}

fn emitBlockFlashBody(logical: anytype, ctx: anytype) !void {
    const desc: FlashDescription = ctx.desc;
    const seq: i64 = @intCast(desc.seq);
    const q_tiles: u64 = desc.seq / block_rows;

    _ = try logical.index3D(.{
        .x = kernel_root.logical.axis("lane", q_tiles * threads_x),
        .y = kernel_root.logical.axis("row", threads_y),
        .z = kernel_root.logical.axis("batch", 1),
    });

    const inputs = try flashInputs(logical, ctx);
    const tx = try logical.threadId(.x);
    const ty = try logical.threadId(.y);
    const bx = try logical.blockId(.x);

    const seq_extent = try logical.constantIndex(seq);
    const dim_extent = try logical.constantIndex(dim);
    const q_pitch = try logical.constantIndex(dim + 4);
    const k_pitch = try logical.constantIndex(block_cols + 4);
    const v_pitch = try logical.constantIndex(dim + 4);
    const p_pitch = try logical.constantIndex(block_cols + 4);

    const q_s = try logical.sharedBuffer(.f32, block_rows * (dim + 4));
    const k_s = try logical.sharedBuffer(.f32, dim * (block_cols + 4));
    const v_s = try logical.sharedBuffer(.f32, block_cols * (dim + 4));
    const p_s = try logical.sharedBuffer(.f32, block_rows * (block_cols + 4));
    const reduce_s: ?kernel_root.Value = if (target.supportsWarpShuffle(ctx.format))
        null
    else
        try logical.sharedBuffer(.f32, threads_y * threads_x);

    const ty_base = try logical.mul(ty, try logical.constantIndex(threads_x));
    const flat = try logical.add(ty_base, tx);
    const row_block = try logical.mul(bx, try logical.constantIndex(block_rows));

    {
        var chunk: u32 = 0;
        while (chunk < (block_rows * dim) / (threads_x * threads_y)) : (chunk += 1) {
            const idx = try logical.add(
                flat,
                try logical.constantIndex(@as(i64, chunk) * threads_x * threads_y),
            );
            const row = try logical.div(idx, dim_extent);
            const col = try logical.sub(idx, try logical.mul(row, dim_extent));
            const global_row = try logical.add(row_block, row);
            const value = try logical.loadIndex(
                inputs.q,
                try logical.add(try logical.mul(global_row, dim_extent), col),
            );
            try logical.storeIndex(value, q_s, try logical.add(try logical.mul(row, q_pitch), col));
        }
    }

    const scale_value = try logical.constantFloat(.f32, desc.scale);
    const neg_inf = try logical.constantFloat(.f32, -std.math.inf(f32));
    const zero_f = try logical.constantFloat(.f32, 0.0);

    var init_args: [
        2 * rows_per_thread + rows_per_thread * acc_cols_per_thread
    ]kernel_root.Value = undefined;
    var init_types: [
        2 * rows_per_thread + rows_per_thread * acc_cols_per_thread
    ]kernel_root.Type = undefined;
    for (0..rows_per_thread) |i| {
        init_args[i] = neg_inf;
        init_args[rows_per_thread + i] = zero_f;
    }
    for (0..rows_per_thread * acc_cols_per_thread) |i| {
        init_args[2 * rows_per_thread + i] = zero_f;
    }
    for (init_args, 0..) |arg, i| init_types[i] = arg.valueType();

    const loop_lower = try logical.constantIndex(0);
    const loop_step = try logical.constantIndex(block_cols);
    var scope = try logical.forScope(
        loop_lower,
        seq_extent,
        loop_step,
        init_args[0..],
        init_types[0..],
    );
    errdefer scope.abort();
    const j0 = scope.inductionVar();

    var m_state: [rows_per_thread]kernel_root.Value = undefined;
    var l_state: [rows_per_thread]kernel_root.Value = undefined;
    var acc_state: [rows_per_thread][acc_cols_per_thread]kernel_root.Value = undefined;
    for (0..rows_per_thread) |i| {
        m_state[i] = scope.iterArg(i) orelse return error.UnsupportedOperation;
        l_state[i] = scope.iterArg(rows_per_thread + i) orelse return error.UnsupportedOperation;
    }
    for (0..rows_per_thread) |i| {
        for (0..acc_cols_per_thread) |j| {
            acc_state[i][j] = scope.iterArg(
                2 * rows_per_thread + i * acc_cols_per_thread + j,
            ) orelse return error.UnsupportedOperation;
        }
    }

    try logical.barrier(.block);

    {
        var chunk: u32 = 0;
        while (chunk < (dim * block_cols) / (threads_x * threads_y)) : (chunk += 1) {
            const idx = try logical.add(
                flat,
                try logical.constantIndex(@as(i64, chunk) * threads_x * threads_y),
            );
            const bc_extent = try logical.constantIndex(block_cols);
            const d = try logical.div(idx, bc_extent);
            const c = try logical.sub(idx, try logical.mul(d, bc_extent));
            const global_col = try logical.add(j0, c);
            const value = try logical.loadIndex(
                inputs.kt,
                try logical.add(try logical.mul(d, seq_extent), global_col),
            );
            try logical.storeIndex(value, k_s, try logical.add(try logical.mul(d, k_pitch), c));
        }
        chunk = 0;
        while (chunk < (block_cols * dim) / (threads_x * threads_y)) : (chunk += 1) {
            const idx = try logical.add(
                flat,
                try logical.constantIndex(@as(i64, chunk) * threads_x * threads_y),
            );
            const c = try logical.div(idx, dim_extent);
            const dc = try logical.sub(idx, try logical.mul(c, dim_extent));
            const global_row = try logical.add(j0, c);
            const value = try logical.loadIndex(
                inputs.v,
                try logical.add(try logical.mul(global_row, dim_extent), dc),
            );
            try logical.storeIndex(value, v_s, try logical.add(try logical.mul(c, v_pitch), dc));
        }
    }

    try logical.barrier(.block);

    var scores: [rows_per_thread][score_cols_per_thread]kernel_root.Value = undefined;
    for (0..rows_per_thread) |i| {
        const local_row = try logical.add(
            try logical.mul(ty, try logical.constantIndex(rows_per_thread)),
            try logical.constantIndex(@as(i64, @intCast(i))),
        );
        const q_row_base = try logical.mul(local_row, q_pitch);
        for (0..score_cols_per_thread) |jj| {
            const local_col = try logical.add(
                try logical.mul(tx, try logical.constantIndex(score_cols_per_thread)),
                try logical.constantIndex(@as(i64, @intCast(jj))),
            );
            var acc = zero_f;
            var d: u32 = 0;
            while (d < dim) : (d += 1) {
                const d_extent = try logical.constantIndex(@as(i64, d));
                const q_val = try logical.loadIndex(q_s, try logical.add(q_row_base, d_extent));
                const k_val = try logical.loadIndex(
                    k_s,
                    try logical.add(try logical.mul(d_extent, k_pitch), local_col),
                );
                acc = try logical.add(acc, try logical.mul(q_val, k_val));
            }
            scores[i][jj] = try logical.mul(acc, scale_value);
        }
    }

    var new_m: [rows_per_thread]kernel_root.Value = undefined;
    var corr: [rows_per_thread]kernel_root.Value = undefined;
    var probs: [rows_per_thread][score_cols_per_thread]kernel_root.Value = undefined;
    for (0..rows_per_thread) |i| {
        var tile_max = scores[i][0];
        for (1..score_cols_per_thread) |jj| {
            tile_max = try logical.max(tile_max, scores[i][jj]);
        }
        tile_max = try emitRowReduce(.max, logical, tile_max, reduce_s, tx, ty_base, flat);
        new_m[i] = try logical.max(m_state[i], tile_max);
        corr[i] = try emitFlashExp(logical, try logical.sub(m_state[i], new_m[i]), ctx.format);
        var tile_sum = zero_f;
        for (0..score_cols_per_thread) |jj| {
            probs[i][jj] = try emitFlashExp(logical, try logical.sub(scores[i][jj], new_m[i]), ctx.format);
            tile_sum = try logical.add(tile_sum, probs[i][jj]);
        }
        tile_sum = try emitRowReduce(.add, logical, tile_sum, reduce_s, tx, ty_base, flat);
        l_state[i] = try logical.add(try logical.mul(l_state[i], corr[i]), tile_sum);
        m_state[i] = new_m[i];
    }

    try logical.barrier(.block);

    for (0..rows_per_thread) |i| {
        const local_row = try logical.add(
            try logical.mul(ty, try logical.constantIndex(rows_per_thread)),
            try logical.constantIndex(@as(i64, @intCast(i))),
        );
        const p_row_base = try logical.mul(local_row, p_pitch);
        for (0..score_cols_per_thread) |jj| {
            const local_col = try logical.add(
                try logical.mul(tx, try logical.constantIndex(score_cols_per_thread)),
                try logical.constantIndex(@as(i64, @intCast(jj))),
            );
            try logical.storeIndex(probs[i][jj], p_s, try logical.add(p_row_base, local_col));
        }
    }

    try logical.barrier(.block);

    for (0..rows_per_thread) |i| {
        const local_row = try logical.add(
            try logical.mul(ty, try logical.constantIndex(rows_per_thread)),
            try logical.constantIndex(@as(i64, @intCast(i))),
        );
        const p_row_base = try logical.mul(local_row, p_pitch);
        for (0..acc_cols_per_thread) |j| {
            const local_dc = try logical.add(
                try logical.mul(tx, try logical.constantIndex(acc_cols_per_thread)),
                try logical.constantIndex(@as(i64, @intCast(j))),
            );
            var acc = try logical.mul(acc_state[i][j], corr[i]);
            var c: u32 = 0;
            while (c < block_cols) : (c += 1) {
                const c_extent = try logical.constantIndex(@as(i64, c));
                const p_val = try logical.loadIndex(p_s, try logical.add(p_row_base, c_extent));
                const v_val = try logical.loadIndex(
                    v_s,
                    try logical.add(try logical.mul(c_extent, v_pitch), local_dc),
                );
                acc = try logical.add(acc, try logical.mul(p_val, v_val));
            }
            acc_state[i][j] = acc;
        }
    }

    var leave_args: [
        2 * rows_per_thread + rows_per_thread * acc_cols_per_thread
    ]kernel_root.Value = undefined;
    for (0..rows_per_thread) |i| {
        leave_args[i] = m_state[i];
        leave_args[rows_per_thread + i] = l_state[i];
    }
    for (0..rows_per_thread) |i| {
        for (0..acc_cols_per_thread) |j| {
            leave_args[2 * rows_per_thread + i * acc_cols_per_thread + j] = acc_state[i][j];
        }
    }
    try scope.leave(leave_args[0..]);

    for (0..rows_per_thread) |i| {
        const final_l = scope.result(rows_per_thread + i) orelse return error.UnsupportedOperation;
        const local_row = try logical.add(
            try logical.mul(ty, try logical.constantIndex(rows_per_thread)),
            try logical.constantIndex(@as(i64, @intCast(i))),
        );
        const global_row = try logical.add(row_block, local_row);
        const out_row_base = try logical.mul(global_row, dim_extent);
        for (0..acc_cols_per_thread) |j| {
            const final_acc = scope.result(
                2 * rows_per_thread + i * acc_cols_per_thread + j,
            ) orelse return error.UnsupportedOperation;
            const local_dc = try logical.add(
                try logical.mul(tx, try logical.constantIndex(acc_cols_per_thread)),
                try logical.constantIndex(@as(i64, @intCast(j))),
            );
            const value = try logical.div(final_acc, final_l);
            try logical.storeIndex(value, inputs.out, try logical.add(out_row_base, local_dc));
        }
    }
}

fn emitSerialFlashDimTile(
    tile_inner: anytype,
    d_base: kernel_root.Value,
    tile_ctx: anytype,
) !void {
    const neg_inf = try tile_inner.constantFloat(.f32, -std.math.inf(f32));
    const zero_f = try tile_inner.constantFloat(.f32, 0.0);
    var init_args: [2 + serial_dim_tile]kernel_root.Value = undefined;
    var init_types: [2 + serial_dim_tile]kernel_root.Type = undefined;
    init_args[0] = neg_inf;
    init_args[1] = zero_f;
    for (0..serial_dim_tile) |t| init_args[2 + t] = zero_f;
    for (init_args, 0..) |arg, i| init_types[i] = arg.valueType();

    const zero_index = try tile_inner.constantIndex(0);
    const one = try tile_inner.constantIndex(1);
    var scope = try tile_inner.forScope(
        zero_index,
        tile_ctx.seq_extent,
        one,
        init_args[0..],
        init_types[0..],
    );
    errdefer scope.abort();
    const j = scope.inductionVar();

    const m_old = scope.iterArg(0) orelse return error.UnsupportedOperation;
    const l_old = scope.iterArg(1) orelse return error.UnsupportedOperation;

    var dot_scope = try tile_inner.forScope(
        zero_index,
        tile_ctx.dim_extent,
        one,
        &.{zero_f},
        &.{zero_f.valueType()},
    );
    errdefer dot_scope.abort();
    const d = dot_scope.inductionVar();
    const acc_s = dot_scope.iterArg(0) orelse return error.UnsupportedOperation;
    const q_val = try tile_inner.loadIndex(tile_ctx.inputs.q, try tile_inner.add(tile_ctx.row_base, d));
    const kt_val = try tile_inner.loadIndex(
        tile_ctx.inputs.kt,
        try tile_inner.add(try tile_inner.mul(d, tile_ctx.seq_extent), j),
    );
    try dot_scope.leave(&.{try tile_inner.add(acc_s, try tile_inner.mul(q_val, kt_val))});

    const raw_s = dot_scope.result(0) orelse return error.UnsupportedOperation;
    const s = try tile_inner.mul(raw_s, tile_ctx.scale_value);

    const m_new = try tile_inner.max(m_old, s);
    const corr = try emitFlashExp(tile_inner, try tile_inner.sub(m_old, m_new), tile_ctx.format);
    const p = try emitFlashExp(tile_inner, try tile_inner.sub(s, m_new), tile_ctx.format);
    const l_new = try tile_inner.add(try tile_inner.mul(l_old, corr), p);

    const v_row_base = try tile_inner.mul(j, tile_ctx.dim_extent);
    var leave_args: [2 + serial_dim_tile]kernel_root.Value = undefined;
    leave_args[0] = m_new;
    leave_args[1] = l_new;
    for (0..serial_dim_tile) |t| {
        const acc_old = scope.iterArg(2 + t) orelse return error.UnsupportedOperation;
        const d_col = try tile_inner.add(d_base, try tile_inner.constantIndex(@as(i64, @intCast(t))));
        const v_val = try tile_inner.loadIndex(
            tile_ctx.inputs.v,
            try tile_inner.add(v_row_base, d_col),
        );
        leave_args[2 + t] = try tile_inner.add(
            try tile_inner.mul(acc_old, corr),
            try tile_inner.mul(p, v_val),
        );
    }
    try scope.leave(leave_args[0..]);

    const final_l = scope.result(1) orelse return error.UnsupportedOperation;
    for (0..serial_dim_tile) |t| {
        const final_acc = scope.result(2 + t) orelse return error.UnsupportedOperation;
        const value = try tile_inner.div(final_acc, final_l);
        const d_col = try tile_inner.add(d_base, try tile_inner.constantIndex(@as(i64, @intCast(t))));
        try tile_inner.storeIndex(value, tile_ctx.inputs.out, try tile_inner.add(tile_ctx.row_base, d_col));
    }
}

fn emitSerialFlashBody(logical: anytype, ctx: anytype) !void {
    const desc: FlashDescription = ctx.desc;
    const seq: i64 = @intCast(desc.seq);

    const domain = try logical.index1D("row", desc.seq);
    try generated_guard.countIndexDo(logical, domain, ctx.abi.count(logical), .{
        .abi = ctx.abi,
        .allocator = ctx.allocator,
        .desc = desc,
        .outline = ctx.outline,
        .buffer_plan = ctx.buffer_plan,
        .seq = seq,
        .format = ctx.format,
    }, struct {
        fn run(inner: anytype, domain_index: kernel_root.Index1D, guard_ctx: anytype) !void {
            const desc_inner: FlashDescription = guard_ctx.desc;
            const row = domain_index.index;
            const inputs = try flashInputs(inner, guard_ctx);
            const seq_extent = try inner.constantIndex(guard_ctx.seq);
            const dim_extent = try inner.constantIndex(dim);
            const row_base = try inner.mul(row, dim_extent);
            const scale_value = try inner.constantFloat(.f32, desc_inner.scale);
            const zero_index = try inner.constantIndex(0);
            const tile_step = try inner.constantIndex(serial_dim_tile);
            _ = try inner.forDo(zero_index, dim_extent, tile_step, .{
                .inputs = inputs,
                .seq_extent = seq_extent,
                .dim_extent = dim_extent,
                .row_base = row_base,
                .scale_value = scale_value,
                .format = guard_ctx.format,
            }, emitSerialFlashDimTile);
        }
    }.run);
}

const FlashPatternCase = enum {
    valid_div,
    valid_unscaled_div,
    valid_reciprocal_mul,
    extra_use_on_scaled_scores,
    reversed_sub,
    wrong_sub_rhs,
    reversed_div,
    wrong_div_rhs,
    reversed_dot2,
};

fn testSoftmaxPattern(allocator: std.mem.Allocator, pattern_case: FlashPatternCase) !SoftmaxChain {
    const accy_choir = @import("accy_choir");
    const seq: i64 = 128;
    const head: i64 = 64;
    var builder = try accy_choir.SemanticBuilder.init(
        allocator,
        accy_choir.SemanticBuilder.ContextLimits.standard,
    );
    errdefer builder.deinit();

    const qkv_ty = try builder.tensor(.f32, &.{ seq, head });
    const kt_ty = try builder.tensor(.f32, &.{ head, seq });
    const scores_ty = try builder.tensor(.f32, &.{ seq, seq });
    const row_ty = try builder.tensor(.f32, &.{seq});
    const scalar_ty = try builder.tensor(.f32, &.{});
    const out_ty = if (pattern_case == .reversed_dot2)
        try builder.tensor(.f32, &.{ head, seq })
    else
        qkv_ty;
    var fb = try builder.beginFunction("flash_pattern_test", &.{ qkv_ty, kt_ty, qkv_ty }, &.{out_ty});
    const q = fb.parameter(0);
    const kt = fb.parameter(1);
    const v = fb.parameter(2);

    const raw_scores = try fb.dotGeneral(q, kt, scores_ty, &.{1}, &.{0}, &.{}, &.{});
    const scaled = if (pattern_case == .valid_unscaled_div)
        raw_scores
    else blk: {
        const scale_scalar = try fb.constant(scalar_ty, std.mem.asBytes(&@as(f32, 0.125)));
        const scale_tensor = try fb.broadcast(scale_scalar, scores_ty, &.{ seq, seq });
        break :blk try fb.mul(raw_scores, scale_tensor);
    };
    if (pattern_case == .extra_use_on_scaled_scores) {
        _ = try fb.exp(raw_scores);
    }

    const neg_inf = try fb.constant(scalar_ty, std.mem.asBytes(&@as(f32, -std.math.inf(f32))));
    const row_max = try fb.reduce(scaled, neg_inf, row_ty, "max", &.{1});
    const max_bcast = try fb.broadcastInDim(row_max, scores_ty, &.{ seq, seq }, &.{0});
    const alt_row_const = try fb.constant(scalar_ty, std.mem.asBytes(&@as(f32, 0.0)));
    const alt_bcast = try fb.broadcast(alt_row_const, scores_ty, &.{ seq, seq });
    const shifted = switch (pattern_case) {
        .reversed_sub => try fb.sub(max_bcast, scaled),
        .wrong_sub_rhs => try fb.sub(scaled, alt_bcast),
        else => try fb.sub(scaled, max_bcast),
    };
    const exps = try fb.exp(shifted);
    const zero = try fb.constant(scalar_ty, std.mem.asBytes(&@as(f32, 0.0)));
    const row_sum = try fb.reduce(exps, zero, row_ty, "sum", &.{1});
    const probs = switch (pattern_case) {
        .valid_reciprocal_mul => blk: {
            const ones_data = @as([128]f32, @splat(1.0));
            const ones = try fb.constant(row_ty, std.mem.sliceAsBytes(ones_data[0..]));
            const inv_sum = try fb.div(ones, row_sum);
            const inv_bcast = try fb.broadcastInDim(inv_sum, scores_ty, &.{ seq, seq }, &.{0});
            break :blk try fb.mul(exps, inv_bcast);
        },
        .reversed_div => blk: {
            const sum_bcast = try fb.broadcastInDim(row_sum, scores_ty, &.{ seq, seq }, &.{0});
            break :blk try fb.div(sum_bcast, exps);
        },
        .wrong_div_rhs => try fb.div(exps, alt_bcast),
        else => blk: {
            const sum_bcast = try fb.broadcastInDim(row_sum, scores_ty, &.{ seq, seq }, &.{0});
            break :blk try fb.div(exps, sum_bcast);
        },
    };
    const out = if (pattern_case == .reversed_dot2)
        try fb.dotGeneral(
            v,
            probs,
            try builder.tensor(.f32, &.{ head, seq }),
            &.{0},
            &.{0},
            &.{},
            &.{},
        )
    else
        try fb.dotGeneral(probs, v, qkv_ty, &.{1}, &.{0}, &.{}, &.{});
    try fb.return_(&.{out});
    try fb.finish();
    const module = try builder.finish();
    defer module.deinit();

    const dot2: *ir.Operation = @ptrCast(@alignCast(out.getDefiningOp().?));
    return softmaxChain(raw_scores, dot2);
}

fn operationTreeContainsFloat(op: *ir.Operation, expected: f32) bool {
    if (isName(op.name.name, "arith.constant")) {
        if (op.getAttrAs(ir.Attribute.FloatAttr, "value")) |attr| {
            const actual: f32 = @floatCast(attr.getValue());
            if (@as(u32, @bitCast(actual)) == @as(u32, @bitCast(expected))) return true;
        }
    }
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |child| : (current = child.next_op) {
                if (operationTreeContainsFloat(child, expected)) return true;
            }
        }
    }
    return false;
}

fn operationTreeContainsOp(op: *ir.Operation, name: []const u8) bool {
    if (isName(op.name.name, name)) return true;
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |child| : (current = child.next_op) {
                if (operationTreeContainsOp(child, name)) return true;
            }
        }
    }
    return false;
}

fn buildFlashTestModule(allocator: std.mem.Allocator, seq: i64) !*@import("accy_choir").SemanticModule {
    const accy_choir = @import("accy_choir");
    const head: i64 = dim;
    var builder = try accy_choir.SemanticBuilder.init(
        allocator,
        accy_choir.SemanticBuilder.ContextLimits.standard,
    );
    errdefer builder.deinit();

    const qkv_ty = try builder.tensor(.f32, &.{ seq, head });
    const kt_ty = try builder.tensor(.f32, &.{ head, seq });
    const scores_ty = try builder.tensor(.f32, &.{ seq, seq });
    const row_ty = try builder.tensor(.f32, &.{seq});
    const scalar_ty = try builder.tensor(.f32, &.{});
    var fb = try builder.beginFunction("flash_target_test", &.{ qkv_ty, kt_ty, qkv_ty }, &.{qkv_ty});
    const q = fb.parameter(0);
    const kt = fb.parameter(1);
    const v = fb.parameter(2);
    const raw_scores = try fb.dotGeneral(q, kt, scores_ty, &.{1}, &.{0}, &.{}, &.{});
    const neg_inf = try fb.constant(scalar_ty, std.mem.asBytes(&@as(f32, -std.math.inf(f32))));
    const row_max = try fb.reduce(raw_scores, neg_inf, row_ty, "max", &.{1});
    const shifted = try fb.sub(
        raw_scores,
        try fb.broadcastInDim(row_max, scores_ty, &.{ seq, seq }, &.{0}),
    );
    const exps = try fb.exp(shifted);
    const zero = try fb.constant(scalar_ty, std.mem.asBytes(&@as(f32, 0.0)));
    const row_sum = try fb.reduce(exps, zero, row_ty, "sum", &.{1});
    const probs = try fb.div(
        exps,
        try fb.broadcastInDim(row_sum, scores_ty, &.{ seq, seq }, &.{0}),
    );
    const out = try fb.dotGeneral(probs, v, qkv_ty, &.{1}, &.{0}, &.{}, &.{});
    try fb.return_(&.{out});
    try fb.finish();
    return builder.finish();
}
