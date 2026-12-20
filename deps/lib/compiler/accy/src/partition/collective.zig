const std = @import("std");
const builtin = @import("builtin");
const accy_plan = @import("accy_plan");
const gpu_abi = @import("gpu_abi");
const mesh = @import("mesh.zig");

pub const DType = gpu_abi.DType;
pub const Bf16 = gpu_abi.Bf16;
pub const CollectiveOp = gpu_abi.CollectiveOp;
pub const CollectiveReduceOp = gpu_abi.CollectiveReduceOp;
pub const CollectiveDescriptor = gpu_abi.CollectiveDescriptor;
pub const ReductionOrder = gpu_abi.ReductionOrder;

pub const CollectiveStep = struct {
    descriptor: CollectiveDescriptor,
    mesh_axis: ?[]const u8 = null,
    group_members: []const u32,
    axis_index: ?u32 = null,
    axis_lengths: []const u64 = &.{},
    halo_left: u64 = 0,
    halo_right: u64 = 0,
    halo_width: u64 = 0,
    outer_elements: u64 = 1,
    inner_elements: u64 = 1,
    input_slot: u32,
    output_slot: u32,
};

pub const EvalError = error{
    EmptyGroup,
    GroupSizeMismatch,
    UnsupportedDType,
    LengthMismatch,
    UnalignedByteLength,
    InvalidHaloWidth,
    RootRankOutOfRange,
    OutOfMemory,
} || mesh.MeshError || gpu_abi.CollectiveError;

pub fn mapReductionOrder(order: accy_plan.ReductionOrder) ReductionOrder {
    return switch (order) {
        .canonical_tree => .canonical_tree,
        .topology_ring_or_tree => .topology_ring_or_tree,
    };
}

pub fn deterministicChannelTag(
    plan_fingerprint: u64,
    step_id: u32,
    op: CollectiveOp,
    scope_a: u64,
    scope_b: u64,
) u64 {
    var hasher = accy_plan.wire.Fnv1a64{};
    hasher.updateBytes("accy.partition.channel");
    hasher.updateU64(plan_fingerprint);
    hasher.updateU32(step_id);
    hasher.updateU8(@backingInt(op));
    hasher.updateU64(scope_a);
    hasher.updateU64(scope_b);
    return hasher.finish();
}

pub fn isReducibleDType(dtype: DType) bool {
    return switch (dtype) {
        .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64, .f16, .bf16, .f32, .f64 => true,
        else => false,
    };
}

pub fn combineScalar(comptime T: type, op: CollectiveReduceOp, a: T, b: T) T {
    if (T == Bf16) {
        if (op == .max or op == .min) {
            if (std.math.isNan(a.toF32())) return a;
            if (std.math.isNan(b.toF32())) return b;
        }
        return Bf16.fromF32(combineFloat(f32, op, a.toF32(), b.toF32()));
    }
    if (T == f16) {
        if (op == .max or op == .min) {
            if (std.math.isNan(a)) return a;
            if (std.math.isNan(b)) return b;
        }
        return @floatCast(combineFloat(f32, op, @as(f32, a), @as(f32, b)));
    }
    if (T == f32 or T == f64) {
        return combineFloat(T, op, a, b);
    }
    return switch (op) {
        .sum => a +% b,
        .prod => a *% b,
        .max => @max(a, b),
        .min => @min(a, b),
    };
}

fn combineFloat(comptime T: type, op: CollectiveReduceOp, a: T, b: T) T {
    return switch (op) {
        .sum => a + b,
        .prod => a * b,
        .max => ieeeMax(T, a, b),
        .min => ieeeMin(T, a, b),
    };
}

fn ieeeMax(comptime T: type, a: T, b: T) T {
    if (std.math.isNan(a)) return a;
    if (std.math.isNan(b)) return b;
    if (a == 0 and b == 0) {
        return if (!std.math.signbit(a)) a else b;
    }
    return if (a > b) a else b;
}

fn ieeeMin(comptime T: type, a: T, b: T) T {
    if (std.math.isNan(a)) return a;
    if (std.math.isNan(b)) return b;
    if (a == 0 and b == 0) {
        return if (std.math.signbit(a)) a else b;
    }
    return if (a < b) a else b;
}

pub fn combineBytesInPlace(
    dtype: DType,
    op: CollectiveReduceOp,
    dst: []u8,
    rhs: []const u8,
) EvalError!void {
    if (dst.len != rhs.len) return error.LengthMismatch;
    if (!isReducibleDType(dtype)) return error.UnsupportedDType;
    const elem_size: usize = dtype.sizeOf();
    if (dst.len % elem_size != 0) return error.UnalignedByteLength;
    if (dst.len == 0) return;
    switch (dtype) {
        .i8 => combineTypedBytes(i8, op, dst, rhs),
        .i16 => combineTypedBytes(i16, op, dst, rhs),
        .i32 => combineTypedBytes(i32, op, dst, rhs),
        .i64 => combineTypedBytes(i64, op, dst, rhs),
        .u8 => combineTypedBytes(u8, op, dst, rhs),
        .u16 => combineTypedBytes(u16, op, dst, rhs),
        .u32 => combineTypedBytes(u32, op, dst, rhs),
        .u64 => combineTypedBytes(u64, op, dst, rhs),
        .f16 => combineTypedBytes(f16, op, dst, rhs),
        .bf16 => combineTypedBytes(Bf16, op, dst, rhs),
        .f32 => combineTypedBytes(f32, op, dst, rhs),
        .f64 => combineTypedBytes(f64, op, dst, rhs),
        else => return error.UnsupportedDType,
    }
}

fn combineTypedBytes(
    comptime T: type,
    op: CollectiveReduceOp,
    dst: []u8,
    rhs: []const u8,
) void {
    const size = @sizeOf(T);
    const count = dst.len / size;
    const is_little = comptime (builtin.cpu.arch.endian() == .little);
    if (is_little and
        @intFromPtr(dst.ptr) % @alignOf(T) == 0 and
        @intFromPtr(rhs.ptr) % @alignOf(T) == 0)
    {
        const dst_elems: [*]T = @ptrCast(@alignCast(dst.ptr));
        const rhs_elems: [*]const T = @ptrCast(@alignCast(rhs.ptr));
        for (0..count) |i| {
            dst_elems[i] = combineScalar(T, op, dst_elems[i], rhs_elems[i]);
        }
        return;
    }
    const RawInt = switch (@bitSizeOf(T)) {
        8 => u8,
        16 => u16,
        32 => u32,
        64 => u64,
        else => @compileError("unsupported element bit size"),
    };
    var offset: usize = 0;
    while (offset < dst.len) : (offset += size) {
        const a_bits = std.mem.readInt(RawInt, dst[offset..][0..size], .little);
        const b_bits = std.mem.readInt(RawInt, rhs[offset..][0..size], .little);
        const a: T = @bitCast(a_bits);
        const b: T = @bitCast(b_bits);
        const c = combineScalar(T, op, a, b);
        const c_bits: RawInt = @bitCast(c);
        std.mem.writeInt(RawInt, dst[offset..][0..size], c_bits, .little);
    }
}

pub fn reduceCanonicalTreeBytes(
    allocator: std.mem.Allocator,
    dtype: DType,
    op: CollectiveReduceOp,
    inputs: []const []const u8,
    out: []u8,
) EvalError!void {
    if (inputs.len == 0) return error.EmptyGroup;
    if (!isReducibleDType(dtype)) return error.UnsupportedDType;
    const elem_size: usize = dtype.sizeOf();
    if (out.len % elem_size != 0) return error.UnalignedByteLength;
    for (inputs) |input| {
        if (input.len != out.len) return error.LengthMismatch;
    }
    try canonicalTreeRange(allocator, dtype, op, inputs, 0, inputs.len, out);
}

fn canonicalTreeRange(
    allocator: std.mem.Allocator,
    dtype: DType,
    op: CollectiveReduceOp,
    inputs: []const []const u8,
    lo: usize,
    hi: usize,
    out: []u8,
) EvalError!void {
    if (hi - lo == 1) {
        @memcpy(out, inputs[lo]);
        return;
    }
    const mid = lo + (hi - lo) / 2;
    try canonicalTreeRange(allocator, dtype, op, inputs, lo, mid, out);
    const right = try allocator.alloc(u8, out.len);
    defer allocator.free(right);
    try canonicalTreeRange(allocator, dtype, op, inputs, mid, hi, right);
    try combineBytesInPlace(dtype, op, out, right);
}

pub fn reduceRingBytes(
    dtype: DType,
    op: CollectiveReduceOp,
    inputs: []const []const u8,
    out: []u8,
) EvalError!void {
    if (inputs.len == 0) return error.EmptyGroup;
    if (!isReducibleDType(dtype)) return error.UnsupportedDType;
    const elem_size: usize = dtype.sizeOf();
    if (out.len % elem_size != 0) return error.UnalignedByteLength;
    for (inputs) |input| {
        if (input.len != out.len) return error.LengthMismatch;
    }
    @memcpy(out, inputs[0]);
    for (inputs[1..]) |rhs| {
        try combineBytesInPlace(dtype, op, out, rhs);
    }
}

pub fn evalAllReduce(
    allocator: std.mem.Allocator,
    order: ReductionOrder,
    dtype: DType,
    op: CollectiveReduceOp,
    group_inputs: []const []const u8,
    group_outputs: []const []u8,
) EvalError!void {
    if (group_inputs.len == 0) return error.EmptyGroup;
    if (group_inputs.len != group_outputs.len) return error.GroupSizeMismatch;
    const reduced = try allocator.alloc(u8, group_outputs[0].len);
    defer allocator.free(reduced);
    switch (order) {
        .canonical_tree => try reduceCanonicalTreeBytes(allocator, dtype, op, group_inputs, reduced),
        .topology_ring_or_tree => try reduceRingBytes(dtype, op, group_inputs, reduced),
    }
    for (group_outputs) |dst| {
        if (dst.len != reduced.len) return error.LengthMismatch;
        @memcpy(dst, reduced);
    }
}

pub fn evalAllGather(
    dtype: DType,
    outer_elements: u64,
    inner_elements: u64,
    axis_lengths: []const u64,
    group_inputs: []const []const u8,
    group_outputs: []const []u8,
) EvalError!void {
    if (group_inputs.len == 0) return error.EmptyGroup;
    if (group_inputs.len != group_outputs.len or axis_lengths.len != group_inputs.len) {
        return error.GroupSizeMismatch;
    }
    try mesh.concatAlongAxisBytes(
        dtype,
        outer_elements,
        inner_elements,
        axis_lengths,
        group_inputs,
        group_outputs[0],
    );
    for (group_outputs[1..]) |dst| {
        if (dst.len != group_outputs[0].len) return error.LengthMismatch;
        @memcpy(dst, group_outputs[0]);
    }
}

pub fn evalReduceScatter(
    allocator: std.mem.Allocator,
    order: ReductionOrder,
    dtype: DType,
    op: CollectiveReduceOp,
    outer_elements: u64,
    inner_elements: u64,
    axis_lengths: []const u64,
    group_inputs: []const []const u8,
    group_outputs: []const []u8,
) EvalError!void {
    if (group_inputs.len == 0) return error.EmptyGroup;
    if (group_inputs.len != group_outputs.len or axis_lengths.len != group_inputs.len) {
        return error.GroupSizeMismatch;
    }
    var full_axis_len: u64 = 0;
    for (axis_lengths) |len| {
        full_axis_len = std.math.add(u64, full_axis_len, len) catch return error.RankOverflow;
    }
    const reduced = try allocator.alloc(u8, group_inputs[0].len);
    defer allocator.free(reduced);
    switch (order) {
        .canonical_tree => try reduceCanonicalTreeBytes(allocator, dtype, op, group_inputs, reduced),
        .topology_ring_or_tree => try reduceRingBytes(dtype, op, group_inputs, reduced),
    }
    var offset: u64 = 0;
    for (axis_lengths, group_outputs) |len, dst| {
        try mesh.extractAxisSliceBytes(
            dtype,
            outer_elements,
            full_axis_len,
            inner_elements,
            offset,
            len,
            reduced,
            dst,
        );
        offset += len;
    }
}

pub fn evalHaloExchange(
    dtype: DType,
    outer_elements: u64,
    inner_elements: u64,
    axis_lengths: []const u64,
    halo_width: u64,
    group_inputs: []const []const u8,
    group_outputs: []const []u8,
) EvalError!void {
    if (group_inputs.len == 0) return error.EmptyGroup;
    if (group_inputs.len != group_outputs.len or axis_lengths.len != group_inputs.len) {
        return error.GroupSizeMismatch;
    }
    const elem_size: u64 = dtype.sizeOf();
    const inner_bytes_u64 = std.math.mul(u64, inner_elements, elem_size) catch return error.RankOverflow;
    const outer: usize = std.math.cast(usize, outer_elements) orelse return error.RankOverflow;
    const inner_bytes: usize = std.math.cast(usize, inner_bytes_u64) orelse return error.RankOverflow;

    for (axis_lengths, group_inputs, 0..) |len, buf, rank| {
        const expected = std.math.mul(
            u64,
            std.math.mul(u64, outer_elements, len) catch return error.RankOverflow,
            inner_bytes_u64,
        ) catch return error.RankOverflow;
        if (buf.len != expected) return error.ByteSizeMismatch;
        if (rank > 0 and axis_lengths[rank - 1] < halo_width) return error.InvalidHaloWidth;
        if (rank + 1 < group_inputs.len and axis_lengths[rank + 1] < halo_width) {
            return error.InvalidHaloWidth;
        }
    }

    for (axis_lengths, group_outputs, 0..) |local_len, dst, rank| {
        const left_halo: u64 = if (rank > 0) halo_width else 0;
        const right_halo: u64 = if (rank + 1 < group_inputs.len) halo_width else 0;
        const padded_len = std.math.add(
            u64,
            std.math.add(u64, left_halo, local_len) catch return error.RankOverflow,
            right_halo,
        ) catch return error.RankOverflow;
        const expected_out = std.math.mul(
            u64,
            std.math.mul(u64, outer_elements, padded_len) catch return error.RankOverflow,
            inner_bytes_u64,
        ) catch return error.RankOverflow;
        if (dst.len != expected_out) return error.ByteSizeMismatch;
        if (expected_out == 0) continue;

        const left_bytes: usize = @intCast(left_halo * inner_bytes);
        const self_bytes: usize = @intCast(local_len * inner_bytes);
        const right_bytes: usize = @intCast(right_halo * inner_bytes);
        const dst_stride: usize = @intCast(padded_len * inner_bytes);

        for (0..outer) |o| {
            var cursor = o * dst_stride;
            if (left_halo > 0) {
                const prev_len = axis_lengths[rank - 1];
                const prev_stride: usize = @intCast(prev_len * inner_bytes);
                const prev_start = o * prev_stride + @as(usize, @intCast((prev_len - left_halo) * inner_bytes));
                @memcpy(dst[cursor..][0..left_bytes], group_inputs[rank - 1][prev_start..][0..left_bytes]);
                cursor += left_bytes;
            }
            const self_start = o * self_bytes;
            @memcpy(dst[cursor..][0..self_bytes], group_inputs[rank][self_start..][0..self_bytes]);
            cursor += self_bytes;
            if (right_halo > 0) {
                const next_stride: usize = @intCast(axis_lengths[rank + 1] * inner_bytes);
                const next_start = o * next_stride;
                @memcpy(dst[cursor..][0..right_bytes], group_inputs[rank + 1][next_start..][0..right_bytes]);
            }
        }
    }
}

pub fn evalBroadcast(
    root_rank: u32,
    group_inputs: []const []const u8,
    group_outputs: []const []u8,
) EvalError!void {
    if (group_inputs.len == 0) return error.EmptyGroup;
    if (group_inputs.len != group_outputs.len) return error.GroupSizeMismatch;
    if (root_rank >= group_inputs.len) return error.RootRankOutOfRange;
    const src = group_inputs[root_rank];
    for (group_outputs) |dst| {
        if (dst.len != src.len) return error.LengthMismatch;
        @memcpy(dst, src);
    }
}

pub fn evalSendRecv(src_bytes: []const u8, dst_bytes: []u8) EvalError!void {
    if (src_bytes.len != dst_bytes.len) return error.LengthMismatch;
    @memcpy(dst_bytes, src_bytes);
}
