const std = @import("std");
const accy_plan = @import("accy_plan");
const gpu_abi = @import("gpu_abi");

pub const PartitionPlan = accy_plan.PartitionPlan;
pub const MeshAxis = accy_plan.MeshAxis;
pub const AxisBinding = accy_plan.AxisBinding;
pub const ShardSlice = accy_plan.ShardSlice;
pub const DType = gpu_abi.DType;

pub const max_mesh_axes: usize = 16;
pub const max_tensor_rank: usize = 16;

pub const MeshError = error{
    TooManyMeshAxes,
    MeshSizeOverflow,
    ZeroStageCount,
    RankOutOfRange,
    AxisOutOfRange,
    InvalidCoordinate,
    RankOverflow,
    ShapeMismatch,
    ByteSizeMismatch,
    EmptyShardExtent,
};

pub const MeshTopology = struct {
    mesh_axes: []const MeshAxis,
    mesh_shard_count: u32,
    stage_count: u32,
    placement_count: u32,
    strides: [max_mesh_axes]u32,

    pub fn init(plan: PartitionPlan, stage_count: u32) MeshError!MeshTopology {
        if (stage_count == 0) return error.ZeroStageCount;
        if (plan.mesh_axes.len > max_mesh_axes) return error.TooManyMeshAxes;
        const total_u64 = plan.totalDevices() catch return error.MeshSizeOverflow;
        const mesh_shard_count = std.math.cast(u32, total_u64) orelse return error.MeshSizeOverflow;
        if (mesh_shard_count == 0) return error.MeshSizeOverflow;
        const placement_count = std.math.mul(u32, stage_count, mesh_shard_count) catch
            return error.MeshSizeOverflow;

        var strides: [max_mesh_axes]u32 = @splat(1);
        var stride: u32 = 1;
        var idx: usize = plan.mesh_axes.len;
        while (idx > 0) {
            idx -= 1;
            strides[idx] = stride;
            stride = std.math.mul(u32, stride, plan.mesh_axes[idx].size) catch
                return error.MeshSizeOverflow;
        }
        return .{
            .mesh_axes = plan.mesh_axes,
            .mesh_shard_count = mesh_shard_count,
            .stage_count = stage_count,
            .placement_count = placement_count,
            .strides = strides,
        };
    }

    pub fn axisIndex(self: MeshTopology, name: []const u8) ?usize {
        for (self.mesh_axes, 0..) |axis, idx| {
            if (std.mem.eql(u8, axis.name, name)) return idx;
        }
        return null;
    }

    pub fn axisSize(self: MeshTopology, axis_index: usize) u32 {
        return self.mesh_axes[axis_index].size;
    }

    pub fn coordsForShard(self: MeshTopology, mesh_shard: u32, out: []u32) MeshError!void {
        if (mesh_shard >= self.mesh_shard_count) return error.RankOutOfRange;
        if (out.len != self.mesh_axes.len) return error.ShapeMismatch;
        var rem = mesh_shard;
        for (self.mesh_axes, 0..) |axis, idx| {
            const stride = self.strides[idx];
            const coord = rem / stride;
            rem = rem % stride;
            std.debug.assert(coord < axis.size);
            out[idx] = coord;
        }
    }

    pub fn coordForShardAxis(self: MeshTopology, mesh_shard: u32, axis_index: usize) MeshError!u32 {
        if (mesh_shard >= self.mesh_shard_count) return error.RankOutOfRange;
        if (axis_index >= self.mesh_axes.len) return error.AxisOutOfRange;
        const stride = self.strides[axis_index];
        return (mesh_shard / stride) % self.mesh_axes[axis_index].size;
    }

    pub fn shardForCoords(self: MeshTopology, coords: []const u32) MeshError!u32 {
        if (coords.len != self.mesh_axes.len) return error.ShapeMismatch;
        var shard: u32 = 0;
        for (self.mesh_axes, coords, 0..) |axis, coord, idx| {
            if (coord >= axis.size) return error.InvalidCoordinate;
            shard += coord * self.strides[idx];
        }
        return shard;
    }

    pub fn placementRank(self: MeshTopology, stage_index: u32, mesh_shard: u32) MeshError!u32 {
        if (stage_index >= self.stage_count or mesh_shard >= self.mesh_shard_count) {
            return error.RankOutOfRange;
        }
        return stage_index * self.mesh_shard_count + mesh_shard;
    }

    pub fn placementStage(self: MeshTopology, global_rank: u32) MeshError!u32 {
        if (global_rank >= self.placement_count) return error.RankOutOfRange;
        return global_rank / self.mesh_shard_count;
    }

    pub fn placementShard(self: MeshTopology, global_rank: u32) MeshError!u32 {
        if (global_rank >= self.placement_count) return error.RankOutOfRange;
        return global_rank % self.mesh_shard_count;
    }

    pub fn groupMembers(
        self: MeshTopology,
        allocator: std.mem.Allocator,
        stage_index: u32,
        mesh_shard: u32,
        mesh_axis_index: usize,
    ) (MeshError || std.mem.Allocator.Error)![]u32 {
        if (stage_index >= self.stage_count or mesh_shard >= self.mesh_shard_count) {
            return error.RankOutOfRange;
        }
        if (mesh_axis_index >= self.mesh_axes.len) return error.AxisOutOfRange;
        var coords: [max_mesh_axes]u32 = undefined;
        const slice = coords[0..self.mesh_axes.len];
        try self.coordsForShard(mesh_shard, slice);

        const group_size = self.mesh_axes[mesh_axis_index].size;
        const members = try allocator.alloc(u32, group_size);
        for (0..group_size) |rank_idx| {
            slice[mesh_axis_index] = @intCast(rank_idx);
            const member_shard = try self.shardForCoords(slice);
            members[rank_idx] = try self.placementRank(stage_index, member_shard);
        }
        return members;
    }

    pub fn groupKey(
        self: MeshTopology,
        stage_index: u32,
        mesh_shard: u32,
        mesh_axis_index: usize,
    ) MeshError!u64 {
        if (stage_index >= self.stage_count or mesh_shard >= self.mesh_shard_count) {
            return error.RankOutOfRange;
        }
        if (mesh_axis_index >= self.mesh_axes.len) return error.AxisOutOfRange;
        var coords: [max_mesh_axes]u32 = undefined;
        const slice = coords[0..self.mesh_axes.len];
        try self.coordsForShard(mesh_shard, slice);

        var hasher = accy_plan.wire.Fnv1a64{};
        hasher.updateBytes("accy.partition.group");
        hasher.updateU32(stage_index);
        hasher.updateU32(@intCast(mesh_axis_index));
        for (slice, 0..) |coord, idx| {
            hasher.updateU32(if (idx == mesh_axis_index) 0 else coord);
        }
        return hasher.finish();
    }
};

pub fn checkedElementCount(extents: []const u64) error{RankOverflow}!u64 {
    var total: u64 = 1;
    for (extents) |extent| {
        total = std.math.mul(u64, total, extent) catch return error.RankOverflow;
    }
    return total;
}

pub fn sliceTensorBytes(
    dtype: DType,
    global_extents: []const u64,
    global_bytes: []const u8,
    offsets: []const u64,
    local_extents: []const u64,
    out_local_bytes: []u8,
) MeshError!void {
    try copySubBox(
        dtype,
        global_extents,
        offsets,
        local_extents,
        global_bytes,
        out_local_bytes,
        true,
    );
}

pub fn writeTensorSliceBytes(
    dtype: DType,
    global_extents: []const u64,
    global_bytes: []u8,
    offsets: []const u64,
    local_extents: []const u64,
    local_bytes: []const u8,
) MeshError!void {
    try copySubBoxMut(
        dtype,
        global_extents,
        offsets,
        local_extents,
        global_bytes,
        local_bytes,
    );
}

fn validateSubBox(
    dtype: DType,
    global_extents: []const u64,
    offsets: []const u64,
    local_extents: []const u64,
    global_len: usize,
    local_len: usize,
) MeshError!struct { elem_size: usize, local_count: usize } {
    if (global_extents.len > max_tensor_rank) return error.ShapeMismatch;
    if (global_extents.len != offsets.len or global_extents.len != local_extents.len) {
        return error.ShapeMismatch;
    }
    for (global_extents, offsets, local_extents) |g, off, loc| {
        const end = std.math.add(u64, off, loc) catch return error.ShapeMismatch;
        if (end > g) return error.ShapeMismatch;
    }
    const elem_size: usize = dtype.sizeOf();
    const global_count = try checkedElementCount(global_extents);
    const local_count_u64 = try checkedElementCount(local_extents);
    const expected_global = std.math.mul(u64, global_count, elem_size) catch return error.RankOverflow;
    const expected_local = std.math.mul(u64, local_count_u64, elem_size) catch return error.RankOverflow;
    if (global_len != expected_global or local_len != expected_local) {
        return error.ByteSizeMismatch;
    }
    const local_count = std.math.cast(usize, local_count_u64) orelse return error.RankOverflow;
    return .{ .elem_size = elem_size, .local_count = local_count };
}

fn computeRowMajorStrides(extents: []const u64, out: *[max_tensor_rank]u64) MeshError!void {
    var stride: u64 = 1;
    var idx: usize = extents.len;
    while (idx > 0) {
        idx -= 1;
        out[idx] = stride;
        stride = std.math.mul(u64, stride, extents[idx]) catch return error.RankOverflow;
    }
}

fn copySubBox(
    dtype: DType,
    global_extents: []const u64,
    offsets: []const u64,
    local_extents: []const u64,
    global_bytes: []const u8,
    local_bytes: []u8,
    comptime global_to_local: bool,
) MeshError!void {
    comptime std.debug.assert(global_to_local);
    const info = try validateSubBox(
        dtype,
        global_extents,
        offsets,
        local_extents,
        global_bytes.len,
        local_bytes.len,
    );
    if (info.local_count == 0) return;
    if (global_extents.len == 0) {
        @memcpy(local_bytes, global_bytes);
        return;
    }
    var global_strides: [max_tensor_rank]u64 = @splat(1);
    try computeRowMajorStrides(global_extents, &global_strides);
    var coords: [max_tensor_rank]u64 = @splat(0);
    const rank = global_extents.len;
    const inner_len: usize = @intCast(local_extents[rank - 1]);
    const row_bytes = inner_len * info.elem_size;
    const outer_rows = info.local_count / inner_len;
    for (0..outer_rows) |row_idx| {
        var global_elem: u64 = offsets[rank - 1];
        for (0..rank - 1) |d| {
            global_elem += (offsets[d] + coords[d]) * global_strides[d];
        }
        const g_byte: usize = @intCast(global_elem * info.elem_size);
        const l_byte: usize = row_idx * row_bytes;
        @memcpy(local_bytes[l_byte..][0..row_bytes], global_bytes[g_byte..][0..row_bytes]);
        incrementCoords(coords[0 .. rank - 1], local_extents[0 .. rank - 1]);
    }
}

fn copySubBoxMut(
    dtype: DType,
    global_extents: []const u64,
    offsets: []const u64,
    local_extents: []const u64,
    global_bytes: []u8,
    local_bytes: []const u8,
) MeshError!void {
    const info = try validateSubBox(
        dtype,
        global_extents,
        offsets,
        local_extents,
        global_bytes.len,
        local_bytes.len,
    );
    if (info.local_count == 0) return;
    if (global_extents.len == 0) {
        @memcpy(global_bytes, local_bytes);
        return;
    }
    var global_strides: [max_tensor_rank]u64 = @splat(1);
    try computeRowMajorStrides(global_extents, &global_strides);
    var coords: [max_tensor_rank]u64 = @splat(0);
    const rank = global_extents.len;
    const inner_len: usize = @intCast(local_extents[rank - 1]);
    const row_bytes = inner_len * info.elem_size;
    const outer_rows = info.local_count / inner_len;
    for (0..outer_rows) |row_idx| {
        var global_elem: u64 = offsets[rank - 1];
        for (0..rank - 1) |d| {
            global_elem += (offsets[d] + coords[d]) * global_strides[d];
        }
        const g_byte: usize = @intCast(global_elem * info.elem_size);
        const l_byte: usize = row_idx * row_bytes;
        @memcpy(global_bytes[g_byte..][0..row_bytes], local_bytes[l_byte..][0..row_bytes]);
        incrementCoords(coords[0 .. rank - 1], local_extents[0 .. rank - 1]);
    }
}

fn incrementCoords(coords: []u64, extents: []const u64) void {
    var d: usize = coords.len;
    while (d > 0) {
        d -= 1;
        coords[d] += 1;
        if (coords[d] < extents[d]) return;
        coords[d] = 0;
    }
}

pub fn concatAlongAxisBytes(
    dtype: DType,
    outer_elements: u64,
    inner_elements: u64,
    axis_lengths: []const u64,
    shard_buffers: []const []const u8,
    out_bytes: []u8,
) MeshError!void {
    if (axis_lengths.len != shard_buffers.len) return error.ShapeMismatch;
    const elem_size: u64 = dtype.sizeOf();
    const inner_bytes_u64 = std.math.mul(u64, inner_elements, elem_size) catch return error.RankOverflow;
    var total_axis: u64 = 0;
    for (axis_lengths, shard_buffers) |len, buf| {
        total_axis = std.math.add(u64, total_axis, len) catch return error.RankOverflow;
        const expected = std.math.mul(
            u64,
            std.math.mul(u64, outer_elements, len) catch return error.RankOverflow,
            inner_bytes_u64,
        ) catch return error.RankOverflow;
        if (buf.len != expected) return error.ByteSizeMismatch;
    }
    const expected_out = std.math.mul(
        u64,
        std.math.mul(u64, outer_elements, total_axis) catch return error.RankOverflow,
        inner_bytes_u64,
    ) catch return error.RankOverflow;
    if (out_bytes.len != expected_out) return error.ByteSizeMismatch;
    if (expected_out == 0) return;

    const outer: usize = @intCast(outer_elements);
    const inner_bytes: usize = @intCast(inner_bytes_u64);
    const full_stride: usize = @intCast(total_axis * inner_bytes_u64);

    for (0..outer) |o| {
        var axis_byte_cursor: usize = o * full_stride;
        for (axis_lengths, shard_buffers) |len, buf| {
            const chunk_bytes: usize = @intCast(len * inner_bytes);
            const src_off = o * chunk_bytes;
            @memcpy(out_bytes[axis_byte_cursor..][0..chunk_bytes], buf[src_off..][0..chunk_bytes]);
            axis_byte_cursor += chunk_bytes;
        }
    }
}

pub fn extractAxisSliceBytes(
    dtype: DType,
    outer_elements: u64,
    full_axis_len: u64,
    inner_elements: u64,
    axis_offset: u64,
    axis_length: u64,
    full_bytes: []const u8,
    out_slice_bytes: []u8,
) MeshError!void {
    const end = std.math.add(u64, axis_offset, axis_length) catch return error.ShapeMismatch;
    if (end > full_axis_len) return error.ShapeMismatch;
    const elem_size: u64 = dtype.sizeOf();
    const inner_bytes_u64 = std.math.mul(u64, inner_elements, elem_size) catch return error.RankOverflow;
    const expected_full = std.math.mul(
        u64,
        std.math.mul(u64, outer_elements, full_axis_len) catch return error.RankOverflow,
        inner_bytes_u64,
    ) catch return error.RankOverflow;
    const expected_out = std.math.mul(
        u64,
        std.math.mul(u64, outer_elements, axis_length) catch return error.RankOverflow,
        inner_bytes_u64,
    ) catch return error.RankOverflow;
    if (full_bytes.len != expected_full or out_slice_bytes.len != expected_out) {
        return error.ByteSizeMismatch;
    }
    if (expected_out == 0) return;

    const outer: usize = @intCast(outer_elements);
    const full_stride: usize = @intCast(full_axis_len * inner_bytes_u64);
    const slice_bytes: usize = @intCast(axis_length * inner_bytes_u64);
    const offset_bytes: usize = @intCast(axis_offset * inner_bytes_u64);
    for (0..outer) |o| {
        const src_off = o * full_stride + offset_bytes;
        const dst_off = o * slice_bytes;
        @memcpy(out_slice_bytes[dst_off..][0..slice_bytes], full_bytes[src_off..][0..slice_bytes]);
    }
}
