const std = @import("std");
const profile = @import("profile.zig");
const wire = @import("wire.zig");

pub const NumericalProfile = profile.NumericalProfile;
pub const ReductionOrder = profile.ReductionOrder;

pub const magic = "ACPP";
pub const version: u32 = 1;

pub const MeshAxis = struct {
    name: []const u8,
    size: u32,
};

pub const AxisBinding = struct {
    tensor_axis: []const u8,
    mesh_axis: []const u8,
    weights: []const u32 = &.{},
};

pub const StageCut = struct {
    node_index: u32,
    stage_id: u32,
};

pub const PartitionPlan = struct {
    mesh_axes: []const MeshAxis = &.{},
    bindings: []const AxisBinding = &.{},
    stage_cuts: []const StageCut = &.{},
    reduction_order: ReductionOrder = .canonical_tree,
    numerical_profile: NumericalProfile = .reproducible,

    pub fn validate(self: PartitionPlan) ValidationError!void {
        return validatePlan(self);
    }

    pub fn fingerprint(self: PartitionPlan) u64 {
        return planFingerprint(self);
    }

    pub fn findMeshAxis(self: PartitionPlan, name: []const u8) ?MeshAxis {
        for (self.mesh_axes) |axis| {
            if (std.mem.eql(u8, axis.name, name)) return axis;
        }
        return null;
    }

    pub fn findBinding(self: PartitionPlan, tensor_axis: []const u8) ?AxisBinding {
        for (self.bindings) |binding| {
            if (std.mem.eql(u8, binding.tensor_axis, tensor_axis)) return binding;
        }
        return null;
    }

    pub fn totalDevices(self: PartitionPlan) error{Overflow}!u64 {
        var total: u64 = 1;
        for (self.mesh_axes) |axis| {
            total = try std.math.mul(u64, total, axis.size);
        }
        return total;
    }
};

pub const schema_definition = wire.schemaDefinition(PartitionPlan);
pub const schema_fingerprint = wire.comptimeFnv1a64(schema_definition);

comptime {
    if (schema_fingerprint != 0x22f3e05ee7a7c6e0) {
        @compileError("Update ACPP version and pinned schema together");
    }
}

pub const ValidationError = error{
    EmptyAxisName,
    ZeroMeshAxisSize,
    DuplicateMeshAxis,
    DuplicateAxisBinding,
    UnknownMeshAxis,
    WeightCountMismatch,
    NonPositiveWeight,
    WeightSumOverflow,
    DuplicateStageCut,
    UnsortedStageCuts,
    IncompatibleReductionOrder,
};

pub const DecodeError = ValidationError || wire.Error || error{
    InvalidMagic,
    UnsupportedVersion,
    SchemaMismatch,
    InvalidTag,
};

pub const Limits = struct {
    serialized_bytes: usize = 1024 * 1024,
    string_bytes: usize = 4096,
    mesh_axes: usize = 64,
    bindings: usize = 1024,
    weights_per_binding: usize = 4096,
    total_weights: usize = 65536,
    stage_cuts: usize = 4096,
};

pub const ShardSlice = struct {
    offset: u64,
    length: u64,
};

pub const ShardError = error{
    ZeroMeshAxisSize,
    WeightCountMismatch,
    NonPositiveWeight,
    WeightSumOverflow,
    RankOutOfRange,
};

pub fn shardRange(
    extent: u64,
    mesh_size: u32,
    weights: []const u32,
    rank: u32,
) ShardError!ShardSlice {
    if (mesh_size == 0) return error.ZeroMeshAxisSize;
    if (rank >= mesh_size) return error.RankOutOfRange;
    if (weights.len == 0) {
        const size: u64 = mesh_size;
        const base = extent / size;
        const rem = extent % size;
        const r: u64 = rank;
        const offset = r * base + @min(r, rem);
        const length = base + @as(u64, @intFromBool(r < rem));
        return .{ .offset = offset, .length = length };
    }
    if (weights.len != mesh_size) return error.WeightCountMismatch;
    var total_weight: u64 = 0;
    for (weights) |weight| {
        if (weight == 0) return error.NonPositiveWeight;
        total_weight = std.math.add(u64, total_weight, weight) catch return error.WeightSumOverflow;
    }
    var prefix: u64 = 0;
    for (weights[0..rank]) |weight| prefix += weight;
    const next_prefix = prefix + weights[rank];
    const start = mulDivFloor(extent, prefix, total_weight);
    const end = mulDivFloor(extent, next_prefix, total_weight);
    return .{ .offset = start, .length = end - start };
}

fn mulDivFloor(a: u64, b: u64, denom: u64) u64 {
    const prod: u128 = @as(u128, a) * @as(u128, b);
    return @intCast(prod / @as(u128, denom));
}

pub fn validatePlan(plan: PartitionPlan) ValidationError!void {
    if (!plan.numerical_profile.permitsReductionOrder(plan.reduction_order)) {
        return error.IncompatibleReductionOrder;
    }
    for (plan.mesh_axes, 0..) |axis, index| {
        if (axis.name.len == 0) return error.EmptyAxisName;
        if (axis.size == 0) return error.ZeroMeshAxisSize;
        for (plan.mesh_axes[0..index]) |seen| {
            if (std.mem.eql(u8, seen.name, axis.name)) return error.DuplicateMeshAxis;
        }
    }
    for (plan.bindings, 0..) |binding, index| {
        if (binding.tensor_axis.len == 0 or binding.mesh_axis.len == 0) {
            return error.EmptyAxisName;
        }
        for (plan.bindings[0..index]) |seen| {
            if (std.mem.eql(u8, seen.tensor_axis, binding.tensor_axis)) {
                return error.DuplicateAxisBinding;
            }
        }
        const mesh = plan.findMeshAxis(binding.mesh_axis) orelse return error.UnknownMeshAxis;
        if (binding.weights.len != 0) {
            if (binding.weights.len != mesh.size) return error.WeightCountMismatch;
            var total: u64 = 0;
            for (binding.weights) |weight| {
                if (weight == 0) return error.NonPositiveWeight;
                total = std.math.add(u64, total, weight) catch return error.WeightSumOverflow;
            }
        }
    }
    for (plan.stage_cuts, 0..) |cut, index| {
        if (index > 0) {
            const prev = plan.stage_cuts[index - 1];
            if (cut.node_index == prev.node_index) return error.DuplicateStageCut;
            if (cut.node_index < prev.node_index) return error.UnsortedStageCuts;
        }
    }
}

pub fn planFingerprint(plan: PartitionPlan) u64 {
    var hasher = wire.Fnv1a64{};
    hasher.updateBytes("accy.partition.plan");
    hasher.updateU32(version);
    hasher.updateU64(schema_fingerprint);
    hasher.updateU8(@backingInt(plan.numerical_profile));
    hasher.updateU8(@backingInt(plan.reduction_order));
    hasher.updateU64(plan.mesh_axes.len);
    for (plan.mesh_axes) |axis| {
        hasher.updateLengthPrefixedBytes(axis.name);
        hasher.updateU32(axis.size);
    }
    hasher.updateU64(plan.bindings.len);
    for (plan.bindings) |binding| {
        hasher.updateLengthPrefixedBytes(binding.tensor_axis);
        hasher.updateLengthPrefixedBytes(binding.mesh_axis);
        hasher.updateU64(binding.weights.len);
        for (binding.weights) |weight| hasher.updateU32(weight);
    }
    hasher.updateU64(plan.stage_cuts.len);
    for (plan.stage_cuts) |cut| {
        hasher.updateU32(cut.node_index);
        hasher.updateU32(cut.stage_id);
    }
    return hasher.finish();
}

pub const OwnedPartitionPlan = struct {
    arena: std.heap.ArenaAllocator,
    plan: PartitionPlan,

    pub fn deinit(self: *OwnedPartitionPlan) void {
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn view(self: *const OwnedPartitionPlan) PartitionPlan {
        return self.plan;
    }

    pub fn fingerprint(self: *const OwnedPartitionPlan) u64 {
        return self.plan.fingerprint();
    }
};

pub const Builder = struct {
    allocator: std.mem.Allocator,
    arena: std.heap.ArenaAllocator,
    mesh_axes: std.ArrayListUnmanaged(MeshAxis) = .empty,
    bindings: std.ArrayListUnmanaged(AxisBinding) = .empty,
    stage_cuts: std.ArrayListUnmanaged(StageCut) = .empty,
    reduction_order: ReductionOrder = .canonical_tree,
    numerical_profile: NumericalProfile = .reproducible,

    pub fn init(allocator: std.mem.Allocator) Builder {
        return .{
            .allocator = allocator,
            .arena = std.heap.ArenaAllocator.init(allocator),
        };
    }

    pub fn deinit(self: *Builder) void {
        self.stage_cuts.deinit(self.allocator);
        self.bindings.deinit(self.allocator);
        self.mesh_axes.deinit(self.allocator);
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn setNumericalProfile(self: *Builder, value: NumericalProfile) *Builder {
        self.numerical_profile = value;
        return self;
    }

    pub fn setReductionOrder(self: *Builder, value: ReductionOrder) *Builder {
        self.reduction_order = value;
        return self;
    }

    pub fn addMeshAxis(self: *Builder, name: []const u8, size: u32) !void {
        if (name.len == 0) return error.EmptyAxisName;
        if (size == 0) return error.ZeroMeshAxisSize;
        for (self.mesh_axes.items) |seen| {
            if (std.mem.eql(u8, seen.name, name)) return error.DuplicateMeshAxis;
        }
        const owned_name = try self.arena.allocator().dupe(u8, name);
        try self.mesh_axes.append(self.allocator, .{ .name = owned_name, .size = size });
    }

    pub fn bindAxis(self: *Builder, tensor_axis: []const u8, mesh_axis: []const u8) !void {
        return self.bindAxisWeighted(tensor_axis, mesh_axis, &.{});
    }

    pub fn bindAxisWeighted(
        self: *Builder,
        tensor_axis: []const u8,
        mesh_axis: []const u8,
        weights: []const u32,
    ) !void {
        if (tensor_axis.len == 0 or mesh_axis.len == 0) return error.EmptyAxisName;
        for (self.bindings.items) |seen| {
            if (std.mem.eql(u8, seen.tensor_axis, tensor_axis)) return error.DuplicateAxisBinding;
        }
        const mesh = for (self.mesh_axes.items) |axis| {
            if (std.mem.eql(u8, axis.name, mesh_axis)) break axis;
        } else return error.UnknownMeshAxis;
        if (weights.len != 0) {
            if (weights.len != mesh.size) return error.WeightCountMismatch;
            var total: u64 = 0;
            for (weights) |weight| {
                if (weight == 0) return error.NonPositiveWeight;
                total = std.math.add(u64, total, weight) catch return error.WeightSumOverflow;
            }
        }
        const arena_alloc = self.arena.allocator();
        const owned_tensor = try arena_alloc.dupe(u8, tensor_axis);
        const owned_mesh = try arena_alloc.dupe(u8, mesh_axis);
        const owned_weights = if (weights.len != 0)
            try arena_alloc.dupe(u32, weights)
        else
            &.{};
        try self.bindings.append(self.allocator, .{
            .tensor_axis = owned_tensor,
            .mesh_axis = owned_mesh,
            .weights = owned_weights,
        });
    }

    pub fn addStageCut(self: *Builder, node_index: u32, stage_id: u32) !void {
        if (self.stage_cuts.items.len > 0) {
            const prev = self.stage_cuts.items[self.stage_cuts.items.len - 1];
            if (node_index == prev.node_index) return error.DuplicateStageCut;
            if (node_index < prev.node_index) return error.UnsortedStageCuts;
        }
        try self.stage_cuts.append(self.allocator, .{
            .node_index = node_index,
            .stage_id = stage_id,
        });
    }

    pub fn build(self: *Builder) !OwnedPartitionPlan {
        const candidate = PartitionPlan{
            .mesh_axes = self.mesh_axes.items,
            .bindings = self.bindings.items,
            .stage_cuts = self.stage_cuts.items,
            .reduction_order = self.reduction_order,
            .numerical_profile = self.numerical_profile,
        };
        try candidate.validate();

        var arena = std.heap.ArenaAllocator.init(self.allocator);
        errdefer arena.deinit();
        const out_alloc = arena.allocator();

        const mesh_axes = try out_alloc.alloc(MeshAxis, candidate.mesh_axes.len);
        for (candidate.mesh_axes, mesh_axes) |src, *dst| {
            dst.* = .{
                .name = try out_alloc.dupe(u8, src.name),
                .size = src.size,
            };
        }
        const bindings = try out_alloc.alloc(AxisBinding, candidate.bindings.len);
        for (candidate.bindings, bindings) |src, *dst| {
            dst.* = .{
                .tensor_axis = try out_alloc.dupe(u8, src.tensor_axis),
                .mesh_axis = try out_alloc.dupe(u8, src.mesh_axis),
                .weights = if (src.weights.len != 0) try out_alloc.dupe(u32, src.weights) else &.{},
            };
        }
        const stage_cuts = try out_alloc.dupe(StageCut, candidate.stage_cuts);

        return .{
            .arena = arena,
            .plan = .{
                .mesh_axes = mesh_axes,
                .bindings = bindings,
                .stage_cuts = stage_cuts,
                .reduction_order = candidate.reduction_order,
                .numerical_profile = candidate.numerical_profile,
            },
        };
    }
};

pub fn encode(allocator: std.mem.Allocator, plan: PartitionPlan) ![]u8 {
    try plan.validate();
    var writer = wire.ByteWriter{};
    errdefer writer.deinit(allocator);

    try writer.writeRaw(allocator, magic);
    try writer.writeU32(allocator, version);
    try writer.writeU64(allocator, schema_fingerprint);

    const mesh_len = std.math.cast(u32, plan.mesh_axes.len) orelse return error.InvalidArtifact;
    try writer.writeU32(allocator, mesh_len);
    for (plan.mesh_axes) |axis| {
        try writer.writeLengthPrefixedBytes(allocator, axis.name);
        try writer.writeU32(allocator, axis.size);
    }

    const bind_len = std.math.cast(u32, plan.bindings.len) orelse return error.InvalidArtifact;
    try writer.writeU32(allocator, bind_len);
    for (plan.bindings) |binding| {
        try writer.writeLengthPrefixedBytes(allocator, binding.tensor_axis);
        try writer.writeLengthPrefixedBytes(allocator, binding.mesh_axis);
        const weight_len = std.math.cast(u32, binding.weights.len) orelse return error.InvalidArtifact;
        try writer.writeU32(allocator, weight_len);
        for (binding.weights) |weight| try writer.writeU32(allocator, weight);
    }

    const cut_len = std.math.cast(u32, plan.stage_cuts.len) orelse return error.InvalidArtifact;
    try writer.writeU32(allocator, cut_len);
    for (plan.stage_cuts) |cut| {
        try writer.writeU32(allocator, cut.node_index);
        try writer.writeU32(allocator, cut.stage_id);
    }

    try writer.writeU8(allocator, @backingInt(plan.reduction_order));
    try writer.writeU8(allocator, @backingInt(plan.numerical_profile));

    return writer.toOwnedSlice(allocator);
}

pub fn decode(
    allocator: std.mem.Allocator,
    bytes: []const u8,
    limits: Limits,
) DecodeError!OwnedPartitionPlan {
    if (bytes.len > limits.serialized_bytes) return error.LimitExceeded;
    var reader = wire.ByteReader{ .bytes = bytes };

    const header_magic = try reader.readRaw(magic.len);
    if (!std.mem.eql(u8, header_magic, magic)) return error.InvalidMagic;
    if (try reader.readU32() != version) return error.UnsupportedVersion;
    if (try reader.readU64() != schema_fingerprint) return error.SchemaMismatch;

    var arena = std.heap.ArenaAllocator.init(allocator);
    errdefer arena.deinit();
    const out = arena.allocator();

    const mesh_count: usize = try reader.readU32();
    if (mesh_count > limits.mesh_axes) return error.LimitExceeded;
    if (mesh_count > reader.remaining() / 8) return error.Truncated;
    const mesh_axes = try out.alloc(MeshAxis, mesh_count);
    for (mesh_axes) |*axis| {
        const name = try reader.readLengthPrefixedBytes(limits.string_bytes);
        const size = try reader.readU32();
        axis.* = .{ .name = try out.dupe(u8, name), .size = size };
    }

    const binding_count: usize = try reader.readU32();
    if (binding_count > limits.bindings) return error.LimitExceeded;
    if (binding_count > reader.remaining() / 12) return error.Truncated;
    const bindings = try out.alloc(AxisBinding, binding_count);
    var total_weights: usize = 0;
    for (bindings) |*binding| {
        const tensor_axis = try reader.readLengthPrefixedBytes(limits.string_bytes);
        const mesh_axis = try reader.readLengthPrefixedBytes(limits.string_bytes);
        const weight_count: usize = try reader.readU32();
        if (weight_count > limits.weights_per_binding) return error.LimitExceeded;
        total_weights = std.math.add(usize, total_weights, weight_count) catch return error.LimitExceeded;
        if (total_weights > limits.total_weights) return error.LimitExceeded;
        if (weight_count > reader.remaining() / 4) return error.Truncated;
        const weights = if (weight_count != 0) try out.alloc(u32, weight_count) else &.{};
        for (weights) |*weight| weight.* = try reader.readU32();
        binding.* = .{
            .tensor_axis = try out.dupe(u8, tensor_axis),
            .mesh_axis = try out.dupe(u8, mesh_axis),
            .weights = weights,
        };
    }

    const cut_count: usize = try reader.readU32();
    if (cut_count > limits.stage_cuts) return error.LimitExceeded;
    if (cut_count > reader.remaining() / 8) return error.Truncated;
    const stage_cuts = try out.alloc(StageCut, cut_count);
    for (stage_cuts) |*cut| {
        cut.* = .{
            .node_index = try reader.readU32(),
            .stage_id = try reader.readU32(),
        };
    }

    const reduction_order = std.enums.fromInt(ReductionOrder, try reader.readU8()) orelse
        return error.InvalidTag;
    const numerical_profile = std.enums.fromInt(NumericalProfile, try reader.readU8()) orelse
        return error.InvalidTag;
    try reader.expectDone();

    const plan = PartitionPlan{
        .mesh_axes = mesh_axes,
        .bindings = bindings,
        .stage_cuts = stage_cuts,
        .reduction_order = reduction_order,
        .numerical_profile = numerical_profile,
    };
    try plan.validate();

    return .{
        .arena = arena,
        .plan = plan,
    };
}
