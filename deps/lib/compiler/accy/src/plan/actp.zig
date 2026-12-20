const std = @import("std");
const philox_contract = @import("philox_contract.zig");
const wire = @import("wire.zig");

pub const magic: u32 = std.mem.readInt(u32, "ACTP", .little);
pub const version: u32 = 4;

pub const max_custom_call_operands: usize = 4;
pub const max_scan_carries: usize = 16;
pub const max_scan_consts: usize = 16;
pub const max_scan_xs: usize = 32;
pub const max_scan_ys: usize = 32;
pub const max_scan_depth: usize = 8;
pub const max_scan_operands: usize = max_scan_consts + max_scan_carries + max_scan_xs;

pub const DType = enum(u8) {
    i1 = 0,
    i8 = 1,
    i16 = 2,
    i32 = 3,
    i64 = 4,
    u8 = 5,
    u16 = 6,
    u32 = 7,
    u64 = 8,
    f16 = 9,
    bf16 = 10,
    f32 = 11,
    f64 = 12,

    pub fn sizeOf(self: DType) usize {
        return switch (self) {
            .i1, .i8, .u8 => 1,
            .i16, .u16, .f16, .bf16 => 2,
            .i32, .u32, .f32 => 4,
            .i64, .u64, .f64 => 8,
        };
    }

    pub fn isFloat(self: DType) bool {
        return switch (self) {
            .f16, .bf16, .f32, .f64 => true,
            else => false,
        };
    }

    pub fn isInt(self: DType) bool {
        return switch (self) {
            .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64 => true,
            else => false,
        };
    }

    pub fn wireCode(self: DType) u32 {
        return @backingInt(self);
    }

    pub fn fromWireCode(code: u32) Error!DType {
        return std.enums.fromInt(DType, code) orelse error.UnknownTag;
    }
};

pub const Id = struct {
    index: u32,
};

pub const Dim = struct {
    name: []const u8,
    extent: i64,
};

pub const Type = struct {
    dtype: DType,
    dims: []const Dim,

    pub fn scalar(dtype: DType) Type {
        return .{ .dtype = dtype, .dims = &.{} };
    }

    pub fn rank(self: Type) usize {
        return self.dims.len;
    }

    pub fn eql(self: Type, other: Type) bool {
        if (self.dtype != other.dtype or self.dims.len != other.dims.len) return false;
        for (self.dims, other.dims) |lhs, rhs| {
            if (lhs.extent != rhs.extent or !std.mem.eql(u8, lhs.name, rhs.name)) return false;
        }
        return true;
    }

    pub fn elementCount(self: Type) Error!u64 {
        var total: u64 = 1;
        var has_zero = false;
        for (self.dims) |dim| {
            if (dim.extent < 0) return error.InvalidDimension;
            if (dim.extent == 0) {
                has_zero = true;
                continue;
            }
            if (!has_zero) {
                total = std.math.mul(u64, total, @intCast(dim.extent)) catch
                    return error.ShapeElementOverflow;
            }
        }
        return if (has_zero) 0 else total;
    }

    pub fn byteCount(self: Type) Error!usize {
        const count = try self.elementCount();
        const bytes = std.math.mul(u64, count, self.dtype.sizeOf()) catch
            return error.ShapeByteOverflow;
        return std.math.cast(usize, bytes) orelse error.ShapeByteOverflow;
    }
};

pub const Unary = enum(u8) {
    neg = 0,
    abs = 1,
    exp = 2,
    log = 3,
    sqrt = 4,
    tanh = 5,
    sin = 6,
    cos = 7,
    tan = 8,
    stop_gradient = 9,
};

pub const Binary = enum(u8) {
    add = 0,
    sub = 1,
    mul = 2,
    div = 3,
    max = 4,
    min = 5,
    pow = 6,
};

pub const Reducer = enum(u8) {
    sum = 0,
    max = 1,
    min = 2,
};

pub const CompareDirection = enum(u8) {
    lt = 0,
    le = 1,
    gt = 2,
    ge = 3,
    eq = 4,
    ne = 5,
};

pub const ScanDirection = enum(u8) {
    forward = 0,
    reverse = 1,
};

pub const Parameter = struct {
    index: usize,
};

pub const Constant = struct {
    payload: []const u8,
};

pub const UnaryOp = struct {
    op: Unary,
    input: Id,
};

pub const BinaryOp = struct {
    op: Binary,
    lhs: Id,
    rhs: Id,
};

pub const Iota = struct {
    axis: i64,
};

pub const Broadcast = struct {
    input: Id,
    sizes: []const i64,
};

pub const BroadcastInDim = struct {
    input: Id,
    broadcast_dims: []const i64,
};

pub const Reshape = struct {
    input: Id,
    new_shape: []const i64,
};

pub const Transpose = struct {
    input: Id,
    permutation: []const i64,
};

pub const Reduce = struct {
    input: Id,
    init: Id,
    reducer: Reducer,
    dimensions: []const i64,
};

pub const Gather = struct {
    input: Id,
    indices: Id,
    axis: i64,
    batch_dims: u32 = 0,
};

pub const ScatterAdd = struct {
    input: Id,
    indices: Id,
    updates: Id,
    axis: i64,
    batch_dims: u32 = 0,
};

pub const DotGeneral = struct {
    lhs: Id,
    rhs: Id,
    lhs_contract: []const i64,
    rhs_contract: []const i64,
    lhs_batch: []const i64,
    rhs_batch: []const i64,
};

pub const Compare = struct {
    lhs: Id,
    rhs: Id,
    direction: CompareDirection,
};

pub const Select = struct {
    pred: Id,
    on_true: Id,
    on_false: Id,
};

pub const CustomCall = struct {
    target: []const u8,
    version: u32 = 1,
    operands: []const Id,
};

pub const Subgraph = struct {
    values: []const Type,
    operations: []const Operation,
    parameters: []const Id,
    outputs: []const Id,

    pub fn typeOf(self: Subgraph, id: Id) Type {
        return self.values[id.index];
    }
};

pub const Scan = struct {
    length: i64,
    direction: ScanDirection,
    axis: []const u8,
    consts: []const Id,
    inits: []const Id,
    xs: []const Id,
    body: *const Subgraph,

    pub fn operandCount(self: Scan) usize {
        return self.consts.len + self.inits.len + self.xs.len;
    }

    pub fn operand(self: Scan, index: usize) Id {
        if (index < self.consts.len) return self.consts[index];
        const carry = index - self.consts.len;
        if (carry < self.inits.len) return self.inits[carry];
        return self.xs[carry - self.inits.len];
    }

    pub fn yCount(self: Scan) usize {
        return self.body.outputs.len - self.inits.len;
    }

    pub fn resultCount(self: Scan) usize {
        return self.body.outputs.len;
    }
};

pub const Projection = struct {
    source: Id,
    index: usize,
};

pub const Kind = union(enum(u8)) {
    parameter: Parameter,
    constant: Constant,
    unary: UnaryOp,
    binary: BinaryOp,
    iota: Iota,
    broadcast: Broadcast,
    broadcast_in_dim: BroadcastInDim,
    reshape: Reshape,
    transpose: Transpose,
    reduce: Reduce,
    gather: Gather,
    scatter_add: ScatterAdd,
    dot_general: DotGeneral,
    compare: Compare,
    select: Select,
    custom_call: CustomCall,
    scan: Scan,
    projection: Projection,
};

pub const Tag = std.meta.Tag(Kind);

pub const Operation = struct {
    id: Id,
    result: Type,
    kind: Kind,
};

pub const ProgramView = struct {
    name: []const u8,
    values: []const Type,
    operations: []const Operation,
    parameters: []const Id,
    outputs: []const Id,

    pub fn subgraph(self: ProgramView) Subgraph {
        return .{
            .values = self.values,
            .operations = self.operations,
            .parameters = self.parameters,
            .outputs = self.outputs,
        };
    }

    pub fn fingerprint(self: ProgramView) u64 {
        var hasher = wire.Fnv1a64{};
        hasher.updateBytes("accy.actp.v4");
        hasher.updateLengthPrefixedBytes(self.name);
        hashSubgraph(&hasher, self.subgraph());
        return hasher.finish();
    }
};

pub const OwnedProgram = struct {
    arena: std.heap.ArenaAllocator,
    name: []const u8,
    values: []const Type,
    operations: []const Operation,
    parameters: []const Id,
    outputs: []const Id,

    pub fn deinit(self: *OwnedProgram) void {
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn view(self: *const OwnedProgram) ProgramView {
        return .{
            .name = self.name,
            .values = self.values,
            .operations = self.operations,
            .parameters = self.parameters,
            .outputs = self.outputs,
        };
    }

    pub fn fingerprint(self: *const OwnedProgram) u64 {
        return self.view().fingerprint();
    }

    pub fn typeOf(self: *const OwnedProgram, id: Id) Type {
        return self.values[id.index];
    }
};

pub const Limits = struct {
    serialized_bytes: usize = 16 * 1024 * 1024,
    string_bytes: usize = 64 * 1024,
    payload_bytes: usize = 8 * 1024 * 1024,
    operations: usize = 65536,
    rank: usize = 32,
    outputs: usize = 1024,
};

pub const Error = wire.Error || philox_contract.TargetError || error{
    BadMagic,
    UnsupportedVersion,
    UnknownTag,
    InvalidReference,
    InvalidProgram,
    TooManyOperands,
    ScanTooDeep,
    InvalidDimension,
    ShapeElementOverflow,
    ShapeByteOverflow,
    ShapeMismatch,
    DTypeMismatch,
    RankMismatch,
    AxisOutOfRange,
    AxisExtentMismatch,
    PayloadLengthMismatch,
    InvalidCustomCallContract,
    UnsupportedCustomCallArity,
    ScanLengthNegative,
    ScanWithoutResults,
    ScanArityMismatch,
    ScanCarryCapacity,
    ScanConstCapacity,
    ScanInputCapacity,
    ScanOutputCapacity,
    ScanAxisMissing,
};

pub fn validateDims(dims: []const Dim) Error!void {
    for (dims, 0..) |dim, index| {
        if (dim.name.len == 0) return error.AxisNameEmpty;
        if (dim.extent < 0) return error.InvalidDimension;
        for (dims[0..index]) |seen| {
            if (std.mem.eql(u8, seen.name, dim.name)) return error.DuplicateAxis;
        }
    }
}

fn copyDims(allocator: std.mem.Allocator, dims: []const Dim) Error![]const Dim {
    try validateDims(dims);
    const owned = try allocator.alloc(Dim, dims.len);
    for (dims, owned) |dim, *slot| {
        slot.* = .{ .name = try allocator.dupe(u8, dim.name), .extent = dim.extent };
    }
    return owned;
}

fn extentsSlice(allocator: std.mem.Allocator, dims: []const Dim) Error![]const i64 {
    const owned = try allocator.alloc(i64, dims.len);
    for (dims, owned) |dim, *slot| slot.* = dim.extent;
    return owned;
}

pub const Builder = struct {
    allocator: std.mem.Allocator,
    arena: std.heap.ArenaAllocator,
    name: []const u8,
    values: std.ArrayListUnmanaged(Type) = .empty,
    operations: std.ArrayListUnmanaged(Operation) = .empty,
    parameters: std.ArrayListUnmanaged(Id) = .empty,

    pub fn init(allocator: std.mem.Allocator, name: []const u8) Error!Builder {
        var arena = std.heap.ArenaAllocator.init(allocator);
        errdefer arena.deinit();
        const owned_name = try arena.allocator().dupe(u8, name);
        return .{
            .allocator = allocator,
            .arena = arena,
            .name = owned_name,
        };
    }

    pub fn deinit(self: *Builder) void {
        self.parameters.deinit(self.allocator);
        self.operations.deinit(self.allocator);
        self.values.deinit(self.allocator);
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn typeOf(self: *const Builder, id: Id) Error!Type {
        if (id.index >= self.values.items.len) return error.InvalidReference;
        return self.values.items[id.index];
    }

    fn appendOp(self: *Builder, result: Type, kind: Kind) Error!Id {
        _ = try result.byteCount();
        const index = std.math.cast(u32, self.values.items.len) orelse return error.LimitExceeded;
        const id = Id{ .index = index };
        try self.values.append(self.allocator, result);
        try self.operations.append(self.allocator, .{
            .id = id,
            .result = result,
            .kind = kind,
        });
        return id;
    }

    pub fn parameter(self: *Builder, dtype: DType, dims: []const Dim) Error!Id {
        const ty = Type{ .dtype = dtype, .dims = try copyDims(self.arena.allocator(), dims) };
        const param_index = self.parameters.items.len;
        const id = try self.appendOp(ty, .{ .parameter = .{ .index = param_index } });
        try self.parameters.append(self.allocator, id);
        return id;
    }

    pub fn constantBytes(
        self: *Builder,
        dtype: DType,
        dims: []const Dim,
        payload: []const u8,
    ) Error!Id {
        const ty = Type{ .dtype = dtype, .dims = try copyDims(self.arena.allocator(), dims) };
        if (payload.len != try ty.byteCount()) return error.PayloadLengthMismatch;
        const owned = try self.arena.allocator().dupe(u8, payload);
        return self.appendOp(ty, .{ .constant = .{ .payload = owned } });
    }

    pub fn scalarU32(self: *Builder, value: u32) Error!Id {
        var encoded: [4]u8 = undefined;
        std.mem.writeInt(u32, &encoded, value, .little);
        return self.constantBytes(.u32, &.{}, &encoded);
    }

    pub fn scalarF32(self: *Builder, value: f32) Error!Id {
        var encoded: [4]u8 = undefined;
        std.mem.writeInt(u32, &encoded, @bitCast(value), .little);
        return self.constantBytes(.f32, &.{}, &encoded);
    }

    pub fn scalarF64(self: *Builder, value: f64) Error!Id {
        var encoded: [8]u8 = undefined;
        std.mem.writeInt(u64, &encoded, @bitCast(value), .little);
        return self.constantBytes(.f64, &.{}, &encoded);
    }

    pub fn iota(self: *Builder, dtype: DType, dims: []const Dim, axis: i64) Error!Id {
        if (axis < 0 or axis >= @as(i64, @intCast(dims.len))) return error.AxisOutOfRange;
        if (!dtype.isInt() and !dtype.isFloat()) return error.DTypeMismatch;
        const ty = Type{ .dtype = dtype, .dims = try copyDims(self.arena.allocator(), dims) };
        return self.appendOp(ty, .{ .iota = .{ .axis = axis } });
    }

    pub fn unary(self: *Builder, op: Unary, input: Id) Error!Id {
        const ty = try self.typeOf(input);
        return self.appendOp(ty, .{ .unary = .{ .op = op, .input = input } });
    }

    pub fn binary(self: *Builder, op: Binary, lhs: Id, rhs: Id) Error!Id {
        const lhs_ty = try self.typeOf(lhs);
        const rhs_ty = try self.typeOf(rhs);
        if (lhs_ty.dtype != rhs_ty.dtype) return error.DTypeMismatch;
        if (!lhs_ty.eql(rhs_ty)) return error.ShapeMismatch;
        return self.appendOp(lhs_ty, .{ .binary = .{ .op = op, .lhs = lhs, .rhs = rhs } });
    }

    pub fn compare(self: *Builder, direction: CompareDirection, lhs: Id, rhs: Id) Error!Id {
        const lhs_ty = try self.typeOf(lhs);
        const rhs_ty = try self.typeOf(rhs);
        if (lhs_ty.dtype != rhs_ty.dtype) return error.DTypeMismatch;
        if (!lhs_ty.eql(rhs_ty)) return error.ShapeMismatch;
        return self.appendOp(
            .{ .dtype = .i1, .dims = lhs_ty.dims },
            .{ .compare = .{ .lhs = lhs, .rhs = rhs, .direction = direction } },
        );
    }

    pub fn select(self: *Builder, pred: Id, on_true: Id, on_false: Id) Error!Id {
        const pred_ty = try self.typeOf(pred);
        const true_ty = try self.typeOf(on_true);
        const false_ty = try self.typeOf(on_false);
        if (pred_ty.dtype != .i1) return error.DTypeMismatch;
        if (true_ty.dtype != false_ty.dtype) return error.DTypeMismatch;
        if (!true_ty.eql(false_ty)) return error.ShapeMismatch;
        if (pred_ty.rank() != 0 and !sameDimSlice(pred_ty.dims, true_ty.dims)) {
            return error.ShapeMismatch;
        }
        return self.appendOp(true_ty, .{
            .select = .{ .pred = pred, .on_true = on_true, .on_false = on_false },
        });
    }

    pub fn broadcast(self: *Builder, input: Id, result_dims: []const Dim) Error!Id {
        const input_ty = try self.typeOf(input);
        const owned_dims = try copyDims(self.arena.allocator(), result_dims);
        if (owned_dims.len < input_ty.dims.len) return error.RankMismatch;
        const prefix_len = owned_dims.len - input_ty.dims.len;
        if (!sameDimSlice(owned_dims[prefix_len..], input_ty.dims)) return error.ShapeMismatch;
        const sizes = try extentsSlice(self.arena.allocator(), owned_dims[0..prefix_len]);
        return self.appendOp(
            .{ .dtype = input_ty.dtype, .dims = owned_dims },
            .{ .broadcast = .{ .input = input, .sizes = sizes } },
        );
    }

    pub fn broadcastInDim(
        self: *Builder,
        input: Id,
        result_dims: []const Dim,
        broadcast_dims: []const i64,
    ) Error!Id {
        const input_ty = try self.typeOf(input);
        const owned_dims = try copyDims(self.arena.allocator(), result_dims);
        if (broadcast_dims.len != input_ty.dims.len) return error.RankMismatch;
        for (broadcast_dims, 0..) |axis, idx| {
            if (axis < 0 or axis >= @as(i64, @intCast(owned_dims.len))) return error.AxisOutOfRange;
            if (idx > 0 and axis <= broadcast_dims[idx - 1]) return error.ShapeMismatch;
            const target_dim = owned_dims[@intCast(axis)];
            const src_dim = input_ty.dims[idx];
            if (src_dim.extent != 1 and src_dim.extent != target_dim.extent) {
                return error.AxisExtentMismatch;
            }
        }
        const owned_bdims = try self.arena.allocator().dupe(i64, broadcast_dims);
        return self.appendOp(
            .{ .dtype = input_ty.dtype, .dims = owned_dims },
            .{ .broadcast_in_dim = .{ .input = input, .broadcast_dims = owned_bdims } },
        );
    }

    pub fn reshape(self: *Builder, input: Id, result_dims: []const Dim) Error!Id {
        const input_ty = try self.typeOf(input);
        const owned_dims = try copyDims(self.arena.allocator(), result_dims);
        const out_ty = Type{ .dtype = input_ty.dtype, .dims = owned_dims };
        if ((try input_ty.elementCount()) != (try out_ty.elementCount())) return error.ShapeMismatch;
        const new_shape = try extentsSlice(self.arena.allocator(), owned_dims);
        return self.appendOp(out_ty, .{ .reshape = .{ .input = input, .new_shape = new_shape } });
    }

    pub fn transpose(self: *Builder, input: Id, permutation: []const i64) Error!Id {
        const input_ty = try self.typeOf(input);
        if (permutation.len != input_ty.dims.len) return error.RankMismatch;
        const arena = self.arena.allocator();
        const out_dims = try arena.alloc(Dim, permutation.len);
        for (permutation, 0..) |axis, out_idx| {
            if (axis < 0 or axis >= @as(i64, @intCast(input_ty.dims.len))) return error.AxisOutOfRange;
            for (permutation[0..out_idx]) |seen| {
                if (seen == axis) return error.DuplicateAxis;
            }
            out_dims[out_idx] = input_ty.dims[@intCast(axis)];
        }
        const owned_perm = try arena.dupe(i64, permutation);
        return self.appendOp(
            .{ .dtype = input_ty.dtype, .dims = out_dims },
            .{ .transpose = .{ .input = input, .permutation = owned_perm } },
        );
    }

    pub fn reduce(
        self: *Builder,
        input: Id,
        init_val: Id,
        reducer: Reducer,
        dimensions: []const i64,
    ) Error!Id {
        const input_ty = try self.typeOf(input);
        const init_ty = try self.typeOf(init_val);
        if (input_ty.dtype != init_ty.dtype) return error.DTypeMismatch;
        if (init_ty.rank() != 0) return error.RankMismatch;
        for (dimensions, 0..) |axis, idx| {
            if (axis < 0 or axis >= @as(i64, @intCast(input_ty.dims.len))) return error.AxisOutOfRange;
            for (dimensions[0..idx]) |seen| {
                if (seen == axis) return error.DuplicateAxis;
            }
        }
        const arena = self.arena.allocator();
        const kept_len = input_ty.dims.len - dimensions.len;
        const kept = try arena.alloc(Dim, kept_len);
        var out_idx: usize = 0;
        for (input_ty.dims, 0..) |dim, axis| {
            var is_reduced = false;
            for (dimensions) |red| {
                if (red == @as(i64, @intCast(axis))) is_reduced = true;
            }
            if (!is_reduced) {
                kept[out_idx] = dim;
                out_idx += 1;
            }
        }
        const owned_dims = try arena.dupe(i64, dimensions);
        return self.appendOp(
            .{ .dtype = input_ty.dtype, .dims = kept },
            .{ .reduce = .{
                .input = input,
                .init = init_val,
                .reducer = reducer,
                .dimensions = owned_dims,
            } },
        );
    }

    pub fn gather(
        self: *Builder,
        input: Id,
        indices: Id,
        axis: i64,
        batch_dims: u32,
    ) Error!Id {
        const input_ty = try self.typeOf(input);
        const idx_ty = try self.typeOf(indices);
        if (!idx_ty.dtype.isInt()) return error.DTypeMismatch;
        const bdims: usize = batch_dims;
        if (bdims > input_ty.dims.len or bdims > idx_ty.dims.len) return error.RankMismatch;
        if (axis < @as(i64, @intCast(bdims)) or axis >= @as(i64, @intCast(input_ty.dims.len))) {
            return error.AxisOutOfRange;
        }
        if (!sameDimSlice(input_ty.dims[0..bdims], idx_ty.dims[0..bdims])) return error.ShapeMismatch;
        const axis_usize: usize = @intCast(axis);
        const arena = self.arena.allocator();
        const out_len = input_ty.dims.len - 1 + (idx_ty.dims.len - bdims);
        const out_dims = try arena.alloc(Dim, out_len);
        var cursor: usize = 0;
        for (input_ty.dims[0..axis_usize]) |dim| {
            out_dims[cursor] = dim;
            cursor += 1;
        }
        for (idx_ty.dims[bdims..]) |dim| {
            out_dims[cursor] = dim;
            cursor += 1;
        }
        for (input_ty.dims[axis_usize + 1 ..]) |dim| {
            out_dims[cursor] = dim;
            cursor += 1;
        }
        try validateDims(out_dims);
        return self.appendOp(
            .{ .dtype = input_ty.dtype, .dims = out_dims },
            .{ .gather = .{
                .input = input,
                .indices = indices,
                .axis = axis,
                .batch_dims = batch_dims,
            } },
        );
    }

    pub fn scatterAdd(
        self: *Builder,
        input: Id,
        indices: Id,
        updates: Id,
        axis: i64,
        batch_dims: u32,
    ) Error!Id {
        const input_ty = try self.typeOf(input);
        const idx_ty = try self.typeOf(indices);
        const upd_ty = try self.typeOf(updates);
        if (!idx_ty.dtype.isInt()) return error.DTypeMismatch;
        if (input_ty.dtype != upd_ty.dtype) return error.DTypeMismatch;
        const bdims: usize = batch_dims;
        if (bdims > input_ty.dims.len or bdims > idx_ty.dims.len) return error.RankMismatch;
        if (axis < @as(i64, @intCast(bdims)) or axis >= @as(i64, @intCast(input_ty.dims.len))) {
            return error.AxisOutOfRange;
        }
        if (!sameDimSlice(input_ty.dims[0..bdims], idx_ty.dims[0..bdims])) return error.ShapeMismatch;
        const axis_usize: usize = @intCast(axis);
        const expected_upd_rank = input_ty.dims.len - 1 + (idx_ty.dims.len - bdims);
        if (upd_ty.dims.len != expected_upd_rank) return error.ShapeMismatch;
        var cursor: usize = 0;
        for (input_ty.dims[0..axis_usize]) |dim| {
            if (!sameDim(upd_ty.dims[cursor], dim)) return error.ShapeMismatch;
            cursor += 1;
        }
        for (idx_ty.dims[bdims..]) |dim| {
            if (!sameDim(upd_ty.dims[cursor], dim)) return error.ShapeMismatch;
            cursor += 1;
        }
        for (input_ty.dims[axis_usize + 1 ..]) |dim| {
            if (!sameDim(upd_ty.dims[cursor], dim)) return error.ShapeMismatch;
            cursor += 1;
        }
        return self.appendOp(input_ty, .{
            .scatter_add = .{
                .input = input,
                .indices = indices,
                .updates = updates,
                .axis = axis,
                .batch_dims = batch_dims,
            },
        });
    }

    pub fn dotGeneral(
        self: *Builder,
        lhs: Id,
        rhs: Id,
        lhs_contract: []const i64,
        rhs_contract: []const i64,
        lhs_batch: []const i64,
        rhs_batch: []const i64,
    ) Error!Id {
        const lhs_ty = try self.typeOf(lhs);
        const rhs_ty = try self.typeOf(rhs);
        if (lhs_ty.dtype != rhs_ty.dtype) return error.DTypeMismatch;
        if (lhs_contract.len != rhs_contract.len or lhs_batch.len != rhs_batch.len) {
            return error.RankMismatch;
        }
        const arena = self.arena.allocator();
        const lhs_used = try arena.alloc(bool, lhs_ty.dims.len);
        @memset(lhs_used, false);
        const rhs_used = try arena.alloc(bool, rhs_ty.dims.len);
        @memset(rhs_used, false);

        for (lhs_batch, rhs_batch) |la, ra| {
            if (la < 0 or la >= @as(i64, @intCast(lhs_ty.dims.len))) return error.AxisOutOfRange;
            if (ra < 0 or ra >= @as(i64, @intCast(rhs_ty.dims.len))) return error.AxisOutOfRange;
            const lu: usize = @intCast(la);
            const ru: usize = @intCast(ra);
            if (lhs_used[lu] or rhs_used[ru]) return error.DuplicateAxis;
            if (lhs_ty.dims[lu].extent != rhs_ty.dims[ru].extent) return error.AxisExtentMismatch;
            lhs_used[lu] = true;
            rhs_used[ru] = true;
        }
        for (lhs_contract, rhs_contract) |la, ra| {
            if (la < 0 or la >= @as(i64, @intCast(lhs_ty.dims.len))) return error.AxisOutOfRange;
            if (ra < 0 or ra >= @as(i64, @intCast(rhs_ty.dims.len))) return error.AxisOutOfRange;
            const lu: usize = @intCast(la);
            const ru: usize = @intCast(ra);
            if (lhs_used[lu] or rhs_used[ru]) return error.DuplicateAxis;
            if (lhs_ty.dims[lu].extent != rhs_ty.dims[ru].extent) return error.AxisExtentMismatch;
            lhs_used[lu] = true;
            rhs_used[ru] = true;
        }
        const lhs_free = lhs_ty.dims.len - lhs_batch.len - lhs_contract.len;
        const rhs_free = rhs_ty.dims.len - rhs_batch.len - rhs_contract.len;
        const out_dims = try arena.alloc(Dim, lhs_batch.len + lhs_free + rhs_free);
        var cursor: usize = 0;
        for (lhs_batch) |la| {
            out_dims[cursor] = lhs_ty.dims[@intCast(la)];
            cursor += 1;
        }
        for (lhs_ty.dims, 0..) |dim, idx| {
            if (!lhs_used[idx]) {
                out_dims[cursor] = dim;
                cursor += 1;
            }
        }
        for (rhs_ty.dims, 0..) |dim, idx| {
            if (!rhs_used[idx]) {
                out_dims[cursor] = dim;
                cursor += 1;
            }
        }
        try validateDims(out_dims);
        return self.appendOp(
            .{ .dtype = lhs_ty.dtype, .dims = out_dims },
            .{ .dot_general = .{
                .lhs = lhs,
                .rhs = rhs,
                .lhs_contract = try arena.dupe(i64, lhs_contract),
                .rhs_contract = try arena.dupe(i64, rhs_contract),
                .lhs_batch = try arena.dupe(i64, lhs_batch),
                .rhs_batch = try arena.dupe(i64, rhs_batch),
            } },
        );
    }

    pub fn customCall(
        self: *Builder,
        target: []const u8,
        call_version: u32,
        operands: []const Id,
        dtype: DType,
        dims: []const Dim,
    ) Error!Id {
        if (target.len == 0 or call_version == 0) return error.InvalidCustomCallContract;
        if (operands.len > max_custom_call_operands) return error.UnsupportedCustomCallArity;
        for (operands) |operand| _ = try self.typeOf(operand);
        const arena = self.arena.allocator();
        const ty = Type{ .dtype = dtype, .dims = try copyDims(arena, dims) };
        return self.appendOp(ty, .{
            .custom_call = .{
                .target = try arena.dupe(u8, target),
                .version = call_version,
                .operands = try arena.dupe(Id, operands),
            },
        });
    }

    pub fn philoxDraw(
        self: *Builder,
        distribution: philox_contract.Distribution,
        seed: u64,
        op_salt: u64,
        dtype: DType,
        dims: []const Dim,
        lane_axis: ?[]const u8,
        coords: []const philox_contract.AxisCoord,
    ) Error!Id {
        switch (distribution) {
            .bits, .word0, .word1, .word2, .word3 => if (dtype != .u32) return error.DTypeMismatch,
            .bits4 => {
                if (dtype != .u32) return error.DTypeMismatch;
                const lane = lane_axis orelse return error.InvalidPhiloxTarget;
                const found = for (dims) |dim| {
                    if (std.mem.eql(u8, dim.name, lane)) break dim;
                } else return error.ShapeMismatch;
                if (found.extent != 4) return error.AxisExtentMismatch;
            },
            .uniform, .normal => if (dtype != .f32 and dtype != .f64) return error.DTypeMismatch,
        }
        const target = try philox_contract.formatTarget(
            self.arena.allocator(),
            distribution,
            lane_axis,
            coords,
        );
        const seed_lo = try self.scalarU32(@truncate(seed));
        const seed_hi = try self.scalarU32(@truncate(seed >> 32));
        const salt_lo = try self.scalarU32(@truncate(op_salt));
        const salt_hi = try self.scalarU32(@truncate(op_salt >> 32));
        return self.customCall(
            target,
            philox_contract.version,
            &.{ seed_lo, seed_hi, salt_lo, salt_hi },
            dtype,
            dims,
        );
    }

    pub fn scan(
        self: *Builder,
        length: i64,
        direction: ScanDirection,
        axis: []const u8,
        consts: []const Id,
        inits: []const Id,
        xs: []const Id,
        body: Subgraph,
    ) Error!Id {
        if (length < 0) return error.ScanLengthNegative;
        if (consts.len > max_scan_consts) return error.ScanConstCapacity;
        if (inits.len > max_scan_carries) return error.ScanCarryCapacity;
        if (xs.len > max_scan_xs) return error.ScanInputCapacity;
        const total_operands = consts.len + inits.len + xs.len;
        if (body.parameters.len != total_operands) return error.ScanArityMismatch;
        if (body.outputs.len < inits.len) return error.ScanArityMismatch;
        if (body.outputs.len == 0) return error.ScanWithoutResults;
        if (body.outputs.len - inits.len > max_scan_ys) return error.ScanOutputCapacity;
        if ((xs.len > 0 or body.outputs.len > inits.len) and axis.len == 0) {
            return error.ScanAxisMissing;
        }
        for (consts, 0..) |id, idx| {
            const actual = try self.typeOf(id);
            const param = body.typeOf(body.parameters[idx]);
            if (!actual.eql(param)) return error.ShapeMismatch;
        }
        for (inits, 0..) |id, idx| {
            const actual = try self.typeOf(id);
            const param = body.typeOf(body.parameters[consts.len + idx]);
            if (!actual.eql(param)) return error.ShapeMismatch;
            const carry_out = body.typeOf(body.outputs[idx]);
            if (!actual.eql(carry_out)) return error.ShapeMismatch;
        }
        for (xs, 0..) |id, idx| {
            const actual = try self.typeOf(id);
            if (actual.rank() == 0 or actual.dims[0].extent != length) return error.ShapeMismatch;
            const row_ty = Type{ .dtype = actual.dtype, .dims = actual.dims[1..] };
            const param = body.typeOf(body.parameters[consts.len + inits.len + idx]);
            if (!row_ty.eql(param)) return error.ShapeMismatch;
        }
        const arena = self.arena.allocator();
        const owned_body = try cloneSubgraph(arena, &body);
        const scan_val = Scan{
            .length = length,
            .direction = direction,
            .axis = try arena.dupe(u8, axis),
            .consts = try arena.dupe(Id, consts),
            .inits = try arena.dupe(Id, inits),
            .xs = try arena.dupe(Id, xs),
            .body = owned_body,
        };
        const result_ty = try scanResultType(arena, scan_val, 0);
        return self.appendOp(result_ty, .{ .scan = scan_val });
    }

    pub fn projection(self: *Builder, source: Id, index: usize) Error!Id {
        if (source.index >= self.operations.items.len) return error.InvalidReference;
        const op = self.operations.items[source.index];
        if (op.kind != .scan or index >= op.kind.scan.resultCount()) return error.InvalidReference;
        const result_ty = try scanResultType(self.arena.allocator(), op.kind.scan, index);
        return self.appendOp(result_ty, .{ .projection = .{ .source = source, .index = index } });
    }

    pub fn finishSubgraph(self: *Builder, outputs: []const Id) Error!Subgraph {
        for (outputs) |id| _ = try self.typeOf(id);
        const arena = self.arena.allocator();
        return .{
            .values = try arena.dupe(Type, self.values.items),
            .operations = try arena.dupe(Operation, self.operations.items),
            .parameters = try arena.dupe(Id, self.parameters.items),
            .outputs = try arena.dupe(Id, outputs),
        };
    }

    pub fn finish(self: *Builder, outputs: []const Id) Error!OwnedProgram {
        for (outputs) |id| _ = try self.typeOf(id);
        var arena = std.heap.ArenaAllocator.init(self.allocator);
        errdefer arena.deinit();
        const out = arena.allocator();
        const view_graph = Subgraph{
            .values = self.values.items,
            .operations = self.operations.items,
            .parameters = self.parameters.items,
            .outputs = outputs,
        };
        const cloned = try cloneSubgraph(out, &view_graph);
        const owned_name = try out.dupe(u8, self.name);
        return .{
            .arena = arena,
            .name = owned_name,
            .values = cloned.values,
            .operations = cloned.operations,
            .parameters = cloned.parameters,
            .outputs = cloned.outputs,
        };
    }
};

fn sameDim(lhs: Dim, rhs: Dim) bool {
    return lhs.extent == rhs.extent and std.mem.eql(u8, lhs.name, rhs.name);
}

fn sameDimSlice(lhs: []const Dim, rhs: []const Dim) bool {
    if (lhs.len != rhs.len) return false;
    for (lhs, rhs) |a, b| {
        if (!sameDim(a, b)) return false;
    }
    return true;
}

fn scanResultType(allocator: std.mem.Allocator, scan_val: Scan, index: usize) Error!Type {
    const body_ty = scan_val.body.typeOf(scan_val.body.outputs[index]);
    if (index < scan_val.inits.len) {
        return .{ .dtype = body_ty.dtype, .dims = try copyDims(allocator, body_ty.dims) };
    }
    const dims = try allocator.alloc(Dim, body_ty.dims.len + 1);
    dims[0] = .{ .name = try allocator.dupe(u8, scan_val.axis), .extent = scan_val.length };
    for (body_ty.dims, dims[1..]) |dim, *dst| {
        dst.* = .{ .name = try allocator.dupe(u8, dim.name), .extent = dim.extent };
    }
    try validateDims(dims);
    return .{ .dtype = body_ty.dtype, .dims = dims };
}

fn cloneSubgraph(allocator: std.mem.Allocator, body: *const Subgraph) Error!*const Subgraph {
    const copy = try allocator.create(Subgraph);
    const values = try allocator.alloc(Type, body.values.len);
    for (body.values, values) |ty, *slot| {
        slot.* = .{ .dtype = ty.dtype, .dims = try copyDims(allocator, ty.dims) };
    }
    const ops = try allocator.alloc(Operation, body.operations.len);
    for (body.operations, ops) |op, *slot| {
        slot.* = .{
            .id = op.id,
            .result = .{ .dtype = op.result.dtype, .dims = try copyDims(allocator, op.result.dims) },
            .kind = switch (op.kind) {
                .parameter, .iota, .unary, .binary, .compare, .select, .gather, .scatter_add, .projection => op.kind,
                .constant => |c| .{ .constant = .{ .payload = try allocator.dupe(u8, c.payload) } },
                .custom_call => |c| .{ .custom_call = .{
                    .target = try allocator.dupe(u8, c.target),
                    .version = c.version,
                    .operands = try allocator.dupe(Id, c.operands),
                } },
                .broadcast => |b| .{ .broadcast = .{
                    .input = b.input,
                    .sizes = try allocator.dupe(i64, b.sizes),
                } },
                .broadcast_in_dim => |b| .{ .broadcast_in_dim = .{
                    .input = b.input,
                    .broadcast_dims = try allocator.dupe(i64, b.broadcast_dims),
                } },
                .reshape => |r| .{ .reshape = .{
                    .input = r.input,
                    .new_shape = try allocator.dupe(i64, r.new_shape),
                } },
                .transpose => |t| .{ .transpose = .{
                    .input = t.input,
                    .permutation = try allocator.dupe(i64, t.permutation),
                } },
                .reduce => |r| .{ .reduce = .{
                    .input = r.input,
                    .init = r.init,
                    .reducer = r.reducer,
                    .dimensions = try allocator.dupe(i64, r.dimensions),
                } },
                .dot_general => |d| .{ .dot_general = .{
                    .lhs = d.lhs,
                    .rhs = d.rhs,
                    .lhs_contract = try allocator.dupe(i64, d.lhs_contract),
                    .rhs_contract = try allocator.dupe(i64, d.rhs_contract),
                    .lhs_batch = try allocator.dupe(i64, d.lhs_batch),
                    .rhs_batch = try allocator.dupe(i64, d.rhs_batch),
                } },
                .scan => |s| .{ .scan = .{
                    .length = s.length,
                    .direction = s.direction,
                    .axis = try allocator.dupe(u8, s.axis),
                    .consts = try allocator.dupe(Id, s.consts),
                    .inits = try allocator.dupe(Id, s.inits),
                    .xs = try allocator.dupe(Id, s.xs),
                    .body = try cloneSubgraph(allocator, s.body),
                } },
            },
        };
    }
    copy.* = .{
        .values = values,
        .operations = ops,
        .parameters = try allocator.dupe(Id, body.parameters),
        .outputs = try allocator.dupe(Id, body.outputs),
    };
    return copy;
}

pub fn encode(allocator: std.mem.Allocator, program: ProgramView) Error![]u8 {
    var writer = wire.ByteWriter{};
    errdefer writer.deinit(allocator);
    try writer.writeU32(allocator, magic);
    try writer.writeU32(allocator, version);
    try writer.writeLengthPrefixedBytes(allocator, program.name);

    const Frame = struct { graph: Subgraph, next: usize = 0 };
    var frames: [max_scan_depth + 1]Frame = undefined;
    frames[0] = .{ .graph = program.subgraph() };
    var count: usize = 1;
    try encodeGraphHeader(&writer, allocator, frames[0].graph);
    while (count != 0) {
        const frame = &frames[count - 1];
        if (frame.next == frame.graph.operations.len) {
            try writeIdList(&writer, allocator, frame.graph.outputs);
            count -= 1;
            continue;
        }
        const op = frame.graph.operations[frame.next];
        frame.next += 1;
        try encodeOperation(&writer, allocator, op);
        if (op.kind != .scan) continue;
        if (count > max_scan_depth) return error.ScanTooDeep;
        frames[count] = .{ .graph = op.kind.scan.body.* };
        count += 1;
        try encodeGraphHeader(&writer, allocator, op.kind.scan.body.*);
    }
    return writer.toOwnedSlice(allocator);
}

fn encodeGraphHeader(
    writer: *wire.ByteWriter,
    allocator: std.mem.Allocator,
    graph: Subgraph,
) Error!void {
    if (graph.values.len != graph.operations.len) return error.InvalidProgram;
    var param_count: usize = 0;
    for (graph.operations, 0..) |op, index| {
        if (op.id.index != index) return error.InvalidProgram;
        if (op.kind == .parameter) {
            if (op.kind.parameter.index != param_count) return error.InvalidProgram;
            if (param_count == graph.parameters.len) return error.InvalidProgram;
            if (graph.parameters[param_count].index != index) return error.InvalidProgram;
            param_count += 1;
        }
    }
    if (param_count != graph.parameters.len) return error.InvalidProgram;
    try writeCount(writer, allocator, graph.operations.len);
}

fn encodeOperation(
    writer: *wire.ByteWriter,
    allocator: std.mem.Allocator,
    op: Operation,
) Error!void {
    try writer.writeU32(allocator, @backingInt(std.meta.activeTag(op.kind)));
    switch (op.kind) {
        .parameter => try writeType(writer, allocator, op.result),
        .constant => |c| {
            try writeType(writer, allocator, op.result);
            try writer.writeLengthPrefixedBytes(allocator, c.payload);
        },
        .iota => |i| {
            try writeType(writer, allocator, op.result);
            try writer.writeI64(allocator, i.axis);
        },
        .custom_call => |c| {
            try writeType(writer, allocator, op.result);
            try writer.writeLengthPrefixedBytes(allocator, c.target);
            try writer.writeU32(allocator, c.version);
            try writeIdList(writer, allocator, c.operands);
        },
        .broadcast => |b| {
            try writeDims(writer, allocator, op.result.dims);
            try writer.writeU32(allocator, b.input.index);
        },
        .broadcast_in_dim => |b| {
            try writeDims(writer, allocator, op.result.dims);
            try writer.writeU32(allocator, b.input.index);
            try writeI64List(writer, allocator, b.broadcast_dims);
        },
        .reshape => |r| {
            try writeDims(writer, allocator, op.result.dims);
            try writer.writeU32(allocator, r.input.index);
        },
        .scan => |s| {
            try writer.writeI64(allocator, s.length);
            try writer.writeU32(allocator, @backingInt(s.direction));
            try writer.writeLengthPrefixedBytes(allocator, s.axis);
            try writeIdList(writer, allocator, s.consts);
            try writeIdList(writer, allocator, s.inits);
            try writeIdList(writer, allocator, s.xs);
        },
        .unary => |u| {
            try writer.writeU32(allocator, @backingInt(u.op));
            try writer.writeU32(allocator, u.input.index);
        },
        .binary => |b| {
            try writer.writeU32(allocator, @backingInt(b.op));
            try writer.writeU32(allocator, b.lhs.index);
            try writer.writeU32(allocator, b.rhs.index);
        },
        .compare => |c| {
            try writer.writeU32(allocator, @backingInt(c.direction));
            try writer.writeU32(allocator, c.lhs.index);
            try writer.writeU32(allocator, c.rhs.index);
        },
        .select => |s| {
            try writer.writeU32(allocator, s.pred.index);
            try writer.writeU32(allocator, s.on_true.index);
            try writer.writeU32(allocator, s.on_false.index);
        },
        .projection => |p| {
            try writer.writeU32(allocator, p.source.index);
            try writeCount(writer, allocator, p.index);
        },
        .transpose => |t| {
            try writer.writeU32(allocator, t.input.index);
            try writeI64List(writer, allocator, t.permutation);
        },
        .reduce => |r| {
            try writer.writeU32(allocator, r.input.index);
            try writer.writeU32(allocator, r.init.index);
            try writer.writeU32(allocator, @backingInt(r.reducer));
            try writeI64List(writer, allocator, r.dimensions);
        },
        .gather => |g| {
            try writer.writeU32(allocator, g.input.index);
            try writer.writeU32(allocator, g.indices.index);
            try writer.writeI64(allocator, g.axis);
            try writer.writeI64(allocator, g.batch_dims);
        },
        .scatter_add => |s| {
            try writer.writeU32(allocator, s.input.index);
            try writer.writeU32(allocator, s.indices.index);
            try writer.writeU32(allocator, s.updates.index);
            try writer.writeI64(allocator, s.axis);
            try writer.writeI64(allocator, s.batch_dims);
        },
        .dot_general => |d| {
            try writer.writeU32(allocator, d.lhs.index);
            try writer.writeU32(allocator, d.rhs.index);
            try writeI64List(writer, allocator, d.lhs_contract);
            try writeI64List(writer, allocator, d.rhs_contract);
            try writeI64List(writer, allocator, d.lhs_batch);
            try writeI64List(writer, allocator, d.rhs_batch);
        },
    }
}

fn writeCount(writer: *wire.ByteWriter, allocator: std.mem.Allocator, len: usize) Error!void {
    const val = std.math.cast(u32, len) orelse return error.InvalidArtifact;
    try writer.writeU32(allocator, val);
}

fn writeIdList(writer: *wire.ByteWriter, allocator: std.mem.Allocator, ids: []const Id) Error!void {
    try writeCount(writer, allocator, ids.len);
    for (ids) |id| try writer.writeU32(allocator, id.index);
}

fn writeI64List(
    writer: *wire.ByteWriter,
    allocator: std.mem.Allocator,
    values: []const i64,
) Error!void {
    try writeCount(writer, allocator, values.len);
    for (values) |value| try writer.writeI64(allocator, value);
}

fn writeDims(writer: *wire.ByteWriter, allocator: std.mem.Allocator, dims: []const Dim) Error!void {
    try writeCount(writer, allocator, dims.len);
    for (dims) |dim| {
        try writer.writeLengthPrefixedBytes(allocator, dim.name);
        try writer.writeI64(allocator, dim.extent);
    }
}

fn writeType(writer: *wire.ByteWriter, allocator: std.mem.Allocator, ty: Type) Error!void {
    try writer.writeU32(allocator, ty.dtype.wireCode());
    try writeDims(writer, allocator, ty.dims);
}

pub fn decode(
    allocator: std.mem.Allocator,
    bytes: []const u8,
    limits: Limits,
) Error!OwnedProgram {
    if (bytes.len > limits.serialized_bytes) return error.LimitExceeded;
    var decoder = Decoder{
        .allocator = allocator,
        .reader = .{ .bytes = bytes },
        .limits = limits,
    };
    defer decoder.deinit();

    if (try decoder.reader.readU32() != magic) return error.BadMagic;
    if (try decoder.reader.readU32() != version) return error.UnsupportedVersion;
    const name = try decoder.reader.readLengthPrefixedBytes(limits.string_bytes);
    try decoder.open(name, .{});
    while (decoder.count > 0) {
        const frame = &decoder.frames[decoder.count - 1];
        if (frame.remaining != 0) {
            frame.remaining -= 1;
            try decoder.readOp(frame);
        } else if (decoder.count == 1) {
            return decoder.finishRoot(frame);
        } else {
            try decoder.closeScan();
        }
    }
    unreachable;
}

const PendingScan = struct {
    length: i64 = 0,
    direction: ScanDirection = .forward,
    axis: []const u8 = "",
    operands: [max_scan_operands]Id = undefined,
    const_count: usize = 0,
    init_count: usize = 0,
    x_count: usize = 0,
};

const DecodeFrame = struct {
    builder: Builder,
    remaining: u32,
    scan: PendingScan,
};

const Decoder = struct {
    allocator: std.mem.Allocator,
    reader: wire.ByteReader,
    limits: Limits,
    frames: [max_scan_depth + 1]DecodeFrame = undefined,
    count: usize = 0,
    total_ops: usize = 0,
    total_payload: usize = 0,
    dims_buf: std.ArrayListUnmanaged(Dim) = .empty,
    ints_buf: std.ArrayListUnmanaged(i64) = .empty,
    ids_buf: [max_scan_operands]Id = undefined,

    fn deinit(self: *Decoder) void {
        for (self.frames[0..self.count]) |*frame| frame.builder.deinit();
        self.dims_buf.deinit(self.allocator);
        self.ints_buf.deinit(self.allocator);
        self.* = undefined;
    }

    fn open(self: *Decoder, name: []const u8, pending: PendingScan) Error!void {
        const remaining = try self.reader.readU32();
        self.total_ops = std.math.add(usize, self.total_ops, remaining) catch
            return error.LimitExceeded;
        if (self.total_ops > self.limits.operations) return error.LimitExceeded;
        self.frames[self.count] = .{
            .builder = try Builder.init(self.allocator, name),
            .remaining = remaining,
            .scan = pending,
        };
        self.count += 1;
    }

    fn readOp(self: *Decoder, frame: *DecodeFrame) Error!void {
        const raw_tag = try self.reader.readU32();
        const tag = std.enums.fromInt(Tag, raw_tag) orelse return error.UnknownTag;
        const limit = frame.builder.values.items.len;
        switch (tag) {
            .parameter => {
                const ty = try self.readType();
                _ = try frame.builder.parameter(ty.dtype, ty.dims);
            },
            .constant => {
                const ty = try self.readType();
                const payload = try self.reader.readLengthPrefixedBytes(self.limits.payload_bytes);
                self.total_payload = std.math.add(usize, self.total_payload, payload.len) catch
                    return error.LimitExceeded;
                if (self.total_payload > self.limits.payload_bytes) return error.LimitExceeded;
                _ = try frame.builder.constantBytes(ty.dtype, ty.dims, payload);
            },
            .iota => {
                const ty = try self.readType();
                const axis = try self.reader.readI64();
                _ = try frame.builder.iota(ty.dtype, ty.dims, axis);
            },
            .custom_call => {
                const ty = try self.readType();
                const target = try self.reader.readLengthPrefixedBytes(self.limits.string_bytes);
                const call_ver = try self.reader.readU32();
                const operands = try self.readIdList(limit, max_custom_call_operands);
                _ = try frame.builder.customCall(target, call_ver, operands, ty.dtype, ty.dims);
            },
            .broadcast => {
                const dims = try self.readDims();
                const input = try self.readId(limit);
                _ = try frame.builder.broadcast(input, dims);
            },
            .broadcast_in_dim => {
                const dims = try self.readDims();
                const input = try self.readId(limit);
                const bdims = try self.readI64List();
                _ = try frame.builder.broadcastInDim(input, dims, bdims);
            },
            .reshape => {
                const dims = try self.readDims();
                const input = try self.readId(limit);
                _ = try frame.builder.reshape(input, dims);
            },
            .unary => {
                const op = std.enums.fromInt(Unary, try self.reader.readU32()) orelse
                    return error.UnknownTag;
                const input = try self.readId(limit);
                _ = try frame.builder.unary(op, input);
            },
            .binary => {
                const op = std.enums.fromInt(Binary, try self.reader.readU32()) orelse
                    return error.UnknownTag;
                const lhs = try self.readId(limit);
                const rhs = try self.readId(limit);
                _ = try frame.builder.binary(op, lhs, rhs);
            },
            .compare => {
                const dir = std.enums.fromInt(CompareDirection, try self.reader.readU32()) orelse
                    return error.UnknownTag;
                const lhs = try self.readId(limit);
                const rhs = try self.readId(limit);
                _ = try frame.builder.compare(dir, lhs, rhs);
            },
            .select => {
                const pred = try self.readId(limit);
                const on_true = try self.readId(limit);
                const on_false = try self.readId(limit);
                _ = try frame.builder.select(pred, on_true, on_false);
            },
            .projection => {
                const source = try self.readId(limit);
                const index = try self.reader.readU32();
                _ = try frame.builder.projection(source, index);
            },
            .transpose => {
                const input = try self.readId(limit);
                const perm = try self.readI64List();
                _ = try frame.builder.transpose(input, perm);
            },
            .reduce => {
                const input = try self.readId(limit);
                const init_val = try self.readId(limit);
                const reducer = std.enums.fromInt(Reducer, try self.reader.readU32()) orelse
                    return error.UnknownTag;
                const dims = try self.readI64List();
                _ = try frame.builder.reduce(input, init_val, reducer, dims);
            },
            .gather => {
                const input = try self.readId(limit);
                const indices = try self.readId(limit);
                const axis = try self.reader.readI64();
                const batch = std.math.cast(u32, try self.reader.readI64()) orelse
                    return error.InvalidArtifact;
                _ = try frame.builder.gather(input, indices, axis, batch);
            },
            .scatter_add => {
                const input = try self.readId(limit);
                const indices = try self.readId(limit);
                const updates = try self.readId(limit);
                const axis = try self.reader.readI64();
                const batch = std.math.cast(u32, try self.reader.readI64()) orelse
                    return error.InvalidArtifact;
                _ = try frame.builder.scatterAdd(input, indices, updates, axis, batch);
            },
            .dot_general => {
                const lhs = try self.readId(limit);
                const rhs = try self.readId(limit);
                self.ints_buf.clearRetainingCapacity();
                const s0 = try self.readI64Span();
                const s1 = try self.readI64Span();
                const s2 = try self.readI64Span();
                const s3 = try self.readI64Span();
                _ = try frame.builder.dotGeneral(
                    lhs,
                    rhs,
                    self.ints_buf.items[s0[0]..s0[1]],
                    self.ints_buf.items[s1[0]..s1[1]],
                    self.ints_buf.items[s2[0]..s2[1]],
                    self.ints_buf.items[s3[0]..s3[1]],
                );
            },
            .scan => {
                if (self.count > max_scan_depth) return error.ScanTooDeep;
                var pending = PendingScan{
                    .length = try self.reader.readI64(),
                    .direction = std.enums.fromInt(ScanDirection, try self.reader.readU32()) orelse
                        return error.UnknownTag,
                    .axis = try self.reader.readLengthPrefixedBytes(self.limits.string_bytes),
                };
                const consts = try self.readIdList(limit, max_scan_consts);
                @memcpy(pending.operands[0..consts.len], consts);
                pending.const_count = consts.len;
                const inits = try self.readIdList(limit, max_scan_carries);
                @memcpy(pending.operands[pending.const_count..][0..inits.len], inits);
                pending.init_count = inits.len;
                const xs = try self.readIdList(limit, max_scan_xs);
                @memcpy(pending.operands[pending.const_count + pending.init_count ..][0..xs.len], xs);
                pending.x_count = xs.len;
                try self.open("scan_body", pending);
            },
        }
    }

    fn closeScan(self: *Decoder) Error!void {
        const body = &self.frames[self.count - 1];
        const out_count = try self.readBoundedCount(self.limits.outputs, 4);
        const outputs = try body.builder.arena.allocator().alloc(Id, out_count);
        for (outputs) |*output| output.* = try self.readId(body.builder.values.items.len);
        const sub = try body.builder.finishSubgraph(outputs);
        const pending = &body.scan;
        const parent = &self.frames[self.count - 2];
        _ = try parent.builder.scan(
            pending.length,
            pending.direction,
            pending.axis,
            pending.operands[0..pending.const_count],
            pending.operands[pending.const_count..][0..pending.init_count],
            pending.operands[pending.const_count + pending.init_count ..][0..pending.x_count],
            sub,
        );
        self.count -= 1;
        body.builder.deinit();
    }

    fn finishRoot(self: *Decoder, root: *DecodeFrame) Error!OwnedProgram {
        const out_count = try self.readBoundedCount(self.limits.outputs, 4);
        const outputs = try self.allocator.alloc(Id, out_count);
        defer self.allocator.free(outputs);
        for (outputs) |*output| output.* = try self.readId(root.builder.values.items.len);
        try self.reader.expectDone();
        return root.builder.finish(outputs);
    }

    fn readBoundedCount(self: *Decoder, max_count: usize, min_bytes: usize) Error!usize {
        const count: usize = try self.reader.readU32();
        if (count > max_count) return error.LimitExceeded;
        if (count > self.reader.remaining() / min_bytes) return error.Truncated;
        return count;
    }

    fn readId(self: *Decoder, limit: usize) Error!Id {
        const index = try self.reader.readU32();
        if (index >= limit) return error.InvalidReference;
        return .{ .index = index };
    }

    fn readIdList(self: *Decoder, limit: usize, max_count: usize) Error![]const Id {
        const count: usize = try self.reader.readU32();
        if (count > max_count) return error.TooManyOperands;
        if (count > self.reader.remaining() / 4) return error.Truncated;
        for (self.ids_buf[0..count]) |*slot| slot.* = try self.readId(limit);
        return self.ids_buf[0..count];
    }

    fn readI64List(self: *Decoder) Error![]const i64 {
        self.ints_buf.clearRetainingCapacity();
        const span = try self.readI64Span();
        return self.ints_buf.items[span[0]..span[1]];
    }

    fn readI64Span(self: *Decoder) Error![2]usize {
        const count = try self.readBoundedCount(self.limits.rank, 8);
        const start = self.ints_buf.items.len;
        try self.ints_buf.ensureUnusedCapacity(self.allocator, count);
        for (0..count) |_| self.ints_buf.appendAssumeCapacity(try self.reader.readI64());
        return .{ start, self.ints_buf.items.len };
    }

    fn readDims(self: *Decoder) Error![]const Dim {
        const rank = try self.readBoundedCount(self.limits.rank, 12);
        self.dims_buf.clearRetainingCapacity();
        try self.dims_buf.ensureTotalCapacity(self.allocator, rank);
        for (0..rank) |_| {
            const name = try self.reader.readLengthPrefixedBytes(self.limits.string_bytes);
            const extent = try self.reader.readI64();
            self.dims_buf.appendAssumeCapacity(.{ .name = name, .extent = extent });
        }
        return self.dims_buf.items;
    }

    fn readType(self: *Decoder) Error!Type {
        const dtype = try DType.fromWireCode(try self.reader.readU32());
        return .{ .dtype = dtype, .dims = try self.readDims() };
    }
};

fn hashSubgraph(hasher: *wire.Fnv1a64, graph: Subgraph) void {
    hasher.updateU64(graph.values.len);
    for (graph.values) |ty| hashType(hasher, ty);
    hasher.updateU64(graph.operations.len);
    for (graph.operations) |op| hashOperation(hasher, op);
    hasher.updateU64(graph.parameters.len);
    for (graph.parameters) |id| hasher.updateU32(id.index);
    hasher.updateU64(graph.outputs.len);
    for (graph.outputs) |id| hasher.updateU32(id.index);
}

fn hashType(hasher: *wire.Fnv1a64, ty: Type) void {
    hasher.updateU8(@backingInt(ty.dtype));
    hasher.updateU64(ty.dims.len);
    for (ty.dims) |dim| {
        hasher.updateLengthPrefixedBytes(dim.name);
        hasher.updateI64(dim.extent);
    }
}

fn hashOperation(hasher: *wire.Fnv1a64, op: Operation) void {
    hasher.updateU32(op.id.index);
    hashType(hasher, op.result);
    hasher.updateU8(@backingInt(std.meta.activeTag(op.kind)));
    switch (op.kind) {
        .parameter => |p| hasher.updateU64(p.index),
        .constant => |c| hasher.updateLengthPrefixedBytes(c.payload),
        .unary => |u| {
            hasher.updateU8(@backingInt(u.op));
            hasher.updateU32(u.input.index);
        },
        .binary => |b| {
            hasher.updateU8(@backingInt(b.op));
            hasher.updateU32(b.lhs.index);
            hasher.updateU32(b.rhs.index);
        },
        .iota => |i| hasher.updateI64(i.axis),
        .broadcast => |b| {
            hasher.updateU32(b.input.index);
            hashI64Slice(hasher, b.sizes);
        },
        .broadcast_in_dim => |b| {
            hasher.updateU32(b.input.index);
            hashI64Slice(hasher, b.broadcast_dims);
        },
        .reshape => |r| {
            hasher.updateU32(r.input.index);
            hashI64Slice(hasher, r.new_shape);
        },
        .transpose => |t| {
            hasher.updateU32(t.input.index);
            hashI64Slice(hasher, t.permutation);
        },
        .reduce => |r| {
            hasher.updateU32(r.input.index);
            hasher.updateU32(r.init.index);
            hasher.updateU8(@backingInt(r.reducer));
            hashI64Slice(hasher, r.dimensions);
        },
        .gather => |g| {
            hasher.updateU32(g.input.index);
            hasher.updateU32(g.indices.index);
            hasher.updateI64(g.axis);
            hasher.updateU32(g.batch_dims);
        },
        .scatter_add => |s| {
            hasher.updateU32(s.input.index);
            hasher.updateU32(s.indices.index);
            hasher.updateU32(s.updates.index);
            hasher.updateI64(s.axis);
            hasher.updateU32(s.batch_dims);
        },
        .dot_general => |d| {
            hasher.updateU32(d.lhs.index);
            hasher.updateU32(d.rhs.index);
            hashI64Slice(hasher, d.lhs_contract);
            hashI64Slice(hasher, d.rhs_contract);
            hashI64Slice(hasher, d.lhs_batch);
            hashI64Slice(hasher, d.rhs_batch);
        },
        .compare => |c| {
            hasher.updateU8(@backingInt(c.direction));
            hasher.updateU32(c.lhs.index);
            hasher.updateU32(c.rhs.index);
        },
        .select => |s| {
            hasher.updateU32(s.pred.index);
            hasher.updateU32(s.on_true.index);
            hasher.updateU32(s.on_false.index);
        },
        .custom_call => |c| {
            hasher.updateLengthPrefixedBytes(c.target);
            hasher.updateU32(c.version);
            hasher.updateU64(c.operands.len);
            for (c.operands) |id| hasher.updateU32(id.index);
        },
        .scan => |s| {
            hasher.updateI64(s.length);
            hasher.updateU8(@backingInt(s.direction));
            hasher.updateLengthPrefixedBytes(s.axis);
            hasher.updateU64(s.consts.len);
            for (s.consts) |id| hasher.updateU32(id.index);
            hasher.updateU64(s.inits.len);
            for (s.inits) |id| hasher.updateU32(id.index);
            hasher.updateU64(s.xs.len);
            for (s.xs) |id| hasher.updateU32(id.index);
            hashSubgraph(hasher, s.body.*);
        },
        .projection => |p| {
            hasher.updateU32(p.source.index);
            hasher.updateU64(p.index);
        },
    }
}

fn hashI64Slice(hasher: *wire.Fnv1a64, values: []const i64) void {
    hasher.updateU64(values.len);
    for (values) |value| hasher.updateI64(value);
}
