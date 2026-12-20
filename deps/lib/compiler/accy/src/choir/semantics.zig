const std = @import("std");
const gpu_abi = @import("gpu_abi");
const axis_roles = @import("accy_axis").roles;
const activation = @import("activation.zig");
const einsum = @import("einsum/root.zig");

pub const Allocator = std.mem.Allocator;
pub const DType = gpu_abi.DType;

pub fn splatBytes(dtype: DType, payload: []const u8) ?[]const u8 {
    const width: usize = switch (dtype) {
        .i1, .i8, .u8 => 1,
        .i16, .u16 => 2,
        .f32, .i32, .u32 => 4,
        .f64, .i64, .u64 => 8,
        else => return null,
    };
    if (payload.len == 0 or payload.len % width != 0) return null;
    const first = payload[0..width];
    var offset = width;
    while (offset < payload.len) : (offset += width) {
        if (!std.mem.eql(u8, first, payload[offset..][0..width])) return null;
    }
    return first;
}

pub fn Leading(comptime Tensor: type) type {
    return struct { extent: i64, row: Tensor };
}

pub const Type = struct {
    dtype: DType,
    dims: []const i64,

    pub fn eql(a: Type, b: Type) bool {
        return a.dtype == b.dtype and a.sameShape(b);
    }

    pub fn extent(self: Type, position: usize) i64 {
        return self.dims[position];
    }

    pub fn rank(self: Type) usize {
        return self.dims.len;
    }

    pub fn scalar(self: Type) bool {
        return self.dims.len == 0;
    }

    pub fn leading(self: Type) ?Leading(Type) {
        if (self.scalar()) return null;
        return .{ .extent = self.dims[0], .row = .{ .dtype = self.dtype, .dims = self.dims[1..] } };
    }

    pub fn sameShape(a: Type, b: Type) bool {
        return std.mem.eql(i64, a.dims, b.dims);
    }
};

pub const Axis = union(enum) {
    operand: struct { input: u8, axis: u32 },
    given: u32,
};

pub const Arrangement = struct {
    dtype: DType,
    axes: []const Axis,

    pub fn extents(
        self: Arrangement,
        arena: Allocator,
        inputs: []const Type,
        given: []const i64,
    ) Allocator.Error![]const i64 {
        const dims = try arena.alloc(i64, self.axes.len);
        for (self.axes, dims) |axis, *dim| {
            dim.* = switch (axis) {
                .operand => |origin| inputs[origin.input].dims[origin.axis],
                .given => |position| given[position],
            };
        }
        return dims;
    }

    fn singleton(
        self: Arrangement,
        arena: Allocator,
        inputs: []const Type,
        given: []const i64,
    ) InferError![]const Type {
        return singletonType(arena, .{
            .dtype = self.dtype,
            .dims = try self.extents(arena, inputs, given),
        });
    }
};

pub const OpKind = enum(u8) {
    constant,
    parameter,
    iota,
    add,
    sub,
    mul,
    div,
    max,
    min,
    pow,
    compare,
    neg,
    exp,
    log,
    tanh,
    exp2,
    log2,
    sqrt,
    activation,
    abs,
    sin,
    cos,
    tan,
    stop_gradient,
    floor,
    round,
    trunc,
    atan2,
    convert,
    reduce,
    dot_general,
    einsum,
    broadcast,
    broadcast_in_dim,
    reshape,
    transpose,
    slice,
    gather,
    scatter,
    scatter_add,
    pad,
    concatenate,
    select,
    cumsum,
    scratch,
    kernel_call,
    iterate,
    iterate_yield,
    @"return",
    rem,
    @"and",
    @"or",
    xor,
    shl,
    shr,
    ushr,
    umulhi,
    not,
    bitcast,
    stack,
    unstack,
};

pub const CompareDirection = enum { eq, ne, lt, le, gt, ge };

pub const ActivationKind = activation.Kind;

pub const ReducerKind = enum { sum, max, min, prod };

pub const KernelOperandEffect = enum(u8) {
    none,
    read,
    write,
    read_write,
    unknown,

    pub fn fromByte(value: u8) ?KernelOperandEffect {
        return switch (value) {
            @backingInt(KernelOperandEffect.none) => .none,
            @backingInt(KernelOperandEffect.read) => .read,
            @backingInt(KernelOperandEffect.write) => .write,
            @backingInt(KernelOperandEffect.read_write) => .read_write,
            @backingInt(KernelOperandEffect.unknown) => .unknown,
            else => null,
        };
    }

    pub fn writes(self: KernelOperandEffect) bool {
        return switch (self) {
            .write, .read_write, .unknown => true,
            .none, .read => false,
        };
    }
};

pub const KernelCallContract = struct {
    target: []const u8,
    version: u32,
    has_side_effects: bool,
    operand_effects: []const KernelOperandEffect,
    result_aliases: []const ?usize,
    results: []const Type,

    pub fn alias(value: anytype) ShapeError!?usize {
        if (@TypeOf(value) == ?usize) return value;
        if (value == -1) return null;
        return std.math.cast(usize, value) orelse error.InvalidKernelContract;
    }

    pub fn check(
        target: []const u8,
        version: u32,
        inputs: usize,
        effects: usize,
        results: usize,
        aliases: anytype,
    ) ShapeError!void {
        if (target.len == 0 or version == 0 or results == 0) return error.InvalidKernelContract;
        if (effects != inputs or aliases.len != results) return error.InvalidKernelContract;
        var block: usize = 0;
        while (true) {
            var used: @import("accy_axis").IndexSet = .{};
            var next: ?usize = null;
            for (aliases) |value| {
                const index = try alias(value) orelse continue;
                if (index >= inputs) return error.InvalidKernelContract;
                const page = index >> 8;
                if (page == block) {
                    if (!used.insert(@truncate(index))) return error.InvalidKernelContract;
                } else if (page > block and (next == null or page < next.?)) next = page;
            }
            block = next orelse break;
        }
    }

    pub fn checkAlias(effect: KernelOperandEffect, input: anytype, result: @TypeOf(input)) ShapeError!void {
        if (!effect.writes() or !input.eql(result)) return error.InvalidKernelContract;
    }
};

pub const Attribute = union(enum) {
    i64: i64,
    i64_list: []const i64,
    dtype: DType,
    compare_direction: CompareDirection,
    activation_kind: ActivationKind,
    reducer_kind: ReducerKind,
    kernel_call: KernelCallContract,
    bytes: []const u8,
    einsum: []const u8,
};

pub const ShapeError = error{
    ArityMismatch,
    DTypeMismatch,
    ShapeMismatch,
    RankMismatch,
    AttributeMissing,
    AttributeKindMismatch,
    InvalidDimension,
    ElementCountMismatch,
    AxisOutOfRange,
    DuplicateAxis,
    ElementCountOverflow,
    StorageByteOverflow,
    DimensionOverflow,
    DimMismatch,
    ContractionMismatch,
    InvalidEinsum,
    InvalidKernelContract,
};

pub const InferError = ShapeError || Allocator.Error;

pub const InferFn = *const fn (
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type;

pub const SupportedDTypes = enum {
    any,
    arithmetic,
    float_only,
    integer,
    bits,
    signed,

    pub fn allows(self: SupportedDTypes, dt: DType) bool {
        return switch (self) {
            .any => true,
            .arithmetic => dt.isNumeric(),
            .float_only => dt.isFloat(),
            .integer => dt.isSignedInt() or dt.isUnsignedInt(),
            .bits => dt == .i1 or dt.isSignedInt() or dt.isUnsignedInt(),
            .signed => dt.isSignedInt(),
        };
    }
};

pub const OpInfo = struct {
    kind: OpKind,
    name: []const u8,
    supported_dtypes: SupportedDTypes,
    infer: InferFn,
    pointwise: ?Pointwise = null,

    fn operation(kind: OpKind, supported: SupportedDTypes, infer: InferFn) OpInfo {
        return .{ .kind = kind, .name = @tagName(kind), .supported_dtypes = supported, .infer = infer };
    }

    fn elementwise(kind: OpKind, supported: SupportedDTypes, comptime form: Pointwise.Form) OpInfo {
        return pointwiseOp(kind, supported, .{ .form = form });
    }

    fn checked(kind: OpKind, comptime required: SupportedDTypes, comptime form: Pointwise.Form) OpInfo {
        return pointwiseOp(kind, required, .{ .form = form, .required = required });
    }

    fn pointwiseOp(kind: OpKind, supported: SupportedDTypes, comptime rule: Pointwise) OpInfo {
        var op = operation(kind, supported, rule.inference());
        op.pointwise = rule;
        return op;
    }
};

pub fn info(kind: OpKind) OpInfo {
    return switch (kind) {
        .rem, .shl, .ushr, .umulhi => OpInfo.checked(kind, .integer, .binary),
        .@"and", .@"or", .xor => OpInfo.checked(kind, .bits, .binary),
        .shr => OpInfo.checked(kind, .signed, .binary),
        .not => OpInfo.checked(kind, .bits, .unary),
        .bitcast => OpInfo.elementwise(kind, .any, .bitcast),
        .constant => OpInfo.operation(kind, .any, inferConstant),
        .parameter => OpInfo.operation(kind, .any, inferParameter),
        .iota => OpInfo.operation(kind, .any, inferIota),
        .add, .sub, .mul, .div, .max, .min => OpInfo.elementwise(kind, .arithmetic, .binary),
        .pow, .atan2 => OpInfo.elementwise(kind, .float_only, .binary),
        .compare => OpInfo.elementwise(kind, .any, .compare),
        .neg, .abs => OpInfo.elementwise(kind, .arithmetic, .unary),
        .exp, .log, .tanh, .exp2, .log2, .sqrt, .sin, .cos, .tan, .floor, .round, .trunc => OpInfo.elementwise(kind, .float_only, .unary),
        .stop_gradient => OpInfo.elementwise(kind, .any, .unary),
        .activation => OpInfo.elementwise(kind, .float_only, .activation),
        .convert => OpInfo.elementwise(kind, .any, .convert),
        .reduce => OpInfo.operation(kind, .any, inferReduce),
        .dot_general => OpInfo.operation(kind, .arithmetic, inferDotGeneral),
        .einsum => OpInfo.operation(kind, .arithmetic, inferEinsum),
        .broadcast => OpInfo.operation(kind, .any, inferBroadcast),
        .broadcast_in_dim => OpInfo.operation(kind, .any, inferBroadcastInDim),
        .reshape => OpInfo.operation(kind, .any, inferReshape),
        .transpose => OpInfo.operation(kind, .any, inferTranspose),
        .slice => OpInfo.operation(kind, .any, inferSlice),
        .gather => OpInfo.operation(kind, .any, inferGather),
        .scatter, .scatter_add => OpInfo.operation(kind, .any, inferScatter),
        .pad => OpInfo.operation(kind, .any, inferPad),
        .concatenate => OpInfo.operation(kind, .any, inferConcatenate),
        .select => OpInfo.elementwise(kind, .any, .select),
        .stack => OpInfo.operation(kind, .any, inferStack),
        .unstack => OpInfo.operation(kind, .any, inferUnstack),
        .cumsum => OpInfo.operation(kind, .arithmetic, inferCumsum),
        .scratch => OpInfo.operation(kind, .any, inferScratch),
        .kernel_call => OpInfo.operation(kind, .any, inferKernelCall),
        .iterate => OpInfo.operation(kind, .any, inferIterate),
        .iterate_yield => OpInfo.operation(kind, .any, inferIterateYield),
        .@"return" => OpInfo.operation(kind, .any, inferReturn),
    };
}

pub fn inferShape(
    kind: OpKind,
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    for (inputs) |input| _ = try storageBytes(input);
    const results = try info(kind).infer(arena, inputs, attrs);
    for (results) |result| _ = try storageBytes(result);
    return results;
}

fn inferAttrI64(attrs: []const Attribute, idx: usize) InferError!i64 {
    if (idx >= attrs.len) return error.AttributeMissing;
    return switch (attrs[idx]) {
        .i64 => |v| v,
        else => error.AttributeKindMismatch,
    };
}

fn inferAttrI64List(attrs: []const Attribute, idx: usize) InferError![]const i64 {
    if (idx >= attrs.len) return error.AttributeMissing;
    return switch (attrs[idx]) {
        .i64_list => |v| v,
        else => error.AttributeKindMismatch,
    };
}

fn inferAttrDType(attrs: []const Attribute, idx: usize) InferError!DType {
    if (idx >= attrs.len) return error.AttributeMissing;
    return switch (attrs[idx]) {
        .dtype => |v| v,
        else => error.AttributeKindMismatch,
    };
}

fn inferAttrCompareDirection(attrs: []const Attribute, idx: usize) InferError!CompareDirection {
    if (idx >= attrs.len) return error.AttributeMissing;
    return switch (attrs[idx]) {
        .compare_direction => |v| v,
        else => error.AttributeKindMismatch,
    };
}

fn inferAttrActivationKind(attrs: []const Attribute, idx: usize) InferError!ActivationKind {
    if (idx >= attrs.len) return error.AttributeMissing;
    return switch (attrs[idx]) {
        .activation_kind => |v| v,
        else => error.AttributeKindMismatch,
    };
}

fn inferAttrReducerKind(attrs: []const Attribute, idx: usize) InferError!ReducerKind {
    if (idx >= attrs.len) return error.AttributeMissing;
    return switch (attrs[idx]) {
        .reducer_kind => |v| v,
        else => error.AttributeKindMismatch,
    };
}

fn inferAttrBytes(attrs: []const Attribute, idx: usize) InferError![]const u8 {
    if (idx >= attrs.len) return error.AttributeMissing;
    return switch (attrs[idx]) {
        .bytes => |v| v,
        else => error.AttributeKindMismatch,
    };
}

fn inferAttrEinsum(attrs: []const Attribute, idx: usize) InferError![]const u8 {
    if (idx >= attrs.len) return error.AttributeMissing;
    return switch (attrs[idx]) {
        .einsum => |v| v,
        else => error.AttributeKindMismatch,
    };
}

fn inferAttrKernelCall(attrs: []const Attribute, idx: usize) InferError!KernelCallContract {
    if (idx >= attrs.len) return error.AttributeMissing;
    return switch (attrs[idx]) {
        .kernel_call => |v| v,
        else => error.AttributeKindMismatch,
    };
}

fn singletonType(arena: Allocator, t: Type) InferError![]const Type {
    const out = try arena.alloc(Type, 1);
    out[0] = t;
    return out;
}

fn duplicateDims(arena: Allocator, dims: []const i64) InferError![]const i64 {
    return arena.dupe(i64, dims);
}

fn duplicateTypes(arena: Allocator, types: []const Type) InferError![]const Type {
    const out = try arena.alloc(Type, types.len);
    for (types, 0..) |typ, i| {
        for (typ.dims) |d| if (d < 0) return error.InvalidDimension;
        out[i] = .{
            .dtype = typ.dtype,
            .dims = try duplicateDims(arena, typ.dims),
        };
    }
    return out;
}

pub fn inferConstant(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 0) return error.ArityMismatch;
    _ = try inferAttrBytes(attrs, 0);
    const dt = try inferAttrDType(attrs, 1);
    const dims = try inferAttrI64List(attrs, 2);
    return singletonType(arena, .{
        .dtype = dt,
        .dims = try duplicateDims(arena, dims),
    });
}

pub fn inferParameter(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 0) return error.ArityMismatch;
    const idx = try inferAttrI64(attrs, 0);
    if (idx < 0) return error.InvalidDimension;
    const dt = try inferAttrDType(attrs, 1);
    const dims = try inferAttrI64List(attrs, 2);
    return singletonType(arena, .{
        .dtype = dt,
        .dims = try duplicateDims(arena, dims),
    });
}

fn operandAxes(arena: Allocator, input: u8, rank: usize) Allocator.Error![]const Axis {
    const axes = try arena.alloc(Axis, rank);
    for (axes, 0..) |*axis, index| {
        axis.* = .{ .operand = .{ .input = input, .axis = @intCast(index) } };
    }
    return axes;
}

fn givenAxes(arena: Allocator, rank: usize) Allocator.Error![]const Axis {
    const axes = try arena.alloc(Axis, rank);
    for (axes, 0..) |*axis, index| axis.* = .{ .given = @intCast(index) };
    return axes;
}

fn checkGivenShape(shape: axis_roles.Group) ShapeError!void {
    for (shape) |extent| if (extent < 0) return error.InvalidDimension;
}

pub fn iotaArrangement(
    arena: Allocator,
    dtype: DType,
    shape: []const i64,
    dimension: i64,
) InferError!Arrangement {
    try checkAxes(shape.len, &.{&.{dimension}});
    return .{ .dtype = dtype, .axes = try givenAxes(arena, shape.len) };
}

pub fn inferIota(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 0) return error.ArityMismatch;
    const dim = try inferAttrI64(attrs, 0);
    const dt = try inferAttrDType(attrs, 1);
    const dims = try inferAttrI64List(attrs, 2);
    const arrangement = try iotaArrangement(arena, dt, dims, dim);
    return arrangement.singleton(arena, inputs, dims);
}

fn pointwiseArrangement(
    arena: Allocator,
    lhs: Type,
    rhs: Type,
    result: DType,
) InferError!Arrangement {
    _ = try Pointwise.pair(Type, &.{ lhs, rhs });
    return .{ .dtype = result, .axes = try operandAxes(arena, 0, lhs.dims.len) };
}

pub fn binaryArrangement(arena: Allocator, lhs: Type, rhs: Type) InferError!Arrangement {
    return pointwiseArrangement(arena, lhs, rhs, lhs.dtype);
}

pub fn compareArrangement(arena: Allocator, lhs: Type, rhs: Type) InferError!Arrangement {
    return pointwiseArrangement(arena, lhs, rhs, .i1);
}

pub fn unaryArrangement(arena: Allocator, operand: Type, result: DType) InferError!Arrangement {
    return .{ .dtype = result, .axes = try operandAxes(arena, 0, operand.dims.len) };
}

pub const Pointwise = struct {
    pub const Form = enum { unary, binary, compare, bitcast, convert, activation, select };

    form: Form,
    required: SupportedDTypes = .any,

    fn pair(comptime Tensor: type, inputs: []const Tensor) ShapeError!Tensor {
        if (inputs.len != 2) return error.ArityMismatch;
        if (inputs[0].dtype != inputs[1].dtype) return error.DTypeMismatch;
        if (!inputs[0].sameShape(inputs[1])) return error.ShapeMismatch;
        return inputs[0];
    }

    fn choose(comptime Tensor: type, inputs: []const Tensor) ShapeError!Tensor {
        if (inputs.len != 3) return error.ArityMismatch;
        const pred = inputs[0];
        if (pred.dtype != .i1) return error.DTypeMismatch;
        const out = try pair(Tensor, inputs[1..]);
        if (!pred.scalar() and !pred.sameShape(out)) return error.ShapeMismatch;
        return out;
    }

    pub fn result(self: Pointwise, comptime Tensor: type, inputs: []const Tensor, attrs: []const Attribute) InferError!Tensor {
        if (self.required != .any) {
            for (inputs) |input| if (!self.required.allows(input.dtype)) return error.DTypeMismatch;
        }
        switch (self.form) {
            .binary => return pair(Tensor, inputs),
            .select => return choose(Tensor, inputs),
            .compare => {
                _ = try inferAttrCompareDirection(attrs, 0);
                var out = try pair(Tensor, inputs);
                out.dtype = .i1;
                return out;
            },
            .activation => _ = try inferAttrActivationKind(attrs, 0),
            .unary, .convert, .bitcast => {},
        }
        if (inputs.len != 1) return error.ArityMismatch;
        var out = inputs[0];
        if (self.form == .convert or self.form == .bitcast) {
            const target = try inferAttrDType(attrs, 0);
            const source = out.dtype;
            if (self.form == .bitcast and (source == .i1 or target == .i1 or
                source == .bf16 or target == .bf16 or source.sizeOf() != target.sizeOf()))
            {
                return error.DTypeMismatch;
            }
            out.dtype = target;
        }
        return out;
    }

    fn inference(comptime self: Pointwise) std.meta.Child(InferFn) {
        return struct {
            fn infer(arena: Allocator, inputs: []const Type, attrs: []const Attribute) InferError![]const Type {
                return ownedResult(arena, try self.result(Type, inputs, attrs));
            }
        }.infer;
    }
};

fn ownedResult(arena: Allocator, result: Type) InferError![]const Type {
    const dims = try duplicateDims(arena, result.dims);
    errdefer arena.free(dims);
    return singletonType(arena, .{ .dtype = result.dtype, .dims = dims });
}

pub const inferElementwiseUnary = Pointwise.inference(.{ .form = .unary });
pub const inferElementwiseBinary = Pointwise.inference(.{ .form = .binary });
pub const inferCompare = Pointwise.inference(.{ .form = .compare });
pub const inferActivation = Pointwise.inference(.{ .form = .activation });
pub const inferConvert = Pointwise.inference(.{ .form = .convert });
pub const inferSelect = Pointwise.inference(.{ .form = .select });

pub fn checkAxes(rank: usize, groups: []const axis_roles.Group) ShapeError!void {
    if (axis_roles.check(rank, groups)) |failure| {
        return switch (failure) {
            .out_of_range => error.AxisOutOfRange,
            .duplicate => error.DuplicateAxis,
        };
    }
}

pub const Excluded = struct {
    groups: []const axis_roles.Group,
    small: @import("accy_axis").IndexSet = .{},

    pub fn init(groups: []const axis_roles.Group) Excluded {
        var result: Excluded = .{ .groups = groups };
        for (groups) |group| {
            for (group) |axis| {
                if (std.math.cast(u8, axis)) |small| result.small.add(small);
            }
        }
        return result;
    }

    pub fn contains(self: *const Excluded, index: usize) bool {
        if (std.math.cast(u8, index)) |small| return self.small.contains(small);
        for (self.groups) |group| {
            for (group) |axis| if (axis == index) return true;
        }
        return false;
    }
};

fn appendRemainingAxes(
    out: []Axis,
    written: *usize,
    input: u8,
    rank: usize,
    excluded: []const axis_roles.Group,
) void {
    const reserved = Excluded.init(excluded);
    for (0..rank) |index| {
        if (reserved.contains(index)) continue;
        out[written.*] = .{ .operand = .{ .input = input, .axis = @intCast(index) } };
        written.* += 1;
    }
}

pub fn reduceArrangement(
    arena: Allocator,
    operand: Type,
    init: Type,
    dimensions: []const i64,
) InferError!Arrangement {
    try checkScalar(operand, init);
    try checkAxes(operand.dims.len, &.{dimensions});
    const axes = try arena.alloc(Axis, operand.dims.len - dimensions.len);
    var written: usize = 0;
    appendRemainingAxes(axes, &written, 0, operand.dims.len, &.{dimensions});
    std.debug.assert(written == axes.len);
    return .{ .dtype = operand.dtype, .axes = axes };
}

pub fn inferReduce(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 2) return error.ArityMismatch;
    _ = try inferAttrReducerKind(attrs, 0);
    const dims = try inferAttrI64List(attrs, 1);
    const arrangement = try reduceArrangement(arena, inputs[0], inputs[1], dims);
    return arrangement.singleton(arena, inputs, &.{});
}

pub fn checkDotGeneral(lhs: anytype, rhs: @TypeOf(lhs), groups: DotGeneralGroups, result: DType) ShapeError!usize {
    if (lhs.dtype != rhs.dtype) return error.DTypeMismatch;
    if (!dotGeneralResultDTypeAllowed(lhs.dtype, result)) return error.DTypeMismatch;
    if (groups.lhs_batch.len != groups.rhs_batch.len) return error.ContractionMismatch;
    if (groups.lhs_contract.len != groups.rhs_contract.len) return error.ContractionMismatch;
    try checkAxes(lhs.rank(), &.{ groups.lhs_batch, groups.lhs_contract });
    try checkAxes(rhs.rank(), &.{ groups.rhs_batch, groups.rhs_contract });
    for (groups.lhs_batch, groups.rhs_batch) |ld, rd| {
        if (lhs.extent(@intCast(ld)) != rhs.extent(@intCast(rd))) return error.ContractionMismatch;
    }
    for (groups.lhs_contract, groups.rhs_contract) |ld, rd| {
        if (lhs.extent(@intCast(ld)) != rhs.extent(@intCast(rd))) return error.ContractionMismatch;
    }

    const lhs_rank = lhs.rank() - groups.lhs_contract.len;
    const rhs_rank = rhs.rank() - groups.rhs_batch.len - groups.rhs_contract.len;
    return std.math.add(usize, lhs_rank, rhs_rank) catch error.DimensionOverflow;
}

pub fn dotGeneralArrangement(
    arena: Allocator,
    lhs: Type,
    rhs: Type,
    groups: DotGeneralGroups,
    result: DType,
) InferError!Arrangement {
    const rank = try checkDotGeneral(lhs, rhs, groups, result);
    const axes = try arena.alloc(Axis, rank);
    var written: usize = 0;
    for (groups.lhs_batch) |axis| {
        axes[written] = .{ .operand = .{ .input = 0, .axis = @intCast(axis) } };
        written += 1;
    }
    appendRemainingAxes(
        axes,
        &written,
        0,
        lhs.dims.len,
        &.{ groups.lhs_batch, groups.lhs_contract },
    );
    appendRemainingAxes(
        axes,
        &written,
        1,
        rhs.dims.len,
        &.{ groups.rhs_batch, groups.rhs_contract },
    );
    std.debug.assert(written == rank);
    return .{ .dtype = result, .axes = axes };
}

pub const DotGeneralGroups = struct {
    lhs_batch: axis_roles.Group,
    rhs_batch: axis_roles.Group,
    lhs_contract: axis_roles.Group,
    rhs_contract: axis_roles.Group,
};

pub fn inferDotGeneral(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 2) return error.ArityMismatch;
    const groups = DotGeneralGroups{
        .lhs_batch = try inferAttrI64List(attrs, 0),
        .rhs_batch = try inferAttrI64List(attrs, 1),
        .lhs_contract = try inferAttrI64List(attrs, 2),
        .rhs_contract = try inferAttrI64List(attrs, 3),
    };
    const result = try inferDotGeneralResultDType(inputs[0].dtype, attrs);
    const arrangement = try dotGeneralArrangement(arena, inputs[0], inputs[1], groups, result);
    return arrangement.singleton(arena, inputs, &.{});
}

pub const EinsumShape = struct {
    pub const Dimensions = [einsum.max_labels]i64;

    reader: einsum.Reader,
    dtype: ?DType,
    failure: ?ShapeError,

    pub fn begin(self: *EinsumShape, equation: []const u8, count: usize) void {
        self.dtype = null;
        self.failure = null;
        self.reader.begin(equation, count) catch {
            self.failure = error.InvalidEinsum;
        };
    }

    pub fn input(self: *EinsumShape, dtype: DType, dims: ?[]const i64) void {
        if (self.failure) |err| if (err != error.InvalidEinsum) return;
        if (self.dtype == null) self.dtype = dtype;
        if (self.dtype != dtype) {
            self.failure = error.DTypeMismatch;
            return;
        }
        const shape = dims orelse {
            self.failure = error.InvalidEinsum;
            return;
        };
        for (shape) |dim| {
            if (dim < 0) {
                self.failure = error.InvalidDimension;
                return;
            }
        }
        if (self.failure == null) {
            self.reader.input(shape) catch {
                self.failure = error.InvalidEinsum;
            };
        }
    }

    pub fn result(self: *EinsumShape, buffer: *Dimensions) ShapeError!Type {
        const dtype = self.dtype orelse return error.ArityMismatch;
        if (self.failure) |err| return err;
        const output = self.reader.output() catch return error.InvalidEinsum;
        const dims = buffer[0..output.len];
        for (output, dims) |label, *dim| dim.* = @intCast(self.reader.dimensions[label]);
        return .{ .dtype = dtype, .dims = dims };
    }
};

pub fn inferEinsum(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len == 0) return error.ArityMismatch;
    var shape: EinsumShape = undefined;
    shape.begin(try inferAttrEinsum(attrs, 0), inputs.len);
    for (inputs) |input| shape.input(input.dtype, input.dims);
    var buffer: EinsumShape.Dimensions = undefined;
    return ownedResult(arena, try shape.result(&buffer));
}

fn inferDotGeneralResultDType(input_dtype: DType, attrs: []const Attribute) InferError!DType {
    if (attrs.len == 4) return input_dtype;
    if (attrs.len != 5) return error.AttributeKindMismatch;
    return inferAttrDType(attrs, 4);
}

fn dotGeneralResultDTypeAllowed(input_dtype: DType, result_dtype: DType) bool {
    return input_dtype == result_dtype or (input_dtype == .f16 and result_dtype == .f32);
}

pub fn broadcastArrangement(
    arena: Allocator,
    operand: Type,
    sizes: []const i64,
) InferError!Arrangement {
    try checkGivenShape(sizes);
    const rank = std.math.add(usize, sizes.len, operand.dims.len) catch
        return error.DimensionOverflow;
    const axes = try arena.alloc(Axis, rank);
    for (axes[0..sizes.len], 0..) |*axis, index| axis.* = .{ .given = @intCast(index) };
    for (axes[sizes.len..], 0..) |*axis, index| {
        axis.* = .{ .operand = .{ .input = 0, .axis = @intCast(index) } };
    }
    return .{ .dtype = operand.dtype, .axes = axes };
}

pub fn inferBroadcast(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 1) return error.ArityMismatch;
    const sizes = try inferAttrI64List(attrs, 0);
    const arrangement = try broadcastArrangement(arena, inputs[0], sizes);
    return arrangement.singleton(arena, inputs, sizes);
}

pub fn checkBroadcastInDim(
    operand: anytype,
    broadcast_dims: axis_roles.Group,
    result_shape: axis_roles.Group,
) ShapeError!void {
    if (broadcast_dims.len != operand.rank()) return error.RankMismatch;
    try checkAxes(result_shape.len, &.{broadcast_dims});
    try checkGivenShape(result_shape);
    var rest = operand;
    for (broadcast_dims) |target| {
        const head = rest.leading() orelse return error.RankMismatch;
        const out_dim = result_shape[@intCast(target)];
        if (head.extent != 1 and head.extent != out_dim) return error.ShapeMismatch;
        rest = head.row;
    }
}

pub fn broadcastInDimArrangement(
    arena: Allocator,
    operand: Type,
    broadcast_dims: []const i64,
    result_shape: []const i64,
) InferError!Arrangement {
    try checkBroadcastInDim(operand, broadcast_dims, result_shape);
    return .{ .dtype = operand.dtype, .axes = try givenAxes(arena, result_shape.len) };
}

pub fn inferBroadcastInDim(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 1) return error.ArityMismatch;
    const broadcast_dims = try inferAttrI64List(attrs, 0);
    const result_shape = try inferAttrI64List(attrs, 1);
    const arrangement = try broadcastInDimArrangement(
        arena,
        inputs[0],
        broadcast_dims,
        result_shape,
    );
    return arrangement.singleton(arena, inputs, result_shape);
}

pub fn reshapeArrangement(
    arena: Allocator,
    operand: Type,
    new_shape: []const i64,
) InferError!Arrangement {
    try checkGivenShape(new_shape);
    if (try elementCount(operand.dims) != try elementCount(new_shape)) {
        return error.ElementCountMismatch;
    }
    return .{ .dtype = operand.dtype, .axes = try givenAxes(arena, new_shape.len) };
}

pub fn inferReshape(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 1) return error.ArityMismatch;
    const new_shape = try inferAttrI64List(attrs, 0);
    const arrangement = try reshapeArrangement(arena, inputs[0], new_shape);
    return arrangement.singleton(arena, inputs, new_shape);
}

pub const ElementCount = struct {
    pub const Error = error{ InvalidDimension, ElementCountOverflow };

    cells: u64 = 1,
    excess: u64 = 0,

    pub fn include(self: *ElementCount, extent: i64) error{InvalidDimension}!void {
        if (extent < 0) return error.InvalidDimension;
        const product = @as(u128, self.cells) * @as(u64, @intCast(extent));
        self.cells = @truncate(product);
        const high: u64 = @truncate(product >> 64);
        self.excess = high | (if (extent == 0) 0 else self.excess);
    }

    pub fn finish(self: ElementCount) error{ElementCountOverflow}!u64 {
        if (self.excess != 0) return error.ElementCountOverflow;
        return self.cells;
    }
};

pub fn byteCount(count: u64, width: u64) error{StorageByteOverflow}!u64 {
    return std.math.mul(u64, count, width) catch error.StorageByteOverflow;
}

pub fn bytesForElements(dtype: DType, count: u64) ShapeError!u64 {
    return byteCount(count, dtype.sizeOf());
}

pub fn elementCount(dims: []const i64) ElementCount.Error!u64 {
    return elementCountBy(i64, dims, extentValue);
}

pub fn elementCountBy(
    comptime Dimension: type,
    dims: []const Dimension,
    comptime extentOf: fn (Dimension) i64,
) ElementCount.Error!u64 {
    var count: ElementCount = .{};
    for (dims) |dim| try count.include(extentOf(dim));
    return count.finish();
}

fn extentValue(extent: i64) i64 {
    return extent;
}

pub fn storageBytes(ty: Type) InferError!u64 {
    return storageBytesBy(i64, ty.dtype, ty.dims, extentValue);
}

pub fn storageBytesBy(
    comptime Dimension: type,
    dtype: DType,
    dims: []const Dimension,
    comptime extentOf: fn (Dimension) i64,
) InferError!u64 {
    return bytesForElements(dtype, try elementCountBy(Dimension, dims, extentOf));
}

pub fn checkPermutation(rank: usize, permutation: axis_roles.Group) ShapeError!void {
    if (permutation.len != rank) return error.RankMismatch;
    try checkAxes(rank, &.{permutation});
}

pub fn transposeArrangement(
    arena: Allocator,
    operand: Type,
    permutation: []const i64,
) InferError!Arrangement {
    try checkPermutation(operand.rank(), permutation);
    const axes = try arena.alloc(Axis, permutation.len);
    for (permutation, axes) |source, *axis| {
        axis.* = .{ .operand = .{ .input = 0, .axis = @intCast(source) } };
    }
    return .{ .dtype = operand.dtype, .axes = axes };
}

pub fn inferTranspose(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 1) return error.ArityMismatch;
    const perm = try inferAttrI64List(attrs, 0);
    const arrangement = try transposeArrangement(arena, inputs[0], perm);
    return arrangement.singleton(arena, inputs, &.{});
}

pub fn checkAxisLengths(rank: usize, lists: []const axis_roles.Group) ShapeError!void {
    for (lists) |list| if (list.len != rank) return error.InvalidDimension;
}

pub fn sliceExtent(full: i64, start: i64, limit: i64, stride: i64) ShapeError!i64 {
    if (stride <= 0 or start < 0 or limit < start or limit > full) return error.InvalidDimension;
    const span = limit - start;
    return @divTrunc(span, stride) + @intFromBool(@mod(span, stride) != 0);
}

pub fn inferSlice(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 1) return error.ArityMismatch;
    const start = try inferAttrI64List(attrs, 0);
    const limit = try inferAttrI64List(attrs, 1);
    const stride = try inferAttrI64List(attrs, 2);
    const operand = inputs[0];
    try checkAxisLengths(operand.rank(), &.{ start, limit, stride });
    const out_dims = try arena.alloc(i64, operand.rank());
    for (out_dims, operand.dims, start, limit, stride) |*out, full, s, l, st| {
        out.* = try sliceExtent(full, s, l, st);
    }
    return singletonType(arena, .{ .dtype = operand.dtype, .dims = out_dims });
}

pub const Indexing = struct {
    axis: i64,
    batch_dims: u32 = 0,

    pub fn init(axis: i64, batch: i64) ShapeError!Indexing {
        return .{
            .axis = axis,
            .batch_dims = std.math.cast(u32, batch) orelse return error.InvalidDimension,
        };
    }

    fn position(self: Indexing, data_rank: usize, indices_rank: usize) ShapeError!usize {
        try checkAxes(data_rank, &.{&.{self.axis}});
        const selected: usize = @intCast(self.axis);
        if (self.batch_dims > selected or self.batch_dims > indices_rank) return error.RankMismatch;
        return selected;
    }

    const Segment = struct { input: u8, start: usize, end: usize };

    pub const Read = struct {
        segments: [3]Segment,
        rank: usize,

        pub fn prefix(self: Read) usize {
            return self.segments[2].start;
        }
    };

    pub fn read(self: Indexing, data: anytype, indices: @TypeOf(data)) ShapeError!Read {
        if (!isIndexDType(indices.dtype)) return error.DTypeMismatch;
        const data_rank = data.rank();
        const indices_rank = indices.rank();
        const selected = try self.position(data_rank, indices_rank);
        var lhs = data;
        var rhs = indices;
        for (0..self.batch_dims) |_| {
            const a = lhs.leading().?;
            const b = rhs.leading().?;
            if (a.extent != b.extent) return error.ShapeMismatch;
            lhs = a.row;
            rhs = b.row;
        }
        return .{
            .rank = std.math.add(usize, data_rank - 1, indices_rank - self.batch_dims) catch return error.DimensionOverflow,
            .segments = .{
                .{ .input = 0, .start = 0, .end = selected },
                .{ .input = 1, .start = self.batch_dims, .end = indices_rank },
                .{ .input = 0, .start = selected + 1, .end = data_rank },
            },
        };
    }
};

pub fn indexingPosition(
    data: []const i64,
    indices: []const i64,
    options: Indexing,
) ShapeError!usize {
    try checkGivenShape(data);
    try checkGivenShape(indices);
    const position = try options.position(data.len, indices.len);
    if (!std.mem.eql(i64, data[0..options.batch_dims], indices[0..options.batch_dims])) return error.ShapeMismatch;
    return position;
}

pub fn gatherArrangement(
    arena: Allocator,
    operand: Type,
    indices: Type,
    options: Indexing,
) InferError!Arrangement {
    if (!isIndexDType(indices.dtype)) return error.DTypeMismatch;
    try checkGivenShape(indices.dims);
    try checkGivenShape(operand.dims);
    const selection = try options.read(operand, indices);
    const axes = try arena.alloc(Axis, selection.rank);
    var written: usize = 0;
    for (selection.segments) |part| {
        for (part.start..part.end) |index| {
            axes[written] = .{ .operand = .{ .input = part.input, .axis = @intCast(index) } };
            written += 1;
        }
    }
    std.debug.assert(written == axes.len);
    return .{ .dtype = operand.dtype, .axes = axes };
}

pub fn inferGather(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 2) return error.ArityMismatch;
    const axis = try inferAttrI64(attrs, 0);
    const batch = if (attrs.len > 1) try inferAttrI64(attrs, 1) else 0;
    const arrangement = try gatherArrangement(arena, inputs[0], inputs[1], try Indexing.init(axis, batch));
    return arrangement.singleton(arena, inputs, &.{});
}

pub const ScatterArrangement = struct {
    result: Arrangement,
    updates: Arrangement,
};

pub fn scatterArrangement(
    arena: Allocator,
    operand: Type,
    indices: Type,
    updates: Type,
    options: Indexing,
) InferError!ScatterArrangement {
    if (updates.dtype != operand.dtype) return error.DTypeMismatch;
    const read = try gatherArrangement(arena, operand, indices, options);
    if (updates.dims.len != read.axes.len) return error.RankMismatch;
    const read_dims = try read.extents(arena, &.{ operand, indices }, &.{});
    if (!std.mem.eql(i64, updates.dims, read_dims)) return error.ShapeMismatch;
    return .{
        .result = .{ .dtype = operand.dtype, .axes = try operandAxes(arena, 0, operand.dims.len) },
        .updates = read,
    };
}

pub fn inferScatter(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 3 and inputs.len != 4) return error.ArityMismatch;
    const axis = try inferAttrI64(attrs, 0);
    const batch = if (attrs.len > 1) try inferAttrI64(attrs, 1) else 0;
    const arrangement = try scatterArrangement(arena, inputs[0], inputs[1], inputs[2], try Indexing.init(axis, batch));
    if (inputs.len == 4) {
        const winner = inputs[3];
        if (winner.dtype != .u32) return error.DTypeMismatch;
        if (winner.dims.len != 1) return error.RankMismatch;
        const rows = try elementCount(inputs[0].dims[0 .. @as(usize, @intCast(axis)) + 1]);
        if (winner.dims[0] != rows) return error.ShapeMismatch;
    }
    return arrangement.result.singleton(arena, inputs[0..3], &.{});
}

pub fn checkScalar(operand: anytype, value: @TypeOf(operand)) ShapeError!void {
    if (value.dtype != operand.dtype) return error.DTypeMismatch;
    if (!value.scalar()) return error.RankMismatch;
}

pub fn paddedExtent(input_dim: i64, low: i64, high: i64, interior: i64) ShapeError!i64 {
    if (input_dim < 0 or interior < 0) return error.InvalidDimension;
    const gaps = if (input_dim > 0) input_dim - 1 else 0;
    const inside = std.math.mul(i64, gaps, interior) catch return error.InvalidDimension;
    const with_low = std.math.add(i64, input_dim, low) catch return error.InvalidDimension;
    const with_high = std.math.add(i64, with_low, high) catch return error.InvalidDimension;
    const result = std.math.add(i64, with_high, inside) catch return error.InvalidDimension;
    if (result < 0) return error.InvalidDimension;
    return result;
}

pub fn inferPad(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 2) return error.ArityMismatch;
    const low = try inferAttrI64List(attrs, 0);
    const high = try inferAttrI64List(attrs, 1);
    const interior = try inferAttrI64List(attrs, 2);
    const operand = inputs[0];
    try checkScalar(operand, inputs[1]);
    try checkAxisLengths(operand.rank(), &.{ low, high, interior });
    const out_dims = try arena.alloc(i64, operand.rank());
    for (out_dims, operand.dims, low, high, interior) |*out, input_dim, lo, hi, inner| {
        out.* = try paddedExtent(input_dim, lo, hi, inner);
    }
    return singletonType(arena, .{ .dtype = operand.dtype, .dims = out_dims });
}

fn isIndexDType(dtype: DType) bool {
    return dtype.isSignedInt() or dtype.isUnsignedInt();
}

pub const Concatenation = struct {
    axis: usize,
    rank: usize,
    extent: i64,

    pub fn init(first: anytype, axis: i64) ShapeError!Concatenation {
        const selected = std.math.cast(usize, axis) orelse return error.InvalidDimension;
        const rank = first.rank();
        if (selected >= rank) return error.InvalidDimension;
        var shape = first;
        for (0..selected) |_| shape = shape.leading().?.row;
        return .{ .axis = selected, .rank = rank, .extent = shape.leading().?.extent };
    }

    pub fn include(self: *Concatenation, first: anytype, input: @TypeOf(first)) ShapeError!void {
        if (input.dtype != first.dtype) return error.DTypeMismatch;
        if (input.rank() != self.rank) return error.RankMismatch;
        var left = first;
        var right = input;
        var extra: i64 = 0;
        for (0..self.rank) |i| {
            const x = left.leading().?;
            const y = right.leading().?;
            if (i == self.axis) {
                extra = y.extent;
            } else if (x.extent != y.extent) return error.DimMismatch;
            left = x.row;
            right = y.row;
        }
        self.extent = std.math.add(i64, self.extent, extra) catch return error.DimensionOverflow;
    }
};

pub fn inferConcatenate(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len == 0) return error.ArityMismatch;
    const dim = try inferAttrI64(attrs, 0);
    const first = inputs[0];
    var concat = try Concatenation.init(first, dim);
    for (inputs[1..]) |input| try concat.include(first, input);
    const out_dims = try arena.dupe(i64, first.dims);
    out_dims[concat.axis] = concat.extent;
    return singletonType(arena, .{ .dtype = first.dtype, .dims = out_dims });
}

pub fn stackable(dtype: DType) bool {
    return switch (dtype) {
        .i1, .i64, .u64, .f64 => true,
        else => false,
    };
}

pub fn checkStackInput(first: anytype, input: @TypeOf(first)) ShapeError!void {
    if (!stackable(input.dtype)) return error.DTypeMismatch;
    if (!input.sameShape(first)) return error.DimMismatch;
}

pub fn inferStack(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (attrs.len != 0) return error.ArityMismatch;
    if (inputs.len == 0) return error.ArityMismatch;
    const first = inputs[0];
    for (inputs) |input| try checkStackInput(first, input);
    const dims = try arena.alloc(i64, first.dims.len + 1);
    dims[0] = std.math.cast(i64, inputs.len) orelse return error.DimensionOverflow;
    @memcpy(dims[1..], first.dims);
    return singletonType(arena, .{ .dtype = .u64, .dims = dims });
}

pub fn unstack(stacked: anytype, index: i64, dtype: DType) ShapeError!@TypeOf(stacked) {
    if (stacked.dtype != .u64) return error.DTypeMismatch;
    const leading = stacked.leading() orelse return error.RankMismatch;
    if (index < 0 or index >= leading.extent) return error.InvalidDimension;
    if (!stackable(dtype)) return error.DTypeMismatch;
    var result = leading.row;
    result.dtype = dtype;
    return result;
}

pub fn inferUnstack(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    if (inputs.len != 1) return error.ArityMismatch;
    const index = try inferAttrI64(attrs, 0);
    const dtype = try inferAttrDType(attrs, 1);
    return ownedResult(arena, try unstack(inputs[0], index, dtype));
}

pub fn checkScratch(inputs: usize, words: i64, word: DType) ShapeError!void {
    if (inputs != 0) return error.ArityMismatch;
    if (words < 1) return error.InvalidDimension;
    if (word != .u32 and word != .u64) return error.DTypeMismatch;
}

pub fn inferScratch(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    const words = try inferAttrI64(attrs, 0);
    const word = try inferAttrDType(attrs, 1);
    try checkScratch(inputs.len, words, word);
    const dims = try arena.alloc(i64, 1);
    dims[0] = words;
    return singletonType(arena, .{ .dtype = word, .dims = dims });
}

pub fn cumsum(comptime Tensor: type, inputs: []const Tensor, axis: i64) ShapeError!Tensor {
    if (inputs.len < 1 or inputs.len > 2) return error.ArityMismatch;
    if (axis < 0 or axis >= inputs[0].rank()) return error.InvalidDimension;
    return inputs[0];
}

pub fn inferCumsum(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    const axis = try inferAttrI64(attrs, 0);
    const result = try cumsum(Type, inputs, axis);
    return ownedResult(arena, result);
}

pub const Iteration = struct {
    carries: usize,
    results: usize,

    pub fn split(inputs: usize, rows_in: i64, rows_out: i64) ShapeError!Iteration {
        const input_rows = std.math.cast(usize, rows_in) orelse return error.ArityMismatch;
        if (input_rows > inputs) return error.ArityMismatch;
        const output_rows = std.math.cast(usize, rows_out) orelse return error.ArityMismatch;
        const carries = inputs - input_rows;
        return .{
            .carries = carries,
            .results = std.math.add(usize, carries, output_rows) catch return error.ArityMismatch,
        };
    }

    pub fn row(stacked: anytype, max_iters: i64) ShapeError!@TypeOf(stacked) {
        const leading = stacked.leading() orelse return error.InvalidDimension;
        if (leading.extent != max_iters) return error.ShapeMismatch;
        return leading.row;
    }
};

pub fn inferIterate(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    const max_iters = try inferAttrI64(attrs, 0);
    if (max_iters < 0) return error.InvalidDimension;
    const rows_in = try inferAttrI64(attrs, 1);
    const rows_out = try inferAttrI64(attrs, 2);
    _ = try inferAttrI64(attrs, 3);
    const layout = try Iteration.split(inputs.len, rows_in, rows_out);
    const carry_count = layout.carries;
    const extra = attrs.len - 4;
    if (extra % 2 != 0 or extra / 2 != layout.results - carry_count) return error.ArityMismatch;
    const results = try arena.alloc(Type, layout.results);
    for (inputs[0..carry_count], results[0..carry_count]) |input, *result| {
        result.* = .{ .dtype = input.dtype, .dims = try duplicateDims(arena, input.dims) };
    }
    for (inputs[carry_count..]) |stacked| {
        _ = try storageBytes(try Iteration.row(stacked, max_iters));
    }
    for (results[carry_count..], 0..) |*result, index| {
        const dims = try inferAttrI64List(attrs, 5 + 2 * index);
        result.* = .{
            .dtype = try inferAttrDType(attrs, 4 + 2 * index),
            .dims = try duplicateDims(arena, dims),
        };
        _ = try storageBytes(try Iteration.row(result.*, max_iters));
    }
    return results;
}

pub fn carriedPerLane(lanes: []const i64, carry: []const i64) bool {
    return lanes.len == 0 or std.mem.startsWith(i64, carry, lanes);
}

pub fn inferIterateYield(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    _ = attrs;
    if (inputs.len < 2) return error.ArityMismatch;
    if (inputs[0].dtype != .i1) return error.DTypeMismatch;
    for (inputs[1..]) |carry| {
        if (!carriedPerLane(inputs[0].dims, carry.dims)) return error.ShapeMismatch;
    }
    return try arena.alloc(Type, 0);
}

pub fn selectArrangement(
    arena: Allocator,
    pred: Type,
    on_true: Type,
    on_false: Type,
) InferError!Arrangement {
    const result = try Pointwise.choose(Type, &.{ pred, on_true, on_false });
    return .{ .dtype = result.dtype, .axes = try operandAxes(arena, 1, result.dims.len) };
}

pub fn inferKernelCall(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    const contract = try inferAttrKernelCall(attrs, 0);
    try KernelCallContract.check(contract.target, contract.version, inputs.len, contract.operand_effects.len, contract.results.len, contract.result_aliases);
    for (contract.results, contract.result_aliases) |result, alias| {
        const index = alias orelse continue;
        try KernelCallContract.checkAlias(contract.operand_effects[index], inputs[index], result);
    }
    return try duplicateTypes(arena, contract.results);
}

pub fn inferReturn(
    arena: Allocator,
    inputs: []const Type,
    attrs: []const Attribute,
) InferError![]const Type {
    _ = inputs;
    _ = attrs;
    return try arena.alloc(Type, 0);
}

const testArena = if (@import("builtin").is_test)
    struct {
        fn init(backing: std.mem.Allocator) std.heap.ArenaAllocator {
            return std.heap.ArenaAllocator.init(backing);
        }
    }.init
else {};
