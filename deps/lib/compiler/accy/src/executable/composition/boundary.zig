const std = @import("std");
const gpu_abi = @import("gpu_abi");
const choir = @import("choir");

const View = choir.composition.View;

pub const pipeline = choir.composition.pipeline.Identity{ .name = "accy.array", .version = 1 };

pub fn view(dtype: gpu_abi.DType, dims: []const i64, out: []u64) ?View {
    if (dims.len > out.len) return null;
    const dimensions = out[0..dims.len];
    for (dims, dimensions) |dim, *extent| {
        extent.* = std.math.cast(u64, dim) orelse return null;
        if (extent.* == 0) return null;
    }
    var result = View{ .dtype = dtype, .dimensions = dimensions, .byte_size = 0 };
    result.byte_size = choir.composition.source.boundary.footprint(result) catch return null;
    return result;
}

const partitioner = choir.composition.partitioner;
const admission = @import("accy_choir").admission;
const dialect = @import("accy_choir").dialect;
const semantic = @import("accy_choir").semantic;
const semantics = @import("accy_choir").semantics;
const gpu = @import("gpu");
const ir = choir.ir;

pub const route = partitioner.Route{
    .pipeline = pipeline,
    .product_stage = semantic.product_name,
    .kind = .array,
    .selects = selects,
    .contains = contains,
    .crossing = crossing,
    .value_law = true,
    .demand = demand,
    .callback_work = admission_bytes / 16,
};

const admission_bytes: usize = 1 << 16;

const Demand = partitioner.placement.Demand;
const OpKind = semantics.OpKind;

fn computes(kind: OpKind) bool {
    return switch (kind) {
        .constant, .parameter, .broadcast, .broadcast_in_dim, .reshape, .transpose, .slice => false,
        .pad, .concatenate, .stack, .unstack, .select, .gather, .scatter, .bitcast, .scratch => false,
        .stop_gradient, .iterate, .iterate_yield, .@"return" => false,
        else => true,
    };
}

pub const f64_math = "accy.f64_math";
pub const f64_round = "accy.f64_round";

fn featureOf(kind: OpKind, dtype: gpu_abi.DType) ?[]const u8 {
    if (dtype != .f64) return null;
    return switch (kind) {
        .pow, .exp, .log, .tanh, .sqrt, .activation, .sin, .cos, .tan, .atan2 => f64_math,
        .round => f64_round,
        else => null,
    };
}

fn demand(op: *ir.Operation) Demand {
    const kind = dialect.accyKindFromChoirName(op.name.name) orelse return .{};
    var need = Demand{};
    const include = struct {
        fn value(into: *Demand, ty: ir.Type, operation: OpKind) void {
            const dtype = dialect.tensorDType(ty) catch return;
            into.storage.insert(dtype);
            if (computes(operation)) into.arithmetic.insert(dtype);
            if (featureOf(operation, dtype)) |feature| into.feature = feature;
        }
    }.value;
    for (op.getOperandValues()) |operand| include(&need, operand.type, kind);
    for (op.getResultTypes()) |ty| {
        include(&need, ty, kind);
        var extents: partitioner.Dimensions = undefined;
        const described = crossing(ty, &extents);
        need.bytes +|= if (described == .value) described.value.byte_size else std.math.maxInt(u64);
    }
    return need;
}

pub fn capabilities(caps: gpu.BackendCapabilities, workspace_limit: u64) partitioner.placement.Capabilities {
    const features: []const []const u8 = switch (caps.identity.backend) {
        .cpu => &.{ f64_math, f64_round },
        .cuda => &.{f64_math},
        else => &.{},
    };
    return .{
        .name = @tagName(caps.identity.backend),
        .storage = caps.dtypes,
        .arithmetic = caps.dtypes,
        .features = features,
        .workspace_limit = workspace_limit,
    };
}

fn selects(op: *const ir.Operation) bool {
    return std.mem.eql(u8, op.name.getDialectNamespace(), "accy");
}

fn contains(op: *const ir.Operation) ?[]const u8 {
    const candidate: *ir.Operation = @constCast(op);
    var root = candidate;
    while (root.getParentOp()) |parent| : (root = parent) {
        if (root.hasInterface(ir.interfaces.FunctionOpInterface)) break;
    }
    var bytes: [admission_bytes]u8 = undefined;
    var scratch = admission.Scratch{ .bytes = &bytes };
    const refusal = admission.admitOp(&scratch, root, candidate, .source) catch |err|
        return @errorName(err);
    return if (refusal) |refused| @errorName(refused.reason) else null;
}

fn crossing(ty: ir.Type, dimensions: *partitioner.Dimensions) partitioner.Crossing {
    const name = ty.getDialectTypeName() orelse return .none;
    if (!std.mem.eql(u8, name, dialect.tensor_type_name)) return partitioner.host.crossing(ty, dimensions);
    var extents: [dimensions.len * @sizeOf(i64)]u8 = undefined;
    var memory = std.heap.FixedBufferAllocator.init(&extents);
    const tensor = dialect.decodeTensorType(memory.allocator(), ty) catch return .none;
    return .{ .value = view(tensor.dtype, tensor.dims, dimensions) orelse return .none };
}
