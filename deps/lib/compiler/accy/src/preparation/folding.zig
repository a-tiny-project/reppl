const std = @import("std");
const gpu_abi = @import("gpu_abi");
const choir = @import("choir");
const accy_choir = @import("accy_choir");
const canonicalization = @import("canonicalization.zig");
const dialect_mod = accy_choir.dialect;
const shape_analysis = @import("shape/root.zig");

const ir = choir.ir;
const rewrite = ir.rewrite;
const passes = choir.passes;
const work = passes.pass.work;
const DType = gpu_abi.DType;

pub const constant_folding_pass_name = "accy-choir-constant-fold";
pub const constant_folding_pass_description =
    "Fold Accy Choir operations with constant operands or empty results";

pub fn constantFoldingPass() passes.Pass {
    return .{
        .name = .of(constant_folding_pass_name),
        .description = constant_folding_pass_description,
        .run_fn = runConstantFoldingPass,
        .work_contract = .{
            .identity = .{ .name = constant_folding_pass_name, .version = 2 },
            .estimate = foldingWork,
        },
    };
}

const FoldWork = struct {
    candidates: u64 = 0,
    payload: u64 = 0,
    shape_key: u64 = 0,
    list_bytes: u64 = 0,
    bounded_payloads: bool = false,

    fn visit(self: *FoldWork, op: *ir.Operation) !ir.WalkResult {
        const name = op.name.name;
        const broadcast = std.mem.eql(
            u8,
            name,
            dialect_mod.AccyDialect.BroadcastInDimOp.operation_name,
        );
        const reshape = std.mem.eql(u8, name, dialect_mod.AccyDialect.ReshapeOp.operation_name);
        if (broadcast or reshape or binaryFoldKind(name) != null or unaryFoldKind(name) != null or
            std.mem.eql(u8, name, dialect_mod.AccyDialect.CompareOp.operation_name) or
            std.mem.eql(u8, name, dialect_mod.AccyDialect.SelectOp.operation_name) or
            std.mem.eql(u8, name, dialect_mod.AccyDialect.GatherOp.operation_name) or
            std.mem.eql(u8, name, dialect_mod.AccyDialect.ReduceOp.operation_name) or
            emptyResult(op) != null)
        {
            self.candidates = try work.add(self.candidates, 1);
        }
        self.bounded_payloads = self.bounded_payloads or broadcast or
            std.mem.eql(u8, name, dialect_mod.AccyDialect.ReduceOp.operation_name);
        if (std.mem.eql(u8, name, dialect_mod.AccyDialect.ConstantOp.operation_name)) {
            if ((dialect_mod.AccyDialect.ConstantOp{ .op = op }).getPayload()) |payload| {
                self.payload = @max(self.payload, payload.len);
            }
        }
        for (op.results.items) |*result| {
            if (result.type.getDialectParamKey()) |key| {
                self.shape_key = @max(self.shape_key, key.len);
            }
        }
        for (op.getOperandValues()) |operand| {
            if (operand.type.getDialectParamKey()) |key| {
                self.shape_key = @max(self.shape_key, key.len);
            }
        }
        if (broadcast) {
            if (op.getAttr("broadcast_dims")) |attr| {
                if (attr.cast(ir.Attribute.DialectAttr)) |value| {
                    self.list_bytes = try work.add(self.list_bytes, value.payload.len);
                }
            }
        }
        return .advance;
    }
};

fn foldingWork(input: work.Input) !work.Bounds {
    const counts = try work.Census.inspect(input.operation);
    var facts: FoldWork = .{};
    _ = try input.operation.walk(.{ .order = .pre_order }, &facts, FoldWork.visit);
    const payload = @max(facts.payload, if (facts.bounded_payloads) broadcast_fold_payload_limit else 0);
    const payload_bytes = try work.multiply(facts.candidates, payload);
    const dimensions = try work.multiply(facts.shape_key, @sizeOf(usize));
    const per_fold = try work.add(try work.add(payload, dimensions), 2 * @alignOf(usize));
    const queues = try work.multiply(2, try work.arrayListGrowth(*ir.Operation, facts.candidates));
    const temporary = try work.add(facts.list_bytes, try work.multiply(facts.candidates, per_fold));
    const bytes = try work.add(queues, temporary);
    const visits = try work.add(counts.atoms, counts.input_bytes);
    const uses = try work.add(try work.add(counts.values, counts.operands), 1);
    const traversal = try work.multiply(64, try work.multiply(try work.add(visits, 1), uses));
    const processing = try work.multiply(16, try work.multiply(
        payload_bytes,
        try work.add(facts.shape_key, 1),
    ));
    const nodes = try work.multiply(
        facts.candidates,
        @sizeOf(ir.Operation) + @sizeOf(ir.Value) + 64,
    );
    return .{
        .work = .{
            .input_bytes = counts.input_bytes,
            .output_bytes = try work.add(payload_bytes, nodes),
            .structural_visits = try work.add(traversal, processing),
            .allocation_capacity = bytes,
        },
        .workspace = bytes,
    };
}

fn runConstantFoldingPass(pass_ctx: *passes.PassContext) passes.PassResult {
    const analysis = shape_analysis.getShapeLayoutAnalysis(
        pass_ctx,
        pass_ctx.op,
    ) catch |err| return pass_ctx.fail(err, null, "inferring shapes for constant folding");

    var rewriter = rewrite.PatternRewriter.init(pass_ctx.allocator, pass_ctx.ir_ctx);
    defer rewriter.deinit();

    var folded_count: usize = 0;
    foldOnOp(
        pass_ctx.ir_ctx,
        pass_ctx.op,
        analysis,
        &rewriter,
        &folded_count,
    ) catch |err| return pass_ctx.fail(err, null, "folding constants");
    if (folded_count == 0) {
        pass_ctx.preserveAllAnalyses();
    } else {
        rewriter.finalize(pass_ctx.op);
        pass_ctx.markModified();
    }
    return .success;
}

fn foldOnOp(
    ctx: *ir.Context,
    op: *ir.Operation,
    analysis: *const shape_analysis.ShapeLayoutAnalysis,
    rewriter: *rewrite.PatternRewriter,
    folded_count: *usize,
) !void {
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |current_op| {
                const next = current_op.next_op;
                if (current_op.regions.items.len > 0) {
                    try foldOnOp(ctx, current_op, analysis, rewriter, folded_count);
                }
                if (try foldOp(ctx, current_op, analysis, rewriter)) {
                    folded_count.* += 1;
                }
                current = next;
            }
        }
    }
}

fn emptyResult(op: *ir.Operation) ?*ir.Value {
    if (op.getNumResults() != 1) return null;
    const result = op.getResult(0) orelse return null;
    const tensor = dialect_mod.tensorTypeView(result.type) catch return null;
    if ((tensor.elementCount() catch return null) != 0) return null;
    const kind = dialect_mod.accyKindFromChoirName(op.name.name) orelse return null;
    if (kind == .constant or !passes.effects.isLeaf(op)) return null;
    return result;
}

fn foldOp(
    ctx: *ir.Context,
    op: *ir.Operation,
    analysis: *const shape_analysis.ShapeLayoutAnalysis,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    if (emptyResult(op)) |result| {
        if (passes.effects.leafPermitsDiscard(op)) {
            const folded = try createConstantBefore(ctx, rewriter, op, &.{}, result.type);
            try rewriter.replaceOpWithValue(op, folded.getResult());
            return true;
        }
    }
    if (try foldReshapeConstant(ctx, op, analysis, rewriter)) return true;
    if (try foldBroadcastInDimConstant(ctx, op, analysis, rewriter)) return true;
    if (try foldElementwiseConstant(ctx, op, analysis, rewriter)) return true;
    if (try foldCompareConstant(ctx, op, rewriter)) return true;
    if (try foldCompareIota(ctx, op, rewriter)) return true;
    if (try foldGatherIota(op, rewriter)) return true;
    if (try foldSelectConstant(ctx, op, rewriter)) return true;
    if (try foldReduceSplat(ctx, op, rewriter)) return true;
    return false;
}

const broadcast_fold_payload_limit: usize = 4 * 1024;

fn foldBroadcastInDimConstant(
    ctx: *ir.Context,
    op: *ir.Operation,
    analysis: *const shape_analysis.ShapeLayoutAnalysis,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    if (!std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name)) {
        return false;
    }
    if (op.getNumOperands() != 1 or op.getNumResults() != 1) return false;

    const input = op.getOperand(0) orelse return false;
    const result = op.getResult(0) orelse return false;
    const input_const = constantDefiningOp(input) orelse return false;
    const input_info = dialect_mod.decodeTensorType(rewriter.allocator, input.type) catch return false;
    defer rewriter.allocator.free(input_info.dims);
    const result_info = analysis.get(result) orelse return false;

    if (input_info.dtype != result_info.dtype) return false;
    const input_bytes = std.math.cast(usize, accy_choir.semantics.storageBytes(input_info) catch return false) orelse return false;
    const result_bytes = expectedPayloadBytes(result_info) orelse return false;
    if (result_bytes > broadcast_fold_payload_limit) return false;

    const payload = (dialect_mod.AccyDialect.ConstantOp{ .op = input_const }).getPayload() orelse
        return false;
    if (payload.len != input_bytes) return false;

    const broadcast_dims = (try canonicalization.readI64ListAttrAlloc(
        rewriter.allocator,
        op,
        "broadcast_dims",
        dialect_mod.AccyDialect.BroadcastInDimOp.dialectAttrName("broadcast_dims"),
    )) orelse return false;
    defer rewriter.allocator.free(broadcast_dims);
    if (broadcast_dims.len != input_info.dims.len) return false;
    for (broadcast_dims) |mapped| {
        if (mapped < 0 or @as(usize, @intCast(mapped)) >= result_info.dims.len) return false;
    }

    const folded_payload = (try foldBroadcastPayload(
        rewriter.allocator,
        result_info.dtype,
        payload,
        input_info.dims,
        result_info.dims,
        broadcast_dims,
    )) orelse return false;
    defer rewriter.allocator.free(folded_payload);

    const folded = try createConstantBefore(ctx, rewriter, op, folded_payload, result.type);
    try rewriter.replaceOpWithValue(op, folded.getResult());
    return true;
}

fn foldBroadcastPayload(
    allocator: std.mem.Allocator,
    dtype: DType,
    input_payload: []const u8,
    input_dims: []const i64,
    result_dims: []const i64,
    broadcast_dims: []const i64,
) !?[]u8 {
    const element_size: usize = dtype.sizeOf();
    var result_elements: usize = 1;
    for (result_dims) |dim| {
        if (dim < 0) return null;
        result_elements = std.math.mul(usize, result_elements, @intCast(dim)) catch return null;
    }

    const out = try allocator.alloc(u8, result_elements * element_size);
    errdefer allocator.free(out);

    const coords = try allocator.alloc(usize, result_dims.len);
    defer allocator.free(coords);
    @memset(coords, 0);

    var out_index: usize = 0;
    while (out_index < result_elements) : (out_index += 1) {
        var in_index: usize = 0;
        for (input_dims, broadcast_dims) |in_dim, mapped| {
            if (in_dim < 0) return null;
            const extent: usize = @intCast(in_dim);
            const coord = if (extent <= 1) 0 else coords[@intCast(mapped)];
            in_index = in_index * extent + coord;
        }
        @memcpy(
            out[out_index * element_size ..][0..element_size],
            input_payload[in_index * element_size ..][0..element_size],
        );

        var axis = result_dims.len;
        while (axis > 0) {
            axis -= 1;
            coords[axis] += 1;
            if (coords[axis] < @as(usize, @intCast(result_dims[axis]))) break;
            coords[axis] = 0;
        }
    }
    return out;
}

fn foldReshapeConstant(
    ctx: *ir.Context,
    op: *ir.Operation,
    analysis: *const shape_analysis.ShapeLayoutAnalysis,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    if (!std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ReshapeOp.operation_name)) {
        return false;
    }
    if (op.getNumOperands() != 1 or op.getNumResults() != 1) return false;

    const input = op.getOperand(0) orelse return false;
    const result = op.getResult(0) orelse return false;
    const input_const = constantDefiningOp(input) orelse return false;
    const input_info = dialect_mod.tensorTypeView(input.type) catch return false;
    const result_info = analysis.get(result) orelse return false;

    if (!result_info.hasStaticLayout()) return false;
    if (input_info.dtype != result_info.dtype) return false;
    if ((input_info.elementCount() catch return false) != result_info.element_count.?) return false;

    const payload = (dialect_mod.AccyDialect.ConstantOp{ .op = input_const }).getPayload() orelse
        return false;
    const expected_bytes = std.math.mul(
        u64,
        result_info.element_count.?,
        @as(u64, result_info.dtype.sizeOf()),
    ) catch return false;
    if (expected_bytes != payload.len) return false;

    const folded = try createConstantBefore(ctx, rewriter, op, payload, result.type);
    try rewriter.replaceOpWithValue(op, folded.getResult());
    return true;
}

const BinaryFoldKind = enum {
    add,
    sub,
    mul,
    and_,
    or_,
};

const UnaryFoldKind = enum {
    neg,
    floor,
    round,
    trunc,
    not,
};

fn foldElementwiseConstant(
    ctx: *ir.Context,
    op: *ir.Operation,
    analysis: *const shape_analysis.ShapeLayoutAnalysis,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    if (binaryFoldKind(op.name.name)) |kind| {
        return foldBinaryElementwiseConstant(ctx, op, analysis, rewriter, kind);
    }
    if (unaryFoldKind(op.name.name)) |kind| {
        return foldUnaryElementwiseConstant(ctx, op, analysis, rewriter, kind);
    }
    return false;
}

fn binaryFoldKind(name: []const u8) ?BinaryFoldKind {
    if (std.mem.eql(u8, name, dialect_mod.AccyDialect.AddOp.operation_name)) return .add;
    if (std.mem.eql(u8, name, dialect_mod.AccyDialect.SubOp.operation_name)) return .sub;
    if (std.mem.eql(u8, name, dialect_mod.AccyDialect.MulOp.operation_name)) return .mul;
    if (std.mem.eql(u8, name, dialect_mod.AccyDialect.AndOp.operation_name)) return .and_;
    if (std.mem.eql(u8, name, dialect_mod.AccyDialect.OrOp.operation_name)) return .or_;
    return null;
}

fn unaryFoldKind(name: []const u8) ?UnaryFoldKind {
    if (std.mem.eql(u8, name, dialect_mod.AccyDialect.NegOp.operation_name)) return .neg;
    if (std.mem.eql(u8, name, dialect_mod.AccyDialect.FloorOp.operation_name)) return .floor;
    if (std.mem.eql(u8, name, dialect_mod.AccyDialect.RoundOp.operation_name)) return .round;
    if (std.mem.eql(u8, name, dialect_mod.AccyDialect.TruncOp.operation_name)) return .trunc;
    if (std.mem.eql(u8, name, dialect_mod.AccyDialect.NotOp.operation_name)) return .not;
    return null;
}

fn foldBinaryElementwiseConstant(
    ctx: *ir.Context,
    op: *ir.Operation,
    analysis: *const shape_analysis.ShapeLayoutAnalysis,
    rewriter: *rewrite.PatternRewriter,
    kind: BinaryFoldKind,
) !bool {
    if (op.getNumOperands() != 2 or op.getNumResults() != 1) return false;
    const lhs = op.getOperand(0) orelse return false;
    const rhs = op.getOperand(1) orelse return false;
    const result = op.getResult(0) orelse return false;
    const lhs_const = constantDefiningOp(lhs) orelse return false;
    const rhs_const = constantDefiningOp(rhs) orelse return false;
    const result_info = analysis.get(result) orelse return false;
    const expected_bytes = expectedPayloadBytes(result_info) orelse return false;

    const lhs_payload = (dialect_mod.AccyDialect.ConstantOp{ .op = lhs_const }).getPayload() orelse
        return false;
    const rhs_payload = (dialect_mod.AccyDialect.ConstantOp{ .op = rhs_const }).getPayload() orelse
        return false;
    if (lhs_payload.len != expected_bytes or rhs_payload.len != expected_bytes) return false;

    const folded_payload = (try foldBinaryPayload(
        rewriter.allocator,
        kind,
        result_info.dtype,
        lhs_payload,
        rhs_payload,
        result_info.element_count.?,
    )) orelse return false;
    defer rewriter.allocator.free(folded_payload);

    const folded = try createConstantBefore(ctx, rewriter, op, folded_payload, result.type);
    try rewriter.replaceOpWithValue(op, folded.getResult());
    return true;
}

fn foldUnaryElementwiseConstant(
    ctx: *ir.Context,
    op: *ir.Operation,
    analysis: *const shape_analysis.ShapeLayoutAnalysis,
    rewriter: *rewrite.PatternRewriter,
    kind: UnaryFoldKind,
) !bool {
    if (op.getNumOperands() != 1 or op.getNumResults() != 1) return false;
    const input = op.getOperand(0) orelse return false;
    const result = op.getResult(0) orelse return false;
    const input_const = constantDefiningOp(input) orelse return false;
    const result_info = analysis.get(result) orelse return false;
    const expected_bytes = expectedPayloadBytes(result_info) orelse return false;

    const input_payload = (dialect_mod.AccyDialect.ConstantOp{
        .op = input_const,
    }).getPayload() orelse return false;
    if (input_payload.len != expected_bytes) return false;

    const folded_payload = (try foldUnaryPayload(
        rewriter.allocator,
        kind,
        result_info.dtype,
        input_payload,
        result_info.element_count.?,
    )) orelse return false;
    defer rewriter.allocator.free(folded_payload);

    const folded = try createConstantBefore(ctx, rewriter, op, folded_payload, result.type);
    try rewriter.replaceOpWithValue(op, folded.getResult());
    return true;
}

fn constantPayload(value: *ir.Value) ?[]const u8 {
    const op = constantDefiningOp(value) orelse return null;
    return (dialect_mod.AccyDialect.ConstantOp{ .op = op }).getPayload();
}

fn foldCompareConstant(ctx: *ir.Context, op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    if (!std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.CompareOp.operation_name)) return false;
    const lhs = op.getOperand(0) orelse return false;
    const rhs = op.getOperand(1) orelse return false;
    const result = op.getResult(0) orelse return false;
    if (!lhs.type.eql(rhs.type)) return false;
    const input_view = dialect_mod.tensorTypeView(lhs.type) catch return false;
    if (input_view.dtype.isFloat() and !ctx.arithmetic_policy.permitsFloatingValues()) return false;
    const output_view = dialect_mod.tensorTypeView(result.type) catch return false;
    if (output_view.dtype != .i1 or !std.mem.eql(u8, input_view.dimensions, output_view.dimensions)) return false;
    const count = std.math.cast(usize, input_view.elementCount() catch return false) orelse return false;
    const lhs_payload = constantPayload(lhs) orelse return false;
    const rhs_payload = constantPayload(rhs) orelse return false;
    const bytes = std.math.mul(usize, count, input_view.dtype.sizeOf()) catch return false;
    if (lhs_payload.len != bytes or rhs_payload.len != bytes) return false;
    if (input_view.dtype == .i1 and (!canonicalBooleans(lhs_payload) or !canonicalBooleans(rhs_payload))) return false;
    const direction_name = canonicalization.readDialectPayload(op, "compare_direction", dialect_mod.AccyDialect.CompareOp.dialectAttrName("compare_direction")) orelse return false;
    const direction = std.meta.stringToEnum(accy_choir.semantics.CompareDirection, direction_name) orelse return false;
    const payload = try rewriter.allocator.alloc(u8, count);
    defer rewriter.allocator.free(payload);
    switch (input_view.dtype) {
        .i1 => foldComparePayload(u8, direction, lhs_payload, rhs_payload, payload),
        .bf16 => return false,
        inline else => |dtype| foldComparePayload(dtype.ZigType(), direction, lhs_payload, rhs_payload, payload),
    }
    const folded = try createConstantBefore(ctx, rewriter, op, payload, result.type);
    try rewriter.replaceOpWithValue(op, folded.getResult());
    return true;
}

fn foldComparePayload(comptime T: type, direction: accy_choir.semantics.CompareDirection, lhs_payload: []const u8, rhs_payload: []const u8, output: []u8) void {
    for (output, 0..) |*byte, index| {
        const lhs = readPayloadScalar(T, lhs_payload, index);
        const rhs = readPayloadScalar(T, rhs_payload, index);
        byte.* = @intFromBool(switch (direction) {
            .eq => lhs == rhs,
            .ne => lhs != rhs,
            .lt => lhs < rhs,
            .le => lhs <= rhs,
            .gt => lhs > rhs,
            .ge => lhs >= rhs,
        });
    }
}

fn foldCompareIota(ctx: *ir.Context, op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    if (!std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.CompareOp.operation_name)) return false;
    const lhs = op.getOperand(0) orelse return false;
    const rhs = op.getOperand(1) orelse return false;
    const result = op.getResult(0) orelse return false;
    if (!lhs.type.eql(rhs.type)) return false;
    const iota: *ir.Operation = @ptrCast(@alignCast(lhs.getDefiningOp() orelse return false));
    if (!std.mem.eql(u8, iota.name.name, dialect_mod.AccyDialect.IotaOp.operation_name)) return false;
    const axis_attr = iota.getAttrAs(ir.Attribute.IntegerAttr, "iota_dimension") orelse return false;
    const axis = std.math.cast(usize, axis_attr.getValue()) orelse return false;
    const view = dialect_mod.tensorTypeView(lhs.type) catch return false;
    const output_view = dialect_mod.tensorTypeView(result.type) catch return false;
    if (output_view.dtype != .i1 or !std.mem.eql(u8, view.dimensions, output_view.dimensions)) return false;
    const count = std.math.cast(usize, view.elementCount() catch return false) orelse return false;
    if (count == 0 or count > broadcast_fold_payload_limit) return false;
    const shape = dialect_mod.decodeTensorType(rewriter.allocator, lhs.type) catch return false;
    defer rewriter.allocator.free(shape.dims);
    if (axis >= shape.dims.len or shape.dims[axis] <= 0) return false;
    const last: u64 = @intCast(shape.dims[axis] - 1);
    const scalar = splatScalar(rhs, view.dtype.sizeOf()) orelse return false;
    const direction_name = canonicalization.readDialectPayload(op, "compare_direction", dialect_mod.AccyDialect.CompareOp.dialectAttrName("compare_direction")) orelse return false;
    const direction = std.meta.stringToEnum(accy_choir.semantics.CompareDirection, direction_name) orelse return false;
    const truth = switch (view.dtype) {
        inline .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64 => |dtype| foldIotaPredicate(dtype.ZigType(), direction, last, readPayloadScalar(dtype.ZigType(), scalar, 0)) orelse return false,
        else => return false,
    };
    const payload = try rewriter.allocator.alloc(u8, count);
    defer rewriter.allocator.free(payload);
    @memset(payload, @intFromBool(truth));
    const folded = try createConstantBefore(ctx, rewriter, op, payload, result.type);
    try rewriter.replaceOpWithValue(op, folded.getResult());
    return true;
}

fn foldIotaPredicate(comptime T: type, direction: accy_choir.semantics.CompareDirection, last: u64, bound: T) ?bool {
    const high = std.math.cast(T, last) orelse return null;
    return switch (direction) {
        .lt => if (high < bound) true else if (bound <= 0) false else null,
        .le => if (high <= bound) true else if (bound < 0) false else null,
        .gt => if (bound < 0) true else if (high <= bound) false else null,
        .ge => if (bound <= 0) true else if (high < bound) false else null,
        .eq => if (bound < 0 or bound > high) false else if (high == 0) true else null,
        .ne => if (bound < 0 or bound > high) true else if (high == 0) false else null,
    };
}

fn foldGatherIota(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    if (!std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.GatherOp.operation_name)) return false;
    const input = op.getOperand(0) orelse return false;
    const indices = op.getOperand(1) orelse return false;
    const result = op.getResult(0) orelse return false;
    if (!input.type.eql(result.type)) return false;
    const iota: *ir.Operation = @ptrCast(@alignCast(indices.getDefiningOp() orelse return false));
    if (!std.mem.eql(u8, iota.name.name, dialect_mod.AccyDialect.IotaOp.operation_name)) return false;
    const dimension = iota.getAttrAs(ir.Attribute.IntegerAttr, "iota_dimension") orelse return false;
    const batch = op.getAttrAs(ir.Attribute.IntegerAttr, "batch_dims") orelse return false;
    if (dimension.getValue() != 0 or batch.getValue() != 0) return false;
    const indices_view = dialect_mod.tensorTypeView(indices.type) catch return false;
    if (indices_view.rank() != 1 or !indices_view.dtype.isSignedInt() and !indices_view.dtype.isUnsignedInt()) return false;
    const input_shape = dialect_mod.decodeTensorType(rewriter.allocator, input.type) catch return false;
    defer rewriter.allocator.free(input_shape.dims);
    const axis_attr = op.getAttrAs(ir.Attribute.IntegerAttr, "axis") orelse return false;
    const axis = std.math.cast(usize, axis_attr.getValue()) orelse return false;
    if (axis >= input_shape.dims.len) return false;
    const extent = input_shape.dims[axis];
    if (extent < 0 or (indices_view.elementCount() catch return false) != @as(u64, @intCast(extent))) return false;
    switch (indices_view.dtype) {
        inline .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64 => |dtype| {
            if (extent > 0 and @as(u64, @intCast(extent - 1)) > std.math.maxInt(dtype.ZigType())) return false;
        },
        else => return false,
    }
    try rewriter.replaceOpWithValue(op, input);
    return true;
}

fn foldSelectConstant(ctx: *ir.Context, op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    if (!std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.SelectOp.operation_name)) return false;
    const condition = op.getOperand(0) orelse return false;
    const on_true = op.getOperand(1) orelse return false;
    const on_false = op.getOperand(2) orelse return false;
    const result = op.getResult(0) orelse return false;
    if (!on_true.type.eql(result.type) or !on_false.type.eql(result.type)) return false;
    const view = dialect_mod.tensorTypeView(result.type) catch return false;
    const condition_view = dialect_mod.tensorTypeView(condition.type) catch return false;
    if (condition_view.dtype != .i1 or !std.mem.eql(u8, view.dimensions, condition_view.dimensions)) return false;
    const count = std.math.cast(usize, view.elementCount() catch return false) orelse return false;
    const predicate = constantPayload(condition) orelse return false;
    if (predicate.len != count) return false;
    if (count != 0) {
        var uniform = true;
        for (predicate) |byte| {
            if (byte > 1) return false;
            uniform = uniform and byte == predicate[0];
        }
        if (uniform) {
            try rewriter.replaceOpWithValue(op, if (predicate[0] == 1) on_true else on_false);
            return true;
        }
    }
    const true_payload = constantPayload(on_true) orelse return false;
    const false_payload = constantPayload(on_false) orelse return false;
    const width = view.dtype.sizeOf();
    const bytes = std.math.mul(usize, count, width) catch return false;
    if (true_payload.len != bytes or false_payload.len != bytes) return false;
    const payload = try rewriter.allocator.alloc(u8, bytes);
    defer rewriter.allocator.free(payload);
    for (predicate, 0..) |byte, index| {
        if (byte > 1) return false;
        const source = if (byte == 1) true_payload else false_payload;
        @memcpy(payload[index * width ..][0..width], source[index * width ..][0..width]);
    }
    const folded = try createConstantBefore(ctx, rewriter, op, payload, result.type);
    try rewriter.replaceOpWithValue(op, folded.getResult());
    return true;
}

fn splatScalar(value: *ir.Value, width: usize) ?[]const u8 {
    if (constantPayload(value)) |payload| {
        if (payload.len < width or payload.len % width != 0) return null;
        var offset: usize = width;
        while (offset < payload.len) : (offset += width) {
            if (!std.mem.eql(u8, payload[0..width], payload[offset..][0..width])) return null;
        }
        return payload[0..width];
    }
    const def: *ir.Operation = @ptrCast(@alignCast(value.getDefiningOp() orelse return null));
    if (!std.mem.eql(u8, def.name.name, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name) and
        !std.mem.eql(u8, def.name.name, dialect_mod.AccyDialect.BroadcastOp.operation_name)) return null;
    const source = def.getOperand(0) orelse return null;
    const view = dialect_mod.tensorTypeView(source.type) catch return null;
    if ((view.elementCount() catch return null) != 1 or view.dtype.sizeOf() != width) return null;
    const payload = constantPayload(source) orelse return null;
    return if (payload.len == width) payload else null;
}

fn foldReduceSplat(ctx: *ir.Context, op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    if (!std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ReduceOp.operation_name)) return false;
    const input = op.getOperand(0) orelse return false;
    const init = op.getOperand(1) orelse return false;
    const result = op.getResult(0) orelse return false;
    const input_view = dialect_mod.tensorTypeView(input.type) catch return false;
    const init_view = dialect_mod.tensorTypeView(init.type) catch return false;
    const output_view = dialect_mod.tensorTypeView(result.type) catch return false;
    if (input_view.dtype != output_view.dtype or init_view.dtype != output_view.dtype or (init_view.elementCount() catch return false) != 1) return false;
    const input_count = input_view.elementCount() catch return false;
    const output_count = std.math.cast(usize, output_view.elementCount() catch return false) orelse return false;
    if (output_count == 0 or input_count % output_count != 0) return false;
    const result_bytes = std.math.mul(usize, output_count, output_view.dtype.sizeOf()) catch return false;
    if (result_bytes > broadcast_fold_payload_limit) return false;
    const repetitions = input_count / output_count;
    if (repetitions != 0 and input_view.dtype.isFloat() and !ctx.arithmetic_policy.permitsFloatingValues()) return false;
    const width = input_view.dtype.sizeOf();
    const initial = constantPayload(init) orelse return false;
    if (initial.len != width) return false;
    const splat = if (repetitions == 0) initial else splatScalar(input, width) orelse return false;
    const kind_name = canonicalization.readDialectPayload(op, "reducer_kind", dialect_mod.AccyDialect.ReduceOp.dialectAttrName("reducer_kind")) orelse return false;
    const kind = std.meta.stringToEnum(accy_choir.semantics.ReducerKind, kind_name) orelse return false;
    var scalar: [8]u8 = undefined;
    switch (input_view.dtype) {
        .bf16 => return false,
        .i1 => {
            if (kind != .min and kind != .max or splat[0] > 1 or initial[0] > 1) return false;
            scalar[0] = if (repetitions == 0) initial[0] else if (kind == .min) initial[0] & splat[0] else initial[0] | splat[0];
        },
        inline else => |dtype| {
            const T = dtype.ZigType();
            const value = foldReduceScalar(T, kind, readPayloadScalar(T, initial, 0), readPayloadScalar(T, splat, 0), repetitions) orelse return false;
            writePayloadScalar(T, &scalar, 0, value);
        },
    }
    const payload = try rewriter.allocator.alloc(u8, result_bytes);
    defer rewriter.allocator.free(payload);
    for (0..output_count) |index| @memcpy(payload[index * width ..][0..width], scalar[0..width]);
    const folded = try createConstantBefore(ctx, rewriter, op, payload, result.type);
    try rewriter.replaceOpWithValue(op, folded.getResult());
    return true;
}

fn foldReduceScalar(comptime T: type, kind: accy_choir.semantics.ReducerKind, initial: T, value: T, count: u64) ?T {
    if (count == 0) return initial;
    if (comptime @typeInfo(T) == .float) {
        if (kind == .sum or kind == .prod or std.math.isNan(initial) or std.math.isNan(value) or (initial == 0 and value == 0)) return null;
    }
    if (kind == .min) return @min(initial, value);
    if (kind == .max) return @max(initial, value);
    if (comptime @typeInfo(T) == .float) return null;
    var remaining = count;
    var power = value;
    var result = initial;
    const binary: BinaryFoldKind = if (kind == .sum) .add else .mul;
    while (remaining != 0) : (remaining >>= 1) {
        if (remaining & 1 != 0) result = checkedBinaryInt(T, binary, result, power) orelse return null;
        if (remaining > 1) power = checkedBinaryInt(T, binary, power, power) orelse return null;
    }
    return result;
}

fn expectedPayloadBytes(info: shape_analysis.TensorInfo) ?usize {
    if (!info.hasStaticLayout()) return null;
    const bytes = std.math.mul(
        u64,
        info.element_count.?,
        @as(u64, info.dtype.sizeOf()),
    ) catch return null;
    if (bytes > std.math.maxInt(usize)) return null;
    return @intCast(bytes);
}

fn foldBinaryPayload(
    allocator: std.mem.Allocator,
    kind: BinaryFoldKind,
    dtype: DType,
    lhs_payload: []const u8,
    rhs_payload: []const u8,
    element_count: u64,
) !?[]u8 {
    if (element_count > std.math.maxInt(usize)) return null;
    const count: usize = @intCast(element_count);
    return switch (dtype) {
        .f32 => try foldBinaryPayloadTyped(f32, allocator, kind, lhs_payload, rhs_payload, count),
        .f64 => try foldBinaryPayloadTyped(f64, allocator, kind, lhs_payload, rhs_payload, count),
        .i32 => try foldBinaryPayloadTyped(i32, allocator, kind, lhs_payload, rhs_payload, count),
        .i64 => try foldBinaryPayloadTyped(i64, allocator, kind, lhs_payload, rhs_payload, count),
        .i1 => if ((kind == .and_ or kind == .or_) and canonicalBooleans(lhs_payload) and canonicalBooleans(rhs_payload)) try foldBinaryPayloadTyped(u8, allocator, kind, lhs_payload, rhs_payload, count) else null,
        .i8 => try foldBinaryPayloadTyped(i8, allocator, kind, lhs_payload, rhs_payload, count),
        .i16 => try foldBinaryPayloadTyped(i16, allocator, kind, lhs_payload, rhs_payload, count),
        .u8 => try foldBinaryPayloadTyped(u8, allocator, kind, lhs_payload, rhs_payload, count),
        .u16 => try foldBinaryPayloadTyped(u16, allocator, kind, lhs_payload, rhs_payload, count),
        .u32 => try foldBinaryPayloadTyped(u32, allocator, kind, lhs_payload, rhs_payload, count),
        .u64 => try foldBinaryPayloadTyped(u64, allocator, kind, lhs_payload, rhs_payload, count),
        else => null,
    };
}

fn foldUnaryPayload(
    allocator: std.mem.Allocator,
    kind: UnaryFoldKind,
    dtype: DType,
    input_payload: []const u8,
    element_count: u64,
) !?[]u8 {
    if (element_count > std.math.maxInt(usize)) return null;
    const count: usize = @intCast(element_count);
    return switch (dtype) {
        .f32 => try foldUnaryPayloadTyped(f32, allocator, kind, input_payload, count),
        .f64 => try foldUnaryPayloadTyped(f64, allocator, kind, input_payload, count),
        .i32 => try foldUnaryPayloadTyped(i32, allocator, kind, input_payload, count),
        .i64 => try foldUnaryPayloadTyped(i64, allocator, kind, input_payload, count),
        .i1 => if (kind == .not) try foldBoolNotPayload(allocator, input_payload) else null,
        .i8 => try foldUnaryPayloadTyped(i8, allocator, kind, input_payload, count),
        .i16 => try foldUnaryPayloadTyped(i16, allocator, kind, input_payload, count),
        .u8 => try foldUnaryPayloadTyped(u8, allocator, kind, input_payload, count),
        .u16 => try foldUnaryPayloadTyped(u16, allocator, kind, input_payload, count),
        .u32 => try foldUnaryPayloadTyped(u32, allocator, kind, input_payload, count),
        .u64 => try foldUnaryPayloadTyped(u64, allocator, kind, input_payload, count),
        else => null,
    };
}

fn canonicalBooleans(payload: []const u8) bool {
    for (payload) |value| if (value > 1) return false;
    return true;
}

fn foldBoolNotPayload(allocator: std.mem.Allocator, input: []const u8) !?[]u8 {
    if (!canonicalBooleans(input)) return null;
    const output = try allocator.dupe(u8, input);
    for (output) |*value| value.* ^= 1;
    return output;
}

fn foldBinaryPayloadTyped(
    comptime T: type,
    allocator: std.mem.Allocator,
    kind: BinaryFoldKind,
    lhs_payload: []const u8,
    rhs_payload: []const u8,
    element_count: usize,
) !?[]u8 {
    const byte_count = std.math.mul(usize, element_count, @sizeOf(T)) catch return null;
    const payload = try allocator.alloc(u8, byte_count);
    var keep_payload = false;
    defer if (!keep_payload) allocator.free(payload);
    for (0..element_count) |i| {
        const lhs = readPayloadScalar(T, lhs_payload, i);
        const rhs = readPayloadScalar(T, rhs_payload, i);
        const folded = foldBinaryScalar(T, kind, lhs, rhs) orelse return null;
        writePayloadScalar(T, payload, i, folded);
    }
    keep_payload = true;
    return payload;
}

fn foldUnaryPayloadTyped(
    comptime T: type,
    allocator: std.mem.Allocator,
    kind: UnaryFoldKind,
    input_payload: []const u8,
    element_count: usize,
) !?[]u8 {
    const byte_count = std.math.mul(usize, element_count, @sizeOf(T)) catch return null;
    const payload = try allocator.alloc(u8, byte_count);
    var keep_payload = false;
    defer if (!keep_payload) allocator.free(payload);
    for (0..element_count) |i| {
        const input = readPayloadScalar(T, input_payload, i);
        const folded = foldUnaryScalar(T, kind, input) orelse return null;
        writePayloadScalar(T, payload, i, folded);
    }
    keep_payload = true;
    return payload;
}

fn foldBinaryScalar(comptime T: type, kind: BinaryFoldKind, lhs: T, rhs: T) ?T {
    return switch (@typeInfo(T)) {
        .float => switch (kind) {
            .add => lhs + rhs,
            .sub => lhs - rhs,
            .mul => lhs * rhs,
            .and_, .or_ => null,
        },
        .int => switch (kind) {
            .and_ => lhs & rhs,
            .or_ => lhs | rhs,
            else => checkedBinaryInt(T, kind, lhs, rhs),
        },
        else => null,
    };
}

fn foldUnaryScalar(comptime T: type, kind: UnaryFoldKind, value: T) ?T {
    return switch (@typeInfo(T)) {
        .float => switch (kind) {
            .neg => -value,
            .floor => @floor(value),
            .round => @round(value),
            .trunc => @trunc(value),
            .not => null,
        },
        .int => switch (kind) {
            .neg => checkedNegInt(T, value),
            .floor, .round, .trunc => null,
            .not => ~value,
        },
        else => null,
    };
}

fn checkedBinaryInt(comptime T: type, kind: BinaryFoldKind, lhs: T, rhs: T) ?T {
    const result = switch (kind) {
        .add => @addWithOverflow(lhs, rhs),
        .sub => @subWithOverflow(lhs, rhs),
        .mul => @mulWithOverflow(lhs, rhs),
        .and_, .or_ => unreachable,
    };
    return if (result[1] == 0) result[0] else null;
}

fn checkedNegInt(comptime T: type, value: T) ?T {
    if (comptime @typeInfo(T).int.signedness == .unsigned) return if (value == 0) 0 else null;
    if (value == std.math.minInt(T)) return null;
    return -value;
}

fn readPayloadScalar(comptime T: type, payload: []const u8, index: usize) T {
    const start = index * @sizeOf(T);
    var value: T = undefined;
    @memcpy(std.mem.asBytes(&value), payload[start..][0..@sizeOf(T)]);
    return value;
}

fn writePayloadScalar(comptime T: type, payload: []u8, index: usize, value: T) void {
    const start = index * @sizeOf(T);
    @memcpy(payload[start..][0..@sizeOf(T)], std.mem.asBytes(&value));
}

fn constantDefiningOp(value: *ir.Value) ?*ir.Operation {
    const def_any = value.getDefiningOp() orelse return null;
    const def_op: *ir.Operation = @ptrCast(@alignCast(def_any));
    if (!std.mem.eql(u8, def_op.name.name, dialect_mod.AccyDialect.ConstantOp.operation_name)) {
        return null;
    }
    return def_op;
}

fn createConstantBefore(
    ctx: *ir.Context,
    rewriter: *rewrite.PatternRewriter,
    before: *ir.Operation,
    payload: []const u8,
    result_type: ir.Type,
) !dialect_mod.AccyDialect.ConstantOp {
    rewriter.setInsertionPointBefore(before);
    var state = ir.Operation.State.initStatic(
        dialect_mod.AccyDialect.ConstantOp.operation_name,
        before.location,
    );
    state.addTypes(&.{result_type});
    const op = try rewriter.create(state);
    const payload_attr = try ctx.getDialectAttr(
        dialect_mod.AccyDialect.ConstantOp.payload_attr_name,
        payload,
    );
    try op.setAttr("payload", payload_attr);
    return .{ .op = op };
}

const testing = std.testing;
const semantic = accy_choir.semantic;

fn findOpNamedInBlock(block: *ir.Block, name: []const u8) ?*ir.Operation {
    var iter = block.operations.head;
    while (iter) |op_ptr| {
        const op: *ir.Operation = @ptrCast(@alignCast(op_ptr));
        if (std.mem.eql(u8, op.name.name, name)) return op;
        iter = op.next_op;
    }
    return null;
}

fn foldingFixture(shape: []const i64, copies: u32) !*semantic.SemanticModule {
    var builder = try semantic.Builder.init(testing.allocator, .standard);
    defer builder.deinit();
    const scalar = try builder.tensor(.f32, &.{1});
    const vector = try builder.tensor(.f32, shape);
    var function = try builder.beginFunction("fold_accounting", &.{}, &.{vector});
    const value = [_]f32{2};
    var result = try function.constant(scalar, std.mem.sliceAsBytes(&value));
    result = try function.broadcastInDim(result, vector, shape, &.{0});
    for (0..copies) |_| result = try function.neg(result);
    try function.return_(&.{result});
    try function.finish();
    return builder.finish();
}

fn expectFoldingPayload(module: *semantic.SemanticModule, span: u32, copies: u32) !void {
    const body = module.choir_module.getRegion(0).?.getEntryBlock().?;
    const function = ir.inspection.functionByNameInBlock(body, "fold_accounting").?;
    const block = function.getRegion(0).?.getEntryBlock().?;
    const ret = findOpNamedInBlock(block, "func.return").?;
    const constant = constantDefiningOp(ret.getOperand(0).?) orelse
        return error.TestExpectedConstant;
    const payload = (dialect_mod.AccyDialect.ConstantOp{ .op = constant }).getPayload().?;
    try testing.expectEqual(@as(usize, span) * @sizeOf(f32), payload.len);
    const expected: f32 = if (copies % 2 == 0) 2 else -2;
    for (0..span) |index| try testing.expectEqual(expected, readPayloadScalar(f32, payload, index));
}

fn checkFoldingAccounting(admitted: bool) !void {
    const allocator = testing.allocator;
    const module = try foldingFixture(&.{17}, 3);
    defer module.deinit();
    const root = module.choir_module;
    const before = try choir.bytecode.encodeModule(allocator, root);
    defer allocator.free(before);
    const bounds = try foldingWork(.{ .operation = root });
    var allowance = choir.work.WorkVector.uniform(1 << 40);
    if (!admitted) allowance.structural_visits = bounds.work.structural_visits - 1;
    const ledger = try choir.work.AccountingV1.create(allocator, .{
        .allowance = allowance,
        .workspace = 1 << 24,
        .events = 8,
    }, &.{.{ .name = constant_folding_pass_name, .version = 2 }});
    defer ledger.destroy();
    var cache = try passes.AnalysisCache.initAccounted(
        allocator,
        null,
        ledger,
        .{ .context = module.context() },
        1,
    );
    defer cache.deinit();
    var manager = passes.PassManager.init(allocator);
    defer manager.deinit();
    try manager.addPass(constantFoldingPass());
    const result = manager.runWithAnalysisCache(root, module.context(), &cache, .{});
    try testing.expect((result == .success) == (admitted));
    if (admitted) {
        try ledger.producersComplete();
        try testing.expect(!ledger.view().missing_work_contract);
        try testing.expectEqual(@as(u64, 1), ledger.view().executed.counters.pass_runs);
        try expectFoldingPayload(module, 17, 3);
    } else {
        try testing.expectEqual(.exhausted, ledger.view().outcome);
        try testing.expectEqual(@as(u64, 0), manager.stats.pass_runs);
        try testing.expectEqual(@as(usize, 0), cache.entries.count());
        const after = try choir.bytecode.encodeModule(allocator, root);
        defer allocator.free(after);
        try testing.expectEqualSlices(u8, before, after);
    }
}

fn checkFoldingStorage(module: *semantic.SemanticModule, span: u32, copies: u32) !void {
    const allocator = testing.allocator;
    var cache = passes.AnalysisCache.init(allocator, null);
    defer cache.deinit();
    var context = passes.PassContext.init(module.choir_module, module.context(), allocator, &cache);
    defer context.deinit();
    _ = try shape_analysis.getShapeLayoutAnalysis(&context, module.choir_module);
    const bounds = try foldingWork(.{ .operation = module.choir_module });
    const bytes = try allocator.alloc(u8, @intCast(bounds.workspace));
    defer allocator.free(bytes);
    var storage = @import("alloc_fixed").Tracked.init(bytes);
    context.allocator = storage.allocator();
    defer context.allocator = allocator;
    try testing.expect(runConstantFoldingPass(&context) == .success);
    try testing.expect(!storage.exhausted);
    try testing.expect(storage.status().high_water_bytes <= bounds.workspace);
    try testing.expect(storage.status().high_water_bytes > 0);
    try expectFoldingPayload(module, span, copies);
}

fn runFoldingFixture(module: *semantic.SemanticModule) !*ir.Operation {
    var manager = passes.PassManager.init(testing.allocator);
    defer manager.deinit();
    try manager.addPass(constantFoldingPass());
    try testing.expect(manager.run(module.choir_module, module.context()) == .success);
    const body = module.choir_module.getRegion(0).?.getEntryBlock().?;
    const function = ir.inspection.functionByNameInBlock(body, "fold_fixture").?;
    return findOpNamedInBlock(function.getRegion(0).?.getEntryBlock().?, "func.return").?;
}
