const std = @import("std");
const indexing = @import("../../../indexing.zig");
const indexing_body = @import("../../../kernel/root.zig").indexing;
const gpu_abi = @import("gpu_abi");
const generated_abi = @import("abi.zig");
const generated_builder = @import("builder.zig");
const common = @import("common.zig");
const elementwise = @import("elementwise.zig");
const generated_guard = @import("guard.zig");
const generated_name = @import("name.zig");
const generated_schedule = @import("schedule.zig");

const ir = common.ir;
const dialect_mod = common.dialect_mod;
const kernel_root = common.kernel_root;
const bufferization = common.bufferization;
const kernelization_model = @import("../model/root.zig");
const schedule_planning = common.schedule_planning;
const i64_attr_list_stack_capacity = common.i64_attr_list_stack_capacity;
const bufferSlotById = common.bufferSlotById;
const readI64ListAttrBounded = common.readI64ListAttrBounded;
const readIntegerAttr = common.readIntegerAttr;
const mapKernelBuildError = common.mapKernelBuildError;
const isName = common.isName;

const ShapeKernel = kernelization_model.ShapeKernel;
const LoweredKernel = kernelization_model.BuildingKernel;

pub fn lower(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) common.LoweringError!LoweredKernel {
    if (work.kind != .shape) return error.UnsupportedOperation;
    if (work.ops.len != 1) return error.UnsupportedOperation;
    const kind = kernelForOperation(work.ops[0]) orelse return error.UnsupportedOperation;
    if (kind == .scatter or kind == .scatter_add) return error.UnsupportedOperation;
    const expected_inputs: usize = switch (kind) {
        .iota => 0,
        .broadcast_in_dim, .reshape, .transpose, .slice => 1,
        .pad, .gather => 2,
        .scatter, .scatter_add => unreachable,
        .concatenate => work.ops[0].getNumOperands(),
    };
    const sources = allocator.alloc(usize, expected_inputs) catch return error.OutOfMemory;
    defer allocator.free(sources);
    if (outline.inputCount() == expected_inputs) {
        for (sources, 0..) |*source, ordinal| source.* = ordinal;
    } else {
        if (kind == .gather) return error.UnsupportedOperation;
        for (sources, 0..) |*source, ordinal| {
            const operand = work.ops[0].getOperand(ordinal) orelse return error.InvalidArtifact;
            const slot = buffer_plan.getSlot(operand) orelse return error.UnsupportedOperation;
            source.* = std.mem.indexOfScalar(usize, outline.input_slot_ids, slot.id) orelse
                return error.UnsupportedOperation;
        }
        for (outline.input_slot_ids, 0..) |_, input| {
            if (std.mem.indexOfScalar(usize, sources, input) == null) return error.UnsupportedOperation;
        }
    }
    if (!executableShapeDType(work.dtype)) return error.CapabilityMismatch;

    const output_slot = bufferSlotById(buffer_plan, outline.output_slot_id) orelse
        return error.InvalidArtifact;
    if (output_slot.dtype != work.dtype or output_slot.element_count == null) {
        return error.CapabilityMismatch;
    }

    const input_slots = allocator.alloc(
        bufferization.BufferSlot,
        expected_inputs,
    ) catch return error.OutOfMemory;
    defer allocator.free(input_slots);
    for (sources, 0..) |source, index| {
        const input_slot = bufferSlotById(buffer_plan, outline.input_slot_ids[source]) orelse
            return error.InvalidArtifact;
        input_slots[index] = input_slot.*;
        const indices_input = kind == .gather and index == 1;
        if (indices_input and
            !(input_slot.dtype.isSignedInt() or
                input_slot.dtype.isUnsignedInt())) return error.IndexDTypeUnsupported;
        const expected_dtype = if (indices_input) input_slot.dtype else work.dtype;
        if (input_slot.dtype != expected_dtype or input_slot.element_count == null) {
            return error.CapabilityMismatch;
        }
    }

    switch (kind) {
        .iota => {},
        .reshape, .transpose => if (input_slots[0].element_count.? !=
            output_slot.element_count.?) return error.InvalidArtifact,
        .broadcast_in_dim, .slice => {},
        .pad => {
            if (input_slots[1].dims.len != 0) return error.CapabilityMismatch;
            if (input_slots[1].element_count.? != 1) return error.CapabilityMismatch;
        },
        .concatenate => try validateConcatenateSlots(work.ops[0], input_slots, output_slot.*),
        .gather => try validateGatherSlots(work.ops[0], input_slots, output_slot.*),
        .scatter, .scatter_add => unreachable,
    }

    const entry_name = try generated_name.shape(allocator, kind, work.id);
    errdefer allocator.free(entry_name);

    var abi = switch (kind) {
        .gather => try generated_abi.gather(allocator, work.dtype, input_slots[1].dtype),
        .scatter, .scatter_add => unreachable,
        else => try generated_abi.flat(allocator, work.dtype, outline.inputCount()),
    };
    defer abi.deinit(allocator);

    const inputs = allocator.alloc(
        kernel_root.Value,
        expected_inputs,
    ) catch return error.OutOfMemory;
    defer allocator.free(inputs);

    return generated_builder.withLaunch(
        allocator,
        ir_ctx,
        work.id,
        entry_name,
        abi.params(),
        generated_schedule.flat(),
        .{
            .abi = abi,
            .kind = kind,
            .op = work.ops[0],
            .input_slots = input_slots,
            .output_slot = output_slot.*,
            .inputs = inputs,
            .sources = sources,
        },
        emitShapeBody,
    );
}

pub fn scatterGeometry(
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) common.LoweringError!indexing.Geometry {
    const data = try operandSlot(work, buffer_plan, 0);
    const indices = try operandSlot(work, buffer_plan, 1);
    return indexing.Geometry.init(data.dims, indices.dims, try gatherOptions(work.ops[0]));
}

pub fn lowerStage(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    geometry: indexing.Geometry,
    stage: indexing_body.Stage,
    format: ?gpu_abi.ArtifactFormat,
) common.LoweringError!LoweredKernel {
    const kind = kernelForOperation(work.ops[0]) orelse return error.UnsupportedOperation;
    const data = try operandSlot(work, buffer_plan, 0);
    const indices = try operandSlot(work, buffer_plan, 1);
    const updates = try operandSlot(work, buffer_plan, 2);
    const output = bufferSlotById(buffer_plan, outline.output_slot_id) orelse
        return error.InvalidArtifact;
    const slots = [_]bufferization.BufferSlot{ data.*, indices.*, updates.* };
    for (slots) |slot| if (slot.element_count == null) return error.CapabilityMismatch;
    if (output.element_count == null) return error.CapabilityMismatch;
    try validateScatterSlots(work.ops[0], &slots, output.*);
    if (kind == .scatter_add and data.dtype == .i1) return error.CapabilityMismatch;
    _ = try geometry.spans(data.dtype, indices.dtype);
    try requireWinnerSlot(work, buffer_plan, geometry, kind);
    const binding = indexing_body.stageBinding(geometry, stage);
    const stage_buffers = indexing_body.stageBuffers(stage, data.dtype, indices.dtype);
    const dtypes = stage_buffers.slice();
    var abi = try generated_abi.flatTyped(allocator, dtypes[0], dtypes[1..]);
    defer abi.deinit(allocator);
    const name = std.fmt.allocPrint(allocator, "accy_{s}_{s}_{d}", .{
        @tagName(kind),
        @tagName(stage),
        work.id,
    }) catch return error.OutOfMemory;
    errdefer allocator.free(name);
    const Pipeline = @import("accy_kernel_model").core.pipeline;
    const buffers = allocator.alloc(Pipeline.ValueRef, binding.buffers.len) catch
        return error.OutOfMemory;
    errdefer allocator.free(buffers);
    for (binding.buffers, buffers) |reference, *mapped| mapped.* = switch (reference) {
        .intermediate => |index| .{ .operand = winner_operand + index },
        else => reference,
    };
    const requested = work.ops[0].getAttrAs(
        ir.Attribute.IntegerAttr,
        if (kind == .scatter)
            indexing_body.set_threads_attr_name
        else
            indexing_body.add_threads_attr_name,
    );
    const threads: u32 = if (requested) |value|
        std.math.cast(u32, value.getValue()) orelse return error.InvalidArtifact
    else
        64;
    if (threads == 0) return error.InvalidArtifact;
    var lowered = try generated_builder.withLaunch(
        allocator,
        ir_ctx,
        work.id,
        name,
        abi.params(),
        generated_schedule.flatThreads(threads),
        .{
            .abi = abi,
            .stage = stage,
            .geometry = geometry,
            .dtype = data.dtype,
            .index_dtype = indices.dtype,
            .element_count = binding.element_count,
            .update_access = if (format != null and format.?.usesHostLoopLaunch())
                indexing_body.UpdateAccess.sequential
            else
                indexing_body.UpdateAccess.atomic,
        },
        emitStage,
    );
    lowered.pipeline_binding = .{
        .buffers = buffers,
        .element_count = binding.element_count,
        .output_access = binding.output_access,
    };
    return lowered;
}

const winner_operand: u32 = 3;

fn operandSlot(
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    index: usize,
) common.LoweringError!*const bufferization.BufferSlot {
    const operand = work.ops[0].getOperand(index) orelse return error.InvalidArtifact;
    return buffer_plan.getSlot(operand) orelse error.InvalidArtifact;
}

fn requireWinnerSlot(
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    geometry: indexing.Geometry,
    kind: ShapeKernel,
) common.LoweringError!void {
    const operands = work.ops[0].getNumOperands();
    if (kind != .scatter or geometry.u == 0) {
        if (operands != 3) return error.InvalidArtifact;
        return;
    }
    if (operands != winner_operand + 1) return error.InvalidArtifact;
    try indexing.requireWinnerEncoding(geometry.u);
    const winner = try operandSlot(work, buffer_plan, winner_operand);
    if (winner.dtype != .u32 or winner.element_count != geometry.winnerCount()) {
        return error.InvalidArtifact;
    }
}

const StaticStageLayout = struct {
    geometry: indexing.Geometry,

    pub fn layout(self: StaticStageLayout, k: anytype) !indexing_body.Layout {
        return indexing_body.staticLayout(k, self.geometry);
    }
};

fn emitStage(k: anytype, ctx: anytype) !void {
    const index = try k.index1D("i", ctx.element_count);
    try generated_guard.countIndexDo(k, index, ctx.abi.count(k), ctx, struct {
        fn emit(inner: anytype, element: kernel_root.Index1D, context: anytype) !void {
            var inputs: [indexing_body.max_stage_buffer_count - 1]kernel_root.Value = undefined;
            const stage_buffers = indexing_body.stageBuffers(
                context.stage,
                context.dtype,
                context.index_dtype,
            );
            for (inputs[0 .. stage_buffers.count - 1], 0..) |*input, ordinal| {
                input.* = context.abi.input(inner, ordinal);
            }
            try indexing_body.emitStageElement(
                inner,
                context.stage,
                element.index,
                context.abi.output(inner),
                inputs,
                StaticStageLayout{ .geometry = context.geometry },
                context.dtype,
                context.index_dtype,
                context.update_access,
            );
        }
    }.emit);
}

fn executableShapeDType(dtype: gpu_abi.DType) bool {
    return switch (dtype) {
        .i1, .f32, .f64, .i8, .i16, .i32, .u8, .u16, .u32, .i64, .u64, .f16, .bf16 => true,
    };
}

fn emitShapeBody(logical: anytype, ctx: anytype) !void {
    for (ctx.inputs, ctx.sources) |*input, source| {
        input.* = ctx.abi.input(logical, source);
    }
    const logical_index = try logical.index1D("i", ctx.output_slot.element_count.?);
    try generated_guard.countIndexDo(logical, logical_index, ctx.abi.count(logical), .{
        .kind = ctx.kind,
        .op = ctx.op,
        .input_slots = ctx.input_slots,
        .output_slot = ctx.output_slot,
        .inputs = ctx.inputs,
        .out = ctx.abi.output(logical),
    }, struct {
        fn emit(guarded: anytype, index: kernel_root.Index1D, body_ctx: anytype) !void {
            const value = try shapeKernelOutputValue(
                guarded,
                body_ctx.kind,
                index.index,
                body_ctx.op,
                body_ctx.input_slots,
                body_ctx.output_slot,
                body_ctx.inputs,
            );
            try guarded.storeIndex(value, body_ctx.out, index.index);
        }
    }.emit);
}

fn shapeKernelOutputValue(
    builder: anytype,
    kind: ShapeKernel,
    output_index: kernel_root.Value,
    op: *ir.Operation,
    input_slots: []const bufferization.BufferSlot,
    output_slot: bufferization.BufferSlot,
    inputs: []const kernel_root.Value,
) common.LoweringError!kernel_root.Value {
    return switch (kind) {
        .broadcast_in_dim => {
            const input_index = try elementwise.broadcastInDimSourceIndex(
                builder,
                output_index,
                op,
                &input_slots[0],
            );
            return builder.loadIndex(inputs[0], input_index) catch |err|
                return mapKernelBuildError(err);
        },
        .iota => iotaOutputValue(builder, output_index, op, output_slot),
        .reshape, .transpose, .slice => {
            const input_index = try shapeKernelInputIndex(
                builder,
                kind,
                output_index,
                op,
                input_slots[0],
                output_slot,
            );
            return builder.loadIndex(
                inputs[0],
                input_index,
            ) catch |err| return mapKernelBuildError(
                err,
            );
        },
        .pad => {
            const mapping = try padSourceMapping(
                builder,
                output_index,
                op,
                input_slots[0],
                output_slot,
            );
            const zero = builder.constantIndex(0) catch |err| return mapKernelBuildError(err);
            const safe_input_index = builder.select(
                mapping.in_input,
                mapping.input_index,
                zero,
            ) catch |err| return mapKernelBuildError(err);
            const source_value = builder.loadIndex(
                inputs[0],
                safe_input_index,
            ) catch |err| return mapKernelBuildError(err);
            const padding_value = builder.loadIndex(
                inputs[1],
                zero,
            ) catch |err| return mapKernelBuildError(err);
            return builder.select(
                mapping.in_input,
                source_value,
                padding_value,
            ) catch |err| return mapKernelBuildError(err);
        },
        .concatenate => concatenateOutputValue(
            builder,
            output_index,
            op,
            input_slots,
            output_slot,
            inputs,
        ),
        .gather => {
            const source_index = try gatherSourceIndex(
                builder,
                output_index,
                op,
                input_slots[0],
                input_slots[1],
                inputs[1],
            );
            return builder.loadIndex(
                inputs[0],
                source_index,
            ) catch |err| return mapKernelBuildError(err);
        },
        .scatter, .scatter_add => unreachable,
    };
}

fn gatherOptions(op: *ir.Operation) common.LoweringError!indexing.Options {
    const batch = std.math.cast(u32, try readIntegerAttr(op, "batch_dims")) orelse
        return error.InvalidArtifact;
    return .{ .axis = try readIntegerAttr(op, "axis"), .batch_dims = batch };
}

fn gatherSourceIndex(
    builder: anytype,
    output_index: kernel_root.Value,
    op: *ir.Operation,
    data_slot: bufferization.BufferSlot,
    indices_slot: bufferization.BufferSlot,
    indices_buffer: kernel_root.Value,
) common.LoweringError!kernel_root.Value {
    const geometry = try indexing.Geometry.init(
        data_slot.dims,
        indices_slot.dims,
        try gatherOptions(op),
    );
    try geometry.requireGather();
    const layout = indexing_body.staticLayout(builder, geometry) catch |err|
        return mapKernelBuildError(err);
    return indexing_body.gatherSourceIndex(
        builder,
        output_index,
        indices_buffer,
        indices_slot.dtype,
        layout,
    ) catch |err|
        return mapKernelBuildError(err);
}

fn validateGatherSlots(
    op: *ir.Operation,
    input_slots: []const bufferization.BufferSlot,
    output_slot: bufferization.BufferSlot,
) common.LoweringError!void {
    const data = input_slots[0];
    const indices = input_slots[1];
    const options = try gatherOptions(op);
    const geometry = try indexing.Geometry.init(data.dims, indices.dims, options);
    _ = try geometry.spans(data.dtype, indices.dtype);
    try geometry.requireGather();
    const axis: usize = @intCast(options.axis);
    const batch: usize = options.batch_dims;
    const inserted = indices.dims[batch..];
    if (output_slot.dims.len != data.dims.len - 1 + inserted.len) return error.InvalidArtifact;
    if (!std.mem.eql(i64, output_slot.dims[0..axis], data.dims[0..axis])) {
        return error.InvalidArtifact;
    }
    if (!std.mem.eql(i64, output_slot.dims[axis..][0..inserted.len], inserted)) {
        return error.InvalidArtifact;
    }
    if (!std.mem.eql(i64, output_slot.dims[axis + inserted.len ..], data.dims[axis + 1 ..])) {
        return error.InvalidArtifact;
    }
    if (output_slot.element_count.? != geometry.gathered_count) return error.InvalidArtifact;
}

fn validateScatterSlots(
    op: *ir.Operation,
    inputs: []const bufferization.BufferSlot,
    output: bufferization.BufferSlot,
) common.LoweringError!void {
    const data = inputs[0];
    const indices = inputs[1];
    const updates = inputs[2];
    if (!std.mem.eql(i64, output.dims, data.dims)) return error.InvalidArtifact;
    const options = try gatherOptions(op);
    const geometry = try indexing.Geometry.init(data.dims, indices.dims, options);
    _ = try geometry.spans(data.dtype, indices.dtype);
    const axis: usize = @intCast(options.axis);
    const inserted = indices.dims[options.batch_dims..];
    if (updates.dims.len != data.dims.len - 1 + inserted.len) return error.InvalidArtifact;
    if (!std.mem.eql(i64, updates.dims[0..axis], data.dims[0..axis])) return error.InvalidArtifact;
    if (!std.mem.eql(i64, updates.dims[axis..][0..inserted.len], inserted)) {
        return error.InvalidArtifact;
    }
    if (!std.mem.eql(i64, updates.dims[axis + inserted.len ..], data.dims[axis + 1 ..])) {
        return error.InvalidArtifact;
    }
    if (updates.element_count.? != geometry.gathered_count or
        output.element_count.? != geometry.data_count) return error.InvalidArtifact;
}

fn shapeKernelInputIndex(
    builder: anytype,
    kind: ShapeKernel,
    output_index: kernel_root.Value,
    op: *ir.Operation,
    input_slot: bufferization.BufferSlot,
    output_slot: bufferization.BufferSlot,
) common.LoweringError!kernel_root.Value {
    return switch (kind) {
        .reshape => output_index,
        .transpose => transposeSourceIndex(builder, output_index, op, input_slot, output_slot),
        .slice => sliceSourceIndex(builder, output_index, op, input_slot, output_slot),
        .broadcast_in_dim,
        .iota,
        .pad,
        .concatenate,
        .gather,
        .scatter,
        .scatter_add,
        => unreachable,
    };
}

fn validateConcatenateSlots(
    op: *ir.Operation,
    input_slots: []const bufferization.BufferSlot,
    output_slot: bufferization.BufferSlot,
) common.LoweringError!void {
    if (input_slots.len == 0) return error.UnsupportedOperation;
    if (output_slot.row_major_strides == null) return error.CapabilityMismatch;
    const axis = try axisForOperation(op, "dimension", output_slot.dims.len);
    if (output_slot.dims[axis] <= 0) return error.CapabilityMismatch;

    var axis_total: i64 = 0;
    for (input_slots) |input_slot| {
        if (input_slot.dims.len != output_slot.dims.len) return error.InvalidArtifact;
        if (input_slot.row_major_strides == null) return error.CapabilityMismatch;
        if (input_slot.dims[axis] <= 0) return error.CapabilityMismatch;
        axis_total = std.math.add(
            i64,
            axis_total,
            input_slot.dims[axis],
        ) catch return error.CapabilityMismatch;
        for (input_slot.dims, 0..) |dim, dim_index| {
            if (dim_index == axis) continue;
            if (dim != output_slot.dims[dim_index]) return error.InvalidArtifact;
        }
    }
    if (axis_total != output_slot.dims[axis]) return error.InvalidArtifact;
}

fn iotaOutputValue(
    builder: anytype,
    output_index: kernel_root.Value,
    op: *ir.Operation,
    output_slot: bufferization.BufferSlot,
) common.LoweringError!kernel_root.Value {
    const axis = try axisForOperation(op, "iota_dimension", output_slot.dims.len);
    const coord = try linearCoordinate(builder, output_index, output_slot, axis);
    return builder.cast(coord, output_slot.dtype) catch |err| return mapKernelBuildError(err);
}

fn concatenateOutputValue(
    builder: anytype,
    output_index: kernel_root.Value,
    op: *ir.Operation,
    input_slots: []const bufferization.BufferSlot,
    output_slot: bufferization.BufferSlot,
    inputs: []const kernel_root.Value,
) common.LoweringError!kernel_root.Value {
    if (input_slots.len == 0 or input_slots.len != inputs.len) return error.InvalidArtifact;
    const axis = try axisForOperation(op, "dimension", output_slot.dims.len);
    const axis_coord = try linearCoordinate(builder, output_index, output_slot, axis);
    const zero = builder.constantIndex(0) catch |err| return mapKernelBuildError(err);

    var axis_start: i64 = 0;
    var selected_value: ?kernel_root.Value = null;
    for (input_slots, inputs) |input_slot, input| {
        const axis_end = std.math.add(
            i64,
            axis_start,
            input_slot.dims[axis],
        ) catch return error.CapabilityMismatch;
        const start_value = builder.constantIndex(
            axis_start,
        ) catch |err| return mapKernelBuildError(err);
        const end_value = builder.constantIndex(
            axis_end,
        ) catch |err| return mapKernelBuildError(err);
        const at_or_after_start = builder.compare(
            .ge,
            axis_coord,
            start_value,
        ) catch |err| return mapKernelBuildError(err);
        const before_end = builder.compare(
            .lt,
            axis_coord,
            end_value,
        ) catch |err| return mapKernelBuildError(err);
        const in_segment = builder.and_(
            at_or_after_start,
            before_end,
        ) catch |err| return mapKernelBuildError(err);
        const source_index = try concatenateSourceIndex(
            builder,
            output_index,
            output_slot,
            input_slot,
            axis,
            axis_start,
        );
        const safe_source_index = builder.select(
            in_segment,
            source_index,
            zero,
        ) catch |err| return mapKernelBuildError(err);
        const input_value = builder.loadIndex(
            input,
            safe_source_index,
        ) catch |err| return mapKernelBuildError(err);
        selected_value = if (selected_value) |current|
            builder.select(in_segment, input_value, current) catch |err| return mapKernelBuildError(
                err,
            )
        else
            input_value;
        axis_start = axis_end;
    }
    return selected_value orelse error.InvalidArtifact;
}

fn concatenateSourceIndex(
    builder: anytype,
    output_index: kernel_root.Value,
    output_slot: bufferization.BufferSlot,
    input_slot: bufferization.BufferSlot,
    axis: usize,
    axis_start: i64,
) common.LoweringError!kernel_root.Value {
    const input_strides = input_slot.row_major_strides orelse return error.CapabilityMismatch;
    var source_index = builder.constantIndex(0) catch |err| return mapKernelBuildError(err);
    for (input_slot.dims, 0..) |_, dim_index| {
        var coord = try linearCoordinate(builder, output_index, output_slot, dim_index);
        if (dim_index == axis and axis_start != 0) {
            const start_value = builder.constantIndex(
                axis_start,
            ) catch |err| return mapKernelBuildError(err);
            coord = builder.sub(coord, start_value) catch |err| return mapKernelBuildError(err);
        }
        const stride = std.math.cast(i64, input_strides[dim_index]) orelse
            return error.CapabilityMismatch;
        const term = if (stride == 1) coord else blk: {
            const stride_value = builder.constantIndex(
                stride,
            ) catch |err| return mapKernelBuildError(err);
            break :blk builder.mul(coord, stride_value) catch |err| return mapKernelBuildError(err);
        };
        source_index = builder.add(source_index, term) catch |err| return mapKernelBuildError(err);
    }
    return source_index;
}

fn linearCoordinate(
    builder: anytype,
    linear_index: kernel_root.Value,
    slot: bufferization.BufferSlot,
    dim_index: usize,
) common.LoweringError!kernel_root.Value {
    const strides = slot.row_major_strides orelse return error.CapabilityMismatch;
    if (dim_index >= slot.dims.len or dim_index >= strides.len) return error.InvalidArtifact;
    const dim = slot.dims[dim_index];
    if (dim <= 0) return error.CapabilityMismatch;
    const stride = std.math.cast(i64, strides[dim_index]) orelse return error.CapabilityMismatch;
    const quotient = if (stride == 1) linear_index else blk: {
        const stride_value = builder.constantIndex(
            stride,
        ) catch |err| return mapKernelBuildError(err);
        break :blk builder.div(linear_index, stride_value) catch |err| return mapKernelBuildError(
            err,
        );
    };
    const dim_value = builder.constantIndex(dim) catch |err| return mapKernelBuildError(err);
    const whole_dim_count = builder.div(quotient, dim_value) catch |err| return mapKernelBuildError(
        err,
    );
    const consumed = builder.mul(whole_dim_count, dim_value) catch |err| return mapKernelBuildError(
        err,
    );
    return builder.sub(quotient, consumed) catch |err| return mapKernelBuildError(err);
}

fn axisForOperation(
    op: *ir.Operation,
    attr_name: []const u8,
    rank: usize,
) common.LoweringError!usize {
    if (rank == 0) return error.CapabilityMismatch;
    const axis_value = try readIntegerAttr(op, attr_name);
    if (axis_value < 0) return error.InvalidArtifact;
    const axis = std.math.cast(usize, axis_value) orelse return error.InvalidArtifact;
    if (axis >= rank) return error.InvalidArtifact;
    return axis;
}

const PadSourceMapping = struct {
    in_input: kernel_root.Value,
    input_index: kernel_root.Value,
};

fn padSourceMapping(
    builder: anytype,
    output_index: kernel_root.Value,
    op: *ir.Operation,
    input_slot: bufferization.BufferSlot,
    output_slot: bufferization.BufferSlot,
) common.LoweringError!PadSourceMapping {
    var low_buffer: [i64_attr_list_stack_capacity]i64 = undefined;
    var high_buffer: [i64_attr_list_stack_capacity]i64 = undefined;
    var interior_buffer: [i64_attr_list_stack_capacity]i64 = undefined;
    const edge_low = try readI64ListAttrBounded(
        op,
        "edge_low",
        dialect_mod.AccyDialect.PadOp.dialectAttrName("edge_low"),
        &low_buffer,
    );
    const edge_high = try readI64ListAttrBounded(
        op,
        "edge_high",
        dialect_mod.AccyDialect.PadOp.dialectAttrName("edge_high"),
        &high_buffer,
    );
    const interior = try readI64ListAttrBounded(
        op,
        "interior",
        dialect_mod.AccyDialect.PadOp.dialectAttrName("interior"),
        &interior_buffer,
    );
    if (edge_low.len != input_slot.dims.len or
        edge_high.len != input_slot.dims.len or interior.len != input_slot.dims.len)
    {
        return error.InvalidArtifact;
    }
    if (output_slot.dims.len != input_slot.dims.len) return error.InvalidArtifact;
    const input_strides = input_slot.row_major_strides orelse return error.CapabilityMismatch;
    const output_strides = output_slot.row_major_strides orelse return error.CapabilityMismatch;
    if (input_strides.len != input_slot.dims.len or output_strides.len != output_slot.dims.len) {
        return error.InvalidArtifact;
    }

    var source_index = builder.constantIndex(0) catch |err| return mapKernelBuildError(err);
    var in_input = builder.constantBool(true) catch |err| return mapKernelBuildError(err);
    for (output_slot.dims, 0..) |dim, dim_index| {
        if (dim <= 0 or input_slot.dims[dim_index] <= 0) return error.CapabilityMismatch;
        const low = edge_low[dim_index];
        const high = edge_high[dim_index];
        const gap = interior[dim_index];
        if (gap != 0) return error.CapabilityMismatch;
        const expected_dim = low + input_slot.dims[dim_index] + high;
        if (dim != expected_dim) return error.InvalidArtifact;

        const coord = try linearCoordinate(builder, output_index, output_slot, dim_index);

        const low_value = builder.constantIndex(low) catch |err| return mapKernelBuildError(err);
        const upper_value = builder.constantIndex(low +
            input_slot.dims[dim_index]) catch |err| return mapKernelBuildError(err);
        const at_or_after_low = builder.compare(
            .ge,
            coord,
            low_value,
        ) catch |err| return mapKernelBuildError(err);
        const before_upper = builder.compare(
            .lt,
            coord,
            upper_value,
        ) catch |err| return mapKernelBuildError(err);
        const dim_in_input = builder.and_(
            at_or_after_low,
            before_upper,
        ) catch |err| return mapKernelBuildError(err);
        in_input = builder.and_(in_input, dim_in_input) catch |err| return mapKernelBuildError(err);

        const source_coord = if (low == 0)
            coord
        else
            builder.sub(coord, low_value) catch |err| return mapKernelBuildError(err);
        const input_stride = std.math.cast(i64, input_strides[dim_index]) orelse
            return error.CapabilityMismatch;
        const term = if (input_stride == 1) source_coord else blk: {
            const stride_value = builder.constantIndex(
                input_stride,
            ) catch |err| return mapKernelBuildError(err);
            break :blk builder.mul(
                source_coord,
                stride_value,
            ) catch |err| return mapKernelBuildError(err);
        };
        source_index = builder.add(source_index, term) catch |err| return mapKernelBuildError(err);
    }
    return .{
        .in_input = in_input,
        .input_index = source_index,
    };
}

fn transposeSourceIndex(
    builder: anytype,
    output_index: kernel_root.Value,
    op: *ir.Operation,
    input_slot: bufferization.BufferSlot,
    output_slot: bufferization.BufferSlot,
) common.LoweringError!kernel_root.Value {
    var permutation_buffer: [i64_attr_list_stack_capacity]i64 = undefined;
    const permutation = try readI64ListAttrBounded(
        op,
        "permutation",
        dialect_mod.AccyDialect.TransposeOp.dialectAttrName("permutation"),
        &permutation_buffer,
    );
    if (permutation.len != input_slot.dims.len or permutation.len != output_slot.dims.len) {
        return error.InvalidArtifact;
    }
    try validatePermutation(permutation);
    const input_strides = input_slot.row_major_strides orelse return error.CapabilityMismatch;
    const output_strides = output_slot.row_major_strides orelse return error.CapabilityMismatch;
    if (input_strides.len != input_slot.dims.len or output_strides.len != output_slot.dims.len) {
        return error.InvalidArtifact;
    }

    var source_index = builder.constantIndex(0) catch |err| return mapKernelBuildError(err);
    for (output_slot.dims, 0..) |dim, output_dim| {
        if (dim <= 0) return error.CapabilityMismatch;
        const coord = try linearCoordinate(builder, output_index, output_slot, output_dim);

        const input_dim = std.math.cast(usize, permutation[output_dim]) orelse
            return error.InvalidArtifact;
        if (input_slot.dims[input_dim] != dim) return error.InvalidArtifact;
        const input_stride = std.math.cast(i64, input_strides[input_dim]) orelse
            return error.CapabilityMismatch;
        const term = if (input_stride == 1) coord else blk: {
            const stride_value = builder.constantIndex(
                input_stride,
            ) catch |err| return mapKernelBuildError(err);
            break :blk builder.mul(coord, stride_value) catch |err| return mapKernelBuildError(err);
        };
        source_index = builder.add(source_index, term) catch |err| return mapKernelBuildError(err);
    }
    return source_index;
}

fn validatePermutation(permutation: []const i64) common.LoweringError!void {
    for (permutation, 0..) |dim, index| {
        const dim_index = std.math.cast(usize, dim) orelse return error.InvalidArtifact;
        if (dim_index >= permutation.len) return error.InvalidArtifact;
        for (permutation[0..index]) |previous| {
            const previous_index = std.math.cast(usize, previous) orelse
                return error.InvalidArtifact;
            if (previous_index == dim_index) return error.InvalidArtifact;
        }
    }
}

fn sliceSourceIndex(
    builder: anytype,
    output_index: kernel_root.Value,
    op: *ir.Operation,
    input_slot: bufferization.BufferSlot,
    output_slot: bufferization.BufferSlot,
) common.LoweringError!kernel_root.Value {
    var starts_buffer: [i64_attr_list_stack_capacity]i64 = undefined;
    var limits_buffer: [i64_attr_list_stack_capacity]i64 = undefined;
    var strides_buffer: [i64_attr_list_stack_capacity]i64 = undefined;
    const starts = try readI64ListAttrBounded(
        op,
        "starts",
        dialect_mod.AccyDialect.SliceOp.dialectAttrName("starts"),
        &starts_buffer,
    );
    const limits = try readI64ListAttrBounded(
        op,
        "limits",
        dialect_mod.AccyDialect.SliceOp.dialectAttrName("limits"),
        &limits_buffer,
    );
    const strides = try readI64ListAttrBounded(
        op,
        "strides",
        dialect_mod.AccyDialect.SliceOp.dialectAttrName("strides"),
        &strides_buffer,
    );
    if (starts.len != input_slot.dims.len or
        limits.len != input_slot.dims.len or strides.len != input_slot.dims.len)
    {
        return error.InvalidArtifact;
    }
    if (output_slot.dims.len != input_slot.dims.len) return error.InvalidArtifact;
    const input_strides = input_slot.row_major_strides orelse return error.CapabilityMismatch;
    const output_strides = output_slot.row_major_strides orelse return error.CapabilityMismatch;
    if (input_strides.len != input_slot.dims.len or output_strides.len != output_slot.dims.len) {
        return error.InvalidArtifact;
    }

    var source_index = builder.constantIndex(0) catch |err| return mapKernelBuildError(err);
    for (output_slot.dims, 0..) |dim, dim_index| {
        if (dim <= 0 or input_slot.dims[dim_index] <= 0) return error.CapabilityMismatch;
        const start = starts[dim_index];
        const limit = limits[dim_index];
        const stride = strides[dim_index];
        if (stride <= 0 or start < 0 or limit < start or limit > input_slot.dims[dim_index]) {
            return error.InvalidArtifact;
        }
        const span = limit - start;
        const expected_dim = @divTrunc(span + stride - 1, stride);
        if (dim != expected_dim) return error.InvalidArtifact;

        const coord = try linearCoordinate(builder, output_index, output_slot, dim_index);

        const stepped_coord = if (stride == 1) coord else blk: {
            const stride_value = builder.constantIndex(
                stride,
            ) catch |err| return mapKernelBuildError(err);
            break :blk builder.mul(coord, stride_value) catch |err| return mapKernelBuildError(err);
        };
        const source_coord = if (start == 0) stepped_coord else blk: {
            const start_value = builder.constantIndex(
                start,
            ) catch |err| return mapKernelBuildError(err);
            break :blk builder.add(
                start_value,
                stepped_coord,
            ) catch |err| return mapKernelBuildError(err);
        };
        const input_stride = std.math.cast(i64, input_strides[dim_index]) orelse
            return error.CapabilityMismatch;
        const term = if (input_stride == 1) source_coord else blk: {
            const stride_value = builder.constantIndex(
                input_stride,
            ) catch |err| return mapKernelBuildError(err);
            break :blk builder.mul(
                source_coord,
                stride_value,
            ) catch |err| return mapKernelBuildError(err);
        };
        source_index = builder.add(source_index, term) catch |err| return mapKernelBuildError(err);
    }
    return source_index;
}

pub fn isScatterKernel(kind: ?ShapeKernel) bool {
    return kind == .scatter or kind == .scatter_add;
}

pub fn kernelForOperation(op: *ir.Operation) ?ShapeKernel {
    if (isName(op.name.name, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name)) {
        return .broadcast_in_dim;
    }
    if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.IotaOp.operation_name)) return .iota;
    if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ReshapeOp.operation_name)) {
        return .reshape;
    }
    if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.TransposeOp.operation_name)) {
        return .transpose;
    }
    if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.SliceOp.operation_name)) {
        return .slice;
    }
    if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.PadOp.operation_name)) return .pad;
    if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ConcatenateOp.operation_name)) {
        return .concatenate;
    }
    if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.GatherOp.operation_name)) {
        return .gather;
    }
    if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ScatterOp.operation_name)) {
        return .scatter;
    }
    if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ScatterAddOp.operation_name)) {
        return .scatter_add;
    }
    return null;
}
