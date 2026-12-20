const std = @import("std");
const choir = @import("choir");
const semantic = @import("accy_choir");
const preparation = @import("../root.zig");
const control = @import("root.zig");
const bufferization = preparation.bufferization;
const outline_model = preparation.kernelization.product;
const iterate_lowering = @import("../kernelization/lowering/root.zig").iterate_lowering;
const target = @import("../target.zig");

const ir = choir.ir;
const work = choir.passes.pass.work;
const dialect = semantic.dialect.AccyDialect;

pub const RowStore = struct {
    value: control.Value,
    destination: control.View,
    frame: control.Frame,
    captured: bool = false,
    final_frames: []const control.Frame = &.{},
    materialization: ?struct { value: control.Value, destination: control.View } = null,

    pub fn fusesWith(self: RowStore, output_slot: usize) bool {
        return !self.captured and self.value == output_slot;
    }
};

pub const Product = struct {
    arena: std.heap.ArenaAllocator,
    tape: control.Tape,
    row_stores: []const RowStore,
    values: []const control.View,
    moving: []const bool,

    pub fn deinit(self: *Product) void {
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn movingBanks(
        self: *const Product,
        node: usize,
        inputs: []const control.Input,
        banks: []bool,
    ) void {
        @memset(banks, true);
        for (self.tape.instructions) |instruction| {
            if (instruction != .launch or instruction.launch.node != node) continue;
            @memset(banks, false);
            for (instruction.launch.buffers) |binding| {
                if (binding.index < banks.len) {
                    banks[binding.index] = viewMoves(binding.view, self.tape, self.moving);
                }
            }
            for (inputs) |input| {
                if (input.bank < banks.len) banks[input.bank] = self.moving[input.value];
            }
            return;
        }
    }
};

fn viewMoves(view: control.View, tape: control.Tape, moving: []const bool) bool {
    if (view.offset.base_bytes != 0 or view.offset.terms.len != 0) return true;
    switch (view.source) {
        .value => |value| return moving[value],
        .carry => |reference| {
            if (reference.role == .next) return false;
            for (tape.instructions) |instruction| {
                if (instruction != .begin or instruction.begin.frame != reference.frame) continue;
                return moving[instruction.begin.carries[reference.index].input_value];
            }
            return true;
        },
    }
}

fn movingValues(allocator: std.mem.Allocator, tape: control.Tape, values: []const control.View) ![]const bool {
    const moving = try allocator.alloc(bool, values.len);
    @memset(moving, false);
    var changed = true;
    while (changed) {
        changed = false;
        for (values, moving) |view, *moves| {
            if (moves.* or !viewMoves(view, tape, moving)) continue;
            moves.* = true;
            changed = true;
        }
        for (tape.instructions) |instruction| {
            if (instruction != .begin) continue;
            for (instruction.begin.carries) |carry| {
                const moves = viewMoves(carry.initial, tape, moving) or
                    if (carry.forwarded) |view| viewMoves(view, tape, moving) else moving[carry.output_value];
                for ([_]control.Value{ carry.input_value, carry.result_value }) |value| {
                    if (!moves or moving[value]) continue;
                    moving[value] = true;
                    changed = true;
                }
            }
        }
    }
    return moving;
}

pub fn pipelineSlot(
    outline: outline_model.KernelOutline,
    item: preparation.schedule.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    reference: @import("accy_kernel_model").core.pipeline.ValueRef,
) !usize {
    return switch (reference) {
        .operand => |index| blk: {
            const operand = item.ops[0].getOperand(index) orelse return error.InvalidArtifact;
            const slot = buffer_plan.getSlot(operand) orelse return error.InvalidArtifact;
            break :blk slot.id;
        },
        .result => |index| if (index == 0) outline.output_slot_id else error.InvalidArtifact,
        .intermediate => error.UnsupportedOperation,
    };
}

pub const Body = struct {
    outline: u32,
    node: u32,
    arguments: []const control.Argument,
    stage_buffers: ?[]const @import("accy_kernel_model").core.pipeline.ValueRef = null,
    stage_slots: []const usize = &.{},
    offsets: []const control.BufferOffset = &.{},
    stores: []const control.Store = &.{},
    extra_buffers: []const control.BufferBinding = &.{},
    scalars: []const control.ScalarBinding = &.{},
};

pub fn bind(
    allocator: std.mem.Allocator,
    source: *const Product,
    bodies: []const Body,
) !control.Tape {
    const Range = struct { start: usize = 0, count: usize = 0 };
    var outline_count: usize = 0;
    for (source.tape.instructions) |instruction| {
        if (instruction == .launch) outline_count += 1;
    }
    const ranges = try allocator.alloc(Range, outline_count);
    @memset(ranges, .{});
    const stores_seen = try allocator.alloc(bool, source.row_stores.len);
    @memset(stores_seen, false);
    for (bodies, 0..) |body, index| {
        if (body.outline >= ranges.len or body.node != index) return error.InvalidControlNode;
        const range = &ranges[body.outline];
        if (range.count == 0) range.start = index else if (range.start + range.count != index)
            return error.SplitControlBodyRun;
        range.count += 1;
    }
    var instructions: std.ArrayListUnmanaged(control.Instruction) = .empty;
    for (source.tape.instructions) |instruction| {
        if (instruction != .launch) {
            try instructions.append(allocator, instruction);
            continue;
        }
        const draft = instruction.launch;
        if (draft.node >= ranges.len) return error.InvalidControlNode;
        const range = ranges[draft.node];
        if (range.count == 0) return error.UnboundControlKernel;
        for (bodies[range.start..][0..range.count]) |body| {
            try instructions.append(allocator, .{ .launch = try bindBody(
                allocator,
                source,
                draft,
                body,
                stores_seen,
            ) });
        }
    }
    for (stores_seen, source.row_stores) |seen, store| {
        const original = store.materialization orelse return error.InvalidControlStore;
        if (!seen and original.destination.footprint_bytes != 0) {
            return error.UnmaterializedControlStore;
        }
    }
    return control.copyInto(allocator, .{ .instructions = instructions.items });
}

fn bindBody(
    allocator: std.mem.Allocator,
    source: *const Product,
    draft: control.Launch,
    body: Body,
    stores_seen: []bool,
) !control.Launch {
    var buffers: std.ArrayListUnmanaged(control.BufferBinding) = .empty;
    var scalars: std.ArrayListUnmanaged(control.ScalarBinding) = .empty;
    if (body.stage_buffers) |stage| {
        for (stage, 0..) |reference, bank| {
            const view = switch (reference) {
                .result => |index| if (index == 0)
                    draft.buffers[0].view
                else
                    return error.InvalidControlInput,
                .operand => blk: {
                    if (bank >= body.stage_slots.len) return error.InvalidControlInput;
                    const slot = body.stage_slots[bank];
                    if (slot >= source.values.len) return error.InvalidControlInput;
                    break :blk source.values[slot];
                },
                .intermediate => return error.InvalidControlInput,
            };
            try buffers.append(allocator, .{
                .index = std.math.cast(u32, bank) orelse return error.InvalidControlInput,
                .view = view,
            });
        }
    } else {
        try buffers.appendSlice(allocator, draft.buffers);
    }
    try buffers.appendSlice(allocator, body.extra_buffers);
    try scalars.appendSlice(allocator, body.scalars);
    for (body.offsets) |offset| {
        try scalars.append(allocator, .{
            .index = offset.scalar_bank,
            .expression = .{ .bound_buffer_byte_offset = offset.buffer_bank },
            .encoding = .checked_u32,
        });
    }
    for (body.stores) |store| {
        if (store.source_store >= source.row_stores.len) return error.InvalidControlStore;
        if (stores_seen[store.source_store]) return error.DuplicateControlStore;
        const obligation = source.row_stores[store.source_store];
        const frames: []const control.Frame = if (store.mode == .fused)
            obligation.final_frames
        else
            &.{};
        if (frames.len != store.final_scalar_banks.len) return error.InvalidControlStore;
        const destination = if (store.mode == .fused)
            obligation.destination
        else
            (obligation.materialization orelse return error.InvalidControlStore).destination;
        try buffers.append(allocator, .{ .index = store.buffer_bank, .view = destination });
        for (frames, store.final_scalar_banks) |frame, bank| {
            try scalars.append(allocator, .{
                .index = bank,
                .expression = .{ .last_iteration = frame },
            });
        }
        stores_seen[store.source_store] = true;
    }
    try validateArguments(allocator, body.arguments, buffers.items, scalars.items);
    return .{ .node = body.node, .buffers = buffers.items, .scalars = scalars.items };
}

fn validateArguments(
    allocator: std.mem.Allocator,
    arguments: []const control.Argument,
    buffers: []const control.BufferBinding,
    scalars: []const control.ScalarBinding,
) !void {
    if (arguments.len != buffers.len + scalars.len) {
        return error.UnboundControlArgument;
    }
    const buffers_seen = try allocator.alloc(bool, buffers.len);
    const scalars_seen = try allocator.alloc(bool, scalars.len);
    @memset(buffers_seen, false);
    @memset(scalars_seen, false);
    for (arguments, 0..) |argument, index| {
        if (argument.argument_index != index) return error.InvalidControlArgument;
        switch (argument.bank) {
            .buffer => |bank| {
                if (bank >= buffers_seen.len or buffers_seen[bank]) {
                    return error.InvalidControlArgument;
                }
                if (argument.dtype == null) return error.InvalidControlArgument;
                buffers_seen[bank] = true;
                var matches: usize = 0;
                for (buffers) |buffer| {
                    if (buffer.index == bank) matches += 1;
                }
                if (matches != 1) return error.UnboundControlArgument;
            },
            .scalar => |bank| {
                if (bank >= scalars_seen.len or scalars_seen[bank]) {
                    return error.InvalidControlArgument;
                }
                scalars_seen[bank] = true;
                var matches: usize = 0;
                for (scalars) |scalar| {
                    if (scalar.index != bank) continue;
                    matches += 1;
                    if (argument.dtype) |declared| {
                        if (scalarType(scalar)) |dtype| {
                            if (dtype != declared) return error.InvalidControlScalarType;
                        }
                    } else if (scalar.encoding != .native or
                        scalar.expression != .runtime_argument)
                    {
                        return error.InvalidControlScalarType;
                    }
                }
                if (matches != 1) return error.UnboundControlArgument;
            },
        }
    }
}

fn scalarType(scalar: control.ScalarBinding) ?@import("gpu_abi").DType {
    if (scalar.encoding != .native) return .u32;
    return switch (scalar.expression) {
        .literal => |literal| switch (literal) {
            .i32 => .i32,
            .u32 => .u32,
            .i64 => .i64,
            .u64 => .u64,
            .f32 => .f32,
            .f64 => .f64,
        },
        .last_iteration => .u32,
        .runtime_argument => null,
        else => .u64,
    };
}

fn registerTestDialects(context: *ir.Context) !void {
    try choir.dialects.registerChoirDialect(context);
    try semantic.dialect.registerAccyDialect(context);
    try choir.backends.gpu.registerTargetDialects(context);
}

const test_configuration = choir.product.operation.Configuration{
    .context = ir.Context.Limits.testing,
    .register = registerTestDialects,
    .registration = .{ .name = "accy-control-test-context", .version = 1 },
    .codec = .{ .operations = 4096, .entities = 16384, .fields = 32768, .depth = 64 },
    .image = .{ .bytes = 1024 * 1024, .entities = 16384, .depth = 64 },
    .roots = 1,
    .gate_scratch = 64 * 1024 * 1024,
    .verify = ir.verify.default_options,
};

fn checkDeferredGeneratedKinds(kernel: semantic.record.kernel.Lowered) !void {
    const allocator = std.testing.allocator;
    const arguments = try allocator.dupe(control.Argument, kernel.control_arguments);
    defer allocator.free(arguments);
    var invalid = kernel;
    invalid.control_arguments = arguments;
    for (arguments, kernel.control_arguments) |*argument, original| {
        argument.dtype = null;
        try std.testing.expectError(
            error.InvalidArtifact,
            preparation.publication.restoreKernel(
                allocator,
                invalid,
                kernel.program.arithmetic,
                test_configuration,
            ),
        );
        argument.* = original;
    }
}

fn checkRestoredMetadata(
    root: *ir.Operation,
    outlines: *const outline_model.KernelOutlinePlanAnalysis,
    generated: *const preparation.kernelization.KernelizationAnalysis,
) !void {
    const allocator = std.testing.allocator;
    const records = semantic.record;
    const bytes = try preparation.capture.kernel(
        allocator,
        root,
        outlines,
        generated,
        test_configuration,
    );
    defer allocator.free(bytes);
    var decoded = try records.codec.decode(allocator, records.kernel.Record, .kernel, bytes);
    var decoded_alive = true;
    defer if (decoded_alive) decoded.deinit();
    const kernels = decoded.value.generated.kernels;
    const Restored = preparation.kernelization.LoweredKernel;
    const restored = try allocator.alloc(Restored, kernels.len);
    defer allocator.free(restored);
    var initialized: usize = 0;
    defer for (restored[0..initialized]) |*kernel| kernel.deinit(allocator);
    const Expected = struct { abi: u64, stores: u64, inputs: u64 };
    const expected = try allocator.alloc(Expected, kernels.len);
    defer allocator.free(expected);
    for (kernels, restored, expected) |kernel, *output, *identity| {
        try checkDeferredGeneratedKinds(kernel);
        output.* = try preparation.publication.restoreKernel(
            allocator,
            kernel,
            kernel.program.arithmetic,
            test_configuration,
        );
        initialized += 1;
        identity.* = .{
            .abi = control.abiFingerprint(kernel.control_arguments, kernel.control_offsets),
            .stores = control.storesFingerprint(kernel.control_stores),
            .inputs = control.inputsFingerprint(kernel.control_inputs),
        };
    }
    decoded.deinit();
    decoded_alive = false;
    @memset(bytes, 0xa5);
    for (restored, expected) |*kernel, identity| {
        var program = try kernel.program.restore(allocator, kernel.entry_name);
        defer program.deinit();
        try program.verify();
        try std.testing.expectEqual(
            identity.abi,
            control.abiFingerprint(kernel.control_arguments, kernel.control_offsets),
        );
        try std.testing.expectEqual(
            identity.stores,
            control.storesFingerprint(kernel.control_stores),
        );
        try std.testing.expectEqual(
            identity.inputs,
            control.inputsFingerprint(kernel.control_inputs),
        );
    }
}

pub const Placement = enum { cost, tape };
pub const placement_attribute_name = "accy.dispatch.placement";

pub fn place(root: *ir.Operation, placement: Placement) !void {
    switch (placement) {
        .cost => _ = root.removeAttr(placement_attribute_name),
        .tape => try root.setAttr(
            placement_attribute_name,
            try root.context.getStringAttr(@tagName(Placement.tape)),
        ),
    }
}

pub fn isControlled(op: *ir.Operation) bool {
    return (isFixedTrip(op) and !isKernelPlaced(op)) or isPredicated(op);
}

pub fn isKernelPlaced(op: *ir.Operation) bool {
    if (!isFixedTrip(op) or isPredicated(op)) return false;
    if (tapeForced(op)) return false;
    return readsOwnElements(op) and iterate_lowering.admits(op);
}

pub const placement_pass_name = "accy-choir-place-control";
pub const placement_pass_description =
    "Place unsupported data-dependent iterates on the host and copy stacked rows and repeated yields";

pub fn placementPass() choir.passes.Pass {
    return .{
        .name = .of(placement_pass_name),
        .description = placement_pass_description,
        .run_fn = runPlacementPass,
        .work_contract = .{
            .identity = .{ .name = placement_pass_name, .version = 4 },
            .estimate = placementWork,
        },
    };
}

const placed_operation_bytes = @sizeOf(ir.Operation) + 2 * @sizeOf(ir.Value) +
    4 * @sizeOf(ir.OpOperand) + 4 * @sizeOf(ir.NamedAttribute) + 256;

fn placementWork(input: work.Input) !work.Bounds {
    const counts = try work.Census.inspect(input.operation);
    const created = try work.add(
        try work.multiply(2, counts.operands),
        try work.multiply(8, counts.operations),
    );
    const listed = try work.arrayListGrowth(*ir.Operation, counts.operations);
    const scratch = try work.multiply(4, try work.multiply(
        try work.add(counts.operands, 1),
        @sizeOf(*ir.Value) + @sizeOf(ir.Type),
    ));
    const bytes = try work.add(listed, scratch);
    return .{
        .work = .{
            .input_bytes = counts.input_bytes,
            .output_bytes = try work.multiply(created, placed_operation_bytes),
            .structural_visits = try work.add(
                try work.multiply(4, try work.add(counts.operations, counts.operands)),
                try work.multiply(target.kernel_input_budget + 1, try work.multiply(
                    counts.values,
                    try work.add(counts.values, counts.operands),
                )),
            ),
            .allocation_capacity = bytes,
        },
        .workspace = bytes,
    };
}

fn runPlacementPass(pass_ctx: *choir.passes.PassContext) choir.passes.PassResult {
    const placed = placeIterates(pass_ctx.allocator, pass_ctx.op) catch |err|
        return pass_ctx.fail(err, null, "placing each data-dependent iterate");
    if (placed == 0) {
        pass_ctx.preserveAllAnalyses();
    } else {
        pass_ctx.markModified();
    }
    return .success;
}

pub fn placeIterates(allocator: std.mem.Allocator, root: *ir.Operation) !usize {
    var found: Unplaced = .{ .allocator = allocator };
    defer found.loops.deinit(allocator);
    _ = try root.walk(.{ .order = .post_order }, &found, Unplaced.visit);
    var placed: usize = 0;
    for (found.loops.items) |op| {
        if (!tapeForced(op) and iterate_lowering.admits(op)) continue;
        try placeOnHost(allocator, op);
        placed += 1;
    }
    return placed + try copyStackedOrRepeatedYields(allocator, root);
}

const Iterates = struct {
    allocator: std.mem.Allocator,
    loops: std.ArrayListUnmanaged(*ir.Operation) = .empty,

    fn visit(self: *Iterates, op: *ir.Operation) !ir.WalkResult {
        if (controlledTail(op) != null) try self.loops.append(self.allocator, op);
        return .advance;
    }
};

fn isRowArgument(value: *ir.Value) bool {
    const owner = value.getOwnerBlock() orelse return false;
    const block: *ir.Block = @ptrCast(@alignCast(owner));
    const op = block.getParentOperation() orelse return false;
    if (controlledTail(op) == null) return false;
    return value.kind.block_argument.arg_number >= (dialect.IterateOp{ .op = op }).carryCount();
}

fn yieldedBefore(tail: *ir.Operation, index: usize, value: *ir.Value) bool {
    for (1..index) |earlier| if (tail.getOperand(earlier).? == value) return true;
    return false;
}

fn copyStackedOrRepeatedYields(allocator: std.mem.Allocator, root: *ir.Operation) !usize {
    var found: Iterates = .{ .allocator = allocator };
    defer found.loops.deinit(allocator);
    _ = try root.walk(.{ .order = .post_order }, &found, Iterates.visit);
    var copied: usize = 0;
    for (found.loops.items) |op| {
        const tail = controlledTail(op).?;
        const body = tail.getBlock().?;
        const carries = (dialect.IterateOp{ .op = op }).carryCount();
        for (1..tail.getNumOperands()) |index| {
            const yielded = tail.getOperand(index).?;
            const stacked_row = index > carries and isRowArgument(yielded);
            if (!stacked_row and !yieldedBefore(tail, index, yielded)) continue;
            const dtype = (try semantic.dialect.tensorTypeView(yielded.type)).dtype;
            const copy = if (dtype == .i1)
                (try dialect.OrOp.create(op.context, ir.Location.getUnknown(), yielded, yielded)).op
            else
                (try dialect.BitcastOp.create(op.context, ir.Location.getUnknown(), yielded, yielded.type, @tagName(dtype))).op;
            try body.insertBefore(copy, tail);
            tail.setOperandValue(index, copy.getResult(0).?);
            copied += 1;
        }
    }
    return copied;
}

const Unplaced = struct {
    allocator: std.mem.Allocator,
    loops: std.ArrayListUnmanaged(*ir.Operation) = .empty,

    fn visit(self: *Unplaced, op: *ir.Operation) !ir.WalkResult {
        if (isUnplaced(op)) try self.loops.append(self.allocator, op);
        return .advance;
    }
};

fn isUnplaced(op: *ir.Operation) bool {
    const tail = controlledTail(op) orelse return false;
    const loop = dialect.IterateOp{ .op = op };
    if ((loop.getMaxIters() orelse return false) == 0) return false;
    if (loop.isHost() or loop.rowsOut() != 0) return false;
    return !semantic.dialect.isTrueSplat(tail.getOperand(0) orelse return false);
}

fn placeOnHost(allocator: std.mem.Allocator, op: *ir.Operation) !void {
    const loop = dialect.IterateOp{ .op = op };
    const tail = controlledTail(op).?;
    const predicate = tail.getOperand(0).?;
    const lanes = try semantic.dialect.decodeTensorType(allocator, predicate.type);
    defer allocator.free(lanes.dims);
    if (lanes.dims.len == 0) return loop.setHost();
    for (0..loop.carryCount()) |index| {
        const carry = try semantic.dialect.decodeTensorType(allocator, op.getOperand(index).?.type);
        defer allocator.free(carry.dims);
        if (!semantic.semantics.carriedPerLane(lanes.dims, carry.dims)) return error.IterateCarryOutlivesItsLane;
    }
    try maskOnHost(allocator, op, lanes.dims);
}

fn maskOnHost(allocator: std.mem.Allocator, op: *ir.Operation, lanes: []const i64) !void {
    const ctx = op.context;
    const loc = ir.Location.getUnknown();
    const loop = dialect.IterateOp{ .op = op };
    const block = op.getBlock().?;
    const body = loop.bodyBlock().?;
    const tail = controlledTail(op).?;
    const count = loop.carryCount();
    const rows = loop.rowsIn();
    const bit = try semantic.dialect.accyTensorType(ctx, .i1, &.{});
    const mask = try semantic.dialect.accyTensorType(ctx, .i1, lanes);
    const leading = try allocator.alloc(i64, lanes.len);
    defer allocator.free(leading);
    for (leading, 0..) |*axis, index| axis.* = @intCast(index);

    const truth = try dialect.ConstantOp.create(ctx, loc, &.{1}, bit);
    try block.insertBefore(truth.op, op);
    const all = try dialect.BroadcastInDimOp.create(ctx, loc, truth.getResult(), mask, &.{}, lanes);
    try block.insertBefore(all.op, op);
    const carries = try allocator.alloc(*ir.Value, count + 1);
    defer allocator.free(carries);
    for (carries[0..count], 0..) |*carry, index| carry.* = op.getOperand(index).?;
    carries[count] = all.getResult();
    const xs = try allocator.alloc(*ir.Value, rows);
    defer allocator.free(xs);
    for (xs, 0..) |*row, index| row.* = op.getOperand(count + index).?;
    const placed = try dialect.IterateOp.create(
        ctx,
        loc,
        carries,
        .{ .xs = xs, .ys = &.{}, .reverse = loop.isReverse() },
        loop.getMaxIters().?,
    );
    try block.insertBefore(placed.op, op);
    try placed.setHost();
    const inner = placed.bodyBlock().?;
    for (0..count) |index| body.getArgument(index).?.replaceAllUsesWith(inner.getArgument(index).?);
    for (0..rows) |index| body.getArgument(count + index).?.replaceAllUsesWith(inner.getArgument(count + 1 + index).?);
    while (body.operations.head) |head| {
        const moving: *ir.Operation = @ptrCast(@alignCast(head));
        if (moving == tail) break;
        try moving.moveToEnd(inner);
    }
    const active = inner.getArgument(count).?;
    const yields = try allocator.alloc(*ir.Value, count + 1);
    defer allocator.free(yields);
    for (yields[0..count], 0..) |*yielded, index| {
        const step = tail.getOperand(1 + index).?;
        const held = inner.getArgument(index).?;
        var selector = active;
        if (!step.type.eql(mask)) {
            const shape = try semantic.dialect.decodeTensorType(allocator, step.type);
            defer allocator.free(shape.dims);
            const spread = try dialect.BroadcastInDimOp.create(ctx, loc, active, try semantic.dialect.accyTensorType(ctx, .i1, shape.dims), leading, shape.dims);
            try inner.addOperation(spread.op);
            selector = spread.getResult();
        }
        const chosen = try dialect.SelectOp.create(ctx, loc, selector, step, held);
        try inner.addOperation(chosen.op);
        yielded.* = chosen.getResult();
    }
    const running = try dialect.AndOp.create(ctx, loc, active, tail.getOperand(0).?);
    try inner.addOperation(running.op);
    yields[count] = running.getResult();
    const never = try dialect.ConstantOp.create(ctx, loc, &.{0}, bit);
    try inner.addOperation(never.op);
    const any = try dialect.ReduceOp.create(ctx, loc, running.getResult(), never.getResult(), bit, "max", leading);
    try inner.addOperation(any.op);
    const yield_op = try dialect.IterateYieldOp.create(ctx, loc, any.getResult(), yields, &.{});
    try inner.addOperation(yield_op.op);
    for (0..count) |index| op.getResult(index).?.replaceAllUsesWith(placed.getResult(index).?);
    op.erase();
    try ir.verifyOperation(placed.op, .{ .recursive = false });
}

fn tapeForced(op: *ir.Operation) bool {
    var root = op;
    while (root.getBlock()) |block| root = block.getParentOperation() orelse break;
    const attribute = root.getAttr(placement_attribute_name) orelse return false;
    const text = attribute.cast(ir.Attribute.StringAttr) orelse return false;
    return std.mem.eql(u8, text.getValue(), @tagName(Placement.tape));
}

const own_element_values = 1024;

pub fn readsOwnElements(op: *ir.Operation) bool {
    const loop = dialect.IterateOp{ .op = op };
    const block = loop.bodyBlock() orelse return false;
    var domain: u64 = 1;
    for (0..loop.carryCount()) |index| {
        const elements = iterate_lowering.elementCountOf(op.getOperand(index) orelse return false) orelse
            return false;
        if (elements == 1) continue;
        if (domain != 1 and elements != domain) return false;
        domain = elements;
    }
    if (domain == 1) return true;
    var varying: [own_element_values]*ir.Value = undefined;
    var count: usize = 0;
    for (block.arguments.items) |argument| {
        if (count == varying.len) return false;
        varying[count] = argument;
        count += 1;
    }
    var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
    while (current) |body_op| : (current = body_op.next_op) {
        if (std.mem.eql(u8, body_op.name.name, dialect.IterateYieldOp.operation_name)) continue;
        const result = body_op.getResult(0) orelse return false;
        const elements = iterate_lowering.elementCountOf(result) orelse return false;
        var reads_varying = false;
        for (body_op.getOperandValues()) |operand| {
            if (std.mem.indexOfScalar(*ir.Value, varying[0..count], operand) == null) continue;
            reads_varying = true;
            const operand_elements = iterate_lowering.elementCountOf(operand) orelse return false;
            if (operand_elements != elements) return false;
        }
        if (!reads_varying) continue;
        if (elements != domain and elements != 1) return false;
        for (0..body_op.getNumResults()) |index| {
            if (count == varying.len) return false;
            varying[count] = body_op.getResult(index).?;
            count += 1;
        }
    }
    return true;
}

pub fn isFixedTrip(op: *ir.Operation) bool {
    const tail = controlledTail(op) orelse return false;
    return semantic.dialect.isTrueSplat(tail.getOperand(0) orelse return false);
}

pub fn isPredicated(op: *ir.Operation) bool {
    _ = controlledTail(op) orelse return false;
    return (dialect.IterateOp{ .op = op }).isHost();
}

fn controlledTail(op: *ir.Operation) ?*ir.Operation {
    if (!std.mem.eql(u8, op.name.name, dialect.IterateOp.operation_name)) return null;
    const loop = dialect.IterateOp{ .op = op };
    const trips = loop.getMaxIters() orelse return null;
    if (trips < 0) return null;
    const block = loop.bodyBlock() orelse return null;
    const tail: *ir.Operation = @ptrCast(@alignCast(block.operations.tail orelse return null));
    if (!std.mem.eql(u8, tail.name.name, dialect.IterateYieldOp.operation_name)) return null;
    return tail;
}

pub fn containsControlled(root: *ir.Operation) !bool {
    var found = false;
    _ = try root.walk(.{ .order = .pre_order }, &found, markControlled);
    return found;
}

pub fn rowStoreCount(root: *ir.Operation) !u64 {
    var counter = RowStoreCount{};
    _ = try root.walk(.{ .order = .pre_order }, &counter, RowStoreCount.visit);
    return counter.count;
}

const RowStoreCount = struct {
    count: u64 = 0,
    fn visit(self: *@This(), op: *ir.Operation) !ir.WalkResult {
        if (isControlled(op)) self.count = try choir.passes.pass.work.add(
            self.count,
            (dialect.IterateOp{ .op = op }).rowsOut(),
        );
        return .advance;
    }
};

const FrameSearch = struct {
    wanted: u32,
    next: u32 = 0,
    result: ?*ir.Operation = null,
    fn visit(self: *@This(), op: *ir.Operation) !ir.WalkResult {
        if (!isControlled(op)) return .advance;
        if (self.next == self.wanted) self.result = op;
        self.next = std.math.add(u32, self.next, 1) catch return error.ControlIdOverflow;
        return .advance;
    }
};

pub fn frameOperation(root: *ir.Operation, frame: control.Frame) !*ir.Operation {
    var state = FrameSearch{ .wanted = frame };
    _ = try root.walk(.{ .order = .pre_order }, &state, @TypeOf(state).visit);
    return state.result orelse error.MissingControlFrame;
}

pub fn storageBound(source: work.Census) !u64 {
    const values = try work.add(source.values, source.operands);
    const operations = try work.add(source.operations, 1);
    const terms = try work.multiply(values, try work.multiply(operations, operations));
    var bytes = try work.multiply(
        terms,
        3 * (@sizeOf(control.RowTerm) + @alignOf(control.RowTerm)),
    );
    bytes = try work.add(bytes, try work.multiply(values, @sizeOf(control.View) +
        @sizeOf(control.Carry) + @sizeOf(control.BufferBinding) + @sizeOf(RowStore)));
    bytes = try work.add(
        bytes,
        try work.arrayListGrowth(control.Instruction, try work.multiply(3, operations)),
    );
    bytes = try work.add(bytes, try work.arrayListGrowth(Active, operations));
    bytes = try work.add(bytes, try work.arrayListGrowth(RowStore, values));
    bytes = try work.add(
        bytes,
        try work.hashMapGrowth(*ir.Operation, outline_model.KernelOutline, operations),
    );
    bytes = try work.add(bytes, try work.hashMapGrowth(*ir.Operation, control.Frame, operations));
    return work.multiply(4, try work.add(bytes, 4096));
}

pub fn build(
    allocator: std.mem.Allocator,
    root: *ir.Operation,
    buffers: *const bufferization.BufferPlanAnalysis,
    kernels: []const outline_model.KernelOutline,
) !Product {
    var arena = std.heap.ArenaAllocator.init(allocator);
    errdefer arena.deinit();
    const owned = arena.allocator();
    const views = try owned.alloc(control.View, buffers.slots.items.len);
    for (buffers.slots.items, 0..) |slot, index| {
        if (slot.id != index) return error.InvalidControlSlot;
        views[index] = .{
            .source = .{ .value = try id(slot.id) },
            .logical_elements = slot.element_count orelse return error.DynamicControlView,
            .footprint_bytes = slot.byte_size orelse return error.DynamicControlView,
        };
    }
    var builder = Builder{ .allocator = owned, .buffers = buffers, .views = views };
    for (kernels, 0..) |kernel, index| {
        if (kernel.id != index) return error.InvalidControlKernel;
        const entry = try builder.kernels.getOrPut(owned, kernel.root);
        if (entry.found_existing) return error.AmbiguousControlKernel;
        entry.value_ptr.* = kernel;
    }
    _ = try root.walk(.{ .order = .pre_order }, &builder, Builder.visit);
    if (builder.active.items.len != 0) return error.UnclosedControlFrame;
    if (builder.launch_count != kernels.len) return error.UnboundControlKernel;
    try builder.resolveStores();
    const tape = control.Tape{ .instructions = try builder.instructions.toOwnedSlice(owned) };
    const row_stores = try builder.row_stores.toOwnedSlice(owned);
    const moving = try movingValues(owned, tape, views);
    return .{
        .arena = arena,
        .tape = tape,
        .row_stores = row_stores,
        .values = views,
        .moving = moving,
    };
}

fn id(value: usize) !u32 {
    return std.math.cast(u32, value) orelse error.ControlIdOverflow;
}

const Active = struct { op: *ir.Operation, frame: control.Frame };

const Builder = struct {
    allocator: std.mem.Allocator,
    buffers: *const bufferization.BufferPlanAnalysis,
    views: []control.View,
    kernels: std.AutoHashMapUnmanaged(*ir.Operation, outline_model.KernelOutline) = .empty,
    frames: std.AutoHashMapUnmanaged(*ir.Operation, control.Frame) = .empty,
    active: std.ArrayListUnmanaged(Active) = .empty,
    instructions: std.ArrayListUnmanaged(control.Instruction) = .empty,
    row_stores: std.ArrayListUnmanaged(RowStore) = .empty,
    next_frame: u32 = 0,
    launch_count: usize = 0,

    fn slot(self: *const Builder, value: *ir.Value) !usize {
        return (self.buffers.getSlot(value) orelse return error.MissingControlSlot).id;
    }

    fn view(self: *const Builder, value: *ir.Value) !control.View {
        return self.views[try self.slot(value)];
    }

    fn visit(self: *Builder, op: *ir.Operation) !ir.WalkResult {
        if (isControlled(op)) {
            if (self.kernels.contains(op)) return error.ControlLoopOutlinedAsKernel;
            try self.begin(.{ .op = op });
            return .advance;
        }
        if (self.kernels.get(op)) |kernel| try self.launch(kernel);
        if (std.mem.eql(u8, op.name.name, dialect.IterateOp.operation_name)) return .skip;
        if (std.mem.eql(u8, op.name.name, dialect.IterateYieldOp.operation_name)) {
            const active = self.active.pop() orelse return error.UnmatchedControlYield;
            if (op.getParentOp() != active.op) return error.UnmatchedControlYield;
            try self.instructions.append(self.allocator, .{ .end = active.frame });
        }
        return .advance;
    }

    fn producedIn(self: *const Builder, loop: dialect.IterateOp, value: *ir.Value) !bool {
        if (value.isBlockArgument()) return false;
        const definer: *ir.Operation = @ptrCast(@alignCast(value.getDefiningOp() orelse return false));
        if (!loop.op.isProperAncestor(definer)) return false;
        const planned = self.buffers.getSlot(value) orelse return error.MissingControlSlot;
        if (planned.role.constant) return false;
        if (try self.namesCarryInput(loop, planned.id)) return false;
        for (self.active.items) |active| {
            if (try self.namesCarryInput(.{ .op = active.op }, planned.id)) return false;
        }
        return true;
    }

    fn namesCarryInput(self: *const Builder, loop: dialect.IterateOp, slot_id: usize) !bool {
        const block = loop.bodyBlock().?;
        for (0..loop.carryCount()) |index| {
            if (try self.slot(block.getArgument(index).?) == slot_id) return true;
        }
        return false;
    }

    fn begin(self: *Builder, loop: dialect.IterateOp) !void {
        const frame = self.next_frame;
        self.next_frame = std.math.add(u32, frame, 1) catch return error.ControlIdOverflow;
        try self.frames.putNoClobber(self.allocator, loop.op, frame);
        const trips = std.math.cast(u64, loop.getMaxIters().?) orelse
            return error.InvalidControlTripCount;
        const block = loop.bodyBlock().?;
        const tail: *ir.Operation = @ptrCast(@alignCast(block.operations.tail.?));
        const carries = try self.allocator.alloc(control.Carry, loop.carryCount());
        for (carries, 0..) |*carry, index| {
            carry.* = .{
                .initial = try self.view(loop.op.getOperand(index).?),
                .input_value = try id(try self.slot(block.getArgument(index).?)),
                .output_value = try id(try self.slot(tail.getOperand(1 + index).?)),
                .result_value = try id(try self.slot(loop.op.getResult(index).?)),
            };
        }
        for (carries, 0..) |carry, index| {
            var current = carry.initial;
            current.source = .{ .carry = .{
                .frame = frame,
                .index = try id(index),
                .role = .current,
            } };
            current.offset = .{};
            self.views[carry.input_value] = current;
        }
        for (0..loop.rowsIn()) |index| {
            const position = loop.carryCount() + index;
            const argument = block.getArgument(position).?;
            const row_slot = self.buffers.getSlot(argument) orelse return error.MissingControlSlot;
            const source = try self.view(loop.op.getOperand(position).?);
            self.views[row_slot.id] = try self.rowView(source, row_slot, frame);
        }
        for (carries, 0..) |*carry, index| {
            const yielded = tail.getOperand(1 + index).?;
            if (!try self.producedIn(loop, yielded)) {
                carry.forwarded = if (isRowArgument(yielded)) self.views[carry.output_value] else carry.directView();
            }
        }
        for (0..loop.rowsOut()) |index| {
            const position = loop.carryCount() + index;
            const value = tail.getOperand(1 + position).?;
            const row_slot = self.buffers.getSlot(value) orelse return error.MissingControlSlot;
            const destination = try self.rowView(
                try self.view(loop.op.getResult(position).?),
                row_slot,
                frame,
            );
            try self.row_stores.append(self.allocator, .{
                .value = try id(row_slot.id),
                .destination = destination,
                .frame = frame,
                .materialization = .{ .value = try id(row_slot.id), .destination = destination },
            });
        }
        try self.active.append(self.allocator, .{ .op = loop.op, .frame = frame });
        const proceed: ?control.Value = if (isPredicated(loop.op))
            try id(try self.slot(tail.getOperand(0).?))
        else
            null;
        try self.instructions.append(self.allocator, .{ .begin = .{
            .frame = frame,
            .trips = trips,
            .reverse = loop.isReverse(),
            .carries = carries,
            .proceed = proceed,
        } });
    }

    fn rowView(
        self: *Builder,
        source: control.View,
        row: *const bufferization.BufferSlot,
        frame: control.Frame,
    ) !control.View {
        const bytes = row.byte_size orelse return error.DynamicControlView;
        const terms = try self.allocator.alloc(control.RowTerm, try std.math.add(
            usize,
            source.offset.terms.len,
            1,
        ));
        @memcpy(terms[0..source.offset.terms.len], source.offset.terms);
        terms[terms.len - 1] = .{ .frame = frame, .stride_bytes = bytes };
        return .{
            .source = source.source,
            .offset = .{ .base_bytes = source.offset.base_bytes, .terms = terms },
            .logical_elements = row.element_count orelse return error.DynamicControlView,
            .footprint_bytes = bytes,
        };
    }

    fn launch(self: *Builder, kernel: outline_model.KernelOutline) !void {
        if (kernel.kind == .control_store) {
            try self.instructions.append(self.allocator, .{ .launch = .{
                .node = try id(kernel.id),
            } });
            self.launch_count += 1;
            return;
        }
        const bindings = try self.allocator.alloc(control.BufferBinding, try std.math.add(
            usize,
            kernel.input_slot_ids.len,
            1,
        ));
        bindings[0] = .{ .index = 0, .view = try self.outputView(kernel.output_slot_id) };
        for (kernel.input_slot_ids, 1..) |slot_id, bank| {
            if (slot_id >= self.views.len) return error.InvalidControlSlot;
            bindings[bank] = .{ .index = try id(bank), .view = self.views[slot_id] };
        }
        try self.instructions.append(self.allocator, .{ .launch = .{
            .node = try id(kernel.id),
            .buffers = bindings,
        } });
        self.launch_count += 1;
    }

    fn outputView(self: *Builder, slot_id: usize) !control.View {
        if (slot_id >= self.views.len) return error.InvalidControlSlot;
        var result = self.views[slot_id];
        var active_index = self.active.items.len;
        while (active_index > 0) {
            active_index -= 1;
            const active = self.active.items[active_index];
            const loop = dialect.IterateOp{ .op = active.op };
            const tail: *ir.Operation = @ptrCast(@alignCast(loop.bodyBlock().?.operations.tail.?));
            for (0..loop.carryCount()) |carry_index| {
                if (try self.slot(tail.getOperand(1 + carry_index).?) != slot_id) continue;
                result.source = .{ .carry = .{
                    .frame = active.frame,
                    .index = try id(carry_index),
                    .role = .next,
                } };
                result.offset = .{};
                return result;
            }
        }
        return result;
    }

    fn localProducer(self: *const Builder, value: *ir.Value, frame: control.Frame) ?*ir.Operation {
        const op: *ir.Operation = @ptrCast(@alignCast(value.getDefiningOp() orelse return null));
        var parent = op.getParentOp();
        while (parent) |ancestor| : (parent = ancestor.getParentOp()) {
            if (self.frames.get(ancestor) == frame) return op;
        }
        return null;
    }

    fn resolveStores(self: *Builder) !void {
        for (self.row_stores.items) |*store| {
            var guards: std.ArrayListUnmanaged(control.Frame) = .empty;
            var remaining = self.next_frame;
            var scope = store.frame;
            while (true) {
                const value = self.buffers.slots.items[store.value].value;
                const op = self.localProducer(value, scope) orelse {
                    store.captured = true;
                    break;
                };
                if (!isControlled(op)) break;
                if (isPredicated(op)) return error.FinalTripIsRuntimeInPredicatedLoop;
                if (remaining == 0) return error.CyclicControlStore;
                remaining -= 1;
                const frame = self.frames.get(op) orelse return error.MissingControlFrame;
                const loop = dialect.IterateOp{ .op = op };
                const tail: *ir.Operation = @ptrCast(
                    @alignCast(loop.bodyBlock().?.operations.tail.?),
                );
                const position = for (op.results.items, 0..) |*result, index| {
                    if (result == value) break index;
                } else return error.InvalidControlResult;
                const source = if (position < loop.carryCount() and loop.getMaxIters() == 0)
                    op.getOperand(position).?
                else
                    tail.getOperand(1 + position).?;
                const source_slot = self.buffers.getSlot(source) orelse
                    return error.MissingControlSlot;
                if (position >= loop.carryCount()) {
                    store.destination = try self.rowView(store.destination, source_slot, frame);
                    scope = frame;
                } else if (loop.getMaxIters() != 0) {
                    try guards.append(self.allocator, frame);
                    scope = frame;
                }
                store.value = try id(source_slot.id);
            }
            store.final_frames = try guards.toOwnedSlice(self.allocator);
        }
    }
};

fn nestedModule(trips: u32, reverse: bool) !*semantic.SemanticModule {
    const allocator = std.testing.allocator;
    var builder = try semantic.SemanticBuilder.init(allocator, .testing);
    errdefer builder.deinit();
    const scalar = try builder.tensor(.f32, &.{});
    const bit = try builder.tensor(.i1, &.{});
    const matrix = try builder.tensor(.f32, &.{ trips, trips });
    const rows = try builder.tensor(.f32, &.{trips});
    var function = try builder.beginFunction(
        "control_source",
        &.{ matrix, scalar },
        &.{ scalar, rows, matrix },
    );
    var outer = try function.beginIterate(&.{function.parameter(1)}, .{
        .xs = &.{function.parameter(0)},
        .ys = &.{ rows, matrix },
        .reverse = reverse,
    }, trips);
    var inner = try outer.inner().beginIterate(&.{outer.carry(0)}, .{
        .xs = &.{outer.row(0)},
        .ys = &.{rows},
        .reverse = reverse,
    }, trips);
    const sum = try inner.inner().add(inner.row(0), inner.carry(0));
    const active = try inner.inner().constant(bit, &.{1});
    try inner.yield_(active, &.{sum}, &.{sum});
    const outer_active = try outer.inner().constant(bit, &.{1});
    try outer.yield_(outer_active, &.{inner.result(0)}, &.{ inner.result(0), inner.result(1) });
    try function.return_(&.{ outer.result(0), outer.result(1), outer.result(2) });
    try function.finish();
    const module = try builder.finish();
    try place(module.choir_module, .tape);
    return module;
}

fn nestedSource(trips: u32, reverse: bool) !Product {
    const allocator = std.testing.allocator;
    const module = try nestedModule(trips, reverse);
    defer module.deinit();
    const ledger = try choir.work.AccountingV1.create(allocator, .{
        .allowance = choir.work.WorkVector.uniform(std.math.maxInt(u64)),
        .workspace = std.math.maxInt(u64),
        .events = 16,
    }, &.{});
    defer ledger.destroy();
    var cache = try choir.passes.AnalysisCache.initAccounted(allocator, null, ledger, .{}, 8);
    defer cache.deinit();
    var context = choir.passes.PassContext.init(
        module.choir_module,
        module.context(),
        allocator,
        &cache,
    );
    defer context.deinit();
    const buffers = try bufferization.getBufferPlanAnalysis(&context, module.choir_module);
    const outlines = try preparation.outlining.getKernelOutlinePlanAnalysis(
        &context,
        module.choir_module,
    );
    const generated = try preparation.kernelization.getKernelizationAnalysis(
        &context,
        module.choir_module,
    );
    try checkRestoredMetadata(module.choir_module, outlines, generated);
    try std.testing.expectEqual(@as(usize, if (trips == 0) 2 else 1), generated.kernels.items.len);
    const kernel = generated.kernels.items[0];
    try std.testing.expectEqual(@as(usize, if (trips == 0) 2 else 3), kernel.control_stores.len);
    try std.testing.expect(kernel.control_arguments.len > 0);
    return checkNestedBindings(module.choir_module, buffers, outlines, generated, trips);
}

fn nestedBodies(
    arena: std.mem.Allocator,
    draft: *const Product,
    buffers: *const bufferization.BufferPlanAnalysis,
    outlines: *const outline_model.KernelOutlinePlanAnalysis,
    generated: *const preparation.kernelization.KernelizationAnalysis,
    trips: u32,
) ![]Body {
    const kernel = generated.kernels.items[0];
    const count_bank = try id(outlines.kernels.items[0].input_slot_ids.len + 1);
    try std.testing.expectEqual(
        @import("gpu_abi").DType.i32,
        kernel.control_arguments[count_bank].dtype,
    );
    const bodies = try arena.alloc(Body, generated.kernels.items.len);
    bodies[0] = .{
        .outline = 0,
        .node = 0,
        .arguments = kernel.control_arguments,
        .offsets = kernel.control_offsets,
        .stores = kernel.control_stores,
        .extra_buffers = try arena.dupe(control.BufferBinding, &.{.{ .index = count_bank, .view = .{
            .source = .{ .value = try id(buffers.slots.items.len) },
            .logical_elements = 1,
            .footprint_bytes = 4,
        } }}),
    };
    if (trips == 0) {
        const copy = generated.kernels.items[1];
        try std.testing.expectEqual(@as(usize, 1), copy.control_stores.len);
        try std.testing.expectEqual(.materialized, copy.control_stores[0].mode);
        bodies[1] = .{
            .outline = 1,
            .node = 1,
            .arguments = copy.control_arguments,
            .offsets = copy.control_offsets,
            .stores = copy.control_stores,
        };
        const inputs = try arena.alloc(control.BufferBinding, copy.control_inputs.len);
        for (copy.control_inputs, inputs) |input, *binding| binding.* = .{
            .index = input.bank,
            .view = draft.values[input.value],
        };
        bodies[1].extra_buffers = inputs;
        try std.testing.expectError(
            error.UnboundControlKernel,
            bind(arena, draft, bodies[0..1]),
        );
    }
    return bodies;
}

fn checkNestedBindings(
    root: *ir.Operation,
    buffers: *const bufferization.BufferPlanAnalysis,
    outlines: *const outline_model.KernelOutlinePlanAnalysis,
    generated: *const preparation.kernelization.KernelizationAnalysis,
    trips: u32,
) !Product {
    const allocator = std.testing.allocator;
    const kernel = generated.kernels.items[0];
    var draft = try build(allocator, root, buffers, outlines.kernels.items);
    var draft_alive = true;
    defer if (draft_alive) draft.deinit();
    var region = std.heap.ArenaAllocator.init(allocator);
    defer region.deinit();
    const bodies = try nestedBodies(
        region.allocator(),
        &draft,
        buffers,
        outlines,
        generated,
        trips,
    );
    {
        try std.testing.expectError(
            error.UnboundControlArgument,
            bind(region.allocator(), &draft, &.{.{
                .outline = 0,
                .node = 0,
                .arguments = kernel.control_arguments,
                .offsets = kernel.control_offsets,
                .stores = kernel.control_stores,
            }}),
        );
        const bound = try bind(region.allocator(), &draft, bodies[0..generated.kernels.items.len]);
        const identity = bound.fingerprint();
        draft.deinit();
        draft_alive = false;
        try std.testing.expectEqual(identity, bound.fingerprint());
        const launch = bound.instructions[2].launch;
        try std.testing.expectEqual(
            @as(usize, kernel.argument_count),
            launch.buffers.len + launch.scalars.len,
        );
    }
    var product = try build(allocator, root, buffers, outlines.kernels.items);
    errdefer product.deinit();
    try std.testing.expectEqual(
        try rowStoreCount(root),
        @as(u64, @intCast(product.row_stores.len)),
    );
    return product;
}

fn forwardedModule(rows: usize) !*semantic.SemanticModule {
    const allocator = std.testing.allocator;
    var builder = try semantic.SemanticBuilder.init(allocator, .testing);
    errdefer builder.deinit();
    const scalar = try builder.tensor(.f32, &.{});
    const bit = try builder.tensor(.i1, &.{});
    const vector = try builder.tensor(.f32, &.{3});
    const types = try allocator.alloc(ir.Type, rows);
    defer allocator.free(types);
    @memset(types, vector);
    var function = try builder.beginFunction("forwarded_rows", &.{scalar}, types);
    var outer = try function.beginIterate(&.{function.parameter(0)}, .{
        .xs = &.{},
        .ys = types,
        .reverse = true,
    }, 3);
    var inner = try outer.inner().beginIterate(&.{outer.carry(0)}, .carries_only, 0);
    const active = try inner.inner().constant(bit, &.{1});
    try inner.yield_(active, &.{inner.carry(0)}, &.{});
    const values = try allocator.alloc(*ir.Value, rows);
    defer allocator.free(values);
    @memset(values, inner.result(0));
    const outer_active = try outer.inner().constant(bit, &.{1});
    try outer.yield_(outer_active, &.{inner.result(0)}, values);
    for (values, 0..) |*value, index| value.* = outer.result(1 + index);
    try function.return_(values);
    try function.finish();
    return builder.finish();
}

fn markControlled(result: *bool, op: *ir.Operation) !ir.WalkResult {
    if (isControlled(op)) result.* = true;
    return .advance;
}

fn sealTestProduct() Product {
    return Product{
        .arena = std.heap.ArenaAllocator.init(std.testing.allocator),
        .tape = .{ .instructions = &.{
            .{ .begin = .{ .frame = 0, .trips = 1 } },
            .{ .launch = .{ .node = 0, .buffers = &.{.{ .index = 0, .view = .{
                .source = .{ .value = 0 },
                .logical_elements = 1,
                .footprint_bytes = 4,
            } }} } },
            .{ .end = 0 },
        } },
        .row_stores = &.{},
        .values = &.{},
        .moving = &.{},
    };
}

const PlacementCase = enum { own, varying_scalar, invariant_scalar, single, wider };

fn placementModule(case: PlacementCase) !*semantic.SemanticModule {
    const allocator = std.testing.allocator;
    var builder = try semantic.SemanticBuilder.init(allocator, .testing);
    errdefer builder.deinit();
    const bit = try builder.tensor(.i1, &.{});
    const scalar = try builder.tensor(.f32, &.{});
    const domain: i64 = if (case == .single) 1 else 8;
    const values = try builder.tensor(.f32, &.{domain});
    const positions = try builder.tensor(.i32, &.{domain});
    const table = try builder.tensor(.f32, &.{40});
    var function = try builder.beginFunction(
        "placement",
        &.{ values, positions, table, scalar },
        &.{values},
    );
    var loop = try function.beginIterate(&.{
        function.parameter(0),
        function.parameter(1),
        function.parameter(3),
    }, .carries_only, 4);
    const body = loop.inner();
    const entry = try body.gather(function.parameter(2), loop.carry(1), values, .{
        .axis = 0,
        .batch_dims = 0,
    });
    var sum = try body.add(loop.carry(0), entry);
    switch (case) {
        .own, .single => {},
        .varying_scalar => sum = try body.add(sum, try body.broadcastInDim(loop.carry(2), values, &.{domain}, &.{})),
        .invariant_scalar => sum = try body.add(sum, try body.broadcastInDim(function.parameter(3), values, &.{domain}, &.{})),
        .wider => {
            const zero = try body.constant(scalar, std.mem.asBytes(&@as(f32, 0)));
            const total = try body.reduce(sum, zero, scalar, "sum", &.{0});
            sum = try body.add(sum, try body.broadcastInDim(total, values, &.{domain}, &.{}));
        },
    }
    const step: [8]i32 = @splat(8);
    const advanced = try body.add(
        loop.carry(1),
        try body.constant(positions, std.mem.sliceAsBytes(step[0..@intCast(domain)])),
    );
    const scaled = try body.add(loop.carry(2), loop.carry(2));
    const active = try body.constant(bit, &.{1});
    try loop.yield_(active, &.{ sum, advanced, scaled }, &.{});
    try function.return_(&.{loop.result(0)});
    try function.finish();
    return builder.finish();
}

fn placementOf(case: PlacementCase, placement: Placement) !struct { own: bool, controlled: bool } {
    const module = try placementModule(case);
    defer module.deinit();
    try place(module.choir_module, placement);
    var found: ?*ir.Operation = null;
    _ = try module.choir_module.walk(.{ .order = .pre_order }, &found, struct {
        fn visit(slot: *?*ir.Operation, op: *ir.Operation) !ir.WalkResult {
            if (std.mem.eql(u8, op.name.name, dialect.IterateOp.operation_name)) slot.* = op;
            return .advance;
        }
    }.visit);
    const loop = found orelse return error.TestExpectedIterate;
    try std.testing.expect(isFixedTrip(loop));
    return .{ .own = readsOwnElements(loop), .controlled = isControlled(loop) };
}

const dependent = @import("../../fixture/root.zig").dependent;

const Placed = struct { placed: usize, host: bool, carries: usize };

fn placedLoop(loop: dependent.Loop, placement: Placement) !Placed {
    const module = try dependent.build(std.testing.allocator, loop);
    defer module.deinit();
    try place(module.choir_module, placement);
    const placed = try placeIterates(std.testing.allocator, module.choir_module);
    try ir.verifyOperation(module.choir_module, ir.verify.default_options);
    var found: ?*ir.Operation = null;
    _ = try module.choir_module.walk(.{ .order = .pre_order }, &found, struct {
        fn visit(slot: *?*ir.Operation, op: *ir.Operation) !ir.WalkResult {
            if (std.mem.eql(u8, op.name.name, dialect.IterateOp.operation_name)) slot.* = op;
            return .advance;
        }
    }.visit);
    const loop_op = dialect.IterateOp{ .op = found orelse return error.TestExpectedIterate };
    try std.testing.expectEqual(loop_op.isHost(), isControlled(loop_op.op));
    return .{ .placed = placed, .host = loop_op.isHost(), .carries = loop_op.carryCount() };
}
