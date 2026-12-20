const std = @import("std");
const witness = @import("witness.zig");
const requirements = @import("../requirements.zig");
const alloc_fixed = @import("alloc_fixed");
const choir = @import("choir");
const accy_choir = @import("accy_choir");
const dialect_mod = accy_choir.dialect;

const ir = choir.ir;

pub const ScheduleWorkKind = accy_choir.record.dispatch.ScheduleWorkKind;

pub const Slot = struct {
    id: usize,
    constant: bool,
};

pub const Rules = struct {
    constant_reduce_init: bool = false,
    inline_splats: bool = false,
    constants: bool = false,
    broadcast_constants: bool = false,
    broadcast_source: bool = false,
    packed_rows: bool = false,
    recompute: bool = false,
    iterate: bool = false,
};

pub fn rules(kind: ScheduleWorkKind) Rules {
    return switch (kind) {
        .elementwise_single, .elementwise_fusion => .{
            .inline_splats = true,
            .broadcast_source = true,
            .packed_rows = true,
            .recompute = true,
        },
        .dot_general => .{ .broadcast_source = true },
        .reduction => .{
            .inline_splats = true,
            .constant_reduce_init = true,
            .broadcast_source = true,
            .recompute = true,
        },
        .row_pipeline => .{
            .inline_splats = true,
            .constant_reduce_init = true,
            .constants = true,
            .broadcast_source = true,
            .recompute = true,
        },
        .iterate => .{
            .broadcast_source = true,
            .recompute = true,
            .iterate = true,
        },
        .flash_attention => .{
            .inline_splats = true,
            .constants = true,
            .broadcast_constants = true,
            .broadcast_source = true,
            .recompute = true,
        },
        .shape, .kernel_call, .scan, .control_store => .{},
    };
}

pub const Kernel = struct {
    ops: []const *ir.Operation,
    output: *ir.Value,
    rules: Rules,
    proofs: ?*const requirements.Analysis = null,
};

pub const Mark = packed struct(u64) {
    height: u32,
    recomputed: bool,
    _: u31 = 0,
};

pub const Memo = std.AutoHashMap(*ir.Value, Mark);

pub const Frame = struct {
    value: *ir.Value,
    operand: usize,
    height: u32,
};

pub const Scratch = struct {
    members: *std.AutoHashMap(*ir.Operation, void),
    seen: *std.AutoHashMap(usize, void),
    memo: *Memo,
    stack: []Frame,
    inputs: ?*std.ArrayListUnmanaged(usize) = null,
    roots: ?*std.ArrayListUnmanaged(*ir.Value) = null,
    required: ?*witness.Values = null,
    witness_scratch: ?*witness.Scratch = null,
};

pub fn collect(
    allocator: std.mem.Allocator,
    oracle: anytype,
    kernel: Kernel,
    depth: usize,
    scratch: Scratch,
) anyerror!void {
    std.debug.assert(depth > 0);
    var local_required = witness.Values.init(allocator);
    defer local_required.deinit();
    const required = scratch.required orelse &local_required;
    try witness.collect(allocator, kernel.proofs, kernel.ops, oracle, kernel.rules.iterate, required, scratch.witness_scratch);
    scratch.members.clearRetainingCapacity();
    scratch.seen.clearRetainingCapacity();
    scratch.memo.clearRetainingCapacity();
    for (kernel.ops) |op| try scratch.members.put(op, {});
    var walk = Walk(@TypeOf(oracle)){
        .allocator = allocator,
        .oracle = oracle,
        .depth = depth,
        .packed_rows = kernel.rules.packed_rows,
        .scratch = scratch,
        .required = required,
    };
    for (kernel.ops) |op| {
        for (0..op.getNumOperands()) |operand_index| {
            const operand = op.getOperand(operand_index) orelse continue;
            if (kernel.rules.inline_splats and operandIsInlineSplat(op, operand)) continue;
            if (kernel.rules.constant_reduce_init and
                isConstantReduceInit(oracle, op, operand, operand_index)) continue;
            if (kernel.rules.constants and operandIsConstant(operand)) continue;
            if (kernel.rules.broadcast_constants and operandIsBroadcastOfConstant(operand)) {
                continue;
            }
            if (definingOp(operand)) |def_op| {
                if (scratch.members.contains(def_op)) continue;
            }
            if (required.contains(operand)) {
                if (!kernel.rules.recompute) return error.UnsupportedOperation;
                try walk.recompute(operand);
                continue;
            }
            const source = if (kernel.rules.broadcast_source)
                broadcastSource(operand) orelse operand
            else
                operand;
            const slot_value = if (kernel.rules.packed_rows) readSource(source) else source;
            if (oracle.slot(slot_value)) |slot| {
                try walk.read(slot.id);
                continue;
            }
            if (!kernel.rules.recompute) continue;
            try walk.recompute(operand);
        }
    }

    if (kernel.rules.iterate and kernel.ops.len == 1) {
        const iterate = kernel.ops[0];
        try walk.captures(iterate);
        const output = oracle.slot(kernel.output) orelse return error.MissingOutputSlot;
        var result_index: usize = 0;
        while (iterate.getResult(result_index)) |result| : (result_index += 1) {
            if (result.first_use == null) continue;
            const slot = oracle.slot(result) orelse return error.MissingOutputSlot;
            if (slot.id == output.id) continue;
            try walk.read(slot.id);
        }
    }
}

fn Walk(comptime Oracle: type) type {
    return struct {
        const Self = @This();

        allocator: std.mem.Allocator,
        oracle: Oracle,
        depth: usize,
        packed_rows: bool,
        scratch: Scratch,
        required: *const witness.Values,

        fn read(self: *Self, id: usize) !void {
            const entry = try self.scratch.seen.getOrPut(id);
            if (entry.found_existing) return;
            if (self.scratch.inputs) |inputs| try inputs.append(self.allocator, id);
        }

        fn recompute(self: *Self, root: *ir.Value) !void {
            if (self.scratch.roots) |roots| try roots.append(self.allocator, root);
            const height = try self.measure(root);
            if (height >= self.depth) return error.WorkExhausted;
        }

        fn measure(self: *Self, root: *ir.Value) !u32 {
            if (self.scratch.memo.get(root)) |mark| return mark.height;
            if (try self.terminal(root)) return 0;
            const stack = self.scratch.stack;
            if (stack.len == 0) return error.WorkExhausted;
            stack[0] = .{ .value = root, .operand = 0, .height = 0 };
            var top: usize = 1;
            while (top > 0) {
                const frame = &stack[top - 1];
                const producer = definingOp(frame.value).?;
                if (frame.operand < producer.getNumOperands()) {
                    const operand = producer.getOperand(frame.operand).?;
                    frame.operand += 1;
                    const below: u32 = if (self.scratch.memo.get(operand)) |mark|
                        mark.height
                    else if (try self.terminal(operand))
                        0
                    else {
                        if (top == stack.len) return error.WorkExhausted;
                        stack[top] = .{ .value = operand, .operand = 0, .height = 0 };
                        top += 1;
                        continue;
                    };
                    frame.height = @max(frame.height, try above(below));
                    continue;
                }
                try self.scratch.memo.put(frame.value, .{
                    .height = frame.height,
                    .recomputed = true,
                });
                top -= 1;
                if (top > 0) {
                    const parent = &stack[top - 1];
                    parent.height = @max(parent.height, try above(stack[top].height));
                }
            }
            return self.scratch.memo.get(root).?.height;
        }

        fn terminal(self: *Self, value: *ir.Value) !bool {
            const reached = try self.reach(value);
            if (reached) try self.scratch.memo.put(value, .{ .height = 0, .recomputed = false });
            return reached;
        }

        fn reach(self: *Self, value: *ir.Value) !bool {
            if (self.required.contains(value)) {
                const producer = definingOp(value) orelse return error.UnsupportedOperation;
                return constantOpIsSplat(producer);
            }
            const packed_source = readSource(value);
            if (packed_source != value and (self.packed_rows or self.oracle.slot(value) == null)) {
                const slot = self.oracle.slot(packed_source) orelse return error.UnsupportedOperation;
                try self.read(slot.id);
                return true;
            }
            if (definingOp(value)) |def_op| {
                if (constantOpIsSplat(def_op)) return true;
                if (isName(def_op, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name)) {
                    if (def_op.getNumOperands() != 1) return error.UnsupportedOperation;
                    const source = def_op.getOperand(0).?;
                    if (definingOp(source)) |source_op| {
                        if (constantOpIsSplat(source_op)) return true;
                    }
                    const slot = self.oracle.slot(source) orelse return error.UnsupportedOperation;
                    try self.read(slot.id);
                    return true;
                }
            }
            if (self.oracle.slot(value)) |slot| {
                try self.read(slot.id);
                return true;
            }
            if (definingOp(value) == null) return error.UnsupportedOperation;
            return false;
        }

        fn captures(self: *Self, iterate: *ir.Operation) !void {
            if (iterate.regions.items.len != 1) return;
            const region = &iterate.regions.items[0];
            var block_iter = region.getBlocks();
            while (block_iter.next()) |block| {
                var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
                while (current) |op| : (current = op.next_op) {
                    for (0..op.getNumOperands()) |operand_index| {
                        const operand = op.getOperand(operand_index) orelse continue;
                        if (operandIsInsideRegion(operand, region)) continue;
                        if (operandIsSplatMaterial(operand)) continue;
                        if (broadcastSource(operand)) |source| {
                            if (self.oracle.slot(source)) |slot| {
                                try self.read(slot.id);
                                continue;
                            }
                        }
                        if (self.oracle.slot(operand)) |slot| {
                            try self.read(slot.id);
                            continue;
                        }
                        try self.recompute(operand);
                    }
                }
            }
        }
    };
}

fn above(height: u32) !u32 {
    return std.math.add(u32, height, 1) catch error.WorkOverflow;
}

pub fn definingOp(value: *ir.Value) ?*ir.Operation {
    const def_any = value.getDefiningOp() orelse return null;
    return @ptrCast(@alignCast(def_any));
}

pub fn readSource(value: *ir.Value) *ir.Value {
    const def_op = definingOp(value) orelse return value;
    if (!isName(def_op, dialect_mod.AccyDialect.UnstackOp.operation_name)) return value;
    return def_op.getOperand(0) orelse value;
}

fn broadcastSource(operand: *ir.Value) ?*ir.Value {
    const def_op = definingOp(operand) orelse return null;
    if (!isName(def_op, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name)) return null;
    if (def_op.getNumOperands() != 1) return null;
    return def_op.getOperand(0);
}

fn isConstantReduceInit(
    oracle: anytype,
    op: *ir.Operation,
    operand: *ir.Value,
    operand_index: usize,
) bool {
    if (!isName(op, dialect_mod.AccyDialect.ReduceOp.operation_name)) return false;
    if (operand_index != 1) return false;
    const slot = oracle.slot(operand) orelse return false;
    return slot.constant;
}

fn operandIsConstant(operand: *ir.Value) bool {
    const def_op = definingOp(operand) orelse return false;
    return isName(def_op, dialect_mod.AccyDialect.ConstantOp.operation_name);
}

fn operandIsBroadcastOfConstant(operand: *ir.Value) bool {
    const def_op = definingOp(operand) orelse return false;
    if (!isName(def_op, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name) and
        !isName(def_op, dialect_mod.AccyDialect.BroadcastOp.operation_name))
    {
        return false;
    }
    if (def_op.getNumOperands() != 1) return false;
    return operandIsConstant(def_op.getOperand(0).?);
}

pub fn operandIsInlineSplat(op: *ir.Operation, operand: *ir.Value) bool {
    if (isName(op, dialect_mod.AccyDialect.UnstackOp.operation_name) or
        isName(op, dialect_mod.AccyDialect.ReduceOp.operation_name) or
        isName(op, dialect_mod.AccyDialect.ConcatenateOp.operation_name)) return false;
    return operandIsSplatMaterial(operand);
}

fn operandIsSplatMaterial(operand: *ir.Value) bool {
    const def_op = definingOp(operand) orelse return false;
    if (constantOpIsSplat(def_op)) return true;
    if (!isName(def_op, dialect_mod.AccyDialect.BroadcastOp.operation_name) and
        !isName(def_op, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name))
    {
        return false;
    }
    if (def_op.getNumOperands() != 1) return false;
    const source_op = definingOp(def_op.getOperand(0).?) orelse return false;
    return constantOpIsSplat(source_op);
}

pub fn constantOpIsSplat(op: *ir.Operation) bool {
    if (!isName(op, dialect_mod.AccyDialect.ConstantOp.operation_name)) return false;
    const constant = dialect_mod.AccyDialect.ConstantOp{ .op = op };
    const payload = constant.getPayload() orelse return false;
    const result = op.getResult(0) orelse return false;
    var dtype_arena_buffer: [160]u8 = undefined;
    var dtype_arena = alloc_fixed.FixedBuffer.init(dtype_arena_buffer[0..]);
    const result_type = dialect_mod.decodeTensorType(
        dtype_arena.allocator(),
        result.type,
    ) catch return false;
    return accy_choir.semantics.splatBytes(result_type.dtype, payload) != null;
}

fn operandIsInsideRegion(operand: *ir.Value, region: *const ir.Region) bool {
    if (definingOp(operand)) |def_op| {
        const block = def_op.getBlock() orelse return false;
        return blockInRegion(block, region);
    }
    const owner_any = operand.getOwnerBlock() orelse return false;
    const block: *ir.Block = @ptrCast(@alignCast(owner_any));
    return blockInRegion(block, region);
}

fn blockInRegion(block: *ir.Block, region: *const ir.Region) bool {
    var block_iter = @constCast(region).getBlocks();
    while (block_iter.next()) |candidate| {
        if (candidate == block) return true;
    }
    return false;
}

fn isName(op: *ir.Operation, expected: []const u8) bool {
    return std.mem.eql(u8, op.name.name, expected);
}
