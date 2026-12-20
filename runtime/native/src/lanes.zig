const std = @import("std");
const accy = @import("accy");
const choir = @import("choir");
const gpu = @import("gpu");
const gpu_cpu = @import("gpu_cpu");
const gpu_abi = @import("gpu_abi");
const coremath = @import("coremath");
const conversion = @import("conversion.zig");
const artifact_data = @import("artifact_data.zig");
const numeric_profile = @import("numeric_profile.zig");
const dialect = @import("dialect.zig");
const signature = @import("signature.zig");
const data_owner = @import("data/root.zig");
const closure_owner = @import("closure_plan.zig");
const hoist = @import("hoist.zig");
const weight_owner = @import("weight.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const BuiltinDialect = choir.dialects.BuiltinDialect;
const FuncDialect = choir.dialects.FuncDialect;
const LaneDialect = accy.choir.lane.LaneDialect;
const executable = accy.executable;
const fragment = executable.fragment;

pub const lane_draw_words: u64 = 3;
pub const max_state_slots: usize = 16;

pub const lane_entry_symbol: []const u8 = "lane_entry";

pub const ResidencySpec = struct {
    slot_words: []const u64 = &.{},
    stateful: bool = false,
    step_answer_words: u64 = 0,
};

pub const LaneProgram = struct {
    module: *ir.Operation,
    shape: signature.Signature,
    input_words: u64,
    live_input_words: u64 = 0,
    image_words: u64 = 0,
    answer_words: u64,
    step_answer_words: u64 = 0,
    draw_sites: u32,
    applied: conversion.Options,
    persistent_slot_count: usize = 0,
    persistent_slot_words: [max_state_slots]u64 = @splat(0),
    stateful: bool = false,
};

pub fn holdsTensor(module: *ir.Operation) conversion.Error!bool {
    const body = try signature.programBlock(try signature.programOf(module));
    for (body.arguments.items) |argument| if (keyHoldsTensor(argument)) return true;
    var walk = signature.Walk.init(body);
    while (try walk.next()) |step| switch (step) {
        .visit => |op| {
            if (std.mem.eql(u8, op.name.name, "church.categorical")) return true;
            for (0..op.getNumResults()) |index| if (keyHoldsTensor(op.getResult(index).?)) return true;
            for (0..op.getNumRegions()) |index| {
                const block = op.getRegion(index).?.getEntryBlock() orelse return conversion.Error.MalformedModule;
                for (block.arguments.items) |argument| if (keyHoldsTensor(argument)) return true;
            }
        },
        .leave => {},
    };
    return false;
}

fn keyHoldsTensor(value: *ir.Value) bool {
    const key = signature.keyOf(value) catch return false;
    return signature.holdsHead(key, .tensor);
}

fn laneValueHoldsData(value: *ir.Value) conversion.Error!bool {
    const name = value.type.getDialectTypeName() orelse return conversion.Error.MalformedModule;
    if (!std.mem.eql(u8, name, dialect.type_name)) return conversion.Error.MalformedModule;
    const key = try signature.keyOf(value);
    const allocator = if (value.getDefiningOp()) |raw| @as(*ir.Operation, @ptrCast(@alignCast(raw))).allocator else @as(*ir.Block, @ptrCast(@alignCast(value.getOwnerBlock().?))).allocator;
    const term = try signature.Term.parse(allocator, key);
    defer term.deinit(allocator);
    var found = false;
    var index: usize = 0;
    while (index < term.len) {
        const node = term.nodes[index];
        const text = term.text(key, index);
        if (term.head(index)) |head| switch (head) {
            .arrow => {
                index += node.span;
                continue;
            },
            .data => {
                try data_owner.Declaration.validate(allocator, text, .linear);
                found = true;
                index += node.span;
                continue;
            },
            .product, .sum => {},
            .tensor, .index => {
                const shape = try term.shape(allocator, key, index);
                shape.deinit(allocator);
                index += 2;
                continue;
            },
            .thunk => {
                const effect = term.text(key, term.child(index, 0).?);
                if (!std.mem.eql(u8, effect, "prob") and !std.mem.eql(u8, effect, "sfin")) return conversion.Error.MalformedModule;
                index += 2;
                continue;
            },
            else => return conversion.Error.MalformedModule,
        } else if (term.leaf(index) == null and term.real(index) == null) return conversion.Error.MalformedModule;
        index += 1;
    }
    return found;
}

fn laneOperandVisible(root: *ir.Block, user: *ir.Operation, value: *ir.Value) conversion.Error!void {
    const producer: ?*ir.Operation = if (value.getDefiningOp()) |owner| @ptrCast(@alignCast(owner)) else null;
    const defining = if (producer) |op|
        op.getBlock() orelse return conversion.Error.MalformedModule
    else if (value.getOwnerBlock()) |owner|
        @as(*ir.Block, @ptrCast(@alignCast(owner)))
    else
        return conversion.Error.MalformedModule;
    var current = user;
    while (true) {
        const block = current.getBlock() orelse return conversion.Error.MalformedModule;
        if (block == defining) {
            if (producer) |op| {
                if (op == current or !op.isBeforeInBlock(current)) return conversion.Error.MalformedModule;
            }
            return;
        }
        if (block == root) return conversion.Error.MalformedModule;
        current = block.getParentOperation() orelse return conversion.Error.MalformedModule;
    }
}

fn laneBlockHoldsData(block: *ir.Block) conversion.Error!bool {
    if (block.getNumArguments() > 1) return conversion.Error.MalformedModule;
    const tail: *ir.Operation = @ptrCast(@alignCast(block.getTerminator() orelse return conversion.Error.MalformedModule));
    if (!std.mem.eql(u8, tail.name.name, "church.yield")) return conversion.Error.MalformedModule;
    var found = false;
    for (block.arguments.items) |argument| found = try laneValueHoldsData(argument) or found;
    return found;
}

const DataSite = struct {
    found: bool,
    operation: ?*ir.Operation,
    given: bool,
    policy: ?data_owner.Policy,
};

fn laneGiven(op: *ir.Operation) conversion.Error!bool {
    if (!std.mem.startsWith(u8, op.name.name, "church.data_") and
        !std.mem.eql(u8, op.name.name, dialect.ChurchDialect.ShapeChainOp.operation_name) and
        !std.mem.eql(u8, op.name.name, dialect.ChurchDialect.PositionsOp.operation_name)) return true;
    if (!std.mem.eql(u8, op.name.name, dialect.ChurchDialect.DataChainOp.operation_name)) return false;
    if (op.getNumOperands() != 3) return conversion.Error.MalformedModule;
    return !(try laneValueHoldsData(op.getOperand(1).?)) and !(try laneValueHoldsData(op.getOperand(2).?));
}

const Written = enum { no, builds, folds };

fn laneWritten(op: *ir.Operation, has_policy: bool) conversion.Error!Written {
    switch (weight_owner.parseMnemonic(op.name.name) orelse return .no) {
        .inl, .inr, .pair => return .builds,
        .positions => return if (has_policy) .no else .builds,
        .data_roll => return if (try conversion.isWrittenRoll(op)) .builds else .no,
        .data_fold => {
            const algebra = op.getOperand(0) orelse return conversion.Error.MalformedModule;
            const raw = algebra.getDefiningOp() orelse return .no;
            const defining: *ir.Operation = @ptrCast(@alignCast(raw));
            return if (weight_owner.parseMnemonic(defining.name.name) == .lam) .folds else .no;
        },
        else => return .no,
    }
}

fn laneSourceData(module: *ir.Operation) conversion.Error!DataSite {
    if (!std.mem.eql(u8, module.name.name, "builtin.module") or
        module.getNumRegions() != 1 or module.getNumOperands() != 0 or
        module.getNumResults() != 0) return conversion.Error.MalformedModule;
    const wrapper = module.getRegion(0).?;
    if (!wrapper.hasOneBlock() or wrapper.getEntryBlock().?.getNumArguments() != 0)
        return conversion.Error.MalformedModule;
    const program = try signature.programOf(module);
    ir.verifyRegisteredOperationShape(program) catch return conversion.Error.MalformedModule;
    const root = try signature.programBlock(program);
    const answers = try laneValueHoldsData(program.getResult(0) orelse return conversion.Error.MalformedModule);
    var found = try laneBlockHoldsData(root) or answers;
    var given = !answers;
    const policy = try data_owner.Policy.parse(program);
    var first: ?*ir.Operation = null;
    var walk = signature.Walk.init(root);
    while (try walk.next()) |step| switch (step) {
        .visit => |op| {
            ir.verifyRegisteredOperationShape(op) catch return conversion.Error.MalformedModule;
            ir.verifyRegisteredOperationRequiredAttributes(op) catch return conversion.Error.MalformedModule;
            ir.verifyRegisteredOperationTypeConstraints(op) catch return conversion.Error.MalformedModule;
            if (weight_owner.parseMnemonic(op.name.name) == null) {
                return conversion.Error.MnemonicNotCarried;
            }
            const written = try laneWritten(op, policy != null);
            given = given and try laneGiven(op);
            var here = std.mem.startsWith(u8, op.name.name, "church.data_") and written == .no;
            for (op.getOperandValues()) |value| try laneOperandVisible(root, op, value);
            for (0..op.getNumResults()) |index| {
                here = (written != .builds and try laneValueHoldsData(op.getResult(index).?)) or here;
            }
            for (0..op.getNumRegions()) |index| {
                const region = op.getRegion(index).?;
                if (!region.hasOneBlock()) return conversion.Error.MalformedModule;
                here = try laneBlockHoldsData(region.getEntryBlock().?) or here;
            }
            if (here and first == null) first = op;
            found = here or found;
        },
        .leave => {},
    };
    ir.verifyOperationStructure(module, .{ .check_terminators = true, .check_local_dominance = false }) catch
        return conversion.Error.MalformedModule;
    const yielded: *ir.Operation = @ptrCast(@alignCast(root.getTerminator().?));
    if (!std.mem.eql(u8, try signature.keyOf(program.getResult(0).?), try signature.keyOf(yielded.getOperand(0) orelse return conversion.Error.MalformedModule)))
        return conversion.Error.MalformedModule;
    return .{ .found = found, .operation = first, .given = found and given, .policy = policy };
}

fn firstShapeChain(module: *ir.Operation) conversion.Error!?*ir.Operation {
    var walk = signature.Walk.init(try signature.programBlock(try signature.programOf(module)));
    while (try walk.next()) |step| switch (step) {
        .visit => |op| if (std.mem.eql(u8, op.name.name, dialect.ChurchDialect.ShapeChainOp.operation_name)) return op,
        .leave => {},
    };
    return null;
}

pub const LaneObstacle = struct {
    err: conversion.Error,
    operation: ?*ir.Operation = null,
};

pub fn laneObstacle(module: *ir.Operation) conversion.Error!?LaneObstacle {
    const data_site = try laneSourceData(module);
    if (data_site.found and !data_site.given) return .{ .err = conversion.Error.TensorBesideDeclaredData, .operation = data_site.operation };
    if (try firstShapeChain(module)) |op| return .{ .err = conversion.Error.TensorBesideShapeChain, .operation = op };
    if (try closure_owner.firstUnknown(try signature.programBlock(try signature.programOf(module)))) |op|
        return .{ .err = conversion.Error.TensorBesideClosure, .operation = op };
    if (data_site.given and try givenImage(data_site.policy) == null)
        return .{ .err = conversion.Error.TensorBesideDeclaredData, .operation = data_site.operation };
    return null;
}

fn givenImage(policy: ?data_owner.Policy) conversion.Error!?u64 {
    const declared = policy orelse return null;
    const capacity = declared.input_words orelse declared.words;
    if (capacity == 0) return null;
    return capacity;
}

pub fn laneCompatible(module: *ir.Operation) conversion.Error!bool {
    return try laneObstacle(module) == null;
}

pub fn convertLanes(
    ctx: *ir.Context,
    module: *ir.Operation,
    allocator: std.mem.Allocator,
    options: conversion.Options,
) conversion.Error!LaneProgram {
    const loc = ir.Location.getUnknown();
    const program = try signature.programBlock(try signature.programOf(module));
    const shape = try signature.of(allocator, module);
    errdefer shape.deinit(allocator);
    var applied = options;
    applied.hoist = false;
    if (options.hoist) {
        _ = try hoist.run(module.allocator, program);
        applied.hoist = true;
    }

    const data_site = try laneSourceData(module);
    var image: ?conversion.Image = null;
    if (data_site.given) {
        const capacity = try givenImage(data_site.policy) orelse return conversion.Error.TensorBesideMemory;
        image = .{ .at = shape.arguments.lanes, .capacity = capacity };
    } else {
        if (data_site.found) return conversion.Error.TensorBesideMemory;
    }
    const image_words: u64 = if (image) |held| try signature.total(held.capacity, 1) else 0;
    const input_words = try signature.total(try signature.total(shape.arguments.lanes, image_words), lane_draw_words);
    const input_extent = std.math.cast(i64, input_words) orelse return conversion.Error.ShapeOverflow;
    const answer_words = @max(shape.answer_lanes, 1);
    const answer_extent = std.math.cast(i64, answer_words) orelse return conversion.Error.ShapeOverflow;
    const in_type = accy.choir.accyTensorType(ctx, .u64, &.{input_extent}) catch
        return conversion.Error.OutOfMemory;
    const out_type = accy.choir.accyTensorType(ctx, .u64, &.{answer_extent}) catch
        return conversion.Error.OutOfMemory;
    const status_type = accy.choir.accyTensorType(ctx, .u64, &.{}) catch return conversion.Error.OutOfMemory;
    const converted = BuiltinDialect.ModuleOp.create(ctx, loc) catch return conversion.Error.OutOfMemory;
    errdefer converted.op.erase();
    const function = FuncDialect.FuncOp.create(
        ctx,
        loc,
        lane_entry_symbol,
        &.{in_type},
        &.{ out_type, status_type },
    ) catch return conversion.Error.OutOfMemory;
    converted.getBodyBlock().addOperation(function.op) catch return conversion.Error.OutOfMemory;
    const entry = function.getEntryBlock();
    const input = entry.arguments.items[0];
    const draw_sites = try conversion.lowerLanesBody(
        ctx,
        module.allocator,
        program,
        converted.getBodyBlock(),
        entry,
        shape,
        input,
        image,
        allocator,
        options,
    );
    return .{
        .module = converted.op,
        .shape = shape,
        .input_words = input_words,
        .live_input_words = input_words,
        .image_words = image_words,
        .answer_words = answer_words,
        .step_answer_words = answer_words,
        .draw_sites = draw_sites,
        .applied = applied,
    };
}

pub fn convertLanesStructured(
    ctx: *ir.Context,
    module: *ir.Operation,
    allocator: std.mem.Allocator,
    options: conversion.Options,
    residency: ResidencySpec,
) conversion.Error!LaneProgram {
    var program = try convertLanes(ctx, module, allocator, options);
    errdefer {
        program.module.erase();
        program.shape.deinit(allocator);
    }
    if (residency.slot_words.len == 0 and !residency.stateful) return program;
    if (residency.slot_words.len > max_state_slots) return conversion.Error.TensorBesideMemory;
    try rewriteLaneResidency(ctx, allocator, &program, residency);
    return program;
}

const CoordInterval = struct {
    min: u64,
    max: ?u64,
};

const InputSegment = struct {
    start: u64,
    width: u64,
    param: *ir.Value,
};

fn tensorWordCount(allocator: std.mem.Allocator, typ: ir.Type) conversion.Error!u64 {
    if (accy.choir.dialect.tensorDType(typ)) |_| {
        const decoded = accy.choir.dialect.decodeTensorType(allocator, typ) catch return conversion.Error.MalformedModule;
        defer allocator.free(decoded.dims);
        var count: u64 = 1;
        for (decoded.dims) |dim| {
            if (dim < 0) return conversion.Error.MalformedModule;
            count = std.math.mul(u64, count, @intCast(dim)) catch return conversion.Error.ShapeOverflow;
        }
        return count;
    } else |_| return 1;
}

fn isRank1U64Tensor(allocator: std.mem.Allocator, typ: ir.Type, expected_len: u64) bool {
    const dtype = accy.choir.dialect.tensorDType(typ) catch return false;
    if (dtype != .u64) return false;
    const decoded = accy.choir.dialect.decodeTensorType(allocator, typ) catch return false;
    defer allocator.free(decoded.dims);
    return decoded.dims.len == 1 and decoded.dims[0] >= 0 and @as(u64, @intCast(decoded.dims[0])) == expected_len;
}

fn isScalarType(allocator: std.mem.Allocator, typ: ir.Type) bool {
    if (accy.choir.dialect.tensorDType(typ)) |_| {
        const decoded = accy.choir.dialect.decodeTensorType(allocator, typ) catch return false;
        defer allocator.free(decoded.dims);
        return decoded.dims.len == 0;
    } else |_| return true;
}

fn coordInterval(allocator: std.mem.Allocator, value: *ir.Value, depth: usize) CoordInterval {
    if (depth > 64) return .{ .min = 0, .max = null };
    if (value.getDefiningOp()) |raw| {
        const op: *ir.Operation = @ptrCast(@alignCast(raw));
        if (std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) {
            const c = (ArithDialect.ConstantOp{ .op = op }).getIntValue() orelse return .{ .min = 0, .max = null };
            if (c < 0) return .{ .min = 0, .max = null };
            const u: u64 = @intCast(c);
            return .{ .min = u, .max = u };
        }
        if (std.mem.eql(u8, op.name.name, ArithDialect.AddOp.operation_name)) {
            const lhs = coordInterval(allocator, op.getOperand(0) orelse return .{ .min = 0, .max = null }, depth + 1);
            const rhs = coordInterval(allocator, op.getOperand(1) orelse return .{ .min = 0, .max = null }, depth + 1);
            const min = std.math.add(u64, lhs.min, rhs.min) catch return .{ .min = 0, .max = null };
            const max = if (lhs.max) |lm| if (rhs.max) |rm| std.math.add(u64, lm, rm) catch null else null else null;
            return .{ .min = min, .max = max };
        }
        if (std.mem.eql(u8, op.name.name, ArithDialect.MulOp.operation_name)) {
            const lhs = coordInterval(allocator, op.getOperand(0) orelse return .{ .min = 0, .max = null }, depth + 1);
            const rhs = coordInterval(allocator, op.getOperand(1) orelse return .{ .min = 0, .max = null }, depth + 1);
            const min = std.math.mul(u64, lhs.min, rhs.min) catch return .{ .min = 0, .max = null };
            const max = if (lhs.max) |lm| if (rhs.max) |rm| std.math.mul(u64, lm, rm) catch null else null else null;
            return .{ .min = min, .max = max };
        }
        return .{ .min = 0, .max = null };
    }
    if (value.getOwnerBlock()) |raw_block| {
        const block: *ir.Block = @ptrCast(@alignCast(raw_block));
        const parent = block.getParentOperation() orelse return .{ .min = 0, .max = null };
        if (std.mem.eql(u8, parent.name.name, LaneDialect.MapOp.operation_name)) {
            const first = parent.getResult(0) orelse return .{ .min = 0, .max = null };
            const decoded = accy.choir.dialect.decodeTensorType(allocator, first.type) catch return .{ .min = 0, .max = null };
            defer allocator.free(decoded.dims);
            for (block.arguments.items, 0..) |arg, axis| {
                if (arg == value and axis < decoded.dims.len and decoded.dims[axis] > 0) {
                    return .{ .min = 0, .max = @intCast(decoded.dims[axis] - 1) };
                }
            }
        }
    }
    return .{ .min = 0, .max = null };
}

fn constAddendBudget(value: *ir.Value, depth: usize) u64 {
    if (depth > 64) return 0;
    const raw = value.getDefiningOp() orelse return 0;
    const op: *ir.Operation = @ptrCast(@alignCast(raw));
    if (std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) {
        const c = (ArithDialect.ConstantOp{ .op = op }).getIntValue() orelse return 0;
        return if (c >= 0) @intCast(c) else 0;
    }
    if (std.mem.eql(u8, op.name.name, ArithDialect.AddOp.operation_name)) {
        const lhs = op.getOperand(0) orelse return 0;
        const rhs = op.getOperand(1) orelse return 0;
        return constAddendBudget(lhs, depth + 1) +| constAddendBudget(rhs, depth + 1);
    }
    return 0;
}

fn isZeroIntConstant(value: *ir.Value) bool {
    const raw = value.getDefiningOp() orelse return false;
    const op: *ir.Operation = @ptrCast(@alignCast(raw));
    if (!std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) return false;
    return (ArithDialect.ConstantOp{ .op = op }).getIntValue() == 0;
}

fn insertIntConstantBefore(
    ctx: *ir.Context,
    block: *ir.Block,
    before_op: *ir.Operation,
    typ: ir.Type,
    value: u64,
) conversion.Error!*ir.Value {
    const signed = std.math.cast(i64, value) orelse return conversion.Error.ShapeOverflow;
    const c_op = ArithDialect.ConstantOp.createInt(ctx, ir.Location.getUnknown(), typ, signed) catch
        return conversion.Error.OutOfMemory;
    block.insertBefore(c_op.op, before_op) catch return conversion.Error.OutOfMemory;
    return c_op.op.getResult(0) orelse conversion.Error.MalformedModule;
}

fn subtractFromAddTree(
    ctx: *ir.Context,
    block: *ir.Block,
    before_op: *ir.Operation,
    value: *ir.Value,
    delta: u64,
    depth: usize,
) conversion.Error!*ir.Value {
    if (delta == 0) return value;
    if (depth > 64) return conversion.Error.TensorBesideMemory;
    const raw = value.getDefiningOp() orelse return conversion.Error.TensorBesideMemory;
    const op: *ir.Operation = @ptrCast(@alignCast(raw));
    if (std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) {
        const c = (ArithDialect.ConstantOp{ .op = op }).getIntValue() orelse return conversion.Error.TensorBesideMemory;
        if (c < 0) return conversion.Error.TensorBesideMemory;
        const u: u64 = @intCast(c);
        if (u < delta) return conversion.Error.TensorBesideMemory;
        return insertIntConstantBefore(ctx, block, before_op, value.type, u - delta);
    }
    if (std.mem.eql(u8, op.name.name, ArithDialect.AddOp.operation_name)) {
        const lhs = op.getOperand(0) orelse return conversion.Error.MalformedModule;
        const rhs = op.getOperand(1) orelse return conversion.Error.MalformedModule;
        const left_budget = constAddendBudget(lhs, depth + 1);
        const take_left = @min(delta, left_budget);
        const take_right = delta - take_left;
        const new_lhs = try subtractFromAddTree(ctx, block, before_op, lhs, take_left, depth + 1);
        const new_rhs = try subtractFromAddTree(ctx, block, before_op, rhs, take_right, depth + 1);
        if (isZeroIntConstant(new_lhs)) return new_rhs;
        if (isZeroIntConstant(new_rhs)) return new_lhs;
        const add_op = ArithDialect.AddOp.create(ctx, ir.Location.getUnknown(), new_lhs, new_rhs) catch
            return conversion.Error.OutOfMemory;
        block.insertBefore(add_op.op, before_op) catch return conversion.Error.OutOfMemory;
        return add_op.op.getResult(0) orelse conversion.Error.MalformedModule;
    }
    return conversion.Error.TensorBesideMemory;
}

fn shiftIndexDown(
    ctx: *ir.Context,
    block: *ir.Block,
    before_op: *ir.Operation,
    coord: *ir.Value,
    delta: u64,
) conversion.Error!*ir.Value {
    if (delta == 0) return coord;
    if (constAddendBudget(coord, 0) >= delta) {
        return subtractFromAddTree(ctx, block, before_op, coord, delta, 0);
    }
    const c_delta = try insertIntConstantBefore(ctx, block, before_op, coord.type, delta);
    const sub_op = ArithDialect.SubOp.create(ctx, ir.Location.getUnknown(), coord, c_delta) catch
        return conversion.Error.OutOfMemory;
    block.insertBefore(sub_op.op, before_op) catch return conversion.Error.OutOfMemory;
    return sub_op.op.getResult(0) orelse conversion.Error.MalformedModule;
}

fn rewriteBlockReads(
    ctx: *ir.Context,
    allocator: std.mem.Allocator,
    block: *ir.Block,
    old_input: *ir.Value,
    live_param: *ir.Value,
    total_persistent_words: u64,
    segments: []const InputSegment,
) conversion.Error!void {
    var cur = block.operations.head;
    while (cur) |raw| {
        const op: *ir.Operation = @ptrCast(@alignCast(raw));
        cur = op.next_op;
        var references_input = false;
        for (op.getOperandValues()) |operand| {
            if (operand == old_input) {
                references_input = true;
                break;
            }
        }
        if (references_input) {
            if (!std.mem.eql(u8, op.name.name, LaneDialect.ReadOp.operation_name) or
                op.getNumOperands() != 2 or
                op.getOperand(0) != old_input)
            {
                return conversion.Error.TensorBesideMemory;
            }
            const coord = op.getOperand(1) orelse return conversion.Error.MalformedModule;
            const interval = coordInterval(allocator, coord, 0);
            var chosen_param: ?*ir.Value = null;
            var chosen_delta: u64 = 0;
            if (interval.min >= total_persistent_words) {
                chosen_param = live_param;
                chosen_delta = total_persistent_words;
            } else if (interval.max) |max_val| {
                for (segments) |seg| {
                    if (interval.min >= seg.start and max_val < seg.start + seg.width) {
                        chosen_param = seg.param;
                        chosen_delta = seg.start;
                        break;
                    }
                }
            }
            const target_param = chosen_param orelse return conversion.Error.TensorBesideMemory;
            const shifted = try shiftIndexDown(ctx, block, op, coord, chosen_delta);
            op.setOperandValue(0, target_param);
            op.setOperandValue(1, shifted);
        }
        for (op.regions.items) |*region| {
            var blocks = region.getBlocks();
            while (blocks.next()) |nested| {
                try rewriteBlockReads(ctx, allocator, nested, old_input, live_param, total_persistent_words, segments);
            }
        }
    }
}

fn extractWordSlice(
    ctx: *ir.Context,
    allocator: std.mem.Allocator,
    block: *ir.Block,
    before_op: *ir.Operation,
    value: *ir.Value,
    start: u64,
    len: u64,
) conversion.Error!*ir.Value {
    const loc = ir.Location.getUnknown();
    const total = try tensorWordCount(allocator, value.type);
    if (start > total or len > total - start) return conversion.Error.MalformedModule;
    const out_extent = std.math.cast(i64, len) orelse return conversion.Error.ShapeOverflow;
    const out_type = accy.choir.accyTensorType(ctx, .u64, &.{out_extent}) catch return conversion.Error.OutOfMemory;
    if (start == 0 and len == total) {
        if (isRank1U64Tensor(allocator, value.type, len)) return value;
        const wrapped = LaneDialect.WordsOp.create(ctx, loc, &.{value}, out_type) catch
            return conversion.Error.OutOfMemory;
        block.insertBefore(wrapped.op, before_op) catch return conversion.Error.OutOfMemory;
        return wrapped.op.getResult(0) orelse conversion.Error.MalformedModule;
    }
    if (value.getDefiningOp()) |raw| {
        const op: *ir.Operation = @ptrCast(@alignCast(raw));
        if (std.mem.eql(u8, op.name.name, LaneDialect.WordsOp.operation_name)) {
            const count = op.getNumOperands();
            var pieces: std.ArrayListUnmanaged(*ir.Value) = .empty;
            defer pieces.deinit(allocator);
            var cursor: u64 = 0;
            for (0..count) |idx| {
                const piece = op.getOperand(idx) orelse return conversion.Error.MalformedModule;
                const w = try tensorWordCount(allocator, piece.type);
                const piece_end = cursor + w;
                const req_end = start + len;
                if (piece_end > start and cursor < req_end) {
                    const ov_start = @max(start, cursor);
                    const ov_end = @min(req_end, piece_end);
                    const extracted = try extractWordSlice(
                        ctx,
                        allocator,
                        block,
                        before_op,
                        piece,
                        ov_start - cursor,
                        ov_end - ov_start,
                    );
                    pieces.append(allocator, extracted) catch return conversion.Error.OutOfMemory;
                }
                cursor = piece_end;
            }
            if (pieces.items.len == 0) return conversion.Error.MalformedModule;
            if (pieces.items.len == 1) {
                if (isRank1U64Tensor(allocator, pieces.items[0].type, len)) return pieces.items[0];
                const wrapped = LaneDialect.WordsOp.create(ctx, loc, pieces.items, out_type) catch
                    return conversion.Error.OutOfMemory;
                block.insertBefore(wrapped.op, before_op) catch return conversion.Error.OutOfMemory;
                return wrapped.op.getResult(0) orelse conversion.Error.MalformedModule;
            }
            const joined = LaneDialect.WordsOp.create(ctx, loc, pieces.items, out_type) catch
                return conversion.Error.OutOfMemory;
            block.insertBefore(joined.op, before_op) catch return conversion.Error.OutOfMemory;
            return joined.op.getResult(0) orelse conversion.Error.MalformedModule;
        }
        if (std.mem.eql(u8, op.name.name, ArithDialect.SelectOp.operation_name) and
            isScalarType(allocator, (op.getOperand(0) orelse return conversion.Error.MalformedModule).type))
        {
            const cond = op.getOperand(0) orelse return conversion.Error.MalformedModule;
            const t_val = op.getOperand(1) orelse return conversion.Error.MalformedModule;
            const f_val = op.getOperand(2) orelse return conversion.Error.MalformedModule;
            const t_slice = try extractWordSlice(ctx, allocator, block, before_op, t_val, start, len);
            const f_slice = blk: {
                if (f_val.getDefiningOp()) |f_raw| {
                    const f_op: *ir.Operation = @ptrCast(@alignCast(f_raw));
                    if (std.mem.eql(u8, f_op.name.name, LaneDialect.SplatOp.operation_name)) {
                        const scalar = f_op.getOperand(0) orelse return conversion.Error.MalformedModule;
                        const splat = LaneDialect.SplatOp.create(ctx, loc, scalar, out_type) catch
                            return conversion.Error.OutOfMemory;
                        block.insertBefore(splat.op, before_op) catch return conversion.Error.OutOfMemory;
                        break :blk splat.op.getResult(0) orelse return conversion.Error.MalformedModule;
                    }
                }
                break :blk try extractWordSlice(ctx, allocator, block, before_op, f_val, start, len);
            };
            const sel = ArithDialect.SelectOp.create(ctx, loc, cond, t_slice, f_slice) catch
                return conversion.Error.OutOfMemory;
            block.insertBefore(sel.op, before_op) catch return conversion.Error.OutOfMemory;
            return sel.op.getResult(0) orelse conversion.Error.MalformedModule;
        }
        if (std.mem.eql(u8, op.name.name, LaneDialect.SplatOp.operation_name)) {
            const scalar = op.getOperand(0) orelse return conversion.Error.MalformedModule;
            const splat = LaneDialect.SplatOp.create(ctx, loc, scalar, out_type) catch
                return conversion.Error.OutOfMemory;
            block.insertBefore(splat.op, before_op) catch return conversion.Error.OutOfMemory;
            return splat.op.getResult(0) orelse conversion.Error.MalformedModule;
        }
    }
    const flat_src = if (isRank1U64Tensor(allocator, value.type, total)) value else blk: {
        const flat_extent = std.math.cast(i64, total) orelse return conversion.Error.ShapeOverflow;
        const flat_type = accy.choir.accyTensorType(ctx, .u64, &.{flat_extent}) catch return conversion.Error.OutOfMemory;
        const wrapped = LaneDialect.WordsOp.create(ctx, loc, &.{value}, flat_type) catch
            return conversion.Error.OutOfMemory;
        block.insertBefore(wrapped.op, before_op) catch return conversion.Error.OutOfMemory;
        break :blk wrapped.op.getResult(0) orelse return conversion.Error.MalformedModule;
    };
    const u64_type = ArithDialect.getScalarType(ctx, .u64) catch return conversion.Error.OutOfMemory;
    const map = LaneDialect.MapOp.create(ctx, loc, 1, u64_type, &.{out_type}) catch
        return conversion.Error.OutOfMemory;
    block.insertBefore(map.op, before_op) catch return conversion.Error.OutOfMemory;
    const body = map.getBody();
    const coord = body.arguments.items[0];
    const read_idx = if (start == 0) coord else blk: {
        const signed = std.math.cast(i64, start) orelse return conversion.Error.ShapeOverflow;
        const c_start = ArithDialect.ConstantOp.createInt(ctx, loc, u64_type, signed) catch
            return conversion.Error.OutOfMemory;
        body.addOperation(c_start.op) catch return conversion.Error.OutOfMemory;
        const add = ArithDialect.AddOp.create(ctx, loc, coord, c_start.op.getResult(0).?) catch
            return conversion.Error.OutOfMemory;
        body.addOperation(add.op) catch return conversion.Error.OutOfMemory;
        break :blk add.op.getResult(0).?;
    };
    const rd = LaneDialect.ReadOp.create(ctx, loc, flat_src, &.{read_idx}, u64_type) catch
        return conversion.Error.OutOfMemory;
    body.addOperation(rd.op) catch return conversion.Error.OutOfMemory;
    const yield = LaneDialect.YieldOp.create(ctx, loc, &.{rd.op.getResult(0).?}) catch
        return conversion.Error.OutOfMemory;
    body.addOperation(yield.op) catch return conversion.Error.OutOfMemory;
    return map.op.getResult(0) orelse conversion.Error.MalformedModule;
}

fn eraseDeadAnswerWrappers(block: *ir.Block) void {
    var progress = true;
    while (progress) {
        progress = false;
        var cur = block.operations.tail;
        while (cur) |raw| {
            const op: *ir.Operation = @ptrCast(@alignCast(raw));
            cur = op.prev_op;
            if (!op.hasNoUses()) continue;
            if (std.mem.eql(u8, op.name.name, LaneDialect.WordsOp.operation_name) or
                std.mem.eql(u8, op.name.name, ArithDialect.SelectOp.operation_name) or
                std.mem.eql(u8, op.name.name, LaneDialect.SplatOp.operation_name))
            {
                op.erase();
                progress = true;
            }
        }
    }
}

fn rewriteLaneResidency(
    ctx: *ir.Context,
    allocator: std.mem.Allocator,
    program: *LaneProgram,
    residency: ResidencySpec,
) conversion.Error!void {
    var total_persistent_words: u64 = 0;
    var non_zero_count: usize = 0;
    var slot_starts: [max_state_slots]u64 = @splat(0);
    var slot_widths: [max_state_slots]u64 = @splat(0);
    var cursor: u64 = 0;
    for (residency.slot_words) |w| {
        if (w > 0) {
            slot_starts[non_zero_count] = cursor;
            slot_widths[non_zero_count] = w;
            non_zero_count += 1;
        }
        cursor = std.math.add(u64, cursor, w) catch return conversion.Error.ShapeOverflow;
    }
    total_persistent_words = cursor;
    if (total_persistent_words > program.shape.arguments.lanes) return conversion.Error.MalformedModule;
    if (residency.stateful) {
        const expected_value = std.math.add(u64, total_persistent_words, residency.step_answer_words) catch
            return conversion.Error.ShapeOverflow;
        if (expected_value != program.shape.value.lanes) return conversion.Error.MalformedModule;
    }
    if (non_zero_count == 0 and !residency.stateful) {
        program.live_input_words = program.input_words;
        program.step_answer_words = program.answer_words;
        return;
    }

    const old_fn_op = ir.SymbolTable.lookupSymbolIn(program.module, lane_entry_symbol) orelse
        return conversion.Error.MalformedModule;
    const old_fn = FuncDialect.FuncOp{ .op = old_fn_op };
    const old_entry = old_fn.getEntryBlock();
    const old_input = old_entry.arguments.items[0];
    const loc = ir.Location.getUnknown();

    const live_input_words = program.input_words - total_persistent_words;
    const live_extent = std.math.cast(i64, live_input_words) orelse return conversion.Error.ShapeOverflow;

    var new_input_types: [1 + max_state_slots]ir.Type = undefined;
    new_input_types[0] = accy.choir.accyTensorType(ctx, .u64, &.{live_extent}) catch
        return conversion.Error.OutOfMemory;
    for (0..non_zero_count) |s| {
        const ext = std.math.cast(i64, slot_widths[s]) orelse return conversion.Error.ShapeOverflow;
        new_input_types[1 + s] = accy.choir.accyTensorType(ctx, .u64, &.{ext}) catch
            return conversion.Error.OutOfMemory;
    }

    const old_results = old_fn.getResultTypes();
    const status_type = accy.choir.accyTensorType(ctx, .u64, &.{}) catch return conversion.Error.OutOfMemory;
    var new_result_types: [2 + max_state_slots]ir.Type = undefined;
    var new_result_count: usize = 0;
    const step_answer_total = if (residency.stateful)
        residency.step_answer_words + @intFromBool(program.shape.looped)
    else
        program.answer_words;
    const step_answer_words = @max(step_answer_total, 1);

    if (residency.stateful) {
        const step_ext = std.math.cast(i64, step_answer_words) orelse return conversion.Error.ShapeOverflow;
        new_result_types[0] = accy.choir.accyTensorType(ctx, .u64, &.{step_ext}) catch
            return conversion.Error.OutOfMemory;
        new_result_types[1] = status_type;
        new_result_count = 2;
        for (0..non_zero_count) |s| {
            const ext = std.math.cast(i64, slot_widths[s]) orelse return conversion.Error.ShapeOverflow;
            new_result_types[new_result_count] = accy.choir.accyTensorType(ctx, .u64, &.{ext}) catch
                return conversion.Error.OutOfMemory;
            new_result_count += 1;
        }
    } else {
        if (old_results.len != 2) return conversion.Error.MalformedModule;
        new_result_types[0] = old_results[0];
        new_result_types[1] = old_results[1];
        new_result_count = 2;
    }

    const new_fn = FuncDialect.FuncOp.create(
        ctx,
        loc,
        lane_entry_symbol,
        new_input_types[0 .. 1 + non_zero_count],
        new_result_types[0..new_result_count],
    ) catch return conversion.Error.OutOfMemory;
    errdefer new_fn.op.erase();
    const new_entry = new_fn.getEntryBlock();

    var cur = old_entry.operations.head;
    while (cur) |raw| {
        const op: *ir.Operation = @ptrCast(@alignCast(raw));
        cur = op.next_op;
        op.moveToEnd(new_entry) catch return conversion.Error.OutOfMemory;
    }

    var segments: [max_state_slots]InputSegment = undefined;
    for (0..non_zero_count) |s| {
        segments[s] = .{
            .start = slot_starts[s],
            .width = slot_widths[s],
            .param = new_entry.arguments.items[1 + s],
        };
    }

    try rewriteBlockReads(
        ctx,
        allocator,
        new_entry,
        old_input,
        new_entry.arguments.items[0],
        total_persistent_words,
        segments[0..non_zero_count],
    );
    if (!old_input.hasNoUses()) return conversion.Error.TensorBesideMemory;

    if (residency.stateful) {
        const ret_op: *ir.Operation = @ptrCast(@alignCast(new_entry.getTerminator() orelse
            return conversion.Error.MalformedModule));
        if (!std.mem.eql(u8, ret_op.name.name, FuncDialect.ReturnOp.operation_name) or
            ret_op.getNumOperands() != 2) return conversion.Error.MalformedModule;
        const orig_answer = ret_op.getOperand(0).?;
        const orig_status = ret_op.getOperand(1).?;

        const step_answer = blk: {
            if (program.shape.looped) {
                const live_piece = try extractWordSlice(ctx, allocator, new_entry, ret_op, orig_answer, 0, 1);
                if (residency.step_answer_words == 0) break :blk live_piece;
                const payload_piece = try extractWordSlice(
                    ctx,
                    allocator,
                    new_entry,
                    ret_op,
                    orig_answer,
                    1 + total_persistent_words,
                    residency.step_answer_words,
                );
                const joined = LaneDialect.WordsOp.create(
                    ctx,
                    loc,
                    &.{ live_piece, payload_piece },
                    new_result_types[0],
                ) catch return conversion.Error.OutOfMemory;
                new_entry.insertBefore(joined.op, ret_op) catch return conversion.Error.OutOfMemory;
                break :blk joined.op.getResult(0) orelse return conversion.Error.MalformedModule;
            }
            if (residency.step_answer_words == 0) {
                const u64_type = ArithDialect.getScalarType(ctx, .u64) catch return conversion.Error.OutOfMemory;
                const zero = try insertIntConstantBefore(ctx, new_entry, ret_op, u64_type, 0);
                const splat = LaneDialect.SplatOp.create(ctx, loc, zero, new_result_types[0]) catch
                    return conversion.Error.OutOfMemory;
                new_entry.insertBefore(splat.op, ret_op) catch return conversion.Error.OutOfMemory;
                break :blk splat.op.getResult(0) orelse return conversion.Error.MalformedModule;
            }
            break :blk try extractWordSlice(
                ctx,
                allocator,
                new_entry,
                ret_op,
                orig_answer,
                total_persistent_words,
                residency.step_answer_words,
            );
        };

        var new_returns: [2 + max_state_slots]*ir.Value = undefined;
        new_returns[0] = step_answer;
        new_returns[1] = orig_status;
        const state_base: u64 = @intFromBool(program.shape.looped);
        for (0..non_zero_count) |s| {
            new_returns[2 + s] = try extractWordSlice(
                ctx,
                allocator,
                new_entry,
                ret_op,
                orig_answer,
                state_base + slot_starts[s],
                slot_widths[s],
            );
        }
        const new_ret = FuncDialect.ReturnOp.create(ctx, loc, new_returns[0..new_result_count]) catch
            return conversion.Error.OutOfMemory;
        new_entry.insertBefore(new_ret.op, ret_op) catch return conversion.Error.OutOfMemory;
        ret_op.erase();
        eraseDeadAnswerWrappers(new_entry);
    }

    const module_body = program.module.getRegion(0).?.getEntryBlock().?;
    module_body.insertBefore(new_fn.op, old_fn_op) catch return conversion.Error.OutOfMemory;
    old_fn_op.erase();

    program.live_input_words = live_input_words;
    program.persistent_slot_count = non_zero_count;
    program.persistent_slot_words = slot_widths;
    program.stateful = residency.stateful;
    program.step_answer_words = step_answer_words;
    program.answer_words = step_answer_words;
}

pub const Backend = union(enum) { cpu, cuda: i32, metal };
pub const RandomProfile = enum(u32) { source_reached_xoshiro = 0, philox_model_key_v1 = 1, accy_zero_v1 = 2 };
pub const DrawInput = [lane_draw_words]u64;
pub const Observation = struct {
    completed: bool,
    status: u64,
    lane_exhaustion: u8,
    launches: executable.LaunchStatistics,
};
pub const Budget = struct { limit: u64, required: u64 = 0 };
pub const Stage = enum { conversion, lift, backend, preparation, compile, load, workspace, invoke };
pub const Failure = struct {
    stage: Stage = .conversion,
    err: ?anyerror = null,
    preparation: accy.preparation.BackendPreparationFailure = .{},
    kernel: accy.artifact.KernelCompileFailure = .{},
    load: gpu_abi.Refusal = .{},
    body: ?fragment.BodyAdmissionFailure = null,
    partition_code: ?[]const u8 = null,
    partition_op_buf: [64]u8 = @splat(0),
    partition_op_len: u8 = 0,
    partition_limit: usize = 0,
    partition_requested: usize = 0,

    pub fn setPartition(self: *Failure, code: []const u8, op_name: ?[]const u8, limit: usize, requested: usize) void {
        self.partition_code = code;
        self.partition_op_len = 0;
        self.partition_limit = limit;
        self.partition_requested = requested;
        if (op_name) |name| {
            const len = @min(name.len, self.partition_op_buf.len);
            @memcpy(self.partition_op_buf[0..len], name[0..len]);
            self.partition_op_len = @intCast(len);
        }
    }

    pub fn partitionOp(self: *const Failure) ?[]const u8 {
        if (self.partition_op_len == 0) return null;
        return self.partition_op_buf[0..self.partition_op_len];
    }

    pub fn format(self: Failure, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        try writer.print("Accy {s}: {s}", .{ @tagName(self.stage), if (self.err) |err| @errorName(err) else "no refusal" });
        if (self.partition_code) |code| {
            try writer.print("; partition={s} at {s} limit={d} requested={d}", .{ code, self.partitionOp() orelse "-", self.partition_limit, self.partition_requested });
        }
        if (self.preparation.failure != null) try writer.print("; {s}/{s} at {s}: {s}", .{
            self.preparation.pipeline_name orelse "-",
            self.preparation.passName() orelse "-",
            self.preparation.causeOperationName() orelse self.preparation.targetOpName() orelse "-",
            self.preparation.causeMessage() orelse self.preparation.verifierErrorName() orelse "-",
        });
        if (self.kernel.work_item_id != null or self.stage == .compile) {
            try writer.print("; work={?d} stage={s} refusal={f}", .{ self.kernel.work_item_id, if (self.kernel.stage_present) @tagName(self.kernel.stage) else "-", self.kernel.refusal });
            if (self.kernel.cause) |cause| try writer.print("; {s} at {s}: {s}", .{
                @errorName(cause.err),
                if (cause.operation_name) |name| name.slice() else "-",
                cause.message.slice(),
            });
        }
        if (self.stage == .load) try writer.print("; {f}", .{self.load});
    }
};

pub fn arithmeticPolicyForFormat(
    base: ir.interfaces.effects.ArithmeticPolicy,
    format: gpu_abi.ArtifactFormat,
) ir.interfaces.effects.ArithmeticPolicy {
    return switch (format) {
        .metal_agx, .metal_msl => blk: {
            var policy = base;
            policy.subnormals = .flush_permitted;
            policy.division = .approximate;
            policy.square_root = .approximate;
            policy.f32_basic = .target_native;
            break :blk policy;
        },
        else => base,
    };
}

pub fn numericalProfileForFormat(format: gpu_abi.ArtifactFormat) accy.preparation.NumericalProfile {
    return switch (format) {
        .metal_agx, .metal_msl => .throughput,
        else => .reproducible,
    };
}

pub fn register(ctx: *ir.Context) !void {
    try accy.choir.registerAccyDialect(ctx);
    try accy.choir.lane.load(ctx);
}

pub const metal_device_options: gpu.metal.Options = .{
    .required_capabilities = .{ .agx_artifacts = true },
};

pub const State = union(enum) {
    cpu: gpu_cpu.State,
    cuda: gpu.cuda.State,
    metal: gpu.metal.State,
    recording: *gpu.recording.BackendState,

    pub fn init(allocator: std.mem.Allocator, backend: Backend) !State {
        return switch (backend) {
            .cpu => .{ .cpu = try gpu_cpu.State.initWithExecutablePolicy(allocator, @import("engine.zig").executable_policy) },
            .cuda => |ordinal| .{ .cuda = try gpu.cuda.State.initDevice(allocator, ordinal) },
            .metal => .{ .metal = try gpu.metal.State.initDeviceWith(allocator, metal_device_options) },
        };
    }

    pub fn deinit(self: *State) void {
        switch (self.*) {
            .recording => {},
            inline else => |*state| state.deinit(),
        }
    }

    pub fn handle(self: *State) gpu.BackendHandle {
        return switch (self.*) {
            .recording => |state| state.handle(),
            inline else => |*state| state.handle(),
        };
    }
};

const BackendSource = union(enum) {
    selected: Backend,
    recording: *gpu.recording.BackendState,

    fn init(self: BackendSource, allocator: std.mem.Allocator) !State {
        return switch (self) {
            .selected => |backend| State.init(allocator, backend),
            .recording => |state| .{ .recording = state },
        };
    }
};

pub const Artifact = struct {
    compiled: *executable.CompiledFragment,
    semantic_fingerprint: choir.product.incremental.Fingerprint,
    input_words: u64,
    live_input_words: u64 = 0,
    image_words: u64,
    answer_words: u64,
    draw_sites: u32,
    numeric: numeric_profile.Canonical,
    persistent_slot_count: usize = 0,
    persistent_slot_words: [max_state_slots]u64 = @splat(0),
    stateful: bool = false,
    answer_looped: bool = false,

    pub fn deinit(self: *Artifact) void {
        self.compiled.deinit();
        self.* = undefined;
    }

    pub fn randomProfile(self: *const Artifact) RandomProfile {
        return profileOf(self.draw_sites);
    }
};

pub fn profileOf(sites: u32) RandomProfile {
    return if (sites == 0) .accy_zero_v1 else .philox_model_key_v1;
}

pub fn compileArtifact(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    module: *ir.Operation,
    options: conversion.Options,
    handle: gpu.BackendHandle,
    format: gpu_abi.ArtifactFormat,
    failure: *Failure,
) !Artifact {
    return compileArtifactPlaced(allocator, ctx, module, options, .{}, handle, format, .cost, failure);
}

const Placement = accy.preparation.control.source.Placement;

fn compileArtifactPlaced(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    module: *ir.Operation,
    options: conversion.Options,
    residency: ResidencySpec,
    handle: gpu.BackendHandle,
    format: gpu_abi.ArtifactFormat,
    placement: Placement,
    failure: *Failure,
) !Artifact {
    failure.* = .{};
    return compileArtifactInner(allocator, ctx, module, options, residency, handle, format, placement, failure) catch |err| {
        failure.err = err;
        return err;
    };
}

fn compileArtifactInner(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    module: *ir.Operation,
    options: conversion.Options,
    residency: ResidencySpec,
    handle: gpu.BackendHandle,
    format: gpu_abi.ArtifactFormat,
    placement: Placement,
    failure: *Failure,
) !Artifact {
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const program = try convertLanesStructured(ctx, module, arena.allocator(), options, residency);
    defer program.module.erase();
    failure.stage = .lift;
    const lifted = try accy.choir.lane.lift(allocator, ctx, program.module, lane_entry_symbol);
    var lifted_owned = true;
    errdefer if (lifted_owned) lifted.deinit();
    const fingerprint = try lifted.fingerprint(allocator);
    try accy.preparation.control.source.place(lifted.choir_module, placement);
    const fragment_options: fragment.FragmentCompilerOptions = .{
        .artifact_format = format,
        .math_tier = .exact,
        .numerical_profile = numericalProfileForFormat(format),
        .preparation_failure = &failure.preparation,
        .compile_failure = &failure.kernel,
        .body_admission_failure = &failure.body,
    };
    const prev_policy = ctx.arithmetic_policy;
    ctx.arithmetic_policy = arithmeticPolicyForFormat(prev_policy, format);
    defer ctx.arithmetic_policy = prev_policy;
    const partials: u64 = if (program.applied.precision == .f32) 0 else conversion.reduction_partials;
    const numeric = numeric_profile.capture(program.applied, fragment_options.math_tier, lifted.context().arithmetic_policy, partials, lane_draw_words, .copied);
    failure.stage = .preparation;
    lifted_owned = false;
    var prepared = try fragment.prepareFragmentFromSemanticModule(allocator, handle, lifted, fragment_options);
    defer prepared.deinit();
    failure.stage = .compile;
    const compiled = try fragment.compileFragmentFromPreparedJob(allocator, handle, &prepared, fragment_options);
    return .{
        .compiled = compiled,
        .semantic_fingerprint = fingerprint,
        .input_words = program.input_words,
        .live_input_words = program.live_input_words,
        .image_words = program.image_words,
        .answer_words = program.answer_words,
        .draw_sites = program.draw_sites,
        .numeric = numeric,
        .persistent_slot_count = program.persistent_slot_count,
        .persistent_slot_words = program.persistent_slot_words,
        .stateful = program.stateful,
        .answer_looped = program.shape.looped,
    };
}

pub const Run = struct {
    allocator: std.mem.Allocator,
    state: State,
    semantic_fingerprint: choir.product.incremental.Fingerprint,
    loaded: *fragment.LoadedFragment,
    artifact: artifact_data.Info,
    workspace: executable.Workspace,
    input: []u64,
    argument_words: usize,
    image_words: usize,
    draw_sites: u32,
    answer: []u64,
    persistent_slot_count: usize = 0,
    persistent_slot_words: [max_state_slots]u64 = @splat(0),
    total_persistent_words: u64 = 0,
    stateful: bool = false,
    answer_looped: bool = false,
    persistent_bound: bool = false,
    last_transfer: executable.TransferStatistics = .{},
    status: u64 = 0,
    exhausted: u8 = 0,
    busy: std.atomic.Value(u32) = .init(0),
    poisoned: bool = false,

    pub fn compileForBackend(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        module: *ir.Operation,
        options: conversion.Options,
        budget: *Budget,
        backend: Backend,
        failure: *Failure,
    ) !*Run {
        return compilePlaced(allocator, ctx, module, options, .{}, budget, backend, .cost, failure);
    }

    pub fn compileForBackendWithResidency(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        module: *ir.Operation,
        options: conversion.Options,
        residency: ResidencySpec,
        budget: *Budget,
        backend: Backend,
        failure: *Failure,
    ) !*Run {
        return compilePlaced(allocator, ctx, module, options, residency, budget, backend, .cost, failure);
    }

    fn compilePlaced(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        module: *ir.Operation,
        options: conversion.Options,
        residency: ResidencySpec,
        budget: *Budget,
        backend: Backend,
        placement: Placement,
        failure: *Failure,
    ) !*Run {
        failure.* = .{};
        return compileInner(allocator, ctx, module, options, residency, budget, .{ .selected = backend }, placement, failure) catch |err| {
            failure.err = err;
            return err;
        };
    }

    fn compileInner(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        module: *ir.Operation,
        options: conversion.Options,
        residency: ResidencySpec,
        budget: *Budget,
        backend: BackendSource,
        placement: Placement,
        failure: *Failure,
    ) !*Run {
        failure.stage = .backend;
        var state = try backend.init(allocator);
        var state_owned = true;
        errdefer if (state_owned) state.deinit();
        if (state == .cpu) try state.cpu.bindMath(.{
            .exp = &coremath.exp,
            .log = &coremath.log,
            .log1p = &coremath.log1p,
            .expm1 = &coremath.expm1,
            .sin = &coremath.sin,
            .cos = &coremath.cos,
        });
        const format: gpu_abi.ArtifactFormat = if (state == .cpu)
            .cpu_object
        else blk: {
            const handle = state.handle();
            const kind = handle.kind orelse return error.UnsupportedOperation;
            break :blk (try handle.queryCapabilities()).defaultArtifactFormat(kind) orelse return error.UnsupportedOperation;
        };
        const built = try compileArtifactPlaced(allocator, ctx, module, options, residency, state.handle(), format, placement, failure);
        const compiled = built.compiled;
        var compiled_owned = true;
        errdefer if (compiled_owned) compiled.deinit();
        const live_words = if (built.live_input_words != 0) built.live_input_words else built.input_words;
        const input = try allocator.alloc(u64, @intCast(live_words));
        errdefer allocator.free(input);
        const answer = try allocator.alloc(u64, @intCast(built.answer_words));
        errdefer allocator.free(answer);
        var total_persistent: u64 = 0;
        for (built.persistent_slot_words[0..built.persistent_slot_count]) |w| total_persistent += w;
        const self = try allocator.create(Run);
        errdefer allocator.destroy(self);
        self.* = .{
            .allocator = allocator,
            .state = state,
            .semantic_fingerprint = built.semantic_fingerprint,
            .loaded = undefined,
            .artifact = undefined,
            .workspace = undefined,
            .input = input,
            .argument_words = @intCast(live_words - lane_draw_words),
            .image_words = @intCast(built.image_words),
            .draw_sites = built.draw_sites,
            .answer = answer,
            .persistent_slot_count = built.persistent_slot_count,
            .persistent_slot_words = built.persistent_slot_words,
            .total_persistent_words = total_persistent,
            .stateful = built.stateful,
            .answer_looped = built.answer_looped,
        };
        state_owned = false;
        errdefer self.state.deinit();
        const handle = self.state.handle();
        const fragment_options: fragment.FragmentCompilerOptions = .{
            .artifact_format = format,
            .math_tier = .exact,
            .load_refusal = &failure.load,
            .body_admission_failure = &failure.body,
        };
        const workspace_mode: executable.binding.BindingMode = .copied;
        failure.stage = .load;
        compiled_owned = false;
        self.loaded = try fragment.loadFragment(allocator, handle, compiled, fragment_options);
        errdefer self.loaded.deinit();
        const source: artifact_data.Source = switch (self.state) {
            .cpu => .cpu,
            .cuda => .cuda,
            .metal => .metal,
            .recording => .recording,
        };
        const device: ?artifact_data.Device = if (self.state == .cuda) device: {
            const actual = self.state.cuda.deviceIdentity().?;
            break :device artifact_data.Device.capture(backend.selected.cuda, actual.handle, actual.name, actual.major, actual.minor);
        } else null;
        self.artifact = try artifact_data.Info.capture(self.loaded, source, self.semantic_fingerprint, self.draw_sites, @backingInt(self.randomProfile()), options.weights, fragment_options.math_tier, device, built.numeric);
        failure.stage = .workspace;
        const needed = block: {
            var workspace_prepared = try executable.workspace.PreparedProgram.init(self.loaded, allocator, null, null, executable.workspace.Limits.single.control);
            defer workspace_prepared.deinit();
            break :block try executable.workspace.requirements(&workspace_prepared, .single);
        };
        budget.required = needed.slot_buffer_bytes;
        if (budget.required > budget.limit) return error.TensorStorageExceeded;
        self.workspace = try executable.Workspace.init(self.loaded, allocator, .single, workspace_mode);
        errdefer self.workspace.deinit();
        if (self.stateful and self.persistent_slot_count != 0) {
            var aliases: [max_state_slots]executable.StateAlias = undefined;
            for (0..self.persistent_slot_count) |slot_idx| {
                aliases[slot_idx] = .{
                    .input_index = 1 + slot_idx,
                    .output_index = 2 + slot_idx,
                };
            }
            try self.workspace.configureStateAliases(aliases[0..self.persistent_slot_count]);
        }
        return self;
    }

    pub fn bindHeld(self: *Run, words: []const u64) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return error.RunQuarantined;
        if (words.len != self.total_persistent_words) return error.InvalidBuffer;
        var offset: usize = 0;
        for (self.persistent_slot_words[0..self.persistent_slot_count], 0..) |w, slot_idx| {
            const count: usize = @intCast(w);
            _ = self.workspace.bindPersistentInput(1 + slot_idx, std.mem.sliceAsBytes(words[offset..][0..count])) catch |err| {
                self.poisoned = true;
                return err;
            };
            offset += count;
        }
        self.persistent_bound = true;
    }

    pub fn rebindHeld(self: *Run, words: []const u64) !void {
        return self.bindHeld(words);
    }

    pub fn readHeld(self: *Run, out: []u64) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return error.RunQuarantined;
        if (!self.persistent_bound and self.persistent_slot_count != 0) return error.InvalidBuffer;
        if (out.len != self.total_persistent_words) return error.InvalidBuffer;
        var offset: usize = 0;
        for (self.persistent_slot_words[0..self.persistent_slot_count], 0..) |w, slot_idx| {
            const count: usize = @intCast(w);
            self.workspace.readPersistentInput(1 + slot_idx, std.mem.sliceAsBytes(out[offset..][0..count])) catch |err| {
                self.poisoned = true;
                return err;
            };
            offset += count;
        }
    }

    pub fn rebindStateSlot(self: *Run, slot_index: usize, words: []const u64) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return error.RunQuarantined;
        if (slot_index >= self.persistent_slot_count) return error.InvalidBuffer;
        const expected: usize = @intCast(self.persistent_slot_words[slot_index]);
        if (words.len != expected) return error.InvalidBuffer;
        _ = self.workspace.rebindPersistentInput(1 + slot_index, std.mem.sliceAsBytes(words)) catch |err| {
            self.poisoned = true;
            return err;
        };
    }

    pub fn readStateSlot(self: *Run, slot_index: usize, out: []u64) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return error.RunQuarantined;
        if (!self.persistent_bound or slot_index >= self.persistent_slot_count) return error.InvalidBuffer;
        const expected: usize = @intCast(self.persistent_slot_words[slot_index]);
        if (out.len != expected) return error.InvalidBuffer;
        self.workspace.readPersistentInput(1 + slot_index, std.mem.sliceAsBytes(out)) catch |err| {
            self.poisoned = true;
            return err;
        };
    }

    pub fn lastTransferStatistics(self: *const Run) executable.TransferStatistics {
        return self.last_transfer;
    }

    pub fn bufferBytes(self: *const Run) usize {
        return self.workspace.needed.slot_buffer_bytes;
    }

    pub fn randomProfile(self: *const Run) RandomProfile {
        return profileOf(self.draw_sites);
    }

    pub fn destroy(self: *Run) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        errdefer self.busy.store(0, .release);
        const allocator = self.allocator;
        if (self.poisoned) {
            try self.loaded.backendHandle().synchronize(.{ .scope = .device });
            for (self.workspace.slots) |*slot| slot.pending = false;
        }
        self.workspace.tryDeinit() catch |err| {
            self.poisoned = true;
            return err;
        };
        self.loaded.deinit();
        self.state.deinit();
        allocator.free(self.input);
        allocator.free(self.answer);
        allocator.destroy(self);
    }

    pub fn call(self: *Run, arguments: []const u64, draw_input: DrawInput, answer: []u64) !Observation {
        return self.callGiven(arguments, &.{}, draw_input, answer);
    }

    pub fn callGiven(self: *Run, arguments: []const u64, image: []const u64, draw_input: DrawInput, answer: []u64) !Observation {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return error.RunQuarantined;
        if (self.persistent_slot_count != 0 and !self.persistent_bound) return error.InvalidBuffer;
        if (image.len != self.image_words or arguments.len + image.len != self.argument_words or answer.len > self.answer.len) return error.InvalidBuffer;
        @memcpy(self.input[0..arguments.len], arguments);
        @memcpy(self.input[arguments.len..self.argument_words], image);
        @memcpy(self.input[self.argument_words..], &draw_input);
        self.status = 0;
        self.exhausted = 0;
        const ticket = switch (self.workspace.acquire()) {
            .ready => |acquired| acquired,
            .overload => return error.ExecutionOverloaded,
        };
        const step_err: ?executable.InvocationError = blk: {
            ticket.bindDynamicInputs(&.{std.mem.sliceAsBytes(self.input)}) catch |err| break :blk err;
            ticket.launch() catch |err| break :blk err;
            ticket.readDynamicOutputs(&.{
                std.mem.sliceAsBytes(self.answer),
                std.mem.asBytes(&self.status),
                std.mem.asBytes(&self.exhausted),
            }) catch |err| break :blk err;
            const ok_to_commit = self.exhausted == 0 and
                self.status == @backingInt(conversion.Reason.none) and
                (!self.answer_looped or (self.answer.len > 0 and self.answer[0] == 1));
            if (self.stateful and self.persistent_slot_count != 0 and ok_to_commit) {
                ticket.commitStateAliases() catch |err| break :blk err;
            }
            break :blk null;
        };
        if (step_err) |err| {
            if (ticket.slot() catch null) |slot| {
                if (slot.status != .running) ticket.deinit();
            }
            self.poisoned = true;
            return err;
        }
        const launches = ticket.launchStatistics() catch |err| {
            ticket.deinit();
            self.poisoned = true;
            return err;
        };
        self.last_transfer = ticket.transferStatistics() catch |err| {
            ticket.deinit();
            self.poisoned = true;
            return err;
        };
        ticket.release() catch |err| {
            self.poisoned = true;
            return err;
        };
        const observed: Observation = .{ .completed = true, .status = self.status, .lane_exhaustion = self.exhausted, .launches = launches };
        if (observed.lane_exhaustion == 0 and observed.status == @backingInt(conversion.Reason.none)) @memcpy(answer, self.answer[0..answer.len]);
        return observed;
    }
};

pub const testing = if (@import("builtin").is_test) struct {
    pub fn recording(state: *gpu.recording.BackendState) !*Run {
        const allocator = std.testing.allocator;
        var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
        defer ctx.deinit(allocator);
        try choir.dialects.registerAllDialects(&ctx);
        try @import("dialect.zig").register(&ctx);
        try register(&ctx);
        const module = try @import("fixtures.zig").buildDotProduct(&ctx, true);
        defer module.erase();
        var failure: Failure = .{};
        var budget: Budget = .{ .limit = 1 << 30 };
        return Run.compileInner(allocator, &ctx, module, .{}, .{}, &budget, .{ .recording = state }, .cost, &failure);
    }

    pub fn recordingNatIdentity(state: *gpu.recording.BackendState) !*Run {
        const allocator = std.testing.allocator;
        var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
        defer ctx.deinit(allocator);
        try choir.dialects.registerAllDialects(&ctx);
        try @import("dialect.zig").register(&ctx);
        try register(&ctx);
        const module = try @import("fixtures.zig").buildIdentity(&ctx, "tensor(4,nat)");
        defer module.erase();
        var failure: Failure = .{};
        var budget: Budget = .{ .limit = 1 << 30 };
        return Run.compileInner(allocator, &ctx, module, .{}, .{}, &budget, .{ .recording = state }, .cost, &failure);
    }

    pub fn recordingWithResidency(
        state: *gpu.recording.BackendState,
        ctx: *ir.Context,
        module: *ir.Operation,
        residency: ResidencySpec,
    ) !*Run {
        var failure: Failure = .{};
        var budget: Budget = .{ .limit = 1 << 30 };
        return Run.compileInner(std.testing.allocator, ctx, module, .{}, residency, &budget, .{ .recording = state }, .cost, &failure);
    }
} else struct {};

const ConcurrentCall = struct {
    run: *Run,
    started: *std.atomic.Value(u32),
    input: [2]u64,
    output: [2]u64 = undefined,
    failure: ?anyerror = null,

    fn call(self: *ConcurrentCall) void {
        _ = self.started.fetchAdd(1, .release);
        for (0..100) |_| {
            const observation = self.run.call(&self.input, @splat(0), &self.output) catch |err| {
                self.failure = err;
                return;
            };
            if (!observation.completed or observation.status != 0 or observation.lane_exhaustion != 0 or !std.mem.eql(u64, &self.input, &self.output)) {
                self.failure = error.WrongInvocationSnapshot;
                return;
            }
        }
    }
};

const PlacedSum = struct {
    answer: u64,
    launches: u64,
    artifact: artifact_data.Info,
};

fn placedSum(count: usize, placed: Placement) !PlacedSum {
    const allocator = std.testing.allocator;
    var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
    defer ctx.deinit(allocator);
    try choir.dialects.registerAllDialects(&ctx);
    try @import("dialect.zig").register(&ctx);
    try register(&ctx);
    const Sum = struct {
        pub fn fill(_: @This(), writer: @import("fixtures.zig").Writer, argument: ?*ir.Value) !*ir.Value {
            return writer.leaf(@import("dialect.zig").ChurchDialect.ReduceSumOp, &.{argument.?}, "nnreal");
        }
    };
    var key_buffer: [32]u8 = undefined;
    const key = try std.fmt.bufPrint(&key_buffer, "tensor({d},nnreal)", .{count});
    const module = try @import("fixtures.zig").buildProgram(&ctx, key, "nnreal", Sum{});
    defer module.erase();
    var failure: Failure = .{};
    var budget: Budget = .{ .limit = 1 << 30 };
    const run = try Run.compilePlaced(allocator, &ctx, module, .{}, .{}, &budget, .cpu, placed, &failure);
    defer run.destroy() catch unreachable;
    try std.testing.expectEqual(count, run.argument_words);
    const input = try allocator.alloc(u64, count);
    defer allocator.free(input);
    for (input, 0..) |*word, index| {
        const fraction = @as(f64, @floatFromInt((index * 2654435761) % 1048576)) / 1048576.0;
        const scale: i32 = @as(i32, @intCast((index * 37) % 81)) - 40;
        word.* = @bitCast(std.math.ldexp(1 + fraction, scale));
    }
    var answer: [1]u64 = undefined;
    const observation = try run.call(input, @splat(0), &answer);
    try std.testing.expect(observation.completed);
    try std.testing.expectEqual(@as(u64, 0), observation.status);
    return .{ .answer = answer[0], .launches = observation.launches.accepted, .artifact = run.artifact };
}

fn holdsBranch(op: *ir.Operation) bool {
    if (std.mem.eql(u8, op.name.name, "scf.if")) return true;
    for (0..op.getNumRegions()) |index| {
        var blocks = op.getRegion(index).?.getBlocks();
        while (blocks.next()) |block| {
            var operations = block.getOperations();
            while (operations.next()) |inner| if (holdsBranch(inner)) return true;
        }
    }
    return false;
}

fn offlineArtifact(random: bool) !Artifact {
    const allocator = std.testing.allocator;
    var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
    defer ctx.deinit(allocator);
    ctx.arithmetic_policy.library = .correctly_rounded;
    try choir.dialects.registerAllDialects(&ctx);
    try @import("dialect.zig").register(&ctx);
    try register(&ctx);
    const fixtures = @import("fixtures.zig");
    const module = if (random)
        try fixtures.buildSampler(&ctx, 1, 2)
    else
        try fixtures.buildIdentity(&ctx, "tensor(2,real)");
    defer module.erase();
    var state = gpu.wasm.State.init(allocator);
    defer state.deinit();
    var failure: Failure = .{};
    return compileArtifact(allocator, &ctx, module, .{}, state.handle(), .webassembly_module, &failure);
}

const fixture_programs = @import("fixtures.zig");

fn childMeans(hoisted: bool, input: []const u64, answer: []u64) !struct { status: u64, hoist_byte: u8, inside: usize } {
    const allocator = std.testing.allocator;
    var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
    defer ctx.deinit(allocator);
    try choir.dialects.registerAllDialects(&ctx);
    try @import("dialect.zig").register(&ctx);
    try register(&ctx);
    const module = try fixture_programs.buildChildMeans(&ctx, input.len, .plain);
    defer module.erase();
    try std.testing.expectEqual(@as(usize, 1), try fixture_programs.sumsInMaps(module));
    var failure: Failure = .{};
    var budget: Budget = .{ .limit = 1 << 30 };
    const run = try Run.compileForBackend(allocator, &ctx, module, .{ .hoist = hoisted }, &budget, .cpu, &failure);
    defer run.destroy() catch unreachable;
    const observed = try run.call(input, @splat(0), answer);
    try std.testing.expect(observed.completed);
    return .{
        .status = observed.status,
        .hoist_byte = run.artifact.numeric_profile[17],
        .inside = try fixture_programs.sumsInMaps(module),
    };
}
