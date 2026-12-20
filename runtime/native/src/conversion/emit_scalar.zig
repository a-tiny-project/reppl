const std = @import("std");
const choir = @import("choir");
const context = @import("context.zig");
const inlining_mod = @import("inlining.zig");
const signature = @import("../signature.zig");

const conv_types = @import("types.zig");
const weight_status = @import("weight_status.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const FuncDialect = choir.dialects.FuncDialect;
const ScfDialect = choir.dialects.ScfDialect;

const Conversion = context.Conversion;
const Frame = inlining_mod.Frame;

const Error = conv_types.Error;
const Value = conv_types.Value;
const Binary = conv_types.Binary;
const Analytic = conv_types.Analytic;
const max_components = conv_types.max_components;
const uniform_symbol = conv_types.uniform_symbol;
const integerAttribute = conv_types.integerAttribute;
const realValue = conv_types.realValue;
const analyticOpIn = conv_types.analyticOpIn;
const emitClamp = conv_types.emitClamp;
const literalOperand = conv_types.literalOperand;
const binaryOp = conv_types.binaryOp;
const endLoop = conv_types.endLoop;
const place = conv_types.place;

pub fn emitIndexEq(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    var left_storage: [max_components]*ir.Value = undefined;
    var right_storage: [max_components]*ir.Value = undefined;
    const left =
        try (try self.inlining.work.operand(frame.environment, op, 0)).flatten(&left_storage);
    const right =
        try (try self.inlining.work.operand(frame.environment, op, 1)).flatten(&right_storage);
    if (left.len != right.len) return Error.MalformedModule;
    var equal = try self.emptyLane(target, .boolean, true);
    for (left, right, 0..) |first, second, axis| {
        if (!first.type.eql(self.ir.natural) or !second.type.eql(self.ir.natural))
            return Error.MalformedModule;
        const same = try self.compareLanes(target, .eq, first, second);
        if (axis == 0) {
            equal = same;
            continue;
        }
        equal = try self.place(
            target,
            (ArithDialect.AndOp.create(ctx, loc, equal, same) catch
                return Error.OutOfMemory).op,
        );
    }
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try self.inlining.work.bind(&frame.environment, result, .{ .scalar = equal });
}

pub fn emitIndexArith(self: *Conversion, frame: *Frame, op: *ir.Operation, add: bool) Error!void {
    if (op.getNumOperands() != 2) return Error.MalformedModule;
    const first = op.getOperand(0) orelse return Error.MalformedModule;
    const second = op.getOperand(1) orelse return Error.MalformedModule;
    const first_key = try signature.keyOf(first);
    const n = try signature.indexOf(self.scratch(), first_key) orelse return Error.MalformedModule;
    const m = try signature.indexOf(self.scratch(), try signature.keyOf(second)) orelse
        return Error.MalformedModule;
    if (n.rank != 1 or m.rank != 1) return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const outer = try signature.split(try signature.keyOf(result), .sum);
    const inner = try signature.split(outer[0], .sum);
    if (!std.mem.eql(u8, outer[1], first_key) or
        !std.mem.eql(u8, inner[0], first_key) or !std.mem.eql(u8, inner[1], first_key))
        return Error.MalformedModule;
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    const raw_a = try self.inlining.work.scalar(frame.environment, op, 0);
    const raw_b = try self.inlining.work.scalar(frame.environment, op, 1);
    if (!raw_a.type.eql(self.ir.natural) or !raw_b.type.eql(self.ir.natural)) {
        return Error.MalformedModule;
    }
    const d = try self.place(target, (ArithDialect.ConstantOp.createInt(
        ctx,
        loc,
        self.ir.natural,
        @bitCast(@max(n.axes()[0], 1)),
    ) catch return Error.OutOfMemory).op);
    const zero = try self.naturalConstant(target, 0);
    const no = try self.emptyLane(target, .boolean, false);
    const yes = try self.emptyLane(target, .boolean, true);
    const a = try self.place(target, (ArithDialect.RemOp.create(ctx, loc, raw_a, d) catch
        return Error.OutOfMemory).op);
    const b = try self.place(target, (ArithDialect.RemOp.create(ctx, loc, raw_b, d) catch
        return Error.OutOfMemory).op);
    if (!a.type.eql(self.ir.natural) or !b.type.eql(self.ir.natural)) return Error.MalformedModule;
    const gap = try self.place(target, (ArithDialect.SubOp.create(ctx, loc, d, a) catch
        return Error.OutOfMemory).op);
    const outside = try self.place(target, (ArithDialect.CmpOp.create(
        ctx,
        loc,
        if (add) .uge else .ugt,
        raw_b,
        if (add) gap else a,
    ) catch return Error.OutOfMemory).op);
    const wraps = try self.place(target, (ArithDialect.CmpOp.create(
        ctx,
        loc,
        if (add) .uge else .ugt,
        b,
        if (add) gap else a,
    ) catch return Error.OutOfMemory).op);
    const direct = if (add)
        try self.place(target, (ArithDialect.AddOp.create(ctx, loc, a, b) catch
            return Error.OutOfMemory).op)
    else
        try self.place(target, (ArithDialect.SubOp.create(ctx, loc, a, b) catch
            return Error.OutOfMemory).op);
    const crossed = if (add)
        try self.place(target, (ArithDialect.SubOp.create(ctx, loc, b, gap) catch
            return Error.OutOfMemory).op)
    else subtract: {
        const distance = try self.place(target, (ArithDialect.SubOp.create(ctx, loc, b, a) catch
            return Error.OutOfMemory).op);
        break :subtract try self.place(
            target,
            (ArithDialect.SubOp.create(ctx, loc, d, distance) catch
                return Error.OutOfMemory).op,
        );
    };
    const wrapped = try self.choose(target, wraps, crossed, direct);
    const inside = try self.choose(target, outside, no, yes);
    const lanes = [_]*ir.Value{
        inside,
        if (add) outside else no,
        if (add) zero else try self.choose(target, outside, wrapped, zero),
        if (add) try self.choose(target, outside, wrapped, zero) else zero,
        try self.choose(target, outside, zero, wrapped),
    };
    try self.inlining.work.bind(&frame.environment, result, try Value.fromLanes(&lanes));
}

pub fn emitIndex(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const shape = try signature.indexOf(self.scratch(), try signature.keyOf(result)) orelse
        return Error.MalformedModule;
    if (op.getNumOperands() != shape.rank) return Error.MalformedModule;
    const lanes = try self.scratch().alloc(*ir.Value, shape.rank);
    for (lanes[0..shape.rank], 0..) |*lane, axis| {
        const coordinate = try self.inlining.work.scalar(frame.environment, op, axis);
        if (!coordinate.type.eql(self.ir.natural)) return Error.MalformedModule;
        lane.* = coordinate;
    }
    try self.inlining.work.bind(
        &frame.environment,
        result,
        try Value.fromLanes(lanes[0..shape.rank]),
    );
}

pub fn realLiteral(self: *Conversion, op: *ir.Operation) Error!*ir.Operation {
    const value = try realValue(op);
    return (ArithDialect.ConstantOp.createFloat(self.ir.ctx, ir.Location.getUnknown(), self.ir.real, value) catch
        return Error.OutOfMemory).op;
}

pub fn boolLiteral(self: *Conversion, op: *ir.Operation) Error!*ir.Operation {
    const attr = op.getAttrAs(ir.Attribute.BoolAttr, "value") orelse
        return Error.MalformedModule;
    return (ArithDialect.ConstantOp.createBool(self.ir.ctx, ir.Location.getUnknown(), attr.getValue()) catch
        return Error.OutOfMemory).op;
}

pub fn natLiteral(self: *Conversion, op: *ir.Operation) Error!*ir.Operation {
    const value = try integerAttribute(op, "value");
    if (value < 0) return Error.MalformedModule;
    return (ArithDialect.ConstantOp.createInt(self.ir.ctx, ir.Location.getUnknown(), self.ir.natural, value) catch
        return Error.OutOfMemory).op;
}

pub fn atomLiteral(self: *Conversion, op: *ir.Operation) Error!*ir.Operation {
    const value = op.getAttrAs(ir.Attribute.StringAttr, "value") orelse
        return Error.MalformedModule;
    const index = self.ir.signature.atoms.index(value.getValue()) orelse
        return Error.MalformedModule;
    return (ArithDialect.ConstantOp.createInt(self.ir.ctx, ir.Location.getUnknown(), self.ir.natural, @intCast(index)) catch
        return Error.OutOfMemory).op;
}

pub fn emitAnalytic(self: *Conversion, frame: *Frame, op: *ir.Operation, kind: Analytic) Error!*ir.Operation {
    if (kind == .lgamma) try self.declareLgamma();
    const value = try weight_status.activeOperand(
        self,
        frame,
        try self.inlining.work.scalar(frame.environment, op, 0),
        if (kind == .log or kind == .lgamma or kind == .sqrt) 1 else 0,
    );
    if (kind == .tanh and self.ir.precision == .f32) {
        try weight_status.latchStatus(
            self,
            frame,
            try weight_status.numericValid(self, frame.target, .real, value),
            .numerical,
        );
    }
    return analyticOpIn(self.ir.ctx, frame.target, kind, value, self.lanes.arena_allocator != null);
}

pub fn emitNatToReal(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
    const value = try self.inlining.work.scalar(frame.environment, op, 0);
    if (!value.type.eql(self.ir.natural)) return Error.MalformedModule;
    return (ArithDialect.CastOp.create(self.ir.ctx, ir.Location.getUnknown(), value, self.ir.real) catch
        return Error.OutOfMemory).op;
}

pub fn emitAtomEq(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
    const left = try self.inlining.work.scalar(frame.environment, op, 0);
    const right = try self.inlining.work.scalar(frame.environment, op, 1);
    if (!left.type.eql(self.ir.natural) or !right.type.eql(self.ir.natural)) {
        return Error.MalformedModule;
    }
    return (ArithDialect.CmpOp.create(self.ir.ctx, ir.Location.getUnknown(), .eq, left, right) catch
        return Error.OutOfMemory).op;
}

pub fn emitRealLt(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
    const left = try self.inlining.work.scalar(frame.environment, op, 0);
    const right = try self.inlining.work.scalar(frame.environment, op, 1);
    for ([_]*ir.Value{ left, right }, 0..) |operand, index| {
        if (!literalOperand(op, index)) try weight_status.refuseLostZero(self, frame, operand);
    }
    return (ArithDialect.CmpOp.create(self.ir.ctx, ir.Location.getUnknown(), .lt, left, right) catch
        return Error.OutOfMemory).op;
}

pub fn emitRealNeg(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
    const value = try self.inlining.work.scalar(frame.environment, op, 0);
    return (ArithDialect.NegOp.create(self.ir.ctx, ir.Location.getUnknown(), value) catch
        return Error.OutOfMemory).op;
}

pub fn emitToNnreal(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
    const value = try self.inlining.work.scalar(frame.environment, op, 0);
    return emitClamp(self.ir.ctx, frame.target, self.ir.real, value);
}

pub fn naturalOperands(self: *Conversion, frame: *Frame, op: *ir.Operation) Error![2]*ir.Value {
    const left = try self.inlining.work.scalar(frame.environment, op, 0);
    const right = try self.inlining.work.scalar(frame.environment, op, 1);
    if (!left.type.eql(self.ir.natural) or !right.type.eql(self.ir.natural)) {
        return Error.MalformedModule;
    }
    return .{ left, right };
}

pub fn emitNatAdd(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    const operands = try naturalOperands(self, frame, op);
    const sum = ArithDialect.AddOp.create(ctx, loc, operands[0], operands[1]) catch
        return Error.OutOfMemory;
    const total = try self.place(target, sum.op);
    const fits = try self.place(
        target,
        (ArithDialect.CmpOp.create(ctx, loc, .uge, total, operands[0]) catch
            return Error.OutOfMemory).op,
    );
    try weight_status.latchStatus(self, frame, fits, .numerical);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try self.inlining.work.bind(&frame.environment, result, .{ .scalar = total });
}

pub fn emitNatFloor(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    const value = try weight_status.activeOperand(
        self,
        frame,
        try self.inlining.work.scalar(frame.environment, op, 0),
        0,
    );
    if (!value.type.eql(self.ir.real)) return Error.MalformedModule;
    const zero = try self.realConstant(target, 0);
    const top = try self.realConstant(target, 0x1p64);
    const bottom = try self.realConstant(target, -std.math.inf(f64));
    const above = try self.compareLanes(target, .gt, value, bottom);
    const below = try self.compareLanes(target, .lt, value, top);
    try weight_status.latchStatus(self, frame, try self.place(
        target,
        (ArithDialect.AndOp.create(ctx, loc, above, below) catch
            return Error.OutOfMemory).op,
    ), .numerical);
    const nonnegative = try self.compareLanes(target, .ge, value, zero);
    const inside = try self.place(
        target,
        (ArithDialect.AndOp.create(ctx, loc, nonnegative, below) catch
            return Error.OutOfMemory).op,
    );
    const kept = try self.place(
        target,
        (ArithDialect.SelectOp.create(ctx, loc, inside, value, zero) catch
            return Error.OutOfMemory).op,
    );
    const floor = try self.place(target, (ArithDialect.CastOp.create(ctx, loc, kept, self.ir.natural) catch
        return Error.OutOfMemory).op);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try self.inlining.work.bind(&frame.environment, result, .{ .scalar = floor });
}

pub fn emitNatSub(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    const operands = try naturalOperands(self, frame, op);
    const below = try self.place(
        target,
        (ArithDialect.CmpOp.create(ctx, loc, .ult, operands[0], operands[1]) catch
            return Error.OutOfMemory).op,
    );
    const difference = try self.place(
        target,
        (ArithDialect.SubOp.create(ctx, loc, operands[0], operands[1]) catch
            return Error.OutOfMemory).op,
    );
    return (ArithDialect.SelectOp.create(
        ctx,
        loc,
        below,
        try self.naturalConstant(target, 0),
        difference,
    ) catch
        return Error.OutOfMemory).op;
}

pub fn emitNatMul(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    const operands = try naturalOperands(self, frame, op);
    const product = try self.place(
        target,
        (ArithDialect.MulOp.create(ctx, loc, operands[0], operands[1]) catch
            return Error.OutOfMemory).op,
    );
    const high = try self.place(
        target,
        (ArithDialect.UmulhiOp.create(ctx, loc, operands[0], operands[1]) catch
            return Error.OutOfMemory).op,
    );
    const fits = try self.place(
        target,
        (ArithDialect.CmpOp.create(ctx, loc, .eq, high, try self.naturalConstant(target, 0)) catch
            return Error.OutOfMemory).op,
    );
    try weight_status.latchStatus(self, frame, fits, .numerical);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try self.inlining.work.bind(&frame.environment, result, .{ .scalar = product });
}

pub fn naturalDivisor(self: *Conversion, target: *ir.Block, divisor: *ir.Value) Error![2]*ir.Value {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const nonzero = try self.place(
        target,
        (ArithDialect.CmpOp.create(ctx, loc, .ne, divisor, try self.naturalConstant(target, 0)) catch
            return Error.OutOfMemory).op,
    );
    const safe = try self.place(
        target,
        (ArithDialect.SelectOp.create(ctx, loc, nonzero, divisor, try self.naturalConstant(target, 1)) catch
            return Error.OutOfMemory).op,
    );
    return .{ nonzero, safe };
}

pub fn emitNatDiv(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    const operands = try naturalOperands(self, frame, op);
    const divisor = try naturalDivisor(self, target, operands[1]);
    const quotient = try self.place(
        target,
        (ArithDialect.DivOp.create(ctx, loc, operands[0], divisor[1]) catch
            return Error.OutOfMemory).op,
    );
    return (ArithDialect.SelectOp.create(
        ctx,
        loc,
        divisor[0],
        quotient,
        try self.naturalConstant(target, 0),
    ) catch
        return Error.OutOfMemory).op;
}

pub fn emitNatMod(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    const operands = try naturalOperands(self, frame, op);
    const divisor = try naturalDivisor(self, target, operands[1]);
    const remainder = try self.place(
        target,
        (ArithDialect.RemOp.create(ctx, loc, operands[0], divisor[1]) catch
            return Error.OutOfMemory).op,
    );
    return (ArithDialect.SelectOp.create(
        ctx,
        loc,
        divisor[0],
        remainder,
        operands[0],
    ) catch
        return Error.OutOfMemory).op;
}

pub fn emitNatLt(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
    const operands = try naturalOperands(self, frame, op);
    return (ArithDialect.CmpOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        .ult,
        operands[0],
        operands[1],
    ) catch
        return Error.OutOfMemory).op;
}

pub fn emitUniform(self: *Conversion, frame: *const Frame) Error!*ir.Operation {
    return emitDraw(self, frame, uniform_symbol, self.ir.real, &self.core.declared_uniform);
}

pub fn emitDraw(
    self: *Conversion,
    frame: *const Frame,
    symbol: []const u8,
    answer: ir.Type,
    declared: *bool,
) Error!*ir.Operation {
    if (self.ir.signature.applied) return Error.EffectfulFunction;
    const loc = ir.Location.getUnknown();
    if (!declared.*) {
        const declaration = FuncDialect.FuncOp.createDeclaration(
            self.ir.ctx,
            loc,
            symbol,
            &.{self.ir.chain.type},
            &.{answer},
        ) catch return Error.OutOfMemory;
        self.ir.module.addOperation(declaration.op) catch return Error.OutOfMemory;
        declared.* = true;
    }
    const call = FuncDialect.CallOp.create(
        self.ir.ctx,
        loc,
        symbol,
        &.{self.ir.chain},
        &.{answer},
    ) catch return Error.OutOfMemory;
    const live = (try weight_status.executionOpen(self, frame)) orelse return call.op;
    const branch = ScfDialect.IfOp.create(self.ir.ctx, loc, live, &.{answer}) catch
        return Error.OutOfMemory;
    const then_block = branch.getThenBlock();
    const else_block = branch.getElseBlock() orelse return Error.MalformedModule;
    const drawn = try self.place(then_block, call.op);
    try endLoop(self.ir.ctx, then_block, &.{drawn});
    const inactive = try self.emptyLane(else_block, if (answer.eql(self.ir.real)) .real else .natural, false);
    try endLoop(self.ir.ctx, else_block, &.{inactive});
    return branch.op;
}

pub fn emitBinary(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    kind: Binary,
) Error!*ir.Operation {
    const left = try self.inlining.work.scalar(frame.environment, op, 0);
    const right = try self.inlining.work.scalar(frame.environment, op, 1);
    if (kind != .div) return binaryOp(self.ir.ctx, kind, left, right);
    return binaryOp(
        self.ir.ctx,
        kind,
        try weight_status.activeOperand(self, frame, left, 0),
        try weight_status.activeOperand(self, frame, right, 1),
    );
}
