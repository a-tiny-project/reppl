const std = @import("std");
const context = @import("context.zig");
const inlining_mod = @import("inlining.zig");
const choir = @import("choir");
const accy = @import("accy");
const signature = @import("../signature.zig");
const internal_layout = @import("../internal_layout.zig");
const weight_owner = @import("../weight.zig");
const operation_table = @import("../operations.zig");

const conv_types = @import("types.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const FuncDialect = choir.dialects.FuncDialect;
const ScfDialect = choir.dialects.ScfDialect;
const LaneDialect = accy.choir.lane.LaneDialect;

const Conversion = context.Conversion;
const viewOf = Conversion.viewOf;
const Frame = inlining_mod.Frame;

const Error = conv_types.Error;
const Mode = conv_types.Mode;
const View = conv_types.View;
const Value = conv_types.Value;
const Guard = conv_types.Guard;
const Reader = conv_types.Reader;
const LeafCheck = conv_types.LeafCheck;
const Reason = conv_types.Reason;
const linear_notes = conv_types.linear_notes;
const max_components = conv_types.max_components;
const lost_flag = conv_types.lost_flag;
const held_reason = conv_types.held_reason;
const latch_word_symbol = conv_types.latch_word_symbol;
const runningWord = conv_types.runningWord;
const categoricalPositive = conv_types.categoricalPositive;
const realValue = conv_types.realValue;
const zeroLane = conv_types.zeroLane;
const nativeType = conv_types.nativeType;
const numericOf = conv_types.numericOf;
const binary = conv_types.binary;
const analytic = conv_types.analytic;
const analyticOp = conv_types.analyticOp;
const emitClamp = conv_types.emitClamp;
const comparedToZero = conv_types.comparedToZero;
const either = conv_types.either;
const endLoop = conv_types.endLoop;
const place = conv_types.place;

pub fn statusRequired(body: *ir.Block, mode: weight_owner.Mode) Error!bool {
    var walk = signature.Walk.init(body);
    var positive = false;
    while (try walk.next()) |reached| {
        switch (reached) {
            .visit => |op| if (try signature.numericLiteralValid(op.allocator, op) == false or try statusOperation(op, mode)) {
                positive = true;
            },
            .leave => {},
        }
    }
    return positive;
}

pub fn statusOperation(op: *ir.Operation, mode: weight_owner.Mode) Error!bool {
    const mnemonic = weight_owner.parseMnemonic(op.name.name) orelse return false;
    return switch (operation_table.flags(mnemonic).status) {
        .never => false,
        .always => true,
        .wide_only => mode == .wide,
        .categorical => blk: {
            _ = try categoricalPositive(op);
            break :blk true;
        },
    };
}

pub fn numericProducer(name: []const u8, mode: weight_owner.Mode) bool {
    return numericOf(name) != null or
        (mode == .wide and std.mem.eql(u8, name, "church.real_widen"));
}

pub fn onlyReads(name: []const u8) bool {
    const mnemonic = weight_owner.parseMnemonic(name) orelse return false;
    return operation_table.flags(mnemonic).only_reads;
}

pub fn mayLatch(name: []const u8) bool {
    const mnemonic = weight_owner.parseMnemonic(name) orelse return false;
    return operation_table.flags(mnemonic).may_latch;
}

pub const isQuiet = conv_types.isQuiet;

pub fn strict(op: *ir.Operation, mode: weight_owner.Mode) Error!?signature.Numeric {
    const mnemonic = weight_owner.parseMnemonic(op.name.name) orelse return null;
    switch (mnemonic) {
        .real_add, .real_mul, .real_sub => {},
        else => return null,
    }
    if (try weight_owner.rule(mnemonic, op, mode) != .linear) return null;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    return switch (signature.Numeric.of(try signature.keyOf(result)) orelse return null) {
        .real => .real,
        .nnreal => if (mnemonic == .real_sub) null else .nnreal,
        else => null,
    };
}

pub fn move(
    self: *Conversion,
    target: *ir.Block,
    value: Value,
    key: []const u8,
    to: View,
    from: Mode,
    into: Mode,
) Error!void {
    const same = from == into or !try self.weighted(key);
    if (!(try self.layoutIn(key, from)).bearing()) {
        return writeIn(self, target, value, key, to, into);
    }
    const source = try viewOf(value);
    if (same) {
        return self.copy(target, source, to, (try self.layoutIn(key, into)).lanes, null);
    }
    if (try signature.tensorOf(self.scratch(), key)) |tensor| {
        const entries = tensor.shape.entries();
        if (entries == 0) return;
        const loop = try self.forLoop(target, entries, &.{});
        const body = loop.getBodyBlock();
        const entry = loop.getInductionVar();
        const read_at: View = .{ .buffer = source.buffer, .offset = try self.indexSum(
            body,
            source.offset,
            try self.scaled(body, entry, (try self.layoutIn(tensor.element, from)).lanes),
        ) };
        const write_at: View = .{ .buffer = to.buffer, .offset = try self.indexSum(
            body,
            to.offset,
            try self.scaled(body, entry, (try self.layoutIn(tensor.element, into)).lanes),
        ) };
        const held = try readIn(self, body, read_at, tensor.element, from);
        try move(self, body, held, tensor.element, write_at, from, into);
        return endLoop(self.ir.ctx, body, &.{});
    }
    const root = try signature.Root.of(key);
    const sum = root.is(.sum);
    if (!sum and !root.is(.product)) return Error.ResultTypeNotCarried;
    const parts = root.children;
    const left_from = (try self.layoutIn(parts[0], from)).lanes;
    const left_into = (try self.layoutIn(parts[0], into)).lanes;
    if (!sum) {
        try move(self, target, try readIn(self, target, source, parts[0], from), parts[0], to, from, into);
        const second = try readIn(self, target, try self.at(target, source, left_from), parts[1], from);
        return move(self, target, second, parts[1], try self.at(target, to, left_into), from, into);
    }
    const tag = try self.loadWord(target, source.buffer, source.offset);
    try self.storeWord(target, tag, to.buffer, to.offset);
    const branch = ScfDialect.IfOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        try self.laneOf(target, tag, .boolean),
        &.{},
    ) catch return Error.OutOfMemory;
    target.addOperation(branch.op) catch return Error.OutOfMemory;
    for (parts, 0..) |part, side| {
        const arm = if (side == 0) branch.getElseBlock().? else branch.getThenBlock();
        const held = try readIn(self, arm, try self.at(arm, source, 1 + side * left_from), part, from);
        try move(self, arm, held, part, try self.at(arm, to, 1 + side * left_into), from, into);
        try endLoop(self.ir.ctx, arm, &.{});
    }
}

pub fn read(self: *Conversion, target: *ir.Block, from: View, key: []const u8) Error!Value {
    return readIn(self, target, from, key, self.status.weights);
}

pub fn readIn(self: *Conversion, target: *ir.Block, from: View, key: []const u8, mode: Mode) Error!Value {
    const layout = try self.layoutIn(key, mode);
    if (layout.bearing()) return .{ .view = from };
    const flat = try layout.flat();
    var lanes: [max_components]*ir.Value = undefined;
    for (flat.slice(), lanes[0..flat.len], 0..) |kind, *lane, position| {
        const index = try self.shifted(target, from.offset, position);
        lane.* = try self.laneOf(target, try self.loadWord(target, from.buffer, index), kind);
    }
    if (mode == self.status.weights) return Value.fromLanes(lanes[0..flat.len]);
    return widen(self, target, key, lanes[0..flat.len]);
}

pub fn write(
    self: *Conversion,
    target: *ir.Block,
    value: Value,
    key: []const u8,
    to: View,
) Error!void {
    return writeIn(self, target, value, key, to, self.status.weights);
}

pub fn writeIn(
    self: *Conversion,
    target: *ir.Block,
    value: Value,
    key: []const u8,
    to: View,
    mode: Mode,
) Error!void {
    const layout = try self.layoutIn(key, mode);
    if (layout.bearing()) {
        return switch (value) {
            .view => move(self, target, value, key, to, self.status.weights, mode),
            else => Error.MalformedModule,
        };
    }
    const flat = try layout.flat();
    var storage: [max_components]*ir.Value = undefined;
    var joined: [max_components]*ir.Value = undefined;
    const held = try value.flatten(&storage);
    const lanes = if (mode == self.status.weights) held else narrowed: {
        const linear = try narrow(self, target, key, held, &joined);
        if (self.ir.workspace.status == null) break :narrowed linear;
        const wide_flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
        const lost = try joinedLost(self, target, &wide_flat, held, linear);
        try latchFits(self, target, try self.bothLanes(
            target,
            try storedValid(self, target, &layout, 0, 0, linear),
            try self.place(target, (ArithDialect.NotOp.create(
                self.ir.ctx,
                ir.Location.getUnknown(),
                lost,
            ) catch return Error.OutOfMemory).op),
        ));
        break :narrowed linear;
    };
    if (lanes.len != flat.len) return Error.MalformedModule;
    for (lanes, flat.slice(), 0..) |lane, kind, position| {
        if (!lane.type.eql(try self.nativeType(kind))) {
            return Error.MalformedModule;
        }
        const word = try self.wordOf(target, lane, kind);
        try self.storeWord(
            target,
            word,
            to.buffer,
            try self.shifted(target, to.offset, position),
        );
    }
}

pub fn zeroValue(self: *Conversion, target: *ir.Block, key: []const u8) Error!Value {
    const layout = try self.layoutOf(key);
    if (self.leafy(key)) return self.zeroOf(target, key);
    if (layout.bearing()) {
        const to = try self.allocate(target, key);
        try self.clear(target, to, layout.lanes);
        return .{ .view = to };
    }
    const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
    var lanes: [max_components]*ir.Value = undefined;
    for (
        flat.slice(),
        lanes[0..flat.len],
    ) |kind, *lane| lane.* = try self.emptyLane(target, kind, false);
    return Value.fromLanes(lanes[0..flat.len]);
}

pub fn latchStatus(self: *Conversion, frame: *Frame, lanes: *ir.Value, reason: Reason) Error!void {
    const target = frame.target;
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const active = try executionOpen(self, frame);
    if (frame.latched) |held| if (active) |mask| {
        const failed = try self.place(target, (ArithDialect.SelectOp.create(
            ctx,
            loc,
            lanes,
            try self.naturalConstant(target, runningWord(.none)),
            try self.naturalConstant(target, runningWord(reason)),
        ) catch return Error.OutOfMemory).op);
        const joined = try self.place(target, (ArithDialect.OrOp.create(ctx, loc, held, failed) catch
            return Error.OutOfMemory).op);
        frame.latched = try self.place(target, (ArithDialect.SelectOp.create(ctx, loc, mask, joined, held) catch
            return Error.OutOfMemory).op);
        if (frame.live) |live| frame.live = try self.both(target, live, try unless(self, target, lanes, mask));
        return;
    };
    const valid = if (active) |mask| try unless(self, target, lanes, mask) else lanes;
    const candidate = try self.place(target, (ArithDialect.SelectOp.create(
        ctx,
        loc,
        valid,
        try self.naturalConstant(target, runningWord(.none)),
        try self.naturalConstant(target, runningWord(reason)),
    ) catch return Error.OutOfMemory).op);
    if (frame.discharged) {
        frame.latched = try self.place(target, (ArithDialect.OrOp.create(
            ctx,
            loc,
            frame.latched orelse return Error.MalformedModule,
            candidate,
        ) catch return Error.OutOfMemory).op);
        return;
    }
    if (frame.latched) |held| {
        frame.latched = try firstReason(self, target, held, candidate);
    } else try latchWord(self, target, candidate);
    if (frame.live) |live| frame.live = try self.both(target, live, valid);
}

pub fn unless(
    self: *Conversion,
    target: *ir.Block,
    valid: *ir.Value,
    active: *ir.Value,
) Error!*ir.Value {
    const loc = ir.Location.getUnknown();
    const inactive = try self.place(
        target,
        (ArithDialect.NotOp.create(self.ir.ctx, loc, active) catch
            return Error.OutOfMemory).op,
    );
    return self.place(target, (ArithDialect.OrOp.create(self.ir.ctx, loc, valid, inactive) catch
        return Error.OutOfMemory).op);
}

pub fn activity(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!?*ir.Value {
    if (op.getNumRegions() == 0 and !mayLatch(op.name.name)) return frame.active;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    var active = frame.active;
    var held = self.inlining.arms.of(op);
    while (true) {
        const mark = held orelse return active;
        const condition = try self.inlining.work.scalar(frame.environment, mark.select, 0);
        const arm = if (mark.on_true) condition else try self.place(
            target,
            (ArithDialect.NotOp.create(
                self.ir.ctx,
                loc,
                condition,
            ) catch return Error.OutOfMemory).op,
        );
        active = if (active) |outer| try self.place(target, (ArithDialect.AndOp.create(
            self.ir.ctx,
            loc,
            outer,
            arm,
        ) catch return Error.OutOfMemory).op) else arm;
        held = self.inlining.arms.of(mark.select);
    }
}

pub fn firstReason(
    self: *Conversion,
    target: *ir.Block,
    held: *ir.Value,
    next: *ir.Value,
) Error!*ir.Value {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const joined = try self.place(target, (ArithDialect.OrOp.create(ctx, loc, held, next) catch
        return Error.OutOfMemory).op);
    return self.place(target, (ArithDialect.SelectOp.create(
        ctx,
        loc,
        try reasonOpen(self, target, held),
        joined,
        held,
    ) catch return Error.OutOfMemory).op);
}

pub fn reasonOpen(self: *Conversion, target: *ir.Block, held: *ir.Value) Error!*ir.Value {
    return self.place(target, (ArithDialect.CmpOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        .ult,
        held,
        try self.naturalConstant(target, held_reason),
    ) catch return Error.OutOfMemory).op);
}

pub fn latchLost(self: *Conversion, frame: *Frame, lost: *ir.Value) Error!void {
    if (!self.statused()) return;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    var active = frame.stepping;
    if (frame.live) |live| active = if (active) |arms| try self.both(target, arms, live) else live;
    const counted = if (active) |mask| try self.bothLanes(target, lost, mask) else lost;
    const flag = try self.place(target, (ArithDialect.SelectOp.create(
        self.ir.ctx,
        loc,
        counted,
        try self.naturalConstant(target, lost_flag),
        try self.naturalConstant(target, 0),
    ) catch return Error.OutOfMemory).op);
    if (frame.latched) |held| {
        frame.latched = try self.place(target, (ArithDialect.OrOp.create(
            self.ir.ctx,
            loc,
            held,
            flag,
        ) catch return Error.OutOfMemory).op);
    } else try latchWord(self, target, flag);
}

pub fn lostHeld(self: *Conversion, frame: *const Frame) Error!*ir.Value {
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    var held = if (self.ir.workspace.status) |word|
        try self.loadWord(target, self.ir.work, try self.indexConstant(target, word))
    else
        try self.naturalConstant(target, 0);
    if (frame.latched) |latched| {
        held = try self.place(target, (ArithDialect.OrOp.create(self.ir.ctx, loc, held, latched) catch
            return Error.OutOfMemory).op);
    }
    const bit = try self.place(target, (ArithDialect.AndOp.create(
        self.ir.ctx,
        loc,
        held,
        try self.naturalConstant(target, lost_flag),
    ) catch return Error.OutOfMemory).op);
    return self.place(target, (ArithDialect.CmpOp.create(
        self.ir.ctx,
        loc,
        .ne,
        bit,
        try self.naturalConstant(target, 0),
    ) catch return Error.OutOfMemory).op);
}

pub fn refuseLostZero(self: *Conversion, frame: *Frame, value: *ir.Value) Error!void {
    if (!self.statused()) return;
    const target = frame.target;
    try refuseLost(self, frame, try self.compareLanes(
        target,
        .eq,
        value,
        try self.realConstant(target, 0),
    ));
}

pub fn refuseLost(self: *Conversion, frame: *Frame, zero: *ir.Value) Error!void {
    const target = frame.target;
    const refused = try self.bothLanes(target, zero, try lostHeld(self, frame));
    try latchStatus(self, frame, try self.place(target, (ArithDialect.NotOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        refused,
    ) catch return Error.OutOfMemory).op), .numerical);
}

pub fn becameZero(
    self: *Conversion,
    target: *ir.Block,
    factors: []const *ir.Value,
    result: *ir.Value,
) Error!*ir.Value {
    const zero = try self.realConstant(target, 0);
    var lost = try self.compareLanes(target, .eq, result, zero);
    for (factors) |factor| {
        const nonzero = try self.compareLanes(target, .ne, factor, zero);
        lost = try self.bothLanes(target, lost, nonzero);
    }
    return lost;
}

pub fn latchProductLost(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    result: *ir.Value,
) Error!void {
    const name = op.name.name;
    const target = frame.target;
    if (frame.discharged) {
        if (binary(name) == .mul) try latchLostTerm(self, frame, op, result);
        return;
    }
    if (binary(name)) |kind| switch (kind) {
        .mul => try latchLost(self, frame, try becameZero(self, target, &.{
            try self.inlining.work.scalar(frame.environment, op, 0),
            try self.inlining.work.scalar(frame.environment, op, 1),
        }, result)),
        .div => try latchLost(self, frame, try becameZero(self, target, &.{
            try self.inlining.work.scalar(frame.environment, op, 0),
        }, result)),
        .add, .sub => {},
    };
    if (analytic(name)) |kind| {
        if (kind == .exp) try latchLost(self, frame, try becameZero(self, target, &.{}, result));
    }
}

pub fn latchLostTerm(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    result: *ir.Value,
) Error!void {
    if (self.lanes.arena_allocator != null and frame.latched == null) return;
    try latchLostFlag(self, frame, try becameZero(self, frame.target, &.{
        try self.inlining.work.scalar(frame.environment, op, 0),
        try self.inlining.work.scalar(frame.environment, op, 1),
    }, result));
}

pub fn latchLostFlag(self: *Conversion, frame: *Frame, lost: *ir.Value) Error!void {
    const latched = frame.latched orelse if (self.lanes.arena_allocator != null) return else return Error.MalformedModule;
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    const flag = try self.place(target, (ArithDialect.SelectOp.create(
        ctx,
        loc,
        lost,
        try self.naturalConstant(target, lost_flag),
        try self.naturalConstant(target, 0),
    ) catch return Error.OutOfMemory).op);
    frame.latched = try self.place(target, (ArithDialect.OrOp.create(
        ctx,
        loc,
        latched,
        flag,
    ) catch return Error.OutOfMemory).op);
}

pub fn clearLost(self: *Conversion, target: *ir.Block) Error!void {
    const word = self.ir.workspace.status orelse return;
    const index = try self.indexConstant(target, word);
    const held = try self.loadWord(target, self.ir.work, index);
    var reason = try self.naturalConstant(target, @backingInt(Reason.none));
    for (std.enums.values(Reason)[1..]) |next| {
        const reached = try self.place(target, (ArithDialect.CmpOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            .uge,
            held,
            try self.naturalConstant(target, runningWord(next)),
        ) catch return Error.OutOfMemory).op);
        reason = try self.place(target, (ArithDialect.SelectOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            reached,
            try self.naturalConstant(target, @backingInt(next)),
            reason,
        ) catch return Error.OutOfMemory).op);
    }
    try self.storeWord(target, reason, self.ir.work, index);
}

pub fn emitFail(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const target = frame.target;
    if (op.getNumOperands() != 0 or op.getNumRegions() != 0) return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    try latchStatus(self, frame, try self.emptyLane(target, .boolean, false), .domain);
    if (self.lanes.arena_allocator != null and self.leafy(key)) return self.inlining.work.bind(&frame.environment, result, try self.zeroOf(target, key));
    const layout = try self.layoutOf(key);
    if (layout.bearing()) {
        const to = try self.allocate(target, key);
        try self.clear(target, to, layout.lanes);
        return self.inlining.work.bind(&frame.environment, result, .{ .view = to });
    }
    const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
    var lanes: [max_components]*ir.Value = undefined;
    for (flat.slice(), lanes[0..flat.len]) |kind, *lane| {
        lane.* = try self.emptyLane(target, kind, false);
    }
    try self.inlining.work.bind(&frame.environment, result, try Value.fromLanes(lanes[0..flat.len]));
}

pub fn statusOpen(self: *Conversion, target: *ir.Block) Error!*ir.Value {
    const word = self.ir.workspace.status orelse return Error.MalformedModule;
    const held = try self.loadWord(target, self.ir.work, try self.indexConstant(target, word));
    return reasonOpen(self, target, held);
}

pub fn latchFits(self: *Conversion, target: *ir.Block, fits: *ir.Value) Error!void {
    const candidate = try self.place(target, (ArithDialect.SelectOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        fits,
        try self.naturalConstant(target, runningWord(.none)),
        try self.naturalConstant(target, runningWord(.numerical)),
    ) catch return Error.OutOfMemory).op);
    try latchWord(self, target, candidate);
}

pub fn ensureLatchWordHelper(self: *Conversion) Error!void {
    const outlined = self.data.outlined orelse return;
    if (outlined.latch_word_defined) return;
    outlined.latch_word_defined = true;
    const word = self.ir.workspace.status orelse return Error.MalformedModule;
    const function = FuncDialect.FuncOp.create(
        self.ir.ctx,
        .unknown,
        latch_word_symbol,
        &.{ self.ir.work.type, self.ir.natural },
        &.{},
    ) catch return Error.OutOfMemory;
    ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
    self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
    const entry = function.getEntryBlock();
    const args = entry.arguments.items;
    var helper = self.*;
    helper.ir.entry = entry;
    helper.ir.work = args[0];
    helper.status.linear_written = 0;
    const index = try helper.indexConstant(entry, word);
    const held = try helper.loadWord(entry, helper.ir.work, index);
    const next = try firstReason(&helper, entry, held, args[1]);
    try helper.storeWord(entry, next, helper.ir.work, index);
    const ret = FuncDialect.ReturnOp.create(self.ir.ctx, .unknown, &.{}) catch return Error.OutOfMemory;
    entry.addOperation(ret.op) catch return Error.OutOfMemory;
}

pub fn latchWord(self: *Conversion, target: *ir.Block, reason: *ir.Value) Error!void {
    if (self.data.outlined != null and self.data.outlined.?.outline_latch_word and self.ir.workspace.status != null) {
        try ensureLatchWordHelper(self);
        const call = FuncDialect.CallOp.create(self.ir.ctx, .unknown, latch_word_symbol, &.{ self.ir.work, reason }, &.{}) catch return Error.OutOfMemory;
        target.addOperation(call.op) catch return Error.OutOfMemory;
        return;
    }
    const word = self.ir.workspace.status orelse return Error.MalformedModule;
    const index = try self.indexConstant(target, word);
    const held = try self.loadWord(target, self.ir.work, index);
    const next = try firstReason(self, target, held, reason);
    try self.storeWord(target, next, self.ir.work, index);
}

pub fn relays(self: *Conversion, frame: *const Frame, op: *ir.Operation) Error!bool {
    if (!self.status.relay or frame.discharged) return false;
    const numeric = try strict(op, self.status.weights) orelse return false;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const made = self.inlining.owners.loudBefore(op) orelse return false;
    const mark = self.inlining.arms.of(op);
    var uses = result.useIterator();
    var met = false;
    while (uses.next()) |use| {
        const reader: *ir.Operation = @ptrCast(@alignCast(use.owner));
        if (reader.parent_block != op.parent_block) return false;
        if (try strict(reader, self.status.weights) != numeric) return false;
        if (self.inlining.owners.loudBefore(reader) != made) return false;
        const held = self.inlining.arms.of(reader);
        if ((held == null) != (mark == null)) return false;
        if (mark) |arm| if (held.?.select != arm.select or held.?.on_true != arm.on_true) return false;
        met = true;
    }
    return met;
}

fn reclassifiesWeight(op: *ir.Operation, result: *ir.Value) Error!bool {
    if (signature.Numeric.of(try signature.keyOf(result)) != .real) return false;
    var uses = result.useIterator();
    var seen = false;
    while (uses.next()) |use| {
        const reader: *ir.Operation = @ptrCast(@alignCast(use.owner));
        if (reader.parent_block != op.parent_block or Guard.of(reader.name.name) != .typed) return false;
        if (try weight_owner.rule(.real_classify, reader, .wide) != .guard) return false;
        seen = true;
    }
    return seen;
}

pub fn stepWeight(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    rule: weight_owner.Rule,
) Error!void {
    const target = frame.target;
    const emit = try self.weightEmit(target);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    var checked = result;
    const value: Value = switch (rule) {
        .literal => try pair(try emit.constant(.split(try realValue(op)))),
        .pi => try pair(try emit.constant(.split(std.math.pi))),
        .widen => try pair(try linearPair(self, emit, try linearOperand(self, frame, op, 0))),
        .clamp => clamp: {
            const clamped = try emitClamp(self.ir.ctx, target, self.ir.real, try activeOperand(
                self,
                frame,
                try linearOperand(self, frame, op, 0),
                0,
            ));
            break :clamp try pair(try linearPair(self, emit, try self.place(target, clamped)));
        },
        .narrow => narrow: {
            const held = try activeWide(self, frame, try wideOperand(self, frame, op, 0), 0);
            if (try reclassifiesWeight(op, result)) {
                checked = op.getOperand(0) orelse return Error.MalformedModule;
                break :narrow try pair(held);
            }
            if (try comparedToZero(result)) break :narrow .{ .scalar = held.s };
            const joined = try join(self, target, held);
            if (!heldLinear(self, held.e)) {
                try latchLost(self, frame, try becameZero(self, target, &.{held.s}, joined));
            }
            break :narrow .{ .scalar = joined };
        },
        .identity => try pair(try wideOperand(self, frame, op, 0)),
        .less => less: {
            const a = try activeWide(self, frame, try wideOperand(self, frame, op, 0), 0);
            const b = try activeWide(self, frame, try wideOperand(self, frame, op, 1), 0);
            const left = try emit.canonical(&.{ a.s, a.e });
            const right = try emit.canonical(&.{ b.s, b.e });
            const zero = try emit.float(0);
            const ordered = try emit.either(
                try emit.cmp(.slt, left.e, right.e),
                try emit.both(try emit.cmp(.eq, left.e, right.e), try emit.cmp(.lt, left.s, right.s)),
            );
            break :less .{ .scalar = try emit.select(
                try emit.cmp(.eq, left.s, zero),
                try emit.cmp(.gt, right.s, zero),
                try emit.both(try emit.cmp(.gt, right.s, zero), ordered),
            ) };
        },
        .guard => guard: {
            if (try self.inlining.work.operand(frame.environment, op, 0) == .pack) {
                const source = op.getOperand(0) orelse return Error.MalformedModule;
                if (conv_types.definedBy(source, "church.real_widen") == null) return Error.MalformedModule;
                const held = try wideOperand(self, frame, op, 0);
                const lanes = try classified(self, frame, op, held.s);
                const positive = try emit.cmp(.gt, lanes[1], try emit.float(0));
                const exponent = try emit.select(positive, held.e, try emit.ei(0));
                break :guard try Value.fromLanes(&.{ lanes[0], lanes[1], exponent });
            }
            const lanes = try classified(self, frame, op, try linearOperand(self, frame, op, 0));
            const held = try linearPair(self, emit, lanes[1]);
            break :guard try Value.fromLanes(&.{ lanes[0], held.s, held.e });
        },
        .add, .mul, .div => binary: {
            const left = try activeWide(self, frame, try wideOperand(self, frame, op, 0), 0);
            const right = try activeWide(
                self,
                frame,
                try wideOperand(self, frame, op, 1),
                if (rule == .div) 1 else 0,
            );
            const helper: weight_owner.Helper = switch (rule) {
                .add => .sum,
                .mul => .product,
                else => .quotient,
            };
            const lanes = [_]*ir.Value{ left.s, left.e, right.s, right.e };
            break :binary try pair(try callPair(self, target, helper, &lanes));
        },
        .divide_linear => divide: {
            const divisor = try activeWide(self, frame, try wideOperand(self, frame, op, 1), 1);
            const dividend = try activeOperand(
                self,
                frame,
                try linearOperand(self, frame, op, 0),
                0,
            );
            const lanes = [_]*ir.Value{ dividend, divisor.s, divisor.e };
            const quotient = try callReal(self, target, .divide_linear, &lanes);
            try latchLost(self, frame, try becameZero(self, target, &.{dividend}, quotient));
            break :divide .{ .scalar = quotient };
        },
        .sqrt => root: {
            const held = try activeWide(self, frame, try wideOperand(self, frame, op, 0), 1);
            break :root try pair(try callPair(self, target, .root, &.{ held.s, held.e }));
        },
        .log => log: {
            const held = try activeWide(self, frame, try wideOperand(self, frame, op, 0), 1);
            const logged = try callReal(self, target, .logarithm, &.{ held.s, held.e });
            break :log .{ .scalar = logged };
        },
        .lgamma => gamma: {
            const held = try activeWide(self, frame, try wideOperand(self, frame, op, 0), 1);
            const joined = try join(self, target, held);
            try self.declareLgamma();
            break :gamma .{ .scalar = try self.place(target, try analyticOp(self.ir.ctx, target, .lgamma, joined)) };
        },
        .exp => exp: {
            const exponent = try activeOperand(
                self,
                frame,
                try linearOperand(self, frame, op, 0),
                0,
            );
            break :exp try pair(try callPair(self, target, .exponential, &.{exponent}));
        },
        .linear, .structural, .reduce => unreachable,
    };
    if (numericProducer(op.name.name, self.status.weights)) {
        try checkNumericResult(self, frame, try signature.keyOf(checked), value);
    }
    try self.inlining.work.bind(&frame.environment, result, value);
}

pub fn pair(wide: weight_owner.Wide) Error!Value {
    return Value.fromLanes(&.{ wide.s, wide.e });
}

pub fn linearPair(
    self: *Conversion,
    emit: weight_owner.Emit,
    x: *ir.Value,
) Error!weight_owner.Wide {
    const held = try emit.linear(x);
    self.status.linear_exponents[self.status.linear_written % linear_notes] = held.e;
    self.status.linear_written += 1;
    return held;
}

pub fn heldLinear(self: *const Conversion, e: *ir.Value) bool {
    const count = @min(self.status.linear_written, linear_notes);
    for (self.status.linear_exponents[0..count]) |noted| {
        if (noted == e) return true;
    }
    return false;
}

pub fn join(self: *Conversion, target: *ir.Block, wide: weight_owner.Wide) Error!*ir.Value {
    if (heldLinear(self, wide.e)) return wide.s;
    return callReal(self, target, .materialize, &.{ wide.s, wide.e });
}

pub fn callReal(
    self: *Conversion,
    target: *ir.Block,
    helper: weight_owner.Helper,
    lanes: []const *ir.Value,
) Error!*ir.Value {
    std.debug.assert(!helper.answersPair());
    try define(self, helper);
    const loc = ir.Location.getUnknown();
    const name = helper.symbol();
    const call = FuncDialect.CallOp.create(self.ir.ctx, loc, name, lanes, &.{self.ir.real}) catch
        return Error.OutOfMemory;
    return self.place(target, call.op);
}

pub fn callPair(
    self: *Conversion,
    target: *ir.Block,
    helper: weight_owner.Helper,
    lanes: []const *ir.Value,
) Error!weight_owner.Wide {
    if (self.lanes.arena_allocator != null) return laneCallPair(self, target, helper, lanes);
    std.debug.assert(helper.answersPair());
    try define(self, helper);
    var operands: [5]*ir.Value = undefined;
    operands[0] = self.ir.work;
    @memcpy(operands[1..][0..lanes.len], lanes);
    const loc = ir.Location.getUnknown();
    const passed = operands[0 .. 1 + lanes.len];
    const name = helper.symbol();
    const call = FuncDialect.CallOp.create(self.ir.ctx, loc, name, passed, &.{self.ir.real}) catch
        return Error.OutOfMemory;
    const s = try self.place(target, call.op);
    const emit = try self.weightEmit(target);
    const slot = self.status.weight_slot.?;
    const e = try self.loadWord(target, self.ir.work, slot.index);
    return .{ .s = s, .e = try emit.exponentOf(e) };
}

pub fn laneCallPair(
    self: *Conversion,
    target: *ir.Block,
    helper: weight_owner.Helper,
    lanes: []const *ir.Value,
) Error!weight_owner.Wide {
    std.debug.assert(helper.answersPair());
    try define(self, helper);
    if (self.lanes.arena_allocator != null) {
        const exponent = try self.nativeType(.exponent);
        const call = FuncDialect.CallOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            helper.symbol(),
            lanes,
            &.{ self.ir.real, exponent },
        ) catch return Error.OutOfMemory;
        target.addOperation(call.op) catch return Error.OutOfMemory;
        return .{ .s = call.op.getResult(0).?, .e = call.op.getResult(1).? };
    }
    var operands: [5]*ir.Value = undefined;
    operands[0] = self.ir.work;
    @memcpy(operands[1..][0..lanes.len], lanes);
    const loc = ir.Location.getUnknown();
    const passed = operands[0 .. 1 + lanes.len];
    const name = helper.symbol();
    const call = FuncDialect.CallOp.create(self.ir.ctx, loc, name, passed, &.{self.ir.real}) catch
        return Error.OutOfMemory;
    const s = try self.place(target, call.op);
    const emit = try self.weightEmit(target);
    const slot = self.status.weight_slot.?;
    const e = try self.loadWord(target, self.ir.work, slot.index);
    return .{ .s = s, .e = try emit.exponentOf(e) };
}

pub fn define(self: *Conversion, helper: weight_owner.Helper) Error!void {
    if (self.lanes.arena_allocator != null) return laneDefine(self, helper);
    if (self.status.helpers.contains(helper)) return;
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const answers_pair = helper.answersPair();
    if (answers_pair and self.status.weight_slot == null) {
        const word = (try self.reserve(1)).word;
        const position = std.math.cast(i64, word) orelse return Error.ShapeOverflow;
        const index = ArithDialect.ConstantOp.createInt(ctx, loc, self.ir.index, position) catch
            return Error.OutOfMemory;
        var operations = self.ir.entry.getOperations();
        const head = operations.next() orelse return Error.MalformedModule;
        self.ir.entry.insertBefore(index.op, head) catch return Error.OutOfMemory;
        self.status.weight_slot = .{ .word = word, .index = index.getResult() };
    }
    var inputs: [5]ir.Type = undefined;
    const first: usize = @intFromBool(answers_pair);
    if (answers_pair) inputs[0] = self.ir.work.type;
    const lanes = helper.operands();
    for (lanes, inputs[first..][0..lanes.len]) |lane, *typ| typ.* = try self.nativeType(lane);
    const types = inputs[0 .. first + lanes.len];
    const name = helper.symbol();
    const function = FuncDialect.FuncOp.create(ctx, loc, name, types, &.{self.ir.real}) catch
        return Error.OutOfMemory;
    ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
    self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
    const block = function.getEntryBlock();
    const arguments = block.arguments.items;
    const emit = try self.weightEmit(block);
    const returned = switch (try emit.helper(helper, arguments[first..])) {
        .pair => |wide| pair: {
            const slot = try self.indexConstant(block, self.status.weight_slot.?.word);
            try self.storeWord(block, try emit.wordOf(wide.e), arguments[0], slot);
            break :pair wide.s;
        },
        .real => |x| x,
    };
    const ret = FuncDialect.ReturnOp.create(ctx, loc, &.{returned}) catch
        return Error.OutOfMemory;
    block.addOperation(ret.op) catch return Error.OutOfMemory;
    self.status.helpers.insert(helper);
}

pub fn laneDefine(self: *Conversion, helper: weight_owner.Helper) Error!void {
    if (self.status.helpers.contains(helper)) return;
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const lane_program = self.lanes.arena_allocator != null;
    const answers_pair = helper.answersPair() and !lane_program;
    if (answers_pair and self.status.weight_slot == null) {
        const word = (try self.reserve(1)).word;
        const position = std.math.cast(i64, word) orelse return Error.ShapeOverflow;
        const index = ArithDialect.ConstantOp.createInt(ctx, loc, self.ir.index, position) catch
            return Error.OutOfMemory;
        var operations = self.ir.entry.getOperations();
        const head = operations.next() orelse return Error.MalformedModule;
        self.ir.entry.insertBefore(index.op, head) catch return Error.OutOfMemory;
        self.status.weight_slot = .{ .word = word, .index = index.getResult() };
    }
    var inputs: [5]ir.Type = undefined;
    const first: usize = @intFromBool(answers_pair);
    if (answers_pair) inputs[0] = self.ir.work.type;
    const lanes = helper.operands();
    for (lanes, inputs[first..][0..lanes.len]) |lane, *typ| typ.* = try self.nativeType(lane);
    const types = inputs[0 .. first + lanes.len];
    const name = helper.symbol();
    const exponent = try self.nativeType(.exponent);
    const pair_results = [_]ir.Type{ self.ir.real, exponent };
    const results: []const ir.Type = if (lane_program and helper.answersPair())
        &pair_results
    else
        pair_results[0..1];
    const function = FuncDialect.FuncOp.create(ctx, loc, name, types, results) catch
        return Error.OutOfMemory;
    ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
    self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
    const block = function.getEntryBlock();
    const arguments = block.arguments.items;
    const emit = try self.weightEmit(block);
    const answer = if (lane_program) try emit.whole(helper, arguments[first..]) else try emit.helper(helper, arguments[first..]);
    if (lane_program and answer == .pair) {
        const ret = FuncDialect.ReturnOp.create(ctx, loc, &.{ answer.pair.s, answer.pair.e }) catch
            return Error.OutOfMemory;
        block.addOperation(ret.op) catch return Error.OutOfMemory;
        self.status.helpers.insert(helper);
        return;
    }
    const returned = switch (answer) {
        .pair => |wide| pair: {
            const slot = try self.indexConstant(block, self.status.weight_slot.?.word);
            try self.storeWord(block, try emit.wordOf(wide.e), arguments[0], slot);
            break :pair wide.s;
        },
        .real => |x| x,
    };
    const ret = FuncDialect.ReturnOp.create(ctx, loc, &.{returned}) catch
        return Error.OutOfMemory;
    block.addOperation(ret.op) catch return Error.OutOfMemory;
    self.status.helpers.insert(helper);
}

pub fn linearOperand(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    index: usize,
) Error!*ir.Value {
    const value = try self.inlining.work.scalar(frame.environment, op, index);
    if (!value.type.eql(self.ir.real)) return Error.MalformedModule;
    return value;
}

pub fn wideOperand(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    index: usize,
) Error!weight_owner.Wide {
    const pack = switch (try self.inlining.work.operand(frame.environment, op, index)) {
        .pack => |pack| pack,
        else => return Error.MalformedModule,
    };
    if (pack.len != 2 or !pack.items[0].type.eql(self.ir.real)) return Error.MalformedModule;
    const exponent = try self.nativeType(.exponent);
    if (!pack.items[1].type.eql(exponent)) return Error.MalformedModule;
    return .{ .s = pack.items[0], .e = pack.items[1] };
}

pub fn widen(
    self: *Conversion,
    target: *ir.Block,
    key: []const u8,
    linear: []const *ir.Value,
) Error!Value {
    const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
    if (flat.len == linear.len) return Value.fromLanes(linear);
    const emit = try self.weightEmit(target);
    var lanes: [max_components]*ir.Value = undefined;
    var cursor: usize = 0;
    for (linear) |lane| {
        if (cursor == flat.len) return Error.MalformedModule;
        if (flat.wide(cursor)) {
            const held = try linearPair(self, emit, lane);
            lanes[cursor], lanes[cursor + 1] = .{ held.s, held.e };
            cursor += 2;
        } else {
            lanes[cursor] = lane;
            cursor += 1;
        }
    }
    if (cursor != flat.len) return Error.MalformedModule;
    return Value.fromLanes(lanes[0..cursor]);
}

pub fn narrow(
    self: *Conversion,
    target: *ir.Block,
    key: []const u8,
    wide: []const *ir.Value,
    output: *[max_components]*ir.Value,
) Error![]*ir.Value {
    const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
    if (wide.len != flat.len) return Error.MalformedModule;
    var cursor: usize = 0;
    var count: usize = 0;
    for (0..flat.len) |_| {
        if (cursor == flat.len) break;
        if (flat.wide(cursor)) {
            output[count] = try join(
                self,
                target,
                .{ .s = wide[cursor], .e = wide[cursor + 1] },
            );
            cursor += 2;
        } else {
            output[count] = wide[cursor];
            cursor += 1;
        }
        count += 1;
    }
    return output[0..count];
}

pub fn executionOpen(self: *Conversion, frame: *const Frame) Error!?*ir.Value {
    if (frame.discharged) return null;
    const target = frame.target;
    const reason_open = if (frame.latched) |held|
        try reasonOpen(self, target, held)
    else if (self.ir.workspace.status != null)
        try statusOpen(self, target)
    else
        null;
    var active = frame.stepping;
    for ([_]?*ir.Value{ frame.live, reason_open }) |predicate| {
        if (predicate) |mask| {
            active = if (active) |previous| try self.both(target, previous, mask) else mask;
        }
    }
    return active;
}

pub fn activeOperand(
    self: *Conversion,
    frame: *Frame,
    value: *ir.Value,
    fallback: f64,
) Error!*ir.Value {
    const target = frame.target;
    const active = (try executionOpen(self, frame)) orelse return value;
    const safe = try self.realConstant(target, fallback);
    return self.place(target, (ArithDialect.SelectOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        active,
        value,
        safe,
    ) catch return Error.OutOfMemory).op);
}

pub fn activeWide(
    self: *Conversion,
    frame: *Frame,
    value: weight_owner.Wide,
    fallback: f64,
) Error!weight_owner.Wide {
    const active = (try executionOpen(self, frame)) orelse return value;
    const exponent = try self.place(frame.target, (ArithDialect.SelectOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        active,
        value.e,
        try self.emptyLane(frame.target, .exponent, false),
    ) catch return Error.OutOfMemory).op);
    return .{ .s = try activeOperand(self, frame, value.s, fallback), .e = exponent };
}

pub fn checkNumericResult(
    self: *Conversion,
    frame: *Frame,
    key: []const u8,
    value: Value,
) Error!void {
    if (!signature.realLeaf(key)) return;
    if (self.lanes.arena_allocator != null and frame.latched == null) return;
    if (frame.discharged and self.status.discharge == .fold) return;
    const target = frame.target;
    var storage: [max_components]*ir.Value = undefined;
    const lanes = try value.flatten(&storage);
    const wide = weight_owner.weighted(key, self.status.weights);
    if (lanes.len != @as(usize, if (wide) 2 else 1)) return Error.MalformedModule;
    const number = lanes[0];
    var valid = try numericValid(self, target, signature.Numeric.of(key).?, number);
    if (wide) {
        const bound = weight_owner.exponent_bound;
        const exponent = try self.nativeType(.exponent);
        const low = try self.place(target, (ArithDialect.ConstantOp.createInt(
            self.ir.ctx,
            ir.Location.getUnknown(),
            exponent,
            -bound,
        ) catch return Error.OutOfMemory).op);
        const high = try self.place(target, (ArithDialect.ConstantOp.createInt(
            self.ir.ctx,
            ir.Location.getUnknown(),
            exponent,
            bound,
        ) catch return Error.OutOfMemory).op);
        const exponent_valid = try self.both(
            target,
            try self.compareLanes(target, .sgt, lanes[1], low),
            try self.compareLanes(target, .slt, lanes[1], high),
        );
        valid = try self.both(target, valid, exponent_valid);
        frame.checked = number;
        frame.checked_numeric = signature.Numeric.of(key).?;
    }
    try latchStatus(self, frame, valid, .numerical);
}

pub fn numericValid(
    self: *Conversion,
    target: *ir.Block,
    numeric: signature.Numeric,
    value: *ir.Value,
) Error!*ir.Value {
    const zero = try self.realConstant(target, 0);
    const most = try self.realConstant(target, std.math.inf(f64));
    const low = switch (numeric) {
        .real, .nonzero => {
            const size = try self.place(target, (ArithDialect.AbsOp.create(
                self.ir.ctx,
                ir.Location.getUnknown(),
                value,
            ) catch return Error.OutOfMemory).op);
            const finite = try self.compareLanes(target, .lt, size, most);
            if (numeric == .real) return finite;
            return self.both(target, finite, try self.compareLanes(target, .ne, value, zero));
        },
        .nnreal, .interval => try self.compareLanes(target, .ge, value, zero),
        .positive => try self.compareLanes(target, .gt, value, zero),
        .above_minus_one => try self.compareLanes(target, .gt, value, try self.realConstant(target, -1)),
    };
    const high = if (numeric == .interval)
        try self.compareLanes(target, .le, value, try self.realConstant(target, 1))
    else
        try self.compareLanes(target, .lt, value, most);
    return self.both(target, low, high);
}

pub fn storedValid(
    self: *Conversion,
    target: *ir.Block,
    layout: *const signature.Layout,
    node_index: usize,
    base: usize,
    lanes: []const *ir.Value,
) Error!*ir.Value {
    return storedLeaves(self, target, .numeric, layout, node_index, base, lanes, null);
}

pub fn storedLeaves(
    self: *Conversion,
    target: *ir.Block,
    check: LeafCheck,
    layout: *const signature.Layout,
    node_index: usize,
    base: usize,
    lanes: []const *ir.Value,
    lost: ?*ir.Value,
) Error!*ir.Value {
    const node = layout.nodes[node_index];
    switch (node.tag) {
        .real => return switch (check) {
            .numeric => numericValid(self, target, node.numeric, lanes[base]),
            .exact_zero => self.eitherLane(
                target,
                try self.compareLanes(
                    target,
                    .ne,
                    lanes[base],
                    try self.realConstant(target, 0),
                ),
                try self.place(target, (ArithDialect.NotOp.create(
                    self.ir.ctx,
                    ir.Location.getUnknown(),
                    lost orelse return Error.MalformedModule,
                ) catch return Error.OutOfMemory).op),
            ),
        },
        .product, .sum => {
            const left = layout.nodes[node_index + 1];
            const offset: usize = @intFromBool(node.tag == .sum);
            const first = try storedLeaves(
                self,
                target,
                check,
                layout,
                node_index + 1,
                base + offset,
                lanes,
                lost,
            );
            const second = try storedLeaves(
                self,
                target,
                check,
                layout,
                node_index + 1 + left.span,
                base + offset + @as(usize, @intCast(left.lanes)),
                lanes,
                lost,
            );
            return if (node.tag == .sum)
                self.choose(target, lanes[base], second, first)
            else
                self.bothLanes(target, first, second);
        },
        .tensor => return Error.MalformedModule,
        .unit, .natural, .boolean, .coordinate, .data => return zeroLane(
            self.ir.ctx,
            target,
            .boolean,
            true,
        ),
    }
}

const WideCheck = struct { valid: *ir.Value, next: usize };

fn wideF32LeafValid(
    self: *Conversion,
    target: *ir.Block,
    domain: signature.Numeric,
    weight: weight_owner.Wide,
    lost: ?*ir.Value,
) Error!*ir.Value {
    const emit = try self.weightEmit(target);
    const c = try emit.canonical(&.{ weight.s, weight.e });
    const s_valid = try numericValid(self, target, domain, c.s);
    const not_over = try self.compareLanes(target, .sle, c.e, try emit.ei(1023));
    const in_f64_min = try self.compareLanes(target, .sge, c.e, try emit.ei(-1074));
    const is_zero = try self.compareLanes(target, .eq, c.s, try self.realConstant(target, 0));
    const not_under = if (domain == .positive)
        in_f64_min
    else
        try self.eitherLane(target, is_zero, in_f64_min);
    var ok = try self.bothLanes(target, s_valid, try self.bothLanes(target, not_over, not_under));
    if (lost) |lost_val| {
        const not_lost = try self.eitherLane(
            target,
            try self.compareLanes(target, .ne, c.s, try self.realConstant(target, 0)),
            try self.place(target, (ArithDialect.NotOp.create(
                self.ir.ctx,
                ir.Location.getUnknown(),
                lost_val,
            ) catch return Error.OutOfMemory).op),
        );
        ok = try self.bothLanes(target, ok, not_lost);
    }
    return ok;
}

fn wideF32StoredValid(
    self: *Conversion,
    target: *ir.Block,
    layout: *const signature.Layout,
    node_index: usize,
    base: usize,
    lanes: []const *ir.Value,
    lost: ?*ir.Value,
) Error!WideCheck {
    const node = layout.nodes[node_index];
    switch (node.tag) {
        .real => {
            if (node.numeric == .nnreal or node.numeric == .positive) {
                return .{
                    .valid = try wideF32LeafValid(self, target, node.numeric, .{ .s = lanes[base], .e = lanes[base + 1] }, lost),
                    .next = base + 2,
                };
            }
            var ok = try numericValid(self, target, node.numeric, lanes[base]);
            if (lost) |lost_val| {
                const not_lost = try self.eitherLane(
                    target,
                    try self.compareLanes(target, .ne, lanes[base], try self.realConstant(target, 0)),
                    try self.place(target, (ArithDialect.NotOp.create(
                        self.ir.ctx,
                        ir.Location.getUnknown(),
                        lost_val,
                    ) catch return Error.OutOfMemory).op),
                );
                ok = try self.bothLanes(target, ok, not_lost);
            }
            return .{ .valid = ok, .next = base + 1 };
        },
        .product, .sum => {
            const left = layout.nodes[node_index + 1];
            const offset: usize = @intFromBool(node.tag == .sum);
            const first = try wideF32StoredValid(self, target, layout, node_index + 1, base + offset, lanes, lost);
            const second = try wideF32StoredValid(self, target, layout, node_index + 1 + left.span, first.next, lanes, lost);
            const valid = if (node.tag == .sum)
                try self.choose(target, lanes[base], second.valid, first.valid)
            else
                try self.bothLanes(target, first.valid, second.valid);
            return .{ .valid = valid, .next = second.next };
        },
        .tensor => return Error.MalformedModule,
        .unit => return .{ .valid = try zeroLane(self.ir.ctx, target, .boolean, true), .next = base },
        .natural, .boolean, .coordinate, .data => return .{
            .valid = try zeroLane(self.ir.ctx, target, .boolean, true),
            .next = base + @as(usize, @intCast(node.lanes)),
        },
    }
}

pub fn storedValue(
    self: *Conversion,
    frame: *Frame,
    key: []const u8,
    value: Value,
    reader: Reader,
) Error!Value {
    if (!self.statused()) return value;
    if (frame.discharged) return value;
    switch (value) {
        .view, .closure, .leaves => {
            if (reader == .caller and value == .leaves) {
                const failed = try joinFailed(self, frame.target, key, value);
                try latchStatus(self, frame, try self.compareLanes(frame.target, .eq, failed, try self.naturalConstant(frame.target, 0)), .numerical);
            }
            if (reader == .caller and (try signature.layoutOf(self.scratch(), key)).holdsReal()) {
                try latchStatus(self, frame, try self.place(frame.target, (ArithDialect.NotOp.create(
                    self.ir.ctx,
                    ir.Location.getUnknown(),
                    try lostHeld(self, frame),
                ) catch return Error.OutOfMemory).op), .numerical);
            }
            return value;
        },
        else => {},
    }
    const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
    var storage: [max_components]*ir.Value = undefined;
    const wide = try value.flatten(&storage);
    if (wide.len != flat.len) return Error.MalformedModule;
    var needed = false;
    for (0..flat.len) |i| {
        if (flat.wide(i) and !heldLinear(self, wide[i + 1])) needed = true;
    }
    const wide_f32_boundary = self.ir.precision == .f32 and self.status.weights == .wide;
    if (reader == .caller and !wide_f32_boundary) {
        var answer_words: [max_components]*ir.Value = undefined;
        const held = try narrow(self, frame.target, key, wide, &answer_words);
        const answer_layout = try signature.layoutOf(self.scratch(), key);
        try latchStatus(self, frame, try storedLeaves(
            self,
            frame.target,
            .exact_zero,
            &answer_layout,
            0,
            0,
            held,
            try lostHeld(self, frame),
        ), .numerical);
    }
    if (!needed) {
        if (reader == .caller and wide_f32_boundary) {
            const answer_layout = try signature.layoutOf(self.scratch(), key);
            const checked = try wideF32StoredValid(self, frame.target, &answer_layout, 0, 0, wide, try lostHeld(self, frame));
            try latchStatus(self, frame, checked.valid, .numerical);
        }
        return value;
    }
    var safe: [max_components]*ir.Value = undefined;
    @memcpy(safe[0..wide.len], wide);
    for (0..flat.len) |i| {
        if (flat.wide(i)) {
            const pair_value = try activeWide(
                self,
                frame,
                .{ .s = wide[i], .e = wide[i + 1] },
                0,
            );
            safe[i] = pair_value.s;
            safe[i + 1] = pair_value.e;
        }
    }
    if (reader == .call) {
        if (wide.len == 2 and frame.checked == wide[0] and
            signature.Numeric.of(key) == frame.checked_numeric)
        {
            return Value.fromLanes(safe[0..wide.len]);
        }
        const memory = try self.layoutOf(key);
        try latchStatus(
            self,
            frame,
            try storedValid(self, frame.target, &memory, 0, 0, safe[0..wide.len]),
            .numerical,
        );
        return Value.fromLanes(safe[0..wide.len]);
    }
    if (wide_f32_boundary) {
        const layout = try signature.layoutOf(self.scratch(), key);
        const checked = try wideF32StoredValid(self, frame.target, &layout, 0, 0, safe[0..wide.len], try lostHeld(self, frame));
        try latchStatus(self, frame, checked.valid, .numerical);
        return Value.fromLanes(safe[0..wide.len]);
    }
    var joined: [max_components]*ir.Value = undefined;
    const linear = try narrow(self, frame.target, key, safe[0..wide.len], &joined);
    const layout = try signature.layoutOf(self.scratch(), key);
    const lost = try joinedLost(self, frame.target, &flat, safe[0..wide.len], linear);
    const valid = try self.bothLanes(
        frame.target,
        try storedValid(self, frame.target, &layout, 0, 0, linear),
        try self.place(frame.target, (ArithDialect.NotOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            lost,
        ) catch return Error.OutOfMemory).op),
    );
    try latchStatus(self, frame, valid, .numerical);
    return widen(self, frame.target, key, linear);
}

pub fn joinedLost(
    self: *Conversion,
    target: *ir.Block,
    flat: *const weight_owner.Flat,
    wide: []const *ir.Value,
    linear: []const *ir.Value,
) Error!*ir.Value {
    var lost = try self.emptyLane(target, .boolean, false);
    var cursor: usize = 0;
    var count: usize = 0;
    while (cursor < flat.len) : (count += 1) {
        if (!flat.wide(cursor)) {
            cursor += 1;
            continue;
        }
        lost = try self.eitherLane(
            target,
            lost,
            try becameZero(self, target, &.{wide[cursor]}, linear[count]),
        );
        cursor += 2;
    }
    return lost;
}

pub fn joinFailed(self: *Conversion, target: *ir.Block, key: []const u8, value: Value) Error!*ir.Value {
    const loc = ir.Location.getUnknown();
    const none = try self.naturalConstant(target, 0);
    if (!try self.weighted(key)) return none;
    if (!self.leafy(key)) {
        const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
        var storage: [max_components]*ir.Value = undefined;
        const wide = try value.flatten(&storage);
        const layout = try signature.layoutOf(self.scratch(), key);
        if (self.ir.precision == .f32 and self.status.weights == .wide) {
            const checked = try wideF32StoredValid(self, target, &layout, 0, 0, wide, null);
            return self.choose(target, checked.valid, none, try self.naturalConstant(target, 1));
        }
        var joined: [max_components]*ir.Value = undefined;
        const linear = try narrow(self, target, key, wide, &joined);
        const fine = try self.both(
            target,
            try storedValid(self, target, &layout, 0, 0, linear),
            try self.place(target, (ArithDialect.NotOp.create(
                self.ir.ctx,
                loc,
                try joinedLost(self, target, &flat, wide, linear),
            ) catch return Error.OutOfMemory).op),
        );
        return self.choose(target, fine, none, try self.naturalConstant(target, 1));
    }
    const lanes = try value.allocated(self.scratch());

    if (try signature.tensorOf(self.scratch(), key)) |tensor| {
        const axes = tensor.shape.axes();
        const arena = self.lanes.arena_allocator orelse return Error.MalformedModule;
        const dims = arena.alloc(i64, axes.len) catch return Error.OutOfMemory;
        for (dims, axes) |*dim, axis| dim.* = @intCast(axis);
        const flags = accy.choir.accyTensorType(self.ir.ctx, .u64, dims) catch
            return Error.OutOfMemory;
        const map = try self.openMap(target, axes, &.{flags});
        const body = map.getBody();
        const entry = try self.readEntry(body, lanes, body.arguments.items, tensor.element);
        const flag = try joinFailed(self, body, tensor.element, entry);
        body.addOperation((LaneDialect.YieldOp.create(self.ir.ctx, loc, &.{flag}) catch
            return Error.OutOfMemory).op) catch return Error.OutOfMemory;
        return self.place(target, (LaneDialect.ReduceOp.create(
            self.ir.ctx,
            loc,
            map.op.getResult(0).?,
            none,
            "max",
        ) catch return Error.OutOfMemory).op);
    }
    const root = try signature.Root.of(key);
    const sum = root.is(.sum);
    if (!sum and !root.is(.product)) return Error.MalformedModule;
    const parts = root.children;
    const first: usize = @intFromBool(sum);
    const left_count = (try self.leavesIn(parts[0], &.{})).len;
    const left = try joinFailed(
        self,
        target,
        parts[0],
        try self.valueFrom(parts[0], lanes[first..][0..left_count]),
    );
    const right = try joinFailed(
        self,
        target,
        parts[1],
        try self.valueFrom(parts[1], lanes[first + left_count ..]),
    );
    if (sum) return self.choose(target, lanes[0], right, left);
    return self.place(target, (ArithDialect.OrOp.create(self.ir.ctx, loc, left, right) catch
        return Error.OutOfMemory).op);
}

pub fn emitGuard(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const lanes = try classified(self, frame, op, try linearOperand(self, frame, op, 0));
    try self.inlining.work.bind(&frame.environment, result, try Value.fromLanes(&lanes));
}

fn classified(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    number: *ir.Value,
) Error![2]*ir.Value {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    var kind = Guard.of(op.name.name) orelse return Error.MalformedModule;
    if (kind == .typed) {
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(result);
        const parts = try signature.split(key, .sum);
        if (!signature.isLeaf(parts[0], .unit)) return Error.MalformedModule;
        const numeric = signature.Numeric.of(parts[1]) orelse return Error.MalformedModule;
        kind = switch (numeric) {
            .real => .all,
            .nnreal => .nonnegative,
            .positive => .positive,
            .nonzero => .nonzero,
            .above_minus_one => .above_minus_one,
            .interval => .interval,
        };
    }
    const value = try activeOperand(self, frame, number, 0);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const layout = try signature.flatOf(self.scratch(), try signature.keyOf(result));
    if (layout.len != 2 or layout.kinds[0] != .boolean or layout.kinds[1] != .real)
        return Error.MalformedModule;
    if (kind != .above_minus_one and kind != .all) try refuseLostZero(self, frame, value);
    const zero = try self.realConstant(target, 0);
    const candidate = switch (kind) {
        .typed => unreachable,
        .all => try self.emptyLane(target, .boolean, true),
        .interval => try self.both(
            target,
            try self.orderedCompare(target, .ge, value, zero),
            try self.orderedCompare(target, .le, value, try self.realConstant(target, 1)),
        ),
        .positive => try self.orderedCompare(target, .gt, value, zero),
        .nonnegative => try self.orderedCompare(target, .ge, value, zero),
        .nonzero => nonzero: {
            const magnitude = ArithDialect.AbsOp.create(ctx, loc, value) catch
                return Error.OutOfMemory;
            const absolute = try self.place(target, magnitude.op);
            break :nonzero try self.orderedCompare(target, .gt, absolute, zero);
        },
        .above_minus_one => above: {
            const bound = try self.realConstant(target, -1);
            break :above try self.orderedCompare(target, .gt, value, bound);
        },
    };
    const finite = try self.both(target, try self.compareLanes(
        target,
        .gt,
        value,
        try self.realConstant(target, -std.math.inf(f64)),
    ), try self.compareLanes(
        target,
        .lt,
        value,
        try self.realConstant(target, std.math.inf(f64)),
    ));
    const tag = try self.both(target, candidate, finite);
    const kept = if (kind == .nonnegative)
        try self.orderedCompare(target, .gt, value, zero)
    else
        tag;
    const payload = ArithDialect.SelectOp.create(ctx, loc, kept, value, zero) catch
        return Error.OutOfMemory;
    const held = try self.place(target, payload.op);
    return .{ tag, held };
}
