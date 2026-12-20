const std = @import("std");
const context = @import("context.zig");
const inlining_mod = @import("inlining.zig");
const choir = @import("choir");
const accy = @import("accy");
const philox = @import("philox");
const draw_owner = @import("../draw.zig");
const signature = @import("../signature.zig");
const internal_layout = @import("../internal_layout.zig");
const weight_owner = @import("../weight.zig");

const conv_types = @import("types.zig");
const weight_status = @import("weight_status.zig");
const reduction_pass = @import("reduction.zig");
const data_closures = @import("data_closures.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const FuncDialect = choir.dialects.FuncDialect;
const ScfDialect = choir.dialects.ScfDialect;
const AccyDialect = accy.choir.AccyDialect;
const LaneDialect = accy.choir.lane.LaneDialect;

const Conversion = context.Conversion;
const viewOf = Conversion.viewOf;
const Frame = inlining_mod.Frame;

const Error = conv_types.Error;
const Words = conv_types.Words;
const Value = conv_types.Value;
const Store = conv_types.Store;
const Deferred = conv_types.Deferred;
const Reduction = conv_types.Reduction;
const Reason = conv_types.Reason;
const Occurrence = conv_types.Occurrence;
const MapFrame = conv_types.MapFrame;
const Turn = conv_types.Turn;
const Attempt = conv_types.Attempt;
const Image = conv_types.Image;
const max_components = conv_types.max_components;
const lost_flag = conv_types.lost_flag;
const map_key_codes = conv_types.map_key_codes;
const map_key_dead = conv_types.map_key_dead;
const map_key_never = conv_types.map_key_never;
const draw_sites = conv_types.draw_sites;
const draw_layout = conv_types.draw_layout;
const runningWord = conv_types.runningWord;
const maskOf = conv_types.maskOf;
const categoricalPositive = conv_types.categoricalPositive;
const declarationOf = conv_types.declarationOf;
const boundOf = conv_types.boundOf;
const firstAttempt = conv_types.firstAttempt;
const emitLoopCondition = conv_types.emitLoopCondition;
const loseExhausted = conv_types.loseExhausted;
const endLoop = conv_types.endLoop;
const place = conv_types.place;

pub fn lanePositiveTotal(self: *Conversion, frame: *Frame, shape: signature.Shape, value: Value) Error!*ir.Value {
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    const none = try self.naturalConstant(target, 0);
    if (shape.entries() == 0) return self.emptyLane(target, .boolean, false);
    const dims = try self.scratch().alloc(i64, shape.rank);
    for (shape.axes(), dims[0..shape.rank]) |axis, *dim| dim.* = @intCast(axis);
    const row = accy.choir.accyTensorType(self.ir.ctx, .u64, dims[0..shape.rank]) catch return Error.OutOfMemory;
    const map = try self.openMap(target, shape.axes(), &.{ row, row });
    const body = map.getBody();
    const lanes = try value.allocated(self.scratch());
    if (lanes.len != 1 and lanes.len != 2) return Error.MalformedModule;
    const entry = try self.readEntry(body, lanes, body.arguments.items, "nnreal");
    var storage: [max_components]*ir.Value = undefined;
    const parts = try entry.flatten(&storage);
    const checked = try wideParts(self, body, parts[0], if (parts.len == 2) parts[1] else try self.emptyLane(body, .exponent, false));
    body.addOperation((LaneDialect.YieldOp.create(self.ir.ctx, loc, &.{
        try self.wordOf(body, checked.failed, .boolean),
        try self.wordOf(body, checked.positive, .boolean),
    }) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    const failed = try self.place(target, (LaneDialect.ReduceOp.create(self.ir.ctx, loc, map.op.getResult(0).?, none, "max") catch return Error.OutOfMemory).op);
    const positive = try self.place(target, (LaneDialect.ReduceOp.create(self.ir.ctx, loc, map.op.getResult(1).?, none, "max") catch return Error.OutOfMemory).op);
    return self.both(target, try self.compareLanes(target, .eq, failed, none), try self.compareLanes(target, .ne, positive, none));
}

pub fn laneChain(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const inlining = self.inlining.work;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    if (op.getNumOperands() != 3 or op.getNumResults() != 1) return Error.MalformedModule;
    const root_operand = try inlining.operand(frame.environment, op, 0);
    if (root_operand == .flat_list) {
        return laneFlatChain(self, frame, op, root_operand.flat_list);
    }
    const image = self.lanes.image orelse return Error.TensorBesideMemory;
    const result = op.getResult(0).?;
    const root_key = try signature.keyOf(op.getOperand(0).?);
    const state_key = try signature.keyOf(result);
    if (!std.mem.eql(u8, state_key, try signature.keyOf(op.getOperand(1).?))) return Error.MalformedModule;
    const declaration = try declarationOf(self.scratch(), root_key, self.status.weights);
    if (declaration.sort_count != 1) return Error.DataChainBranchingRefused;
    var stepping: ?usize = null;
    for (declaration.slice(), 0..) |constructor, tag| {
        if (constructor.child_count == 0) continue;
        if (constructor.child_count != 1 or stepping != null) return Error.DataChainBranchingRefused;
        stepping = tag;
    }
    const tag = stepping orelse return Error.DataChainBranchingRefused;
    const constructor = declaration.slice()[tag];
    if (op.getNumRegions() != 1) return Error.DataChainRegionsMalformed;
    const entered = try data_closures.chainStep(op, 0);
    const field = try internal_layout.flatOf(self.scratch(), constructor.field, self.status.weights);
    if (field.len != constructor.field_lanes) return Error.MalformedModule;
    const root = try inlining.scalar(frame.environment, op, 0);
    const captured = try (try inlining.operand(frame.environment, op, 2)).allocated(self.scratch());
    const leaves = try self.leavesIn(state_key, &.{});
    const word_at = 2 + leaves.len;
    const count = word_at + @intFromBool(frame.latched != null);
    const initial = try self.scratch().alloc(*ir.Value, count);
    const types = try self.scratch().alloc(ir.Type, count);
    initial[0] = try self.naturalConstant(target, 0);
    initial[1] = root;
    types[0] = self.ir.natural;
    types[1] = self.ir.natural;
    const start = try (try inlining.operand(frame.environment, op, 1)).flatten(initial[2..word_at]);
    if (start.len != leaves.len) return Error.MalformedModule;
    for (leaves, types[2..word_at]) |leaf, *typ| typ.* = try self.leafType(leaf);
    if (frame.latched) |word| {
        initial[word_at] = word;
        types[word_at] = self.ir.natural;
    }
    const bound = image.capacity / constructor.width + 1;
    const turns = std.math.cast(i64, bound) orelse return Error.ShapeOverflow;
    const loop = ScfDialect.WhileOp.create(ctx, loc, initial, types) catch return Error.OutOfMemory;
    loop.op.setAttr(accy.choir.lane.bound_attr, ctx.getI64Attr(turns) catch
        return Error.OutOfMemory) catch return Error.OutOfMemory;
    target.addOperation(loop.op) catch return Error.OutOfMemory;
    const before = loop.getBeforeBlock();
    const asked = before.arguments.items;
    if (asked.len != count) return Error.MalformedModule;
    const found = try imageWord(self, before, image, asked[1], 0);
    const running = try self.place(before, (ArithDialect.CmpOp.create(
        ctx,
        loc,
        .eq,
        found,
        try self.naturalConstant(before, tag),
    ) catch return Error.OutOfMemory).op);
    before.addOperation((ScfDialect.ConditionOp.create(ctx, loc, running, asked) catch
        return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    const after = loop.getAfterBlock();
    const held = after.arguments.items;
    if (held.len != count) return Error.MalformedModule;
    const lanes = try self.scratch().alloc(*ir.Value, captured.len + field.len + leaves.len);
    @memcpy(lanes[0..captured.len], captured);
    for (field.slice(), lanes[captured.len..][0..field.len], 0..) |kind, *lane, position| {
        lane.* = try self.laneOf(after, try imageWord(self, after, image, held[1], 1 + position), kind);
    }
    @memcpy(lanes[captured.len + field.len ..], held[2..word_at]);
    const child = try imageWord(self, after, image, held[1], constructor.childAt(0));
    const following = try self.place(after, (ArithDialect.AddOp.create(ctx, loc, held[0], try self.naturalConstant(after, 1)) catch
        return Error.OutOfMemory).op);
    try inlining.pushTurn(
        .{ .body = entered.body, .environment = frame.environment },
        try self.valueFrom(entered.region.argument, lanes),
        after,
        try openTurn(self, after, held[0], bound, &.{ following, child }),
        if (frame.latched != null) held[word_at] else null,
    );
    const answer = try self.scratch().alloc(*ir.Value, leaves.len);
    for (answer, 2..) |*lane, index| lane.* = loop.op.getResult(index).?;
    if (frame.latched != null) frame.latched = loop.op.getResult(word_at).?;
    try inlining.bind(&frame.environment, result, try self.valueFrom(state_key, answer));
}

fn laneFlatChain(self: *Conversion, frame: *Frame, op: *ir.Operation, flat: conv_types.FlatList) Error!void {
    const ctx = self.ir.ctx;
    const inlining = self.inlining.work;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    const result = op.getResult(0).?;
    const state_key = try signature.keyOf(result);
    if (!std.mem.eql(u8, state_key, try signature.keyOf(op.getOperand(1).?))) return Error.MalformedModule;
    if (op.getNumRegions() != 1) return Error.DataChainRegionsMalformed;
    const entered = try data_closures.chainStep(op, 0);
    const captured = try (try inlining.operand(frame.environment, op, 2)).allocated(self.scratch());
    const leaves = try self.leavesIn(state_key, &.{});
    const word_at = 1 + leaves.len;
    const count = word_at + @intFromBool(frame.latched != null);
    const initial = try self.scratch().alloc(*ir.Value, count);
    const types = try self.scratch().alloc(ir.Type, count);
    initial[0] = try self.naturalConstant(target, 0);
    types[0] = self.ir.natural;
    const start = try (try inlining.operand(frame.environment, op, 1)).flatten(initial[1..word_at]);
    if (start.len != leaves.len) return Error.MalformedModule;
    for (leaves, types[1..word_at]) |leaf, *typ| typ.* = try self.leafType(leaf);
    if (frame.latched) |word| {
        initial[word_at] = word;
        types[word_at] = self.ir.natural;
    }
    const bound = flat.max_len + 1;
    const turns = std.math.cast(i64, bound) orelse return Error.ShapeOverflow;
    const loop = ScfDialect.WhileOp.create(ctx, loc, initial, types) catch return Error.OutOfMemory;
    loop.op.setAttr(accy.choir.lane.bound_attr, ctx.getI64Attr(turns) catch
        return Error.OutOfMemory) catch return Error.OutOfMemory;
    target.addOperation(loop.op) catch return Error.OutOfMemory;
    const before = loop.getBeforeBlock();
    const asked = before.arguments.items;
    if (asked.len != count) return Error.MalformedModule;
    const running = try self.place(before, (ArithDialect.CmpOp.create(
        ctx,
        loc,
        .ult,
        asked[0],
        flat.length,
    ) catch return Error.OutOfMemory).op);
    before.addOperation((ScfDialect.ConditionOp.create(ctx, loc, running, asked) catch
        return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    const after = loop.getAfterBlock();
    const held = after.arguments.items;
    if (held.len != count) return Error.MalformedModule;
    const elem_leaves_len = (try self.leavesIn(flat.elem_key, &.{})).len;
    const lanes = try self.scratch().alloc(*ir.Value, captured.len + elem_leaves_len + leaves.len);
    @memcpy(lanes[0..captured.len], captured);
    if (elem_leaves_len > 0) {
        const base = try self.place(after, (ArithDialect.MulOp.create(
            ctx,
            loc,
            held[0],
            try self.naturalConstant(after, flat.field_lanes),
        ) catch return Error.OutOfMemory).op);
        const elem_val = try readInternalWords(self, after, flat.elements, base, flat.elem_key);
        _ = try elem_val.flatten(lanes[captured.len..][0..elem_leaves_len]);
    }
    @memcpy(lanes[captured.len + elem_leaves_len ..], held[1..word_at]);
    const following = try self.place(after, (ArithDialect.AddOp.create(ctx, loc, held[0], try self.naturalConstant(after, 1)) catch
        return Error.OutOfMemory).op);
    try inlining.pushTurn(
        .{ .body = entered.body, .environment = frame.environment },
        try self.valueFrom(entered.region.argument, lanes),
        after,
        try openTurn(self, after, held[0], bound, &.{following}),
        if (frame.latched != null) held[word_at] else null,
    );
    const answer = try self.scratch().alloc(*ir.Value, leaves.len);
    for (answer, 1..) |*lane, index| lane.* = loop.op.getResult(index).?;
    if (frame.latched != null) frame.latched = loop.op.getResult(word_at).?;
    try inlining.bind(&frame.environment, result, try self.valueFrom(state_key, answer));
}

pub fn imageWord(self: *Conversion, target: *ir.Block, image: Image, handle: *ir.Value, offset: u64) Error!*ir.Value {
    return self.place(target, (LaneDialect.ReadOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        self.ir.input,
        &.{try self.wordAfter(target, handle, image.at + 1 + offset)},
        self.ir.natural,
    ) catch return Error.OutOfMemory).op);
}

pub fn laneFold(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const inlining = self.inlining.work;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const closure = switch (try inlining.operand(frame.environment, op, 0)) {
        .closure => |held| held,
        else => return Error.TensorBesideMemory,
    };
    const list_operand = try inlining.operand(frame.environment, op, 1);
    if (list_operand == .flat_list) {
        return laneFlatFold(self, frame, op, closure, list_operand.flat_list);
    }
    const list = switch (list_operand) {
        .list => |held| held,
        else => return Error.TensorBesideMemory,
    };
    const length = try signature.total(list.length(), 1);
    const turns = std.math.cast(i64, length) orelse return Error.MalformedModule;
    if (closure.body.arguments.items.len != 1) return Error.MalformedModule;
    const layer_key = try signature.keyOf(closure.body.arguments.items[0]);
    const leaves = try self.leavesIn(key, &.{});
    const word_at = 1 + leaves.len;
    const count = word_at + @intFromBool(frame.latched != null);
    const initial = try self.scratch().alloc(*ir.Value, count);
    const types = try self.scratch().alloc(ir.Type, count);
    initial[0] = try self.naturalConstant(target, 0);
    types[0] = self.ir.natural;
    for (leaves, initial[1..word_at], types[1..word_at]) |leaf, *lane, *typ| {
        lane.* = try self.zeroLeaf(target, leaf);
        typ.* = try self.leafType(leaf);
    }
    if (frame.latched) |word| {
        initial[word_at] = word;
        types[word_at] = self.ir.natural;
    }
    const loop = ScfDialect.WhileOp.create(ctx, loc, initial, types) catch return Error.OutOfMemory;
    loop.op.setAttr(accy.choir.lane.bound_attr, ctx.getI64Attr(turns) catch
        return Error.OutOfMemory) catch return Error.OutOfMemory;
    target.addOperation(loop.op) catch return Error.OutOfMemory;
    const before = loop.getBeforeBlock();
    const asked = before.arguments.items;
    if (asked.len != count) return Error.MalformedModule;
    const running = try self.place(before, (ArithDialect.CmpOp.create(
        ctx,
        loc,
        .lt,
        asked[0],
        try self.naturalConstant(before, length),
    ) catch return Error.OutOfMemory).op);
    before.addOperation((ScfDialect.ConditionOp.create(ctx, loc, running, asked) catch
        return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    const after = loop.getAfterBlock();
    const held = after.arguments.items;
    if (held.len != count) return Error.MalformedModule;
    const counter = held[0];
    const width = if (list.positions) |shape| shape.rank else if (list.head) |head| try head.element.laneCount() else 0;
    const lanes = try self.scratch().alloc(*ir.Value, 1 + width + leaves.len);
    const zero = try self.naturalConstant(after, 0);
    const empty = try self.place(after, (ArithDialect.CmpOp.create(ctx, loc, .eq, counter, zero) catch
        return Error.OutOfMemory).op);
    lanes[0] = try self.choose(
        after,
        empty,
        try self.emptyLane(after, .boolean, false),
        try self.emptyLane(after, .boolean, true),
    );
    if (width != 0) {
        const element = lanes[1..][0..width];
        var next = list.head;
        if (list.positions) |shape| {
            try conv_types.WrittenList.coordinates(shape, .{ .words = self.words(), .block = after }, counter, element);
        } else if (list.head) |head| {
            _ = try head.element.flatten(element);
            next = head.rest;
        }
        const other = try self.scratch().alloc(*ir.Value, width);
        while (next) |cell| : (next = cell.rest) {
            if (try cell.element.laneCount() != width) return Error.MalformedModule;
            _ = try cell.element.flatten(other);
            var same = true;
            for (element, other) |chosen, lane| same = same and chosen == lane;
            if (same) continue;
            const here = try self.place(after, (ArithDialect.CmpOp.create(
                ctx,
                loc,
                .eq,
                counter,
                try self.naturalConstant(after, cell.length),
            ) catch return Error.OutOfMemory).op);
            for (element, other) |*chosen, lane| {
                if (!chosen.*.type.eql(lane.type)) return Error.MalformedModule;
                chosen.* = try self.choose(after, here, lane, chosen.*);
            }
        }
    }
    @memcpy(lanes[1 + width ..], held[1..word_at]);
    const next = try self.place(after, (ArithDialect.AddOp.create(
        ctx,
        loc,
        counter,
        try self.naturalConstant(after, 1),
    ) catch return Error.OutOfMemory).op);
    try inlining.pushTurn(
        closure,
        try self.valueFrom(layer_key, lanes),
        after,
        try openTurn(self, after, counter, @intCast(turns), &.{next}),
        if (frame.latched != null) held[word_at] else null,
    );
    const answer = try self.scratch().alloc(*ir.Value, leaves.len);
    for (answer, 1..) |*lane, index| lane.* = loop.op.getResult(index).?;
    if (frame.latched != null) frame.latched = loop.op.getResult(word_at).?;
    try inlining.bind(&frame.environment, result, try self.valueFrom(key, answer));
}

pub fn turnYield(
    self: *Conversion,
    target: *ir.Block,
    turn: Turn,
    value: Value,
    latched: ?*ir.Value,
) Error!void {
    self.lanes.occurrence = turn.occurrence;
    const ahead = turn.next.len;
    const width = try value.laneCount();
    const lanes = try self.scratch().alloc(*ir.Value, ahead + width + 1);
    @memcpy(lanes[0..ahead], turn.next);
    _ = try value.flatten(lanes[ahead..][0..width]);
    if (latched) |word| lanes[ahead + width] = word;
    try endLoop(self.ir.ctx, target, lanes[0 .. ahead + width + @intFromBool(latched != null)]);
}

pub fn openTurn(self: *Conversion, target: *ir.Block, counter: *ir.Value, turns: u64, next: []const *ir.Value) Error!Turn {
    const outer = self.lanes.occurrence;
    self.lanes.occurrence = try occurrenceAfter(self, target, outer, counter, turns);
    return .{ .next = try self.scratch().dupe(*ir.Value, next), .occurrence = outer };
}

fn laneFlatFold(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    closure: conv_types.Closure,
    flat: conv_types.FlatList,
) Error!void {
    const ctx = self.ir.ctx;
    const inlining = self.inlining.work;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const max_turns = std.math.add(u64, flat.max_len, 1) catch return Error.MalformedModule;
    const turns = std.math.cast(i64, max_turns) orelse return Error.MalformedModule;
    if (closure.body.arguments.items.len != 1) return Error.MalformedModule;
    const layer_key = try signature.keyOf(closure.body.arguments.items[0]);
    const leaves = try self.leavesIn(key, &.{});
    const word_at = 1 + leaves.len;
    const count = word_at + @intFromBool(frame.latched != null);
    const initial = try self.scratch().alloc(*ir.Value, count);
    const types = try self.scratch().alloc(ir.Type, count);
    initial[0] = try self.naturalConstant(target, 0);
    types[0] = self.ir.natural;
    for (leaves, initial[1..word_at], types[1..word_at]) |leaf, *lane, *typ| {
        lane.* = try self.zeroLeaf(target, leaf);
        typ.* = try self.leafType(leaf);
    }
    if (frame.latched) |word| {
        initial[word_at] = word;
        types[word_at] = self.ir.natural;
    }
    const loop = ScfDialect.WhileOp.create(ctx, loc, initial, types) catch return Error.OutOfMemory;
    loop.op.setAttr(accy.choir.lane.bound_attr, ctx.getI64Attr(turns) catch
        return Error.OutOfMemory) catch return Error.OutOfMemory;
    target.addOperation(loop.op) catch return Error.OutOfMemory;
    const before = loop.getBeforeBlock();
    const asked = before.arguments.items;
    if (asked.len != count) return Error.MalformedModule;
    const running = try self.place(before, (ArithDialect.CmpOp.create(
        ctx,
        loc,
        .ule,
        asked[0],
        flat.length,
    ) catch return Error.OutOfMemory).op);
    before.addOperation((ScfDialect.ConditionOp.create(ctx, loc, running, asked) catch
        return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    const after = loop.getAfterBlock();
    const held = after.arguments.items;
    if (held.len != count) return Error.MalformedModule;
    const counter = held[0];
    const elem_leaves_len = (try self.leavesIn(flat.elem_key, &.{})).len;
    const lanes = try self.scratch().alloc(*ir.Value, 1 + elem_leaves_len + leaves.len);
    const zero = try self.naturalConstant(after, 0);
    const empty = try self.place(after, (ArithDialect.CmpOp.create(ctx, loc, .eq, counter, zero) catch
        return Error.OutOfMemory).op);
    lanes[0] = try self.choose(
        after,
        empty,
        try self.emptyLane(after, .boolean, false),
        try self.emptyLane(after, .boolean, true),
    );
    if (elem_leaves_len > 0) {
        const diff = try self.place(after, (ArithDialect.SubOp.create(ctx, loc, flat.length, counter) catch
            return Error.OutOfMemory).op);
        const safe_idx = try self.choose(after, empty, zero, diff);
        const base = try self.place(after, (ArithDialect.MulOp.create(
            ctx,
            loc,
            safe_idx,
            try self.naturalConstant(after, flat.field_lanes),
        ) catch return Error.OutOfMemory).op);
        const elem_val = try readInternalWords(self, after, flat.elements, base, flat.elem_key);
        _ = try elem_val.flatten(lanes[1..][0..elem_leaves_len]);
    }
    @memcpy(lanes[1 + elem_leaves_len ..], held[1..word_at]);
    const next = try self.place(after, (ArithDialect.AddOp.create(
        ctx,
        loc,
        counter,
        try self.naturalConstant(after, 1),
    ) catch return Error.OutOfMemory).op);
    const dyn_turns = try self.place(after, (ArithDialect.AddOp.create(
        ctx,
        loc,
        flat.length,
        try self.naturalConstant(after, 1),
    ) catch return Error.OutOfMemory).op);
    const outer = self.lanes.occurrence;
    self.lanes.occurrence = try occurrenceAfterDynamic(self, after, outer, counter, dyn_turns, max_turns);
    try inlining.pushTurn(
        closure,
        try self.valueFrom(layer_key, lanes),
        after,
        .{ .next = try self.scratch().dupe(*ir.Value, &.{next}), .occurrence = outer },
        if (frame.latched != null) held[word_at] else null,
    );
    const answer = try self.scratch().alloc(*ir.Value, leaves.len);
    for (answer, 1..) |*lane, index| lane.* = loop.op.getResult(index).?;
    if (frame.latched != null) frame.latched = loop.op.getResult(word_at).?;
    try inlining.bind(&frame.environment, result, try self.valueFrom(key, answer));
}

pub fn laneEmitPair(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const inlining = self.inlining.work;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const first = try inlining.operand(frame.environment, op, 0);
    const second = try inlining.operand(frame.environment, op, 1);
    if (first == .closure or first == .pair or second == .closure or second == .pair or second == .list) {
        const deferred: Deferred = .{ .op = op, .environment = frame.environment };
        return inlining.bind(&frame.environment, result, .{ .pair = deferred });
    }
    if (self.leafy(key)) {
        const held = try self.scratch().alloc(*ir.Value, (try first.laneCount()) + (try second.laneCount()));
        const left = try first.flatten(held);
        const right = try second.flatten(held[left.len..]);
        return inlining.bind(
            &frame.environment,
            result,
            try self.valueFrom(key, held[0 .. left.len + right.len]),
        );
    }

    var lanes: [max_components]*ir.Value = undefined;
    var right_lanes: [max_components]*ir.Value = undefined;
    const left = try first.flatten(&lanes);
    const right = try second.flatten(&right_lanes);
    const count = left.len + right.len;
    if (count > max_components) return signature.refuse(Error.ValueLanesExceeded, 0, count);
    @memcpy(lanes[left.len..][0..right.len], right);
    try inlining.bind(
        &frame.environment,
        result,
        try Value.fromLanes(lanes[0 .. left.len + right.len]),
    );
}

pub fn laneEmitProjection(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const parts = try signature.split(try signature.keyOf(operand), .product);
    const first = std.mem.eql(u8, op.name.name, "church.first");
    const value = try self.inlining.work.operand(frame.environment, op, 0);
    const projected = switch (value) {
        .pair => |deferred| try self.inlining.work.operand(
            deferred.environment,
            deferred.op,
            if (first) 0 else 1,
        ),
        .view => |whole| part: {
            const offset: u64 = if (first) 0 else try self.widthOf(parts[0]);
            const from = try self.at(frame.target, whole, offset);
            break :part try weight_status.read(self, frame.target, from, parts[if (first) 0 else 1]);
        },
        .leaves => |held| part: {
            const left = (try self.leavesIn(parts[0], &.{})).len;
            const chosen = parts[if (first) 0 else 1];
            break :part try self.valueFrom(chosen, if (first) held[0..left] else held[left..]);
        },
        else => part: {
            const left = try internal_layout.flatOf(self.scratch(), parts[0], self.status.weights);
            const right = try internal_layout.flatOf(self.scratch(), parts[1], self.status.weights);
            var storage: [max_components]*ir.Value = undefined;
            const lanes = try value.flatten(&storage);
            if (lanes.len != left.len + right.len) return Error.MalformedModule;
            const held = if (first) lanes[0..left.len] else lanes[left.len..];
            break :part try Value.fromLanes(held);
        },
    };
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try self.inlining.work.bind(&frame.environment, result, projected);
}

pub fn laneEmitInjection(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const target = frame.target;
    const is_right = std.mem.eql(u8, op.name.name, "church.inr");
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const parts = try signature.split(key, .sum);
    if (signature.holdsHead(key, .data)) {
        const deferred: Deferred = .{ .op = op, .environment = frame.environment };
        return self.inlining.work.bind(&frame.environment, result, .{ .injected = deferred });
    }
    const payload = try self.inlining.work.operand(frame.environment, op, 0);
    if (self.leafy(key)) {
        const held = try self.scratch().alloc(*ir.Value, (try self.leavesIn(key, &.{})).len);
        held[0] = try self.emptyLane(target, .boolean, is_right);
        var count: usize = 1;
        for (parts, [2]bool{ false, true }) |part, right_side| {
            const side: Value = if (right_side == is_right)
                payload
            else
                try self.zeroOf(target, part);
            count += (try side.flatten(held[count..])).len;
        }
        return self.inlining.work.bind(
            &frame.environment,
            result,
            try self.valueFrom(key, held[0..count]),
        );
    }

    const layout = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
    const left = try internal_layout.flatOf(self.scratch(), parts[0], self.status.weights);
    const offset: usize = if (is_right) 1 + left.len else 1;
    const length = if (is_right) layout.len - 1 - left.len else left.len;
    var storage: [max_components]*ir.Value = undefined;
    const held = try payload.flatten(&storage);
    if (held.len != length) return Error.MalformedModule;
    var lanes: [max_components]*ir.Value = undefined;
    for (layout.slice(), 0..) |kind, index| {
        if (index >= offset and index < offset + length) {
            lanes[index] = held[index - offset];
            if (!lanes[index].type.eql(try self.nativeType(kind))) return Error.MalformedModule;
        } else lanes[index] = try self.emptyLane(target, kind, index == 0 and is_right);
    }
    try self.inlining.work.bind(
        &frame.environment,
        result,
        try Value.fromLanes(lanes[0..layout.len]),
    );
}

pub fn laneEmitSelect(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const inlining = self.inlining.work;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    const condition = try inlining.scalar(frame.environment, op, 0);
    const first = try inlining.operand(frame.environment, op, 1);
    const second = try inlining.operand(frame.environment, op, 2);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);

    const lanes = try self.scratch().alloc(*ir.Value, try first.laneCount());
    const other_lanes = try self.scratch().alloc(*ir.Value, try second.laneCount());
    const left = try first.flatten(lanes);
    const right = try second.flatten(other_lanes);
    if (left.len != right.len) return Error.MalformedModule;
    for (left, right) |*lane, other| {
        if (!lane.*.type.eql(other.type)) return Error.MalformedModule;
        const select = ArithDialect.SelectOp.create(ctx, loc, condition, lane.*, other) catch
            return Error.OutOfMemory;
        target.addOperation(select.op) catch return Error.OutOfMemory;
        lane.* = select.getResult();
    }
    try inlining.bind(&frame.environment, result, try self.valueFrom(key, left));
}

pub fn laneEmitCase(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const scrutinee_key = try signature.keyOf(operand);
    const parts = try signature.split(scrutinee_key, .sum);
    const scrutinee = try self.inlining.work.operand(frame.environment, op, 0);
    var payloads: [2]Value = undefined;
    const late = false;
    const tag = switch (scrutinee) {
        .view => |whole| tag: {
            const left = try self.widthOf(parts[0]);
            if (!late) {
                payloads[0] = try weight_status.read(self, target, try self.at(target, whole, 1), parts[0]);
                payloads[1] = try weight_status.read(
                    self,
                    target,
                    try self.at(target, whole, 1 + left),
                    parts[1],
                );
            }
            break :tag try self.laneOf(
                target,
                try self.loadWord(target, whole.buffer, whole.offset),
                .boolean,
            );
        },
        .leaves => |held| tag: {
            const left = (try self.leavesIn(parts[0], &.{})).len;
            payloads[0] = try self.valueFrom(parts[0], held[1..][0..left]);
            payloads[1] = try self.valueFrom(parts[1], held[1 + left ..]);
            break :tag held[0];
        },
        else => tag: {
            const left = try internal_layout.flatOf(self.scratch(), parts[0], self.status.weights);
            const right = try internal_layout.flatOf(self.scratch(), parts[1], self.status.weights);
            var storage: [max_components]*ir.Value = undefined;
            const lanes = try scrutinee.flatten(&storage);
            if (lanes.len != 1 + left.len + right.len) return Error.MalformedModule;
            payloads[0] = try Value.fromLanes(lanes[1..][0..left.len]);
            payloads[1] = try Value.fromLanes(lanes[1 + left.len ..]);
            break :tag lanes[0];
        },
    };
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const live = frame.live;
    const latched = frame.latched;
    const store: ?Store = null;
    const types = try self.scratch().alloc(ir.Type, (try self.leavesIn(key, &.{})).len + 2);
    var values: usize = 0;
    if (self.leafy(key)) {
        const leaves = try self.leavesIn(key, &.{});
        for (leaves, types[0..leaves.len]) |leaf, *typ| typ.* = try self.leafType(leaf);
        values = leaves.len;
    } else {
        const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
        for (flat.slice(), types[0..flat.len]) |kind, *typ| typ.* = try self.nativeType(kind);
        values = flat.len;
    }
    const tagged = values + @intFromBool(live != null);
    if (live != null) types[values] = try self.nativeType(.boolean);
    if (latched != null) types[tagged] = try self.nativeType(.natural);
    const branch = ScfDialect.IfOp.create(
        ctx,
        loc,
        tag,
        types[0 .. tagged + @intFromBool(latched != null)],
    ) catch
        return Error.OutOfMemory;
    target.addOperation(branch.op) catch return Error.OutOfMemory;
    const environment = frame.environment;
    if (store) |written| {
        const joined = try weight_status.read(self, target, written.to, key);
        try self.inlining.work.bind(&frame.environment, result, joined);
    } else {
        const results = try self.scratch().alloc(*ir.Value, values);
        for (results[0..values], 0..) |*lane, index| lane.* = branch.getResult(index).?;
        try self.inlining.work.bind(
            &frame.environment,
            result,
            try self.valueFrom(key, results[0..values]),
        );
    }
    if (live != null) frame.live = branch.getResult(values).?;
    if (latched != null) frame.latched = branch.getResult(tagged).?;
    if (op.getRegion(2) != null) return Error.MalformedModule;
    for (0..2) |side| {
        const region = op.getRegion(side) orelse return Error.MalformedModule;
        if (!region.hasOneBlock()) return Error.MalformedModule;
        const arm = region.getEntryBlock() orelse return Error.MalformedModule;
        const block = if (side == 0) branch.getElseBlock().? else branch.getThenBlock();
        if (late) {
            const whole = try viewOf(scrutinee);
            const offset = if (side == 0) 1 else 1 + try self.widthOf(parts[0]);
            payloads[side] = try weight_status.read(
                self,
                block,
                try self.at(block, whole, offset),
                parts[side],
            );
        }
        try self.inlining.work.push(
            .{ .body = arm, .environment = environment },
            payloads[side],
            null,
            block,
            true,
            live,
        );
        const pushed = &self.inlining.work.frames.at(self.inlining.work.depth - 1).*;
        pushed.store = store;
        pushed.latched = latched;
    }
}

pub fn maskedLanes(
    self: *Conversion,
    frame: *Frame,
    weights: *ir.Value,
    count: u64,
) Error!?*ir.Value {
    const compare = try maskOf(weights) orelse return null;
    const bound = try self.inlining.work.scalar(frame.environment, compare, 1);
    const target = frame.target;
    const emit = try self.weightEmit(target);
    const extent = try self.naturalConstant(target, count);
    return try emit.select(try emit.cmp(.ult, bound, extent), bound, extent);
}

pub fn laneEmitCategorical(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const positive = try categoricalPositive(op);
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    if (self.ir.signature.applied) return Error.EffectfulFunction;
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const count = try reduction_pass.categoricalLanes(self, operand);
    const lanes = try (try self.inlining.work.operand(frame.environment, op, 0)).allocated(self.scratch());
    if (lanes.len == 0 or lanes.len > 2) return Error.MalformedModule;
    const dims = [_]i64{@intCast(count)};
    const natural_row = accy.choir.accyTensorType(self.ir.ctx, .u64, &dims) catch
        return Error.OutOfMemory;
    const exponent_row = accy.choir.accyTensorType(self.ir.ctx, .i64, &dims) catch
        return Error.OutOfMemory;
    const bit_row = accy.choir.accyTensorType(self.ir.ctx, .i1, &dims) catch
        return Error.OutOfMemory;
    const exponent = try self.nativeType(.exponent);
    const map = try self.openMap(
        target,
        &.{count},
        &.{ natural_row, exponent_row, bit_row, bit_row },
    );
    const body = map.getBody();
    const entry_at = body.arguments.items;
    const weight = try self.place(body, (LaneDialect.ReadOp.create(self.ir.ctx, loc, lanes[0], entry_at, self.ir.real) catch
        return Error.OutOfMemory).op);
    const scale = if (lanes.len == 2)
        try self.place(body, (LaneDialect.ReadOp.create(self.ir.ctx, loc, lanes[1], entry_at, exponent) catch
            return Error.OutOfMemory).op)
    else
        try self.emptyLane(body, .exponent, false);
    const parts = try wideParts(self, body, weight, scale);
    body.addOperation((LaneDialect.YieldOp.create(
        self.ir.ctx,
        loc,
        &.{ parts.significand, parts.exponent, parts.positive, parts.failed },
    ) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    const bit = try self.nativeType(.boolean);
    const draw = LaneDialect.CategoricalOp.create(
        self.ir.ctx,
        loc,
        .{
            map.op.getResult(0).?,
            map.op.getResult(1).?,
            map.op.getResult(2).?,
            map.op.getResult(3).?,
        },
        try drawWord(self, target),
        try maskedLanes(self, frame, operand, count),
        self.ir.natural,
        bit,
    ) catch return Error.OutOfMemory;
    target.addOperation(draw.op) catch return Error.OutOfMemory;
    const empty = draw.op.getResult(1).?;
    if (positive) {
        try weight_status.latchStatus(self, frame, try self.place(target, (ArithDialect.NotOp.create(
            self.ir.ctx,
            loc,
            try self.eitherLane(target, empty, draw.op.getResult(2).?),
        ) catch return Error.OutOfMemory).op), .numerical);
    }
    try weight_status.latchStatus(self, frame, try self.place(target, (ArithDialect.NotOp.create(
        self.ir.ctx,
        loc,
        try self.both(target, empty, try weight_status.lostHeld(self, frame)),
    ) catch return Error.OutOfMemory).op), .numerical);
    const chosen = try self.choose(
        target,
        draw.op.getResult(2).?,
        try self.naturalConstant(target, count - 1),
        draw.op.getResult(0).?,
    );
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try self.inlining.work.bind(&frame.environment, result, .{ .scalar = chosen });
}

pub fn wideParts(
    self: *Conversion,
    target: *ir.Block,
    weight: *ir.Value,
    scale: *ir.Value,
) Error!struct {
    significand: *ir.Value,
    exponent: *ir.Value,
    positive: *ir.Value,
    failed: *ir.Value,
} {
    const loc = ir.Location.getUnknown();
    const is_f32 = self.ir.precision == .f32;
    const exponent_type = try self.nativeType(.exponent);
    if (is_f32) {
        const u32_ty = ArithDialect.getScalarType(self.ir.ctx, .u32) catch return Error.OutOfMemory;
        const f32_ty = ArithDialect.getScalarType(self.ir.ctx, .f32) catch return Error.OutOfMemory;
        const raw_bits32 = try self.place(target, (ArithDialect.BitcastOp.create(
            self.ir.ctx,
            loc,
            weight,
            u32_ty,
        ) catch return Error.OutOfMemory).op);
        const u32_zero = try self.place(target, (ArithDialect.ConstantOp.createInt(self.ir.ctx, loc, u32_ty, 0) catch return Error.OutOfMemory).op);
        const u32_one = try self.place(target, (ArithDialect.ConstantOp.createInt(self.ir.ctx, loc, u32_ty, 1) catch return Error.OutOfMemory).op);
        const u32_sub_lim = try self.place(target, (ArithDialect.ConstantOp.createInt(self.ir.ctx, loc, u32_ty, 0x00800000) catch return Error.OutOfMemory).op);
        const u32_max_fin = try self.place(target, (ArithDialect.ConstantOp.createInt(self.ir.ctx, loc, u32_ty, 0x7f7fffff) catch return Error.OutOfMemory).op);
        const u32_pos_inf = try self.place(target, (ArithDialect.ConstantOp.createInt(self.ir.ctx, loc, u32_ty, 0x7f800000) catch return Error.OutOfMemory).op);
        const u32_neg_zero = try self.place(target, (ArithDialect.ConstantOp.createInt(self.ir.ctx, loc, u32_ty, 0x80000000) catch return Error.OutOfMemory).op);
        const u32_frac_mask = try self.place(target, (ArithDialect.ConstantOp.createInt(self.ir.ctx, loc, u32_ty, 0x7fffff) catch return Error.OutOfMemory).op);
        const positive = try self.both(
            target,
            try self.compareLanes(target, .ugt, raw_bits32, u32_zero),
            try self.compareLanes(target, .ule, raw_bits32, u32_pos_inf),
        );
        const small = try self.both(
            target,
            try self.compareLanes(target, .ugt, raw_bits32, u32_zero),
            try self.compareLanes(target, .ult, raw_bits32, u32_sub_lim),
        );
        const frac32 = try self.place(target, (ArithDialect.AndOp.create(self.ir.ctx, loc, raw_bits32, u32_frac_mask) catch return Error.OutOfMemory).op);
        const sub_mant = try self.choose(target, small, frac32, u32_one);
        const sub_f = try self.place(target, (ArithDialect.CastOp.create(self.ir.ctx, loc, sub_mant, f32_ty) catch return Error.OutOfMemory).op);
        const sub_bits32 = try self.place(target, (ArithDialect.BitcastOp.create(self.ir.ctx, loc, sub_f, u32_ty) catch return Error.OutOfMemory).op);
        const norm_bits32 = try self.choose(target, small, sub_bits32, raw_bits32);
        const lane_bits = try self.place(target, (ArithDialect.CastOp.create(self.ir.ctx, loc, norm_bits32, self.ir.natural) catch return Error.OutOfMemory).op);
        const frac23 = try self.place(target, (ArithDialect.AndOp.create(self.ir.ctx, loc, lane_bits, try self.naturalConstant(target, (1 << 23) - 1)) catch return Error.OutOfMemory).op);
        const fraction = try self.place(target, (ArithDialect.ShlOp.create(self.ir.ctx, loc, frac23, try self.naturalConstant(target, 29)) catch return Error.OutOfMemory).op);
        const significand = try self.place(target, (ArithDialect.OrOp.create(self.ir.ctx, loc, fraction, try self.naturalConstant(target, 1 << 52)) catch return Error.OutOfMemory).op);
        const biased = try self.place(target, (ArithDialect.AndOp.create(
            self.ir.ctx,
            loc,
            try self.place(target, (ArithDialect.UshrOp.create(self.ir.ctx, loc, lane_bits, try self.naturalConstant(target, 23)) catch return Error.OutOfMemory).op),
            try self.naturalConstant(target, 0xff),
        ) catch return Error.OutOfMemory).op);
        const signed = try self.place(target, (ArithDialect.BitcastOp.create(self.ir.ctx, loc, biased, exponent_type) catch return Error.OutOfMemory).op);
        const unbiased = try self.place(target, (ArithDialect.AddOp.create(self.ir.ctx, loc, signed, try self.exponentConstant(target, -127)) catch return Error.OutOfMemory).op);
        const undone = try self.choose(target, small, try self.exponentConstant(target, -149), try self.exponentConstant(target, 0));
        const exponent = try self.place(target, (ArithDialect.AddOp.create(
            self.ir.ctx,
            loc,
            try self.place(target, (ArithDialect.AddOp.create(self.ir.ctx, loc, unbiased, undone) catch return Error.OutOfMemory).op),
            scale,
        ) catch return Error.OutOfMemory).op);
        const finite = try self.eitherLane(
            target,
            try self.compareLanes(target, .ule, raw_bits32, u32_max_fin),
            try self.compareLanes(target, .eq, raw_bits32, u32_neg_zero),
        );
        const inside = try self.compareLanes(
            target,
            .slt,
            scale,
            try self.exponentConstant(target, weight_owner.exponent_bound),
        );
        return .{
            .significand = significand,
            .exponent = exponent,
            .positive = positive,
            .failed = try self.place(target, (ArithDialect.NotOp.create(
                self.ir.ctx,
                loc,
                try self.both(target, finite, inside),
            ) catch return Error.OutOfMemory).op),
        };
    }
    const zero = try self.realConstant(target, 0);
    const positive = try self.compareLanes(target, .gt, weight, zero);
    const small = try self.both(
        target,
        positive,
        try self.compareLanes(
            target,
            .lt,
            weight,
            try self.realConstant(target, std.math.floatMin(f64)),
        ),
    );
    const normal_scale = try self.choose(
        target,
        small,
        try self.place(target, (ArithDialect.MulOp.create(
            self.ir.ctx,
            loc,
            weight,
            try self.realConstant(target, 0x1p54),
        ) catch return Error.OutOfMemory).op),
        weight,
    );
    const lane_bits = try self.place(target, (ArithDialect.BitcastOp.create(
        self.ir.ctx,
        loc,
        normal_scale,
        self.ir.natural,
    ) catch return Error.OutOfMemory).op);
    const fraction = try self.place(target, (ArithDialect.AndOp.create(
        self.ir.ctx,
        loc,
        lane_bits,
        try self.naturalConstant(target, (1 << 52) - 1),
    ) catch return Error.OutOfMemory).op);
    const significand = try self.place(target, (ArithDialect.OrOp.create(
        self.ir.ctx,
        loc,
        fraction,
        try self.naturalConstant(target, 1 << 52),
    ) catch return Error.OutOfMemory).op);
    const biased = try self.place(target, (ArithDialect.AndOp.create(
        self.ir.ctx,
        loc,
        try self.place(target, (ArithDialect.UshrOp.create(
            self.ir.ctx,
            loc,
            lane_bits,
            try self.naturalConstant(target, 52),
        ) catch return Error.OutOfMemory).op),
        try self.naturalConstant(target, 0x7ff),
    ) catch return Error.OutOfMemory).op);
    const signed = try self.place(target, (ArithDialect.BitcastOp.create(
        self.ir.ctx,
        loc,
        biased,
        exponent_type,
    ) catch return Error.OutOfMemory).op);
    const unbiased = try self.place(target, (ArithDialect.AddOp.create(
        self.ir.ctx,
        loc,
        signed,
        try self.exponentConstant(target, -1023),
    ) catch return Error.OutOfMemory).op);
    const undone = try self.choose(
        target,
        small,
        try self.exponentConstant(target, -54),
        try self.exponentConstant(target, 0),
    );
    const exponent = try self.place(target, (ArithDialect.AddOp.create(
        self.ir.ctx,
        loc,
        try self.place(target, (ArithDialect.AddOp.create(self.ir.ctx, loc, unbiased, undone) catch
            return Error.OutOfMemory).op),
        scale,
    ) catch return Error.OutOfMemory).op);
    const finite = try self.both(
        target,
        try self.compareLanes(target, .ge, weight, zero),
        try self.compareLanes(
            target,
            .le,
            weight,
            try self.realConstant(target, std.math.floatMax(f64)),
        ),
    );
    const inside = try self.compareLanes(
        target,
        .slt,
        scale,
        try self.exponentConstant(target, weight_owner.exponent_bound),
    );
    return .{
        .significand = significand,
        .exponent = exponent,
        .positive = positive,
        .failed = try self.place(target, (ArithDialect.NotOp.create(
            self.ir.ctx,
            loc,
            try self.both(target, finite, inside),
        ) catch return Error.OutOfMemory).op),
    };
}

pub fn readWords(
    self: *Conversion,
    target: *ir.Block,
    table: *ir.Value,
    base: *ir.Value,
    key: []const u8,
) Error!Value {
    const loc = ir.Location.getUnknown();
    if (self.leafy(key) and try self.boundaryWords(key) == 0) return self.zeroOf(target, key);

    if (!self.leafy(key)) {
        const flat = try signature.flatOf(self.scratch(), key);
        if (self.ir.precision == .f32 and self.status.weights == .wide) {
            const wide_flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
            if (wide_flat.len != flat.len) {
                const emit = try self.weightEmit(target);
                var wide_lanes: [max_components]*ir.Value = undefined;
                var cursor: usize = 0;
                for (flat.slice(), 0..) |kind, position| {
                    const word = try self.place(target, (LaneDialect.ReadOp.create(
                        self.ir.ctx,
                        loc,
                        table,
                        &.{try self.wordAfter(target, base, position)},
                        self.ir.natural,
                    ) catch return Error.OutOfMemory).op);
                    if (wide_flat.wide(cursor)) {
                        const split_w = try emit.splitF64BitsToWideF32(word);
                        wide_lanes[cursor] = split_w.s;
                        wide_lanes[cursor + 1] = split_w.e;
                        cursor += 2;
                    } else {
                        wide_lanes[cursor] = try self.laneOf(target, word, kind);
                        cursor += 1;
                    }
                }
                if (cursor != wide_flat.len) return Error.MalformedModule;
                return Value.fromLanes(wide_lanes[0..cursor]);
            }
        }
        var lanes: [max_components]*ir.Value = undefined;
        for (flat.slice(), lanes[0..flat.len], 0..) |kind, *lane, position| {
            const word = try self.place(target, (LaneDialect.ReadOp.create(
                self.ir.ctx,
                loc,
                table,
                &.{try self.wordAfter(target, base, position)},
                self.ir.natural,
            ) catch return Error.OutOfMemory).op);
            lane.* = try self.laneOf(target, word, kind);
        }
        return weight_status.widen(self, target, key, lanes[0..flat.len]);
    }
    if (try signature.tensorOf(self.scratch(), key)) |tensor| {
        const axes = tensor.shape.axes();
        const width = try self.boundaryWords(tensor.element);
        const types = try self.resultTypes(tensor.element, axes);
        if (types.len == 0) return self.valueFrom(key, &.{});
        const map = try self.openMap(target, axes, types);
        const body = map.getBody();
        const position = try self.rowMajor(body, body.arguments.items, axes);
        const start = try self.place(body, (ArithDialect.AddOp.create(
            self.ir.ctx,
            loc,
            base,
            try self.place(body, (ArithDialect.MulOp.create(
                self.ir.ctx,
                loc,
                position,
                try self.naturalConstant(body, width),
            ) catch return Error.OutOfMemory).op),
        ) catch return Error.OutOfMemory).op);
        const entry = try readWords(self, body, table, start, tensor.element);
        const held = try entry.allocated(self.scratch());
        body.addOperation((LaneDialect.YieldOp.create(self.ir.ctx, loc, held) catch
            return Error.OutOfMemory).op) catch return Error.OutOfMemory;
        const results = try self.scratch().alloc(*ir.Value, types.len);
        for (results[0..types.len], 0..) |*lane, index| lane.* = map.op.getResult(index).?;
        return self.valueFrom(key, results[0..types.len]);
    }
    const root = try signature.Root.of(key);
    const sum = root.is(.sum);
    if (!sum and !root.is(.product)) return Error.MalformedModule;
    const parts = root.children;
    const lanes = try self.scratch().alloc(*ir.Value, (try self.leavesIn(key, &.{})).len);
    var count: usize = 0;
    if (sum) {
        const word = try self.place(target, (LaneDialect.ReadOp.create(
            self.ir.ctx,
            loc,
            table,
            &.{base},
            self.ir.natural,
        ) catch return Error.OutOfMemory).op);
        lanes[0] = try self.laneOf(target, word, .boolean);
        count = 1;
    }
    const left_at = try self.wordAfter(target, base, @intFromBool(sum));
    const left = try readWords(self, target, table, left_at, parts[0]);
    count += (try left.flatten(lanes[count..])).len;
    const right_at = try self.wordAfter(
        target,
        left_at,
        try self.boundaryWords(parts[0]),
    );
    const right = try readWords(self, target, table, right_at, parts[1]);
    count += (try right.flatten(lanes[count..])).len;
    return self.valueFrom(key, lanes[0..count]);
}

pub fn wordsOf(
    self: *Conversion,
    target: *ir.Block,
    key: []const u8,
    value: Value,
) Error!*ir.Value {
    const loc = ir.Location.getUnknown();
    const width = try self.boundaryWords(key);
    const words_type = accy.choir.accyTensorType(self.ir.ctx, .u64, &.{@intCast(width)}) catch
        return Error.OutOfMemory;

    if (!self.leafy(key)) {
        var storage: [max_components]*ir.Value = undefined;
        const raw = try value.flatten(&storage);
        const flat = try signature.flatOf(self.scratch(), key);
        var words_buffer: [max_components]*ir.Value = undefined;
        if (self.ir.precision == .f32 and self.status.weights == .wide) {
            const wide_flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
            if (wide_flat.len != flat.len) {
                if (raw.len != wide_flat.len) return Error.MalformedModule;
                const emit = try self.weightEmit(target);
                var cursor: usize = 0;
                for (flat.slice(), words_buffer[0..flat.len]) |kind, *word| {
                    if (wide_flat.wide(cursor)) {
                        word.* = try emit.materializeWideF32ToF64Bits(.{ .s = raw[cursor], .e = raw[cursor + 1] });
                        cursor += 2;
                    } else {
                        word.* = try self.wordOf(target, raw[cursor], kind);
                        cursor += 1;
                    }
                }
                if (cursor != wide_flat.len) return Error.MalformedModule;
                return self.place(target, (LaneDialect.WordsOp.create(
                    self.ir.ctx,
                    loc,
                    words_buffer[0..flat.len],
                    words_type,
                ) catch return Error.OutOfMemory).op);
            }
        }
        var lanes: [max_components]*ir.Value = undefined;
        const payload = try weight_status.narrow(self, target, key, raw, &lanes);
        if (payload.len != flat.len) return Error.MalformedModule;
        for (payload, flat.slice(), words_buffer[0..flat.len]) |lane, kind, *word| {
            word.* = try self.wordOf(target, lane, kind);
        }
        return self.place(target, (LaneDialect.WordsOp.create(
            self.ir.ctx,
            loc,
            words_buffer[0..flat.len],
            words_type,
        ) catch return Error.OutOfMemory).op);
    }
    const lanes = try value.allocated(self.scratch());
    if (try signature.tensorOf(self.scratch(), key)) |tensor| {
        const axes = tensor.shape.axes();
        const inner = try self.boundaryWords(tensor.element);
        const arena = self.lanes.arena_allocator orelse return Error.MalformedModule;
        const dims = arena.alloc(i64, axes.len + 1) catch return Error.OutOfMemory;
        for (dims[0..axes.len], axes) |*dim, axis| dim.* = @intCast(axis);
        dims[axes.len] = @intCast(inner);
        const rows = accy.choir.accyTensorType(self.ir.ctx, .u64, dims) catch
            return Error.OutOfMemory;
        const map = try self.openMap(target, axes, &.{rows});
        const body = map.getBody();
        const entry = try self.readEntry(body, lanes, body.arguments.items, tensor.element);
        const row = try wordsOf(self, body, tensor.element, entry);
        body.addOperation((LaneDialect.YieldOp.create(self.ir.ctx, loc, &.{row}) catch
            return Error.OutOfMemory).op) catch return Error.OutOfMemory;
        return self.place(target, (LaneDialect.WordsOp.create(
            self.ir.ctx,
            loc,
            &.{map.op.getResult(0).?},
            words_type,
        ) catch return Error.OutOfMemory).op);
    }
    const root = try signature.Root.of(key);
    const sum = root.is(.sum);
    if (!sum and !root.is(.product)) return Error.MalformedModule;
    const parts = root.children;
    const left_count = (try self.leavesIn(parts[0], &.{})).len;
    const first: usize = @intFromBool(sum);
    var pieces: [3]*ir.Value = undefined;
    var count: usize = 0;
    if (sum) {
        pieces[0] = try self.wordOf(target, lanes[0], .boolean);
        count = 1;
    }
    if (try self.boundaryWords(parts[0]) > 0) {
        pieces[count] = try wordsOf(
            self,
            target,
            parts[0],
            try self.valueFrom(parts[0], lanes[first..][0..left_count]),
        );
        count += 1;
    }
    if (try self.boundaryWords(parts[1]) > 0) {
        pieces[count] = try wordsOf(
            self,
            target,
            parts[1],
            try self.valueFrom(parts[1], lanes[first + left_count ..]),
        );
        count += 1;
    }
    return self.place(target, (LaneDialect.WordsOp.create(
        self.ir.ctx,
        loc,
        pieces[0..count],
        words_type,
    ) catch return Error.OutOfMemory).op);
}

pub fn readInternalWords(
    self: *Conversion,
    target: *ir.Block,
    table: *ir.Value,
    base: *ir.Value,
    key: []const u8,
) Error!Value {
    const loc = ir.Location.getUnknown();
    if (self.leafy(key) and try self.widthOf(key) == 0) return self.zeroOf(target, key);

    if (!self.leafy(key)) {
        const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
        var lanes: [max_components]*ir.Value = undefined;
        if (self.ir.precision == .f32 and self.status.weights == .wide) {
            const emit = try self.weightEmit(target);
            var position: usize = 0;
            while (position < flat.len) {
                if (flat.wide(position)) {
                    const s_word = try self.place(target, (LaneDialect.ReadOp.create(
                        self.ir.ctx,
                        loc,
                        table,
                        &.{try self.wordAfter(target, base, position)},
                        self.ir.natural,
                    ) catch return Error.OutOfMemory).op);
                    const e_word = try self.place(target, (LaneDialect.ReadOp.create(
                        self.ir.ctx,
                        loc,
                        table,
                        &.{try self.wordAfter(target, base, position + 1)},
                        self.ir.natural,
                    ) catch return Error.OutOfMemory).op);
                    const split_s = try emit.splitF64BitsToWideF32(s_word);
                    const e_in = try self.laneOf(target, e_word, .exponent);
                    lanes[position] = split_s.s;
                    lanes[position + 1] = try emit.add(split_s.e, e_in);
                    position += 2;
                } else {
                    const word = try self.place(target, (LaneDialect.ReadOp.create(
                        self.ir.ctx,
                        loc,
                        table,
                        &.{try self.wordAfter(target, base, position)},
                        self.ir.natural,
                    ) catch return Error.OutOfMemory).op);
                    lanes[position] = try self.laneOf(target, word, flat.kinds[position]);
                    position += 1;
                }
            }
            return Value.fromLanes(lanes[0..flat.len]);
        }
        for (flat.slice(), lanes[0..flat.len], 0..) |kind, *lane, position| {
            const word = try self.place(target, (LaneDialect.ReadOp.create(
                self.ir.ctx,
                loc,
                table,
                &.{try self.wordAfter(target, base, position)},
                self.ir.natural,
            ) catch return Error.OutOfMemory).op);
            lane.* = try self.laneOf(target, word, kind);
        }
        return Value.fromLanes(lanes[0..flat.len]);
    }
    if (try signature.tensorOf(self.scratch(), key)) |tensor| {
        const axes = tensor.shape.axes();
        const width = try self.widthOf(tensor.element);
        const types = try self.resultTypes(tensor.element, axes);
        if (types.len == 0) return self.valueFrom(key, &.{});
        const map = try self.openMap(target, axes, types);
        const body = map.getBody();
        const position = try self.rowMajor(body, body.arguments.items, axes);
        const start = try self.place(body, (ArithDialect.AddOp.create(
            self.ir.ctx,
            loc,
            base,
            try self.place(body, (ArithDialect.MulOp.create(
                self.ir.ctx,
                loc,
                position,
                try self.naturalConstant(body, width),
            ) catch return Error.OutOfMemory).op),
        ) catch return Error.OutOfMemory).op);
        const entry = try readInternalWords(self, body, table, start, tensor.element);
        const held = try entry.allocated(self.scratch());
        body.addOperation((LaneDialect.YieldOp.create(self.ir.ctx, loc, held) catch
            return Error.OutOfMemory).op) catch return Error.OutOfMemory;
        const results = try self.scratch().alloc(*ir.Value, types.len);
        for (results[0..types.len], 0..) |*lane, index| lane.* = map.op.getResult(index).?;
        return self.valueFrom(key, results[0..types.len]);
    }
    const root = try signature.Root.of(key);
    const sum = root.is(.sum);
    if (!sum and !root.is(.product)) return Error.MalformedModule;
    const parts = root.children;
    const lanes = try self.scratch().alloc(*ir.Value, (try self.leavesIn(key, &.{})).len);
    var count: usize = 0;
    if (sum) {
        const word = try self.place(target, (LaneDialect.ReadOp.create(
            self.ir.ctx,
            loc,
            table,
            &.{base},
            self.ir.natural,
        ) catch return Error.OutOfMemory).op);
        lanes[0] = try self.laneOf(target, word, .boolean);
        count = 1;
    }
    const left_at = try self.wordAfter(target, base, @intFromBool(sum));
    const left = try readInternalWords(self, target, table, left_at, parts[0]);
    count += (try left.flatten(lanes[count..])).len;
    const right_at = try self.wordAfter(
        target,
        left_at,
        try self.widthOf(parts[0]),
    );
    const right = try readInternalWords(self, target, table, right_at, parts[1]);
    count += (try right.flatten(lanes[count..])).len;
    return self.valueFrom(key, lanes[0..count]);
}

pub fn writeInternalWords(
    self: *Conversion,
    target: *ir.Block,
    key: []const u8,
    value: Value,
) Error!*ir.Value {
    const loc = ir.Location.getUnknown();
    const width = try self.widthOf(key);
    const words_type = accy.choir.accyTensorType(self.ir.ctx, .u64, &.{@intCast(width)}) catch
        return Error.OutOfMemory;

    if (!self.leafy(key)) {
        var storage: [max_components]*ir.Value = undefined;
        const payload = try value.flatten(&storage);
        const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
        if (payload.len != flat.len) return Error.MalformedModule;
        var words_buffer: [max_components]*ir.Value = undefined;
        for (payload, flat.slice(), words_buffer[0..flat.len]) |lane, kind, *word| {
            word.* = try self.wordOf(target, lane, kind);
        }
        return self.place(target, (LaneDialect.WordsOp.create(
            self.ir.ctx,
            loc,
            words_buffer[0..flat.len],
            words_type,
        ) catch return Error.OutOfMemory).op);
    }
    const lanes = try value.allocated(self.scratch());
    if (try signature.tensorOf(self.scratch(), key)) |tensor| {
        const axes = tensor.shape.axes();
        const inner = try self.widthOf(tensor.element);
        const arena = self.lanes.arena_allocator orelse return Error.MalformedModule;
        const dims = arena.alloc(i64, axes.len + 1) catch return Error.OutOfMemory;
        for (dims[0..axes.len], axes) |*dim, axis| dim.* = @intCast(axis);
        dims[axes.len] = @intCast(inner);
        const rows = accy.choir.accyTensorType(self.ir.ctx, .u64, dims) catch
            return Error.OutOfMemory;
        const map = try self.openMap(target, axes, &.{rows});
        const body = map.getBody();
        const entry = try self.readEntry(body, lanes, body.arguments.items, tensor.element);
        const row = try writeInternalWords(self, body, tensor.element, entry);
        body.addOperation((LaneDialect.YieldOp.create(self.ir.ctx, loc, &.{row}) catch
            return Error.OutOfMemory).op) catch return Error.OutOfMemory;
        return self.place(target, (LaneDialect.WordsOp.create(
            self.ir.ctx,
            loc,
            &.{map.op.getResult(0).?},
            words_type,
        ) catch return Error.OutOfMemory).op);
    }
    const root = try signature.Root.of(key);
    const sum = root.is(.sum);
    if (!sum and !root.is(.product)) return Error.MalformedModule;
    const parts = root.children;
    const left_count = (try self.leavesIn(parts[0], &.{})).len;
    const first: usize = @intFromBool(sum);
    var pieces: [3]*ir.Value = undefined;
    var count: usize = 0;
    if (sum) {
        pieces[0] = try self.wordOf(target, lanes[0], .boolean);
        count = 1;
    }
    if (try self.widthOf(parts[0]) > 0) {
        pieces[count] = try writeInternalWords(
            self,
            target,
            parts[0],
            try self.valueFrom(parts[0], lanes[first..][0..left_count]),
        );
        count += 1;
    }
    if (try self.widthOf(parts[1]) > 0) {
        pieces[count] = try writeInternalWords(
            self,
            target,
            parts[1],
            try self.valueFrom(parts[1], lanes[first + left_count ..]),
        );
        count += 1;
    }
    return self.place(target, (LaneDialect.WordsOp.create(
        self.ir.ctx,
        loc,
        pieces[0..count],
        words_type,
    ) catch return Error.OutOfMemory).op);
}

fn isContractionInnerTabulate(self: *Conversion, op: *ir.Operation, mapped: bool, tensor: signature.Tensor) bool {
    if (self.ir.precision != .f32 or mapped) return false;
    if (!std.mem.eql(u8, tensor.element, "real")) return false;
    if (tensor.shape.rank == 0 or tensor.shape.entries() == 0) return false;
    const result = op.getResult(0) orelse return false;
    if (!result.hasOneUse()) return false;
    const use = result.first_use orelse return false;
    const user: *ir.Operation = @ptrCast(@alignCast(use.owner));
    if (user.parent_block != op.parent_block) return false;
    if (!std.mem.eql(u8, user.name.name, "church.reduce_sum")) return false;
    const region = op.getRegion(0) orelse return false;
    const body = region.getEntryBlock() orelse return false;
    var ops = body.getOperations();
    while (ops.next()) |inner| {
        if (inner.getNumRegions() != 0) return false;
        const m = weight_owner.parseMnemonic(inner.name.name) orelse return false;
        switch (m) {
            .tensor_index, .real_mul, .first, .second, .pair, .index, .ret, .yield, .nat, .real_widen => {},
            else => return false,
        }
    }
    return true;
}

pub fn laneEmitMap(self: *Conversion, frame: *Frame, op: *ir.Operation, mapped: bool) Error!void {
    const region = op.getRegion(0) orelse return Error.MalformedModule;
    if (!region.hasOneBlock() or op.getRegion(1) != null) return Error.MalformedModule;
    const source = region.getEntryBlock() orelse return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const tensor = try signature.tensorOf(self.scratch(), key) orelse return Error.MalformedModule;
    const axes = tensor.shape.axes();
    const target = frame.target;
    const environment = frame.environment;
    if (tensor.shape.entries() == 0) {
        return self.inlining.work.bind(&frame.environment, result, try self.zeroOf(target, key));
    }
    const types = try self.resultTypes(tensor.element, axes);
    const arena = self.lanes.arena_allocator orelse return Error.MalformedModule;
    const contraction_inner = isContractionInnerTabulate(self, op, mapped, tensor);
    const keyed = !contraction_inner and (frame.live != null or frame.latched != null);
    const parent_open = if (!contraction_inner) if (frame.latched) |held| try weight_status.reasonOpen(self, target, held) else null else null;
    const all = arena.alloc(ir.Type, types.len + 2) catch return Error.OutOfMemory;
    @memcpy(all[0..types.len], types);
    if (keyed) {
        const dims = arena.alloc(i64, axes.len) catch return Error.OutOfMemory;
        for (dims, axes) |*dim, axis| dim.* = @intCast(axis);
        const key_type = accy.choir.accyTensorType(self.ir.ctx, .u64, dims) catch
            return Error.OutOfMemory;
        all[types.len] = key_type;
        all[types.len + 1] = key_type;
    }
    const map = try self.openMap(target, axes, all[0 .. types.len + @as(usize, if (keyed) 2 else 0)]);
    const body = map.getBody();
    const results = try self.scratch().alloc(*ir.Value, types.len);
    for (results[0..types.len], 0..) |*lane, index| lane.* = map.op.getResult(index).?;
    try self.inlining.work.bind(
        &frame.environment,
        result,
        try self.valueFrom(key, results[0..types.len]),
    );
    const argument = if (mapped) entry: {
        const operand = op.getOperand(0) orelse return Error.MalformedModule;
        const input = try signature.tensorOf(self.scratch(), try signature.keyOf(operand)) orelse
            return Error.MalformedModule;
        if (!std.mem.eql(u64, input.shape.axes(), axes)) return Error.MalformedModule;
        const whole = try (try self.inlining.work.operand(environment, op, 0)).allocated(self.scratch());
        break :entry try self.readEntry(body, whole, body.arguments.items, input.element);
    } else try Value.fromLanes(body.arguments.items);
    const position = try self.rowMajor(body, body.arguments.items, axes);
    const outer_occurrence = self.lanes.occurrence;
    self.lanes.occurrence = try occurrenceAfter(self, body, outer_occurrence, position, tensor.shape.entries());
    const live = if (contraction_inner) null else frame.live;
    const running = if (!contraction_inner and frame.latched != null)
        try self.naturalConstant(body, runningWord(.none))
    else
        null;
    if (keyed) {
        const stops = map.op.getResult(types.len).?;
        const losses = map.op.getResult(types.len + 1).?;
        try joinMap(self, frame, stops, losses);
    }
    try self.inlining.work.push(
        .{ .body = source, .environment = environment },
        argument,
        null,
        body,
        true,
        live,
    );
    const pushed = &self.inlining.work.frames.at(self.inlining.work.depth - 1).*;
    pushed.latched = running;
    pushed.discharged = contraction_inner;
    pushed.map = .{ .position = position, .key = tensor.element, .occurrence = outer_occurrence };
    if (parent_open) |open| {
        pushed.active = if (pushed.active) |active| try self.both(body, active, open) else open;
        pushed.stepping = pushed.active;
    }
}

pub fn joinMap(self: *Conversion, frame: *Frame, stops: *ir.Value, losses: *ir.Value) Error!void {
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    const never = try self.naturalConstant(target, map_key_never);
    const first = try self.place(target, (LaneDialect.ReduceOp.create(self.ir.ctx, loc, stops, never, "min") catch
        return Error.OutOfMemory).op);
    const lost_at = try self.place(target, (LaneDialect.ReduceOp.create(self.ir.ctx, loc, losses, never, "min") catch
        return Error.OutOfMemory).op);
    const code = try self.place(target, (ArithDialect.AndOp.create(
        self.ir.ctx,
        loc,
        first,
        try self.naturalConstant(target, map_key_codes - 1),
    ) catch return Error.OutOfMemory).op);
    const stopped = try self.place(target, (ArithDialect.CmpOp.create(self.ir.ctx, loc, .ne, first, never) catch
        return Error.OutOfMemory).op);
    if (frame.latched) |held| {
        const reason_word = try self.place(target, (ArithDialect.AndOp.create(
            self.ir.ctx,
            loc,
            code,
            try self.naturalConstant(target, map_key_codes - 1 - map_key_dead),
        ) catch return Error.OutOfMemory).op);
        const none = try self.naturalConstant(target, 0);
        const word = try self.choose(target, stopped, reason_word, none);
        const lost = try self.place(target, (ArithDialect.CmpOp.create(
            self.ir.ctx,
            loc,
            .ne,
            lost_at,
            never,
        ) catch return Error.OutOfMemory).op);
        const before = try self.place(target, (ArithDialect.CmpOp.create(self.ir.ctx, loc, .le, lost_at, first) catch
            return Error.OutOfMemory).op);
        const joined_loss = try self.choose(
            target,
            try self.both(target, lost, before),
            try self.naturalConstant(target, lost_flag),
            none,
        );
        const merged = try self.place(target, (ArithDialect.OrOp.create(self.ir.ctx, loc, word, joined_loss) catch
            return Error.OutOfMemory).op);
        frame.latched = try weight_status.firstReason(self, target, held, merged);
    }
    if (frame.live) |live| {
        const dead_bit = try self.place(target, (ArithDialect.AndOp.create(
            self.ir.ctx,
            loc,
            code,
            try self.naturalConstant(target, map_key_dead),
        ) catch return Error.OutOfMemory).op);
        const dead = try self.place(target, (ArithDialect.CmpOp.create(
            self.ir.ctx,
            loc,
            .ne,
            dead_bit,
            try self.naturalConstant(target, 0),
        ) catch return Error.OutOfMemory).op);
        const kept = try self.both(target, stopped, dead);
        frame.live = try self.both(target, live, try self.place(target, (ArithDialect.NotOp.create(
            self.ir.ctx,
            loc,
            kept,
        ) catch return Error.OutOfMemory).op));
    }
}

pub fn mapYield(
    self: *Conversion,
    target: *ir.Block,
    entered: MapFrame,
    value: Value,
    live: ?*ir.Value,
    latched: ?*ir.Value,
) Error!void {
    const loc = ir.Location.getUnknown();
    self.lanes.occurrence = entered.occurrence;
    const lanes = try self.scratch().alloc(*ir.Value, (try value.laneCount()) + 2);
    var count = (try value.flatten(lanes[0..try value.laneCount()])).len;
    if (live != null or latched != null) {
        const none = try self.naturalConstant(target, 0);
        const never = try self.naturalConstant(target, map_key_never);
        const word = latched orelse none;
        const reason_word = try self.place(target, (ArithDialect.AndOp.create(
            self.ir.ctx,
            loc,
            word,
            try self.naturalConstant(target, (map_key_codes - 1) & ~lost_flag),
        ) catch return Error.OutOfMemory).op);
        const dead = if (live) |open| try self.place(target, (ArithDialect.NotOp.create(
            self.ir.ctx,
            loc,
            open,
        ) catch return Error.OutOfMemory).op) else try self.emptyLane(target, .boolean, false);
        const code = try self.place(target, (ArithDialect.OrOp.create(
            self.ir.ctx,
            loc,
            reason_word,
            try self.choose(target, dead, try self.naturalConstant(target, map_key_dead), none),
        ) catch return Error.OutOfMemory).op);
        const keyed = try self.place(target, (ArithDialect.AddOp.create(
            self.ir.ctx,
            loc,
            try self.place(target, (ArithDialect.MulOp.create(
                self.ir.ctx,
                loc,
                entered.position,
                try self.naturalConstant(target, map_key_codes),
            ) catch return Error.OutOfMemory).op),
            code,
        ) catch return Error.OutOfMemory).op);
        const stops = try self.place(target, (ArithDialect.CmpOp.create(self.ir.ctx, loc, .ne, code, none) catch
            return Error.OutOfMemory).op);
        lanes[count] = try self.choose(target, stops, keyed, never);
        const lost_bit = try self.place(target, (ArithDialect.AndOp.create(
            self.ir.ctx,
            loc,
            word,
            try self.naturalConstant(target, lost_flag),
        ) catch return Error.OutOfMemory).op);
        const lost = try self.place(target, (ArithDialect.CmpOp.create(self.ir.ctx, loc, .ne, lost_bit, none) catch
            return Error.OutOfMemory).op);
        lanes[count + 1] = try self.choose(target, lost, keyed, never);
        count += 2;
    }
    target.addOperation((LaneDialect.YieldOp.create(self.ir.ctx, loc, lanes[0..count]) catch
        return Error.OutOfMemory).op) catch return Error.OutOfMemory;
}

pub fn occurrenceAfter(
    self: *Conversion,
    target: *ir.Block,
    outer: Occurrence,
    position: *ir.Value,
    extent: u64,
) Error!Occurrence {
    const product = std.math.mul(u64, outer.extent, @max(extent, 1)) catch
        return Error.DrawAddressExceeded;
    const loc = ir.Location.getUnknown();
    const base = outer.value orelse return .{ .value = position, .extent = product };
    const moved = try self.place(target, (ArithDialect.MulOp.create(
        self.ir.ctx,
        loc,
        base,
        try self.naturalConstant(target, @max(extent, 1)),
    ) catch return Error.OutOfMemory).op);
    return .{
        .value = try self.place(target, (ArithDialect.AddOp.create(self.ir.ctx, loc, moved, position) catch
            return Error.OutOfMemory).op),
        .extent = product,
    };
}

pub fn occurrenceAfterDynamic(
    self: *Conversion,
    target: *ir.Block,
    outer: Occurrence,
    position: *ir.Value,
    dynamic_extent: *ir.Value,
    max_extent: u64,
) Error!Occurrence {
    const product = std.math.mul(u64, outer.extent, @max(max_extent, 1)) catch
        return Error.DrawAddressExceeded;
    const loc = ir.Location.getUnknown();
    const base = outer.value orelse return .{ .value = position, .extent = product };
    const moved = try self.place(target, (ArithDialect.MulOp.create(
        self.ir.ctx,
        loc,
        base,
        dynamic_extent,
    ) catch return Error.OutOfMemory).op);
    return .{
        .value = try self.place(target, (ArithDialect.AddOp.create(self.ir.ctx, loc, moved, position) catch
            return Error.OutOfMemory).op),
        .extent = product,
    };
}

pub fn laneTable(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (op.getNumOperands() != 0 or op.getNumRegions() != 1) return Error.MalformedModule;
    const region = op.getRegion(0).?;
    if (!region.hasOneBlock()) return Error.MalformedModule;
    const body = region.getEntryBlock() orelse return Error.MalformedModule;
    if (body.arguments.items.len != 1) return Error.TensorBesideClosure;
    try self.inlining.work.bind(&frame.environment, op.getResult(0).?, .{ .table = .{ .body = body, .environment = frame.environment } });
}

pub fn laneEmitTensorIndex(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    switch (try self.inlining.work.operand(frame.environment, op, 0)) {
        .table => |body| {
            const coordinates = op.getOperand(1) orelse return Error.MalformedModule;
            if (!std.mem.eql(u8, try signature.keyOf(coordinates), try signature.keyOf(body.body.arguments.items[0])))
                return Error.TensorBesideClosure;
            try self.inlining.work.push(body, try self.inlining.work.operand(frame.environment, op, 1), op.getResult(0) orelse return Error.MalformedModule, frame.target, false, frame.live);
            self.inlining.work.frames.at(self.inlining.work.depth - 1).*.latched = frame.latched;
            return;
        },
        else => {},
    }
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const tensor = try signature.tensorOf(self.scratch(), try signature.keyOf(operand)) orelse
        return Error.MalformedModule;
    var storage: [max_components]*ir.Value = undefined;
    const coordinates = try (try self.inlining.work.operand(frame.environment, op, 1)).flatten(&storage);
    if (coordinates.len != tensor.shape.rank) return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    if (tensor.shape.entries() == 0) {
        return self.inlining.work.bind(
            &frame.environment,
            result,
            try self.zeroOf(target, tensor.element),
        );
    }
    const inside = try self.scratch().alloc(*ir.Value, coordinates.len);
    for (tensor.shape.axes(), coordinates, inside[0..coordinates.len]) |extent, coordinate, *kept| {
        if (!coordinate.type.eql(self.ir.natural)) return Error.MalformedModule;
        const known = boundOf(coordinate);
        kept.* = if (known != null and known.? <= extent) coordinate else guarded: {
            const below = try self.place(target, (ArithDialect.CmpOp.create(
                self.ir.ctx,
                loc,
                .ult,
                coordinate,
                try self.naturalConstant(target, extent),
            ) catch return Error.OutOfMemory).op);
            break :guarded try self.choose(
                target,
                below,
                coordinate,
                try self.emptyLane(target, .natural, false),
            );
        };
    }
    const whole = try (try self.inlining.work.operand(frame.environment, op, 0)).allocated(self.scratch());
    try self.inlining.work.bind(&frame.environment, result, try self.readEntry(
        target,
        whole,
        inside[0..coordinates.len],
        tensor.element,
    ));
}

pub fn laneEmitTensorLiteral(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (op.getNumOperands() != 0) return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    _ = try signature.tensorOf(self.scratch(), key) orelse return Error.MalformedModule;
    const count = try signature.lanesOf(self.scratch(), key);
    if (count == 0) {
        return self.inlining.work.bind(&frame.environment, result, try self.zeroOf(frame.target, key));
    }
    const root = op.getAttr("entries") orelse return Error.MalformedModule;
    try self.ir.literals.add(count, root);
    var storage: [signature.max_literal_lanes]i64 = undefined;
    const payload = try signature.literalWords(self.scratch(), key, root, &storage);
    if (payload.len != count) return Error.MalformedModule;
    const target = frame.target;
    const table_type = accy.choir.accyTensorType(self.ir.ctx, .u64, &.{@intCast(payload.len)}) catch
        return Error.OutOfMemory;
    var bytes: [signature.max_literal_lanes * @sizeOf(u64)]u8 = undefined;
    for (payload, 0..) |word, position| std.mem.writeInt(i64, bytes[position * 8 ..][0..8], word, .little);
    const table = try self.place(target, (accy.choir.AccyDialect.ConstantOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        bytes[0 .. payload.len * @sizeOf(u64)],
        table_type,
    ) catch return Error.OutOfMemory).op);
    const base = try self.naturalConstant(target, 0);
    try self.inlining.work.bind(
        &frame.environment,
        result,
        try readWords(self, target, table, base, key),
    );
}

pub fn laneEmitReduce(self: *Conversion, frame: *Frame, op: *ir.Operation, kind: Reduction) Error!void {
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const tensor = try signature.tensorOf(self.scratch(), try signature.keyOf(operand)) orelse return Error.MalformedModule;
    const element = try signature.flatOf(self.scratch(), tensor.element);
    if (element.len != 1 or element.kinds[0] != .real) return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const lanes = try (try self.inlining.work.operand(frame.environment, op, 0)).allocated(self.scratch());
    if (lanes.len != 1 and lanes.len != 2) return Error.MalformedModule;
    if (lanes.len == 2 and !weight_owner.weighted(try signature.keyOf(result), self.status.weights)) return Error.MalformedModule;
    if (self.ir.precision == .f32 and lanes.len == 1 and tensor.shape.entries() > 0 and
        (kind == .sum or kind == .max or kind == .min))
    {
        const target = frame.target;
        const loc = ir.Location.getUnknown();
        const init_val = try self.realConstant(target, switch (kind) {
            .sum => 0.0,
            .max => -std.math.inf(f64),
            .min => std.math.inf(f64),
            .prod => unreachable,
        });
        const kind_name: []const u8 = switch (kind) {
            .sum => "sum",
            .max => "max",
            .min => "min",
            .prod => unreachable,
        };
        const reduced_val = try self.place(target, (LaneDialect.ReduceOp.create(
            self.ir.ctx,
            loc,
            lanes[0],
            init_val,
            kind_name,
        ) catch return Error.OutOfMemory).op);
        return reduction_pass.finishReduction(self, frame, result, .{ .value = .{ .s = reduced_val } });
    }
    const reduced = try reduction_pass.reduceEntries(self, frame.target, kind, .{ .lanes = .{ .values = lanes, .shape = tensor.shape } }, tensor.shape.entries(), lanes.len);
    return reduction_pass.finishReduction(self, frame, result, reduced);
}

fn readAxisListAttr(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    name: []const u8,
) Error![]const usize {
    const array = op.getAttrAs(ir.Attribute.ArrayAttr, name) orelse return Error.MalformedModule;
    const axes = allocator.alloc(usize, array.values.len) catch return Error.OutOfMemory;
    for (array.values, axes) |item, *axis| {
        const integer = item.cast(ir.Attribute.IntegerAttr) orelse return Error.MalformedModule;
        const raw = integer.getValue();
        if (raw < 0) return Error.MalformedModule;
        axis.* = std.math.cast(usize, raw) orelse return Error.MalformedModule;
    }
    return axes;
}

fn validateAxisGroup(
    rank: usize,
    batch: []const usize,
    contract: []const usize,
    used: []bool,
) Error!void {
    @memset(used, false);
    for (batch) |axis| {
        if (axis >= rank or used[axis]) return Error.MalformedModule;
        used[axis] = true;
    }
    for (contract) |axis| {
        if (axis >= rank or used[axis]) return Error.MalformedModule;
        used[axis] = true;
    }
}

fn laneCheckNumericTensor(
    self: *Conversion,
    frame: *Frame,
    lanes: []const *ir.Value,
    axes: []const u64,
    element: []const u8,
) Error!void {
    if (frame.latched == null and frame.live == null) return;
    const domain = signature.Numeric.of(element) orelse return;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    if (axes.len == 0) {
        const scalar_val = try Value.fromLanes(lanes);
        return weight_status.checkNumericResult(self, frame, element, scalar_val);
    }
    const dims = self.scratch().alloc(i64, axes.len) catch return Error.OutOfMemory;
    for (dims, axes) |*dim, extent| dim.* = @intCast(extent);
    const bit_tensor = accy.choir.accyTensorType(self.ir.ctx, .i1, dims) catch return Error.OutOfMemory;
    const map = try self.openMap(target, axes, &.{bit_tensor});
    const body = map.getBody();
    const coords = body.arguments.items;
    const s = try self.place(body, (LaneDialect.ReadOp.create(self.ir.ctx, loc, lanes[0], coords, self.ir.real) catch return Error.OutOfMemory).op);
    var valid = try weight_status.numericValid(self, body, domain, s);
    if (lanes.len == 2) {
        const exp_ty = try self.nativeType(.exponent);
        const e = try self.place(body, (LaneDialect.ReadOp.create(self.ir.ctx, loc, lanes[1], coords, exp_ty) catch return Error.OutOfMemory).op);
        const bound = weight_owner.exponent_bound;
        const low = try self.exponentConstant(body, -bound);
        const high = try self.exponentConstant(body, bound);
        const e_ok = try self.both(
            body,
            try self.compareLanes(body, .sgt, e, low),
            try self.compareLanes(body, .slt, e, high),
        );
        valid = try self.both(body, valid, e_ok);
    }
    const bad = try self.place(body, (ArithDialect.NotOp.create(self.ir.ctx, loc, valid) catch return Error.OutOfMemory).op);
    body.addOperation((LaneDialect.YieldOp.create(self.ir.ctx, loc, &.{bad}) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    const init_false = try self.emptyLane(target, .boolean, false);
    const any_bad = try self.place(target, (LaneDialect.ReduceOp.create(self.ir.ctx, loc, map.op.getResult(0).?, init_false, "max") catch return Error.OutOfMemory).op);
    const all_ok = try self.place(target, (ArithDialect.NotOp.create(self.ir.ctx, loc, any_bad) catch return Error.OutOfMemory).op);
    try weight_status.latchStatus(self, frame, all_ok, .numerical);
}

pub fn laneEmitDotGeneral(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (op.getNumOperands() != 2 or op.getNumRegions() != 0 or op.getNumResults() != 1) {
        return Error.MalformedModule;
    }
    var attr_count: usize = 0;
    var attrs = op.getAttrs();
    while (attrs.next() != null) attr_count += 1;
    if (attr_count != 4) return Error.MalformedModule;

    const alloc = self.scratch();
    const lhs_operand = op.getOperand(0) orelse return Error.MalformedModule;
    const rhs_operand = op.getOperand(1) orelse return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;

    const lhs_key = try signature.keyOf(lhs_operand);
    const rhs_key = try signature.keyOf(rhs_operand);
    const out_key = try signature.keyOf(result);

    const lhs_tensor = try signature.tensorOf(alloc, lhs_key) orelse return Error.MalformedModule;
    const rhs_tensor = try signature.tensorOf(alloc, rhs_key) orelse return Error.MalformedModule;
    const out_tensor = try signature.tensorOf(alloc, out_key) orelse return Error.MalformedModule;

    if (!std.mem.eql(u8, lhs_tensor.element, rhs_tensor.element) or
        !std.mem.eql(u8, lhs_tensor.element, out_tensor.element))
    {
        return Error.MalformedModule;
    }
    const domain = signature.Numeric.of(out_tensor.element) orelse return Error.MalformedModule;
    if (domain != .real and domain != .nnreal) return Error.MalformedModule;

    const lhs_batch = try readAxisListAttr(alloc, op, "lhs_batch");
    const rhs_batch = try readAxisListAttr(alloc, op, "rhs_batch");
    const lhs_contract = try readAxisListAttr(alloc, op, "lhs_contract");
    const rhs_contract = try readAxisListAttr(alloc, op, "rhs_contract");

    if (lhs_batch.len != rhs_batch.len or lhs_contract.len != rhs_contract.len) {
        return Error.MalformedModule;
    }

    const lhs_axes = lhs_tensor.shape.axes();
    const rhs_axes = rhs_tensor.shape.axes();
    const out_axes = out_tensor.shape.axes();

    const lhs_used = alloc.alloc(bool, lhs_axes.len) catch return Error.OutOfMemory;
    const rhs_used = alloc.alloc(bool, rhs_axes.len) catch return Error.OutOfMemory;
    try validateAxisGroup(lhs_axes.len, lhs_batch, lhs_contract, lhs_used);
    try validateAxisGroup(rhs_axes.len, rhs_batch, rhs_contract, rhs_used);

    for (lhs_batch, rhs_batch) |la, ra| {
        if (lhs_axes[la] != rhs_axes[ra]) return Error.MalformedModule;
    }
    var contract_entries: u64 = 1;
    const contract_axes = alloc.alloc(u64, lhs_contract.len) catch return Error.OutOfMemory;
    for (lhs_contract, rhs_contract, contract_axes) |la, ra, *extent| {
        if (lhs_axes[la] != rhs_axes[ra]) return Error.MalformedModule;
        extent.* = lhs_axes[la];
        contract_entries = std.math.mul(u64, contract_entries, extent.*) catch return Error.ShapeOverflow;
    }

    const lhs_free_count = lhs_axes.len - lhs_batch.len - lhs_contract.len;
    const rhs_free_count = rhs_axes.len - rhs_batch.len - rhs_contract.len;
    if (out_axes.len != lhs_batch.len + lhs_free_count + rhs_free_count) {
        return Error.MalformedModule;
    }

    const lhs_free = alloc.alloc(usize, lhs_free_count) catch return Error.OutOfMemory;
    var free_idx: usize = 0;
    for (0..lhs_axes.len) |axis| {
        if (!lhs_used[axis]) {
            lhs_free[free_idx] = axis;
            free_idx += 1;
        }
    }
    const rhs_free = alloc.alloc(usize, rhs_free_count) catch return Error.OutOfMemory;
    free_idx = 0;
    for (0..rhs_axes.len) |axis| {
        if (!rhs_used[axis]) {
            rhs_free[free_idx] = axis;
            free_idx += 1;
        }
    }

    var out_pos_check: usize = 0;
    for (lhs_batch) |la| {
        if (out_axes[out_pos_check] != lhs_axes[la]) return Error.MalformedModule;
        out_pos_check += 1;
    }
    for (lhs_free) |la| {
        if (out_axes[out_pos_check] != lhs_axes[la]) return Error.MalformedModule;
        out_pos_check += 1;
    }
    for (rhs_free) |ra| {
        if (out_axes[out_pos_check] != rhs_axes[ra]) return Error.MalformedModule;
        out_pos_check += 1;
    }

    const target = frame.target;
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const out_entries = out_tensor.shape.entries();
    if (out_entries == 0 or contract_entries == 0) {
        return self.inlining.work.bind(&frame.environment, result, try self.zeroOf(target, out_key));
    }

    const lhs_lanes = try (try self.inlining.work.operand(frame.environment, op, 0)).allocated(alloc);
    const rhs_lanes = try (try self.inlining.work.operand(frame.environment, op, 1)).allocated(alloc);
    const elem_width = lhs_lanes.len;
    if (elem_width != rhs_lanes.len or (elem_width != 1 and elem_width != 2)) return Error.MalformedModule;

    if (self.ir.precision == .f32 and elem_width == 1 and lhs_contract.len > 0) {
        const lb_i64 = alloc.alloc(i64, lhs_batch.len) catch return Error.OutOfMemory;
        const rb_i64 = alloc.alloc(i64, rhs_batch.len) catch return Error.OutOfMemory;
        const lc_i64 = alloc.alloc(i64, lhs_contract.len) catch return Error.OutOfMemory;
        const rc_i64 = alloc.alloc(i64, rhs_contract.len) catch return Error.OutOfMemory;
        for (lhs_batch, lb_i64) |a, *o| o.* = @intCast(a);
        for (rhs_batch, rb_i64) |a, *o| o.* = @intCast(a);
        for (lhs_contract, lc_i64) |a, *o| o.* = @intCast(a);
        for (rhs_contract, rc_i64) |a, *o| o.* = @intCast(a);
        const out_dims = alloc.alloc(i64, out_axes.len) catch return Error.OutOfMemory;
        for (out_axes, out_dims) |extent, *d| d.* = @intCast(extent);
        const dot_ty = accy.choir.accyTensorType(ctx, .f32, out_dims) catch return Error.OutOfMemory;
        const dot_val = try self.place(target, (AccyDialect.DotGeneralOp.create(
            ctx,
            loc,
            lhs_lanes[0],
            rhs_lanes[0],
            dot_ty,
            lb_i64,
            rb_i64,
            lc_i64,
            rc_i64,
        ) catch return Error.OutOfMemory).op);
        const out_lane = if (out_axes.len == 0)
            try self.place(target, (LaneDialect.ReadOp.create(ctx, loc, dot_val, &.{}, self.ir.real) catch return Error.OutOfMemory).op)
        else
            dot_val;
        try laneCheckNumericTensor(self, frame, &.{out_lane}, out_axes, out_tensor.element);
        return self.inlining.work.bind(&frame.environment, result, try self.valueFrom(out_key, &.{out_lane}));
    }

    const exp_ty = try self.nativeType(.exponent);
    var map_op: ?LaneDialect.MapOp = null;
    const body = if (out_axes.len == 0) target else blk: {
        const res_types = try self.resultTypes(out_tensor.element, out_axes);
        const opened = try self.openMap(target, out_axes, res_types);
        map_op = opened;
        break :blk opened.getBody();
    };
    const out_coords: []const *ir.Value = if (map_op) |m| m.getBody().arguments.items else &.{};
    const lhs_coords = alloc.alloc(*ir.Value, lhs_axes.len) catch return Error.OutOfMemory;
    const rhs_coords = alloc.alloc(*ir.Value, rhs_axes.len) catch return Error.OutOfMemory;
    for (lhs_batch, rhs_batch, 0..) |la, ra, b| {
        lhs_coords[la] = out_coords[b];
        rhs_coords[ra] = out_coords[b];
    }
    for (lhs_free, 0..) |la, f| lhs_coords[la] = out_coords[lhs_batch.len + f];
    for (rhs_free, 0..) |ra, f| rhs_coords[ra] = out_coords[lhs_batch.len + lhs_free.len + f];

    var out_elem: [2]*ir.Value = undefined;
    if (contract_axes.len == 0) {
        const a_s = if (lhs_axes.len == 0) lhs_lanes[0] else try self.place(body, (LaneDialect.ReadOp.create(ctx, loc, lhs_lanes[0], lhs_coords, self.ir.real) catch return Error.OutOfMemory).op);
        const b_s = if (rhs_axes.len == 0) rhs_lanes[0] else try self.place(body, (LaneDialect.ReadOp.create(ctx, loc, rhs_lanes[0], rhs_coords, self.ir.real) catch return Error.OutOfMemory).op);
        if (elem_width == 1) {
            out_elem[0] = try self.place(body, (ArithDialect.MulOp.create(ctx, loc, a_s, b_s) catch return Error.OutOfMemory).op);
        } else {
            const a_e = if (lhs_axes.len == 0) lhs_lanes[1] else try self.place(body, (LaneDialect.ReadOp.create(ctx, loc, lhs_lanes[1], lhs_coords, exp_ty) catch return Error.OutOfMemory).op);
            const b_e = if (rhs_axes.len == 0) rhs_lanes[1] else try self.place(body, (LaneDialect.ReadOp.create(ctx, loc, rhs_lanes[1], rhs_coords, exp_ty) catch return Error.OutOfMemory).op);
            const prod = try weight_status.laneCallPair(self, body, .product, &.{ a_s, a_e, b_s, b_e });
            out_elem[0] = prod.s;
            out_elem[1] = prod.e;
        }
    } else {
        var init_carried: [2]*ir.Value = undefined;
        init_carried[0] = try self.realConstant(body, 0.0);
        if (elem_width == 2) init_carried[1] = try self.exponentConstant(body, 0);
        const walk = LaneDialect.WalkOp.create(
            ctx,
            loc,
            self.ir.natural,
            init_carried[0..elem_width],
            &.{},
            &.{},
            contract_entries,
            false,
        ) catch return Error.OutOfMemory;
        body.addOperation(walk.op) catch return Error.OutOfMemory;
        const wb = walk.getBody();
        var rem_k = wb.arguments.items[0];
        var level = contract_axes.len;
        while (level > 0) {
            level -= 1;
            const extent = try self.naturalConstant(wb, contract_axes[level]);
            const coord = try self.place(wb, (ArithDialect.RemOp.create(ctx, loc, rem_k, extent) catch return Error.OutOfMemory).op);
            rem_k = try self.place(wb, (ArithDialect.DivOp.create(ctx, loc, rem_k, extent) catch return Error.OutOfMemory).op);
            lhs_coords[lhs_contract[level]] = coord;
            rhs_coords[rhs_contract[level]] = coord;
        }
        const a_s = try self.place(wb, (LaneDialect.ReadOp.create(ctx, loc, lhs_lanes[0], lhs_coords, self.ir.real) catch return Error.OutOfMemory).op);
        const b_s = try self.place(wb, (LaneDialect.ReadOp.create(ctx, loc, rhs_lanes[0], rhs_coords, self.ir.real) catch return Error.OutOfMemory).op);
        var next_acc: [2]*ir.Value = undefined;
        if (elem_width == 1) {
            const prod = try self.place(wb, (ArithDialect.MulOp.create(ctx, loc, a_s, b_s) catch return Error.OutOfMemory).op);
            next_acc[0] = try self.place(wb, (ArithDialect.AddOp.create(ctx, loc, wb.arguments.items[1], prod) catch return Error.OutOfMemory).op);
        } else {
            const a_e = try self.place(wb, (LaneDialect.ReadOp.create(ctx, loc, lhs_lanes[1], lhs_coords, exp_ty) catch return Error.OutOfMemory).op);
            const b_e = try self.place(wb, (LaneDialect.ReadOp.create(ctx, loc, rhs_lanes[1], rhs_coords, exp_ty) catch return Error.OutOfMemory).op);
            const prod = try weight_status.laneCallPair(self, wb, .product, &.{ a_s, a_e, b_s, b_e });
            const sum = try weight_status.laneCallPair(self, wb, .sum, &.{ wb.arguments.items[1], wb.arguments.items[2], prod.s, prod.e });
            next_acc[0] = sum.s;
            next_acc[1] = sum.e;
        }
        wb.addOperation((LaneDialect.YieldOp.create(ctx, loc, next_acc[0..elem_width]) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;
        for (0..elem_width) |idx| out_elem[idx] = walk.op.getResult(idx).?;
    }

    var final_lanes: [2]*ir.Value = undefined;
    if (map_op) |m| {
        body.addOperation((LaneDialect.YieldOp.create(ctx, loc, out_elem[0..elem_width]) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;
        for (0..elem_width) |idx| final_lanes[idx] = m.op.getResult(idx).?;
    } else {
        @memcpy(final_lanes[0..elem_width], out_elem[0..elem_width]);
    }
    try laneCheckNumericTensor(self, frame, final_lanes[0..elem_width], out_axes, out_tensor.element);
    try self.inlining.work.bind(&frame.environment, result, try self.valueFrom(out_key, final_lanes[0..elem_width]));
}

pub fn laneEmitScatterAdd(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (op.getNumOperands() != 3 or op.getNumRegions() != 0 or op.getNumResults() != 1) {
        return Error.MalformedModule;
    }
    var attrs = op.getAttrs();
    if (attrs.next() != null) return Error.MalformedModule;

    const alloc = self.scratch();
    const base_operand = op.getOperand(0) orelse return Error.MalformedModule;
    const idx_operand = op.getOperand(1) orelse return Error.MalformedModule;
    const upd_operand = op.getOperand(2) orelse return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;

    const base_key = try signature.keyOf(base_operand);
    const idx_key = try signature.keyOf(idx_operand);
    const upd_key = try signature.keyOf(upd_operand);
    const res_key = try signature.keyOf(result);
    if (!std.mem.eql(u8, base_key, res_key)) return Error.MalformedModule;

    const base_tensor = try signature.tensorOf(alloc, base_key) orelse return Error.MalformedModule;
    const idx_tensor = try signature.tensorOf(alloc, idx_key) orelse return Error.MalformedModule;
    const upd_tensor = try signature.tensorOf(alloc, upd_key) orelse return Error.MalformedModule;

    if (!std.mem.eql(u8, base_tensor.element, upd_tensor.element)) return Error.MalformedModule;
    const domain = signature.Numeric.of(base_tensor.element) orelse return Error.MalformedModule;
    if (domain != .real and domain != .nnreal) return Error.MalformedModule;
    if (!std.mem.eql(u64, idx_tensor.shape.axes(), upd_tensor.shape.axes())) {
        return Error.MalformedModule;
    }
    const idx_target = try signature.indexOf(alloc, idx_tensor.element) orelse return Error.MalformedModule;
    if (!std.mem.eql(u64, idx_target.axes(), base_tensor.shape.axes())) {
        return Error.MalformedModule;
    }

    const base_val = try self.inlining.work.operand(frame.environment, op, 0);
    const target_entries = base_tensor.shape.entries();
    const update_entries = upd_tensor.shape.entries();
    if (target_entries == 0 or update_entries == 0) {
        return self.inlining.work.bind(&frame.environment, result, base_val);
    }

    const base_lanes = try base_val.allocated(alloc);
    const idx_lanes = try (try self.inlining.work.operand(frame.environment, op, 1)).allocated(alloc);
    const upd_lanes = try (try self.inlining.work.operand(frame.environment, op, 2)).allocated(alloc);
    const target_axes = base_tensor.shape.axes();
    const upd_axes = upd_tensor.shape.axes();
    const elem_width = base_lanes.len;
    if (elem_width != upd_lanes.len or (elem_width != 1 and elem_width != 2)) return Error.MalformedModule;
    if (idx_lanes.len != target_axes.len) return Error.MalformedModule;

    const target = frame.target;
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();

    if (target_axes.len == 0) {
        const reduced = try reduction_pass.reduceEntries(
            self,
            target,
            .sum,
            .{ .lanes = .{ .values = upd_lanes, .shape = upd_tensor.shape } },
            update_entries,
            elem_width,
        );
        var out_scalar: [2]*ir.Value = undefined;
        if (elem_width == 1) {
            out_scalar[0] = try self.place(target, (ArithDialect.AddOp.create(ctx, loc, base_lanes[0], reduced.value.s) catch return Error.OutOfMemory).op);
        } else {
            const sum = try weight_status.laneCallPair(self, target, .sum, &.{ base_lanes[0], base_lanes[1], reduced.value.s, reduced.value.e.? });
            out_scalar[0] = sum.s;
            out_scalar[1] = sum.e;
        }
        try laneCheckNumericTensor(self, frame, out_scalar[0..elem_width], target_axes, base_tensor.element);
        return self.inlining.work.bind(&frame.environment, result, try self.valueFrom(res_key, out_scalar[0..elem_width]));
    }

    const flat_idx_ty = accy.choir.accyTensorType(ctx, .u64, &.{@intCast(update_entries)}) catch return Error.OutOfMemory;
    const flat_idx: *ir.Value = if (upd_axes.len == 0) blk: {
        var pos = try self.naturalConstant(target, 0);
        for (target_axes, 0..) |extent, axis| {
            const coord = idx_lanes[axis];
            const below = try self.compareLanes(target, .ult, coord, try self.naturalConstant(target, extent));
            const clamped = try self.choose(target, below, coord, try self.naturalConstant(target, 0));
            const outer = if (axis == 0) pos else try self.place(target, (ArithDialect.MulOp.create(ctx, loc, pos, try self.naturalConstant(target, extent)) catch return Error.OutOfMemory).op);
            pos = try self.place(target, (ArithDialect.AddOp.create(ctx, loc, outer, clamped) catch return Error.OutOfMemory).op);
        }
        break :blk try self.place(target, (LaneDialect.SplatOp.create(ctx, loc, pos, flat_idx_ty) catch return Error.OutOfMemory).op);
    } else blk: {
        const upd_dims = alloc.alloc(i64, upd_axes.len) catch return Error.OutOfMemory;
        for (upd_axes, upd_dims) |extent, *d| d.* = @intCast(extent);
        const idx_map_ty = accy.choir.accyTensorType(ctx, .u64, upd_dims) catch return Error.OutOfMemory;
        const map = try self.openMap(target, upd_axes, &.{idx_map_ty});
        const mb = map.getBody();
        const coords = mb.arguments.items;
        var pos = try self.naturalConstant(mb, 0);
        for (target_axes, 0..) |extent, axis| {
            const coord = try self.place(mb, (LaneDialect.ReadOp.create(ctx, loc, idx_lanes[axis], coords, self.ir.natural) catch return Error.OutOfMemory).op);
            const below = try self.compareLanes(mb, .ult, coord, try self.naturalConstant(mb, extent));
            const clamped = try self.choose(mb, below, coord, try self.naturalConstant(mb, 0));
            const outer = if (axis == 0) pos else try self.place(mb, (ArithDialect.MulOp.create(ctx, loc, pos, try self.naturalConstant(mb, extent)) catch return Error.OutOfMemory).op);
            pos = try self.place(mb, (ArithDialect.AddOp.create(ctx, loc, outer, clamped) catch return Error.OutOfMemory).op);
        }
        mb.addOperation((LaneDialect.YieldOp.create(ctx, loc, &.{pos}) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;
        const raw_idx = map.op.getResult(0).?;
        break :blk if (upd_axes.len == 1)
            raw_idx
        else
            try self.place(target, (AccyDialect.ReshapeOp.create(ctx, loc, raw_idx, flat_idx_ty, &.{@intCast(update_entries)}) catch return Error.OutOfMemory).op);
    };

    if (elem_width == 1) {
        const dtype = self.realDType();
        const flat_base_ty = accy.choir.accyTensorType(ctx, dtype, &.{@intCast(target_entries)}) catch return Error.OutOfMemory;
        const flat_upd_ty = accy.choir.accyTensorType(ctx, dtype, &.{@intCast(update_entries)}) catch return Error.OutOfMemory;
        const flat_base = if (target_axes.len == 1)
            base_lanes[0]
        else
            try self.place(target, (AccyDialect.ReshapeOp.create(ctx, loc, base_lanes[0], flat_base_ty, &.{@intCast(target_entries)}) catch return Error.OutOfMemory).op);
        const flat_upd = if (upd_axes.len == 0)
            try self.place(target, (LaneDialect.SplatOp.create(ctx, loc, upd_lanes[0], flat_upd_ty) catch return Error.OutOfMemory).op)
        else if (upd_axes.len == 1)
            upd_lanes[0]
        else
            try self.place(target, (AccyDialect.ReshapeOp.create(ctx, loc, upd_lanes[0], flat_upd_ty, &.{@intCast(update_entries)}) catch return Error.OutOfMemory).op);
        const scattered = try self.place(target, (AccyDialect.ScatterAddOp.create(
            ctx,
            loc,
            flat_base,
            flat_idx,
            flat_upd,
            flat_base_ty,
            .{ .axis = 0, .batch_dims = 0 },
        ) catch return Error.OutOfMemory).op);
        const final_val = if (target_axes.len == 1)
            scattered
        else blk: {
            const target_dims = alloc.alloc(i64, target_axes.len) catch return Error.OutOfMemory;
            for (target_axes, target_dims) |extent, *d| d.* = @intCast(extent);
            break :blk try self.place(target, (AccyDialect.ReshapeOp.create(ctx, loc, scattered, base_lanes[0].type, target_dims) catch return Error.OutOfMemory).op);
        };
        try laneCheckNumericTensor(self, frame, &.{final_val}, target_axes, base_tensor.element);
        return self.inlining.work.bind(&frame.environment, result, try self.valueFrom(res_key, &.{final_val}));
    }

    const exp_ty = try self.nativeType(.exponent);
    const flat_upd_s_ty = accy.choir.accyTensorType(ctx, self.realDType(), &.{@intCast(update_entries)}) catch return Error.OutOfMemory;
    const flat_upd_e_ty = accy.choir.accyTensorType(ctx, .i64, &.{@intCast(update_entries)}) catch return Error.OutOfMemory;
    const flat_upd_s = if (upd_axes.len == 0)
        try self.place(target, (LaneDialect.SplatOp.create(ctx, loc, upd_lanes[0], flat_upd_s_ty) catch return Error.OutOfMemory).op)
    else if (upd_axes.len == 1)
        upd_lanes[0]
    else
        try self.place(target, (AccyDialect.ReshapeOp.create(ctx, loc, upd_lanes[0], flat_upd_s_ty, &.{@intCast(update_entries)}) catch return Error.OutOfMemory).op);
    const flat_upd_e = if (upd_axes.len == 0)
        try self.place(target, (LaneDialect.SplatOp.create(ctx, loc, upd_lanes[1], flat_upd_e_ty) catch return Error.OutOfMemory).op)
    else if (upd_axes.len == 1)
        upd_lanes[1]
    else
        try self.place(target, (AccyDialect.ReshapeOp.create(ctx, loc, upd_lanes[1], flat_upd_e_ty, &.{@intCast(update_entries)}) catch return Error.OutOfMemory).op);

    const res_types = try self.resultTypes(base_tensor.element, target_axes);
    const map = try self.openMap(target, target_axes, res_types);
    const mb = map.getBody();
    const t_pos = try self.rowMajor(mb, mb.arguments.items, target_axes);
    const base_s = try self.place(mb, (LaneDialect.ReadOp.create(ctx, loc, base_lanes[0], mb.arguments.items, self.ir.real) catch return Error.OutOfMemory).op);
    const base_e = try self.place(mb, (LaneDialect.ReadOp.create(ctx, loc, base_lanes[1], mb.arguments.items, exp_ty) catch return Error.OutOfMemory).op);
    const walk = LaneDialect.WalkOp.create(
        ctx,
        loc,
        self.ir.natural,
        &.{ base_s, base_e },
        &.{},
        &.{},
        update_entries,
        false,
    ) catch return Error.OutOfMemory;
    mb.addOperation(walk.op) catch return Error.OutOfMemory;
    const wb = walk.getBody();
    const u_pos = wb.arguments.items[0];
    const dst = try self.place(wb, (LaneDialect.ReadOp.create(ctx, loc, flat_idx, &.{u_pos}, self.ir.natural) catch return Error.OutOfMemory).op);
    const hit = try self.compareLanes(wb, .eq, dst, t_pos);
    const u_s = try self.place(wb, (LaneDialect.ReadOp.create(ctx, loc, flat_upd_s, &.{u_pos}, self.ir.real) catch return Error.OutOfMemory).op);
    const u_e = try self.place(wb, (LaneDialect.ReadOp.create(ctx, loc, flat_upd_e, &.{u_pos}, exp_ty) catch return Error.OutOfMemory).op);
    const added = try weight_status.laneCallPair(self, wb, .sum, &.{ wb.arguments.items[1], wb.arguments.items[2], u_s, u_e });
    const next_s = try self.choose(wb, hit, added.s, wb.arguments.items[1]);
    const next_e = try self.choose(wb, hit, added.e, wb.arguments.items[2]);
    wb.addOperation((LaneDialect.YieldOp.create(ctx, loc, &.{ next_s, next_e }) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    mb.addOperation((LaneDialect.YieldOp.create(ctx, loc, &.{ walk.op.getResult(0).?, walk.op.getResult(1).? }) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    const wide_out = [_]*ir.Value{ map.op.getResult(0).?, map.op.getResult(1).? };
    try laneCheckNumericTensor(self, frame, &wide_out, target_axes, base_tensor.element);
    try self.inlining.work.bind(&frame.environment, result, try self.valueFrom(res_key, &wide_out));
}

pub fn drawUniform(self: *Conversion, target: *ir.Block) Error!*ir.Value {
    const drawn = try drawWords(self, target);
    const drawing: draw_owner.Words = .{
        .ctx = self.ir.ctx,
        .block = target,
        .natural = self.ir.natural,
        .real = self.ir.real,
        .emission = self.ir.emission,
    };
    return drawing.uniform53(drawn[0], drawn[1]);
}

pub fn drawWords(self: *Conversion, target: *ir.Block) Error![philox.lanes]*ir.Value {
    if (self.ir.signature.applied) return Error.EffectfulFunction;
    if (self.lanes.draw_site >= draw_sites) return Error.DrawAddressExceeded;
    const loc = ir.Location.getUnknown();
    const drawing: draw_owner.Words = .{
        .ctx = self.ir.ctx,
        .block = target,
        .natural = self.ir.natural,
        .real = self.ir.real,
        .emission = self.ir.emission,
    };
    const position = self.lanes.occurrence.value orelse try self.naturalConstant(target, 0);
    const low = try self.place(target, (ArithDialect.AndOp.create(
        self.ir.ctx,
        loc,
        position,
        try self.naturalConstant(target, std.math.maxInt(u32)),
    ) catch return Error.OutOfMemory).op);
    const high = try self.place(target, (ArithDialect.UshrOp.create(
        self.ir.ctx,
        loc,
        position,
        try self.naturalConstant(target, 32),
    ) catch return Error.OutOfMemory).op);
    const zero = try drawing.constant(0);
    const site = try drawing.constant(self.lanes.draw_site);
    self.lanes.draw_site += 1;
    return drawing.words(&draw_layout, self.lanes.draw_key, .{
        .invocation = self.lanes.draw_invocation,
        .site = site,
        .occurrence = &.{ low, high },
        .particle = zero,
        .block = zero,
    });
}

pub fn drawWord(self: *Conversion, target: *ir.Block) Error!*ir.Value {
    const drawn = try drawWords(self, target);
    const loc = ir.Location.getUnknown();
    const high = try self.place(target, (ArithDialect.ShlOp.create(
        self.ir.ctx,
        loc,
        drawn[1],
        try self.naturalConstant(target, 32),
    ) catch return Error.OutOfMemory).op);
    return self.place(target, (ArithDialect.OrOp.create(self.ir.ctx, loc, high, drawn[0]) catch
        return Error.OutOfMemory).op);
}

pub fn enterLanes(self: *Conversion, body: *ir.Block) Error!void {
    const inlining = self.inlining.work;
    const entry = self.ir.entry;
    if (self.data.data_policy != null) return Error.TensorBesideMemory;
    inlining.frames.at(0).* = .{
        .operations = body.getOperations(),
        .environment = null,
        .destination = null,
        .target = entry,
    };
    inlining.depth = 1;
    if (self.ir.signature.looped) {
        inlining.frames.at(0).*.live = try self.emptyLane(entry, .boolean, true);
    }
    inlining.frames.at(0).*.latched = try self.naturalConstant(entry, runningWord(.none));
    const key = self.ir.signature.argument_key;
    const width = self.ir.signature.arguments.lanes;
    const loc = ir.Location.getUnknown();
    const draws_at = width + if (self.lanes.image) |image| image.capacity + 1 else 0;
    var drawn: [3]*ir.Value = undefined;
    for (&drawn, 0..) |*word, offset| word.* = try self.place(entry, (LaneDialect.ReadOp.create(
        self.ir.ctx,
        loc,
        self.ir.input,
        &.{try self.naturalConstant(entry, draws_at + offset)},
        self.ir.natural,
    ) catch return Error.OutOfMemory).op);
    self.lanes.draw_key = .{ drawn[0], drawn[1] };
    self.lanes.draw_invocation = drawn[2];
    self.ir.argument = try readWords(self, entry, self.ir.input, try self.naturalConstant(entry, 0), key);
    if (body.arguments.items.len == 1) {
        try inlining.bind(&inlining.frames.at(0).*.environment, body.arguments.items[0], self.ir.argument);
    }
}

pub fn emitLaneLoop(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    body: *ir.Block,
    bound: i64,
    live: *ir.Value,
) Error!void {
    const ctx = self.ir.ctx;
    const inlining = self.inlining.work;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    if (op.getNumOperands() != 1) return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const state_key = try signature.keyOf(op.getOperand(0).?);
    const state_leaves = try self.leavesIn(state_key, &.{});
    const payload_leaves = try self.leavesIn(key, &.{});
    const carried = state_leaves.len + payload_leaves.len;
    const initial = try self.scratch().alloc(*ir.Value, carried + 3);
    const types = try self.scratch().alloc(ir.Type, carried + 3);
    initial[0] = try firstAttempt(ctx, target, live, bound);
    types[0] = self.ir.natural;
    initial[1] = try self.emptyLane(target, .boolean, false);
    types[1] = try self.nativeType(.boolean);
    const start = try (try inlining.operand(frame.environment, op, 0)).flatten(initial[2..]);
    if (start.len != state_leaves.len) return Error.MalformedModule;
    for (state_leaves, types[2..][0..state_leaves.len]) |leaf, *typ| typ.* = try self.leafType(leaf);
    const payload_at = 2 + state_leaves.len;
    for (payload_leaves, 0..) |leaf, index| {
        initial[payload_at + index] = try self.zeroLeaf(target, leaf);
        types[payload_at + index] = try self.leafType(leaf);
    }
    const word_at = payload_at + payload_leaves.len;
    initial[word_at] = frame.latched orelse return Error.MalformedModule;
    types[word_at] = self.ir.natural;
    inlining.holdExhaustion();
    const count = word_at + 1;
    const loop = ScfDialect.WhileOp.create(ctx, loc, initial[0..count], types[0..count]) catch
        return Error.OutOfMemory;
    loop.op.setAttr(accy.choir.lane.bound_attr, ctx.getI64Attr(bound) catch
        return Error.OutOfMemory) catch return Error.OutOfMemory;
    target.addOperation(loop.op) catch return Error.OutOfMemory;
    const before = loop.getBeforeBlock();
    const open = try weight_status.reasonOpen(self, before, before.arguments.items[word_at]);
    try emitLoopCondition(ctx, before, bound, count, open);
    const after = loop.getAfterBlock();
    if (after.arguments.items.len != count) return Error.MalformedModule;
    const outer = self.lanes.occurrence;
    self.lanes.occurrence = try occurrenceAfter(
        self,
        after,
        outer,
        after.arguments.items[0],
        @intCast(@max(bound, 1)),
    );
    const state = try self.valueFrom(state_key, after.arguments.items[2..payload_at]);
    const depth = inlining.depth;
    try inlining.pushAttempt(body, frame.environment, after, after.arguments.items[0], bound, state);
    std.debug.assert(inlining.depth == depth + 1);
    inlining.frames.at(depth).*.latched = after.arguments.items[word_at];
    inlining.frames.at(depth).*.attempt_occurrence = outer;
    const payload = try self.scratch().alloc(*ir.Value, payload_leaves.len);
    for (payload[0..payload_leaves.len], payload_at..) |*lane, index| {
        lane.* = loop.op.getResult(index).?;
    }
    try inlining.bind(
        &frame.environment,
        result,
        try self.valueFrom(key, payload[0..payload_leaves.len]),
    );
    const word = loop.op.getResult(word_at).?;
    frame.latched = word;
    frame.live = try self.choose(
        target,
        try weight_status.reasonOpen(self, target, word),
        loop.op.getResult(1).?,
        try self.emptyLane(target, .boolean, false),
    );
}

pub fn laneAttemptYield(
    self: *Conversion,
    target: *ir.Block,
    attempt: Attempt,
    live: *ir.Value,
    value: Value,
    latched: *ir.Value,
) Error!void {
    self.lanes.occurrence = self.inlining.work.frames.at(self.inlining.work.depth).*.attempt_occurrence;
    const lanes = try self.scratch().alloc(*ir.Value, (try value.laneCount()) + 2);
    const outcome = try value.flatten(lanes[1..][0..try value.laneCount()]);
    if (outcome.len == 0) return Error.MalformedModule;
    const next = try self.place(target, (ArithDialect.AddOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        attempt.counter,
        try self.naturalConstant(target, 1),
    ) catch return Error.OutOfMemory).op);
    lanes[0], lanes[1] = try loseExhausted(self.ir.ctx, target, attempt, live, next, outcome[0]);
    lanes[1 + outcome.len] = latched;
    try endLoop(self.ir.ctx, target, lanes[0 .. 2 + outcome.len]);
}

pub fn emitLaneAnswer(
    self: *Conversion,
    target: *ir.Block,
    value: Value,
    live: ?*ir.Value,
    latched: *ir.Value,
) Error!void {
    const loc = ir.Location.getUnknown();
    const width = self.ir.signature.value.lanes;
    const total = width + @intFromBool(live != null);
    const words_type = accy.choir.accyTensorType(self.ir.ctx, .u64, &.{@intCast(@max(total, 1))}) catch
        return Error.OutOfMemory;
    var pieces: [2]*ir.Value = undefined;
    var count: usize = 0;
    if (live) |tag| {
        pieces[0] = try self.wordOf(target, tag, .boolean);
        count = 1;
    }
    if (width > 0) {
        const whole = try wordsOf(self, target, self.ir.signature.value_key, value);
        pieces[count] = if (live) |tag| try self.place(target, (ArithDialect.SelectOp.create(
            self.ir.ctx,
            loc,
            tag,
            whole,
            try self.place(target, (LaneDialect.SplatOp.create(
                self.ir.ctx,
                loc,
                try self.naturalConstant(target, 0),
                whole.type,
            ) catch return Error.OutOfMemory).op),
        ) catch return Error.OutOfMemory).op) else whole;
        count += 1;
    }
    const zero = try self.naturalConstant(target, 0);
    const answer = if (count == 0)
        try self.place(target, (LaneDialect.SplatOp.create(self.ir.ctx, loc, zero, words_type) catch
            return Error.OutOfMemory).op)
    else
        try self.place(target, (LaneDialect.WordsOp.create(self.ir.ctx, loc, pieces[0..count], words_type) catch
            return Error.OutOfMemory).op);
    var reason = try self.naturalConstant(target, @backingInt(Reason.none));
    for (std.enums.values(Reason)[1..]) |next| {
        reason = try self.choose(
            target,
            try self.compareLanes(
                target,
                .uge,
                latched,
                try self.naturalConstant(target, runningWord(next)),
            ),
            try self.naturalConstant(target, @backingInt(next)),
            reason,
        );
    }
    const returned = FuncDialect.ReturnOp.create(self.ir.ctx, loc, &.{ answer, reason }) catch
        return Error.OutOfMemory;
    target.addOperation(returned.op) catch return Error.OutOfMemory;
}
