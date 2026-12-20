const std = @import("std");
const choir = @import("choir");
const context = @import("context.zig");
const inlining_mod = @import("inlining.zig");
const buffer_placement = @import("buffer_placement.zig");
const data_owner = @import("../data/root.zig");
const signature = @import("../signature.zig");
const internal_layout = @import("../internal_layout.zig");
const weight_owner = @import("../weight.zig");
const categorical_owner = @import("../categorical.zig");

const conv_types = @import("types.zig");
const weight_status = @import("weight_status.zig");
const reduction_pass = @import("reduction.zig");
const data_closures = @import("data_closures.zig");
const emit_lanes = @import("emit_lanes.zig");
const emit_scalar = @import("emit_scalar.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const FuncDialect = choir.dialects.FuncDialect;
const MemrefDialect = choir.dialects.MemrefDialect;
const ScfDialect = choir.dialects.ScfDialect;

const Conversion = context.Conversion;
const Placed = buffer_placement.Placed;
const hold_symbol = conv_types.hold_symbol;
const viewOf = Conversion.viewOf;
const Frame = inlining_mod.Frame;

const Error = conv_types.Error;
const Kind = conv_types.Kind;
const View = conv_types.View;
const Value = conv_types.Value;
const Store = conv_types.Store;
const Deferred = conv_types.Deferred;
const Nest = conv_types.Nest;
const Reduction = conv_types.Reduction;
const Term = conv_types.Term;
const Attempt = conv_types.Attempt;
const max_components = conv_types.max_components;
const max_loop_lanes = conv_types.max_loop_lanes;
const reduction_partials = conv_types.reduction_partials;
const max_nest_carried = conv_types.max_nest_carried;
const max_fused = conv_types.max_fused;
const word_symbol = conv_types.word_symbol;
const runningWord = conv_types.runningWord;
const categoricalPositive = conv_types.categoricalPositive;
const loopBound = conv_types.loopBound;
const boundOf = conv_types.boundOf;
const nativeType = conv_types.nativeType;
const binary = conv_types.binary;
const firstAttempt = conv_types.firstAttempt;
const emitLoopCondition = conv_types.emitLoopCondition;
const loseExhausted = conv_types.loseExhausted;
const emitBranchYield = conv_types.emitBranchYield;
const guardLanes = conv_types.guardLanes;
const endLoop = conv_types.endLoop;
const reduction = conv_types.reduction;
const place = conv_types.place;

pub fn enter(self: *Conversion, body: *ir.Block) Error!void {
    const inlining = self.inlining.work;
    std.debug.assert(inlining.depth == 0);
    inlining.frames.at(0).* = .{
        .operations = body.getOperations(),
        .environment = null,
        .destination = null,
        .target = self.ir.entry,
    };
    inlining.depth = 1;
    if (self.ir.signature.looped) {
        inlining.frames.at(0).*.live = try self.emptyLane(self.ir.entry, .boolean, true);
    }
    if (self.ir.workspace.status != null) {
        inlining.frames.at(0).*.latched = try self.naturalConstant(
            self.ir.entry,
            runningWord(.none),
        );
    }
    if (self.core.addressed_draws) {
        self.lanes.draw_key = .{
            try self.loadWord(self.ir.entry, self.ir.chain, try self.indexConstant(self.ir.entry, 0)),
            try self.loadWord(self.ir.entry, self.ir.chain, try self.indexConstant(self.ir.entry, 1)),
        };
        self.lanes.draw_invocation = try self.loadWord(self.ir.entry, self.ir.chain, try self.indexConstant(self.ir.entry, 2));
    }
    if (self.data.data_policy) |policy| {
        const region = try policy.region();
        const exhausted = try self.reserve(1);
        const input: ?Placed = if (self.ir.signature.arguments.holdsData()) try self.reserve(1) else null;
        const placed = try self.reserve(region.lanes);
        const ceiling = try self.reserve(1);
        self.data.arena_ceiling = ceiling.word;
        const arena: data_owner.Arena = .{
            .words = self.words(),
            .base = try self.placedView(self.ir.entry, placed),
            .ceiling = try self.placedView(self.ir.entry, ceiling),
            .exhausted = try self.placedView(self.ir.entry, exhausted),
            .input = if (input) |word| try self.placedView(self.ir.entry, word) else null,
            .capacity = policy.words,
        };
        self.ir.workspace.data_exhausted = try signature.hostSize(exhausted.word);
        self.ir.workspace.data_input = if (input) |word| try signature.hostSize(word.word) else null;
        self.ir.workspace.data_arena = .{
            .word = placed.word,
            .lanes = region.lanes,
            .weights = self.status.weights,
            .input_words = policy.input_words,
        };
        try arena.reset(self.ir.entry);
        self.data.arena = arena;
        if (self.data.compact_arena and policy.words > 0) {
            try data_closures.reserveCompactScratch(self, body, policy.words);
        }
    } else if (self.ir.signature.arguments.holdsData() or self.ir.signature.value.holdsData()) {
        return Error.DataPolicyMissing;
    }
    const key = self.ir.signature.argument_key;
    if (self.ir.held) |held| {
        const parts = try signature.split(key, .product);
        const first = try signature.boundary(self.scratch(), parts[0]);
        const second = try signature.boundary(self.scratch(), parts[1]);
        if (first.bearing() and try self.weighted(parts[0])) try stage(self, parts[0]);
        self.ir.parts = .{
            try heldPart(self, held, parts[0], &first),
            try arrive(self, self.ir.input, parts[1], &second),
        };
        self.ir.argument = .split;
    } else self.ir.argument = try arrive(self, self.ir.input, key, &self.ir.signature.arguments);
    if (body.arguments.items.len != 1) return;
    try inlining.bind(&inlining.frames.at(0).*.environment, body.arguments.items[0], self.ir.argument);
}

pub fn heldPart(self: *Conversion, buffer: *ir.Value, key: []const u8, layout: *const signature.Layout) Error!Value {
    if (!layout.bearing()) return arrive(self, buffer, key, layout);
    const whole: View = .{ .buffer = buffer, .offset = try self.indexConstant(self.ir.entry, 0) };
    return weight_status.read(self, self.ir.entry, whole, key);
}

pub fn stage(self: *Conversion, key: []const u8) Error!void {
    const loc = ir.Location.getUnknown();
    const words_type = self.ir.input.type;
    const function = FuncDialect.FuncOp.create(
        self.ir.ctx,
        loc,
        hold_symbol,
        &.{ words_type, words_type },
        &.{},
    ) catch return Error.OutOfMemory;
    self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
    const block = function.getEntryBlock();
    const buffers = block.arguments.items;
    if (buffers.len != 2) return Error.MalformedModule;
    const start = try self.indexConstant(block, 0);
    const from: View = .{ .buffer = buffers[0], .offset = start };
    const to: View = .{ .buffer = buffers[1], .offset = start };
    try weight_status.move(self, block, try weight_status.readIn(self, block, from, key, .linear), key, to, .linear, self.status.weights);
    const returned = FuncDialect.ReturnOp.create(self.ir.ctx, loc, &.{}) catch return Error.OutOfMemory;
    block.addOperation(returned.op) catch return Error.OutOfMemory;
}

pub fn arrive(self: *Conversion, buffer: *ir.Value, key: []const u8, layout: *const signature.Layout) Error!Value {
    if (layout.bearing()) {
        const start = try self.indexConstant(self.ir.entry, 0);
        const whole: View = .{ .buffer = buffer, .offset = start };
        const kept = if (try self.weighted(key) or self.data.closure_plan != null) moved: {
            var to = try self.allocate(self.ir.entry, key);
            const linear = try weight_status.readIn(self, self.ir.entry, whole, key, .linear);
            try weight_status.move(self, self.ir.entry, linear, key, to, .linear, self.status.weights);
            to.lasting = true;
            break :moved to;
        } else whole;
        return weight_status.read(self, self.ir.entry, kept, key);
    }
    const flat = try layout.flat();
    var lanes: [max_components]*ir.Value = undefined;
    for (flat.slice(), lanes[0..flat.len], 0..) |kind, *lane, position| {
        const index = try self.indexConstant(self.ir.entry, position);
        lane.* = try self.laneOf(self.ir.entry, try self.loadWord(self.ir.entry, buffer, index), kind);
    }
    return weight_status.widen(self, self.ir.entry, key, lanes[0..flat.len]);
}

pub fn emitPair(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitPair(self, frame, op);
    const inlining = self.inlining.work;
    const target = frame.target;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const first = try inlining.operand(frame.environment, op, 0);
    const second = try inlining.operand(frame.environment, op, 1);
    const plan = if (frame.chain) |turn| inlining.chains.at(turn.chain).write else null;
    const projected = if (plan) |write| write.projected == op else false;
    if (projected or first == .closure or first == .pair or second == .closure or second == .pair or second == .list) {
        const deferred: Deferred = .{ .op = op, .environment = frame.environment };
        return inlining.bind(&frame.environment, result, .{ .pair = deferred });
    }
    if ((try self.layoutOf(key)).bearing()) {
        const parts = try signature.split(key, .product);
        const to = reuse: {
            if (plan) |write| if (write.pair == op) {
                const turn = frame.chain.?;
                const state = inlining.chains.at(turn.chain).sites[turn.site].node.state;
                if (write.second != null) return inlining.bind(&frame.environment, result, .{ .view = state });
                break :reuse state;
            };
            break :reuse try self.allocate(target, key);
        };
        const stored = try weight_status.storedValue(self, frame, parts[0], first, .call);
        try weight_status.write(self, target, stored, parts[0], to);
        try weight_status.write(
            self,
            target,
            try weight_status.storedValue(self, frame, parts[1], second, .call),
            parts[1],
            try self.at(target, to, try self.widthOf(parts[0])),
        );
        return inlining.bind(&frame.environment, result, .{ .view = to });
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

pub fn emitProjection(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitProjection(self, frame, op);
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
        .split => self.ir.parts[if (first) 0 else 1],
        .view => |whole| part: {
            const offset: u64 = if (first) 0 else try self.widthOf(parts[0]);
            const from = try self.at(frame.target, whole, offset);
            break :part try weight_status.read(self, frame.target, from, parts[if (first) 0 else 1]);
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

pub fn emitInjection(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitInjection(self, frame, op);
    const ctx = self.ir.ctx;
    const target = frame.target;
    const is_right = std.mem.eql(u8, op.name.name, "church.inr");
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const parts = try signature.split(key, .sum);
    if (self.data.arena == null and signature.holdsHead(key, .data)) {
        const deferred: Deferred = .{ .op = op, .environment = frame.environment };
        return self.inlining.work.bind(&frame.environment, result, .{ .injected = deferred });
    }
    const payload = try self.inlining.work.operand(frame.environment, op, 0);
    if ((try self.layoutOf(key)).bearing()) {
        const to = try self.allocate(target, key);
        const left = try self.widthOf(parts[0]);
        const right = try self.widthOf(parts[1]);
        try self.storeWord(
            target,
            try self.naturalConstant(target, @intFromBool(is_right)),
            to.buffer,
            to.offset,
        );
        const held = try self.at(target, to, if (is_right) 1 + left else 1);
        try weight_status.write(self, target, try weight_status.storedValue(
            self,
            frame,
            parts[if (is_right) 1 else 0],
            payload,
            .call,
        ), parts[if (is_right) 1 else 0], held);
        const unheld = try self.at(target, to, if (is_right) 1 else 1 + left);
        try self.clear(target, unheld, if (is_right) left else right);
        return self.inlining.work.bind(&frame.environment, result, .{ .view = to });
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
            if (!lanes[index].type.eql(try nativeType(ctx, kind))) return Error.MalformedModule;
        } else lanes[index] = try self.emptyLane(target, kind, index == 0 and is_right);
    }
    try self.inlining.work.bind(
        &frame.environment,
        result,
        try Value.fromLanes(lanes[0..layout.len]),
    );
}

pub fn emitSelect(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitSelect(self, frame, op);
    const inlining = self.inlining.work;
    const condition = try inlining.scalar(frame.environment, op, 0);
    const first = try inlining.operand(frame.environment, op, 1);
    const second = try inlining.operand(frame.environment, op, 2);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const selected = try selectValue(self, frame.target, condition, first, second, key);
    try inlining.bind(&frame.environment, result, selected);
}

fn selectValue(
    self: *Conversion,
    target: *ir.Block,
    condition: *ir.Value,
    first: Value,
    second: Value,
    key: []const u8,
) Error!Value {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    if ((try self.layoutOf(key)).bearing()) {
        const on_true = try viewOf(first);
        const on_false = try viewOf(second);
        const to = try self.allocate(target, key);
        const count = try self.widthOf(key);
        if (count > 0) {
            const loop = try self.forLoop(target, count, &.{});
            const body = loop.getBodyBlock();
            const iteration = loop.getInductionVar();
            const left = try self.loadWord(
                body,
                on_true.buffer,
                try self.indexSum(body, on_true.offset, iteration),
            );
            const right = try self.loadWord(
                body,
                on_false.buffer,
                try self.indexSum(body, on_false.offset, iteration),
            );
            const chosen = ArithDialect.SelectOp.create(ctx, loc, condition, left, right) catch
                return Error.OutOfMemory;
            const word = try self.place(body, chosen.op);
            try self.storeWord(
                body,
                word,
                to.buffer,
                try self.indexSum(body, to.offset, iteration),
            );
            try endLoop(ctx, body, &.{});
        }
        return .{ .view = to };
    }
    var lanes: [max_components]*ir.Value = undefined;
    var other_lanes: [max_components]*ir.Value = undefined;
    const left = try first.flatten(&lanes);
    const right = try second.flatten(&other_lanes);
    if (left.len != right.len) return Error.MalformedModule;
    for (left, right) |*lane, other| {
        if (!lane.*.type.eql(other.type)) return Error.MalformedModule;
        const select = ArithDialect.SelectOp.create(
            ctx,
            loc,
            condition,
            lane.*,
            other,
        ) catch
            return Error.OutOfMemory;
        target.addOperation(select.op) catch return Error.OutOfMemory;
        lane.* = select.getResult();
    }
    return Value.fromLanes(left);
}

pub fn emitCase(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitCase(self, frame, op);
    const ctx = self.ir.ctx;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const scrutinee_key = try signature.keyOf(operand);
    const parts = try signature.split(scrutinee_key, .sum);
    const scrutinee = try self.inlining.work.operand(frame.environment, op, 0);
    var payloads: [2]Value = undefined;
    const tag = switch (scrutinee) {
        .view => |whole| tag: {
            const left = try self.widthOf(parts[0]);
            payloads[0] = try weight_status.read(self, target, try self.at(target, whole, 1), parts[0]);
            payloads[1] = try weight_status.read(
                self,
                target,
                try self.at(target, whole, 1 + left),
                parts[1],
            );
            break :tag try self.laneOf(
                target,
                try self.loadWord(target, whole.buffer, whole.offset),
                .boolean,
            );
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
    var store: ?Store = null;
    var types: [max_components + 2]ir.Type = undefined;
    var values: usize = 0;
    if ((try self.layoutOf(key)).bearing()) {
        store = .{ .to = try self.allocate(target, key), .key = key };
    } else {
        const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
        for (flat.slice(), types[0..flat.len]) |kind, *typ| typ.* = try nativeType(ctx, kind);
        values = flat.len;
    }
    const tagged = values + @intFromBool(live != null);
    if (live != null) types[values] = try nativeType(ctx, .boolean);
    if (latched != null) types[tagged] = try nativeType(ctx, .natural);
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
        var results: [max_components]*ir.Value = undefined;
        for (results[0..values], 0..) |*lane, index| lane.* = branch.getResult(index).?;
        try self.inlining.work.bind(
            &frame.environment,
            result,
            try Value.fromLanes(results[0..values]),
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

pub fn emitLoop(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const inlining = self.inlining.work;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    if (op.getRegion(1) != null) return Error.MalformedModule;
    const region = op.getRegion(0) orelse return Error.MalformedModule;
    if (!region.hasOneBlock()) return Error.MalformedModule;
    const body = region.getEntryBlock() orelse return Error.MalformedModule;
    const bound = try loopBound(op);
    const live = frame.live orelse return Error.MalformedModule;
    if (self.lanes.arena_allocator != null) return emit_lanes.emitLaneLoop(self, frame, op, body, bound, live);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const layout = try self.layoutOf(key);
    if (op.getNumOperands() != 1) return Error.MalformedModule;
    if (frame.latched) |held| {
        try weight_status.latchWord(self, target, held);
        frame.latched = try self.naturalConstant(target, runningWord(.none));
    }
    var state_buffer: [max_components]*ir.Value = undefined;
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const state_key = try signature.keyOf(operand);
    if ((try self.layoutOf(state_key)).bearing()) return Error.ResultTypeNotCarried;
    const state_flat = try internal_layout.flatOf(self.scratch(), state_key, self.status.weights);
    const start = try inlining.operand(frame.environment, op, 0);
    const state_lanes = try start.flatten(&state_buffer);
    if (state_lanes.len != state_flat.len) return Error.MalformedModule;
    if (layout.bearing() and state_flat.len != 0) return Error.ResultTypeNotCarried;
    inlining.holdExhaustion();
    var store: ?Store = null;
    var flat = weight_owner.Flat{};
    if (layout.bearing()) {
        store = .{ .to = try self.allocate(target, key), .key = key };
        try self.clear(target, store.?.to, layout.lanes);
    } else {
        flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
    }
    const carried = state_flat.len + flat.len;
    if (carried > max_loop_lanes) {
        return signature.refuse(Error.LoopLanesExceeded, 0, carried);
    }
    var initial: [max_loop_lanes + 2]*ir.Value = undefined;
    var types: [max_loop_lanes + 2]ir.Type = undefined;
    initial[0] = try firstAttempt(ctx, target, live, bound);
    types[0] = try nativeType(ctx, .natural);
    initial[1] = try self.emptyLane(target, .boolean, false);
    types[1] = try nativeType(ctx, .boolean);
    for (state_flat.slice(), state_lanes, 2..) |kind, lane, index| {
        initial[index] = lane;
        types[index] = try nativeType(ctx, kind);
    }
    const payload_at = 2 + state_flat.len;
    for (flat.slice(), payload_at..) |kind, index| {
        initial[index] = try self.emptyLane(target, kind, false);
        types[index] = try nativeType(ctx, kind);
    }
    const count = payload_at + flat.len;
    const loop_compaction = try data_closures.prepareStateLoopCompaction(self, target, op, state_key, state_flat.len);
    const loop = ScfDialect.WhileOp.create(ctx, loc, initial[0..count], types[0..count]) catch
        return Error.OutOfMemory;
    target.addOperation(loop.op) catch return Error.OutOfMemory;
    const before = loop.getBeforeBlock();
    const open = if (self.ir.workspace.status != null) try weight_status.statusOpen(self, before) else null;
    try emitLoopCondition(ctx, before, bound, count, open);
    const after = loop.getAfterBlock();
    if (after.arguments.items.len != count) return Error.MalformedModule;
    const outer = self.lanes.occurrence;
    if (self.core.addressed_draws) {
        self.lanes.occurrence = try emit_lanes.occurrenceAfter(
            self,
            after,
            outer,
            after.arguments.items[0],
            @intCast(@max(bound, 1)),
        );
    }
    const depth = inlining.depth;
    const state = try Value.fromLanes(after.arguments.items[2..payload_at]);
    try inlining.pushAttempt(
        body,
        frame.environment,
        after,
        after.arguments.items[0],
        bound,
        state,
    );
    std.debug.assert(inlining.depth == depth + 1);
    inlining.frames.at(depth).*.attempt.?.compaction = loop_compaction;
    inlining.frames.at(depth).*.store = store;
    inlining.frames.at(depth).*.attempt_occurrence = outer;
    if (store) |written| {
        try inlining.bind(&frame.environment, result, .{ .view = written.to });
    } else {
        var payload: [max_components]*ir.Value = undefined;
        for (payload[0..flat.len], payload_at..) |*lane, index| {
            lane.* = loop.op.getResult(index).?;
        }
        try inlining.bind(
            &frame.environment,
            result,
            try Value.fromLanes(payload[0..flat.len]),
        );
    }
    const accepted = loop.op.getResult(1).?;
    if (self.ir.workspace.status == null) {
        frame.live = accepted;
        return;
    }
    const dead = try self.emptyLane(target, .boolean, false);
    const unlatched = try weight_status.statusOpen(self, target);
    const settled = ArithDialect.SelectOp.create(ctx, loc, unlatched, accepted, dead) catch
        return Error.OutOfMemory;
    frame.live = try self.place(target, settled.op);
}

pub fn stepLoop(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (!self.ir.signature.looped) return Error.MalformedModule;
    try emitLoop(self, frame, op);
}

pub fn emitAttemptStore(
    self: *Conversion,
    target: *ir.Block,
    attempt: Attempt,
    live: *ir.Value,
    value: Value,
    store: Store,
) Error!void {
    const whole = try viewOf(value);
    const tag = try self.laneOf(
        target,
        try self.loadWord(target, whole.buffer, whole.offset),
        .boolean,
    );
    try self.copy(
        target,
        try self.at(target, whole, 1),
        store.to,
        try self.widthOf(store.key),
        null,
    );
    const one = try self.naturalConstant(target, 1);
    const next = ArithDialect.AddOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        attempt.counter,
        one,
    ) catch
        return Error.OutOfMemory;
    const count, const accepted = try loseExhausted(
        self.ir.ctx,
        target,
        attempt,
        live,
        try self.place(target, next.op),
        tag,
    );
    if (attempt.compaction) |comp| {
        try data_closures.maybeResetAttemptArena(self, target, comp, live, tag);
    }
    try endLoop(self.ir.ctx, target, &.{ count, accepted });
}

pub fn openNest(
    self: *Conversion,
    frame: *Frame,
    shape: signature.Shape,
    carried: []const *ir.Value,
    limit: ?*ir.Value,
) Error!Nest {
    std.debug.assert(carried.len <= max_nest_carried);
    const axes = shape.axes();
    std.debug.assert(limit == null or axes.len == 1);
    const count = carried.len;
    var block = frame.target;
    var live = frame.live;
    var latched = frame.latched;
    var nest = Nest{ .body = undefined, .position = undefined, .live = null, .coordinates = try self.scratch().alloc(*ir.Value, shape.rank) };
    @memcpy(nest.carried[0..count], carried);
    const tagged = count + @intFromBool(live != null);
    const width = tagged + @intFromBool(latched != null);
    for (0..@max(axes.len, 1)) |level| {
        const extent: u64 = if (axes.len == 0) 1 else axes[level];
        var carry: [max_nest_carried + 2]*ir.Value = undefined;
        @memcpy(carry[0..count], nest.carried[0..count]);
        if (live) |tag| carry[count] = tag;
        if (latched) |held| carry[tagged] = held;
        const loop = if (limit) |bound|
            try self.forLoopTo(block, try self.place(block, (ArithDialect.CastOp.create(
                self.ir.ctx,
                ir.Location.getUnknown(),
                bound,
                self.ir.index,
            ) catch return Error.OutOfMemory).op), carry[0..width])
        else
            try self.forLoop(block, extent, carry[0..width]);
        var result: [max_nest_carried + 2]*ir.Value = undefined;
        for (result[0..width], 0..) |*lane, index| lane.* = loop.getResult(index).?;
        if (level > 0) {
            try endLoop(self.ir.ctx, block, result[0..width]);
        } else {
            @memcpy(nest.results[0..count], result[0..count]);
            if (live != null) frame.live = result[count];
            if (latched != null) frame.latched = result[tagged];
        }
        block = loop.getBodyBlock();
        @memcpy(nest.carried[0..count], loop.getIterArgs()[0..count]);
        if (live != null) live = loop.getIterArgs()[count];
        if (latched != null) latched = loop.getIterArgs()[tagged];
        const iteration = loop.getInductionVar();
        nest.position = if (level == 0) iteration else try self.indexSum(
            block,
            try self.scaled(block, nest.position, extent),
            iteration,
        );
        if (axes.len > 0) {
            const coordinate = ArithDialect.CastOp.create(
                self.ir.ctx,
                ir.Location.getUnknown(),
                iteration,
                self.ir.natural,
            ) catch
                return Error.OutOfMemory;
            nest.coordinates[level] = try self.place(block, coordinate.op);
        }
    }
    nest.body = block;
    nest.live = live;
    nest.latched = latched;
    return nest;
}

fn writeLane(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!bool {
    const turn = frame.chain orelse return false;
    const open = &self.inlining.work.chains.at(turn.chain).*;
    const plan = open.write orelse return false;
    const first = plan.first.table == op;
    const write = if (first) plan.first else plan.second orelse return false;
    if (write.table != op) return false;
    const node = open.sites[turn.site].node;
    const target = frame.target;
    const table = if (first) node.state else second: {
        const key = try signature.keyOf(plan.first.table.getResult(0).?);
        break :second try self.at(target, node.state, try self.widthOf(key));
    };
    if (write.shape.entries() != 0) {
        if (write.projection) |front| try emitProjection(self, frame, front);
        const value = try self.inlining.work.lookup(frame.environment, write.value);
        const position: TensorPosition = if (write.coordinate) |key| at: {
            var storage: [max_components]*ir.Value = undefined;
            const coordinates = try (try self.inlining.work.lookup(frame.environment, key)).flatten(&storage);
            break :at try tensorPosition(self, target, write.shape, coordinates, .write);
        } else current: {
            const cast = ArithDialect.CastOp.create(self.ir.ctx, .unknown, node.step, self.ir.index) catch return Error.OutOfMemory;
            break :current .{ .index = try self.place(target, cast.op) };
        };
        const offset = try self.scaled(target, position.index, try self.widthOf(write.element));
        const to: View = .{ .buffer = table.buffer, .offset = try self.indexSum(target, table.offset, offset) };
        const selected = if (position.valid) |valid|
            try selectValue(self, target, valid, value, try weight_status.read(self, target, to, write.element), write.element)
        else
            value;
        const stored = try weight_status.storedValue(self, frame, write.element, selected, .call);
        try weight_status.write(self, target, stored, write.element, to);
    }
    try self.inlining.work.bind(&frame.environment, op.getResult(0).?, .{ .view = table });
    return true;
}

pub fn emitMap(self: *Conversion, frame: *Frame, op: *ir.Operation, mapped: bool) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitMap(self, frame, op, mapped);
    if (!mapped and try writeLane(self, frame, op)) return;
    const region = op.getRegion(0) orelse return Error.MalformedModule;
    if (!region.hasOneBlock() or op.getRegion(1) != null) return Error.MalformedModule;
    const body = region.getEntryBlock() orelse return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const tensor = try signature.tensorOf(self.scratch(), key) orelse return Error.MalformedModule;
    if (self.core.addressed_draws and tensor.shape.entries() == 0) {
        const nothing = try self.allocate(frame.target, key);
        return self.inlining.work.bind(&frame.environment, result, .{ .view = nothing });
    }
    const lanes = try self.widthOf(tensor.element);
    const limit = if (mapped) null else try reduction_pass.boundedBuild(self, frame, op, tensor);
    const environment = frame.environment;
    var source: ?View = null;
    var source_key: []const u8 = "";
    if (mapped) {
        const operand = op.getOperand(0) orelse return Error.MalformedModule;
        const input = try signature.tensorOf(self.scratch(), try signature.keyOf(operand)) orelse
            return Error.MalformedModule;
        if (!std.mem.eql(
            u64,
            input.shape.axes(),
            tensor.shape.axes(),
        )) return Error.MalformedModule;
        source = try viewOf(try self.inlining.work.operand(environment, op, 0));
        source_key = input.element;
    }
    const fusion = try fusedReduction(self, op, tensor);
    var start: [max_nest_carried]*ir.Value = undefined;
    const count = if (fusion != null) try Term.laneCount(lanes) else 0;
    if (fusion != null) start[0] = try self.realConstant(frame.target, 0);
    if (count == 2) {
        start[1] = try (try self.weightEmit(frame.target)).ei(0);
    }
    const to: ?View = if (fusion != null) null else try self.allocate(frame.target, key);
    const prefix_base = self.core.prefix_count;
    try reduction_pass.prepareDraws(self, frame, body);
    const open = if (limit == null and try dischargeable(self, op, body, tensor))
        try weight_status.executionOpen(self, frame)
    else
        null;
    const discharged = open != null;
    const nest = if (discharged)
        try openDischarged(
            self,
            frame,
            open.?,
            tensor.shape,
            start[0..count],
            to,
            tensor.shape.entries() * lanes,
        )
    else
        try openNest(self, frame, tensor.shape, start[0..count], limit);
    if (to) |view| try self.inlining.work.bind(&frame.environment, result, .{ .view = view });
    const entry = nest.body;
    const outer_occurrence = self.lanes.occurrence;
    if (self.core.addressed_draws) {
        const position = try self.place(entry, (ArithDialect.CastOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            nest.position,
            self.ir.natural,
        ) catch return Error.OutOfMemory).op);
        self.lanes.occurrence = try emit_lanes.occurrenceAfter(
            self,
            entry,
            outer_occurrence,
            position,
            tensor.shape.entries(),
        );
    }
    const argument = if (source) |from| argument: {
        const offset = try self.scaled(entry, nest.position, try self.widthOf(source_key));
        const element = View{ .buffer = from.buffer, .offset = try self.indexSum(
            entry,
            from.offset,
            offset,
        ), .lasting = from.lasting };
        break :argument try weight_status.read(self, entry, element, source_key);
    } else try Value.fromLanes(nest.coordinates[0..tensor.shape.rank]);
    const slot: ?View = if (to) |view| .{
        .buffer = view.buffer,
        .offset = try self.indexSum(
            entry,
            view.offset,
            try self.scaled(entry, nest.position, lanes),
        ),
    } else null;
    try self.inlining.work.push(
        .{ .body = body, .environment = environment },
        argument,
        null,
        entry,
        true,
        nest.live,
    );
    const pushed = &self.inlining.work.frames.at(self.inlining.work.depth - 1).*;
    pushed.prefix_base = prefix_base;
    pushed.latched = nest.latched;
    pushed.discharged = discharged;
    if (self.core.addressed_draws) pushed.map_occurrence = outer_occurrence;
    if (slot) |view| {
        pushed.store = .{ .to = view, .key = tensor.element };
        return;
    }
    pushed.fused = @intCast(self.core.fused_count);
    self.core.fused[self.core.fused_count] = .{
        .source = result,
        .kind = fusion.?,
        .key = tensor.element,
        .position = nest.position,
        .running = Term.at(&nest.carried, 0, count),
        .result = Term.at(&nest.results, 0, count),
    };
    self.core.fused_count += 1;
}

pub fn dischargeable(
    self: *const Conversion,
    op: *ir.Operation,
    body: *ir.Block,
    tensor: signature.Tensor,
) Error!bool {
    if (self.status.discharge == .none) return false;
    if (self.ir.workspace.status == null or tensor.shape.entries() == 0) return false;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    if (!result.hasOneUse()) return false;
    const reader: *ir.Operation = @ptrCast(@alignCast(result.first_use.?.owner));
    if (reader.parent_block != op.parent_block) return false;
    const kind = reduction(reader.name.name) orelse return false;
    if (kind != .sum and kind != .prod) return false;
    const numeric = signature.Numeric.of(tensor.element) orelse return false;
    if (numeric != .real and numeric != .nnreal) return false;
    const answer = reader.getResult(0) orelse return Error.MalformedModule;
    if (!std.mem.eql(u8, try signature.keyOf(answer), tensor.element)) return false;

    var after = (op.parent_block orelse return Error.MalformedModule).getOperations();
    var reached = false;
    while (true) {
        const between = after.next() orelse return Error.MalformedModule;
        if (between == reader) break;
        if (reached and !weight_status.onlyReads(between.name.name)) return false;
        if (between == op) reached = true;
    }

    var operations = body.getOperations();
    while (true) {
        const inner = operations.next() orelse return Error.MalformedModule;
        if (std.mem.eql(u8, inner.name.name, "church.yield")) {
            const yielded = inner.getOperand(0) orelse return Error.MalformedModule;
            if (!yielded.isOpResult()) return false;
            const owner = yielded.getDefiningOp() orelse return false;
            const producer: *ir.Operation = @ptrCast(@alignCast(owner));
            return producer.parent_block == body and binary(producer.name.name) != null;
        }
        if (weight_status.onlyReads(inner.name.name)) continue;
        const arithmetic = binary(inner.name.name) orelse return false;
        if (arithmetic == .div or (arithmetic == .sub and numeric != .real)) return false;
        const value = inner.getResult(0) orelse return Error.MalformedModule;
        if (value.first_use == null) return false;
        if (signature.Numeric.of(try signature.keyOf(value)) != numeric) return false;
    }
}

pub fn openDischarged(
    self: *Conversion,
    frame: *Frame,
    open: *ir.Value,
    shape: signature.Shape,
    carried: []const *ir.Value,
    to: ?View,
    filled: u64,
) Error!Nest {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const running = frame.latched orelse
        try self.naturalConstant(frame.target, runningWord(.none));
    var types: [max_nest_carried + 1]ir.Type = undefined;
    for (carried, types[0..carried.len]) |value, *typ| typ.* = value.type;
    types[carried.len] = try nativeType(ctx, .natural);
    const branch = ScfDialect.IfOp.create(ctx, loc, open, types[0 .. carried.len + 1]) catch
        return Error.OutOfMemory;
    frame.target.addOperation(branch.op) catch return Error.OutOfMemory;

    const closed = branch.getElseBlock().?;
    if (to) |view| {
        const loop = try self.forLoop(closed, filled, &.{});
        const fill = loop.getBodyBlock();
        try self.storeWord(
            fill,
            try self.naturalConstant(fill, 0),
            view.buffer,
            try self.indexSum(fill, view.offset, loop.getInductionVar()),
        );
        try endLoop(ctx, fill, &.{});
    }
    var yielded: [max_nest_carried + 1]*ir.Value = undefined;
    @memcpy(yielded[0..carried.len], carried);
    yielded[carried.len] = running;
    try endLoop(ctx, closed, yielded[0 .. carried.len + 1]);

    var arm = frame.*;
    arm.target = branch.getThenBlock();
    arm.live = null;
    arm.latched = running;
    var nest = try openNest(self, &arm, shape, carried, null);
    @memcpy(yielded[0..carried.len], nest.results[0..carried.len]);
    yielded[carried.len] = arm.latched.?;
    try endLoop(ctx, arm.target, yielded[0 .. carried.len + 1]);
    for (nest.results[0..carried.len], 0..) |*lane, index| lane.* = branch.getResult(index).?;

    const word = branch.getResult(carried.len).?;
    if (frame.latched != null) frame.latched = word else try weight_status.latchWord(self, frame.target, word);
    if (self.status.discharge == .term) if (frame.live) |live| {
        frame.live = try self.both(frame.target, live, try weight_status.reasonOpen(self, frame.target, word));
    };
    return nest;
}

pub fn fusedReduction(
    self: *const Conversion,
    op: *ir.Operation,
    tensor: signature.Tensor,
) Error!?Reduction {
    const entries = tensor.shape.entries();
    if (self.core.fused_count == max_fused or entries == 0 or
        entries >= reduction_partials) return null;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    if (!result.hasOneUse()) return null;
    const reader: *ir.Operation = @ptrCast(@alignCast(result.first_use.?.owner));
    if (reader.parent_block != op.parent_block) return null;
    const kind = reduction(reader.name.name) orelse return null;
    const element = try signature.flatOf(self.scratch(), tensor.element);
    if (element.len != 1 or element.kinds[0] != .real) return Error.MalformedModule;
    return kind;
}

pub fn emitRequirePositiveTotal(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(operand);
    if (!std.mem.eql(u8, key, try signature.keyOf(result))) return Error.MalformedModule;
    const tensor = try signature.tensorOf(self.scratch(), key) orelse return Error.MalformedModule;
    if (!std.mem.eql(u8, tensor.element, "nnreal")) return Error.MalformedModule;
    var attrs = op.getAttrs();
    if (attrs.next() != null) return Error.MalformedModule;
    const value = try self.inlining.work.operand(frame.environment, op, 0);
    const target = frame.target;
    const valid = if (self.lanes.arena_allocator != null)
        try emit_lanes.lanePositiveTotal(self, frame, tensor.shape, value)
    else check: {
        const emit = try self.weightEmit(target);
        const classes = try reduction_pass.scan(self).classify(target, reduction_pass.HeldLanes{
            .words = self.words(),
            .weights = try viewOf(value),
            .paired = self.status.weights == .wide,
        }, try self.naturalConstant(target, tensor.shape.entries()));
        break :check try emit.both(classes.valid, classes.positive);
    };
    try weight_status.latchStatus(self, frame, valid, .numerical);
    try self.inlining.work.bind(&frame.environment, result, value);
}

pub fn emitCategorical(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitCategorical(self, frame, op);
    const positive = try categoricalPositive(op);
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    if (self.ir.signature.applied) return Error.EffectfulFunction;
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const count = try reduction_pass.categoricalLanes(self, operand);
    const weights = try viewOf(try self.inlining.work.operand(frame.environment, op, 0));
    const prefix = try reduction_pass.prefixOf(self, weights, operand) orelse try reduction_pass.emitPrefixSum(
        self,
        frame,
        weights,
        count,
        try reduction_pass.liveLanes(self, frame, operand, count),
    );
    const emit = try self.weightEmit(target);
    const total = prefix.total;
    const zero = try self.naturalConstant(target, 0);
    const valid = try emit.cmp(
        .ne,
        total,
        try emit.int(self.ir.natural, @bitCast(categorical_owner.failure)),
    );
    try weight_status.latchStatus(self, frame, if (positive)
        try emit.both(valid, try emit.cmp(.ne, total, zero))
    else
        valid, .numerical);
    try weight_status.refuseLost(self, frame, try emit.cmp(.eq, total, zero));
    const word = if (self.core.addressed_draws)
        try emit_lanes.drawWord(self, target)
    else
        try self.place(target, try emit_scalar.emitDraw(self, frame, word_symbol, self.ir.natural, &self.core.declared_word));
    const scan_ = reduction_pass.scan(self);
    const branch = ScfDialect.IfOp.create(
        ctx,
        loc,
        try scan_.drawable(target, total),
        &.{self.ir.index},
    ) catch return Error.OutOfMemory;
    target.addOperation(branch.op) catch return Error.OutOfMemory;
    const drawn = branch.getThenBlock();
    const t = try reduction_pass.emitTarget(self, drawn, word, total);
    try endLoop(ctx, drawn, &.{if (prefix.guide) |guide|
        try scan_.guided(drawn, prefix.sums, t, guide.shift, guide.table)
    else
        try scan_.search(
            drawn,
            prefix.sums,
            t,
            prefix.live orelse try self.naturalConstant(drawn, count),
            64 - @clz(count - 1),
        )});
    const even = branch.getElseBlock() orelse return Error.MalformedModule;
    const lane = if (self.core.addressed_draws)
        try reduction_pass.emitTarget(self, even, word, prefix.live orelse try self.naturalConstant(even, count))
    else
        try scan_.uniformLane(even, word, try self.naturalConstant(even, count));
    try endLoop(ctx, even, &.{try self.place(even, (ArithDialect.CastOp.create(
        ctx,
        loc,
        lane,
        self.ir.index,
    ) catch return Error.OutOfMemory).op)});
    const chosen = try self.place(target, (ArithDialect.CastOp.create(
        ctx,
        loc,
        branch.op.getResult(0).?,
        self.ir.natural,
    ) catch return Error.OutOfMemory).op);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try self.inlining.work.bind(&frame.environment, result, .{ .scalar = chosen });
}

pub fn emitTensorLiteral(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitTensorLiteral(self, frame, op);
    if (op.getNumOperands() != 0) return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    _ = try signature.tensorOf(self.scratch(), key) orelse return Error.MalformedModule;
    const count = try signature.lanesOf(self.scratch(), key);
    const root = op.getAttr("entries") orelse return Error.MalformedModule;
    try self.ir.literals.add(count, root);
    var storage: [signature.max_literal_lanes]i64 = undefined;
    const payload = try signature.literalWords(self.scratch(), key, root, &storage);
    if (payload.len != count) return Error.MalformedModule;
    const target = frame.target;
    if (count == 0) {
        const nothing = try self.allocate(target, key);
        return self.inlining.work.bind(&frame.environment, result, .{ .view = nothing });
    }
    if (self.hybrid != null) {
        const raw = try self.allocateLanes(target, count);
        for (payload, 0..) |encoded_word, position| {
            const word_bits: u64 = @bitCast(encoded_word);
            try self.storeWord(
                target,
                try self.naturalConstant(target, word_bits),
                raw.buffer,
                try self.shifted(target, raw.offset, position),
            );
        }
        if (try self.widthOf(key) == count) {
            return self.inlining.work.bind(&frame.environment, result, .{ .view = raw });
        }
        const to = try self.allocate(target, key);
        try weight_status.move(self, target, .{ .view = raw }, key, to, .linear, self.status.weights);
        return self.inlining.work.bind(&frame.environment, result, .{ .view = to });
    }
    {
        var table_bytes: [signature.max_literal_lanes * @sizeOf(u64)]u8 = undefined;
        for (payload, 0..) |encoded_word, position| {
            std.mem.writeInt(i64, table_bytes[position * 8 ..][0..8], encoded_word, .little);
        }
        var name_bytes: ["church_literal_".len + 20]u8 = undefined;
        const name = std.fmt.bufPrint(
            &name_bytes,
            "church_literal_{d}",
            .{self.ir.literals.operations},
        ) catch
            return Error.MalformedModule;
        const table_type =
            MemrefDialect.getMemrefType1D(self.ir.ctx, count, self.ir.natural, .host) catch
                return Error.OutOfMemory;
        const table = MemrefDialect.GlobalOp.create(self.ir.ctx, ir.Location.getUnknown(), .{
            .sym_name = name,
            .memref_type = table_type,
            .alignment = @alignOf(u64),
            .constant = true,
            .initial = table_bytes[0 .. payload.len * @sizeOf(u64)],
        }) catch return Error.OutOfMemory;
        self.ir.module.addOperation(table.op) catch return Error.OutOfMemory;
        const source = try self.place(target, (MemrefDialect.GetGlobalOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            name,
            table_type,
        ) catch return Error.OutOfMemory).op);
        const from: View = .{ .buffer = source, .offset = try self.indexConstant(target, 0) };
        if (try self.widthOf(key) == count) {
            return self.inlining.work.bind(&frame.environment, result, .{ .view = from });
        }
        const to = try self.allocate(target, key);
        try weight_status.move(self, target, .{ .view = from }, key, to, .linear, self.status.weights);
        try self.inlining.work.bind(&frame.environment, result, .{ .view = to });
    }
}

const TensorPosition = struct {
    index: *ir.Value,
    valid: ?*ir.Value = null,
};

fn tensorPosition(
    self: *Conversion,
    target: *ir.Block,
    shape: signature.Shape,
    coordinates: []const *ir.Value,
    access: enum { read, write },
) Error!TensorPosition {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    if (coordinates.len != shape.rank) return Error.MalformedModule;
    var valid: ?*ir.Value = null;
    var position = try self.indexConstant(target, 0);
    for (shape.axes(), coordinates, 0..) |extent, coordinate, axis| {
        if (!coordinate.type.eql(self.ir.natural)) return Error.MalformedModule;
        const known = boundOf(coordinate);
        const kept: ?*ir.Value = if (known != null and known.? <= extent) coordinate else null;
        const iteration = ArithDialect.CastOp.create(
            ctx,
            loc,
            kept orelse clamped: {
                const below = ArithDialect.CmpOp.create(
                    ctx,
                    loc,
                    .ult,
                    coordinate,
                    try self.naturalConstant(target, extent),
                ) catch
                    return Error.OutOfMemory;
                const inside = try self.place(target, below.op);
                if (access == .write) valid = if (valid) |earlier| try self.bothLanes(target, earlier, inside) else inside;
                const zero = try self.emptyLane(target, .natural, false);
                const select = ArithDialect.SelectOp.create(
                    ctx,
                    loc,
                    inside,
                    coordinate,
                    zero,
                ) catch
                    return Error.OutOfMemory;
                break :clamped try self.place(target, select.op);
            },
            self.ir.index,
        ) catch
            return Error.OutOfMemory;
        const outer = if (axis == 0) position else try self.scaled(target, position, extent);
        position = try self.indexSum(target, outer, try self.place(target, iteration.op));
    }
    return .{ .index = position, .valid = valid };
}

pub fn emitTensorIndex(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitTensorIndex(self, frame, op);
    const target = frame.target;
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(operand);
    const tensor = try signature.tensorOf(self.scratch(), key) orelse return Error.MalformedModule;
    const held = try self.inlining.work.operand(frame.environment, op, 0);
    const whole = try viewOf(held);
    var storage: [max_components]*ir.Value = undefined;
    const coordinates = try (try self.inlining.work.operand(
        frame.environment,
        op,
        1,
    )).flatten(&storage);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    if (coordinates.len != tensor.shape.rank) return Error.MalformedModule;
    if (tensor.shape.entries() == 0) {
        return self.inlining.work.bind(
            &frame.environment,
            result,
            try weight_status.zeroValue(self, target, tensor.element),
        );
    }
    const position = (try tensorPosition(self, target, tensor.shape, coordinates, .read)).index;
    const width = try self.widthOf(tensor.element);
    const offset = try self.scaled(target, position, width);
    const from = View{ .buffer = whole.buffer, .offset = try self.indexSum(
        target,
        whole.offset,
        offset,
    ), .lasting = whole.lasting };
    try self.inlining.work.bind(&frame.environment, result, try weight_status.read(self, target, from, tensor.element));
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

fn computeStrides(allocator: std.mem.Allocator, axes: []const u64) Error![]const u64 {
    const strides = allocator.alloc(u64, axes.len) catch return Error.OutOfMemory;
    var stride: u64 = 1;
    var index = axes.len;
    while (index > 0) {
        index -= 1;
        strides[index] = stride;
        stride = std.math.mul(u64, stride, axes[index]) catch return Error.ShapeOverflow;
    }
    return strides;
}

fn loadNumericTerm(
    self: *Conversion,
    target: *ir.Block,
    view: View,
    elem_index: *ir.Value,
    elem_width: u64,
) Error!Term {
    const base = try self.indexSum(target, view.offset, try self.scaled(target, elem_index, elem_width));
    const s = try self.laneOf(target, try self.loadWord(target, view.buffer, base), .real);
    if (elem_width == 1) return .{ .s = s };
    const e_word = try self.loadWord(target, view.buffer, try self.shifted(target, base, 1));
    return .{ .s = s, .e = try self.laneOf(target, e_word, .exponent) };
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

pub fn emitDotGeneral(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitDotGeneral(self, frame, op);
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
    const lhs_view = try viewOf(try self.inlining.work.operand(frame.environment, op, 0));
    const rhs_view = try viewOf(try self.inlining.work.operand(frame.environment, op, 1));
    const out_view = try self.allocate(target, out_key);
    const elem_width = try Term.laneCount(try self.widthOf(out_tensor.element));
    const out_entries = out_tensor.shape.entries();

    if (out_entries == 0) {
        return self.inlining.work.bind(&frame.environment, result, .{ .view = out_view });
    }
    if (contract_entries == 0) {
        try self.clear(target, out_view, out_entries * elem_width);
        return self.inlining.work.bind(&frame.environment, result, .{ .view = out_view });
    }

    const lhs_strides = try computeStrides(alloc, lhs_axes);
    const rhs_strides = try computeStrides(alloc, rhs_axes);

    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const nest = try openNest(self, frame, out_tensor.shape, &.{}, null);
    var inner_frame = frame.*;
    inner_frame.target = nest.body;
    inner_frame.live = nest.live;
    inner_frame.latched = nest.latched;
    inner_frame.discharged = false;

    const body = inner_frame.target;
    const out_coord_idx = alloc.alloc(*ir.Value, out_axes.len) catch return Error.OutOfMemory;
    for (nest.coordinates[0..out_axes.len], out_coord_idx) |coord, *idx_val| {
        idx_val.* = try self.place(body, (ArithDialect.CastOp.create(
            ctx,
            loc,
            coord,
            self.ir.index,
        ) catch return Error.OutOfMemory).op);
    }

    var lhs_base = try self.indexConstant(body, 0);
    var rhs_base = try self.indexConstant(body, 0);
    for (lhs_batch, rhs_batch, 0..) |la, ra, b| {
        lhs_base = try self.indexSum(body, lhs_base, try self.scaled(body, out_coord_idx[b], lhs_strides[la]));
        rhs_base = try self.indexSum(body, rhs_base, try self.scaled(body, out_coord_idx[b], rhs_strides[ra]));
    }
    for (lhs_free, 0..) |la, f| {
        const coord = out_coord_idx[lhs_batch.len + f];
        lhs_base = try self.indexSum(body, lhs_base, try self.scaled(body, coord, lhs_strides[la]));
    }
    for (rhs_free, 0..) |ra, f| {
        const coord = out_coord_idx[lhs_batch.len + lhs_free.len + f];
        rhs_base = try self.indexSum(body, rhs_base, try self.scaled(body, coord, rhs_strides[ra]));
    }

    const out_val: Value = if (contract_axes.len == 0) outer_prod: {
        const a = try loadNumericTerm(self, body, lhs_view, lhs_base, elem_width);
        const b = try loadNumericTerm(self, body, rhs_view, rhs_base, elem_width);
        if (elem_width == 1) {
            const prod = try self.place(body, (ArithDialect.MulOp.create(ctx, loc, a.s, b.s) catch
                return Error.OutOfMemory).op);
            break :outer_prod .{ .scalar = prod };
        }
        const wide_prod = try weight_status.callPair(self, body, .product, &.{ a.s, a.e.?, b.s, b.e.? });
        break :outer_prod try Value.fromLanes(&.{ wide_prod.s, wide_prod.e });
    } else contracted: {
        var init_acc: [2]*ir.Value = undefined;
        init_acc[0] = try self.realConstant(body, 0.0);
        if (elem_width == 2) init_acc[1] = try self.exponentConstant(body, 0);
        var k_block = body;
        var k_lhs = lhs_base;
        var k_rhs = rhs_base;
        var k_acc: [2]*ir.Value = undefined;
        @memcpy(k_acc[0..elem_width], init_acc[0..elem_width]);
        var outer_results: [2]*ir.Value = undefined;
        for (0..contract_axes.len) |level| {
            const loop = try self.forLoop(k_block, contract_axes[level], k_acc[0..elem_width]);
            var loop_res: [2]*ir.Value = undefined;
            for (0..elem_width) |lane| loop_res[lane] = loop.getResult(lane).?;
            if (level > 0) {
                try endLoop(ctx, k_block, loop_res[0..elem_width]);
            } else {
                @memcpy(outer_results[0..elem_width], loop_res[0..elem_width]);
            }
            k_block = loop.getBodyBlock();
            for (0..elem_width) |lane| k_acc[lane] = loop.getIterArgs()[lane];
            const k_iv = loop.getInductionVar();
            k_lhs = try self.indexSum(k_block, k_lhs, try self.scaled(k_block, k_iv, lhs_strides[lhs_contract[level]]));
            k_rhs = try self.indexSum(k_block, k_rhs, try self.scaled(k_block, k_iv, rhs_strides[rhs_contract[level]]));
        }
        const a = try loadNumericTerm(self, k_block, lhs_view, k_lhs, elem_width);
        const b = try loadNumericTerm(self, k_block, rhs_view, k_rhs, elem_width);
        var next_acc: [2]*ir.Value = undefined;
        if (elem_width == 1) {
            const prod = try self.place(k_block, (ArithDialect.MulOp.create(ctx, loc, a.s, b.s) catch
                return Error.OutOfMemory).op);
            next_acc[0] = try self.place(k_block, (ArithDialect.AddOp.create(ctx, loc, k_acc[0], prod) catch
                return Error.OutOfMemory).op);
        } else {
            const prod = try weight_status.callPair(self, k_block, .product, &.{ a.s, a.e.?, b.s, b.e.? });
            const sum = try weight_status.callPair(self, k_block, .sum, &.{ k_acc[0], k_acc[1], prod.s, prod.e });
            next_acc[0] = sum.s;
            next_acc[1] = sum.e;
        }
        try endLoop(ctx, k_block, next_acc[0..elem_width]);
        break :contracted if (elem_width == 1)
            .{ .scalar = outer_results[0] }
        else
            try Value.fromLanes(outer_results[0..2]);
    };

    try weight_status.checkNumericResult(self, &inner_frame, out_tensor.element, out_val);
    const out_slot = View{
        .buffer = out_view.buffer,
        .offset = try self.indexSum(body, out_view.offset, try self.scaled(body, nest.position, elem_width)),
    };
    try weight_status.write(self, body, out_val, out_tensor.element, out_slot);

    var yield_vals: [2]*ir.Value = undefined;
    var yield_len: usize = 0;
    if (inner_frame.live) |tag| {
        yield_vals[yield_len] = tag;
        yield_len += 1;
    }
    if (inner_frame.latched) |held| {
        yield_vals[yield_len] = held;
        yield_len += 1;
    }
    try endLoop(ctx, body, yield_vals[0..yield_len]);
    try self.inlining.work.bind(&frame.environment, result, .{ .view = out_view });
}

pub fn emitScatterAdd(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitScatterAdd(self, frame, op);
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

    const target = frame.target;
    const base_view = try viewOf(try self.inlining.work.operand(frame.environment, op, 0));
    const idx_view = try viewOf(try self.inlining.work.operand(frame.environment, op, 1));
    const upd_view = try viewOf(try self.inlining.work.operand(frame.environment, op, 2));
    const out_view = try self.allocate(target, res_key);
    const elem_width = try self.widthOf(base_tensor.element);
    const target_entries = base_tensor.shape.entries();
    const update_entries = upd_tensor.shape.entries();

    try self.copy(target, base_view, out_view, target_entries * elem_width, null);
    if (target_entries == 0 or update_entries == 0) {
        return self.inlining.work.bind(&frame.environment, result, .{ .view = out_view });
    }

    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    var carry: [2]*ir.Value = undefined;
    var carry_len: usize = 0;
    const live_slot: ?usize = if (frame.live) |tag| slot: {
        const s = carry_len;
        carry[s] = tag;
        carry_len += 1;
        break :slot s;
    } else null;
    const latch_slot: ?usize = if (frame.latched) |held| slot: {
        const s = carry_len;
        carry[s] = held;
        carry_len += 1;
        break :slot s;
    } else null;

    const loop = try self.forLoop(target, update_entries, carry[0..carry_len]);
    if (live_slot) |s| frame.live = loop.getResult(s).?;
    if (latch_slot) |s| frame.latched = loop.getResult(s).?;

    const body = loop.getBodyBlock();
    var loop_frame = frame.*;
    loop_frame.target = body;
    loop_frame.live = if (live_slot) |s| loop.getIterArgs()[s] else null;
    loop_frame.latched = if (latch_slot) |s| loop.getIterArgs()[s] else null;
    loop_frame.discharged = false;

    const u = loop.getInductionVar();
    const target_axes = base_tensor.shape.axes();
    const target_rank = target_axes.len;

    var dst_pos = try self.indexConstant(body, 0);
    if (target_rank > 0) {
        const idx_base = try self.indexSum(body, idx_view.offset, try self.scaled(body, u, target_rank));
        for (target_axes, 0..) |extent, axis| {
            const coord = try self.loadWord(body, idx_view.buffer, try self.shifted(body, idx_base, axis));
            const below = try self.place(body, (ArithDialect.CmpOp.create(
                ctx,
                loc,
                .ult,
                coord,
                try self.naturalConstant(body, extent),
            ) catch return Error.OutOfMemory).op);
            const clamped = try self.place(body, (ArithDialect.SelectOp.create(
                ctx,
                loc,
                below,
                coord,
                try self.emptyLane(body, .natural, false),
            ) catch return Error.OutOfMemory).op);
            const coord_idx = try self.place(body, (ArithDialect.CastOp.create(
                ctx,
                loc,
                clamped,
                self.ir.index,
            ) catch return Error.OutOfMemory).op);
            const outer = if (axis == 0) dst_pos else try self.scaled(body, dst_pos, extent);
            dst_pos = try self.indexSum(body, outer, coord_idx);
        }
    }

    const cur = try loadNumericTerm(self, body, out_view, dst_pos, elem_width);
    const upd = try loadNumericTerm(self, body, upd_view, u, elem_width);
    const sum_val: Value = if (elem_width == 1)
        .{ .scalar = try self.place(body, (ArithDialect.AddOp.create(ctx, loc, cur.s, upd.s) catch
            return Error.OutOfMemory).op) }
    else wide: {
        const wide_sum = try weight_status.callPair(self, body, .sum, &.{ cur.s, cur.e.?, upd.s, upd.e.? });
        break :wide try Value.fromLanes(&.{ wide_sum.s, wide_sum.e });
    };

    try weight_status.checkNumericResult(self, &loop_frame, base_tensor.element, sum_val);
    const dst_slot = View{
        .buffer = out_view.buffer,
        .offset = try self.indexSum(body, out_view.offset, try self.scaled(body, dst_pos, elem_width)),
    };
    try weight_status.write(self, body, sum_val, base_tensor.element, dst_slot);

    var yield_vals: [2]*ir.Value = undefined;
    var yield_len: usize = 0;
    if (loop_frame.live) |tag| {
        yield_vals[yield_len] = tag;
        yield_len += 1;
    }
    if (loop_frame.latched) |held| {
        yield_vals[yield_len] = held;
        yield_len += 1;
    }
    try endLoop(ctx, body, yield_vals[0..yield_len]);
    try self.inlining.work.bind(&frame.environment, result, .{ .view = out_view });
}

pub fn emitReduce(self: *Conversion, frame: *Frame, op: *ir.Operation, kind: Reduction) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneEmitReduce(self, frame, op, kind);
    const target = frame.target;
    const operand = op.getOperand(0) orelse return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const result_key = try signature.keyOf(result);
    if (reduction_pass.takeFused(self, operand)) |entry| {
        const answer = try entry.value();
        try weight_status.checkNumericResult(self, frame, result_key, answer);
        return self.inlining.work.bind(&frame.environment, result, answer);
    }
    const key = try signature.keyOf(operand);
    const tensor = try signature.tensorOf(self.scratch(), key) orelse return Error.MalformedModule;
    const element = try signature.flatOf(self.scratch(), tensor.element);
    if (element.len != 1 or element.kinds[0] != .real) return Error.MalformedModule;
    const entries = tensor.shape.entries();
    const width = try self.widthOf(tensor.element);
    if (width != try self.widthOf(result_key)) return Error.MalformedModule;
    const whole = try viewOf(try self.inlining.work.operand(frame.environment, op, 0));
    const reduced = try reduction_pass.reduceEntries(self, target, kind, .{ .memory = whole }, entries, width);
    return reduction_pass.finishReduction(self, frame, result, reduced);
}

pub fn exportAnswer(self: *Conversion, target: *ir.Block, value: Value, live: ?*ir.Value) Error!void {
    const to: View = .{
        .buffer = self.ir.output,
        .offset = try self.indexConstant(target, @intFromBool(live != null)),
    };
    try self.clear(target, to, self.ir.signature.value.lanes);
    const key = self.ir.signature.value_key;
    const tag = live orelse return weight_status.writeIn(self, target, value, key, to, .linear);
    try self.storeWord(
        target,
        try self.wordOf(target, tag, .boolean),
        self.ir.output,
        try self.indexConstant(target, 0),
    );
    const branch = ScfDialect.IfOp.create(self.ir.ctx, ir.Location.getUnknown(), tag, &.{}) catch
        return Error.OutOfMemory;
    target.addOperation(branch.op) catch return Error.OutOfMemory;
    try weight_status.writeIn(self, branch.getThenBlock(), value, key, to, .linear);
    try endLoop(self.ir.ctx, branch.getThenBlock(), &.{});
    const otherwise = branch.getElseBlock() orelse return Error.MalformedModule;
    try endLoop(self.ir.ctx, otherwise, &.{});
}

pub fn emitAnswer(self: *Conversion, target: *ir.Block, value: Value, live: ?*ir.Value) Error!void {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const offset: usize = @intFromBool(live != null);
    if (try self.weighted(self.ir.signature.value_key)) {
        try exportAnswer(self, target, value, live);
    } else switch (value) {
        .view => |from| {
            if (!self.ir.signature.value.bearing()) return Error.MalformedModule;
            if (live) |tag| {
                const word = try self.wordOf(target, tag, .boolean);
                try self.storeWord(
                    target,
                    word,
                    self.ir.output,
                    try self.indexConstant(target, 0),
                );
            }
            const to = View{ .buffer = self.ir.output, .offset = try self.indexConstant(
                target,
                offset,
            ) };
            try self.copy(target, from, to, self.ir.signature.value.lanes, live);
        },
        else => {
            var storage: [max_components]*ir.Value = undefined;
            var lanes: [max_components + 1]*ir.Value = undefined;
            const payload = try weight_status.narrow(
                self,
                target,
                self.ir.signature.value_key,
                try value.flatten(&storage),
                lanes[offset..][0..max_components],
            );
            if (live) |tag| {
                lanes[0] = tag;
                try guardLanes(ctx, target, tag, payload);
            }
            const flat = try self.ir.signature.value.flat();
            var kinds: [max_components + 1]Kind = undefined;
            kinds[0] = .boolean;
            @memcpy(kinds[offset..][0..flat.len], flat.slice());
            const stored = lanes[0 .. offset + payload.len];
            if (stored.len != offset + flat.len) return Error.MalformedModule;
            for (stored, kinds[0..stored.len], 0..) |lane, kind, position| {
                if (!lane.type.eql(try nativeType(ctx, kind))) {
                    return Error.MalformedModule;
                }
                const word = try self.wordOf(target, lane, kind);
                try self.storeWord(
                    target,
                    word,
                    self.ir.output,
                    try self.indexConstant(target, position),
                );
            }
        },
    }
    try weight_status.clearLost(self, target);
    const returned = FuncDialect.ReturnOp.create(ctx, loc, &.{}) catch return Error.OutOfMemory;
    target.addOperation(returned.op) catch return Error.OutOfMemory;
}

pub fn stepYield(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const inlining = self.inlining.work;
    if (frame.operations.next() != null) return Error.MalformedModule;
    const target = frame.target;
    var value = try inlining.operand(frame.environment, op, 0);
    var fused_next: ?Term = null;
    if (frame.store) |written| {
        if (frame.attempt == null) {
            value = try weight_status.storedValue(self, frame, written.key, value, .call);
        }
    } else if (frame.map) |entered| {
        value = try weight_status.storedValue(self, frame, entered.key, value, .call);
    } else if (frame.fused) |slot| {
        value = try weight_status.storedValue(self, frame, self.core.fused[slot].key, value, .call);
        fused_next = try reduction_pass.fusedNext(self, frame, self.core.fused[slot], value);
    } else if (frame.chain) |turn| {
        value = try weight_status.storedValue(self, frame, self.inlining.work.chains.at(turn.chain).*.state_key, value, .call);
    } else if (frame.data) |turn| {
        const key = self.inlining.work.folds.at(turn.fold).*.resultOf(turn.site);
        value = try weight_status.storedValue(self, frame, key, value, .call);
    } else if (inlining.depth == 1 and self.data.closure_result != null) {
        value = try weight_status.storedValue(self, frame, self.data.closure_result.?.key, value, .call);
    } else if (inlining.depth == 1 and (!self.ir.signature.applied or self.ir.applied_entry)) {
        value = try weight_status.storedValue(self, frame, self.ir.signature.value_key, value, .caller);
    }
    if (frame.closure_mark) |mark| {
        const key = try signature.keyOf(op.getOperand(0) orelse return Error.MalformedModule);
        const term = try signature.Term.parse(self.ir.module.allocator, key);
        defer term.deinit(self.ir.module.allocator);
        if (term.head(0) != .arrow and !term.holds(0, .arrow)) {
            try self.words().store(target, mark, try self.globalView(target, self.data.closure_cursor));
        }
    }
    const destination = frame.destination;
    const branch = frame.branch;
    const attempt = frame.attempt;
    const live = frame.live;
    const latched = frame.latched;
    const store = frame.store;
    const map = frame.map;
    const map_occurrence = frame.map_occurrence;
    const attempt_occurrence = frame.attempt_occurrence;
    const data = frame.data;
    const chain = frame.chain;
    const turn = frame.turn;
    if (frame.prefix_base) |base| self.core.prefix_count = base;
    inlining.depth -= 1;
    if (map_occurrence) |outer| self.lanes.occurrence = outer;
    if (turn) |open| return emit_lanes.turnYield(self, target, open, value, latched);
    if (map) |entered| return emit_lanes.mapYield(self, target, entered, value, live, latched);
    if (data) |open| return data_closures.dataYield(self, open, target, value, live);
    if (chain) |open| return data_closures.chainYield(self, open, target, value, live);
    if (fused_next) |next| return reduction_pass.fusedYield(self, target, next, live, latched);
    if (attempt) |entered| {
        const tag = live orelse return Error.MalformedModule;
        if (self.lanes.arena_allocator != null) return emit_lanes.laneAttemptYield(self, target, entered, tag, value, latched orelse return Error.MalformedModule);
        if (self.core.addressed_draws) self.lanes.occurrence = attempt_occurrence;
        std.debug.assert(latched == null);
        if (store) |written| {
            return emitAttemptStore(self, target, entered, tag, value, written);
        }
        return data_closures.emitAttemptYieldWithCompaction(self, target, entered, tag, value);
    }
    if (store) |written| {
        try weight_status.write(self, target, value, written.key, written.to);
        return emitBranchYield(ctx, target, try Value.fromLanes(&.{}), live, latched);
    }
    if (branch) return emitBranchYield(ctx, target, value, live, latched);
    if (destination) |source| {
        if (inlining.depth == 0) return Error.MalformedModule;
        const caller = &inlining.frames.at(inlining.depth - 1).*;
        caller.live = live;
        caller.latched = latched;
        return inlining.bind(&caller.environment, source, value);
    }
    if (self.data.closure_result) |returned| {
        try weight_status.write(self, target, value, returned.key, returned.to);
        const ret = FuncDialect.ReturnOp.create(ctx, .unknown, &.{live orelse try self.emptyLane(target, .boolean, true)}) catch return Error.OutOfMemory;
        target.addOperation(ret.op) catch return Error.OutOfMemory;
        return;
    }
    if (self.ir.signature.applied and !self.ir.applied_entry and self.data.closure_plan != null) {
        self.ir.applied_entry = true;
        var call_frame = Frame{ .operations = frame.operations, .environment = null, .destination = null, .target = target, .live = live, .latched = latched };
        const key = try signature.keyOf(op.getOperand(0) orelse return Error.MalformedModule);
        value = try data_closures.callClosure(self, &call_frame, value, self.ir.argument, key);
        value = try weight_status.storedValue(self, &call_frame, self.ir.signature.value_key, value, .caller);
        if (call_frame.latched) |held| try weight_status.latchWord(self, target, held);
        return emitAnswer(self, target, value, call_frame.live);
    }
    if (self.ir.signature.applied and !self.ir.applied_entry) {
        const closure = switch (value) {
            .closure => |closure| closure,
            else => return Error.MalformedModule,
        };
        self.ir.applied_entry = true;
        try inlining.push(closure, self.ir.argument, null, self.ir.entry, false, live);
        inlining.frames.at(inlining.depth - 1).*.latched = latched;
        return;
    }
    if (self.lanes.arena_allocator != null) return emit_lanes.emitLaneAnswer(self, target, value, live, latched orelse return Error.MalformedModule);
    if (latched) |held| try weight_status.latchWord(self, target, held);
    try emitAnswer(self, target, value, live);
}

pub fn emitStaticWordFold(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const ctx = self.ir.ctx;
    const inlining = self.inlining.work;
    const target = frame.target;
    const loc = ir.Location.getUnknown();
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try signature.keyOf(result);
    const alg_operand = op.getOperand(0) orelse return Error.MalformedModule;
    const alg_value = try inlining.operand(frame.environment, op, 0);
    const alg_key = try signature.keyOf(alg_operand);
    const inline_closure: ?conv_types.Closure = switch (alg_value) {
        .closure => |held| held,
        .scalar => if (self.data.closure_plan != null) null else return Error.DataPolicyMissing,
        else => return Error.DataPolicyMissing,
    };
    const list = switch (try inlining.operand(frame.environment, op, 1)) {
        .list => |held| held,
        else => return Error.DataPolicyMissing,
    };
    const layer_key = if (inline_closure) |closure| blk: {
        if (closure.body.arguments.items.len != 1) return Error.MalformedModule;
        break :blk try signature.keyOf(closure.body.arguments.items[0]);
    } else (try signature.split(alg_key, .arrow))[0];
    const layer_parts = try signature.split(layer_key, .sum);
    const cons_parts = try signature.split(layer_parts[1], .product);
    const elem_key = cons_parts[0];
    const turns = try signature.total(list.length(), 1);

    const state_width = try self.widthOf(key);
    const state = try self.allocateLanes(target, state_width);
    try self.clear(target, state, state_width);
    const elem_width = try self.widthOf(elem_key);
    const layer_width = try self.widthOf(layer_key);
    const layer = try self.allocateLanes(target, layer_width);

    var carried: [2]*ir.Value = undefined;
    var carried_count: usize = 0;
    const live_idx: ?usize = if (frame.live) |live_val| idx: {
        const i = carried_count;
        carried[i] = live_val;
        carried_count += 1;
        break :idx i;
    } else null;
    const latched_idx: ?usize = if (frame.latched) |latched_val| idx: {
        const i = carried_count;
        carried[i] = latched_val;
        carried_count += 1;
        break :idx i;
    } else null;

    const loop = try self.forLoop(target, turns, carried[0..carried_count]);
    const body = loop.getBodyBlock();
    const iv = loop.getInductionVar();
    const iv_nat = try self.place(body, (ArithDialect.CastOp.create(ctx, loc, iv, self.ir.natural) catch return Error.OutOfMemory).op);
    const zero_nat = try self.naturalConstant(body, 0);
    const is_cons = try self.compareLanes(body, .ne, iv_nat, zero_nat);
    try self.storeWord(body, try self.wordOf(body, is_cons, .boolean), layer.buffer, layer.offset);

    const elem_view = try self.at(body, layer, 1);
    const acc_view = try self.at(body, layer, 1 + elem_width);
    try self.copy(body, state, acc_view, state_width, is_cons);
    if (elem_width > 0) {
        if (list.positions) |shape| {
            const held = try self.scratch().alloc(*ir.Value, shape.rank);
            if (shape.rank != elem_width) return Error.MalformedModule;
            try conv_types.WrittenList.coordinates(shape, .{ .words = self.words(), .block = body }, iv_nat, held);
            try (conv_types.Coordinates{ .words = self.words(), .held = held }).write(body, elem_view);
        } else try self.clear(body, elem_view, elem_width);
        var cur = list.head;
        while (cur) |cell| : (cur = cell.rest) {
            const here = try self.compareLanes(body, .eq, iv_nat, try self.naturalConstant(body, cell.length));
            const branch = ScfDialect.IfOp.create(ctx, loc, here, &.{}) catch return Error.OutOfMemory;
            body.addOperation(branch.op) catch return Error.OutOfMemory;
            const then_block = branch.getThenBlock();
            var elem_frame = frame.*;
            elem_frame.target = then_block;
            const stored_elem = try weight_status.storedValue(self, &elem_frame, elem_key, cell.element, .call);
            try weight_status.write(self, then_block, stored_elem, elem_key, elem_view);
            try endLoop(ctx, then_block, &.{});
            try endLoop(ctx, branch.getElseBlock() orelse return Error.MalformedModule, &.{});
        }
    }

    const outer_occurrence = self.lanes.occurrence;
    if (self.core.addressed_draws) {
        self.lanes.occurrence = try emit_lanes.occurrenceAfter(self, body, outer_occurrence, iv_nat, turns);
    }

    const iter_args = loop.getIterArgs();
    const loop_live = if (live_idx) |i| iter_args[i] else null;
    const loop_latched = if (latched_idx) |i| iter_args[i] else null;

    if (live_idx) |i| frame.live = loop.getResult(i).?;
    if (latched_idx) |i| frame.latched = loop.getResult(i).?;
    try inlining.bind(&frame.environment, result, try weight_status.read(self, target, state, key));

    const layer_val = try weight_status.read(self, body, layer, layer_key);
    if (inline_closure) |closure| {
        try inlining.push(closure, layer_val, null, body, true, loop_live);
        const pushed = &inlining.frames.at(inlining.depth - 1).*;
        pushed.store = .{ .to = state, .key = key };
        pushed.latched = loop_latched;
        if (self.core.addressed_draws) pushed.map_occurrence = outer_occurrence;
    } else {
        var call_frame = frame.*;
        call_frame.target = body;
        call_frame.live = loop_live;
        call_frame.latched = loop_latched;
        const step_val = try data_closures.callClosure(self, &call_frame, alg_value, layer_val, alg_key);
        const stored_step = try weight_status.storedValue(self, &call_frame, key, step_val, .call);
        try weight_status.write(self, body, stored_step, key, state);
        if (self.core.addressed_draws) self.lanes.occurrence = outer_occurrence;
        var yield_vals: [2]*ir.Value = undefined;
        var yield_count: usize = 0;
        if (call_frame.live) |lv| {
            yield_vals[yield_count] = lv;
            yield_count += 1;
        }
        if (call_frame.latched) |la| {
            yield_vals[yield_count] = la;
            yield_count += 1;
        }
        try endLoop(ctx, body, yield_vals[0..yield_count]);
    }
}
