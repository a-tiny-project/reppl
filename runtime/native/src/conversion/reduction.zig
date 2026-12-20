const std = @import("std");
const hoist = @import("../hoist.zig");
const context = @import("context.zig");
const inlining_mod = @import("inlining.zig");
const choir = @import("choir");
const accy = @import("accy");
const signature = @import("../signature.zig");
const weight_owner = @import("../weight.zig");
const categorical_owner = @import("../categorical.zig");

const conv_types = @import("types.zig");
const weight_status = @import("weight_status.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const FuncDialect = choir.dialects.FuncDialect;
const ScfDialect = choir.dialects.ScfDialect;
const LaneDialect = accy.choir.lane.LaneDialect;

const Conversion = context.Conversion;
const viewOf = Conversion.viewOf;
const Frame = inlining_mod.Frame;

const Error = conv_types.Error;
const Lane = conv_types.Lane;
const Words = conv_types.Words;
const View = conv_types.View;
const Value = conv_types.Value;
const PrefixSum = conv_types.PrefixSum;
const Guide = conv_types.Guide;
const Fused = conv_types.Fused;
const Reduction = conv_types.Reduction;
const ReductionInput = conv_types.ReductionInput;
const ReductionPosition = conv_types.ReductionPosition;
const ReductionLoop = conv_types.ReductionLoop;
const Reduced = conv_types.Reduced;
const Term = conv_types.Term;
const max_components = conv_types.max_components;
const reduction_partials = conv_types.reduction_partials;
const max_partial_lanes = conv_types.max_partial_lanes;
const scan_symbol = conv_types.scan_symbol;
const guide_symbol = conv_types.guide_symbol;
const target_symbol = conv_types.target_symbol;
const maskOf = conv_types.maskOf;
const pastBoundIsZero = conv_types.pastBoundIsZero;
const nativeType = conv_types.nativeType;
const either = conv_types.either;
const endLoop = conv_types.endLoop;
const place = conv_types.place;

pub fn combine(
    self: *Conversion,
    target: *ir.Block,
    kind: Reduction,
    running: Term,
    entry: Term,
) Error!Term {
    const e = running.e orelse
        return .{ .s = try combineReals(self, target, kind, running.s, entry.s) };
    const helper: weight_owner.Helper = switch (kind) {
        .sum => .sum,
        .prod => .product,
        .max => .maximum,
        .min => .minimum,
    };
    const lanes = [_]*ir.Value{ running.s, e, entry.s, entry.e.? };
    const wide = try weight_status.callPair(self, target, helper, &lanes);
    return .{ .s = wide.s, .e = wide.e };
}

pub fn combineReals(
    self: *Conversion,
    target: *ir.Block,
    kind: Reduction,
    running: *ir.Value,
    entry: *ir.Value,
) Error!*ir.Value {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    switch (kind) {
        .sum => return self.place(target, (ArithDialect.AddOp.create(ctx, loc, running, entry) catch
            return Error.OutOfMemory).op),
        .prod => return self.place(target, (ArithDialect.MulOp.create(ctx, loc, running, entry) catch
            return Error.OutOfMemory).op),
        .max, .min => {
            const smaller, const larger =
                if (kind == .max) .{ entry, running } else .{ running, entry };
            const ordered = ArithDialect.CmpOp.create(ctx, loc, .lt, smaller, larger) catch
                return Error.OutOfMemory;
            const unordered = ArithDialect.CmpOp.create(ctx, loc, .ne, running, running) catch
                return Error.OutOfMemory;
            const yes = ArithDialect.ConstantOp.createBool(
                ctx,
                loc,
                true,
            ) catch return Error.OutOfMemory;
            const keep = ArithDialect.SelectOp.create(
                ctx,
                loc,
                try self.place(target, unordered.op),
                try self.place(target, yes.op),
                try self.place(target, ordered.op),
            ) catch return Error.OutOfMemory;
            const kept = ArithDialect.SelectOp.create(
                ctx,
                loc,
                try self.place(target, keep.op),
                running,
                entry,
            ) catch
                return Error.OutOfMemory;
            return self.place(target, kept.op);
        },
    }
}

pub fn loadReal(self: *Conversion, target: *ir.Block, from: View, position: u64) Error!*ir.Value {
    const word = try self.loadWord(
        target,
        from.buffer,
        try self.shifted(target, from.offset, position),
    );
    return self.laneOf(target, word, .real);
}

pub fn loadEntry(
    self: *Conversion,
    target: *ir.Block,
    from: View,
    position: u64,
    width: u64,
) Error!Term {
    const s = try loadReal(self, target, from, position * width);
    if (width == 1) return .{ .s = s };
    const word = try self.loadWord(
        target,
        from.buffer,
        try self.shifted(target, from.offset, position * width + 1),
    );
    return .{ .s = s, .e = try self.laneOf(target, word, .exponent) };
}

pub fn fusedNext(self: *Conversion, frame: *Frame, fused: Fused, value: Value) Error!Term {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    var flat: [max_components]*ir.Value = undefined;
    const lanes = try value.flatten(&flat);
    const width: usize = if (fused.running.e != null) 2 else 1;
    if (lanes.len != width) return Error.MalformedModule;
    const entry = Term.at(lanes, 0, width);
    const combined = try combine(self, target, fused.kind, fused.running, entry);
    const start = try self.indexConstant(target, 0);
    if (fused.kind == .prod) {
        const later = try self.place(target, (ArithDialect.CmpOp.create(
            ctx,
            loc,
            .ne,
            fused.position,
            start,
        ) catch return Error.OutOfMemory).op);
        try weight_status.latchLost(self, frame, try self.bothLanes(
            target,
            later,
            try weight_status.becameZero(self, target, &.{ fused.running.s, entry.s }, combined.s),
        ));
    }
    const first = try self.place(target, (ArithDialect.CmpOp.create(ctx, loc, .eq, fused.position, start) catch
        return Error.OutOfMemory).op);
    const emit = try self.weightEmit(target);
    return .{
        .s = try emit.select(first, entry.s, combined.s),
        .e = if (combined.e) |e| try emit.select(first, entry.e.?, e) else null,
    };
}

pub fn fusedYield(
    self: *Conversion,
    target: *ir.Block,
    next: Term,
    live: ?*ir.Value,
    latched: ?*ir.Value,
) Error!void {
    var lanes: [4]*ir.Value = undefined;
    var count: usize = 0;
    for ([_]?*ir.Value{ next.s, next.e, live, latched }) |carried| {
        lanes[count] = carried orelse continue;
        count += 1;
    }
    try endLoop(self.ir.ctx, target, lanes[0..count]);
}

pub fn takeFused(self: *Conversion, operand: *ir.Value) ?Term {
    var index = self.core.fused_count;
    while (index > 0) {
        index -= 1;
        const fused = self.core.fused[index];
        if (fused.source != operand) continue;
        std.mem.copyForwards(
            Fused,
            self.core.fused[index .. self.core.fused_count - 1],
            self.core.fused[index + 1 .. self.core.fused_count],
        );
        self.core.fused_count -= 1;
        return fused.result;
    }
    return null;
}

pub fn heldNonzero(
    self: *Conversion,
    target: *ir.Block,
    kind: Reduction,
    held: ?*ir.Value,
    entry: *ir.Value,
) Error!?*ir.Value {
    if (kind != .prod) return null;
    const zero = try self.realConstant(target, 0);
    const nonzero = try self.compareLanes(target, .ne, entry, zero);
    return if (held) |previous| try self.both(target, previous, nonzero) else nonzero;
}

pub fn reductionRead(self: *Conversion, target: *ir.Block, input: ReductionInput, position: ReductionPosition, width: u64) Error!Term {
    switch (input) {
        .memory => |whole| return switch (position) {
            .fixed => |source_index| loadEntry(self, target, whole, source_index, width),
            .dynamic => |source_index| loadEntry(self, target, .{ .buffer = whole.buffer, .offset = try self.indexSum(target, whole.offset, try self.scaled(target, source_index, width)) }, 0, width),
        },
        .lanes => |whole| {
            if (whole.values.len != width) return Error.MalformedModule;
            const coordinates = try self.scratch().alloc(*ir.Value, whole.shape.rank);
            const axes = whole.shape.axes();
            const effective: ReductionPosition = if (whole.offset) |base| .{ .dynamic = try self.place(target, (ArithDialect.AddOp.create(self.ir.ctx, .unknown, base, switch (position) {
                .fixed => |index| try self.naturalConstant(target, index),
                .dynamic => |index| index,
            }) catch return Error.OutOfMemory).op) } else position;
            switch (effective) {
                .fixed => |source_index| {
                    var offset = source_index;
                    var axis = axes.len;
                    while (axis > 0) {
                        axis -= 1;
                        if (axes[axis] == 0) return Error.MalformedModule;
                        coordinates[axis] = try self.naturalConstant(target, offset % axes[axis]);
                        offset /= axes[axis];
                    }
                    if (offset != 0) return Error.MalformedModule;
                },
                .dynamic => |source_index| {
                    var offset = source_index;
                    var axis = axes.len;
                    while (axis > 0) {
                        axis -= 1;
                        if (axes[axis] == 0) return Error.MalformedModule;
                        const extent = try self.naturalConstant(target, axes[axis]);
                        coordinates[axis] = try self.place(target, (ArithDialect.RemOp.create(self.ir.ctx, .unknown, offset, extent) catch return Error.OutOfMemory).op);
                        offset = try self.place(target, (ArithDialect.DivOp.create(self.ir.ctx, .unknown, offset, extent) catch return Error.OutOfMemory).op);
                    }
                },
            }
            const s = try self.place(target, (LaneDialect.ReadOp.create(self.ir.ctx, .unknown, whole.values[0], coordinates[0..axes.len], self.ir.real) catch return Error.OutOfMemory).op);
            const e = if (width == 2) try self.place(target, (LaneDialect.ReadOp.create(self.ir.ctx, .unknown, whole.values[1], coordinates[0..axes.len], try self.nativeType(.exponent)) catch return Error.OutOfMemory).op) else null;
            return .{ .s = s, .e = e };
        },
    }
}

pub fn reductionStart(self: *Conversion, target: *ir.Block, input: ReductionInput, first: u64, width: u64) Error!ReductionInput {
    return switch (input) {
        .memory => |whole| .{ .memory = try self.at(target, whole, first * width) },
        .lanes => |whole| .{ .lanes = .{ .values = whole.values, .shape = whole.shape, .offset = try self.naturalConstant(target, first) } },
    };
}

pub fn reductionGroup(self: *Conversion, target: *ir.Block, start: ReductionInput, position: *ir.Value, stride: u64, width: u64) Error!ReductionInput {
    return switch (start) {
        .memory => |whole| .{ .memory = .{ .buffer = whole.buffer, .offset = try self.indexSum(target, whole.offset, try self.scaled(target, position, stride * width)) } },
        .lanes => |whole| .{ .lanes = .{ .values = whole.values, .shape = whole.shape, .offset = try self.place(target, (ArithDialect.AddOp.create(self.ir.ctx, .unknown, whole.offset.?, try self.place(target, (ArithDialect.MulOp.create(self.ir.ctx, .unknown, position, try self.naturalConstant(target, stride)) catch return Error.OutOfMemory).op)) catch return Error.OutOfMemory).op) } },
    };
}

pub fn reductionLoop(self: *Conversion, target: *ir.Block, input: ReductionInput, count: u64, carried: []const *ir.Value) Error!ReductionLoop {
    switch (input) {
        .memory => return .{ .memory = try self.forLoop(target, count, carried) },
        .lanes => {
            _ = std.math.cast(i64, count) orelse return Error.ShapeOverflow;
            const loop = LaneDialect.WalkOp.create(self.ir.ctx, .unknown, self.ir.natural, carried, &.{}, &.{}, count, false) catch return Error.OutOfMemory;
            target.addOperation(loop.op) catch return Error.OutOfMemory;
            return .{ .lanes = loop };
        },
    }
}

pub fn reductionYield(self: *Conversion, loop: ReductionLoop, values: []const *ir.Value) Error!void {
    switch (loop) {
        .memory => try endLoop(self.ir.ctx, loop.body(), values),
        .lanes => loop.body().addOperation((LaneDialect.YieldOp.create(self.ir.ctx, .unknown, values) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory,
    }
}

pub fn reduceEntries(self: *Conversion, target: *ir.Block, kind: Reduction, input: ReductionInput, entries: u64, lane_count: u64) Error!Reduced {
    const width = try Term.laneCount(lane_count);
    if (entries == 0) return .{ .value = .{
        .s = try self.realConstant(target, if (kind == .prod) 1 else 0),
        .e = if (width == 2) try self.exponentConstant(target, 0) else null,
    } };
    if (entries >= reduction_partials) return reducePartials(self, target, kind, input, entries, width);
    const first = try reductionRead(self, target, input, .{ .fixed = 0 }, width);
    var running = first;
    var nonzero = try heldNonzero(self, target, kind, null, first.s);
    for (1..@intCast(entries)) |position| {
        const entry = try reductionRead(self, target, input, .{ .fixed = position }, width);
        running = try combine(self, target, kind, running, entry);
        nonzero = try heldNonzero(self, target, kind, nonzero, entry.s);
    }
    return .{ .value = running, .nonzero = nonzero };
}

pub fn reducePartials(self: *Conversion, target: *ir.Block, kind: Reduction, input: ReductionInput, entries: u64, lanes: usize) Error!Reduced {
    const groups = entries / reduction_partials;
    var partials: [reduction_partials]Term = undefined;
    if (groups > 1 and input == .lanes) {
        partials = try lanePartials(self, target, kind, input, groups, lanes);
    } else for (&partials, 0..) |*partial, position| partial.* = try reductionRead(self, target, input, .{ .fixed = position }, lanes);
    if (groups > 1 and input == .memory) {
        const width: usize = lanes * reduction_partials;
        var carried: [max_partial_lanes]*ir.Value = undefined;
        for (partials, 0..) |partial, index| partial.put(&carried, index, lanes);
        const start = try reductionStart(self, target, input, reduction_partials, lanes);
        const loop = try reductionLoop(self, target, input, groups - 1, carried[0..width]);
        const body = loop.body();
        const group = try reductionGroup(self, body, start, loop.position(), reduction_partials, lanes);
        const running = loop.carried();
        var next: [max_partial_lanes]*ir.Value = undefined;
        for (0..reduction_partials) |position| {
            const entry = try reductionRead(self, body, group, .{ .fixed = position }, lanes);
            const combined = try combine(self, body, kind, Term.at(running, position, lanes), entry);
            combined.put(&next, position, lanes);
        }
        try reductionYield(self, loop, next[0..width]);
        var results: [max_partial_lanes]*ir.Value = undefined;
        for (results[0..width], 0..) |*lane, index| lane.* = loop.result(index);
        for (&partials, 0..) |*partial, index| partial.* = Term.at(&results, index, lanes);
    }
    const full = groups * reduction_partials;
    for (0..@intCast(entries - full)) |position| {
        const entry = try reductionRead(self, target, input, .{ .fixed = full + position }, lanes);
        partials[position] = try combine(self, target, kind, partials[position], entry);
    }
    var width: usize = reduction_partials;
    while (width > 1) : (width /= 2) {
        for (0..width / 2) |index| partials[index] = try combine(self, target, kind, partials[2 * index], partials[2 * index + 1]);
    }
    return .{ .value = partials[0], .nonzero = if (kind == .prod) try reduceEveryNonzero(self, target, input, entries, lanes) else null };
}

pub fn lanePartials(self: *Conversion, target: *ir.Block, kind: Reduction, input: ReductionInput, groups: u64, lanes: usize) Error![reduction_partials]Term {
    const loc = ir.Location.getUnknown();
    const dims = [_]i64{reduction_partials};
    var types: [2]ir.Type = undefined;
    types[0] = accy.choir.accyTensorType(self.ir.ctx, self.realDType(), &dims) catch return Error.OutOfMemory;
    if (lanes == 2) types[1] = accy.choir.accyTensorType(self.ir.ctx, .i64, &dims) catch return Error.OutOfMemory;
    const map = try self.openMap(target, &.{reduction_partials}, types[0..lanes]);
    const body = map.getBody();
    const own = body.arguments.items[0];
    var carried: [2]*ir.Value = undefined;
    (try reductionRead(self, body, input, .{ .dynamic = own }, lanes)).put(&carried, 0, lanes);
    const start = try reductionStart(self, body, input, reduction_partials, lanes);
    const loop = try reductionLoop(self, body, input, groups - 1, carried[0..lanes]);
    const inner = loop.body();
    const group = try reductionGroup(self, inner, start, loop.position(), reduction_partials, lanes);
    const entry = try reductionRead(self, inner, group, .{ .dynamic = own }, lanes);
    var next: [2]*ir.Value = undefined;
    (try combine(self, inner, kind, Term.at(loop.carried(), 0, lanes), entry)).put(&next, 0, lanes);
    try reductionYield(self, loop, next[0..lanes]);
    var results: [2]*ir.Value = undefined;
    for (results[0..lanes], 0..) |*lane, index| lane.* = loop.result(index);
    body.addOperation((LaneDialect.YieldOp.create(self.ir.ctx, loc, results[0..lanes]) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;
    var partials: [reduction_partials]Term = undefined;
    for (&partials, 0..) |*partial, position| {
        const coordinate = try self.naturalConstant(target, position);
        partial.* = .{
            .s = try self.place(target, (LaneDialect.ReadOp.create(self.ir.ctx, loc, map.op.getResult(0).?, &.{coordinate}, self.ir.real) catch return Error.OutOfMemory).op),
            .e = if (lanes == 2) try self.place(target, (LaneDialect.ReadOp.create(self.ir.ctx, loc, map.op.getResult(1).?, &.{coordinate}, try self.nativeType(.exponent)) catch return Error.OutOfMemory).op) else null,
        };
    }
    return partials;
}

pub fn reduceEveryNonzero(self: *Conversion, target: *ir.Block, input: ReductionInput, entries: u64, lanes: u64) Error!*ir.Value {
    const first = try reductionRead(self, target, input, .{ .fixed = 0 }, lanes);
    const held = (try heldNonzero(self, target, .prod, null, first.s)).?;
    const start = try reductionStart(self, target, input, 1, lanes);
    const loop = try reductionLoop(self, target, input, entries - 1, &.{held});
    const body = loop.body();
    const group = try reductionGroup(self, body, start, loop.position(), 1, lanes);
    const entry = try reductionRead(self, body, group, .{ .fixed = 0 }, lanes);
    const nonzero = (try heldNonzero(self, body, .prod, loop.carried()[0], entry.s)).?;
    try reductionYield(self, loop, &.{nonzero});
    return loop.result(0);
}

pub fn finishReduction(self: *Conversion, frame: *Frame, result: *ir.Value, reduced: Reduced) Error!void {
    const target = frame.target;
    if (reduced.nonzero) |nonzero| try weight_status.latchLost(self, frame, try self.bothLanes(target, try weight_status.becameZero(self, target, &.{}, reduced.value.s), nonzero));
    const answer = try reduced.value.value();
    try weight_status.checkNumericResult(self, frame, try signature.keyOf(result), answer);
    try self.inlining.work.bind(&frame.environment, result, answer);
}

pub fn prepareDraws(self: *Conversion, frame: *Frame, body: *ir.Block) Error!void {
    var walk = signature.Walk.init(body);
    while (true) {
        const reached = try walk.next() orelse return;
        const op = switch (reached) {
            .visit => |op| op,
            .leave => continue,
        };
        if (!std.mem.eql(u8, op.name.name, "church.categorical")) continue;
        const operand = op.getOperand(0) orelse return Error.MalformedModule;
        if (!try hoist.outside(operand, null, body)) continue;
        const weights = try viewOf(try self.inlining.work.operand(frame.environment, op, 0));
        if (try prefixOf(self, weights, operand) != null) continue;
        try self.inlining.work.prefixes.ensure(self.inlining.work.allocator, self.core.prefix_count);
        const count = try categoricalLanes(self, operand);
        const live = try liveLanes(self, frame, operand, count);
        var prefix = try emitPrefixSum(self, frame, weights, count, live);
        if (self.core.search == .guide and count > 1 and live == null) {
            prefix.guide = try emitGuide(self, frame.target, prefix, count);
        }
        self.inlining.work.prefixes.at(self.core.prefix_count).* = prefix;
        self.core.prefix_count += 1;
    }
}

pub fn prefixOf(self: *const Conversion, weights: View, operand: *ir.Value) Error!?PrefixSum {
    const masked = try maskOf(operand) != null;
    for (0..self.core.prefix_count) |index| {
        const built = self.inlining.work.prefixes.at(index).*;
        if (built.weights.buffer == weights.buffer and
            built.weights.offset == weights.offset and
            (built.live != null) == masked) return built;
    }
    return null;
}

pub fn liveLanes(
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

pub fn boundedBuild(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    tensor: signature.Tensor,
) Error!?*ir.Value {
    if (tensor.shape.rank != 1) return null;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    if (!result.hasOneUse()) return null;
    const reader: *ir.Operation = @ptrCast(@alignCast(result.first_use.?.owner));
    if (reader.parent_block != op.parent_block) return null;
    if (!std.mem.eql(u8, reader.name.name, "church.categorical")) return null;
    var walk = signature.Walk.under(op);
    while (try walk.next()) |reached| {
        const inner = switch (reached) {
            .visit => |inner| inner,
            .leave => continue,
        };
        if (either(inner.name.name, "church.categorical", "church.uniform")) return null;
    }
    const compare = try maskOf(result) orelse return null;
    const body = op.getRegion(0).?.getEntryBlock() orelse return Error.MalformedModule;
    if (!try pastBoundIsZero(body, compare)) return null;
    return liveLanes(self, frame, result, tensor.shape.entries());
}

pub fn categoricalLanes(self: *const Conversion, weights: *ir.Value) Error!u64 {
    const tensor = try signature.tensorOf(self.scratch(), try signature.keyOf(weights)) orelse
        return Error.MalformedModule;
    if (tensor.shape.rank != 1) return Error.MalformedModule;
    const element = try signature.flatOf(self.scratch(), tensor.element);
    if (element.len != 1 or element.kinds[0] != .real) return Error.MalformedModule;
    const count = tensor.shape.entries();
    if (count == 0) return Error.ResultTypeNotCarried;
    if (count > categorical_owner.max_lanes)
        return Error.CategoricalLanesExceeded;
    return count;
}

pub const HeldLanes = struct {
    words: Words,
    weights: View,
    paired: bool,

    pub fn read(
        self: HeldLanes,
        body: *ir.Block,
        iteration: *ir.Value,
    ) categorical_owner.Error!categorical_owner.Lane {
        const words_ = self.words;
        var emit = try weight_owner.Emit.init(words_.ctx, body);
        emit.emission = words_.emission;
        const stride: u64 = if (self.paired) 2 else 1;
        const significand: View = .{
            .buffer = self.weights.buffer,
            .offset = try words_.sum(
                body,
                self.weights.offset,
                try emit.mul(iteration, try words_.constant(body, words_.index, stride)),
            ),
        };
        const word = try emit.convert(
            ArithDialect.BitcastOp,
            try words_.load(body, significand),
            emit.real,
        );
        const exponent = if (self.paired)
            try emit.exponentOf(try words_.load(body, try words_.past(body, significand, 1)))
        else
            try emit.ei(0);
        return categorical_owner.laneOf(emit, try emit.canonical(&.{ word, exponent }));
    }
};

pub fn scan(self: *const Conversion) categorical_owner.Scan {
    return .{ .words = self.words() };
}

pub fn emitPrefixSum(
    self: *Conversion,
    frame: *Frame,
    weights: View,
    count: u64,
    live: ?*ir.Value,
) Error!PrefixSum {
    const target = frame.target;
    const sums = try self.allocateLanes(target, count);
    try defineScan(self, weights.buffer.type);
    const lanes = live orelse return .{
        .weights = weights,
        .sums = sums,
        .total = try scanCall(
            self,
            target,
            weights,
            sums,
            try self.naturalConstant(target, count),
        ),
    };
    const zero = try self.naturalConstant(target, 0);
    const emit = try self.weightEmit(target);
    const branch = ScfDialect.IfOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        try emit.cmp(.ne, lanes, zero),
        &.{self.ir.natural},
    ) catch return Error.OutOfMemory;
    target.addOperation(branch.op) catch return Error.OutOfMemory;
    const some = branch.getThenBlock();
    try endLoop(self.ir.ctx, some, &.{try scanCall(self, some, weights, sums, lanes)});
    const none = branch.getElseBlock() orelse return Error.MalformedModule;
    try endLoop(self.ir.ctx, none, &.{try self.naturalConstant(none, 0)});
    return .{
        .weights = weights,
        .sums = sums,
        .total = branch.op.getResult(0).?,
        .live = lanes,
    };
}

pub fn scanCall(
    self: *Conversion,
    target: *ir.Block,
    weights: View,
    sums: View,
    lanes: *ir.Value,
) Error!*ir.Value {
    const call = FuncDialect.CallOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        scan_symbol,
        &.{ weights.buffer, weights.offset, sums.buffer, sums.offset, lanes },
        &.{self.ir.natural},
    ) catch return Error.OutOfMemory;
    return self.place(target, call.op);
}

pub fn defineScan(self: *Conversion, buffer: ir.Type) Error!void {
    if (self.core.scan_defined) return;
    self.core.scan_defined = true;
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const function = FuncDialect.FuncOp.create(
        ctx,
        loc,
        scan_symbol,
        &.{ buffer, self.ir.index, buffer, self.ir.index, self.ir.natural },
        &.{self.ir.natural},
    ) catch return Error.OutOfMemory;
    ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
    self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
    const block = function.getEntryBlock();
    const arguments = block.arguments.items;
    const total = try scan(self).quantize(
        block,
        HeldLanes{
            .words = self.words(),
            .weights = .{ .buffer = arguments[0], .offset = arguments[1] },
            .paired = self.status.weights == .wide,
        },
        arguments[4],
        .{ .buffer = arguments[2], .offset = arguments[3] },
        categorical_owner.precision_f64,
    );
    const ret = FuncDialect.ReturnOp.create(ctx, loc, &.{total}) catch
        return Error.OutOfMemory;
    block.addOperation(ret.op) catch return Error.OutOfMemory;
}

pub fn emitTarget(self: *Conversion, target: *ir.Block, word: *ir.Value, total: *ir.Value) Error!*ir.Value {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    if (!self.core.target_defined) {
        self.core.target_defined = true;
        const function = FuncDialect.FuncOp.create(
            ctx,
            loc,
            target_symbol,
            &.{ self.ir.natural, self.ir.natural },
            &.{self.ir.natural},
        ) catch return Error.OutOfMemory;
        ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
        self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
        const block = function.getEntryBlock();
        const arguments = block.arguments.items;
        const t = try scan(self).drawTarget(block, arguments[0], arguments[1]);
        const ret = FuncDialect.ReturnOp.create(ctx, loc, &.{t}) catch return Error.OutOfMemory;
        block.addOperation(ret.op) catch return Error.OutOfMemory;
    }
    const call = FuncDialect.CallOp.create(ctx, loc, target_symbol, &.{ word, total }, &.{self.ir.natural}) catch
        return Error.OutOfMemory;
    return self.place(target, call.op);
}

pub fn emitGuide(self: *Conversion, target: *ir.Block, prefix: PrefixSum, count: u64) Error!Guide {
    const table = try self.allocateLanes(target, count);
    try defineGuide(self, prefix.sums.buffer.type);
    const call = FuncDialect.CallOp.create(
        self.ir.ctx,
        ir.Location.getUnknown(),
        guide_symbol,
        &.{
            prefix.sums.buffer,
            prefix.sums.offset,
            table.buffer,
            table.offset,
            try self.naturalConstant(target, count),
            prefix.total,
        },
        &.{self.ir.natural},
    ) catch return Error.OutOfMemory;
    return .{ .table = table, .shift = try self.place(target, call.op) };
}

pub fn defineGuide(self: *Conversion, buffer: ir.Type) Error!void {
    if (self.core.guide_defined) return;
    self.core.guide_defined = true;
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const function = FuncDialect.FuncOp.create(
        ctx,
        loc,
        guide_symbol,
        &.{ buffer, self.ir.index, buffer, self.ir.index, self.ir.natural, self.ir.natural },
        &.{self.ir.natural},
    ) catch return Error.OutOfMemory;
    ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
    self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
    const block = function.getEntryBlock();
    const arguments = block.arguments.items;
    const scan_ = scan(self);
    const size = arguments[4];
    const shift = try scan_.guideShift(block, arguments[5], size);
    try scan_.buildGuide(
        block,
        .{ .buffer = arguments[0], .offset = arguments[1] },
        size,
        shift,
        .{ .buffer = arguments[2], .offset = arguments[3] },
        size,
    );
    const ret = FuncDialect.ReturnOp.create(ctx, loc, &.{shift}) catch
        return Error.OutOfMemory;
    block.addOperation(ret.op) catch return Error.OutOfMemory;
}
