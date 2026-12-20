const std = @import("std");
const choir = @import("choir");
const weight = @import("weight.zig");
const words_owner = @import("words.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const ScfDialect = choir.dialects.ScfDialect;
const Emit = weight.Emit;
const View = words_owner.View;
const Words = words_owner.Words;

pub const Error = weight.Error;

pub const max_lanes: u64 = 1 << 30;

pub const failure: u64 = std.math.maxInt(u64);

const gap_cap: i64 = 127;

pub const precision_f64: i64 = 52;

pub const Lane = struct {
    valid: *ir.Value,
    positive: *ir.Value,
    m: *ir.Value,
    e: *ir.Value,
};

pub fn laneOf(emit: Emit, wide: weight.Wide) Error!Lane {
    const positive = try emit.both(
        try emit.cmp(.gt, wide.s, try emit.float(0)),
        try emit.cmp(.le, wide.s, try emit.float(std.math.floatMax(f64))),
    );
    const fraction = try emit.binary(
        ArithDialect.AndOp,
        try emit.convert(ArithDialect.BitcastOp, wide.s, emit.exponent),
        try emit.ei((@as(i64, 1) << precision_f64) - 1),
    );
    return .{
        .valid = try emit.either(positive, try emit.cmp(.eq, wide.s, try emit.float(0))),
        .positive = positive,
        .m = try emit.wordOf(try emit.binary(
            ArithDialect.OrOp,
            fraction,
            try emit.ei(@as(i64, 1) << precision_f64),
        )),
        .e = wide.e,
    };
}

pub fn term(
    emit: Emit,
    m: *ir.Value,
    e: *ir.Value,
    largest: *ir.Value,
    offset: *ir.Value,
) Error!*ir.Value {
    const gap = try emit.sub(largest, e);
    const cap = try emit.ei(gap_cap);
    const sigma = try emit.sub(
        try emit.select(try emit.cmp(.ult, gap, cap), gap, cap),
        offset,
    );
    const zero = try emit.ei(0);
    const left = try emit.select(
        try emit.cmp(.slt, sigma, zero),
        try emit.sub(zero, sigma),
        zero,
    );
    const top = try emit.ei(63);
    const down = try emit.select(try emit.cmp(.sgt, sigma, zero), sigma, zero);
    const right = try emit.select(try emit.cmp(.slt, down, top), down, top);
    return emit.binary(
        ArithDialect.UshrOp,
        try emit.binary(ArithDialect.ShlOp, m, try emit.wordOf(left)),
        try emit.wordOf(right),
    );
}

pub fn bitlen(emit: Emit, word: *ir.Value) Error!*ir.Value {
    var rest = word;
    var length = try emit.int(emit.natural, 0);
    const zero = length;
    for ([_]i64{ 32, 16, 8, 4, 2, 1 }) |step| {
        const amount = try emit.int(emit.natural, step);
        const high = try emit.binary(ArithDialect.UshrOp, rest, amount);
        const has = try emit.cmp(.ne, high, zero);
        rest = try emit.select(has, high, rest);
        length = try emit.select(has, try emit.add(length, amount), length);
    }
    return emit.add(length, rest);
}

pub const Scan = struct {
    words: Words,

    fn emitter(self: Scan, target: *ir.Block) Error!Emit {
        return Emit.init(self.words.ctx, target);
    }

    fn forLoop(
        self: Scan,
        target: *ir.Block,
        upper: *ir.Value,
        carried: []const *ir.Value,
    ) Error!ScfDialect.ForOp {
        var types: [3]ir.Type = undefined;
        std.debug.assert(carried.len <= types.len);
        for (carried, types[0..carried.len]) |value, *typ| typ.* = value.type;
        const loop = ScfDialect.ForOp.create(
            self.words.ctx,
            ir.Location.getUnknown(),
            try self.words.constant(target, self.words.index, 0),
            upper,
            try self.words.constant(target, self.words.index, 1),
            carried,
            types[0..carried.len],
        ) catch return Error.OutOfMemory;
        target.addOperation(loop.op) catch return Error.OutOfMemory;
        return loop;
    }

    fn endLoop(self: Scan, body: *ir.Block, values: []const *ir.Value) Error!void {
        const yield = ScfDialect.YieldOp.create(
            self.words.ctx,
            ir.Location.getUnknown(),
            values,
        ) catch return Error.OutOfMemory;
        body.addOperation(yield.op) catch return Error.OutOfMemory;
    }

    fn indexOf(self: Scan, target: *ir.Block, word: *ir.Value) Error!*ir.Value {
        const emit = try self.emitter(target);
        return emit.convert(ArithDialect.CastOp, word, self.words.index);
    }

    fn at(self: Scan, target: *ir.Block, from: View, position: *ir.Value) Error!View {
        return .{
            .buffer = from.buffer,
            .offset = try self.words.sum(target, from.offset, position),
        };
    }

    fn prefixWord(self: Scan, target: *ir.Block, prefix: View, position: *ir.Value) Error!*ir.Value {
        return self.words.load(target, try self.at(target, prefix, position));
    }

    pub const Classes = struct { valid: *ir.Value, positive: *ir.Value, largest: *ir.Value };

    pub fn classify(
        self: Scan,
        target: *ir.Block,
        source: anytype,
        count: *ir.Value,
    ) Error!Classes {
        const emit = try self.emitter(target);
        const upper = try self.indexOf(target, count);
        const classes = try self.forLoop(target, upper, &.{
            try emit.bit(true),
            try emit.bit(false),
            try emit.ei(-weight.exponent_bound),
        });
        {
            const body = classes.getBodyBlock();
            const inner = try self.emitter(body);
            const lane: Lane = try source.read(body, classes.getInductionVar());
            const held = classes.getIterArgs();
            try self.endLoop(body, &.{
                try inner.both(held[0], lane.valid),
                try inner.either(held[1], lane.positive),
                try inner.select(
                    try inner.both(lane.positive, try inner.cmp(.sgt, lane.e, held[2])),
                    lane.e,
                    held[2],
                ),
            });
        }
        return .{ .valid = classes.getResult(0).?, .positive = classes.getResult(1).?, .largest = classes.getResult(2).? };
    }

    pub fn quantize(
        self: Scan,
        target: *ir.Block,
        source: anytype,
        count: *ir.Value,
        prefix: View,
        precision: i64,
    ) Error!*ir.Value {
        const emit = try self.emitter(target);
        const upper = try self.indexOf(target, count);

        const classes = try self.classify(target, source, count);
        const largest = classes.largest;

        const one = try emit.int(emit.natural, 1);
        const coarse = try emit.sub(
            try emit.ei(62),
            try emit.exponentOf(try bitlen(emit, try emit.sub(count, one))),
        );
        const fine_offset = try self.rough(target, source, upper, largest, coarse, precision);

        const fine = try self.forLoop(target, upper, &.{try emit.int(emit.natural, 0)});
        {
            const body = fine.getBodyBlock();
            const inner = try self.emitter(body);
            const iteration = fine.getInductionVar();
            const lane: Lane = try source.read(body, iteration);
            const scaled = try term(inner, lane.m, lane.e, largest, fine_offset);
            const zero = try inner.int(inner.natural, 0);
            const unit = try inner.int(inner.natural, 1);
            const quantum = try inner.select(
                try inner.cmp(.eq, scaled, zero),
                unit,
                scaled,
            );
            const running = try inner.add(
                fine.getIterArgs()[0],
                try inner.select(lane.positive, quantum, zero),
            );
            try self.words.store(body, running, try self.at(body, prefix, iteration));
            try self.endLoop(body, &.{running});
        }
        return emit.select(
            classes.valid,
            fine.getResult(0).?,
            try emit.int(emit.natural, @bitCast(failure)),
        );
    }

    fn rough(
        self: Scan,
        target: *ir.Block,
        source: anytype,
        upper: *ir.Value,
        largest: *ir.Value,
        coarse: *ir.Value,
        precision: i64,
    ) Error!*ir.Value {
        const emit = try self.emitter(target);
        const offset = try emit.sub(coarse, try emit.ei(precision));
        const pass = try self.forLoop(target, upper, &.{try emit.int(emit.natural, 0)});
        const body = pass.getBodyBlock();
        const inner = try self.emitter(body);
        const lane: Lane = try source.read(body, pass.getInductionVar());
        try self.endLoop(body, &.{try inner.add(
            pass.getIterArgs()[0],
            try inner.select(
                lane.positive,
                try term(inner, lane.m, lane.e, largest, offset),
                try inner.int(inner.natural, 0),
            ),
        )});
        const floor = try emit.binary(
            ArithDialect.ShlOp,
            try emit.int(emit.natural, 1),
            try emit.wordOf(coarse),
        );
        const length = try bitlen(
            emit,
            try emit.binary(ArithDialect.OrOp, pass.getResult(0).?, floor),
        );
        return emit.sub(
            try emit.add(offset, try emit.ei(62)),
            try emit.exponentOf(length),
        );
    }

    pub fn drawable(self: Scan, target: *ir.Block, total: *ir.Value) Error!*ir.Value {
        const emit = try self.emitter(target);
        return emit.cmp(
            .ult,
            try emit.sub(total, try emit.int(emit.natural, 1)),
            try emit.int(emit.natural, std.math.minInt(i64)),
        );
    }

    pub fn drawTarget(
        self: Scan,
        target: *ir.Block,
        word: *ir.Value,
        total: *ir.Value,
    ) Error!*ir.Value {
        const emit = try self.emitter(target);
        return emit.binary(ArithDialect.UmulhiOp, word, total);
    }

    pub fn search(
        self: Scan,
        target: *ir.Block,
        prefix: View,
        t: *ir.Value,
        count: *ir.Value,
        steps: u64,
    ) Error!*ir.Value {
        const emit = try self.emitter(target);
        const index = self.words.index;
        const loop = try self.forLoop(
            target,
            try self.words.constant(target, index, steps),
            &.{
                try self.words.constant(target, index, 0),
                try self.indexOf(target, try emit.sub(count, try emit.int(emit.natural, 1))),
            },
        );
        const body = loop.getBodyBlock();
        const inner = try self.emitter(body);
        const low = loop.getIterArgs()[0];
        const high = loop.getIterArgs()[1];
        const middle = try inner.binary(
            ArithDialect.UshrOp,
            try self.words.sum(body, low, high),
            try self.words.constant(body, index, 1),
        );
        const below = try inner.cmp(.ult, t, try self.prefixWord(body, prefix, middle));
        const next = try self.words.sum(body, middle, try self.words.constant(body, index, 1));
        const raised = try inner.select(try inner.cmp(.ult, next, high), next, high);
        try self.endLoop(body, &.{
            try inner.select(below, low, raised),
            try inner.select(below, middle, high),
        });
        return loop.getResult(0).?;
    }

    pub fn guideShift(
        self: Scan,
        target: *ir.Block,
        total: *ir.Value,
        size: *ir.Value,
    ) Error!*ir.Value {
        const emit = try self.emitter(target);
        const span = try emit.exponentOf(
            try bitlen(emit, try emit.sub(total, try emit.int(emit.natural, 1))),
        );
        const buckets = try emit.exponentOf(
            try emit.sub(try bitlen(emit, size), try emit.int(emit.natural, 1)),
        );
        const shift = try emit.sub(span, buckets);
        const zero = try emit.ei(0);
        return emit.wordOf(try emit.select(try emit.cmp(.sgt, shift, zero), shift, zero));
    }

    pub fn buildGuide(
        self: Scan,
        target: *ir.Block,
        prefix: View,
        count: *ir.Value,
        shift: *ir.Value,
        guide: View,
        size: *ir.Value,
    ) Error!void {
        const table = try self.indexOf(target, size);
        const clear = try self.forLoop(target, table, &.{});
        {
            const body = clear.getBodyBlock();
            try self.words.store(
                body,
                try self.words.constant(body, self.words.natural, 0),
                try self.at(body, guide, clear.getInductionVar()),
            );
            try self.endLoop(body, &.{});
        }
        const counting = try self.forLoop(target, try self.indexOf(target, count), &.{});
        {
            const body = counting.getBodyBlock();
            const inner = try self.emitter(body);
            const held = try self.prefixWord(body, prefix, counting.getInductionVar());
            const bucket = try inner.binary(ArithDialect.UshrOp, held, shift);
            const inside = try inner.cmp(.ult, bucket, size);
            const zero = try inner.int(inner.natural, 0);
            const slot = try self.at(
                body,
                guide,
                try self.indexOf(body, try inner.select(inside, bucket, zero)),
            );
            try self.words.store(body, try inner.add(
                try self.words.load(body, slot),
                try inner.select(inside, try inner.int(inner.natural, 1), zero),
            ), slot);
            try self.endLoop(body, &.{});
        }
        const emit = try self.emitter(target);
        const summing = try self.forLoop(target, table, &.{try emit.int(emit.natural, 0)});
        const body = summing.getBodyBlock();
        const inner = try self.emitter(body);
        const entry = try self.at(body, guide, summing.getInductionVar());
        const bucketed = try self.words.load(body, entry);
        const below = summing.getIterArgs()[0];
        try self.words.store(body, below, entry);
        try self.endLoop(body, &.{try inner.add(below, bucketed)});
    }

    pub fn guided(
        self: Scan,
        target: *ir.Block,
        prefix: View,
        t: *ir.Value,
        shift: *ir.Value,
        guide: View,
    ) Error!*ir.Value {
        const ctx = self.words.ctx;
        const loc = ir.Location.getUnknown();
        const emit = try self.emitter(target);
        const start = try self.indexOf(target, try self.prefixWord(
            target,
            guide,
            try self.indexOf(target, try emit.binary(ArithDialect.UshrOp, t, shift)),
        ));
        const index = self.words.index;
        const up = ScfDialect.WhileOp.create(ctx, loc, &.{start}, &.{index}) catch
            return Error.OutOfMemory;
        target.addOperation(up.op) catch return Error.OutOfMemory;
        const before = up.getBeforeBlock();
        const current = before.arguments.items[0];
        const inner = try self.emitter(before);
        const climbing = try inner.cmp(.uge, t, try self.prefixWord(before, prefix, current));
        const condition = ScfDialect.ConditionOp.create(ctx, loc, climbing, &.{current}) catch
            return Error.OutOfMemory;
        before.addOperation(condition.op) catch return Error.OutOfMemory;
        const after = up.getAfterBlock();
        try self.endLoop(after, &.{try self.words.sum(
            after,
            after.arguments.items[0],
            try self.words.constant(after, index, 1),
        )});
        return up.op.getResult(0).?;
    }

    pub fn uniformLane(
        self: Scan,
        target: *ir.Block,
        word: *ir.Value,
        count: *ir.Value,
    ) Error!*ir.Value {
        const emit = try self.emitter(target);
        const uniform = try emit.mul(
            try emit.convert(
                ArithDialect.CastOp,
                try emit.exponentOf(try emit.binary(
                    ArithDialect.UshrOp,
                    word,
                    try emit.int(emit.natural, 11),
                )),
                emit.real,
            ),
            try emit.float(0x1p-53),
        );
        const spread = try emit.mul(
            uniform,
            try emit.convert(ArithDialect.CastOp, try emit.exponentOf(count), emit.real),
        );
        const truncated = try emit.convert(ArithDialect.CastOp, spread, emit.natural);
        const last = try emit.sub(count, try emit.int(emit.natural, 1));
        return emit.select(try emit.cmp(.ult, truncated, last), truncated, last);
    }
};
