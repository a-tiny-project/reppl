const std = @import("std");
const gpu_abi = @import("gpu_abi");
const ir = @import("choir").ir;
const semantic = @import("semantic.zig");

const Value = *ir.Value;
const DType = gpu_abi.DType;

const gap_cap: i64 = 127;

const Shape = struct {
    dims: [max_batch + 1]i64 = undefined,
    rank: usize,

    fn slice(self: *const Shape) []const i64 {
        return self.dims[0..self.rank];
    }
};

const max_batch = 7;

pub const Rows = struct {
    builder: *semantic.Builder,
    function: *semantic.FunctionBuilder,
    batch: []const i64,
    width: i64,

    fn laneDims(self: *const Rows) []const i64 {
        return self.batch;
    }

    fn entryShape(self: *const Rows) Shape {
        std.debug.assert(self.batch.len <= max_batch);
        var shape: Shape = .{ .rank = self.batch.len + 1 };
        @memcpy(shape.dims[0..self.batch.len], self.batch);
        shape.dims[self.batch.len] = self.width;
        return shape;
    }

    fn axis(self: *const Rows) i64 {
        return @intCast(self.batch.len);
    }

    pub fn laneType(self: *const Rows, dtype: DType) !ir.Type {
        return self.builder.tensor(dtype, self.laneDims());
    }

    pub fn entryType(self: *const Rows, dtype: DType) !ir.Type {
        const shape = self.entryShape();
        return self.builder.tensor(dtype, shape.slice());
    }

    fn scalar(self: *const Rows, comptime T: type, dtype: DType, value: T) !Value {
        const bytes: [@sizeOf(T)]u8 = @bitCast(value);
        return self.function.constant(try self.builder.tensor(dtype, &.{}), &bytes);
    }

    pub fn laneConstant(self: *const Rows, comptime T: type, dtype: DType, value: T) !Value {
        if (self.batch.len == 0) return self.scalar(T, dtype, value);
        return self.function.broadcast(
            try self.scalar(T, dtype, value),
            try self.laneType(dtype),
            self.laneDims(),
        );
    }

    pub fn entryConstant(self: *const Rows, comptime T: type, dtype: DType, value: T) !Value {
        const shape = self.entryShape();
        return self.function.broadcast(
            try self.scalar(T, dtype, value),
            try self.entryType(dtype),
            shape.slice(),
        );
    }

    pub fn spread(self: *const Rows, value: Value, dtype: DType) !Value {
        const shape = self.entryShape();
        var axes: [max_batch]i64 = undefined;
        for (axes[0..self.batch.len], 0..) |*position, index| position.* = @intCast(index);
        return self.function.broadcastInDim(
            value,
            try self.entryType(dtype),
            shape.slice(),
            axes[0..self.batch.len],
        );
    }

    pub fn compareEntries(
        self: *const Rows,
        lhs: Value,
        rhs: Value,
        direction: semantic.CompareDirection,
    ) !Value {
        return self.function.compare(lhs, rhs, try self.entryType(.i1), direction);
    }

    pub fn compareLanes(
        self: *const Rows,
        lhs: Value,
        rhs: Value,
        direction: semantic.CompareDirection,
    ) !Value {
        return self.function.compare(lhs, rhs, try self.laneType(.i1), direction);
    }

    fn bitLength(self: *const Rows, value: Value) !Value {
        const f = self.function;
        var rest = value;
        var length = try self.laneConstant(u64, .u64, 0);
        const zero = try self.laneConstant(u64, .u64, 0);
        for ([_]u64{ 32, 16, 8, 4, 2, 1 }) |step| {
            const amount = try self.laneConstant(u64, .u64, step);
            const high = try f.ushr(rest, amount);
            const any = try self.compareLanes(high, zero, .ne);
            rest = try f.select(any, high, rest);
            length = try f.select(any, try f.add(length, amount), length);
        }
        const nonzero = try self.compareLanes(rest, zero, .ne);
        const one = try self.laneConstant(u64, .u64, 1);
        return f.select(nonzero, try f.add(length, one), length);
    }

    fn stepped(self: *const Rows, value: Value, dtype: DType) !Value {
        if (self.batch.len == 0) return value;
        var dims: [max_batch + 1]i64 = undefined;
        var permutation: [max_batch + 1]i64 = undefined;
        dims[0] = self.width;
        permutation[0] = self.axis();
        for (self.batch, 1..) |extent, position| {
            dims[position] = extent;
            permutation[position] = @intCast(position - 1);
        }
        return self.function.transpose(
            value,
            try self.builder.tensor(dtype, dims[0 .. self.batch.len + 1]),
            permutation[0 .. self.batch.len + 1],
        );
    }

    fn inBody(self: *const Rows, function: *semantic.FunctionBuilder) Rows {
        var inner = self.*;
        inner.function = function;
        return inner;
    }

    pub fn quantize(self: *const Rows, source: Source, live: Value) !Quantized {
        const stepped_source = try source.steppedBy(self);
        const zero_u64 = try self.laneConstant(u64, .u64, 0);
        const one = try self.laneConstant(u64, .u64, 1);

        var scan = try stepped_source.begin(self, &.{
            zero_u64,
            try self.laneConstant(i64, .i64, std.math.minInt(i64)),
            try self.laneConstant(u32, .u32, 0),
        }, self.width);
        {
            const body = self.inBody(scan.inner());
            const f = body.function;
            const entry = try stepped_source.read(&body, &scan);
            const step = scan.carry(0);
            const in_row = try body.compareLanes(step, live, .lt);
            const taken = try f.and_(in_row, entry.positive);
            const largest = try f.select(taken, try f.max(scan.carry(1), entry.exponent), scan.carry(1));
            const failed = try f.select(
                try f.and_(in_row, entry.failed),
                try body.laneConstant(u32, .u32, 1),
                scan.carry(2),
            );
            const next = try f.add(step, try body.laneConstant(u64, .u64, 1));
            try scan.yield_(try body.compareLanes(next, live, .lt), &.{ next, largest, failed }, &.{});
        }
        const largest = scan.result(1);
        const failed_lane = try self.compareLanes(scan.result(2), try self.laneConstant(u32, .u32, 0), .ne);
        const zero = try self.compareLanes(
            largest,
            try self.laneConstant(i64, .i64, std.math.minInt(i64)),
            .eq,
        );

        const span_bits = try self.bitLength(try self.function.sub(live, one));
        const coarse = try self.function.sub(
            try self.laneConstant(i64, .i64, 62),
            try self.function.convert(span_bits, try self.laneType(.i64), .i64),
        );
        const rough = try self.sumTerms(stepped_source, largest, coarse, false, live);
        const fine = try self.function.sub(
            try self.function.add(coarse, try self.laneConstant(i64, .i64, 62)),
            try self.function.convert(try self.bitLength(rough), try self.laneType(.i64), .i64),
        );
        const total = try self.sumTerms(stepped_source, largest, fine, true, live);
        return .{
            .rows = self.*,
            .source = stepped_source,
            .largest = largest,
            .fine = fine,
            .total = total,
            .zero = zero,
            .failed = failed_lane,
        };
    }

    fn sumTerms(
        self: *const Rows,
        source: Source,
        largest: Value,
        k: Value,
        rounded_up: bool,
        live: Value,
    ) !Value {
        var loop = try source.begin(self, &.{
            try self.laneConstant(u64, .u64, 0),
            try self.laneConstant(u64, .u64, 0),
        }, self.width);
        const body = self.inBody(loop.inner());
        const f = body.function;
        const entry = try source.read(&body, &loop);
        const step = loop.carry(0);
        const quantum = try body.term(entry, largest, k, step, live, rounded_up);
        const next = try f.add(step, try body.laneConstant(u64, .u64, 1));
        try loop.yield_(
            try body.compareLanes(next, live, .lt),
            &.{ next, try f.add(loop.carry(1), quantum) },
            &.{},
        );
        return loop.result(1);
    }

    fn term(
        self: *const Rows,
        entry: Entry,
        largest: Value,
        k: Value,
        step: Value,
        live: Value,
        rounded_up: bool,
    ) !Value {
        const f = self.function;
        const zero_i64 = try self.laneConstant(i64, .i64, 0);
        const none = try self.laneConstant(u64, .u64, 0);
        const gap = try f.max(
            try f.min(try f.sub(largest, entry.exponent), try self.laneConstant(i64, .i64, gap_cap)),
            zero_i64,
        );
        const sigma = try f.sub(try f.add(gap, try self.laneConstant(i64, .i64, entry.precision)), k);
        const u64_type = try self.laneType(.u64);
        const right = try f.convert(try f.max(sigma, zero_i64), u64_type, .u64);
        const left = try f.min(
            try f.convert(try f.max(try f.neg(sigma), zero_i64), u64_type, .u64),
            try self.laneConstant(u64, .u64, 63),
        );
        const shifted = try f.select(
            try self.compareLanes(sigma, zero_i64, .le),
            try f.shl(entry.significand, left),
            try f.ushr(entry.significand, try f.min(right, try self.laneConstant(u64, .u64, 63))),
        );
        const clear = try f.select(
            try self.compareLanes(sigma, try self.laneConstant(i64, .i64, 64), .ge),
            none,
            shifted,
        );
        const value = if (rounded_up) try f.max(clear, try self.laneConstant(u64, .u64, 1)) else clear;
        const taken = try f.and_(try self.compareLanes(step, live, .lt), entry.positive);
        return f.select(taken, value, none);
    }
};

const Entry = struct {
    precision: i64,
    significand: Value,
    exponent: Value,
    positive: Value,
    failed: Value,
};

pub const Source = union(enum) {
    weights: struct { values: Value, dtype: DType },
    wide: struct { significand: Value, exponent: Value, positive: Value, failed: Value },
    computed: Computed,

    pub const Computed = struct {
        rows: Value,
        dtype: DType,
        stepped: bool = false,
        context: *const anyopaque,
        weight: *const fn (
            context: *const anyopaque,
            body: *const Rows,
            entry: Value,
            step: Value,
        ) anyerror!Value,
    };

    fn steppedBy(self: Source, rows: *const Rows) !Source {
        return switch (self) {
            .computed => |held| .{ .computed = .{
                .rows = if (held.stepped) held.rows else try rows.stepped(held.rows, held.dtype),
                .dtype = held.dtype,
                .stepped = true,
                .context = held.context,
                .weight = held.weight,
            } },
            .weights => |held| .{ .weights = .{
                .values = try rows.stepped(held.values, held.dtype),
                .dtype = held.dtype,
            } },
            .wide => |held| .{ .wide = .{
                .significand = try rows.stepped(held.significand, .u64),
                .exponent = try rows.stepped(held.exponent, .i64),
                .positive = try rows.stepped(held.positive, .i1),
                .failed = try rows.stepped(held.failed, .i1),
            } },
        };
    }

    fn begin(
        self: Source,
        rows: *const Rows,
        carries: []const Value,
        steps: i64,
    ) !semantic.IterateBuilder {
        return switch (self) {
            .computed => |held| rows.function.beginIterate(carries, .{
                .xs = &.{held.rows},
                .ys = &.{},
                .reverse = false,
            }, steps),
            .weights => |held| rows.function.beginIterate(carries, .{
                .xs = &.{held.values},
                .ys = &.{},
                .reverse = false,
            }, steps),
            .wide => |held| rows.function.beginIterate(carries, .{
                .xs = &.{ held.significand, held.exponent, held.positive, held.failed },
                .ys = &.{},
                .reverse = false,
            }, steps),
        };
    }

    fn read(self: Source, rows: *const Rows, loop: *semantic.IterateBuilder) !Entry {
        return switch (self) {
            .computed => |held| readFloat(
                f32,
                .f32,
                .u32,
                23,
                8,
                0x1p32,
                rows,
                try held.weight(held.context, rows, loop.row(0), loop.carry(0)),
            ),
            .weights => |held| switch (held.dtype) {
                .f32 => readFloat(f32, .f32, .u32, 23, 8, 0x1p32, rows, loop.row(0)),
                .f64 => readFloat(f64, .f64, .u64, 52, 11, 0x1p64, rows, loop.row(0)),
                else => error.DTypeMismatch,
            },
            .wide => .{
                .precision = 52,
                .significand = loop.row(0),
                .exponent = loop.row(1),
                .positive = loop.row(2),
                .failed = loop.row(3),
            },
        };
    }
};

fn readFloat(
    comptime F: type,
    comptime float_dtype: DType,
    comptime bits_dtype: DType,
    comptime precision: i64,
    comptime exponent_bits: u6,
    comptime scale: F,
    rows: *const Rows,
    value: Value,
) !Entry {
    const f = rows.function;
    const bits_type = try rows.laneType(bits_dtype);
    const u64_type = try rows.laneType(.u64);
    const i64_type = try rows.laneType(.i64);
    const biased_max: u64 = (@as(u64, 1) << exponent_bits) - 1;
    const fraction_mask: u64 = (@as(u64, 1) << @intCast(precision)) - 1;
    const bias: i64 = @intCast(biased_max >> 1);
    const scale_log: i64 = @bitSizeOf(F);

    const raw = try f.convert(try f.bitcast(value, bits_type, bits_dtype), u64_type, .u64);
    const none = try rows.laneConstant(u64, .u64, 0);
    const width = try rows.laneConstant(u64, .u64, @intCast(precision));
    const exponent_mask = try rows.laneConstant(u64, .u64, biased_max);
    const fraction_bits = try rows.laneConstant(u64, .u64, fraction_mask);
    const fraction = try f.and_(raw, fraction_bits);
    const biased = try f.and_(try f.ushr(raw, width), exponent_mask);
    const magnitude = try f.or_(biased, fraction);
    const sign = try f.ushr(raw, try rows.laneConstant(u64, .u64, @bitSizeOf(F) - 1));

    const nonfinite = try rows.compareLanes(biased, exponent_mask, .eq);
    const negative = try f.and_(
        try rows.compareLanes(sign, none, .ne),
        try rows.compareLanes(magnitude, none, .ne),
    );
    const is_zero = try rows.compareLanes(magnitude, none, .eq);
    const subnormal = try f.and_(
        try rows.compareLanes(biased, none, .eq),
        try f.not(is_zero),
    );

    const normal = try f.select(
        subnormal,
        try f.mul(value, try rows.laneConstant(F, float_dtype, scale)),
        value,
    );
    const normal_raw = try f.convert(try f.bitcast(normal, bits_type, bits_dtype), u64_type, .u64);
    const unbiased = try f.sub(
        try f.convert(try f.and_(try f.ushr(normal_raw, width), exponent_mask), i64_type, .i64),
        try rows.laneConstant(i64, .i64, bias),
    );
    const bad = try f.or_(nonfinite, negative);
    return .{
        .precision = precision,
        .significand = try f.or_(
            try f.and_(normal_raw, fraction_bits),
            try rows.laneConstant(u64, .u64, @as(u64, 1) << @intCast(precision)),
        ),
        .exponent = try f.select(
            subnormal,
            try f.sub(unbiased, try rows.laneConstant(i64, .i64, scale_log)),
            unbiased,
        ),
        .positive = try f.not(try f.or_(bad, is_zero)),
        .failed = bad,
    };
}

pub const Quantized = struct {
    rows: Rows,
    source: Source,
    largest: Value,
    fine: Value,
    total: Value,
    zero: Value,
    failed: Value,

    pub fn failedLane(self: Quantized) !Value {
        const rows = &self.rows;
        return rows.function.select(
            self.failed,
            try rows.laneConstant(u32, .u32, 1),
            try rows.laneConstant(u32, .u32, 0),
        );
    }

    pub fn draw(self: Quantized, word: Value, live: Value) !Value {
        const rows = &self.rows;
        const f = rows.function;
        const target = try f.umulhi(word, self.total);
        var loop = try self.source.begin(rows, &.{
            try rows.laneConstant(u64, .u64, 0),
            try rows.laneConstant(u64, .u64, 0),
        }, rows.width);
        const body = rows.inBody(loop.inner());
        const inner = body.function;
        const entry = try self.source.read(&body, &loop);
        const step = loop.carry(0);
        const quantum = try body.term(entry, self.largest, self.fine, step, live, true);
        const running = try inner.add(loop.carry(1), quantum);
        const past = try body.compareLanes(target, running, .ge);
        const next = try inner.add(step, try body.laneConstant(u64, .u64, 1));
        const go_on = try inner.and_(past, try body.compareLanes(next, live, .lt));
        const held = try inner.select(past, next, step);
        try loop.yield_(go_on, &.{ held, running }, &.{});
        return f.select(self.zero, try f.umulhi(word, live), loop.result(0));
    }
};

pub const SharedPrefix = struct {
    prefix: Value,
    total: Value,
    zero: Value,
    failed: Value,
    live: Value,
    entries: i64,

    pub fn draw(
        self: SharedPrefix,
        builder: *semantic.Builder,
        function: *semantic.FunctionBuilder,
        word: Value,
        draws: []const i64,
    ) !Value {
        const words_type = try builder.tensor(.u64, draws);
        const spread = struct {
            fn of(fb: *semantic.FunctionBuilder, value: Value, ty: ir.Type, shape: []const i64) !Value {
                if (shape.len == 0) return value;
                return fb.broadcast(value, ty, shape);
            }
        }.of;
        const chosen = try searchPrefix(
            builder,
            function,
            self.prefix,
            self.entries,
            try function.umulhi(word, try spread(function, self.total, words_type, draws)),
            draws,
        );
        return function.select(
            try spread(function, self.zero, try builder.tensor(.i1, draws), draws),
            try function.umulhi(word, try spread(function, self.live, words_type, draws)),
            chosen,
        );
    }
};

const log2_bound: f32 = 0x1p62;

pub fn quantizeLog2(
    builder: *semantic.Builder,
    function: *semantic.FunctionBuilder,
    log2_weights: Value,
    entries: i64,
) !SharedPrefix {
    const f = function;
    const dims = [_]i64{entries};
    const rows: Rows = .{ .builder = builder, .function = f, .batch = &dims, .width = 1 };
    const scalars: Rows = .{ .builder = builder, .function = f, .batch = &.{}, .width = 1 };

    const not_a_number = try rows.compareLanes(log2_weights, log2_weights, .ne);
    const past = try rows.compareLanes(
        log2_weights,
        try rows.laneConstant(f32, .f32, log2_bound),
        .ge,
    );
    const below = try rows.compareLanes(
        log2_weights,
        try rows.laneConstant(f32, .f32, -log2_bound),
        .le,
    );
    const bad = try f.or_(not_a_number, past);
    const positive = try f.not(try f.or_(bad, below));

    const safe = try f.select(positive, log2_weights, try rows.laneConstant(f32, .f32, 0));
    const floored = try f.floor(safe);
    const fraction = try f.sub(safe, floored);
    const carried = try rows.compareLanes(fraction, try rows.laneConstant(f32, .f32, 1), .ge);
    const whole = try f.select(
        carried,
        try f.add(floored, try rows.laneConstant(f32, .f32, 1)),
        floored,
    );
    const part = try f.select(carried, try rows.laneConstant(f32, .f32, 0), fraction);
    const scaled = try f.floor(try f.mul(
        try f.exp2(part),
        try rows.laneConstant(f32, .f32, 0x1p23),
    ));
    const zero = try rows.laneConstant(f32, .f32, 0);
    const within = struct {
        fn of(r: anytype, g: anytype, value: Value, lo: f32, hi: f32, none: Value) !Value {
            const over = try r.compareLanes(value, try r.laneConstant(f32, .f32, lo), .ge);
            const under = try r.compareLanes(value, try r.laneConstant(f32, .f32, hi), .lt);
            return g.select(try g.and_(over, under), value, none);
        }
    }.of;
    const significand = try f.max(
        try f.min(
            try f.convert(try within(rows, f, scaled, 0, 0x1p64, zero), try rows.laneType(.u64), .u64),
            try rows.laneConstant(u64, .u64, (1 << 24) - 1),
        ),
        try rows.laneConstant(u64, .u64, 1 << 23),
    );
    const exponent = try f.convert(
        try within(rows, f, whole, -0x1p63, 0x1p63, zero),
        try rows.laneType(.i64),
        .i64,
    );
    return quantizeShared(builder, f, .{
        .precision = 23,
        .significand = significand,
        .exponent = exponent,
        .positive = positive,
        .failed = bad,
    }, try scalars.scalar(u64, .u64, @intCast(entries)), entries);
}

pub const SharedEntries = struct {
    precision: i64 = 52,
    significand: Value,
    exponent: Value,
    positive: Value,
    failed: Value,
};

pub fn quantizeShared(
    builder: *semantic.Builder,
    function: *semantic.FunctionBuilder,
    source: SharedEntries,
    live: Value,
    entries: i64,
) !SharedPrefix {
    const f = function;
    const dims = [_]i64{entries};
    const rows: Rows = .{ .builder = builder, .function = f, .batch = &dims, .width = 1 };
    const scalars: Rows = .{ .builder = builder, .function = f, .batch = &.{}, .width = 1 };
    const flag_scalar = try builder.tensor(.i1, &.{});
    const scalar_u32 = try builder.tensor(.u32, &.{});
    const scalar_i32 = try builder.tensor(.i32, &.{});
    const scalar_i64 = try builder.tensor(.i64, &.{});

    const in_row = try rows.compareLanes(
        try f.iota(try rows.laneType(.u64), 0),
        try f.broadcast(live, try rows.laneType(.u64), &dims),
        .lt,
    );
    const positive = try f.and_(in_row, source.positive);
    const bad = try f.and_(in_row, source.failed);
    const any = struct {
        fn of(
            fb: *semantic.FunctionBuilder,
            r: Rows,
            s: Rows,
            flags: Value,
            ty: ir.Type,
            flag_ty: ir.Type,
        ) !Value {
            const seen = try fb.reduce(
                try fb.select(
                    flags,
                    try r.laneConstant(u32, .u32, 1),
                    try r.laneConstant(u32, .u32, 0),
                ),
                try s.scalar(u32, .u32, 0),
                ty,
                "max",
                &.{0},
            );
            return fb.compare(seen, try s.scalar(u32, .u32, 0), flag_ty, .ne);
        }
    }.of;

    const least = std.math.minInt(i32);
    const high = try f.convert(
        try f.shr(source.exponent, try rows.laneConstant(i64, .i64, 32)),
        try rows.laneType(.i32),
        .i32,
    );
    const low = try f.convert(
        try f.and_(source.exponent, try rows.laneConstant(i64, .i64, 0xFFFFFFFF)),
        try rows.laneType(.u32),
        .u32,
    );
    const largest_high = try f.reduce(
        try f.select(positive, high, try rows.laneConstant(i32, .i32, least)),
        try scalars.scalar(i32, .i32, least),
        scalar_i32,
        "max",
        &.{0},
    );
    const at_top = try f.and_(
        positive,
        try rows.compareLanes(high, try f.broadcast(largest_high, try rows.laneType(.i32), &dims), .eq),
    );
    const largest_low = try f.reduce(
        try f.select(at_top, low, try rows.laneConstant(u32, .u32, 0)),
        try scalars.scalar(u32, .u32, 0),
        scalar_u32,
        "max",
        &.{0},
    );
    const largest = try f.broadcast(
        try f.or_(
            try f.shl(
                try f.convert(largest_high, scalar_i64, .i64),
                try scalars.scalar(i64, .i64, 32),
            ),
            try f.convert(largest_low, scalar_i64, .i64),
        ),
        try rows.laneType(.i64),
        &dims,
    );
    const entry: Entry = .{
        .precision = source.precision,
        .significand = source.significand,
        .exponent = source.exponent,
        .positive = positive,
        .failed = bad,
    };
    const step = try rows.laneConstant(u64, .u64, 0);
    const one = try rows.laneConstant(u64, .u64, 1);
    const last = struct {
        fn of(fb: *semantic.FunctionBuilder, b: *semantic.Builder, prefix: Value, count: i64) !Value {
            const held = try fb.slice(
                prefix,
                try b.tensor(.u64, &.{1}),
                &.{count - 1},
                &.{count},
                &.{1},
            );
            return fb.reshape(held, try b.tensor(.u64, &.{}), &.{});
        }
    }.of;

    const coarse_scalar = try f.sub(
        try scalars.scalar(i64, .i64, 62),
        try f.convert(
            try scalars.bitLength(try f.sub(live, try scalars.scalar(u64, .u64, 1))),
            scalar_i64,
            .i64,
        ),
    );
    const rough = try f.cumsum(
        try rows.term(
            entry,
            largest,
            try f.broadcast(coarse_scalar, try rows.laneType(.i64), &dims),
            step,
            one,
            false,
        ),
        try rows.laneType(.u64),
        0,
    );
    const fine = try f.broadcast(
        try f.sub(
            try f.add(coarse_scalar, try scalars.scalar(i64, .i64, 62)),
            try f.convert(try scalars.bitLength(try last(f, builder, rough, entries)), scalar_i64, .i64),
        ),
        try rows.laneType(.i64),
        &dims,
    );
    const prefix = try f.cumsum(
        try rows.term(entry, largest, fine, step, one, true),
        try rows.laneType(.u64),
        0,
    );
    return .{
        .prefix = prefix,
        .total = try last(f, builder, prefix, entries),
        .zero = try f.not(try any(f, rows, scalars, positive, scalar_u32, flag_scalar)),
        .failed = try any(f, rows, scalars, bad, scalar_u32, flag_scalar),
        .live = live,
        .entries = entries,
    };
}

pub fn gatherRows(
    function: *semantic.FunctionBuilder,
    data: Value,
    ancestors: Value,
    result_type: ir.Type,
) !Value {
    return function.gather(data, ancestors, result_type, .{ .axis = 0 });
}

pub fn addOnePerLane(
    rows: *const Rows,
    entries: Value,
    index: Value,
    amount: Value,
    dtype: DType,
) !Value {
    const shape = rows.entryShape();
    var one_row = shape;
    one_row.dims[rows.batch.len] = 1;
    const f = rows.function;
    return f.scatterAdd(
        entries,
        try f.reshape(index, try rows.builder.tensor(.u64, one_row.slice()), one_row.slice()),
        try f.reshape(amount, try rows.builder.tensor(dtype, one_row.slice()), one_row.slice()),
        try rows.entryType(dtype),
        .{ .axis = rows.axis(), .batch_dims = @intCast(rows.batch.len) },
    );
}

pub fn setOnePerLane(
    rows: *const Rows,
    entries: Value,
    index: Value,
    value: Value,
    dtype: DType,
) !Value {
    const f = rows.function;
    const positions = try f.iota(try rows.entryType(.u64), @intCast(rows.batch.len));
    const seated = try rows.compareEntries(positions, try rows.spread(index, .u64), .eq);
    return f.select(seated, try rows.spread(value, dtype), entries);
}

pub fn searchPrefix(
    builder: *semantic.Builder,
    function: *semantic.FunctionBuilder,
    prefix: Value,
    entries: i64,
    target: Value,
    targets: []const i64,
) !Value {
    const flag_type = try builder.tensor(.i1, targets);
    const splat = struct {
        fn at(fb: *semantic.FunctionBuilder, b: *semantic.Builder, shape: []const i64, value: u64) !Value {
            const held = try fb.constant(try b.tensor(.u64, &.{}), &@as([8]u8, @bitCast(value)));
            if (shape.len == 0) return held;
            return fb.broadcast(held, try b.tensor(.u64, shape), shape);
        }
    }.at;
    const steps = std.math.log2_int_ceil(u64, @intCast(entries));
    var low = try splat(function, builder, targets, 0);
    var high = try splat(function, builder, targets, @intCast(entries - 1));
    const one = try splat(function, builder, targets, 1);
    for (0..steps) |_| {
        const middle = try function.ushr(try function.add(low, high), one);
        const bound = try function.gather(prefix, middle, try builder.tensor(.u64, targets), .{ .axis = 0 });
        const below = try function.compare(target, bound, flag_type, .lt);
        const next_low = try function.select(below, low, try function.add(middle, one));
        high = try function.select(below, middle, high);
        low = next_low;
    }
    return low;
}
