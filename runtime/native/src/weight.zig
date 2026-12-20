const std = @import("std");
const choir = @import("choir");

const signature = @import("signature.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const ScfDialect = choir.dialects.ScfDialect;

pub const Error = signature.Error || error{
    WeightRuleMissing,
    OutOfMemory,
};

pub const Mode = signature.Mode;

pub const Precision = enum(u8) {
    f64 = 0,
    f32 = 1,
};

pub const exponent_bound: i64 = 1 << 62;

pub const Lane = signature.Kind;

pub fn weighted(key: []const u8, mode: Mode) bool {
    if (mode == .linear) return false;
    return std.mem.eql(u8, key, "nnreal") or std.mem.eql(u8, key, "positive");
}

pub const Flat = signature.Flat;

pub const Mnemonic = @import("operations.zig").Mnemonic;

pub const mnemonic_prefix = "church.";

pub fn parseMnemonic(name: []const u8) ?Mnemonic {
    if (!std.mem.startsWith(u8, name, mnemonic_prefix)) return null;
    return std.meta.stringToEnum(Mnemonic, name[mnemonic_prefix.len..]);
}

pub const Rule = enum {
    linear,
    structural,
    literal,
    pi,
    widen,
    clamp,
    narrow,
    identity,
    guard,
    less,
    add,
    mul,
    div,
    divide_linear,
    sqrt,
    log,
    lgamma,
    exp,
    reduce,
};

const Typing = struct {
    operands: u8 = 0,
    result: bool = false,

    fn of(op: *ir.Operation, mode: Mode) Error!Typing {
        var typing = Typing{};
        const count = op.getNumOperands();
        if (count > 8) return Error.MalformedModule;
        for (0..count) |index| {
            const operand = op.getOperand(index) orelse return Error.MalformedModule;
            const key = signature.keyOf(operand) catch continue;
            if (weighted(key, mode)) typing.operands |= @as(u8, 1) << @intCast(index);
        }
        if (op.getResult(0)) |result| {
            typing.result = weighted(signature.keyOf(result) catch "", mode);
        }
        return typing;
    }

    fn linear(self: Typing) bool {
        return self.operands == 0 and !self.result;
    }

    fn choose(self: Typing, comptime rules: anytype) Error!Rule {
        if (self.linear()) return .linear;
        inline for (rules) |candidate| {
            if (self.operands == candidate[0] and self.result == candidate[1]) return candidate[2];
        }
        return Error.WeightRuleMissing;
    }
};

pub fn rule(mnemonic: Mnemonic, op: *ir.Operation, mode: Mode) Error!Rule {
    const typing = try Typing.of(op, mode);
    return switch (mnemonic) {
        .select, .unit, .pair, .first, .second, .inl, .inr, .value_case, .case => .structural,
        .lam, .app, .ret, .state_loop, .fail, .yield, .tabulate, .vmap => .structural,
        .tensor_index, .dot_general, .scatter_add, .index => .structural,
        .data_roll, .data_unroll, .data_fold, .data_chain, .positions, .shape_chain => .structural,
        .categorical, .require_positive_total, .tensor => .structural,
        .uniform, .interval, .bool, .nat, .nat_to_real => typing.choose(
            .{},
        ),
        .atom, .atom_eq, .real, .real_sub, .real_neg => typing.choose(.{}),
        .real_lt => typing.choose(.{.{ 0b11, false, .less }}),
        .real_widen => typing.choose(.{ .{ 0b1, false, .narrow }, .{ 0, true, .widen }, .{ 0b1, true, .identity } }),
        .real_classify => classify: {
            const result = op.getResult(0) orelse return Error.MalformedModule;
            const key = try signature.keyOf(result);
            if (mode != .wide) break :classify .linear;
            const root = signature.Root.of(key) catch break :classify .linear;
            if (!root.is(.sum)) break :classify .linear;
            const domain = signature.Numeric.of(root.children[1]) orelse break :classify .linear;
            const paired = domain == .nnreal or domain == .positive;
            break :classify if (signature.isLeaf(root.children[0], .unit) and paired) .guard else .linear;
        },
        .index_add, .index_sub, .index_eq => typing.choose(.{}),
        .nat_add, .nat_sub, .nat_mul, .nat_div, .nat_mod, .nat_lt, .nat_floor, .real_log1p => typing.choose(.{}),
        .real_sin, .real_cos, .real_normal_cdf, .real_log_normal_cdf, .real_tanh, .real_logistic => typing.choose(.{}),
        .nnreal, .positive => typing.choose(.{.{ 0, true, .literal }}),
        .real_pi => typing.choose(.{.{ 0, true, .pi }}),
        .real_add => typing.choose(.{.{ 0b11, true, .add }}),
        .real_mul => typing.choose(.{.{ 0b11, true, .mul }}),
        .real_div => typing.choose(.{ .{ 0b11, true, .div }, .{ 0b10, false, .divide_linear } }),
        .real_sqrt => typing.choose(.{.{ 0b1, true, .sqrt }}),
        .real_log => typing.choose(.{.{ 0b1, false, .log }}),
        .real_lgamma => typing.choose(.{.{ 0b1, false, .lgamma }}),
        .real_exp => typing.choose(.{.{ 0, true, .exp }}),
        .to_nnreal => typing.choose(.{.{ 0, true, .clamp }}),
        .reduce_sum, .reduce_prod, .reduce_max, .reduce_min => typing.choose(
            .{.{ 0, true, .reduce }},
        ),
    };
}

pub const Constant = struct {
    s: f64,
    e: i64,

    pub fn split(x: f64) Constant {
        if (x == 0 or !std.math.isFinite(x)) return .{ .s = x, .e = 0 };
        const parts = std.math.frexp(x);
        return .{ .s = 2 * parts.significand, .e = parts.exponent - 1 };
    }
};

pub const Wide = struct { s: *ir.Value, e: *ir.Value };

const exponent_shift: i64 = 52;
const exponent_mask: i64 = 0x7ff;
const exponent_bias: i64 = 1023;
const exponent_shift_f32: i64 = 23;
const exponent_mask_f32: i64 = 0xff;
const exponent_bias_f32: i64 = 127;

const ln2_hi: f64 = 6.93147180369123816490e-01;
const ln2_lo: f64 = 1.90821492927058770002e-10;
const ln2_hi_f32: f64 = 0.693115234375;
const ln2_lo_f32: f64 = 3.1946184945309417e-5;
const ln2_0_f32: f64 = 0x1.62ep-1;
const ln2_1_f32: f64 = 0x1.0bfp-15;
const ln2_2_f32: f64 = 0x1.7d1cf8p-28;

pub const exp_low: f64 = -708.3964185322641;
pub const exp_high: f64 = 709.782712893384;
pub const exp_low_f32: f64 = -87.33;
pub const exp_high_f32: f64 = 88.72;

const exp_limit: f64 = 3.19e18;

pub const Helper = enum {
    sum,
    product,
    maximum,
    minimum,
    quotient,
    root,
    exponential,
    materialize,
    logarithm,
    divide_linear,

    pub fn symbol(self: Helper) []const u8 {
        return switch (self) {
            inline else => |tag| "church_weight_" ++ @tagName(tag),
        };
    }

    pub fn answersPair(self: Helper) bool {
        return switch (self) {
            .materialize, .logarithm, .divide_linear => false,
            .sum, .product, .maximum, .minimum, .quotient, .root, .exponential => true,
        };
    }

    pub fn operands(self: Helper) []const Lane {
        return switch (self) {
            .sum, .product, .maximum, .minimum, .quotient => &.{
                .real,
                .exponent,
                .real,
                .exponent,
            },
            .root, .materialize, .logarithm => &.{ .real, .exponent },
            .exponential => &.{.real},
            .divide_linear => &.{ .real, .real, .exponent },
        };
    }
};

pub const Answer = union(enum) { pair: Wide, real: *ir.Value };

pub const Emit = struct {
    emission: ?*@import("emission.zig").Emission = null,
    ctx: *ir.Context,
    block: *ir.Block,
    precision: Precision = .f64,
    real: ir.Type,
    bits: ir.Type,
    ubits: ir.Type,
    natural: ir.Type,
    exponent: ir.Type,
    boolean: ir.Type,

    pub fn init(ctx: *ir.Context, block: *ir.Block) Error!Emit {
        return initWithPrecision(ctx, block, .f64);
    }

    pub fn initWithPrecision(ctx: *ir.Context, block: *ir.Block, precision: Precision) Error!Emit {
        const is_f32 = precision == .f32;
        return .{
            .ctx = ctx,
            .block = block,
            .precision = precision,
            .real = ArithDialect.getScalarType(ctx, if (is_f32) .f32 else .f64) catch return Error.OutOfMemory,
            .bits = ArithDialect.getScalarType(ctx, if (is_f32) .i32 else .i64) catch return Error.OutOfMemory,
            .ubits = ArithDialect.getScalarType(ctx, if (is_f32) .u32 else .u64) catch return Error.OutOfMemory,
            .natural = ArithDialect.getScalarType(ctx, .u64) catch return Error.OutOfMemory,
            .exponent = ArithDialect.getScalarType(ctx, .i64) catch return Error.OutOfMemory,
            .boolean = ArithDialect.getScalarType(ctx, .bool) catch return Error.OutOfMemory,
        };
    }

    fn isF32(self: Emit) bool {
        return self.precision == .f32;
    }

    fn expShift(self: Emit) i64 {
        return if (self.isF32()) exponent_shift_f32 else exponent_shift;
    }

    fn expMask(self: Emit) i64 {
        return if (self.isF32()) exponent_mask_f32 else exponent_mask;
    }

    fn expBias(self: Emit) i64 {
        return if (self.isF32()) exponent_bias_f32 else exponent_bias;
    }

    fn normalMin(self: Emit) i64 {
        return if (self.isF32()) -126 else -1022;
    }

    fn normalMax(self: Emit) i64 {
        return if (self.isF32()) 127 else 1023;
    }

    fn subnormalMin(self: Emit) i64 {
        return if (self.isF32()) -252 else -2044;
    }

    fn subnormalScale(self: Emit) f64 {
        return if (self.isF32()) 0x1p32 else 0x1p64;
    }

    fn subnormalShift(self: Emit) i64 {
        return if (self.isF32()) 32 else 64;
    }

    fn lowScale(self: Emit) f64 {
        return if (self.isF32()) 0x1p-126 else 0x1p-1022;
    }

    fn sumFar(self: Emit) i64 {
        return if (self.isF32()) 28 else 60;
    }

    fn signBit(self: Emit) i64 {
        return if (self.isF32()) @as(i64, std.math.minInt(i32)) else std.math.minInt(i64);
    }

    fn infBits(self: Emit) i64 {
        return if (self.isF32()) 0x7f800000 else 0x7ff0000000000000;
    }

    fn carryBitLo(self: Emit) i64 {
        return if (self.isF32()) 30 else 62;
    }

    fn carryBitHi(self: Emit) i64 {
        return if (self.isF32()) 31 else 63;
    }

    fn ln2Hi(self: Emit) f64 {
        return if (self.isF32()) ln2_hi_f32 else ln2_hi;
    }

    fn ln2Lo(self: Emit) f64 {
        return if (self.isF32()) ln2_lo_f32 else ln2_lo;
    }

    fn expLow(self: Emit) f64 {
        return if (self.isF32()) exp_low_f32 else exp_low;
    }

    fn expHigh(self: Emit) f64 {
        return if (self.isF32()) exp_high_f32 else exp_high;
    }

    fn bi(self: Emit, value: i64) Error!*ir.Value {
        const fitted: i64 = if (self.isF32()) @as(i64, @as(i32, @truncate(value))) else value;
        return self.int(self.bits, fitted);
    }

    fn ui(self: Emit, value: u64) Error!*ir.Value {
        return self.int(self.natural, @bitCast(value));
    }

    fn u32c(self: Emit, value: u32) Error!*ir.Value {
        return self.int(self.ubits, @as(i64, value));
    }

    fn toBits(self: Emit, value: *ir.Value) Error!*ir.Value {
        if (!self.isF32()) return value;
        return self.convert(ArithDialect.CastOp, value, self.bits);
    }

    fn toExponent(self: Emit, value: *ir.Value) Error!*ir.Value {
        if (!self.isF32()) return value;
        return self.convert(ArithDialect.CastOp, value, self.exponent);
    }

    const loc = ir.Location.getUnknown();

    fn put(self: Emit, created: anytype) Error!*ir.Value {
        const made = created catch return Error.OutOfMemory;
        if (self.emission) |emission| return emission.place(self.block, made.op);
        self.block.addOperation(made.op) catch return Error.OutOfMemory;
        return made.op.getResult(0).?;
    }

    pub fn float(self: Emit, value: f64) Error!*ir.Value {
        return self.put(ArithDialect.ConstantOp.createFloat(self.ctx, loc, self.real, value));
    }

    pub fn int(self: Emit, typ: ir.Type, value: i64) Error!*ir.Value {
        return self.put(ArithDialect.ConstantOp.createInt(self.ctx, loc, typ, value));
    }

    pub fn ei(self: Emit, value: i64) Error!*ir.Value {
        return self.int(self.exponent, value);
    }

    pub fn add(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.AddOp.create(self.ctx, loc, a, b));
    }

    pub fn sub(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.SubOp.create(self.ctx, loc, a, b));
    }

    pub fn mul(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.MulOp.create(self.ctx, loc, a, b));
    }

    fn div(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.DivOp.create(self.ctx, loc, a, b));
    }

    pub fn cmp(self: Emit, predicate: anytype, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.CmpOp.create(self.ctx, loc, predicate, a, b));
    }

    pub fn select(self: Emit, condition: *ir.Value, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.SelectOp.create(self.ctx, loc, condition, a, b));
    }

    pub fn bit(self: Emit, value: bool) Error!*ir.Value {
        return self.put(ArithDialect.ConstantOp.createBool(self.ctx, loc, value));
    }

    pub fn both(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.select(a, b, try self.bit(false));
    }

    pub fn either(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.select(a, try self.bit(true), b);
    }

    fn unary(self: Emit, comptime Op: type, value: *ir.Value) Error!*ir.Value {
        return self.put(Op.create(self.ctx, loc, value));
    }

    pub fn binary(self: Emit, comptime Op: type, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(Op.create(self.ctx, loc, a, b));
    }

    pub fn convert(self: Emit, comptime Op: type, value: *ir.Value, typ: ir.Type) Error!*ir.Value {
        return self.put(Op.create(self.ctx, loc, value, typ));
    }

    fn regular(self: Emit, s: *ir.Value) Error!*ir.Value {
        const magnitude = try self.unary(ArithDialect.AbsOp, s);
        const above = try self.cmp(.lt, try self.float(0), magnitude);
        return self.both(above, try self.cmp(.lt, magnitude, try self.float(std.math.inf(f64))));
    }

    fn scale(self: Emit, s: *ir.Value, n: *ir.Value) Error!*ir.Value {
        const word = try self.bitsOf(s);
        const n_bits = try self.toBits(n);
        const moved = try self.binary(ArithDialect.ShlOp, n_bits, try self.bi(self.expShift()));
        return self.realOf(try self.add(word, moved));
    }

    pub fn constant(self: Emit, value: Constant) Error!Wide {
        return .{ .s = try self.float(value.s), .e = try self.ei(value.e) };
    }

    pub fn split(self: Emit, x: *ir.Value) Error!Wide {
        if (self.isF32()) {
            const raw_word = try self.bitsOf(x);
            const raw_mag = try self.binary(ArithDialect.AndOp, raw_word, try self.bi(0x7fffffff));
            const is_zero = try self.cmp(.eq, raw_mag, try self.bi(0));
            const field = try self.fieldOf(x);
            const subnormal = try self.both(
                try self.cmp(.eq, field, try self.ei(0)),
                try self.select(is_zero, try self.bit(false), try self.bit(true)),
            );
            const frac = try self.binary(ArithDialect.AndOp, raw_word, try self.bi(0x7fffff));
            const sub_mant_i32 = try self.select(subnormal, frac, try self.bi(1));
            const sub_mant_u32 = try self.convert(ArithDialect.CastOp, sub_mant_i32, self.ubits);
            const sub_f = try self.convert(ArithDialect.CastOp, sub_mant_u32, self.real);
            const sub_word = try self.bitsOf(sub_f);
            const sign = try self.binary(ArithDialect.AndOp, raw_word, try self.bi(self.signBit()));
            const sub_signed_word = try self.binary(ArithDialect.OrOp, sign, sub_word);
            const source_word = try self.select(subnormal, sub_signed_word, raw_word);
            const biased = try self.select(subnormal, try self.fieldOf(sub_f), field);
            const bias = try self.select(
                subnormal,
                try self.ei(exponent_bias_f32 + 149),
                try self.ei(exponent_bias_f32),
            );
            const shift: u6 = @intCast(exponent_shift_f32);
            const kept = try self.binary(
                ArithDialect.AndOp,
                source_word,
                try self.bi(~(exponent_mask_f32 << shift)),
            );
            const rebiased = try self.binary(
                ArithDialect.OrOp,
                kept,
                try self.bi(exponent_bias_f32 << shift),
            );
            const s = try self.realOf(rebiased);
            const special = try self.either(
                is_zero,
                try self.cmp(.eq, field, try self.ei(exponent_mask_f32)),
            );
            return .{
                .s = try self.select(special, x, s),
                .e = try self.select(special, try self.ei(0), try self.sub(biased, bias)),
            };
        }
        const field = try self.fieldOf(x);
        const subnormal = try self.cmp(.eq, field, try self.ei(0));
        const small = try self.select(subnormal, x, try self.float(0));
        const scaled = try self.mul(small, try self.float(self.subnormalScale()));
        const source = try self.select(subnormal, scaled, x);
        const biased = try self.select(subnormal, try self.fieldOf(scaled), field);
        const bias = try self.select(
            subnormal,
            try self.ei(self.expBias() + self.subnormalShift()),
            try self.ei(self.expBias()),
        );
        const word = try self.bitsOf(source);
        const shift: u6 = @intCast(self.expShift());
        const kept = try self.binary(
            ArithDialect.AndOp,
            word,
            try self.bi(~(self.expMask() << shift)),
        );
        const rebiased = try self.binary(
            ArithDialect.OrOp,
            kept,
            try self.bi(self.expBias() << shift),
        );
        const s = try self.realOf(rebiased);
        const special = try self.either(
            try self.cmp(.eq, x, try self.float(0)),
            try self.cmp(.eq, field, try self.ei(self.expMask())),
        );
        return .{
            .s = try self.select(special, x, s),
            .e = try self.select(special, try self.ei(0), try self.sub(biased, bias)),
        };
    }

    pub fn linear(self: Emit, x: *ir.Value) Error!Wide {
        return .{ .s = x, .e = try self.ei(0) };
    }

    pub fn canonical(self: Emit, lanes: []const *ir.Value) Error!Wide {
        const split_s = try self.split(lanes[0]);
        return .{ .s = split_s.s, .e = try self.add(lanes[1], split_s.e) };
    }

    pub fn helper(self: Emit, which: Helper, lanes: []const *ir.Value) Error!Answer {
        std.debug.assert(lanes.len == which.operands().len);
        return switch (which) {
            .sum, .product, .quotient => .{ .pair = try self.binaryHelper(which, lanes) },
            .materialize => .{ .real = try self.materializeHelper(lanes) },
            else => self.whole(which, lanes),
        };
    }

    /// The helper without branches: correct for every operand, at the cost
    /// of the general path where `helper` would take a cheaper one. A target
    /// that runs both arms of a branch under masks, as lanes do, pays less for
    /// this than for `helper`'s fast path, its general path and the selection.
    pub fn whole(self: Emit, which: Helper, lanes: []const *ir.Value) Error!Answer {
        return switch (which) {
            .sum, .product, .maximum, .minimum, .quotient => binary: {
                const a = try self.canonical(lanes[0..2]);
                const b = try self.canonical(lanes[2..4]);
                break :binary .{ .pair = try switch (which) {
                    .sum => self.sum(a, b),
                    .product => self.product(a, b),
                    .maximum => self.ordered(a, b, b, a),
                    .minimum => self.ordered(a, b, a, b),
                    else => self.quotient(a, b),
                } };
            },
            .root => .{ .pair = try self.root(try self.canonical(lanes[0..2])) },
            .exponential => .{ .pair = try self.exponential(lanes[0]) },
            .materialize => .{ .real = try self.materialize(.{ .s = lanes[0], .e = lanes[1] }) },
            .logarithm => .{ .real = try self.logarithm(try self.canonical(lanes[0..2])) },
            .divide_linear => divide: {
                const divisor = try self.canonical(lanes[1..3]);
                break :divide .{ .real = try self.divideLinear(lanes[0], divisor) };
            },
        };
    }

    fn on(self: Emit, block: *ir.Block) Emit {
        var arm = self;
        arm.block = block;
        return arm;
    }

    fn normalField(self: Emit, field: *ir.Value) Error!*ir.Value {
        const from_one = try self.sub(field, try self.ei(1));
        return self.cmp(.ult, from_one, try self.ei(self.expMask() - 1));
    }

    fn canonicalNormal(self: Emit, lanes: []const *ir.Value, field: *ir.Value) Error!Wide {
        const word = try self.bitsOf(lanes[0]);
        const shift: u6 = @intCast(self.expShift());
        const kept = try self.binary(
            ArithDialect.AndOp,
            word,
            try self.bi(~(self.expMask() << shift)),
        );
        const rebiased = try self.binary(
            ArithDialect.OrOp,
            kept,
            try self.bi(self.expBias() << shift),
        );
        return .{
            .s = try self.realOf(rebiased),
            .e = try self.add(lanes[1], try self.sub(field, try self.ei(self.expBias()))),
        };
    }

    fn binaryHelper(self: Emit, which: Helper, lanes: []const *ir.Value) Error!Wide {
        const field_a = try self.fieldOf(lanes[0]);
        const field_b = try self.fieldOf(lanes[2]);
        const normal = try self.both(
            try self.normalField(field_a),
            try self.normalField(field_b),
        );
        const branch = ScfDialect.IfOp.create(
            self.ctx,
            loc,
            normal,
            &.{ self.real, self.exponent },
        ) catch return Error.OutOfMemory;
        self.block.addOperation(branch.op) catch return Error.OutOfMemory;

        const fast = self.on(branch.getThenBlock());
        const a = try fast.canonicalNormal(lanes[0..2], field_a);
        const b = try fast.canonicalNormal(lanes[2..4], field_b);
        const open = try switch (which) {
            .sum => fast.sumOpen(a, b),
            .product => fast.productOpen(a, b),
            else => fast.quotientOpen(a, b),
        };
        const finite = try fast.withinBound(open);
        try fast.yield(&.{ finite.s, finite.e });

        const full = self.on(branch.getElseBlock().?);
        const pair = (try full.whole(which, lanes)).pair;
        try full.yield(&.{ pair.s, pair.e });
        return .{ .s = branch.getResult(0).?, .e = branch.getResult(1).? };
    }

    fn yield(self: Emit, values: []const *ir.Value) Error!void {
        const yielded = ScfDialect.YieldOp.create(self.ctx, loc, values) catch
            return Error.OutOfMemory;
        self.block.addOperation(yielded.op) catch return Error.OutOfMemory;
    }

    fn materializeHelper(self: Emit, lanes: []const *ir.Value) Error!*ir.Value {
        const from_low = try self.add(lanes[1], try self.ei(-self.normalMin()));
        const normal = try self.cmp(.ult, from_low, try self.ei(self.normalMax() - self.normalMin() + 1));
        const branch = ScfDialect.IfOp.create(self.ctx, loc, normal, &.{self.real}) catch
            return Error.OutOfMemory;
        self.block.addOperation(branch.op) catch return Error.OutOfMemory;
        const fast = self.on(branch.getThenBlock());
        try fast.yield(&.{try fast.scale(lanes[0], lanes[1])});
        const full = self.on(branch.getElseBlock().?);
        try full.yield(&.{(try full.whole(.materialize, lanes)).real});
        return branch.getResult(0).?;
    }

    pub fn wordOf(self: Emit, e: *ir.Value) Error!*ir.Value {
        return self.convert(ArithDialect.CastOp, e, self.natural);
    }

    pub fn exponentOf(self: Emit, word: *ir.Value) Error!*ir.Value {
        return self.convert(ArithDialect.CastOp, word, self.exponent);
    }

    fn fieldOf(self: Emit, x: *ir.Value) Error!*ir.Value {
        const word = try self.bitsOf(x);
        const shifted = try self.binary(ArithDialect.UshrOp, word, try self.bi(self.expShift()));
        const masked = try self.binary(ArithDialect.AndOp, shifted, try self.bi(self.expMask()));
        return self.toExponent(masked);
    }

    pub fn materialize(self: Emit, w: Wide) Error!*ir.Value {
        const normal_min = self.normalMin();
        const normal_max = self.normalMax();
        const subnormal_min = self.subnormalMin();
        const normal = try self.both(
            try self.cmp(.sge, w.e, try self.ei(normal_min)),
            try self.cmp(.sle, w.e, try self.ei(normal_max)),
        );
        const low = try self.both(
            try self.cmp(.slt, w.e, try self.ei(normal_min)),
            try self.cmp(.sge, w.e, try self.ei(subnormal_min)),
        );
        const shifted = try self.add(w.e, try self.ei(-normal_min));
        const n = try self.select(normal, w.e, try self.select(low, shifted, try self.ei(0)));
        const exact = try self.scale(w.s, n);
        const low_source = try self.select(low, exact, try self.float(1));
        const low_result = try self.mul(low_source, try self.float(self.lowScale()));
        const rounded = try self.select(low, low_result, exact);
        const above = try self.cmp(.sgt, w.e, try self.ei(normal_max));
        const word = try self.bitsOf(w.s);
        const sign = try self.binary(ArithDialect.AndOp, word, try self.bi(self.signBit()));
        const huge_bits = try self.binary(ArithDialect.OrOp, sign, try self.bi(self.infBits()));
        const huge = try self.realOf(huge_bits);
        const tiny = try self.realOf(sign);
        const below = try self.cmp(.slt, w.e, try self.ei(subnormal_min));
        return self.select(above, huge, try self.select(below, tiny, rounded));
    }

    fn saturate(self: Emit, s: *ir.Value, e: *ir.Value) Error!Wide {
        const over = try self.cmp(.sge, e, try self.ei(exponent_bound));
        const under = try self.cmp(.sle, e, try self.ei(-exponent_bound));
        const clipped = try self.select(under, try self.float(0), s);
        return .{
            .s = try self.select(over, try self.float(std.math.inf(f64)), clipped),
            .e = try self.select(try self.either(over, under), try self.ei(0), e),
        };
    }

    fn withinBound(self: Emit, pair: Wide) Error!Wide {
        const from_low = try self.add(pair.e, try self.ei(exponent_bound - 1));
        const inside = try self.cmp(.ult, from_low, try self.ei(std.math.maxInt(i64)));
        const branch = ScfDialect.IfOp.create(
            self.ctx,
            loc,
            inside,
            &.{ self.real, self.exponent },
        ) catch return Error.OutOfMemory;
        self.block.addOperation(branch.op) catch return Error.OutOfMemory;
        try self.on(branch.getThenBlock()).yield(&.{ pair.s, pair.e });
        const past = self.on(branch.getElseBlock().?);
        const saturated = try past.saturate(pair.s, pair.e);
        try past.yield(&.{ saturated.s, saturated.e });
        return .{ .s = branch.getResult(0).?, .e = branch.getResult(1).? };
    }

    fn step(self: Emit, condition: *ir.Value) Error!*ir.Value {
        return self.select(condition, try self.ei(1), try self.ei(0));
    }

    pub fn sum(self: Emit, a: Wide, b: Wide) Error!Wide {
        const wide = try self.sumFinite(a, b);
        const a_regular = try self.regular(a.s);
        const both_regular = try self.both(a_regular, try self.regular(b.s));
        const plain = try self.add(a.s, b.s);
        const finite = try self.regular(plain);
        const kept = try self.select(finite, try self.select(a_regular, a.e, b.e), try self.ei(0));
        return .{
            .s = try self.select(both_regular, wide.s, plain),
            .e = try self.select(both_regular, wide.e, kept),
        };
    }

    fn sumFinite(self: Emit, a: Wide, b: Wide) Error!Wide {
        const open = try self.sumOpen(a, b);
        return self.saturate(open.s, open.e);
    }

    fn sumOpen(self: Emit, a: Wide, b: Wide) Error!Wide {
        const swap = try self.cmp(.slt, a.e, b.e);
        const a_word = try self.bitsOf(a.s);
        const b_word = try self.bitsOf(b.s);
        const big_e = try self.select(swap, b.e, a.e);
        const apart = try self.sub(big_e, try self.select(swap, a.e, b.e));
        const far = try self.cmp(.sgt, apart, try self.ei(self.sumFar()));
        const clamped_apart = try self.toBits(try self.select(far, try self.ei(0), apart));
        const moved = try self.binary(
            ArithDialect.ShlOp,
            clamped_apart,
            try self.bi(self.expShift()),
        );
        const aligned = try self.select(
            far,
            try self.bi(0),
            try self.sub(try self.select(swap, a_word, b_word), moved),
        );
        const total = try self.add(
            try self.realOf(try self.select(swap, b_word, a_word)),
            try self.realOf(aligned),
        );
        return self.carried(total, big_e);
    }

    fn bitsOf(self: Emit, s: *ir.Value) Error!*ir.Value {
        return self.convert(ArithDialect.BitcastOp, s, self.bits);
    }

    fn realOf(self: Emit, bits: *ir.Value) Error!*ir.Value {
        return self.convert(ArithDialect.BitcastOp, bits, self.real);
    }

    fn carried(self: Emit, total: *ir.Value, e: *ir.Value) Error!Wide {
        const bits = try self.bitsOf(total);
        const step_bit = try self.binary(
            ArithDialect.AndOp,
            try self.binary(ArithDialect.UshrOp, bits, try self.bi(self.carryBitLo())),
            try self.binary(
                ArithDialect.XorOp,
                try self.binary(ArithDialect.UshrOp, bits, try self.bi(self.carryBitHi())),
                try self.bi(1),
            ),
        );
        const taken = try self.binary(ArithDialect.ShlOp, step_bit, try self.bi(self.expShift()));
        const step_e = try self.toExponent(step_bit);
        return .{
            .s = try self.realOf(try self.sub(bits, taken)),
            .e = try self.add(e, step_e),
        };
    }

    pub fn product(self: Emit, a: Wide, b: Wide) Error!Wide {
        const wide = try self.productFinite(a, b);
        const both_regular = try self.both(try self.regular(a.s), try self.regular(b.s));
        return .{
            .s = try self.select(both_regular, wide.s, try self.mul(a.s, b.s)),
            .e = try self.select(both_regular, wide.e, try self.ei(0)),
        };
    }

    fn productFinite(self: Emit, a: Wide, b: Wide) Error!Wide {
        const open = try self.productOpen(a, b);
        return self.saturate(open.s, open.e);
    }

    fn productOpen(self: Emit, a: Wide, b: Wide) Error!Wide {
        return self.carried(try self.mul(a.s, b.s), try self.add(a.e, b.e));
    }

    fn ordered(self: Emit, running: Wide, entry: Wide, smaller: Wide, larger: Wide) Error!Wide {
        const plain = try self.cmp(.lt, smaller.s, larger.s);
        const by_pair = try self.either(
            try self.cmp(.slt, smaller.e, larger.e),
            try self.both(try self.cmp(.eq, smaller.e, larger.e), plain),
        );
        const regular_pair = try self.both(
            try self.regular(smaller.s),
            try self.regular(larger.s),
        );
        const keep = try self.either(
            try self.cmp(.ne, running.s, running.s),
            try self.select(regular_pair, by_pair, plain),
        );
        return .{
            .s = try self.select(keep, running.s, entry.s),
            .e = try self.select(keep, running.e, entry.e),
        };
    }

    pub fn quotient(self: Emit, a: Wide, b: Wide) Error!Wide {
        const wide = try self.quotientFinite(a, b);
        const both_regular = try self.both(try self.regular(a.s), try self.regular(b.s));
        return .{
            .s = try self.select(both_regular, wide.s, try self.div(a.s, b.s)),
            .e = try self.select(both_regular, wide.e, try self.ei(0)),
        };
    }

    fn quotientFinite(self: Emit, a: Wide, b: Wide) Error!Wide {
        const open = try self.quotientOpen(a, b);
        return self.saturate(open.s, open.e);
    }

    fn quotientOpen(self: Emit, a: Wide, b: Wide) Error!Wide {
        const plain = try self.div(a.s, b.s);
        const low = try self.cmp(.lt, plain, try self.float(1));
        const s = try self.select(low, try self.mul(plain, try self.float(2)), plain);
        return .{ .s = s, .e = try self.sub(try self.sub(a.e, b.e), try self.step(low)) };
    }

    pub fn divideLinear(self: Emit, a: *ir.Value, b: Wide) Error!*ir.Value {
        const numerator = try self.split(a);
        const plain = try self.div(numerator.s, b.s);
        const magnitude = try self.unary(ArithDialect.AbsOp, plain);
        const low = try self.cmp(.lt, magnitude, try self.float(1));
        const s = try self.select(low, try self.mul(plain, try self.float(2)), plain);
        const e = try self.sub(try self.sub(numerator.e, b.e), try self.step(low));
        const wide = try self.materialize(.{ .s = s, .e = e });
        const both_regular = try self.both(try self.regular(numerator.s), try self.regular(b.s));
        return self.select(both_regular, wide, try self.div(a, b.s));
    }

    pub fn root(self: Emit, a: Wide) Error!Wide {
        const odd_bit = try self.binary(ArithDialect.AndOp, a.e, try self.ei(1));
        const odd = try self.cmp(.eq, odd_bit, try self.ei(1));
        const doubled = try self.select(odd, try self.mul(a.s, try self.float(2)), a.s);
        const even = try self.sub(a.e, try self.step(odd));
        const taken = try self.unary(ArithDialect.SqrtOp, doubled);
        const half = try self.binary(ArithDialect.ShrOp, even, try self.ei(1));
        const kept = try self.regular(a.s);
        return .{
            .s = taken,
            .e = try self.select(kept, half, try self.ei(0)),
        };
    }

    pub fn logarithm(self: Emit, a: Wide) Error!*ir.Value {
        const finite = try self.regular(a.s);
        const normal = try self.both(finite, try self.both(
            try self.cmp(.sge, a.e, try self.ei(self.normalMin())),
            try self.cmp(.sle, a.e, try self.ei(self.normalMax())),
        ));
        const big = try self.cmp(.gt, a.s, try self.float(std.math.sqrt2));
        const reduced = try self.select(big, try self.mul(a.s, try self.float(0.5)), a.s);
        const exponent = try self.add(a.e, try self.step(big));
        const exact = try self.scale(a.s, try self.select(normal, a.e, try self.ei(0)));
        const argument = try self.select(normal, exact, try self.select(finite, reduced, a.s));
        const logged = try self.unary(ArithDialect.LogOp, argument);
        const k = if (self.isF32()) try self.i64ToF32(exponent) else try self.convert(ArithDialect.CastOp, exponent, self.real);
        const tail = try self.add(try self.mul(k, try self.float(self.ln2Lo())), logged);
        const corrected = try self.add(try self.mul(k, try self.float(self.ln2Hi())), tail);
        return self.select(normal, logged, try self.select(finite, corrected, logged));
    }

    pub fn exponential(self: Emit, x: *ir.Value) Error!Wide {
        const in_band = try self.both(
            try self.cmp(.ge, x, try self.float(self.expLow())),
            try self.cmp(.le, x, try self.float(self.expHigh())),
        );
        const magnitude = try self.unary(ArithDialect.AbsOp, x);
        const bounded = try self.select(
            try self.cmp(.le, magnitude, try self.float(exp_limit)),
            x,
            try self.float(0),
        );
        const scaled = try self.add(
            try self.mul(bounded, try self.float(std.math.log2e)),
            try self.float(0.5),
        );
        const k = try self.unary(ArithDialect.FloorOp, scaled);
        const r = if (self.isF32()) blk: {
            const k_hi = try self.mul(
                try self.unary(ArithDialect.FloorOp, try self.mul(k, try self.float(0x1p-12))),
                try self.float(0x1p12),
            );
            const k_lo = try self.sub(k, k_hi);
            const r0 = try self.sub(bounded, try self.mul(k_hi, try self.float(ln2_0_f32)));
            const r1 = try self.sub(r0, try self.mul(k_lo, try self.float(ln2_0_f32)));
            const r2 = try self.sub(r1, try self.mul(k_hi, try self.float(ln2_1_f32)));
            const r3 = try self.sub(r2, try self.mul(k_lo, try self.float(ln2_1_f32)));
            const r4 = try self.sub(r3, try self.mul(k, try self.float(ln2_2_f32)));
            const hi_clamped = try self.select(
                try self.cmp(.gt, r4, try self.float(0.5)),
                try self.float(0.5),
                r4,
            );
            break :blk try self.select(
                try self.cmp(.lt, hi_clamped, try self.float(-0.5)),
                try self.float(-0.5),
                hi_clamped,
            );
        } else blk: {
            const hi = try self.sub(bounded, try self.mul(k, try self.float(self.ln2Hi())));
            break :blk try self.sub(hi, try self.mul(k, try self.float(self.ln2Lo())));
        };
        const y = try self.unary(ArithDialect.ExpOp, try self.select(in_band, x, r));
        const parts = try self.split(y);
        const steps = if (self.isF32()) try self.f32ToI64(k) else try self.convert(ArithDialect.CastOp, k, self.exponent);
        const e = try self.select(in_band, parts.e, try self.add(parts.e, steps));
        const wide = try self.saturate(parts.s, e);
        const over = try self.cmp(.gt, x, try self.float(exp_limit));
        const under = try self.cmp(.lt, x, try self.float(-exp_limit));
        const number = try self.cmp(.eq, x, x);
        const clipped = try self.select(
            under,
            try self.float(0),
            try self.select(number, wide.s, x),
        );
        const outside = try self.either(
            try self.either(over, under),
            try self.select(number, try self.bit(false), try self.bit(true)),
        );
        return .{
            .s = try self.select(over, try self.float(std.math.inf(f64)), clipped),
            .e = try self.select(outside, try self.ei(0), wide.e),
        };
    }

    fn u64ToF32(self: Emit, word: *ir.Value) Error!*ir.Value {
        std.debug.assert(self.isF32());
        const hi32 = try self.convert(ArithDialect.CastOp, try self.binary(ArithDialect.UshrOp, word, try self.ui(32)), self.ubits);
        const lo32 = try self.convert(ArithDialect.CastOp, try self.binary(ArithDialect.AndOp, word, try self.ui(0xffffffff)), self.ubits);
        const hi_f = try self.convert(ArithDialect.CastOp, hi32, self.real);
        const lo_f = try self.convert(ArithDialect.CastOp, lo32, self.real);
        return self.add(try self.mul(hi_f, try self.float(0x1p32)), lo_f);
    }

    fn i64ToF32(self: Emit, value: *ir.Value) Error!*ir.Value {
        std.debug.assert(self.isF32());
        const neg = try self.cmp(.slt, value, try self.ei(0));
        const mag = try self.wordOf(try self.select(neg, try self.sub(try self.ei(0), value), value));
        const mag_f = try self.u64ToF32(mag);
        return self.select(neg, try self.unary(ArithDialect.NegOp, mag_f), mag_f);
    }

    fn f32ToI64(self: Emit, value: *ir.Value) Error!*ir.Value {
        std.debug.assert(self.isF32());
        const bits32 = try self.convert(ArithDialect.BitcastOp, value, self.ubits);
        const bits64 = try self.convert(ArithDialect.CastOp, bits32, self.natural);
        const neg = try self.cmp(.ne, try self.binary(ArithDialect.UshrOp, bits64, try self.ui(31)), try self.ui(0));
        const exp32 = try self.binary(ArithDialect.AndOp, try self.binary(ArithDialect.UshrOp, bits64, try self.ui(23)), try self.ui(0xff));
        const frac32 = try self.binary(ArithDialect.AndOp, bits64, try self.ui(0x7fffff));
        const mant64 = try self.binary(ArithDialect.OrOp, frac32, try self.ui(@as(u64, 1) << 23));
        const in_small = try self.both(try self.cmp(.uge, exp32, try self.ui(127)), try self.cmp(.ult, exp32, try self.ui(150)));
        const in_large = try self.both(try self.cmp(.uge, exp32, try self.ui(150)), try self.cmp(.ult, exp32, try self.ui(189)));
        const rshift = try self.binary(
            ArithDialect.AndOp,
            try self.select(in_small, try self.sub(try self.ui(150), exp32), try self.ui(0)),
            try self.ui(63),
        );
        const lshift = try self.binary(
            ArithDialect.AndOp,
            try self.select(in_large, try self.sub(exp32, try self.ui(150)), try self.ui(0)),
            try self.ui(63),
        );
        const small_mag = try self.binary(ArithDialect.UshrOp, mant64, rshift);
        const large_mag = try self.binary(ArithDialect.ShlOp, mant64, lshift);
        const mag64 = try self.select(in_small, small_mag, try self.select(in_large, large_mag, try self.ui(0)));
        const signed = try self.exponentOf(mag64);
        return self.select(neg, try self.sub(try self.ei(0), signed), signed);
    }

    pub fn splitF64BitsToWideF32(self: Emit, word: *ir.Value) Error!Wide {
        std.debug.assert(self.isF32());
        const sign_u64 = try self.binary(ArithDialect.AndOp, try self.binary(ArithDialect.UshrOp, word, try self.ui(63)), try self.ui(1));
        const sign32 = try self.binary(ArithDialect.ShlOp, try self.convert(ArithDialect.CastOp, sign_u64, self.ubits), try self.u32c(31));
        const exp64 = try self.binary(ArithDialect.AndOp, try self.binary(ArithDialect.UshrOp, word, try self.ui(52)), try self.ui(0x7ff));
        const frac64 = try self.binary(ArithDialect.AndOp, word, try self.ui((@as(u64, 1) << 52) - 1));

        const top23 = try self.binary(ArithDialect.UshrOp, frac64, try self.ui(29));
        const rem = try self.binary(ArithDialect.AndOp, frac64, try self.ui((@as(u64, 1) << 29) - 1));
        const half = try self.ui(@as(u64, 1) << 28);
        const odd = try self.cmp(.ne, try self.binary(ArithDialect.AndOp, top23, try self.ui(1)), try self.ui(0));
        const round_up = try self.either(
            try self.cmp(.ugt, rem, half),
            try self.both(try self.cmp(.eq, rem, half), odd),
        );
        const rounded = try self.add(top23, try self.select(round_up, try self.ui(1), try self.ui(0)));
        const carry = try self.binary(ArithDialect.UshrOp, rounded, try self.ui(23));
        const frac32 = try self.convert(ArithDialect.CastOp, try self.binary(ArithDialect.AndOp, rounded, try self.ui(0x7fffff)), self.ubits);
        const s_norm_bits = try self.binary(
            ArithDialect.OrOp,
            sign32,
            try self.binary(ArithDialect.OrOp, try self.u32c(127 << 23), frac32),
        );
        const s_norm = try self.convert(ArithDialect.BitcastOp, s_norm_bits, self.real);
        const e_norm = try self.add(
            try self.sub(try self.exponentOf(exp64), try self.ei(1023)),
            try self.exponentOf(carry),
        );

        const is_spec = try self.cmp(.eq, exp64, try self.ui(0x7ff));
        const is_nan = try self.cmp(.ne, frac64, try self.ui(0));
        const s_spec_bits = try self.select(
            is_nan,
            try self.u32c(0x7fc00000),
            try self.binary(ArithDialect.OrOp, sign32, try self.u32c(0x7f800000)),
        );
        const s_spec = try self.convert(ArithDialect.BitcastOp, s_spec_bits, self.real);

        const is_exp_zero = try self.cmp(.eq, exp64, try self.ui(0));
        const is_zero = try self.cmp(.eq, frac64, try self.ui(0));
        const frac_f32 = try self.u64ToF32(frac64);
        const frac_u32 = try self.convert(ArithDialect.BitcastOp, frac_f32, self.ubits);
        const signed_sub = try self.convert(ArithDialect.BitcastOp, try self.binary(ArithDialect.OrOp, sign32, frac_u32), self.real);
        const sub_wide = try self.split(signed_sub);
        const s_sub = try self.select(is_zero, try self.convert(ArithDialect.BitcastOp, sign32, self.real), sub_wide.s);
        const e_sub = try self.select(is_zero, try self.ei(0), try self.sub(sub_wide.e, try self.ei(1074)));

        return .{
            .s = try self.select(is_spec, s_spec, try self.select(is_exp_zero, s_sub, s_norm)),
            .e = try self.select(is_spec, try self.ei(0), try self.select(is_exp_zero, e_sub, e_norm)),
        };
    }

    pub fn materializeWideF32ToF64Bits(self: Emit, w: Wide) Error!*ir.Value {
        std.debug.assert(self.isF32());
        const c = try self.canonical(&.{ w.s, w.e });
        const bits32 = try self.convert(ArithDialect.BitcastOp, c.s, self.ubits);
        const bits64 = try self.convert(ArithDialect.CastOp, bits32, self.natural);
        const sign64 = try self.binary(
            ArithDialect.ShlOp,
            try self.binary(ArithDialect.AndOp, try self.binary(ArithDialect.UshrOp, bits64, try self.ui(31)), try self.ui(1)),
            try self.ui(63),
        );
        const exp32 = try self.binary(ArithDialect.AndOp, try self.binary(ArithDialect.UshrOp, bits64, try self.ui(23)), try self.ui(0xff));
        const frac32 = try self.binary(ArithDialect.AndOp, bits64, try self.ui(0x7fffff));
        const frac64 = try self.binary(ArithDialect.ShlOp, frac32, try self.ui(29));

        const inf64 = try self.binary(ArithDialect.OrOp, sign64, try self.ui(0x7ff0000000000000));
        const is_spec = try self.cmp(.eq, exp32, try self.ui(0xff));
        const is_nan = try self.cmp(.ne, frac32, try self.ui(0));
        const spec_word = try self.select(is_nan, try self.ui(0x7ff8000000000000), inf64);
        const is_zero = try self.both(
            try self.cmp(.eq, exp32, try self.ui(0)),
            try self.cmp(.eq, frac32, try self.ui(0)),
        );

        const over = try self.cmp(.sgt, c.e, try self.ei(1023));
        const in_norm = try self.both(
            try self.cmp(.sge, c.e, try self.ei(-1022)),
            try self.cmp(.sle, c.e, try self.ei(1023)),
        );
        const in_sub = try self.both(
            try self.cmp(.sge, c.e, try self.ei(-1074)),
            try self.cmp(.slt, c.e, try self.ei(-1022)),
        );
        const norm_exp = try self.wordOf(try self.add(try self.select(in_norm, c.e, try self.ei(0)), try self.ei(1023)));
        const norm_word = try self.binary(
            ArithDialect.OrOp,
            sign64,
            try self.binary(ArithDialect.OrOp, try self.binary(ArithDialect.ShlOp, norm_exp, try self.ui(52)), frac64),
        );

        const shift_e = try self.select(in_sub, try self.sub(try self.ei(-1022), c.e), try self.ei(1));
        const shift = try self.binary(ArithDialect.AndOp, try self.wordOf(shift_e), try self.ui(63));
        const full53 = try self.binary(ArithDialect.OrOp, try self.ui(@as(u64, 1) << 52), frac64);
        const shifted = try self.binary(ArithDialect.UshrOp, full53, shift);
        const one = try self.ui(1);
        const shift_m1 = try self.binary(ArithDialect.AndOp, try self.sub(shift, one), try self.ui(63));
        const mask = try self.sub(try self.binary(ArithDialect.ShlOp, one, shift), one);
        const half = try self.binary(ArithDialect.ShlOp, one, shift_m1);
        const rem = try self.binary(ArithDialect.AndOp, full53, mask);
        const odd = try self.cmp(.ne, try self.binary(ArithDialect.AndOp, shifted, one), try self.ui(0));
        const round_up = try self.either(
            try self.cmp(.ugt, rem, half),
            try self.both(try self.cmp(.eq, rem, half), odd),
        );
        const sub_mant = try self.add(shifted, try self.select(round_up, one, try self.ui(0)));
        const sub_word = try self.binary(ArithDialect.OrOp, sign64, sub_mant);

        const reg_word = try self.select(
            over,
            inf64,
            try self.select(in_norm, norm_word, try self.select(in_sub, sub_word, sign64)),
        );
        return self.select(is_spec, spec_word, try self.select(is_zero, sign64, reg_word));
    }

    pub fn f64BitsToF32(self: Emit, word: *ir.Value) Error!*ir.Value {
        std.debug.assert(self.isF32());
        const sign_u64 = try self.binary(ArithDialect.AndOp, try self.binary(ArithDialect.UshrOp, word, try self.ui(63)), try self.ui(1));
        const sign32 = try self.binary(ArithDialect.ShlOp, try self.convert(ArithDialect.CastOp, sign_u64, self.ubits), try self.u32c(31));
        const exp64 = try self.binary(ArithDialect.AndOp, try self.binary(ArithDialect.UshrOp, word, try self.ui(52)), try self.ui(0x7ff));
        const frac64 = try self.binary(ArithDialect.AndOp, word, try self.ui((@as(u64, 1) << 52) - 1));

        const is_spec = try self.cmp(.eq, exp64, try self.ui(0x7ff));
        const is_nan = try self.cmp(.ne, frac64, try self.ui(0));
        const inf32 = try self.binary(ArithDialect.OrOp, sign32, try self.u32c(0x7f800000));
        const spec_bits = try self.select(is_nan, try self.u32c(0x7fc00000), inf32);

        const is_over = try self.both(try self.cmp(.ugt, exp64, try self.ui(1150)), try self.cmp(.ult, exp64, try self.ui(0x7ff)));
        const in_norm = try self.both(try self.cmp(.uge, exp64, try self.ui(897)), try self.cmp(.ule, exp64, try self.ui(1150)));
        const in_sub = try self.both(try self.cmp(.uge, exp64, try self.ui(872)), try self.cmp(.ule, exp64, try self.ui(896)));

        const one = try self.ui(1);
        const top23 = try self.binary(ArithDialect.UshrOp, frac64, try self.ui(29));
        const rem_n = try self.binary(ArithDialect.AndOp, frac64, try self.ui((@as(u64, 1) << 29) - 1));
        const half_n = try self.ui(@as(u64, 1) << 28);
        const odd_n = try self.cmp(.ne, try self.binary(ArithDialect.AndOp, top23, one), try self.ui(0));
        const ru_n = try self.either(try self.cmp(.ugt, rem_n, half_n), try self.both(try self.cmp(.eq, rem_n, half_n), odd_n));
        const exp_norm = try self.select(in_norm, try self.sub(exp64, try self.ui(896)), one);
        const pre_n = try self.binary(ArithDialect.OrOp, try self.binary(ArithDialect.ShlOp, exp_norm, try self.ui(23)), top23);
        const norm_bits = try self.binary(
            ArithDialect.OrOp,
            sign32,
            try self.convert(ArithDialect.CastOp, try self.add(pre_n, try self.select(ru_n, one, try self.ui(0))), self.ubits),
        );

        const shift_raw = try self.select(in_sub, try self.sub(try self.ui(926), exp64), try self.ui(30));
        const shift = try self.binary(ArithDialect.AndOp, shift_raw, try self.ui(63));
        const shift_m1 = try self.binary(ArithDialect.AndOp, try self.sub(shift, one), try self.ui(63));
        const full53 = try self.binary(ArithDialect.OrOp, try self.ui(@as(u64, 1) << 52), frac64);
        const shifted = try self.binary(ArithDialect.UshrOp, full53, shift);
        const mask_s = try self.sub(try self.binary(ArithDialect.ShlOp, one, shift), one);
        const half_s = try self.binary(ArithDialect.ShlOp, one, shift_m1);
        const rem_s = try self.binary(ArithDialect.AndOp, full53, mask_s);
        const odd_s = try self.cmp(.ne, try self.binary(ArithDialect.AndOp, shifted, one), try self.ui(0));
        const ru_s = try self.either(try self.cmp(.ugt, rem_s, half_s), try self.both(try self.cmp(.eq, rem_s, half_s), odd_s));
        const sub_bits = try self.binary(
            ArithDialect.OrOp,
            sign32,
            try self.convert(ArithDialect.CastOp, try self.add(shifted, try self.select(ru_s, one, try self.ui(0))), self.ubits),
        );

        const bits = try self.select(
            is_spec,
            spec_bits,
            try self.select(is_over, inf32, try self.select(in_norm, norm_bits, try self.select(in_sub, sub_bits, sign32))),
        );
        return self.convert(ArithDialect.BitcastOp, bits, self.real);
    }

    pub fn f32ToF64Bits(self: Emit, x: *ir.Value) Error!*ir.Value {
        std.debug.assert(self.isF32());
        const bits32 = try self.convert(ArithDialect.BitcastOp, x, self.ubits);
        const bits64 = try self.convert(ArithDialect.CastOp, bits32, self.natural);
        const sign64 = try self.binary(
            ArithDialect.ShlOp,
            try self.binary(ArithDialect.AndOp, try self.binary(ArithDialect.UshrOp, bits64, try self.ui(31)), try self.ui(1)),
            try self.ui(63),
        );
        const exp32 = try self.binary(ArithDialect.AndOp, try self.binary(ArithDialect.UshrOp, bits64, try self.ui(23)), try self.ui(0xff));
        const frac32 = try self.binary(ArithDialect.AndOp, bits64, try self.ui(0x7fffff));
        const frac64 = try self.binary(ArithDialect.ShlOp, frac32, try self.ui(29));

        const is_spec = try self.cmp(.eq, exp32, try self.ui(0xff));
        const is_nan = try self.cmp(.ne, frac32, try self.ui(0));
        const spec_word = try self.select(
            is_nan,
            try self.binary(ArithDialect.OrOp, try self.binary(ArithDialect.OrOp, sign64, try self.ui(0x7ff8000000000000)), frac64),
            try self.binary(ArithDialect.OrOp, sign64, try self.ui(0x7ff0000000000000)),
        );
        const is_exp_zero = try self.cmp(.eq, exp32, try self.ui(0));
        const is_zero = try self.both(is_exp_zero, try self.cmp(.eq, frac32, try self.ui(0)));
        const is_sub = try self.both(is_exp_zero, try self.cmp(.ne, frac32, try self.ui(0)));

        const norm_word = try self.binary(
            ArithDialect.OrOp,
            sign64,
            try self.binary(
                ArithDialect.OrOp,
                try self.binary(ArithDialect.ShlOp, try self.add(exp32, try self.ui(896)), try self.ui(52)),
                frac64,
            ),
        );

        const frac32_u32 = try self.binary(ArithDialect.AndOp, bits32, try self.u32c(0x7fffff));
        const sub_mant_u32 = try self.select(is_sub, frac32_u32, try self.u32c(1));
        const sub_f = try self.convert(ArithDialect.CastOp, sub_mant_u32, self.real);
        const s_bits64 = try self.convert(ArithDialect.CastOp, try self.convert(ArithDialect.BitcastOp, sub_f, self.ubits), self.natural);
        const s_exp32 = try self.binary(ArithDialect.AndOp, try self.binary(ArithDialect.UshrOp, s_bits64, try self.ui(23)), try self.ui(0xff));
        const s_frac64 = try self.binary(ArithDialect.ShlOp, try self.binary(ArithDialect.AndOp, s_bits64, try self.ui(0x7fffff)), try self.ui(29));
        const sub_word = try self.binary(
            ArithDialect.OrOp,
            sign64,
            try self.binary(
                ArithDialect.OrOp,
                try self.binary(ArithDialect.ShlOp, try self.add(s_exp32, try self.ui(747)), try self.ui(52)),
                s_frac64,
            ),
        );

        return self.select(is_spec, spec_word, try self.select(is_zero, sign64, try self.select(is_sub, sub_word, norm_word)));
    }
};
