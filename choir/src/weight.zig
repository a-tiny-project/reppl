//! Weights held wide: a value of type `nnreal` or `positive` is two lanes, a
//! significand `s` (f64) and a binary exponent `e` (i64), for `s · 2^e`.
//!
//! A product of likelihoods leaves the f64 range long before it stops being a
//! meaningful number: a thousand factors of 10⁻¹ already underflow. The pair
//! keeps f64's 53-bit precision and its order and equality, and moves the
//! exponent range out to ±2⁶². Where today's f64 arithmetic stays normal, each
//! rule here rounds its significand once, exactly where the f64 operation
//! rounds, so it answers today's bits.
//!
//! - **Canonical form.** A finite nonzero weight has `|s|` in [1, 2) and
//!   −2⁶² < e < 2⁶². Zero is (±0, 0), keeping the sign today's f64 would
//!   carry. +∞ is (+∞, 0) and NaN is (NaN, 0): these are numerical failure
//!   states inherited from f64 arithmetic, not values of the types. Every
//!   special significand has exponent zero, so `materialize` passes it
//!   through unchanged.
//! - **Saturation.** An exponent at or above 2⁶² saturates to (+∞, 0), and
//!   one at or below −2⁶² to (+0, 0): the representation's own overflow at
//!   2^(2⁶²) and underflow at 2^(−2⁶²). The strict bound keeps every sum and
//!   difference of two exponents inside i64, so exponent arithmetic is plain
//!   i64 operations and selects, with no overflow-reporting operation.
//! - **Linear form.** A pair may also be (x, 0) with `x` any f64: a word read
//!   from memory, not yet split. Every rule splits its operands with
//!   `canonical` first, which leaves a canonical pair as it is, and
//!   `materialize` answers `x` for (x, 0) whatever `x` is. So a weight that
//!   is only copied from one word to another costs no split and no join.
//! - **Where weights are wide.** A weight is wide while it is a lane: an SSA
//!   value, a pack, a case or loop result, a closure capture. A word in
//!   memory (a tensor, a list, the workspace, the caller's `in` and `out`)
//!   holds today's linear f64. A word becomes a lane in linear form, and a
//!   lane becomes a word through `materialize`, so a weight that crosses
//!   memory keeps today's range there.
//! - **Dead paths.** Every rule computes its outcomes and selects among them.
//!   Shift amounts are constants or clamped, the one f64-to-i64 cast reads a
//!   value selected into range first, and `log` and `sqrt` keep today's
//!   domain guard, so a rule run on an exhausted loop's zero lanes never
//!   traps.
//!
//! `rule` is the one dispatch: an exhaustive switch over the carried
//! mnemonics that reads each operand's and the result's type. A weight-typed
//! operation it does not cover is refused as `WeightRuleMissing`, never read
//! as linear.

const std = @import("std");
const choir = @import("choir");

const signature = @import("signature.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;

pub const Error = signature.Error || error{
    /// An operation reads or answers a weight at types this file has no
    /// rule for.
    WeightRuleMissing,
    OutOfMemory,
};

/// Whether weights are wide, or linear as before. Only the wide↔linear twin
/// converts with `linear`.
pub const Mode = enum { wide, linear };

/// The exponent past which a weight saturates, in either direction.
pub const exponent_bound: i64 = 1 << 62;

/// The kind of one lane a converted value holds.
pub const Lane = enum(u8) {
    boolean,
    natural,
    real,
    /// A wide weight's binary exponent. It follows its significand's lane.
    exponent,

    pub fn of(kind: signature.Kind) Lane {
        return switch (kind) {
            .boolean => .boolean,
            .natural => .natural,
            .real => .real,
        };
    }
};

/// Whether a leaf type key is a weight, held wide in `mode`.
pub fn weighted(key: []const u8, mode: Mode) bool {
    if (mode == .linear) return false;
    return std.mem.eql(u8, key, "nnreal") or std.mem.eql(u8, key, "positive");
}

/// The lanes a value of a type that holds no tensor and no list takes:
/// `signature.flatOf`'s, with an exponent lane after each weight's.
pub const Flat = struct {
    lanes: [signature.max_components]Lane = undefined,
    len: usize = 0,

    pub fn slice(self: *const Flat) []const Lane {
        return self.lanes[0..self.len];
    }

    /// Whether lane `at` is a weight's significand.
    pub fn wide(self: *const Flat, at: usize) bool {
        return at + 1 < self.len and self.lanes[at + 1] == .exponent;
    }

    /// A real lane comes only from a `real`, `interval`, `nnreal` or
    /// `positive` leaf, and the leaves of a type with no tensor or list hold
    /// their lanes in the order their names appear in its key. So the
    /// ABI's kinds and the key's real leaf names, read in step, give the
    /// wide lanes.
    pub fn of(key: []const u8, mode: Mode) Error!Flat {
        const linear = try signature.flatOf(key);
        var result = Flat{};
        var names = std.mem.tokenizeAny(u8, key, "(),");
        for (linear.slice()) |kind| {
            const held = kind == .real and held: {
                const name = for (0..signature.max_type_nodes) |_| {
                    const name = names.next() orelse return Error.MalformedModule;
                    if (real(name)) break name;
                } else return Error.MalformedModule;
                break :held weighted(name, mode);
            };
            const lanes = 1 + @as(usize, @intFromBool(held));
            if (result.len + lanes > result.lanes.len) {
                return signature.refuse(Error.ValueLanesExceeded, 0, result.len + lanes);
            }
            result.lanes[result.len] = Lane.of(kind);
            if (held) result.lanes[result.len + 1] = .exponent;
            result.len += lanes;
        }
        return result;
    }

    fn real(name: []const u8) bool {
        const names = [_][]const u8{ "real", "interval", "nnreal", "positive" };
        for (names) |candidate| if (std.mem.eql(u8, name, candidate)) return true;
        return false;
    }
};

/// The mnemonics the conversion carries, without their `church.` prefix.
/// The conversion's inventory is read from this enum.
pub const Mnemonic = enum {
    uniform,
    categorical,
    interval,
    interval_lt,
    interval_to_real,
    interval_to_nnreal,
    bool,
    nat,
    nat_to_real,
    nat_add,
    nat_sub,
    nat_lt,
    nat_floor,
    atom,
    atom_eq,
    real,
    nnreal,
    positive,
    select,
    unit,
    pair,
    first,
    second,
    inl,
    inr,
    value_case,
    case,
    lam,
    app,
    real_add,
    real_mul,
    real_sub,
    real_div,
    real_neg,
    real_exp,
    real_log,
    real_log1p,
    real_sin,
    real_cos,
    real_sqrt,
    real_pi,
    real_lt,
    nnreal_add,
    nnreal_mul,
    to_nnreal,
    nnreal_to_real,
    positive_to_real,
    positive_to_nnreal,
    to_positive,
    ret,
    loop,
    yield,
    tabulate,
    vmap,
    tensor_index,
    index_add,
    index_sub,
    index_eq,
    index,
    tensor,
    reduce_sum,
    reduce_prod,
    reduce_max,
    reduce_min,

    pub const prefix = "church.";

    /// The mnemonic an operation name spells, or null for one not carried.
    pub fn parse(name: []const u8) ?Mnemonic {
        if (!std.mem.startsWith(u8, name, prefix)) return null;
        return std.meta.stringToEnum(Mnemonic, name[prefix.len..]);
    }
};

/// What the conversion does with one operation.
pub const Rule = enum {
    /// Today's code: no operand and no result is a weight.
    linear,
    /// Lanes move by their types' `Flat`, and words by the memory walk.
    structural,
    /// A weight literal: the exact split of the writer's double.
    literal,
    /// π at a positive result.
    pi,
    /// `interval_to_nnreal`: the exact split of a linear value.
    widen,
    /// `to_nnreal`: today's ordered clamp, then the exact split.
    clamp,
    /// `nnreal_to_real` and `positive_to_real`: `materialize`.
    narrow,
    /// `positive_to_nnreal`.
    identity,
    /// `to_positive`: today's ordered guard, whose payload lane widens in
    /// linear form, the zero of an `inl` to the zero pair.
    guard,
    add,
    mul,
    div,
    /// `realDivPositive`: a linear numerator over a wide divisor.
    divide_linear,
    sqrt,
    log,
    exp,
    /// A reduction over a tensor of weights: today's linear tree over the
    /// tensor's words, then the exact split of its answer.
    reduce,
};

/// Which operands, by bit, and whether the result, are weights.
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

    /// `.linear` when nothing is a weight, else the rule whose typing this is.
    fn choose(self: Typing, comptime rules: anytype) Error!Rule {
        if (self.linear()) return .linear;
        inline for (rules) |candidate| {
            if (self.operands == candidate[0] and self.result == candidate[1]) return candidate[2];
        }
        return Error.WeightRuleMissing;
    }
};

/// The rule for `op`, read from its mnemonic, its operands' types, and its
/// result's type. A mnemonic added to `Mnemonic` fails to compile here until
/// it is classified.
pub fn rule(mnemonic: Mnemonic, op: *ir.Operation, mode: Mode) Error!Rule {
    const typing = try Typing.of(op, mode);
    return switch (mnemonic) {
        .select, .unit, .pair, .first, .second, .inl, .inr, .value_case, .case => .structural,
        .lam, .app, .ret, .loop, .yield, .tabulate, .vmap, .tensor_index, .index => .structural,
        // A categorical's weights are a tensor, whose words are linear.
        .categorical, .tensor => .structural,
        .uniform, .interval, .interval_lt, .interval_to_real, .bool, .nat, .nat_to_real => typing.choose(.{}),
        .atom, .atom_eq, .real, .real_sub, .real_neg, .real_lt => typing.choose(.{}),
        .index_add, .index_sub, .index_eq => typing.choose(.{}),
        .nat_add, .nat_sub, .nat_lt, .nat_floor, .real_log1p => typing.choose(.{}),
        .real_sin, .real_cos => typing.choose(.{}),
        .nnreal, .positive => typing.choose(.{.{ 0, true, .literal }}),
        .real_pi => typing.choose(.{.{ 0, true, .pi }}),
        .real_add, .nnreal_add => typing.choose(.{.{ 0b11, true, .add }}),
        .real_mul, .nnreal_mul => typing.choose(.{.{ 0b11, true, .mul }}),
        .real_div => typing.choose(.{ .{ 0b11, true, .div }, .{ 0b10, false, .divide_linear } }),
        .real_sqrt => typing.choose(.{.{ 0b1, true, .sqrt }}),
        .real_log => typing.choose(.{.{ 0b1, false, .log }}),
        .real_exp => typing.choose(.{.{ 0, true, .exp }}),
        .to_nnreal => typing.choose(.{.{ 0, true, .clamp }}),
        .interval_to_nnreal => typing.choose(.{.{ 0, true, .widen }}),
        .nnreal_to_real, .positive_to_real => typing.choose(.{.{ 0b1, false, .narrow }}),
        .positive_to_nnreal => typing.choose(.{.{ 0b1, true, .identity }}),
        // Its result is a sum, whose `positive` leaf the typing does not read.
        .to_positive => if (weighted("positive", mode)) .guard else .linear,
        .reduce_sum, .reduce_prod, .reduce_max, .reduce_min => typing.choose(.{.{ 0, true, .reduce }}),
    };
}

/// A weight known when the conversion runs.
pub const Constant = struct {
    s: f64,
    e: i64,

    /// The exact split of `x`.
    pub fn split(x: f64) Constant {
        if (x == 0 or !std.math.isFinite(x)) return .{ .s = x, .e = 0 };
        const parts = std.math.frexp(x);
        return .{ .s = 2 * parts.significand, .e = parts.exponent - 1 };
    }
};

/// A wide weight's two lanes.
pub const Wide = struct { s: *ir.Value, e: *ir.Value };

/// Bits of an f64's exponent field and its bias.
const exponent_shift: i64 = 52;
const exponent_mask: i64 = 0x7ff;
const exponent_bias: i64 = 1023;

/// ln 2 split so that `k · ln2_hi` is exact for |k| < 2²⁰ (fdlibm's split).
const ln2_hi: f64 = 6.93147180369123816490e-01;
const ln2_lo: f64 = 1.90821492927058770002e-10;

/// The band that holds every argument at which today's `exp` is normal:
/// the doubles nearest ln 2⁻¹⁰²² and ln(DBL_MAX). One ulp past either end,
/// `exp` moves its answer by about 10⁻¹³ relative, far more than a faithful
/// `exp` errs, so it is subnormal below the band and ∞ above it. Inside the
/// band the answer is today's, split exactly, even where it is subnormal or
/// ∞ at an end.
pub const exp_low: f64 = -708.3964185322641;
pub const exp_high: f64 = 709.782712893384;

/// Past this magnitude `expPositive` saturates: 3.19e18 · log₂ e is just
/// under 2⁶², so every reduced `k` is a representable exponent.
const exp_limit: f64 = 3.19e18;

/// IR for the wide rules, appended to one block, one operation per call.
/// The rules held out of line: one function per rule a module uses, so the
/// function that applies a rule pays one call where the rule's operations
/// would be, and no rule grows it past a target's operation bound.
pub const Helper = enum {
    sum,
    product,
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

    /// Whether it answers a pair: it returns the significand and writes the
    /// exponent to the workspace word it is given first, since a call
    /// returns one value on every target. Otherwise it returns one f64.
    pub fn answersPair(self: Helper) bool {
        return switch (self) {
            .materialize, .logarithm, .divide_linear => false,
            .sum, .product, .quotient, .root, .exponential => true,
        };
    }

    /// Its operand lanes after that buffer, each pair as its two lanes.
    pub fn operands(self: Helper) []const Lane {
        return switch (self) {
            .sum, .product, .quotient => &.{ .real, .exponent, .real, .exponent },
            .root, .materialize, .logarithm => &.{ .real, .exponent },
            .exponential => &.{.real},
            .divide_linear => &.{ .real, .real, .exponent },
        };
    }
};

pub const Answer = union(enum) { pair: Wide, real: *ir.Value };

pub const Emit = struct {
    ctx: *ir.Context,
    block: *ir.Block,
    real: ir.Type,
    natural: ir.Type,
    exponent: ir.Type,
    boolean: ir.Type,

    pub fn init(ctx: *ir.Context, block: *ir.Block) Error!Emit {
        return .{
            .ctx = ctx,
            .block = block,
            .real = ArithDialect.getScalarType(ctx, .f64) catch return Error.OutOfMemory,
            .natural = ArithDialect.getScalarType(ctx, .u64) catch return Error.OutOfMemory,
            .exponent = ArithDialect.getScalarType(ctx, .i64) catch return Error.OutOfMemory,
            .boolean = ArithDialect.getScalarType(ctx, .bool) catch return Error.OutOfMemory,
        };
    }

    const loc = ir.Location.getUnknown();

    fn put(self: Emit, created: anytype) Error!*ir.Value {
        const made = created catch return Error.OutOfMemory;
        self.block.addOperation(made.op) catch return Error.OutOfMemory;
        return made.op.getResult(0).?;
    }

    pub fn float(self: Emit, value: f64) Error!*ir.Value {
        return self.put(ArithDialect.ConstantOp.createFloat(self.ctx, loc, self.real, value));
    }

    pub fn int(self: Emit, typ: ir.Type, value: i64) Error!*ir.Value {
        return self.put(ArithDialect.ConstantOp.createInt(self.ctx, loc, typ, value));
    }

    fn ei(self: Emit, value: i64) Error!*ir.Value {
        return self.int(self.exponent, value);
    }

    fn add(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.AddOp.create(self.ctx, loc, a, b));
    }

    fn sub(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.SubOp.create(self.ctx, loc, a, b));
    }

    fn mul(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.MulOp.create(self.ctx, loc, a, b));
    }

    fn div(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.DivOp.create(self.ctx, loc, a, b));
    }

    fn cmp(self: Emit, predicate: anytype, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.CmpOp.create(self.ctx, loc, predicate, a, b));
    }

    pub fn select(self: Emit, condition: *ir.Value, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(ArithDialect.SelectOp.create(self.ctx, loc, condition, a, b));
    }

    fn bit(self: Emit, value: bool) Error!*ir.Value {
        return self.put(ArithDialect.ConstantOp.createBool(self.ctx, loc, value));
    }

    fn both(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.select(a, b, try self.bit(false));
    }

    fn either(self: Emit, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.select(a, try self.bit(true), b);
    }

    fn unary(self: Emit, comptime Op: type, value: *ir.Value) Error!*ir.Value {
        return self.put(Op.create(self.ctx, loc, value));
    }

    fn binary(self: Emit, comptime Op: type, a: *ir.Value, b: *ir.Value) Error!*ir.Value {
        return self.put(Op.create(self.ctx, loc, a, b));
    }

    fn convert(self: Emit, comptime Op: type, value: *ir.Value, typ: ir.Type) Error!*ir.Value {
        return self.put(Op.create(self.ctx, loc, value, typ));
    }

    /// Whether `s` is a finite nonzero significand: neither zero, ±∞ nor NaN.
    fn regular(self: Emit, s: *ir.Value) Error!*ir.Value {
        const magnitude = try self.unary(ArithDialect.AbsOp, s);
        const above = try self.cmp(.lt, try self.float(0), magnitude);
        return self.both(above, try self.cmp(.lt, magnitude, try self.float(std.math.inf(f64))));
    }

    /// `s · 2^n` by adding `n` to the exponent field, exact while the field
    /// stays in [1, 2046].
    fn scale(self: Emit, s: *ir.Value, n: *ir.Value) Error!*ir.Value {
        const word = try self.convert(ArithDialect.BitcastOp, s, self.exponent);
        const moved = try self.binary(ArithDialect.ShlOp, n, try self.ei(exponent_shift));
        return self.convert(ArithDialect.BitcastOp, try self.add(word, moved), self.real);
    }

    pub fn constant(self: Emit, value: Constant) Error!Wide {
        return .{ .s = try self.float(value.s), .e = try self.ei(value.e) };
    }

    /// The exact split of a linear f64: subnormals through an exact multiply
    /// by 2⁶⁴, and zero, ±∞ and NaN as themselves with exponent zero.
    pub fn split(self: Emit, x: *ir.Value) Error!Wide {
        const scaled = try self.mul(x, try self.float(0x1p64));
        const field = try self.fieldOf(x);
        const subnormal = try self.cmp(.eq, field, try self.ei(0));
        const source = try self.select(subnormal, scaled, x);
        const biased = try self.select(subnormal, try self.fieldOf(scaled), field);
        const bias = try self.select(subnormal, try self.ei(exponent_bias + 64), try self.ei(exponent_bias));
        const word = try self.convert(ArithDialect.BitcastOp, source, self.exponent);
        const kept = try self.binary(ArithDialect.AndOp, word, try self.ei(~(exponent_mask << exponent_shift)));
        const rebiased = try self.binary(ArithDialect.OrOp, kept, try self.ei(exponent_bias << exponent_shift));
        const s = try self.convert(ArithDialect.BitcastOp, rebiased, self.real);
        const special = try self.either(
            try self.cmp(.eq, x, try self.float(0)),
            try self.cmp(.eq, field, try self.ei(exponent_mask)),
        );
        return .{
            .s = try self.select(special, x, s),
            .e = try self.select(special, try self.ei(0), try self.sub(biased, bias)),
        };
    }

    /// `x` in linear form, (x, 0).
    pub fn linear(self: Emit, x: *ir.Value) Error!Wide {
        return .{ .s = x, .e = try self.ei(0) };
    }

    /// A pair in canonical form: a linear-form (x, 0) split exactly, and a
    /// canonical pair unchanged, since its significand splits to (s, 0).
    fn canonical(self: Emit, lanes: []const *ir.Value) Error!Wide {
        const split_s = try self.split(lanes[0]);
        return .{ .s = split_s.s, .e = try self.add(lanes[1], split_s.e) };
    }

    /// The body of `which` over its operand lanes, each pair taken to
    /// canonical form first.
    pub fn helper(self: Emit, which: Helper, lanes: []const *ir.Value) Error!Answer {
        std.debug.assert(lanes.len == which.operands().len);
        return switch (which) {
            .sum, .product, .quotient => binary: {
                const a = try self.canonical(lanes[0..2]);
                const b = try self.canonical(lanes[2..4]);
                break :binary .{ .pair = try switch (which) {
                    .sum => self.sum(a, b),
                    .product => self.product(a, b),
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

    /// An exponent lane as the word memory holds, and back.
    pub fn wordOf(self: Emit, e: *ir.Value) Error!*ir.Value {
        return self.convert(ArithDialect.BitcastOp, e, self.natural);
    }

    pub fn exponentOf(self: Emit, word: *ir.Value) Error!*ir.Value {
        return self.convert(ArithDialect.BitcastOp, word, self.exponent);
    }

    fn fieldOf(self: Emit, x: *ir.Value) Error!*ir.Value {
        const word = try self.convert(ArithDialect.BitcastOp, x, self.exponent);
        const shifted = try self.binary(ArithDialect.UshrOp, word, try self.ei(exponent_shift));
        return self.binary(ArithDialect.AndOp, shifted, try self.ei(exponent_mask));
    }

    /// `s · 2^e` as one f64, rounded once, subnormals included. `s` is a
    /// canonical significand, or any f64 with `e` zero, which it answers
    /// unchanged.
    pub fn materialize(self: Emit, w: Wide) Error!*ir.Value {
        const normal = try self.both(
            try self.cmp(.sge, w.e, try self.ei(-1022)),
            try self.cmp(.sle, w.e, try self.ei(1023)),
        );
        const low = try self.both(
            try self.cmp(.slt, w.e, try self.ei(-1022)),
            try self.cmp(.sge, w.e, try self.ei(-2044)),
        );
        const shifted = try self.add(w.e, try self.ei(1022));
        const n = try self.select(normal, w.e, try self.select(low, shifted, try self.ei(0)));
        const exact = try self.scale(w.s, n);
        const rounded = try self.select(low, try self.mul(exact, try self.float(0x1p-1022)), exact);
        const above = try self.cmp(.sgt, w.e, try self.ei(1023));
        const huge = try self.mul(w.s, try self.float(std.math.inf(f64)));
        const tiny = try self.mul(w.s, try self.float(0));
        const below = try self.cmp(.slt, w.e, try self.ei(-2044));
        return self.select(above, huge, try self.select(below, tiny, rounded));
    }

    /// Saturate a finite significand and an exponent that may have left the
    /// bound.
    fn saturate(self: Emit, s: *ir.Value, e: *ir.Value) Error!Wide {
        const over = try self.cmp(.sge, e, try self.ei(exponent_bound));
        const under = try self.cmp(.sle, e, try self.ei(-exponent_bound));
        const clipped = try self.select(under, try self.float(0), s);
        return .{
            .s = try self.select(over, try self.float(std.math.inf(f64)), clipped),
            .e = try self.select(try self.either(over, under), try self.ei(0), e),
        };
    }

    /// One `1` or `0` exponent step chosen by `condition`.
    fn step(self: Emit, condition: *ir.Value) Error!*ir.Value {
        return self.select(condition, try self.ei(1), try self.ei(0));
    }

    /// The sum: the smaller significand scaled exactly to the larger's
    /// exponent and added once, or the larger alone when they are more than
    /// 60 binades apart, so below half its ulp. Zero is the identity; an
    /// infinite or NaN operand answers the significands' f64 sum.
    pub fn sum(self: Emit, a: Wide, b: Wide) Error!Wide {
        const swap = try self.cmp(.slt, a.e, b.e);
        const big = Wide{ .s = try self.select(swap, b.s, a.s), .e = try self.select(swap, b.e, a.e) };
        const small = try self.select(swap, a.s, b.s);
        const apart = try self.sub(big.e, try self.select(swap, a.e, b.e));
        const far = try self.cmp(.sgt, apart, try self.ei(60));
        const shift = try self.sub(try self.ei(0), try self.select(far, try self.ei(0), apart));
        const aligned = try self.select(far, try self.float(0), try self.scale(small, shift));
        const total = try self.add(big.s, aligned);
        const carry = try self.cmp(.ge, total, try self.float(2));
        const s = try self.select(carry, try self.mul(total, try self.float(0.5)), total);
        const wide = try self.saturate(s, try self.add(big.e, try self.step(carry)));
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

    /// The product: the significands multiplied once and the exponents
    /// added. A zero, infinite or NaN operand answers the significands' f64
    /// product, so 0 · ∞ is NaN as today.
    pub fn product(self: Emit, a: Wide, b: Wide) Error!Wide {
        const plain = try self.mul(a.s, b.s);
        const carry = try self.cmp(.ge, plain, try self.float(2));
        const s = try self.select(carry, try self.mul(plain, try self.float(0.5)), plain);
        const wide = try self.saturate(s, try self.add(try self.add(a.e, b.e), try self.step(carry)));
        const both_regular = try self.both(try self.regular(a.s), try self.regular(b.s));
        return .{
            .s = try self.select(both_regular, wide.s, plain),
            .e = try self.select(both_regular, wide.e, try self.ei(0)),
        };
    }

    /// The quotient: the significands divided once and the exponents
    /// subtracted. A zero divisor selects zero, the source's convention.
    pub fn quotient(self: Emit, a: Wide, b: Wide) Error!Wide {
        const plain = try self.div(a.s, b.s);
        const low = try self.cmp(.lt, plain, try self.float(1));
        const s = try self.select(low, try self.mul(plain, try self.float(2)), plain);
        const wide = try self.saturate(s, try self.sub(try self.sub(a.e, b.e), try self.step(low)));
        const both_regular = try self.both(try self.regular(a.s), try self.regular(b.s));
        const zero = try self.cmp(.eq, b.s, try self.float(0));
        const kept = try self.select(both_regular, wide.s, plain);
        // A regular divisor is not zero, so `both_regular` already rules it out.
        return .{
            .s = try self.select(zero, try self.float(0), kept),
            .e = try self.select(both_regular, wide.e, try self.ei(0)),
        };
    }

    /// A linear `a` over a wide `b`, to a linear answer: `a` split too, the
    /// significands divided once, and one `materialize` at the end, so it is
    /// today's `a / b` wherever that is normal.
    pub fn divideLinear(self: Emit, a: *ir.Value, b: Wide) Error!*ir.Value {
        const numerator = try self.split(a);
        const plain = try self.div(numerator.s, b.s);
        const magnitude = try self.unary(ArithDialect.AbsOp, plain);
        const low = try self.cmp(.lt, magnitude, try self.float(1));
        const s = try self.select(low, try self.mul(plain, try self.float(2)), plain);
        const e = try self.sub(try self.sub(numerator.e, b.e), try self.step(low));
        const wide = try self.materialize(.{ .s = s, .e = e });
        const both_regular = try self.both(try self.regular(numerator.s), try self.regular(b.s));
        const answer = try self.select(both_regular, wide, try self.div(a, b.s));
        return self.select(try self.cmp(.eq, b.s, try self.float(0)), try self.float(0), answer);
    }

    /// The square root: an odd exponent made even by doubling the
    /// significand, then the root of a value in [1, 4) and half the
    /// exponent. Today's guard answers zero where the weight is not above
    /// zero, NaN included.
    pub fn root(self: Emit, a: Wide) Error!Wide {
        const odd_bit = try self.binary(ArithDialect.AndOp, a.e, try self.ei(1));
        const odd = try self.cmp(.eq, odd_bit, try self.ei(1));
        const doubled = try self.select(odd, try self.mul(a.s, try self.float(2)), a.s);
        const even = try self.sub(a.e, try self.step(odd));
        const positive = try self.cmp(.lt, try self.float(0), a.s);
        const taken = try self.unary(ArithDialect.SqrtOp, try self.select(positive, doubled, try self.float(1)));
        const half = try self.binary(ArithDialect.ShrOp, even, try self.ei(1));
        const kept = try self.both(positive, try self.regular(a.s));
        return .{
            .s = try self.select(positive, taken, try self.float(0)),
            .e = try self.select(kept, half, try self.ei(0)),
        };
    }

    /// The logarithm, with one `log` call. A normal weight passes its exact
    /// f64 to today's `log`, so the answer is `realLog (positiveToReal x)`;
    /// any other finite weight is reduced into [√½, √2) and adds `e · ln 2`
    /// split in two. Today's guard answers zero where the weight is not
    /// above zero, NaN included.
    pub fn logarithm(self: Emit, a: Wide) Error!*ir.Value {
        const finite = try self.regular(a.s);
        const normal = try self.both(finite, try self.both(
            try self.cmp(.sge, a.e, try self.ei(-1022)),
            try self.cmp(.sle, a.e, try self.ei(1023)),
        ));
        const big = try self.cmp(.gt, a.s, try self.float(std.math.sqrt2));
        const reduced = try self.select(big, try self.mul(a.s, try self.float(0.5)), a.s);
        const exponent = try self.add(a.e, try self.step(big));
        const exact = try self.scale(a.s, try self.select(normal, a.e, try self.ei(0)));
        const argument = try self.select(normal, exact, try self.select(finite, reduced, a.s));
        const positive = try self.cmp(.lt, try self.float(0), argument);
        const logged = try self.unary(ArithDialect.LogOp, try self.select(positive, argument, try self.float(1)));
        const k = try self.convert(ArithDialect.CastOp, exponent, self.real);
        const tail = try self.add(try self.mul(k, try self.float(ln2_lo)), logged);
        const corrected = try self.add(try self.mul(k, try self.float(ln2_hi)), tail);
        const answer = try self.select(normal, logged, try self.select(finite, corrected, logged));
        return self.select(positive, answer, try self.float(0));
    }

    /// The exponential, with one `exp` call. Inside [exp_low, exp_high],
    /// today's `exp x` split exactly is the answer, so
    /// `positiveToReal (expPositive x)` is `realExp x` wherever `realExp x`
    /// is normal. Outside it,
    /// Cody–Waite: `k = ⌊x · log₂ e + ½⌋`, `r = (x − k · ln2_hi) − k · ln2_lo`,
    /// and the split of `exp r` with `k` added to its exponent. Past
    /// ±`exp_limit` the weight saturates, and NaN stays NaN.
    pub fn exponential(self: Emit, x: *ir.Value) Error!Wide {
        const in_band = try self.both(
            try self.cmp(.ge, x, try self.float(exp_low)),
            try self.cmp(.le, x, try self.float(exp_high)),
        );
        const magnitude = try self.unary(ArithDialect.AbsOp, x);
        const bounded = try self.select(try self.cmp(.le, magnitude, try self.float(exp_limit)), x, try self.float(0));
        const scaled = try self.add(try self.mul(bounded, try self.float(std.math.log2e)), try self.float(0.5));
        const k = try self.unary(ArithDialect.FloorOp, scaled);
        const hi = try self.sub(bounded, try self.mul(k, try self.float(ln2_hi)));
        const r = try self.sub(hi, try self.mul(k, try self.float(ln2_lo)));
        const y = try self.unary(ArithDialect.ExpOp, try self.select(in_band, x, r));
        const parts = try self.split(y);
        const steps = try self.convert(ArithDialect.CastOp, k, self.exponent);
        const e = try self.select(in_band, parts.e, try self.add(parts.e, steps));
        const wide = try self.saturate(parts.s, e);
        const over = try self.cmp(.gt, x, try self.float(exp_limit));
        const under = try self.cmp(.lt, x, try self.float(-exp_limit));
        const number = try self.cmp(.eq, x, x);
        const clipped = try self.select(under, try self.float(0), try self.select(number, wide.s, x));
        const outside = try self.either(try self.either(over, under), try self.select(number, try self.bit(false), try self.bit(true)));
        return .{
            .s = try self.select(over, try self.float(std.math.inf(f64)), clipped),
            .e = try self.select(outside, try self.ei(0), wide.e),
        };
    }
};
