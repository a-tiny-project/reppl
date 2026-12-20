const std = @import("std");
const choir = @import("choir");
const types = @import("types.zig");
const ir = choir.ir;
const arith = choir.dialects.ArithDialect;
const place = types.place;
const Error = types.Error;
const Value = *ir.Value;

const numerator = [_]f64{
    0.7552851304157515,
    -0.5146098241322419,
    0.8313429094329124,
    -0.41846587943234664,
    0.338174110357318,
    -0.12917256664963295,
    0.06193044688719996,
    -0.01689928726489078,
    0.004614010164490135,
    -0.0007600672560810474,
    0.00009172554331643094,
    -0.000005087367797659928,
};

const denominator = [_]f64{
    1.0,
    0.12351205403487794,
    0.6875391169103326,
    0.18296740899157327,
    0.1931302421803177,
    0.06053169525993047,
    0.027768229854506134,
    0.007285182997522413,
    0.001795177204338316,
    0.00029208243828519783,
    0.00003294202258675796,
    0.0000017619979025277744,
};

const Builder = struct {
    ctx: *ir.Context,
    target: *ir.Block,
    ty: ir.Type,

    fn constant(b: Builder, v: f64) Error!Value {
        return place(b.target, (arith.ConstantOp.createFloat(b.ctx, ir.Location.getUnknown(), b.ty, v) catch
            return Error.OutOfMemory).op);
    }

    fn unary(b: Builder, comptime Op: type, x: Value) Error!Value {
        return place(b.target, (Op.create(b.ctx, ir.Location.getUnknown(), x) catch return Error.OutOfMemory).op);
    }

    fn binary(b: Builder, comptime Op: type, x: Value, y: Value) Error!Value {
        return place(b.target, (Op.create(b.ctx, ir.Location.getUnknown(), x, y) catch return Error.OutOfMemory).op);
    }

    fn less(b: Builder, x: Value, y: Value) Error!Value {
        return place(b.target, (arith.CmpOp.create(b.ctx, ir.Location.getUnknown(), .lt, x, y) catch
            return Error.OutOfMemory).op);
    }

    fn choose(b: Builder, p: Value, x: Value, y: Value) Error!Value {
        return place(b.target, (arith.SelectOp.create(b.ctx, ir.Location.getUnknown(), p, x, y) catch
            return Error.OutOfMemory).op);
    }

    fn polynomial(b: Builder, t: Value, coeffs: []const f64) Error!Value {
        var i = coeffs.len - 1;
        var v = try b.constant(coeffs[i]);
        while (i > 0) {
            i -= 1;
            v = try b.binary(arith.AddOp, try b.binary(arith.MulOp, v, t), try b.constant(coeffs[i]));
        }
        return v;
    }

    fn scaledTail(b: Builder, x: Value) Error!Value {
        const four = try b.constant(4.0);
        const s = try b.binary(arith.AddOp, x, four);
        const t = try b.binary(arith.DivOp, try b.binary(arith.SubOp, x, four), s);
        const p = try b.polynomial(t, &numerator);
        const q = try b.polynomial(t, &denominator);
        const ratio = try b.binary(arith.DivOp, p, q);
        return b.binary(arith.DivOp, ratio, s);
    }

    fn logComplement(b: Builder, tail: Value, one: Value, zero: Value) Error!Value {
        const high = try b.binary(arith.SubOp, one, tail);
        const offset = try b.binary(arith.SubOp, one, high);
        const away = try b.less(zero, offset);
        const divisor = try b.choose(away, offset, one);
        const ratio = try b.binary(arith.DivOp, tail, divisor);
        const correction = try b.binary(arith.MulOp, try b.unary(arith.LogOp, high), ratio);
        return b.choose(away, correction, try b.unary(arith.NegOp, tail));
    }
};

pub fn emit(ctx: *ir.Context, target: *ir.Block, input: Value, logarithm: bool) Error!*ir.Operation {
    const b = Builder{ .ctx = ctx, .target = target, .ty = input.type };
    const one = try b.constant(1.0);
    const zero = try b.constant(0.0);
    const cap = try b.constant(40.0);
    const negative = try b.less(input, zero);
    const magnitude = try b.unary(arith.AbsOp, input);
    const clipped = try b.choose(try b.less(cap, magnitude), cap, magnitude);
    const x = if (logarithm) try b.choose(negative, magnitude, clipped) else clipped;
    const half = try b.constant(0.5);
    const scaled = try b.scaledTail(x);
    const bounded = try b.choose(try b.less(scaled, half), scaled, half);
    const w = try b.choose(try b.less(zero, x), bounded, half);
    const exponent = try b.binary(arith.MulOp, x, try b.binary(arith.MulOp, x, try b.constant(-0.5)));
    const tail = try b.binary(arith.MulOp, w, try b.unary(arith.ExpOp, exponent));
    const low = if (logarithm) try b.binary(arith.AddOp, exponent, try b.unary(arith.LogOp, w)) else tail;
    const high = if (logarithm) try b.logComplement(tail, one, zero) else try b.binary(arith.SubOp, one, tail);
    const answer = try b.choose(negative, low, high);
    const finite = try b.less(magnitude, try b.constant(std.math.inf(f64)));
    const invalid = try b.binary(arith.SubOp, input, input);
    return (arith.SelectOp.create(ctx, ir.Location.getUnknown(), finite, answer, invalid) catch
        return Error.OutOfMemory).op;
}
