const std = @import("std");
const op_mod = @import("../op.zig");
const function_mod = @import("../function.zig");

const Type = op_mod.Type;
const Op = op_mod.Op;
const IntCond = op_mod.IntCond;
const Value = function_mod.Value;

pub const Kind = enum(u8) { range, mem };

pub const Object = enum(u8) { slot, data, param };

pub const Fact = struct {
    kind: Kind,
    object: Object = .slot,
    id: u32 = 0,
    lo: u64,
    hi: u64,

    pub fn range(lo: u64, hi: u64) Fact {
        return .{ .kind = .range, .lo = lo, .hi = hi };
    }

    pub fn mem(object: Object, id: u32, lo: u64, hi: u64) Fact {
        return .{ .kind = .mem, .object = object, .id = id, .lo = lo, .hi = hi };
    }

    pub fn eql(x: Fact, y: Fact) bool {
        if (x.kind != y.kind or x.lo != y.lo or x.hi != y.hi) return false;
        return x.kind == .range or (x.object == y.object and x.id == y.id);
    }
};

pub const Stated = struct {
    value: u32,
    fact: Fact,
};

pub const Bits = struct {
    zero: u64 = 0,
    one: u64 = 0,

    pub fn full() Bits {
        return .{};
    }

    pub fn constant(t: Type, v: u64) Bits {
        const m = t.mask();
        const k = v & m;
        return .{ .zero = (~k) & m, .one = k };
    }

    pub fn isConstant(self: Bits, t: Type) ?u64 {
        const m = t.mask();
        if (((self.zero | self.one) & m) == m) return self.one & m;
        return null;
    }

    pub fn isNonZero(self: Bits) bool {
        return self.one != 0;
    }

    pub fn trailingZeros(self: Bits, t: Type) u8 {
        const w = t.bits();
        if (w == 0) return 0;
        const tz: u8 = @intCast(@ctz(~self.zero));
        return @min(tz, w);
    }

    pub fn signBit(t: Type) u64 {
        const w = t.bits();
        return @as(u64, 1) << @intCast(w - 1);
    }

    pub fn join(x: Bits, y: Bits) Bits {
        return .{ .zero = x.zero & y.zero, .one = x.one & y.one };
    }

    pub fn meet(t: Type, x: Bits, y: Bits) ?Bits {
        const m = t.mask();
        const z = (x.zero | y.zero) & m;
        const o = (x.one | y.one) & m;
        if ((z & o) != 0) return null;
        return .{ .zero = z, .one = o };
    }

    pub fn bitAnd(t: Type, x: Bits, y: Bits) Bits {
        const m = t.mask();
        return .{ .zero = (x.zero | y.zero) & m, .one = (x.one & y.one) & m };
    }

    pub fn bitOr(t: Type, x: Bits, y: Bits) Bits {
        const m = t.mask();
        return .{ .zero = (x.zero & y.zero) & m, .one = (x.one | y.one) & m };
    }

    pub fn bitXor(t: Type, x: Bits, y: Bits) Bits {
        const m = t.mask();
        return .{
            .zero = ((x.zero & y.zero) | (x.one & y.one)) & m,
            .one = ((x.zero & y.one) | (x.one & y.zero)) & m,
        };
    }

    pub fn addBits(t: Type, x: Bits, y: Bits) Bits {
        const m = t.mask();
        const x_min = x.one & m;
        const x_max = m & ~x.zero;
        const y_min = y.one & m;
        const y_max = m & ~y.zero;
        const sum_min = x_min +% y_min;
        const sum_max = x_max +% y_max;
        const c_min = sum_min ^ x_min ^ y_min;
        const c_max = sum_max ^ x_max ^ y_max;
        const known = (x.zero | x.one) & (y.zero | y.one) & ~(c_min ^ c_max) & m;
        return .{ .zero = (~sum_min) & known, .one = sum_min & known };
    }

    pub fn subBits(t: Type, x: Bits, y: Bits) Bits {
        const m = t.mask();
        const x_min = x.one & m;
        const x_max = m & ~x.zero;
        const ny_min = y.zero & m;
        const ny_max = m & ~y.one;
        const sum_min = x_min +% ny_min +% 1;
        const sum_max = x_max +% ny_max +% 1;
        const c_min = sum_min ^ x_min ^ ny_min;
        const c_max = sum_max ^ x_max ^ ny_max;
        const known = (x.zero | x.one) & (y.zero | y.one) & ~(c_min ^ c_max) & m;
        return .{ .zero = (~sum_min) & known, .one = sum_min & known };
    }

    pub fn shlConst(t: Type, x: Bits, shift: u64) Bits {
        const w = t.bits();
        const m = t.mask();
        const s: u6 = @intCast(shift & (w - 1));
        if (s == 0) return .{ .zero = x.zero & m, .one = x.one & m };
        const low_zeros = (@as(u64, 1) << s) - 1;
        return .{ .zero = ((x.zero << s) | low_zeros) & m, .one = (x.one << s) & m };
    }

    pub fn lshrConst(t: Type, x: Bits, shift: u64) Bits {
        const w = t.bits();
        const m = t.mask();
        const s: u6 = @intCast(shift & (w - 1));
        if (s == 0) return .{ .zero = x.zero & m, .one = x.one & m };
        const high_zeros = m & ~(m >> s);
        return .{ .zero = ((x.zero >> s) | high_zeros) & m, .one = (x.one >> s) & m };
    }

    pub fn ashrConst(t: Type, x: Bits, shift: u64) Bits {
        const w = t.bits();
        const m = t.mask();
        const s: u6 = @intCast(shift & (w - 1));
        if (s == 0) return .{ .zero = x.zero & m, .one = x.one & m };
        const high_mask = m & ~(m >> s);
        const sb = signBit(t);
        const z_fill = if ((x.zero & sb) != 0) high_mask else 0;
        const o_fill = if ((x.one & sb) != 0) high_mask else 0;
        return .{ .zero = ((x.zero >> s) | z_fill) & m, .one = ((x.one >> s) | o_fill) & m };
    }

    pub fn mulBits(t: Type, x: Bits, y: Bits) Bits {
        const m = t.mask();
        if (x.isConstant(t)) |xv| {
            if (y.isConstant(t)) |yv| return constant(t, (xv *% yv) & m);
            if (xv == 0) return constant(t, 0);
            if (std.math.isPowerOfTwo(xv)) return shlConst(t, y, @ctz(xv));
        }
        if (y.isConstant(t)) |yv| {
            if (yv == 0) return constant(t, 0);
            if (std.math.isPowerOfTwo(yv)) return shlConst(t, x, @ctz(yv));
        }
        const tz: u16 = @min(@as(u16, t.bits()), @as(u16, x.trailingZeros(t)) + @as(u16, y.trailingZeros(t)));
        if (tz == 0) return full();
        const low_zeros = if (tz >= 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(tz)) - 1;
        return .{ .zero = low_zeros & m, .one = 0 };
    }

    pub fn zextBits(from: Type, to: Type, x: Bits) Bits {
        const fm = from.mask();
        const tm = to.mask();
        return .{ .zero = (x.zero & fm) | (tm & ~fm), .one = x.one & fm };
    }

    pub fn sextBits(from: Type, to: Type, x: Bits) Bits {
        const fm = from.mask();
        const tm = to.mask();
        const ext = tm & ~fm;
        const sb = signBit(from);
        return .{
            .zero = (x.zero & fm) | (if ((x.zero & sb) != 0) ext else 0),
            .one = (x.one & fm) | (if ((x.one & sb) != 0) ext else 0),
        };
    }

    pub fn truncBits(to: Type, x: Bits) Bits {
        const tm = to.mask();
        return .{ .zero = x.zero & tm, .one = x.one & tm };
    }
};

pub fn signedMin(t: Type) i64 {
    const w = t.bits();
    if (w >= 64) return std.math.minInt(i64);
    return -(@as(i64, 1) << @intCast(w - 1));
}

pub fn signedMaxSigned(t: Type) i64 {
    const w = t.bits();
    if (w >= 64) return std.math.maxInt(i64);
    return (@as(i64, 1) << @intCast(w - 1)) - 1;
}

pub fn signedToBits(v: i64, t: Type) u64 {
    return @as(u64, @bitCast(v)) & t.mask();
}

pub const IntFact = struct {
    u_lo: u64,
    u_hi: u64,
    s_lo: i64,
    s_hi: i64,
    bits: Bits = .{},
    empty: bool = false,

    pub fn top(t: Type) IntFact {
        return .{
            .u_lo = 0,
            .u_hi = t.mask(),
            .s_lo = signedMin(t),
            .s_hi = signedMaxSigned(t),
            .bits = .{},
            .empty = false,
        };
    }

    pub fn bottom(t: Type) IntFact {
        var r = top(t);
        r.empty = true;
        return r;
    }

    pub fn constant(t: Type, v: u64) IntFact {
        const k = v & t.mask();
        const s = function_mod.signExtend(k, t);
        return .{
            .u_lo = k,
            .u_hi = k,
            .s_lo = s,
            .s_hi = s,
            .bits = Bits.constant(t, k),
            .empty = false,
        };
    }

    pub fn fromUnsigned(t: Type, lo: u64, hi: u64) IntFact {
        const m = t.mask();
        if (lo > hi or hi > m) return bottom(t);
        var r = top(t);
        r.u_lo = lo;
        r.u_hi = hi;
        r.tighten(t);
        return r;
    }

    pub fn fromSigned(t: Type, lo: i64, hi: i64) IntFact {
        if (lo > hi or lo < signedMin(t) or hi > signedMaxSigned(t)) return bottom(t);
        var r = top(t);
        r.s_lo = lo;
        r.s_hi = hi;
        r.tighten(t);
        return r;
    }

    pub fn fromBits(t: Type, b: Bits) IntFact {
        const m = t.mask();
        if ((b.zero & b.one & m) != 0) return bottom(t);
        var r = top(t);
        r.bits = .{ .zero = b.zero & m, .one = b.one & m };
        r.tighten(t);
        return r;
    }

    pub fn isConstant(self: IntFact) ?u64 {
        if (self.empty) return null;
        if (self.u_lo == self.u_hi) return self.u_lo;
        return null;
    }

    pub fn isNonZero(self: IntFact) bool {
        if (self.empty) return true;
        return self.u_lo >= 1 or self.s_lo > 0 or self.s_hi < 0 or self.bits.isNonZero();
    }

    pub fn tighten(self: *IntFact, t: Type) void {
        if (self.empty) return;
        const m = t.mask();
        const smax_u = m >> 1;
        const smin_u = smax_u + 1;
        const sb = Bits.signBit(t);
        self.bits.zero &= m;
        self.bits.one &= m;
        for (0..2) |_| {
            if ((self.bits.zero & self.bits.one) != 0) {
                self.empty = true;
                return;
            }
            self.u_lo = @max(self.u_lo, self.bits.one);
            self.u_hi = @min(self.u_hi, m & ~self.bits.zero);
            if (self.u_lo > self.u_hi) {
                self.empty = true;
                return;
            }
            const b_s_lo = if ((self.bits.zero & sb) == 0) function_mod.signExtend(self.bits.one | sb, t) else function_mod.signExtend(self.bits.one, t);
            const b_s_hi = if ((self.bits.one & sb) == 0) function_mod.signExtend((m & ~self.bits.zero) & ~sb, t) else function_mod.signExtend(m & ~self.bits.zero, t);
            self.s_lo = @max(self.s_lo, b_s_lo);
            self.s_hi = @min(self.s_hi, b_s_hi);
            if (self.s_lo > self.s_hi) {
                self.empty = true;
                return;
            }
            if (self.u_hi <= smax_u) {
                self.s_lo = @max(self.s_lo, @as(i64, @intCast(self.u_lo)));
                self.s_hi = @min(self.s_hi, @as(i64, @intCast(self.u_hi)));
            } else if (self.u_lo >= smin_u) {
                self.s_lo = @max(self.s_lo, function_mod.signExtend(self.u_lo, t));
                self.s_hi = @min(self.s_hi, function_mod.signExtend(self.u_hi, t));
            }
            if (self.s_lo > self.s_hi) {
                self.empty = true;
                return;
            }
            if (self.s_lo >= 0) {
                self.u_lo = @max(self.u_lo, @as(u64, @intCast(self.s_lo)));
                self.u_hi = @min(self.u_hi, @as(u64, @intCast(self.s_hi)));
            } else if (self.s_hi < 0) {
                self.u_lo = @max(self.u_lo, signedToBits(self.s_lo, t));
                self.u_hi = @min(self.u_hi, signedToBits(self.s_hi, t));
            } else {
                if (self.u_hi < signedToBits(self.s_lo, t)) {
                    self.u_hi = @min(self.u_hi, smax_u);
                    self.s_lo = @max(self.s_lo, 0);
                }
                if (self.u_lo > signedToBits(self.s_hi, t)) {
                    self.u_lo = @max(self.u_lo, smin_u);
                    self.s_hi = @min(self.s_hi, -1);
                }
            }
            if (self.u_lo > self.u_hi or self.s_lo > self.s_hi) {
                self.empty = true;
                return;
            }
            const u_fixed = m & ~smear(self.u_lo ^ self.u_hi);
            self.bits.one |= self.u_lo & u_fixed;
            self.bits.zero |= (~self.u_lo) & u_fixed;
            if (self.s_lo >= 0) {
                self.bits.zero |= sb;
            } else if (self.s_hi < 0) {
                self.bits.one |= sb;
            }
        }
        if ((self.bits.zero & self.bits.one) != 0) self.empty = true;
    }

    pub fn join(t: Type, x: IntFact, y: IntFact) IntFact {
        if (x.empty) return y;
        if (y.empty) return x;
        var r: IntFact = .{
            .u_lo = @min(x.u_lo, y.u_lo),
            .u_hi = @max(x.u_hi, y.u_hi),
            .s_lo = @min(x.s_lo, y.s_lo),
            .s_hi = @max(x.s_hi, y.s_hi),
            .bits = Bits.join(x.bits, y.bits),
        };
        r.tighten(t);
        return r;
    }

    pub fn meet(t: Type, x: IntFact, y: IntFact) IntFact {
        if (x.empty or y.empty) return bottom(t);
        const mb = Bits.meet(t, x.bits, y.bits) orelse return bottom(t);
        var r: IntFact = .{
            .u_lo = @max(x.u_lo, y.u_lo),
            .u_hi = @min(x.u_hi, y.u_hi),
            .s_lo = @max(x.s_lo, y.s_lo),
            .s_hi = @min(x.s_hi, y.s_hi),
            .bits = mb,
        };
        r.tighten(t);
        return r;
    }

    pub fn refineIcmp(t: Type, cond: IntCond, x: IntFact, y: IntFact) IntFact {
        if (x.empty or y.empty) return bottom(t);
        var r = x;
        const m = t.mask();
        const smin = signedMin(t);
        const smax = signedMaxSigned(t);
        switch (cond) {
            .eq => return meet(t, x, y),
            .ne => {
                if (y.isConstant()) |c| {
                    if (r.u_lo == c and r.u_hi == c) return bottom(t);
                    if (r.u_lo == c) r.u_lo += 1;
                    if (r.u_hi == c) r.u_hi -= 1;
                    const sc = function_mod.signExtend(c, t);
                    if (r.s_lo == sc and r.s_hi == sc) return bottom(t);
                    if (r.s_lo == sc) r.s_lo += 1;
                    if (r.s_hi == sc) r.s_hi -= 1;
                }
            },
            .ult => {
                if (y.u_hi == 0) return bottom(t);
                r.u_hi = @min(r.u_hi, y.u_hi - 1);
            },
            .ule => r.u_hi = @min(r.u_hi, y.u_hi),
            .ugt => {
                if (y.u_lo == m) return bottom(t);
                r.u_lo = @max(r.u_lo, y.u_lo + 1);
            },
            .uge => r.u_lo = @max(r.u_lo, y.u_lo),
            .slt => {
                if (y.s_hi == smin) return bottom(t);
                r.s_hi = @min(r.s_hi, y.s_hi - 1);
            },
            .sle => r.s_hi = @min(r.s_hi, y.s_hi),
            .sgt => {
                if (y.s_lo == smax) return bottom(t);
                r.s_lo = @max(r.s_lo, y.s_lo + 1);
            },
            .sge => r.s_lo = @max(r.s_lo, y.s_lo),
        }
        r.tighten(t);
        return r;
    }

    pub fn evalIcmp(t: Type, cond: IntCond, x: IntFact, y: IntFact) ?bool {
        _ = t;
        if (x.empty or y.empty) return null;
        return switch (cond) {
            .eq => blk: {
                if (x.isConstant()) |a| if (y.isConstant()) |b| break :blk a == b;
                if (x.u_hi < y.u_lo or y.u_hi < x.u_lo) break :blk false;
                if (x.s_hi < y.s_lo or y.s_hi < x.s_lo) break :blk false;
                if ((x.bits.zero & y.bits.one) != 0 or (x.bits.one & y.bits.zero) != 0) break :blk false;
                break :blk null;
            },
            .ne => if (evalIcmp(.i64, .eq, x, y)) |v| !v else null,
            .ult => if (x.u_hi < y.u_lo) true else if (x.u_lo >= y.u_hi) false else null,
            .ule => if (x.u_hi <= y.u_lo) true else if (x.u_lo > y.u_hi) false else null,
            .ugt => if (x.u_lo > y.u_hi) true else if (x.u_hi <= y.u_lo) false else null,
            .uge => if (x.u_lo >= y.u_hi) true else if (x.u_hi < y.u_lo) false else null,
            .slt => if (x.s_hi < y.s_lo) true else if (x.s_lo >= y.s_hi) false else null,
            .sle => if (x.s_hi <= y.s_lo) true else if (x.s_lo > y.s_hi) false else null,
            .sgt => if (x.s_lo > y.s_hi) true else if (x.s_hi <= y.s_lo) false else null,
            .sge => if (x.s_lo >= y.s_hi) true else if (x.s_hi < y.s_lo) false else null,
        };
    }

    pub fn evalOverflow(o: Op, t: Type, x: IntFact, y: IntFact) ?bool {
        if (x.empty or y.empty) return null;
        const m: u128 = t.mask();
        const smin: i128 = signedMin(t);
        const smax: i128 = signedMaxSigned(t);
        return switch (o) {
            .uaddo => blk: {
                if (@as(u128, x.u_hi) + y.u_hi <= m) break :blk false;
                if (@as(u128, x.u_lo) + y.u_lo > m) break :blk true;
                break :blk null;
            },
            .usubo => blk: {
                if (x.u_lo >= y.u_hi) break :blk false;
                if (x.u_hi < y.u_lo) break :blk true;
                break :blk null;
            },
            .umulo => blk: {
                if (@as(u128, x.u_hi) * y.u_hi <= m) break :blk false;
                if (@as(u128, x.u_lo) * y.u_lo > m) break :blk true;
                break :blk null;
            },
            .saddo => blk: {
                const lo = @as(i128, x.s_lo) + y.s_lo;
                const hi = @as(i128, x.s_hi) + y.s_hi;
                if (lo >= smin and hi <= smax) break :blk false;
                if (hi < smin or lo > smax) break :blk true;
                break :blk null;
            },
            .ssubo => blk: {
                const lo = @as(i128, x.s_lo) - y.s_hi;
                const hi = @as(i128, x.s_hi) - y.s_lo;
                if (lo >= smin and hi <= smax) break :blk false;
                if (hi < smin or lo > smax) break :blk true;
                break :blk null;
            },
            .smulo => blk: {
                const c0 = @as(i128, x.s_lo) * y.s_lo;
                const c1 = @as(i128, x.s_lo) * y.s_hi;
                const c2 = @as(i128, x.s_hi) * y.s_lo;
                const c3 = @as(i128, x.s_hi) * y.s_hi;
                const lo = @min(@min(c0, c1), @min(c2, c3));
                const hi = @max(@max(c0, c1), @max(c2, c3));
                if (lo >= smin and hi <= smax) break :blk false;
                if (hi < smin or lo > smax) break :blk true;
                break :blk null;
            },
            else => null,
        };
    }

    pub fn canGuardDiv(o: Op, t: Type, x: IntFact, y: IntFact) bool {
        if (x.empty or y.empty) return false;
        if (!y.isNonZero()) return false;
        return switch (o) {
            .udiv, .urem => true,
            .sdiv, .srem => x.s_lo > signedMin(t) or y.s_lo > -1 or y.s_hi < -1 or (y.bits.zero & t.mask()) != 0,
            else => false,
        };
    }

    pub fn deriveBinary(o: Op, t: Type, x: IntFact, y: IntFact) IntFact {
        if (x.empty or y.empty) return bottom(t);
        const m = t.mask();
        const m128: u128 = m;
        const w = t.bits();
        const smin: i128 = signedMin(t);
        const smax: i128 = signedMaxSigned(t);
        var r = top(t);
        switch (o) {
            .add => {
                const u_lo128 = @as(u128, x.u_lo) + y.u_lo;
                const u_hi128 = @as(u128, x.u_hi) + y.u_hi;
                if (u_hi128 <= m128) {
                    r.u_lo = @intCast(u_lo128);
                    r.u_hi = @intCast(u_hi128);
                } else if (u_lo128 > m128) {
                    const span = m128 + 1;
                    r.u_lo = @intCast(u_lo128 - span);
                    r.u_hi = @intCast(u_hi128 - span);
                }
                const s_lo128 = @as(i128, x.s_lo) + y.s_lo;
                const s_hi128 = @as(i128, x.s_hi) + y.s_hi;
                if (s_lo128 >= smin and s_hi128 <= smax) {
                    r.s_lo = @intCast(s_lo128);
                    r.s_hi = @intCast(s_hi128);
                }
                r.bits = Bits.addBits(t, x.bits, y.bits);
            },
            .sub => {
                if (x.u_lo >= y.u_hi) {
                    r.u_lo = x.u_lo - y.u_hi;
                    r.u_hi = x.u_hi - y.u_lo;
                } else if (x.u_hi < y.u_lo) {
                    const span = m128 + 1;
                    r.u_lo = @intCast(span + x.u_lo - y.u_hi);
                    r.u_hi = @intCast(span + x.u_hi - y.u_lo);
                }
                const s_lo128 = @as(i128, x.s_lo) - y.s_hi;
                const s_hi128 = @as(i128, x.s_hi) - y.s_lo;
                if (s_lo128 >= smin and s_hi128 <= smax) {
                    r.s_lo = @intCast(s_lo128);
                    r.s_hi = @intCast(s_hi128);
                }
                r.bits = Bits.subBits(t, x.bits, y.bits);
            },
            .mul => {
                const u_hi128 = @as(u128, x.u_hi) * y.u_hi;
                if (u_hi128 <= m128) {
                    r.u_lo = @intCast(@as(u128, x.u_lo) * y.u_lo);
                    r.u_hi = @intCast(u_hi128);
                }
                const c0 = @as(i128, x.s_lo) * y.s_lo;
                const c1 = @as(i128, x.s_lo) * y.s_hi;
                const c2 = @as(i128, x.s_hi) * y.s_lo;
                const c3 = @as(i128, x.s_hi) * y.s_hi;
                const s_lo128 = @min(@min(c0, c1), @min(c2, c3));
                const s_hi128 = @max(@max(c0, c1), @max(c2, c3));
                if (s_lo128 >= smin and s_hi128 <= smax) {
                    r.s_lo = @intCast(s_lo128);
                    r.s_hi = @intCast(s_hi128);
                }
                r.bits = Bits.mulBits(t, x.bits, y.bits);
            },
            .shl => {
                if (y.isConstant()) |c| {
                    const s = c & (w - 1);
                    r.bits = Bits.shlConst(t, x.bits, s);
                    const u_hi128 = @as(u128, x.u_hi) << @intCast(s);
                    if (u_hi128 <= m128) {
                        r.u_lo = x.u_lo << @intCast(s);
                        r.u_hi = @intCast(u_hi128);
                    }
                    const s_lo128 = @as(i128, x.s_lo) << @intCast(s);
                    const s_hi128 = @as(i128, x.s_hi) << @intCast(s);
                    if (s_lo128 >= smin and s_hi128 <= smax) {
                        r.s_lo = @intCast(s_lo128);
                        r.s_hi = @intCast(s_hi128);
                    }
                } else if (y.u_hi < w) {
                    const u_hi128 = @as(u128, x.u_hi) << @intCast(y.u_hi);
                    if (u_hi128 <= m128) {
                        r.u_lo = x.u_lo << @intCast(y.u_lo);
                        r.u_hi = @intCast(u_hi128);
                    }
                    const s_lo128 = @as(i128, x.s_lo) << @intCast(if (x.s_lo < 0) y.u_hi else y.u_lo);
                    const s_hi128 = @as(i128, x.s_hi) << @intCast(if (x.s_hi > 0) y.u_hi else y.u_lo);
                    if (s_lo128 >= smin and s_hi128 <= smax) {
                        r.s_lo = @intCast(s_lo128);
                        r.s_hi = @intCast(s_hi128);
                    }
                    const tz: u16 = @min(@as(u16, w), @as(u16, x.bits.trailingZeros(t)) + @as(u16, @intCast(y.u_lo)));
                    if (tz > 0) {
                        const low_zeros = if (tz >= 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(tz)) - 1;
                        r.bits.zero = low_zeros & m;
                    }
                }
            },
            .lshr => {
                if (y.isConstant()) |c| {
                    const s = c & (w - 1);
                    r.bits = Bits.lshrConst(t, x.bits, s);
                    r.u_lo = x.u_lo >> @intCast(s);
                    r.u_hi = x.u_hi >> @intCast(s);
                } else if (y.u_hi < w) {
                    r.u_lo = x.u_lo >> @intCast(y.u_hi);
                    r.u_hi = x.u_hi >> @intCast(y.u_lo);
                }
            },
            .ashr => {
                if (y.isConstant()) |c| {
                    const s = c & (w - 1);
                    r.bits = Bits.ashrConst(t, x.bits, s);
                    r.s_lo = x.s_lo >> @intCast(s);
                    r.s_hi = x.s_hi >> @intCast(s);
                } else if (y.u_hi < w) {
                    r.s_lo = x.s_lo >> @intCast(if (x.s_lo < 0) y.u_lo else y.u_hi);
                    r.s_hi = x.s_hi >> @intCast(if (x.s_hi >= 0) y.u_lo else y.u_hi);
                }
            },
            .@"and" => {
                r.bits = Bits.bitAnd(t, x.bits, y.bits);
                if (y.isConstant()) |c| {
                    if (smear(c) == c and x.u_hi <= c) return x;
                }
                if (x.isConstant()) |c| {
                    if (smear(c) == c and y.u_hi <= c) return y;
                }
                r.u_hi = @min(x.u_hi, y.u_hi);
            },
            .@"or" => {
                r.bits = Bits.bitOr(t, x.bits, y.bits);
                r.u_lo = @max(x.u_lo, y.u_lo);
                r.u_hi = @min(m, smear(x.u_hi | y.u_hi));
            },
            .xor => {
                r.bits = Bits.bitXor(t, x.bits, y.bits);
            },
            .udiv => {
                if (y.u_lo >= 1) {
                    r.u_lo = x.u_lo / y.u_hi;
                    r.u_hi = x.u_hi / y.u_lo;
                }
            },
            .urem => {
                if (y.u_lo >= 1) {
                    r.u_lo = 0;
                    r.u_hi = @min(x.u_hi, y.u_hi - 1);
                }
            },
            .sdiv => {
                if (y.s_lo > 0 or y.s_hi < 0) {
                    const c0 = @divTrunc(@as(i128, x.s_lo), @as(i128, y.s_lo));
                    const c1 = @divTrunc(@as(i128, x.s_lo), @as(i128, y.s_hi));
                    const c2 = @divTrunc(@as(i128, x.s_hi), @as(i128, y.s_lo));
                    const c3 = @divTrunc(@as(i128, x.s_hi), @as(i128, y.s_hi));
                    const lo128 = @min(@min(c0, c1), @min(c2, c3));
                    const hi128 = @max(@max(c0, c1), @max(c2, c3));
                    if (lo128 >= smin and hi128 <= smax) {
                        r.s_lo = @intCast(lo128);
                        r.s_hi = @intCast(hi128);
                    }
                }
            },
            .srem => {
                if (y.s_lo > 0) {
                    const max_abs: i128 = @as(i128, y.s_hi) - 1;
                    r.s_lo = @intCast(if (x.s_lo >= 0) 0 else @max(@as(i128, x.s_lo), -max_abs));
                    r.s_hi = @intCast(if (x.s_hi <= 0) 0 else @min(@as(i128, x.s_hi), max_abs));
                } else if (y.s_hi < 0) {
                    const max_abs: i128 = -@as(i128, y.s_lo) - 1;
                    r.s_lo = @intCast(if (x.s_lo >= 0) 0 else @max(@as(i128, x.s_lo), -max_abs));
                    r.s_hi = @intCast(if (x.s_hi <= 0) 0 else @min(@as(i128, x.s_hi), max_abs));
                }
            },
            .umin => {
                r.u_lo = @min(x.u_lo, y.u_lo);
                r.u_hi = @min(x.u_hi, y.u_hi);
            },
            .umax => {
                r.u_lo = @max(x.u_lo, y.u_lo);
                r.u_hi = @max(x.u_hi, y.u_hi);
            },
            .smin => {
                r.s_lo = @min(x.s_lo, y.s_lo);
                r.s_hi = @min(x.s_hi, y.s_hi);
            },
            .smax => {
                r.s_lo = @max(x.s_lo, y.s_lo);
                r.s_hi = @max(x.s_hi, y.s_hi);
            },
            else => {},
        }
        r.tighten(t);
        return r;
    }

    pub fn deriveUnary(o: Op, t: Type, x: IntFact) IntFact {
        if (x.empty) return bottom(t);
        const w = t.bits();
        return switch (o) {
            .clz => blk: {
                const hi: u64 = if (x.u_lo == 0) w else @as(u64, @clz(x.u_lo)) - (64 - w);
                const lo: u64 = if (x.u_hi == 0) w else @as(u64, @clz(x.u_hi)) - (64 - w);
                break :blk fromUnsigned(t, lo, hi);
            },
            .ctz => fromUnsigned(t, x.bits.trailingZeros(t), w),
            .popcnt => fromUnsigned(t, @popCount(x.bits.one), w - @popCount(x.bits.zero)),
            else => top(t),
        };
    }

    pub fn deriveConvert(o: Op, from: Type, to: Type, x: IntFact) IntFact {
        if (x.empty) return bottom(to);
        var r = top(to);
        switch (o) {
            .zext => {
                r.u_lo = x.u_lo;
                r.u_hi = x.u_hi;
                r.bits = Bits.zextBits(from, to, x.bits);
            },
            .sext => {
                r.s_lo = x.s_lo;
                r.s_hi = x.s_hi;
                r.bits = Bits.sextBits(from, to, x.bits);
            },
            .trunc => {
                const tm = to.mask();
                if ((x.u_lo & ~tm) == (x.u_hi & ~tm)) {
                    r.u_lo = x.u_lo & tm;
                    r.u_hi = x.u_hi & tm;
                }
                if (x.s_lo >= signedMin(to) and x.s_hi <= signedMaxSigned(to)) {
                    r.s_lo = x.s_lo;
                    r.s_hi = x.s_hi;
                }
                r.bits = Bits.truncBits(to, x.bits);
            },
            else => return top(to),
        }
        r.tighten(to);
        return r;
    }
};

pub const PtrFact = struct {
    mem: ?Fact = null,
    non_null: bool = false,
    align_log2: u8 = 0,

    pub fn top() PtrFact {
        return .{};
    }

    pub fn join(x: PtrFact, y: PtrFact) PtrFact {
        return .{
            .mem = joinFact(x.mem, y.mem),
            .non_null = x.non_null and y.non_null,
            .align_log2 = @min(x.align_log2, y.align_log2),
        };
    }

    pub fn meet(x: PtrFact, y: PtrFact) PtrFact {
        return .{
            .mem = x.mem orelse y.mem,
            .non_null = x.non_null or y.non_null,
            .align_log2 = @max(x.align_log2, y.align_log2),
        };
    }
};

pub const Relation = struct {
    lhs: Value,
    rhs: Value,
    cond: IntCond,

    pub fn init(lhs: Value, rhs: Value, cond: IntCond) Relation {
        return switch (cond) {
            .ugt, .uge, .sgt, .sge => .{ .lhs = rhs, .rhs = lhs, .cond = cond.swapped() },
            else => .{ .lhs = lhs, .rhs = rhs, .cond = cond },
        };
    }
};

pub fn joinFact(x: ?Fact, y: ?Fact) ?Fact {
    const p = x orelse return null;
    const q = y orelse return null;
    if (p.kind != q.kind) return null;
    if (p.kind == .mem and (p.object != q.object or p.id != q.id)) return null;
    var r = p;
    r.lo = @min(p.lo, q.lo);
    r.hi = @max(p.hi, q.hi);
    return r;
}

pub fn smear(x: u64) u64 {
    if (x == 0) return 0;
    return @as(u64, std.math.maxInt(u64)) >> @intCast(@clz(x));
}

pub fn impliesCond(have: IntCond, want: IntCond) ?bool {
    return switch (have) {
        .eq => switch (want) {
            .eq, .ule, .uge, .sle, .sge => true,
            .ne, .ult, .ugt, .slt, .sgt => false,
        },
        .ne => switch (want) {
            .ne => true,
            .eq => false,
            else => null,
        },
        .ult => switch (want) {
            .ult, .ule, .ne => true,
            .uge, .ugt, .eq => false,
            else => null,
        },
        .ule => switch (want) {
            .ule => true,
            .ugt => false,
            else => null,
        },
        .ugt => switch (want) {
            .ugt, .uge, .ne => true,
            .ule, .ult, .eq => false,
            else => null,
        },
        .uge => switch (want) {
            .uge => true,
            .ult => false,
            else => null,
        },
        .slt => switch (want) {
            .slt, .sle, .ne => true,
            .sge, .sgt, .eq => false,
            else => null,
        },
        .sle => switch (want) {
            .sle => true,
            .sgt => false,
            else => null,
        },
        .sgt => switch (want) {
            .sgt, .sge, .ne => true,
            .sle, .slt, .eq => false,
            else => null,
        },
        .sge => switch (want) {
            .sge => true,
            .slt => false,
            else => null,
        },
    };
}

fn directRelation(rel: Relation, lhs: Value, rhs: Value, cond: IntCond) ?bool {
    if (rel.lhs == lhs and rel.rhs == rhs) return impliesCond(rel.cond, cond);
    if (rel.lhs == rhs and rel.rhs == lhs) return impliesCond(rel.cond.swapped(), cond);
    return null;
}

fn composeOrder(a: IntCond, b: IntCond) ?IntCond {
    if (a == .eq) return b;
    if (b == .eq) return a;
    return switch (a) {
        .ult => switch (b) {
            .ult, .ule => .ult,
            else => null,
        },
        .ule => switch (b) {
            .ult => .ult,
            .ule => .ule,
            else => null,
        },
        .slt => switch (b) {
            .slt, .sle => .slt,
            else => null,
        },
        .sle => switch (b) {
            .slt => .slt,
            .sle => .sle,
            else => null,
        },
        else => null,
    };
}

pub fn evalRelations(rels: []const Relation, cond: IntCond, lhs: Value, rhs: Value) ?bool {
    if (lhs == rhs) return impliesCond(.eq, cond);
    var has_ule = false;
    var has_uge = false;
    var has_sle = false;
    var has_sge = false;
    var has_ne = false;
    for (rels) |r| {
        if (directRelation(r, lhs, rhs, cond)) |v| return v;
        if (r.lhs == lhs and r.rhs == rhs) {
            switch (r.cond) {
                .ule => has_ule = true,
                .uge => has_uge = true,
                .sle => has_sle = true,
                .sge => has_sge = true,
                .ne => has_ne = true,
                else => {},
            }
        } else if (r.lhs == rhs and r.rhs == lhs) {
            switch (r.cond.swapped()) {
                .ule => has_ule = true,
                .uge => has_uge = true,
                .sle => has_sle = true,
                .sge => has_sge = true,
                .ne => has_ne = true,
                else => {},
            }
        }
    }
    if ((has_ule and has_uge) or (has_sle and has_sge)) {
        if (impliesCond(.eq, cond)) |v| return v;
    }
    if (has_ule and has_ne) {
        if (impliesCond(.ult, cond)) |v| return v;
    }
    if (has_uge and has_ne) {
        if (impliesCond(.ugt, cond)) |v| return v;
    }
    if (has_sle and has_ne) {
        if (impliesCond(.slt, cond)) |v| return v;
    }
    if (has_sge and has_ne) {
        if (impliesCond(.sgt, cond)) |v| return v;
    }
    const want = Relation.init(lhs, rhs, cond);
    for (rels) |r1| {
        const mid, const c1 = if (r1.lhs == want.lhs)
            .{ r1.rhs, r1.cond }
        else if (r1.rhs == want.lhs)
            .{ r1.lhs, r1.cond.swapped() }
        else
            continue;
        if (c1 == .ne) continue;
        for (rels) |r2| {
            const c2 = if (r2.lhs == mid and r2.rhs == want.rhs)
                r2.cond
            else if (r2.rhs == mid and r2.lhs == want.rhs)
                r2.cond.swapped()
            else
                continue;
            const joined = composeOrder(c1, c2) orelse continue;
            if (impliesCond(joined, want.cond)) |v| return v;
            if (has_ne) {
                if (joined == .ule) {
                    if (impliesCond(.ult, want.cond)) |v| return v;
                } else if (joined == .sle) {
                    if (impliesCond(.slt, want.cond)) |v| return v;
                }
            }
        }
    }
    return null;
}
