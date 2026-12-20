const std = @import("std");

pub const UnsignedPlan = union(enum) {
    one,
    pow2: u6,
    ge_half,
    magic: struct {
        multiplier: u64,
        pre_shift: u6,
        post_shift: u6,
        add: bool,
    },
};

pub const SignedPlan = union(enum) {
    one,
    neg_one,
    min_int,
    pow2: struct {
        shift: u6,
        negative: bool,
    },
    magic: struct {
        multiplier: i64,
        shift: u6,
        add_sign: i8,
    },
};

fn computeUnsigned(comptime W: u7, d: u64, pre_shift: u6) struct { multiplier: u64, post_shift: u6, add: bool } {
    const unit: u128 = @as(u128, 1) << W;
    const n_limit: u128 = @as(u128, 1) << @as(u7, W - pre_shift);
    const d128: u128 = d;
    const nc: u128 = (n_limit - 1) - (n_limit % d128);
    var p: u8 = W;
    while (true) : (p += 1) {
        const two_p: u128 = @as(u128, 1) << @as(u7, @intCast(p));
        const rem = two_p % d128;
        const e = if (rem == 0) 0 else d128 - rem;
        if (two_p > nc * e) {
            const m = (two_p + e) / d128;
            const add = m >= unit;
            const post_shift: u6 = @intCast(p - W);
            if (add) std.debug.assert(post_shift >= 1);
            return .{
                .multiplier = if (W == 32) @as(u32, @truncate(m)) else @truncate(m),
                .post_shift = post_shift,
                .add = add,
            };
        }
    }
}

pub fn planUnsigned(comptime W: u7, divisor: u64) ?UnsignedPlan {
    comptime std.debug.assert(W == 32 or W == 64);
    const d: u64 = if (W == 32) @as(u32, @truncate(divisor)) else divisor;
    if (d == 0) return null;
    if (d == 1) return .one;
    if (std.math.isPowerOfTwo(d)) return .{ .pow2 = @intCast(@ctz(d)) };
    const half: u64 = @as(u64, 1) << @as(u6, @intCast(W - 1));
    if (d >= half) return .ge_half;
    const plain = computeUnsigned(W, d, 0);
    if (plain.add and (d & 1) == 0) {
        const k: u6 = @intCast(@ctz(d));
        const shifted = computeUnsigned(W, d >> k, k);
        if (!shifted.add) {
            return .{ .magic = .{
                .multiplier = shifted.multiplier,
                .pre_shift = k,
                .post_shift = shifted.post_shift,
                .add = false,
            } };
        }
    }
    return .{ .magic = .{
        .multiplier = plain.multiplier,
        .pre_shift = 0,
        .post_shift = plain.post_shift,
        .add = plain.add,
    } };
}

pub fn planSigned(comptime W: u7, divisor: i64, guarded: bool) ?SignedPlan {
    comptime std.debug.assert(W == 32 or W == 64);
    const d: i64 = if (W == 32) @as(i32, @truncate(divisor)) else divisor;
    if (d == 0) return null;
    if (d == 1) return .one;
    if (d == -1) return if (guarded) .neg_one else null;
    const min_val: i64 = if (W == 32) std.math.minInt(i32) else std.math.minInt(i64);
    if (d == min_val) return .min_int;
    const ad: u64 = @abs(d);
    if (std.math.isPowerOfTwo(ad)) return .{ .pow2 = .{
        .shift = @intCast(@ctz(ad)),
        .negative = d < 0,
    } };
    const unit: u128 = @as(u128, 1) << W;
    const half: u128 = @as(u128, 1) << (W - 1);
    const ad128: u128 = ad;
    const t: u128 = half + @intFromBool(d < 0);
    const anc: u128 = t - 1 - (t % ad128);
    var p: u8 = W;
    while (true) : (p += 1) {
        const two_p: u128 = @as(u128, 1) << @as(u7, @intCast(p));
        const rem = two_p % ad128;
        const e = ad128 - rem;
        if (two_p > anc * e) {
            const mag = (two_p + e) / ad128;
            const shift: u6 = @intCast(p - W);
            if (d > 0) {
                if (mag < half) {
                    return .{ .magic = .{ .multiplier = @intCast(mag), .shift = shift, .add_sign = 0 } };
                }
                const signed_val: i64 = if (W == 32)
                    @as(i32, @bitCast(@as(u32, @truncate(mag))))
                else
                    @bitCast(@as(u64, @truncate(mag)));
                return .{ .magic = .{ .multiplier = signed_val, .shift = shift, .add_sign = 1 } };
            }
            if (mag < half) {
                return .{ .magic = .{ .multiplier = -@as(i64, @intCast(mag)), .shift = shift, .add_sign = 0 } };
            }
            return .{ .magic = .{ .multiplier = @intCast(unit - mag), .shift = shift, .add_sign = -1 } };
        }
    }
}

fn evalUnsigned(comptime T: type, n: T, d: T) T {
    const W: u7 = @bitSizeOf(T);
    const plan = planUnsigned(W, d).?;
    return switch (plan) {
        .one => n,
        .pow2 => |k| n >> @intCast(k),
        .ge_half => @intFromBool(n >= d),
        .magic => |m| blk: {
            const cur: T = if (m.pre_shift > 0) n >> @intCast(m.pre_shift) else n;
            const prod: u128 = @as(u128, cur) * @as(u128, @as(T, @truncate(m.multiplier)));
            const hi: T = @truncate(prod >> W);
            if (!m.add) {
                break :blk if (m.post_shift > 0) hi >> @intCast(m.post_shift) else hi;
            }
            const diff: T = cur - hi;
            const avg: T = hi + (diff >> 1);
            break :blk if (m.post_shift > 1) avg >> @intCast(m.post_shift - 1) else avg;
        },
    };
}

fn evalSigned(comptime T: type, n: T, d: T) T {
    const W: u7 = @bitSizeOf(T);
    const U = if (W == 32) u32 else u64;
    const plan = planSigned(W, d, true).?;
    return switch (plan) {
        .one => n,
        .neg_one => -%n,
        .min_int => @intFromBool(n == std.math.minInt(T)),
        .pow2 => |p| blk: {
            const nu: U = @bitCast(n);
            const bias: U = if (p.shift == 1)
                nu >> (W - 1)
            else
                @as(U, @bitCast(n >> (W - 1))) >> @intCast(W - p.shift);
            const biased: T = n +% @as(T, @bitCast(bias));
            const q = biased >> @intCast(p.shift);
            break :blk if (p.negative) -%q else q;
        },
        .magic => |m| blk: {
            const mult: T = @truncate(m.multiplier);
            const prod: i128 = @as(i128, n) * @as(i128, mult);
            var t: T = @truncate(prod >> W);
            if (m.add_sign > 0) t +%= n else if (m.add_sign < 0) t -%= n;
            const q = if (m.shift > 0) t >> @intCast(m.shift) else t;
            const sign_bit: T = @intCast(@as(U, @bitCast(q)) >> (W - 1));
            break :blk q +% sign_bit;
        },
    };
}

fn evalSigned32Wide(n: i32, d: i32) i32 {
    const plan = planSigned(32, d, true).?;
    return switch (plan) {
        .magic => |m| blk: {
            const wide_mult: i64 = m.multiplier + @as(i64, m.add_sign) * (@as(i64, 1) << 32);
            const prod: i64 = @as(i64, n) * wide_mult;
            const q_raw: i64 = prod >> @intCast(32 + @as(u6, m.shift));
            const sign_bit: i64 = if (d > 0)
                @as(u32, @bitCast(n)) >> 31
            else
                @intCast(@as(u64, @bitCast(q_raw)) >> 63);
            break :blk @truncate(q_raw +% sign_bit);
        },
        else => evalSigned(i32, n, d),
    };
}

fn evalUnsigned32Wide(n: u32, d: u32) u32 {
    const plan = planUnsigned(32, d).?;
    return switch (plan) {
        .magic => |m| blk: {
            const n64: u64 = if (m.pre_shift > 0) n >> @intCast(m.pre_shift) else n;
            const prod: u64 = n64 * m.multiplier;
            if (!m.add) break :blk @truncate(prod >> @intCast(32 + @as(u6, m.post_shift)));
            const t: u64 = prod >> 32;
            const sum: u64 = t + n64;
            break :blk @truncate(sum >> @intCast(m.post_shift));
        },
        else => evalUnsigned(u32, n, d),
    };
}
