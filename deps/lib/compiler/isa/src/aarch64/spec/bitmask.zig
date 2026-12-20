const std = @import("std");

pub const Fields = struct {
    n: u1,
    immr: u6,
    imms: u6,

    pub fn bits(self: Fields) u13 {
        return (@as(u13, self.n) << 12) | (@as(u13, self.immr) << 6) | self.imms;
    }

    pub fn of(bits_: u13) Fields {
        return .{ .n = @intCast(bits_ >> 12), .immr = @intCast((bits_ >> 6) & 63), .imms = @intCast(bits_ & 63) };
    }
};

fn ones(n: u7) u64 {
    return if (n == 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(n)) - 1;
}

fn rotateRight(value: u64, amount: u7, size: u7) u64 {
    const m = ones(size);
    const v = value & m;
    if (amount == 0) return v;
    return ((v >> @intCast(amount)) | (v << @intCast(size - amount))) & m;
}

pub fn encode(value: u64, width: u7) ?Fields {
    std.debug.assert(width == 32 or width == 64);
    if (width == 32 and value >> 32 != 0) return null;
    const full: u64 = if (width == 32) value | (value << 32) else value;
    var size: u7 = 2;
    while (size < 64 and replicate(full & ones(size), size) != full) size *= 2;
    const element = full & ones(size);
    if (element == 0 or element == ones(size)) return null;
    const count: u7 = @intCast(@popCount(element));
    const run = ones(count);
    var r: u7 = 0;
    while (r < size) : (r += 1) {
        if (rotateRight(run, r, size) == element) break;
    } else return null;
    const imms: u6 = @intCast(((~@as(u7, size - 1) << 1) | (count - 1)) & 0x3f);
    return .{ .n = @intFromBool(size == 64), .immr = @intCast(r), .imms = imms };
}

pub fn decode(fields: Fields, width: u7) ?u64 {
    const combined: u7 = (@as(u7, fields.n) << 6) | (~fields.imms & 0x3f);
    if (combined == 0) return null;
    const len: u3 = @intCast(6 - @as(u7, @clz(combined)));
    if (len < 1) return null;
    const size: u7 = @as(u7, 1) << len;
    if (size > width) return null;
    const levels: u6 = @intCast(size - 1);
    const s = fields.imms & levels;
    const r = fields.immr & levels;
    if (s == levels) return null;
    const element = rotateRight(ones(@as(u7, s) + 1), r, size);
    return replicate(element, size) & ones(width);
}

fn replicate(element: u64, size: u7) u64 {
    var out: u64 = 0;
    var at: u7 = 0;
    while (at < 64) : (at += size) out |= element << @intCast(at);
    return out;
}

pub fn admits32(value: i64) bool {
    if (value < 0 or value > std.math.maxInt(u32)) return false;
    return encode(@intCast(value), 32) != null;
}

pub fn admits64(value: i64) bool {
    return encode(@bitCast(value), 64) != null;
}
