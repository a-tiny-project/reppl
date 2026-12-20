const std = @import("std");

pub fn setRange(bits: []u64, start: usize, len: usize) void {
    if (len == 0) return;
    var cur = start;
    const end = start + len;
    while (cur < end) {
        const blk = cur >> 6;
        const bit: u6 = @intCast(cur & 63);
        const rem = end - cur;
        const take = @min(rem, @as(usize, 64) - bit);
        const mask: u64 = if (take == 64)
            std.math.maxInt(u64)
        else
            ((@as(u64, 1) << @intCast(take)) - 1) << bit;
        bits[blk] |= mask;
        cur += take;
    }
}

pub fn rankAt(word_bits: []const u64, rank_prefix: []const u64, idx: usize) u64 {
    const blk = idx >> 6;
    const bit: u6 = @intCast(idx & 63);
    const low_mask: u64 = if (bit == 0) 0 else (@as(u64, 1) << bit) - 1;
    return rank_prefix[blk] + @popCount(word_bits[blk] & low_mask);
}

pub fn ranks(bits: []const u64, prefix: []u64) u64 {
    var running: u64 = 0;
    for (bits, 0..) |word, i| {
        prefix[i] = running;
        running += @popCount(word);
    }
    prefix[bits.len] = running;
    return running;
}
