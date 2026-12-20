const std = @import("std");

const assert = std.debug.assert;

pub const modulus: u32 = 65_521;

pub const chunk_bytes_max: usize = 5_552;

comptime {
    assert(sumBound(chunk_bytes_max) <= std.math.maxInt(u32));
    assert(sumBound(chunk_bytes_max + 1) > std.math.maxInt(u32));
}

fn sumBound(bytes: u64) u64 {
    return 255 * bytes * (bytes + 1) / 2 + (bytes + 1) * (modulus - 1);
}

pub const Adler32 = struct {
    value: u32,

    pub fn init() Adler32 {
        return .{ .value = 1 };
    }

    pub fn update(self: *Adler32, bytes: []const u8) void {
        self.value = advance(self.value, bytes);
    }

    pub fn final(self: Adler32) u32 {
        return self.value;
    }

    pub fn hash(bytes: []const u8) u32 {
        return advance(1, bytes);
    }
};

const Sums = struct {
    first: u32,
    second: u32,

    fn unpack(value: u32) Sums {
        const sums: Sums = .{ .first = value & 0xffff, .second = value >> 16 };
        assert(sums.first < modulus);
        assert(sums.second < modulus);
        return sums;
    }

    fn pack(self: Sums) u32 {
        assert(self.first < modulus);
        assert(self.second < modulus);
        return self.first | (self.second << 16);
    }
};

const block_lanes: usize = lanes: {
    const suggested = std.simd.suggestVectorLength(u8) orelse break :lanes 0;
    break :lanes if (suggested < 16) 0 else @min(suggested, 64);
};

fn advance(value: u32, bytes: []const u8) u32 {
    var sums = Sums.unpack(value);
    var offset: usize = 0;
    if (comptime block_lanes != 0) {
        offset = advanceBlocks(block_lanes, &sums, bytes);
        assert(offset % block_lanes == 0);
        assert(bytes.len - offset < block_lanes);
    }
    scalar(&sums, bytes[offset..]);
    return sums.pack();
}

fn scalar(sums: *Sums, bytes: []const u8) void {
    var offset: usize = 0;
    while (offset < bytes.len) {
        const end = offset + @min(bytes.len - offset, chunk_bytes_max);
        var first = sums.first;
        var second = sums.second;
        for (bytes[offset..end]) |byte| {
            first += byte;
            second += first;
        }
        assert(second <= sumBound(end - offset));
        sums.first = first % modulus;
        sums.second = second % modulus;
        offset = end;
    }
    assert(offset == bytes.len);
}

const ChunkTotals = struct {
    bytes: u64,
    columns: u64,
    weighted: u64,
    prefixes: u64,
};

fn advanceChunk(sums: *Sums, totals: ChunkTotals) void {
    assert(totals.bytes <= chunk_bytes_max);
    assert(totals.columns <= 255 * totals.bytes);
    const first: u64 = sums.first;
    const second = sums.second + totals.bytes * first + totals.prefixes + totals.weighted;
    assert(second <= sumBound(totals.bytes));
    sums.first = @intCast((first + totals.columns) % modulus);
    sums.second = @intCast(second % modulus);
}

fn advanceBlocks(comptime lanes: usize, sums: *Sums, bytes: []const u8) usize {
    const Kernel = Columns(lanes);
    var offset: usize = 0;
    while (bytes.len - offset >= lanes) {
        const blocks = @min((bytes.len - offset) / lanes, Kernel.chunk_blocks);
        advanceChunk(sums, Kernel.chunk(bytes[offset..][0 .. blocks * lanes]));
        offset += blocks * lanes;
    }
    assert(bytes.len - offset < lanes);
    return offset;
}

fn Columns(comptime lanes: usize) type {
    return struct {
        const Bytes = @Vector(lanes, u8);
        const Halves = @Vector(lanes, u16);
        const Words = @Vector(lanes, u32);
        const group = 23;
        const chunk_blocks = chunk_bytes_max / lanes;
        const weights: Words = weights: {
            var result: [lanes]u32 = undefined;
            for (&result, 0..) |*weight, lane| weight.* = lanes - lane;
            break :weights result;
        };

        comptime {
            assert(lanes >= 16);
            assert(255 * group * (group - 1) / 2 <= std.math.maxInt(u16));
            assert(chunk_blocks >= 1);
        }

        fn chunk(bytes: []const u8) ChunkTotals {
            assert(bytes.len % lanes == 0);
            assert(bytes.len <= chunk_bytes_max);
            const blocks = bytes.len / lanes;
            var columns: Words = @splat(0);
            var before: Words = @splat(0);
            var within: Words = @splat(0);
            var start = blocks % group;
            if (start != 0) {
                const sums16 = groupSums(bytes[0 .. start * lanes]);
                within += sums16.prefixes;
                columns += sums16.columns;
            }
            while (start < blocks) : (start += group) {
                const sums16 = groupSums(bytes[start * lanes ..][0 .. group * lanes]);
                before += columns;
                within += sums16.prefixes;
                columns += sums16.columns;
            }
            const prefixes = group * @as(u64, @reduce(.Add, before)) + @reduce(.Add, within);
            return .{
                .bytes = bytes.len,
                .columns = @reduce(.Add, columns),
                .weighted = @reduce(.Add, columns * weights),
                .prefixes = lanes * prefixes,
            };
        }

        fn groupSums(bytes: []const u8) struct { columns: Words, prefixes: Words } {
            assert(bytes.len % lanes == 0);
            assert(bytes.len <= group * lanes);
            var columns: Halves = @splat(0);
            var prefixes: Halves = @splat(0);
            var offset: usize = 0;
            while (offset < bytes.len) : (offset += lanes) {
                const block: Bytes = bytes[offset..][0..lanes].*;
                prefixes += columns;
                columns += @as(Halves, block);
            }
            return .{ .columns = columns, .prefixes = prefixes };
        }
    };
}

fn bytewise(value: u32, bytes: []const u8) u32 {
    var first = value & 0xffff;
    var second = value >> 16;
    assert(first < modulus);
    assert(second < modulus);
    for (bytes) |byte| {
        first = (first + byte) % modulus;
        second = (second + first) % modulus;
    }
    return first | (second << 16);
}
