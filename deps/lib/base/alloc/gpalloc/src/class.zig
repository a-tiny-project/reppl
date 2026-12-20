const std = @import("std");

pub const min_alignment: usize = 16;
pub const granule: usize = 8;
pub const page_size: usize = 64 * 1024;
pub const max_small_size: usize = 32 * 1024;

pub const sizes = [_]usize{
    16,    24,    32,    40,    48,    56,    64,    72,
    80,    88,    96,    104,   112,   120,   128,   144,
    160,   176,   192,   208,   224,   240,   256,   288,
    320,   352,   384,   416,   448,   480,   512,   576,
    640,   704,   768,   832,   896,   960,   1024,  1152,
    1280,  1408,  1536,  1664,  1792,  1920,  2048,  2304,
    2560,  2816,  3072,  3328,  3584,  3840,  4096,  4608,
    5120,  5632,  6144,  6656,  7168,  7680,  8192,  9216,
    10240, 11264, 12288, 13312, 14336, 15360, 16384, 18432,
    20480, 22528, 24576, 26624, 28672, 30720, 32768,
};

pub const count = sizes.len;

const min_alignment_shift = @ctz(@as(usize, min_alignment));
const granule_shift = @ctz(@as(usize, granule));
const lookup = buildLookup(min_alignment);
const granule_lookup = buildLookup(granule);

pub fn indexFor(len: usize, alignment: std.mem.Alignment) ?usize {
    const shift = @backingInt(alignment);
    if (shift <= granule_shift) return indexForGranuleAlignment(len);
    if (shift <= min_alignment_shift) return indexForDefaultAlignment(len);
    return indexForOveraligned(len, alignment);
}

fn indexForGranuleAlignment(len: usize) ?usize {
    std.debug.assert(len > 0);
    if (len > max_small_size) return null;

    return granule_lookup[(len + granule - 1) >> granule_shift];
}

fn indexForDefaultAlignment(len: usize) ?usize {
    std.debug.assert(len > 0);
    if (len > max_small_size) return null;

    return lookup[(len + min_alignment - 1) >> min_alignment_shift];
}

fn indexForOveraligned(len: usize, alignment: std.mem.Alignment) ?usize {
    std.debug.assert(len > 0);
    if (len > max_small_size) return null;

    const alignment_bytes = alignment.toByteUnits();
    if (alignment_bytes > max_small_size) return null;
    const aligned_len = std.mem.alignForward(usize, len, alignment_bytes);
    return lookup[(aligned_len + min_alignment - 1) >> min_alignment_shift];
}

fn indexForByScan(len: usize, alignment: std.mem.Alignment) ?usize {
    const requested_len = @max(len, min_alignment);
    if (requested_len > max_small_size) return null;

    const requested_alignment = alignment.toByteUnits();
    const effective_alignment = @max(requested_alignment, granule);
    for (sizes, 0..) |class_size, index| {
        if (class_size >= requested_len and class_size % effective_alignment == 0) {
            return index;
        }
    }
    return null;
}

fn buildLookup(comptime step: usize) [max_small_size / step + 1]u8 {
    @setEvalBranchQuota(4_000_000);
    var table: [max_small_size / step + 1]u8 = undefined;
    table[0] = 0;
    for (1..table.len) |size_index| {
        const requested_len = size_index * step;
        const class_index = indexForByScan(requested_len, .fromByteUnits(step)) orelse
            @compileError("size class lookup must cover the small range");
        table[size_index] = @intCast(class_index);
    }
    return table;
}

pub fn size(index: usize) usize {
    return sizes[index];
}

pub fn blockAlignment(class_size: usize) usize {
    var alignment: usize = granule;
    while (alignment < page_size and alignment * 2 <= class_size and class_size % (alignment * 2) == 0) {
        alignment *= 2;
    }
    return alignment;
}
