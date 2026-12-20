const std = @import("std");
const implementation = @import("block.zig");

const lanes = implementation.lanes;
const word_bits = 32;

pub const version: u32 = 1;
pub const rounds: u32 = 10;
pub const max_occurrence: usize = 32;
pub const available_bits: u32 = lanes * word_bits - version_bits;

const version_bits = 8;

pub const Field = enum { invocation, site, occurrence, occurrence_depth, particle, word };

pub const DrawAddressExceeded = struct {
    field: Field,
    bits: u32,
    available: u32,
};

pub const Extents = struct {
    invocations: u64 = 1,
    sites: u64 = 1,
    occurrence: []const u64 = &.{},
    particles: u64 = 1,
    words: u64 = lanes,
};

const Place = struct {
    offset: u8 = 0,
    bits: u8 = 0,
};

pub const Layout = struct {
    block: Place = .{},
    particle: Place = .{},
    occurrence: [max_occurrence]Place = @splat(.{}),
    occurrence_depth: u8 = 0,
    site: Place = .{},
    invocation: Place = .{},
    used_bits: u8 = 0,
};

pub const Planned = union(enum) {
    layout: Layout,
    exceeded: DrawAddressExceeded,
};

pub fn Coordinates(comptime Word: type) type {
    return struct {
        invocation: Word,
        site: Word,
        occurrence: []const Word,
        particle: Word,
        block: Word,
    };
}

pub const Address = struct {
    invocation: u32 = 0,
    site: u32 = 0,
    occurrence: []const u32 = &.{},
    particle: u32 = 0,
    word: u32 = 0,
};

fn bitsOf(count: u64) u32 {
    return if (count <= 1) 0 else std.math.log2_int_ceil(u64, count);
}

pub fn plan(extents: Extents) Planned {
    if (extents.occurrence.len > max_occurrence) return .{ .exceeded = .{
        .field = .occurrence_depth,
        .bits = @intCast(extents.occurrence.len),
        .available = max_occurrence,
    } };
    var layout: Layout = .{ .occurrence_depth = @intCast(extents.occurrence.len) };
    var used: u32 = 0;
    const blocks = extents.words / lanes + @intFromBool(extents.words % lanes != 0);
    if (take(&layout.block, .word, blocks, &used)) |refused| return .{ .exceeded = refused };
    if (take(&layout.particle, .particle, extents.particles, &used)) |refused|
        return .{ .exceeded = refused };
    for (extents.occurrence, layout.occurrence[0..extents.occurrence.len]) |count, *at| {
        if (take(at, .occurrence, count, &used)) |refused| return .{ .exceeded = refused };
    }
    if (take(&layout.site, .site, extents.sites, &used)) |refused|
        return .{ .exceeded = refused };
    if (take(&layout.invocation, .invocation, extents.invocations, &used)) |refused|
        return .{ .exceeded = refused };
    layout.used_bits = @intCast(used);
    return .{ .layout = layout };
}

fn take(at: *Place, field: Field, count: u64, used: *u32) ?DrawAddressExceeded {
    const bits = bitsOf(count);
    if (bits > word_bits) return .{ .field = field, .bits = bits, .available = word_bits };
    if (bits > available_bits - used.*)
        return .{ .field = field, .bits = bits, .available = available_bits - used.* };
    at.* = .{ .offset = @intCast(used.*), .bits = @intCast(bits) };
    used.* += bits;
    return null;
}

pub fn counter(
    comptime Word: type,
    operations: anytype,
    layout: *const Layout,
    coordinates: Coordinates(Word),
) ![lanes]Word {
    std.debug.assert(coordinates.occurrence.len == layout.occurrence_depth);
    var state: [lanes]?Word = @splat(null);
    state[lanes - 1] = try operations.constant(version << (word_bits - version_bits));
    try deposit(Word, operations, &state, layout.block, coordinates.block);
    try deposit(Word, operations, &state, layout.particle, coordinates.particle);
    for (coordinates.occurrence, layout.occurrence[0..layout.occurrence_depth]) |value, at| {
        try deposit(Word, operations, &state, at, value);
    }
    try deposit(Word, operations, &state, layout.site, coordinates.site);
    try deposit(Word, operations, &state, layout.invocation, coordinates.invocation);
    var packed_words: [lanes]Word = undefined;
    for (&packed_words, state) |*word, held| {
        word.* = held orelse try operations.constant(0);
    }
    return packed_words;
}

fn deposit(
    comptime Word: type,
    operations: anytype,
    state: *[lanes]?Word,
    at: Place,
    value: Word,
) !void {
    if (at.bits == 0) return;
    const lane = at.offset / word_bits;
    const shift: u32 = at.offset % word_bits;
    const low = if (shift == 0) value else try operations.shiftLeft(value, shift);
    try merge(Word, operations, &state[lane], low);
    if (shift + at.bits > word_bits) {
        const high = try operations.shiftRight(value, word_bits - shift);
        try merge(Word, operations, &state[lane + 1], high);
    }
}

fn merge(comptime Word: type, operations: anytype, held: *?Word, piece: Word) !void {
    held.* = if (held.*) |word| try operations.bitOr(word, piece) else piece;
}

pub fn words(
    comptime Word: type,
    operations: anytype,
    layout: *const Layout,
    key_words: [2]Word,
    coordinates: Coordinates(Word),
) ![lanes]Word {
    const packed_counter = try counter(Word, operations, layout, coordinates);
    return implementation.block(Word, operations, rounds, packed_counter, key_words);
}

pub fn key(seed: u64) [2]u32 {
    return .{ @truncate(seed), @truncate(seed >> word_bits) };
}

pub fn scalarCounter(layout: *const Layout, address: Address) [lanes]u32 {
    const coordinates: Coordinates(u32) = .{
        .invocation = address.invocation,
        .site = address.site,
        .occurrence = address.occurrence,
        .particle = address.particle,
        .block = address.word / lanes,
    };
    assertBelow(coordinates.invocation, layout.invocation);
    assertBelow(coordinates.site, layout.site);
    assertBelow(coordinates.particle, layout.particle);
    assertBelow(coordinates.block, layout.block);
    for (coordinates.occurrence, layout.occurrence[0..layout.occurrence_depth]) |value, at| {
        assertBelow(value, at);
    }
    return counter(u32, implementation.Scalar{}, layout, coordinates) catch |err| switch (err) {};
}

fn assertBelow(value: u32, at: Place) void {
    std.debug.assert(@as(u64, value) >> @intCast(at.bits) == 0);
}

pub fn scalarWord(layout: *const Layout, seed: u64, address: Address) u32 {
    return implementation.scalar(rounds, scalarCounter(layout, address), key(seed))[address.word % lanes];
}

pub fn uniform53(low: u32, high: u32) f64 {
    const word = @as(u64, high) << word_bits | low;
    return @as(f64, @floatFromInt(word >> 11)) * 0x1p-53;
}
