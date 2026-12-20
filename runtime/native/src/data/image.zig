const std = @import("std");
const signature = @import("../root.zig").signature;
const layout = @import("layout.zig");
const closure = @import("closure.zig");

pub const ImageError = error{
    DataImageTooSmall,
    DataImageMalformed,
    DataImageRefused,
    DataImageNotNormal,
};
pub const Error = layout.Error || ImageError;

const header_words: u64 = 2;

fn mapWords(top: u64) u64 {
    return top / 64 + @intFromBool(top % 64 != 0);
}

fn nodesOf(region: []const u64) Error![]const u64 {
    if (region.len == 0) return Error.DataImageMalformed;
    const nodes = region[1..];
    if (region[0] > nodes.len) {
        return signature.refuse(Error.DataImageMalformed, nodes.len, region[0]);
    }
    return nodes[0..@intCast(region[0])];
}

pub fn usedWords(region: []const u64) Error!u64 {
    return (try nodesOf(region)).len;
}

pub fn need(key: []const u8, region: []const u64) Error!u64 {
    return signature.total(try needOf(try usedWords(region)), try workspaceWords(key));
}

pub fn workspaceWords(key: []const u8) Error!u64 {
    return std.math.divCeil(u64, try closure.workspaceBytes(key), @sizeOf(u64)) catch Error.ShapeOverflow;
}

fn needOf(top: u64) Error!u64 {
    const held = try signature.total(header_words, top);
    return signature.total(held, try signature.product(2, mapWords(top)));
}

pub fn join(s: f64, e: i64) f64 {
    const word: i64 = @bitCast(s);
    const sign = word & std.math.minInt(i64);
    if (e > 1023) return @bitCast(sign | 0x7ff0000000000000);
    if (e < -2044) return @bitCast(sign);
    if (e >= -1022) return @bitCast(word +% (e << 52));
    const scaled: f64 = @bitCast(word +% ((e + 1022) << 52));
    return scaled * 0x1p-1022;
}

pub fn normal(s: f64, e: i64) bool {
    const biased: i64 = @intCast((@as(u64, @bitCast(s)) >> 52) & 0x7ff);
    if (biased == 0 or biased == 0x7ff) return false;
    return e >= 1 - biased and e <= 0x7fe - biased;
}

pub const Narrowing = enum(u32) {
    rounded = 0,
    normal = 1,
};

fn setBit(bits: []u64, at: u64) void {
    bits[@intCast(at / 64)] |= @as(u64, 1) << @intCast(at % 64);
}

fn below(limit: u64, index: u64) u64 {
    const start = index * 64;
    if (limit <= start) return 0;
    if (limit - start >= 64) return std.math.maxInt(u64);
    return (@as(u64, 1) << @intCast(limit - start)) - 1;
}

const Mark = struct {
    table: *const closure.Closure,
    nodes: []const u64,
    bits: []u64,
    owners: []u64,
    words: closure.Words,
    limit: u64,

    pub fn lane(self: Mark, at: u64, owner: closure.Owner) closure.WalkError!void {
        return self.claim(self.words.words[self.words.lane(at)], owner);
    }

    fn claim(self: Mark, at: u64, owner: closure.Owner) closure.WalkError!void {
        if (at >= self.limit) return signature.refuse(error.DataImageMalformed, self.limit, at);
        const ctor = self.table.ctor(owner.entry, self.nodes[@intCast(at)]) orelse
            return signature.refuse(error.DataImageMalformed, at, self.nodes[@intCast(at)]);
        if (ctor.held.sort != owner.sort) return signature.refuse(error.DataImageMalformed, at, owner.sort);
        const mask = @as(u64, 1) << @intCast(at % 64);
        if (self.bits[@intCast(at / 64)] & mask != 0 and self.owners[@intCast(at)] != owner.entry) {
            return signature.refuse(error.DataImageMalformed, at, owner.entry);
        }
        self.owners[@intCast(at)] = owner.entry;
        setBit(self.bits, at);
    }
};

fn sweep(mark: Mark, mode: signature.Mode) Error!u64 {
    var used: u64 = 0;
    var limit: u64 = mark.nodes.len;
    var index: u64 = mark.bits.len;
    while (index > 0) {
        index -= 1;
        while (true) {
            const held = mark.bits[@intCast(index)] & below(limit, index);
            if (held == 0) break;
            const at = index * 64 + (63 - @clz(held));
            const entry: usize = @intCast(mark.owners[@intCast(at)]);
            const ctor = mark.table.ctor(entry, mark.nodes[@intCast(at)]).?;
            const record = &ctor.held;
            if (record.width > limit - at) {
                return signature.refuse(Error.DataImageMalformed, limit, at + record.width);
            }
            var fields = mark;
            fields.limit = at;
            fields.words = ctor.words(mark.nodes[@intCast(at + 1)..][0..@intCast(record.field_lanes)], mode == .wide);
            try ctor.field.each(fields.words, fields);
            for (record.kids(), 0..) |sort, child| {
                try fields.claim(mark.nodes[@intCast(at + record.childAt(child))], .{ .entry = @intCast(entry), .sort = sort });
            }
            for (1..@intCast(ctor.linear.width)) |step| setBit(mark.bits, at + step);
            used += ctor.linear.width;
            limit = at;
        }
    }
    return used;
}

fn rank(bits: []const u64, directory: []const u64, at: u64) u64 {
    const index = at / 64;
    const word = bits[@intCast(index)] & below(at, index);
    return directory[@intCast(index)] + @popCount(word);
}

fn copyField(ctor: *const closure.Ctor, mode: signature.Mode, narrowing: Narrowing, at: u64, tag: u64, source: []const u64, into: []u64) Error!void {
    if (ctor.wide != null) {
        for (into, 0..) |*target, i| {
            const place = ctor.place(i);
            const lane = if (mode == .wide) place.index else i;
            if (!place.paired) {
                target.* = source[lane];
                continue;
            }
            const s: f64 = @bitCast(source[lane]);
            const e: i64 = if (mode == .wide) @bitCast(source[lane + 1]) else 0;
            const x = join(s, e);
            if (s != 0 and x == 0) {
                return signature.refuse(Error.DataImageRefused, at, source[lane]);
            }
            if (narrowing == .normal and x != 0 and std.math.isFinite(x) and !normal(s, e)) {
                return signature.refuse(Error.DataImageNotNormal, at, source[lane]);
            }
            target.* = @bitCast(x);
        }
    } else @memcpy(into, source);
    if (!ctor.field.layout.admits(into)) {
        return signature.refuse(Error.DataImageRefused, at, tag);
    }
}

pub fn admit(allocator: std.mem.Allocator, key: []const u8, mode: signature.Mode, narrowing: Narrowing) Error!void {
    return closure.check(allocator, key, mode, narrowing == .normal);
}

const Rebase = struct {
    words: []u64,
    bits: []const u64,
    directory: []const u64,

    pub fn lane(self: Rebase, at: u64, _: closure.Owner) closure.WalkError!void {
        self.words[@intCast(at)] = rank(self.bits, self.directory, self.words[@intCast(at)]);
    }
};

fn copy(
    key: []const u8,
    mode: signature.Mode,
    narrowing: Narrowing,
    nodes: []const u64,
    roots: ?[]u64,
    header: usize,
    out: []u64,
) Error!u64 {
    const table_at = header + nodes.len + 2 * @as(usize, @intCast(mapWords(nodes.len)));
    const table_words = try workspaceWords(key);
    const table_memory = std.mem.sliceAsBytes(out[table_at..][0..@intCast(table_words)]);
    var table: closure.Closure = .{};
    try table.init(key, mode, narrowing == .normal, table_memory);
    const map: usize = @intCast(mapWords(nodes.len));
    const scratch = out[header + nodes.len ..];
    const bits = scratch[0..map];
    const directory = scratch[map..][0..map];
    @memset(bits, 0);
    const mark: Mark = .{
        .table = &table,
        .nodes = nodes,
        .bits = bits,
        .owners = out[header..][0..nodes.len],
        .words = .{ .words = roots orelse &.{} },
        .limit = nodes.len,
    };
    if (roots) |lanes| {
        if (lanes.len != table.outer.layout.lanes) return Error.DataImageMalformed;
        try table.outer.each(mark.words, mark);
        if (!table.outer.layout.admits(lanes)) return Error.DataImageRefused;
    }
    const used = try sweep(mark, mode);
    var running: u64 = 0;
    for (bits, directory) |word, *entry| {
        entry.* = running;
        running += @popCount(word);
    }
    std.debug.assert(running == used);
    const image = out[header..][0..@intCast(used)];
    var written: u64 = 0;
    var from: u64 = 0;
    var index: u64 = 0;
    while (index < bits.len) {
        const held = bits[@intCast(index)] & ~below(from, index);
        if (held == 0) {
            index += 1;
            continue;
        }
        const at = index * 64 + @ctz(held);
        std.debug.assert(rank(bits, directory, at) == written);
        const owner: usize = @intCast(mark.owners[@intCast(at)]);
        const tag = nodes[@intCast(at)];
        const ctor = table.ctor(owner, tag).?;
        const source = &ctor.held;
        const target = &ctor.linear;
        const record = image[@intCast(written)..][0..@intCast(target.width)];
        record[0] = table.entries[owner].base + tag;
        const field = record[1..][0..@intCast(target.field_lanes)];
        try copyField(ctor, mode, narrowing, at, tag, nodes[@intCast(at + 1)..][0..@intCast(source.field_lanes)], field);
        try ctor.field.each(.{ .words = field }, Rebase{ .words = field, .bits = bits, .directory = directory });
        for (0..target.child_count) |child| {
            record[@intCast(target.childAt(child))] = rank(bits, directory, nodes[@intCast(at + source.childAt(child))]);
        }
        written += target.width;
        from = at + target.width;
    }
    std.debug.assert(written == used);
    if (roots) |lanes| try table.outer.each(.{ .words = lanes }, Rebase{ .words = lanes, .bits = bits, .directory = directory });
    out[0] = used;
    return header + used;
}

pub fn write(
    key: []const u8,
    mode: signature.Mode,
    narrowing: Narrowing,
    region: []const u64,
    root: u64,
    out: []u64,
) Error!u64 {
    const nodes = try nodesOf(region);
    const required = try need(key, region);
    if (out.len < required) return signature.refuse(Error.DataImageTooSmall, out.len, required - out.len);
    if (!(try signature.Root.of(key)).is(.data)) return Error.MalformedModule;
    var roots = [_]u64{root};
    const words = try copy(key, mode, narrowing, nodes, &roots, header_words, out);
    out[1] = roots[0];
    return words;
}

pub fn segmentNeed(key: []const u8, region: []const u64) Error!u64 {
    const top = try usedWords(region);
    const held = try signature.total(1, top);
    return signature.total(try signature.total(held, try signature.product(2, mapWords(top))), try workspaceWords(key));
}

pub fn writeSegment(
    key: []const u8,
    mode: signature.Mode,
    narrowing: Narrowing,
    region: []const u64,
    roots: ?[]u64,
    out: []u64,
) Error!u64 {
    const nodes = try nodesOf(region);
    const required = try segmentNeed(key, region);
    if (out.len < required) return signature.refuse(Error.DataImageTooSmall, out.len, required - out.len);
    return copy(key, mode, narrowing, nodes, roots, 1, out);
}

const list_key = "data(0,sorts(sort(ctor(unit,children()),ctor(nat,children(0)))))";
const row_key = "data(0,sorts(sort(ctor(unit,children())," ++
    "ctor(product(product(index(2),nat),nnreal),children(0)))))";
const tree_key = "data(0,sorts(sort(ctor(nat,children()),ctor(unit,children(0,0)))))";
const mutual = "data(1,sorts(sort(ctor(unit,children())),sort(ctor(nat,children(0)))))";

fn exponent(e: i64) u64 {
    return @bitCast(e);
}

fn imageOf(allocator: std.mem.Allocator, key: []const u8, mode: signature.Mode, region: []const u64, root: u64) ![]const u64 {
    return imageUnder(allocator, .rounded, key, mode, region, root);
}

fn imageUnder(
    allocator: std.mem.Allocator,
    narrowing: Narrowing,
    key: []const u8,
    mode: signature.Mode,
    region: []const u64,
    root: u64,
) ![]const u64 {
    const out = try allocator.alloc(u64, @intCast(try need(key, region)));
    const words = try write(key, mode, narrowing, region, root, out);
    return out[0..@intCast(words)];
}
