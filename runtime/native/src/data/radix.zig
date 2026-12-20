const std = @import("std");
const relocation = @import("relocation.zig");

pub const Error = error{ ArenaFull, MassOverflow, TooManyKeys, ShortScratch };
pub const Summary = struct { count: u64 = 0, mass: u64 = 0 };
pub const Entry = struct { key: u64, value: u64 };
pub const Root = enum(u64) {
    empty = 0,
    _,

    const leaf_bit = 1 << 63;

    fn at(index: usize, leaf: bool) Root {
        const tag: u64 = if (leaf) leaf_bit else 0;
        return @fromBackingInt(@intCast(tag | (index + 1)));
    }

    fn isLeaf(root: Root) bool {
        return @backingInt(root) & leaf_bit != 0;
    }

    fn offset(root: Root) usize {
        return @intCast((@backingInt(root) & ~@as(u64, leaf_bit)) - 1);
    }

    fn moved(root: Root, bits: []const u64, prefix: []const u64) Root {
        if (root == .empty) return .empty;
        return at(@intCast(relocation.rankAt(bits, prefix, root.offset())), root.isLeaf());
    }
};

const Header = packed struct(u64) {
    bitmap: u16,
    shift: u6,
    count: u42,

    fn index(h: Header, bit: u16) usize {
        return @popCount(h.bitmap & (bit - 1));
    }

    fn width(h: Header) usize {
        return 3 + @as(usize, @popCount(h.bitmap));
    }
};

fn above(key: u64, shift: u6) u64 {
    return key & (~@as(u64, 15) << shift);
}

fn digit(key: u64, shift: u6) u16 {
    return @as(u16, 1) << @as(u4, @truncate(key >> shift));
}

const Change = struct {
    key: u64,
    before: ?u64,
    after: ?u64,

    fn adjust(change: Change, mass: u64) u64 {
        return mass - (change.before orelse 0) + (change.after orelse 0);
    }
};

pub const Arena = struct {
    words: []u64,
    used: usize = 0,
    pinned: usize = 0,

    pub fn fork(self: *Arena) void {
        self.pinned = self.used;
    }

    fn reserve(self: *Arena, width: usize, leaf: bool) Error!Root {
        if (width > self.words.len - self.used) return error.ArenaFull;
        const root = Root.at(self.used, leaf);
        self.used += width;
        return root;
    }

    fn header(self: *const Arena, root: Root) Header {
        return @bitCast(self.words[root.offset()]);
    }

    fn keyOf(self: *const Arena, root: Root) u64 {
        return self.words[root.offset() + @as(usize, @intFromBool(!root.isLeaf()))];
    }

    fn child(self: *const Arena, root: Root, index: usize) Root {
        return @fromBackingInt(@intCast(self.words[root.offset() + 3 + index]));
    }

    pub fn summary(self: *const Arena, root: Root) Summary {
        if (root == .empty) return .{};
        if (root.isLeaf()) return .{ .count = 1, .mass = self.words[root.offset() + 1] };
        return .{ .count = self.header(root).count, .mass = self.words[root.offset() + 2] };
    }

    pub fn get(self: *const Arena, root: Root, key: u64) ?u64 {
        var here = root;
        if (here == .empty) return null;
        while (!here.isLeaf()) {
            const h = self.header(here);
            const bit = digit(key, h.shift);
            if (h.bitmap & bit == 0 or self.keyOf(here) != above(key, h.shift)) return null;
            here = self.child(here, h.index(bit));
        }
        return if (self.keyOf(here) == key) self.words[here.offset() + 1] else null;
    }

    pub fn prefix(self: *const Arena, root: Root, key: u64, suffix_bits: u6) Root {
        var here = root;
        if (here == .empty) return .empty;
        std.debug.assert(suffix_bits % 4 == 0);
        while (!here.isLeaf()) {
            const h = self.header(here);
            if (h.shift < suffix_bits) break;
            const bit = digit(key, h.shift);
            if (h.bitmap & bit == 0 or self.keyOf(here) != above(key, h.shift)) return .empty;
            here = self.child(here, h.index(bit));
        }
        return if (self.keyOf(here) >> suffix_bits == key >> suffix_bits) here else .empty;
    }

    fn fill(self: *const Arena, root: Root, start: u64, last: u64, out: []u64) void {
        const key = self.keyOf(root);
        if (key > last) return;
        if (root.isLeaf()) {
            if (key >= start) out[@intCast(key - start)] = self.words[root.offset() + 1];
            return;
        }
        const h = self.header(root);
        if (key < above(start, h.shift)) return;
        const first = if (start <= key) 0 else h.index(digit(start, h.shift));
        const final = digit(last, h.shift);
        const end = if (above(last, h.shift) > key)
            @popCount(h.bitmap)
        else
            h.index(final) + @as(usize, @intFromBool(h.bitmap & final != 0));
        for (first..end) |i| self.fill(self.child(root, i), start, last, out);
    }

    pub fn range(self: *const Arena, root: Root, start: u64, out: []u64) error{InvalidStreamRange}!void {
        if (out.len == 0) return;
        const last = std.math.add(u64, start, out.len - 1) catch return error.InvalidStreamRange;
        @memset(out, 0);
        if (root != .empty) self.fill(root, start, last, out);
    }

    pub fn before(self: *const Arena, root: Root, key: u64) Summary {
        var result: Summary = .{};
        var here = root;
        while (here != .empty) {
            const head = self.keyOf(here);
            const edge = if (here.isLeaf()) key else above(key, self.header(here).shift);
            if (head < edge) {
                const all = self.summary(here);
                result.count += all.count;
                result.mass += all.mass;
                break;
            }
            if (head > edge or here.isLeaf()) break;
            const h = self.header(here);
            const bit = digit(key, h.shift);
            const index = h.index(bit);
            for (0..index) |i| {
                const part = self.summary(self.child(here, i));
                result.count += part.count;
                result.mass += part.mass;
            }
            if (h.bitmap & bit == 0) break;
            here = self.child(here, index);
        }
        return result;
    }

    pub fn missing(self: *const Arena, root: Root, key: u64, suffix_bits: u7, rank: u64) ?u64 {
        std.debug.assert(suffix_bits <= 64 and suffix_bits % 4 == 0);
        const last = if (suffix_bits == 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(suffix_bits)) - 1;
        var base = key & ~last;
        var here = if (suffix_bits == 64) root else self.prefix(root, key, @intCast(suffix_bits));
        const count = self.summary(here).count;
        if (rank > last or count > last - rank) return null;
        var rest = rank;
        var bits = suffix_bits;
        while (here != .empty) {
            bits -= 4;
            const size = @as(u64, 1) << @intCast(bits);
            for (0..16) |_| {
                const slot = self.prefix(here, base, @intCast(bits));
                const holes = size - self.summary(slot).count;
                if (rest < holes) {
                    here = slot;
                    break;
                }
                rest -= holes;
                base += size;
            } else unreachable;
        }
        return base + rest;
    }

    pub fn select(self: *const Arena, root: Root, rank: u64) ?Entry {
        if (rank >= self.summary(root).mass) return null;
        var rest = rank;
        var here = root;
        while (!here.isLeaf()) {
            const width = self.header(here).width() - 3;
            for (0..width) |i| {
                const next = self.child(here, i);
                const weight = self.summary(next).mass;
                if (rest < weight) {
                    here = next;
                    break;
                }
                rest -= weight;
            } else unreachable;
        }
        return .{ .key = self.keyOf(here), .value = self.words[here.offset() + 1] };
    }

    fn makeLeaf(self: *Arena, key: u64, value: u64) Error!Root {
        const leaf = try self.reserve(2, true);
        self.words[leaf.offset()..][0..2].* = .{ key, value };
        return leaf;
    }

    fn split(self: *Arena, root: Root, change: Change) Error!Root {
        const key = self.keyOf(root);
        const shift: u6 = @intCast((63 - @clz(key ^ change.key)) & 60);
        const old_bit = digit(key, shift);
        const new_bit = digit(change.key, shift);
        const leaf = try self.makeLeaf(change.key, change.after.?);
        const node = try self.reserve(5, false);
        const prior = self.summary(root);
        const h: Header = .{ .bitmap = old_bit | new_bit, .shift = shift, .count = @intCast(prior.count + 1) };
        const words = self.words[node.offset()..][0..5];
        words[0..3].* = .{ @bitCast(h), above(key, shift), change.adjust(prior.mass) };
        words[3 + h.index(old_bit)] = @backingInt(root);
        words[3 + h.index(new_bit)] = @backingInt(leaf);
        return node;
    }

    fn changed(self: *Arena, root: Root, change: Change) Error!Root {
        if (root == .empty) return self.makeLeaf(change.key, change.after.?);
        const key = self.keyOf(root);
        const shared = root.offset() < self.pinned;
        if (root.isLeaf()) {
            if (key != change.key) return self.split(root, change);
            const value = change.after orelse return .empty;
            if (shared) return self.makeLeaf(key, value);
            self.words[root.offset() + 1] = value;
            return root;
        }
        const h = self.header(root);
        if (above(change.key, h.shift) != key) return self.split(root, change);
        const bit = digit(change.key, h.shift);
        const i = h.index(bit);
        const old = if (h.bitmap & bit == 0) Root.empty else self.child(root, i);
        const remove = old.isLeaf() and change.after == null;
        if (remove and @popCount(h.bitmap) == 2) return self.child(root, 1 - i);
        var updated = h;
        if (old == .empty) updated.bitmap |= bit;
        if (remove) updated.bitmap &= ~bit;
        if (change.before == null) updated.count += 1;
        if (change.after == null) updated.count -= 1;
        const parent = if (shared or old == .empty) try self.reserve(updated.width(), false) else root;
        const next = try self.changed(old, change);
        const src = self.words[root.offset()..][0..h.width()];
        const dst = self.words[parent.offset()..][0..updated.width()];
        const index = 3 + i;
        if (parent != root) @memcpy(dst[3..index], src[3..index]);
        if (parent != root or remove) {
            const read_from = index + @as(usize, @intFromBool(old != .empty));
            const write_from = index + @as(usize, @intFromBool(next != .empty));
            std.mem.copyForwards(u64, dst[write_from..], src[read_from..]);
        }
        if (next != .empty) dst[index] = @backingInt(next);
        dst[0..3].* = .{ @bitCast(updated), key, change.adjust(src[2]) };
        return parent;
    }

    pub fn set(self: *Arena, root: *Root, key: u64, value: ?u64) Error!void {
        const old = self.get(root.*, key);
        if (old == value) return;
        const current = self.summary(root.*);
        if (old == null and current.count == std.math.maxInt(u42)) return error.TooManyKeys;
        if ((value orelse 0) > std.math.maxInt(u64) - (current.mass - (old orelse 0))) return error.MassOverflow;
        const top = self.used;
        errdefer self.used = top;
        root.* = try self.changed(root.*, .{ .key = key, .before = old, .after = value });
    }

    pub fn scratchWords(capacity: usize) usize {
        return 3 * ((capacity + 63) / 64) + 1;
    }

    fn mark(self: *const Arena, root: Root, live: []u64, branches: []u64) void {
        if (root == .empty) return;
        const off = root.offset();
        const bit = @as(u64, 1) << @as(u6, @truncate(off));
        if (live[off >> 6] & bit != 0) return;
        if (root.isLeaf()) {
            relocation.setRange(live, off, 2);
            return;
        }
        branches[off >> 6] |= bit;
        const width = self.header(root).width();
        relocation.setRange(live, off, width);
        for (0..width - 3) |i| self.mark(self.child(root, i), live, branches);
    }

    pub fn compact(self: *Arena, roots: []Root, scratch: []u64) Error!void {
        if (scratch.len < scratchWords(self.used)) return error.ShortScratch;
        const n = (self.used + 63) / 64;
        const live = scratch[0..n];
        const branches = scratch[n .. 2 * n];
        const ranks = scratch[2 * n .. 3 * n + 1];
        @memset(scratch[0 .. 2 * n], 0);
        for (roots) |root| self.mark(root, live, branches);
        const end: usize = @intCast(relocation.ranks(live, ranks));
        for (roots) |*root| root.* = root.moved(live, ranks);
        for (branches, 0..) |mask, group| {
            var bits = mask;
            while (bits != 0) : (bits &= bits - 1) {
                const i = group * 64 + @ctz(bits);
                const h: Header = @bitCast(self.words[i]);
                for (self.words[i + 3 .. i + h.width()]) |*word| {
                    const root: Root = @fromBackingInt(@intCast(word.*));
                    word.* = @backingInt(root.moved(live, ranks));
                }
            }
        }
        var dest: usize = 0;
        for (live, 0..) |mask, group| {
            var bits = mask;
            while (bits != 0) {
                const first = @ctz(bits);
                const start = group * 64 + first;
                const width = @ctz(~(bits >> @as(u6, @intCast(first))));
                std.mem.copyForwards(u64, self.words[dest..][0..width], self.words[start..][0..width]);
                dest += width;
                bits &= if (first + width == 64) 0 else @as(u64, std.math.maxInt(u64)) << @as(u6, @intCast(first + width));
            }
        }
        std.debug.assert(dest == end);
        self.pinned = if (self.pinned == self.used) end else @intCast(relocation.rankAt(live, ranks, self.pinned));
        self.used = end;
    }
};
