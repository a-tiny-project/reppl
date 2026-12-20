const std = @import("std");
const signature = @import("../root.zig").signature;
const layout = @import("layout.zig");

pub const WalkError = error{DataImageMalformed};
pub const Error = layout.Error || WalkError;

pub const max_entries: usize = @as(usize, std.math.maxInt(u8)) + 1;

pub const Counts = struct {
    entries: usize = 0,
    constructors: usize = 0,
    retained: usize = 0,
    scratch: usize = 0,

    pub fn bytes(self: Counts) usize {
        return std.mem.alignForward(usize, self.entries * @sizeOf(Entry) + self.constructors * @sizeOf(Ctor) + self.retained + self.scratch + 8 * @alignOf(Ctor), @sizeOf(u64));
    }
};

fn typedBytes(key: []const u8) usize {
    return signature.Layout.capacity(key) * (@sizeOf(signature.Node) + @sizeOf(Owner) + @sizeOf(bool) + @sizeOf(Frame)) + 4 * @alignOf(Ctor);
}

fn scratchBytes(key: []const u8) usize {
    return signature.Layout.storageBytes(key) + signature.Term.storageBytes(key) + 4 * @alignOf(Ctor);
}

pub fn measure(key: []const u8) Error!Counts {
    _ = try signature.Root.of(key);
    var result: Counts = .{ .retained = typedBytes(key), .scratch = scratchBytes(key) };
    var terms: signature.KeyTerms = .{ .key = key };
    while (try terms.next()) |spelled| {
        if (!std.mem.startsWith(u8, spelled, "data(")) continue;
        const root = try signature.Root.of(spelled);
        var prior: signature.KeyTerms = .{ .key = key };
        var duplicate = false;
        while (try prior.next()) |old| {
            if (old.ptr == spelled.ptr) break;
            if (!std.mem.startsWith(u8, old, "data(")) continue;
            const found = try signature.Root.of(old);
            if (std.mem.eql(u8, root.children[1], found.children[1])) {
                duplicate = true;
                break;
            }
        }
        if (duplicate) continue;
        if (result.entries == max_entries) return signature.refuse(Error.DataDeclarationsExceeded, result.entries, 1);
        const counts = try layout.measure(spelled);
        result.entries += 1;
        result.constructors += counts.constructors;
        result.retained += 2 * counts.bytes();
        var sorts = try signature.KeyParts.of(root.children[1], "sorts");
        while (try sorts.next()) |sort| {
            var ctors = try signature.KeyParts.of(sort, "sort");
            while (try ctors.next()) |ctor| {
                const cell = try signature.Root.of(ctor);
                result.retained += typedBytes(cell.children[0]) + signature.Layout.capacity(cell.children[0]) * @sizeOf(signature.Node) + @alignOf(signature.Node);
                result.scratch = @max(result.scratch, scratchBytes(cell.children[0]));
            }
        }
    }
    return result;
}

pub fn workspaceBytes(key: []const u8) Error!usize {
    return (try measure(key)).bytes();
}

pub fn check(allocator: std.mem.Allocator, key: []const u8, mode: signature.Mode, wides: bool) Error!void {
    _ = try measure(key);
    try signature.tensorsCross(allocator, key);
    const boundary = try signature.layoutOf(allocator, key);
    defer boundary.deinit(allocator);
    var terms: signature.KeyTerms = .{ .key = key };
    while (try terms.next()) |spelled| {
        if (!std.mem.startsWith(u8, spelled, "data(")) continue;
        try layout.Declaration.validate(allocator, spelled, mode);
        if (wides and mode != .wide) try layout.Declaration.validate(allocator, spelled, .wide);
    }
}

pub const Owner = struct { entry: u8, sort: u8 };

pub const Words = struct {
    words: []const u64,
    widened: ?*const Ctor = null,

    pub fn lane(self: Words, at: u64) usize {
        const index: usize = @intCast(at);
        return if (self.widened) |c| c.place(at).index else index;
    }

    fn word(self: Words, at: u64) u64 {
        return self.words[self.lane(at)];
    }
};

const Frame = struct { at: usize, base: u64, next: u64 = 0 };

pub const Typed = struct {
    layout: signature.Layout = .{},
    owners: []Owner = &.{},
    holds: []bool = &.{},
    frames: []Frame = &.{},

    pub fn holdsData(self: *const Typed) bool {
        return self.layout.len > 0 and self.holds[0];
    }

    pub fn each(self: *const Typed, words: Words, context: anytype) WalkError!void {
        if (!self.holdsData()) return;
        var depth: usize = 1;
        self.frames[0] = .{ .at = 0, .base = 0 };
        const nodes = self.layout.nodes[0..self.layout.len];
        while (depth > 0) {
            const frame = &self.frames[depth - 1];
            const node = nodes[frame.at];
            if (!self.holds[frame.at]) {
                depth -= 1;
                continue;
            }
            var child: ?Frame = null;
            switch (node.tag) {
                .data => {
                    try context.lane(frame.base, self.owners[frame.at]);
                    depth -= 1;
                },
                .product => {
                    const left = nodes[frame.at + 1];
                    child = switch (frame.next) {
                        0 => .{ .at = frame.at + 1, .base = frame.base },
                        1 => .{ .at = frame.at + 1 + left.span, .base = frame.base + left.lanes },
                        else => null,
                    };
                    frame.next += 1;
                    if (child == null) depth -= 1;
                },
                .sum => {
                    const left = nodes[frame.at + 1];
                    child = switch (words.word(frame.base)) {
                        0 => .{ .at = frame.at + 1, .base = frame.base + 1 },
                        1 => .{ .at = frame.at + 1 + left.span, .base = frame.base + 1 + left.lanes },
                        else => return WalkError.DataImageMalformed,
                    };
                    depth -= 1;
                },
                .tensor => {
                    if (frame.next == node.count) {
                        depth -= 1;
                        continue;
                    }
                    child = .{ .at = frame.at + 1, .base = frame.base + frame.next * nodes[frame.at + 1].lanes };
                    frame.next += 1;
                },
                .unit, .boolean, .natural, .real, .coordinate => depth -= 1,
            }
            if (child) |next| {
                self.frames[depth] = next;
                depth += 1;
            }
        }
    }
};

pub const Ctor = struct {
    linear: layout.Constructor,
    held: layout.Constructor,
    field: Typed,
    wide: ?signature.Layout,
    paired: bool,

    pub fn place(self: *const Ctor, at: u64) signature.Layout.Place {
        return self.field.layout.place(&self.wide.?, at);
    }

    pub fn words(self: *const Ctor, field: []const u64, held: bool) Words {
        return .{ .words = field, .widened = if (held and self.paired) self else null };
    }
};

pub const Entry = struct {
    sorts_key: []const u8,
    base: u64,
    first: usize,
    count: usize,
    sort_count: u8,
};

pub const Closure = struct {
    entries: []Entry = &.{},
    len: usize = 0,
    ctors: []Ctor = &.{},
    ctor_len: usize = 0,
    tags: u64 = 0,
    outer: Typed = .{},

    pub fn init(self: *Closure, key: []const u8, mode: signature.Mode, wides: bool, workspace: []align(@alignOf(Ctor)) u8) Error!void {
        const size = try measure(key);
        const required = size.bytes();
        if (workspace.len < required)
            return signature.refuse(Error.DataWorkspaceTooSmall, workspace.len, required - workspace.len);
        var memory = std.heap.FixedBufferAllocator.init(workspace);
        const allocator = memory.allocator();
        self.entries = try allocator.alloc(Entry, size.entries);
        self.ctors = try allocator.alloc(Ctor, size.constructors);
        self.len = 0;
        self.ctor_len = 0;
        self.tags = 0;
        try signature.tensorsCross(allocator, key);
        try self.close(allocator, key, mode);
        for (self.ctors[0..self.ctor_len]) |*held| {
            try self.typeOf(allocator, &held.field, held.linear.field);
            held.paired = held.held.field_lanes != held.linear.field_lanes;
            held.wide = if (held.paired or wides) try signature.layoutIn(allocator, held.held.field, .wide) else null;
        }
        try self.typeOf(allocator, &self.outer, key);
    }

    fn close(self: *Closure, allocator: std.mem.Allocator, key: []const u8, mode: signature.Mode) Error!void {
        var terms: signature.KeyTerms = .{ .key = key };
        while (try terms.next()) |spelled| {
            if (std.mem.startsWith(u8, spelled, "data(")) _ = try self.append(allocator, spelled, mode);
        }
    }

    fn append(self: *Closure, allocator: std.mem.Allocator, key: []const u8, mode: signature.Mode) Error!?usize {
        const root = try signature.Root.of(key);
        if (self.index(root.children[1]) != null) return null;
        const linear = try layout.Declaration.parse(allocator, key);
        const held = try layout.Declaration.parseIn(allocator, key, mode);
        std.debug.assert(held.constructor_count == linear.constructor_count);
        if (self.len == max_entries) return signature.refuse(Error.DataDeclarationsExceeded, self.len, 1);
        std.debug.assert(self.ctor_len + linear.constructor_count <= self.ctors.len);
        self.entries[self.len] = .{
            .sorts_key = linear.sorts_key,
            .base = self.tags,
            .first = self.ctor_len,
            .count = linear.constructor_count,
            .sort_count = linear.sort_count,
        };
        for (linear.slice(), held.slice(), self.ctors[self.ctor_len..][0..linear.constructor_count]) |flat, wide, *into| {
            into.linear = flat;
            into.held = wide;
        }
        self.ctor_len += linear.constructor_count;
        self.tags += linear.constructor_count;
        self.len += 1;
        return self.len - 1;
    }

    fn typeOf(self: *const Closure, allocator: std.mem.Allocator, typed: *Typed, key: []const u8) Error!void {
        typed.layout = try signature.layoutOf(allocator, key);
        typed.owners = try allocator.alloc(Owner, typed.layout.len);
        typed.holds = try allocator.alloc(bool, typed.layout.len);
        typed.frames = try allocator.alloc(Frame, typed.layout.len);
        const term = try signature.Term.parse(allocator, key);
        defer term.deinit(allocator);
        const nodes = typed.layout.nodes[0..typed.layout.len];
        var at = nodes.len;
        while (at > 0) {
            at -= 1;
            typed.holds[at] = false;
            for (nodes[at..][0..nodes[at].span]) |node| {
                if (node.tag == .data) typed.holds[at] = true;
            }
            if (nodes[at].tag == .data) {
                const found = term.starting(nodes[at].start) orelse return Error.MalformedModule;
                typed.owners[at] = try self.ownerOf(&term, key, found);
            }
        }
    }

    fn ownerOf(self: *const Closure, term: *const signature.Term, key: []const u8, node: usize) Error!Owner {
        const digits = term.text(key, term.child(node, 0) orelse return Error.MalformedModule);
        const sorts = term.text(key, term.child(node, 1) orelse return Error.MalformedModule);
        const entry = self.index(sorts) orelse return Error.MalformedModule;
        const value = std.fmt.parseUnsigned(u64, digits, 10) catch layout.max_sorts;
        const sort: u8 = if (value >= self.entries[entry].sort_count) layout.empty_sort else @intCast(value);
        return .{ .entry = @intCast(entry), .sort = sort };
    }

    pub fn index(self: *const Closure, sorts_key: []const u8) ?usize {
        for (self.entries[0..self.len], 0..) |entry, at| {
            if (std.mem.eql(u8, entry.sorts_key, sorts_key)) return at;
        }
        return null;
    }

    pub fn owner(self: *const Closure, tag: u64) ?usize {
        for (self.entries[0..self.len], 0..) |entry, at| {
            if (tag >= entry.base and tag - entry.base < entry.count) return at;
        }
        return null;
    }

    pub fn ctor(self: *const Closure, entry: usize, local: u64) ?*const Ctor {
        const held = &self.entries[entry];
        if (local >= held.count) return null;
        return &self.ctors[held.first + @as(usize, @intCast(local))];
    }
};

const inner = "data(0,sorts(sort(ctor(nat,children()),ctor(unit,children()))))";
const outer = "data(0,sorts(sort(ctor(" ++ inner ++ ",children()),ctor(unit,children(0,0)))))";

const Collect = struct {
    lanes: [64]u64 = undefined,
    owners: [64]Owner = undefined,
    len: usize = 0,

    pub fn lane(self: *Collect, at: u64, held: Owner) WalkError!void {
        self.lanes[self.len] = at;
        self.owners[self.len] = held;
        self.len += 1;
    }
};

fn closureOf(allocator: std.mem.Allocator, key: []const u8) !*const Closure {
    const held = try allocator.create(Closure);
    held.* = .{};
    const words = try allocator.alloc(u64, std.math.divCeil(usize, try workspaceBytes(key), @sizeOf(u64)) catch unreachable);
    try held.init(key, .linear, false, std.mem.sliceAsBytes(words));
    return held;
}

fn distinctKeys(writer: *std.Io.Writer, first: usize, count: usize) !void {
    if (count == 1) return writer.print("data(0,sorts(sort(ctor(index({d}),children()))))", .{first + 1});
    const left = count / 2;
    try writer.writeAll("product(");
    try distinctKeys(writer, first, left);
    try writer.writeByte(',');
    try distinctKeys(writer, first + left, count - left);
    try writer.writeByte(')');
}
