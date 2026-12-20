const std = @import("std");
const choir = @import("choir");

const data_layout = @import("data/layout.zig");
const dialect = @import("dialect.zig");
const operation_table = @import("operations.zig");
const weight_owner = @import("weight.zig");

const ir = choir.ir;

pub const max_components: usize = 16;

pub const max_type_bytes: usize = max_type_syntax_bytes;

pub const key_excerpt_bytes: usize = @import("operation_abi.zig").key_excerpt_bytes;

pub const max_type_syntax_bytes: usize = std.math.maxInt(u16);
pub const max_literal_lanes: usize = 1024;
pub const max_literal_bytes: usize = 12 * max_literal_lanes;
pub const max_literal_nodes: usize = 2048;
pub const max_literal_depth: usize = 64;
pub const max_literal_operations: usize = 4096;

pub const Error = std.mem.Allocator.Error || error{
    LiteralLanesExceeded,
    LiteralBytesExceeded,
    LiteralNodesExceeded,
    LiteralDepthExceeded,
    LiteralOperationsExceeded,

    MalformedModule,
    ResultTypeNotCarried,
    NestingDepthExceeded,
    ValueLanesExceeded,
    TypeKeyTooLong,
    DataConstructorsExceeded,
    DataDeclarationsExceeded,
    DataWorkspaceTooSmall,
    TypeSyntaxBytesExceeded,
    TypeSyntaxNodesExceeded,
    TypeSyntaxDepthExceeded,
    TypeNodesExceeded,
    RankExceeded,
    AtomsExceeded,
    ShapeOverflow,
};

pub const LiteralUse = struct {
    lanes: usize = 0,
    bytes: usize = 0,
    nodes: usize = 0,
    depth: usize = 0,
    operations: usize = 0,

    fn charge(count: *usize, limit: usize, request: u64, err: Error) Error!void {
        std.debug.assert(count.* <= limit);
        if (request > limit - count.*) return refuse(err, count.*, request);
        count.* += @intCast(request);
    }

    fn lebBytes(value: u64) usize {
        return @max(1, (64 - @clz(value) + 6) / 7);
    }

    fn payload(attr: ir.Attribute) Error!usize {
        if (attr.cast(ir.Attribute.FloatAttr) != null) return 10;
        if (attr.cast(ir.Attribute.BoolAttr) != null) return 2;
        if (attr.cast(ir.Attribute.IntegerAttr)) |integer| {
            const magnitude: u64 = @intCast(if (integer.value < 0) -(integer.value + 1) else integer.value);
            const signed_bytes = @max(1, (64 - @clz(magnitude) + 7) / 7);
            return 3 + @max(8, signed_bytes);
        }
        if (attr.cast(ir.Attribute.ArrayAttr)) |array| return 1 + lebBytes(array.values.len);
        return error.MalformedModule;
    }

    fn seeDepth(self: *LiteralUse, depth: usize) Error!void {
        if (depth > max_literal_depth) return refuse(error.LiteralDepthExceeded, 0, depth);
        self.depth = @max(self.depth, depth);
    }

    fn attributes(self: *LiteralUse, root: ir.Attribute) Error!void {
        const Frame = struct { items: []const ir.Attribute, next: usize };
        var frames: [max_literal_depth]Frame = undefined;
        var depth: usize = 1;
        var pending = root;
        for (0..max_literal_nodes) |_| {
            try charge(&self.bytes, max_literal_bytes, try payload(pending), error.LiteralBytesExceeded);
            const floating = pending.cast(ir.Attribute.FloatAttr) != null;
            try self.seeDepth(depth + @intFromBool(floating));
            try charge(&self.nodes, max_literal_nodes, if (floating) 3 else 1, error.LiteralNodesExceeded);
            if (pending.cast(ir.Attribute.ArrayAttr)) |array| {
                if (array.values.len != 0) {
                    try self.seeDepth(depth + 1);
                    frames[depth - 1] = .{ .items = array.values, .next = 1 };
                    pending = array.values[0];
                    depth += 1;
                    continue;
                }
            }
            while (depth > 1) {
                const frame = &frames[depth - 2];
                if (frame.next < frame.items.len) {
                    pending = frame.items[frame.next];
                    frame.next += 1;
                    break;
                }
                depth -= 1;
            }
            if (depth == 1) return;
        }
        return refuse(error.LiteralNodesExceeded, self.nodes, 1);
    }

    pub fn add(self: *LiteralUse, lanes: u64, root: ir.Attribute) Error!void {
        try charge(&self.lanes, max_literal_lanes, lanes, error.LiteralLanesExceeded);
        try charge(&self.operations, max_literal_operations, if (lanes == 0) 1 else @max(11, 1 + 4 * lanes), error.LiteralOperationsExceeded);
        try self.attributes(root);
    }
};

pub const Count = struct { in_use: u64, request: u64 };

pub var refused: ?Count = null;

pub const Uncarried = struct { key: []const u8, term: []const u8 };

pub var uncarried: ?Uncarried = null;

pub fn notCarried(key: []const u8, term: []const u8) Error {
    std.debug.assert(within(key, term));
    uncarried = .{ .key = key, .term = term };
    return Error.ResultTypeNotCarried;
}

pub fn widenUncarried(key: []const u8) void {
    const held = uncarried orelse return;
    if (within(key, held.term)) uncarried = .{ .key = key, .term = held.term };
}

fn within(key: []const u8, term: []const u8) bool {
    const start = @intFromPtr(key.ptr);
    const at = @intFromPtr(term.ptr);
    return at >= start and at - start <= key.len and term.len <= key.len - (at - start);
}

pub fn refuse(err: anytype, in_use: u64, request: u64) @TypeOf(err) {
    refused = .{ .in_use = in_use, .request = request };
    return err;
}

fn literalType(allocator: std.mem.Allocator, term: *const Term, key: []const u8) Error!void {
    var index: usize = 0;
    for (0..term.len) |_| {
        if (index == term.len) return;
        if (term.head(index)) |named| switch (named) {
            .product => index += 1,
            .tensor => {
                const shape = try term.shape(allocator, key, index);
                shape.deinit(allocator);
                index += 2;
            },
            .index => {
                const shape = try term.shape(allocator, key, index);
                shape.deinit(allocator);
                index += term.nodes[index].span;
            },
            else => return Error.MalformedModule,
        } else {
            const literal = if (term.leaf(index)) |found|
                found == .bool or found == .nat
            else if (term.real(index)) |numeric| numeric.literal() else false;
            if (!literal) return Error.MalformedModule;
            index += 1;
        }
    }
    if (index != term.len) return Error.MalformedModule;
}

const LiteralTask = struct {
    node: usize,
    attr: ir.Attribute,
    shape: ?Shape = null,
    axis: usize = 0,
};

const LiteralFrame = struct {
    child: LiteralTask,
    items: []const ir.Attribute,
    next: usize,
    right: ?usize = null,
};

pub fn literalWords(backing: std.mem.Allocator, key: []const u8, root: ir.Attribute, words: *[max_literal_lanes]i64) Error![]const i64 {
    var arena = std.heap.ArenaAllocator.init(backing);
    defer arena.deinit();
    const allocator = arena.allocator();
    try externalKey(key);
    const term = try Term.parse(allocator, key);
    defer term.deinit(allocator);
    try literalType(allocator, &term, key);
    var frames: [max_literal_depth]LiteralFrame = undefined;
    var depth: usize = 0;
    var task = LiteralTask{ .node = 0, .attr = root };
    var count: usize = 0;
    const steps = max_literal_nodes * (2 * term.len + 1);
    for (0..steps) |_| {
        if (task.shape) |shape| {
            if (task.axis == shape.rank) {
                task.shape = null;
                continue;
            }
            const array = task.attr.cast(ir.Attribute.ArrayAttr) orelse return Error.MalformedModule;
            if (array.values.len != shape.extents[task.axis]) return Error.MalformedModule;
            if (array.values.len != 0) {
                if (depth == frames.len) return refuse(Error.LiteralDepthExceeded, depth, 1);
                task.axis += 1;
                frames[depth] = .{ .child = task, .items = array.values, .next = 1 };
                depth += 1;
                task.attr = array.values[0];
                continue;
            }
        } else if (term.head(task.node)) |named| switch (named) {
            .tensor => {
                task.shape = try term.shape(allocator, key, task.node);
                task.node += 2;
                task.axis = 0;
                continue;
            },
            .product => {
                const right = term.child(task.node, 1) orelse return Error.MalformedModule;
                const array = task.attr.cast(ir.Attribute.ArrayAttr) orelse return Error.MalformedModule;
                if (array.values.len != 2) return Error.MalformedModule;
                if (depth == frames.len) return refuse(Error.LiteralDepthExceeded, depth, 1);
                task.node += 1;
                frames[depth] = .{ .child = task, .items = array.values, .next = 1, .right = right };
                depth += 1;
                task.attr = array.values[0];
                continue;
            },
            .index => {
                const extents = try term.shape(allocator, key, task.node);
                const array = task.attr.cast(ir.Attribute.ArrayAttr) orelse return Error.MalformedModule;
                if (array.values.len != extents.rank) return Error.MalformedModule;
                for (array.values, extents.axes()) |attr, extent| {
                    const integer = attr.cast(ir.Attribute.IntegerAttr) orelse return Error.MalformedModule;
                    const value = integer.getValue();
                    if (value < 0 or @as(u64, @intCast(value)) >= extent) return Error.MalformedModule;
                    if (count == words.len) return refuse(Error.LiteralLanesExceeded, count, 1);
                    words[count] = value;
                    count += 1;
                }
            },
            else => return Error.MalformedModule,
        } else {
            const word: i64 = if (term.leaf(task.node)) |found| switch (found) {
                .bool => boolean: {
                    const attr = task.attr.cast(ir.Attribute.BoolAttr) orelse return Error.MalformedModule;
                    break :boolean @intFromBool(attr.getValue());
                },
                .nat => natural: {
                    const attr = task.attr.cast(ir.Attribute.IntegerAttr) orelse return Error.MalformedModule;
                    if (attr.getValue() < 0) return Error.MalformedModule;
                    break :natural attr.getValue();
                },
                .unit, .atom => return Error.MalformedModule,
            } else real: {
                const attr = task.attr.cast(ir.Attribute.FloatAttr) orelse return Error.MalformedModule;
                if (attr.width != 64) return Error.MalformedModule;
                break :real @bitCast(attr.getValue());
            };
            if (count == words.len) return refuse(Error.LiteralLanesExceeded, count, 1);
            words[count] = word;
            count += 1;
        }
        var advanced = false;
        for (0..max_literal_depth) |_| {
            if (depth == 0) return words[0..count];
            const frame = &frames[depth - 1];
            if (frame.next == frame.items.len) {
                depth -= 1;
                continue;
            }
            task = frame.child;
            if (frame.right) |right| task.node = right;
            task.attr = frame.items[frame.next];
            frame.next += 1;
            advanced = true;
            break;
        }
        if (!advanced) return words[0..count];
    }
    return Error.MalformedModule;
}

pub fn product(left: u64, right: u64) Error!u64 {
    return std.math.mul(u64, left, right) catch Error.ShapeOverflow;
}

pub fn total(left: u64, right: u64) Error!u64 {
    return std.math.add(u64, left, right) catch Error.ShapeOverflow;
}

pub fn hostSize(value: u64) Error!usize {
    return std.math.cast(usize, value) orelse Error.ShapeOverflow;
}

pub fn bytesOf(lanes: u64) Error!u64 {
    return product(lanes, @sizeOf(u64));
}

pub const Shape = struct {
    extents: []u64 = &.{},
    rank: usize = 0,

    pub fn parse(allocator: std.mem.Allocator, text: []const u8) Error!Shape {
        var shape = Shape{};
        if (text.len == 0) return shape;
        const rank = std.mem.countScalar(u8, text, 'x') + 1;
        shape.extents = try allocator.alloc(u64, rank);
        errdefer shape.deinit(allocator);
        var extents = std.mem.splitScalar(u8, text, 'x');
        var count: u64 = 1;
        while (extents.next()) |digits| {
            std.debug.assert(shape.rank < rank);
            const leading_zero = digits.len > 1 and digits[0] == '0';
            if (digits.len == 0 or leading_zero) return Error.MalformedModule;
            for (digits) |char| if (!std.ascii.isDigit(char)) return Error.MalformedModule;
            const extent = std.fmt.parseUnsigned(u64, digits, 10) catch |err| return switch (err) {
                error.Overflow => Error.ShapeOverflow,
                error.InvalidCharacter => Error.MalformedModule,
            };
            if (extent != 0) count = try product(count, extent);
            shape.extents[shape.rank] = extent;
            shape.rank += 1;
        }
        return shape;
    }

    pub fn deinit(self: *const Shape, allocator: std.mem.Allocator) void {
        allocator.free(self.extents);
    }

    pub fn axes(self: *const Shape) []const u64 {
        return self.extents[0..self.rank];
    }

    pub fn entries(self: *const Shape) u64 {
        return productOf(self.axes());
    }

    pub fn stride(self: *const Shape, axis: usize) u64 {
        std.debug.assert(axis < self.rank);
        return productOf(self.axes()[axis + 1 ..]);
    }

    fn productOf(extents: []const u64) u64 {
        for (extents) |extent| if (extent == 0) return 0;
        var count: u64 = 1;
        for (extents) |extent| count *= extent;
        return count;
    }

    pub fn position(self: *const Shape, coordinates: []const u64) ?u64 {
        if (coordinates.len != self.rank) return null;
        var at: u64 = 0;
        for (self.axes(), coordinates) |extent, coordinate| {
            if (coordinate >= extent) return null;
            at = at * extent + coordinate;
        }
        return at;
    }
};

pub fn indexOf(allocator: std.mem.Allocator, key: []const u8) Error!?Shape {
    const root = try Root.of(key);
    if (!root.is(.index)) return null;
    return try Shape.parse(allocator, root.children[0]);
}

pub const Tensor = struct { shape: Shape, element: []const u8 };

pub fn tensorOf(allocator: std.mem.Allocator, key: []const u8) Error!?Tensor {
    const root = try Root.of(key);
    if (!root.is(.tensor)) return null;
    return .{ .shape = try Shape.parse(allocator, root.children[0]), .element = root.children[1] };
}

pub fn numericLiteralValid(allocator: std.mem.Allocator, op: *ir.Operation) Error!?bool {
    const name = op.name.name;
    const tensor = std.mem.eql(u8, name, "church.tensor");
    if (!tensor and !std.mem.eql(u8, name, "church.real") and
        !std.mem.eql(u8, name, "church.nnreal") and
        !std.mem.eql(u8, name, "church.positive") and
        !std.mem.eql(u8, name, "church.interval")) return null;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const key = try keyOf(result);
    if (!tensor) {
        const numeric = Numeric.of(key) orelse return Error.MalformedModule;
        const attr = op.getAttrAs(ir.Attribute.FloatAttr, "value") orelse return Error.MalformedModule;
        if (attr.width != 64) return Error.MalformedModule;
        return numeric.admits(@bitCast(attr.getValue()));
    }
    const attr = op.getAttr("entries") orelse return Error.MalformedModule;
    var encoded: [max_literal_lanes]i64 = undefined;
    const words = try literalWords(allocator, key, attr, &encoded);
    var unsigned: [max_literal_lanes]u64 = undefined;
    for (words, unsigned[0..words.len]) |word, *to| to.* = @bitCast(word);
    const layout = try layoutOf(allocator, key);
    defer layout.deinit(allocator);
    return layout.admits(unsigned[0..words.len]);
}

pub const Kind = enum(u8) { boolean = 0, natural = 1, real = 2, exponent = 3 };

pub const Mode = enum { wide, linear };

pub const Numeric = operation_table.Domain;

pub const Node = struct {
    tag: Tag,
    span: usize = 1,
    lanes: u64 = 0,
    count: u64 = 0,
    checked: bool = false,
    numeric: Numeric = .real,
    start: u16 = 0,

    pub const Tag = enum(u8) { unit, boolean, natural, real, coordinate, product, sum, tensor, data };
};

pub const Layout = struct {
    nodes: []Node = &.{},
    len: usize = 0,
    lanes: u64 = 0,

    pub fn capacity(key: []const u8) usize {
        return Term.capacity(key) + 2 * std.mem.countScalar(u8, key, 'x');
    }

    pub fn storageBytes(key: []const u8) usize {
        return capacity(key) * @sizeOf(Node) + Term.storageBytes(key) + (key.len + 1) / 2 * @sizeOf(u64) + 3 * @alignOf(usize);
    }

    pub fn deinit(self: *const Layout, allocator: std.mem.Allocator) void {
        allocator.free(self.nodes);
    }

    pub fn clone(self: *const Layout, allocator: std.mem.Allocator) Error!Layout {
        return .{ .nodes = try allocator.dupe(Node, self.nodes[0..self.len]), .len = self.len, .lanes = self.lanes };
    }

    fn push(self: *Layout, node: Node) Error!void {
        std.debug.assert(self.len < self.nodes.len);
        self.nodes[self.len] = node;
        self.len += 1;
    }

    pub fn holdsReal(self: *const Layout) bool {
        for (self.nodes[0..self.len]) |node| if (node.tag == .real) return true;
        return false;
    }

    pub fn holdsData(self: *const Layout) bool {
        for (self.nodes[0..self.len]) |node| if (node.tag == .data) return true;
        return false;
    }

    pub fn bearing(self: *const Layout) bool {
        var width: u64 = 0;
        for (self.nodes[0..self.len]) |node| {
            width += switch (node.tag) {
                .tensor => return true,
                .real => if (node.numeric == .nnreal or node.numeric == .positive) @as(u64, 2) else 1,
                .boolean, .natural, .coordinate, .sum, .data => 1,
                .unit, .product => 0,
            };
            if (width > max_components) return true;
        }
        return false;
    }

    pub const Place = struct {
        index: usize,
        kind: Kind,
        paired: bool = false,
    };

    pub fn place(self: *const Layout, target: *const Layout, lane: u64) Place {
        std.debug.assert(lane < self.lanes and self.len == target.len and self.lanes <= target.lanes);
        var at: usize = 0;
        var base: u64 = 0;
        var offset = lane;
        while (true) {
            const node = self.nodes[at];
            switch (node.tag) {
                .product, .sum => {
                    if (node.tag == .sum) {
                        if (offset == 0) return .{ .index = @intCast(base), .kind = .boolean };
                        offset -= 1;
                        base += 1;
                    }
                    const left = self.nodes[at + 1];
                    if (offset < left.lanes) at += 1 else {
                        offset -= left.lanes;
                        base += target.nodes[at + 1].lanes;
                        at += 1 + left.span;
                    }
                },
                .tensor => {
                    at += 1;
                    const width = self.nodes[at].lanes;
                    base += offset / width * target.nodes[at].lanes;
                    offset %= width;
                },
                .boolean => return .{ .index = @intCast(base), .kind = .boolean },
                .natural, .coordinate, .data => return .{ .index = @intCast(base), .kind = .natural },
                .real => return .{
                    .index = @intCast(base + offset),
                    .kind = if (offset == 1) .exponent else .real,
                    .paired = offset == 0 and target.nodes[at].lanes == 2,
                },
                .unit => unreachable,
            }
        }
    }

    pub fn flat(self: *const Layout) Error!Flat {
        if (self.lanes > max_components) return refuse(Error.ValueLanesExceeded, 0, self.lanes);
        var result = Flat{};
        for (0..@intCast(self.lanes)) |lane| {
            result.kinds[lane] = self.place(self, lane).kind;
            result.len += 1;
        }
        return result;
    }

    pub fn admits(self: *const Layout, words: []const u64) bool {
        if (words.len != self.lanes) return false;
        var lane: usize = 0;
        while (lane < words.len) {
            var at: usize = 0;
            var base: usize = 0;
            while (true) {
                const node = self.nodes[at];
                if (!node.checked) {
                    lane = base + @as(usize, @intCast(node.lanes));
                    break;
                }
                switch (node.tag) {
                    .product, .sum => {
                        const left = self.nodes[at + 1];
                        if (node.tag == .sum) {
                            const tag = words[base];
                            if (tag > 1) return false;
                            if (lane == base) {
                                lane += 1;
                                break;
                            }
                            base += 1;
                            const on_left = lane - base < left.lanes;
                            if (on_left != (tag == 0)) {
                                const start = if (on_left) base else base + @as(usize, @intCast(left.lanes));
                                const width = if (on_left) left.lanes else self.nodes[at + 1 + left.span].lanes;
                                const end = start + @as(usize, @intCast(width));
                                if (!std.mem.allEqual(u64, words[start..end], 0)) return false;
                                lane = end;
                                break;
                            }
                        }
                        if (lane - base < left.lanes) {
                            at += 1;
                        } else {
                            base += @intCast(left.lanes);
                            at += 1 + left.span;
                        }
                    },
                    .tensor => {
                        at += 1;
                        const width: usize = @intCast(self.nodes[at].lanes);
                        base += (lane - base) / width * width;
                    },
                    .boolean => {
                        if (words[lane] > 1) return false;
                        lane += 1;
                        break;
                    },
                    .real => {
                        std.debug.assert(node.lanes == 1);
                        if (!node.numeric.admits(words[lane])) return false;
                        lane += 1;
                        break;
                    },
                    .coordinate => {
                        if (words[lane] >= node.count) return false;
                        lane += 1;
                        break;
                    },
                    .unit, .natural, .data => unreachable,
                }
            }
        }
        return true;
    }
};

pub const Flat = struct {
    kinds: [max_components]Kind = undefined,
    len: usize = 0,

    pub fn slice(self: *const Flat) []const Kind {
        return self.kinds[0..self.len];
    }

    pub fn wide(self: *const Flat, at: usize) bool {
        return at + 1 < self.len and self.kinds[at + 1] == .exponent;
    }

    pub fn of(allocator: std.mem.Allocator, key: []const u8, mode: Mode) Error!Flat {
        const layout = try layoutIn(allocator, key, mode);
        defer layout.deinit(allocator);
        return layout.flat();
    }
};

pub const Atoms = struct {
    names: [][]const u8 = &.{},
    len: usize = 0,

    pub fn deinit(self: *const Atoms, allocator: std.mem.Allocator) void {
        allocator.free(self.names);
    }

    pub fn index(self: *const Atoms, name: []const u8) ?u64 {
        const at = self.place(name);
        if (at == self.len or !std.mem.eql(u8, self.names[at], name)) return null;
        return at;
    }

    pub fn slice(self: *const Atoms) []const []const u8 {
        return self.names[0..self.len];
    }

    fn insert(self: *Atoms, allocator: std.mem.Allocator, name: []const u8) Error!void {
        const at = self.place(name);
        if (at < self.len and std.mem.eql(u8, self.names[at], name)) return;
        if (self.len == self.names.len) self.names = try allocator.realloc(self.names, self.len + 1);
        std.mem.copyBackwards(
            []const u8,
            self.names[at + 1 .. self.len + 1],
            self.names[at..self.len],
        );
        self.names[at] = name;
        self.len += 1;
    }

    fn place(self: *const Atoms, name: []const u8) usize {
        return std.sort.lowerBound([]const u8, self.slice(), name, compare);
    }

    fn compare(name: []const u8, item: []const u8) std.math.Order {
        return std.mem.order(u8, name, item);
    }
};

pub const Signature = struct {
    argument_key: []const u8,
    value_key: []const u8,
    looped: bool,
    applied: bool,
    arguments: Layout,
    value: Layout,
    answer_lanes: u64,
    atoms: Atoms,

    pub fn deinit(self: *const Signature, allocator: std.mem.Allocator) void {
        self.arguments.deinit(allocator);
        self.value.deinit(allocator);
        self.atoms.deinit(allocator);
    }

    pub fn matches(self: *const Signature, argument: []const u8, answer: []const u8) bool {
        if (!std.mem.eql(u8, argument, self.argument_key)) return false;
        if (!self.looped) return std.mem.eql(u8, answer, self.value_key);
        const root = Root.of(answer) catch return false;
        return root.is(.sum) and isLeaf(root.children[0], .unit) and
            std.mem.eql(u8, root.children[1], self.value_key);
    }
};

pub fn programOf(module: *ir.Operation) Error!*ir.Operation {
    const region = module.getRegion(0) orelse return Error.MalformedModule;
    const block = region.getEntryBlock() orelse return Error.MalformedModule;
    var operations = block.getOperations();
    const op = operations.next() orelse return Error.MalformedModule;
    if (operations.next() != null or
        !std.mem.eql(u8, op.name.name, dialect.ChurchDialect.ProgramOp.operation_name))
    {
        return Error.MalformedModule;
    }
    return op;
}

pub fn programBlock(program: *ir.Operation) Error!*ir.Block {
    const region = program.getRegion(0) orelse return Error.MalformedModule;
    if (!region.hasOneBlock()) return Error.MalformedModule;
    return region.getEntryBlock() orelse Error.MalformedModule;
}

pub fn keyOf(value: *ir.Value) Error![]const u8 {
    return value.type.getDialectParamKey() orelse Error.MalformedModule;
}

pub const KeyLeaf = operation_table.Leaf;
pub const KeyHead = operation_table.Head;

pub fn isLeaf(key: []const u8, leaf: KeyLeaf) bool {
    return std.mem.eql(u8, key, @tagName(leaf));
}

pub fn holdsLeaf(key: []const u8, wanted: KeyLeaf) bool {
    _ = Root.of(key) catch return false;
    var at: usize = 0;
    while (at < key.len) {
        const start = at;
        while (at < key.len and key[at] != '(' and key[at] != ')' and key[at] != ',') at += 1;
        if ((at == key.len or key[at] != '(') and isLeaf(key[start..at], wanted)) return true;
        at += @intFromBool(at < key.len);
    }
    return false;
}

pub const Term = struct {
    pub const Form = enum(u8) { leaf, real, head, text };

    pub const Entry = struct {
        form: Form,
        tag: u8 = 0,
        start: u16,
        stop: u16,
        span: u16 = 1,
    };

    nodes: []Entry = &.{},
    len: usize = 0,

    pub fn capacity(key: []const u8) usize {
        return 1 + std.mem.countScalar(u8, key, '(') + std.mem.countScalar(u8, key, ',');
    }

    pub fn storageBytes(key: []const u8) usize {
        return capacity(key) * @sizeOf(Entry) + std.mem.countScalar(u8, key, '(') * @sizeOf(usize) + @alignOf(usize) - 1;
    }

    pub fn deinit(self: *const Term, allocator: std.mem.Allocator) void {
        allocator.free(self.nodes);
    }

    fn push(self: *Term, node: Entry) Error!usize {
        std.debug.assert(self.len < self.nodes.len);
        self.nodes[self.len] = node;
        self.len += 1;
        return self.len - 1;
    }

    fn word(spelled: []const u8, start: usize, stop: usize) Entry {
        const at: u16 = @intCast(start);
        const to: u16 = @intCast(stop);
        if (std.meta.stringToEnum(KeyLeaf, spelled)) |found| {
            return .{ .form = .leaf, .tag = @backingInt(found), .start = at, .stop = to };
        }
        if (Numeric.of(spelled)) |found| {
            return .{ .form = .real, .tag = @backingInt(found), .start = at, .stop = to };
        }
        return .{ .form = .text, .start = at, .stop = to };
    }

    pub fn parse(allocator: std.mem.Allocator, key: []const u8) Error!Term {
        if (key.len > max_type_syntax_bytes) return refuse(Error.TypeSyntaxBytesExceeded, 0, key.len);
        if (key.len == 0) return Error.MalformedModule;
        var term = Term{ .nodes = try allocator.alloc(Entry, capacity(key)) };
        errdefer term.deinit(allocator);
        const open = try allocator.alloc(usize, std.mem.countScalar(u8, key, '('));
        defer allocator.free(open);
        var depth: usize = 0;
        var at: usize = 0;
        while (true) {
            const start = at;
            while (at < key.len and key[at] != '(' and key[at] != ')' and key[at] != ',') at += 1;
            if (at < key.len and key[at] == '(') {
                const named = std.meta.stringToEnum(KeyHead, key[start..at]) orelse return Error.MalformedModule;
                const index = try term.push(.{ .form = .head, .tag = @backingInt(named), .start = @intCast(start), .stop = 0 });
                std.debug.assert(depth < open.len);
                open[depth] = index;
                depth += 1;
                at += 1;
                if (at == key.len or key[at] != ')') continue;
                if (operation_table.arity(named)) |fixed| {
                    if (fixed == 1) _ = try term.push(word("", at, at));
                }
            } else {
                _ = try term.push(word(key[start..at], start, at));
            }
            while (true) {
                if (at == key.len) {
                    if (depth != 0) return Error.MalformedModule;
                    return term;
                }
                if (depth == 0) return Error.MalformedModule;
                switch (key[at]) {
                    ')' => {
                        depth -= 1;
                        at += 1;
                        try term.close(open[depth], at);
                    },
                    ',' => {
                        at += 1;
                        break;
                    },
                    else => return Error.MalformedModule,
                }
            }
        }
    }

    fn close(self: *Term, index: usize, stop: usize) Error!void {
        const node = &self.nodes[index];
        node.stop = @intCast(stop);
        node.span = @intCast(self.len - index);
        const fixed = operation_table.arity(@fromBackingInt(@intCast(node.tag))) orelse return;
        if (self.count(index) != fixed) return Error.MalformedModule;
    }

    pub fn count(self: *const Term, index: usize) usize {
        var children: usize = 0;
        var at = index + 1;
        while (at < index + self.nodes[index].span) : (at += self.nodes[at].span) children += 1;
        return children;
    }

    pub fn child(self: *const Term, index: usize, which: usize) ?usize {
        var at = index + 1;
        var seen: usize = 0;
        while (at < index + self.nodes[index].span) : (at += self.nodes[at].span) {
            if (seen == which) return at;
            seen += 1;
        }
        return null;
    }

    pub fn head(self: *const Term, index: usize) ?KeyHead {
        const node = self.nodes[index];
        return if (node.form == .head) @as(KeyHead, @fromBackingInt(@intCast(node.tag))) else null;
    }

    pub fn leaf(self: *const Term, index: usize) ?KeyLeaf {
        const node = self.nodes[index];
        return if (node.form == .leaf) @as(KeyLeaf, @fromBackingInt(@intCast(node.tag))) else null;
    }

    pub fn real(self: *const Term, index: usize) ?Numeric {
        const node = self.nodes[index];
        return if (node.form == .real) @as(Numeric, @fromBackingInt(@intCast(node.tag))) else null;
    }

    pub fn holds(self: *const Term, index: usize, named: KeyHead) bool {
        for (index + 1..index + self.nodes[index].span) |inner| {
            if (self.head(inner)) |found| if (found == named) return true;
        }
        return false;
    }

    pub fn shape(self: *const Term, allocator: std.mem.Allocator, key: []const u8, index: usize) Error!Shape {
        const extents = self.child(index, 0) orelse return Error.MalformedModule;
        if (self.nodes[extents].form == .head) return Error.MalformedModule;
        return Shape.parse(allocator, self.text(key, extents));
    }

    pub fn text(self: *const Term, key: []const u8, index: usize) []const u8 {
        const node = self.nodes[index];
        return key[node.start..node.stop];
    }

    pub fn starting(self: *const Term, start: usize) ?usize {
        for (0..self.len) |index| if (self.nodes[index].start == start) return index;
        return null;
    }
};

pub const KeyParts = struct {
    text: []const u8,
    at: usize = 0,

    pub fn of(key: []const u8, name: []const u8) Error!KeyParts {
        if (key.len < name.len + 2 or !std.mem.startsWith(u8, key, name) or
            key[name.len] != '(' or key[key.len - 1] != ')') return Error.MalformedModule;
        return .{ .text = key[name.len + 1 .. key.len - 1] };
    }

    pub fn next(self: *KeyParts) Error!?[]const u8 {
        if (self.at == self.text.len) return null;
        const start = self.at;
        var depth: usize = 0;
        while (self.at < self.text.len) : (self.at += 1) {
            switch (self.text[self.at]) {
                '(' => depth += 1,
                ')' => {
                    if (depth == 0) return Error.MalformedModule;
                    depth -= 1;
                },
                ',' => if (depth == 0) {
                    const end = self.at;
                    self.at += 1;
                    if (end == start or self.at == self.text.len) return Error.MalformedModule;
                    return self.text[start..end];
                },
                else => {},
            }
        }
        if (depth != 0) return Error.MalformedModule;
        return self.text[start..self.at];
    }
};

pub const KeyTerms = struct {
    key: []const u8,
    at: usize = 0,

    pub fn next(self: *KeyTerms) Error!?[]const u8 {
        while (self.at < self.key.len and (self.key[self.at] == ')' or self.key[self.at] == ',')) self.at += 1;
        if (self.at == self.key.len) return null;
        const start = self.at;
        while (self.at < self.key.len and self.key[self.at] != '(' and self.key[self.at] != ')' and self.key[self.at] != ',') self.at += 1;
        if (self.at == self.key.len or self.key[self.at] != '(') return self.key[start..self.at];
        self.at += 1;
        var end = self.at;
        var depth: usize = 1;
        while (end < self.key.len) : (end += 1) {
            if (self.key[end] == '(') depth += 1;
            if (self.key[end] == ')') depth -= 1;
            if (depth == 0) return self.key[start .. end + 1];
        }
        return Error.MalformedModule;
    }
};

pub const Root = struct {
    head: ?KeyHead = null,
    children: [2][]const u8 = .{ "", "" },

    pub fn of(key: []const u8) Error!Root {
        if (key.len > max_type_syntax_bytes) return refuse(Error.TypeSyntaxBytesExceeded, 0, key.len);
        if (key.len == 0) return Error.MalformedModule;
        var root = Root{};
        var at: usize = 0;
        var depth: usize = 0;
        while (at < key.len) {
            const start = at;
            while (at < key.len and key[at] != '(' and key[at] != ')' and key[at] != ',') at += 1;
            if (at < key.len and key[at] == '(') {
                const named = std.meta.stringToEnum(KeyHead, key[start..at]) orelse return Error.MalformedModule;
                if (start == 0) root.head = named;
                var end = at + 1;
                var nested: usize = 0;
                var first = end;
                var children: usize = 0;
                while (end < key.len) : (end += 1) {
                    const char = key[end];
                    if (char == '(') nested += 1;
                    if (char == ')') {
                        if (nested == 0) break;
                        nested -= 1;
                    }
                    if (char == ',' and nested == 0) {
                        if (start == 0 and children < 2) root.children[children] = key[first..end];
                        children += 1;
                        first = end + 1;
                    }
                }
                if (end == key.len) return Error.MalformedModule;
                const fixed = operation_table.arity(named);
                if (end != at + 1 or fixed == 1) {
                    if (start == 0 and children < 2) root.children[children] = key[first..end];
                    children += 1;
                }
                if (fixed) |count| if (children != count) return Error.MalformedModule;
                depth += 1;
                at += 1;
            } else {
                while (at < key.len and key[at] == ')') : (at += 1) {
                    if (depth == 0) return Error.MalformedModule;
                    depth -= 1;
                }
                if (at == key.len) break;
                if (depth == 0 or key[at] != ',') return Error.MalformedModule;
                at += 1;
            }
        }
        if (depth != 0) return Error.MalformedModule;
        return root;
    }

    pub fn is(self: Root, named: KeyHead) bool {
        const found = self.head orelse return false;
        return found == named;
    }
};

pub fn spell(allocator: std.mem.Allocator, named: KeyHead, children: []const []const u8) std.mem.Allocator.Error![]u8 {
    var bytes: usize = @tagName(named).len + 2;
    for (children, 0..) |child, which| bytes += child.len + @intFromBool(which > 0);
    const spelled = try allocator.alloc(u8, bytes);
    var at: usize = 0;
    for ([_][]const u8{ @tagName(named), "(" }) |piece| {
        @memcpy(spelled[at..][0..piece.len], piece);
        at += piece.len;
    }
    for (children, 0..) |child, which| {
        if (which > 0) {
            spelled[at] = ',';
            at += 1;
        }
        @memcpy(spelled[at..][0..child.len], child);
        at += child.len;
    }
    spelled[at] = ')';
    std.debug.assert(at + 1 == bytes);
    return spelled;
}

pub fn split(key: []const u8, named: KeyHead) Error![2][]const u8 {
    const root = try Root.of(key);
    if (!root.is(named)) return Error.MalformedModule;
    return root.children;
}

pub fn holdsHead(key: []const u8, named: KeyHead) bool {
    _ = Root.of(key) catch return false;
    var at: usize = 0;
    while (at < key.len) {
        const start = at;
        while (at < key.len and key[at] != '(' and key[at] != ')' and key[at] != ',') at += 1;
        if (at < key.len and key[at] == '(' and std.mem.eql(u8, key[start..at], @tagName(named))) return true;
        at += @intFromBool(at < key.len);
    }
    return false;
}

fn leafOf(term: *const Term, index: usize, mode: Mode) ?Node {
    if (term.leaf(index)) |found| return switch (found) {
        .unit => .{ .tag = .unit },
        .bool => .{ .tag = .boolean, .lanes = 1, .checked = true },
        .nat, .atom => .{ .tag = .natural, .lanes = 1 },
    };
    const numeric = term.real(index) orelse return null;
    const pair = mode == .wide and (numeric == .nnreal or numeric == .positive);
    return .{ .tag = .real, .lanes = @as(u64, 1) + @intFromBool(pair), .checked = true, .numeric = numeric };
}

pub fn realLeaf(key: []const u8) bool {
    return Numeric.of(key) != null;
}

pub fn layoutOf(allocator: std.mem.Allocator, key: []const u8) Error!Layout {
    return layoutIn(allocator, key, .linear);
}

pub fn externalKey(key: []const u8) Error!void {
    if (key.len > max_type_bytes) return refuse(Error.TypeKeyTooLong, 0, key.len);
}

pub fn layoutIn(allocator: std.mem.Allocator, key: []const u8, mode: Mode) Error!Layout {
    return layoutWithClosures(allocator, key, mode, false);
}

pub fn layoutWithClosures(allocator: std.mem.Allocator, key: []const u8, mode: Mode, closures: bool) Error!Layout {
    try externalKey(key);
    var result = Layout{ .nodes = try allocator.alloc(Node, Layout.capacity(key)) };
    errdefer result.deinit(allocator);
    const term = try Term.parse(allocator, key);
    defer term.deinit(allocator);
    var index: usize = 0;
    while (index < term.len) {
        const entry = term.nodes[index];
        const first = result.len;
        var next = index + 1;
        if (term.head(index)) |named| switch (named) {
            .sum => try result.push(.{ .tag = .sum }),
            .product => try result.push(.{ .tag = .product }),
            .tensor => {
                const shape = try term.shape(allocator, key, index);
                defer shape.deinit(allocator);
                try result.push(.{ .tag = .tensor, .count = shape.entries() });
                next = index + 2;
            },
            .data => {
                try result.push(.{ .tag = .data, .lanes = 1 });
                next = index + entry.span;
            },
            .index => {
                const extents = try term.shape(allocator, key, index);
                defer extents.deinit(allocator);
                if (extents.rank == 0) try result.push(.{ .tag = .unit });
                for (extents.axes(), 0..) |extent, axis| {
                    if (axis + 1 < extents.rank) try result.push(.{ .tag = .product });
                    try result.push(
                        .{ .tag = .coordinate, .lanes = 1, .count = extent, .checked = true },
                    );
                }
                next = index + entry.span;
            },
            .arrow => {
                if (!closures) return notCarried(key, term.text(key, index));
                try result.push(.{ .tag = .natural, .lanes = 1 });
                next = index + entry.span;
            },
            .thunk, .sorts, .sort, .ctor, .children => return notCarried(key, term.text(key, index)),
        } else {
            try result.push(leafOf(&term, index, mode) orelse return notCarried(key, term.text(key, index)));
        }
        for (result.nodes[first..result.len]) |*node| node.start = entry.start;
        index = next;
    }
    try fill(&result);
    return result;
}

fn fill(layout: *Layout) Error!void {
    const nodes = layout.nodes[0..layout.len];

    var index = nodes.len;
    while (index > 0) {
        index -= 1;
        const node = &nodes[index];
        const children: usize = switch (node.tag) {
            .product, .sum => 2,
            .tensor => 1,
            else => 0,
        };
        if (index + children >= nodes.len and children != 0) return Error.MalformedModule;
        var span: usize = 1;
        var lanes: u64 = if (node.tag == .sum) 1 else 0;
        var checked = node.tag == .sum;
        for (0..children) |_| {
            if (index + span >= nodes.len) return Error.MalformedModule;
            const child = nodes[index + span];
            span += child.span;
            lanes = try total(lanes, child.lanes);
            checked = checked or child.checked;
        }
        if (node.tag == .tensor) {
            lanes = try product(node.count, lanes);
            checked = checked and lanes > 0;
        }
        if (children > 0) {
            node.span = @intCast(span);
            node.lanes = lanes;
            node.checked = checked;
        }
    }
    if (nodes.len != 0 and nodes[0].span != nodes.len) return Error.MalformedModule;
    layout.lanes = if (nodes.len > 0) nodes[0].lanes else 0;
}

pub fn boundary(allocator: std.mem.Allocator, key: []const u8) Error!Layout {
    const layout = try layoutOf(allocator, key);
    errdefer layout.deinit(allocator);
    if (layout.holdsData()) try tensorsCross(allocator, key);
    return layout;
}

pub fn tensorsCross(allocator: std.mem.Allocator, key: []const u8) Error!void {
    const term = try Term.parse(allocator, key);
    defer term.deinit(allocator);
    const open = try allocator.alloc(usize, term.len);
    defer allocator.free(open);
    var depth: usize = 0;
    for (0..term.len) |index| {
        while (depth > 0 and index >= open[depth - 1] + term.nodes[open[depth - 1]].span) depth -= 1;
        const named = term.head(index) orelse continue;
        if (named != .tensor and named != .data) continue;
        if (named == .tensor and depth > 0 and term.holds(index, .data)) {
            return notCarried(key, term.text(key, index));
        }
        open[depth] = index;
        depth += 1;
    }
}

pub fn lanesOf(allocator: std.mem.Allocator, key: []const u8) Error!u64 {
    const layout = try layoutOf(allocator, key);
    defer layout.deinit(allocator);
    return layout.lanes;
}

pub fn flatOf(allocator: std.mem.Allocator, key: []const u8) Error!Flat {
    return Flat.of(allocator, key, .linear);
}

pub fn bearing(allocator: std.mem.Allocator, key: []const u8) Error!bool {
    const layout = try layoutOf(allocator, key);
    defer layout.deinit(allocator);
    return layout.bearing();
}

pub const Walk = struct {
    root: ?*ir.Block = null,
    owner: ?*ir.Operation = null,
    block: ?*ir.Block = null,
    operations: ir.Block.OperationIterator = .{ .current = null },
    entering: ?*ir.Operation = null,
    pub const max_regions: usize = regions: {
        var most: usize = 0;
        for (std.enums.values(operation_table.Mnemonic)) |mnemonic| most = @max(most, switch (operation_table.shape(mnemonic).regions) {
            .exactly => |exactly| exactly,
            .at_least => data_layout.max_constructors,
        });
        break :regions most;
    };

    pub fn init(block: *ir.Block) Walk {
        return .{ .root = block, .block = block, .operations = block.getOperations() };
    }

    pub fn under(op: *ir.Operation) Walk {
        return .{ .owner = op, .entering = op };
    }

    pub fn next(self: *Walk) Error!?WalkStep {
        if (self.entering) |op| {
            self.entering = null;
            if (op.getRegion(0)) |region| {
                const block = region.getEntryBlock() orelse return Error.MalformedModule;
                self.block = block;
                self.operations = block.getOperations();
            }
        }
        const block = self.block orelse return null;
        if (self.operations.next()) |op| {
            if (op.getRegion(max_regions) != null) return Error.MalformedModule;
            self.entering = op;
            return .{ .visit = op };
        }
        const parent = if (block == self.root) null else block.getParentOperation();
        const left: WalkStep = .{ .leave = .{ .owner = parent, .block = block } };
        const owner = parent orelse {
            self.block = null;
            return left;
        };
        const region = block.getParentRegion().?;
        var index: usize = 0;
        while (owner.getRegion(index).? != region) : (index += 1) {}
        if (owner.getRegion(index + 1)) |next_region| {
            self.block = next_region.getEntryBlock() orelse return Error.MalformedModule;
            self.operations = self.block.?.getOperations();
        } else if (owner == self.owner) {
            self.block = null;
        } else {
            self.block = owner.getBlock() orelse return Error.MalformedModule;
            self.operations = .{ .current = owner.next_op };
        }
        return left;
    }
};

pub const WalkStep = union(enum) {
    visit: *ir.Operation,
    leave: LeftRegion,
};

pub const LeftRegion = struct { owner: ?*ir.Operation, block: *ir.Block };

const Survey = struct { looped: bool, atoms: Atoms };

fn survey(allocator: std.mem.Allocator, block: *ir.Block) Error!Survey {
    var walk = Walk.init(block);
    var found = Survey{ .looped = false, .atoms = .{} };
    errdefer found.atoms.deinit(allocator);
    while (try walk.next()) |step| {
        const op = switch (step) {
            .visit => |op| op,
            .leave => continue,
        };
        const name = op.name.name;
        if (std.mem.eql(u8, name, dialect.ChurchDialect.AtomOp.operation_name)) {
            const value = op.getAttrAs(ir.Attribute.StringAttr, "value") orelse
                return Error.MalformedModule;
            try found.atoms.insert(allocator, value.getValue());
        }
        if (weight_owner.parseMnemonic(name)) |mnemonic| {
            found.looped = found.looped or operation_table.loops(mnemonic);
        }
    }
    return found;
}

pub fn contributesToSignature(allocator: std.mem.Allocator, block: *ir.Block) Error!bool {
    const found = try survey(allocator, block);
    defer found.atoms.deinit(allocator);
    return found.looped or found.atoms.slice().len != 0;
}

fn shapeOf(allocator: std.mem.Allocator, module: *ir.Operation) Error!Signature {
    const program = try programOf(module);
    const body = try programBlock(program);
    const parameters = body.arguments.items;
    if (parameters.len > 1) return Error.MalformedModule;
    const found = try survey(allocator, body);
    errdefer found.atoms.deinit(allocator);
    const looped = found.looped;
    const result = try keyOf(program.getResult(0) orelse return Error.MalformedModule);
    var signature = Signature{
        .argument_key = @tagName(KeyLeaf.unit),
        .value_key = result,
        .looped = looped,
        .applied = false,
        .arguments = .{},
        .value = .{},
        .answer_lanes = 0,
        .atoms = found.atoms,
    };
    if (parameters.len == 1) {
        signature.argument_key = try keyOf(parameters[0]);
    } else {
        const root = try Root.of(result);
        if (root.is(.arrow)) {
            signature.argument_key = root.children[0];
            signature.value_key = root.children[1];
            signature.applied = true;
        }
    }
    return signature;
}

pub fn of(allocator: std.mem.Allocator, module: *ir.Operation) Error!Signature {
    var signature = try shapeOf(allocator, module);
    errdefer signature.deinit(allocator);
    signature.arguments = try boundary(allocator, signature.argument_key);
    signature.value = try boundary(allocator, signature.value_key);
    signature.answer_lanes = try total(signature.value.lanes, @intFromBool(signature.looped));
    return signature;
}

fn expectSpans(term: *const Term, spans: []const operation_table.Span, index: usize, path: []u8, depth: usize) !void {
    const node = term.nodes[index];
    const found = for (spans) |span| {
        if (std.mem.eql(u8, span.path, path[0..depth])) break span;
    } else return error.TestUnexpectedResult;
    try std.testing.expectEqual(found.start, node.start);
    try std.testing.expectEqual(found.stop, node.stop);
    var which: usize = 0;
    while (term.child(index, which)) |at| : (which += 1) {
        path[depth] = @intCast(which);
        try expectSpans(term, spans, at, path, depth + 1);
    }
}

fn expectRootAgreement(allocator: std.mem.Allocator, key: []const u8) !void {
    if (Term.parse(allocator, key)) |term| {
        defer term.deinit(allocator);
        const root = try Root.of(key);
        var terms: KeyTerms = .{ .key = key };
        for (0..term.len) |index| {
            const expected = term.text(key, index);
            if (expected.len != 0) {
                const actual = (try terms.next()) orelse return error.TestUnexpectedResult;
                try std.testing.expectEqual(@intFromPtr(expected.ptr), @intFromPtr(actual.ptr));
                try std.testing.expectEqualStrings(expected, actual);
            }
            const head = term.head(index) orelse continue;
            const count = term.count(index);
            var nonempty = true;
            for (0..count) |child| {
                if (term.text(key, term.child(index, child).?).len == 0) nonempty = false;
            }
            if (!nonempty) continue;
            var parts = try KeyParts.of(expected, @tagName(head));
            for (0..count) |child| {
                try std.testing.expectEqualStrings(term.text(key, term.child(index, child).?), (try parts.next()) orelse return error.TestUnexpectedResult);
            }
            try std.testing.expectEqual(@as(?[]const u8, null), try parts.next());
        }
        try std.testing.expectEqual(@as(?[]const u8, null), try terms.next());
        try std.testing.expectEqual(term.head(0), root.head);
        for (root.children, 0..) |spelled, index| {
            const expected = if (term.child(0, index)) |child| term.text(key, child) else "";
            try std.testing.expectEqualStrings(expected, spelled);
        }
    } else |err| {
        try std.testing.expectError(err, Root.of(key));
    }
}
