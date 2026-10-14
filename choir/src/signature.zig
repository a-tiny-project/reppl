//! What a written program takes and answers, and the words each crosses the
//! native boundary as.
//!
//! One rule lays a Church type out as 64-bit lanes. `unit` has none. `bool` is
//! one word, zero or one. `nat` is one word. `real`, `nnreal`, `positive`, and
//! `interval` are one word each, the f64 bits. A product is its left lanes,
//! then its right lanes. A sum is a tag word, one for `inr`, then its left
//! lanes, then its right lanes, and the side it does not hold is zero words.
//! `index(S)` is one natural word per axis of `S`, each below its extent.
//! `atom` is one natural word: its position in the program's `Atoms`, the
//! distinct atoms its module names, sorted by their bytes.
//! `tensor(S,E)` is `S.entries()` copies of `E`'s lanes, in row-major order:
//! the last axis varies fastest. No other type is carried.
//!
//! A module's signature follows from its shape. An entry region argument of
//! type `A` gives `A` to the program's value. Otherwise a value of type
//! `arrow(A, B)` gives `A` to `B`, and the entry applies the function to the
//! argument. Otherwise the argument is `unit`. A module holding any
//! `church.loop` answers `sum(unit, value)`: `inl ()` when a loop exhausted
//! and `inr v` when every loop accepted, so a loop's tag is a sum and not a
//! second convention.
//!
//! The Lean side derives the same signature from the same module, and the
//! runtime compares the two by type key before it compiles.
//!
//! Every count of entries, lanes, or bytes is a `u64` computed with checked
//! arithmetic, and a count that does not fit is refused as `ShapeOverflow`.
//! How many lanes a program may hold is not bounded here: the caller's
//! workspace budget bounds it when the program compiles.
//!
//! The bounds below are the package's interface and not its private sizing:
//! `runtime.Limits` holds each, the capacity entry exports them, and a module
//! past one is refused by name, with the count it asked for (`refuse`).

const std = @import("std");
const choir = @import("choir");

const dialect = @import("dialect.zig");

const ir = choir.ir;

/// The most source operations one program holds, loop regions included. The
/// largest program the campaign lowers, the capstone's particle filter
/// (`Tests.TemplateCapstone.filter`), has 1,565 at every particle count, so
/// this is 1.31 times that. Conversion's static storage scales with it:
/// `conversion.max_bindings` is six bindings per operation, about 2.0 MiB in
/// all, and the derivation is stated and tested there.
pub const max_source_operations: usize = 2048;

/// The deepest nesting of regions in the source, the program's own first:
/// the regions open around an operation, which is the depth `Walk` holds and
/// the Lean side's `Region.depth` counts. L5 nests 4 deep and the campaign's
/// deepest program 9, a test built to exceed the step bound, so this is 16
/// and 7 times those. Conversion's frames, which also count applications and
/// hold both arms of a case open, have a bound of their own,
/// `conversion.max_frames`.
pub const max_nesting_depth: usize = 64;

/// The most lanes in one value that holds no tensor, which conversion keeps
/// as scalars rather than in memory. L5's widest value has 8, so this is twice
/// that. A loop's payload has a bound of its own, `conversion.max_loop_lanes`,
/// from the values the target's `scf.while` carries.
pub const max_components: usize = 16;

/// The most nodes in one type. L5's largest type has 7, so this is 9 times
/// that. An index takes two nodes per axis.
pub const max_type_nodes: usize = 64;

/// The longest type key. L5's longest is 46 bytes, so this is 22 times that.
pub const max_type_bytes: usize = 1024;

/// The most axes in one shape. Every shape the corpus lowers has one axis and
/// the tests' widest has two, so this is four times that. An axis costs one
/// word of an index and nothing else.
pub const max_rank: usize = 8;

/// The most distinct atoms one program names: the values of its `church.atom`
/// operations. PClean's record names 3, the most of any program the campaign
/// lowers, so this is 21 times that. The table is this many slices into the
/// module, 1 KiB, and only the Lean side holds the names after a compile.
pub const max_atoms: usize = 64;

/// Capacity claim: 512 words admit literals beyond 256 entries while
/// bounding their buffers to 4 KiB. Other costs have independent limits.
pub const max_literal_lanes: usize = 512;
/// Capacity claim: 4 KiB of pre-rounding payload, exported to Lean. Native
/// attributes charge words plus tags, dominated by the exact source measure.
/// At ten bytes per float plus array tags, bytes bind before 512 float lanes.
pub const max_literal_bytes: usize = 8 * max_literal_lanes;
/// Capacity claim: 2048 nodes have at most 2047 array edges. Their
/// 24-byte attribute handles fit in 48 KiB; charge rational leaves as three
/// nodes before wire rounding.
/// The context and decoder retain their separate static byte limits.
pub const max_literal_nodes: usize = 2048;
/// Capacity claim: the attribute walk holds 64 frames, each a slice and
/// cursor (24 bytes on native targets): 1536 bytes on the compile stack.
pub const max_literal_depth: usize = 64;
/// Capacity claim: at most 4096 literal-generated core operations: one
/// view origin for an empty literal, or at least eleven table-copy
/// operations and at most four per lane plus one. Charge each inlined
/// visit before staging it; no additional operation pool is allocated.
pub const max_literal_operations: usize = 4096;

pub const Error = error{
    LiteralLanesExceeded,
    LiteralBytesExceeded,
    LiteralNodesExceeded,
    LiteralDepthExceeded,
    LiteralOperationsExceeded,

    /// The module is not the shape the writer produces: not one
    /// `builtin.module` holding one `church.program` of one block.
    MalformedModule,
    /// The argument or the answer holds a type with no lane layout.
    ResultTypeNotCarried,
    /// The program has more than `max_source_operations` operations.
    SourceOperationsExceeded,
    /// Regions nest deeper than `max_nesting_depth`.
    NestingDepthExceeded,
    /// A value that holds no tensor has more than `max_components` lanes, or
    /// the argument or the answer holds more words than the workspace budget
    /// has bytes for.
    ValueLanesExceeded,
    /// A type key is longer than `max_type_bytes`.
    TypeKeyTooLong,
    /// A type has more than `max_type_nodes` nodes.
    TypeNodesExceeded,
    /// A shape has more than `max_rank` axes. `refused` names how many.
    RankExceeded,
    /// The program names more than `max_atoms` distinct atoms.
    AtomsExceeded,
    /// A count of entries, lanes, or bytes does not fit in 64 bits.
    ShapeOverflow,
    ListElementNotCarried,
    ListCapacityLimitExceeded,
    ListPolicyMissing,
};

/// Costs spent by literal expansion, held once per conversion. Counting
/// attributes creates no attributes and emits no operations.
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

    /// Count all nested arrays, even empty arrays with no word leaves.
    fn attributes(self: *LiteralUse, root: ir.Attribute) Error!void {
        const Frame = struct { items: []const ir.Attribute, next: usize };
        // Capacity claim: see max_literal_depth; push is checked before use.
        var frames: [max_literal_depth]Frame = undefined;
        var depth: usize = 1;
        var pending = root;
        // Each pass charges a node; each ascent is bounded by the depth cap.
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

    /// Refuse before a literal allocates its buffer or stages instructions.
    /// Lanes are bounded first, so byte/operation products cannot overflow.
    pub fn add(self: *LiteralUse, lanes: u64, root: ir.Attribute) Error!void {
        try charge(&self.lanes, max_literal_lanes, lanes, error.LiteralLanesExceeded);
        try charge(&self.operations, max_literal_operations, if (lanes == 0) 1 else @max(11, 1 + 4 * lanes), error.LiteralOperationsExceeded);
        try self.attributes(root);
    }
};

/// What a module asked of a bound that refused it: the count held when the
/// bound refused, and the count that did not fit. A count read whole, such as
/// a shape's axes or a key's bytes, holds nothing and asks for all of it. A
/// count taken one at a time, such as the operations of a walk, holds the
/// bound and asks for one more.
pub const Count = struct { in_use: u64, request: u64 };

/// The count the last refusal recorded. The runtime clears it as a compile
/// begins and reads it under its table mutex, where it compiles, to name the
/// request.
pub var refused: ?Count = null;

/// Record what a module asked of a bound, and give the bound's refusal.
pub fn refuse(err: anytype, in_use: u64, request: u64) @TypeOf(err) {
    refused = .{ .in_use = in_use, .request = request };
    return err;
}

/// Refuse a walk at its operation past `max_source_operations`.
pub fn pastOperations() Error {
    return refuse(Error.SourceOperationsExceeded, max_source_operations, 1);
}

/// Refuse a region opened past `max_nesting_depth`.
pub fn pastNesting() Error {
    return refuse(Error.NestingDepthExceeded, max_nesting_depth, 1);
}

/// Refuse a type at its node past `max_type_nodes`.
fn pastNodes() Error {
    return refuse(Error.TypeNodesExceeded, max_type_nodes, 1);
}

/// Check every literal type constructor, including entries under empty axes.
fn literalType(key: []const u8) Error!void {
    // A type has at most max_type_nodes declarations; borrowed key slices
    // need max_type_nodes * 16 bytes (1 KiB) on the supported 64-bit ABI.
    var pending: [max_type_nodes][]const u8 = undefined;
    pending[0] = key;
    var count: usize = 1;
    for (0..max_type_nodes) |_| {
        if (count == 0) return;
        count -= 1;
        const current = pending[count];
        if (std.mem.startsWith(u8, current, "product(")) {
            const parts = try splitType(current, "product(");
            if (count + 2 > pending.len) return pastNodes();
            pending[count] = parts[1];
            pending[count + 1] = parts[0];
            count += 2;
        } else if (try tensorOf(current)) |tensor| {
            pending[count] = tensor.element;
            count += 1;
        } else if (try indexOf(current)) |_| {
            // An index of no axes is literal even though it has no lanes.
        } else if (!std.mem.eql(u8, current, "bool") and !std.mem.eql(u8, current, "nat") and
            !std.mem.eql(u8, current, "real") and !std.mem.eql(u8, current, "nnreal") and
            !std.mem.eql(u8, current, "positive") and !std.mem.eql(u8, current, "interval"))
        {
            return Error.MalformedModule;
        }
    }
    if (count != 0) return pastNodes();
}

const LiteralTask = struct {
    key: []const u8,
    attr: ir.Attribute,
    shape: ?Shape = null,
    axis: usize = 0,
};

const LiteralFrame = struct {
    child: LiteralTask,
    items: []const ir.Attribute,
    next: usize,
    right: ?[]const u8 = null,
};

/// Validate the whole typed tree before emission, flattening products left
/// then right, indices in axis order and tensor entries in row-major order.
/// The caller charges LiteralUse first and owns the bounded word buffer.
pub fn literalWords(key: []const u8, root: ir.Attribute, words: *[max_literal_lanes]i64) Error![]const i64 {
    try literalType(key);
    // Each open array uses one frame. The admitted depth bounds this stack
    // to max_literal_depth * @sizeOf(LiteralFrame) bytes, under 12 KiB.
    var frames: [max_literal_depth]LiteralFrame = undefined;
    var depth: usize = 0;
    var task = LiteralTask{ .key = key, .attr = root };
    var count: usize = 0;
    // At most max_type_nodes rank-zero wrappers per attribute, each entered
    // and left once, plus one visit; attribute count is already admitted.
    const steps = max_literal_nodes * (2 * max_type_nodes + 1);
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
        } else if (try tensorOf(task.key)) |tensor| {
            task.key = tensor.element;
            task.shape = tensor.shape;
            task.axis = 0;
            continue;
        } else if (std.mem.startsWith(u8, task.key, "product(")) {
            const parts = try splitType(task.key, "product(");
            const array = task.attr.cast(ir.Attribute.ArrayAttr) orelse return Error.MalformedModule;
            if (array.values.len != 2) return Error.MalformedModule;
            if (depth == frames.len) return refuse(Error.LiteralDepthExceeded, depth, 1);
            task.key = parts[0];
            frames[depth] = .{ .child = task, .items = array.values, .next = 1, .right = parts[1] };
            depth += 1;
            task.attr = array.values[0];
            continue;
        } else if (try indexOf(task.key)) |shape| {
            const array = task.attr.cast(ir.Attribute.ArrayAttr) orelse return Error.MalformedModule;
            if (array.values.len != shape.rank) return Error.MalformedModule;
            for (array.values, shape.axes()) |attr, extent| {
                const integer = attr.cast(ir.Attribute.IntegerAttr) orelse return Error.MalformedModule;
                const value = integer.getValue();
                if (value < 0 or @as(u64, @intCast(value)) >= extent) return Error.MalformedModule;
                if (count == words.len) return refuse(Error.LiteralLanesExceeded, count, 1);
                words[count] = value;
                count += 1;
            }
        } else {
            const word: i64 = if (std.mem.eql(u8, task.key, "bool")) boolean: {
                const attr = task.attr.cast(ir.Attribute.BoolAttr) orelse return Error.MalformedModule;
                break :boolean @intFromBool(attr.getValue());
            } else if (std.mem.eql(u8, task.key, "nat")) natural: {
                const attr = task.attr.cast(ir.Attribute.IntegerAttr) orelse return Error.MalformedModule;
                if (attr.getValue() < 0) return Error.MalformedModule;
                break :natural attr.getValue();
            } else real: {
                const attr = task.attr.cast(ir.Attribute.FloatAttr) orelse return Error.MalformedModule;
                if (attr.width != 64) return Error.MalformedModule;
                break :real @bitCast(attr.getValue());
            };
            if (count == words.len) return refuse(Error.LiteralLanesExceeded, count, 1);
            words[count] = word;
            count += 1;
        }
        // Every completed child pops or advances one of the bounded frames.
        var advanced = false;
        for (0..max_literal_depth) |_| {
            if (depth == 0) return words[0..count];
            const frame = &frames[depth - 1];
            if (frame.next == frame.items.len) {
                depth -= 1;
                continue;
            }
            task = frame.child;
            if (frame.right) |right| task.key = right;
            task.attr = frame.items[frame.next];
            frame.next += 1;
            advanced = true;
            break;
        }
        if (!advanced) return words[0..count];
    }
    return Error.MalformedModule;
}

/// A checked product of two counts.
pub fn product(left: u64, right: u64) Error!u64 {
    return std.math.mul(u64, left, right) catch Error.ShapeOverflow;
}

/// A checked sum of two counts.
pub fn total(left: u64, right: u64) Error!u64 {
    return std.math.add(u64, left, right) catch Error.ShapeOverflow;
}

/// The bytes `lanes` words take.
pub fn bytesOf(lanes: u64) Error!u64 {
    return product(lanes, @sizeOf(u64));
}

/// A tensor or index shape, as its type key spells it: `2x3`, or the empty
/// string for the shape with no axes. Row major: the last axis varies fastest.
pub const Shape = struct {
    extents: [max_rank]u64 = @splat(0),
    rank: usize = 0,

    /// Read `2x3`, or `` for no axes. Refuses an empty or non-decimal extent
    /// and a leading zero (MalformedModule), more than `max_rank` axes
    /// (RankExceeded), and an extent, or a product of the nonzero
    /// extents, that does not fit in 64 bits (ShapeOverflow). So every
    /// `entries` and `stride` fits, whatever extent is zero.
    pub fn parse(text: []const u8) Error!Shape {
        var shape = Shape{};
        if (text.len == 0) return shape;
        const rank = std.mem.countScalar(u8, text, 'x') + 1;
        if (rank > max_rank) return refuse(Error.RankExceeded, 0, rank);
        var extents = std.mem.splitScalar(u8, text, 'x');
        var count: u64 = 1;
        while (extents.next()) |digits| {
            std.debug.assert(shape.rank < max_rank);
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

    /// The extents, one per axis.
    pub fn axes(self: *const Shape) []const u64 {
        return self.extents[0..self.rank];
    }

    /// The number of entries: the product of the extents, one at no axes and
    /// zero when any extent is zero. `parse` checked that it fits.
    pub fn entries(self: *const Shape) u64 {
        return productOf(self.axes());
    }

    /// The entries one step along `axis` skips: the product of the extents
    /// after it.
    pub fn stride(self: *const Shape, axis: usize) u64 {
        std.debug.assert(axis < self.rank);
        return productOf(self.axes()[axis + 1 ..]);
    }

    /// The product of some of a parsed shape's extents. It is zero when one
    /// is zero, and otherwise fits, because `parse` checked the product of
    /// every nonzero extent.
    fn productOf(extents: []const u64) u64 {
        for (extents) |extent| if (extent == 0) return 0;
        var count: u64 = 1;
        for (extents) |extent| count *= extent;
        return count;
    }

    /// The row-major position of a coordinate tuple, or null when its length
    /// is not the rank or any coordinate is not below its extent.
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

/// `index(S)`: the shape of an index type key, or null for another key. An
/// index crosses as `S.rank` natural lanes, coordinate `a` in lane `a`, each
/// below `S.extents[a]`.
pub fn indexOf(key: []const u8) Error!?Shape {
    if (!std.mem.startsWith(u8, key, "index(")) return null;
    if (key.len > max_type_bytes) return refuse(Error.TypeKeyTooLong, 0, key.len);
    if (!std.mem.endsWith(u8, key, ")")) return Error.MalformedModule;
    return try Shape.parse(key["index(".len .. key.len - 1]);
}

/// A tensor type: its shape and its element's key.
pub const Tensor = struct { shape: Shape, element: []const u8 };

/// `tensor(S,E)`: the shape and the element's key, or null for another key.
/// A tensor crosses as `S.entries()` copies of `E`'s lanes, row major. A
/// shape holds no comma, so the first comma ends it.
pub fn tensorOf(key: []const u8) Error!?Tensor {
    const prefix = "tensor(";
    if (!std.mem.startsWith(u8, key, prefix)) return null;
    if (key.len > max_type_bytes) return refuse(Error.TypeKeyTooLong, 0, key.len);
    if (!std.mem.endsWith(u8, key, ")")) return Error.MalformedModule;
    const body = key[prefix.len .. key.len - 1];
    const comma = std.mem.indexOfScalar(u8, body, ',') orelse return Error.MalformedModule;
    if (comma + 1 == body.len) return Error.MalformedModule;
    return .{ .shape = try Shape.parse(body[0..comma]), .element = body[comma + 1 ..] };
}

/// How one lane's word is read. A natural is the word itself, a real its f64
/// bits, and a Boolean zero or one. A positive real is an f64 lane too, and a
/// program is sound only for an argument related to a positive value: nothing
/// here checks the sign, or the bounds of `nnreal` and `interval`. A
/// coordinate is a natural lane.
pub const Kind = enum(u8) { boolean = 0, natural = 1, real = 2 };

/// One node of a type, in preorder: a node's children follow it, a product's
/// or a sum's left subtree before its right, and a tensor's element subtree
/// once. An index is a right-nested product of one coordinate per axis, or a
/// unit at no axes.
pub const Node = struct {
    tag: Tag,
    /// The nodes in this subtree, itself included.
    span: u8 = 1,
    /// The lanes this subtree takes. A tensor takes entries times its
    /// element's lanes.
    lanes: u64 = 0,
    /// A coordinate's extent, or a tensor's entry count.
    count: u64 = 0,
    /// Whether any lane of the subtree is a Boolean, a sum's tag, or a
    /// coordinate: the only words a call checks.
    checked: bool = false,

    pub const Tag = enum(u8) { unit, boolean, natural, real, coordinate, product, sum, tensor, list };
};

/// A type's lanes, as its nodes. It is at most `max_type_nodes` nodes, about
/// 1.5 KiB, however many lanes the type takes, so a layout's size does not
/// grow with a tensor's.
pub const Layout = struct {
    nodes: [max_type_nodes]Node = undefined,
    len: usize = 0,
    /// The lanes of the whole type.
    lanes: u64 = 0,

    fn push(self: *Layout, node: Node) Error!void {
        std.debug.assert(self.len <= max_type_nodes);
        if (self.len == max_type_nodes) return pastNodes();
        self.nodes[self.len] = node;
        self.len += 1;
    }

    /// Whether the type holds a tensor.
    pub fn bearing(self: *const Layout) bool {
        for (self.nodes[0..self.len]) |node| if (node.tag == .tensor or node.tag == .list) return true;
        return false;
    }

    /// The kind of each lane, for a type of at most `max_components` lanes.
    pub fn flat(self: *const Layout) Error!Flat {
        if (self.lanes > max_components) return refuse(Error.ValueLanesExceeded, 0, self.lanes);
        var result = Flat{};
        var walk = Lanes{ .layout = self };
        while (walk.next(false)) |leaf| {
            result.kinds[result.len] = switch (leaf.tag) {
                .boolean, .sum => .boolean,
                .natural, .coordinate, .list => .natural,
                .real => .real,
                .unit, .product, .tensor => unreachable,
            };
            result.len += 1;
        }
        std.debug.assert(result.len == self.lanes);
        return result;
    }

    /// Whether `words` are this type's lanes: as many, with each Boolean and
    /// each sum's tag at most one and each coordinate below its extent. The
    /// side a sum does not hold is not checked, since no arm reads it: its
    /// type may have no values, as `index(0)` has none. The walk skips a
    /// subtree with nothing to check by its lane count, so a real tensor is
    /// one step however many entries it has.
    pub fn admits(self: *const Layout, words: []const u64, input_bound: ?u64) bool {
        if (words.len != self.lanes) return false;
        return self.len == 0 or self.active(0, 0, words, input_bound);
    }

    /// Offsets use the already checked reserved layout. Only active headers
    /// are read, and a list length is admitted before entering its payload.
    fn active(self: *const Layout, at: usize, base: u64, words: []const u64, bound: ?u64) bool {
        std.debug.assert(at < self.len);
        const node = self.nodes[at];
        if (!node.checked or node.lanes == 0) return true;
        const word = words[@intCast(base)];
        switch (node.tag) {
            .boolean => return word <= 1,
            .coordinate => return word < node.count,
            .sum => {
                if (word > 1) return false;
                const left = self.nodes[at + 1];
                return if (word == 0) self.active(at + 1, base + 1, words, bound) else self.active(at + 1 + left.span, base + 1 + left.lanes, words, bound);
            },
            .product => {
                const left = self.nodes[at + 1];
                return self.active(at + 1, base, words, bound) and
                    self.active(at + 1 + left.span, base + left.lanes, words, bound);
            },
            .list, .tensor => {
                const count = if (node.tag == .list) word else node.count;
                if (node.tag == .list) {
                    const ceiling = bound orelse return false;
                    if (count > ceiling or ceiling > node.count) return false;
                }
                const child = self.nodes[at + 1];
                if (!child.checked or child.lanes == 0) return true;
                var index: u64 = 0;
                while (index < count) : (index += 1) {
                    if (!self.active(at + 1, base + @intFromBool(node.tag == .list) +
                        index * child.lanes, words, bound)) return false;
                }
                return true;
            },
            .unit, .natural, .real => unreachable,
        }
    }
};

/// The kinds of a value's lanes, when it has at most `max_components`.
pub const Flat = struct {
    kinds: [max_components]Kind = undefined,
    len: usize = 0,

    pub fn slice(self: *const Flat) []const Kind {
        return self.kinds[0..self.len];
    }
};

/// A lane's leaf node: its tag, a coordinate's extent, and its position.
const Leaf = struct { tag: Node.Tag, count: u64, lane: u64 };

/// The lanes of a layout in order, each tensor's element repeated once per
/// entry. A subtree with no lanes is skipped, so every repetition yields at
/// least one lane and the steps between two lanes are bounded by the nodes.
const Lanes = struct {
    layout: *const Layout,
    cursor: usize = 0,
    lane: u64 = 0,
    /// The open frames, innermost last. A tensor's frame is its node and the
    /// entries left after the current one. A skip's frame is the root of a
    /// subtree to pass over when the walk reaches it: the side a sum does not
    /// hold, when that is its right.
    repeats: [max_type_nodes]struct { node: usize, left: u64, skip: bool = false } = undefined,
    depth: usize = 0,

    /// The next lane, or null after the last. With `checked_only`, a subtree
    /// with nothing to check is skipped by its lane count, and a lane that is
    /// neither a Boolean, a sum's tag, nor a coordinate is never yielded.
    fn next(self: *Lanes, comptime checked_only: bool) ?Leaf {
        const nodes = self.layout.nodes[0..self.layout.len];
        for (0..4 * max_type_nodes) |_| {
            if (self.depth > 0) {
                const top = &self.repeats[self.depth - 1];
                if (top.skip and self.cursor == top.node) {
                    self.lane += nodes[top.node].lanes;
                    self.cursor += nodes[top.node].span;
                    self.depth -= 1;
                    continue;
                }
                if (!top.skip and self.cursor == top.node + nodes[top.node].span) {
                    if (top.left > 0) {
                        top.left -= 1;
                        self.cursor = top.node + 1;
                    } else self.depth -= 1;
                    continue;
                }
            }
            if (self.cursor == nodes.len) {
                std.debug.assert(self.depth == 0);
                std.debug.assert(self.lane == self.layout.lanes);
                return null;
            }
            const node = nodes[self.cursor];
            if (node.lanes == 0 or (checked_only and !node.checked)) {
                self.lane += node.lanes;
                self.cursor += node.span;
                continue;
            }
            switch (node.tag) {
                .product => self.cursor += 1,
                .tensor => {
                    std.debug.assert(node.count > 0);
                    std.debug.assert(self.depth < max_type_nodes);
                    self.repeats[self.depth] = .{ .node = self.cursor, .left = node.count - 1 };
                    self.depth += 1;
                    self.cursor += 1;
                },
                .list => {
                    const leaf = Leaf{ .tag = .list, .count = node.count, .lane = self.lane };
                    self.lane += 1;
                    if (node.count == 0 or nodes[self.cursor + 1].lanes == 0) {
                        self.cursor += node.span;
                    } else {
                        self.repeats[self.depth] = .{ .node = self.cursor, .left = node.count - 1 };
                        self.depth += 1;
                        self.cursor += 1;
                    }
                    return leaf;
                },
                .unit => unreachable,
                .boolean, .natural, .real, .coordinate, .sum => {
                    const leaf = Leaf{ .tag = node.tag, .count = node.count, .lane = self.lane };
                    self.lane += 1;
                    self.cursor += 1;
                    return leaf;
                },
            }
        }
        unreachable;
    }
};

/// The distinct atoms a program names, sorted by their bytes. An atom crosses
/// as one natural word, its position here. The Lean side derives the same table
/// from the module it writes, and sorting makes the table a function of the set
/// of names alone, so the order in which a walk meets them, before or after
/// hoisting, changes no index. Each name borrows from the context the module
/// lives in.
pub const Atoms = struct {
    names: [max_atoms][]const u8 = undefined,
    len: usize = 0,

    /// The index `name` crosses as, or null when the program names no such
    /// atom.
    pub fn index(self: *const Atoms, name: []const u8) ?u64 {
        const at = self.place(name);
        if (at == self.len or !std.mem.eql(u8, self.names[at], name)) return null;
        return at;
    }

    /// The names, in index order.
    pub fn slice(self: *const Atoms) []const []const u8 {
        return self.names[0..self.len];
    }

    /// Add `name` at its sorted place, once. A name past `max_atoms` distinct
    /// ones is refused by name, holding the bound and asking for one more.
    fn insert(self: *Atoms, name: []const u8) Error!void {
        const at = self.place(name);
        if (at < self.len and std.mem.eql(u8, self.names[at], name)) return;
        if (self.len == max_atoms) return refuse(Error.AtomsExceeded, max_atoms, 1);
        std.mem.copyBackwards(
            []const u8,
            self.names[at + 1 .. self.len + 1],
            self.names[at..self.len],
        );
        self.names[at] = name;
        self.len += 1;
    }

    /// The first position whose name is not below `name`.
    fn place(self: *const Atoms, name: []const u8) usize {
        return std.sort.lowerBound([]const u8, self.slice(), name, compare);
    }

    fn compare(name: []const u8, item: []const u8) std.math.Order {
        return std.mem.order(u8, name, item);
    }
};

/// A program's argument and answer, as type keys and as lanes.
pub const Signature = struct {
    /// The argument's type key, `unit` when the program takes none. It borrows
    /// from the context the module lives in.
    argument_key: []const u8,
    /// The value's type key. The answer is this, or `sum(unit,value)` when
    /// `looped`.
    value_key: []const u8,
    /// The module holds a `church.loop`.
    looped: bool,
    /// The value is a function, and the entry applies it to the argument.
    applied: bool,
    arguments: Layout,
    /// The value's lanes. The answer is these, after a tag when `looped`.
    value: Layout,
    /// The answer's lanes: the value's, and one more when `looped`.
    answer_lanes: u64,
    /// The atoms the program names, each at the index it crosses as.
    atoms: Atoms,

    /// Whether these are this signature's argument and answer keys.
    pub fn matches(self: *const Signature, argument: []const u8, answer: []const u8) bool {
        if (!std.mem.eql(u8, argument, self.argument_key)) return false;
        if (!self.looped) return std.mem.eql(u8, answer, self.value_key);
        const prefix = "sum(unit,";
        return answer.len == prefix.len + self.value_key.len + 1 and
            std.mem.startsWith(u8, answer, prefix) and
            std.mem.endsWith(u8, answer, ")") and
            std.mem.eql(u8, answer[prefix.len .. answer.len - 1], self.value_key);
    }
};

/// The single `church.program` a written module holds.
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

/// The block a `church.program` wraps. The writer gives it one block.
pub fn programBlock(program: *ir.Operation) Error!*ir.Block {
    const region = program.getRegion(0) orelse return Error.MalformedModule;
    if (!region.hasOneBlock()) return Error.MalformedModule;
    return region.getEntryBlock() orelse Error.MalformedModule;
}

/// The type key a value carries.
pub fn keyOf(value: *ir.Value) Error![]const u8 {
    return value.type.getDialectParamKey() orelse Error.MalformedModule;
}

fn leafOf(key: []const u8) Error!Node {
    if (std.mem.eql(u8, key, "unit")) return .{ .tag = .unit };
    if (std.mem.eql(u8, key, "bool")) return .{ .tag = .boolean, .lanes = 1, .checked = true };
    if (std.mem.eql(u8, key, "nat") or std.mem.eql(u8, key, "atom")) {
        return .{ .tag = .natural, .lanes = 1 };
    }
    if (std.mem.eql(u8, key, "real") or std.mem.eql(u8, key, "nnreal") or
        std.mem.eql(u8, key, "positive") or std.mem.eql(u8, key, "interval"))
    {
        return .{ .tag = .real, .lanes = 1 };
    }
    return Error.ResultTypeNotCarried;
}

/// Split only at the constructor's own comma, not one in a nested payload.
pub fn splitType(key: []const u8, prefix: []const u8) Error![2][]const u8 {
    if (key.len > max_type_bytes) return refuse(Error.TypeKeyTooLong, 0, key.len);
    const closed = std.mem.endsWith(u8, key, ")");
    if (!std.mem.startsWith(u8, key, prefix) or !closed) return Error.MalformedModule;
    const body = key[prefix.len .. key.len - 1];
    var depth: usize = 0;
    var comma: ?usize = null;
    for (body, 0..) |char, index| switch (char) {
        '(' => depth += 1,
        ')' => {
            if (depth == 0) return Error.MalformedModule;
            depth -= 1;
        },
        ',' => if (depth == 0) {
            if (comma != null) return Error.MalformedModule;
            comma = index;
        },
        else => {},
    };
    const index = comma orelse return Error.MalformedModule;
    if (depth != 0 or index == 0 or index + 1 == body.len) return Error.MalformedModule;
    std.debug.assert(index < body.len);
    return .{ body[0..index], body[index + 1 ..] };
}

/// The lanes of a type, by the rule this file opens with. A bounded preorder
/// traversal writes the nodes, then one pass from the last node back fills
/// each node's span and lanes from its children's, which follow it.
pub fn layoutOf(key: []const u8) Error!Layout {
    return layoutWith(key, null) catch |err|
        if (err == Error.ListPolicyMissing) Error.ResultTypeNotCarried else err;
}

/// Lists require an admitted capacity. Element restrictions are checked even
/// under an empty tensor or a zero-capacity list.
pub fn layoutWith(key: []const u8, capacity: ?u64) Error!Layout {
    if (key.len > max_type_bytes) return refuse(Error.TypeKeyTooLong, 0, key.len);
    var pending: [max_type_nodes]struct { key: []const u8, element: bool } = undefined;
    pending[0] = .{ .key = key, .element = false };
    var depth: usize = 1;
    var result = Layout{};
    for (0..max_type_nodes) |_| {
        if (depth == 0) break;
        depth -= 1;
        const task = pending[depth];
        const current = task.key;
        const sum = std.mem.startsWith(u8, current, "sum(");
        if (sum or std.mem.startsWith(u8, current, "product(")) {
            const parts = try splitType(current, if (sum) "sum(" else "product(");
            try result.push(.{ .tag = if (sum) .sum else .product });
            if (depth + 2 > pending.len) return pastNodes();
            pending[depth] = .{ .key = parts[1], .element = task.element };
            pending[depth + 1] = .{ .key = parts[0], .element = task.element };
            depth += 2;
        } else if (try tensorOf(current)) |tensor| {
            try result.push(.{ .tag = .tensor, .count = tensor.shape.entries() });
            pending[depth] = .{ .key = tensor.element, .element = task.element };
            depth += 1;
        } else if (try @import("list/policy.zig").elementOf(current)) |element| {
            if (task.element) return Error.ListElementNotCarried;
            const count = capacity orelse return Error.ListPolicyMissing;
            if (count > std.math.maxInt(i64)) return Error.ListCapacityLimitExceeded;
            try result.push(.{ .tag = .list, .count = count });
            pending[depth] = .{ .key = element, .element = true };
            depth += 1;
        } else if (try indexOf(current)) |shape| {
            if (shape.rank == 0) try result.push(.{ .tag = .unit });
            for (shape.axes(), 0..) |extent, axis| {
                if (axis + 1 < shape.rank) try result.push(.{ .tag = .product });
                try result.push(
                    .{ .tag = .coordinate, .lanes = 1, .count = extent, .checked = true },
                );
            }
        } else {
            try result.push(leafOf(current) catch |err| {
                if (task.element and err == Error.ResultTypeNotCarried) return Error.ListElementNotCarried;
                return err;
            });
        }
    }
    if (depth != 0) return pastNodes();
    try fill(&result);
    return result;
}

/// Fill each structural node's span, lanes, and whether it is checked, from
/// its children's. Children follow their parent in preorder, so a pass from
/// the last node back meets every child first. The roots of the subtrees
/// finished so far wait on a stack, the leftmost on top.
fn fill(layout: *Layout) Error!void {
    const nodes = layout.nodes[0..layout.len];
    var finished: [max_type_nodes]usize = undefined;
    var count: usize = 0;
    var index = nodes.len;
    while (index > 0) {
        index -= 1;
        const node = &nodes[index];
        const children: usize = switch (node.tag) {
            .product, .sum => 2,
            .tensor, .list => 1,
            else => 0,
        };
        if (count < children) return Error.MalformedModule;
        var span: usize = 1;
        var lanes: u64 = if (node.tag == .sum) 1 else 0;
        var checked = node.tag == .sum;
        for (0..children) |_| {
            count -= 1;
            const child = nodes[finished[count]];
            span += child.span;
            lanes = try total(lanes, child.lanes);
            checked = checked or child.checked;
        }
        if (node.tag == .tensor) {
            lanes = try product(node.count, lanes);
            checked = checked and lanes > 0;
        }
        if (node.tag == .list) {
            lanes = try total(1, try product(node.count, lanes));
            _ = try bytesOf(lanes);
            checked = true;
        }
        if (children > 0) {
            node.span = @intCast(span);
            node.lanes = lanes;
            node.checked = checked;
        }
        finished[count] = index;
        count += 1;
    }
    if (count != @intFromBool(nodes.len > 0)) return Error.MalformedModule;
    layout.lanes = if (nodes.len > 0) nodes[0].lanes else 0;
}

/// The lanes a type takes.
pub fn lanesOf(key: []const u8) Error!u64 {
    return (try layoutOf(key)).lanes;
}

/// The kinds of a type's lanes, for a type of at most `max_components`.
pub fn flatOf(key: []const u8) Error!Flat {
    return (try layoutOf(key)).flat();
}

/// Whether a type holds a tensor, so that conversion keeps its values in
/// memory rather than as scalars.
pub fn bearing(key: []const u8) Error!bool {
    return (try layoutOf(key)).bearing();
}

/// A walk over the operations under a block, in order, that enters one region
/// at a time: an operation's first region, then, on leaving it, the next, at
/// the same depth. So the regions it holds open are exactly those around the
/// operation it visits, and `depth` is the source's nesting, the depth
/// `max_nesting_depth` bounds and the Lean side's `Region.depth` counts. A
/// church operation holds at most `max_regions` regions, and one with more is
/// malformed, so each operation costs one visit and each region one leave,
/// and `max_steps` bounds every walk.
pub const Walk = struct {
    open: [max_nesting_depth]OpenRegion = undefined,
    /// The regions open around the operation last visited.
    depth: usize = 0,
    visits: usize = 0,
    /// The operation last visited, whose first region the next step enters.
    entering: ?*ir.Operation = null,

    /// The most regions one church operation holds.
    pub const max_regions: usize = 2;

    /// The most steps one walk takes, the last answering null: a visit for
    /// each of at most `max_source_operations` operations, and a leave for each
    /// region they hold and for the regions the walk began in.
    pub const max_steps: usize = (1 + max_regions) * max_source_operations + max_regions + 1;

    /// A walk over `block`'s operations and every region under them.
    pub fn init(block: *ir.Block) Walk {
        var walk = Walk{ .depth = 1 };
        walk.open[0] = .{
            .operations = block.getOperations(),
            .block = block,
            .owner = null,
            .next = 0,
        };
        return walk;
    }

    /// A walk over the operations in `op`'s regions and every region under
    /// them. Its depth counts from `op`, whose first region is depth one.
    pub fn under(op: *ir.Operation) Walk {
        return .{ .entering = op };
    }

    /// The next step, or null when the walk is done. An operation past
    /// `max_source_operations` and a region past `max_nesting_depth` are
    /// refused by name.
    pub fn next(self: *Walk) Error!?WalkStep {
        if (self.entering) |op| {
            self.entering = null;
            if (op.getRegion(0)) |region| {
                if (self.depth == self.open.len) return pastNesting();
                self.open[self.depth] = try enter(op, region, 0);
                self.depth += 1;
            }
        }
        if (self.depth == 0) return null;
        const top = &self.open[self.depth - 1];
        if (top.operations.next()) |op| {
            self.visits += 1;
            if (self.visits > max_source_operations) return pastOperations();
            if (op.getRegion(max_regions) != null) return Error.MalformedModule;
            self.entering = op;
            return .{ .visit = op };
        }
        const left: WalkStep = .{ .leave = .{ .owner = top.owner, .block = top.block } };
        if (top.owner) |owner| {
            if (owner.getRegion(top.next)) |region| {
                top.* = try enter(owner, region, top.next);
                return left;
            }
        }
        self.depth -= 1;
        return left;
    }

    fn enter(owner: *ir.Operation, region: *ir.Region, index: usize) Error!OpenRegion {
        const block = region.getEntryBlock() orelse return Error.MalformedModule;
        return .{
            .operations = block.getOperations(),
            .block = block,
            .owner = owner,
            .next = index + 1,
        };
    }
};

/// A region a `Walk` is inside: the operations it has left to visit, and the
/// operation that holds it with the index of the region after it.
const OpenRegion = struct {
    operations: ir.Block.OperationIterator,
    block: *ir.Block,
    owner: ?*ir.Operation,
    next: usize,
};

/// One step of a `Walk`: an operation visited, or a region left.
pub const WalkStep = union(enum) {
    visit: *ir.Operation,
    leave: LeftRegion,
};

/// A region a `Walk` left, and the operation that holds it. The walk's own
/// block has none.
pub const LeftRegion = struct { owner: ?*ir.Operation, block: *ir.Block };

/// What one walk over a program finds: whether it holds a `church.loop`, and
/// the atoms it names.
const Survey = struct { looped: bool, atoms: Atoms };

/// Walk every operation under `block`, at any depth, noting whether one is a
/// `church.loop` and adding each `church.atom`'s value to the program's atoms.
/// An atom past `max_atoms` distinct ones is refused by name.
fn survey(block: *ir.Block) Error!Survey {
    var walk = Walk.init(block);
    var found = Survey{ .looped = false, .atoms = .{} };
    for (0..Walk.max_steps) |_| {
        const step = try walk.next() orelse return found;
        const op = switch (step) {
            .visit => |op| op,
            .leave => continue,
        };
        const name = op.name.name;
        if (std.mem.eql(u8, name, dialect.ChurchDialect.AtomOp.operation_name)) {
            const value = op.getAttrAs(ir.Attribute.StringAttr, "value") orelse
                return Error.MalformedModule;
            try found.atoms.insert(value.getValue());
        }
        const loop = std.mem.eql(u8, name, dialect.ChurchDialect.LoopOp.operation_name);
        found.looped = found.looped or loop;
    }
    return pastOperations();
}

/// The signature of a written module, by the rule this file opens with, and
/// the atoms it names. An atom past `max_atoms` is refused here, before any
/// type is read, so it is refused by name.
fn shapeOf(module: *ir.Operation) Error!Signature {
    const program = try programOf(module);
    const body = try programBlock(program);
    const parameters = body.arguments.items;
    if (parameters.len > 1) return Error.MalformedModule;
    const found = try survey(body);
    const looped = found.looped;
    const result = try keyOf(program.getResult(0) orelse return Error.MalformedModule);
    var signature = Signature{
        .argument_key = "unit",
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
    } else if (std.mem.startsWith(u8, result, "arrow(")) {
        const parts = try splitType(result, "arrow(");
        signature.argument_key = parts[0];
        signature.value_key = parts[1];
        signature.applied = true;
    }
    return signature;
}

pub fn of(module: *ir.Operation) Error!Signature {
    var signature = try shapeOf(module);
    signature.arguments = try layoutOf(signature.argument_key);
    signature.value = try layoutOf(signature.value_key);
    signature.answer_lanes = try total(signature.value.lanes, @intFromBool(signature.looped));
    return signature;
}

/// Consume the descriptors retained by the successful checker for this exact
/// unchanged source. Keys borrow the IR; layouts are owned values.
pub fn qualified(plan: *const @import("list/checker.zig").Plan) Error!Signature {
    var result = try shapeOf(plan.module);
    if (!std.mem.eql(u8, result.argument_key, plan.input.key) or
        !std.mem.eql(u8, result.value_key, plan.output.key)) return Error.MalformedModule;
    result.arguments = plan.input.boundary;
    result.value = plan.output.boundary;
    result.answer_lanes = try total(result.value.lanes, @intFromBool(result.looped));
    return result;
}
