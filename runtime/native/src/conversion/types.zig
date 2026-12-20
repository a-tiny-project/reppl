const std = @import("std");
const choir = @import("choir");
const accy = @import("accy");
const philox = @import("philox");

const engine = @import("../engine.zig");
const hoist = @import("../hoist.zig");
const data_owner = @import("../data/root.zig");
const signature = @import("../signature.zig");
const internal_layout = @import("../internal_layout.zig");
const weight_owner = @import("../weight.zig");
const operation_table = @import("../operations.zig");
const words_owner = @import("../words.zig");
const Emission = @import("../emission.zig").Emission;

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const FuncDialect = choir.dialects.FuncDialect;
const ScfDialect = choir.dialects.ScfDialect;
const LaneDialect = accy.choir.lane.LaneDialect;

pub fn isQuiet(name: []const u8) bool {
    const mnemonic = weight_owner.parseMnemonic(name) orelse return false;
    return operation_table.flags(mnemonic).is_quiet;
}

pub const Kind = signature.Kind;
pub const Mode = signature.Mode;
pub const Precision = weight_owner.Precision;
pub const Lane = weight_owner.Lane;
pub const Words = words_owner.Words;

pub const linear_notes = 64;

pub const max_components = signature.max_components;

pub const cleared_singly = 3;

pub const default_closure_heap_bytes: u64 = 65536;

pub const closure_frame_words: u64 = 8192;

pub const uniform_symbol: []const u8 = "reppl_church_uniform";

pub const word_symbol: []const u8 = "reppl_church_word";

pub const scan_symbol: []const u8 = "church_categorical_scan";

pub const guide_symbol: []const u8 = "church_categorical_guide";

pub const target_symbol: []const u8 = "church_categorical_target";

pub const closure_alloc_symbol: []const u8 = "church_closure_alloc";

pub const latch_word_symbol: []const u8 = "church_latch_word";

pub const entry_symbol: []const u8 = "sample";

pub const hold_symbol: []const u8 = "hold";

pub fn stagedLanes(allocator: std.mem.Allocator, key: []const u8, weights: weight_owner.Mode) Error!?u64 {
    const boundary = try internal_layout.layoutIn(allocator, key, .linear);
    defer boundary.deinit(allocator);
    const memory = try internal_layout.layoutIn(allocator, key, weights);
    defer memory.deinit(allocator);
    if (!boundary.bearing() or memory.lanes == boundary.lanes) return null;
    return memory.lanes;
}

pub const max_loop_lanes: usize = max_components - loop_control_values;

pub const loop_control_values: usize = 2;

pub const Error = signature.Error || data_owner.arena.Error || data_owner.chain.Error || error{
    MnemonicNotCarried,
    EffectfulFunction,
    TensorStorageExceeded,
    DrawAddressExceeded,
    TensorBesideMemory,
    TensorBesideDeclaredData,
    TensorBesideShapeChain,
    TensorBesideClosure,
    PrefixSumsExceeded,
    CategoricalLanesExceeded,
    LoopLanesExceeded,
    FramesExceeded,
    WeightRuleMissing,
    OutOfMemory,
};

pub const carried_mnemonics = names: {
    const fields = @typeInfo(weight_owner.Mnemonic).@"enum".field_names;
    var names: [fields.len][]const u8 = undefined;
    for (fields, &names) |field, *name| name.* = weight_owner.mnemonic_prefix ++ field;
    const read = names;
    break :names read;
};

pub const reduction_partials: usize = 8;

pub const Discharge = enum {
    none,
    term,
    fold,
};

pub const Options = struct {
    hoist: bool = true,
    categorical: Search = .guide,
    discharge: Discharge = .fold,
    weights: weight_owner.Mode = .wide,
    precision: Precision = .f64,
    reuse: bool = true,
    held: bool = false,
    relay: bool = true,
    compact_arena: bool = true,
};

pub const Search = enum { binary, guide };

pub const max_status_words: u64 = 1;

pub const Reason = enum(u64) {
    none = 0,
    numerical = 1,
    domain = 2,
    closure_storage = 3,
    closure_frames = 4,
};

pub const lost_flag: u64 = 1;

pub const held_reason: u64 = 2;

pub fn runningWord(reason: Reason) u64 {
    return @backingInt(reason) * held_reason;
}

pub const Reader = enum { call, caller };

pub const LeafCheck = enum { numeric, exact_zero };

pub const ReductionInput = union(enum) {
    memory: View,
    lanes: struct { values: []const *ir.Value, shape: signature.Shape, offset: ?*ir.Value = null },
};

pub const ReductionPosition = union(enum) { fixed: u64, dynamic: *ir.Value };

pub const ReductionLoop = union(enum) {
    memory: ScfDialect.ForOp,
    lanes: LaneDialect.WalkOp,

    pub fn body(self: ReductionLoop) *ir.Block {
        return switch (self) {
            .memory => |loop| loop.getBodyBlock(),
            .lanes => |loop| loop.getBody(),
        };
    }
    pub fn position(self: ReductionLoop) *ir.Value {
        return switch (self) {
            .memory => |loop| loop.getInductionVar(),
            .lanes => |loop| loop.getBody().arguments.items[0],
        };
    }
    pub fn carried(self: ReductionLoop) []const *ir.Value {
        return switch (self) {
            .memory => |loop| loop.getIterArgs(),
            .lanes => |loop| loop.getBody().arguments.items[1..],
        };
    }
    pub fn result(self: ReductionLoop, index: usize) *ir.Value {
        return switch (self) {
            .memory => |loop| loop.getResult(index).?,
            .lanes => |loop| loop.op.getResult(index).?,
        };
    }
};

pub const Reduced = struct { value: Term, nonzero: ?*ir.Value = null };

pub const Term = struct {
    s: *ir.Value,
    e: ?*ir.Value = null,

    pub fn laneCount(lanes: u64) Error!usize {
        return switch (lanes) {
            1, 2 => @intCast(lanes),
            else => Error.MalformedModule,
        };
    }

    pub fn at(lanes: []const *ir.Value, index: usize, width: usize) Term {
        return .{ .s = lanes[index * width], .e = if (width == 2) lanes[index * width + 1] else null };
    }

    pub fn put(self: Term, lanes: []*ir.Value, index: usize, width: usize) void {
        lanes[index * width] = self.s;
        if (width == 2) lanes[index * width + 1] = self.e.?;
    }

    pub fn value(self: Term) Error!Value {
        return if (self.e) |e| Value.fromLanes(&.{ self.s, e }) else Value.fromLanes(&.{self.s});
    }
};

pub const ArenaPlace = struct { word: u64, lanes: u64, weights: signature.Mode, input_words: ?u64 = null };

pub const Workspace = struct {
    budget: u64,
    need: u64 = 0,
    sum: u64 = 0,
    refused: ?Refusal = null,
    closure_heap: u64 = default_closure_heap_bytes,
    closure_heap_bytes: u64 = 0,
    closure_heap_exhausted: ?usize = null,
    closure_frames: u64 = closure_frame_words * @sizeOf(u64),
    closure_frame_bytes: u64 = 0,
    closure_exhausted: ?usize = null,
    status: ?usize = null,
    data_exhausted: ?usize = null,
    data_arena: ?ArenaPlace = null,
    data_input: ?usize = null,
    hybrid_exhausted: ?usize = null,
    draw_sites: u32 = 0,

    pub const Refusal = struct { in_use: u64, request: u64 };
};

pub const Environment = ?usize;

pub const Closure = struct { body: *ir.Block, environment: Environment };

pub const Image = struct { at: u64, capacity: u64 };

pub const Cell = struct { element: Value, rest: ?*const Cell, length: u64 };

pub const WrittenList = struct {
    head: ?*const Cell = null,
    positions: ?signature.Shape = null,

    fn positionCount(self: WrittenList) u64 {
        return if (self.positions) |shape| shape.entries() else 0;
    }

    pub fn length(self: WrittenList) u64 {
        return if (self.head) |cell| cell.length else self.positionCount();
    }

    pub fn storedLength(self: WrittenList) u64 {
        return self.length() - self.positionCount();
    }

    pub fn prepend(self: WrittenList, allocator: std.mem.Allocator, value: Value) Error!WrittenList {
        const cell = try allocator.create(Cell);
        cell.* = .{ .element = value, .rest = self.head, .length = try signature.total(self.length(), 1) };
        return .{ .head = cell, .positions = self.positions };
    }

    pub fn coordinates(shape: signature.Shape, o: data_owner.Ops, turn: *ir.Value, out: []*ir.Value) Error!void {
        if (out.len != shape.rank) return Error.MalformedModule;
        if (shape.rank == 0) return;
        const zero = try o.nat(0);
        if (shape.entries() == 0) {
            @memset(out, zero);
            return;
        }
        const end = try o.nat(shape.entries());
        const reversed = try o.op(ArithDialect.SubOp, end, turn);
        var flat = try o.pick(try o.cmp(.ult, reversed, end), reversed, zero);
        var axis = shape.rank;
        while (axis > 1) {
            axis -= 1;
            const extent = try o.nat(shape.axes()[axis]);
            out[axis] = try o.op(ArithDialect.RemOp, flat, extent);
            flat = try o.op(ArithDialect.DivOp, flat, extent);
        }
        out[0] = flat;
    }
};

pub const FlatList = struct {
    elements: *ir.Value,
    length: *ir.Value,
    max_len: u64,
    field_lanes: u64,
    elem_key: []const u8,
};

pub const Deferred = struct { op: *ir.Operation, environment: Environment };

pub const Pack = struct { items: [max_components]*ir.Value = undefined, len: usize = 0 };

pub const View = words_owner.View;

pub const PrefixSum = struct {
    weights: View,
    sums: View,
    total: *ir.Value,
    live: ?*ir.Value = null,
    guide: ?Guide = null,
};

pub const Guide = struct { table: View, shift: *ir.Value };

pub fn definedBy(value: *ir.Value, name: []const u8) ?*ir.Operation {
    const owner: *ir.Operation = switch (value.kind) {
        .op_result => |info| @ptrCast(@alignCast(info.owner)),
        .block_argument => return null,
    };
    return if (std.mem.eql(u8, owner.name.name, name)) owner else null;
}

pub fn maskOf(weights: *ir.Value) Error!?*ir.Operation {
    const op = definedBy(weights, "church.tabulate") orelse return null;
    const body = op.getRegion(0).?.getEntryBlock() orelse return Error.MalformedModule;
    if (body.arguments.items.len != 1) return null;
    var operations = body.getOperations();
    const yield_op = while (operations.next()) |inner| {
        if (std.mem.eql(u8, inner.name.name, "church.yield")) break inner;
    } else return Error.MalformedModule;
    const yielded = yield_op.getOperand(0) orelse return Error.MalformedModule;
    const select = definedBy(yielded, "church.select") orelse return null;
    const condition = select.getOperand(0) orelse return Error.MalformedModule;
    const compare = definedBy(condition, "church.nat_lt") orelse return null;
    const label = compare.getOperand(0) orelse return Error.MalformedModule;
    const read = definedBy(label, "church.tensor_index") orelse return null;
    if (read.getOperand(1) != body.arguments.items[0]) return null;
    const table = read.getOperand(0) orelse return Error.MalformedModule;
    if (!try identityLabels(table)) return null;
    const bound = compare.getOperand(1) orelse return Error.MalformedModule;
    if (!try hoist.outside(bound, null, body)) return null;
    const masked = select.getOperand(2) orelse return Error.MalformedModule;
    const zero = definedBy(masked, "church.nnreal") orelse return null;
    if (try realValue(zero) != 0) return null;
    return compare;
}

pub fn pastBoundIsZero(body: *ir.Block, compare: *ir.Operation) Error!bool {
    var operations = body.getOperations();
    var compared = false;
    while (operations.next()) |inner| {
        if (inner == compare) {
            compared = true;
        } else if (!compared) {
            if (!either(inner.name.name, "church.tensor", "church.tensor_index")) return false;
            if (try signature.numericLiteralValid(inner.allocator, inner) == false) return false;
        } else if (inner.getResult(0)) |made| {
            if (made.first_use == null) return false;
        }
    }
    return true;
}

pub fn identityLabels(table: *ir.Value) Error!bool {
    const op = definedBy(table, "church.tensor") orelse return false;
    const key = try signature.keyOf(table);
    const tensor = try signature.tensorOf(op.allocator, key) orelse return Error.MalformedModule;
    defer tensor.shape.deinit(op.allocator);
    if (tensor.shape.rank != 1 or !std.mem.eql(u8, tensor.element, "nat")) return false;
    const root = op.getAttr("entries") orelse return Error.MalformedModule;
    var storage: [signature.max_literal_lanes]i64 = undefined;
    const words = try signature.literalWords(op.allocator, key, root, &storage);
    for (words, 0..) |word, position| {
        if (word != @as(i64, @intCast(position))) return false;
    }
    return true;
}

pub fn categoricalPositive(op: *ir.Operation) Error!bool {
    var attrs = op.getAttrs();
    const attr = attrs.next() orelse return false;
    if (!std.mem.eql(u8, attr.name, "positive") or attrs.next() != null)
        return Error.MalformedModule;
    const value = attr.value.cast(ir.Attribute.BoolAttr) orelse return Error.MalformedModule;
    return value.getValue();
}

pub const Store = struct { to: View, key: []const u8 };

pub const Value = union(enum) {
    scalar: *ir.Value,
    closure: Closure,
    pack: Pack,
    view: View,
    leaves: []const *ir.Value,
    pair: Deferred,
    split,
    list: WrittenList,
    flat_list: FlatList,
    injected: Deferred,
    table: Closure,

    pub fn laneCount(self: Value) Error!usize {
        return switch (self) {
            .scalar => 1,
            .pack => |pack| pack.len,
            .leaves => |leaves| leaves.len,
            else => Error.ResultTypeNotCarried,
        };
    }

    pub fn allocated(self: Value, allocator: std.mem.Allocator) Error![]*ir.Value {
        return self.flatten(try allocator.alloc(*ir.Value, try self.laneCount()));
    }

    pub fn flatten(self: Value, output: []*ir.Value) Error![]*ir.Value {
        return switch (self) {
            .scalar => |value| result: {
                if (output.len == 0) return signature.refuse(Error.ValueLanesExceeded, 0, 1);
                output[0] = value;
                break :result output[0..1];
            },
            .pack => |pack| result: {
                if (pack.len > output.len) return signature.refuse(Error.ValueLanesExceeded, 0, pack.len);
                @memcpy(output[0..pack.len], pack.items[0..pack.len]);
                break :result output[0..pack.len];
            },
            .leaves => |held| result: {
                if (held.len > output.len) return signature.refuse(Error.ValueLanesExceeded, 0, held.len);
                @memcpy(output[0..held.len], held);
                break :result output[0..held.len];
            },
            else => Error.ResultTypeNotCarried,
        };
    }

    pub fn fromLanes(values: []const *ir.Value) Error!Value {
        if (values.len > max_components) {
            return signature.refuse(Error.ValueLanesExceeded, 0, values.len);
        }
        if (values.len == 1) return .{ .scalar = values[0] };
        var pack = Pack{ .len = values.len };
        @memcpy(pack.items[0..values.len], values);
        return .{ .pack = pack };
    }
};

pub const LoopCompaction = struct {
    pin: *ir.Value,
    holds_data: bool = false,
    meta: View = undefined,
    meta_offset: *ir.Value = undefined,
    state_view: View = undefined,
    state_key: []const u8 = "",
    state_flat_len: usize = 0,
};

pub const Attempt = struct { counter: *ir.Value, bound: i64, nested: bool = false, compaction: ?LoopCompaction = null };

pub const Laid = union(enum) {
    view: View,
    words: struct { items: [max_components]*ir.Value = undefined, len: usize },

    pub fn wordAt(self: *const Laid, o: data_owner.Ops, position: u64) data_owner.fold.Error!*ir.Value {
        return switch (self.*) {
            .view => |from| o.load(try o.past(from, position)),
            .words => |*held| word: {
                if (position >= held.len) return error.MalformedModule;
                break :word held.items[@intCast(position)];
            },
        };
    }
};

pub const Fill = struct {
    words: words_owner.Words,
    laid: *const Laid,
    from: u64,
    lanes: u64,

    pub fn write(self: Fill, block: *ir.Block, to: View) data_owner.fold.Error!void {
        const o: data_owner.Ops = .{ .words = self.words, .block = block };
        for (0..try signature.hostSize(self.lanes)) |lane| {
            try o.store(try self.laid.wordAt(o, self.from + lane), try o.past(to, lane));
        }
    }
};

pub const Coordinates = struct {
    words: words_owner.Words,
    held: []const *ir.Value,

    pub fn write(self: Coordinates, block: *ir.Block, to: View) data_owner.fold.Error!void {
        const o: data_owner.Ops = .{ .words = self.words, .block = block };
        for (self.held, 0..) |word, lane| try o.store(word, try o.past(to, lane));
    }
};

pub fn rollOne(
    allocator: std.mem.Allocator,
    o: data_owner.Ops,
    arena: data_owner.Arena,
    declaration: *const data_owner.Declaration,
    tag: usize,
    laid: *const Laid,
    part: u64,
    active: ?*ir.Value,
) Error![2]*ir.Value {
    const constructor = &declaration.slice()[tag];
    const kids = try allocator.alloc(*ir.Value, constructor.child_count);
    for (kids, 0..) |*child, index| {
        child.* = try laid.wordAt(o, part + constructor.field_lanes + index);
    }
    const fill: Fill = .{
        .words = o.words,
        .laid = laid,
        .from = part,
        .lanes = constructor.field_lanes,
    };
    const rolled = try arena.roll(o.block, constructor, tag, fill, kids, active);
    return .{ rolled.offset, rolled.fits };
}

pub const Into = union(enum) {
    view: View,
    words: []*ir.Value,

    pub fn put(self: Into, o: data_owner.Ops, position: u64, word: *ir.Value) Error!void {
        switch (self) {
            .view => |to| try o.store(word, try o.past(to, position)),
            .words => |held| {
                if (position >= held.len) return Error.MalformedModule;
                held[@intCast(position)] = word;
            },
        }
    }

    pub fn from(self: Into, o: data_owner.Ops, at: u64) Error!Into {
        return switch (self) {
            .view => |to| .{ .view = try o.past(to, at) },
            .words => |held| if (at <= held.len) .{ .words = held[@intCast(at)..] } else Error.MalformedModule,
        };
    }
};

pub const LayerNode = struct {
    declaration: *const data_owner.Declaration,
    sort: u8,
    layer: *const data_owner.layout.Layer,
    arena: data_owner.Arena,
    at: View,
    tag: ?*ir.Value,
    results: ?struct { node: data_owner.fold.Node, lanes: []const u64 },

    pub fn partWidth(self: LayerNode, constructor: *const data_owner.Constructor) Error!u64 {
        var width = constructor.field_lanes;
        for (constructor.kids()) |kid| {
            width += if (self.results) |results| results.lanes[kid] else 1;
        }
        std.debug.assert(width <= self.layer.lanes);
        return width;
    }

    pub fn partWords(
        self: LayerNode,
        o: data_owner.Ops,
        constructor: *const data_owner.Constructor,
        into: Into,
    ) Error!void {
        var position: u64 = 0;
        for (0..try signature.hostSize(constructor.field_lanes)) |lane| {
            try into.put(o, position, try o.load(try o.past(self.at, 1 + lane)));
            position += 1;
        }
        for (constructor.kids(), 0..) |kid, child| {
            const results = self.results orelse {
                const word = try self.arena.child(o.block, constructor, self.at, child);
                try into.put(o, position, word);
                position += 1;
                continue;
            };
            const from = try results.node.result(o.block, constructor, child);
            for (0..try signature.hostSize(if (kid < results.lanes.len) results.lanes[kid] else 0)) |lane| {
                try into.put(o, position, try o.load(try o.past(from, lane)));
                position += 1;
            }
        }
    }
};

pub fn declarationOf(allocator: std.mem.Allocator, key: []const u8, mode: Mode) Error!data_owner.Declaration {
    const term = try signature.Term.parse(allocator, key);
    defer term.deinit(allocator);
    var found: ?data_owner.Declaration = null;
    errdefer if (found) |*declaration| declaration.deinit(allocator);
    for (0..term.len) |index| {
        const named = term.head(index) orelse continue;
        if (named != .data) continue;
        if (found == null) {
            found = data_owner.Declaration.parseIn(allocator, term.text(key, index), mode) catch |err| {
                signature.widenUncarried(key);
                return err;
            };
        } else {
            data_owner.Declaration.validate(allocator, term.text(key, index), mode) catch |err| {
                signature.widenUncarried(key);
                return err;
            };
        }
    }
    return found orelse Error.MalformedModule;
}

pub const OpenFold = struct {
    declaration: data_owner.Declaration,
    walk: data_owner.Walk,
    closures: []Closure,
    functions: []Value,
    arrows: [][]const u8,
    layers: [][]const u8,
    results: [][]const u8,
    child_lanes: []u64,
    sites: []Site,
    site_count: u8,
    occurrence: Occurrence = .{},

    pub fn resultOf(self: *const OpenFold, site: u8) []const u8 {
        std.debug.assert(site < self.site_count);
        return self.results[self.sites[site].node.sort];
    }
};

pub const Site = struct { block: *ir.Block, node: data_owner.fold.Node, live: *ir.Value };

pub const Sites = struct {
    open: *OpenFold,

    pub fn apply(
        self: Sites,
        block: *ir.Block,
        node: data_owner.fold.Node,
        live: *ir.Value,
    ) data_owner.fold.Error!void {
        const open = self.open;
        std.debug.assert(open.site_count < open.sites.len);
        open.sites[open.site_count] = .{ .block = block, .node = node, .live = live };
        open.site_count += 1;
    }
};

pub const DataTurn = struct { fold: u32, site: u8 };

pub const ChainSite = struct { block: *ir.Block, node: data_owner.chain.Node, live: *ir.Value };

pub const OpenChain = struct {
    write: ?@import("chain_write.zig").Write = null,
    over: union(enum) { list: data_owner.chain.Plan, shape: data_owner.chain.Positions },
    state_lanes: u64,
    capture_lanes: u64,
    guarded: bool,
    environment: Environment,
    bodies: []*ir.Block,
    sites: []ChainSite,
    site_count: u8,
    state_key: []const u8,
    capture_key: []const u8,
    compaction: ?LoopCompaction = null,
    occurrence: Occurrence = .{},
};

pub const ChainSites = struct {
    open: *OpenChain,

    pub fn apply(self: ChainSites, block: *ir.Block, node: data_owner.chain.Node, live: *ir.Value) data_owner.chain.Error!void {
        const open = self.open;
        std.debug.assert(open.site_count < open.sites.len);
        open.sites[open.site_count] = .{ .block = block, .node = node, .live = live };
        open.site_count += 1;
    }
};

pub const ChainTurn = struct { chain: u32, site: u8 };

pub const Occurrence = struct { value: ?*ir.Value = null, extent: u64 = 1 };

pub const MapFrame = struct { position: *ir.Value, key: []const u8, occurrence: Occurrence };

pub const Turn = struct { next: []const *ir.Value, occurrence: Occurrence };

pub const Leaf = struct { kind: Lane, dims: []const i64 };

pub const map_key_codes: u64 = 8;

pub const map_key_dead: u64 = 1;

pub const map_key_never: u64 = std.math.maxInt(i64);

pub fn definedIn(block: *ir.Block, value: *const ir.Value) bool {
    if (value.getOwnerBlock()) |owner| return owner == @as(*anyopaque, block);
    const defining: *ir.Operation = @ptrCast(@alignCast(value.getDefiningOp().?));
    return defining.getBlock() == block;
}

pub fn definedUnder(op: *ir.Operation, value: *const ir.Value) bool {
    const defining: *ir.Operation = if (value.getDefiningOp()) |found|
        @ptrCast(@alignCast(found))
    else owner: {
        const block: *ir.Block = @ptrCast(@alignCast(value.getOwnerBlock().?));
        break :owner block.getParentOperation() orelse return false;
    };
    return defining == op or op.isProperAncestor(defining);
}

pub fn loopBound(op: *ir.Operation) Error!i64 {
    const attr = op.getAttrAs(ir.Attribute.IntegerAttr, "bound") orelse return unbounded_attempts;
    const bound = attr.getValue();
    if (bound < 0) return Error.MalformedModule;
    return bound;
}

pub const unbounded_attempts: i64 = std.math.maxInt(i64);

pub fn integerAttribute(op: *ir.Operation, name: []const u8) Error!i64 {
    const attr = op.getAttrAs(ir.Attribute.IntegerAttr, name) orelse
        return Error.MalformedModule;
    return attr.getValue();
}

pub fn realValue(op: *ir.Operation) Error!f64 {
    const attr = op.getAttrAs(ir.Attribute.FloatAttr, "value") orelse
        return Error.MalformedModule;
    if (attr.width != 64) return Error.MalformedModule;
    return attr.getValue();
}

pub fn boundOf(coordinate: *ir.Value) ?u64 {
    if (coordinate.getDefiningOp() == null) {
        const block_any = coordinate.getOwnerBlock() orelse return null;
        const block: *ir.Block = @ptrCast(@alignCast(block_any));
        const parent = block.getParentOperation() orelse return null;
        if (std.mem.eql(u8, parent.name.name, LaneDialect.MapOp.operation_name)) {
            const first = parent.getResult(0) orelse return null;
            var arena_buf: [512]u8 = undefined;
            var fba = std.heap.FixedBufferAllocator.init(&arena_buf);
            const decoded = accy.choir.dialect.decodeTensorType(fba.allocator(), first.type) catch return null;
            for (block.arguments.items, 0..) |arg, idx| {
                if (arg == coordinate and idx < decoded.dims.len and decoded.dims[idx] >= 0) {
                    return @intCast(decoded.dims[idx]);
                }
            }
        }
        return null;
    }
    const defining = coordinate.getDefiningOp().?;
    const op: *ir.Operation = @ptrCast(@alignCast(defining));
    if (std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) {
        const value: u64 = @bitCast(constantInt(op) orelse return null);
        return std.math.add(u64, value, 1) catch null;
    }
    if (!std.mem.eql(u8, op.name.name, ArithDialect.CastOp.operation_name)) return null;
    const induction = op.getOperand(0) orelse return null;
    if (induction.getDefiningOp() != null) return null;
    const block_any = induction.getOwnerBlock() orelse return null;
    const block: *ir.Block = @ptrCast(@alignCast(block_any));
    const loop_op = block.getParentOperation() orelse return null;
    if (!std.mem.eql(u8, loop_op.name.name, ScfDialect.ForOp.operation_name)) return null;
    const loop = ScfDialect.ForOp{ .op = loop_op };
    if (loop.getInductionVar() != induction) return null;
    if ((constantOf(loop.getLowerBound()) orelse return null) != 0) return null;
    if ((constantOf(loop.getStep()) orelse return null) != 1) return null;
    const upper = constantOf(loop.getUpperBound()) orelse return null;
    return @bitCast(upper);
}

pub fn constantInt(op: *ir.Operation) ?i64 {
    if (!std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) return null;
    const attribute = op.getAttrAs(ir.Attribute.IntegerAttr, "value") orelse return null;
    return attribute.getValue();
}

pub fn constantOf(value: *ir.Value) ?i64 {
    const defining = value.getDefiningOp() orelse return null;
    return constantInt(@ptrCast(@alignCast(defining)));
}

pub fn zeroLane(ctx: *ir.Context, target: *ir.Block, kind: Lane, bit: bool) Error!*ir.Value {
    return zeroLaneIn(null, ctx, target, kind, bit, .f64);
}

pub fn zeroLaneWith(emission: ?*Emission, ctx: *ir.Context, target: *ir.Block, kind: Lane, bit: bool) Error!*ir.Value {
    return zeroLaneIn(emission, ctx, target, kind, bit, .f64);
}

pub fn zeroLaneIn(
    emission: ?*Emission,
    ctx: *ir.Context,
    target: *ir.Block,
    kind: Lane,
    bit: bool,
    precision: Precision,
) Error!*ir.Value {
    const typ = try nativeTypeIn(ctx, kind, precision);
    const op = switch (kind) {
        .boolean => (ArithDialect.ConstantOp.createBool(
            ctx,
            .unknown,
            bit,
        ) catch return Error.OutOfMemory).op,
        .natural, .exponent => (ArithDialect.ConstantOp.createInt(
            ctx,
            .unknown,
            typ,
            0,
        ) catch return Error.OutOfMemory).op,
        .real => (ArithDialect.ConstantOp.createFloat(
            ctx,
            .unknown,
            typ,
            0,
        ) catch return Error.OutOfMemory).op,
    };
    if (emission) |owner| return owner.place(target, op);
    target.addOperation(op) catch return Error.OutOfMemory;
    return op.getResult(0).?;
}

pub fn nativeType(ctx: *ir.Context, result: Lane) Error!ir.Type {
    return nativeTypeIn(ctx, result, .f64);
}

pub fn nativeTypeIn(ctx: *ir.Context, result: Lane, precision: Precision) Error!ir.Type {
    return ArithDialect.getScalarType(ctx, switch (result) {
        .boolean => .bool,
        .natural => .u64,
        .real => if (precision == .f32) .f32 else .f64,
        .exponent => .i64,
    }) catch Error.OutOfMemory;
}

pub const Binary = operation_table.Binary;

pub fn numericOf(name: []const u8) ?operation_table.Numeric {
    return operation_table.numeric(weight_owner.parseMnemonic(name) orelse return null);
}

pub fn binary(name: []const u8) ?Binary {
    return switch (numericOf(name) orelse return null) {
        .binary => |kind| kind,
        .analytic, .reduction => null,
    };
}

pub const Analytic = operation_table.Analytic;

pub fn analytic(name: []const u8) ?Analytic {
    return switch (numericOf(name) orelse return null) {
        .analytic => |kind| kind,
        .binary, .reduction => null,
    };
}

pub fn analyticOp(
    ctx: *ir.Context,
    entry: *ir.Block,
    kind: Analytic,
    value: *ir.Value,
) Error!*ir.Operation {
    return analyticOpIn(ctx, entry, kind, value, false);
}

pub fn analyticOpIn(
    ctx: *ir.Context,
    entry: *ir.Block,
    kind: Analytic,
    value: *ir.Value,
    is_lanes: bool,
) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    const f64_ty = ArithDialect.getScalarType(ctx, .f64) catch return Error.OutOfMemory;
    const f32_ty = ArithDialect.getScalarType(ctx, .f32) catch return Error.OutOfMemory;
    const is_f32 = value.type.eql(f32_ty);
    if (!is_f32 and !value.type.eql(f64_ty)) return Error.MalformedModule;
    const real = value.type;
    return switch (kind) {
        .exp => (ArithDialect.ExpOp.create(ctx, loc, value) catch return Error.OutOfMemory).op,
        .sin => (ArithDialect.SinOp.create(ctx, loc, value) catch return Error.OutOfMemory).op,
        .cos => (ArithDialect.CosOp.create(ctx, loc, value) catch return Error.OutOfMemory).op,
        .normal_cdf, .log_normal_cdf => @import("normal.zig").emit(ctx, entry, value, kind == .log_normal_cdf),
        .tanh => if (is_f32)
            (ArithDialect.TanhOp.create(ctx, loc, value) catch return Error.OutOfMemory).op
        else if (is_lanes)
            emitTanhLanes(ctx, entry, real, value)
        else
            emitTanh(ctx, entry, real, value),
        .logistic => emitLogistic(ctx, entry, real, value, is_f32),
        .log => (ArithDialect.LogOp.create(ctx, loc, value) catch return Error.OutOfMemory).op,
        .lgamma => (FuncDialect.CallOp.create(ctx, loc, engine.lgamma_symbol, &.{value}, &.{real}) catch
            return Error.OutOfMemory).op,
        .log1p => (ArithDialect.Log1pOp.create(ctx, loc, value) catch return Error.OutOfMemory).op,
        .sqrt => (ArithDialect.SqrtOp.create(ctx, loc, value) catch return Error.OutOfMemory).op,
        .pi => (ArithDialect.ConstantOp.createFloat(ctx, loc, real, std.math.pi) catch
            return Error.OutOfMemory).op,
    };
}

fn emitTanhLanes(
    ctx: *ir.Context,
    target: *ir.Block,
    real: ir.Type,
    value: *ir.Value,
) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    const a = try place(target, (ArithDialect.AbsOp.create(ctx, loc, value) catch return Error.OutOfMemory).op);
    const cap = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 22.0) catch return Error.OutOfMemory).op);
    const gt_cap = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .gt, a, cap) catch return Error.OutOfMemory).op);
    const c = try place(target, (ArithDialect.SelectOp.create(ctx, loc, gt_cap, cap, a) catch return Error.OutOfMemory).op);
    const neg_two = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, -2.0) catch return Error.OutOfMemory).op);
    const neg_2c = try place(target, (ArithDialect.MulOp.create(ctx, loc, neg_two, c) catch return Error.OutOfMemory).op);
    const e = try place(target, (ArithDialect.ExpOp.create(ctx, loc, neg_2c) catch return Error.OutOfMemory).op);
    const one = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 1.0) catch return Error.OutOfMemory).op);
    const one_minus_e = try place(target, (ArithDialect.SubOp.create(ctx, loc, one, e) catch return Error.OutOfMemory).op);
    const one_plus_e = try place(target, (ArithDialect.AddOp.create(ctx, loc, one, e) catch return Error.OutOfMemory).op);
    const exp_mag = try place(target, (ArithDialect.DivOp.create(ctx, loc, one_minus_e, one_plus_e) catch return Error.OutOfMemory).op);
    const a2 = try place(target, (ArithDialect.MulOp.create(ctx, loc, a, a) catch return Error.OutOfMemory).op);
    const c9 = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 62.0 / 2835.0) catch return Error.OutOfMemory).op);
    const c7 = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, -17.0 / 315.0) catch return Error.OutOfMemory).op);
    const c5 = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 2.0 / 15.0) catch return Error.OutOfMemory).op);
    const c3 = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, -1.0 / 3.0) catch return Error.OutOfMemory).op);
    const p1 = try place(target, (ArithDialect.AddOp.create(ctx, loc, c7, try place(target, (ArithDialect.MulOp.create(ctx, loc, a2, c9) catch return Error.OutOfMemory).op)) catch return Error.OutOfMemory).op);
    const p2 = try place(target, (ArithDialect.AddOp.create(ctx, loc, c5, try place(target, (ArithDialect.MulOp.create(ctx, loc, a2, p1) catch return Error.OutOfMemory).op)) catch return Error.OutOfMemory).op);
    const p3 = try place(target, (ArithDialect.AddOp.create(ctx, loc, c3, try place(target, (ArithDialect.MulOp.create(ctx, loc, a2, p2) catch return Error.OutOfMemory).op)) catch return Error.OutOfMemory).op);
    const p4 = try place(target, (ArithDialect.AddOp.create(ctx, loc, one, try place(target, (ArithDialect.MulOp.create(ctx, loc, a2, p3) catch return Error.OutOfMemory).op)) catch return Error.OutOfMemory).op);
    const poly_mag = try place(target, (ArithDialect.MulOp.create(ctx, loc, a, p4) catch return Error.OutOfMemory).op);
    const small_cut = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 0.05) catch return Error.OutOfMemory).op);
    const is_small = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .lt, a, small_cut) catch return Error.OutOfMemory).op);
    const mag = try place(target, (ArithDialect.SelectOp.create(ctx, loc, is_small, poly_mag, exp_mag) catch return Error.OutOfMemory).op);
    const zero = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 0.0) catch return Error.OutOfMemory).op);
    const is_neg = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .lt, value, zero) catch return Error.OutOfMemory).op);
    const neg_mag = try place(target, (ArithDialect.NegOp.create(ctx, loc, mag) catch return Error.OutOfMemory).op);
    const signed_val = try place(target, (ArithDialect.SelectOp.create(ctx, loc, is_neg, neg_mag, mag) catch return Error.OutOfMemory).op);
    const inf = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, std.math.inf(f64)) catch return Error.OutOfMemory).op);
    const finite = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .lt, a, inf) catch return Error.OutOfMemory).op);
    const nonfinite = try place(target, (ArithDialect.SubOp.create(ctx, loc, value, value) catch return Error.OutOfMemory).op);
    return (ArithDialect.SelectOp.create(ctx, loc, finite, signed_val, nonfinite) catch return Error.OutOfMemory).op;
}

fn emitTanh(
    ctx: *ir.Context,
    target: *ir.Block,
    real: ir.Type,
    value: *ir.Value,
) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    const a = try place(target, (ArithDialect.AbsOp.create(ctx, loc, value) catch return Error.OutOfMemory).op);
    const cap = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 22.0) catch return Error.OutOfMemory).op);
    const gt_cap = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .gt, a, cap) catch return Error.OutOfMemory).op);
    const c = try place(target, (ArithDialect.SelectOp.create(ctx, loc, gt_cap, cap, a) catch return Error.OutOfMemory).op);
    const neg_two = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, -2.0) catch return Error.OutOfMemory).op);
    const neg_2c = try place(target, (ArithDialect.MulOp.create(ctx, loc, neg_two, c) catch return Error.OutOfMemory).op);
    const t = try place(target, (ArithDialect.Expm1Op.create(ctx, loc, neg_2c) catch return Error.OutOfMemory).op);
    const neg_t = try place(target, (ArithDialect.NegOp.create(ctx, loc, t) catch return Error.OutOfMemory).op);
    const two = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 2.0) catch return Error.OutOfMemory).op);
    const two_plus_t = try place(target, (ArithDialect.AddOp.create(ctx, loc, two, t) catch return Error.OutOfMemory).op);
    const small = try place(target, (ArithDialect.DivOp.create(ctx, loc, neg_t, two_plus_t) catch return Error.OutOfMemory).op);
    const e = try place(target, (ArithDialect.ExpOp.create(ctx, loc, neg_2c) catch return Error.OutOfMemory).op);
    const one = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 1.0) catch return Error.OutOfMemory).op);
    const one_plus_e = try place(target, (ArithDialect.AddOp.create(ctx, loc, one, e) catch return Error.OutOfMemory).op);
    const two_e = try place(target, (ArithDialect.MulOp.create(ctx, loc, two, e) catch return Error.OutOfMemory).op);
    const correction = try place(target, (ArithDialect.DivOp.create(ctx, loc, two_e, one_plus_e) catch return Error.OutOfMemory).op);
    const large = try place(target, (ArithDialect.SubOp.create(ctx, loc, one, correction) catch return Error.OutOfMemory).op);
    const lt_one = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .lt, a, one) catch return Error.OutOfMemory).op);
    const mag = try place(target, (ArithDialect.SelectOp.create(ctx, loc, lt_one, small, large) catch return Error.OutOfMemory).op);
    const zero = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 0.0) catch return Error.OutOfMemory).op);
    const is_neg = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .lt, value, zero) catch return Error.OutOfMemory).op);
    const neg_mag = try place(target, (ArithDialect.NegOp.create(ctx, loc, mag) catch return Error.OutOfMemory).op);
    const signed_val = try place(target, (ArithDialect.SelectOp.create(ctx, loc, is_neg, neg_mag, mag) catch return Error.OutOfMemory).op);
    const inf = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, std.math.inf(f64)) catch return Error.OutOfMemory).op);
    const finite = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .lt, a, inf) catch return Error.OutOfMemory).op);
    const nonfinite = try place(target, (ArithDialect.SubOp.create(ctx, loc, value, value) catch return Error.OutOfMemory).op);
    return (ArithDialect.SelectOp.create(ctx, loc, finite, signed_val, nonfinite) catch return Error.OutOfMemory).op;
}

fn emitLogistic(
    ctx: *ir.Context,
    target: *ir.Block,
    real: ir.Type,
    value: *ir.Value,
    is_f32: bool,
) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    const a = try place(target, (ArithDialect.AbsOp.create(ctx, loc, value) catch return Error.OutOfMemory).op);
    const cap = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, if (is_f32) 88.0 else 750.0) catch return Error.OutOfMemory).op);
    const gt_cap = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .gt, a, cap) catch return Error.OutOfMemory).op);
    const c = try place(target, (ArithDialect.SelectOp.create(ctx, loc, gt_cap, cap, a) catch return Error.OutOfMemory).op);
    const neg_c = try place(target, (ArithDialect.NegOp.create(ctx, loc, c) catch return Error.OutOfMemory).op);
    const e = try place(target, (ArithDialect.ExpOp.create(ctx, loc, neg_c) catch return Error.OutOfMemory).op);
    const one = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 1.0) catch return Error.OutOfMemory).op);
    const denom = try place(target, (ArithDialect.AddOp.create(ctx, loc, one, e) catch return Error.OutOfMemory).op);
    const zero = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, 0.0) catch return Error.OutOfMemory).op);
    const is_neg = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .lt, value, zero) catch return Error.OutOfMemory).op);
    const num = try place(target, (ArithDialect.SelectOp.create(ctx, loc, is_neg, e, one) catch return Error.OutOfMemory).op);
    const quotient = try place(target, (ArithDialect.DivOp.create(ctx, loc, num, denom) catch return Error.OutOfMemory).op);
    const inf = try place(target, (ArithDialect.ConstantOp.createFloat(ctx, loc, real, std.math.inf(f64)) catch return Error.OutOfMemory).op);
    const finite = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .lt, a, inf) catch return Error.OutOfMemory).op);
    const nonfinite = try place(target, (ArithDialect.SubOp.create(ctx, loc, value, value) catch return Error.OutOfMemory).op);
    return (ArithDialect.SelectOp.create(ctx, loc, finite, quotient, nonfinite) catch return Error.OutOfMemory).op;
}

pub fn firstAttempt(ctx: *ir.Context, target: *ir.Block, live: *ir.Value, bound: i64) Error!*ir.Value {
    const loc = ir.Location.getUnknown();
    const natural = try nativeType(ctx, .natural);
    const zero = ArithDialect.ConstantOp.createInt(ctx, loc, natural, 0) catch
        return Error.OutOfMemory;
    target.addOperation(zero.op) catch return Error.OutOfMemory;
    const spent = ArithDialect.ConstantOp.createInt(ctx, loc, natural, bound) catch
        return Error.OutOfMemory;
    target.addOperation(spent.op) catch return Error.OutOfMemory;
    const first = ArithDialect.SelectOp.create(
        ctx,
        loc,
        live,
        zero.getResult(),
        spent.getResult(),
    ) catch return Error.OutOfMemory;
    target.addOperation(first.op) catch return Error.OutOfMemory;
    return first.getResult();
}

pub fn emitLoopCondition(
    ctx: *ir.Context,
    before: *ir.Block,
    bound: i64,
    count: usize,
    open: ?*ir.Value,
) Error!void {
    const loc = ir.Location.getUnknown();
    const carried = before.arguments.items;
    if (carried.len != count) return Error.MalformedModule;
    const natural = try nativeType(ctx, .natural);
    const limit = ArithDialect.ConstantOp.createInt(ctx, loc, natural, bound) catch
        return Error.OutOfMemory;
    before.addOperation(limit.op) catch return Error.OutOfMemory;
    const counted = ArithDialect.CmpOp.create(ctx, loc, .lt, carried[0], limit.getResult()) catch
        return Error.OutOfMemory;
    before.addOperation(counted.op) catch return Error.OutOfMemory;
    const stop = ArithDialect.ConstantOp.createBool(ctx, loc, false) catch return Error.OutOfMemory;
    before.addOperation(stop.op) catch return Error.OutOfMemory;
    const below = if (open) |clear| below: {
        const both = ArithDialect.SelectOp.create(
            ctx,
            loc,
            clear,
            counted.getResult(),
            stop.getResult(),
        ) catch return Error.OutOfMemory;
        before.addOperation(both.op) catch return Error.OutOfMemory;
        break :below both.getResult();
    } else counted.getResult();
    const running = ArithDialect.SelectOp.create(
        ctx,
        loc,
        carried[1],
        stop.getResult(),
        below,
    ) catch
        return Error.OutOfMemory;
    before.addOperation(running.op) catch return Error.OutOfMemory;
    const condition = ScfDialect.ConditionOp.create(ctx, loc, running.getResult(), carried) catch
        return Error.OutOfMemory;
    before.addOperation(condition.op) catch return Error.OutOfMemory;
}

pub fn emitAttemptYield(
    ctx: *ir.Context,
    target: *ir.Block,
    attempt: Attempt,
    live: *ir.Value,
    value: Value,
) Error!void {
    const loc = ir.Location.getUnknown();
    var lanes: [max_components + 1]*ir.Value = undefined;
    const outcome = try value.flatten(lanes[1..][0..max_components]);
    const tag = try nativeType(ctx, .boolean);
    if (outcome.len == 0 or !outcome[0].type.eql(tag)) return Error.MalformedModule;
    const natural = try nativeType(ctx, .natural);
    const one = ArithDialect.ConstantOp.createInt(ctx, loc, natural, 1) catch
        return Error.OutOfMemory;
    target.addOperation(one.op) catch return Error.OutOfMemory;
    const next = ArithDialect.AddOp.create(ctx, loc, attempt.counter, one.getResult()) catch
        return Error.OutOfMemory;
    target.addOperation(next.op) catch return Error.OutOfMemory;
    lanes[0], lanes[1] = try loseExhausted(ctx, target, attempt, live, next.getResult(), lanes[1]);
    const yielded = ScfDialect.YieldOp.create(ctx, loc, lanes[0 .. 1 + outcome.len]) catch
        return Error.OutOfMemory;
    target.addOperation(yielded.op) catch return Error.OutOfMemory;
}

pub fn loseExhausted(
    ctx: *ir.Context,
    target: *ir.Block,
    attempt: Attempt,
    live: *ir.Value,
    next: *ir.Value,
    tag: *ir.Value,
) Error!struct { *ir.Value, *ir.Value } {
    if (!attempt.nested) return .{ next, tag };
    const loc = ir.Location.getUnknown();
    const natural = try nativeType(ctx, .natural);
    const spent = ArithDialect.ConstantOp.createInt(ctx, loc, natural, attempt.bound) catch
        return Error.OutOfMemory;
    target.addOperation(spent.op) catch return Error.OutOfMemory;
    const count = ArithDialect.SelectOp.create(ctx, loc, live, next, spent.getResult()) catch
        return Error.OutOfMemory;
    target.addOperation(count.op) catch return Error.OutOfMemory;
    const lost = ArithDialect.ConstantOp.createBool(ctx, loc, false) catch return Error.OutOfMemory;
    target.addOperation(lost.op) catch return Error.OutOfMemory;
    const accepted = ArithDialect.SelectOp.create(ctx, loc, live, tag, lost.getResult()) catch
        return Error.OutOfMemory;
    target.addOperation(accepted.op) catch return Error.OutOfMemory;
    return .{ count.getResult(), accepted.getResult() };
}

pub fn emitBranchYield(
    ctx: *ir.Context,
    target: *ir.Block,
    value: Value,
    live: ?*ir.Value,
    latched: ?*ir.Value,
) Error!void {
    const lanes = try target.allocator.alloc(*ir.Value, (try value.laneCount()) + 2);
    defer target.allocator.free(lanes);
    const payload = try value.flatten(lanes[0..try value.laneCount()]);
    var count = payload.len;
    for ([_]?*ir.Value{ live, latched }) |carried| {
        lanes[count] = carried orelse continue;
        count += 1;
    }
    const yielded = ScfDialect.YieldOp.create(ctx, ir.Location.getUnknown(), lanes[0..count]) catch
        return Error.OutOfMemory;
    target.addOperation(yielded.op) catch return Error.OutOfMemory;
}

pub fn guardLanes(ctx: *ir.Context, target: *ir.Block, live: *ir.Value, lanes: []*ir.Value) Error!void {
    const loc = ir.Location.getUnknown();
    for (lanes) |*lane| {
        const kind: Lane = for ([_]Lane{ .boolean, .natural, .real, .exponent }) |candidate| {
            if (lane.*.type.eql(try nativeType(ctx, candidate))) break candidate;
        } else return Error.MalformedModule;
        const zero = try zeroLane(ctx, target, kind, false);
        const guarded = ArithDialect.SelectOp.create(ctx, loc, live, lane.*, zero) catch
            return Error.OutOfMemory;
        target.addOperation(guarded.op) catch return Error.OutOfMemory;
        lane.* = guarded.getResult();
    }
}

pub fn emitClamp(
    ctx: *ir.Context,
    target: *ir.Block,
    real: ir.Type,
    value: *ir.Value,
) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    const zero = ArithDialect.ConstantOp.createFloat(ctx, loc, real, 0) catch
        return Error.OutOfMemory;
    const positive = ArithDialect.CmpOp.create(
        ctx,
        loc,
        .lt,
        try place(target, zero.op),
        value,
    ) catch
        return Error.OutOfMemory;
    const clamped = ArithDialect.SelectOp.create(
        ctx,
        loc,
        try place(target, positive.op),
        value,
        zero.op.getResult(0).?,
    ) catch return Error.OutOfMemory;
    return clamped.op;
}

pub const Guard = enum {
    typed,
    all,
    interval,
    positive,
    nonnegative,
    nonzero,
    above_minus_one,

    pub fn of(name: []const u8) ?Guard {
        if (std.mem.eql(u8, name, "church.real_classify")) return .typed;
        return null;
    }
};

pub fn literalOperand(op: *ir.Operation, index: usize) bool {
    const operand = op.getOperand(index) orelse return false;
    const owner: *ir.Operation = switch (operand.kind) {
        .op_result => |info| @ptrCast(@alignCast(info.owner)),
        .block_argument => return false,
    };
    const name = owner.name.name;
    return either(name, "church.real", "church.nnreal") or
        either(name, "church.positive", "church.interval");
}

pub fn comparedToZero(value: *ir.Value) Error!bool {
    if (!value.hasOneUse()) return false;
    const reader: *ir.Operation = @ptrCast(@alignCast(value.first_use.?.owner));
    if (!std.mem.eql(u8, reader.name.name, "church.real_lt")) return false;
    const index: usize = if (reader.getOperand(0) == value) 1 else 0;
    if (!literalOperand(reader, index)) return false;
    const other = reader.getOperand(index) orelse return Error.MalformedModule;
    const defining = other.getDefiningOp() orelse return Error.MalformedModule;
    const owner: *ir.Operation = @ptrCast(@alignCast(defining));
    return try realValue(owner) == 0;
}

pub fn either(name: []const u8, first: []const u8, second: []const u8) bool {
    return std.mem.eql(u8, name, first) or std.mem.eql(u8, name, second);
}

pub fn binaryOp(ctx: *ir.Context, kind: Binary, left: *ir.Value, right: *ir.Value) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    return switch (kind) {
        .add => (ArithDialect.AddOp.create(ctx, loc, left, right) catch
            return Error.OutOfMemory).op,
        .mul => (ArithDialect.MulOp.create(ctx, loc, left, right) catch
            return Error.OutOfMemory).op,
        .sub => (ArithDialect.SubOp.create(ctx, loc, left, right) catch
            return Error.OutOfMemory).op,
        .div => (ArithDialect.DivOp.create(ctx, loc, left, right) catch
            return Error.OutOfMemory).op,
    };
}

pub const place = Words.place;

pub fn endLoop(ctx: *ir.Context, body: *ir.Block, values: []const *ir.Value) Error!void {
    const yielded = ScfDialect.YieldOp.create(ctx, ir.Location.getUnknown(), values) catch
        return Error.OutOfMemory;
    body.addOperation(yielded.op) catch return Error.OutOfMemory;
}

pub const Reduction = operation_table.Reduction;

pub fn reduction(name: []const u8) ?Reduction {
    return switch (numericOf(name) orelse return null) {
        .reduction => |kind| kind,
        .binary, .analytic => null,
    };
}

pub const Nest = struct {
    body: *ir.Block,
    position: *ir.Value,
    coordinates: []*ir.Value = &.{},
    live: ?*ir.Value,
    latched: ?*ir.Value = null,
    carried: [max_nest_carried]*ir.Value = undefined,
    results: [max_nest_carried]*ir.Value = undefined,
};

pub const max_nest_carried = 2;

pub const Fused = struct {
    source: *ir.Value,
    kind: Reduction,
    key: []const u8,
    position: *ir.Value,
    running: Term,
    result: Term,
};

pub const max_fused = 8;

pub const max_partial_lanes = 2 * reduction_partials;

pub const draw_sites: u64 = 1 << 20;

pub const draw_layout: philox.address.Layout = switch (philox.address.plan(.{
    .invocations = 1 << 32,
    .sites = draw_sites,
    .occurrence = &.{ 1 << 32, 1 << 32 },
    .words = philox.lanes,
})) {
    .layout => |layout| layout,
    .exceeded => @compileError("a lane program's address exceeds the counter"),
};

pub const categorical_max_lanes: u64 = 1 << 30;
