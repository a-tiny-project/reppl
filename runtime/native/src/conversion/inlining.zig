const std = @import("std");
const choir = @import("choir");
const signature = @import("../signature.zig");
const closure_owner = @import("../closure_plan.zig");
const weight_owner = @import("../weight.zig");
const conv_types = @import("types.zig");
const buffer_placement = @import("buffer_placement.zig");

const ir = choir.ir;

const Error = conv_types.Error;
const Environment = conv_types.Environment;
const Closure = conv_types.Closure;
const Value = conv_types.Value;
const Store = conv_types.Store;
const PrefixSum = conv_types.PrefixSum;
const OpenFold = conv_types.OpenFold;
const OpenChain = conv_types.OpenChain;
const DataTurn = conv_types.DataTurn;
const ChainTurn = conv_types.ChainTurn;
const Turn = conv_types.Turn;
const Occurrence = conv_types.Occurrence;
const MapFrame = conv_types.MapFrame;
const Attempt = conv_types.Attempt;
const definedIn = conv_types.definedIn;
const definedUnder = conv_types.definedUnder;
const isQuiet = conv_types.isQuiet;

const Holds = buffer_placement.Holds;
const Placement = buffer_placement.Placement;
const enlarged = buffer_placement.enlarged;

pub const Arm = struct {
    op: *ir.Operation,
    select: *ir.Operation,
    on_true: bool,
};

pub const Arms = struct {
    marks: []Arm = &.{},
    count: usize = 0,

    pub fn add(self: *Arms, allocator: std.mem.Allocator, mark: Arm) Error!void {
        self.marks = try enlarged(Arm, allocator, self.marks, self.count + 1);
        self.marks[self.count] = mark;
        self.count += 1;
    }

    pub fn deinit(self: *Arms, allocator: std.mem.Allocator) void {
        allocator.free(self.marks);
        self.* = .{};
    }

    pub fn earlier(_: void, left: Arm, right: Arm) bool {
        return @intFromPtr(left.op) < @intFromPtr(right.op);
    }

    pub fn of(self: *const Arms, op: *const ir.Operation) ?Arm {
        const key = @intFromPtr(op);
        var low: usize = 0;
        var high = self.count;
        for (0..@bitSizeOf(usize)) |_| {
            if (low == high) return null;
            const middle = low + (high - low) / 2;
            const at = @intFromPtr(self.marks[middle].op);
            if (at == key) return self.marks[middle];
            if (at < key) low = middle + 1 else high = middle;
        }
        unreachable;
    }
};

pub const Owner = struct {
    select: ?*ir.Operation = null,
    on_true: bool = false,
    depth: usize = 0,
    set: bool = false,

    pub fn same(self: Owner, other: Owner) bool {
        return self.select == other.select and self.on_true == other.on_true;
    }
};

pub const Owned = struct {
    op: *ir.Operation,
    place: usize,
    loud: usize,
    owner: Owner = .{},
};

pub const Owners = struct {
    order: []*ir.Operation = &.{},
    sorted: []Owned = &.{},
    count: usize = 0,

    pub fn deinit(self: *Owners, allocator: std.mem.Allocator) void {
        allocator.free(self.order);
        allocator.free(self.sorted);
        self.* = .{};
    }

    pub fn earlier(_: void, left: Owned, right: Owned) bool {
        return @intFromPtr(left.op) < @intFromPtr(right.op);
    }

    pub fn loudBefore(self: *const Owners, op: *const ir.Operation) ?usize {
        const key = @intFromPtr(op);
        var low: usize = 0;
        var high = self.count;
        for (0..@bitSizeOf(usize)) |_| {
            if (low == high) return null;
            const middle = low + (high - low) / 2;
            const found = @intFromPtr(self.sorted[middle].op);
            if (found == key) return self.sorted[middle].loud;
            if (found < key) low = middle + 1 else high = middle;
        }
        unreachable;
    }

    pub fn at(self: *Owners, op: *const ir.Operation) *Owned {
        const key = @intFromPtr(op);
        var low: usize = 0;
        var high = self.count;
        for (0..@bitSizeOf(usize)) |_| {
            std.debug.assert(low < high);
            const middle = low + (high - low) / 2;
            const found = @intFromPtr(self.sorted[middle].op);
            if (found == key) return &self.sorted[middle];
            if (found < key) low = middle + 1 else high = middle;
        }
        unreachable;
    }

    pub fn parent(self: *Owners, owner: Owner) Owner {
        const select = owner.select.?;
        const held = self.at(select).owner;
        std.debug.assert(held.set);
        std.debug.assert(held.depth + 1 == owner.depth);
        return held;
    }

    pub fn meet(self: *Owners, left: Owner, right: Owner) Owner {
        var first = left;
        var second = right;
        while (true) {
            if (first.same(second)) return first;
            if (first.depth >= second.depth) {
                first = self.parent(first);
            } else {
                second = self.parent(second);
            }
        }
    }

    pub fn use(self: *Owners, value: *ir.Value, block: ?*ir.Block, owner: Owner) void {
        const made = switch (value.kind) {
            .op_result => |info| @as(*ir.Operation, @ptrCast(@alignCast(info.owner))),
            .block_argument => return,
        };
        if (made.parent_block != block) return;
        const owned = self.at(made);
        owned.owner = if (owned.owner.set) self.meet(owned.owner, owner) else owner;
    }

    pub fn settle(self: *Owners, op: *ir.Operation) Error!void {
        const owned = self.at(op);
        if (!owned.owner.set or std.mem.eql(u8, op.name.name, "church.require_positive_total") or std.mem.eql(u8, op.name.name, "church.app")) owned.owner = .{ .set = true };
        const owner = owned.owner;
        const select = std.mem.eql(u8, op.name.name, "church.select");
        for (0..op.getNumOperands()) |index| {
            const value = op.getOperand(index) orelse return Error.MalformedModule;
            const read: Owner = if (select and index > 0) .{
                .select = op,
                .on_true = index == 1,
                .depth = owner.depth + 1,
                .set = true,
            } else owner;
            self.use(value, op.parent_block, read);
        }
        var walk = signature.Walk.under(op);
        while (try walk.next()) |reached| {
            switch (reached) {
                .visit => |inner| for (0..inner.getNumOperands()) |index| {
                    const value = inner.getOperand(index) orelse return Error.MalformedModule;
                    self.use(value, op.parent_block, owner);
                },
                .leave => {},
            }
        }
    }

    pub fn ready(self: *Owners, select: *ir.Operation, op: *ir.Operation) Error!bool {
        const condition = select.getOperand(0) orelse return Error.MalformedModule;
        const made = switch (condition.kind) {
            .op_result => |info| @as(*ir.Operation, @ptrCast(@alignCast(info.owner))),
            .block_argument => return true,
        };
        if (made.parent_block != op.parent_block) return true;
        return self.at(made).place < self.at(op).place;
    }
};

pub fn markArms(allocator: std.mem.Allocator, body: *ir.Block, arms: *Arms, owners: *Owners) Error!void {
    owners.count = 0;
    var loud: usize = 0;
    var walk = signature.Walk.init(body);
    while (try walk.next()) |reached| {
        switch (reached) {
            .visit => |op| {
                owners.order = try enlarged(*ir.Operation, allocator, owners.order, owners.count + 1);
                owners.sorted = try enlarged(Owned, allocator, owners.sorted, owners.count + 1);
                owners.order[owners.count] = op;
                owners.sorted[owners.count] = .{ .op = op, .place = owners.count, .loud = loud };
                owners.count += 1;
                if (!isQuiet(op.name.name)) loud += 1;
            },
            .leave => {},
        }
    }
    std.mem.sort(Owned, owners.sorted[0..owners.count], {}, Owners.earlier);
    var index = owners.count;
    while (index > 0) {
        index -= 1;
        try owners.settle(owners.order[index]);
    }
    arms.count = 0;
    for (owners.order[0..owners.count]) |op| {
        var link = owners.at(op).owner;
        var kept: ?Owner = null;
        while (true) {
            const select = link.select orelse break;
            if (try owners.ready(select, op)) {
                if (kept == null) kept = link;
            } else kept = null;
            link = owners.parent(link);
        }
        const mark = kept orelse continue;
        try arms.add(allocator, .{ .op = op, .select = mark.select.?, .on_true = mark.on_true });
    }
    std.mem.sort(Arm, arms.marks[0..arms.count], {}, Arms.earlier);
}

pub const Binding = struct {
    source: *ir.Value,
    value: Value,
    previous: u32,
    holds: Holds = .{},
    remaining: u32 = 0,
    depth: u32 = 0,
    jump: u32 = 0,
    earlier: u32 = unbound,

    pub const unbound = std.math.maxInt(u32);
};

pub const Frame = struct {
    map: ?MapFrame = null,
    map_occurrence: ?Occurrence = null,
    attempt_occurrence: Occurrence = .{},
    operations: ir.Block.OperationIterator,
    environment: Environment,
    destination: ?*ir.Value,
    target: *ir.Block,
    branch: bool = false,
    attempt: ?Attempt = null,
    live: ?*ir.Value = null,
    latched: ?*ir.Value = null,
    store: ?Store = null,
    prefix_base: ?usize = null,
    data: ?DataTurn = null,
    chain: ?ChainTurn = null,
    turn: ?Turn = null,
    fused: ?u8 = null,
    pending: ?*ir.Operation = null,
    closure_mark: ?*ir.Value = null,
    discharged: bool = false,
    checked: ?*ir.Value = null,
    checked_numeric: signature.Numeric = .real,
    active: ?*ir.Value = null,
    stepping: ?*ir.Value = null,
};

pub fn Worklist(comptime T: type) type {
    return struct {
        chunks: std.ArrayList(*[32]T) = .empty,

        pub fn ensure(self: *@This(), allocator: std.mem.Allocator, index: usize) Error!void {
            while (self.chunks.items.len <= index / 32) {
                const chunk = try allocator.create([32]T);
                errdefer allocator.destroy(chunk);
                try self.chunks.append(allocator, chunk);
            }
        }

        pub fn at(self: *const @This(), index: usize) *T {
            return &self.chunks.items[index / 32][index % 32];
        }

        pub fn deinit(self: *@This(), allocator: std.mem.Allocator) void {
            for (self.chunks.items) |chunk| allocator.destroy(chunk);
            self.chunks.deinit(allocator);
            self.* = .{};
        }
    };
}

pub const Inlining = struct {
    bindings: []Binding = &.{},
    count: usize = 0,
    frames: Worklist(Frame) = .{},
    folds: Worklist(OpenFold) = .{},
    chains: Worklist(OpenChain) = .{},
    prefixes: Worklist(PrefixSum) = .{},
    metadata: std.heap.ArenaAllocator = undefined,
    depth: usize = 0,
    placement: Placement = .{},
    latest: std.AutoHashMapUnmanaged(*const ir.Value, u32) = .empty,
    allocator: std.mem.Allocator = undefined,

    pub fn begin(self: *Inlining, allocator: std.mem.Allocator) Error!void {
        self.frames = .{};
        self.folds = .{};
        self.chains = .{};
        self.prefixes = .{};
        self.metadata = std.heap.ArenaAllocator.init(allocator);
        try self.frames.ensure(allocator, 0);
        self.bindings = &.{};
        self.count = 0;
        self.depth = 0;
        self.placement.open(allocator);
        self.latest = .empty;
        self.allocator = allocator;
    }

    pub fn end(self: *Inlining) void {
        self.frames.deinit(self.allocator);
        self.folds.deinit(self.allocator);
        self.chains.deinit(self.allocator);
        self.prefixes.deinit(self.allocator);
        self.metadata.deinit();
        self.latest.deinit(self.allocator);
        self.placement.close();
        self.allocator.free(self.bindings);
        self.bindings = &.{};
    }

    pub fn restart(self: *Inlining) void {
        self.count = 0;
        self.depth = 0;
        self.latest.clearRetainingCapacity();
        _ = self.metadata.reset(.retain_capacity);
    }

    pub fn bind(
        self: *Inlining,
        environment: *Environment,
        source: *ir.Value,
        value: Value,
    ) Error!void {
        const holds = if (source.isOpResult()) try self.holdsOf(value) else try self.captured();
        return self.bindHolding(environment, source, value, holds);
    }

    pub fn bindHolding(
        self: *Inlining,
        environment: *Environment,
        source: *ir.Value,
        value: Value,
        holds: Holds,
    ) Error!void {
        if (self.count == Binding.unbound) return Error.OutOfMemory;
        self.bindings = try enlarged(Binding, self.allocator, self.bindings, self.count + 1);
        if (environment.*) |previous| std.debug.assert(previous < self.count);
        const uses = std.math.cast(u32, source.getNumUses()) orelse return Error.MalformedModule;
        const index = self.count;
        const known = self.latest.getOrPut(self.allocator, source) catch return Error.OutOfMemory;
        const earlier = if (known.found_existing) known.value_ptr.* else Binding.unbound;
        known.value_ptr.* = @intCast(index);
        for (holds.slice()) |slot| self.placement.hold(slot);
        var depth: u32 = 0;
        var jump: u32 = @intCast(index);
        if (environment.*) |previous| {
            const behind = &self.bindings[previous];
            const far = &self.bindings[behind.jump];
            depth = behind.depth + 1;
            jump = if (behind.depth - far.depth == far.depth - self.bindings[far.jump].depth)
                far.jump
            else
                @intCast(previous);
        }
        self.bindings[index] = .{
            .source = source,
            .value = value,
            .previous = if (environment.*) |previous| @intCast(previous) else Binding.unbound,
            .holds = holds,
            .remaining = uses + @intFromBool(source.isOpResult()),
            .depth = depth,
            .jump = jump,
            .earlier = earlier,
        };
        environment.* = index;
        self.count += 1;
        if (self.bindings[index].remaining == 0) self.release(index);
    }

    pub fn holdsOf(self: *Inlining, value: Value) Error!Holds {
        switch (value) {
            .scalar, .pack, .leaves, .flat_list => return .{},
            .view => |view| if (self.placement.freshAt(view.offset)) |slot| {
                return Holds.one(slot);
            },
            .closure, .pair, .split, .list, .injected, .table => {},
        }
        return self.captured();
    }

    pub fn captured(self: *Inlining) Error!Holds {
        if (self.placement.context_holds) |holds| return holds;
        var holds: Holds = .{};
        const op = self.placement.context_op orelse return holds;
        const environment = self.placement.context_environment;
        for (op.getOperandValues()) |used| {
            const index = self.find(environment, used) orelse continue;
            holds.merge(self.bindings[index].holds, &self.placement);
        }
        var walk = signature.Walk.under(op);
        while (try walk.next()) |reached| {
            const inner = switch (reached) {
                .visit => |visited| visited,
                .leave => continue,
            };
            for (inner.getOperandValues()) |used| {
                if (definedUnder(op, used)) continue;
                const index = self.find(environment, used) orelse continue;
                holds.merge(self.bindings[index].holds, &self.placement);
            }
        }
        self.placement.context_holds = holds;
        return holds;
    }

    pub fn find(self: *const Inlining, environment: Environment, source: *const ir.Value) ?usize {
        var candidate = self.latest.get(source) orelse return null;
        for (0..self.count) |_| {
            if (self.reaches(environment, candidate)) return candidate;
            candidate = self.bindings[candidate].earlier;
            if (candidate == Binding.unbound) return null;
        }
        return null;
    }

    pub fn reaches(self: *const Inlining, environment: Environment, index: usize) bool {
        var cursor = environment orelse return false;
        const depth = self.bindings[index].depth;
        for (0..self.count) |_| {
            const at = &self.bindings[cursor];
            if (at.depth <= depth) return cursor == index;
            cursor = if (self.bindings[at.jump].depth >= depth) at.jump else at.previous;
        }
        unreachable;
    }

    pub fn release(self: *Inlining, index: usize) void {
        const binding = &self.bindings[index];
        std.debug.assert(binding.remaining == 0);
        for (binding.holds.slice()) |slot| self.placement.drop(slot);
        binding.holds.len = 0;
    }

    pub fn pass(self: *Inlining, environment: Environment, source: *const ir.Value) void {
        const index = self.find(environment, source) orelse return;
        const binding = &self.bindings[index];
        if (binding.remaining == 0) return;
        binding.remaining -= 1;
        if (binding.remaining == 0) self.release(index);
    }

    pub fn retire(self: *Inlining, op: *ir.Operation, environment: Environment) Error!void {
        const block = op.getBlock() orelse return Error.MalformedModule;
        for (op.getOperandValues()) |used| {
            if (definedIn(block, used)) self.pass(environment, used);
        }
        var walk = signature.Walk.under(op);
        while (try walk.next()) |reached| {
            const inner = switch (reached) {
                .visit => |visited| visited,
                .leave => continue,
            };
            for (inner.getOperandValues()) |used| {
                if (definedIn(block, used)) self.pass(environment, used);
            }
        }
        for (0..op.getNumResults()) |position| self.pass(environment, op.getResult(position).?);
    }

    pub fn lookup(self: *const Inlining, environment: Environment, source: *ir.Value) Error!Value {
        const index = self.find(environment, source) orelse return Error.MalformedModule;
        return self.bindings[index].value;
    }

    pub fn operand(
        self: *const Inlining,
        environment: Environment,
        op: *ir.Operation,
        index: usize,
    ) Error!Value {
        return self.lookup(environment, op.getOperand(index) orelse return Error.MalformedModule);
    }

    pub fn scalar(
        self: *const Inlining,
        environment: Environment,
        op: *ir.Operation,
        index: usize,
    ) Error!*ir.Value {
        return switch (try self.operand(environment, op, index)) {
            .scalar => |value| value,
            else => Error.ResultTypeNotCarried,
        };
    }

    pub fn push(
        self: *Inlining,
        closure: Closure,
        argument: Value,
        destination: ?*ir.Value,
        target: *ir.Block,
        branch: bool,
        live: ?*ir.Value,
    ) Error!void {
        try self.frames.ensure(self.allocator, self.depth);
        if (closure.body.arguments.items.len != 1) return Error.MalformedModule;
        var environment = closure.environment;
        try self.bind(&environment, closure.body.arguments.items[0], argument);
        const active = self.inherited();
        self.frames.at(self.depth).* = .{
            .operations = closure.body.getOperations(),
            .environment = environment,
            .destination = destination,
            .target = target,
            .branch = branch,
            .live = live,
            .active = active,
            .stepping = active,
        };
        self.depth += 1;
    }

    pub fn pushAttempt(
        self: *Inlining,
        body: *ir.Block,
        environment: Environment,
        target: *ir.Block,
        counter: *ir.Value,
        bound: i64,
        state: Value,
    ) Error!void {
        try self.frames.ensure(self.allocator, self.depth);
        std.debug.assert(self.depth > 0);
        if (body.arguments.items.len != 1) return Error.MalformedModule;
        var bound_environment = environment;
        try self.bind(&bound_environment, body.arguments.items[0], state);
        self.frames.at(self.depth).* = .{
            .operations = body.getOperations(),
            .environment = bound_environment,
            .destination = null,
            .target = target,
            .attempt = .{ .counter = counter, .bound = bound },
            .live = self.frames.at(self.depth - 1).*.live,
            .active = self.inherited(),
            .stepping = self.inherited(),
        };
        self.depth += 1;
    }

    pub fn pushTurn(
        self: *Inlining,
        closure: Closure,
        layer: Value,
        target: *ir.Block,
        turn: Turn,
        latched: ?*ir.Value,
    ) Error!void {
        try self.frames.ensure(self.allocator, self.depth);
        std.debug.assert(self.depth > 0);
        if (closure.body.arguments.items.len != 1) return Error.MalformedModule;
        var environment = closure.environment;
        try self.bind(&environment, closure.body.arguments.items[0], layer);
        self.frames.at(self.depth).* = .{
            .operations = closure.body.getOperations(),
            .environment = environment,
            .destination = null,
            .target = target,
            .turn = turn,
            .live = self.frames.at(self.depth - 1).*.live,
            .latched = latched,
            .active = self.inherited(),
            .stepping = self.inherited(),
        };
        self.depth += 1;
    }

    pub fn holdExhaustion(self: *Inlining) void {
        var holder = self.depth;
        while (holder > 0) : (holder -= 1) {
            if (self.frames.at(holder - 1).*.attempt) |*holding| {
                holding.nested = true;
                return;
            }
        }
    }

    pub fn inherited(self: *const Inlining) ?*ir.Value {
        if (self.depth == 0) return null;
        return self.frames.at(self.depth - 1).*.stepping;
    }
};

pub var inlining_storage: Inlining = undefined;

pub var arms_storage: Arms = undefined;

pub var owners_storage: Owners = undefined;

pub const no_arms: Arms = .{};

pub fn scratchBytes() usize {
    return @sizeOf(Inlining);
}

pub fn emitLam(inlining: *Inlining, frame: *Frame, op: *ir.Operation) Error!void {
    const region = op.getRegion(0) orelse return Error.MalformedModule;
    if (!region.hasOneBlock() or op.getRegion(1) != null) return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try inlining.bind(&frame.environment, result, .{ .closure = .{
        .body = region.getEntryBlock() orelse return Error.MalformedModule,
        .environment = frame.environment,
    } });
}

pub fn emitApp(inlining: *Inlining, frame: *Frame, op: *ir.Operation) Error!void {
    const closure = switch (try inlining.operand(frame.environment, op, 0)) {
        .closure => |value| value,
        else => return Error.MalformedModule,
    };
    const argument = try inlining.operand(frame.environment, op, 1);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try inlining.push(closure, argument, result, frame.target, false, frame.live);
    inlining.frames.at(inlining.depth - 1).*.latched = frame.latched;
}

pub const OutlinedHelpers = struct {
    allocator: std.mem.Allocator,
    arena: std.heap.ArenaAllocator,
    reuse: bool,
    outline_closure_alloc: bool = false,
    outline_latch_word: bool = false,
    closure_alloc_defined: bool = false,
    latch_word_defined: bool = false,
    roll_counts: std.StringHashMapUnmanaged(usize) = .empty,
    fold_counts: std.StringHashMapUnmanaged(usize) = .empty,
    rolls: std.ArrayList(RollEntry) = .empty,
    folds: std.ArrayList(FoldEntry) = .empty,

    pub const RollEntry = struct {
        data_key: []const u8,
        layer_key: []const u8,
        is_view: bool,
        name: []const u8,
    };

    pub const FoldEntry = struct {
        value_key: []const u8,
        algebra_key: []const u8,
        name: []const u8,
        frame_words: u64,
    };

    pub fn init(
        allocator: std.mem.Allocator,
        body: *ir.Block,
        reuse: bool,
        closures: ?*const closure_owner.Plan,
    ) Error!OutlinedHelpers {
        var self: OutlinedHelpers = .{
            .allocator = allocator,
            .arena = std.heap.ArenaAllocator.init(allocator),
            .reuse = reuse,
        };
        errdefer self.deinit();
        if (closures) |plan| {
            if (plan.lifted.len >= 8) {
                self.outline_closure_alloc = true;
                self.outline_latch_word = true;
            }
        }
        const held = self.arena.allocator();
        var walk = signature.Walk.init(body);
        while (try walk.next()) |step| {
            const op = switch (step) {
                .visit => |op| op,
                .leave => continue,
            };
            const mnemonic = weight_owner.parseMnemonic(op.name.name) orelse continue;
            switch (mnemonic) {
                .data_roll => {
                    if (op.getNumOperands() != 1 or op.getNumResults() != 1) continue;
                    const data_key = try signature.keyOf(op.getResult(0).?);
                    const layer_key = try signature.keyOf(op.getOperand(0).?);
                    const pair_key = try pairKey(held, data_key, layer_key);
                    const entry = self.roll_counts.getOrPut(held, pair_key) catch return Error.OutOfMemory;
                    if (!entry.found_existing) entry.value_ptr.* = 0;
                    entry.value_ptr.* += 1;
                },
                .data_fold => {
                    if (closures == null or op.getNumOperands() != 2 or op.getNumResults() != 1) continue;
                    const algebra_key = try signature.keyOf(op.getOperand(0).?);
                    const value_key = try signature.keyOf(op.getOperand(1).?);
                    const pair_key = try pairKey(held, value_key, algebra_key);
                    const entry = self.fold_counts.getOrPut(held, pair_key) catch return Error.OutOfMemory;
                    if (!entry.found_existing) entry.value_ptr.* = 0;
                    entry.value_ptr.* += 1;
                },
                else => {},
            }
        }
        return self;
    }

    pub fn deinit(self: *OutlinedHelpers) void {
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn pairKey(allocator: std.mem.Allocator, a: []const u8, b: []const u8) Error![]const u8 {
        const buf = allocator.alloc(u8, a.len + 1 + b.len) catch return Error.OutOfMemory;
        @memcpy(buf[0..a.len], a);
        buf[a.len] = 0;
        @memcpy(buf[a.len + 1 ..], b);
        return buf;
    }

    pub fn rollCount(self: *const OutlinedHelpers, scratch_alloc: std.mem.Allocator, data_key: []const u8, layer_key: []const u8) Error!usize {
        const key = try pairKey(scratch_alloc, data_key, layer_key);
        return self.roll_counts.get(key) orelse 0;
    }

    pub fn foldCount(self: *const OutlinedHelpers, scratch_alloc: std.mem.Allocator, value_key: []const u8, algebra_key: []const u8) Error!usize {
        const key = try pairKey(scratch_alloc, value_key, algebra_key);
        return self.fold_counts.get(key) orelse 0;
    }

    pub fn findRoll(self: *const OutlinedHelpers, data_key: []const u8, layer_key: []const u8, is_view: bool) ?*const RollEntry {
        for (self.rolls.items) |*entry| {
            if (entry.is_view == is_view and std.mem.eql(u8, entry.data_key, data_key) and std.mem.eql(u8, entry.layer_key, layer_key)) {
                return entry;
            }
        }
        return null;
    }

    pub fn findFold(self: *const OutlinedHelpers, value_key: []const u8, algebra_key: []const u8) ?*const FoldEntry {
        for (self.folds.items) |*entry| {
            if (std.mem.eql(u8, entry.value_key, value_key) and std.mem.eql(u8, entry.algebra_key, algebra_key)) {
                return entry;
            }
        }
        return null;
    }
};
