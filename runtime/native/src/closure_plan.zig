const std = @import("std");
const choir = @import("choir");
const signature = @import("signature.zig");
const internal_layout = @import("internal_layout.zig");
const weight = @import("weight.zig");

const ir = choir.ir;

pub const Error = signature.Error || error{OutOfMemory};

/// A value a closure reads from outside its body, at `offset` in its record.
/// A value that bears a tensor is `pointed`: its one word in the record is
/// the workspace offset of the value's words, which lie in the program
/// argument's home or the closure heap. Any other value is its words.
pub const Capture = struct {
    source: *ir.Value,
    key: []const u8,
    offset: u64,
    words: u64,
    pointed: bool,
    split: bool,
};

pub const Lifted = struct {
    op: *ir.Operation,
    body: *ir.Block,
    key: []const u8,
    code_id: u64,
    captures: []Capture,
    env_words: u64,
    helper_name: []const u8,
    dispatcher_index: usize,
    canonical_index: usize,
    materialized: bool = false,
    retained: bool = false,
    frame_words: u64 = 0,
};

pub const Dispatcher = struct {
    key: []const u8,
    name: []const u8,
    invoked: bool = false,
};

pub fn needed(body: *ir.Block) Error!bool {
    return try firstArrow(body, false) != null;
}

/// The first operation whose function no inlining knows: one that answers a
/// function and is not a `lam`, a pair or projection of them, an
/// application, a tabulate of them or the read of one entry. An application
/// answers what its function's body yields, and an entry of a tabulate what
/// its body yields at the entry's coordinates, so where no other operation
/// answers a function every function applied is a `lam` the conversion can
/// find, and a route with no closures in memory can inline them all.
pub fn firstUnknown(body: *ir.Block) Error!?*ir.Operation {
    return firstArrow(body, true);
}

fn firstArrow(body: *ir.Block, applications_known: bool) Error!?*ir.Operation {
    var first: ?*ir.Operation = null;
    var walk = signature.Walk.init(body);
    while (try walk.next()) |step| {
        const op = switch (step) {
            .visit => |op| op,
            .leave => continue,
        };
        if (weight.parseMnemonic(op.name.name)) |mnemonic| switch (mnemonic) {
            .lam, .pair, .first, .second, .yield, .ret => continue,
            .app, .tabulate, .tensor_index => if (applications_known) continue,
            else => {},
        };
        for (0..op.getNumResults()) |at| {
            const result = op.getResult(at) orelse return Error.MalformedModule;
            if (first == null and signature.holdsHead(try signature.keyOf(result), .arrow)) first = op;
        }
    }
    return first;
}

pub const Plan = struct {
    arena: std.heap.ArenaAllocator,
    needed: bool,
    lifted: []Lifted,
    dispatchers: []Dispatcher,
    pending: []usize,
    pending_count: usize = 0,
    pending_head: usize = 0,

    pub fn init(allocator: std.mem.Allocator, body: *ir.Block) Error!Plan {
        return initIn(allocator, body, .wide);
    }

    pub fn initIn(allocator: std.mem.Allocator, body: *ir.Block, mode: signature.Mode) Error!Plan {
        return initWithHeld(allocator, body, mode, false);
    }

    pub fn initWithHeld(allocator: std.mem.Allocator, body: *ir.Block, mode: signature.Mode, has_held: bool) Error!Plan {
        if (has_held and body.arguments.items.len != 1) return Error.MalformedModule;
        const split = if (has_held) body.arguments.items[0] else null;
        var arena = std.heap.ArenaAllocator.init(allocator);
        errdefer arena.deinit();
        const held = arena.allocator();
        var scratch_arena = std.heap.ArenaAllocator.init(allocator);
        defer scratch_arena.deinit();
        const scratch = scratch_arena.allocator();
        var lifted: std.ArrayList(Lifted) = .empty;
        defer lifted.deinit(allocator);
        var dispatchers: std.ArrayList(Dispatcher) = .empty;
        defer dispatchers.deinit(allocator);
        var candidates: std.AutoHashMapUnmanaged(u64, std.ArrayList(usize)) = .empty;
        var left: Bindings = .{};
        var right: Bindings = .{};
        const needs_closures = try needed(body);
        var walk = signature.Walk.init(body);
        while (true) {
            const step = try walk.next() orelse {
                const pending = try held.alloc(usize, lifted.items.len);
                const lifted_slice = try held.dupe(Lifted, lifted.items);
                const dispatchers_slice = try held.dupe(Dispatcher, dispatchers.items);
                return .{
                    .arena = arena,
                    .needed = needs_closures,
                    .lifted = lifted_slice,
                    .dispatchers = dispatchers_slice,
                    .pending = pending,
                };
            };
            const op = switch (step) {
                .visit => |op| op,
                .leave => continue,
            };
            const mnemonic = weight.parseMnemonic(op.name.name);
            if (mnemonic == null or mnemonic.? != .lam) continue;
            const result = op.getResult(0) orelse return Error.MalformedModule;
            const key = try signature.keyOf(result);
            const root = try signature.Root.of(key);
            if (!root.is(.arrow)) return Error.MalformedModule;
            const region = op.getRegion(0) orelse return Error.MalformedModule;
            if (!region.hasOneBlock() or op.getRegion(1) != null) return Error.MalformedModule;
            const lambda_body = region.getEntryBlock() orelse return Error.MalformedModule;
            if (lambda_body.arguments.items.len != 1) return Error.MalformedModule;
            const dispatcher_index = for (dispatchers.items, 0..) |held_dispatcher, at| {
                if (std.mem.eql(u8, held_dispatcher.key, key)) break at;
            } else at: {
                const at = dispatchers.items.len;
                try dispatchers.append(allocator, .{
                    .key = key,
                    .name = try std.fmt.allocPrint(held, "church_closure_dispatch_{d}", .{at}),
                });
                break :at at;
            };
            const captures = try capture(allocator, held, op, mode, split);
            const hash_sentinel = if (lifted.items.len == 0) result else lifted.items[0].op.getResult(0).?;
            const bucket = try candidates.getOrPut(scratch, try codeHash(scratch, &left, op, captures.values, hash_sentinel));
            if (!bucket.found_existing) bucket.value_ptr.* = .empty;
            const canonical_index = for (bucket.value_ptr.items) |at| {
                if (try equivalent(scratch, &left, &right, lifted.items[at], op, captures.values)) break at;
            } else lifted.items.len;
            const code_id = if (canonical_index < lifted.items.len) lifted.items[canonical_index].code_id else lifted.items.len + 1;
            try lifted.append(allocator, .{
                .op = op,
                .body = lambda_body,
                .key = key,
                .code_id = @intCast(code_id),
                .captures = captures.values,
                .env_words = captures.words,
                .helper_name = if (canonical_index < lifted.items.len) lifted.items[canonical_index].helper_name else try std.fmt.allocPrint(held, "church_closure_lifted_{d}", .{code_id}),
                .dispatcher_index = dispatcher_index,
                .canonical_index = canonical_index,
            });
            if (canonical_index == lifted.items.len - 1) try bucket.value_ptr.append(scratch, canonical_index);
        }
    }

    pub fn deinit(self: *Plan) void {
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn materialize(self: *Plan, op: *const ir.Operation) ?*const Lifted {
        for (self.lifted, 0..) |*lifted, at| {
            if (lifted.op != op) continue;
            lifted.materialized = true;
            self.lifted[lifted.canonical_index].materialized = true;
            self.retain(at);
            return lifted;
        }
        return null;
    }

    pub fn invoke(self: *Plan, key: []const u8) ?*const Dispatcher {
        for (self.dispatchers, 0..) |*held, at| {
            if (!std.mem.eql(u8, held.key, key)) continue;
            if (!held.invoked) {
                held.invoked = true;
                for (self.lifted, 0..) |lifted, index| {
                    if (lifted.dispatcher_index == at) self.retain(index);
                }
            }
            return held;
        }
        return null;
    }

    fn retain(self: *Plan, at: usize) void {
        const canonical = self.lifted[at].canonical_index;
        const lifted = &self.lifted[canonical];
        if (lifted.retained or !lifted.materialized or !self.dispatchers[lifted.dispatcher_index].invoked) return;
        lifted.retained = true;
        self.pending[self.pending_count] = canonical;
        self.pending_count += 1;
    }

    pub fn next(self: *Plan) ?*Lifted {
        if (self.pending_head == self.pending_count) return null;
        const at = self.pending[self.pending_head];
        self.pending_head += 1;
        return &self.lifted[at];
    }

    pub fn find(self: *const Plan, op: *const ir.Operation) ?*const Lifted {
        for (self.lifted) |*lifted| if (lifted.op == op) return lifted;
        return null;
    }

    pub fn dispatcher(self: *const Plan, key: []const u8) ?*const Dispatcher {
        for (self.dispatchers) |*held| if (std.mem.eql(u8, held.key, key)) return held;
        return null;
    }
};

const Captured = struct { values: []Capture, words: u64 };

const Bindings = struct {
    values: std.AutoHashMapUnmanaged(*ir.Value, u64) = .empty,

    fn bind(self: *Bindings, allocator: std.mem.Allocator, value: *ir.Value) Error!void {
        const entry = try self.values.getOrPut(allocator, value);
        if (entry.found_existing) return Error.MalformedModule;
        entry.value_ptr.* = self.values.count() - 1;
    }

    fn bindOperation(self: *Bindings, allocator: std.mem.Allocator, op: *ir.Operation) Error!void {
        if (op.successors.items.len != 0) return Error.MalformedModule;
        for (0..op.getNumResults()) |at| try self.bind(allocator, op.getResult(at) orelse return Error.MalformedModule);
        for (op.regions.items) |region| {
            if (!region.hasOneBlock()) return Error.MalformedModule;
            const block = region.getEntryBlock() orelse return Error.MalformedModule;
            for (block.arguments.items) |argument| try self.bind(allocator, argument);
        }
    }
};

fn ignoreOperand(context: ?*const anyopaque, _: *ir.Value) *ir.Value {
    return @ptrCast(@alignCast(@constCast(context.?)));
}

fn hashWord(hasher: *std.hash.Wyhash, word: u64) void {
    hasher.update(std.mem.asBytes(&word));
}

fn hashOperation(allocator: std.mem.Allocator, bindings: *Bindings, hasher: *std.hash.Wyhash, op: *ir.Operation, sentinel: *ir.Value) Error!void {
    hashWord(hasher, ir.OperationEquivalence.computeHash(op, .{ .value_mapper = ignoreOperand, .value_mapper_context = sentinel }));
    for (op.getOperandValues()) |value| hashWord(hasher, bindings.values.get(value) orelse return Error.MalformedModule);
    for (op.regions.items) |region| {
        const block = region.getEntryBlock() orelse return Error.MalformedModule;
        hashWord(hasher, block.arguments.items.len);
        for (block.arguments.items) |argument| hashWord(hasher, argument.type.uniqueId());
    }
    try bindings.bindOperation(allocator, op);
}

fn codeHash(allocator: std.mem.Allocator, bindings: *Bindings, op: *ir.Operation, captures: []const Capture, sentinel: *ir.Value) Error!u64 {
    bindings.values.clearRetainingCapacity();
    var hasher = std.hash.Wyhash.init(0);
    for (captures) |held| {
        hasher.update(held.key);
        hashWord(&hasher, held.offset);
        hashWord(&hasher, held.words);
        hashWord(&hasher, @intFromBool(held.split));
        try bindings.bind(allocator, held.source);
    }
    try hashOperation(allocator, bindings, &hasher, op, sentinel);
    var walk = signature.Walk.under(op);
    while (try walk.next()) |step| switch (step) {
        .visit => |inner| try hashOperation(allocator, bindings, &hasher, inner, sentinel),
        .leave => hashWord(&hasher, std.math.maxInt(u64)),
    };
    return hasher.final();
}

fn equivalentOperation(allocator: std.mem.Allocator, left: *Bindings, right: *Bindings, lhs: *ir.Operation, rhs: *ir.Operation, sentinel: *ir.Value) Error!bool {
    if (!ir.OperationEquivalence.isEquivalentTo(lhs, rhs, .{ .value_mapper = ignoreOperand, .value_mapper_context = sentinel })) return false;
    for (lhs.getOperandValues(), rhs.getOperandValues()) |a, b| {
        if ((left.values.get(a) orelse return Error.MalformedModule) != (right.values.get(b) orelse return Error.MalformedModule)) return false;
    }
    for (lhs.regions.items, rhs.regions.items) |a, b| {
        const a_block = a.getEntryBlock() orelse return Error.MalformedModule;
        const b_block = b.getEntryBlock() orelse return Error.MalformedModule;
        if (a_block.arguments.items.len != b_block.arguments.items.len) return false;
        for (a_block.arguments.items, b_block.arguments.items) |a_arg, b_arg| if (!a_arg.type.eql(b_arg.type)) return false;
    }
    try left.bindOperation(allocator, lhs);
    try right.bindOperation(allocator, rhs);
    return true;
}

fn equivalent(allocator: std.mem.Allocator, left: *Bindings, right: *Bindings, candidate: Lifted, op: *ir.Operation, captures: []const Capture) Error!bool {
    if (candidate.captures.len != captures.len) return false;
    left.values.clearRetainingCapacity();
    right.values.clearRetainingCapacity();
    for (candidate.captures, captures) |a, b| {
        if (!std.mem.eql(u8, a.key, b.key) or a.offset != b.offset or a.words != b.words or a.split != b.split) return false;
        try left.bind(allocator, a.source);
        try right.bind(allocator, b.source);
    }
    const sentinel = candidate.op.getResult(0) orelse return Error.MalformedModule;
    if (!try equivalentOperation(allocator, left, right, candidate.op, op, sentinel)) return false;
    var a_walk = signature.Walk.under(candidate.op);
    var b_walk = signature.Walk.under(op);
    while (true) {
        const a = try a_walk.next();
        const b = try b_walk.next();
        if (a == null or b == null) return a == null and b == null;
        switch (a.?) {
            .visit => |a_op| switch (b.?) {
                .visit => |b_op| if (!try equivalentOperation(allocator, left, right, a_op, b_op, sentinel)) return false,
                .leave => return false,
            },
            .leave => if (b.? != .leave) return false,
        }
    }
}

fn capture(allocator: std.mem.Allocator, held: std.mem.Allocator, op: *ir.Operation, mode: signature.Mode, split: ?*ir.Value) Error!Captured {
    var values: std.ArrayList(Capture) = .empty;
    defer values.deinit(allocator);
    var seen: std.AutoHashMapUnmanaged(*ir.Value, void) = .empty;
    defer seen.deinit(allocator);
    var words: u64 = 1;
    var walk = signature.Walk.under(op);
    while (try walk.next()) |step| {
        const inner = switch (step) {
            .visit => |inner| inner,
            .leave => continue,
        };
        for (inner.getOperandValues()) |source| {
            if (definedUnder(op, source)) continue;
            const entry = try seen.getOrPut(allocator, source);
            if (entry.found_existing) continue;
            const full = try signature.keyOf(source);
            const key = if (source == split) (try signature.split(full, .product))[1] else full;
            const captured_layout = try internal_layout.layoutIn(allocator, key, mode);
            defer captured_layout.deinit(allocator);
            const pointed = captured_layout.bearing();
            const lanes = if (pointed) 1 else captured_layout.lanes;
            try values.append(allocator, .{ .source = source, .key = key, .offset = words, .words = lanes, .pointed = pointed, .split = source == split });
            words = try signature.total(words, lanes);
        }
    }
    return .{ .values = try held.dupe(Capture, values.items), .words = words };
}

fn definedUnder(op: *ir.Operation, value: *const ir.Value) bool {
    const defining: *ir.Operation = if (value.getDefiningOp()) |found|
        @ptrCast(@alignCast(found))
    else owner: {
        const block: *ir.Block = @ptrCast(@alignCast(value.getOwnerBlock().?));
        break :owner block.getParentOperation() orelse return false;
    };
    return defining == op or op.isProperAncestor(defining);
}

const fixtures = @import("fixtures.zig");
const dialect = @import("dialect.zig");

const CaptureBody = struct {
    held: *ir.Value,

    pub fn fill(self: CaptureBody, writer: fixtures.Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const repeated = try writer.leaf(church.PairOp, &.{ self.held, self.held }, "product(positive,positive)");
        return writer.leaf(church.PairOp, &.{ repeated, argument.? }, "product(product(positive,positive),nat)");
    }
};

const CaptureProgram = struct {
    select: bool,

    pub fn fill(self: CaptureProgram, writer: fixtures.Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const body = CaptureBody{ .held = argument.? };
        const key = "arrow(nat,product(product(positive,positive),nat))";
        const first = try writer.nested(church.LamOp, &.{}, key, &.{"nat"}, .{body});
        const second = try writer.nested(church.LamOp, &.{}, key, &.{"nat"}, .{body});
        if (!self.select) return writer.leaf(church.PairOp, &.{ first, second }, "product(" ++ key ++ "," ++ key ++ ")");
        const condition = try writer.leaf(church.BoolOp, &.{}, "bool");
        return writer.leaf(church.SelectOp, &.{ condition, first, second }, key);
    }
};
