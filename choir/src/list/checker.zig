//! Syntax-derived summaries. Buffers belong to the caller's compile lifetime.
//! Summary nodes are append-only. A block's activation binds its values in one
//! frame, and a fold turn gives its frames back unless a closure it made
//! escapes. Generic folds follow both captured closures.

const std = @import("std");
const ir = @import("choir").ir;
const signature = @import("../signature.zig");
const policy_owner = @import("policy.zig");
const Policy = policy_owner.Policy;

const CheckerError = error{
    ListSummaryCapacityExceeded,
    ListBindingCapacityExceeded,
    ListValueCapacityExceeded,
    ListWorkBudgetExceeded,
    ListBoundExceeded,
    ListTransferNotSupported,
    ListSummaryMismatch,
    ListLayoutCapacityExceeded,
    ListPathCapacityExceeded,
    ListPathWorkBudgetExceeded,
};
pub const Error = policy_owner.Error || CheckerError;
/// The first `count` values of the activation whose frame starts at word
/// `frame - 1`, then the environment that frame was entered from. Frame zero
/// binds nothing.
pub const Environment = struct { frame: u32 = 0, count: u32 = 0 };
pub const Closure = struct { operation: *ir.Operation, captured: Environment };
pub const Summary = union(enum) {
    absent,
    plain,
    list: u64,
    pair: [2]usize,
    choice: [2]usize,
    tensor: usize,
    closure: Closure,
    /// A closure whose captured frames a fold turn gave back. Nothing live
    /// reaches it, and reading one is a defect.
    retired,
};
/// One word of frame storage. A frame is its block, the environment it was
/// entered from, and one summary for each value the block binds.
pub const Binding = usize;
const frame_words = 2;
/// Where a value is bound: its block, and its place among the block's values,
/// the argument first and then each operation's result in order.
pub const Coordinate = struct { value: *ir.Value, block: *ir.Block, slot: u32 };
pub const Selection = enum { pair_first, pair_second, choice_left, choice_right, tensor_element };
pub const TypeLayout = struct {
    key: []const u8,
    lanes: u64,
    boundary: signature.Layout,
    record: ?@import("layout.zig").Layout,
};
/// All slices, IR identities and interned keys borrow the caller's compile
/// lifetime, and remain unchanged through sizing/emission consumption.
/// Raw ingress still owes length <= input_bound <= capacity at every list.
pub const Plan = struct {
    policy: Policy,
    module: *ir.Operation,
    answer: usize,
    input: TypeLayout,
    output: TypeLayout,
    layouts: []const TypeLayout,
    summaries: []const Summary,
    bindings: []const Binding,
};
pub const Limits = struct {
    summaries: usize,
    bindings: usize,
    work: u64,
    layouts: usize = 0,
    path_capacity: usize = 0,
    /// Values the program binds, one coordinate each.
    values: usize = 0,

    pub fn bytes(self: Limits) Error!u64 {
        const graph = try signature.total(
            try signature.product(self.summaries, @sizeOf(Summary)),
            try signature.product(self.bindings, @sizeOf(Binding)),
        );
        const descriptors = try signature.total(
            try signature.product(self.layouts, @sizeOf(TypeLayout)),
            try signature.product(self.values, @sizeOf(Coordinate)),
        );
        const path = try signature.product(self.path_capacity, @sizeOf(Selection));
        return signature.total(
            try signature.total(graph, descriptors),
            try signature.total(path, @sizeOf(Checker) + @sizeOf(Plan)),
        );
    }
};
pub const Refusal = struct {
    producer: ?*ir.Operation,
    root_summary: usize,
    summary: usize,
    bound: u64,
    capacity: u64,
};

pub const Checker = struct {
    policy: Policy,
    nodes: []Summary,
    bindings: []Binding,
    layouts: []TypeLayout,
    used_layouts: usize = 0,
    path_capacity: usize,
    used_nodes: usize = 2,
    used_bindings: usize = 0,
    /// The most frame words reserved at once, and the values bound in live
    /// frames now and at most.
    peak_bindings: usize = 0,
    bound: usize = 0,
    peak_bound: usize = 0,
    coordinates: []Coordinate,
    used_values: usize = 0,
    /// Summaries the escape walk has yet to visit.
    pending: [signature.max_type_nodes]usize = undefined,
    /// Tests only: the comparisons and swaps the coordinate sort has made.
    actions: if (testing) u64 else void = if (testing) 0 else {},
    work: u64,
    refusal: ?Refusal = null,
    /// Tests only: bind on the chain the frames replace, one (value, summary,
    /// older) triple a binding, and give nothing back. Outside a test build
    /// no code reads this field.
    reference: bool = false,

    const testing = @import("builtin").is_test;

    fn chained(self: *const Checker) bool {
        return testing and self.reference;
    }

    pub fn init(
        policy: Policy,
        limits: Limits,
        nodes: []Summary,
        bindings: []Binding,
        layouts: []TypeLayout,
        coordinates: []Coordinate,
    ) Error!Checker {
        _ = try limits.bytes();
        if (nodes.len < limits.summaries or limits.summaries < 2) {
            return error.ListSummaryCapacityExceeded;
        }
        if (bindings.len < limits.bindings or limits.bindings > std.math.maxInt(u32)) {
            return error.ListBindingCapacityExceeded;
        }
        if (coordinates.len < limits.values) return error.ListValueCapacityExceeded;
        if (layouts.len < limits.layouts) return error.ListLayoutCapacityExceeded;
        nodes[0] = .absent;
        nodes[1] = .plain;
        return .{
            .policy = try Policy.admit(policy.capacity, policy.input_bound),
            .nodes = nodes[0..limits.summaries],
            .bindings = bindings[0..limits.bindings],
            .layouts = layouts[0..limits.layouts],
            .path_capacity = limits.path_capacity,
            .coordinates = coordinates[0..limits.values],
            .work = limits.work,
        };
    }

    fn tick(self: *Checker) Error!void {
        if (self.work == 0) return error.ListWorkBudgetExceeded;
        self.work -= 1;
    }

    fn put(self: *Checker, node: Summary) Error!usize {
        std.debug.assert(self.used_nodes <= self.nodes.len);
        if (self.used_nodes == self.nodes.len) return error.ListSummaryCapacityExceeded;
        const id = self.used_nodes;
        self.nodes[id] = node;
        self.used_nodes += 1;
        return id;
    }

    fn get(self: *const Checker, id: usize) Summary {
        std.debug.assert(id < self.used_nodes);
        std.debug.assert(self.nodes[id] != .retired);
        return self.nodes[id];
    }

    /// Record the values `block` binds. The slots are the ones `region` fills:
    /// an operation takes one whether or not it has a single result, and
    /// `region` refuses at the first that has not.
    fn chart(self: *Checker, block: *ir.Block) Error!void {
        var slot: u32 = @intCast(block.getNumArguments());
        if (slot == 1) try self.note(block.getArgument(0).?, block, 0);
        var operations = block.getOperations();
        while (operations.next()) |op| : (slot += 1) {
            if (op.getNumResults() == 1) try self.note(op.getResult(0).?, block, slot);
        }
    }

    fn note(self: *Checker, value: *ir.Value, block: *ir.Block, slot: u32) Error!void {
        try self.tick();
        if (self.used_values == self.coordinates.len) return error.ListValueCapacityExceeded;
        self.coordinates[self.used_values] = .{ .value = value, .block = block, .slot = slot };
        self.used_values += 1;
    }

    /// Order the coordinates by value address with an in-place heap sort.
    /// Each level of a sift is charged three steps before it runs, for its
    /// two comparisons and one move, and each extraction one for its swap,
    /// so no more is done before a refusal than was charged. For V of two
    /// or more values that is at most 3 (3 V / 2) floor(log2 V) + V steps,
    /// and a table of fewer takes none. A refusal leaves the table partly
    /// ordered, and no plan is made from it.
    fn order(self: *Checker) Error!void {
        const items = self.coordinates[0..self.used_values];
        var root = items.len / 2;
        while (root > 0) {
            root -= 1;
            try self.sift(items, root);
        }
        var end = items.len;
        while (end > 1) {
            end -= 1;
            try self.tick();
            std.mem.swap(Coordinate, &items[0], &items[end]);
            if (testing) self.actions += 1;
            try self.sift(items[0..end], 0);
        }
    }

    fn sift(self: *Checker, items: []Coordinate, start: usize) Error!void {
        var root = start;
        while (2 * root + 1 < items.len) {
            if (self.work < 3) return error.ListWorkBudgetExceeded;
            self.work -= 3;
            // At most two comparisons and a swap; the indices are below the
            // table's length.
            var child = 2 * root + 1;
            const pair = child + 1 < items.len;
            if (pair and
                @intFromPtr(items[child].value) < @intFromPtr(items[child + 1].value)) child += 1;
            const settled = @intFromPtr(items[root].value) >= @intFromPtr(items[child].value);
            if (testing) self.actions += @as(u64, 2) + @intFromBool(pair) - @intFromBool(settled);
            if (settled) return;
            std.mem.swap(Coordinate, &items[root], &items[child]);
            root = child;
        }
    }

    /// A value's coordinate by binary search: at most floor(log2 V) + 1 steps
    /// for V values, each charged. `charged` is false only for an assertion.
    fn place(self: *Checker, value: *ir.Value, charged: bool) Error!Coordinate {
        var low: usize = 0;
        var high = self.used_values;
        while (low < high) {
            if (charged) try self.tick();
            const middle = low + (high - low) / 2;
            const at = self.coordinates[middle];
            if (at.value == value) return at;
            if (@intFromPtr(at.value) < @intFromPtr(value)) low = middle + 1 else high = middle;
        }
        return error.MalformedModule;
    }

    /// Start `block`'s activation under `parent`: reserve its frame, a word
    /// for each value it will bind, and charge each word. The block must be
    /// held by an operation of the block `parent` ends in, so no block occurs
    /// twice along a chain of parents.
    fn enter(self: *Checker, parent: Environment, block: *ir.Block) Error!Environment {
        if (self.chained()) return parent;
        if (parent.frame != 0) {
            const owner = block.getParentOperation() orelse return error.MalformedModule;
            const outer = owner.getBlock() orelse return error.MalformedModule;
            if (self.bindings[parent.frame - 1] != @intFromPtr(outer)) return error.MalformedModule;
        }
        // A checked block ends in its yield, the one operation with no slot.
        var words: usize = frame_words + block.getNumArguments() - 1;
        var operations = block.getOperations();
        while (operations.next()) |_| words += 1;
        if (self.work < words) return error.ListWorkBudgetExceeded;
        self.work -= words;
        if (self.bindings.len - self.used_bindings < words) {
            return error.ListBindingCapacityExceeded;
        }
        const base = self.used_bindings;
        self.bindings[base] = @intFromPtr(block);
        self.bindings[base + 1] = @as(usize, parent.frame) << 32 | parent.count;
        self.used_bindings += words;
        self.peak_bindings = @max(self.peak_bindings, self.used_bindings);
        return .{ .frame = @intCast(base + 1) };
    }

    /// Bind the next value of `environment`'s frame. The frame's earlier
    /// words are unchanged, so every environment already taken from it still
    /// reads the same prefix.
    pub fn bind(
        self: *Checker,
        environment: Environment,
        value: *ir.Value,
        summary: usize,
    ) Error!Environment {
        std.debug.assert(summary < self.used_nodes);
        if (self.chained()) {
            if (self.bindings.len - self.used_bindings < 3) {
                return error.ListBindingCapacityExceeded;
            }
            const triple = [3]usize{ @intFromPtr(value), summary, environment.frame };
            @memcpy(self.bindings[self.used_bindings..][0..3], &triple);
            self.used_bindings += 3;
            return .{ .frame = @intCast(self.used_bindings) };
        }
        if (environment.frame == 0) return error.MalformedModule;
        const base = environment.frame - 1;
        if (testing) {
            const at = self.place(value, false) catch unreachable;
            std.debug.assert(at.slot == environment.count);
            std.debug.assert(@intFromPtr(at.block) == self.bindings[base]);
        }
        self.bindings[base + frame_words + environment.count] = summary;
        self.bound += 1;
        self.peak_bound = @max(self.peak_bound, self.bound);
        return .{ .frame = environment.frame, .count = environment.count + 1 };
    }

    /// The summary `value` has in `environment`: its coordinate, then one
    /// charged step for each frame from the environment's to its block's.
    /// A value whose block is not on the chain, or whose slot is past the
    /// prefix the chain holds, is not bound there.
    fn lookup(self: *Checker, environment: Environment, value: *ir.Value) Error!usize {
        var cursor = environment;
        if (self.chained()) {
            while (cursor.frame != 0) {
                try self.tick();
                const triple = self.bindings[cursor.frame - 3 ..][0..3];
                if (triple[0] == @intFromPtr(value)) return triple[1];
                std.debug.assert(triple[2] < cursor.frame);
                cursor.frame = @intCast(triple[2]);
            }
            return error.MalformedModule;
        }
        const at = try self.place(value, true);
        while (cursor.frame != 0) {
            try self.tick();
            const base = cursor.frame - 1;
            if (self.bindings[base] == @intFromPtr(at.block)) {
                if (at.slot >= cursor.count) return error.MalformedModule;
                return self.bindings[base + frame_words + at.slot];
            }
            const parent = self.bindings[base + 1];
            cursor = .{ .frame = @intCast(parent >> 32), .count = @truncate(parent) };
        }
        return error.MalformedModule;
    }

    /// Whether a closure made at or after summary `mark` is reachable from
    /// `id`. Children are older than their parent, so nothing below the mark
    /// leads back above it. The walk keeps the nodes it has yet to visit in
    /// `pending`, charges one step for each node it takes from there, older
    /// than the mark or not, and answers yes when a child has no room there:
    /// it then has not shown that nothing escapes.
    fn escapes(self: *Checker, id: usize, mark: usize) Error!bool {
        var held: usize = 1;
        self.pending[0] = id;
        while (held != 0) {
            held -= 1;
            const next = self.pending[held];
            try self.tick();
            if (next < mark) continue;
            const node = self.get(next);
            const children: []const usize = switch (node) {
                .closure => return true,
                .pair, .choice => |*pair| pair,
                .tensor => |*element| @as(*const [1]usize, @ptrCast(element)),
                else => continue,
            };
            if (self.pending.len - held < children.len) return true;
            @memcpy(self.pending[held..][0..children.len], children);
            held += children.len;
        }
        return false;
    }

    pub fn profile(self: *Checker, key: []const u8, bound: u64) Error!usize {
        _ = try self.policy.lanes(key);
        return self.profileType(key, bound);
    }

    fn profileType(self: *Checker, key: []const u8, bound: u64) Error!usize {
        try self.tick();
        if (try policy_owner.elementOf(key)) |element| {
            _ = try self.policy.record(element);
            return self.put(.{ .list = bound });
        }
        const sum = std.mem.startsWith(u8, key, "sum(");
        if (sum or std.mem.startsWith(u8, key, "product(")) {
            const parts = try signature.splitType(key, if (sum) "sum(" else "product(");
            const children = [2]usize{
                try self.profileType(parts[0], bound),
                try self.profileType(parts[1], bound),
            };
            return self.put(if (sum) .{ .choice = children } else .{ .pair = children });
        }
        if (try signature.tensorOf(key)) |tensor| {
            return self.put(.{ .tensor = try self.profileType(tensor.element, bound) });
        }
        _ = try signature.layoutOf(key);
        return 1;
    }

    pub fn join(self: *Checker, left: usize, right: usize) Error!usize {
        try self.tick();
        const a = self.get(left);
        const b = self.get(right);
        if (a == .absent) return right;
        if (b == .absent) return left;
        switch (a) {
            .plain => if (b == .plain) return 1,
            .list => |bound| if (b == .list) return self.put(.{ .list = @max(bound, b.list) }),
            .pair, .choice => |children| {
                if (std.meta.activeTag(a) != std.meta.activeTag(b)) {
                    return error.ListSummaryMismatch;
                }
                const others = if (b == .pair) b.pair else b.choice;
                const joined = [2]usize{
                    try self.join(children[0], others[0]),
                    try self.join(children[1], others[1]),
                };
                return self.put(if (a == .pair) .{ .pair = joined } else .{ .choice = joined });
            },
            .tensor => |element| if (b == .tensor) return self.put(
                .{ .tensor = try self.join(element, b.tensor) },
            ),
            else => {},
        }
        return error.ListSummaryMismatch;
    }

    pub fn fits(self: *Checker, producer: ?*ir.Operation, id: usize) Error!void {
        return self.fitsFrom(producer, id, id);
    }

    fn fitsFrom(self: *Checker, producer: ?*ir.Operation, root: usize, id: usize) Error!void {
        try self.tick();
        switch (self.get(id)) {
            .list => |bound| if (bound > self.policy.capacity) {
                self.refusal = .{
                    .producer = producer,
                    .root_summary = root,
                    .summary = id,
                    .bound = bound,
                    .capacity = self.policy.capacity,
                };
                return error.ListBoundExceeded;
            },
            .pair, .choice => |children| {
                try self.fitsFrom(producer, root, children[0]);
                try self.fitsFrom(producer, root, children[1]);
            },
            .tensor => |element| try self.fitsFrom(producer, root, element),
            else => {},
        }
    }

    /// Find the same first leaf occurrence as fits. Output exhaustion never
    /// changes the original producer/root/leaf/bound/capacity refusal.
    pub fn path(
        self: *const Checker,
        refusal: Refusal,
        output: []Selection,
    ) Error![]const Selection {
        var visits: usize = signature.max_type_nodes;
        const length = try self.pathAt(
            refusal.root_summary,
            refusal.summary,
            output[0..@min(output.len, self.path_capacity)],
            0,
            &visits,
        ) orelse
            return error.ListSummaryMismatch;
        return output[0..length];
    }

    fn pathAt(
        self: *const Checker,
        id: usize,
        leaf: usize,
        output: []Selection,
        depth: usize,
        visits: *usize,
    ) Error!?usize {
        if (visits.* == 0) return error.ListPathWorkBudgetExceeded;
        visits.* -= 1;
        if (id == leaf) return depth;
        const node = self.get(id);
        const children: []const usize = switch (node) {
            .pair, .choice => |*pair| pair,
            .tensor => |*element| @as(*const [1]usize, @ptrCast(element)),
            else => return null,
        };
        for (children, 0..) |child, index| {
            if (try self.pathAt(child, leaf, output, depth + 1, visits)) |length| {
                if (depth >= output.len) return error.ListPathCapacityExceeded;
                output[depth] = switch (node) {
                    .pair => if (index == 0) .pair_first else .pair_second,
                    .choice => if (index == 0) .choice_left else .choice_right,
                    .tensor => .tensor_element,
                    else => unreachable,
                };
                return length;
            }
        }
        return null;
    }

    fn describe(self: *Checker, key: []const u8) Error!TypeLayout {
        for (self.layouts[0..self.used_layouts]) |layout| {
            try self.tick();
            if (std.mem.eql(u8, layout.key, key)) return layout;
        }
        const boundary = try signature.layoutWith(key, self.policy.capacity);
        const layout: TypeLayout = .{
            .key = key,
            .lanes = boundary.lanes,
            .boundary = boundary,
            .record = if (boundary.nodes[0].tag == .list)
                try @import("layout.zig").Layout.derive(self.policy.capacity, boundary.nodes[1].lanes)
            else
                null,
        };
        if (self.used_layouts == self.layouts.len) return error.ListLayoutCapacityExceeded;
        self.layouts[self.used_layouts] = layout;
        self.used_layouts += 1;
        return layout;
    }

    fn operand(
        self: *Checker,
        environment: Environment,
        op: *ir.Operation,
        index: usize,
    ) Error!usize {
        return self.lookup(environment, op.getOperand(index) orelse return error.MalformedModule);
    }

    /// Internal only: this plan does not enable public list compilation.
    pub fn module(self: *Checker, source: *ir.Operation) Error!Plan {
        if (!std.mem.eql(u8, source.name.name, "builtin.module") or
            source.getNumRegions() != 1 or source.getNumOperands() != 0 or
            source.getNumResults() != 0) return error.MalformedModule;
        const wrapper = source.getRegion(0).?;
        if (!wrapper.hasOneBlock() or wrapper.getEntryBlock().?.getNumArguments() != 0) {
            return error.MalformedModule;
        }
        const program = try signature.programOf(source);
        if (program.getNumRegions() != 1 or program.getNumOperands() != 0 or
            program.getNumResults() != 1) return error.MalformedModule;
        if (!std.meta.eql(self.policy, try Policy.parse(program))) return error.ListPolicyMalformed;
        const entry = try checkedBlock(program.getRegion(0).?);
        var walk = signature.Walk.init(entry);
        while (try walk.next()) |step| switch (step) {
            .visit => |op| {
                ir.verifyRegisteredOperationShape(op) catch return error.MalformedModule;
                ir.verifyRegisteredOperationRequiredAttributes(op) catch
                    return error.MalformedModule;
                for (0..op.getNumRegions()) |index| _ = try checkedBlock(op.getRegion(index).?);
            },
            .leave => {},
        };
        // Charted only once the walk has bounded the program: at most one
        // result for each operation, one argument for each region an
        // operation holds, and the entry block's argument. Each coordinate
        // is charged as it is noted, and each visit and leave of this walk
        // one step: a block's scan in `chart` is paid by the visits of the
        // operations it scans, the entry block's among them.
        try self.chart(entry);
        walk = signature.Walk.init(entry);
        while (try walk.next()) |step| {
            try self.tick();
            switch (step) {
                .visit => |op| for (0..op.getNumRegions()) |index| {
                    try self.chart(op.getRegion(index).?.getEntryBlock().?);
                },
                .leave => {},
            }
        }
        try self.order();
        var input_key: []const u8 = "unit";
        var output_key = try signature.keyOf(program.getResult(0).?);
        if (!std.mem.eql(u8, output_key, try yieldKey(entry))) return error.MalformedModule;
        const argument = if (entry.getNumArguments() == 1) blk: {
            input_key = try signature.keyOf(entry.getArgument(0).?);
            break :blk try self.profile(input_key, self.policy.input_bound orelse
                return error.ListPolicyMissing);
        } else null;
        var answer = try self.region(.{}, program.getRegion(0).?, argument, 0);
        if (argument == null and std.mem.startsWith(u8, output_key, "arrow(")) {
            const parts = try signature.splitType(output_key, "arrow(");
            input_key = parts[0];
            output_key = parts[1];
            answer = try self.invoke(answer, try self.profile(
                input_key,
                self.policy.input_bound orelse return error.ListPolicyMissing,
            ), 0);
        }
        const input = try self.describe(input_key);
        const output = try self.describe(output_key);
        return .{
            .policy = self.policy,
            .module = source,
            .answer = answer,
            .input = input,
            .output = output,
            .layouts = self.layouts[0..self.used_layouts],
            .summaries = self.nodes[0..self.used_nodes],
            .bindings = self.bindings[0..self.used_bindings],
        };
    }

    fn region(
        self: *Checker,
        environment: Environment,
        body: *ir.Region,
        argument: ?usize,
        depth: usize,
    ) Error!usize {
        if (depth >= signature.max_nesting_depth) return signature.pastNesting();
        try self.tick();
        const block = try checkedBlock(body);
        if ((block.getNumArguments() == 1) != (argument != null)) return error.MalformedModule;
        var current = try self.enter(environment, block);
        if (block.getNumArguments() == 1) {
            const value = argument orelse return error.MalformedModule;
            try self.fits(null, value);
            const key = try signature.keyOf(block.getArgument(0).?);
            if (!std.mem.startsWith(u8, key, "arrow(")) _ = try self.describe(key);
            current = try self.bind(current, block.getArgument(0).?, value);
        }
        var operations = block.getOperations();
        while (operations.next()) |op| {
            if (named(op.name.name, "yield")) return self.operand(current, op, 0);
            const answer = try self.operation(current, op, depth + 1);
            try self.fits(op, answer);
            if (op.getNumResults() != 1) return error.MalformedModule;
            const key = try signature.keyOf(op.getResult(0).?);
            if (!std.mem.startsWith(u8, key, "arrow(")) _ = try self.describe(key);
            current = try self.bind(current, op.getResult(0).?, answer);
        }
        return error.MalformedModule;
    }

    fn invoke(self: *Checker, function: usize, argument: usize, depth: usize) Error!usize {
        try self.tick();
        const closure = self.get(function);
        if (closure != .closure) return error.ListSummaryMismatch;
        const op = closure.closure.operation;
        const parts = try signature.splitType(try signature.keyOf(op.getResult(0).?), "arrow(");
        const body = op.getRegion(0) orelse return error.MalformedModule;
        const block = try checkedBlock(body);
        if (block.getNumArguments() != 1 or !std.mem.eql(
            u8,
            parts[0],
            try signature.keyOf(block.getArgument(0).?),
        )) return error.MalformedModule;
        if (!std.mem.eql(u8, parts[1], try yieldKey(block))) return error.MalformedModule;
        return self.region(closure.closure.captured, body, argument, depth + 1);
    }

    fn operation(
        self: *Checker,
        environment: Environment,
        op: *ir.Operation,
        depth: usize,
    ) Error!usize {
        if (depth >= signature.max_nesting_depth) return signature.pastNesting();
        const name = op.name.name;
        if (named(name, "case") or named(name, "value_case")) {
            try self.tick();
            if (op.getNumOperands() != 1 or op.getNumResults() != 1 or
                op.getNumRegions() != 2) return error.MalformedModule;
            const parts = try signature.splitType(try signature.keyOf(op.getOperand(0).?), "sum(");
            const key = try signature.keyOf(op.getResult(0).?);
            for (parts, 0..) |part, side| try checkBody(op.getRegion(side).?, part, key);
            const value = self.get(try self.operand(environment, op, 0));
            if (value != .choice) return error.ListSummaryMismatch;
            var answers = [2]usize{ 0, 0 };
            for (value.choice, 0..) |argument, side| if (argument != 0) {
                answers[side] = try self.region(environment, op.getRegion(side).?, argument, depth + 1);
            };
            return self.join(answers[0], answers[1]);
        }
        if (named(name, "tabulate") or named(name, "vmap")) {
            try self.tick();
            const map = named(name, "vmap");
            if (op.getNumOperands() != @intFromBool(map) or op.getNumResults() != 1 or
                op.getNumRegions() != 1) return error.MalformedModule;
            const tensor = (try signature.tensorOf(try signature.keyOf(op.getResult(0).?))) orelse
                return error.MalformedModule;
            const body = op.getRegion(0).?;
            const block = try checkedBlock(body);
            if (block.getNumArguments() != 1) return error.MalformedModule;
            const argument_key = try signature.keyOf(block.getArgument(0).?);
            try checkBody(body, argument_key, tensor.element);
            var argument: usize = 1;
            if (map) {
                const input = (try signature.tensorOf(try signature.keyOf(op.getOperand(0).?))) orelse
                    return error.MalformedModule;
                if (!std.mem.eql(u64, input.shape.axes(), tensor.shape.axes()) or
                    !std.mem.eql(u8, input.element, argument_key)) return error.MalformedModule;
                const value = self.get(try self.operand(environment, op, 0));
                if (value != .tensor) return error.ListSummaryMismatch;
                argument = value.tensor;
            } else {
                const index = (try signature.indexOf(argument_key)) orelse return error.MalformedModule;
                if (!std.mem.eql(u64, index.axes(), tensor.shape.axes())) return error.MalformedModule;
            }
            const element = if (tensor.shape.entries() == 0) 0 else try self.region(environment, body, argument, depth + 1);
            return self.put(.{ .tensor = element });
        }
        if (named(name, "loop")) {
            try self.tick();
            if (op.getNumOperands() != 0 or op.getNumResults() != 1 or
                op.getNumRegions() != 1) return error.MalformedModule;
            const bound = op.getAttrAs(ir.Attribute.IntegerAttr, "bound") orelse
                return error.MalformedModule;
            if (bound.getValue() < 0) return error.MalformedModule;
            const body = op.getRegion(0).?;
            const block = try checkedBlock(body);
            const parts = try signature.splitType(try yieldKey(block), "sum(");
            if (!std.mem.eql(u8, parts[0], "unit")) return error.MalformedModule;
            try requireKey(op.getResult(0).?, parts[1]);
            try checkBody(body, null, try yieldKey(block));
            const value = self.get(try self.region(environment, body, null, depth + 1));
            if (value != .choice) return error.ListSummaryMismatch;
            return value.choice[1];
        }
        if (named(name, "list_fold")) {
            try self.tick();
            if (op.getNumOperands() != 3 or op.getNumResults() != 1 or
                op.getNumRegions() != 0) return error.MalformedModule;
            const element = (try policy_owner.elementOf(
                try signature.keyOf(op.getOperand(2).?),
            )) orelse return error.MalformedModule;
            const key = try signature.keyOf(op.getResult(0).?);
            try requireKey(op.getOperand(1).?, key);
            const outer = try signature.splitType(try signature.keyOf(op.getOperand(0).?), "arrow(");
            const inner = try signature.splitType(outer[1], "arrow(");
            if (!std.mem.eql(u8, outer[0], element) or !std.mem.eql(u8, inner[0], key) or
                !std.mem.eql(u8, inner[1], key)) return error.MalformedModule;
            const source = self.get(try self.operand(environment, op, 2));
            if (source != .list) return error.ListSummaryMismatch;
            const initial = try self.operand(environment, op, 1);
            const function = try self.operand(environment, op, 0);
            return self.fold(function, initial, source.list, depth + 1);
        }
        if (named(name, "list_iterate")) {
            try self.tick();
            if (op.getNumOperands() != 2 or op.getNumResults() != 1 or
                op.getNumRegions() != 1) return error.MalformedModule;
            const element = (try policy_owner.elementOf(
                try signature.keyOf(op.getOperand(1).?),
            )) orelse return error.MalformedModule;
            const key = try signature.keyOf(op.getResult(0).?);
            try requireKey(op.getOperand(0).?, key);
            const body = op.getRegion(0).?;
            const block = try checkedBlock(body);
            if (block.getNumArguments() != 1) return error.MalformedModule;
            const argument = try signature.keyOf(block.getArgument(0).?);
            const parts = try signature.splitType(argument, "product(");
            if (!std.mem.eql(u8, parts[0], element) or !std.mem.eql(u8, parts[1], key)) {
                return error.MalformedModule;
            }
            try checkBody(body, argument, key);
            const source = self.get(try self.operand(environment, op, 1));
            if (source != .list) return error.ListSummaryMismatch;
            const initial = try self.operand(environment, op, 0);
            return self.iterate(environment, body, element, initial, source.list, depth + 1);
        }
        if (named(name, "uniform") or named(name, "categorical")) {
            try self.tick();
            const categorical = named(name, "categorical");
            if (op.getNumOperands() != @intFromBool(categorical) or op.getNumResults() != 1 or
                op.getNumRegions() != 0) return error.MalformedModule;
            if (categorical) {
                const index = (try signature.indexOf(try signature.keyOf(op.getResult(0).?))) orelse
                    return error.MalformedModule;
                const weights = (try signature.tensorOf(try signature.keyOf(op.getOperand(0).?))) orelse
                    return error.MalformedModule;
                if (index.rank != 1 or !std.mem.eql(u64, index.axes(), weights.shape.axes()) or
                    !std.mem.eql(u8, weights.element, "nnreal")) return error.MalformedModule;
                _ = try self.operand(environment, op, 0);
            } else try requireKey(op.getResult(0).?, "interval");
            return 1;
        }
        if (named(op.name.name, "app")) {
            if (op.getNumOperands() != 2 or op.getNumResults() != 1 or
                op.getNumRegions() != 0) return error.MalformedModule;
            const parts = try signature.splitType(
                try signature.keyOf(op.getOperand(0).?),
                "arrow(",
            );
            if (!std.mem.eql(u8, parts[0], try signature.keyOf(op.getOperand(1).?)) or
                !std.mem.eql(u8, parts[1], try signature.keyOf(op.getResult(0).?)))
            {
                return error.MalformedModule;
            }
            return self.invoke(
                try self.operand(environment, op, 0),
                try self.operand(environment, op, 1),
                depth,
            );
        }
        return self.direct(environment, op);
    }

    fn fold(
        self: *Checker,
        function: usize,
        initial: usize,
        length: u64,
        depth: usize,
    ) Error!usize {
        var answer = initial;
        var remaining = length;
        while (remaining != 0) : (remaining -= 1) {
            if (depth >= signature.max_nesting_depth) return signature.pastNesting();
            try self.tick();
            const closure = self.get(function);
            if (closure != .closure) return error.ListSummaryMismatch;
            const parts = try signature.splitType(
                try signature.keyOf(closure.closure.operation.getResult(0).?),
                "arrow(",
            );
            const mark = .{ self.used_nodes, self.used_bindings, self.bound };
            const inner = try self.invoke(function, try self.profile(parts[0], 0), depth + 1);
            answer = try self.join(answer, try self.invoke(inner, answer, depth + 1));
            // The turn's frames are above the mark and only its closures name
            // them. The joined accumulator is the one summary of the turn
            // that anything later reads, so with no closure of the turn under
            // it they are given back, and every closure of the turn retired.
            if (self.chained() or try self.escapes(answer, mark[0])) continue;
            for (self.nodes[mark[0]..self.used_nodes]) |*node| {
                try self.tick();
                if (node.* == .closure) node.* = .retired;
            }
            self.used_bindings = mark[1];
            self.bound = mark[2];
        }
        return answer;
    }

    /// An iterate's region, run on each element's profile paired with the
    /// state the turns before reached, as `fold` runs a step. A state that
    /// holds no list has the same summary on every turn, and so the same
    /// region summary, so one turn checks every element.
    fn iterate(
        self: *Checker,
        environment: Environment,
        body: *ir.Region,
        element: []const u8,
        initial: usize,
        length: u64,
        depth: usize,
    ) Error!usize {
        const key = try signature.keyOf(body.getEntryBlock().?.getArgument(0).?);
        var remaining = if (std.mem.indexOf(u8, key, "list(") == null) @min(length, 1) else length;
        var answer = initial;
        while (remaining != 0) : (remaining -= 1) {
            if (depth >= signature.max_nesting_depth) return signature.pastNesting();
            try self.tick();
            const mark = .{ self.used_nodes, self.used_bindings, self.bound };
            const argument = try self.put(.{ .pair = .{ try self.profile(element, 0), answer } });
            answer = try self.join(answer, try self.region(environment, body, argument, depth + 1));
            if (self.chained() or try self.escapes(answer, mark[0])) continue;
            for (self.nodes[mark[0]..self.used_nodes]) |*node| {
                try self.tick();
                if (node.* == .closure) node.* = .retired;
            }
            self.used_bindings = mark[1];
            self.bound = mark[2];
        }
        return answer;
    }

    /// Direct transfers only. Unsupported calls/regions cannot fall through
    /// merely because their result happens to have a carried scalar type.
    pub fn direct(self: *Checker, environment: Environment, op: *ir.Operation) Error!usize {
        try self.tick();
        if (op.getNumResults() != 1) return error.MalformedModule;
        const key = try signature.keyOf(op.getResult(0).?);
        const name = op.name.name;
        if (named(name, "lam")) {
            if (op.getNumOperands() != 0 or op.getNumRegions() != 1) return error.MalformedModule;
            _ = try signature.splitType(key, "arrow(");
            return self.put(.{ .closure = .{ .operation = op, .captured = environment } });
        }
        if (op.getNumRegions() != 0) return error.ListTransferNotSupported;
        // Every operand must name a previously checked producer.
        for (op.getOperandValues()) |value| _ = try self.lookup(environment, value);
        if (named(name, "list_nil")) {
            if (op.getNumOperands() != 0) return error.MalformedModule;
            _ = try self.policy.record(
                (try policy_owner.elementOf(key)) orelse return error.MalformedModule,
            );
            return self.put(.{ .list = 0 });
        }
        if (named(name, "list_cons")) {
            if (op.getNumOperands() != 2) return error.MalformedModule;
            const element = (try policy_owner.elementOf(key)) orelse return error.MalformedModule;
            _ = try self.policy.record(element);
            if (!std.mem.eql(u8, key, try signature.keyOf(op.getOperand(1).?)) or
                !std.mem.eql(
                    u8,
                    element,
                    try signature.keyOf(op.getOperand(0).?),
                )) return error.MalformedModule;
            const tail = self.get(try self.operand(environment, op, 1));
            if (tail != .list) return error.ListSummaryMismatch;
            return self.put(.{ .list = try signature.total(tail.list, 1) });
        }
        if (named(name, "list_view")) {
            if (op.getNumOperands() != 1) return error.MalformedModule;
            const sum = try signature.splitType(key, "sum(");
            const pair = try signature.splitType(sum[1], "product(");
            const element =
                (try policy_owner.elementOf(pair[1])) orelse return error.MalformedModule;
            if (!std.mem.eql(u8, sum[0], "unit") or !std.mem.eql(u8, pair[0], element) or
                !std.mem.eql(
                    u8,
                    pair[1],
                    try signature.keyOf(op.getOperand(0).?),
                )) return error.MalformedModule;
            const child = self.get(try self.operand(environment, op, 0));
            if (child != .list) return error.ListSummaryMismatch;
            const tail = if (child.list == 0) 0 else try self.put(.{ .pair = .{
                try self.profile(element, 0), try self.put(.{ .list = child.list - 1 }),
            } });
            return self.put(.{ .choice = .{ 1, tail } });
        }
        if (named(name, "pair")) {
            if (op.getNumOperands() != 2) return error.MalformedModule;
            const parts = try signature.splitType(key, "product(");
            for (parts, 0..) |part, index| {
                if (!std.mem.eql(u8, part, try signature.keyOf(op.getOperand(index).?))) {
                    return error.MalformedModule;
                }
            }
            return self.put(.{ .pair = .{
                try self.operand(environment, op, 0),
                try self.operand(environment, op, 1),
            } });
        }
        if (named(name, "inl") or named(name, "inr")) {
            if (op.getNumOperands() != 1) return error.MalformedModule;
            const parts = try signature.splitType(key, "sum(");
            const child_key = try signature.keyOf(op.getOperand(0).?);
            const side = parts[@intFromBool(named(name, "inr"))];
            if (!std.mem.eql(u8, side, child_key)) return error.MalformedModule;
            const child = try self.operand(environment, op, 0);
            return self.put(.{ .choice = if (named(name, "inl"))
                .{ child, 0 }
            else
                .{ 0, child } });
        }
        if (named(name, "first") or named(name, "second")) {
            if (op.getNumOperands() != 1) return error.MalformedModule;
            const parts = try signature.splitType(
                try signature.keyOf(op.getOperand(0).?),
                "product(",
            );
            try requireKey(op.getResult(0).?, parts[@intFromBool(named(name, "second"))]);
            const child = self.get(try self.operand(environment, op, 0));
            if (child == .pair) return child.pair[@intFromBool(named(name, "second"))];
            if (child == .plain) {
                _ = try signature.layoutOf(key);
                return 1;
            }
            return error.ListSummaryMismatch;
        }
        if (named(name, "select")) {
            if (op.getNumOperands() != 3) return error.MalformedModule;
            try requireKey(op.getOperand(0).?, "bool");
            for (1..3) |index| try requireKey(op.getOperand(index).?, key);
            return self.join(
                try self.operand(environment, op, 1),
                try self.operand(environment, op, 2),
            );
        }
        if (named(name, "ret")) {
            if (op.getNumOperands() != 1) return error.MalformedModule;
            try requireKey(op.getOperand(0).?, key);
            return self.operand(environment, op, 0);
        }
        if (named(name, "tensor_index")) {
            if (op.getNumOperands() != 2) return error.MalformedModule;
            const tensor = (try signature.tensorOf(
                try signature.keyOf(op.getOperand(0).?),
            )) orelse return error.MalformedModule;
            const index = (try signature.indexOf(
                try signature.keyOf(op.getOperand(1).?),
            )) orelse return error.MalformedModule;
            if (!std.mem.eql(u64, tensor.shape.axes(), index.axes())) return error.MalformedModule;
            try requireKey(op.getResult(0).?, tensor.element);
            const child = self.get(try self.operand(environment, op, 0));
            if (child == .tensor) return child.tensor;
            return error.ListSummaryMismatch;
        }
        if (!pure(name)) return error.ListTransferNotSupported;
        _ = try signature.layoutOf(key);
        return self.profile(key, 0);
    }
};

fn checkBody(body: *ir.Region, argument: ?[]const u8, result: []const u8) Error!void {
    const block = try checkedBlock(body);
    if ((block.getNumArguments() == 1) != (argument != null)) return error.MalformedModule;
    if (argument) |key| try requireKey(block.getArgument(0).?, key);
    if (!std.mem.eql(u8, try yieldKey(block), result)) return error.MalformedModule;
}

fn requireKey(value: *ir.Value, key: []const u8) Error!void {
    if (!std.mem.eql(u8, try signature.keyOf(value), key)) return error.MalformedModule;
}

fn checkedBlock(region: *ir.Region) Error!*ir.Block {
    if (!region.hasOneBlock()) return error.MalformedModule;
    const block = region.getEntryBlock() orelse return error.MalformedModule;
    if (block.getNumArguments() > 1) return error.MalformedModule;
    var operations = block.getOperations();
    var count: usize = 0;
    while (operations.next()) |op| {
        count += 1;
        if (count > signature.max_source_operations) return signature.pastOperations();
        if (!named(op.name.name, "yield")) continue;
        if (op.getNumResults() != 0 or op.getNumOperands() != 1 or op.getNumRegions() != 0 or
            operations.next() != null) return error.MalformedModule;
        return block;
    }
    return error.MalformedModule;
}
fn yieldKey(block: *ir.Block) Error![]const u8 {
    const terminator: *ir.Operation = @ptrCast(@alignCast(block.getTerminator().?));
    return signature.keyOf(terminator.getOperand(0).?);
}

fn named(name: []const u8, suffix: []const u8) bool {
    return std.mem.startsWith(u8, name, "church.") and std.mem.eql(u8, name[7..], suffix);
}

fn pure(name: []const u8) bool {
    const names = [_][]const u8{
        "unit",             "bool",               "atom",
        "nat",              "real",               "nnreal",
        "positive",         "interval",           "atom_eq",
        "index_eq",         "index",              "tensor",
        "interval_lt",      "real_add",           "real_mul",
        "real_sub",         "real_div",           "real_exp",
        "real_log",         "real_sqrt",          "real_pi",
        "interval_to_real", "interval_to_nnreal", "to_nnreal",
        "nnreal_to_real",   "positive_to_real",   "positive_to_nnreal",
        "real_neg",         "real_lt",            "nnreal_add",
        "nnreal_mul",       "reduce_sum",         "reduce_max",
        "reduce_min",       "reduce_prod",        "index_add",
        "index_sub",        "nat_to_real",        "nat_add",
        "nat_sub",          "nat_lt",             "nat_floor",
        "to_positive",      "real_log1p",         "real_sin",
        "real_cos",
    };
    for (names) |suffix| if (named(name, suffix)) return true;
    return false;
}

/// Coordinates for one test checker at a time.
var charted: [256]Coordinate = undefined;

/// Whether two checkers' summaries have one structure: tags, list bounds,
/// closure operations and children, whatever their indices.
fn alike(checkers: *const [2]Checker, a: usize, b: usize) bool {
    const left = checkers[0].get(a);
    const right = checkers[1].get(b);
    if (std.meta.activeTag(left) != std.meta.activeTag(right)) return false;
    return switch (left) {
        .list => |bound| bound == right.list,
        .pair => |pair| alike(checkers, pair[0], right.pair[0]) and
            alike(checkers, pair[1], right.pair[1]),
        .choice => |choice| alike(checkers, choice[0], right.choice[0]) and
            alike(checkers, choice[1], right.choice[1]),
        .tensor => |element| alike(checkers, element, right.tensor),
        .closure => |closure| closure.operation == right.closure.operation,
        .absent, .plain, .retired => true,
    };
}

/// Check `source` on frames and on the reference chain, each with room to
/// spare, and require one outcome: the same plan up to summary indices, or
/// the same refusal with the same producer, bound, capacity and path.
fn agree(source: *ir.Operation) !void {
    const Room = struct {
        nodes: [2048]Summary = undefined,
        bindings: [8192]Binding = undefined,
        layouts: [32]TypeLayout = undefined,
        values: [256]Coordinate = undefined,
    };
    const expect = std.testing;
    var rooms: [2]Room = .{ .{}, .{} };
    var checkers: [2]Checker = undefined;
    var plans: [2]Error!Plan = undefined;
    const policy = try Policy.parse(try signature.programOf(source));
    for (&rooms, &checkers, &plans, 0..) |*room, *checker, *plan, mode| {
        checker.* = try Checker.init(policy, .{
            .summaries = room.nodes.len,
            .bindings = room.bindings.len,
            .layouts = room.layouts.len,
            .values = room.values.len,
            .path_capacity = 8,
            .work = 1 << 20,
        }, &room.nodes, &room.bindings, &room.layouts, &room.values);
        checker.reference = mode == 1;
        plan.* = checker.module(source);
    }
    const plan = plans[0] catch |err| {
        try expect.expectError(err, plans[1]);
        const refusal = checkers[0].refusal orelse
            return expect.expect(checkers[1].refusal == null);
        const other = checkers[1].refusal.?;
        try expect.expectEqual(refusal.producer, other.producer);
        try expect.expectEqual(refusal.bound, other.bound);
        try expect.expectEqual(refusal.capacity, other.capacity);
        try expect.expect(alike(&checkers, refusal.root_summary, other.root_summary));
        var paths: [2][8]Selection = undefined;
        return expect.expectEqualSlices(
            Selection,
            try checkers[0].path(refusal, &paths[0]),
            try checkers[1].path(other, &paths[1]),
        );
    };
    const other = try plans[1];
    try expect.expect(alike(&checkers, plan.answer, other.answer));
    try expect.expectEqualStrings(plan.input.key, other.input.key);
    try expect.expectEqualStrings(plan.output.key, other.output.key);
    try expect.expectEqual(plan.layouts.len, other.layouts.len);
    for (plan.layouts, other.layouts) |a, b| try expect.expectEqualStrings(a.key, b.key);
}

const ConsControl = struct {
    discard: bool,

    pub fn fill(
        self: ConsControl,
        writer: @import("../fixtures.zig").Writer,
        _: ?*ir.Value,
    ) !*ir.Value {
        const church = @import("../dialect.zig").ChurchDialect;
        const empty = try writer.leaf(church.ListNilOp, &.{}, "list(nat)");
        const head = try writer.natural(7);
        const cons = try writer.leaf(church.ListConsOp, &.{ head, empty }, "list(nat)");
        const producer: *ir.Operation = @ptrCast(@alignCast(cons.getDefiningOp().?));
        try producer.setAttr("length_bound", try writer.ctx.getI64Attr(0));
        return if (self.discard) writer.leaf(church.ListNilOp, &.{}, "list(nat)") else cons;
    }
};

const Captured = struct {
    value: *ir.Value,
    pub fn fill(
        self: Captured,
        _: @import("../fixtures.zig").Writer,
        _: ?*ir.Value,
    ) !*ir.Value {
        return self.value;
    }
};
const EntryControl = struct {
    mode: Mode,
    malformed: bool = false,
    const Mode = enum {
        open,
        arrow,
        call,
        first,
        second,
        first_component,
        second_component,
        ret,
        select_condition,
        select_branch,
        select_result,
        tensor_element,
        tensor_shape,
    };
    fn projection(self: EntryControl) bool {
        return self.mode == .first or self.mode == .second or
            self.mode == .first_component or self.mode == .second_component;
    }
    fn resultKey(self: EntryControl) []const u8 {
        if (self.mode == .arrow) return "arrow(unit,list(nat))";
        if (self.mode == .first_component or self.mode == .second_component) {
            return if (self.malformed) "nat" else "unit";
        }
        if (self.projection() and !self.malformed) return "nat";
        return "list(nat)";
    }
    fn inputKey(self: EntryControl) ?[]const u8 {
        return switch (self.mode) {
            .open => "list(nat)",
            .tensor_element => if (self.malformed) "tensor(2,nat)" else "tensor(2,list(nat))",
            .tensor_shape => "tensor(2,list(nat))",
            else => null,
        };
    }
    pub fn fill(
        self: EntryControl,
        writer: @import("../fixtures.zig").Writer,
        argument: ?*ir.Value,
    ) !*ir.Value {
        const church = @import("../dialect.zig").ChurchDialect;
        if (self.mode == .open) return if (self.malformed)
            writer.leaf(church.UnitOp, &.{}, "unit")
        else
            argument.?;
        const empty = try writer.leaf(church.ListNilOp, &.{}, "list(nat)");
        const wrong = self.malformed;
        switch (self.mode) {
            .first, .second, .first_component, .second_component => {
                const left = if (self.mode == .first_component)
                    try writer.leaf(church.UnitOp, &.{}, "unit")
                else
                    try writer.natural(0);
                const right = if (self.mode == .second_component)
                    try writer.leaf(church.UnitOp, &.{}, "unit")
                else
                    try writer.natural(1);
                const pair_key = switch (self.mode) {
                    .first_component => "product(unit,nat)",
                    .second_component => "product(nat,unit)",
                    else => "product(nat,nat)",
                };
                const both = try writer.leaf(church.PairOp, &.{ left, right }, pair_key);
                return if (self.mode == .first or self.mode == .first_component)
                    writer.leaf(church.FirstOp, &.{both}, self.resultKey())
                else
                    writer.leaf(church.SecondOp, &.{both}, self.resultKey());
            },
            .ret => return writer.leaf(
                church.RetOp,
                &.{if (wrong) try writer.natural(0) else empty},
                "list(nat)",
            ),
            .select_condition, .select_branch, .select_result => {
                const boolean = try writer.leaf(church.BoolOp, &.{}, "bool");
                const producer: *ir.Operation = @ptrCast(@alignCast(boolean.getDefiningOp().?));
                try producer.setAttr("value", try writer.ctx.getBoolAttr(true));
                const condition = if (wrong and self.mode == .select_condition)
                    try writer.natural(0)
                else
                    boolean;
                const left = if (wrong and self.mode == .select_result)
                    try writer.natural(0)
                else
                    empty;
                const right = if (wrong and self.mode != .select_condition)
                    try writer.natural(1)
                else
                    empty;
                return writer.leaf(church.SelectOp, &.{ condition, left, right }, "list(nat)");
            },
            .tensor_element, .tensor_shape => {
                const coordinate = try writer.natural(0);
                const index = try writer.leaf(
                    church.IndexOp,
                    &.{coordinate},
                    if (wrong and self.mode == .tensor_shape) "index(3)" else "index(2)",
                );
                return writer.leaf(church.TensorIndexOp, &.{ argument.?, index }, "list(nat)");
            },
            else => {},
        }
        const captured = if (self.malformed and self.mode == .arrow)
            try writer.leaf(church.UnitOp, &.{}, "unit")
        else
            empty;
        const function = try writer.nested(
            church.LamOp,
            &.{},
            "arrow(unit,list(nat))",
            &.{"unit"},
            .{Captured{ .value = captured }},
        );
        if (self.mode == .arrow) return function;
        const unit = try writer.leaf(church.UnitOp, &.{}, "unit");
        return writer.leaf(
            church.AppOp,
            &.{ function, if (self.malformed) empty else unit },
            "list(nat)",
        );
    }
};

// Writer-IR controls pair with regionSource in Tests.ChoirListPolicy.
// Malformed variants deliberately break a type seam and are not Lower output.
const RegionControl = struct {
    mode: enum { case_value, case_code, tabulate, vmap, loop, uniform, categorical, fold_empty },
    active: bool,
    malformed: bool = false,

    const Body = struct {
        captured: *ir.Value,
        overflow: bool = false,
        retry: bool = false,
        malformed: bool = false,

        pub fn fill(self: Body, w: @import("../fixtures.zig").Writer, _: ?*ir.Value) !*ir.Value {
            const c = @import("../dialect.zig").ChurchDialect;
            if (self.overflow) {
                const head = try w.natural(0);
                const one = try w.leaf(c.ListConsOp, &.{ head, self.captured }, "list(nat)");
                _ = try w.leaf(c.ListConsOp, &.{ head, one }, "list(nat)");
            }
            const value = if (self.malformed)
                try w.leaf(c.UnitOp, &.{}, "unit")
            else
                self.captured;
            return if (self.retry) w.leaf(
                c.InrOp,
                &.{value},
                if (self.malformed) "sum(unit,unit)" else "sum(unit,list(nat))",
            ) else value;
        }
    };

    fn resultKey(self: RegionControl) []const u8 {
        return switch (self.mode) {
            .tabulate, .vmap => if (self.active) "tensor(1,list(nat))" else "tensor(0,list(nat))",
            .uniform => if (self.malformed) "nat" else "interval",
            .categorical => if (self.malformed) "index(2)" else "index(1)",
            else => "list(nat)",
        };
    }

    pub fn fill(self: RegionControl, w: @import("../fixtures.zig").Writer, _: ?*ir.Value) !*ir.Value {
        const c = @import("../dialect.zig").ChurchDialect;
        const empty = try w.leaf(c.ListNilOp, &.{}, "list(nat)");
        const safe = Body{ .captured = empty };
        const grow = Body{ .captured = empty, .overflow = true, .malformed = self.malformed };
        switch (self.mode) {
            .case_value, .case_code => {
                const choice = if (self.active)
                    try w.leaf(c.InrOp, &.{empty}, "sum(list(nat),list(nat))")
                else
                    try w.leaf(c.InlOp, &.{empty}, "sum(list(nat),list(nat))");
                const args: []const ?[]const u8 = &.{
                    if (self.malformed) "unit" else "list(nat)", "list(nat)",
                };
                return if (self.mode == .case_value) w.nested(
                    c.ValueCaseOp,
                    &.{choice},
                    self.resultKey(),
                    args,
                    .{ safe, grow },
                ) else w.nested(c.CaseOp, &.{choice}, self.resultKey(), args, .{ safe, grow });
            },
            .tabulate, .vmap => {
                const index = if (self.active) "index(1)" else "index(0)";
                if (self.mode == .tabulate) return w.nested(
                    c.TabulateOp,
                    &.{},
                    self.resultKey(),
                    &.{index},
                    .{grow},
                );
                const source = try w.nested(
                    c.TabulateOp,
                    &.{},
                    self.resultKey(),
                    &.{index},
                    .{safe},
                );
                return w.nested(c.VmapOp, &.{source}, self.resultKey(), &.{"list(nat)"}, .{grow});
            },
            .loop => {
                const value = try w.nested(
                    c.LoopOp,
                    &.{},
                    self.resultKey(),
                    &.{null},
                    .{Body{
                        .captured = empty,
                        .overflow = self.active,
                        .retry = true,
                        .malformed = self.malformed,
                    }},
                );
                const op: *ir.Operation = @ptrCast(@alignCast(value.getDefiningOp().?));
                try op.setAttr("bound", try w.ctx.getI64Attr(0));
                return value;
            },
            .fold_empty => {
                const inner = try w.nested(
                    c.LamOp,
                    &.{},
                    "arrow(list(nat),list(nat))",
                    &.{"list(nat)"},
                    .{Captured{ .value = empty }},
                );
                const outer = try w.nested(
                    c.LamOp,
                    &.{},
                    "arrow(nat,arrow(list(nat),list(nat)))",
                    &.{"nat"},
                    .{Captured{ .value = inner }},
                );
                return w.leaf(c.ListFoldOp, &.{ outer, empty, empty }, "list(nat)");
            },
            .uniform => return w.leaf(c.UniformOp, &.{}, self.resultKey()),
            .categorical => {
                const weight = try w.rational(c.NnrealOp, "nnreal", 0, 1);
                const weights = try w.nested(
                    c.TabulateOp,
                    &.{},
                    "tensor(1,nnreal)",
                    &.{"index(1)"},
                    .{Body{ .captured = weight }},
                );
                return w.leaf(c.CategoricalOp, &.{weights}, self.resultKey());
            },
        }
    }
};

// These fixtures are Writer IR, exactly foldSource mode 0..4 on the Lean side.
const FoldControl = struct {
    mode: enum { append, map, identity, discarded, captured },
    head: ?*ir.Value = null,
    inner: bool = false,

    pub fn fill(
        self: FoldControl,
        w: @import("../fixtures.zig").Writer,
        argument: ?*ir.Value,
    ) !*ir.Value {
        const c = @import("../dialect.zig").ChurchDialect;
        if (self.inner) {
            if (self.mode == .identity) return argument.?;
            const one = try w.leaf(c.ListConsOp, &.{ self.head.?, argument.? }, "list(nat)");
            if (self.mode == .discarded) {
                _ = try w.leaf(c.ListConsOp, &.{ self.head.?, one }, "list(nat)");
                return argument.?;
            }
            return one;
        }
        return w.nested(
            c.LamOp,
            &.{},
            "arrow(list(nat),list(nat))",
            &.{"list(nat)"},
            .{FoldControl{ .mode = self.mode, .head = self.head orelse argument.?, .inner = true }},
        );
    }
};

const FoldEntry = struct {
    mode: @FieldType(FoldControl, "mode"),

    pub fn fill(
        self: FoldEntry,
        w: @import("../fixtures.zig").Writer,
        argument: ?*ir.Value,
    ) !*ir.Value {
        const c = @import("../dialect.zig").ChurchDialect;
        const outside = if (self.mode == .captured) try w.natural(7) else null;
        const function = try w.nested(
            c.LamOp,
            &.{},
            "arrow(nat,arrow(list(nat),list(nat)))",
            &.{"nat"},
            .{FoldControl{ .mode = self.mode, .head = outside }},
        );
        const head = if (self.mode == .append or self.mode == .identity)
            try w.natural(0)
        else
            null;
        var initial = try w.leaf(c.ListNilOp, &.{}, "list(nat)");
        if (head) |value| initial = try w.leaf(c.ListConsOp, &.{ value, initial }, "list(nat)");
        return w.leaf(c.ListFoldOp, &.{ function, initial, argument.? }, "list(nat)");
    }
};

const FoldStorage = struct {
    nodes: [256]Summary = undefined,
    bindings: [512]Binding = undefined,
    layouts: [32]TypeLayout = undefined,

    fn checker(self: *FoldStorage, policy: Policy) Error!Checker {
        return Checker.init(policy, .{
            .summaries = self.nodes.len,
            .bindings = self.bindings.len,
            .layouts = self.layouts.len,
            .values = charted.len,
            .work = 1 << 16,
        }, &self.nodes, &self.bindings, &self.layouts, &charted);
    }
};

fn foldOf(source: *ir.Operation) Error!*ir.Operation {
    const block = try signature.programBlock(try signature.programOf(source));
    var operations = block.getOperations();
    while (operations.next()) |op| if (named(op.name.name, "list_fold")) return op;
    return error.MalformedModule;
}

fn foldCons(fold_op: *ir.Operation, second: bool) Error!*ir.Operation {
    const outer: *ir.Operation = @ptrCast(@alignCast(fold_op.getOperand(0).?.getDefiningOp().?));
    var outer_ops = (try checkedBlock(outer.getRegion(0).?)).getOperations();
    const inner = outer_ops.next().?;
    var inner_ops = (try checkedBlock(inner.getRegion(0).?)).getOperations();
    const first = inner_ops.next().?;
    return if (second) inner_ops.next().? else first;
}

fn foldRefusals(storage: *FoldStorage, source: *ir.Operation) !void {
    const policy = try Policy.parse(try signature.programOf(source));
    const fold_op = try foldOf(source);
    const step_op: *ir.Operation = @ptrCast(@alignCast(fold_op.getOperand(0).?.getDefiningOp().?));
    var checker = try storage.checker(policy);
    checker.work = 0;
    try std.testing.expectError(error.ListWorkBudgetExceeded, checker.module(source));
    checker = try storage.checker(policy);
    checker.bindings = &.{};
    try std.testing.expectError(error.ListBindingCapacityExceeded, checker.module(source));
    checker = try storage.checker(policy);
    checker.nodes = checker.nodes[0..2];
    try std.testing.expectError(error.ListSummaryCapacityExceeded, checker.module(source));
    checker = try storage.checker(policy);
    checker.layouts = &.{};
    try std.testing.expectError(error.ListLayoutCapacityExceeded, checker.module(source));
    checker = try storage.checker(policy);
    checker.reference = true;
    var environment = try checker.bind(.{}, fold_op.getOperand(0).?, 1);
    environment = try checker.bind(
        environment,
        fold_op.getOperand(1).?,
        try checker.profile("list(nat)", 0),
    );
    environment = try checker.bind(
        environment,
        fold_op.getOperand(2).?,
        try checker.profile("list(nat)", 1),
    );
    try std.testing.expectError(
        error.ListSummaryMismatch,
        checker.operation(environment, fold_op, 0),
    );
    const actual_step = try checker.direct(.{}, step_op);
    const initial = try checker.profile("list(nat)", 0);
    checker.work = 0; // The first bounded visit refuses independently of operand reads.
    try std.testing.expectError(
        error.ListWorkBudgetExceeded,
        checker.fold(actual_step, initial, 1, 0),
    );
}

fn appendPolicies(ctx: *ir.Context, source: *ir.Operation) !void {
    const program = try signature.programOf(source);
    try std.testing.expectEqualDeep(try Policy.admit(2, 1), try Policy.parse(program));
    const fold_op = try foldOf(source);
    try std.testing.expectEqual(@as(usize, 3), fold_op.getNumOperands());
    try std.testing.expectEqual(@as(usize, 1), fold_op.getNumResults());
    try std.testing.expectEqual(@as(usize, 0), fold_op.getNumRegions());
    for ([_]u64{ 0, 1, 2 }) |bound| for ([_]u64{ 1, 2, 3 }) |capacity| {
        try program.setAttr("list_capacity", try ctx.getI64Attr(@intCast(capacity)));
        try program.setAttr("list_input_bound", try ctx.getI64Attr(@intCast(bound)));
        if (bound > capacity) {
            try std.testing.expectError(error.ListInputBoundExceeded, Policy.parse(program));
            continue;
        }
        var storage: FoldStorage = .{};
        var checker = try storage.checker(try Policy.parse(program));
        try agree(source);
        if (bound == capacity) {
            try std.testing.expectError(error.ListBoundExceeded, checker.module(source));
            const refusal = checker.refusal.?;
            try std.testing.expectEqual(try foldCons(fold_op, false), refusal.producer.?);
            try std.testing.expectEqual(bound + 1, refusal.bound);
            try std.testing.expectEqual(capacity, refusal.capacity);
            var path: [8]Selection = undefined;
            try std.testing.expectEqual(@as(usize, 0), (try checker.path(refusal, &path)).len);
        } else {
            const plan = try checker.module(source);
            try std.testing.expectEqual(bound + 1, plan.summaries[plan.answer].list);
            try std.testing.expectEqualStrings("list(nat)", plan.input.key);
            try std.testing.expectEqualStrings("list(nat)", plan.output.key);
            try std.testing.expectEqual(capacity + 1, plan.input.lanes);
            try std.testing.expectEqual(capacity + 1, plan.output.lanes);
            const carried = try signature.qualified(&plan);
            try std.testing.expectEqual(plan.input.lanes, carried.arguments.lanes);
            try std.testing.expectEqual(plan.output.lanes, carried.value.lanes);
            try std.testing.expectEqual(source, plan.module);
            try std.testing.expectEqualDeep(try Policy.admit(capacity, bound), plan.policy);
        }
    };
}

/// A list policy over checked index arithmetic and `nat_to_real`: from an
/// argument of a list and two naturals `a` and `b`, the program answers the
/// list with `a` consed on, `a + b` and `a - b` at `index(4)`, and `a` as a
/// real.
const Arithmetic = struct {
    const l = "list(nat)";
    const checked = "sum(sum(index(4),index(4)),index(4))";
    const scalars = "product(product(" ++ checked ++ "," ++ checked ++ "),real)";
    const argument = "product(" ++ l ++ ",product(nat,nat))";
    const answer = "product(" ++ l ++ "," ++ scalars ++ ")";

    pub fn fill(_: Arithmetic, w: @import("../fixtures.zig").Writer, input: ?*ir.Value) !*ir.Value {
        const c = @import("../dialect.zig").ChurchDialect;
        const xs = try w.leaf(c.FirstOp, &.{input.?}, l);
        const naturals = try w.leaf(c.SecondOp, &.{input.?}, "product(nat,nat)");
        const a = try w.leaf(c.FirstOp, &.{naturals}, "nat");
        const b = try w.leaf(c.SecondOp, &.{naturals}, "nat");
        const i = try w.leaf(c.IndexOp, &.{a}, "index(4)");
        const j = try w.leaf(c.IndexOp, &.{b}, "index(4)");
        const both = try w.leaf(c.PairOp, &.{
            try w.leaf(c.IndexAddOp, &.{ i, j }, checked),
            try w.leaf(c.IndexSubOp, &.{ i, j }, checked),
        }, "product(" ++ checked ++ "," ++ checked ++ ")");
        const real = try w.leaf(c.NatToRealOp, &.{a}, "real");
        return w.leaf(c.PairOp, &.{
            try w.leaf(c.ListConsOp, &.{ a, xs }, l),
            try w.leaf(c.PairOp, &.{ both, real }, scalars),
        }, answer);
    }
};

/// Programs for the frame and release controls, over an argument of
/// `list(nat)`. A stage above zero is one of the nested bodies.
/// `captures` applies one function to two lists and calls the earlier result
/// after the later. `nested` folds, and each turn folds again through a
/// call and conses a value of the entry block. `step` only holds a step
/// whose turn answers a closure over a list the turn built. `reads` calls
/// a function and conses twice, for a test to rewire one read. `reserved`
/// folds first in a block that binds twenty lists afterwards. `filter` is a
/// fold whose step adds a real of the entry block forty times.
const FrameControl = struct {
    mode: Mode,
    stage: u8 = 0,
    zero: ?*ir.Value = null,
    keep: ?*ir.Value = null,
    list: ?*ir.Value = null,
    cache: ?*ir.Value = null,

    const Mode = enum { captures, nested, step, reads, reserved, filter };
    const l = "list(nat)";
    const maker = "arrow(nat," ++ l ++ ")";
    const turn = "arrow(" ++ l ++ "," ++ l ++ ")";
    const folder = "arrow(nat," ++ turn ++ ")";

    fn result(self: FrameControl) []const u8 {
        return if (self.mode == .captures) "product(" ++ l ++ "," ++ l ++ ")" else l;
    }

    pub fn fill(
        self: FrameControl,
        w: @import("../fixtures.zig").Writer,
        argument: ?*ir.Value,
    ) anyerror!*ir.Value {
        const c = @import("../dialect.zig").ChurchDialect;
        var next = self;
        next.stage = self.stage + 1;
        switch (self.stage) {
            0 => {},
            // Curried stages: the first of a pair answers the second.
            1 => if (self.mode == .captures) {
                next.list = argument;
                return w.nested(c.LamOp, &.{}, maker, &.{"nat"}, .{next});
            } else if (self.mode == .step) {
                const kept = "arrow(" ++ maker ++ "," ++ maker ++ ")";
                return w.nested(c.LamOp, &.{}, kept, &.{maker}, .{next});
            } else return w.nested(c.LamOp, &.{}, turn, &.{l}, .{next}),
            2 => switch (self.mode) {
                .captures => return w.leaf(c.ListConsOp, &.{ argument.?, self.list.? }, l),
                .nested => {
                    const again = try w.nested(c.LamOp, &.{}, folder, &.{"nat"}, .{next});
                    const operands = [_]*ir.Value{ again, argument.?, self.list.? };
                    const folded = try w.leaf(c.ListFoldOp, &operands, l);
                    return w.leaf(c.ListConsOp, &.{ self.zero.?, folded }, l);
                },
                .step => {
                    const none = try w.leaf(c.ListNilOp, &.{}, l);
                    next.list = try w.leaf(c.ListConsOp, &.{ try w.natural(0), none }, l);
                    next.stage = 5;
                    return w.nested(c.LamOp, &.{}, maker, &.{"nat"}, .{next});
                },
                .filter => {
                    var sum = self.cache.?;
                    for (0..40) |_| {
                        sum = try w.leaf(c.RealAddOp, &.{ sum, self.cache.? }, "real");
                    }
                    return argument.?;
                },
                else => return argument.?,
            },
            3 => return w.nested(c.LamOp, &.{}, turn, &.{l}, .{next}),
            4 => return w.leaf(c.AppOp, &.{ self.keep.?, argument.? }, l),
            5 => return w.leaf(c.ListConsOp, &.{ argument.?, self.list.? }, l),
            // The identity, or a cons for `reads`.
            else => return if (self.mode != .reads)
                argument.?
            else
                w.leaf(c.ListConsOp, &.{ self.zero.?, argument.? }, l),
        }
        const xs = argument.?;
        const zero = try w.natural(0);
        const none = try w.leaf(c.ListNilOp, &.{}, l);
        next.zero = zero;
        next.list = xs;
        switch (self.mode) {
            .captures => {
                const made = "arrow(" ++ l ++ "," ++ maker ++ ")";
                const make = try w.nested(c.LamOp, &.{}, made, &.{l}, .{next});
                const first = try w.leaf(c.AppOp, &.{ make, xs }, maker);
                const longer = try w.leaf(c.ListConsOp, &.{ zero, xs }, l);
                const second = try w.leaf(c.AppOp, &.{ make, longer }, maker);
                const late = try w.leaf(c.AppOp, &.{ second, zero }, l);
                const early = try w.leaf(c.AppOp, &.{ first, zero }, l);
                return w.leaf(c.PairOp, &.{ early, late }, self.result());
            },
            .nested, .reserved, .filter => {
                var identity = self;
                identity.stage = 6;
                if (self.mode == .filter) next.cache = try w.rational(c.RealOp, "real", 1, 3);
                next.keep = try w.nested(c.LamOp, &.{}, turn, &.{l}, .{identity});
                const step = try w.nested(c.LamOp, &.{}, folder, &.{"nat"}, .{next});
                const folded = try w.leaf(c.ListFoldOp, &.{ step, none, xs }, l);
                if (self.mode == .reserved) for (0..20) |_| {
                    _ = try w.leaf(c.ListConsOp, &.{ zero, none }, l);
                };
                return folded;
            },
            .step => {
                const outer = "arrow(nat,arrow(" ++ maker ++ "," ++ maker ++ "))";
                _ = try w.nested(c.LamOp, &.{}, outer, &.{"nat"}, .{next});
                return none;
            },
            .reads => {
                next.stage = 6;
                const called = try w.nested(c.LamOp, &.{}, turn, &.{l}, .{next});
                _ = try w.leaf(c.ListConsOp, &.{ zero, xs }, l);
                const answered = try w.leaf(c.AppOp, &.{ called, xs }, l);
                const one = try w.leaf(c.ListConsOp, &.{ zero, answered }, l);
                return w.leaf(c.ListConsOp, &.{ zero, one }, l);
            },
        }
    }
};

const FrameStorage = struct {
    nodes: [2048]Summary = undefined,
    bindings: [8192]Binding = undefined,
    layouts: [32]TypeLayout = undefined,
    limits: Limits = ample,

    const ample: Limits = .{
        .summaries = 2048,
        .bindings = 8192,
        .layouts = 32,
        .values = charted.len,
        .work = 1 << 20,
    };

    fn checker(self: *FrameStorage, source: *ir.Operation) !Checker {
        const policy = try Policy.parse(try signature.programOf(source));
        const room = .{ &self.nodes, &self.bindings, &self.layouts };
        return Checker.init(policy, self.limits, room[0], room[1], room[2], &charted);
    }
};

fn frameSource(ctx: *ir.Context, mode: FrameControl.Mode, bound: u64) !*ir.Operation {
    const control: FrameControl = .{ .mode = mode };
    const source = try @import("../fixtures.zig").buildProgram(
        ctx,
        FrameControl.l,
        control.result(),
        control,
    );
    errdefer source.erase();
    const program = try signature.programOf(source);
    try program.setAttr("list_capacity", try ctx.getI64Attr(@intCast(bound + 3)));
    try program.setAttr("list_input_bound", try ctx.getI64Attr(@intCast(bound)));
    return source;
}

/// The delivered Pitman-Yor filter's shape, written by hand: `stages`
/// stages one after another, not folded, over a seating that starts as the
/// argument and gains a label a stage, then one observation. A stage is the
/// lane counts (a fold over the seating, under a tabulate over the lanes
/// unless `tabulated` is false), the denominator fold, the lane weights, a
/// lookup fold and an append fold over the cache, and the seating's append
/// fold. `observed` adds the cached observation's one fold, or the first-use
/// labels' fold inside a fold. Draws and scores, which bind no list, are
/// left out, so a stage here has fewer operations than the lowered one.
const FilterShape = struct {
    stages: usize,
    tabulated: bool = true,
    observed: enum { none, cached, labels } = .none,
    kind: enum { program, count, total, append, without, first, counts, weights } = .program,
    inner: bool = false,
    held: [2]?*ir.Value = .{ null, null },

    const l = "list(nat)";
    const lanes = "tensor(8,real)";

    fn fold(
        self: FilterShape,
        w: @import("../fixtures.zig").Writer,
        kind: @FieldType(FilterShape, "kind"),
        element: []const u8,
        key: []const u8,
        operands: [2]*ir.Value,
        held: ?*ir.Value,
    ) anyerror!*ir.Value {
        const c = @import("../dialect.zig").ChurchDialect;
        var keys: [2][96]u8 = undefined;
        const turn = try std.fmt.bufPrint(&keys[0], "arrow({s},{s})", .{ key, key });
        const step = try std.fmt.bufPrint(&keys[1], "arrow({s},{s})", .{ element, turn });
        var body = self;
        body.kind = kind;
        body.inner = false;
        body.held = .{ held, null };
        const function = try w.nested(c.LamOp, &.{}, step, &.{element}, .{body});
        return w.leaf(c.ListFoldOp, &.{ function, operands[0], operands[1] }, key);
    }

    pub fn fill(
        self: FilterShape,
        w: @import("../fixtures.zig").Writer,
        argument: ?*ir.Value,
    ) anyerror!*ir.Value {
        const c = @import("../dialect.zig").ChurchDialect;
        const given = argument.?;
        switch (self.kind) {
            .program => {},
            .counts => return self.fold(w, .count, "nat", "real", .{
                try w.rational(c.RealOp, "real", 0, 1), self.held[0].?,
            }, null),
            .weights => {
                var weight = try w.leaf(c.TensorIndexOp, &.{ self.held[0].?, given }, "real");
                for (0..6) |_| {
                    weight = try w.leaf(c.RealDivOp, &.{ weight, self.held[1].? }, "real");
                }
                return weight;
            },
            else => if (!self.inner) {
                var body = self;
                body.inner = true;
                body.held[1] = given;
                const key = if (self.kind == .count or self.kind == .total) "real" else l;
                var keys: [32]u8 = undefined;
                const turn = try std.fmt.bufPrint(&keys, "arrow({s},{s})", .{ key, key });
                return w.nested(c.LamOp, &.{}, turn, &.{key}, .{body});
            },
        }
        const one = if (self.kind == .append or self.kind == .first)
            null
        else
            try w.rational(c.RealOp, "real", 1, 1);
        switch (self.kind) {
            // The element is `held[1]`, the accumulator `given`.
            .count, .total => {
                const more = try w.leaf(c.RealAddOp, &.{ given, one.? }, "real");
                if (self.kind == .total) return more;
                const seen = try w.leaf(c.RealLtOp, &.{ given, one.? }, "bool");
                return w.leaf(c.SelectOp, &.{ seen, more, given }, "real");
            },
            .append => return w.leaf(c.ListConsOp, &.{ self.held[1].?, given }, l),
            .without => {
                const kept = try w.leaf(c.ListConsOp, &.{ self.held[1].?, given }, l);
                const same = try w.leaf(c.RealLtOp, &.{ one.?, one.? }, "bool");
                return w.leaf(c.SelectOp, &.{ same, given, kept }, l);
            },
            .first => {
                const none = try w.leaf(c.ListNilOp, &.{}, l);
                const rest = try self.fold(w, .without, "nat", l, .{ none, given }, null);
                return w.leaf(c.ListConsOp, &.{ self.held[1].?, rest }, l);
            },
            else => {},
        }
        var seating = given;
        var cache = given;
        const none = try w.leaf(c.ListNilOp, &.{}, l);
        for (0..self.stages) |_| {
            var body = self;
            body.kind = .counts;
            body.held = .{ seating, null };
            const counts = if (self.tabulated)
                try w.nested(c.TabulateOp, &.{}, lanes, &.{"index(8)"}, .{body})
            else
                try body.fill(w, seating);
            const total = try self.fold(w, .total, "nat", "real", .{ one.?, seating }, null);
            if (self.tabulated) {
                body.kind = .weights;
                body.held = .{ counts, total };
                _ = try w.nested(c.TabulateOp, &.{}, lanes, &.{"index(8)"}, .{body});
            }
            _ = try self.fold(w, .total, "nat", "real", .{ one.?, cache }, null);
            const label = try w.natural(0);
            const entry = try w.leaf(c.ListConsOp, &.{ label, none }, l);
            cache = try self.fold(w, .append, "nat", l, .{ entry, cache }, null);
            seating = try self.fold(w, .append, "nat", l, .{ entry, seating }, null);
        }
        return switch (self.observed) {
            .none => seating,
            .cached => self.fold(w, .append, "nat", l, .{ none, cache }, null),
            .labels => self.fold(w, .first, "nat", l, .{ none, seating }, null),
        };
    }
};

const FilterRoom = struct {
    var nodes: [1 << 18]Summary = undefined;
    var words: [1 << 16]Binding = undefined;
    var layouts: [32]TypeLayout = undefined;
    var values: [1 << 15]Coordinate = undefined;
};
