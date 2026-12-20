const std = @import("std");
const choir = @import("choir");
const accy_choir = @import("accy_choir");
const fusion = @import("fusion/root.zig");
const target = @import("target.zig");
const requirements = @import("requirements.zig");

const dialect_mod = accy_choir.dialect;
const semantics = accy_choir.semantics;
const AccyDialect = dialect_mod.AccyDialect;
const ir = choir.ir;
const passes = choir.passes;
const work = passes.pass.work;

pub const stacking_pass_name = "accy-choir-stack-exports";
pub const stacking_pass_description =
    "Stack the elementwise values each stage and height band of a block exports, so one kernel computes them";

pub fn stackingPass() passes.Pass {
    return .{
        .name = .of(stacking_pass_name),
        .description = stacking_pass_description,
        .run_fn = runStackingPass,
        .work_contract = .{
            .identity = .{ .name = stacking_pass_name, .version = 3 },
            .estimate = stackingWork,
        },
    };
}

const created_operation_bytes = @sizeOf(ir.Operation) + @sizeOf(ir.Value) +
    2 * @sizeOf(ir.OpOperand) + 4 * @sizeOf(ir.NamedAttribute) + 256;

fn stackingWork(input: work.Input) !work.Bounds {
    const counts = try work.Census.inspect(input.operation);
    var scratch: Workspace = .{};
    _ = try input.operation.walk(.{ .order = .pre_order }, &scratch, Workspace.visit);
    const proofs = try requirements.workBounds(input);
    const bytes = try work.add(scratch.bytes, proofs.workspace);
    const created = try work.add(counts.values, counts.values);
    return .{
        .work = .{
            .input_bytes = counts.input_bytes,
            .output_bytes = try work.multiply(created, created_operation_bytes),
            .structural_visits = try work.add(proofs.work.structural_visits, try work.add(
                try work.multiply(4, try work.add(
                    try work.add(counts.operations, counts.operands),
                    try work.add(try work.add(counts.atoms, counts.input_bytes), 1),
                )),
                try work.multiply(target.kernel_input_budget + 1, try work.multiply(
                    counts.values,
                    try work.add(counts.values, counts.operands),
                )),
            )),
            .allocation_capacity = bytes,
        },
        .workspace = bytes,
    };
}

const Workspace = struct {
    bytes: u64 = 0,

    fn visit(self: *Workspace, op: *ir.Operation) !ir.Operation.WalkResult {
        for (op.regions.items) |*region| {
            var blocks = region.getBlocks();
            while (blocks.next()) |block| self.bytes = try work.add(self.bytes, try blockBytes(block));
        }
        return .advance;
    }

    fn blockBytes(block: *ir.Block) !u64 {
        var operations: u64 = 0;
        var values: u64 = block.arguments.items.len;
        var operands: u64 = 0;
        var types: u64 = 0;
        var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
        while (current) |op| : (current = op.next_op) {
            operations = try work.add(operations, 1);
            values = try work.add(values, op.getNumResults());
            operands = try work.add(operands, op.getNumOperands());
            if (eligibleShape(op)) |shape| {
                types = try work.add(types, try work.add(
                    try work.multiply(shape.rank(), @sizeOf(i64)),
                    @alignOf(i64) - 1,
                ));
            }
        }
        const facts = try work.hashMapGrowth(*ir.Operation, Facts, operations);
        const members = try work.multiply(values, try work.arrayListGrowth(*ir.Value, 1));
        const groups = try work.arrayListGrowth(Group, values);
        const reads = try work.add(
            try work.hashMapGrowth(*ir.Value, void, try work.multiply(3, values)),
            try work.arrayListGrowth(*ir.Value, try work.add(operands, 1)),
        );
        return work.add(try work.add(facts, members), try work.add(
            try work.add(groups, types),
            reads,
        ));
    }
};

fn runStackingPass(pass_ctx: *passes.PassContext) passes.PassResult {
    const stacked = stackExports(pass_ctx.allocator, pass_ctx.ir_ctx, pass_ctx.op) catch |err|
        return pass_ctx.fail(err, null, "stacking the values each stage and band exports");
    if (stacked == 0) {
        pass_ctx.preserveAllAnalyses();
    } else {
        pass_ctx.markModified();
    }
    return .success;
}

const band_height: u64 = target.kernel_recompute_depth - 1;

const Key = struct {
    stage: u64,
    band: u64,

    fn eql(self: Key, other: Key) bool {
        return self.stage == other.stage and self.band == other.band;
    }

    fn after(self: Key, other: Key) bool {
        if (self.stage != other.stage) return self.stage > other.stage;
        return self.band > other.band;
    }
};

const Facts = struct {
    position: u64,
    stage: u64,
    height: u64,
    computed: bool,
    domain: ?semantics.Type,

    fn key(self: Facts) Key {
        return .{ .stage = self.stage, .band = self.height / band_height };
    }
};

const Group = struct {
    key: Key,
    domain: []const i64,
    members: std.ArrayListUnmanaged(*ir.Value) = .empty,
};

pub fn stackExports(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    root: *ir.Operation,
) !usize {
    var proofs = try requirements.Analysis.init(allocator, root);
    defer proofs.deinit();
    var stacked: usize = 0;
    try stackRegions(allocator, ctx, root, &stacked, &proofs);
    return stacked;
}

fn stackRegions(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    op: *ir.Operation,
    stacked: *usize,
    proofs: *const requirements.Analysis,
) anyerror!void {
    for (op.regions.items) |*region| {
        var blocks = region.getBlocks();
        while (blocks.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |nested| {
                const next = nested.next_op;
                if (nested.regions.items.len > 0 and !fusion.regionsAreOpaque(nested)) {
                    try stackRegions(allocator, ctx, nested, stacked, proofs);
                }
                current = next;
            }
            try stackBlock(allocator, ctx, block, stacked, proofs);
        }
    }
}

fn eligibleShape(op: *ir.Operation) ?dialect_mod.TensorTypeView {
    if (!fusion.isFusableElementwiseOp(op)) return null;
    const result = op.getResult(0) orelse return null;
    const shape = dialect_mod.tensorTypeView(result.type) catch return null;
    if (shape.rank() >= std.math.maxInt(u8)) return null;
    if (!semantics.stackable(shape.dtype)) return null;
    return shape;
}

fn stackable(allocator: std.mem.Allocator, op: *ir.Operation) !?semantics.Type {
    const shape = eligibleShape(op) orelse return null;
    return shape.decode(allocator) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => null,
    };
}

fn ownerOf(use: *ir.OpOperand) *ir.Operation {
    return @ptrCast(@alignCast(use.owner));
}

fn ancestorIn(block: *ir.Block, op: *ir.Operation) ?*ir.Operation {
    var current = op;
    while (true) {
        const parent_block = current.getBlock() orelse return null;
        if (parent_block == block) return current;
        current = parent_block.getParentOperation() orelse return null;
    }
}

fn stackBlock(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    block: *ir.Block,
    stacked: *usize,
    proofs: *const requirements.Analysis,
) !void {
    var facts = std.AutoHashMap(*ir.Operation, Facts).init(allocator);
    defer {
        var entries = facts.valueIterator();
        while (entries.next()) |entry| if (entry.domain) |domain| allocator.free(domain.dims);
        facts.deinit();
    }
    var position: u64 = 0;
    var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
    while (current) |op| : (current = op.next_op) {
        const domain = try stackable(allocator, op);
        errdefer if (domain) |decoded| allocator.free(decoded.dims);
        var stage: u64 = 0;
        var computed = domain != null;
        for (op.getOperandValues()) |operand| {
            const def_any = operand.getDefiningOp() orelse continue;
            const def: *ir.Operation = @ptrCast(@alignCast(def_any));
            const known = facts.get(def) orelse continue;
            computed = computed or known.computed;
            const same = if (domain) |own| blk: {
                const theirs = known.domain orelse break :blk !known.computed;
                break :blk std.mem.eql(i64, own.dims, theirs.dims);
            } else true;
            stage = @max(stage, if (same) known.stage else known.stage + 1);
        }
        var height: u64 = 0;
        if (domain) |own| for (op.getOperandValues()) |operand| {
            const def_any = operand.getDefiningOp() orelse continue;
            const def: *ir.Operation = @ptrCast(@alignCast(def_any));
            const known = facts.get(def) orelse continue;
            if (known.stage != stage) continue;
            const theirs = known.domain orelse continue;
            if (!std.mem.eql(i64, own.dims, theirs.dims)) continue;
            height = @max(height, known.height + 1);
        };
        try facts.put(op, .{
            .position = position,
            .stage = stage,
            .height = height,
            .computed = computed,
            .domain = domain,
        });
        position += 1;
    }

    var closure = ReadClosure{
        .allocator = allocator,
        .visited = std.AutoHashMap(*ir.Value, void).init(allocator),
    };
    defer closure.visited.deinit();
    defer closure.pending.deinit(allocator);
    var groups: std.ArrayListUnmanaged(Group) = .empty;
    defer {
        for (groups.items) |*group| group.members.deinit(allocator);
        groups.deinit(allocator);
    }
    current = @ptrCast(@alignCast(block.operations.head));
    while (current) |op| {
        const next = op.next_op;
        var index: usize = 0;
        while (index < groups.items.len) {
            if (try exportsTo(&facts, block, &groups.items[index], op)) {
                var group = groups.swapRemove(index);
                defer group.members.deinit(allocator);
                stacked.* += try close(&closure, ctx, block, &facts, proofs, group, op);
                continue;
            }
            index += 1;
        }
        if (try exportOf(&facts, block, op, proofs)) |domain| {
            const own = facts.get(op).?;
            const result = op.getResult(0).?;
            const found = for (groups.items) |*group| {
                if (group.key.eql(own.key()) and std.mem.eql(i64, group.domain, domain.dims))
                    break group;
            } else null;
            if (found) |group| {
                try group.members.append(allocator, result);
            } else {
                var group: Group = .{ .key = own.key(), .domain = domain.dims };
                errdefer group.members.deinit(allocator);
                try group.members.append(allocator, result);
                try groups.append(allocator, group);
            }
        }
        current = next;
    }
}

const Use = enum { internal, crossing, boundary };

fn useOf(
    facts: *const std.AutoHashMap(*ir.Operation, Facts),
    block: *ir.Block,
    member: *ir.Operation,
    user: *ir.Operation,
) Use {
    if (user.getBlock() != block) return .boundary;
    const own = facts.get(member) orelse return .boundary;
    const theirs = facts.get(user) orelse return .boundary;
    const domain = own.domain orelse return .boundary;
    const user_domain = theirs.domain orelse return .boundary;
    if (!std.mem.eql(i64, domain.dims, user_domain.dims)) return .boundary;
    return if (theirs.key().after(own.key())) .crossing else .internal;
}

fn exportOf(
    facts: *const std.AutoHashMap(*ir.Operation, Facts),
    block: *ir.Block,
    op: *ir.Operation,
    proofs: *const requirements.Analysis,
) !?semantics.Type {
    const domain = (facts.get(op) orelse return null).domain orelse return null;
    const result = op.getResult(0) orelse return null;
    if (proofs.isInterior(result)) return null;
    var crossing = false;
    var uses = result.useIterator();
    while (uses.next()) |use| switch (useOf(facts, block, op, ownerOf(use))) {
        .internal => {},
        .crossing => crossing = true,
        .boundary => return null,
    };
    return if (crossing) domain else null;
}

fn exportsTo(
    facts: *const std.AutoHashMap(*ir.Operation, Facts),
    block: *ir.Block,
    group: *const Group,
    op: *ir.Operation,
) !bool {
    for (group.members.items) |member| {
        const producer: *ir.Operation = @ptrCast(@alignCast(member.getDefiningOp().?));
        var uses = member.useIterator();
        while (uses.next()) |use| {
            const user = ownerOf(use);
            if (ancestorIn(block, user) != op) continue;
            if (useOf(facts, block, producer, user) == .crossing) return true;
        }
    }
    return false;
}

const ReadClosure = struct {
    allocator: std.mem.Allocator,
    visited: std.AutoHashMap(*ir.Value, void),
    pending: std.ArrayListUnmanaged(*ir.Value) = .empty,
    leaves: [target.kernel_input_budget]*ir.Value = undefined,
    count: usize = 0,

    fn collect(
        self: *ReadClosure,
        facts: *const std.AutoHashMap(*ir.Operation, Facts),
        group: Group,
        member: *ir.Value,
    ) !bool {
        self.visited.clearRetainingCapacity();
        self.pending.clearRetainingCapacity();
        self.count = 0;
        try self.pending.append(self.allocator, member);
        while (self.pending.pop()) |value| {
            const entry = try self.visited.getOrPut(value);
            if (entry.found_existing) continue;
            if (fusion.reads.definingOp(value)) |def| {
                if (fusion.reads.constantOpIsSplat(def)) continue;
                if (fusion.reads.readSource(value) != value) {
                    if (!self.add(fusion.reads.readSource(value))) return false;
                    continue;
                }
                if (std.mem.eql(u8, def.name.name, AccyDialect.BroadcastInDimOp.operation_name)) {
                    const source = def.getOperand(0) orelse return error.InvalidArtifact;
                    if (fusion.reads.definingOp(source)) |source_op| {
                        if (fusion.reads.constantOpIsSplat(source_op)) continue;
                    }
                    if (!self.add(fusion.reads.readSource(source))) return false;
                    continue;
                }
                if (facts.get(def)) |known| {
                    if (known.key().eql(group.key)) {
                        if (known.domain) |domain| {
                            if (std.mem.eql(i64, domain.dims, group.domain)) {
                                try self.pending.appendSlice(self.allocator, def.getOperandValues());
                                continue;
                            }
                        }
                    }
                }
            }
            if (!self.add(value)) return false;
        }
        return true;
    }

    fn add(self: *ReadClosure, value: *ir.Value) bool {
        for (self.leaves[0..self.count]) |leaf| if (leaf == value) return true;
        if (self.count == self.leaves.len) return false;
        self.leaves[self.count] = value;
        self.count += 1;
        return true;
    }
};

fn close(
    closure: *ReadClosure,
    ctx: *ir.Context,
    block: *ir.Block,
    facts: *const std.AutoHashMap(*ir.Operation, Facts),
    proofs: *const requirements.Analysis,
    group: Group,
    before: *ir.Operation,
) !usize {
    var members: [target.kernel_input_budget]*ir.Value = undefined;
    var count: usize = 0;
    var inputs = ReadClosure{
        .allocator = closure.allocator,
        .visited = undefined,
    };
    var stacked: usize = 0;
    for (group.members.items) |member| {
        if (!try closure.collect(facts, group, member)) continue;
        const previous = inputs.count;
        var fits = count < members.len;
        for (closure.leaves[0..closure.count]) |leaf| fits = inputs.add(leaf) and fits;
        if (!fits) {
            inputs.count = previous;
            if (try publish(ctx, block, facts, proofs, .{
                .key = group.key,
                .domain = group.domain,
                .members = .fromOwnedSlice(members[0..count]),
            }, before)) stacked += 1;
            inputs.count = 0;
            for (closure.leaves[0..closure.count]) |leaf| std.debug.assert(inputs.add(leaf));
            count = 0;
        }
        members[count] = member;
        count += 1;
    }
    if (try publish(ctx, block, facts, proofs, .{
        .key = group.key,
        .domain = group.domain,
        .members = .fromOwnedSlice(members[0..count]),
    }, before)) stacked += 1;
    return stacked;
}

fn publish(
    ctx: *ir.Context,
    block: *ir.Block,
    facts: *const std.AutoHashMap(*ir.Operation, Facts),
    proofs: *const requirements.Analysis,
    group: Group,
    before: *ir.Operation,
) !bool {
    const members = group.members.items;
    if (members.len < 2) return false;
    const loc = ir.Location.getUnknown();
    const rows = std.math.cast(i64, members.len) orelse return error.DimensionOverflow;
    var dims_buffer: [std.math.maxInt(u8) + 1]i64 = undefined;
    dims_buffer[0] = rows;
    @memcpy(dims_buffer[1..][0..group.domain.len], group.domain);
    const stack_type = try dialect_mod.accyTensorType(ctx, .u64, dims_buffer[0 .. group.domain.len + 1]);
    const stack = try AccyDialect.StackOp.create(ctx, loc, members, stack_type);
    errdefer stack.op.erase();
    const limit = facts.get(before).?.position;
    try block.insertBefore(stack.op, before);
    var anchor = stack.op;
    for (members, 0..) |member, row| {
        const unstack = try AccyDialect.UnstackOp.create(ctx, loc, stack.getResult(), @intCast(row), member.type);
        try insertAfter(block, unstack.op, anchor);
        anchor = unstack.op;
        var uses = member.useIterator();
        while (uses.next()) |use| {
            const user = ownerOf(use);
            if (user == stack.op) continue;
            if (!moves(block, facts, user, limit)) continue;
            if (splits(block, facts, proofs, member, user, limit)) continue;
            use.setValue(unstack.getResult());
        }
    }
    return true;
}

fn moves(
    block: *ir.Block,
    facts: *const std.AutoHashMap(*ir.Operation, Facts),
    user: *ir.Operation,
    limit: u64,
) bool {
    const top = ancestorIn(block, user) orelse return false;
    return (facts.get(top) orelse return false).position >= limit;
}

fn splits(
    block: *ir.Block,
    facts: *const std.AutoHashMap(*ir.Operation, Facts),
    proofs: *const requirements.Analysis,
    member: *ir.Value,
    user: *ir.Operation,
    limit: u64,
) bool {
    for (proofs.recipes.items) |recipe| {
        if (!recipe.holds(user)) continue;
        var uses = member.useIterator();
        while (uses.next()) |use| {
            const other = ownerOf(use);
            if (recipe.holds(other) and !moves(block, facts, other, limit)) return true;
        }
    }
    return false;
}

fn insertAfter(block: *ir.Block, op: *ir.Operation, after: *ir.Operation) !void {
    if (after.next_op) |next| return block.insertBefore(op, next);
    return block.addOperation(op);
}
