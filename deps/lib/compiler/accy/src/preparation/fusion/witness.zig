const std = @import("std");
const choir = @import("choir");
const requirements = @import("../requirements.zig");
const ir = choir.ir;
const work = choir.passes.pass.work;

pub const Values = std.AutoHashMap(*ir.Value, void);

const Pending = union(enum) { operation: *ir.Operation, value: *ir.Value };

pub const Scratch = struct {
    seen: std.AutoHashMap(*ir.Operation, void),
    pending: std.ArrayListUnmanaged(Pending) = .empty,

    pub fn init(allocator: std.mem.Allocator) Scratch {
        return .{ .seen = .init(allocator) };
    }

    pub fn deinit(self: *Scratch, allocator: std.mem.Allocator) void {
        self.seen.deinit();
        self.pending.deinit(allocator);
        self.* = undefined;
    }
};

pub fn collect(
    allocator: std.mem.Allocator,
    proofs: ?*const requirements.Analysis,
    ops: []const *ir.Operation,
    oracle: anytype,
    include_regions: bool,
    required: *Values,
    scratch: ?*Scratch,
) !void {
    required.clearRetainingCapacity();
    var local = Scratch.init(allocator);
    defer local.deinit(allocator);
    const workspace = scratch orelse &local;
    const seen = &workspace.seen;
    const pending = &workspace.pending;
    seen.clearRetainingCapacity();
    pending.clearRetainingCapacity();
    const analysis = proofs orelse return;
    for (ops) |op| try pending.append(allocator, .{ .operation = op });
    while (pending.pop()) |next| {
        const op = switch (next) {
            .operation => |op| op,
            .value => |value| op: {
                if (!required.contains(value) and oracle.slot(value) != null) continue;
                const defining = value.getDefiningOp() orelse continue;
                break :op @as(*ir.Operation, @ptrCast(@alignCast(defining)));
            },
        };
        const visited = try seen.getOrPut(op);
        if (visited.found_existing) continue;
        if (analysis.proofFor(op)) |recipe| {
            for (recipe.interior) |value| {
                const member = try required.getOrPut(value);
                if (!member.found_existing) try pending.append(allocator, .{ .value = value });
            }
        }
        for (op.getOperandValues()) |operand| try pending.append(allocator, .{ .value = operand });
        if (include_regions) for (op.regions.items) |*region| {
            var blocks = region.getBlocks();
            while (blocks.next()) |block| {
                var operations = block.getOperations();
                while (operations.next()) |child| try pending.append(allocator, .{ .operation = child });
            }
        };
    }
}

pub fn storageBound(source: work.Census) !u64 {
    const maps = try work.add(
        try work.hashMapGrowth(*ir.Value, void, source.values),
        try work.hashMapGrowth(*ir.Operation, void, source.operations),
    );
    const pending = try work.add(try work.add(source.operations, source.operands), source.values);
    return work.add(maps, try work.arrayListGrowth(Pending, pending));
}

fn checkImplicitScope(
    allocator: std.mem.Allocator,
    analysis: *const requirements.Analysis,
    root: *ir.Operation,
    slots: *const Values,
    included: *ir.Value,
    excluded: *ir.Value,
) !void {
    const Oracle = struct {
        slots: *const Values,
        pub fn slot(self: @This(), value: *ir.Value) ?u64 {
            return if (self.slots.contains(value)) @intFromPtr(value) else null;
        }
    };
    var required = Values.init(allocator);
    defer required.deinit();
    try collect(allocator, analysis, &.{root}, Oracle{ .slots = slots }, false, &required, null);
    try std.testing.expect(required.contains(included));
    try std.testing.expect(!required.contains(excluded));
}
