const std = @import("std");
const choir = @import("choir");

const internal_layout = @import("internal_layout.zig");
const signature = @import("signature.zig");
const weight_owner = @import("weight.zig");
const dialect = @import("dialect.zig");
const fixtures = @import("fixtures.zig");

const ir = choir.ir;
const linear_depth: usize = 64;
const linear_budget: usize = 2048;

pub const Error = signature.Error || error{OutOfMemory};

const yield_name = "church.yield";

fn pure(name: []const u8) bool {
    return switch (weight_owner.parseMnemonic(name) orelse return false) {
        .unit, .bool, .nat, .atom, .real, .nnreal, .positive, .interval => true,
        .pair, .first, .second, .inl, .inr, .ret => true,
        .index_eq, .atom_eq, .index, .tensor, .tabulate, .tensor_index, .real_neg => true,
        .index_add,
        .index_sub,
        .value_case,
        .lam,
        .app,
        .select,
        .real_widen,
        .real_classify,
        .real_exp,
        .real_log,
        .real_lgamma,
        .real_log1p,
        .real_sin,
        .real_cos,
        .real_normal_cdf,
        .real_log_normal_cdf,
        .real_tanh,
        .real_logistic,
        .real_sqrt,
        .real_pi,
        .nat_to_real,
        .nat_floor,
        .to_nnreal,
        .nat_add,
        .nat_sub,
        .nat_mul,
        .nat_div,
        .nat_mod,
        .nat_lt,
        .real_add,
        .real_mul,
        .real_sub,
        .real_div,
        .real_lt,
        .reduce_sum,
        .reduce_max,
        .reduce_min,
        .reduce_prod,
        .dot_general,
        .scatter_add,
        .uniform,
        .categorical,
        .require_positive_total,
        .case,
        .vmap,
        .state_loop,
        .data_roll,
        .data_unroll,
        .data_fold,
        .data_chain,
        .positions,
        .shape_chain,
        .fail,
        .yield,
        => false,
    };
}

fn isMap(op: *const ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, "church.tabulate") or
        std.mem.eql(u8, op.name.name, "church.vmap");
}

pub fn run(allocator: std.mem.Allocator, block: *ir.Block) Error!usize {
    var walk = signature.Walk.init(block);
    var moved: usize = 0;
    while (try walk.next()) |step| {
        switch (step) {
            .visit => {},
            .leave => |left| if (left.owner) |owner| {
                if (isMap(owner)) moved += try hoistBody(allocator, owner, left.block);
            },
        }
    }
    return moved;
}

pub const ProjectionScope = union(enum) {
    hybrid,
    captures: signature.Mode,
};

fn narrowCapture(owner: *ir.Operation, operand: *ir.Value, projection: *ir.Operation, mode: signature.Mode) Error!bool {
    var users = operand.useIterator();
    while (users.next()) |use| {
        const other: *ir.Operation = @ptrCast(@alignCast(use.owner));
        if (other != projection and owner.isProperAncestor(other)) return false;
    }
    const result = projection.getResult(0) orelse return Error.MalformedModule;
    const part = try internal_layout.layoutIn(owner.allocator, try signature.keyOf(result), mode);
    defer part.deinit(owner.allocator);
    return part.bearing() or part.lanes <= 1;
}

pub fn projections(body: *ir.Block, scope: ProjectionScope) Error!void {
    var walk = signature.Walk.init(body);
    while (try walk.next()) |step| switch (step) {
        .visit => {},
        .leave => |left| {
            const owner = left.owner orelse continue;
            const om = weight_owner.parseMnemonic(owner.name.name) orelse continue;
            switch (om) {
                .lam => {},
                .tabulate, .vmap, .value_case, .case => if (scope != .hybrid) continue,
                else => continue,
            }
            var ops = left.block.getOperations();
            while (ops.next()) |op| {
                const m = weight_owner.parseMnemonic(op.name.name) orelse continue;
                if (m != .first and m != .second) continue;
                const operand = op.getOperand(0) orelse continue;
                if (!try outside(operand, null, left.block)) continue;
                if (scope == .captures and !try narrowCapture(owner, operand, op, scope.captures)) continue;
                op.moveBefore(owner) catch return Error.OutOfMemory;
            }
        },
    };
}

fn hoistBody(allocator: std.mem.Allocator, map: *ir.Operation, body: *ir.Block) Error!usize {
    var operations = body.getOperations();
    var moved: usize = 0;
    while (operations.next()) |op| {
        if (!try invariant(allocator, op, body)) continue;
        op.moveBefore(map) catch return Error.OutOfMemory;
        moved += 1;
    }
    return moved;
}

fn linearCaptured(allocator: std.mem.Allocator, value: *ir.Value, remaining: *usize, depth: usize) Error!bool {
    std.debug.assert(remaining.* <= linear_budget);
    if (remaining.* == 0 or depth == linear_depth) return false;
    remaining.* -= 1;
    const key = try signature.keyOf(value);
    if (try resident(allocator, key)) return true;
    const layout = try signature.layoutOf(allocator, key);
    defer layout.deinit(allocator);
    const weighted = for (layout.nodes[0..layout.len]) |node| {
        if (node.tag == .real and (node.numeric == .positive or node.numeric == .nnreal)) break true;
    } else false;
    if (!weighted) return true;
    const owner: *ir.Operation = switch (value.kind) {
        .block_argument => |info| {
            const block: *ir.Block = @ptrCast(@alignCast(info.owner));
            const parent = block.getParentOperation() orelse return false;
            return std.mem.eql(u8, parent.name.name, "church.program");
        },
        .op_result => |info| @ptrCast(@alignCast(info.owner)),
    };
    const name = owner.name.name;
    if (try signature.numericLiteralValid(allocator, owner)) |valid| return valid;
    for ([_][]const u8{ "church.tensor_index", "church.to_nnreal" }) |linear| if (std.mem.eql(u8, name, linear)) return true;
    const copied = for ([_][]const u8{
        "church.pair", "church.first",  "church.second", "church.inl", "church.inr",
        "church.ret",  "church.select",
    }) |copy| {
        if (std.mem.eql(u8, name, copy)) break true;
    } else false;
    if (!copied) return false;
    for (0..owner.getNumOperands()) |index| {
        const operand = owner.getOperand(index) orelse return Error.MalformedModule;
        if (!try linearCaptured(allocator, operand, remaining, depth + 1)) return false;
    }
    return true;
}

fn resident(allocator: std.mem.Allocator, key: []const u8) Error!bool {
    const layout = try signature.layoutOf(allocator, key);
    defer layout.deinit(allocator);
    return layout.bearing();
}

fn linearOperands(allocator: std.mem.Allocator, op: *ir.Operation, remaining: *usize) Error!bool {
    for (0..op.getNumOperands()) |index| {
        const operand = op.getOperand(index) orelse return Error.MalformedModule;
        if (!try linearCaptured(allocator, operand, remaining, 0)) return false;
    }
    return true;
}

fn materializes(allocator: std.mem.Allocator, op: *ir.Operation) Error!bool {
    if (isMap(op)) return true;
    for ([_][]const u8{ "church.pair", "church.inl", "church.inr" }) |name| {
        if (std.mem.eql(u8, op.name.name, name)) {
            const result = op.getResult(0) orelse return Error.MalformedModule;
            return resident(allocator, try signature.keyOf(result));
        }
    }
    return false;
}

fn latching(name: []const u8) bool {
    return switch (weight_owner.parseMnemonic(name) orelse return false) {
        .reduce_sum, .reduce_prod, .reduce_max, .reduce_min => true,
        else => false,
    };
}

fn latchesAsItsChildren(allocator: std.mem.Allocator, op: *ir.Operation, body: *ir.Block) Error!bool {
    if (!try reads(op, op, body)) return false;
    const map = body.getParentOperation() orelse return Error.MalformedModule;
    const result = map.getResult(0) orelse return Error.MalformedModule;
    const tensor = try signature.tensorOf(allocator, try signature.keyOf(result)) orelse return Error.MalformedModule;
    defer tensor.shape.deinit(allocator);
    if (tensor.shape.entries() == 0) return false;
    if (result.hasOneUse()) {
        const reader: *ir.Operation = @ptrCast(@alignCast(result.first_use.?.owner));
        if (std.mem.eql(u8, reader.name.name, "church.categorical")) return false;
    }
    var operations = body.getOperations();
    while (operations.next()) |before| {
        if (before == op) return true;
        if (!try quiet(allocator, before)) return false;
    }
    return Error.MalformedModule;
}

fn quiet(allocator: std.mem.Allocator, op: *ir.Operation) Error!bool {
    if (!pure(op.name.name)) return false;
    if (try signature.numericLiteralValid(allocator, op)) |valid| if (!valid) return false;
    var walk = signature.Walk.under(op);
    while (try walk.next()) |step| {
        const inner = switch (step) {
            .visit => |inner| inner,
            .leave => continue,
        };
        if (try signature.numericLiteralValid(allocator, inner)) |valid| if (!valid) return false;
        if (!pure(inner.name.name) and !std.mem.eql(u8, inner.name.name, yield_name)) return false;
    }
    return true;
}

fn invariant(allocator: std.mem.Allocator, op: *ir.Operation, body: *ir.Block) Error!bool {
    if (latching(op.name.name)) return latchesAsItsChildren(allocator, op, body);
    if (!pure(op.name.name)) return false;
    const stores = try materializes(allocator, op);
    var remaining: usize = linear_budget;
    if (stores and !try linearOperands(allocator, op, &remaining)) return false;
    if (try signature.numericLiteralValid(allocator, op)) |valid| if (!valid) return false;
    if (!try reads(op, op, body)) return false;
    var walk = signature.Walk.under(op);
    while (try walk.next()) |step| {
        const inner = switch (step) {
            .visit => |inner| inner,
            .leave => continue,
        };
        const name = inner.name.name;
        if (try signature.numericLiteralValid(allocator, inner)) |valid| if (!valid) return false;
        if (!pure(name) and !std.mem.eql(u8, name, yield_name)) return false;
        if (stores and !try linearOperands(allocator, inner, &remaining)) return false;
        if (!try reads(inner, op, body)) return false;
    }
    return true;
}

fn reads(reader: *ir.Operation, moving: *ir.Operation, body: *ir.Block) Error!bool {
    for (0..reader.getNumOperands()) |index| {
        const value = reader.getOperand(index) orelse return Error.MalformedModule;
        if (!try outside(value, moving, body)) return false;
    }
    return true;
}

pub fn outside(value: *ir.Value, moving: ?*ir.Operation, body: *ir.Block) Error!bool {
    var block: ?*ir.Block = switch (value.kind) {
        .op_result => |info| (@as(*ir.Operation, @ptrCast(@alignCast(info.owner)))).parent_block,
        .block_argument => |info| @ptrCast(@alignCast(info.owner)),
    };
    while (block) |current| {
        if (current == body) return false;
        const parent = current.getParentOperation() orelse return true;
        if (moving) |under| {
            if (parent == under) return true;
        }
        block = parent.parent_block;
    }
    return true;
}

const PairedTensor = struct {
    held: *ir.Value,

    pub fn fill(self: PairedTensor, writer: fixtures.Writer, _: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const real = try writer.rational(church.RealOp, "real", 1, 3);
        const key = "product(tensor(2,real),real)";
        const pair = try writer.leaf(church.PairOp, &.{ self.held, real }, key);
        return writer.leaf(church.SecondOp, &.{pair}, "real");
    }
};

const HeldMap = struct {
    pub fn fill(_: HeldMap, writer: fixtures.Writer, _: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const literal = try church.TensorOp.leaf.createLeaf(
            writer.ctx,
            ir.Location.getUnknown(),
            &.{},
            &.{try writer.typ("tensor(2,real)")},
        );
        try literal.op.setAttr("entries", try writer.ctx.getArrayAttr(&.{
            try writer.ctx.getF64Attr(1),
            try writer.ctx.getF64Attr(2),
        }));
        try writer.block.addOperation(literal.op);
        const held = literal.op.getResult(0).?;
        const sides = [_]?[]const u8{"index(2)"};
        const body: PairedTensor = .{ .held = held };
        return writer.nested(church.TabulateOp, &.{}, "tensor(2,real)", &sides, .{body});
    }
};

fn childMeansAfterHoisting(count: u64, shape: fixtures.ChildMean) !struct { moved: usize, inside: usize } {
    const allocator = std.testing.allocator;
    var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
    defer ctx.deinit(allocator);
    try choir.dialects.registerAllDialects(&ctx);
    try dialect.register(&ctx);
    const module = try fixtures.buildChildMeans(&ctx, count, shape);
    defer module.erase();
    try std.testing.expectEqual(@as(usize, 1), try fixtures.sumsInMaps(module));
    const moved = try run(allocator, try signature.programBlock(try signature.programOf(module)));
    return .{ .moved = moved, .inside = try fixtures.sumsInMaps(module) };
}
