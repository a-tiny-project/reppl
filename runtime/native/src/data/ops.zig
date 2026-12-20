const std = @import("std");
const choir = @import("choir");
const church = @import("../root.zig");
const Words = church.words.Words;
const View = church.words.View;

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const ScfDialect = choir.dialects.ScfDialect;

pub const Error = church.words.Error;

pub const Ops = struct {
    words: Words,
    block: *ir.Block,

    pub fn in(self: Ops, block: *ir.Block) Ops {
        return .{ .words = self.words, .block = block };
    }

    fn place(self: Ops, created: anytype) Error!*ir.Value {
        const made = created catch return Error.OutOfMemory;
        return self.words.put(self.block, made.op);
    }

    fn loc() ir.Location {
        return ir.Location.getUnknown();
    }

    pub fn nat(self: Ops, value: u64) Error!*ir.Value {
        const n = self.words.natural;
        return self.place(ArithDialect.ConstantOp.createInt(
            self.words.ctx,
            loc(),
            n,
            @bitCast(value),
        ));
    }

    pub fn flag(self: Ops, value: bool) Error!*ir.Value {
        return self.place(ArithDialect.ConstantOp.createBool(self.words.ctx, loc(), value));
    }

    pub fn op(self: Ops, comptime Op: type, left: *ir.Value, right: *ir.Value) Error!*ir.Value {
        return self.place(Op.create(self.words.ctx, loc(), left, right));
    }

    pub fn plus(self: Ops, value: *ir.Value, by: u64) Error!*ir.Value {
        return self.op(ArithDialect.AddOp, value, try self.nat(by));
    }

    pub fn minus(self: Ops, value: *ir.Value, by: u64) Error!*ir.Value {
        return self.op(ArithDialect.SubOp, value, try self.nat(by));
    }

    pub fn cmp(self: Ops, predicate: anytype, left: *ir.Value, right: *ir.Value) Error!*ir.Value {
        return self.place(ArithDialect.CmpOp.create(self.words.ctx, loc(), predicate, left, right));
    }

    pub fn is(self: Ops, value: *ir.Value, constant: u64) Error!*ir.Value {
        return self.cmp(.eq, value, try self.nat(constant));
    }

    pub fn pick(self: Ops, test_value: *ir.Value, yes: *ir.Value, no: *ir.Value) Error!*ir.Value {
        return self.place(ArithDialect.SelectOp.create(self.words.ctx, loc(), test_value, yes, no));
    }

    pub fn load(self: Ops, from: View) Error!*ir.Value {
        return self.words.load(self.block, from);
    }

    pub fn store(self: Ops, word: *ir.Value, to: View) Error!void {
        return self.words.store(self.block, word, to);
    }

    pub fn past(self: Ops, base: View, distance: u64) Error!View {
        return self.words.past(self.block, base, distance);
    }

    pub fn at(self: Ops, region: View, index: *ir.Value) Error!View {
        std.debug.assert(index.type.eql(self.words.natural));
        const cast = try self.place(ArithDialect.CastOp.create(
            self.words.ctx,
            loc(),
            index,
            self.words.index,
        ));
        return .{
            .buffer = region.buffer,
            .offset = try self.words.sum(self.block, region.offset, cast),
        };
    }

    pub fn branch(
        self: Ops,
        test_value: *ir.Value,
        results: []const ir.Type,
    ) Error!ScfDialect.IfOp {
        const made = ScfDialect.IfOp.create(self.words.ctx, loc(), test_value, results) catch
            return Error.OutOfMemory;
        self.block.addOperation(made.op) catch return Error.OutOfMemory;
        return made;
    }

    pub fn loop(
        self: Ops,
        values: []const *ir.Value,
        types: []const ir.Type,
    ) Error!ScfDialect.WhileOp {
        const made = ScfDialect.WhileOp.create(self.words.ctx, loc(), values, types) catch
            return Error.OutOfMemory;
        self.block.addOperation(made.op) catch return Error.OutOfMemory;
        return made;
    }

    pub fn yield(self: Ops, values: []const *ir.Value) Error!void {
        const made = ScfDialect.YieldOp.create(
            self.words.ctx,
            loc(),
            values,
        ) catch return Error.OutOfMemory;
        self.block.addOperation(made.op) catch return Error.OutOfMemory;
    }

    pub fn condition(self: Ops, test_value: *ir.Value, values: []const *ir.Value) Error!void {
        const made = ScfDialect.ConditionOp.create(self.words.ctx, loc(), test_value, values) catch
            return Error.OutOfMemory;
        self.block.addOperation(made.op) catch return Error.OutOfMemory;
    }
};

pub const Chain = struct {
    ops: Ops,
    depth: usize = 0,

    pub fn open(self: *Chain, test_value: *ir.Value, results: []const ir.Type) Error!Ops {
        std.debug.assert(results.len <= 2);
        const made = try self.ops.branch(test_value, results);
        self.depth += 1;
        self.ops = self.ops.in(made.getElseBlock() orelse return Error.MalformedModule);
        return self.ops.in(made.getThenBlock());
    }

    pub fn close(self: *Chain, last: []const *ir.Value) Error![2]*ir.Value {
        std.debug.assert(last.len <= 2);
        var values: [2]*ir.Value = undefined;
        @memcpy(values[0..last.len], last);
        if (self.depth == 0) return values;
        try self.ops.yield(last);
        var index = self.depth - 1;
        var block = self.ops.block;
        while (true) : (index -= 1) {
            const branch = block.getParentOperation() orelse return Error.MalformedModule;
            for (values[0..last.len], 0..) |*value, at| {
                value.* = branch.getResult(at) orelse return Error.MalformedModule;
            }
            if (index == 0) return values;
            block = branch.getBlock() orelse return Error.MalformedModule;
            try self.ops.in(block).yield(values[0..last.len]);
        }
    }
};
