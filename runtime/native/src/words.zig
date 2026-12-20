const std = @import("std");
const choir = @import("choir");
const signature = @import("signature.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const MemrefDialect = choir.dialects.MemrefDialect;

pub const Error = signature.Error || error{OutOfMemory};

pub const View = struct {
    buffer: *ir.Value,
    offset: *ir.Value,
    /// Can a closure retain this view by offset? The words must outlive every
    /// closure created during the call and remain unchanged after capture. The
    /// argument buffer and the closure heap provide this guarantee.
    lasting: bool = false,
};

pub const Words = struct {
    emission: ?*@import("emission.zig").Emission = null,
    ctx: *ir.Context,
    natural: ir.Type,
    index: ir.Type,

    pub fn place(target: *ir.Block, op: *ir.Operation) Error!*ir.Value {
        target.addOperation(op) catch return Error.OutOfMemory;
        return op.getResult(0) orelse Error.MalformedModule;
    }

    pub fn put(self: Words, target: *ir.Block, op: *ir.Operation) Error!*ir.Value {
        if (self.emission) |emission| return emission.place(target, op);
        return place(target, op);
    }

    pub fn constant(self: Words, target: *ir.Block, kind: ir.Type, value: u64) Error!*ir.Value {
        const word = std.math.cast(i64, value) orelse return Error.ShapeOverflow;
        return self.put(target, (ArithDialect.ConstantOp.createInt(
            self.ctx,
            ir.Location.getUnknown(),
            kind,
            word,
        ) catch return Error.OutOfMemory).op);
    }

    pub fn sum(self: Words, target: *ir.Block, left: *ir.Value, right: *ir.Value) Error!*ir.Value {
        std.debug.assert(left.type.eql(right.type));
        return self.put(target, (ArithDialect.AddOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            left,
            right,
        ) catch return Error.OutOfMemory).op);
    }

    pub fn load(self: Words, target: *ir.Block, from: View) Error!*ir.Value {
        return self.put(target, (MemrefDialect.LoadOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            from.buffer,
            from.offset,
            self.natural,
        ) catch return Error.OutOfMemory).op);
    }

    pub fn store(self: Words, target: *ir.Block, word: *ir.Value, to: View) Error!void {
        std.debug.assert(word.type.eql(self.natural));
        const stored = MemrefDialect.StoreOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            word,
            to.buffer,
            to.offset,
        ) catch return Error.OutOfMemory;
        target.addOperation(stored.op) catch return Error.OutOfMemory;
    }

    pub fn past(self: Words, target: *ir.Block, base: View, words: u64) Error!View {
        if (words == 0) return base;
        const distance = try self.constant(target, self.index, words);
        return .{ .buffer = base.buffer, .offset = try self.sum(target, base.offset, distance) };
    }
};
