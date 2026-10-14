//! Core operations on 64-bit words, the one owner of how `church` code builds
//! them: a typed integer constant, an index sum, and a word loaded from or
//! stored to a buffer. Every function writes into a block the caller names
//! and allocates no memory of its own.
//!
//! A word moves as a word, so a real keeps its bits. Nothing here checks an
//! offset against a buffer: the caller owes offsets inside what it reserved.

const std = @import("std");
const choir = @import("choir");
const signature = @import("signature.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const MemrefDialect = choir.dialects.MemrefDialect;

pub const Error = signature.Error || error{OutOfMemory};

/// Words of `buffer` from word `offset` on. Building one reads nothing.
pub const View = struct { buffer: *ir.Value, offset: *ir.Value };

pub const Words = struct {
    ctx: *ir.Context,
    natural: ir.Type,
    index: ir.Type,

    /// Add `op` to `target` and answer its one result.
    pub fn place(target: *ir.Block, op: *ir.Operation) Error!*ir.Value {
        target.addOperation(op) catch return Error.OutOfMemory;
        return op.getResult(0) orelse Error.MalformedModule;
    }

    /// The constant `value` of integer type `kind`, refused past `i64`.
    pub fn constant(self: Words, target: *ir.Block, kind: ir.Type, value: u64) Error!*ir.Value {
        const word = std.math.cast(i64, value) orelse return Error.ShapeOverflow;
        return place(target, (ArithDialect.ConstantOp.createInt(
            self.ctx,
            ir.Location.getUnknown(),
            kind,
            word,
        ) catch return Error.OutOfMemory).op);
    }

    pub fn sum(self: Words, target: *ir.Block, left: *ir.Value, right: *ir.Value) Error!*ir.Value {
        std.debug.assert(left.type.eql(right.type));
        return place(target, (ArithDialect.AddOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            left,
            right,
        ) catch return Error.OutOfMemory).op);
    }

    /// The word at `from`, as a natural.
    pub fn load(self: Words, target: *ir.Block, from: View) Error!*ir.Value {
        return place(target, (MemrefDialect.LoadOp.create(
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

    /// The view `words` on from `base`, a static distance. A zero distance is
    /// `base` itself and writes no operation.
    pub fn past(self: Words, target: *ir.Block, base: View, words: u64) Error!View {
        if (words == 0) return base;
        const distance = try self.constant(target, self.index, words);
        return .{ .buffer = base.buffer, .offset = try self.sum(target, base.offset, distance) };
    }
};
