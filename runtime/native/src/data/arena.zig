const std = @import("std");
const choir = @import("choir");
const church = @import("../root.zig");
const layout = @import("layout.zig");
const Ops = @import("ops.zig").Ops;
const signature = church.signature;
const Words = church.words.Words;

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;

pub const View = church.words.View;

pub const max_words: u64 = std.math.maxInt(i64);

pub const PolicyError = error{
    DataPolicyMissing,
    DataPolicyMalformed,
    DataArenaLimitExceeded,
    DataInputBoundExceeded,
};
pub const Error = church.words.Error || layout.Error || PolicyError;

pub const Policy = struct {
    words: u64,
    input_words: ?u64,

    pub fn parse(program: *ir.Operation) Error!?Policy {
        const input = try declaration(program, "data_input_words");
        const words = (try declaration(program, "data_arena_words")) orelse {
            if (input != null) return Error.DataPolicyMissing;
            return null;
        };
        return try admit(words, input);
    }

    fn declaration(program: *ir.Operation, name: []const u8) Error!?u64 {
        if (program.getAttr(name) == null) return null;
        const attribute = program.getAttrAs(ir.Attribute.IntegerAttr, name) orelse
            return Error.DataPolicyMalformed;
        const value = attribute.getValue();
        if (value < 0) return Error.DataPolicyMalformed;
        return @intCast(value);
    }

    pub fn admit(words: u64, input_words: ?u64) Error!Policy {
        if (words > max_words) {
            return signature.refuse(Error.DataArenaLimitExceeded, max_words, words - max_words);
        }
        if (input_words) |bound| {
            if (bound > words) return signature.refuse(
                Error.DataInputBoundExceeded,
                words,
                bound - words,
            );
        }
        std.debug.assert(words <= max_words);
        return .{ .words = words, .input_words = input_words };
    }

    pub fn region(self: Policy) Error!Region {
        std.debug.assert(self.words <= max_words);
        const lanes = try signature.total(1, self.words);
        return .{ .words = self.words, .lanes = lanes, .bytes = try signature.bytesOf(lanes) };
    }
};

pub const Region = struct { words: u64, lanes: u64, bytes: u64 };

pub const Rolled = struct { offset: *ir.Value, fits: *ir.Value };

pub const Arena = struct {
    words: Words,
    base: View,
    ceiling: View,
    exhausted: View,
    capacity: u64,
    input: ?View = null,

    fn ops(self: Arena, block: *ir.Block) Ops {
        return .{ .words = self.words, .block = block };
    }

    pub fn reset(self: Arena, target: *ir.Block) Error!void {
        const o = self.ops(target);
        const top = if (self.input) |input| try o.load(input) else try o.nat(0);
        try o.store(top, self.base);
        try o.store(try o.nat(self.capacity), self.ceiling);
        try o.store(try o.nat(0), self.exhausted);
    }

    pub fn room(self: Arena, target: *ir.Block, top: *ir.Value, ceiling: *ir.Value) Error!*ir.Value {
        return self.ops(target).op(ArithDialect.SubOp, ceiling, top);
    }

    pub fn node(self: Arena, target: *ir.Block, offset: *ir.Value) Error!View {
        const o = self.ops(target);
        return o.at(try o.past(self.base, 1), offset);
    }

    pub fn tag(self: Arena, target: *ir.Block, at: View) Error!*ir.Value {
        return self.words.load(target, at);
    }

    pub fn child(
        self: Arena,
        target: *ir.Block,
        constructor: *const layout.Constructor,
        at: View,
        index: usize,
    ) Error!*ir.Value {
        const o = self.ops(target);
        return o.load(try o.past(at, constructor.childAt(index)));
    }

    pub fn roll(
        self: Arena,
        target: *ir.Block,
        constructor: *const layout.Constructor,
        tag_value: u64,
        fill: anytype,
        children: []const *ir.Value,
        live: ?*ir.Value,
    ) Error!Rolled {
        const width = constructor.width;
        std.debug.assert(children.len == constructor.child_count);
        std.debug.assert(self.capacity <= max_words);
        std.debug.assert(width == 1 + constructor.field_lanes + constructor.child_count);
        const o = self.ops(target);
        const top = try o.load(self.base);
        const ceiling = try o.load(self.ceiling);
        const left = try self.room(target, top, ceiling);
        const fits = try o.cmp(.uge, left, try o.nat(width));
        const go = if (live) |held| try o.op(ArithDialect.AndOp, fits, held) else fits;
        const branch = try o.branch(go, &.{});
        const body = o.in(branch.getThenBlock());
        const at = try self.node(body.block, top);
        try body.store(try body.nat(tag_value), at);
        try fill.write(body.block, try body.past(at, 1));
        for (children, 0..) |word, index| try body.store(
            word,
            try body.past(at, constructor.childAt(index)),
        );
        try body.store(try body.plus(top, width), self.base);
        try body.yield(&.{});
        const other = o.in(branch.getElseBlock() orelse return Error.MalformedModule);
        const refused = if (live) |held| open: {
            const running = try other.branch(held, &.{});
            try other.in(running.getElseBlock() orelse return Error.MalformedModule).yield(&.{});
            break :open other.in(running.getThenBlock());
        } else other;
        const frames = try refused.op(ArithDialect.SubOp, try refused.nat(self.capacity), ceiling);
        const asked = try refused.op(ArithDialect.AddOp, top, frames);
        try refused.store(try refused.plus(asked, width), self.exhausted);
        if (live != null) try refused.yield(&.{});
        try other.yield(&.{});
        return .{ .offset = top, .fits = fits };
    }
};
