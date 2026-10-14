//! Moving loop-invariant work out of `tabulate` and `vmap` bodies.
//!
//! A `tabulate` or a `vmap` converts to a loop nest that runs its body once
//! per entry. An operation in that body that reads nothing the body defines
//! computes the same value on every entry, so it moves in front of the map
//! and runs once. This is what keeps a resampling step linear: the weights a
//! categorical draw reads, and the mean weight every child of a gather takes,
//! are built outside the entry's own values, and without this pass each entry
//! would build them again, at a cost of the whole population per entry.
//!
//! An operation moves only when it is pure: its mnemonic is one of
//! `pure_mnemonics`, and so is every operation in its regions, apart from
//! their terminators. Pure operations draw nothing, so no draw moves and the
//! draws run in the same order. Every operand anywhere under a moved operation
//! is defined outside the body, or under the operation itself, so the move
//! keeps every definition ahead of its uses.
//!
//! A moved operation runs once even on an entry the source would never reach:
//! a map over no entries, or one on a dead path after a loop exhausted. So
//! every pure mnemonic is total. None of them traps on any input of its lane
//! types: constants and conversions between the real carriers read nothing
//! that can fail; `real_div` selects zero at a zero divisor and `real_log` and
//! `real_sqrt` select their argument into their domain, as `conversion.zig`
//! states; floating point arithmetic does not trap, and at worst ends in an
//! infinity or a NaN; `index_eq`, `atom_eq`, and `real_lt` compare; `index` packs its
//! naturals into lanes and checks no extent, which is total because every
//! reader of index lanes is: `index_eq` compares and `tensor_index` reads
//! coordinate zero on an axis whose coordinate is out of range, and nothing
//! from a tensor with no entries; a reduction reads only its tensor's entries;
//! and a `tabulate` of pure operations writes only its own buffer, as a
//! `tensor` literal writes only constants to its own. A mnemonic
//! joins the list only with that property. The draws `uniform` and
//! `categorical` are not pure, nor are `loop`, `case`, and `value_case`,
//! which branch, `vmap`, whose body runs per entry of a tensor it reads, and
//! `lam` and `app`, whose closure may draw where it is applied.
//!
//! The same program converts to the same bits with or without this pass: a
//! moved operation takes the same operands and rounds the same way. Only the
//! workspace offsets differ. `conversion.Options.hoist` turns it off, which
//! only tests do.
//!
//! Bodies are visited innermost first, and each in one forward pass, so a
//! chain of invariant operations moves together, and an operation moved out
//! of an inner map moves again out of an outer one when it is invariant there
//! too.

const std = @import("std");
const choir = @import("choir");

const signature = @import("signature.zig");

const ir = choir.ir;
const max_nesting_depth = signature.max_nesting_depth;
const max_source_operations = signature.max_source_operations;

pub const Error = signature.Error || error{OutOfMemory};

/// The mnemonics whose operations may move out of a map body. The module doc
/// says why none of them traps.
pub const pure_mnemonics = [_][]const u8{
    "church.unit",
    "church.bool",
    "church.nat",
    "church.atom",
    "church.real",
    "church.nnreal",
    "church.positive",
    "church.interval",
    "church.interval_lt",
    "church.interval_to_real",
    "church.pair",
    "church.first",
    "church.second",
    "church.inl",
    "church.inr",
    "church.select",
    "church.ret",
    "church.index_eq",
    "church.atom_eq",
    "church.index",
    "church.tensor",
    "church.real_add",
    "church.real_mul",
    "church.real_sub",
    "church.real_div",
    "church.real_neg",
    "church.real_exp",
    "church.real_log",
    "church.real_sqrt",
    "church.real_pi",
    "church.real_lt",
    "church.nnreal_add",
    "church.nnreal_mul",
    "church.to_nnreal",
    "church.nnreal_to_real",
    "church.positive_to_real",
    "church.positive_to_nnreal",
    "church.tensor_index",
    "church.reduce_sum",
    "church.reduce_prod",
    "church.reduce_max",
    "church.reduce_min",
    "church.tabulate",
};

const yield_name = "church.yield";

fn pure(name: []const u8) bool {
    for (pure_mnemonics) |candidate| {
        if (std.mem.eql(u8, name, candidate)) return true;
    }
    return false;
}

fn isMap(op: *const ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, "church.tabulate") or
        std.mem.eql(u8, op.name.name, "church.vmap");
}

/// Move every invariant pure operation out of every map body under `block`,
/// innermost first, and answer how many moved. A map's body is hoisted as the
/// walk leaves it, after every map inside it.
pub fn run(block: *ir.Block) Error!usize {
    var walk = signature.Walk.init(block);
    var moved: usize = 0;
    for (0..signature.Walk.max_steps) |_| {
        const step = try walk.next() orelse return moved;
        switch (step) {
            .visit => {},
            .leave => |left| if (left.owner) |owner| {
                if (isMap(owner)) moved += try hoistBody(owner, left.block);
            },
        }
    }
    return signature.pastOperations();
}

/// One forward pass over a map's body, moving each invariant pure operation
/// in front of the map. The iterator has read the next operation before one
/// moves, so the pass continues where it was.
fn hoistBody(map: *ir.Operation, body: *ir.Block) Error!usize {
    var operations = body.getOperations();
    var moved: usize = 0;
    for (0..max_source_operations + 1) |_| {
        const op = operations.next() orelse return moved;
        if (!try invariant(op, body)) continue;
        op.moveBefore(map) catch return Error.OutOfMemory;
        moved += 1;
    }
    return signature.pastOperations();
}

/// Whether `op`, an operation of `body`, is pure and reads nothing `body`
/// defines, at any depth under it.
fn invariant(op: *ir.Operation, body: *ir.Block) Error!bool {
    if (!pure(op.name.name)) return false;
    if (!try reads(op, op, body)) return false;
    var walk = signature.Walk.under(op);
    for (0..signature.Walk.max_steps) |_| {
        const step = try walk.next() orelse return true;
        const inner = switch (step) {
            .visit => |inner| inner,
            .leave => continue,
        };
        const name = inner.name.name;
        if (!pure(name) and !std.mem.eql(u8, name, yield_name)) return false;
        if (!try reads(inner, op, body)) return false;
    }
    return signature.pastOperations();
}

/// Whether every operand of `reader` is defined under `moving` or outside
/// `body`.
fn reads(reader: *ir.Operation, moving: *ir.Operation, body: *ir.Block) Error!bool {
    for (0..reader.getNumOperands()) |index| {
        const value = reader.getOperand(index) orelse return Error.MalformedModule;
        if (!try outside(value, moving, body)) return false;
    }
    return true;
}

/// Whether `value` is defined under `moving` or outside `body`: walk out from
/// the block that defines it until the walk meets `moving`, meets `body`, or
/// leaves the module. With no `moving`, whether it is defined outside `body`.
pub fn outside(value: *ir.Value, moving: ?*ir.Operation, body: *ir.Block) Error!bool {
    var block: ?*ir.Block = switch (value.kind) {
        .op_result => |info| (@as(*ir.Operation, @ptrCast(@alignCast(info.owner)))).parent_block,
        .block_argument => |info| @ptrCast(@alignCast(info.owner)),
    };
    for (0..max_nesting_depth + 1) |_| {
        const current = block orelse return true;
        if (current == body) return false;
        const parent = current.getParentOperation() orelse return true;
        if (moving) |under| {
            if (parent == under) return true;
        }
        block = parent.parent_block;
    }
    return signature.pastNesting();
}
