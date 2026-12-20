const std = @import("std");
const spec = @import("root.zig");

pub const Error = error{
    OperandMismatch,
    ImmediateOutOfRange,
    InvalidAddress,
};

pub fn encode(inst: spec.Inst) Error!spec.Bytes {
    const w = switch (inst.id) {
        inline else => |id| try word(id, inst),
    };
    var out: spec.Bytes = .{ .len = 4 };
    std.mem.writeInt(u32, &out.buffer, w, .little);
    return out;
}

pub fn place(comptime field: spec.Field, value: u64) u32 {
    var out: u32 = 0;
    var rest = value;
    inline for (comptime field.pieces()) |p| {
        out |= @as(u32, @truncate(rest & ((@as(u64, 1) << p.len) - 1))) << p.lo;
        rest >>= p.len;
    }
    return out;
}

fn immediateBits(comptime op: spec.Operand, value: i64) Error!u64 {
    const r = comptime op.range();
    if (!r.contains(value)) return error.ImmediateOutOfRange;
    const raw: u64 = @bitCast(value >> op.scale);
    return raw & ((@as(u64, 1) << @intCast(op.encoded)) - 1);
}

fn address(comptime op: spec.Operand, m: spec.Mem) Error!u32 {
    const r = comptime spec.displacement(op);
    if (!r.contains(m.offset)) return error.InvalidAddress;
    const base: u32 = @as(u32, m.base) << 15;
    const raw: u64 = @bitCast(m.offset);
    return base | switch (op.field) {
        .load_mem => @as(u32, @truncate(raw & 0xfff)) << 20,
        .store_mem => (@as(u32, @truncate(raw & 0x1f)) << 7) | (@as(u32, @truncate((raw >> 5) & 0x7f)) << 25),
        .amo_mem => 0,
        else => unreachable,
    };
}

fn word(comptime id: spec.Id, inst: spec.Inst) Error!u32 {
    const e = comptime spec.entry(id);
    var w: u32 = e.fixed;
    inline for (e.operands, 0..) |op, k| {
        const v = inst.operands[k];
        switch (op.kind) {
            .register, .register_or_memory => switch (v) {
                .reg => |r| w |= place(op.field, r),
                else => return error.OperandMismatch,
            },
            .immediate => switch (v) {
                .imm => |n| w |= place(op.field, try immediateBits(op, n)),
                else => return error.OperandMismatch,
            },
            .relative => switch (v) {
                .rel => |n| w |= place(op.field, try immediateBits(op, n)),
                else => return error.OperandMismatch,
            },
            .memory => switch (v) {
                .mem => |m| w |= try address(op, m),
                else => return error.OperandMismatch,
            },
            .condition => unreachable,
        }
    }
    for (inst.operands[e.operands.len..]) |v| if (v != .none) return error.OperandMismatch;
    return w;
}
