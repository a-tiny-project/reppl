const std = @import("std");
const spec = @import("root.zig");

pub fn print(inst: spec.Inst, writer: *std.Io.Writer) std.Io.Writer.Error!void {
    switch (inst.id) {
        inline else => |id| try printAs(id, inst, writer),
    }
}

fn register(comptime op: spec.Operand, comptime vector: []const u8, index: u5, writer: *std.Io.Writer) !void {
    if (op.class == spec.fpr) {
        if (vector.len != 0 and op.bits >= 64) return writer.print("v{d}.{s}", .{ index, vector });
        const letter = switch (op.bits) {
            8 => "b",
            16 => "h",
            32 => "s",
            64 => "d",
            else => "q",
        };
        return writer.print("{s}{d}", .{ letter, index });
    }
    const letter = if (op.bits == 32) "w" else "x";
    if (index == 31) return writer.print("{s}", .{if (op.field.stackPointer()) (if (op.bits == 32) "wsp" else "sp") else if (op.bits == 32) "wzr" else "xzr"});
    try writer.print("{s}{d}", .{ letter, index });
}

fn base(index: u5, writer: *std.Io.Writer) !void {
    if (index == 31) return writer.writeAll("sp");
    try writer.print("x{d}", .{index});
}

fn printAs(comptime id: spec.Id, inst: spec.Inst, writer: *std.Io.Writer) !void {
    const e = comptime spec.entry(id);
    try writer.writeAll(e.mnemonic);
    inline for (e.operands, 0..) |op, k| {
        if (op.kind == .condition and op.field == .cond_low) try writer.print(".{s}", .{@tagName(inst.operands[k].cond)});
    }
    if (comptime e.operands.len == 0 and e.suffix.len != 0) try writer.print(" {s}", .{e.suffix});
    var first = true;
    const leads = comptime std.mem.eql(u8, e.mnemonic, "msr") or std.mem.eql(u8, e.mnemonic, "dc") or std.mem.eql(u8, e.mnemonic, "ic");
    const is_mrs = comptime std.mem.eql(u8, e.mnemonic, "mrs");
    if (leads) {
        try writer.print(" {s}", .{e.suffix});
        first = false;
    }
    inline for (e.operands, 0..) |op, k| {
        const v = inst.operands[k];
        const element = comptime if (k + 1 < e.operands.len) e.operands[k + 1].field.element() else null;
        const skip = op.field.element() != null or switch (op.field) {
            .cond_low, .imm6, .imm3 => true,
            .sh => v.imm == 0,
            else => false,
        };
        if (!skip) {
            try writer.writeAll(if (first) " " else ", ");
            first = false;
            switch (op.kind) {
                .register, .register_or_memory => if (element) |letter|
                    try writer.print("v{d}.{s}[{d}]", .{ v.reg, letter, inst.operands[k + 1].imm })
                else if (comptime std.mem.eql(u8, e.mnemonic, "tbl") and k == 1) {
                    try writer.writeByte('{');
                    try register(op, e.suffix, v.reg, writer);
                    try writer.writeByte('}');
                } else try register(op, e.suffix, v.reg, writer),
                .condition => try writer.print("{s}", .{@tagName(v.cond)}),
                .relative => try writer.print("#{d}", .{v.rel}),
                .immediate => switch (op.field) {
                    .bitmask => try writer.print("#0x{x}", .{@as(u64, @bitCast(v.imm))}),
                    .sh => try writer.writeAll("lsl #12"),
                    .hw => try writer.print("lsl #{d}", .{16 * v.imm}),
                    .shift => try writer.print("{s} #{d}", .{ switch (v.imm) {
                        0 => "lsl",
                        1 => "lsr",
                        2 => "asr",
                        else => "ror",
                    }, inst.operands[k + 1].imm }),
                    else => try writer.print("#{d}", .{v.imm}),
                },
                .memory => {
                    const m = v.mem;
                    try writer.writeAll("[");
                    try base(m.base, writer);
                    switch (op.field) {
                        .indexed => {
                            try writer.print(", x{d}", .{m.index.?});
                            if (m.shift) try writer.print(", lsl #{d}", .{spec.accessScale(op)});
                            try writer.writeAll("]");
                        },
                        .pair_post => try writer.print("], #{d}", .{m.offset}),
                        .pair_pre => try writer.print(", #{d}]!", .{m.offset}),
                        .base => try writer.writeAll("]"),
                        else => try writer.print(", #{d}]", .{m.offset}),
                    }
                },
            }
        }
        if (op.field == .imm3) try writer.print(", {s} #{d}", .{ e.suffix, v.imm });
    }
    if (is_mrs) try writer.print(", {s}", .{e.suffix});
}
