const spec = @import("root.zig");
const register = @import("../register.zig");

pub fn print(inst: spec.Inst, writer: anytype) !void {
    switch (inst.id) {
        inline else => |id| {
            const e = comptime spec.entry(id);
            try writer.writeAll(e.mnemonic);
            inline for (e.operands, 0..) |op, k| {
                const sep = if (k == 0) " " else ", ";
                switch (op.kind) {
                    .register, .register_or_memory => {
                        try writer.writeAll(sep);
                        const r = inst.operands[k].reg;
                        if (op.class == spec.fpr) {
                            try writer.writeAll(register.FPR.abiName(r));
                        } else {
                            try writer.writeAll(register.GPR.abiName(r));
                        }
                    },
                    .memory => {
                        try writer.writeAll(sep);
                        const m = inst.operands[k].mem;
                        if (op.field == .amo_mem) {
                            try writer.print("({s})", .{register.GPR.abiName(m.base)});
                        } else {
                            try writer.print("{d}({s})", .{ m.offset, register.GPR.abiName(m.base) });
                        }
                    },
                    .immediate => {
                        try writer.writeAll(sep);
                        const imm = inst.operands[k].imm;
                        switch (op.field) {
                            .rm => try writer.writeAll(register.RoundingMode.name(imm)),
                            .aqrl => try writer.writeAll(switch (imm) {
                                0 => "",
                                1 => "rl",
                                2 => "aq",
                                3 => "aqrl",
                                else => "?",
                            }),
                            .imm20 => try writer.print("0x{x}", .{@as(u20, @truncate(@as(u64, @bitCast(imm >> 12))))}),
                            else => try writer.print("{d}", .{imm}),
                        }
                    },
                    .relative => {
                        try writer.writeAll(sep);
                        try writer.print("{d}", .{inst.operands[k].rel});
                    },
                    .condition => unreachable,
                }
            }
        },
    }
}
