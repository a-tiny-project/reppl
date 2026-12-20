const spec = @import("root.zig");

pub fn sample(id: spec.Id) spec.Inst {
    const e = spec.describe(id).*;
    var inst: spec.Inst = .{ .id = id };
    for (e.operands, 0..) |op, k| {
        const reg_index: u5 = @intCast((k + 1) * 3);
        inst.operands[k] = switch (op.kind) {
            .register, .register_or_memory => .{ .reg = reg_index },
            .memory => .{ .mem = .{
                .base = @intCast(10 + k),
                .offset = if (op.field == .amo_mem) 0 else -16,
            } },
            .immediate => .{ .imm = switch (op.field) {
                .rm => 7,
                .aqrl => 3,
                .imm20 => 0x12345000,
                .uimm12 => 0x001,
                .fence_pred, .fence_succ => 0xf,
                else => if (op.extend == .sign) -4 else 3,
            } },
            .relative => .{ .rel = if (op.field == .imm20) 0x12345000 else -16 },
            .condition => unreachable,
        };
    }
    return inst;
}
