const std = @import("std");
const exp = @import("exp.zig");
const log = @import("log.zig");

pub const Intrinsic = enum { exp, log };

pub const Registers = struct {
    f64: u32,
    b64: u32,
    b32: u32,
    predicates: u32,

    pub fn words(self: Registers) u64 {
        return 2 * (@as(u64, self.f64) + self.b64) + self.b32;
    }
};

pub const Cost = struct {
    scratch: Registers,
    labels: u32,
    body_text_bytes: u64,
    table_text_bytes: u64,
    table_data_bytes: u64,
};

pub fn cost(intrinsic: Intrinsic) Cost {
    return switch (intrinsic) {
        .exp => measure(exp, .exp, "__choir_f64_exp_cm_ff2f71f6_1"),
        .log => measure(log, .log, "__choir_f64_log_cm_ff2f71f6_1"),
    };
}

fn measure(comptime implementation: type, comptime intrinsic: Intrinsic, symbol: []const u8) Cost {
    var scratch: implementation.Scratch = undefined;
    inline for (comptime std.meta.fieldNames(implementation.Scratch)) |name| {
        for (&@field(scratch, name), 0..) |*register, index| register.* = std.math.maxInt(u32) - @as(u32, @intCast(index + 2));
    }
    var labels: implementation.Labels = undefined;
    for (&labels, 0..) |*label, index| label.* = std.math.maxInt(u32) - @as(u32, @intCast(index));
    var buffer: [256]u8 = undefined;
    var output = std.Io.Writer.Discarding.init(&buffer);
    switch (intrinsic) {
        .exp => implementation.emitExp(&output.writer, symbol, std.math.maxInt(u32), std.math.maxInt(u32) - 1, scratch, labels) catch unreachable,
        .log => implementation.emitLog(&output.writer, symbol, std.math.maxInt(u32), std.math.maxInt(u32) - 1, scratch, labels) catch unreachable,
    }
    const body_bytes = output.fullCount();
    output = .init(&buffer);
    implementation.writeConstants(&output.writer, symbol) catch unreachable;
    const data = switch (intrinsic) {
        .exp => @import("exp_data.zig").constants,
        .log => @import("log_data.zig").constants,
    };
    return .{
        .scratch = .{
            .f64 = implementation.scratch_f64_count,
            .b64 = implementation.scratch_u64_count,
            .b32 = implementation.scratch_u32_count,
            .predicates = implementation.scratch_pred_count,
        },
        .labels = implementation.label_count,
        .body_text_bytes = body_bytes,
        .table_text_bytes = output.fullCount(),
        .table_data_bytes = data.len * @sizeOf(u64),
    };
}
