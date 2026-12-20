const abi = @import("root.zig");
const layout = @import("../layout.zig");

const ConvTable = abi.ConvTable;
const Target = abi.Target;

pub const x8: u8 = 8;
pub const x16: u8 = 16;
pub const fp: u8 = 29;
pub const lr: u8 = 30;

const x_names = [_][]const u8{ "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29", "x30" };
const v_names = [_][]const u8{ "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31" };

const classes: [abi.class_count]abi.ClassInfo = .{
    .{ .name = "x", .count = 31, .names = &x_names },
    .{ .name = "v", .count = 32, .names = &v_names },
};

const eight = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7 };
const int_preserved = [_]u8{ 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, fp };
const float_preserved = [_]u8{ 8, 9, 10, 11, 12, 13, 14, 15 };
const low_halves = [abi.class_count]u16{ 64, 64 };
const int_results = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15 };
const float_results = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31 };
const all_but_x0 = [_]u8{ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, fp, lr };
const all_v = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31 };

pub const linux_c: ConvTable = .{
    .name = "c",
    .params = .{ &eight, &eight },
    .results = .{ &eight, &eight },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = low_halves,
    .max_results = 1,
    .memory = .aapcs64,
    .variadic = .same,
    .result_memory = .{ .register = .{ .class = abi.int, .index = x8 } },
};

pub const darwin_c: ConvTable = .{
    .name = "c",
    .params = .{ &eight, &eight },
    .results = .{ &eight, &eight },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = low_halves,
    .max_results = 1,
    .memory = .aapcs64,
    .packing = .natural,
    .variadic = .stack,
    .extend_bits = 32,
    .callee_trusts_ext = true,
    .result_memory = .{ .register = .{ .class = abi.int, .index = x8 } },
};

pub const choir: ConvTable = .{
    .name = "choir",
    .params = .{ &eight, &eight },
    .results = .{ &int_results, &float_results },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = low_halves,
    .extend_bits = 64,
    .callee_trusts_ext = true,
};

pub const tail: ConvTable = .{
    .name = "tail",
    .params = .{ &eight, &eight },
    .results = .{ &int_results, &float_results },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = low_halves,
    .stack_params = false,
    .extend_bits = 64,
    .callee_trusts_ext = true,
};

pub const linux_syscall: ConvTable = .{
    .name = "syscall",
    .params = .{ &.{ x8, 0, 1, 2, 3, 4, 5 }, &.{} },
    .results = .{ &.{0}, &.{} },
    .preserved = .{ &all_but_x0, &all_v },
    .stack_params = false,
    .max_results = 1,
    .extend_bits = 64,
};

pub const darwin_syscall: ConvTable = .{
    .name = "syscall",
    .params = .{ &.{ x16, 0, 1, 2, 3, 4, 5, 6, 7 }, &.{} },
    .results = .{ &.{ 0, 1 }, &.{} },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = low_halves,
    .stack_params = false,
    .max_results = 2,
    .extend_bits = 64,
};

pub const linux_entry: ConvTable = .{
    .name = "entry",
    .params = .{ &.{0}, &.{} },
    .results = .{ &.{}, &.{} },
    .preserved = .{ &.{}, &.{} },
    .entry_stack = true,
    .stack_params = false,
    .max_results = 0,
};

pub const darwin_entry: ConvTable = .{
    .name = "entry",
    .params = .{ &eight, &.{} },
    .results = .{ &.{0}, &.{} },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = low_halves,
    .stack_params = false,
    .max_results = 1,
    .extend_bits = 32,
    .callee_trusts_ext = true,
};

const lean_int_params = [_]u8{ 0, 1, 2, 3, 4 };

pub const lean: ConvTable = .{
    .name = "lean",
    .params = .{ &lean_int_params, &.{} },
    .results = .{ &.{0}, &.{} },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = low_halves,
    .pinned = &.{.{ .class = abi.int, .index = 19 }},
    .stack_params = false,
    .max_results = 1,
    .extend_bits = 64,
    .callee_trusts_ext = true,
};

const cold_preserved = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, fp };

pub const cold: ConvTable = .{
    .name = "cold",
    .params = .{ &.{15}, &.{} },
    .results = .{ &.{15}, &.{} },
    .preserved = .{ &cold_preserved, &float_preserved },
    .preserved_bits = low_halves,
    .stack_params = false,
    .max_results = 1,
    .extend_bits = 64,
    .callee_trusts_ext = true,
};

pub const linux: Target = .{
    .name = "aarch64-linux",
    .data = &layout.lp64,
    .classes = classes,
    .conventions = &.{ &choir, &linux_c, &linux_syscall, &linux_entry, &tail, &lean, &cold },
};

pub const darwin: Target = .{
    .name = "aarch64-macos",
    .data = &layout.lp64,
    .classes = classes,
    .conventions = &.{ &choir, &darwin_c, &darwin_syscall, &darwin_entry, &tail, &lean, &cold },
};
