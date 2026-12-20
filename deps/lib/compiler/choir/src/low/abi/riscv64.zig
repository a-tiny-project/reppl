const abi = @import("root.zig");
const layout = @import("../layout.zig");

const ConvTable = abi.ConvTable;
const Target = abi.Target;

pub const ra: u8 = 1;
pub const sp: u8 = 2;
pub const gp: u8 = 3;
pub const tp: u8 = 4;
pub const fp: u8 = 8;
pub const a0: u8 = 10;
pub const a7: u8 = 17;

const x_names = [_][]const u8{
    "zero", "ra", "sp",  "gp",  "tp", "t0", "t1", "t2",
    "s0",   "s1", "a0",  "a1",  "a2", "a3", "a4", "a5",
    "a6",   "a7", "s2",  "s3",  "s4", "s5", "s6", "s7",
    "s8",   "s9", "s10", "s11", "t3", "t4", "t5", "t6",
};
const f_names = [_][]const u8{
    "ft0", "ft1", "ft2",  "ft3",  "ft4", "ft5", "ft6",  "ft7",
    "fs0", "fs1", "fa0",  "fa1",  "fa2", "fa3", "fa4",  "fa5",
    "fa6", "fa7", "fs2",  "fs3",  "fs4", "fs5", "fs6",  "fs7",
    "fs8", "fs9", "fs10", "fs11", "ft8", "ft9", "ft10", "ft11",
};

const classes: [abi.class_count]abi.ClassInfo = .{
    .{ .name = "x", .count = 32, .names = &x_names },
    .{ .name = "f", .count = 32, .names = &f_names },
};

const arg_regs = [_]u8{ 10, 11, 12, 13, 14, 15, 16, 17 };
const c_results = [_]u8{ 10, 11 };
const int_preserved = [_]u8{ 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27 };
const float_preserved = [_]u8{ 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27 };
const scalar_bits = [abi.class_count]u16{ 64, 64 };
const int_results = [_]u8{ 10, 11, 12, 13, 14, 15, 16, 17, 5, 6, 7, 28, 29 };
const float_results = [_]u8{ 10, 11, 12, 13, 14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 28, 29, 30 };
const all_but_a0 = [_]u8{ 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31 };
const all_f = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31 };

pub const linux_c: ConvTable = .{
    .name = "c",
    .params = .{ &arg_regs, &arg_regs },
    .results = .{ &c_results, &c_results },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = scalar_bits,
    .max_results = 1,
    .memory = .lp64d,
    .variadic = .same,
    .extend_bits = 64,
    .result_memory = .{ .first_param = .{ .class = abi.int, .index = a0 } },
};

pub const choir: ConvTable = .{
    .name = "choir",
    .params = .{ &arg_regs, &arg_regs },
    .results = .{ &int_results, &float_results },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = scalar_bits,
    .extend_bits = 64,
    .callee_trusts_ext = true,
};

pub const tail: ConvTable = .{
    .name = "tail",
    .params = .{ &arg_regs, &arg_regs },
    .results = .{ &int_results, &float_results },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = scalar_bits,
    .stack_params = false,
    .extend_bits = 64,
    .callee_trusts_ext = true,
};

pub const linux_syscall: ConvTable = .{
    .name = "syscall",
    .params = .{ &.{ a7, 10, 11, 12, 13, 14, 15 }, &.{} },
    .results = .{ &.{a0}, &.{} },
    .preserved = .{ &all_but_a0, &all_f },
    .preserved_bits = scalar_bits,
    .stack_params = false,
    .max_results = 1,
    .extend_bits = 64,
};

pub const linux_entry: ConvTable = .{
    .name = "entry",
    .params = .{ &.{a0}, &.{} },
    .results = .{ &.{}, &.{} },
    .preserved = .{ &.{}, &.{} },
    .entry_stack = true,
    .stack_params = false,
    .max_results = 0,
};

const lean_int_params = [_]u8{ 10, 11, 12, 13, 14 };

pub const lean: ConvTable = .{
    .name = "lean",
    .params = .{ &lean_int_params, &.{} },
    .results = .{ &.{a0}, &.{} },
    .preserved = .{ &int_preserved, &float_preserved },
    .preserved_bits = scalar_bits,
    .pinned = &.{.{ .class = abi.int, .index = 9 }},
    .stack_params = false,
    .max_results = 1,
    .extend_bits = 64,
    .callee_trusts_ext = true,
};

pub const linux: Target = .{
    .name = "riscv64-linux",
    .data = &layout.lp64,
    .classes = classes,
    .conventions = &.{ &choir, &linux_c, &linux_syscall, &linux_entry, &tail, &lean },
};
