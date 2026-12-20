const abi = @import("root.zig");
const layout = @import("../layout.zig");

const ConvTable = abi.ConvTable;
const Target = abi.Target;

pub const rax: u8 = 0;
pub const rcx: u8 = 1;
pub const rdx: u8 = 2;
pub const rbx: u8 = 3;
pub const rsp: u8 = 4;
pub const rbp: u8 = 5;
pub const rsi: u8 = 6;
pub const rdi: u8 = 7;
pub const r8: u8 = 8;
pub const r9: u8 = 9;
pub const r10: u8 = 10;
pub const r11: u8 = 11;
pub const r12: u8 = 12;
pub const r13: u8 = 13;
pub const r14: u8 = 14;
pub const r15: u8 = 15;

const gpr_names = [_][]const u8{ "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15" };
const xmm_names = [_][]const u8{ "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15" };

const classes: [abi.class_count]abi.ClassInfo = .{
    .{ .name = "gpr", .count = 16, .names = &gpr_names },
    .{ .name = "xmm", .count = 16, .names = &xmm_names },
};

const int_params = [_]u8{ rdi, rsi, rdx, rcx, r8, r9 };
const float_params = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7 };
const c_int_results = [_]u8{ rax, rdx };
const c_float_results = [_]u8{ 0, 1 };
const preserved = [_]u8{ rbx, rbp, r12, r13, r14, r15 };
const caller_saved = [_]u8{ rax, rdx, rcx, rsi, rdi, r8, r9, r10, r11 };
const all_xmm = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };

pub const c: ConvTable = .{
    .name = "c",
    .params = .{ &int_params, &float_params },
    .results = .{ &c_int_results, &c_float_results },
    .preserved = .{ &preserved, &.{} },
    .max_results = 1,
    .memory = .sysv,
    .variadic = .count_vectors,
    .vector_count = .{ .class = abi.int, .index = rax },
    .extend_bits = 32,
    .result_memory = .{ .first_param = .{ .class = abi.int, .index = rax } },
    .return_address_bytes = 8,
};

pub const choir: ConvTable = .{
    .name = "choir",
    .params = .{ &int_params, &float_params },
    .results = .{ &caller_saved, &all_xmm },
    .preserved = .{ &preserved, &.{} },
    .extend_bits = 64,
    .callee_trusts_ext = true,
    .return_address_bytes = 8,
};

pub const tail: ConvTable = .{
    .name = "tail",
    .params = .{ &int_params, &float_params },
    .results = .{ &caller_saved, &all_xmm },
    .preserved = .{ &preserved, &.{} },
    .stack_params = false,
    .extend_bits = 64,
    .callee_trusts_ext = true,
    .return_address_bytes = 8,
};

const syscall_params = [_]u8{ rax, rdi, rsi, rdx, r10, r8, r9 };
const syscall_preserved = [_]u8{ rdx, rbx, rbp, rsi, rdi, r8, r9, r10, r12, r13, r14, r15 };

pub const linux_syscall: ConvTable = .{
    .name = "syscall",
    .params = .{ &syscall_params, &.{} },
    .results = .{ &.{rax}, &.{} },
    .preserved = .{ &syscall_preserved, &all_xmm },
    .stack_params = false,
    .max_results = 1,
    .extend_bits = 64,
};

pub const darwin_syscall: ConvTable = .{
    .name = "syscall",
    .params = .{ &syscall_params, &.{} },
    .results = .{ &.{ rax, rdx }, &.{} },
    .preserved = .{ &preserved, &.{} },
    .stack_params = false,
    .max_results = 2,
    .extend_bits = 64,
};

pub const linux_entry: ConvTable = .{
    .name = "entry",
    .params = .{ &.{rdx}, &.{} },
    .results = .{ &.{}, &.{} },
    .preserved = .{ &.{}, &.{} },
    .entry_stack = true,
    .stack_params = false,
    .max_results = 0,
};

pub const darwin_entry: ConvTable = .{
    .name = "entry",
    .params = .{ &int_params, &.{} },
    .results = .{ &.{rax}, &.{} },
    .preserved = .{ &preserved, &.{} },
    .stack_params = false,
    .max_results = 1,
    .extend_bits = 32,
    .return_address_bytes = 8,
};

const lean_int_params = [_]u8{ rdi, rsi, rdx, rcx, r8 };

pub const lean: ConvTable = .{
    .name = "lean",
    .params = .{ &lean_int_params, &.{} },
    .results = .{ &.{rax}, &.{} },
    .preserved = .{ &preserved, &.{} },
    .pinned = &.{.{ .class = abi.int, .index = rbx }},
    .stack_params = false,
    .max_results = 1,
    .extend_bits = 64,
    .callee_trusts_ext = true,
    .return_address_bytes = 8,
};

const cold_preserved = [_]u8{ rcx, rdx, rbx, rbp, rsi, rdi, r8, r9, r10, r12, r13, r14, r15 };

pub const cold: ConvTable = .{
    .name = "cold",
    .params = .{ &.{rax}, &.{} },
    .results = .{ &.{rax}, &.{} },
    .preserved = .{ &cold_preserved, &.{} },
    .stack_params = false,
    .max_results = 1,
    .extend_bits = 64,
    .callee_trusts_ext = true,
    .return_address_bytes = 8,
};

const win64_int_params = [_]u8{ rcx, rdx, r8, r9 };
const win64_float_params = [_]u8{ 0, 1, 2, 3 };
const win64_preserved = [_]u8{ rbx, rbp, rdi, rsi, r12, r13, r14, r15 };
const win64_preserved_xmm = [_]u8{ 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
const win64_caller_saved = [_]u8{ rax, rcx, rdx, r8, r9, r10, r11 };
const win64_caller_xmm = [_]u8{ 0, 1, 2, 3, 4, 5 };

pub const win64: ConvTable = .{
    .name = "win64",
    .params = .{ &win64_int_params, &win64_float_params },
    .results = .{ &.{rax}, &.{0} },
    .preserved = .{ &win64_preserved, &win64_preserved_xmm },
    .preserved_bits = .{ 64, 128 },
    .positional_params = true,
    .shadow_bytes = 32,
    .max_results = 1,
    .memory = .win64,
    .variadic = .win64,
    .extend_bits = 32,
    .result_memory = .{ .first_param = .{ .class = abi.int, .index = rax } },
    .return_address_bytes = 8,
};

pub const win64_c: ConvTable = .{
    .name = "c",
    .params = .{ &win64_int_params, &win64_float_params },
    .results = .{ &.{rax}, &.{0} },
    .preserved = .{ &win64_preserved, &win64_preserved_xmm },
    .preserved_bits = .{ 64, 128 },
    .positional_params = true,
    .shadow_bytes = 32,
    .max_results = 1,
    .memory = .win64,
    .variadic = .win64,
    .extend_bits = 32,
    .result_memory = .{ .first_param = .{ .class = abi.int, .index = rax } },
    .return_address_bytes = 8,
};

pub const choir_uefi: ConvTable = .{
    .name = "choir",
    .params = .{ &win64_int_params, &win64_float_params },
    .results = .{ &win64_caller_saved, &win64_caller_xmm },
    .preserved = .{ &win64_preserved, &win64_preserved_xmm },
    .preserved_bits = .{ 64, 128 },
    .positional_params = true,
    .shadow_bytes = 32,
    .extend_bits = 64,
    .callee_trusts_ext = true,
    .return_address_bytes = 8,
};

pub const tail_uefi: ConvTable = .{
    .name = "tail",
    .params = .{ &win64_int_params, &win64_float_params },
    .results = .{ &win64_caller_saved, &win64_caller_xmm },
    .preserved = .{ &win64_preserved, &win64_preserved_xmm },
    .preserved_bits = .{ 64, 128 },
    .positional_params = true,
    .shadow_bytes = 32,
    .stack_params = false,
    .extend_bits = 64,
    .callee_trusts_ext = true,
    .return_address_bytes = 8,
};

pub const win64_entry: ConvTable = .{
    .name = "entry",
    .params = .{ &win64_int_params, &win64_float_params },
    .results = .{ &.{rax}, &.{} },
    .preserved = .{ &win64_preserved, &win64_preserved_xmm },
    .preserved_bits = .{ 64, 128 },
    .positional_params = true,
    .shadow_bytes = 32,
    .max_results = 1,
    .extend_bits = 32,
    .return_address_bytes = 8,
};

pub const sysv: ConvTable = .{
    .name = "sysv",
    .params = .{ &int_params, &float_params },
    .results = .{ &c_int_results, &c_float_results },
    .preserved = .{ &preserved, &.{} },
    .max_results = 1,
    .memory = .sysv,
    .variadic = .count_vectors,
    .vector_count = .{ .class = abi.int, .index = rax },
    .extend_bits = 32,
    .result_memory = .{ .first_param = .{ .class = abi.int, .index = rax } },
    .return_address_bytes = 8,
};

pub const linux: Target = .{
    .name = "x86_64-linux",
    .data = &layout.lp64,
    .classes = classes,
    .conventions = &.{ &choir, &c, &linux_syscall, &linux_entry, &tail, &lean, &win64, &sysv, &cold },
};

pub const darwin: Target = .{
    .name = "x86_64-macos",
    .data = &layout.lp64,
    .classes = classes,
    .conventions = &.{ &choir, &c, &darwin_syscall, &darwin_entry, &tail, &lean, &win64, &sysv, &cold },
};

pub const uefi: Target = .{
    .name = "x86_64-uefi",
    .data = &layout.lp64,
    .classes = classes,
    .conventions = &.{ &choir_uefi, &win64_c, &linux_syscall, &win64_entry, &tail_uefi, &lean, &win64, &sysv, &cold },
};
