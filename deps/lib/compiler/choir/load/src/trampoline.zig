const std = @import("std");
const builtin = @import("builtin");
const abi = @import("abi.zig");
const artifact = @import("artifact/root.zig");
const signatures = @import("signature.zig");
const values = @import("value.zig");
const generated = @import("entry.zig");

const Type = abi.Type;
const Param = abi.Param;
const Signature = artifact.Signature;
const ScalarType = artifact.ScalarType;
const ValueType = artifact.ValueType;
const Value = values.Value;

pub const Frame = extern struct {
    gpr: [32]u64,
    fpr: [8][2]u64,
    out_fpr: [4][2]u64,
    out_gpr: [2]u64,
    stack: [*]const u8,
    stack_bytes: u64,
    function: usize,
};

comptime {
    std.debug.assert(@offsetOf(Frame, "fpr") == 256);
    std.debug.assert(@offsetOf(Frame, "out_fpr") == 384);
    std.debug.assert(@offsetOf(Frame, "out_gpr") == 448);
    std.debug.assert(@offsetOf(Frame, "stack") == 464);
    std.debug.assert(@offsetOf(Frame, "stack_bytes") == 472);
    std.debug.assert(@offsetOf(Frame, "function") == 480);
}

const loaded = switch (builtin.cpu.arch) {
    .x86_64 => [_]u8{ 0, 1, 2, 6, 7, 8, 9 },
    .aarch64 => [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8 },
    .riscv64 => [_]u8{ 10, 11, 12, 13, 14, 15, 16, 17 },
    else => [_]u8{},
};

const loaded_fprs = switch (builtin.cpu.arch) {
    .x86_64, .aarch64 => [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7 },
    .riscv64 => [_]u8{ 10, 11, 12, 13, 14, 15, 16, 17 },
    else => [_]u8{},
};

const returned_gprs = switch (builtin.cpu.arch) {
    .x86_64 => [_]u8{ 0, 2 },
    .aarch64 => [_]u8{ 0, 1 },
    .riscv64 => [_]u8{ 10, 11 },
    else => [_]u8{},
};

const returned_fprs = switch (builtin.cpu.arch) {
    .x86_64, .aarch64 => [_]u8{ 0, 1, 2, 3 },
    .riscv64 => [_]u8{ 10, 11 },
    else => [_]u8{},
};

pub fn loads(reg: abi.Reg) bool {
    if (reg.class == abi.float) return std.mem.indexOfScalar(u8, &loaded_fprs, reg.index) != null;
    return std.mem.indexOfScalar(u8, &loaded, reg.index) != null;
}

pub fn load(frame: *Frame, reg: abi.Reg, words: [2]u64) void {
    std.debug.assert(loads(reg));
    if (reg.class == abi.float) {
        frame.fpr[std.mem.indexOfScalar(u8, &loaded_fprs, reg.index).?] = words;
    } else {
        frame.gpr[reg.index] = words[0];
    }
}

pub fn returns(reg: abi.Reg) bool {
    if (reg.class == abi.float) return std.mem.indexOfScalar(u8, &returned_fprs, reg.index) != null;
    return std.mem.indexOfScalar(u8, &returned_gprs, reg.index) != null;
}

pub fn result(frame: *const Frame, reg: abi.Reg) ?u64 {
    if (!returns(reg)) return null;
    if (reg.class == abi.float) return frame.out_fpr[std.mem.indexOfScalar(u8, &returned_fprs, reg.index).?][0];
    return frame.out_gpr[std.mem.indexOfScalar(u8, &returned_gprs, reg.index).?];
}

pub fn call(frame: *Frame) void {
    const entry: *const fn (*Frame) callconv(.c) void = @ptrCast(&stub);
    entry(frame);
}

fn x64LoadXmmHalf(comptime n: u8, comptime off: u32) []const u8 {
    return std.fmt.comptimePrint(
        \\movl {d}(%%rbx), %%eax
        \\movd %%eax, %%xmm{d}
        \\movl {d}(%%rbx), %%eax
        \\movd %%eax, %%xmm9
        \\punpckldq %%xmm9, %%xmm{d}
        \\
    , .{ off, n, off + 4, n });
}

fn x64LoadXmm(comptime n: u8, comptime off: u32) []const u8 {
    if (builtin.zig_backend == .stage2_x86_64) {
        return x64LoadXmmHalf(n, off) ++ x64LoadXmmHalf(8, off + 8) ++
            std.fmt.comptimePrint("movlhps %%xmm8, %%xmm{d}\n", .{n});
    }
    return std.fmt.comptimePrint(
        \\movdqu {d}(%%rbx), %%xmm{d}
        \\
    , .{ off, n });
}

fn x64StoreXmm(comptime n: u8, comptime off: u32) []const u8 {
    if (builtin.zig_backend == .stage2_x86_64) {
        var code: []const u8 = "";
        for (0..4) |word| {
            if (word != 0) code = code ++ std.fmt.comptimePrint("psrldq $4, %%xmm{d}\n", .{n});
            code = code ++ std.fmt.comptimePrint(
                \\movd %%xmm{d}, %%eax
                \\movl %%eax, {d}(%%rbx)
                \\
            , .{ n, off + 4 * word });
        }
        return code;
    }
    return std.fmt.comptimePrint(
        \\movdqu %%xmm{d}, {d}(%%rbx)
        \\
    , .{ n, off });
}

fn stub() callconv(.naked) void {
    switch (builtin.cpu.arch) {
        .x86_64 => asm volatile (
            \\pushq %%rbp
            \\movq %%rsp, %%rbp
            \\pushq %%rbx
            \\pushq %%r12
            \\movq %%rdi, %%rbx
            \\movq 472(%%rbx), %%rcx
            \\subq %%rcx, %%rsp
            \\andq $-16, %%rsp
            \\movq 464(%%rbx), %%rsi
            \\movq %%rsp, %%rdi
            \\rep movsb
            \\
        ++ x64LoadXmm(0, 256) ++ x64LoadXmm(1, 272) ++ x64LoadXmm(2, 288) ++ x64LoadXmm(3, 304) ++ x64LoadXmm(4, 320) ++ x64LoadXmm(5, 336) ++ x64LoadXmm(6, 352) ++ x64LoadXmm(7, 368) ++
            \\movq 480(%%rbx), %%r11
            \\movq 0(%%rbx), %%rax
            \\movq 8(%%rbx), %%rcx
            \\movq 16(%%rbx), %%rdx
            \\movq 48(%%rbx), %%rsi
            \\movq 56(%%rbx), %%rdi
            \\movq 64(%%rbx), %%r8
            \\movq 72(%%rbx), %%r9
            \\callq *%%r11
            \\movq %%rax, 448(%%rbx)
            \\movq %%rdx, 456(%%rbx)
            \\
        ++ x64StoreXmm(0, 384) ++ x64StoreXmm(1, 400) ++
            \\leaq -16(%%rbp), %%rsp
            \\popq %%r12
            \\popq %%rbx
            \\popq %%rbp
            \\ret
        ),
        .aarch64 => asm volatile (
            \\stp x29, x30, [sp, #-32]!
            \\mov x29, sp
            \\str x19, [sp, #16]
            \\mov x19, x0
            \\ldr x9, [x19, #472]
            \\sub x10, sp, x9
            \\and x10, x10, #-16
            \\mov sp, x10
            \\ldr x11, [x19, #464]
            \\mov x12, #0
            \\1:
            \\cmp x12, x9
            \\b.hs 2f
            \\ldr x13, [x11, x12]
            \\str x13, [x10, x12]
            \\add x12, x12, #8
            \\b 1b
            \\2:
            \\ldp q0, q1, [x19, #256]
            \\ldp q2, q3, [x19, #288]
            \\ldp q4, q5, [x19, #320]
            \\ldp q6, q7, [x19, #352]
            \\ldr x16, [x19, #480]
            \\ldp x0, x1, [x19, #0]
            \\ldp x2, x3, [x19, #16]
            \\ldp x4, x5, [x19, #32]
            \\ldp x6, x7, [x19, #48]
            \\ldr x8, [x19, #64]
            \\blr x16
            \\stp x0, x1, [x19, #448]
            \\str q0, [x19, #384]
            \\str q1, [x19, #400]
            \\str q2, [x19, #416]
            \\str q3, [x19, #432]
            \\mov sp, x29
            \\ldr x19, [sp, #16]
            \\ldp x29, x30, [sp], #32
            \\ret
        ),
        .riscv64 => asm volatile (
            \\addi sp, sp, -32
            \\sd ra, 24(sp)
            \\sd s0, 16(sp)
            \\sd s1, 8(sp)
            \\mv s0, sp
            \\mv s1, a0
            \\ld t0, 472(s1)
            \\sub t1, sp, t0
            \\andi t1, t1, -16
            \\mv sp, t1
            \\ld t2, 464(s1)
            \\li t3, 0
            \\1:
            \\bgeu t3, t0, 2f
            \\add t4, t2, t3
            \\ld t5, 0(t4)
            \\add t4, t1, t3
            \\sd t5, 0(t4)
            \\addi t3, t3, 8
            \\j 1b
            \\2:
            \\fld fa0, 256(s1)
            \\fld fa1, 272(s1)
            \\fld fa2, 288(s1)
            \\fld fa3, 304(s1)
            \\fld fa4, 320(s1)
            \\fld fa5, 336(s1)
            \\fld fa6, 352(s1)
            \\fld fa7, 368(s1)
            \\ld t6, 480(s1)
            \\ld a0, 80(s1)
            \\ld a1, 88(s1)
            \\ld a2, 96(s1)
            \\ld a3, 104(s1)
            \\ld a4, 112(s1)
            \\ld a5, 120(s1)
            \\ld a6, 128(s1)
            \\ld a7, 136(s1)
            \\jalr ra, t6, 0
            \\sd a0, 448(s1)
            \\sd a1, 456(s1)
            \\fsd fa0, 384(s1)
            \\fsd fa1, 400(s1)
            \\mv sp, s0
            \\ld s1, 8(sp)
            \\ld s0, 16(sp)
            \\ld ra, 24(sp)
            \\addi sp, sp, 32
            \\ret
        ),
        else => @compileError("no entry stub for " ++ @tagName(builtin.cpu.arch)),
    }
}

pub const host: ?*const abi.Target = switch (builtin.cpu.arch) {
    .x86_64 => switch (builtin.os.tag) {
        .linux => &abi.x86_64.linux,
        .macos => &abi.x86_64.darwin,
        else => null,
    },
    .aarch64 => switch (builtin.os.tag) {
        .linux => &abi.aarch64.linux,
        .macos => &abi.aarch64.darwin,
        else => null,
    },
    .riscv64 => switch (builtin.os.tag) {
        .linux => &abi.riscv64.linux,
        else => null,
    },
    else => null,
};

pub const max_parameters = abi.max_parameters;
const stack_bytes = 16 * max_parameters;

const Plan = struct {
    assignment: abi.Assignment = .{},
    table: *const abi.ConvTable = undefined,

    fn fill(plan: *Plan, table: *const abi.ConvTable, sig: abi.CallSignature, layouts: []const abi.Layout) abi.Error!void {
        plan.table = table;
        try abi.assign(.{ .table = table, .sig = sig, .layouts = layouts }, &plan.assignment);
    }
};

fn extension(scalar: ScalarType) abi.Extension {
    return switch (scalar) {
        .i8, .i16, .i32 => .sign,
        .u8, .u16, .u32, .bool => .zero,
        .i64, .u64, .index, .f32, .f64 => .none,
    };
}

pub fn abiType(value_type: ValueType) ?Type {
    return switch (value_type) {
        .scalar => |scalar| switch (scalar) {
            .i8, .u8 => .i8,
            .i16, .u16 => .i16,
            .i32, .u32 => .i32,
            .i64, .u64, .index => .i64,
            .f32 => .f32,
            .f64 => .f64,
            .bool => .i1,
        },
        .memref => .ptr,
        .vector => null,
    };
}

fn params(parameters: []const ValueType, extended: bool, out: *[max_parameters]Param) ?[]const Param {
    if (parameters.len > max_parameters) return null;
    for (parameters, out[0..parameters.len]) |parameter, *p| {
        p.* = .scalar(abiType(parameter) orelse return null);
        if (extended and parameter == .scalar) p.ext = extension(parameter.scalar);
    }
    return out[0..parameters.len];
}

fn asC(plan: *Plan, target: *const abi.Target, parameters: []const ValueType, types: []const ValueType) bool {
    const table = target.find("c") orelse return false;
    var param_buffer: [max_parameters]Param = undefined;
    const ps = params(parameters, true, &param_buffer) orelse return false;
    if (types.len > Signature.max_results) return false;
    var fields: [Signature.max_results]abi.Field = undefined;
    for (types, fields[0..types.len], 0..) |result_type, *field, k| {
        field.* = .{ .offset = @intCast(8 * k), .ty = abiType(result_type) orelse return false };
    }
    const record = [_]abi.Layout{.{ .size = @intCast(8 * types.len), .align_log2 = 3, .fields = fields[0..types.len] }};
    var one: [1]Param = undefined;
    const rs: []const Param = switch (types.len) {
        0 => one[0..0],
        1 => blk: {
            one[0] = .scalar(fields[0].ty);
            if (types[0] == .scalar) one[0].ext = extension(types[0].scalar);
            break :blk one[0..1];
        },
        else => blk: {
            one[0] = .memory(0);
            break :blk one[0..1];
        },
    };
    plan.fill(table, .{ .params = ps, .results = rs }, &record) catch return false;
    return fits(&plan.assignment);
}

fn asCompiled(plan: *Plan, table: *const abi.ConvTable, signature: *const Signature) bool {
    var param_buffer: [max_parameters]Param = undefined;
    const ps = params(signature.parameters(), false, &param_buffer) orelse return false;
    var result_buffer: [Signature.max_results]Param = undefined;
    const types = signature.results();
    for (types, result_buffer[0..types.len]) |result_type, *r| r.* = .scalar(abiType(result_type) orelse return false);
    plan.fill(table, .{ .params = ps, .results = result_buffer[0..types.len] }, &.{}) catch return false;
    return true;
}

fn fits(a: *const abi.Assignment) bool {
    if (a.stack_bytes > stack_bytes) return false;
    for (a.pieces()) |p| switch (p.loc) {
        .reg => |r| if (!loads(r)) return false,
        .stack => {},
        .entry_stack => return false,
    };
    if (a.result_memory) |loc| switch (loc) {
        .reg => |r| if (!loads(r)) return false,
        else => return false,
    };
    for (a.results()) |passing| for (a.piecesOf(passing)) |p| switch (p.loc) {
        .reg => |r| if (!returns(r)) return false,
        else => return false,
    };
    return true;
}

pub fn admits(signature: *const Signature) bool {
    const target = host orelse return false;
    if (!signature.isValid()) return false;
    var plan: Plan = .{};
    return asC(&plan, target, signature.parameters(), signature.results());
}

pub fn agrees(signature: *const Signature, convention: []const u8) bool {
    const target = host orelse return false;
    if (!signature.isValid()) return false;
    const table = target.find(convention) orelse return false;
    var c: Plan = .{};
    if (!asC(&c, target, signature.parameters(), signature.results())) return false;
    var compiled: Plan = .{};
    if (!asCompiled(&compiled, table, signature)) return false;
    const a = &c.assignment;
    const b = &compiled.assignment;
    if (a.result_memory != null or b.result_memory != null) return false;
    for (a.params(), b.params()) |x, y| {
        const xs = a.piecesOf(x);
        const ys = b.piecesOf(y);
        if (x.indirect or y.indirect or xs.len != 1 or ys.len != 1) return false;
        if (!xs[0].loc.eql(ys[0].loc)) return false;
    }
    const count = signature.result_count;
    if (count == 0) return true;
    const xs = a.piecesOf(a.results()[0]);
    if (xs.len != count or b.results().len != count) return false;
    for (xs, b.results(), 0..) |x, passing, k| {
        const ys = b.piecesOf(passing);
        if (ys.len != 1 or !x.loc.eql(ys[0].loc)) return false;
        if (count > 1 and x.offset != 8 * k) return false;
    }
    return true;
}

fn image(value: Value) u64 {
    return switch (value) {
        inline .i8, .i16, .i32, .i64 => |signed| @bitCast(@as(i64, signed)),
        inline .u8, .u16, .u32, .u64, .index, .memref => |unsigned| unsigned,
        .bool => |flag| @intFromBool(flag),
        .f32 => |number| @as(u32, @bitCast(number)),
        .f64 => |number| @bitCast(number),
        .vector => unreachable,
    };
}

fn valueOf(value_type: ValueType, word: u64) Value {
    return switch (value_type) {
        .memref => .{ .memref = @intCast(word) },
        .vector => unreachable,
        .scalar => |scalar| switch (scalar) {
            .index => .{ .index = word },
            .bool => .{ .bool = @as(u8, @truncate(word)) != 0 },
            .f32 => .{ .f32 = @bitCast(@as(u32, @truncate(word))) },
            .f64 => .{ .f64 = @bitCast(word) },
            inline .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64 => |tag| blk: {
                const Integer = @FieldType(Value, @tagName(tag));
                const Bits = @Int(.unsigned, @bitSizeOf(Integer));
                break :blk @unionInit(Value, @tagName(tag), @bitCast(@as(Bits, @truncate(word))));
            },
        },
    };
}

fn floating(types: []const ValueType) bool {
    for (types) |t| if (t == .scalar and (t.scalar == .f32 or t.scalar == .f64)) return true;
    return false;
}

pub fn defaultFpcr() bool {
    if (comptime builtin.cpu.arch == .aarch64) {
        const value = asm volatile ("mrs %[value], fpcr"
            : [value] "=r" (-> usize),
        );
        return value == 0;
    }
    return false;
}

pub fn enter(address: usize, signature: *const Signature, args: []const Value, results: []Value) void {
    std.debug.assert(values.agrees(signature, args, results));
    enterTyped(address, signature.parameters(), signature.results(), args, results);
}

pub fn enterTyped(address: usize, parameters: []const ValueType, types: []const ValueType, args: []const Value, results: []Value) void {
    std.debug.assert(address != 0);
    std.debug.assert(args.len == parameters.len and results.len == types.len);
    if (comptime builtin.cpu.arch == .aarch64) {
        if (floating(parameters) or floating(types)) std.debug.assert(defaultFpcr());
    }
    var plan: Plan = .{};
    const admitted = asC(&plan, host.?, parameters, types);
    std.debug.assert(admitted);
    const a = &plan.assignment;

    var frame: Frame = std.mem.zeroes(Frame);
    var stack: [stack_bytes]u8 align(16) = @splat(0);
    const slot: u32 = plan.table.slot_bytes;
    for (args, a.params()) |arg, passing| {
        const p = a.piecesOf(passing)[0];
        var word = image(arg);
        if (comptime builtin.cpu.arch == .riscv64) {
            if (arg == .f32) word |= 0xffff_ffff_0000_0000;
            if (arg == .u32) word = @bitCast(@as(i64, @as(i32, @bitCast(arg.u32))));
        }
        switch (p.loc) {
            .reg => |r| load(&frame, r, .{ word, 0 }),
            .stack => |offset| {
                const n: u32 = if (plan.table.packing == .natural) p.size else @max(p.size, slot);
                @memcpy(stack[offset..][0..n], std.mem.asBytes(&word)[0..n]);
            },
            .entry_stack => unreachable,
        }
    }
    var record: [Signature.max_results]u64 align(16) = @splat(0);
    if (a.result_memory) |loc| load(&frame, loc.reg, .{ @intFromPtr(&record), 0 });
    frame.stack = &stack;
    frame.stack_bytes = std.mem.alignForward(u32, a.stack_bytes, 16);
    frame.function = address;

    generated.calling();
    call(&frame);

    if (types.len == 0) return;
    if (a.result_memory == null) {
        const bytes = std.mem.sliceAsBytes(&record);
        for (a.piecesOf(a.results()[0])) |p| {
            const word = result(&frame, p.loc.reg).?;
            @memcpy(bytes[p.offset..][0..p.size], std.mem.asBytes(&word)[0..p.size]);
        }
    }
    for (types, results, record[0..types.len]) |result_type, *out, word| out.* = valueOf(result_type, word);
}

const Pair = extern struct { first: i64, second: i64 };
const Mixed = extern struct { first: i64, second: f64 };
const Turned = extern struct { first: f64, second: i64 };
const Floats = extern struct { first: f64, second: f64 };
const Singles = extern struct { first: f32 align(8), second: f32 align(8) };
const Triple = extern struct { first: i64, second: f64, third: i64 };

fn narrowProbe(signed: i8, unsigned: u8, middle: u16, flag: bool, index: usize) callconv(.c) u16 {
    if (signed != -1 or unsigned != 0xff or middle != 0x8001 or !flag or index != std.math.maxInt(usize)) return 0;
    return 0x8001;
}

fn widthsProbe(a: f32, b: f64, c: i32, d: f32) callconv(.c) f64 {
    return @as(f64, a) * 2 + b * 3 + @as(f64, @floatFromInt(c)) * 5 + @as(f64, d) * 7;
}

fn singleProbe(a: f32, b: f32) callconv(.c) f32 {
    return a - b;
}

fn manyProbe(
    a0: i64,
    a1: i64,
    a2: i64,
    a3: i64,
    a4: i64,
    a5: i64,
    a6: i64,
    a7: i64,
    s0: i8,
    s1: i32,
    s2: i64,
    s3: u16,
    f0: f64,
    f1: f64,
    f2: f64,
    f3: f64,
    f4: f64,
    f5: f64,
    f6: f64,
    f7: f64,
    t0: f32,
    t1: f64,
    s4: bool,
    address: usize,
) callconv(.c) i64 {
    const ints = [_]i64{ a0, a1, a2, a3, a4, a5, a6, a7, s0, s1, s2, s3, @intFromBool(s4), @bitCast(address) };
    const floats = [_]f64{ f0, f1, f2, f3, f4, f5, f6, f7, t0, t1 };
    var sum: i64 = 0;
    for (ints, 1..) |v, k| sum +%= v *% @as(i64, @intCast(k));
    for (floats, 1..) |v, k| sum +%= @as(i64, @intFromFloat(v)) *% @as(i64, @intCast(100 * k));
    return sum;
}

fn pairProbe(a: i64, b: i64) callconv(.c) Pair {
    return .{ .first = b, .second = a };
}

fn mixedProbe(a: i64, b: f64) callconv(.c) Mixed {
    return .{ .first = a + 1, .second = b + 1 };
}

fn turnedProbe(a: i64, b: f64) callconv(.c) Turned {
    return .{ .first = b + 2, .second = a + 2 };
}

fn floatsProbe(a: f64, b: f64) callconv(.c) Floats {
    return .{ .first = b, .second = a };
}

fn singlesProbe(a: f32, b: f32) callconv(.c) Singles {
    return .{ .first = b, .second = a };
}

fn singlesProbeRv64() callconv(.naked) void {
    asm volatile (
        \\fmv.s ft0, fa0
        \\fmv.s fa0, fa1
        \\fmv.s fa1, ft0
        \\ret
    );
}

fn tripleProbe(a: i64, b: f64, c: i64) callconv(.c) Triple {
    return .{ .first = c, .second = b, .third = a };
}

fn through(comptime probe: anytype, args: []const Value, results: []Value) !void {
    const signature = comptime signatures.ofZigFunction(@TypeOf(&probe));
    try std.testing.expect(admits(&signature));
    try values.check(&signature, args, results);
    enter(@intFromPtr(&probe), &signature, args, results);
}
