// Correctly rounded exponential function for binary64 values.
//
// Copyright (c) 2022-2025 Alexei Sibidanov.
//
// This file is part of the CORE-MATH project
// (https://core-math.gitlabpages.inria.fr/).
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
// SOFTWARE.

const std = @import("std");
const data = @import("exp_data.zig");

pub const ReductionRegs = struct {
    product_fd: u32,
    rounded_fd: u32,
    jt_rd: u32,
    i0_rd: u32,
    i1_rd: u32,
    ie_rd: u32,
};

pub const Table = enum {
    t0,
    t1,

    pub fn byteOffset(table: Table) usize {
        return switch (table) {
            .t0 => data.t0_byte_offset,
            .t1 => data.t1_byte_offset,
        };
    }
};

pub const TablePairRegs = struct {
    offset_rd: u32,
    address_rd: u32,
    low_fd: u32,
    high_fd: u32,
};

pub const ScaleRegs = struct {
    exponent_rd: u32,
    bits_rd: u32,
    output_fd: u32,
};

pub const DenormalRegs = struct {
    bits_rd: u32,
    output_fd: u32,
};

pub const reduction_abs_bound = 746;
pub const reduction_integer_bound = 4476002;
pub const exponent_min = -1093;
pub const exponent_max = 1092;
pub const table_index_count = 64;

pub fn writeConstants(writer: *std.Io.Writer, symbol: []const u8) std.Io.Writer.Error!void {
    try writer.print(".const .align 8 .b64 {s}[{d}] = {{\n", .{ symbol, data.word_count });
    for (data.constants, 0..) |word, index| {
        try writer.print("    0x{X:0>16}{s}\n", .{ word, if (index + 1 == data.word_count) "" else "," });
    }
    try writer.writeAll("};\n");
}

pub fn emitReduction(writer: *std.Io.Writer, input_fd: u32, regs: ReductionRegs) std.Io.Writer.Error!void {
    std.debug.assert(input_fd != regs.product_fd and input_fd != regs.rounded_fd);
    std.debug.assert(regs.product_fd != regs.rounded_fd);
    assertDistinct(&.{ regs.jt_rd, regs.i0_rd, regs.i1_rd, regs.ie_rd });
    try writer.print("    mul.rn.f64 %fd{d}, %fd{d}, 0d{X:0>16};\n", .{ regs.product_fd, input_fd, data.reduction_scale });
    try writer.print("    cvt.rni.f64.f64 %fd{d}, %fd{d};\n", .{ regs.rounded_fd, regs.product_fd });
    try writer.print("    cvt.rzi.s64.f64 %rd{d}, %fd{d};\n", .{ regs.jt_rd, regs.rounded_fd });
    try writer.print("    shr.s64 %rd{d}, %rd{d}, 6;\n", .{ regs.i0_rd, regs.jt_rd });
    try writer.print("    and.b64 %rd{d}, %rd{d}, 63;\n", .{ regs.i0_rd, regs.i0_rd });
    try writer.print("    and.b64 %rd{d}, %rd{d}, 63;\n", .{ regs.i1_rd, regs.jt_rd });
    try writer.print("    shr.s64 %rd{d}, %rd{d}, 12;\n", .{ regs.ie_rd, regs.jt_rd });
}

pub fn emitTablePair(writer: *std.Io.Writer, symbol: []const u8, table: Table, index_rd: u32, regs: TablePairRegs) std.Io.Writer.Error!void {
    assertDistinct(&.{ index_rd, regs.offset_rd, regs.address_rd });
    std.debug.assert(regs.low_fd != regs.high_fd);
    try writer.print("    shl.b64 %rd{d}, %rd{d}, 4;\n", .{ regs.offset_rd, index_rd });
    try writer.print("    mov.u64 %rd{d}, {s};\n", .{ regs.address_rd, symbol });
    try writer.print("    add.u64 %rd{d}, %rd{d}, %rd{d};\n", .{ regs.address_rd, regs.address_rd, regs.offset_rd });
    try writer.print("    ld.const.f64 %fd{d}, [%rd{d}+{d}];\n", .{ regs.low_fd, regs.address_rd, table.byteOffset() });
    try writer.print("    ld.const.f64 %fd{d}, [%rd{d}+{d}];\n", .{ regs.high_fd, regs.address_rd, table.byteOffset() + 8 });
}

pub fn emitScaleBits(writer: *std.Io.Writer, input_fd: u32, ie_rd: u32, regs: ScaleRegs) std.Io.Writer.Error!void {
    assertDistinct(&.{ ie_rd, regs.exponent_rd, regs.bits_rd });
    std.debug.assert(input_fd != regs.output_fd);
    try writer.print("    mov.b64 %rd{d}, %fd{d};\n", .{ regs.bits_rd, input_fd });
    try writer.print("    shl.b64 %rd{d}, %rd{d}, 52;\n", .{ regs.exponent_rd, ie_rd });
    try writer.print("    add.u64 %rd{d}, %rd{d}, %rd{d};\n", .{ regs.bits_rd, regs.bits_rd, regs.exponent_rd });
    try writer.print("    mov.b64 %fd{d}, %rd{d};\n", .{ regs.output_fd, regs.bits_rd });
}

pub fn emitToDenormalBits(writer: *std.Io.Writer, already_rounded_fd: u32, regs: DenormalRegs) std.Io.Writer.Error!void {
    std.debug.assert(already_rounded_fd != regs.output_fd);
    try writer.print("    mov.b64 %rd{d}, %fd{d};\n", .{ regs.bits_rd, already_rounded_fd });
    try writer.print("    and.b64 %rd{d}, %rd{d}, 0x{X:0>16};\n", .{ regs.bits_rd, regs.bits_rd, data.fraction_mask });
    try writer.print("    mov.b64 %fd{d}, %rd{d};\n", .{ regs.output_fd, regs.bits_rd });
}
pub const scratch_f64_count = 24;
pub const scratch_u64_count = 16;
pub const scratch_u32_count = 1;
pub const scratch_pred_count = 2;
pub const label_count = 22;

pub const Scratch = struct {
    fd: [scratch_f64_count]u32,
    rd: [scratch_u64_count]u32,
    r: [scratch_u32_count]u32,
    p: [scratch_pred_count]u32,
};

pub const Labels = [label_count]u32;

const Fd = enum { t, t0l, t0h, t1l, t1h, tl, th, dxh, dxl, dxll, fh, fl, p, tx, ub, lb, q0, q1, q2, q3, q4, q5, q6, q7 };
const Rd = enum { input, absolute, jt_a, i0_b, i1_m, ie, offset, address, bits, extra, db_word, s, target, k, candidate, correction };
const Label = enum { done, tiny, nan, infinity, overflow, underflow, reduced, fast_interval, fast_denormal, accurate, accurate_subnormal, accurate_one, accurate_other, accurate_join, accurate_scale, database, db_loop, db_less, db_greater, db_found, db_adjust, db_corrected };

pub fn emitExp(writer: *std.Io.Writer, symbol: []const u8, input_fd: u32, output_fd: u32, scratch: Scratch, labels: Labels) std.Io.Writer.Error!void {
    assertDistinct(&scratch.fd);
    assertDistinct(&scratch.rd);
    assertDistinct(&scratch.r);
    assertDistinct(&scratch.p);
    assertDistinct(&labels);
    std.debug.assert(input_fd != output_fd);
    for (scratch.fd) |fd| std.debug.assert(fd != input_fd and fd != output_fd);
    var expansion: Expansion = .{ .writer = writer, .symbol = symbol, .input = input_fd, .output = output_fd, .scratch = scratch, .labels = labels };
    try expansion.emit();
}

const Expansion = struct {
    writer: *std.Io.Writer,
    symbol: []const u8,
    input: u32,
    output: u32,
    scratch: Scratch,
    labels: Labels,

    fn f(self: *const Expansion, tag: Fd) u32 {
        return self.scratch.fd[@backingInt(tag)];
    }

    fn d(self: *const Expansion, tag: Rd) u32 {
        return self.scratch.rd[@backingInt(tag)];
    }

    fn line(self: *Expansion, comptime format: []const u8, args: anytype) std.Io.Writer.Error!void {
        try self.writer.print("    " ++ format ++ ";\n", args);
    }

    fn label(self: *Expansion, target: Label) std.Io.Writer.Error!void {
        try self.writer.print("L_exp_{d}:\n", .{self.labels[@backingInt(target)]});
    }

    fn jump(self: *Expansion, target: Label) std.Io.Writer.Error!void {
        try self.line("bra L_exp_{d}", .{self.labels[@backingInt(target)]});
    }

    fn when(self: *Expansion, predicate: usize, target: Label) std.Io.Writer.Error!void {
        try self.line("@%p{d} bra L_exp_{d}", .{ self.scratch.p[predicate], self.labels[@backingInt(target)] });
    }

    fn binary(self: *Expansion, comptime opcode: []const u8, out: u32, a: u32, b: u32) std.Io.Writer.Error!void {
        try self.line(opcode ++ ".rn.f64 %fd{d}, %fd{d}, %fd{d}", .{ out, a, b });
    }

    fn immediate(self: *Expansion, comptime opcode: []const u8, out: u32, a: u32, bits: u64) std.Io.Writer.Error!void {
        try self.line(opcode ++ ".rn.f64 %fd{d}, %fd{d}, 0d{X:0>16}", .{ out, a, bits });
    }

    fn leftImmediate(self: *Expansion, comptime opcode: []const u8, out: u32, bits: u64, a: u32) std.Io.Writer.Error!void {
        try self.line(opcode ++ ".rn.f64 %fd{d}, 0d{X:0>16}, %fd{d}", .{ out, bits, a });
    }

    fn move(self: *Expansion, out: u32, value: u32) std.Io.Writer.Error!void {
        try self.line("mov.f64 %fd{d}, %fd{d}", .{ out, value });
    }

    fn word(self: *Expansion, out: u32, bits: u64) std.Io.Writer.Error!void {
        try self.line("mov.b64 %fd{d}, 0x{X:0>16}", .{ out, bits });
    }

    fn fastTwo(self: *Expansion, x: u32, y: u32, high: u32, low: u32) std.Io.Writer.Error!void {
        try self.binary("add", self.f(.q0), x, y);
        try self.binary("sub", self.f(.q1), self.f(.q0), x);
        try self.binary("sub", self.f(.q2), y, self.f(.q1));
        try self.move(low, self.f(.q2));
        try self.move(high, self.f(.q0));
    }

    fn fastSum(self: *Expansion, xh: u32, xl: u32, yh: u32, yl: u32, high: u32, low: u32) std.Io.Writer.Error!void {
        try self.binary("add", self.f(.q0), xh, yh);
        try self.binary("sub", self.f(.q1), self.f(.q0), xh);
        try self.binary("sub", self.f(.q2), yh, self.f(.q1));
        try self.binary("add", self.f(.q3), xl, yl);
        try self.binary("add", self.f(.q4), self.f(.q3), self.f(.q2));
        try self.move(low, self.f(.q4));
        try self.move(high, self.f(.q0));
    }

    fn mulDd(self: *Expansion, xh: u32, xl: u32, ch: u32, cl: u32, high: u32, low: u32) std.Io.Writer.Error!void {
        try self.binary("mul", self.f(.q0), ch, xh);
        try self.binary("mul", self.f(.q1), ch, xl);
        try self.binary("mul", self.f(.q2), cl, xh);
        try self.binary("add", self.f(.q3), self.f(.q1), self.f(.q2));
        try self.line("neg.f64 %fd{d}, %fd{d}", .{ self.f(.q4), self.f(.q0) });
        try self.line("fma.rn.f64 %fd{d}, %fd{d}, %fd{d}, %fd{d}", .{ self.f(.q5), ch, xh, self.f(.q4) });
        try self.binary("add", self.f(.q6), self.f(.q3), self.f(.q5));
        try self.move(low, self.f(.q6));
        try self.move(high, self.f(.q0));
    }

    fn fastFmaDw(self: *Expansion, coefficient: usize) std.Io.Writer.Error!void {
        const ch = data.accurate_coefficients[2 * coefficient];
        const cl = data.accurate_coefficients[2 * coefficient + 1];
        try self.line("fma.rn.f64 %fd{d}, %fd{d}, %fd{d}, 0d{X:0>16}", .{ self.f(.q0), self.f(.dxh), self.f(.fh), ch });
        try self.word(self.f(.q1), ch);
        try self.binary("sub", self.f(.q1), self.f(.q1), self.f(.q0));
        try self.line("fma.rn.f64 %fd{d}, %fd{d}, %fd{d}, %fd{d}", .{ self.f(.q2), self.f(.dxh), self.f(.fh), self.f(.q1) });
        try self.immediate("add", self.f(.q3), self.f(.q2), cl);
        try self.binary("mul", self.f(.q4), self.f(.dxh), self.f(.fl));
        try self.binary("add", self.f(.q5), self.f(.q4), self.f(.q3));
        try self.binary("mul", self.f(.q6), self.f(.dxl), self.f(.fh));
        try self.binary("add", self.f(.q7), self.f(.q6), self.f(.q5));
        try self.move(self.f(.fl), self.f(.q7));
        try self.move(self.f(.fh), self.f(.q0));
    }

    fn reduction(self: *Expansion) std.Io.Writer.Error!void {
        try emitReduction(self.writer, self.input, .{ .product_fd = self.f(.q0), .rounded_fd = self.f(.t), .jt_rd = self.d(.jt_a), .i0_rd = self.d(.i0_b), .i1_rd = self.d(.i1_m), .ie_rd = self.d(.ie) });
        try emitTablePair(self.writer, self.symbol, .t0, self.d(.i0_b), .{ .offset_rd = self.d(.offset), .address_rd = self.d(.address), .low_fd = self.f(.t0l), .high_fd = self.f(.t0h) });
        try emitTablePair(self.writer, self.symbol, .t1, self.d(.i1_m), .{ .offset_rd = self.d(.offset), .address_rd = self.d(.address), .low_fd = self.f(.t1l), .high_fd = self.f(.t1h) });
        try self.mulDd(self.f(.t0h), self.f(.t0l), self.f(.t1h), self.f(.t1l), self.f(.th), self.f(.tl));
    }

    fn shifted(self: *Expansion) std.Io.Writer.Error!void {
        try self.line("sub.s64 %rd{d}, 1, %rd{d}", .{ self.d(.bits), self.d(.ie) });
        try self.line("shl.b64 %rd{d}, %rd{d}, 52", .{ self.d(.bits), self.d(.bits) });
        try self.line("mov.b64 %fd{d}, %rd{d}", .{ self.f(.p), self.d(.bits) });
    }

    fn scale(self: *Expansion, input: u32) std.Io.Writer.Error!void {
        try emitScaleBits(self.writer, input, self.d(.ie), .{ .exponent_rd = self.d(.extra), .bits_rd = self.d(.bits), .output_fd = self.output });
    }

    fn denormal(self: *Expansion, input: u32) std.Io.Writer.Error!void {
        try emitToDenormalBits(self.writer, input, .{ .bits_rd = self.d(.bits), .output_fd = self.output });
    }

    fn emit(self: *Expansion) std.Io.Writer.Error!void {
        const pred = self.scratch.p[0];
        try self.line("mov.b64 %rd{d}, %fd{d}", .{ self.d(.input), self.input });
        try self.line("and.b64 %rd{d}, %rd{d}, 0x{X:0>16}", .{ self.d(.absolute), self.d(.input), data.absolute_mask });
        try self.line("setp.le.u64 %p{d}, %rd{d}, 0x{X:0>16}", .{ pred, self.d(.absolute), data.tiny_threshold });
        try self.when(0, .tiny);
        try self.line("setp.lt.u64 %p{d}, %rd{d}, 0x{X:0>16}", .{ pred, self.d(.absolute), data.overflow_threshold });
        try self.when(0, .reduced);
        try self.line("setp.gt.u64 %p{d}, %rd{d}, 0x{X:0>16}", .{ pred, self.d(.absolute), data.infinity });
        try self.when(0, .nan);
        try self.line("setp.eq.u64 %p{d}, %rd{d}, 0x{X:0>16}", .{ pred, self.d(.absolute), data.infinity });
        try self.when(0, .infinity);
        try self.line("setp.lt.u64 %p{d}, %rd{d}, 0x{X:0>16}", .{ pred, self.d(.input), data.sign_mask });
        try self.when(0, .overflow);
        try self.line("setp.ge.u64 %p{d}, %rd{d}, 0x{X:0>16}", .{ pred, self.d(.absolute), data.deep_underflow_threshold });
        try self.when(0, .underflow);
        try self.jump(.reduced);
        try self.label(.tiny);
        try self.word(self.f(.q0), data.one);
        try self.binary("add", self.output, self.f(.q0), self.input);
        try self.jump(.done);
        try self.label(.nan);
        try self.word(self.output, data.canonical_nan);
        try self.jump(.done);
        try self.label(.infinity);
        try self.line("setp.lt.u64 %p{d}, %rd{d}, 0x{X:0>16}", .{ pred, self.d(.input), data.sign_mask });
        try self.line("selp.f64 %fd{d}, %fd{d}, 0d0000000000000000, %p{d}", .{ self.output, self.input, pred });
        try self.jump(.done);
        try self.label(.overflow);
        try self.word(self.f(.q0), data.overflow_factor);
        try self.binary("mul", self.output, self.f(.q0), self.f(.q0));
        try self.jump(.done);
        try self.label(.underflow);
        try self.word(self.f(.q0), data.underflow_factor);
        try self.binary("mul", self.output, self.f(.q0), self.f(.q0));
        try self.jump(.done);
        try self.label(.reduced);
        try self.reduction();
        try self.leftImmediate("mul", self.f(.q0), data.ln2_high, self.f(.t));
        try self.binary("sub", self.f(.dxh), self.input, self.f(.q0));
        try self.leftImmediate("mul", self.f(.q1), data.ln2_low, self.f(.t));
        try self.binary("add", self.f(.dxh), self.f(.dxh), self.f(.q1));
        try self.binary("mul", self.f(.dxl), self.f(.dxh), self.f(.dxh));
        try self.immediate("mul", self.f(.q0), self.f(.dxh), data.fast_coefficients[1]);
        try self.leftImmediate("add", self.f(.q0), data.fast_coefficients[0], self.f(.q0));
        try self.immediate("mul", self.f(.q1), self.f(.dxh), data.fast_coefficients[3]);
        try self.leftImmediate("add", self.f(.q1), data.fast_coefficients[2], self.f(.q1));
        try self.binary("mul", self.f(.q1), self.f(.dxl), self.f(.q1));
        try self.binary("add", self.f(.p), self.f(.q0), self.f(.q1));
        try self.move(self.f(.fh), self.f(.th));
        try self.binary("mul", self.f(.tx), self.f(.th), self.f(.dxh));
        try self.binary("mul", self.f(.q0), self.f(.tx), self.f(.p));
        try self.binary("add", self.f(.fl), self.f(.tl), self.f(.q0));
        try self.line("setp.gt.u64 %p{d}, %rd{d}, 0x{X:0>16}", .{ self.scratch.p[1], self.d(.input), data.subnormal_threshold });
        try self.line("@!%p{d} bra L_exp_{d}", .{ self.scratch.p[1], self.labels[@backingInt(Label.fast_interval)] });
        try self.shifted();
        try self.fastTwo(self.f(.p), self.f(.fh), self.f(.fh), self.f(.tx));
        try self.binary("add", self.f(.fl), self.f(.fl), self.f(.tx));
        try self.label(.fast_interval);
        try self.immediate("add", self.f(.q0), self.f(.fl), data.epsilon);
        try self.binary("add", self.f(.ub), self.f(.fh), self.f(.q0));
        try self.immediate("sub", self.f(.q1), self.f(.fl), data.epsilon);
        try self.binary("add", self.f(.lb), self.f(.fh), self.f(.q1));
        try self.line("setp.ne.f64 %p{d}, %fd{d}, %fd{d}", .{ pred, self.f(.ub), self.f(.lb) });
        try self.when(0, .accurate);
        try self.when(1, .fast_denormal);
        try self.scale(self.f(.lb));
        try self.jump(.done);
        try self.label(.fast_denormal);
        try self.denormal(self.f(.lb));
        try self.jump(.done);
        try self.label(.accurate);
        try self.emitAccurate();
        try self.label(.done);
    }

    fn emitAccurate(self: *Expansion) std.Io.Writer.Error!void {
        const pred = self.scratch.p[0];
        try self.reduction();
        try self.leftImmediate("mul", self.f(.q0), data.ln2_high, self.f(.t));
        try self.binary("sub", self.f(.dxh), self.input, self.f(.q0));
        try self.leftImmediate("mul", self.f(.dxl), data.ln2_low, self.f(.t));
        try self.leftImmediate("mul", self.f(.q0), data.ln2_low_low, self.f(.t));
        try self.line("neg.f64 %fd{d}, %fd{d}", .{ self.f(.q1), self.f(.dxl) });
        try self.line("fma.rn.f64 %fd{d}, 0d{X:0>16}, %fd{d}, %fd{d}", .{ self.f(.q2), data.ln2_low, self.f(.t), self.f(.q1) });
        try self.binary("add", self.f(.dxll), self.f(.q0), self.f(.q2));
        try self.move(self.f(.q3), self.f(.dxh));
        try self.binary("add", self.f(.dxh), self.f(.dxh), self.f(.dxl));
        try self.binary("sub", self.f(.q4), self.f(.q3), self.f(.dxh));
        try self.binary("add", self.f(.q4), self.f(.q4), self.f(.dxl));
        try self.binary("add", self.f(.dxl), self.f(.q4), self.f(.dxll));
        try self.word(self.f(.fh), data.accurate_coefficients[12]);
        try self.word(self.f(.fl), data.accurate_coefficients[13]);
        for (0..6) |step| try self.fastFmaDw(5 - step);
        try self.mulDd(self.f(.dxh), self.f(.dxl), self.f(.fh), self.f(.fl), self.f(.fh), self.f(.fl));
        try self.line("setp.gt.u64 %p{d}, %rd{d}, 0x{X:0>16}", .{ pred, self.d(.input), data.subnormal_threshold });
        try self.when(0, .accurate_subnormal);
        try self.line("setp.eq.f64 %p{d}, %fd{d}, 0d{X:0>16}", .{ pred, self.f(.th), data.one });
        try self.when(0, .accurate_one);
        try self.jump(.accurate_other);
        try self.label(.accurate_subnormal);
        try self.shifted();
        try self.mulDd(self.f(.fh), self.f(.fl), self.f(.th), self.f(.tl), self.f(.fh), self.f(.fl));
        try self.fastSum(self.f(.th), self.f(.tl), self.f(.fh), self.f(.fl), self.f(.fh), self.f(.fl));
        try self.fastTwo(self.f(.p), self.f(.fh), self.f(.fh), self.f(.tx));
        try self.binary("add", self.f(.fl), self.f(.fl), self.f(.tx));
        try self.binary("add", self.f(.fh), self.f(.fh), self.f(.fl));
        try self.denormal(self.f(.fh));
        try self.jump(.done);
        try self.label(.accurate_one);
        try self.fastTwo(self.f(.th), self.f(.fh), self.f(.fh), self.f(.tx));
        try self.fastTwo(self.f(.tx), self.f(.fl), self.f(.fl), self.f(.tx));
        try self.line("mov.b64 %rd{d}, %fd{d}", .{ self.d(.bits), self.f(.fl) });
        try self.line("and.b64 %rd{d}, %rd{d}, 0x{X:0>16}", .{ self.d(.extra), self.d(.bits), data.fraction_mask });
        try self.line("setp.eq.u64 %p{d}, %rd{d}, 0", .{ pred, self.d(.extra) });
        try self.line("mov.b64 %rd{d}, %fd{d}", .{ self.d(.absolute), self.f(.tx) });
        try self.line("shr.s64 %rd{d}, %rd{d}, 63", .{ self.d(.extra), self.d(.bits) });
        try self.line("shr.s64 %rd{d}, %rd{d}, 63", .{ self.d(.absolute), self.d(.absolute) });
        try self.line("xor.b64 %rd{d}, %rd{d}, %rd{d}", .{ self.d(.extra), self.d(.extra), self.d(.absolute) });
        try self.line("shl.b64 %rd{d}, %rd{d}, 1", .{ self.d(.extra), self.d(.extra) });
        try self.line("add.u64 %rd{d}, %rd{d}, 1", .{ self.d(.extra), self.d(.extra) });
        try self.line("@%p{d} add.u64 %rd{d}, %rd{d}, %rd{d}", .{ pred, self.d(.bits), self.d(.bits), self.d(.extra) });
        try self.line("mov.b64 %fd{d}, %rd{d}", .{ self.f(.fl), self.d(.bits) });
        try self.jump(.accurate_join);
        try self.label(.accurate_other);
        try self.mulDd(self.f(.fh), self.f(.fl), self.f(.th), self.f(.tl), self.f(.fh), self.f(.fl));
        try self.fastSum(self.f(.th), self.f(.tl), self.f(.fh), self.f(.fl), self.f(.fh), self.f(.fl));
        try self.label(.accurate_join);
        try self.fastTwo(self.f(.fh), self.f(.fl), self.f(.fh), self.f(.fl));
        try self.line("mov.b64 %rd{d}, %fd{d}", .{ self.d(.bits), self.f(.fl) });
        try self.line("add.u64 %rd{d}, %rd{d}, 2", .{ self.d(.bits), self.d(.bits) });
        try self.line("and.b64 %rd{d}, %rd{d}, 0x{X:0>16}", .{ self.d(.bits), self.d(.bits), data.fraction_mask });
        try self.line("setp.le.u64 %p{d}, %rd{d}, 2", .{ pred, self.d(.bits) });
        try self.when(0, .database);
        try self.jump(.accurate_scale);
        try self.label(.database);
        try self.emitDatabase();
        try self.label(.accurate_scale);
        try self.scale(self.f(.fh));
        try self.jump(.done);
    }

    fn emitDatabase(self: *Expansion) std.Io.Writer.Error!void {
        const pred = self.scratch.p[0];
        try self.line("mov.s64 %rd{d}, 0", .{self.d(.jt_a)});
        try self.line("mov.s64 %rd{d}, 50", .{self.d(.i0_b)});
        try self.label(.db_loop);
        try self.line("setp.gt.s64 %p{d}, %rd{d}, %rd{d}", .{ pred, self.d(.jt_a), self.d(.i0_b) });
        try self.when(0, .accurate_scale);
        try self.line("add.s64 %rd{d}, %rd{d}, %rd{d}", .{ self.d(.i1_m), self.d(.jt_a), self.d(.i0_b) });
        try self.line("shr.s64 %rd{d}, %rd{d}, 1", .{ self.d(.i1_m), self.d(.i1_m) });
        try self.line("shl.b64 %rd{d}, %rd{d}, 3", .{ self.d(.offset), self.d(.i1_m) });
        try self.line("mov.u64 %rd{d}, {s}", .{ self.d(.address), self.symbol });
        try self.line("add.u64 %rd{d}, %rd{d}, %rd{d}", .{ self.d(.address), self.d(.address), self.d(.offset) });
        try self.line("ld.const.u64 %rd{d}, [%rd{d}+{d}]", .{ self.d(.db_word), self.d(.address), data.db_byte_offset });
        try self.line("setp.lt.u64 %p{d}, %rd{d}, %rd{d}", .{ pred, self.d(.db_word), self.d(.input) });
        try self.when(0, .db_less);
        try self.line("setp.eq.u64 %p{d}, %rd{d}, %rd{d}", .{ pred, self.d(.db_word), self.d(.input) });
        try self.when(0, .db_found);
        try self.jump(.db_greater);
        try self.label(.db_less);
        try self.line("add.s64 %rd{d}, %rd{d}, 1", .{ self.d(.jt_a), self.d(.i1_m) });
        try self.jump(.db_loop);
        try self.label(.db_greater);
        try self.line("sub.s64 %rd{d}, %rd{d}, 1", .{ self.d(.i0_b), self.d(.i1_m) });
        try self.jump(.db_loop);
        try self.label(.db_found);
        try self.line("mov.u64 %rd{d}, {s}", .{ self.d(.address), self.symbol });
        try self.line("ld.const.u64 %rd{d}, [%rd{d}+{d}]", .{ self.d(.s), self.d(.address), data.s_byte_offset });
        try self.line("cvt.u32.u64 %r{d}, %rd{d}", .{ self.scratch.r[0], self.d(.i1_m) });
        try self.line("shr.b64 %rd{d}, %rd{d}, %r{d}", .{ self.d(.correction), self.d(.s), self.scratch.r[0] });
        try self.line("shl.b64 %rd{d}, %rd{d}, 63", .{ self.d(.correction), self.d(.correction) });
        try self.line("or.b64 %rd{d}, %rd{d}, 0x{X:0>16}", .{ self.d(.correction), self.d(.correction), data.tiny_threshold });
        try self.line("shr.u64 %rd{d}, %rd{d}, 5", .{ self.d(.offset), self.d(.i1_m) });
        try self.line("shl.b64 %rd{d}, %rd{d}, 3", .{ self.d(.offset), self.d(.offset) });
        try self.line("add.u64 %rd{d}, %rd{d}, %rd{d}", .{ self.d(.address), self.d(.address), self.d(.offset) });
        try self.line("ld.const.u64 %rd{d}, [%rd{d}+{d}]", .{ self.d(.target), self.d(.address), data.s2_byte_offset });
        try self.line("shl.b32 %r{d}, %r{d}, 1", .{ self.scratch.r[0], self.scratch.r[0] });
        try self.line("and.b32 %r{d}, %r{d}, 63", .{ self.scratch.r[0], self.scratch.r[0] });
        try self.line("shr.b64 %rd{d}, %rd{d}, %r{d}", .{ self.d(.target), self.d(.target), self.scratch.r[0] });
        try self.line("and.b64 %rd{d}, %rd{d}, 3", .{ self.d(.target), self.d(.target) });
        try self.line("mov.b64 %rd{d}, %fd{d}", .{ self.d(.bits), self.f(.fh) });
        try self.line("mov.s64 %rd{d}, -1", .{self.d(.k)});
        try self.label(.db_adjust);
        try self.line("add.u64 %rd{d}, %rd{d}, %rd{d}", .{ self.d(.candidate), self.d(.bits), self.d(.k) });
        try self.line("and.b64 %rd{d}, %rd{d}, 3", .{ self.d(.extra), self.d(.candidate) });
        try self.line("setp.eq.u64 %p{d}, %rd{d}, %rd{d}", .{ pred, self.d(.extra), self.d(.target) });
        try self.when(0, .db_corrected);
        try self.line("add.s64 %rd{d}, %rd{d}, 1", .{ self.d(.k), self.d(.k) });
        try self.jump(.db_adjust);
        try self.label(.db_corrected);
        try self.line("mov.b64 %fd{d}, %rd{d}", .{ self.f(.fh), self.d(.candidate) });
        try self.line("mov.b64 %fd{d}, %rd{d}", .{ self.f(.tx), self.d(.correction) });
        try self.binary("add", self.f(.fh), self.f(.fh), self.f(.tx));
        try self.jump(.accurate_scale);
    }
};

fn assertDistinct(registers: []const u32) void {
    for (registers, 0..) |register, index| {
        for (registers[index + 1 ..]) |other| std.debug.assert(register != other);
    }
}

fn fixtureRoundEven(value: f64) i64 {
    const lower = @floor(value);
    const integer: i64 = @intFromFloat(lower);
    const delta = value - lower;
    return integer + @as(i64, @intFromBool(delta > 0.5 or (delta == 0.5 and integer & 1 != 0)));
}

fn fixtureScratch(fd_base: u32, rd_base: u32, r_base: u32, p_base: u32) Scratch {
    var scratch: Scratch = undefined;
    for (&scratch.fd, 0..) |*value, index| value.* = fd_base + @as(u32, @intCast(index));
    for (&scratch.rd, 0..) |*value, index| value.* = rd_base + @as(u32, @intCast(index));
    scratch.r = .{r_base};
    scratch.p = .{ p_base, p_base + 1 };
    return scratch;
}

fn fixtureLabels(base: u32) Labels {
    var labels: Labels = undefined;
    for (&labels, 0..) |*value, index| value.* = base + @as(u32, @intCast(index));
    return labels;
}

fn fixtureExpansion(writer: *std.Io.Writer) Expansion {
    return .{ .writer = writer, .symbol = "__private_exp", .input = 1, .output = 2, .scratch = fixtureScratch(10, 20, 40, 50), .labels = fixtureLabels(100) };
}

const FixtureInstruction = struct {
    sources: u64 = 0,
    destination: u64 = 0,
    target: ?usize = null,
    conditional: bool = false,
};

fn fixtureRegister(token: []const u8) !u6 {
    if (std.mem.startsWith(u8, token, "%fd")) {
        const number = try std.fmt.parseInt(u32, token[3..], 10);
        if (number == 1 or number == 2) return @intCast(number - 1);
        try std.testing.expect(number >= 10 and number < 34);
        return @intCast(number - 10 + 2);
    }
    if (std.mem.startsWith(u8, token, "%rd")) {
        const number = try std.fmt.parseInt(u32, token[3..], 10);
        try std.testing.expect(number >= 20 and number < 36);
        return @intCast(number - 20 + 26);
    }
    if (std.mem.startsWith(u8, token, "%r")) {
        try std.testing.expectEqualStrings("%r40", token);
        return 42;
    }
    try std.testing.expect(std.mem.startsWith(u8, token, "%p"));
    const number = try std.fmt.parseInt(u32, token[2..], 10);
    try std.testing.expect(number >= 50 and number < 52);
    return @intCast(number - 50 + 43);
}

fn fixtureLabelNumber(token: []const u8) !usize {
    try std.testing.expect(std.mem.startsWith(u8, token, "L_exp_"));
    const value = try std.fmt.parseInt(usize, std.mem.trimEnd(u8, token[6..], ":;"), 10);
    try std.testing.expect(value >= 100 and value < 122);
    return value - 100;
}

fn auditFixtureControlFlow(text: []const u8) !void {
    var instructions: [1024]FixtureInstruction = undefined;
    var count: usize = 0;
    var label_positions: [label_count]?usize = @splat(null);
    var lines = std.mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |raw| {
        const line = std.mem.trim(u8, raw, " \t");
        if (std.mem.endsWith(u8, line, ":")) {
            const index = try fixtureLabelNumber(line);
            try std.testing.expect(label_positions[index] == null);
            label_positions[index] = count;
            continue;
        }
        var instruction: FixtureInstruction = .{};
        var tokens = std.mem.tokenizeAny(u8, line, " \t,;[]+");
        var opcode = tokens.next().?;
        if (opcode[0] == '@') {
            instruction.conditional = true;
            const predicate = std.mem.trimStart(u8, opcode[1..], "!");
            instruction.sources |= @as(u64, 1) << try fixtureRegister(predicate);
            opcode = tokens.next().?;
        }
        if (std.mem.eql(u8, opcode, "bra")) {
            instruction.target = try fixtureLabelNumber(tokens.next().?);
        } else {
            const destination = tokens.next().?;
            try std.testing.expect(destination[0] == '%');
            instruction.destination = @as(u64, 1) << try fixtureRegister(destination);
            while (tokens.next()) |operand| {
                if (operand[0] == '%') instruction.sources |= @as(u64, 1) << try fixtureRegister(operand);
            }
            try std.testing.expect(instruction.destination != 1);
            if (instruction.destination == @as(u64, 1) << 26) try std.testing.expectEqual(@as(usize, 0), count);
            if (instruction.destination == 2) {
                try std.testing.expect(tokens.next() == null);
                try std.testing.expect(!instruction.conditional);
            }
        }
        if (std.mem.indexOf(u8, opcode, ".f64") != null and
            (std.mem.startsWith(u8, opcode, "add") or std.mem.startsWith(u8, opcode, "sub") or
                std.mem.startsWith(u8, opcode, "mul") or std.mem.startsWith(u8, opcode, "fma")))
            try std.testing.expect(std.mem.indexOf(u8, opcode, ".rn.f64") != null);
        if (std.mem.startsWith(u8, opcode, "shl") or std.mem.startsWith(u8, opcode, "shr")) {
            const last = std.mem.lastIndexOf(u8, line, ", ").? + 2;
            const amount = std.mem.trimEnd(u8, line[last..], ";");
            if (amount[0] == '%') try std.testing.expectEqualStrings("%r40", amount);
        }
        instructions[count] = instruction;
        count += 1;
    }
    for (label_positions) |position| try std.testing.expect(position != null);
    try std.testing.expectEqual(count, label_positions[@backingInt(Label.done)].?);
    var reachable: [1025]bool = @splat(false);
    var incoming: [1025]u64 = @splat(0);
    reachable[0] = true;
    incoming[0] = 1;
    var changed = true;
    var iterations: usize = 0;
    while (changed) {
        changed = false;
        iterations += 1;
        try std.testing.expect(iterations <= 1025);
        for (instructions[0..count], 0..) |instruction, index| {
            if (!reachable[index]) continue;
            const after = incoming[index] | if (instruction.conditional) @as(u64, 0) else instruction.destination;
            var edges: [2]usize = undefined;
            var edge_count: usize = 0;
            if (instruction.target) |target| {
                edges[edge_count] = label_positions[target].?;
                edge_count += 1;
                if (instruction.conditional) {
                    edges[edge_count] = index + 1;
                    edge_count += 1;
                }
            } else {
                edges[edge_count] = index + 1;
                edge_count += 1;
            }
            for (edges[0..edge_count]) |edge| {
                const next = if (reachable[edge]) incoming[edge] & after else after;
                if (!reachable[edge] or next != incoming[edge]) changed = true;
                reachable[edge] = true;
                incoming[edge] = next;
            }
        }
    }
    for (instructions[0..count], 0..) |instruction, index| {
        try std.testing.expect(reachable[index]);
        try std.testing.expectEqual(instruction.sources, instruction.sources & incoming[index]);
        if (instruction.destination == 2) {
            const following = instructions[index + 1];
            try std.testing.expectEqual(@as(?usize, @backingInt(Label.done)), following.target);
            try std.testing.expect(!following.conditional);
        }
    }
    try std.testing.expect(reachable[count]);
    try std.testing.expect(incoming[count] & 2 != 0);
}

fn fixtureSection(text: []const u8, start: []const u8, end: []const u8) ![]const u8 {
    const first = std.mem.indexOf(u8, text, start) orelse return error.MissingSection;
    const last = std.mem.indexOfPos(u8, text, first + start.len, end) orelse return error.MissingSection;
    return text[first..last];
}

fn expectOrdered(text: []const u8, fragments: []const []const u8) !void {
    var offset: usize = 0;
    for (fragments) |fragment| {
        const start = std.mem.indexOfPos(u8, text, offset, fragment) orelse return error.MissingOperation;
        offset = start + fragment.len;
    }
}

fn fixtureSearch(word: u64) !?usize {
    var a: i64 = 0;
    var b: i64 = 50;
    var comparisons: usize = 0;
    while (a <= b) {
        const m: usize = @intCast((a + b) >> 1);
        try std.testing.expect(m < 51);
        try std.testing.expect(data.db_byte_offset + 8 * m <= 2448);
        comparisons += 1;
        try std.testing.expect(comparisons <= 6);
        if (data.db[m] < word) {
            a = @as(i64, @intCast(m)) + 1;
        } else if (data.db[m] == word) {
            return m;
        } else {
            b = @as(i64, @intCast(m)) - 1;
        }
    }
    return null;
}
