// Copyright (c) 2022 INRIA and CERN.
// Authors: Paul Zimmermann and Tom Hubrecht.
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
const data = @import("log_data.zig");

pub const scratch_f64_count = 15;
pub const scratch_u64_count = 56;
pub const scratch_u32_count = 3;
pub const scratch_pred_count = 4;
pub const label_count = 39;
pub const Scratch = struct {
    fd: [scratch_f64_count]u32,
    rd: [scratch_u64_count]u32,
    r: [scratch_u32_count]u32,
    p: [scratch_pred_count]u32,
};
pub const Labels = [label_count]u32;

pub fn writeConstants(writer: *std.Io.Writer, symbol: []const u8) std.Io.Writer.Error!void {
    try writer.print(".const .align 8 .b64 {s}[{d}] = {{\n", .{ symbol, data.word_count });
    for (data.constants, 0..) |word, index| try writer.print("    0x{X:0>16}{s}\n", .{ word, if (index + 1 == data.word_count) "" else "," });
    try writer.writeAll("};\n");
}

fn distinct(ids: []const u32) void {
    for (ids, 0..) |id, index| for (ids[index + 1 ..]) |other| std.debug.assert(id != other);
}

pub fn emitLog(writer: *std.Io.Writer, symbol: []const u8, input: u32, output: u32, scratch: Scratch, labels: Labels) std.Io.Writer.Error!void {
    distinct(&scratch.fd);
    distinct(&scratch.rd);
    distinct(&scratch.r);
    distinct(&scratch.p);
    distinct(&labels);
    std.debug.assert(input != output);
    for (scratch.fd) |fd| std.debug.assert(fd != input and fd != output);
    var cursor: usize = 0;
    while (cursor < body.len) {
        if (std.mem.startsWith(u8, body[cursor..], "LOG_DATA")) {
            try writer.writeAll(symbol);
            cursor += 8;
        } else if (std.mem.startsWith(u8, body[cursor..], "%input")) {
            try writer.print("%fd{d}", .{input});
            cursor += 6;
        } else if (std.mem.startsWith(u8, body[cursor..], "%output")) {
            try writer.print("%fd{d}", .{output});
            cursor += 7;
        } else if (body[cursor] == '%') {
            const start = cursor;
            cursor += 1;
            while (std.ascii.isAlphabetic(body[cursor])) cursor += 1;
            const kind = body[start + 1 .. cursor];
            const digits = cursor;
            while (std.ascii.isDigit(body[cursor])) cursor += 1;
            const index = std.fmt.parseInt(usize, body[digits..cursor], 10) catch unreachable;
            const ids: []const u32 = if (std.mem.eql(u8, kind, "fd")) &scratch.fd else if (std.mem.eql(u8, kind, "rd")) &scratch.rd else if (std.mem.eql(u8, kind, "r")) &scratch.r else &scratch.p;
            try writer.print("%{s}{d}", .{ kind, ids[index] });
        } else if (std.mem.startsWith(u8, body[cursor..], "L_log_")) {
            cursor += 6;
            const start = cursor;
            while (std.ascii.isDigit(body[cursor])) cursor += 1;
            const index = std.fmt.parseInt(usize, body[start..cursor], 10) catch unreachable;
            try writer.print("L_log_{d}", .{labels[index]});
        } else if (body[cursor] == '#') {
            cursor += 1;
            const start = cursor;
            while (std.ascii.isAlphanumeric(body[cursor]) or body[cursor] == '_') cursor += 1;
            const name = body[start..cursor];
            var found = false;
            inline for (immediates) |item| {
                if (std.mem.eql(u8, name, item.name)) {
                    try writer.print("{X:0>16}", .{item.word});
                    found = true;
                }
            }
            std.debug.assert(found);
        } else {
            try writer.writeByte(body[cursor]);
            cursor += 1;
        }
    }
}

const body =
    \\    mov.b64 %rd0, %input;
    \\    and.b64 %rd1, %rd0, 0x#absolute_mask;
    \\    setp.eq.u64 %p0, %rd1, 0;
    \\    @%p0 bra L_log_0;
    \\    setp.gt.u64 %p0, %rd1, 0x#infinity;
    \\    @%p0 bra L_log_1;
    \\    setp.ge.u64 %p0, %rd0, 0x#sign_mask;
    \\    @%p0 bra L_log_1;
    \\    setp.eq.u64 %p0, %rd1, 0x#infinity;
    \\    @%p0 bra L_log_2;
    \\    setp.eq.u64 %p0, %rd1, 0x#one;
    \\    @%p0 bra L_log_3;
    \\    shr.u64 %rd2, %rd1, 52;
    \\    setp.ne.u64 %p0, %rd2, 0;
    \\    @%p0 bra L_log_4;
    \\    mov.b64 %fd1, %rd1;
    \\    mul.rn.f64 %fd1, %fd1, 0d#raise_subnormal;
    \\    mov.b64 %rd1, %fd1;
    \\    shr.u64 %rd2, %rd1, 52;
    \\    sub.s64 %rd2, %rd2, 52;
    \\L_log_4:
    \\    sub.s64 %rd2, %rd2, 1023;
    \\    and.b64 %rd3, %rd1, 0x#fraction_mask;
    \\    or.b64 %rd1, %rd3, 0x#one;
    \\    or.b64 %rd3, %rd3, 0x#implicit_one;
    \\    setp.ge.u64 %p0, %rd3, 0x#sqrt2_fast;
    \\    selp.b64 %rd35, 1, 0, %p0;
    \\    add.s64 %rd2, %rd2, %rd35;
    \\    selp.u32 %r0, 44, 43, %p0;
    \\    shr.u64 %rd4, %rd3, %r0;
    \\    sub.u64 %rd4, %rd4, 362;
    \\    mov.b64 %fd1, %rd1;
    \\    selp.f64 %fd12, 0d#half, 0d#one, %p0;
    \\    mul.rn.f64 %fd1, %fd1, %fd12;
    \\    shl.b64 %rd6, %rd4, 3;
    \\    mov.u64 %rd5, LOG_DATA;
    \\    add.u64 %rd5, %rd5, %rd6;
    \\    ld.const.f64 %fd4, [%rd5];
    \\    shl.b64 %rd6, %rd4, 4;
    \\    mov.u64 %rd5, LOG_DATA;
    \\    add.u64 %rd5, %rd5, %rd6;
    \\    ld.const.f64 %fd5, [%rd5+2904];
    \\    ld.const.f64 %fd6, [%rd5+2912];
    \\    fma.rn.f64 %fd2, %fd4, %fd1, 0d#negative_one;
    \\    mul.rn.f64 %fd3, %fd2, %fd2;
    \\    fma.rn.f64 %fd8, 0d#polynomial5, %fd2, 0d#polynomial4;
    \\    fma.rn.f64 %fd9, 0d#polynomial3, %fd2, 0d#polynomial2;
    \\    fma.rn.f64 %fd7, %fd8, %fd3, %fd9;
    \\    fma.rn.f64 %fd7, %fd7, %fd2, 0d#polynomial1;
    \\    mul.rn.f64 %fd7, %fd7, %fd3;
    \\    cvt.rn.f64.s64 %fd0, %rd2;
    \\    fma.rn.f64 %fd12, %fd0, 0d#ln2_high, %fd5;
    \\    add.rn.f64 %fd10, %fd12, %fd2;
    \\    sub.rn.f64 %fd11, %fd10, %fd12;
    \\    sub.rn.f64 %fd11, %fd2, %fd11;
    \\    add.rn.f64 %fd11, %fd11, %fd6;
    \\    add.rn.f64 %fd11, %fd7, %fd11;
    \\    fma.rn.f64 %fd11, %fd0, 0d#ln2_low, %fd11;
    \\    sub.rn.f64 %fd12, %fd11, 0d#error_bound;
    \\    add.rn.f64 %fd13, %fd10, %fd12;
    \\    add.rn.f64 %fd12, %fd11, 0d#error_bound;
    \\    add.rn.f64 %fd14, %fd10, %fd12;
    \\    setp.ne.f64 %p0, %fd13, %fd14;
    \\    @%p0 bra L_log_5;
    \\    mov.b64 %output, %fd13;
    \\    bra L_log_6;
    \\L_log_5:
    \\    shr.u64 %rd2, %rd0, 52;
    \\    and.b64 %rd3, %rd0, 0x#fraction_mask;
    \\    setp.ne.u64 %p0, %rd2, 0;
    \\    selp.b64 %rd35, 0x#implicit_one, 0, %p0;
    \\    add.u64 %rd3, %rd3, %rd35;
    \\    sub.s64 %rd2, %rd2, 1023;
    \\    clz.b64 %r0, %rd3;
    \\    shl.b64 %rd7, %rd3, %r0;
    \\    mov.b64 %rd8, 0;
    \\    mov.b64 %rd10, 0;
    \\    sub.u32 %r1, %r0, 12;
    \\    setp.gt.u32 %p0, %r0, 11;
    \\    selp.u32 %r1, %r1, 0, %p0;
    \\    cvt.u64.u32 %rd35, %r1;
    \\    sub.s64 %rd9, %rd2, %rd35;
    \\    mov.b64 %rd2, %rd9;
    \\    shr.u64 %rd4, %rd7, 55;
    \\    setp.gt.u64 %p0, %rd7, 0x#sqrt2_accurate;
    \\    @%p0 add.s64 %rd2, %rd2, 1;
    \\    @%p0 shr.u64 %rd4, %rd4, 1;
    \\    sub.s64 %rd9, %rd9, %rd2;
    \\    sub.u64 %rd4, %rd4, 128;
    \\    shl.b64 %rd6, %rd4, 5;
    \\    mov.u64 %rd5, LOG_DATA;
    \\    add.u64 %rd5, %rd5, %rd6;
    \\    ld.const.u64 %rd23, [%rd5+8760];
    \\    ld.const.u64 %rd24, [%rd5+8768];
    \\    ld.const.u64 %rd25, [%rd5+8776];
    \\    ld.const.u64 %rd26, [%rd5+8784];
    \\    mov.b64 %rd27, %rd7;
    \\    mov.b64 %rd28, %rd8;
    \\    mov.b64 %rd29, %rd9;
    \\    mov.b64 %rd30, %rd10;
    \\    mov.b64 %rd31, %rd23;
    \\    mov.b64 %rd32, %rd24;
    \\    mov.b64 %rd33, %rd25;
    \\    mov.b64 %rd34, %rd26;
    \\    mul.lo.u64 %rd35, %rd27, %rd31;
    \\    mul.hi.u64 %rd36, %rd27, %rd31;
    \\    mul.lo.u64 %rd37, %rd27, %rd32;
    \\    mul.hi.u64 %rd38, %rd27, %rd32;
    \\    mul.lo.u64 %rd39, %rd28, %rd31;
    \\    mul.hi.u64 %rd40, %rd28, %rd31;
    \\    add.cc.u64 %rd42, %rd37, %rd39;
    \\    addc.cc.u64 %rd41, %rd38, %rd40;
    \\    addc.u64 %rd43, 0, 0;
    \\    add.u64 %rd36, %rd36, %rd43;
    \\    add.cc.u64 %rd35, %rd35, %rd41;
    \\    addc.cc.u64 %rd36, %rd36, 0;
    \\    shr.u64 %rd43, %rd36, 63;
    \\    xor.b64 %rd43, %rd43, 1;
    \\    cvt.u32.u64 %r0, %rd43;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shl.b64 %rd51, %rd36, %r0;
    \\    shr.b64 %rd52, %rd35, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shl.b64 %rd53, %rd35, %r0;
    \\    shl.b64 %rd54, %rd35, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd36, %rd54, %rd51, %p3;
    \\    selp.b64 %rd35, 0, %rd53, %p3;
    \\    shr.u64 %rd44, %rd42, 63;
    \\    add.cc.u64 %rd35, %rd35, %rd44;
    \\    addc.cc.u64 %rd36, %rd36, 0;
    \\    add.s64 %rd45, %rd29, %rd33;
    \\    sub.s64 %rd45, %rd45, %rd43;
    \\    add.s64 %rd45, %rd45, 1;
    \\    xor.b64 %rd46, %rd30, %rd34;
    \\    mov.b64 %rd11, %rd36;
    \\    mov.b64 %rd12, %rd35;
    \\    mov.b64 %rd13, %rd45;
    \\    mov.b64 %rd14, %rd46;
    \\    mov.u64 %rd5, LOG_DATA;
    \\    ld.const.u64 %rd23, [%rd5+24536];
    \\    ld.const.u64 %rd24, [%rd5+24544];
    \\    ld.const.u64 %rd25, [%rd5+24552];
    \\    ld.const.u64 %rd26, [%rd5+24560];
    \\    mov.b64 %rd27, %rd23;
    \\    mov.b64 %rd28, %rd24;
    \\    mov.b64 %rd29, %rd25;
    \\    mov.b64 %rd30, %rd26;
    \\    mov.b64 %rd31, %rd11;
    \\    mov.b64 %rd32, %rd12;
    \\    mov.b64 %rd33, %rd13;
    \\    mov.b64 %rd34, %rd14;
    \\    or.b64 %rd35, %rd27, %rd28;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_7;
    \\    or.b64 %rd35, %rd31, %rd32;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_8;
    \\    setp.lt.s64 %p0, %rd29, %rd33;
    \\    setp.eq.s64 %p1, %rd29, %rd33;
    \\    setp.lt.u64 %p2, %rd27, %rd31;
    \\    and.pred %p2, %p1, %p2;
    \\    or.pred %p0, %p0, %p2;
    \\    setp.eq.u64 %p2, %rd27, %rd31;
    \\    and.pred %p1, %p1, %p2;
    \\    setp.lt.u64 %p2, %rd28, %rd32;
    \\    and.pred %p2, %p1, %p2;
    \\    or.pred %p0, %p0, %p2;
    \\    mov.b64 %rd35, %rd27;
    \\    selp.b64 %rd27, %rd31, %rd27, %p0;
    \\    selp.b64 %rd31, %rd35, %rd31, %p0;
    \\    mov.b64 %rd35, %rd28;
    \\    selp.b64 %rd28, %rd32, %rd28, %p0;
    \\    selp.b64 %rd32, %rd35, %rd32, %p0;
    \\    mov.b64 %rd35, %rd29;
    \\    selp.b64 %rd29, %rd33, %rd29, %p0;
    \\    selp.b64 %rd33, %rd35, %rd33, %p0;
    \\    mov.b64 %rd35, %rd30;
    \\    selp.b64 %rd30, %rd34, %rd30, %p0;
    \\    selp.b64 %rd34, %rd35, %rd34, %p0;
    \\    setp.eq.s64 %p0, %rd29, %rd33;
    \\    setp.eq.u64 %p1, %rd27, %rd31;
    \\    and.pred %p0, %p0, %p1;
    \\    setp.eq.u64 %p1, %rd28, %rd32;
    \\    and.pred %p0, %p0, %p1;
    \\    @%p0 bra L_log_9;
    \\    sub.s64 %rd35, %rd29, %rd33;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_10;
    \\    sub.u64 %rd36, %rd35, 1;
    \\    mov.b64 %rd37, %rd31;
    \\    mov.b64 %rd38, %rd32;
    \\    cvt.u32.u64 %r0, %rd36;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd38, %r0;
    \\    shl.b64 %rd52, %rd37, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd37, %r0;
    \\    shr.b64 %rd54, %rd37, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd38, %rd54, %rd51, %p3;
    \\    selp.b64 %rd37, 0, %rd53, %p3;
    \\    and.b64 %rd38, %rd38, 1;
    \\    setp.le.u64 %p0, %rd35, 128;
    \\    selp.b64 %rd38, %rd38, 0, %p0;
    \\    add.cc.u64 %rd32, %rd32, %rd38;
    \\    addc.cc.u64 %rd31, %rd31, 0;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd32, %r0;
    \\    shl.b64 %rd52, %rd31, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd31, %r0;
    \\    shr.b64 %rd54, %rd31, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd32, %rd54, %rd51, %p3;
    \\    selp.b64 %rd31, 0, %rd53, %p3;
    \\L_log_10:
    \\    xor.b64 %rd35, %rd30, %rd34;
    \\    setp.ne.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_11;
    \\    add.cc.u64 %rd38, %rd28, %rd32;
    \\    addc.cc.u64 %rd37, %rd27, %rd31;
    \\    addc.u64 %rd39, 0, 0;
    \\    setp.eq.u64 %p0, %rd39, 0;
    \\    @%p0 bra L_log_12;
    \\    and.b64 %rd35, %rd38, 1;
    \\    add.cc.u64 %rd38, %rd38, %rd35;
    \\    addc.cc.u64 %rd37, %rd37, 0;
    \\    mov.b64 %rd35, 1;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd38, %r0;
    \\    shl.b64 %rd52, %rd37, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd37, %r0;
    \\    shr.b64 %rd54, %rd37, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd38, %rd54, %rd51, %p3;
    \\    selp.b64 %rd37, 0, %rd53, %p3;
    \\    or.b64 %rd37, %rd37, 0x#sign_mask;
    \\    add.s64 %rd29, %rd29, 1;
    \\    bra L_log_12;
    \\L_log_11:
    \\    sub.cc.u64 %rd38, %rd28, %rd32;
    \\    subc.u64 %rd37, %rd27, %rd31;
    \\L_log_12:
    \\    clz.b64 %r0, %rd37;
    \\    clz.b64 %r1, %rd38;
    \\    add.u32 %r1, %r1, 64;
    \\    setp.ne.u64 %p0, %rd37, 0;
    \\    selp.u32 %r0, %r0, %r1, %p0;
    \\    cvt.u64.u32 %rd35, %r0;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shl.b64 %rd51, %rd37, %r0;
    \\    shr.b64 %rd52, %rd38, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shl.b64 %rd53, %rd38, %r0;
    \\    shl.b64 %rd54, %rd38, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd37, %rd54, %rd51, %p3;
    \\    selp.b64 %rd38, 0, %rd53, %p3;
    \\    mov.b64 %rd27, %rd37;
    \\    mov.b64 %rd28, %rd38;
    \\    sub.s64 %rd29, %rd29, %rd35;
    \\    bra L_log_8;
    \\L_log_9:
    \\    xor.b64 %rd35, %rd30, %rd34;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 add.s64 %rd29, %rd29, 1;
    \\    @!%p0 mov.b64 %rd27, 0;
    \\    @!%p0 mov.b64 %rd28, 0;
    \\    @!%p0 mov.b64 %rd29, 0;
    \\    @!%p0 mov.b64 %rd30, 0;
    \\L_log_8:
    \\    mov.b64 %rd11, %rd27;
    \\    mov.b64 %rd12, %rd28;
    \\    mov.b64 %rd13, %rd29;
    \\    mov.b64 %rd14, %rd30;
    \\    bra L_log_13;
    \\L_log_7:
    \\    mov.b64 %rd11, %rd31;
    \\    mov.b64 %rd12, %rd32;
    \\    mov.b64 %rd13, %rd33;
    \\    mov.b64 %rd14, %rd34;
    \\L_log_13:
    \\    mov.u64 %rd5, LOG_DATA;
    \\    ld.const.u64 %rd23, [%rd5+24568];
    \\    ld.const.u64 %rd24, [%rd5+24576];
    \\    ld.const.u64 %rd25, [%rd5+24584];
    \\    ld.const.u64 %rd26, [%rd5+24592];
    \\    mov.b64 %rd27, %rd23;
    \\    mov.b64 %rd28, %rd24;
    \\    mov.b64 %rd29, %rd25;
    \\    mov.b64 %rd30, %rd26;
    \\    setp.eq.s64 %p0, %rd2, 0;
    \\    @%p0 bra L_log_14;
    \\    neg.s64 %rd35, %rd2;
    \\    setp.lt.s64 %p0, %rd2, 0;
    \\    selp.b64 %rd35, %rd35, %rd2, %p0;
    \\    selp.b64 %rd46, 1, 0, %p0;
    \\    xor.b64 %rd46, %rd46, %rd30;
    \\    mul.lo.u64 %rd36, %rd27, %rd35;
    \\    mul.hi.u64 %rd37, %rd27, %rd35;
    \\    clz.b64 %r0, %rd37;
    \\    cvt.u64.u32 %rd38, %r0;
    \\    cvt.u32.u64 %r0, %rd38;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shl.b64 %rd51, %rd37, %r0;
    \\    shr.b64 %rd52, %rd36, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shl.b64 %rd53, %rd36, %r0;
    \\    shl.b64 %rd54, %rd36, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd37, %rd54, %rd51, %p3;
    \\    selp.b64 %rd36, 0, %rd53, %p3;
    \\    mul.lo.u64 %rd39, %rd28, %rd35;
    \\    mul.hi.u64 %rd40, %rd28, %rd35;
    \\    sub.u64 %rd41, %rd38, 1;
    \\    cvt.u32.u64 %r0, %rd41;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shl.b64 %rd51, %rd40, %r0;
    \\    shr.b64 %rd52, %rd39, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shl.b64 %rd53, %rd39, %r0;
    \\    shl.b64 %rd54, %rd39, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd40, %rd54, %rd51, %p3;
    \\    selp.b64 %rd39, 0, %rd53, %p3;
    \\    mov.b64 %rd41, 63;
    \\    cvt.u32.u64 %r0, %rd41;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd39, %r0;
    \\    shl.b64 %rd52, %rd40, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd40, %r0;
    \\    shr.b64 %rd54, %rd40, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd39, %rd54, %rd51, %p3;
    \\    selp.b64 %rd40, 0, %rd53, %p3;
    \\    add.cc.u64 %rd36, %rd36, %rd39;
    \\    addc.cc.u64 %rd37, %rd37, %rd40;
    \\    addc.u64 %rd42, 0, 0;
    \\    setp.eq.u64 %p0, %rd42, 0;
    \\    @%p0 bra L_log_15;
    \\    and.b64 %rd41, %rd36, 1;
    \\    add.cc.u64 %rd36, %rd36, %rd41;
    \\    addc.cc.u64 %rd37, %rd37, 0;
    \\    mov.b64 %rd41, 1;
    \\    cvt.u32.u64 %r0, %rd41;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd36, %r0;
    \\    shl.b64 %rd52, %rd37, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd37, %r0;
    \\    shr.b64 %rd54, %rd37, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd36, %rd54, %rd51, %p3;
    \\    selp.b64 %rd37, 0, %rd53, %p3;
    \\    or.b64 %rd37, %rd37, 0x#sign_mask;
    \\    sub.u64 %rd38, %rd38, 1;
    \\L_log_15:
    \\    add.s64 %rd45, %rd29, 64;
    \\    sub.s64 %rd45, %rd45, %rd38;
    \\    mov.b64 %rd15, %rd37;
    \\    mov.b64 %rd16, %rd36;
    \\    mov.b64 %rd17, %rd45;
    \\    mov.b64 %rd18, %rd46;
    \\    bra L_log_16;
    \\L_log_14:
    \\    mov.b64 %rd15, 0;
    \\    mov.b64 %rd16, 0;
    \\    mov.b64 %rd17, 0;
    \\    mov.b64 %rd18, 0;
    \\L_log_16:
    \\    mov.u64 %rd5, LOG_DATA;
    \\    ld.const.u64 %rd19, [%rd5+24120];
    \\    ld.const.u64 %rd20, [%rd5+24128];
    \\    ld.const.u64 %rd21, [%rd5+24136];
    \\    ld.const.u64 %rd22, [%rd5+24144];
    \\    mov.b64 %rd55, 1;
    \\L_log_17:
    \\    mov.b64 %rd27, %rd11;
    \\    mov.b64 %rd28, %rd12;
    \\    mov.b64 %rd29, %rd13;
    \\    mov.b64 %rd30, %rd14;
    \\    mov.b64 %rd31, %rd19;
    \\    mov.b64 %rd32, %rd20;
    \\    mov.b64 %rd33, %rd21;
    \\    mov.b64 %rd34, %rd22;
    \\    mul.lo.u64 %rd35, %rd27, %rd31;
    \\    mul.hi.u64 %rd36, %rd27, %rd31;
    \\    mul.lo.u64 %rd37, %rd27, %rd32;
    \\    mul.hi.u64 %rd38, %rd27, %rd32;
    \\    mul.lo.u64 %rd39, %rd28, %rd31;
    \\    mul.hi.u64 %rd40, %rd28, %rd31;
    \\    add.cc.u64 %rd42, %rd37, %rd39;
    \\    addc.cc.u64 %rd41, %rd38, %rd40;
    \\    addc.u64 %rd43, 0, 0;
    \\    add.u64 %rd36, %rd36, %rd43;
    \\    add.cc.u64 %rd35, %rd35, %rd41;
    \\    addc.cc.u64 %rd36, %rd36, 0;
    \\    shr.u64 %rd43, %rd36, 63;
    \\    xor.b64 %rd43, %rd43, 1;
    \\    cvt.u32.u64 %r0, %rd43;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shl.b64 %rd51, %rd36, %r0;
    \\    shr.b64 %rd52, %rd35, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shl.b64 %rd53, %rd35, %r0;
    \\    shl.b64 %rd54, %rd35, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd36, %rd54, %rd51, %p3;
    \\    selp.b64 %rd35, 0, %rd53, %p3;
    \\    shr.u64 %rd44, %rd42, 63;
    \\    add.cc.u64 %rd35, %rd35, %rd44;
    \\    addc.cc.u64 %rd36, %rd36, 0;
    \\    add.s64 %rd45, %rd29, %rd33;
    \\    sub.s64 %rd45, %rd45, %rd43;
    \\    add.s64 %rd45, %rd45, 1;
    \\    xor.b64 %rd46, %rd30, %rd34;
    \\    mov.b64 %rd19, %rd36;
    \\    mov.b64 %rd20, %rd35;
    \\    mov.b64 %rd21, %rd45;
    \\    mov.b64 %rd22, %rd46;
    \\    shl.b64 %rd6, %rd55, 5;
    \\    mov.u64 %rd5, LOG_DATA;
    \\    add.u64 %rd5, %rd5, %rd6;
    \\    ld.const.u64 %rd23, [%rd5+24120];
    \\    ld.const.u64 %rd24, [%rd5+24128];
    \\    ld.const.u64 %rd25, [%rd5+24136];
    \\    ld.const.u64 %rd26, [%rd5+24144];
    \\    mov.b64 %rd27, %rd23;
    \\    mov.b64 %rd28, %rd24;
    \\    mov.b64 %rd29, %rd25;
    \\    mov.b64 %rd30, %rd26;
    \\    mov.b64 %rd31, %rd19;
    \\    mov.b64 %rd32, %rd20;
    \\    mov.b64 %rd33, %rd21;
    \\    mov.b64 %rd34, %rd22;
    \\    or.b64 %rd35, %rd27, %rd28;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_18;
    \\    or.b64 %rd35, %rd31, %rd32;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_19;
    \\    setp.lt.s64 %p0, %rd29, %rd33;
    \\    setp.eq.s64 %p1, %rd29, %rd33;
    \\    setp.lt.u64 %p2, %rd27, %rd31;
    \\    and.pred %p2, %p1, %p2;
    \\    or.pred %p0, %p0, %p2;
    \\    setp.eq.u64 %p2, %rd27, %rd31;
    \\    and.pred %p1, %p1, %p2;
    \\    setp.lt.u64 %p2, %rd28, %rd32;
    \\    and.pred %p2, %p1, %p2;
    \\    or.pred %p0, %p0, %p2;
    \\    mov.b64 %rd35, %rd27;
    \\    selp.b64 %rd27, %rd31, %rd27, %p0;
    \\    selp.b64 %rd31, %rd35, %rd31, %p0;
    \\    mov.b64 %rd35, %rd28;
    \\    selp.b64 %rd28, %rd32, %rd28, %p0;
    \\    selp.b64 %rd32, %rd35, %rd32, %p0;
    \\    mov.b64 %rd35, %rd29;
    \\    selp.b64 %rd29, %rd33, %rd29, %p0;
    \\    selp.b64 %rd33, %rd35, %rd33, %p0;
    \\    mov.b64 %rd35, %rd30;
    \\    selp.b64 %rd30, %rd34, %rd30, %p0;
    \\    selp.b64 %rd34, %rd35, %rd34, %p0;
    \\    setp.eq.s64 %p0, %rd29, %rd33;
    \\    setp.eq.u64 %p1, %rd27, %rd31;
    \\    and.pred %p0, %p0, %p1;
    \\    setp.eq.u64 %p1, %rd28, %rd32;
    \\    and.pred %p0, %p0, %p1;
    \\    @%p0 bra L_log_20;
    \\    sub.s64 %rd35, %rd29, %rd33;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_21;
    \\    sub.u64 %rd36, %rd35, 1;
    \\    mov.b64 %rd37, %rd31;
    \\    mov.b64 %rd38, %rd32;
    \\    cvt.u32.u64 %r0, %rd36;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd38, %r0;
    \\    shl.b64 %rd52, %rd37, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd37, %r0;
    \\    shr.b64 %rd54, %rd37, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd38, %rd54, %rd51, %p3;
    \\    selp.b64 %rd37, 0, %rd53, %p3;
    \\    and.b64 %rd38, %rd38, 1;
    \\    setp.le.u64 %p0, %rd35, 128;
    \\    selp.b64 %rd38, %rd38, 0, %p0;
    \\    add.cc.u64 %rd32, %rd32, %rd38;
    \\    addc.cc.u64 %rd31, %rd31, 0;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd32, %r0;
    \\    shl.b64 %rd52, %rd31, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd31, %r0;
    \\    shr.b64 %rd54, %rd31, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd32, %rd54, %rd51, %p3;
    \\    selp.b64 %rd31, 0, %rd53, %p3;
    \\L_log_21:
    \\    xor.b64 %rd35, %rd30, %rd34;
    \\    setp.ne.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_22;
    \\    add.cc.u64 %rd38, %rd28, %rd32;
    \\    addc.cc.u64 %rd37, %rd27, %rd31;
    \\    addc.u64 %rd39, 0, 0;
    \\    setp.eq.u64 %p0, %rd39, 0;
    \\    @%p0 bra L_log_23;
    \\    and.b64 %rd35, %rd38, 1;
    \\    add.cc.u64 %rd38, %rd38, %rd35;
    \\    addc.cc.u64 %rd37, %rd37, 0;
    \\    mov.b64 %rd35, 1;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd38, %r0;
    \\    shl.b64 %rd52, %rd37, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd37, %r0;
    \\    shr.b64 %rd54, %rd37, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd38, %rd54, %rd51, %p3;
    \\    selp.b64 %rd37, 0, %rd53, %p3;
    \\    or.b64 %rd37, %rd37, 0x#sign_mask;
    \\    add.s64 %rd29, %rd29, 1;
    \\    bra L_log_23;
    \\L_log_22:
    \\    sub.cc.u64 %rd38, %rd28, %rd32;
    \\    subc.u64 %rd37, %rd27, %rd31;
    \\L_log_23:
    \\    clz.b64 %r0, %rd37;
    \\    clz.b64 %r1, %rd38;
    \\    add.u32 %r1, %r1, 64;
    \\    setp.ne.u64 %p0, %rd37, 0;
    \\    selp.u32 %r0, %r0, %r1, %p0;
    \\    cvt.u64.u32 %rd35, %r0;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shl.b64 %rd51, %rd37, %r0;
    \\    shr.b64 %rd52, %rd38, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shl.b64 %rd53, %rd38, %r0;
    \\    shl.b64 %rd54, %rd38, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd37, %rd54, %rd51, %p3;
    \\    selp.b64 %rd38, 0, %rd53, %p3;
    \\    mov.b64 %rd27, %rd37;
    \\    mov.b64 %rd28, %rd38;
    \\    sub.s64 %rd29, %rd29, %rd35;
    \\    bra L_log_19;
    \\L_log_20:
    \\    xor.b64 %rd35, %rd30, %rd34;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 add.s64 %rd29, %rd29, 1;
    \\    @!%p0 mov.b64 %rd27, 0;
    \\    @!%p0 mov.b64 %rd28, 0;
    \\    @!%p0 mov.b64 %rd29, 0;
    \\    @!%p0 mov.b64 %rd30, 0;
    \\L_log_19:
    \\    mov.b64 %rd19, %rd27;
    \\    mov.b64 %rd20, %rd28;
    \\    mov.b64 %rd21, %rd29;
    \\    mov.b64 %rd22, %rd30;
    \\    bra L_log_24;
    \\L_log_18:
    \\    mov.b64 %rd19, %rd31;
    \\    mov.b64 %rd20, %rd32;
    \\    mov.b64 %rd21, %rd33;
    \\    mov.b64 %rd22, %rd34;
    \\L_log_24:
    \\    add.u64 %rd55, %rd55, 1;
    \\    setp.le.u64 %p0, %rd55, 12;
    \\    @%p0 bra L_log_17;
    \\    mov.b64 %rd27, %rd11;
    \\    mov.b64 %rd28, %rd12;
    \\    mov.b64 %rd29, %rd13;
    \\    mov.b64 %rd30, %rd14;
    \\    mov.b64 %rd31, %rd19;
    \\    mov.b64 %rd32, %rd20;
    \\    mov.b64 %rd33, %rd21;
    \\    mov.b64 %rd34, %rd22;
    \\    mul.lo.u64 %rd35, %rd27, %rd31;
    \\    mul.hi.u64 %rd36, %rd27, %rd31;
    \\    mul.lo.u64 %rd37, %rd27, %rd32;
    \\    mul.hi.u64 %rd38, %rd27, %rd32;
    \\    mul.lo.u64 %rd39, %rd28, %rd31;
    \\    mul.hi.u64 %rd40, %rd28, %rd31;
    \\    add.cc.u64 %rd42, %rd37, %rd39;
    \\    addc.cc.u64 %rd41, %rd38, %rd40;
    \\    addc.u64 %rd43, 0, 0;
    \\    add.u64 %rd36, %rd36, %rd43;
    \\    add.cc.u64 %rd35, %rd35, %rd41;
    \\    addc.cc.u64 %rd36, %rd36, 0;
    \\    shr.u64 %rd43, %rd36, 63;
    \\    xor.b64 %rd43, %rd43, 1;
    \\    cvt.u32.u64 %r0, %rd43;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shl.b64 %rd51, %rd36, %r0;
    \\    shr.b64 %rd52, %rd35, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shl.b64 %rd53, %rd35, %r0;
    \\    shl.b64 %rd54, %rd35, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd36, %rd54, %rd51, %p3;
    \\    selp.b64 %rd35, 0, %rd53, %p3;
    \\    shr.u64 %rd44, %rd42, 63;
    \\    add.cc.u64 %rd35, %rd35, %rd44;
    \\    addc.cc.u64 %rd36, %rd36, 0;
    \\    add.s64 %rd45, %rd29, %rd33;
    \\    sub.s64 %rd45, %rd45, %rd43;
    \\    add.s64 %rd45, %rd45, 1;
    \\    xor.b64 %rd46, %rd30, %rd34;
    \\    mov.b64 %rd19, %rd36;
    \\    mov.b64 %rd20, %rd35;
    \\    mov.b64 %rd21, %rd45;
    \\    mov.b64 %rd22, %rd46;
    \\    shl.b64 %rd6, %rd4, 5;
    \\    mov.u64 %rd5, LOG_DATA;
    \\    add.u64 %rd5, %rd5, %rd6;
    \\    ld.const.u64 %rd23, [%rd5+16440];
    \\    ld.const.u64 %rd24, [%rd5+16448];
    \\    ld.const.u64 %rd25, [%rd5+16456];
    \\    ld.const.u64 %rd26, [%rd5+16464];
    \\    mov.b64 %rd27, %rd23;
    \\    mov.b64 %rd28, %rd24;
    \\    mov.b64 %rd29, %rd25;
    \\    mov.b64 %rd30, %rd26;
    \\    mov.b64 %rd31, %rd19;
    \\    mov.b64 %rd32, %rd20;
    \\    mov.b64 %rd33, %rd21;
    \\    mov.b64 %rd34, %rd22;
    \\    or.b64 %rd35, %rd27, %rd28;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_25;
    \\    or.b64 %rd35, %rd31, %rd32;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_26;
    \\    setp.lt.s64 %p0, %rd29, %rd33;
    \\    setp.eq.s64 %p1, %rd29, %rd33;
    \\    setp.lt.u64 %p2, %rd27, %rd31;
    \\    and.pred %p2, %p1, %p2;
    \\    or.pred %p0, %p0, %p2;
    \\    setp.eq.u64 %p2, %rd27, %rd31;
    \\    and.pred %p1, %p1, %p2;
    \\    setp.lt.u64 %p2, %rd28, %rd32;
    \\    and.pred %p2, %p1, %p2;
    \\    or.pred %p0, %p0, %p2;
    \\    mov.b64 %rd35, %rd27;
    \\    selp.b64 %rd27, %rd31, %rd27, %p0;
    \\    selp.b64 %rd31, %rd35, %rd31, %p0;
    \\    mov.b64 %rd35, %rd28;
    \\    selp.b64 %rd28, %rd32, %rd28, %p0;
    \\    selp.b64 %rd32, %rd35, %rd32, %p0;
    \\    mov.b64 %rd35, %rd29;
    \\    selp.b64 %rd29, %rd33, %rd29, %p0;
    \\    selp.b64 %rd33, %rd35, %rd33, %p0;
    \\    mov.b64 %rd35, %rd30;
    \\    selp.b64 %rd30, %rd34, %rd30, %p0;
    \\    selp.b64 %rd34, %rd35, %rd34, %p0;
    \\    setp.eq.s64 %p0, %rd29, %rd33;
    \\    setp.eq.u64 %p1, %rd27, %rd31;
    \\    and.pred %p0, %p0, %p1;
    \\    setp.eq.u64 %p1, %rd28, %rd32;
    \\    and.pred %p0, %p0, %p1;
    \\    @%p0 bra L_log_27;
    \\    sub.s64 %rd35, %rd29, %rd33;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_28;
    \\    sub.u64 %rd36, %rd35, 1;
    \\    mov.b64 %rd37, %rd31;
    \\    mov.b64 %rd38, %rd32;
    \\    cvt.u32.u64 %r0, %rd36;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd38, %r0;
    \\    shl.b64 %rd52, %rd37, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd37, %r0;
    \\    shr.b64 %rd54, %rd37, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd38, %rd54, %rd51, %p3;
    \\    selp.b64 %rd37, 0, %rd53, %p3;
    \\    and.b64 %rd38, %rd38, 1;
    \\    setp.le.u64 %p0, %rd35, 128;
    \\    selp.b64 %rd38, %rd38, 0, %p0;
    \\    add.cc.u64 %rd32, %rd32, %rd38;
    \\    addc.cc.u64 %rd31, %rd31, 0;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd32, %r0;
    \\    shl.b64 %rd52, %rd31, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd31, %r0;
    \\    shr.b64 %rd54, %rd31, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd32, %rd54, %rd51, %p3;
    \\    selp.b64 %rd31, 0, %rd53, %p3;
    \\L_log_28:
    \\    xor.b64 %rd35, %rd30, %rd34;
    \\    setp.ne.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_29;
    \\    add.cc.u64 %rd38, %rd28, %rd32;
    \\    addc.cc.u64 %rd37, %rd27, %rd31;
    \\    addc.u64 %rd39, 0, 0;
    \\    setp.eq.u64 %p0, %rd39, 0;
    \\    @%p0 bra L_log_30;
    \\    and.b64 %rd35, %rd38, 1;
    \\    add.cc.u64 %rd38, %rd38, %rd35;
    \\    addc.cc.u64 %rd37, %rd37, 0;
    \\    mov.b64 %rd35, 1;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd38, %r0;
    \\    shl.b64 %rd52, %rd37, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd37, %r0;
    \\    shr.b64 %rd54, %rd37, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd38, %rd54, %rd51, %p3;
    \\    selp.b64 %rd37, 0, %rd53, %p3;
    \\    or.b64 %rd37, %rd37, 0x#sign_mask;
    \\    add.s64 %rd29, %rd29, 1;
    \\    bra L_log_30;
    \\L_log_29:
    \\    sub.cc.u64 %rd38, %rd28, %rd32;
    \\    subc.u64 %rd37, %rd27, %rd31;
    \\L_log_30:
    \\    clz.b64 %r0, %rd37;
    \\    clz.b64 %r1, %rd38;
    \\    add.u32 %r1, %r1, 64;
    \\    setp.ne.u64 %p0, %rd37, 0;
    \\    selp.u32 %r0, %r0, %r1, %p0;
    \\    cvt.u64.u32 %rd35, %r0;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shl.b64 %rd51, %rd37, %r0;
    \\    shr.b64 %rd52, %rd38, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shl.b64 %rd53, %rd38, %r0;
    \\    shl.b64 %rd54, %rd38, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd37, %rd54, %rd51, %p3;
    \\    selp.b64 %rd38, 0, %rd53, %p3;
    \\    mov.b64 %rd27, %rd37;
    \\    mov.b64 %rd28, %rd38;
    \\    sub.s64 %rd29, %rd29, %rd35;
    \\    bra L_log_26;
    \\L_log_27:
    \\    xor.b64 %rd35, %rd30, %rd34;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 add.s64 %rd29, %rd29, 1;
    \\    @!%p0 mov.b64 %rd27, 0;
    \\    @!%p0 mov.b64 %rd28, 0;
    \\    @!%p0 mov.b64 %rd29, 0;
    \\    @!%p0 mov.b64 %rd30, 0;
    \\L_log_26:
    \\    mov.b64 %rd19, %rd27;
    \\    mov.b64 %rd20, %rd28;
    \\    mov.b64 %rd21, %rd29;
    \\    mov.b64 %rd22, %rd30;
    \\    bra L_log_31;
    \\L_log_25:
    \\    mov.b64 %rd19, %rd31;
    \\    mov.b64 %rd20, %rd32;
    \\    mov.b64 %rd21, %rd33;
    \\    mov.b64 %rd22, %rd34;
    \\L_log_31:
    \\    mov.b64 %rd27, %rd19;
    \\    mov.b64 %rd28, %rd20;
    \\    mov.b64 %rd29, %rd21;
    \\    mov.b64 %rd30, %rd22;
    \\    mov.b64 %rd31, %rd15;
    \\    mov.b64 %rd32, %rd16;
    \\    mov.b64 %rd33, %rd17;
    \\    mov.b64 %rd34, %rd18;
    \\    or.b64 %rd35, %rd27, %rd28;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_32;
    \\    or.b64 %rd35, %rd31, %rd32;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_33;
    \\    setp.lt.s64 %p0, %rd29, %rd33;
    \\    setp.eq.s64 %p1, %rd29, %rd33;
    \\    setp.lt.u64 %p2, %rd27, %rd31;
    \\    and.pred %p2, %p1, %p2;
    \\    or.pred %p0, %p0, %p2;
    \\    setp.eq.u64 %p2, %rd27, %rd31;
    \\    and.pred %p1, %p1, %p2;
    \\    setp.lt.u64 %p2, %rd28, %rd32;
    \\    and.pred %p2, %p1, %p2;
    \\    or.pred %p0, %p0, %p2;
    \\    mov.b64 %rd35, %rd27;
    \\    selp.b64 %rd27, %rd31, %rd27, %p0;
    \\    selp.b64 %rd31, %rd35, %rd31, %p0;
    \\    mov.b64 %rd35, %rd28;
    \\    selp.b64 %rd28, %rd32, %rd28, %p0;
    \\    selp.b64 %rd32, %rd35, %rd32, %p0;
    \\    mov.b64 %rd35, %rd29;
    \\    selp.b64 %rd29, %rd33, %rd29, %p0;
    \\    selp.b64 %rd33, %rd35, %rd33, %p0;
    \\    mov.b64 %rd35, %rd30;
    \\    selp.b64 %rd30, %rd34, %rd30, %p0;
    \\    selp.b64 %rd34, %rd35, %rd34, %p0;
    \\    setp.eq.s64 %p0, %rd29, %rd33;
    \\    setp.eq.u64 %p1, %rd27, %rd31;
    \\    and.pred %p0, %p0, %p1;
    \\    setp.eq.u64 %p1, %rd28, %rd32;
    \\    and.pred %p0, %p0, %p1;
    \\    @%p0 bra L_log_34;
    \\    sub.s64 %rd35, %rd29, %rd33;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_35;
    \\    sub.u64 %rd36, %rd35, 1;
    \\    mov.b64 %rd37, %rd31;
    \\    mov.b64 %rd38, %rd32;
    \\    cvt.u32.u64 %r0, %rd36;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd38, %r0;
    \\    shl.b64 %rd52, %rd37, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd37, %r0;
    \\    shr.b64 %rd54, %rd37, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd38, %rd54, %rd51, %p3;
    \\    selp.b64 %rd37, 0, %rd53, %p3;
    \\    and.b64 %rd38, %rd38, 1;
    \\    setp.le.u64 %p0, %rd35, 128;
    \\    selp.b64 %rd38, %rd38, 0, %p0;
    \\    add.cc.u64 %rd32, %rd32, %rd38;
    \\    addc.cc.u64 %rd31, %rd31, 0;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd32, %r0;
    \\    shl.b64 %rd52, %rd31, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd31, %r0;
    \\    shr.b64 %rd54, %rd31, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd32, %rd54, %rd51, %p3;
    \\    selp.b64 %rd31, 0, %rd53, %p3;
    \\L_log_35:
    \\    xor.b64 %rd35, %rd30, %rd34;
    \\    setp.ne.u64 %p0, %rd35, 0;
    \\    @%p0 bra L_log_36;
    \\    add.cc.u64 %rd38, %rd28, %rd32;
    \\    addc.cc.u64 %rd37, %rd27, %rd31;
    \\    addc.u64 %rd39, 0, 0;
    \\    setp.eq.u64 %p0, %rd39, 0;
    \\    @%p0 bra L_log_37;
    \\    and.b64 %rd35, %rd38, 1;
    \\    add.cc.u64 %rd38, %rd38, %rd35;
    \\    addc.cc.u64 %rd37, %rd37, 0;
    \\    mov.b64 %rd35, 1;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shr.b64 %rd51, %rd38, %r0;
    \\    shl.b64 %rd52, %rd37, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shr.b64 %rd53, %rd37, %r0;
    \\    shr.b64 %rd54, %rd37, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd38, %rd54, %rd51, %p3;
    \\    selp.b64 %rd37, 0, %rd53, %p3;
    \\    or.b64 %rd37, %rd37, 0x#sign_mask;
    \\    add.s64 %rd29, %rd29, 1;
    \\    bra L_log_37;
    \\L_log_36:
    \\    sub.cc.u64 %rd38, %rd28, %rd32;
    \\    subc.u64 %rd37, %rd27, %rd31;
    \\L_log_37:
    \\    clz.b64 %r0, %rd37;
    \\    clz.b64 %r1, %rd38;
    \\    add.u32 %r1, %r1, 64;
    \\    setp.ne.u64 %p0, %rd37, 0;
    \\    selp.u32 %r0, %r0, %r1, %p0;
    \\    cvt.u64.u32 %rd35, %r0;
    \\    cvt.u32.u64 %r0, %rd35;
    \\    sub.u32 %r1, 64, %r0;
    \\    sub.u32 %r2, %r0, 64;
    \\    shl.b64 %rd51, %rd37, %r0;
    \\    shr.b64 %rd52, %rd38, %r1;
    \\    or.b64 %rd51, %rd51, %rd52;
    \\    shl.b64 %rd53, %rd38, %r0;
    \\    shl.b64 %rd54, %rd38, %r2;
    \\    setp.ge.u32 %p3, %r0, 64;
    \\    selp.b64 %rd37, %rd54, %rd51, %p3;
    \\    selp.b64 %rd38, 0, %rd53, %p3;
    \\    mov.b64 %rd27, %rd37;
    \\    mov.b64 %rd28, %rd38;
    \\    sub.s64 %rd29, %rd29, %rd35;
    \\    bra L_log_33;
    \\L_log_34:
    \\    xor.b64 %rd35, %rd30, %rd34;
    \\    setp.eq.u64 %p0, %rd35, 0;
    \\    @%p0 add.s64 %rd29, %rd29, 1;
    \\    @!%p0 mov.b64 %rd27, 0;
    \\    @!%p0 mov.b64 %rd28, 0;
    \\    @!%p0 mov.b64 %rd29, 0;
    \\    @!%p0 mov.b64 %rd30, 0;
    \\L_log_33:
    \\    mov.b64 %rd15, %rd27;
    \\    mov.b64 %rd16, %rd28;
    \\    mov.b64 %rd17, %rd29;
    \\    mov.b64 %rd18, %rd30;
    \\    bra L_log_38;
    \\L_log_32:
    \\    mov.b64 %rd15, %rd31;
    \\    mov.b64 %rd16, %rd32;
    \\    mov.b64 %rd17, %rd33;
    \\    mov.b64 %rd18, %rd34;
    \\L_log_38:
    \\    shr.u64 %rd35, %rd15, 11;
    \\    or.b64 %rd35, %rd35, 0x#one;
    \\    shl.b64 %rd36, %rd18, 63;
    \\    or.b64 %rd35, %rd35, %rd36;
    \\    mov.b64 %fd10, %rd35;
    \\    and.b64 %rd35, %rd15, 1024;
    \\    setp.ne.u64 %p0, %rd35, 0;
    \\    selp.f64 %fd12, 0d#round_high, 0d#round_low, %p0;
    \\    setp.ne.u64 %p0, %rd18, 0;
    \\    @%p0 neg.f64 %fd12, %fd12;
    \\    add.rn.f64 %fd10, %fd10, %fd12;
    \\    add.s64 %rd35, %rd17, 1023;
    \\    and.b64 %rd35, %rd35, 2047;
    \\    shl.b64 %rd35, %rd35, 52;
    \\    mov.b64 %fd12, %rd35;
    \\    mul.rn.f64 %output, %fd10, %fd12;
    \\    bra L_log_6;
    \\L_log_0:
    \\    mov.b64 %output, 0x#negative_infinity;
    \\    bra L_log_6;
    \\L_log_1:
    \\    mov.b64 %output, 0x#canonical_nan;
    \\    bra L_log_6;
    \\L_log_2:
    \\    mov.b64 %output, 0x#infinity;
    \\    bra L_log_6;
    \\L_log_3:
    \\    mov.b64 %output, 0;
    \\    bra L_log_6;
    \\L_log_6:
    \\
;

fn fixtureScratch() Scratch {
    var scratch: Scratch = undefined;
    for (&scratch.fd, 10..) |*id, n| id.* = @intCast(n);
    for (&scratch.rd, 20..) |*id, n| id.* = @intCast(n);
    for (&scratch.r, 100..) |*id, n| id.* = @intCast(n);
    for (&scratch.p, 200..) |*id, n| id.* = @intCast(n);
    return scratch;
}
fn fixtureLabels() Labels {
    var labels: Labels = undefined;
    for (&labels, 300..) |*id, n| id.* = @intCast(n);
    return labels;
}
const FixtureInstruction = struct {
    sources: u128 = 0,
    destination: u128 = 0,
    target: ?usize = null,
    conditional: bool = false,
};

fn fixtureRegister(token: []const u8) !u7 {
    if (std.mem.startsWith(u8, token, "%fd")) {
        const n = try std.fmt.parseInt(u32, token[3..], 10);
        if (n == 1 or n == 2) return @intCast(n - 1);
        try std.testing.expect(n >= 10 and n < 25);
        return @intCast(n - 10 + 2);
    }
    if (std.mem.startsWith(u8, token, "%rd")) {
        const n = try std.fmt.parseInt(u32, token[3..], 10);
        try std.testing.expect(n >= 20 and n < 76);
        return @intCast(n - 20 + 17);
    }
    if (std.mem.startsWith(u8, token, "%r")) {
        const n = try std.fmt.parseInt(u32, token[2..], 10);
        try std.testing.expect(n >= 100 and n < 103);
        return @intCast(n - 100 + 73);
    }
    try std.testing.expect(std.mem.startsWith(u8, token, "%p"));
    const n = try std.fmt.parseInt(u32, token[2..], 10);
    try std.testing.expect(n >= 200 and n < 204);
    return @intCast(n - 200 + 76);
}
fn fixtureLabelNumber(token: []const u8) !usize {
    try std.testing.expect(std.mem.startsWith(u8, token, "L_log_"));
    const n = try std.fmt.parseInt(usize, std.mem.trimEnd(u8, token[6..], ":;"), 10);
    try std.testing.expect(n >= 300 and n < 339);
    return n - 300;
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
            instruction.sources |= @as(u128, 1) << try fixtureRegister(predicate);
            opcode = tokens.next().?;
        }
        if (std.mem.eql(u8, opcode, "bra")) {
            instruction.target = try fixtureLabelNumber(tokens.next().?);
        } else {
            const destination = tokens.next().?;
            try std.testing.expect(destination[0] == '%');
            instruction.destination = @as(u128, 1) << try fixtureRegister(destination);
            while (tokens.next()) |operand| {
                if (operand[0] == '%') instruction.sources |= @as(u128, 1) << try fixtureRegister(operand);
            }
            try std.testing.expect(instruction.destination != 1);
            if (instruction.destination == @as(u128, 1) << 17) try std.testing.expectEqual(@as(usize, 0), count);
            if (instruction.destination == 2) {
                try std.testing.expect(tokens.next() == null);
            }
        }
        if (std.mem.indexOf(u8, opcode, ".f64") != null and
            (std.mem.startsWith(u8, opcode, "add") or std.mem.startsWith(u8, opcode, "sub") or
                std.mem.startsWith(u8, opcode, "mul") or std.mem.startsWith(u8, opcode, "fma")))
            try std.testing.expect(std.mem.indexOf(u8, opcode, ".rn.f64") != null);
        if (std.mem.startsWith(u8, opcode, "shl") or std.mem.startsWith(u8, opcode, "shr")) {
            const last = std.mem.lastIndexOf(u8, line, ", ").? + 2;
            const amount = std.mem.trimEnd(u8, line[last..], ";");
            if (amount[0] == '%') try std.testing.expect(std.mem.startsWith(u8, amount, "%r") and !std.mem.startsWith(u8, amount, "%rd"));
        }
        instructions[count] = instruction;
        count += 1;
    }
    for (label_positions) |position| try std.testing.expect(position != null);
    try std.testing.expectEqual(count, label_positions[6].?);
    var reachable: [1025]bool = @splat(false);
    var incoming: [1025]u128 = @splat(0);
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
            const after = incoming[index] | if (instruction.conditional) @as(u128, 0) else instruction.destination;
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
            try std.testing.expectEqual(@as(?usize, 6), following.target);
            try std.testing.expect(!following.conditional);
        }
    }
    try std.testing.expect(reachable[count]);
    try std.testing.expect(incoming[count] & 2 != 0);
}

const immediates = [_]struct { name: []const u8, word: u64 }{
    .{ .name = "absolute_mask", .word = data.absolute_mask },
    .{ .name = "infinity", .word = data.infinity },
    .{ .name = "sign_mask", .word = data.sign_mask },
    .{ .name = "one", .word = data.one },
    .{ .name = "raise_subnormal", .word = data.raise_subnormal },
    .{ .name = "fraction_mask", .word = data.fraction_mask },
    .{ .name = "implicit_one", .word = data.implicit_one },
    .{ .name = "sqrt2_fast", .word = data.sqrt2_fast },
    .{ .name = "half", .word = data.half },
    .{ .name = "negative_one", .word = data.negative_one },
    .{ .name = "polynomial5", .word = data.polynomial[5] },
    .{ .name = "polynomial4", .word = data.polynomial[4] },
    .{ .name = "polynomial3", .word = data.polynomial[3] },
    .{ .name = "polynomial2", .word = data.polynomial[2] },
    .{ .name = "polynomial1", .word = data.polynomial[1] },
    .{ .name = "ln2_high", .word = data.ln2_high },
    .{ .name = "ln2_low", .word = data.ln2_low },
    .{ .name = "error_bound", .word = data.error_bound },
    .{ .name = "sqrt2_accurate", .word = data.sqrt2_accurate },
    .{ .name = "round_high", .word = data.round_high },
    .{ .name = "round_low", .word = data.round_low },
    .{ .name = "negative_infinity", .word = data.negative_infinity },
    .{ .name = "canonical_nan", .word = data.canonical_nan },
};
