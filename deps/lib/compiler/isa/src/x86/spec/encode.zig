const std = @import("std");
const spec = @import("root.zig");

pub const Error = error{
    OperandMismatch,
    ImmediateRange,
    RelativeRange,
    InvalidIndex,
    InvalidAddress,
    InvalidPrefix,
    RegisterRange,
};

pub fn encode(inst: spec.Inst) Error!spec.Bytes {
    return encodeEntry(spec.describe(inst.id).*, &inst.operands);
}

const Rm = union(enum) {
    none,
    reg: u5,
    mem: spec.Mem,
};

fn byteRegisterNeedsRex(op: spec.Operand, number: u5) bool {
    return op.class == spec.gpr and op.bits == 8 and number >= 4 and number <= 7;
}

pub const Registers = struct { first: u5, end: u6 };

pub fn registers(form: spec.Form, op: spec.Operand) Registers {
    if (op.field == .aaa) return .{ .first = 1, .end = 8 };
    if (op.class == spec.mask) return .{ .first = 0, .end = 8 };
    return .{ .first = 0, .end = if (form == .evex and op.class == spec.xmm) 32 else 16 };
}

fn register(form: spec.Form, op: spec.Operand, value: spec.Value) Error!u5 {
    const range = registers(form, op);
    return switch (value) {
        .reg => |r| if (r >= range.first and r < range.end) r else error.RegisterRange,
        else => error.OperandMismatch,
    };
}

pub fn compression(e: spec.Entry) u8 {
    if (e.encoding.form != .evex) return 1;
    for (e.operands) |op| if (op.field == .modrm_rm and op.kind.admitsMemory()) return @intCast(op.bits / 8);
    return 1;
}

fn put(out: *spec.Bytes, byte: u8) void {
    out.buffer[out.len] = byte;
    out.len += 1;
}

fn putInt(out: *spec.Bytes, value: i64, bytes: u8) void {
    var v: u64 = @bitCast(value);
    for (0..bytes) |_| {
        put(out, @truncate(v));
        v >>= 8;
    }
}

fn encodeEntry(e: spec.Entry, values: *const [spec.max_operands]spec.Value) Error!spec.Bytes {
    var rex: u8 = if (e.encoding.w) 0x08 else 0;
    var rex_required = false;
    var opcode: u8 = e.encoding.opcode;
    var reg_field: u3 = switch (e.encoding.modrm) {
        .digit => |d| d,
        else => 0,
    };
    var rm: Rm = .none;
    var vvvv: u5 = 0;
    var aaa: u3 = 0;
    var high_reg = false;
    var high_rm = false;
    var trailing: ?struct { value: i64, bytes: u8 } = null;
    var segment: spec.Segment = .none;

    for (e.operands, 0..) |op, k| {
        const value = values[k];
        switch (op.field) {
            .modrm_reg => {
                const r = try register(e.encoding.form, op, value);
                reg_field = @truncate(r);
                if (r & 8 != 0) rex |= 0x04;
                if (r & 16 != 0) high_reg = true;
                if (byteRegisterNeedsRex(op, r)) rex_required = true;
            },
            .modrm_rm => switch (value) {
                .reg => {
                    if (!op.kind.admitsRegister()) return error.OperandMismatch;
                    const r = try register(e.encoding.form, op, value);
                    rm = .{ .reg = r };
                    if (r & 8 != 0) rex |= 0x01;
                    if (r & 16 != 0) high_rm = true;
                    if (byteRegisterNeedsRex(op, r)) rex_required = true;
                },
                .mem => |m| {
                    if (!op.kind.admitsMemory()) return error.OperandMismatch;
                    rm = .{ .mem = m };
                    segment = m.segment;
                    if (m.base) |b| if (b & 8 != 0) {
                        rex |= 0x01;
                    };
                    if (m.index) |i| {
                        if (i == 4) return error.InvalidIndex;
                        if (i & 8 != 0) rex |= 0x02;
                    }
                    if (m.rip and (m.base != null or m.index != null)) return error.InvalidAddress;
                },
                else => return error.OperandMismatch,
            },
            .vvvv => vvvv = try register(e.encoding.form, op, value),
            .aaa => aaa = @intCast(try register(e.encoding.form, op, value)),
            .opcode_reg => {
                const r = try register(e.encoding.form, op, value);
                opcode += @as(u3, @truncate(r));
                if (r & 8 != 0) rex |= 0x01;
                if (byteRegisterNeedsRex(op, r)) rex_required = true;
            },
            .opcode_condition => switch (value) {
                .cond => |c| opcode += @backingInt(c),
                else => return error.OperandMismatch,
            },
            .immediate => switch (value) {
                .imm => |v| {
                    const r = op.range();
                    if (v < r.min or v > r.max) return error.ImmediateRange;
                    trailing = .{ .value = v, .bytes = @intCast(op.encoded / 8) };
                },
                else => return error.OperandMismatch,
            },
            .relative => switch (value) {
                .rel => |v| {
                    const r = op.range();
                    if (v < r.min or v > r.max) return error.RelativeRange;
                    trailing = .{ .value = v, .bytes = @intCast(op.encoded / 8) };
                },
                else => return error.OperandMismatch,
            },
        }
    }

    var out: spec.Bytes = .{};
    switch (segment) {
        .none => {},
        .fs => put(&out, 0x64),
        .gs => put(&out, 0x65),
    }
    switch (e.encoding.form) {
        .legacy => {
            if (e.encoding.prefix.byte()) |p| {
                put(&out, p);
                if (e.encoding.repeat_x66) put(&out, p);
            }
            if (e.encoding.lock) put(&out, 0xf0);
            if (rex != 0 or rex_required) put(&out, 0x40 | rex);
            switch (e.encoding.map) {
                .legacy => {},
                .x0f => put(&out, 0x0f),
                .x0f38 => {
                    put(&out, 0x0f);
                    put(&out, 0x38);
                },
                .x0f3a => {
                    put(&out, 0x0f);
                    put(&out, 0x3a);
                },
            }
        },
        .vex => {
            if (e.encoding.lock or e.encoding.map == .legacy) return error.InvalidPrefix;
            vex(&out, e.encoding, rex, @intCast(vvvv));
        },
        .evex => {
            if (e.encoding.lock or e.encoding.map == .legacy) return error.InvalidPrefix;
            evex(&out, e.encoding, rex, high_reg, high_rm, vvvv, aaa);
        },
    }
    put(&out, opcode);
    switch (e.encoding.modrm) {
        .none => {},
        .fixed => |byte| put(&out, byte),
        .reg, .digit => switch (rm) {
            .none => unreachable,
            .reg => |r| put(&out, modrm(0b11, reg_field, @truncate(r))),
            .mem => |m| address(&out, reg_field, m, compression(e)),
        },
    }
    if (trailing) |t| putInt(&out, t.value, t.bytes);
    return out;
}

fn inverted(set: bool, comptime bit: u8) u8 {
    return if (set) 0 else bit;
}

fn evex(out: *spec.Bytes, encoding: spec.Encoding, rex: u8, high_reg: bool, high_rm: bool, vvvv: u5, aaa: u3) void {
    put(out, 0x62);
    put(out, inverted(rex & 0x04 != 0, 0x80) | inverted(rex & 0x02 != 0 or high_rm, 0x40) | inverted(rex & 0x01 != 0, 0x20) | inverted(high_reg, 0x10) | @as(u8, @backingInt(encoding.map)));
    put(out, (@as(u8, @intFromBool(encoding.w)) << 7) | (@as(u8, ~@as(u4, @truncate(vvvv))) << 3) | 0x04 | encoding.prefix.pp());
    put(out, (@as(u8, @intFromBool(encoding.zeroing)) << 7) | (@as(u8, @backingInt(encoding.length)) << 5) | inverted(vvvv & 16 != 0, 0x08) | aaa);
}

fn vex(out: *spec.Bytes, encoding: spec.Encoding, rex: u8, vvvv: u4) void {
    const tail: u8 = (@as(u8, ~vvvv) << 3 & 0x78) | (@as(u8, @backingInt(encoding.length)) << 2) | encoding.prefix.pp();
    const r: u8 = if (rex & 0x04 != 0) 0 else 0x80;
    if (encoding.map == .x0f and rex & 0x0b == 0) {
        put(out, 0xc5);
        put(out, r | tail);
        return;
    }
    const x: u8 = if (rex & 0x02 != 0) 0 else 0x40;
    const b: u8 = if (rex & 0x01 != 0) 0 else 0x20;
    put(out, 0xc4);
    put(out, r | x | b | @backingInt(encoding.map));
    put(out, (@as(u8, @intFromBool(encoding.w)) << 7) | tail);
}

fn modrm(mod: u2, reg: u3, rm: u3) u8 {
    return (@as(u8, mod) << 6) | (@as(u8, reg) << 3) | rm;
}

fn compressed(disp: i32, n: u8) ?i8 {
    if (@rem(disp, n) != 0) return null;
    return std.math.cast(i8, @divExact(disp, n));
}

fn address(out: *spec.Bytes, reg: u3, m: spec.Mem, n: u8) void {
    if (m.rip) {
        put(out, modrm(0b00, reg, 0b101));
        putInt(out, m.disp, 4);
        return;
    }
    const index: u3 = if (m.index) |i| @truncate(i) else 0b100;
    const scale: u8 = @backingInt(m.scale);
    const base = m.base orelse {
        put(out, modrm(0b00, reg, 0b100));
        put(out, (scale << 6) | (@as(u8, index) << 3) | 0b101);
        putInt(out, m.disp, 4);
        return;
    };
    const low: u3 = @truncate(base);
    const short = compressed(m.disp, n);
    const mod: u2 = if (m.wide or short == null)
        0b10
    else if (m.disp == 0 and low != 0b101)
        0b00
    else
        0b01;
    if (m.index != null or low == 0b100) {
        put(out, modrm(mod, reg, 0b100));
        put(out, (scale << 6) | (@as(u8, index) << 3) | low);
    } else {
        put(out, modrm(mod, reg, low));
    }
    switch (mod) {
        0b01 => putInt(out, short.?, 1),
        0b10 => putInt(out, m.disp, 4),
        else => {},
    }
}
