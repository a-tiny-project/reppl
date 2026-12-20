const std = @import("std");
const spec = @import("root.zig");
const encoder = @import("encode.zig");

pub const Error = error{
    TruncatedInstruction,
    UnsupportedPrefix,
    UnsupportedOpcode,
    HighByteRegister,
    NonCanonical,
};

pub const Decoded = struct {
    inst: spec.Inst,
    len: u8,
};

fn opcodeSpan(comptime e: spec.Entry) u8 {
    for (e.operands) |op| switch (op.field) {
        .opcode_reg => return 8,
        .opcode_condition => return 16,
        else => {},
    };
    return 1;
}

const forms = std.enums.values(spec.Form).len;

const BucketSpan = struct {
    start: u16,
    len: u8,
};

const BucketIndex = struct {
    spans: [forms][4][256]BucketSpan,
    ids: []const spec.Id,
};

fn takesVvvv(comptime e: spec.Entry) bool {
    for (e.operands) |op| if (op.field == .vvvv) return true;
    return false;
}

fn rmKind(comptime e: spec.Entry) ?spec.Kind {
    for (e.operands) |op| if (op.field == .modrm_rm) return op.kind;
    return null;
}

fn admits(comptime e: spec.Entry, comptime byte: u8) bool {
    if (e.encoding.modrm == .digit and @as(u3, @truncate(byte >> 3)) != e.encoding.modrm.digit) return false;
    const kind = rmKind(e).?;
    return if (byte >> 6 == 0b11) kind.admitsRegister() else kind.admitsMemory();
}

fn overlaps(comptime a: spec.Entry, comptime b: spec.Entry) bool {
    if (a.encoding.lock != b.encoding.lock) return false;
    if (a.encoding.form != b.encoding.form or a.encoding.length != b.encoding.length) return false;
    if (a.encoding.prefix != b.encoding.prefix) return false;
    if (a.encoding.repeat_x66 != b.encoding.repeat_x66) return false;
    if (a.encoding.w != b.encoding.w) return false;
    if (spec.masked(a) != spec.masked(b) or a.encoding.zeroing != b.encoding.zeroing) return false;
    if (a.encoding.modrm == .fixed or b.encoding.modrm == .fixed) {
        if (a.encoding.modrm == .none or b.encoding.modrm == .none) return false;
        if (a.encoding.modrm == .fixed and b.encoding.modrm == .fixed) return a.encoding.modrm.fixed == b.encoding.modrm.fixed;
        return if (a.encoding.modrm == .fixed) admits(b, a.encoding.modrm.fixed) else admits(a, b.encoding.modrm.fixed);
    }
    switch (a.encoding.modrm) {
        .none => return b.encoding.modrm == .none,
        .reg => if (b.encoding.modrm == .none) return false,
        .digit => |d| switch (b.encoding.modrm) {
            .none => return false,
            .reg => {},
            .digit => |c| if (c != d) return false,
            .fixed => unreachable,
        },
        .fixed => unreachable,
    }
    const ka = rmKind(a).?;
    const kb = rmKind(b).?;
    return (ka.admitsRegister() and kb.admitsRegister()) or (ka.admitsMemory() and kb.admitsMemory());
}

const bucket_index: BucketIndex = blk: {
    @setEvalBranchQuota(2_000_000);
    var buckets: [forms][4][256][]const spec.Id = @splat(@splat(@splat(&.{})));
    var total: usize = 0;
    for (spec.entries, 0..) |e, k| {
        const id: spec.Id = @fromBackingInt(k);
        const form = @backingInt(e.encoding.form);
        const map = @backingInt(e.encoding.map);
        for (0..opcodeSpan(e)) |delta| {
            const opcode = e.encoding.opcode + delta;
            buckets[form][map][opcode] = buckets[form][map][opcode] ++ .{id};
            total += 1;
        }
    }
    for (buckets) |form| for (form) |map| for (map) |bucket| {
        for (bucket, 0..) |a, i| for (bucket[i + 1 ..]) |b| {
            if (overlaps(spec.entry(a), spec.entry(b))) {
                @compileError("x86 entries " ++ @tagName(a) ++ " and " ++ @tagName(b) ++ " match the same bytes");
            }
        };
    };
    var spans: [forms][4][256]BucketSpan = undefined;
    var flat: [total]spec.Id = undefined;
    var cursor: usize = 0;
    for (0..forms) |f| {
        for (0..4) |m| {
            for (0..256) |op| {
                const bucket = buckets[f][m][op];
                spans[f][m][op] = .{
                    .start = @intCast(cursor),
                    .len = @intCast(bucket.len),
                };
                for (bucket) |id| {
                    flat[cursor] = id;
                    cursor += 1;
                }
            }
        }
    }
    const final_ids = flat;
    break :blk .{
        .spans = spans,
        .ids = &final_ids,
    };
};

const ModRmKind = enum(u2) {
    none = 0,
    reg = 1,
    digit = 2,
    fixed = 3,
};

const OperandDesc = packed struct(u16) {
    field: spec.Field = .modrm_reg,
    imm_bytes: u4 = 0,
    extend: spec.Extend = .sign,
    is_byte_gpr: bool = false,
    pad: u6 = 0,
};

const DecodeFlags = packed struct(u16) {
    form: spec.Form,
    length: spec.Length,
    prefix: spec.Prefix,
    modrm_kind: ModRmKind,
    lock: bool,
    repeat_x66: bool,
    w: bool,
    zeroing: bool,
    takes_vvvv: bool,
    masked: bool,
    admits_reg: bool,
    admits_mem: bool,
};

const DecodeDesc = struct {
    flags: DecodeFlags,
    modrm_value: u8,
    compression: u8,
    operand_count: u8,
    operands: [spec.max_operands]OperandDesc,
};

const decode_table: [spec.entries.len]DecodeDesc = blk: {
    @setEvalBranchQuota(1_000_000);
    var table: [spec.entries.len]DecodeDesc = undefined;
    for (spec.entries, 0..) |e, k| {
        const modrm_kind: ModRmKind = switch (e.encoding.modrm) {
            .none => .none,
            .reg => .reg,
            .digit => .digit,
            .fixed => .fixed,
        };
        const modrm_value: u8 = switch (e.encoding.modrm) {
            .digit => |d| d,
            .fixed => |f| f,
            else => 0,
        };
        const rm = rmKind(e);
        var ops: [spec.max_operands]OperandDesc = @splat(.{});
        for (e.operands, 0..) |op, j| {
            const imm_bytes: u4 = if (op.field == .immediate or op.field == .relative)
                @intCast(op.encoded / 8)
            else
                0;
            ops[j] = .{
                .field = op.field,
                .imm_bytes = imm_bytes,
                .extend = op.extend,
                .is_byte_gpr = op.class == spec.gpr and op.bits == 8,
            };
        }
        table[k] = .{
            .flags = .{
                .form = e.encoding.form,
                .length = e.encoding.length,
                .prefix = e.encoding.prefix,
                .modrm_kind = modrm_kind,
                .lock = e.encoding.lock,
                .repeat_x66 = e.encoding.repeat_x66,
                .w = e.encoding.w,
                .zeroing = e.encoding.zeroing,
                .takes_vvvv = takesVvvv(e),
                .masked = spec.masked(e),
                .admits_reg = if (rm) |kind| kind.admitsRegister() else false,
                .admits_mem = if (rm) |kind| kind.admitsMemory() else false,
            },
            .modrm_value = modrm_value,
            .compression = encoder.compression(e),
            .operand_count = @intCast(e.operands.len),
            .operands = ops,
        };
    }
    break :blk table;
};

const Context = struct {
    bytes: []const u8,
    cursor: usize,
    lock: bool,
    segment: spec.Segment = .none,
    prefix: spec.Prefix,
    repeat_x66: bool = false,
    rex: u8,
    opcode: u8,
    form: spec.Form = .legacy,
    length: spec.Length = .bits128,
    vvvv: u5 = 0,
    high_reg: u5 = 0,
    high_rm: u5 = 0,
    aaa: u3 = 0,
    zeroing: bool = false,
    broadcast: bool = false,

    fn take(self: *Context) Error!u8 {
        if (self.cursor >= self.bytes.len) return error.TruncatedInstruction;
        const byte = self.bytes[self.cursor];
        self.cursor += 1;
        return byte;
    }

    fn takeInt(self: *Context, bytes: u8, extend: spec.Extend) Error!i64 {
        if (self.cursor + bytes > self.bytes.len) return error.TruncatedInstruction;
        var v: u64 = 0;
        for (0..bytes) |k| v |= @as(u64, self.bytes[self.cursor + k]) << @intCast(8 * k);
        self.cursor += bytes;
        if (bytes == 8) return @bitCast(v);
        const shift: u6 = @intCast(64 - 8 * @as(u7, @intCast(bytes)));
        return switch (extend) {
            .sign => @as(i64, @bitCast(v << shift)) >> shift,
            .zero => @intCast(v),
        };
    }

    fn bit(self: *const Context, mask: u8) u5 {
        return if (self.rex & mask != 0) 8 else 0;
    }
};

pub fn decode(bytes: []const u8) Error!Decoded {
    var ctx: Context = .{ .bytes = bytes, .cursor = 0, .lock = false, .prefix = .none, .rex = 0, .opcode = 0 };
    while (true) {
        if (ctx.cursor >= bytes.len) return error.TruncatedInstruction;
        const byte = bytes[ctx.cursor];
        const prefix: spec.Prefix = switch (byte) {
            0xf0 => {
                if (ctx.lock) return error.UnsupportedPrefix;
                ctx.lock = true;
                ctx.cursor += 1;
                continue;
            },
            0x64, 0x65 => {
                if (ctx.segment != .none or ctx.lock or ctx.prefix != .none) return error.UnsupportedPrefix;
                ctx.segment = if (byte == 0x64) .fs else .gs;
                ctx.cursor += 1;
                continue;
            },
            0x66 => .x66,
            0xf2 => .xf2,
            0xf3 => .xf3,
            0x26, 0x2e, 0x36, 0x3e, 0x67 => return error.UnsupportedPrefix,
            else => break,
        };
        if (prefix == .x66 and ctx.prefix == .x66 and !ctx.repeat_x66) {
            ctx.repeat_x66 = true;
            ctx.cursor += 1;
            continue;
        }
        if (ctx.prefix != .none) return error.UnsupportedPrefix;
        ctx.prefix = prefix;
        ctx.cursor += 1;
    }
    var first = try ctx.take();
    var map: spec.Map = .legacy;
    if (first == 0xc4 or first == 0xc5) {
        if (ctx.lock or ctx.prefix != .none) return error.UnsupportedPrefix;
        map = try vex(&ctx, first == 0xc5);
        first = try ctx.take();
    } else if (first == 0x62) {
        if (ctx.lock or ctx.prefix != .none) return error.UnsupportedPrefix;
        map = try evex(&ctx);
        first = try ctx.take();
    } else {
        if (first & 0xf0 == 0x40) {
            ctx.rex = first;
            first = try ctx.take();
        }
        if (first == 0x0f) {
            map = .x0f;
            first = try ctx.take();
            if (first == 0x38 or first == 0x3a) {
                map = if (first == 0x38) .x0f38 else .x0f3a;
                first = try ctx.take();
            }
        }
    }
    ctx.opcode = first;
    const after_opcode = ctx.cursor;
    const span = bucket_index.spans[@backingInt(ctx.form)][@backingInt(map)][first];
    for (bucket_index.ids[span.start..][0..span.len]) |id| {
        ctx.cursor = after_opcode;
        const inst = try decodeEntry(&decode_table[@backingInt(id)], id, &ctx) orelse continue;
        const len = ctx.cursor;
        const again = encoder.encode(inst) catch return error.NonCanonical;
        if (!std.mem.eql(u8, again.slice(), bytes[0..len])) return error.NonCanonical;
        return .{ .inst = inst, .len = @intCast(len) };
    }
    return error.UnsupportedOpcode;
}

fn vex(ctx: *Context, short: bool) Error!spec.Map {
    const one = try ctx.take();
    const r: u8 = if (one & 0x80 == 0) 0x04 else 0;
    var last = one;
    var map: spec.Map = .x0f;
    if (!short) {
        const x: u8 = if (one & 0x40 == 0) 0x02 else 0;
        const b: u8 = if (one & 0x20 == 0) 0x01 else 0;
        map = switch (one & 0x1f) {
            1 => .x0f,
            2 => .x0f38,
            3 => .x0f3a,
            else => return error.UnsupportedOpcode,
        };
        last = try ctx.take();
        ctx.rex = r | x | b | (if (last & 0x80 != 0) @as(u8, 0x08) else 0);
    } else ctx.rex = r;
    ctx.form = .vex;
    ctx.vvvv = @as(u4, @truncate(~last >> 3));
    ctx.length = if (last & 0x04 != 0) .bits256 else .bits128;
    ctx.prefix = .fromPp(@truncate(last));
    return map;
}

fn evex(ctx: *Context) Error!spec.Map {
    const p0 = try ctx.take();
    const p1 = try ctx.take();
    const p2 = try ctx.take();
    if (p0 & 0x0c != 0 or p1 & 0x04 == 0) return error.UnsupportedOpcode;
    const map: spec.Map = switch (p0 & 0x03) {
        1 => .x0f,
        2 => .x0f38,
        3 => .x0f3a,
        else => return error.UnsupportedOpcode,
    };
    ctx.rex = (if (p0 & 0x80 == 0) @as(u8, 0x04) else 0) | (if (p0 & 0x40 == 0) @as(u8, 0x02) else 0) | (if (p0 & 0x20 == 0) @as(u8, 0x01) else 0) | (if (p1 & 0x80 != 0) @as(u8, 0x08) else 0);
    ctx.high_reg = if (p0 & 0x10 == 0) 16 else 0;
    ctx.high_rm = if (p0 & 0x40 == 0) 16 else 0;
    ctx.form = .evex;
    ctx.vvvv = @as(u5, @as(u4, @truncate(~p1 >> 3))) | (if (p2 & 0x08 == 0) @as(u5, 16) else 0);
    ctx.prefix = .fromPp(@truncate(p1));
    ctx.length = switch (@as(u2, @truncate(p2 >> 5))) {
        0 => .bits128,
        1 => .bits256,
        2 => .bits512,
        3 => return error.UnsupportedOpcode,
    };
    ctx.aaa = @truncate(p2);
    ctx.zeroing = p2 & 0x80 != 0;
    ctx.broadcast = p2 & 0x10 != 0;
    return map;
}

fn checkByte(is_byte_gpr: bool, ctx: *const Context, number: u5) Error!void {
    if (is_byte_gpr and ctx.rex == 0 and number >= 4 and number <= 7) return error.HighByteRegister;
}

fn decodeEntry(desc: *const DecodeDesc, id: spec.Id, ctx: *Context) Error!?spec.Inst {
    const f = desc.flags;
    if (ctx.lock != f.lock) return null;
    if (ctx.form != f.form) return null;
    if (f.form != .legacy) {
        if (ctx.length != f.length) return null;
        if (!f.takes_vvvv and ctx.vvvv != 0) return null;
    }
    if (f.form == .evex) {
        if (ctx.broadcast or ctx.zeroing != f.zeroing) return null;
        if ((ctx.aaa != 0) != f.masked) return null;
    }
    if (ctx.prefix != f.prefix) return null;
    if (ctx.repeat_x66 != f.repeat_x66) return null;
    if ((ctx.rex & 0x08 != 0) != f.w) return null;

    var mod: u2 = 0;
    var reg: u3 = 0;
    var rm: u3 = 0;
    if (f.modrm_kind != .none) {
        if (ctx.cursor >= ctx.bytes.len) return error.TruncatedInstruction;
        const byte = ctx.bytes[ctx.cursor];
        mod = @truncate(byte >> 6);
        reg = @truncate(byte >> 3);
        rm = @truncate(byte);
        switch (f.modrm_kind) {
            .digit => if (reg != desc.modrm_value) return null,
            .fixed => if (byte != desc.modrm_value) return null,
            else => {},
        }
        if (f.modrm_kind != .fixed) {
            if (mod == 0b11 and !f.admits_reg) return null;
            if (mod != 0b11 and !f.admits_mem) return null;
        }
        ctx.cursor += 1;
    }

    var inst: spec.Inst = .{ .id = id };
    var memory: ?spec.Mem = null;
    if (f.modrm_kind == .reg or f.modrm_kind == .digit) {
        if (mod != 0b11) memory = try parseMemory(ctx, mod, rm, desc.compression);
    }
    if (ctx.segment != .none) {
        if (memory == null) return error.UnsupportedPrefix;
        memory.?.segment = ctx.segment;
    }
    for (desc.operands[0..desc.operand_count], 0..) |op, k| {
        inst.operands[k] = switch (op.field) {
            .modrm_reg => blk: {
                const n: u5 = @as(u5, reg) | ctx.bit(0x04) | ctx.high_reg;
                try checkByte(op.is_byte_gpr, ctx, n);
                break :blk .{ .reg = n };
            },
            .modrm_rm => if (memory) |m| .{ .mem = m } else blk: {
                const n: u5 = @as(u5, rm) | ctx.bit(0x01) | ctx.high_rm;
                try checkByte(op.is_byte_gpr, ctx, n);
                break :blk .{ .reg = n };
            },
            .opcode_reg => blk: {
                const n: u5 = @as(u5, @as(u3, @truncate(ctx.opcode))) | ctx.bit(0x01);
                try checkByte(op.is_byte_gpr, ctx, n);
                break :blk .{ .reg = n };
            },
            .vvvv => .{ .reg = ctx.vvvv },
            .aaa => .{ .reg = ctx.aaa },
            .opcode_condition => .{ .cond = @fromBackingInt(@as(u4, @truncate(ctx.opcode))) },
            .immediate => .{ .imm = try ctx.takeInt(op.imm_bytes, op.extend) },
            .relative => .{ .rel = @intCast(try ctx.takeInt(op.imm_bytes, .sign)) },
        };
    }
    return inst;
}

fn parseMemory(ctx: *Context, mod: u2, rm: u3, n: u8) Error!spec.Mem {
    var m: spec.Mem = .{};
    var absolute = false;
    if (rm == 0b100) {
        const sib = try ctx.take();
        m.scale = @fromBackingInt(@as(u2, @truncate(sib >> 6)));
        const index_low: u3 = @truncate(sib >> 3);
        const base_low: u3 = @truncate(sib);
        const index_number: u4 = @as(u4, index_low) | @as(u4, @intCast(ctx.bit(0x02)));
        if (index_number != 4) m.index = index_number;
        if (base_low == 0b101 and mod == 0b00) {
            absolute = true;
        } else {
            m.base = @as(u4, base_low) | @as(u4, @intCast(ctx.bit(0x01)));
        }
    } else if (rm == 0b101 and mod == 0b00) {
        m.rip = true;
        absolute = true;
    } else {
        m.base = @as(u4, rm) | @as(u4, @intCast(ctx.bit(0x01)));
    }
    if (absolute) {
        m.disp = @intCast(try ctx.takeInt(4, .sign));
        return m;
    }
    switch (mod) {
        0b01 => m.disp = @as(i32, @intCast(try ctx.takeInt(1, .sign))) * n,
        0b10 => {
            m.disp = @intCast(try ctx.takeInt(4, .sign));
            m.wide = @rem(m.disp, n) == 0 and std.math.cast(i8, @divTrunc(m.disp, n)) != null;
        },
        else => {},
    }
    return m;
}
