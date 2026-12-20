const std = @import("std");
const spec = @import("root.zig");
const bitmask = @import("bitmask.zig");
const encoder = @import("encode.zig");

pub const Error = error{
    Truncated,
    Unknown,
    NonCanonical,
    Unpredictable,
};

pub const Decoded = struct {
    inst: spec.Inst,
    len: u8 = 4,
};

const group_shift = 24;
const group_mask: u32 = 0xff << group_shift;

const Match = struct {
    mask: u32,
    fixed: u32,
    id: spec.Id,
};

const buckets = blk: {
    @setEvalBranchQuota(10_000_000);
    const entries = spec.entries;
    for (entries, 0..) |a, i| for (entries[i + 1 ..], i + 1..) |b, j| {
        if ((a.fixed ^ b.fixed) & a.mask() & b.mask() == 0) {
            @compileError(std.fmt.comptimePrint("{s} and {s} match the same words", .{ entries[i].identifier(), entries[j].identifier() }));
        }
    };
    var out: [256][]const Match = @splat(&.{});
    for (entries, 0..) |e, k| {
        const m = e.mask() & group_mask;
        const match: Match = .{ .mask = e.mask(), .fixed = e.fixed, .id = @fromBackingInt(k) };
        for (0..out.len) |g| {
            const word: u32 = @as(u32, g) << group_shift;
            if ((word ^ e.fixed) & m == 0) out[g] = out[g] ++ .{match};
        }
    }
    break :blk out;
};

fn extract(comptime field: spec.Field, w: u32) u64 {
    var out: u64 = 0;
    var at: u6 = 0;
    inline for (comptime field.pieces()) |p| {
        out |= @as(u64, (w >> p.lo) & ((@as(u32, 1) << p.len) - 1)) << at;
        at += p.len;
    }
    return out;
}

fn signed(raw: u64, bits: u7) i64 {
    if (bits == 64) return @bitCast(raw);
    const shift: u6 = @intCast(64 - bits);
    return @as(i64, @bitCast(raw << shift)) >> shift;
}

fn immediate(comptime op: spec.Operand, w: u32) ?i64 {
    const raw = extract(op.field, w);
    if (op.field == .bitmask) return @bitCast(bitmask.decode(.of(@intCast(raw)), @intCast(op.bits)) orelse return null);
    if (comptime op.field.rightShiftWidth()) |width| return @as(i64, width) - @as(i64, @intCast(raw));
    var bits: u7 = 0;
    inline for (comptime op.field.pieces()) |p| bits += p.len;
    const value: i64 = if (op.extend == .sign) signed(raw, bits) else @intCast(raw);
    return value << op.scale;
}

fn address(comptime op: spec.Operand, w: u32) spec.Mem {
    const base: u5 = @intCast((w >> 5) & 31);
    const r = comptime spec.displacement(op);
    return switch (op.field) {
        .offset => .{ .base = base, .offset = @as(i64, (w >> 10) & 0xfff) << r.scale },
        .unscaled => .{ .base = base, .offset = signed((w >> 12) & 0x1ff, 9) },
        .indexed => .{ .base = base, .index = @intCast((w >> 16) & 31), .shift = (w >> 12) & 1 == 1 },
        .pair, .pair_pre, .pair_post => .{ .base = base, .offset = signed((w >> 15) & 0x7f, 7) << r.scale },
        .base => .{ .base = base },
        else => unreachable,
    };
}

fn fields(comptime id: spec.Id, w: u32) ?spec.Inst {
    const e = comptime spec.entry(id);
    var inst: spec.Inst = .{ .id = id };
    inline for (e.operands, 0..) |op, k| {
        inst.operands[k] = switch (op.kind) {
            .register, .register_or_memory => .{ .reg = @intCast(extract(op.field, w)) },
            .immediate => .{ .imm = immediate(op, w) orelse return null },
            .relative => .{ .rel = immediate(op, w) orelse return null },
            .condition => .{ .cond = @fromBackingInt(@as(u4, @intCast(extract(op.field, w)))) },
            .memory => .{ .mem = address(op, w) },
        };
    }
    return inst;
}

pub fn identify(w: u32) ?spec.Id {
    for (buckets[(w & group_mask) >> group_shift]) |candidate| {
        if (w & candidate.mask == candidate.fixed) return candidate.id;
    }
    return null;
}

pub fn decodeAs(id: spec.Id, w: u32) Error!Decoded {
    const inst = switch (id) {
        inline else => |matched| fields(matched, w) orelse return error.NonCanonical,
    };
    const again = encoder.encode(inst) catch |err| return if (err == error.Unpredictable) error.Unpredictable else error.NonCanonical;
    if (again.word() != w) return error.NonCanonical;
    return .{ .inst = inst };
}

pub fn decode(bytes: []const u8) Error!Decoded {
    if (bytes.len < 4) return error.Truncated;
    const w = std.mem.readInt(u32, bytes[0..4], .little);
    return decodeAs(identify(w) orelse return error.Unknown, w);
}
