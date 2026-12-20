const std = @import("std");
const spec = @import("root.zig");
const encoder = @import("encode.zig");

pub const Error = error{
    Truncated,
    Unknown,
    NonCanonical,
};

pub const Decoded = struct {
    inst: spec.Inst,
    len: u8 = 4,
};

const group_shift = 2;
const group_mask: u32 = 0x1f << group_shift;

const buckets = blk: {
    @setEvalBranchQuota(10_000_000);
    const entries = spec.entries;
    for (entries, 0..) |a, i| for (entries[i + 1 ..], i + 1..) |b, j| {
        if ((a.fixed ^ b.fixed) & a.mask() & b.mask() == 0) {
            @compileError(std.fmt.comptimePrint("{s} and {s} match the same words", .{ entries[i].identifier(), entries[j].identifier() }));
        }
    };
    var out: [32][]const spec.Id = @splat(&.{});
    for (entries, 0..) |e, k| {
        const m = e.mask() & group_mask;
        for (0..32) |g| {
            const word: u32 = @as(u32, g) << group_shift;
            if ((word ^ e.fixed) & m == 0) out[g] = out[g] ++ .{@as(spec.Id, @fromBackingInt(k))};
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
    var bits: u7 = 0;
    inline for (comptime op.field.pieces()) |p| bits += p.len;
    const value: i64 = if (op.extend == .sign) signed(raw, bits) else @intCast(raw);
    const scaled = value << op.scale;
    if (!(comptime op.range()).contains(scaled)) return null;
    return scaled;
}

fn address(comptime op: spec.Operand, w: u32) spec.Mem {
    const base: u5 = @intCast((w >> 15) & 31);
    return switch (op.field) {
        .load_mem => .{ .base = base, .offset = signed((w >> 20) & 0xfff, 12) },
        .store_mem => .{ .base = base, .offset = signed(((w >> 7) & 0x1f) | (((w >> 25) & 0x7f) << 5), 12) },
        .amo_mem => .{ .base = base, .offset = 0 },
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
            .memory => .{ .mem = address(op, w) },
            .condition => unreachable,
        };
    }
    return inst;
}

pub fn decode(bytes: []const u8) Error!Decoded {
    if (bytes.len < 4) return error.Truncated;
    const w = std.mem.readInt(u32, bytes[0..4], .little);
    if ((w & 3) != 3) return error.Unknown;
    for (buckets[(w & group_mask) >> group_shift]) |candidate| switch (candidate) {
        inline else => |id| {
            const e = comptime spec.entry(id);
            if ((w & comptime e.mask()) == e.fixed) {
                const inst = fields(id, w) orelse return error.NonCanonical;
                const again = encoder.encode(inst) catch return error.NonCanonical;
                if (again.word() != w) return error.NonCanonical;
                return .{ .inst = inst };
            }
        },
    };
    return error.Unknown;
}
