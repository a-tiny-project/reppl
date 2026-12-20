const std = @import("std");
const table = @import("table.zig");
const encoder = @import("encode.zig");
const decoder = @import("decode.zig");
const printer = @import("print.zig");
const bitmask = @import("bitmask.zig");
const ops = @import("ops.zig");

pub const machine = @import("../../machine.zig");

pub const Access = machine.Access;
pub const Upper = machine.Upper;
pub const Extend = machine.Extend;
pub const Kind = machine.Kind;
pub const Control = machine.Control;
pub const Reg = machine.Reg;
pub const Implicit = machine.Implicit;
pub const Slot = machine.Slot;
pub const Bind = machine.Bind;
pub const FlagEffect = machine.FlagEffect;
pub const Arg = machine.Arg;
pub const Address = machine.Address;
pub const Imm = machine.Imm;
pub const Role = machine.Role;
pub const Derived = machine.Derived;
pub const Described = machine.Described;
pub const Range = machine.Range;
pub const Condition = @import("../condition.zig").Condition;

pub const Class = enum(u8) {
    gpr = 0,
    fpr = 1,
    sp = 2,
    control = 3,
};

pub const allocatable_classes: usize = 2;
pub const slot_bits: u16 = 64;
pub const address_class: u8 = @backingInt(Class.gpr);
pub const condition_bits: u7 = 4;
pub const frame_offset: Range = .of(32, true);

pub const gpr: u8 = @backingInt(Class.gpr);
pub const fpr: u8 = @backingInt(Class.fpr);
pub const stack: u8 = @backingInt(Class.sp);
pub const control: u8 = @backingInt(Class.control);

pub const zr: Reg = .{ .class = gpr, .index = 31 };
pub const lr: Reg = .{ .class = gpr, .index = 30 };
pub const sp: Reg = .{ .class = stack, .index = 0 };
pub const fpcr: Reg = .{ .class = control, .index = 0 };
pub const fpsr: Reg = .{ .class = control, .index = 1 };

pub const Flag = enum(u2) { n, z, c, v };
pub const Flags = machine.Flags(Flag);

pub const reads = ops.reads;

pub const Features = packed struct(u8) {
    fp: bool = false,
    simd: bool = false,
    lse: bool = false,
    reserved: u5 = 0,

    pub fn within(self: Features, available: Features) bool {
        const a: u8 = @bitCast(self);
        const b: u8 = @bitCast(available);
        return a & ~b == 0;
    }

    pub fn merge(self: Features, other: Features) Features {
        const a: u8 = @bitCast(self);
        const b: u8 = @bitCast(other);
        return @bitCast(a | b);
    }

    pub fn bits(self: Features) u32 {
        return @as(u8, @bitCast(self));
    }
};

pub const baseline: Features = .{ .fp = true, .simd = true };
pub const v8_1_features: Features = .{ .fp = true, .simd = true, .lse = true };

pub const Profile = enum {
    aarch64_v8_1,

    pub fn features(self: Profile) Features {
        return switch (self) {
            .aarch64_v8_1 => v8_1_features,
        };
    }

    pub fn vectorBytes(self: Profile) u32 {
        return switch (self) {
            .aarch64_v8_1 => 16,
        };
    }
};

pub fn decodeHostHwcap(hwcap: usize) Features {
    return .{
        .fp = (hwcap & (@as(usize, 1) << 0)) != 0,
        .simd = (hwcap & (@as(usize, 1) << 1)) != 0,
        .lse = (hwcap & (@as(usize, 1) << 8)) != 0,
    };
}

fn darwinSysctlEnabled(name: [:0]const u8) ?bool {
    const builtin = @import("builtin");
    if (comptime !builtin.os.tag.isDarwin()) return null;
    var value: c_int = 0;
    var size: usize = @sizeOf(c_int);
    if (std.c.sysctlbyname(name.ptr, &value, &size, null, 0) != 0 or size != @sizeOf(c_int)) return null;
    return value != 0;
}

pub fn detectHost() Features {
    const builtin = @import("builtin");
    if (comptime builtin.cpu.arch != .aarch64) return .{};
    if (comptime builtin.os.tag == .linux) {
        const hwcap = if (comptime builtin.link_libc)
            std.c.getauxval(std.elf.AT.HWCAP)
        else
            std.os.linux.getauxval(std.elf.AT.HWCAP);
        var features = decodeHostHwcap(hwcap);
        features.fp = true;
        features.simd = true;
        return features;
    }
    if (comptime builtin.os.tag.isDarwin()) {
        const lse = darwinSysctlEnabled("hw.optional.arm.FEAT_LSE") orelse
            darwinSysctlEnabled("hw.optional.armv8_1_atomics") orelse
            true;
        return .{ .fp = true, .simd = true, .lse = lse };
    }
    return .{
        .fp = true,
        .simd = true,
        .lse = std.Target.aarch64.featureSetHas(builtin.cpu.features, .lse),
    };
}

pub fn hostProfile() Profile {
    _ = detectHost();
    return .aarch64_v8_1;
}

pub const Field = enum(u6) {
    rd,
    rd_sp,
    rn,
    rn_sp,
    rm,
    ra,
    rt,
    rt2,
    rs,
    imm12,
    sh,
    imm16,
    imm16_low,
    hw,
    immr,
    imms,
    bitmask,
    imm6,
    shift,
    imm3,
    cond,
    cond_low,
    imm19,
    imm26,
    imm14,
    bit,
    adr,
    offset,
    unscaled,
    indexed,
    pair,
    pair_pre,
    pair_post,
    base,
    lane5_b,
    lane5_h,
    lane5_s,
    lane5_d,
    lane4_b,
    lane4_h,
    lane4_s,
    lane4_d,
    lshift_b,
    lshift_h,
    lshift_s,
    lshift_d,
    rshift_b,
    rshift_h,
    rshift_s,
    rshift_d,
    imm8,

    pub const Piece = struct { lo: u5, len: u6 };

    pub fn pieces(comptime self: Field) []const Piece {
        return switch (self) {
            .rd, .rd_sp, .rt => &.{.{ .lo = 0, .len = 5 }},
            .rn, .rn_sp => &.{.{ .lo = 5, .len = 5 }},
            .rm => &.{.{ .lo = 16, .len = 5 }},
            .ra, .rt2 => &.{.{ .lo = 10, .len = 5 }},
            .rs => &.{.{ .lo = 16, .len = 5 }},
            .imm12 => &.{.{ .lo = 10, .len = 12 }},
            .sh => &.{.{ .lo = 22, .len = 1 }},
            .imm16 => &.{.{ .lo = 5, .len = 16 }},
            .imm16_low => &.{.{ .lo = 0, .len = 16 }},
            .hw => &.{.{ .lo = 21, .len = 2 }},
            .immr => &.{.{ .lo = 16, .len = 6 }},
            .imms, .imm6 => &.{.{ .lo = 10, .len = 6 }},
            .bitmask => &.{.{ .lo = 10, .len = 13 }},
            .shift => &.{.{ .lo = 22, .len = 2 }},
            .imm3 => &.{.{ .lo = 10, .len = 3 }},
            .imm8 => &.{ .{ .lo = 5, .len = 5 }, .{ .lo = 16, .len = 3 } },
            .cond => &.{.{ .lo = 12, .len = 4 }},
            .cond_low => &.{.{ .lo = 0, .len = 4 }},
            .imm19 => &.{.{ .lo = 5, .len = 19 }},
            .imm26 => &.{.{ .lo = 0, .len = 26 }},
            .imm14 => &.{.{ .lo = 5, .len = 14 }},
            .bit => &.{ .{ .lo = 19, .len = 5 }, .{ .lo = 31, .len = 1 } },
            .adr => &.{ .{ .lo = 29, .len = 2 }, .{ .lo = 5, .len = 19 } },
            .offset => &.{ .{ .lo = 5, .len = 5 }, .{ .lo = 10, .len = 12 } },
            .unscaled => &.{ .{ .lo = 5, .len = 5 }, .{ .lo = 12, .len = 9 } },
            .indexed => &.{ .{ .lo = 5, .len = 5 }, .{ .lo = 12, .len = 1 }, .{ .lo = 16, .len = 5 } },
            .pair, .pair_pre, .pair_post => &.{ .{ .lo = 5, .len = 5 }, .{ .lo = 15, .len = 7 } },
            .base => &.{.{ .lo = 5, .len = 5 }},
            .lane5_b => &.{.{ .lo = 17, .len = 4 }},
            .lane5_h => &.{.{ .lo = 18, .len = 3 }},
            .lane5_s => &.{.{ .lo = 19, .len = 2 }},
            .lane5_d => &.{.{ .lo = 20, .len = 1 }},
            .lane4_b => &.{.{ .lo = 11, .len = 4 }},
            .lane4_h => &.{.{ .lo = 12, .len = 3 }},
            .lane4_s => &.{.{ .lo = 13, .len = 2 }},
            .lane4_d => &.{.{ .lo = 14, .len = 1 }},
            .lshift_b, .rshift_b => &.{.{ .lo = 16, .len = 3 }},
            .lshift_h, .rshift_h => &.{.{ .lo = 16, .len = 4 }},
            .lshift_s, .rshift_s => &.{.{ .lo = 16, .len = 5 }},
            .lshift_d, .rshift_d => &.{.{ .lo = 16, .len = 6 }},
        };
    }

    pub fn mask(comptime self: Field) u32 {
        var m: u32 = 0;
        for (self.pieces()) |p| m |= ((@as(u32, 1) << @intCast(p.len)) - 1) << p.lo;
        return m;
    }

    pub fn stackPointer(self: Field) bool {
        return switch (self) {
            .rd_sp, .rn_sp, .offset, .unscaled, .indexed, .pair, .pair_pre, .pair_post, .base => true,
            else => false,
        };
    }

    pub fn element(self: Field) ?[]const u8 {
        return switch (self) {
            .lane5_b, .lane4_b => "b",
            .lane5_h, .lane4_h => "h",
            .lane5_s, .lane4_s => "s",
            .lane5_d, .lane4_d => "d",
            else => null,
        };
    }

    pub fn writesBack(self: Field) bool {
        return self == .pair_pre or self == .pair_post;
    }

    pub fn rightShiftWidth(self: Field) ?u7 {
        return switch (self) {
            .rshift_b => 8,
            .rshift_h => 16,
            .rshift_s => 32,
            .rshift_d => 64,
            else => null,
        };
    }
};

pub const Operand = machine.Operand(Field);

pub const Distinct = struct { a: u8, b: u8 };

pub const identity = ops.identity;
pub const predictable = ops.predictable;

pub const Entry = struct {
    mnemonic: []const u8,
    fixed: u32,
    operands: []const Operand = &.{},
    implicit: []const Implicit = &.{},
    flags: Flags = .{},
    features: Features = .{},
    control: Control = .next,
    suffix: []const u8 = "",
    distinct: []const Distinct = &.{},

    pub fn mask(comptime self: Entry) u32 {
        @setEvalBranchQuota(100_000);
        var variable: u32 = 0;
        for (self.operands) |op| variable |= op.field.mask();
        return ~variable;
    }

    pub fn name(comptime self: Entry) []const u8 {
        comptime {
            @setEvalBranchQuota(100_000);
            var out: []const u8 = self.mnemonic;
            for (self.operands, 0..) |op, k| {
                out = out ++ (if (k == 0) " " else ", ") ++ ops.operandName(op);
            }
            if (self.suffix.len != 0) out = out ++ " (" ++ self.suffix ++ ")";
            return out;
        }
    }

    pub fn identifier(comptime self: Entry) [:0]const u8 {
        comptime {
            @setEvalBranchQuota(100_000);
            var out: []const u8 = self.mnemonic;
            for (self.operands) |op| out = out ++ "_" ++ ops.operandToken(op);
            if (self.suffix.len != 0) out = out ++ "_" ++ self.suffix;
            return out ++ "";
        }
    }
};

pub const entries: []const Entry = table.entries;

pub const Id = blk: {
    @setEvalBranchQuota(1_000_000);
    var names: [entries.len][]const u8 = undefined;
    var values: [entries.len]u16 = undefined;
    for (entries, 0..) |e, k| {
        names[k] = e.identifier();
        values[k] = k;
    }
    break :blk @Enum(u16, .exhaustive, &names, &values);
};

pub const entry = ops.entry;
pub const describe = ops.describe;

pub const max_operands = blk: {
    var n: usize = 0;
    for (entries) |e| n = @max(n, e.operands.len);
    break :blk n;
};

pub const Mem = struct {
    base: u5,
    index: ?u5 = null,
    shift: bool = false,
    offset: i64 = 0,

    pub fn baseOffset(base: u5, offset: i64) Mem {
        return .{ .base = base, .offset = offset };
    }

    pub fn baseIndex(base: u5, index: u5, shift: bool) Mem {
        return .{ .base = base, .index = index, .shift = shift };
    }
};

pub const Value = union(enum) {
    none,
    reg: u5,
    mem: Mem,
    imm: i64,
    rel: i64,
    cond: Condition,
};

pub const Inst = struct {
    id: Id,
    operands: [max_operands]Value = @splat(.none),

    pub fn init(id: Id, values: []const Value) Inst {
        var result: Inst = .{ .id = id };
        @memcpy(result.operands[0..values.len], values);
        return result;
    }

    pub fn eql(a: Inst, b: Inst) bool {
        if (a.id != b.id) return false;
        for (a.operands, b.operands) |x, y| {
            if (!std.meta.eql(x, y)) return false;
        }
        return true;
    }
};

pub const max_bytes: usize = 4;

pub const Bytes = struct {
    buffer: [max_bytes]u8 = undefined,
    len: u8 = 0,

    pub fn slice(self: *const Bytes) []const u8 {
        return self.buffer[0..self.len];
    }

    pub fn word(self: *const Bytes) u32 {
        return std.mem.readInt(u32, &self.buffer, .little);
    }
};

pub const EncodeError = encoder.Error;
pub const encode = encoder.encode;

pub const DecodeError = decoder.Error;
pub const Decoded = decoder.Decoded;
pub const identify = decoder.identify;
pub const decodeAs = decoder.decodeAs;
pub const decode = decoder.decode;

pub const print = printer.print;
pub const sample = @import("sample.zig");

pub const Fields = bitmask.Fields;
pub const encodeBitmask = bitmask.encode;
pub const decodeBitmask = bitmask.decode;
pub const bitmask32 = bitmask.admits32;
pub const bitmask64 = bitmask.admits64;

pub const accessScale = ops.accessScale;
pub const displacement = ops.displacement;
pub const relocation = ops.relocation;
pub const admits = ops.admits;
pub const slots = ops.slots;
pub const flagEffect = ops.flagEffect;
pub const clobbers = ops.clobbers;

pub const Template = machine.Template(Id);
pub const Step = machine.Step(Id);

pub const derive = ops.derive;
pub const single = ops.single;
