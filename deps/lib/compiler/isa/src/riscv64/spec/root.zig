const std = @import("std");
const table = @import("table.zig");
const encoder = @import("encode.zig");
const decoder = @import("decode.zig");
const printer = @import("print.zig");
const register = @import("../register.zig");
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
pub const RoundingMode = register.RoundingMode;

pub const Class = enum(u8) {
    gpr = 0,
    fpr = 1,
    csr = 2,
};

pub const allocatable_classes: usize = 2;
pub const slot_bits: u16 = 64;
pub const address_class: u8 = @backingInt(Class.gpr);
pub const condition_bits: u7 = 4;
pub const frame_offset: Range = .of(32, true);

pub const gpr: u8 = @backingInt(Class.gpr);
pub const fpr: u8 = @backingInt(Class.fpr);
pub const csr: u8 = @backingInt(Class.csr);

pub const zero: Reg = .{ .class = gpr, .index = 0 };
pub const ra: Reg = .{ .class = gpr, .index = 1 };
pub const sp: Reg = .{ .class = gpr, .index = 2 };
pub const gp: Reg = .{ .class = gpr, .index = 3 };
pub const tp: Reg = .{ .class = gpr, .index = 4 };
pub const fp: Reg = .{ .class = gpr, .index = 8 };

pub const Flag = enum(u1) { none };
pub const Flags = machine.Flags(Flag);

pub const Features = packed struct(u8) {
    i: bool = false,
    m: bool = false,
    a: bool = false,
    f: bool = false,
    d: bool = false,
    zicsr: bool = false,
    zifencei: bool = false,
    reserved: u1 = 0,

    pub fn within(self: Features, available: Features) bool {
        const a: u8 = @bitCast(self);
        const b: u8 = @bitCast(available);
        return a & ~b == 0;
    }
};

pub const baseline: Features = .{
    .i = true,
    .m = true,
    .a = true,
    .f = true,
    .d = true,
    .zicsr = true,
    .zifencei = true,
};

pub const Field = enum(u5) {
    rd,
    rs1,
    rs2,
    rs3,
    imm12,
    uimm12,
    zimm5,
    shamt5,
    shamt6,
    imm20,
    bimm12,
    jimm20,
    load_mem,
    store_mem,
    amo_mem,
    fence_pred,
    fence_succ,
    rm,
    aqrl,

    pub const Piece = struct { lo: u5, len: u6 };

    pub fn pieces(comptime self: Field) []const Piece {
        return switch (self) {
            .rd => &.{.{ .lo = 7, .len = 5 }},
            .rs1, .zimm5 => &.{.{ .lo = 15, .len = 5 }},
            .rs2, .shamt5 => &.{.{ .lo = 20, .len = 5 }},
            .rs3 => &.{.{ .lo = 27, .len = 5 }},
            .imm12, .uimm12 => &.{.{ .lo = 20, .len = 12 }},
            .shamt6 => &.{.{ .lo = 20, .len = 6 }},
            .imm20 => &.{.{ .lo = 12, .len = 20 }},
            .bimm12 => &.{
                .{ .lo = 8, .len = 4 },
                .{ .lo = 25, .len = 6 },
                .{ .lo = 7, .len = 1 },
                .{ .lo = 31, .len = 1 },
            },
            .jimm20 => &.{
                .{ .lo = 21, .len = 10 },
                .{ .lo = 20, .len = 1 },
                .{ .lo = 12, .len = 8 },
                .{ .lo = 31, .len = 1 },
            },
            .load_mem => &.{
                .{ .lo = 15, .len = 5 },
                .{ .lo = 20, .len = 12 },
            },
            .store_mem => &.{
                .{ .lo = 15, .len = 5 },
                .{ .lo = 7, .len = 5 },
                .{ .lo = 25, .len = 7 },
            },
            .amo_mem => &.{.{ .lo = 15, .len = 5 }},
            .fence_pred => &.{.{ .lo = 24, .len = 4 }},
            .fence_succ => &.{.{ .lo = 20, .len = 4 }},
            .rm => &.{.{ .lo = 12, .len = 3 }},
            .aqrl => &.{.{ .lo = 25, .len = 2 }},
        };
    }

    pub fn mask(comptime self: Field) u32 {
        var m: u32 = 0;
        for (self.pieces()) |p| m |= ((@as(u32, 1) << @intCast(p.len)) - 1) << p.lo;
        return m;
    }
};

pub const Operand = machine.Operand(Field);

pub const Entry = struct {
    mnemonic: []const u8,
    fixed: u32,
    operands: []const Operand = &.{},
    implicit: []const Implicit = &.{},
    flags: Flags = .{},
    features: Features = .{ .i = true },
    control: Control = .next,
    suffix: []const u8 = "",

    pub fn mask(comptime self: Entry) u32 {
        @setEvalBranchQuota(100_000);
        var variable: u32 = 0;
        for (self.operands) |op| variable |= op.field.mask();
        return ~variable;
    }

    pub fn identifier(comptime self: Entry) [:0]const u8 {
        comptime {
            @setEvalBranchQuota(100_000);
            var out: []const u8 = ops.sanitize(self.mnemonic);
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
    offset: i64 = 0,

    pub fn baseOffset(base: u5, offset: i64) Mem {
        return .{ .base = base, .offset = offset };
    }
};

pub const Value = union(enum) {
    none,
    reg: u5,
    mem: Mem,
    imm: i64,
    rel: i64,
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
pub const decode = decoder.decode;

pub const print = printer.print;
pub const sample = @import("sample.zig");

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
