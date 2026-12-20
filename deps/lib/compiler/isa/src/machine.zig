const std = @import("std");

const template = @import("template.zig");

pub const Template = template.Template;
pub const Step = template.Step;
pub const Arg = template.Arg;
pub const Address = template.Address;
pub const Segment = template.Segment;
pub const Imm = template.Imm;
pub const Role = template.Role;
pub const Derived = template.Derived;
pub const Described = template.Described;
pub const derive = template.derive;
pub const verify = template.verify;
pub const Report = template.Report;

pub const Access = enum(u2) {
    none = 0,
    read = 1,
    write = 2,
    read_write = 3,

    pub fn reads(self: Access) bool {
        return self == .read or self == .read_write;
    }

    pub fn writes(self: Access) bool {
        return self == .write or self == .read_write;
    }
};

pub const Upper = enum(u1) {
    zero = 0,
    preserve = 1,
};

pub const Extend = enum(u1) {
    sign = 0,
    zero = 1,
};

pub const Kind = enum(u3) {
    register = 0,
    memory = 1,
    register_or_memory = 2,
    immediate = 3,
    relative = 4,
    condition = 5,

    pub fn admitsRegister(self: Kind) bool {
        return self == .register or self == .register_or_memory;
    }

    pub fn admitsMemory(self: Kind) bool {
        return self == .memory or self == .register_or_memory;
    }
};

pub const Control = enum(u4) {
    next = 0,
    jump = 1,
    branch = 2,
    jump_indirect = 3,
    call = 4,
    call_indirect = 5,
    ret = 6,
    trap = 7,
    system = 8,

    pub fn branches(self: Control) bool {
        return switch (self) {
            .jump, .branch, .call => true,
            else => false,
        };
    }

    pub fn terminates(self: Control) bool {
        return switch (self) {
            .jump, .branch, .jump_indirect, .ret, .trap => true,
            .next, .call, .call_indirect, .system => false,
        };
    }
};

pub const Reg = struct {
    class: u8,
    index: u8,

    pub fn eql(a: Reg, b: Reg) bool {
        return a.class == b.class and a.index == b.index;
    }
};

pub const Defined = enum(u2) {
    always = 0,
    source_nonzero = 1,
    unequal = 2,
};

pub fn Operand(comptime Field: type) type {
    return struct {
        field: Field,
        kind: Kind,
        class: u8 = 0,
        bits: u16,
        access: Access = .none,
        upper: Upper = .zero,
        encoded: u8 = 0,
        extend: Extend = .sign,
        scale: u4 = 0,
        predicate: ?Predicate = null,
        defined: Defined = .always,

        const Self = @This();

        pub fn range(self: Self) Range {
            std.debug.assert(self.kind == .immediate or self.kind == .relative);
            var r = Range.scaled(@intCast(self.encoded), self.extend == .sign, self.scale);
            r.predicate = self.predicate;
            return r;
        }
    };
}

pub const Predicate = *const fn (i64) bool;

pub const Range = struct {
    min: i64,
    max: i64,
    scale: u4 = 0,
    predicate: ?Predicate = null,

    pub fn scaled(bits: u7, signed: bool, scale: u4) Range {
        const r = of(bits, signed);
        if (scale == 0) return r;
        return .{ .min = r.min << @intCast(scale), .max = r.max << @intCast(scale), .scale = scale };
    }

    pub fn of(bits: u7, signed: bool) Range {
        if (bits == 64) return .{ .min = std.math.minInt(i64), .max = std.math.maxInt(i64) };
        if (signed) return .{ .min = -(@as(i64, 1) << @intCast(bits - 1)), .max = (@as(i64, 1) << @intCast(bits - 1)) - 1 };
        return .{ .min = 0, .max = @intCast((@as(u64, 1) << @intCast(bits)) - 1) };
    }

    pub fn contains(self: Range, value: i64) bool {
        if (value < self.min or value > self.max) return false;
        if (value & ((@as(i64, 1) << self.scale) - 1) != 0) return false;
        if (self.predicate) |p| return p(value);
        return true;
    }

    pub fn intersect(comptime self: Range, comptime other: Range) Range {
        const predicate = if (self.predicate) |a| (if (other.predicate) |b| (if (a == b) a else @compileError("a parameter feeds fields with two different predicates")) else a) else other.predicate;
        return .{ .min = @max(self.min, other.min), .max = @min(self.max, other.max), .scale = @max(self.scale, other.scale), .predicate = predicate };
    }

    pub const Width = struct { bits: u7, signed: bool, scale: u4 = 0, predicate: ?Predicate = null };

    pub fn width(comptime self: Range) Width {
        for (1..65) |n| for ([_]bool{ true, false }) |signed| {
            if (n + @as(usize, self.scale) > 64) continue;
            const r = Range.scaled(n, signed, self.scale);
            if (r.min == self.min and r.max == self.max) return .{ .bits = n, .signed = signed, .scale = self.scale, .predicate = self.predicate };
        };
        @compileError("a parameter range is not the range of a signed or unsigned field");
    }
};

pub const Reloc = struct {
    pub const Mode = enum(u3) { absolute, relative, page, page_offset, pcrel_hi20, pcrel_lo12 };
    pub const Piece = struct { lo: u6 = 0, len: u7 = 0 };
    pub const page_bits = 12;

    kind: Mode,
    at: u8 = 0,
    bytes: u8,
    pieces: [4]Piece = @splat(.{}),
    shift: u6 = 0,
    signed: bool = false,
    check: bool = true,
    got: bool = false,
    thread: bool = false,
    origin: u8 = 0,

    pub const Error = error{ RelocationOutOfRange, RelocationMisaligned };

    pub fn width(self: Reloc) u7 {
        var total: u7 = 0;
        for (self.pieces) |p| total += p.len;
        return total;
    }

    pub fn value(self: Reloc, symbol: u64, place: u64) i64 {
        const page_mask: u64 = (@as(u64, 1) << page_bits) - 1;
        return @bitCast(switch (self.kind) {
            .absolute => symbol,
            .relative => symbol -% (place +% self.origin),
            .page => (symbol & ~page_mask) -% (place & ~page_mask),
            .page_offset => symbol & page_mask,
            .pcrel_hi20 => ((symbol -% (place +% self.origin)) +% (@as(u64, 1) << (page_bits - 1))) & ~page_mask,
            .pcrel_lo12 => symbol -% (place -% self.origin),
        });
    }

    pub fn field(self: Reloc, v: i64) Error!u64 {
        if (self.check and v & ((@as(i64, 1) << self.shift) - 1) != 0) return error.RelocationMisaligned;
        const shifted = v >> self.shift;
        const bits = self.width();
        if (self.check and bits < 64) {
            const r = Range.of(bits, self.signed);
            if (shifted < r.min or shifted > r.max) return error.RelocationOutOfRange;
        }
        const raw: u64 = @bitCast(shifted);
        return if (bits >= 64) raw else raw & ((@as(u64, 1) << @intCast(bits)) - 1);
    }

    pub fn apply(self: Reloc, instruction: []u8, symbol: u64, place: u64) Error!void {
        self.insert(instruction, try self.field(self.value(symbol, place)));
    }

    pub fn insert(self: Reloc, instruction: []u8, raw: u64) void {
        var rest = raw;
        const at = instruction[self.at..][0..self.bytes];
        var word: u64 = 0;
        for (at, 0..) |b, k| word |= @as(u64, b) << @intCast(8 * k);
        for (self.pieces) |p| {
            if (p.len == 0) continue;
            const mask: u64 = if (p.len >= 64) ~@as(u64, 0) else ((@as(u64, 1) << @intCast(p.len)) - 1);
            word = (word & ~(mask << p.lo)) | ((rest & mask) << p.lo);
            rest = if (p.len >= 64) 0 else rest >> @intCast(p.len);
        }
        for (at, 0..) |*b, k| b.* = @truncate(word >> @intCast(8 * k));
    }
};

pub const Symbol = struct {
    param: u8,
    kind: Reloc.Mode,
    shift: u6 = 0,
    check: bool = true,
    got: bool = false,
    thread: bool = false,
};

pub const symbol_range: Range = .of(32, false);

pub const Place = union(enum) {
    register: Reg,
    stack,
};

pub const Implicit = struct {
    place: Place,
    bits: u16,
    access: Access,
    upper: Upper = .zero,
    defined: Defined = .always,
};

pub fn Flags(comptime Flag: type) type {
    return struct {
        pub const Set = std.EnumSet(Flag);

        read: Set = .empty,
        condition: bool = false,
        defined: Set = .empty,
        undefined: Set = .empty,
        when: When = .always,
        zero: Zero = .other,

        pub const When = enum(u1) { always, count_nonzero };
        pub const Zero = enum(u1) { other, result };

        const Self = @This();

        pub fn written(self: Self) Set {
            return self.defined.unionWith(self.undefined);
        }

        pub fn reads(self: Self) bool {
            return self.condition or self.read.count() != 0;
        }

        pub fn writes(self: Self) bool {
            return self.written().count() != 0;
        }
    };
}

pub const SlotKind = enum(u1) { use, def };
pub const Pos = enum(u1) { early, late };

pub const Constraint = union(enum) {
    reg,
    any,
    fixed: u8,
    tied: u8,
};

pub const Source = union(enum) {
    operand: u8,
    base: u8,
    index: u8,
    implicit: u8,
};

pub const Slot = struct {
    kind: SlotKind,
    pos: Pos,
    constraint: Constraint,
    class: u8,
    source: Source,
};

pub const Bind = enum(u2) {
    value = 0,
    register = 1,
    base = 2,
    base_index = 3,
};

pub const FlagEffect = enum(u3) { none, def, use, use_def, clobber };

pub fn flagEffect(comptime F: type, flags: F) FlagEffect {
    const r = flags.reads();
    const w = flags.writes();
    if (r and w) return .use_def;
    if (r) return .use;
    if (w) return .def;
    return .none;
}

pub fn deriveSlots(
    comptime Entry: type,
    comptime entry: Entry,
    comptime binding: []const Bind,
    comptime allocatable: usize,
    comptime address_class: u8,
    comptime slot_bits: u16,
) []const Slot {
    comptime {
        var defs: []const Slot = &.{};
        var uses: []const Slot = &.{};
        var tied: []const ?u8 = &.{};
        for (entry.operands, 0..) |op, k| {
            const bind: Bind = if (k < binding.len) binding[k] else .value;
            switch (op.kind) {
                .immediate, .relative, .condition => continue,
                .register, .register_or_memory => if (bind == .value or bind == .register) {
                    const reads = op.access.reads();
                    const constraint: Constraint = if (op.kind == .register_or_memory and bind == .value and op.access == .read and op.bits <= slot_bits) .any else .reg;
                    if (reads) {
                        uses = uses ++ .{Slot{ .kind = .use, .pos = .early, .constraint = constraint, .class = op.class, .source = .{ .operand = k } }};
                    }
                    if (op.access.writes()) {
                        defs = defs ++ .{Slot{ .kind = .def, .pos = .late, .constraint = .reg, .class = op.class, .source = .{ .operand = k } }};
                        tied = tied ++ .{if (op.access == .read_write) @as(?u8, uses.len - 1) else null};
                    }
                    continue;
                },
                .memory => {},
            }
            std.debug.assert(op.kind.admitsMemory());
            const base_bind: Bind = if (bind == .value or bind == .register) .base else bind;
            uses = uses ++ .{Slot{ .kind = .use, .pos = .early, .constraint = .reg, .class = address_class, .source = .{ .base = k } }};
            if (base_bind == .base_index) {
                uses = uses ++ .{Slot{ .kind = .use, .pos = .early, .constraint = .reg, .class = address_class, .source = .{ .index = k } }};
            }
        }
        for (entry.implicit, 0..) |imp, k| {
            const reg = switch (imp.place) {
                .register => |r| r,
                .stack => continue,
            };
            if (reg.class >= allocatable) continue;
            if (imp.access.reads()) {
                uses = uses ++ .{Slot{ .kind = .use, .pos = .early, .constraint = .{ .fixed = reg.index }, .class = reg.class, .source = .{ .implicit = k } }};
            }
            if (imp.access.writes()) {
                defs = defs ++ .{Slot{ .kind = .def, .pos = .late, .constraint = .{ .fixed = reg.index }, .class = reg.class, .source = .{ .implicit = k } }};
                tied = tied ++ .{@as(?u8, null)};
            }
        }
        var out: [defs.len + uses.len]Slot = undefined;
        for (defs, tied, 0..) |d, t, k| {
            out[k] = d;
            if (t) |u| out[k].constraint = .{ .tied = defs.len + u };
        }
        for (uses, 0..) |u, k| out[defs.len + k] = u;
        const final = out;
        return &final;
    }
}
