const std = @import("std");
const isa = @import("isa");

const mcfg = @import("mcfg");
const Builder = mcfg.Builder;
const Operand = mcfg.Operand;
const VReg = mcfg.function.VReg;

pub const Reg = mcfg.Reg;

pub const When = enum { always, registers };

pub fn Form(comptime Template: type) type {
    return struct {
        when: When = .always,
        template: Template,
    };
}

pub const Literal = struct {
    bytes: u8,
    alignment: std.mem.Alignment,
    write: *const fn (i64, []u8) void,
};

pub fn Def(comptime Template: type) type {
    return struct {
        name: [:0]const u8,
        forms: []const Form(Template),
        literal: ?Literal = null,
    };
}

pub const Clobbers = enum { none, call };

pub const Slot = struct {
    kind: mcfg.function.Kind,
    pos: mcfg.function.Pos = .early,
    constraint: mcfg.function.Constraint = .reg,
    class: u8 = 0,
};

pub const Desc = struct {
    operands: []const Slot = &.{},
    variadic: bool = false,
    flags: mcfg.function.Flags = .none,
    clobbers: Clobbers = .none,
    clobbered: []const Reg = &.{},
    terminator: bool = false,
};

pub const Pseudo = struct { name: [:0]const u8, desc: Desc, symbol: bool = false };

pub const pseudo = [_]Pseudo{
    .{ .name = "copy", .desc = .{} },
    .{ .name = "jump", .desc = .{ .terminator = true } },
    .{ .name = "args", .desc = .{ .variadic = true } },
    .{ .name = "ret", .desc = .{ .variadic = true, .terminator = true } },
    .{ .name = "call", .desc = .{ .variadic = true, .flags = .clobber, .clobbers = .call } },
    .{ .name = "call_direct", .desc = .{ .variadic = true, .flags = .clobber, .clobbers = .call } },
    .{ .name = "call_indirect", .desc = .{ .variadic = true, .flags = .clobber, .clobbers = .call } },
    .{ .name = "jmp_indirect", .desc = .{ .variadic = true, .terminator = true } },
    .{ .name = "jmp_direct", .desc = .{ .variadic = true, .terminator = true } },
    .{ .name = "syscall", .desc = .{ .variadic = true, .flags = .clobber, .clobbers = .call } },
};

pub fn Table(comptime spec: type, comptime pseudos: []const Pseudo, comptime defs: []const Def(spec.Template)) type {
    return struct {
        pub const Template = spec.Template;
        pub const Definition = Def(Template);
        pub const Width = spec.Range.Width;

        pub const Op = blk: {
            @setEvalBranchQuota(100_000);
            var names: [pseudos.len + defs.len][]const u8 = undefined;
            var values: [pseudos.len + defs.len]u16 = undefined;
            for (pseudos, 0..) |p, k| {
                names[k] = p.name;
                values[k] = k;
            }
            for (defs, 0..) |d, k| {
                names[pseudos.len + k] = d.name;
                values[pseudos.len + k] = pseudos.len + k;
            }
            break :blk @Enum(u16, .exhaustive, &names, &values);
        };

        pub fn def(comptime op: Op) ?Definition {
            const k = @backingInt(op);
            return if (k < pseudos.len) null else defs[k - pseudos.len];
        }

        pub fn defRuntime(op: Op) ?Definition {
            const k = @backingInt(op);
            return if (k < pseudos.len) null else defs[k - pseudos.len];
        }

        pub fn derived(comptime d: Definition) spec.Derived {
            comptime {
                const primary = spec.derive(d.forms[d.forms.len - 1].template);
                if (d.forms[d.forms.len - 1].when != .always) @compileError(d.name ++ ": the last form must always apply");
                for (d.forms[0 .. d.forms.len - 1]) |f| {
                    const other = spec.derive(f.template);
                    if (other.slots.len != primary.slots.len or other.flags != primary.flags or other.terminator != primary.terminator or other.clobbers.len != primary.clobbers.len) {
                        @compileError(d.name ++ ": forms derive different operands");
                    }
                    for (other.slots, primary.slots) |a, b| {
                        if (a.kind != b.kind or a.pos != b.pos or a.class != b.class) @compileError(d.name ++ ": forms derive different positions");
                        if (!std.meta.eql(a.constraint, b.constraint) and !(a.constraint == .any and b.constraint == .reg) and !(a.constraint == .reg and b.constraint == .any)) {
                            @compileError(d.name ++ ": forms derive different constraints");
                        }
                    }
                    if (!std.mem.eql(spec.Range, other.params, primary.params)) @compileError(d.name ++ ": forms take different parameters");
                }
                if (d.literal != null) {
                    if (primary.params.len != 1 or !std.meta.eql(primary.params[0], isa.machine.symbol_range)) @compileError(d.name ++ ": a literal needs a single symbol parameter");
                    var with_literal = primary;
                    with_literal.params = &.{spec.Range.of(64, true)};
                    return with_literal;
                }
                var total: u8 = 0;
                for (primary.params) |p| total += p.width().bits;
                if (total > 64) @compileError(d.name ++ ": parameters exceed 64 bits");
                return primary;
            }
        }

        fn derivedDesc(comptime d: Definition) Desc {
            comptime {
                const t = derived(d);
                if (t.clobbers.len != 0) @compileError(d.name ++ ": a template op clobbers registers it does not bind");
                var slots: [t.slots.len]Slot = undefined;
                for (t.slots, 0..) |s, k| slots[k] = .{
                    .kind = if (s.kind == .use) .use else .def,
                    .pos = if (s.pos == .early) .early else .late,
                    .constraint = switch (s.constraint) {
                        .reg => .reg,
                        .any => .any,
                        .fixed => |f| .{ .fixed = f },
                        .tied => |u| .{ .tied = u },
                    },
                    .class = s.class,
                };
                const final = slots;
                return .{
                    .operands = &final,
                    .flags = switch (t.flags) {
                        .none => .none,
                        .def => .def,
                        .use => .use,
                        .clobber => .clobber,
                        .use_def => @compileError(d.name ++ ": mcfg has no flag effect that reads and writes"),
                    },
                    .terminator = t.terminator,
                };
            }
        }

        const descs = blk: {
            @setEvalBranchQuota(10_000_000);
            var out = std.EnumArray(Op, Desc).initUndefined();
            for (std.enums.values(Op)) |op| out.set(op, if (def(op)) |d| derivedDesc(d) else pseudos[@backingInt(op)].desc);
            break :blk out;
        };

        pub fn zero(comptime op: Op) ?spec.Described {
            const described = comptime if (def(op)) |d| derived(d).zero else null;
            return described;
        }

        pub fn describe(op: Op) Desc {
            return descs.get(op);
        }

        const widths = blk: {
            @setEvalBranchQuota(10_000_000);
            var out: [pseudos.len + defs.len][]const Width = undefined;
            for (pseudos, 0..) |p, k| out[k] = if (p.symbol) &.{isa.machine.symbol_range.width()} else &.{};
            for (defs, 0..) |d, k| {
                const ranges = derived(d).params;
                var list: [ranges.len]Width = undefined;
                for (ranges, &list) |p, *x| x.* = p.width();
                const final = list;
                out[pseudos.len + k] = &final;
            }
            break :blk out;
        };

        pub fn params(op: Op) []const Width {
            return widths[@backingInt(op)];
        }

        pub fn range(op: Op, k: usize) Width {
            return params(op)[k];
        }

        pub fn admits(op: Op, k: usize, value: i64) bool {
            const p = params(op)[k];
            var r = spec.Range.scaled(p.bits, p.signed, p.scale);
            r.predicate = p.predicate;
            return r.contains(value);
        }

        fn offset(comptime op: Op, comptime k: usize) u7 {
            var at: u7 = 0;
            for (params(op)[0..k]) |p| at += p.bits;
            return at;
        }

        pub fn unpack(comptime op: Op, comptime k: usize, imm: i64) i64 {
            const p = comptime params(op)[k];
            const at = comptime offset(op, k);
            if (p.bits == 64) return imm;
            const raw: u64 = (@as(u64, @bitCast(imm)) >> @intCast(at)) & ((@as(u64, 1) << @intCast(p.bits)) - 1);
            if (!p.signed) return @as(i64, @intCast(raw)) << p.scale;
            const shift: u6 = @intCast(64 - @as(u7, p.bits));
            return (@as(i64, @bitCast(raw << shift)) >> shift) << p.scale;
        }

        pub fn unpackRuntime(op: Op, k: usize, imm: i64) i64 {
            const ps = params(op);
            const p = ps[k];
            if (p.bits == 64) return imm;
            var at: u7 = 0;
            for (ps[0..k]) |prev| at += prev.bits;
            const raw: u64 = (@as(u64, @bitCast(imm)) >> @intCast(at)) & ((@as(u64, 1) << @intCast(p.bits)) - 1);
            if (!p.signed) return @as(i64, @intCast(raw)) << p.scale;
            const shift: u6 = @intCast(64 - @as(u7, p.bits));
            return (@as(i64, @bitCast(raw << shift)) >> shift) << p.scale;
        }

        pub fn pack(op: Op, values: []const i64) i64 {
            const ps = params(op);
            std.debug.assert(ps.len == values.len);
            var imm: u64 = 0;
            var at: u7 = 0;
            for (ps, values) |p, v| {
                std.debug.assert(spec.Range.scaled(p.bits, p.signed, p.scale).contains(v));
                if (p.bits == 64) return v;
                imm |= (@as(u64, @bitCast(v >> p.scale)) & ((@as(u64, 1) << @intCast(p.bits)) - 1)) << @intCast(at);
                at += p.bits;
            }
            return @bitCast(imm);
        }

        pub fn inst(b: *Builder, block: u32, op: Op, vregs: []const VReg, imm: i64) !void {
            const desc = describe(op);
            std.debug.assert(!desc.variadic and !desc.terminator);
            std.debug.assert(desc.operands.len == vregs.len);
            var operands: [8]Operand = undefined;
            for (desc.operands, vregs, 0..) |slot, v, k| operands[k] = .{ .vreg = v, .kind = slot.kind, .pos = slot.pos, .constraint = slot.constraint };
            try b.inst(block, .{ .opcode = @backingInt(op), .operands = operands[0..vregs.len], .clobbers = desc.clobbered, .imm = imm, .flags = desc.flags });
        }

        pub fn terminate(b: *Builder, block: u32, op: Op, vregs: []const VReg, imm: i64, succs: []const mcfg.function.Succ) !void {
            const desc = describe(op);
            std.debug.assert(desc.terminator and !desc.variadic);
            var operands: [4]Operand = undefined;
            for (desc.operands, vregs, 0..) |slot, v, k| operands[k] = .{ .vreg = v, .kind = slot.kind, .pos = slot.pos, .constraint = slot.constraint };
            try b.terminate(block, .{ .opcode = @backingInt(op), .operands = operands[0..vregs.len], .clobbers = desc.clobbered, .imm = imm, .flags = desc.flags }, succs);
        }
    };
}
