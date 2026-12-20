const std = @import("std");
const spec = @import("root.zig");

const machine = spec.machine;
const Access = spec.Access;
const Arg = spec.Arg;
const Bind = spec.Bind;
const Condition = spec.Condition;
const Derived = spec.Derived;
const Entry = spec.Entry;
const FlagEffect = spec.FlagEffect;
const Flags = spec.Flags;
const Id = spec.Id;
const Inst = spec.Inst;
const Operand = spec.Operand;
const Range = spec.Range;
const Reg = spec.Reg;
const Role = spec.Role;
const Slot = spec.Slot;
const Template = spec.Template;
const Value = spec.Value;

pub fn reads(cond: Condition) Flags.Set {
    return switch (@as(u3, @intCast(@backingInt(cond) >> 1))) {
        0 => .initMany(&.{.z}),
        1 => .initMany(&.{.c}),
        2 => .initMany(&.{.n}),
        3 => .initMany(&.{.v}),
        4 => .initMany(&.{ .c, .z }),
        5 => .initMany(&.{ .n, .v }),
        6 => .initMany(&.{ .z, .n, .v }),
        7 => .empty,
    };
}

pub fn identity(comptime op: Operand, value: Value) ?Reg {
    return switch (value) {
        .reg => |r| if (op.class == spec.gpr and r == 31 and comptime op.field.stackPointer())
            spec.sp
        else
            .{ .class = op.class, .index = r },
        .mem => |m| if (m.base == 31) spec.sp else .{ .class = spec.gpr, .index = m.base },
        else => null,
    };
}

pub fn predictable(inst: Inst) bool {
    @setEvalBranchQuota(100_000);
    switch (inst.id) {
        inline else => |id| {
            const e = comptime entry(id);
            inline for (e.distinct) |d| {
                const a = identity(e.operands[d.a], inst.operands[d.a]);
                const b = identity(e.operands[d.b], inst.operands[d.b]);
                if (a != null and b != null and a.?.eql(b.?)) return false;
            }
            return true;
        },
    }
}

fn registerToken(comptime op: Operand) []const u8 {
    const letter = if (op.class == spec.fpr) switch (op.bits) {
        8 => "b",
        16 => "h",
        32 => "s",
        64 => "d",
        128 => "q",
        else => @compileError("unnamed register width"),
    } else switch (op.bits) {
        32 => "w",
        64 => "x",
        else => @compileError("unnamed register width"),
    };
    return letter ++ (if (op.field.stackPointer()) "sp" else "");
}

fn decimal(comptime n: u16) []const u8 {
    return std.fmt.comptimePrint("{d}", .{n});
}

pub fn operandToken(comptime op: Operand) []const u8 {
    return switch (op.kind) {
        .register, .register_or_memory => registerToken(op),
        .memory => switch (op.field) {
            .offset => "m",
            .unscaled => "mu",
            .indexed => "mi",
            .pair => "mp",
            .pair_pre => "mpre",
            .pair_post => "mpost",
            .base => "mb",
            else => unreachable,
        } ++ decimal(op.bits),
        .immediate => switch (op.field) {
            .bitmask => "bimm" ++ decimal(op.bits),
            .sh, .hw, .shift => @tagName(op.field),
            else => "imm" ++ decimal(op.encoded),
        },
        .relative => (if (op.scale == 12) "page" else "rel") ++ decimal(op.encoded),
        .condition => "cond",
    };
}

pub fn operandName(comptime op: Operand) []const u8 {
    return switch (op.kind) {
        .register, .register_or_memory => blk: {
            const t = registerToken(op);
            break :blk if (op.field.stackPointer()) t[0..1] ++ "|sp" else t;
        },
        .memory => switch (op.field) {
            .offset => "[xn|sp, #uimm]",
            .unscaled => "[xn|sp, #simm9]",
            .indexed => "[xn|sp, xm{, lsl #s}]",
            .pair => "[xn|sp, #simm7]",
            .pair_pre => "[xn|sp, #simm7]!",
            .pair_post => "[xn|sp], #simm7",
            .base => "[xn|sp]",
            else => unreachable,
        },
        .immediate, .relative => "#" ++ operandToken(op),
        .condition => "cond",
    };
}

pub fn entry(comptime id: Id) Entry {
    return spec.entries[@backingInt(id)];
}

pub fn describe(id: Id) *const Entry {
    return &spec.entries[@backingInt(id)];
}

pub fn accessScale(op: Operand) u4 {
    return switch (op.bits) {
        8 => 0,
        16 => 1,
        32 => 2,
        64 => 3,
        128 => 4,
        else => if (@inComptime()) @compileError("unnamed access width") else unreachable,
    };
}

pub fn displacement(operand: Operand) Range {
    return switch (operand.field) {
        .offset => .scaled(12, false, accessScale(operand)),
        .unscaled => .of(9, true),
        .indexed => .{ .min = 0, .max = 0 },
        .pair, .pair_pre, .pair_post => .scaled(7, true, accessScale(operand)),
        .base => .{ .min = 0, .max = 0 },
        else => if (@inComptime()) @compileError("not an address field") else unreachable,
    };
}

pub fn relocation(
    comptime id: Id,
    comptime operand: usize,
    comptime symbol: machine.Symbol,
    len: u8,
) machine.Reloc {
    _ = len;
    return comptime blk: {
        const op = entry(id).operands[operand];
        if (op.kind == .memory) {
            if (op.field != .offset) {
                @compileError(@tagName(id) ++ ": only a scaled unsigned offset holds a symbol");
            }
            if (symbol.kind != .page_offset) {
                @compileError(@tagName(id) ++ ": a memory offset holds only a page offset");
            }
            const p = op.field.pieces()[1];
            break :blk .{
                .kind = .page_offset,
                .bytes = 4,
                .pieces = .{ .{ .lo = p.lo, .len = p.len }, .{}, .{}, .{} },
                .shift = symbol.shift + accessScale(op),
                .check = symbol.check,
                .got = symbol.got,
                .thread = symbol.thread,
            };
        }
        if (op.kind != .immediate and op.kind != .relative) {
            @compileError(
                @tagName(id) ++ ": a symbol bound to an operand that is not an immediate",
            );
        }
        if (op.field == .bitmask or op.field.rightShiftWidth() != null) {
            @compileError(@tagName(id) ++ ": an immediate field of this kind cannot hold a symbol");
        }
        var pieces: [4]machine.Reloc.Piece = @splat(.{});
        for (op.field.pieces(), 0..) |p, k| pieces[k] = .{ .lo = p.lo, .len = p.len };
        break :blk .{
            .kind = symbol.kind,
            .bytes = 4,
            .pieces = pieces,
            .shift = symbol.shift + op.scale,
            .signed = op.range().min < 0,
            .check = symbol.check,
            .got = symbol.got,
            .thread = symbol.thread,
        };
    };
}

pub fn admits(comptime id: Id, comptime operand: usize, value: i64) bool {
    const op = comptime entry(id).operands[operand];
    return (comptime op.range()).contains(value);
}

fn defaultBinding(comptime id: Id, comptime binding: []const Bind) []const Bind {
    comptime {
        const e = entry(id);
        var out: [e.operands.len]Bind = undefined;
        for (e.operands, 0..) |op, k| {
            if (op.kind == .memory and op.field.writesBack()) {
                @compileError(@tagName(id) ++ ": a write-back address has no machine CFG slots");
            }
            out[k] = if (k < binding.len)
                binding[k]
            else if (op.kind == .memory and op.field == .indexed)
                .base_index
            else
                .value;
        }
        const final = out;
        return &final;
    }
}

pub fn slots(comptime id: Id, comptime binding: []const Bind) []const Slot {
    return comptime machine.deriveSlots(
        Entry,
        entry(id),
        defaultBinding(id, binding),
        spec.allocatable_classes,
        spec.gpr,
        spec.slot_bits,
    );
}

pub fn flagEffect(comptime id: Id) FlagEffect {
    return comptime machine.flagEffect(Flags, entry(id).flags);
}

pub fn clobbers(comptime id: Id) []const Reg {
    comptime {
        var out: []const Reg = &.{};
        for (entry(id).implicit) |imp| switch (imp.place) {
            .register => |r| if (imp.access.writes()) {
                out = out ++ .{r};
            },
            .stack => {},
        };
        return out;
    }
}

pub fn derive(comptime t: Template) Derived {
    comptime {
        for (t.steps) |s| for (entry(s.id).operands, s.args) |op, arg| {
            if (op.kind == .memory and op.field.writesBack() and arg == .address and
                arg.address.base != null and arg.address.base.? == .operand)
            {
                @compileError(
                    @tagName(s.id) ++
                        ": a template cannot write back to an allocated base register",
                );
            }
            if (op.kind == .memory and arg == .address and
                (op.field == .indexed) != (arg.address.index != null))
            {
                @compileError(
                    @tagName(s.id) ++ ": an indexed address needs exactly an index register",
                );
            }
        };
        return machine.derive(spec, t);
    }
}

pub fn single(comptime id: Id) Template {
    comptime {
        const derived = slots(id, &.{});
        const e = entry(id);
        var roles: [derived.len]Role = undefined;
        for (derived, 0..) |s, k| roles[k] = if (s.kind == .use) .use else .def;
        const Find = struct {
            fn slot(kind: machine.SlotKind, source: machine.Source) u8 {
                for (derived, 0..) |s, k| {
                    if (s.kind == kind and std.meta.eql(s.source, source)) return k;
                }
                @compileError("no slot");
            }
            fn bind(access: Access, source: machine.Source) Arg {
                return switch (access) {
                    .read => .{ .read = slot(.use, source) },
                    .write => .{ .write = slot(.def, source) },
                    .read_write => .{
                        .rw = .{ .read = slot(.use, source), .write = slot(.def, source) },
                    },
                    .none => unreachable,
                };
            }
        };
        var args: [e.operands.len]Arg = undefined;
        var params: u8 = 0;
        for (e.operands, 0..) |op, k| {
            args[k] = switch (op.kind) {
                .immediate, .relative, .condition => blk: {
                    params += 1;
                    break :blk .{ .imm = .{ .param = params - 1 } };
                },
                .memory => .{ .address = .{
                    .base = .{ .operand = Find.slot(.use, .{ .base = k }) },
                    .index = if (op.field == .indexed)
                        Find.slot(.use, .{ .index = k })
                    else
                        null,
                    .scale = if (op.field == .indexed) accessScale(op) else 0,
                } },
                .register, .register_or_memory => Find.bind(op.access, .{ .operand = k }),
            };
        }
        var implicit: [e.implicit.len]?Arg = @splat(null);
        for (e.implicit, 0..) |imp, k| switch (imp.place) {
            .register => |r| if (r.class < spec.allocatable_classes) {
                implicit[k] = Find.bind(imp.access, .{ .implicit = k });
            },
            .stack => {},
        };
        const final_roles = roles;
        const final_args = args;
        const final_implicit = implicit;
        return .{
            .operands = &final_roles,
            .steps = &.{.{ .id = id, .args = &final_args, .implicit = &final_implicit }},
        };
    }
}
