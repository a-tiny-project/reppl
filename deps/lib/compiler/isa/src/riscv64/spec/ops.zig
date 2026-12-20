const std = @import("std");
const spec = @import("root.zig");

const machine = spec.machine;
const Access = spec.Access;
const Arg = spec.Arg;
const Bind = spec.Bind;
const Derived = spec.Derived;
const Entry = spec.Entry;
const FlagEffect = spec.FlagEffect;
const Flags = spec.Flags;
const Id = spec.Id;
const Operand = spec.Operand;
const Range = spec.Range;
const Reg = spec.Reg;
const Role = spec.Role;
const Slot = spec.Slot;
const Template = spec.Template;

pub fn sanitize(comptime text: []const u8) []const u8 {
    comptime {
        var out: [text.len]u8 = undefined;
        for (text, 0..) |c, k| out[k] = if (c == '.') '_' else c;
        const final = out;
        return &final;
    }
}

fn decimal(comptime n: u16) []const u8 {
    return std.fmt.comptimePrint("{d}", .{n});
}

fn registerToken(comptime op: Operand) []const u8 {
    return if (op.class == spec.fpr) switch (op.bits) {
        32 => "fs",
        64 => "fd",
        else => @compileError("unnamed register width"),
    } else switch (op.bits) {
        32 => "w",
        64 => "x",
        else => @compileError("unnamed register width"),
    };
}

pub fn operandToken(comptime op: Operand) []const u8 {
    return switch (op.kind) {
        .register, .register_or_memory => registerToken(op),
        .memory => switch (op.field) {
            .load_mem => "ml",
            .store_mem => "ms",
            .amo_mem => "ma",
            else => unreachable,
        } ++ decimal(op.bits),
        .immediate => switch (op.field) {
            .rm => "rm",
            .aqrl => "aqrl",
            .uimm12 => "csr",
            .zimm5 => "zimm5",
            .fence_pred => "pred",
            .fence_succ => "succ",
            else => "imm" ++ decimal(op.encoded),
        },
        .relative => "rel" ++ decimal(op.encoded),
        .condition => "cond",
    };
}

pub fn entry(comptime id: Id) Entry {
    return spec.entries[@backingInt(id)];
}

pub fn describe(id: Id) *const Entry {
    return &spec.entries[@backingInt(id)];
}

pub fn displacement(comptime operand: Operand) Range {
    return switch (operand.field) {
        .load_mem, .store_mem => .of(12, true),
        .amo_mem => .{ .min = 0, .max = 0 },
        else => @compileError("not an address field"),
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
            if (symbol.kind != .pcrel_lo12) {
                @compileError(
                    @tagName(id) ++ ": a memory offset holds only a pcrel_lo12 relocation",
                );
            }
            var pieces: [4]machine.Reloc.Piece = @splat(.{});
            const src = op.field.pieces()[1..];
            for (src, 0..) |p, k| pieces[k] = .{ .lo = p.lo, .len = p.len };
            break :blk .{
                .kind = .pcrel_lo12,
                .bytes = 4,
                .pieces = pieces,
                .shift = symbol.shift,
                .signed = true,
                .check = false,
                .got = symbol.got,
                .thread = symbol.thread,
                .origin = 4,
            };
        }
        if (op.kind != .immediate and op.kind != .relative) {
            @compileError(
                @tagName(id) ++ ": a symbol bound to an operand that is not an immediate",
            );
        }
        var pieces: [4]machine.Reloc.Piece = @splat(.{});
        for (op.field.pieces(), 0..) |p, k| pieces[k] = .{ .lo = p.lo, .len = p.len };
        break :blk .{
            .kind = symbol.kind,
            .bytes = 4,
            .pieces = pieces,
            .shift = symbol.shift + op.scale,
            .signed = op.range().min < 0,
            .check = if (symbol.kind == .pcrel_lo12) false else symbol.check,
            .got = symbol.got,
            .thread = symbol.thread,
            .origin = if (symbol.kind == .pcrel_lo12) 4 else 0,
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
        for (e.operands, 0..) |_, k| {
            out[k] = if (k < binding.len) binding[k] else .value;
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
    return comptime machine.derive(spec, t);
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
