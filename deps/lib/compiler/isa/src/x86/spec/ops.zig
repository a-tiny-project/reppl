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
const Reg = spec.Reg;
const Role = spec.Role;
const Slot = spec.Slot;
const Template = spec.Template;
const Upper = spec.Upper;

pub fn displacement(comptime operand: Operand) machine.Range {
    _ = operand;
    return .of(32, true);
}

fn decimal(comptime n: u16) []const u8 {
    return switch (n) {
        0 => "",
        8 => "8",
        16 => "16",
        32 => "32",
        64 => "64",
        128 => "128",
        256 => "256",
        512 => "512",
        else => @compileError("unnamed operand width"),
    };
}

fn vectorName(bits: u16) []const u8 {
    return switch (bits) {
        512 => "zmm",
        256 => "ymm",
        else => "xmm",
    };
}

fn vectorToken(bits: u16) []const u8 {
    return switch (bits) {
        512 => "z",
        256 => "y",
        else => "x",
    };
}

pub fn operandName(comptime op: Operand) []const u8 {
    return switch (op.kind) {
        .register => if (op.class == spec.xmm)
            vectorName(op.bits)
        else if (op.class == spec.mask)
            "k"
        else
            "r" ++ decimal(op.bits),
        .register_or_memory => if (op.class == spec.xmm)
            vectorName(op.bits) ++ "/m" ++ decimal(op.bits)
        else if (op.class == spec.mask)
            "k/m" ++ decimal(op.bits)
        else
            "r/m" ++ decimal(op.bits),
        .memory => if (op.access == .none) "m" else "m" ++ decimal(op.bits),
        .immediate => "imm" ++ decimal(op.encoded),
        .relative => "rel" ++ decimal(op.encoded),
        .condition => "",
    };
}

pub fn operandToken(comptime op: Operand) []const u8 {
    return switch (op.kind) {
        .register => if (op.class == spec.xmm)
            vectorToken(op.bits)
        else if (op.class == spec.mask)
            "k"
        else
            "r" ++ decimal(op.bits),
        .register_or_memory => if (op.class == spec.xmm)
            vectorToken(op.bits) ++ "m" ++ decimal(op.bits)
        else if (op.class == spec.mask)
            "km" ++ decimal(op.bits)
        else
            "rm" ++ decimal(op.bits),
        .memory => if (op.access == .none) "m" else "m" ++ decimal(op.bits),
        .immediate => "imm" ++ decimal(op.encoded),
        .relative => "rel" ++ decimal(op.encoded),
        .condition => "",
    };
}

pub fn masked(comptime e: Entry) bool {
    for (e.operands) |op| if (op.field == .aaa) return true;
    return false;
}

pub fn vectorBits(comptime e: Entry) u16 {
    return switch (e.encoding.form) {
        .legacy => 128,
        .vex => 256,
        .evex => 512,
    };
}

pub fn entry(comptime id: Id) Entry {
    @setEvalBranchQuota(100_000);
    return spec.entries[@backingInt(id)];
}

pub fn vectorUpper(e: Entry) Upper {
    return if (e.encoding.form == .legacy) .preserve else .zero;
}

pub fn describe(id: Id) *const Entry {
    return &spec.entries[@backingInt(id)];
}

pub fn relocationAt(id: Id, operand: usize, symbol: machine.Symbol, len: u8) machine.Reloc {
    const e = describe(id);
    const op = e.operands[operand];
    if (op.kind.admitsMemory()) {
        std.debug.assert(symbol.kind == .relative);
        var trailing: u8 = 0;
        for (e.operands) |o| if (o.kind == .immediate or o.kind == .relative) {
            trailing += @intCast(o.encoded / 8);
        };
        return .{
            .kind = .relative,
            .at = len - trailing - 4,
            .bytes = 4,
            .pieces = .{ .{ .len = 32 }, .{}, .{}, .{} },
            .shift = symbol.shift,
            .signed = true,
            .check = symbol.check,
            .got = symbol.got,
            .thread = symbol.thread,
            .origin = len,
        };
    }
    std.debug.assert(op.kind == .immediate or op.kind == .relative);
    const bytes: u8 = @intCast(op.encoded / 8);
    return .{
        .kind = symbol.kind,
        .at = len - bytes,
        .bytes = bytes,
        .pieces = .{ .{ .len = @intCast(op.encoded) }, .{}, .{}, .{} },
        .shift = symbol.shift,
        .signed = op.range().min < 0,
        .check = symbol.check,
        .got = symbol.got,
        .thread = symbol.thread,
        .origin = if (symbol.kind == .absolute or symbol.kind == .page_offset) 0 else len,
    };
}

pub fn relocation(
    comptime id: Id,
    comptime operand: usize,
    comptime symbol: machine.Symbol,
    len: u8,
) machine.Reloc {
    const op = comptime entry(id).operands[operand];
    if (comptime op.kind.admitsMemory()) {
        if (comptime symbol.kind != .relative) {
            @compileError(@tagName(id) ++ ": a memory operand holds a symbol only rip-relative");
        }
        const trailing: u8 = comptime blk: {
            var n: u8 = 0;
            for (entry(id).operands) |o| if (o.kind == .immediate or o.kind == .relative) {
                n += o.encoded / 8;
            };
            break :blk n;
        };
        return .{
            .kind = .relative,
            .at = len - trailing - 4,
            .bytes = 4,
            .pieces = .{ .{ .len = 32 }, .{}, .{}, .{} },
            .shift = symbol.shift,
            .signed = true,
            .check = symbol.check,
            .got = symbol.got,
            .thread = symbol.thread,
            .origin = len,
        };
    }
    if (comptime op.kind != .immediate and op.kind != .relative) {
        @compileError(@tagName(id) ++ ": a symbol bound to an operand that is not an immediate");
    }
    const bytes: u8 = comptime op.encoded / 8;
    return .{
        .kind = symbol.kind,
        .at = len - bytes,
        .bytes = bytes,
        .pieces = .{ .{ .len = @intCast(op.encoded) }, .{}, .{}, .{} },
        .shift = symbol.shift,
        .signed = comptime op.range().min < 0,
        .check = symbol.check,
        .got = symbol.got,
        .thread = symbol.thread,
        .origin = if (symbol.kind == .absolute or symbol.kind == .page_offset) 0 else len,
    };
}

pub fn admits(comptime id: Id, comptime operand: usize, value: i64) bool {
    const op = comptime entry(id).operands[operand];
    const r = comptime op.range();
    return value >= r.min and value <= r.max;
}

pub fn slots(comptime id: Id, comptime binding: []const Bind) []const Slot {
    return comptime machine.deriveSlots(
        Entry,
        entry(id),
        binding,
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
