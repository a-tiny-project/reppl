const std = @import("std");
const machine = @import("machine.zig");

const Reg = machine.Reg;
const Slot = machine.Slot;
const Constraint = machine.Constraint;
const FlagEffect = machine.FlagEffect;
const Range = machine.Range;

pub const Role = enum(u1) { use, def };

pub const Imm = union(enum) {
    literal: i64,
    param: u8,
    symbol: machine.Symbol,
};

pub const Base = union(enum) {
    operand: u8,
    register: Reg,
    frame,
    pc,
};

pub const Segment = enum(u2) { none, fs, gs };

pub const Address = struct {
    segment: Segment = .none,
    base: ?Base = null,
    index: ?u8 = null,
    scale: u3 = 0,
    disp: Imm = .{ .literal = 0 },
};

pub const ReadWrite = struct { read: u8, write: u8 };

pub const Arg = union(enum) {
    read: u8,
    write: u8,
    rw: ReadWrite,
    clear: u8,
    register: Reg,
    reserved: Reg,
    address: Address,
    imm: Imm,
    target: u8,
    past,
};

pub fn Step(comptime Id: type) type {
    return struct {
        id: Id,
        args: []const Arg = &.{},
        implicit: []const ?Arg = &.{},
    };
}

pub fn Template(comptime Id: type) type {
    return struct {
        operands: []const Role,
        steps: []const Step(Id),
        in_register: []const u8 = &.{},
    };
}

pub const Events = struct {
    reads: []const u8 = &.{},
    writes: []const u8 = &.{},
    scratch: []const Reg = &.{},
};

pub const Described = struct { operand: u8, bits: u16 };

pub const Derived = struct {
    slots: []const Slot,
    clobbers: []const Reg,
    flags: FlagEffect,
    zero: ?Described,
    terminator: bool,
    events: []const Events,
    params: []const Range,
};

const max_params = 8;

fn contains(comptime list: []const u8, comptime value: u8) bool {
    for (list) |x| if (x == value) return true;
    return false;
}

fn containsReg(comptime list: []const Reg, comptime value: Reg) bool {
    for (list) |x| if (x.eql(value)) return true;
    return false;
}

pub fn derive(comptime isa: type, comptime t: Template(isa.Id)) Derived {
    comptime {
        @setEvalBranchQuota(1_000_000);
        const n = t.operands.len;
        var fixed: [n]?u8 = @splat(null);
        var class: [n]?u8 = @splat(null);
        var tie: [n]?u8 = @splat(null);
        var any_ok: [n]bool = @splat(true);
        var events: [t.steps.len]Events = @splat(.{});
        var clobbers: []const Reg = &.{};
        var flags_written = false;
        var flags_external = false;
        var flags_defined = false;
        var zero: ?Described = null;
        var terminator = false;
        var passed: ?usize = null;

        var params: [max_params]?Range = @splat(null);
        var param_count: usize = 0;

        const Note = struct {
            fn param(p: *[max_params]?Range, count: *usize, k: u8, r: Range) void {
                if (k >= max_params) @compileError("template parameter index out of range");
                p[k] = if (p[k]) |old| old.intersect(r) else r;
                if (p[k].?.min > p[k].?.max) @compileError(std.fmt.comptimePrint("template parameter {d} fits no field it feeds", .{k}));
                count.* = @max(count.*, k + 1);
            }
            fn setClass(c: *[n]?u8, k: u8, value: u8) void {
                if (c[k]) |old| if (old != value) @compileError("template operand bound to two register classes");
                c[k] = value;
            }
            fn setFixed(f: *[n]?u8, k: u8, value: ?u8) void {
                const v = value orelse return;
                if (f[k]) |old| if (old != v) @compileError("template operand fixed to two registers");
                f[k] = v;
            }
        };

        for (t.steps, 0..) |step, i| {
            const e = isa.entry(step.id);
            if (step.args.len != e.operands.len) @compileError("template step " ++ @tagName(step.id) ++ " binds the wrong number of operands");
            if (step.implicit.len > e.implicit.len) @compileError("template step " ++ @tagName(step.id) ++ " binds too many implicit operands");
            var ev: Events = .{};
            for (e.operands, step.args) |op, arg| {
                switch (op.kind) {
                    .immediate, .condition, .relative => switch (arg) {
                        .imm => |v| switch (v) {
                            .literal => {},
                            .param => |k| Note.param(&params, &param_count, k, if (op.kind == .condition) Range.of(isa.condition_bits, false) else op.range()),
                            .symbol => |sym| {
                                if (op.kind == .condition) @compileError(@tagName(step.id) ++ ": a symbol bound to a condition");
                                Note.param(&params, &param_count, sym.param, machine.symbol_range);
                            },
                        },
                        .target => if (op.kind != .relative) @compileError(@tagName(step.id) ++ ": target bound to an operand that is not relative"),
                        .past => {
                            if (op.kind != .relative or e.control != .branch) @compileError(@tagName(step.id) ++ ": only a conditional branch passes over the rest of a template");
                            if (passed != null) @compileError(@tagName(step.id) ++ ": a template passes over its steps from one branch");
                            passed = i;
                        },
                        else => @compileError(@tagName(step.id) ++ ": immediate operand needs an immediate"),
                    },
                    .memory, .register, .register_or_memory => switch (arg) {
                        .address => |a| {
                            if (!op.kind.admitsMemory()) @compileError(@tagName(step.id) ++ ": address bound to a register operand");
                            if (a.disp == .symbol) Note.param(&params, &param_count, a.disp.symbol.param, machine.symbol_range);
                            if (a.base != null and a.base.? == .pc and a.disp != .symbol) @compileError(@tagName(step.id) ++ ": a pc-relative address names a symbol");
                            if (a.disp == .param) Note.param(&params, &param_count, a.disp.param, if (a.base != null and a.base.? == .frame) isa.frame_offset else isa.displacement(op));
                            for ([_]?u8{ if (a.base) |b| switch (b) {
                                .operand => |k| k,
                                .register, .frame, .pc => null,
                            } else null, a.index }) |maybe| if (maybe) |k| {
                                if (t.operands[k] != .use) @compileError("an address register must be a use");
                                Note.setClass(&class, k, isa.address_class);
                                any_ok[k] = false;
                                ev.reads = ev.reads ++ .{k};
                            };
                        },
                        .read => |k| {
                            if (!op.kind.admitsRegister() or op.access != .read) @compileError(@tagName(step.id) ++ ": read bound to an operand that is not read only");
                            Note.setClass(&class, k, op.class);
                            if (!(op.kind == .register_or_memory and op.bits <= isa.slot_bits)) any_ok[k] = false;
                            ev.reads = ev.reads ++ .{k};
                        },
                        .write => |k| {
                            if (!op.kind.admitsRegister() or op.access != .write) @compileError(@tagName(step.id) ++ ": write bound to an operand that is not write only");
                            if (t.operands[k] != .def) @compileError("a write must bind a definition");
                            Note.setClass(&class, k, op.class);
                            ev.writes = ev.writes ++ .{k};
                        },
                        .clear => |k| {
                            if (!op.kind.admitsRegister() or op.access == .none) @compileError(@tagName(step.id) ++ ": clear bound to an operand that is not a register");
                            if (t.operands[k] != .def) @compileError("a clear must bind a definition");
                            Note.setClass(&class, k, op.class);
                            if (op.access.writes() and !contains(ev.writes, k)) ev.writes = ev.writes ++ .{k};
                        },
                        .rw => |rw| {
                            const kept = op.access == .write and passed != null and passed.? != i;
                            if (!op.kind.admitsRegister() or (op.access != .read_write and !kept)) @compileError(@tagName(step.id) ++ ": rw bound to an operand that is not read and written, nor written by a step a branch may pass over");
                            if (t.operands[rw.write] != .def) @compileError("an rw must write a definition");
                            Note.setClass(&class, rw.read, op.class);
                            Note.setClass(&class, rw.write, op.class);
                            any_ok[rw.read] = false;
                            ev.reads = ev.reads ++ .{rw.read};
                            ev.writes = ev.writes ++ .{rw.write};
                            if (rw.read != rw.write and t.operands[rw.read] == .use) {
                                if (tie[rw.write]) |old| if (old != rw.read) @compileError("a definition tied to two uses");
                                tie[rw.write] = rw.read;
                            }
                        },
                        .register => |r| {
                            if (op.access.writes()) {
                                if (!containsReg(ev.scratch, r)) ev.scratch = ev.scratch ++ .{r};
                            }
                        },
                        .reserved => {},
                        .imm, .target, .past => @compileError(@tagName(step.id) ++ ": immediate bound to a register or memory operand"),
                    },
                }
            }
            for (e.implicit, 0..) |imp, j| {
                const r = switch (imp.place) {
                    .register => |r| r,
                    .stack => continue,
                };
                const arg: ?Arg = if (j < step.implicit.len) step.implicit[j] else null;
                if (r.class >= isa.allocatable_classes) {
                    if (arg != null) @compileError("non-allocatable implicit register bound");
                    continue;
                }
                const bound = arg orelse {
                    if (imp.access.reads()) @compileError(@tagName(step.id) ++ ": implicit register read without a binding");
                    if (imp.access.writes() and !containsReg(ev.scratch, r)) ev.scratch = ev.scratch ++ .{r};
                    continue;
                };
                switch (bound) {
                    .read => |k| {
                        if (imp.access != .read) @compileError(@tagName(step.id) ++ ": implicit read bound to a register that is written");
                        Note.setClass(&class, k, r.class);
                        Note.setFixed(&fixed, k, r.index);
                        ev.reads = ev.reads ++ .{k};
                    },
                    .write => |k| {
                        if (imp.access != .write) @compileError(@tagName(step.id) ++ ": implicit write bound to a register that is read");
                        if (t.operands[k] != .def) @compileError("a write must bind a definition");
                        Note.setClass(&class, k, r.class);
                        Note.setFixed(&fixed, k, r.index);
                        ev.writes = ev.writes ++ .{k};
                    },
                    .rw => |rw| {
                        if (imp.access != .read_write) @compileError(@tagName(step.id) ++ ": implicit rw bound to a register that is not read and written");
                        if (t.operands[rw.write] != .def) @compileError("an rw must write a definition");
                        Note.setClass(&class, rw.read, r.class);
                        Note.setClass(&class, rw.write, r.class);
                        Note.setFixed(&fixed, rw.read, r.index);
                        Note.setFixed(&fixed, rw.write, r.index);
                        ev.reads = ev.reads ++ .{rw.read};
                        ev.writes = ev.writes ++ .{rw.write};
                    },
                    .reserved => |reserved| if (!reserved.eql(r)) @compileError(@tagName(step.id) ++ ": implicit register reserved under another name"),
                    else => @compileError(@tagName(step.id) ++ ": implicit register needs read, write, rw or reserved"),
                }
            }
            if (e.flags.reads() and !flags_written) flags_external = true;
            if (zero) |z| if (contains(ev.writes, z.operand)) {
                zero = null;
            };
            const over = passed != null and passed.? != i;
            if (e.flags.writes()) {
                flags_written = true;
                flags_defined = !over and e.flags.when == .always and e.flags.defined.count() != 0;
                zero = if (!over and e.flags.when == .always and e.flags.zero == .result and step.args.len != 0) switch (step.args[0]) {
                    .write, .clear => |k| .{ .operand = k, .bits = e.operands[0].bits },
                    .rw => |rw| .{ .operand = rw.write, .bits = e.operands[0].bits },
                    else => null,
                } else null;
            }
            if (over and e.control != .next) @compileError(@tagName(step.id) ++ ": a step a branch may pass over leaves the template");
            if (e.control.terminates() and passed == null) terminator = true;
            for (ev.scratch) |r| if (!containsReg(clobbers, r)) {
                clobbers = clobbers ++ .{r};
            };
            events[i] = ev;
        }

        for (t.in_register) |k| any_ok[k] = false;
        for (0..n) |k| {
            if (class[k] == null) @compileError(std.fmt.comptimePrint("template operand {d} is never bound", .{k}));
            if (fixed[k] != null) any_ok[k] = false;
            if (tie[k] != null and fixed[k] != null) @compileError("a fixed definition cannot also be tied");
        }

        var is_tie_source: [n]bool = @splat(false);
        for (0..n) |k| if (tie[k]) |u| {
            is_tie_source[u] = true;
        };

        var written: [n]bool = @splat(false);
        for (events, 0..) |ev, i| {
            for (ev.reads) |k| if (t.operands[k] == .def and !written[k] and tie[k] == null) {
                @compileError(std.fmt.comptimePrint("template definition {d} is read before it is written", .{k}));
            };
            for (ev.writes) |k| {
                if (passed != null and i > passed.? and !written[k] and tie[k] == null) @compileError(std.fmt.comptimePrint("template definition {d} is first written by a step a branch may pass over", .{k}));
                written[k] = true;
            }
        }
        for (0..n) |k| if (t.operands[k] == .def and !written[k]) {
            @compileError(std.fmt.comptimePrint("template definition {d} is never written", .{k}));
        };

        var early: [n]bool = @splat(false);
        var late: [n]bool = @splat(false);
        for (events, 0..) |ev, i| {
            for (events[i + 1 ..]) |later| for (later.reads) |u| {
                if (t.operands[u] != .use) continue;
                for (ev.writes) |d| {
                    if (tie[d] == u) @compileError(std.fmt.comptimePrint("template reads use {d} after writing definition {d} tied to it", .{ u, d }));
                    if (is_tie_source[u]) continue;
                    if (tie[d] != null) @compileError(std.fmt.comptimePrint("template reads use {d} after writing tied definition {d}", .{ u, d }));
                    if (fixed[d] != null and fixed[u] != null and class[d].? == class[u].?) {
                        if (fixed[d].? == fixed[u].?) @compileError("template overwrites a fixed use before reading it");
                        continue;
                    }
                    early[d] = true;
                    late[u] = true;
                }
                for (ev.scratch) |r| {
                    if (class[u].? != r.class) continue;
                    if (fixed[u] == null or fixed[u].? == r.index) {
                        @compileError(std.fmt.comptimePrint("template writes a scratch register before reading use {d}, which is not fixed elsewhere", .{u}));
                    }
                }
            };
        }

        var last_read: [n]?usize = @splat(null);
        for (events, 0..) |ev, i| for (ev.reads) |k| if (t.operands[k] == .def) {
            last_read[k] = i;
        };
        var settled = false;
        while (!settled) {
            settled = true;
            for (0..n) |read| if (last_read[read]) |j| for (events[0..j]) |ev| for (ev.writes) |other| {
                if (other == read or early[read] == early[other]) continue;
                for ([_]usize{ read, other }) |k| if (tie[k] != null) {
                    @compileError(std.fmt.comptimePrint("template reads definition {d} after writing definition {d}, and tied definition {d} cannot move to the early point", .{ read, other, k }));
                };
                early[read] = true;
                early[other] = true;
                settled = false;
            };
        }

        var final_clobbers: []const Reg = &.{};
        for (clobbers) |r| {
            var home = false;
            for (0..n) |k| if (t.operands[k] == .def and fixed[k] != null and fixed[k].? == r.index and class[k].? == r.class) {
                home = true;
            };
            if (!home) final_clobbers = final_clobbers ++ .{r};
        }

        var slots: [n]Slot = undefined;
        for (0..n) |k| {
            const constraint: Constraint = if (fixed[k]) |f|
                .{ .fixed = f }
            else if (tie[k]) |u|
                .{ .tied = u }
            else if (t.operands[k] == .use and any_ok[k])
                .any
            else
                .reg;
            slots[k] = .{
                .kind = if (t.operands[k] == .use) .use else .def,
                .pos = switch (t.operands[k]) {
                    .use => if (late[k]) .late else .early,
                    .def => if (early[k]) .early else .late,
                },
                .constraint = constraint,
                .class = class[k].?,
                .source = .{ .operand = k },
            };
        }
        const flags: FlagEffect = if (flags_external)
            (if (flags_written) .use_def else .use)
        else if (flags_written)
            (if (flags_defined) .def else .clobber)
        else
            .none;
        var param_ranges: [param_count]Range = undefined;
        for (0..param_count) |k| param_ranges[k] = params[k] orelse @compileError(std.fmt.comptimePrint("template parameter {d} is never used", .{k}));
        const final_params = param_ranges;
        const final_slots = slots;
        const final_events = events;
        return .{
            .slots = &final_slots,
            .clobbers = final_clobbers,
            .flags = flags,
            .zero = zero,
            .terminator = terminator,
            .events = &final_events,
            .params = &final_params,
        };
    }
}

pub const Witness = struct {
    locations: [max_operands]u16 = @splat(0),
    lives: u16 = 0,
    dead: u8 = 0,
    step: u8 = 0,
    operand: u8 = 0,
};

pub const Report = struct {
    admissible: u64 = 0,
    conservative: u64 = 0,
    failure: ?Witness = null,
};

const max_operands = 8;
const max_named_locations = 24;
const max_locations = max_named_locations + max_operands;

const State = struct {
    keys: [max_locations]u16 = undefined,
    values: [max_locations]u64 = undefined,
    len: u8 = 0,

    fn find(self: *const State, key: u16) usize {
        for (self.keys[0..self.len], 0..) |k, i| if (k == key) return i;
        unreachable;
    }

    fn get(self: *const State, key: u16) u64 {
        return self.values[self.find(key)];
    }

    fn set(self: *State, key: u16, value: u64) void {
        self.values[self.find(key)] = value;
    }
};

fn location(class: u8, index: u16) u16 {
    return @as(u16, class) * 256 + index;
}

const Universe = struct {
    keys: [max_locations]u16 = undefined,
    len: usize = 0,
    stack: [max_locations]bool = @splat(false),

    fn items(self: *const Universe) []const u16 {
        return self.keys[0..self.len];
    }

    fn include(self: *Universe, key: u16) void {
        for (self.items()) |k| if (k == key) return;
        std.debug.assert(self.len < max_named_locations);
        self.keys[self.len] = key;
        self.len += 1;
    }

    fn fresh(self: *Universe, class: u8, stack: bool) u16 {
        var key = location(class, if (stack) 200 else 100);
        while (std.mem.indexOfScalar(u16, self.items(), key) != null) key += 1;
        self.keys[self.len] = key;
        self.stack[self.len] = stack;
        self.len += 1;
        return key;
    }
};

pub fn verify(d: Derived) Report {
    const n = d.slots.len;
    std.debug.assert(n <= max_operands);
    var universe: Universe = .{};
    for (d.slots) |s| {
        if (s.constraint == .fixed) universe.include(location(s.class, s.constraint.fixed));
    }
    for (d.clobbers) |r| universe.include(location(r.class, r.index));
    for (d.events) |ev| for (ev.scratch) |r| universe.include(location(r.class, r.index));

    var order: [max_operands]u8 = undefined;
    var o_len: usize = 0;
    for (d.slots, 0..) |s, k| if (s.kind == .use) {
        order[o_len] = @intCast(k);
        o_len += 1;
    };
    for (d.slots, 0..) |s, k| if (s.kind == .def) {
        order[o_len] = @intCast(k);
        o_len += 1;
    };

    var report: Report = .{};
    var locs: [max_operands]u16 = @splat(0);
    enumerate(d, universe, order[0..n], 0, &locs, &report);
    return report;
}

fn enumerate(d: Derived, universe: Universe, order: []const u8, depth: usize, locs: *[max_operands]u16, report: *Report) void {
    if (report.failure != null) return;
    if (depth == order.len) {
        var use_locs: [max_operands]u16 = undefined;
        var count: usize = 0;
        var defs: u8 = 0;
        for (d.slots, 0..) |s, k| {
            if (s.kind == .def) {
                defs |= @as(u8, 1) << @intCast(k);
                continue;
            }
            if (std.mem.indexOfScalar(u16, use_locs[0..count], locs[k]) == null) {
                use_locs[count] = locs[k];
                count += 1;
            }
        }
        const combos: u16 = @as(u16, 1) << @intCast(count);
        var dead: u8 = 0;
        while (true) {
            if (shareable(d, locs, dead)) {
                var lives: u16 = 0;
                while (lives < combos) : (lives += 1) {
                    check(d, universe.items(), locs, use_locs[0..count], lives, dead, report);
                    if (report.failure != null) return;
                }
            }
            if (dead == defs) break;
            dead = (dead -% defs) & defs;
        }
        return;
    }
    const k = order[depth];
    const s = d.slots[k];
    switch (s.constraint) {
        .fixed => |f| locs[k] = location(s.class, f),
        .tied => |u| locs[k] = locs[u],
        .reg, .any => {
            var allow_stack = s.constraint == .any;
            for (universe.items(), 0..) |key, i| {
                if (key / 256 != s.class) continue;
                if (universe.stack[i]) {
                    if (!allow_stack) continue;
                    allow_stack = false;
                }
                locs[k] = key;
                enumerate(d, universe, order, depth + 1, locs, report);
            }
            if (allow_stack) {
                var spilled = universe;
                locs[k] = spilled.fresh(s.class, true);
                enumerate(d, spilled, order, depth + 1, locs, report);
            }
            var distinct = universe;
            locs[k] = distinct.fresh(s.class, false);
            return enumerate(d, distinct, order, depth + 1, locs, report);
        },
    }
    enumerate(d, universe, order, depth + 1, locs, report);
}

fn isDead(d: Derived, dead: u8, k: usize) bool {
    return d.slots[k].kind == .def and (dead >> @intCast(k)) & 1 != 0;
}

fn shareable(d: Derived, locs: *const [max_operands]u16, dead: u8) bool {
    for (d.slots, 0..) |s, k| {
        if (s.kind != .def) continue;
        for (d.slots[0..k], 0..) |other, j| {
            if (other.kind != .def or locs[j] != locs[k]) continue;
            const ok = (isDead(d, dead, j) and other.pos == .early and s.pos == .late) or
                (isDead(d, dead, k) and s.pos == .early and other.pos == .late);
            if (!ok) return false;
        }
    }
    return true;
}

fn initial(d: Derived, universe: []const u16, locs: *const [max_operands]u16, state: *State, values: *[max_operands]u64) void {
    state.len = @intCast(universe.len);
    for (universe, 0..) |key, i| {
        state.keys[i] = key;
        state.values[i] = 0x1000 + @as(u64, i);
    }
    for (d.slots, 0..) |s, k| if (s.kind == .use) {
        var value: u64 = 0x2000 + @as(u64, k);
        for (d.slots[0..k], 0..) |other, j| if (other.kind == .use and locs[j] == locs[k]) {
            value = values[j];
            break;
        };
        values[k] = value;
        state.set(locs[k], value);
    };
}

fn livesAt(use_locs: []const u16, lives: u16, key: u16) ?bool {
    for (use_locs, 0..) |l, i| if (l == key) return (lives >> @intCast(i)) & 1 != 0;
    return null;
}

fn isClobber(d: Derived, key: u16) bool {
    for (d.clobbers) |r| if (location(r.class, r.index) == key) return true;
    return false;
}

fn finalOk(d: Derived, universe: []const u16, locs: *const [max_operands]u16, use_locs: []const u16, lives: u16, dead: u8, state: *const State, init: *const State, def_values: *const [max_operands]u64) bool {
    for (universe) |key| {
        var is_home = false;
        for (d.slots, 0..) |s, k| if (s.kind == .def and locs[k] == key) {
            is_home = true;
            if (!isDead(d, dead, k) and state.get(key) != def_values[k]) return false;
        };
        if (is_home) {
            if (livesAt(use_locs, lives, key)) |live| if (live) return false;
            continue;
        }
        if (isClobber(d, key)) continue;
        if (livesAt(use_locs, lives, key)) |live| if (!live) continue;
        if (state.get(key) != init.get(key)) return false;
    }
    return true;
}

fn check(d: Derived, universe: []const u16, locs: *const [max_operands]u16, use_locs: []const u16, lives: u16, dead: u8, report: *Report) void {
    var values: [max_operands]u64 = @splat(0);
    var init: State = .{};
    initial(d, universe, locs, &init, &values);
    var poison: u64 = 0x9000;

    const phase_ok = blk: {
        var state = init;
        var def_values: [max_operands]u64 = @splat(0);
        for (d.slots, 0..) |s, k| if (s.kind == .def and s.pos == .early) {
            poison += 1;
            state.set(locs[k], poison);
        };
        for (d.slots, 0..) |s, k| if (s.kind == .use and s.pos == .late) {
            if (state.get(locs[k]) != values[k]) break :blk false;
        };
        for (d.clobbers) |r| {
            poison += 1;
            state.set(location(r.class, r.index), poison);
        }
        for (d.slots, 0..) |s, k| if (s.kind == .def and s.pos == .late and isDead(d, dead, k)) {
            poison += 1;
            state.set(locs[k], poison);
        };
        for (d.slots, 0..) |s, k| if (s.kind == .def and !isDead(d, dead, k)) {
            def_values[k] = 0x5000 + @as(u64, k);
            state.set(locs[k], def_values[k]);
        };
        break :blk finalOk(d, universe, locs, use_locs, lives, dead, &state, &init, &def_values);
    };

    var failed_step: ?u8 = null;
    var failed_operand: u8 = 0;
    const step_ok = blk: {
        var state = init;
        var last: [max_operands]?u64 = @splat(null);
        for (d.events, 0..) |ev, i| {
            for (ev.reads) |k| {
                const expected: u64 = if (d.slots[k].kind == .use)
                    values[k]
                else if (last[k]) |v|
                    v
                else
                    values[d.slots[k].constraint.tied];
                if (state.get(locs[k]) != expected) {
                    failed_step = @intCast(i);
                    failed_operand = k;
                    break :blk false;
                }
            }
            for (ev.writes) |k| {
                poison += 1;
                state.set(locs[k], poison);
                last[k] = poison;
            }
            for (ev.scratch) |r| {
                poison += 1;
                state.set(location(r.class, r.index), poison);
            }
        }
        var def_values: [max_operands]u64 = @splat(0);
        for (d.slots, 0..) |s, k| if (s.kind == .def) {
            def_values[k] = last[k].?;
        };
        break :blk finalOk(d, universe, locs, use_locs, lives, dead, &state, &init, &def_values);
    };

    if (phase_ok) {
        report.admissible += 1;
        if (!step_ok) report.failure = .{ .locations = locs.*, .lives = lives, .dead = dead, .step = failed_step orelse 255, .operand = failed_operand };
    } else if (step_ok) {
        report.conservative += 1;
    }
}
