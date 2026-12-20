const std = @import("std");
const alloc_arena = @import("alloc_arena");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const dom = @import("dom.zig");

const Allocator = std.mem.Allocator;
const Module = module_mod.Module;
const Function = function_mod.Function;
const Value = function_mod.Value;
const SlotId = function_mod.SlotId;
const Slot = function_mod.Slot;
const none = function_mod.none;

pub const Report = struct {
    slots_before: u32 = 0,
    slots_after: u32 = 0,
    coalesced_slots: u32 = 0,
    dead_slots: u32 = 0,
    pinned_slots: u32 = 0,
    bytes_before: u64 = 0,
    bytes_after: u64 = 0,

    pub fn add(self: *Report, other: Report) void {
        inline for (@typeInfo(Report).@"struct".field_names) |name| {
            @field(self, name) += @field(other, name);
        }
    }
};

const max_cands_hard: usize = 4096;
const max_dataflow_words: usize = 262_144;

const ProvTag = enum(u2) {
    uninit,
    non_slot,
    slot,
    mixed,
};

const PtrProv = struct {
    tag: ProvTag = .uninit,
    slot: SlotId = none,
    off_known: bool = false,
    off: i64 = 0,
};

fn provEql(a: PtrProv, b: PtrProv) bool {
    if (a.tag != b.tag or a.slot != b.slot or a.off_known != b.off_known) return false;
    return !a.off_known or a.off == b.off;
}

fn joinProv(a: PtrProv, b: PtrProv, pinned: []bool) PtrProv {
    if (a.tag == .uninit) return b;
    if (b.tag == .uninit) return a;
    if (a.tag == .non_slot and b.tag == .non_slot) return a;
    if (a.tag == .slot and b.tag == .slot and a.slot == b.slot) {
        return .{
            .tag = .slot,
            .slot = a.slot,
            .off_known = a.off_known and b.off_known and a.off == b.off,
            .off = a.off,
        };
    }
    if (a.tag == .slot) pinned[a.slot] = true;
    if (b.tag == .slot) pinned[b.slot] = true;
    return .{ .tag = .mixed };
}

const Cover = struct {
    mask: u64 = 0,
    lo: u32 = 0,
    hi: u32 = 0,

    fn addRange(self: *Cover, slot_size: u32, off: i64, len: u64) bool {
        if (slot_size == 0 or off < 0 or len == 0) return false;
        const uoff: u64 = @intCast(off);
        if (uoff >= slot_size) return false;
        const end64 = @min(@as(u64, slot_size), uoff +| len);
        const lo: u32 = @intCast(uoff);
        const hi: u32 = @intCast(end64);
        if (hi <= lo) return false;
        if (slot_size <= 64) {
            const span: u32 = hi - lo;
            const bits: u64 = if (span == 64)
                std.math.maxInt(u64)
            else
                ((@as(u64, 1) << @intCast(span)) - 1) << @intCast(lo);
            self.mask |= bits;
            const full: u64 = if (slot_size == 64)
                std.math.maxInt(u64)
            else
                (@as(u64, 1) << @intCast(slot_size)) - 1;
            return self.mask == full;
        }
        if (self.hi == 0) {
            self.lo = lo;
            self.hi = hi;
        } else if (lo <= self.hi and hi >= self.lo) {
            self.lo = @min(self.lo, lo);
            self.hi = @max(self.hi, hi);
        } else if (hi - lo > self.hi - self.lo) {
            self.lo = lo;
            self.hi = hi;
        }
        return self.lo == 0 and self.hi >= slot_size;
    }
};

fn bumpBytes(slots: []const Slot) u64 {
    var total: u64 = 0;
    for (slots) |s| {
        if (s.size == 0) continue;
        const align_bytes: u64 = @as(u64, 1) << @intCast(@min(s.align_log2, 30));
        total = std.mem.alignForward(u64, total, align_bytes) + s.size;
    }
    return total;
}

fn evalConst(f: *const Function, i: Value, const_known: []bool, const_val: []u64) void {
    const t = f.ty(i);
    if (!t.isInt()) return;
    const mask = t.mask();
    switch (f.op(i)) {
        .iconst => {
            const_known[i] = true;
            const_val[i] = f.iconstValue(i) & mask;
        },
        .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr => {
            const av = f.a(i);
            const bv = f.b(i);
            if (!const_known[av] or !const_known[bv]) return;
            const x = const_val[av] & mask;
            const y = const_val[bv] & mask;
            const s: u6 = @intCast(y & (t.bits() - 1));
            const_val[i] = (switch (f.op(i)) {
                .add => x +% y,
                .sub => x -% y,
                .mul => x *% y,
                .@"and" => x & y,
                .@"or" => x | y,
                .xor => x ^ y,
                .shl => x << s,
                .lshr => x >> s,
                .ashr => @as(u64, @bitCast(function_mod.signExtend(x, t) >> s)),
                else => unreachable,
            }) & mask;
            const_known[i] = true;
        },
        .zext, .sext, .trunc => {
            const av = f.a(i);
            const xt = f.ty(av);
            if (!xt.isInt() or !const_known[av]) return;
            const x = const_val[av] & xt.mask();
            const_val[i] = (switch (f.op(i)) {
                .zext, .trunc => x,
                .sext => @as(u64, @bitCast(function_mod.signExtend(x, xt))),
                else => unreachable,
            }) & mask;
            const_known[i] = true;
        },
        else => {},
    }
}

fn isAlignRoundPtrToInt(
    f: *const Function,
    prov: []const PtrProv,
    const_known: []const bool,
    const_val: []const u64,
    use_count: []const u32,
    sole_user: []const Value,
    pti: Value,
) bool {
    if (f.op(pti) != .ptr_to_int or use_count[pti] != 1) return false;
    const base = f.a(pti);
    if (f.op(base) != .slot_addr) return false;
    const bp = prov[base];
    if (bp.tag != .slot or !bp.off_known or bp.off != 0) return false;
    const below = sole_user[pti];
    if (below == none or f.op(below) != .sub or use_count[below] != 1) return false;
    if (f.b(below) != pti or !const_known[f.a(below)] or const_val[f.a(below)] != 0) return false;
    const gap = sole_user[below];
    if (gap == none or f.op(gap) != .@"and" or use_count[gap] != 1) return false;
    const mask_v = if (f.a(gap) == below) f.b(gap) else if (f.b(gap) == below) f.a(gap) else return false;
    if (!const_known[mask_v]) return false;
    const mask = const_val[mask_v];
    if (mask == 0 or mask >= f.slots[bp.slot].size or (mask & (mask + 1)) != 0) return false;
    const aligned = sole_user[gap];
    if (aligned == none or f.op(aligned) != .ptr_add) return false;
    return f.a(aligned) == base and f.b(aligned) == gap;
}

fn comparedAddress(
    f: *const Function,
    prov: []const PtrProv,
    use_count: []const u32,
    sole_user: []const Value,
    pti: Value,
) ?PtrProv {
    if (f.op(pti) != .ptr_to_int or use_count[pti] != 1) return null;
    const cmp = sole_user[pti];
    if (cmp == none or f.op(cmp) != .icmp) return null;
    const other = if (f.a(cmp) == pti) f.b(cmp) else f.a(cmp);
    return switch (f.op(other)) {
        .iconst => .{ .tag = .non_slot },
        .ptr_to_int => if (prov[f.a(other)].tag == .mixed) null else prov[f.a(other)],
        else => null,
    };
}

const AccessInfo = struct {
    read_cand: u32 = none,
    write_cand: u32 = none,
    write_off_known: bool = false,
    write_off: i64 = 0,
    write_len: u64 = 0,
    in_place: bool = false,
};

fn classifyAccess(
    f: *const Function,
    i: Value,
    prov: []const PtrProv,
    const_known: []const bool,
    const_val: []const u64,
    cand_of: []const u32,
) AccessInfo {
    var info: AccessInfo = .{};
    const o = f.op(i);
    switch (o) {
        .load => {
            const p = prov[f.a(i)];
            if (p.tag == .slot) {
                const c = cand_of[p.slot];
                if (c != none) info.read_cand = c;
            }
        },
        .store => {
            const p = prov[f.b(i)];
            if (p.tag == .slot) {
                const c = cand_of[p.slot];
                if (c != none) {
                    info.write_cand = c;
                    info.write_off_known = p.off_known;
                    info.write_off = p.off;
                    info.write_len = f.memoryType(i).bytes();
                }
            }
        },
        .mem_copy => {
            const vs = f.operandList(i);
            const dp = prov[vs[0]];
            if (dp.tag == .slot) {
                const c = cand_of[dp.slot];
                if (c != none) {
                    info.write_cand = c;
                    if (dp.off_known and const_known[vs[2]]) {
                        info.write_off_known = true;
                        info.write_off = dp.off;
                        info.write_len = const_val[vs[2]];
                    }
                }
            }
            const sp = prov[vs[1]];
            if (sp.tag == .slot) {
                const c = cand_of[sp.slot];
                if (c != none) info.read_cand = c;
            }
            info.in_place = dp.tag == .slot and sp.tag == .slot and dp.off_known and sp.off_known and dp.off == sp.off;
        },
        .mem_set => {
            const vs = f.operandList(i);
            const dp = prov[vs[0]];
            if (dp.tag == .slot) {
                const c = cand_of[dp.slot];
                if (c != none) {
                    info.write_cand = c;
                    if (dp.off_known and const_known[vs[2]]) {
                        info.write_off_known = true;
                        info.write_off = dp.off;
                        info.write_len = const_val[vs[2]];
                    }
                }
            }
        },
        else => {},
    }
    return info;
}

pub const CallSummary = struct {
    param_read: []u16,
    param_written: []u16,
    param_captured: []u16,

    pub fn deinit(self: *CallSummary, gpa: Allocator) void {
        gpa.free(self.param_read);
        gpa.free(self.param_written);
        gpa.free(self.param_captured);
        self.* = undefined;
    }
};

const CallEdge = struct {
    caller: u32,
    callee: u32,
    arg_idx: u4,
    mask: u16,
};

pub fn summarizeModule(gpa: Allocator, m: *const Module) Allocator.Error!CallSummary {
    return summarizeModuleWithExternal(gpa, m, null);
}

pub fn summarizeModuleWithExternal(gpa: Allocator, m: *const Module, external: anytype) Allocator.Error!CallSummary {
    const n = m.symbols.items.len;
    const param_read = try gpa.alloc(u16, n);
    errdefer gpa.free(param_read);
    const param_written = try gpa.alloc(u16, n);
    errdefer gpa.free(param_written);
    const param_captured = try gpa.alloc(u16, n);
    errdefer gpa.free(param_captured);
    @memset(param_read, 0xffff);
    @memset(param_written, 0xffff);
    @memset(param_captured, 0xffff);

    if (@TypeOf(external) != @TypeOf(null)) {
        if (external) |ext| {
            for (m.symbols.items, 0..) |sym, s_idx| {
                if (sym.kind != .function or sym.def != none) continue;
                if (ext.get(sym.name)) |cs| {
                    param_read[s_idx] = cs.param_read;
                    param_written[s_idx] = cs.param_written;
                    param_captured[s_idx] = cs.param_captured;
                }
            }
        }
    }

    var edges: std.ArrayList(CallEdge) = .empty;
    defer edges.deinit(gpa);
    var scratch_bump = alloc_arena.Bump.init(gpa);
    defer scratch_bump.deinit();

    for (m.symbols.items, 0..) |sym, s_idx| {
        if (sym.kind != .function or sym.def == none) continue;
        _ = scratch_bump.clearRetainingCapacityLimit(4 << 20);
        const scratch = scratch_bump.allocator();
        const f = &m.bodies.items[sym.def];
        const inst_count = f.instCount();
        const tree = try dom.Tree.init(scratch, f);
        const pmask = try scratch.alloc(u16, inst_count);
        @memset(pmask, 0);

        if (f.blockCount() > 0) {
            const b0 = f.blocks[0];
            for (b0.first..b0.first + b0.params) |k| {
                const i: Value = @intCast(k);
                if (f.ty(i) == .ptr) {
                    const pidx = f.a(i);
                    if (pidx < 16) pmask[k] = @as(u16, 1) << @intCast(pidx);
                }
            }
        }

        var prop_changed = true;
        while (prop_changed) {
            prop_changed = false;
            for (tree.order) |blk| {
                const b = f.blocks[blk];
                for (b.first + b.params..b.end()) |k| {
                    const i: Value = @intCast(k);
                    const o = f.op(i);
                    if (f.ty(i) == .ptr) {
                        const next: u16 = switch (o) {
                            .ptr_add => pmask[f.a(i)],
                            .select => blk_s: {
                                const vs = f.operandList(i);
                                break :blk_s pmask[vs[1]] | pmask[vs[2]];
                            },
                            else => 0,
                        };
                        if ((pmask[k] | next) != pmask[k]) {
                            pmask[k] |= next;
                            prop_changed = true;
                        }
                    }
                    if (o.isTerminator()) {
                        var sit = f.successors(i);
                        while (sit.next()) |e| {
                            const dest = f.blocks[e.block];
                            for (e.args, 0..) |arg, idx| {
                                const param_v: Value = dest.first + @as(u32, @intCast(idx));
                                if (f.ty(param_v) != .ptr) continue;
                                const add = pmask[arg];
                                if ((pmask[param_v] | add) != pmask[param_v]) {
                                    pmask[param_v] |= add;
                                    prop_changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }

        var r_bits: u16 = 0;
        var w_bits: u16 = 0;
        var c_bits: u16 = 0;
        for (tree.order) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |k| {
                const i: Value = @intCast(k);
                const o = f.op(i);
                if (!o.isCore()) {
                    var it = f.operands(i);
                    while (it.next()) |u| {
                        const pm = pmask[u];
                        if (pm != 0) {
                            r_bits |= pm;
                            w_bits |= pm;
                            c_bits |= pm;
                        }
                    }
                    continue;
                }
                switch (o) {
                    .ptr_add, .select, .br, .cond_br, .@"switch", .param, .slot_addr, .symbol_addr, .tls_addr => {},
                    .load => {
                        const pm = pmask[f.a(i)];
                        if (pm != 0) {
                            r_bits |= pm;
                            const flags = f.memFlags(i);
                            if (flags.ordering != .plain or flags.@"volatile") {
                                w_bits |= pm;
                                c_bits |= pm;
                            }
                        }
                    },
                    .store => {
                        const vpm = pmask[f.a(i)];
                        if (vpm != 0) {
                            r_bits |= vpm;
                            w_bits |= vpm;
                            c_bits |= vpm;
                        }
                        const apm = pmask[f.b(i)];
                        if (apm != 0) {
                            w_bits |= apm;
                            const flags = f.memFlags(i);
                            if (flags.ordering != .plain or flags.@"volatile") {
                                r_bits |= apm;
                                c_bits |= apm;
                            }
                        }
                    },
                    .mem_copy => {
                        const vs = f.operandList(i);
                        const dpm = pmask[vs[0]];
                        const spm = pmask[vs[1]];
                        w_bits |= dpm;
                        r_bits |= spm;
                        const flags = f.memFlags(i);
                        if (flags.ordering != .plain or flags.@"volatile") {
                            const both = dpm | spm;
                            r_bits |= both;
                            w_bits |= both;
                            c_bits |= both;
                        }
                    },
                    .mem_set => {
                        const vs = f.operandList(i);
                        const dpm = pmask[vs[0]];
                        w_bits |= dpm;
                        const flags = f.memFlags(i);
                        if (flags.ordering != .plain or flags.@"volatile") {
                            r_bits |= dpm;
                            c_bits |= dpm;
                        }
                    },
                    .call, .tail_call => {
                        const callee = f.callee(i);
                        const args = f.operandList(i);
                        for (args, 0..) |arg, idx| {
                            const pm = pmask[arg];
                            if (pm == 0) continue;
                            if (idx >= 16) {
                                r_bits |= pm;
                                w_bits |= pm;
                                c_bits |= pm;
                            } else {
                                try edges.append(gpa, .{
                                    .caller = @intCast(s_idx),
                                    .callee = callee,
                                    .arg_idx = @intCast(idx),
                                    .mask = pm,
                                });
                            }
                        }
                    },
                    else => {
                        var it = f.operands(i);
                        while (it.next()) |u| {
                            const pm = pmask[u];
                            if (pm != 0) {
                                r_bits |= pm;
                                w_bits |= pm;
                                c_bits |= pm;
                            }
                        }
                    },
                }
            }
        }
        param_read[s_idx] = r_bits;
        param_written[s_idx] = w_bits;
        param_captured[s_idx] = c_bits;
    }

    var changed = true;
    while (changed) {
        changed = false;
        for (edges.items) |e| {
            const bit: u16 = @as(u16, 1) << e.arg_idx;
            const r_add: u16 = if (e.callee >= n or (param_read[e.callee] & bit) != 0) e.mask else 0;
            const w_add: u16 = if (e.callee >= n or (param_written[e.callee] & bit) != 0) e.mask else 0;
            const c_add: u16 = if (e.callee >= n or (param_captured[e.callee] & bit) != 0) e.mask else 0;
            if ((param_read[e.caller] | r_add) != param_read[e.caller]) {
                param_read[e.caller] |= r_add;
                changed = true;
            }
            if ((param_written[e.caller] | w_add) != param_written[e.caller]) {
                param_written[e.caller] |= w_add;
                changed = true;
            }
            if ((param_captured[e.caller] | c_add) != param_captured[e.caller]) {
                param_captured[e.caller] |= c_add;
                changed = true;
            }
        }
    }

    return .{
        .param_read = param_read,
        .param_written = param_written,
        .param_captured = param_captured,
    };
}

const CallAccess = struct {
    reads: [16]u32 = undefined,
    read_len: u8 = 0,
    writes: [16]u32 = undefined,
    write_len: u8 = 0,
    all: [16]u32 = undefined,
    all_len: u8 = 0,

    fn addUnique(buf: *[16]u32, len: *u8, c: u32) void {
        for (buf[0..len.*]) |prev| {
            if (prev == c) return;
        }
        buf[len.*] = c;
        len.* += 1;
    }
};

fn classifyCallAccess(
    f: *const Function,
    i: Value,
    prov: []const PtrProv,
    cand_of: []const u32,
    summary: ?*const CallSummary,
) CallAccess {
    var out: CallAccess = .{};
    const sum = summary orelse return out;
    if (f.op(i) != .call) return out;
    const callee = f.callee(i);
    if (callee >= sum.param_captured.len) return out;
    const pr = sum.param_read[callee];
    const pw = sum.param_written[callee];
    const args = f.operandList(i);
    for (args, 0..) |u, idx| {
        if (idx >= 16) break;
        const p = prov[u];
        if (p.tag != .slot) continue;
        const c = cand_of[p.slot];
        if (c == none) continue;
        const bit: u16 = @as(u16, 1) << @intCast(idx);
        CallAccess.addUnique(&out.all, &out.all_len, c);
        if ((pr & bit) != 0) CallAccess.addUnique(&out.reads, &out.read_len, c);
        if ((pw & bit) != 0) CallAccess.addUnique(&out.writes, &out.write_len, c);
    }
    return out;
}

inline fn setBit(bits: []u64, idx: u32) void {
    bits[idx >> 6] |= @as(u64, 1) << @intCast(idx & 63);
}

inline fn clearBit(bits: []u64, idx: u32) void {
    bits[idx >> 6] &= ~(@as(u64, 1) << @intCast(idx & 63));
}

inline fn hasBit(bits: []const u64, idx: u32) bool {
    return ((bits[idx >> 6] >> @intCast(idx & 63)) & 1) != 0;
}

pub fn coalesceModule(gpa: Allocator, m: *Module, report: ?*Report) Allocator.Error!void {
    var summary = try summarizeModule(gpa, m);
    defer summary.deinit(gpa);
    return coalesceModuleWithSummary(gpa, m, &summary, report);
}

pub fn coalesceModuleWithSummary(gpa: Allocator, m: *Module, summary: ?*const CallSummary, report: ?*Report) Allocator.Error!void {
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    for (m.symbols.items) |s| {
        if (s.kind != .function or s.def == none) continue;
        _ = scratch.clearRetainingCapacityLimit(4 << 20);
        var one: Report = .{};
        _ = try coalesceFunctionWithSummary(gpa, scratch.allocator(), m, &m.bodies.items[s.def], summary, &one);
        if (report) |r| r.add(one);
    }
}

pub fn coalesceFunction(gpa: Allocator, m: *const Module, f: *Function, report: ?*Report) Allocator.Error!bool {
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    return coalesceFunctionWithSummary(gpa, scratch.allocator(), m, f, null, report);
}

pub fn coalesceFunctionWithScratch(
    gpa: Allocator,
    scratch: Allocator,
    m: *const Module,
    f: *Function,
    report: ?*Report,
) Allocator.Error!bool {
    return coalesceFunctionWithSummary(gpa, scratch, m, f, null, report);
}

pub fn coalesceFunctionWithSummary(
    gpa: Allocator,
    scratch: Allocator,
    m: *const Module,
    f: *Function,
    summary: ?*const CallSummary,
    report: ?*Report,
) Allocator.Error!bool {
    _ = m;
    const slot_count = f.slots.len;
    if (slot_count == 0) return false;

    const bytes_before = bumpBytes(f.slots);
    const inst_count = f.instCount();

    const ref_count = try scratch.alloc(u32, slot_count);
    @memset(ref_count, 0);
    const ops = f.insts.items(.op);
    const as = f.insts.items(.a);
    for (ops, as) |o, av| {
        if (o == .slot_addr) ref_count[av] += 1;
    }
    for (f.facts) |st| {
        if (st.fact.kind == .mem and st.fact.object == .slot) ref_count[st.fact.id] += 1;
    }

    const tree = try dom.Tree.init(scratch, f);
    const reachable = tree.order.len;

    const const_known = try scratch.alloc(bool, inst_count);
    @memset(const_known, false);
    const const_val = try scratch.alloc(u64, inst_count);
    @memset(const_val, 0);

    const use_count = try scratch.alloc(u32, inst_count);
    @memset(use_count, 0);
    const sole_user = try scratch.alloc(Value, inst_count);
    @memset(sole_user, none);

    for (tree.order) |blk| {
        const b = f.blocks[blk];
        for (b.first..b.end()) |k| {
            const i: Value = @intCast(k);
            evalConst(f, i, const_known, const_val);
            var it = f.uses(i);
            while (it.next()) |u| {
                use_count[u] += 1;
                sole_user[u] = if (use_count[u] == 1) i else none;
            }
        }
    }

    const pinned = try scratch.alloc(bool, slot_count);
    @memset(pinned, false);
    const prov = try scratch.alloc(PtrProv, inst_count);
    @memset(prov, .{});

    const entry_b = f.blocks[0];
    for (entry_b.first..entry_b.first + entry_b.params) |k| {
        const i: Value = @intCast(k);
        if (f.ty(i) == .ptr) prov[i] = .{ .tag = .non_slot };
    }

    var prov_changed = true;
    while (prov_changed) {
        prov_changed = false;
        for (tree.order) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |k| {
                const i: Value = @intCast(k);
                const o = f.op(i);
                const t = f.ty(i);
                if (t == .ptr) {
                    const next: PtrProv = switch (o) {
                        .slot_addr => .{ .tag = .slot, .slot = f.a(i), .off_known = true, .off = 0 },
                        .ptr_add => blk_pa: {
                            const bp = prov[f.a(i)];
                            if (bp.tag != .slot) break :blk_pa bp;
                            if (bp.off_known and const_known[f.b(i)]) {
                                const delta: i64 = @bitCast(const_val[f.b(i)]);
                                if (std.math.add(i64, bp.off, delta)) |moved| {
                                    break :blk_pa .{ .tag = .slot, .slot = bp.slot, .off_known = true, .off = moved };
                                } else |_| {
                                    break :blk_pa .{ .tag = .slot, .slot = bp.slot, .off_known = false };
                                }
                            }
                            break :blk_pa .{ .tag = .slot, .slot = bp.slot, .off_known = false };
                        },
                        .select => blk_sel: {
                            const vs = f.operandList(i);
                            break :blk_sel joinProv(prov[vs[1]], prov[vs[2]], pinned);
                        },
                        else => .{ .tag = .non_slot },
                    };
                    if (!provEql(prov[i], next)) {
                        prov[i] = next;
                        prov_changed = true;
                    }
                }
                if (o.isTerminator()) {
                    var sit = f.successors(i);
                    while (sit.next()) |e| {
                        const dest = f.blocks[e.block];
                        for (e.args, 0..) |arg, idx| {
                            const param_v: Value = dest.first + @as(u32, @intCast(idx));
                            if (f.ty(param_v) != .ptr) continue;
                            const joined = joinProv(prov[param_v], prov[arg], pinned);
                            if (!provEql(prov[param_v], joined)) {
                                prov[param_v] = joined;
                                prov_changed = true;
                            }
                        }
                    }
                }
            }
        }
    }

    for (f.facts) |st| {
        if (st.fact.kind != .mem or st.fact.object != .slot) continue;
        const s = st.fact.id;
        const p = prov[st.value];
        if (p.tag != .slot or p.slot != s) pinned[s] = true;
    }

    const accessed = try scratch.alloc(bool, slot_count);
    @memset(accessed, false);
    var compared: std.ArrayList([2]SlotId) = .empty;

    for (tree.order) |blk| {
        const b = f.blocks[blk];
        for (b.first + b.params..b.end()) |k| {
            const i: Value = @intCast(k);
            const o = f.op(i);
            if (!o.isCore()) {
                var it = f.operands(i);
                while (it.next()) |u| {
                    if (prov[u].tag == .slot) pinned[prov[u].slot] = true;
                }
                continue;
            }
            switch (o) {
                .ptr_add, .select, .br, .cond_br, .@"switch" => {},
                .load => {
                    const ap = prov[f.a(i)];
                    if (ap.tag == .slot) {
                        const flags = f.memFlags(i);
                        if (flags.ordering != .plain or flags.@"volatile") {
                            pinned[ap.slot] = true;
                        } else {
                            accessed[ap.slot] = true;
                        }
                    }
                },
                .store => {
                    const vp = prov[f.a(i)];
                    if (vp.tag == .slot) pinned[vp.slot] = true;
                    const ap = prov[f.b(i)];
                    if (ap.tag == .slot) {
                        const flags = f.memFlags(i);
                        if (flags.ordering != .plain or flags.@"volatile") {
                            pinned[ap.slot] = true;
                        } else {
                            accessed[ap.slot] = true;
                        }
                    }
                },
                .mem_copy => {
                    const vs = f.operandList(i);
                    const flags = f.memFlags(i);
                    const bad = flags.ordering != .plain or flags.@"volatile";
                    const dp = prov[vs[0]];
                    if (dp.tag == .slot) {
                        if (bad) pinned[dp.slot] = true else accessed[dp.slot] = true;
                    }
                    const sp = prov[vs[1]];
                    if (sp.tag == .slot) {
                        if (bad) pinned[sp.slot] = true else accessed[sp.slot] = true;
                    }
                },
                .mem_set => {
                    const vs = f.operandList(i);
                    const flags = f.memFlags(i);
                    const dp = prov[vs[0]];
                    if (dp.tag == .slot) {
                        if (flags.ordering != .plain or flags.@"volatile") {
                            pinned[dp.slot] = true;
                        } else {
                            accessed[dp.slot] = true;
                        }
                    }
                },
                .call => {
                    const callee = f.callee(i);
                    const cap: u16 = if (summary) |sum|
                        (if (callee < sum.param_captured.len) sum.param_captured[callee] else 0xffff)
                    else
                        0xffff;
                    const args = f.operandList(i);
                    for (args, 0..) |u, idx| {
                        const ap = prov[u];
                        if (ap.tag != .slot) continue;
                        if (idx >= 16 or (cap & (@as(u16, 1) << @intCast(idx))) != 0) {
                            pinned[ap.slot] = true;
                        } else {
                            accessed[ap.slot] = true;
                        }
                    }
                },
                .ptr_to_int => {
                    const ap = prov[f.a(i)];
                    if (ap.tag == .slot and !isAlignRoundPtrToInt(f, prov, const_known, const_val, use_count, sole_user, i)) {
                        if (comparedAddress(f, prov, use_count, sole_user, i)) |other| {
                            if (other.tag == .slot and other.slot != ap.slot) try compared.append(scratch, .{ ap.slot, other.slot });
                        } else {
                            pinned[ap.slot] = true;
                        }
                    }
                },
                else => {
                    var it = f.operands(i);
                    while (it.next()) |u| {
                        if (prov[u].tag == .slot) pinned[prov[u].slot] = true;
                    }
                },
            }
        }
    }

    for (compared.items) |pair| {
        for (pair) |cs| {
            if (!accessed[cs]) pinned[cs] = true;
        }
    }

    var cand_slots: std.ArrayList(SlotId) = .empty;
    for (0..slot_count) |s_idx| {
        const s: SlotId = @intCast(s_idx);
        if (!pinned[s] and accessed[s]) try cand_slots.append(scratch, s);
    }

    const max_cands: usize = if (reachable <= 1)
        max_cands_hard
    else
        @min(max_cands_hard, @max(@as(usize, 1), max_dataflow_words / reachable) * 64);

    if (cand_slots.items.len > max_cands) {
        const CapCtx = struct {
            slots: []const Slot,
            fn less(ctx: @This(), a: SlotId, b: SlotId) bool {
                const sa = ctx.slots[a];
                const sb = ctx.slots[b];
                if (sa.size != sb.size) return sa.size > sb.size;
                if (sa.align_log2 != sb.align_log2) return sa.align_log2 > sb.align_log2;
                return a < b;
            }
        };
        std.mem.sort(SlotId, cand_slots.items, CapCtx{ .slots = f.slots }, CapCtx.less);
        for (cand_slots.items[max_cands..]) |s| pinned[s] = true;
        cand_slots.shrinkRetainingCapacity(max_cands);
    }

    const num_cands = cand_slots.items.len;
    const cand_of = try scratch.alloc(u32, slot_count);
    @memset(cand_of, none);
    for (cand_slots.items, 0..) |s, ci| cand_of[s] = @intCast(ci);

    const Color = struct {
        size: u32,
        align_log2: u8,
    };
    var colors: std.ArrayList(Color) = .empty;
    const cand_color = try scratch.alloc(u32, num_cands);
    @memset(cand_color, none);

    if (num_cands == 1) {
        const s = f.slots[cand_slots.items[0]];
        try colors.append(scratch, .{ .size = s.size, .align_log2 = s.align_log2 });
        cand_color[0] = 0;
    } else if (num_cands >= 2) {
        const words = (num_cands + 63) / 64;
        const interf = try scratch.alloc(u64, num_cands * words);
        @memset(interf, 0);

        const cov = try scratch.alloc(Cover, num_cands);
        const cov_gen = try scratch.alloc(u32, num_cands);
        @memset(cov_gen, 0);
        var cur_gen: u32 = 0;

        const FirstWrite = struct { inst: Value, cand: u32 };
        var affinity: std.ArrayList([2]u32) = .empty;
        var first_writes: std.ArrayList(FirstWrite) = .empty;

        const cur_written = try scratch.alloc(u64, words);
        const cur_live = try scratch.alloc(u64, words);

        if (reachable == 1) {
            const b = f.blocks[tree.order[0]];
            @memset(cur_written, 0);
            for (b.first + b.params..b.end()) |k| {
                const i: Value = @intCast(k);
                if (f.op(i) == .call) {
                    const ca = classifyCallAccess(f, i, prov, cand_of, summary);
                    for (ca.writes[0..ca.write_len]) |w| {
                        if (!hasBit(cur_written, w)) {
                            setBit(cur_written, w);
                            try first_writes.append(scratch, .{ .inst = i, .cand = w });
                        }
                    }
                    continue;
                }
                const acc = classifyAccess(f, i, prov, const_known, const_val, cand_of);
                if (acc.write_cand != none and !hasBit(cur_written, acc.write_cand)) {
                    setBit(cur_written, acc.write_cand);
                    try first_writes.append(scratch, .{ .inst = i, .cand = acc.write_cand });
                }
            }
            @memset(cur_live, 0);
            cur_gen += 1;
            var fw_top = first_writes.items.len;
            var k = b.end();
            while (k > b.first + b.params) {
                k -= 1;
                const i: Value = @intCast(k);
                while (fw_top > 0 and first_writes.items[fw_top - 1].inst == i) {
                    fw_top -= 1;
                    clearBit(cur_written, first_writes.items[fw_top].cand);
                }
                if (f.op(i) == .call) {
                    const ca = classifyCallAccess(f, i, prov, cand_of, summary);
                    for (ca.writes[0..ca.write_len]) |w| {
                        const row = interf[w * words ..][0..words];
                        for (0..words) |wi| row[wi] |= cur_written[wi] & cur_live[wi];
                    }
                    for (ca.all[0..ca.all_len], 0..) |c1, idx1| {
                        for (ca.all[idx1 + 1 .. ca.all_len]) |c2| {
                            setBit(interf[c1 * words ..][0..words], c2);
                            setBit(interf[c2 * words ..][0..words], c1);
                        }
                    }
                    for (ca.reads[0..ca.read_len]) |r| {
                        setBit(cur_live, r);
                        cov_gen[r] = 0;
                    }
                    continue;
                }
                const acc = classifyAccess(f, i, prov, const_known, const_val, cand_of);
                if (acc.write_cand != none) {
                    const w = acc.write_cand;
                    const row = interf[w * words ..][0..words];
                    for (0..words) |wi| row[wi] |= cur_written[wi] & cur_live[wi];
                    if (acc.read_cand != none and acc.read_cand != w) {
                        if (acc.in_place) {
                            try affinity.append(scratch, .{ w, acc.read_cand });
                        } else {
                            setBit(row, acc.read_cand);
                        }
                    }
                    if (acc.write_off_known) {
                        if (cov_gen[w] != cur_gen) {
                            cov_gen[w] = cur_gen;
                            cov[w] = .{};
                        }
                        if (cov[w].addRange(f.slots[cand_slots.items[w]].size, acc.write_off, acc.write_len)) {
                            clearBit(cur_live, w);
                        }
                    }
                }
                if (acc.read_cand != none) {
                    const r = acc.read_cand;
                    setBit(cur_live, r);
                    cov_gen[r] = 0;
                }
            }
        } else {
            const gen_write = try scratch.alloc(u64, reachable * words);
            @memset(gen_write, 0);
            const blk_use = try scratch.alloc(u64, reachable * words);
            @memset(blk_use, 0);
            const blk_kill = try scratch.alloc(u64, reachable * words);
            @memset(blk_kill, 0);

            for (tree.order, 0..) |blk, rpo| {
                const b = f.blocks[blk];
                const gw = gen_write[rpo * words ..][0..words];
                const bu = blk_use[rpo * words ..][0..words];
                const bk = blk_kill[rpo * words ..][0..words];
                cur_gen += 1;
                var k = b.end();
                while (k > b.first + b.params) {
                    k -= 1;
                    const i: Value = @intCast(k);
                    if (f.op(i) == .call) {
                        const ca = classifyCallAccess(f, i, prov, cand_of, summary);
                        for (ca.writes[0..ca.write_len]) |w| setBit(gw, w);
                        for (ca.reads[0..ca.read_len]) |r| {
                            setBit(bu, r);
                            cov_gen[r] = 0;
                        }
                        continue;
                    }
                    const acc = classifyAccess(f, i, prov, const_known, const_val, cand_of);
                    if (acc.write_cand != none) {
                        const w = acc.write_cand;
                        setBit(gw, w);
                        if (acc.write_off_known) {
                            if (cov_gen[w] != cur_gen) {
                                cov_gen[w] = cur_gen;
                                cov[w] = .{};
                            }
                            if (cov[w].addRange(f.slots[cand_slots.items[w]].size, acc.write_off, acc.write_len)) {
                                clearBit(bu, w);
                                setBit(bk, w);
                            }
                        }
                    }
                    if (acc.read_cand != none) {
                        const r = acc.read_cand;
                        setBit(bu, r);
                        cov_gen[r] = 0;
                    }
                }
            }

            const written_in = try scratch.alloc(u64, reachable * words);
            @memset(written_in, 0);
            const written_out = try scratch.alloc(u64, reachable * words);
            @memcpy(written_out, gen_write);

            var fwd_changed = true;
            while (fwd_changed) {
                fwd_changed = false;
                for (tree.order, 0..) |blk, rpo| {
                    const wi_row = written_in[rpo * words ..][0..words];
                    const wo_row = written_out[rpo * words ..][0..words];
                    const gw_row = gen_write[rpo * words ..][0..words];
                    for (0..words) |wi| wo_row[wi] = wi_row[wi] | gw_row[wi];
                    var sit = f.successors(f.terminator(blk));
                    while (sit.next()) |e| {
                        const srpo = tree.rank[e.block];
                        const succ_in = written_in[srpo * words ..][0..words];
                        for (0..words) |wi| {
                            const merged = succ_in[wi] | wo_row[wi];
                            if (merged != succ_in[wi]) {
                                succ_in[wi] = merged;
                                fwd_changed = true;
                            }
                        }
                    }
                }
                if (!tree.has_retreating) break;
            }

            const live_in = try scratch.alloc(u64, reachable * words);
            @memcpy(live_in, blk_use);
            const live_out = try scratch.alloc(u64, reachable * words);
            @memset(live_out, 0);

            var bwd_changed = true;
            while (bwd_changed) {
                bwd_changed = false;
                var rpo = reachable;
                while (rpo > 0) {
                    rpo -= 1;
                    const blk = tree.order[rpo];
                    const lo_row = live_out[rpo * words ..][0..words];
                    @memset(lo_row, 0);
                    var sit = f.successors(f.terminator(blk));
                    while (sit.next()) |e| {
                        const srpo = tree.rank[e.block];
                        const succ_in = live_in[srpo * words ..][0..words];
                        for (0..words) |wi| lo_row[wi] |= succ_in[wi];
                    }
                    const li_row = live_in[rpo * words ..][0..words];
                    const bu_row = blk_use[rpo * words ..][0..words];
                    const bk_row = blk_kill[rpo * words ..][0..words];
                    for (0..words) |wi| {
                        const next = bu_row[wi] | (lo_row[wi] & ~bk_row[wi]);
                        if (next != li_row[wi]) {
                            li_row[wi] = next;
                            bwd_changed = true;
                        }
                    }
                }
                if (!tree.has_retreating) break;
            }

            for (tree.order, 0..) |blk, rpo| {
                const b = f.blocks[blk];
                @memcpy(cur_written, written_in[rpo * words ..][0..words]);
                first_writes.clearRetainingCapacity();
                for (b.first + b.params..b.end()) |k| {
                    const i: Value = @intCast(k);
                    if (f.op(i) == .call) {
                        const ca = classifyCallAccess(f, i, prov, cand_of, summary);
                        for (ca.writes[0..ca.write_len]) |w| {
                            if (!hasBit(cur_written, w)) {
                                setBit(cur_written, w);
                                try first_writes.append(scratch, .{ .inst = i, .cand = w });
                            }
                        }
                        continue;
                    }
                    const acc = classifyAccess(f, i, prov, const_known, const_val, cand_of);
                    if (acc.write_cand != none and !hasBit(cur_written, acc.write_cand)) {
                        setBit(cur_written, acc.write_cand);
                        try first_writes.append(scratch, .{ .inst = i, .cand = acc.write_cand });
                    }
                }
                @memcpy(cur_live, live_out[rpo * words ..][0..words]);
                cur_gen += 1;
                var fw_top = first_writes.items.len;
                var k = b.end();
                while (k > b.first + b.params) {
                    k -= 1;
                    const i: Value = @intCast(k);
                    while (fw_top > 0 and first_writes.items[fw_top - 1].inst == i) {
                        fw_top -= 1;
                        clearBit(cur_written, first_writes.items[fw_top].cand);
                    }
                    if (f.op(i) == .call) {
                        const ca = classifyCallAccess(f, i, prov, cand_of, summary);
                        for (ca.writes[0..ca.write_len]) |w| {
                            const row = interf[w * words ..][0..words];
                            for (0..words) |wi| row[wi] |= cur_written[wi] & cur_live[wi];
                        }
                        for (ca.all[0..ca.all_len], 0..) |c1, idx1| {
                            for (ca.all[idx1 + 1 .. ca.all_len]) |c2| {
                                setBit(interf[c1 * words ..][0..words], c2);
                                setBit(interf[c2 * words ..][0..words], c1);
                            }
                        }
                        for (ca.reads[0..ca.read_len]) |r| {
                            setBit(cur_live, r);
                            cov_gen[r] = 0;
                        }
                        continue;
                    }
                    const acc = classifyAccess(f, i, prov, const_known, const_val, cand_of);
                    if (acc.write_cand != none) {
                        const w = acc.write_cand;
                        const row = interf[w * words ..][0..words];
                        for (0..words) |wi| row[wi] |= cur_written[wi] & cur_live[wi];
                        if (acc.read_cand != none and acc.read_cand != w) {
                            if (acc.in_place) {
                                try affinity.append(scratch, .{ w, acc.read_cand });
                            } else {
                                setBit(row, acc.read_cand);
                            }
                        }
                        if (acc.write_off_known) {
                            if (cov_gen[w] != cur_gen) {
                                cov_gen[w] = cur_gen;
                                cov[w] = .{};
                            }
                            if (cov[w].addRange(f.slots[cand_slots.items[w]].size, acc.write_off, acc.write_len)) {
                                clearBit(cur_live, w);
                            }
                        }
                    }
                    if (acc.read_cand != none) {
                        const r = acc.read_cand;
                        setBit(cur_live, r);
                        cov_gen[r] = 0;
                    }
                }
            }
        }

        for (compared.items) |pair| {
            const ca = cand_of[pair[0]];
            const cb = cand_of[pair[1]];
            if (ca == none or cb == none) continue;
            setBit(interf[ca * words ..][0..words], cb);
            setBit(interf[cb * words ..][0..words], ca);
        }
        for (0..num_cands) |a| {
            const au: u32 = @intCast(a);
            clearBit(interf[a * words ..][0..words], au);
        }
        for (0..num_cands) |a| {
            const au: u32 = @intCast(a);
            const row = interf[a * words ..][0..words];
            for (0..words) |wi| {
                var bits = row[wi];
                while (bits != 0) {
                    const tz: u32 = @ctz(bits);
                    bits &= bits - 1;
                    const b: usize = wi * 64 + tz;
                    setBit(interf[b * words ..][0..words], au);
                }
            }
        }

        const order = try scratch.alloc(u32, num_cands);
        for (order, 0..) |*dst, ci| dst.* = @intCast(ci);
        const ColorSort = struct {
            slots: []const Slot,
            cand_slots: []const SlotId,
            fn less(ctx: @This(), a: u32, b: u32) bool {
                const sa = ctx.slots[ctx.cand_slots[a]];
                const sb = ctx.slots[ctx.cand_slots[b]];
                if (sa.size != sb.size) return sa.size > sb.size;
                if (sa.align_log2 != sb.align_log2) return sa.align_log2 > sb.align_log2;
                return ctx.cand_slots[a] < ctx.cand_slots[b];
            }
        };
        std.mem.sort(u32, order, ColorSort{ .slots = f.slots, .cand_slots = cand_slots.items }, ColorSort.less);

        var color_forbid: std.ArrayList(u64) = .empty;
        for (order) |c| {
            const s = f.slots[cand_slots.items[c]];
            var chosen: u32 = none;
            var chosen_align_bump = true;
            var chosen_size: u32 = std.math.maxInt(u32);
            for (affinity.items) |pair| {
                const partner = if (pair[0] == c) pair[1] else if (pair[1] == c) pair[0] else continue;
                const col_idx = cand_color[partner];
                if (col_idx == none or hasBit(color_forbid.items[col_idx * words ..][0..words], c)) continue;
                chosen = col_idx;
                break;
            }
            if (chosen == none) {
                for (colors.items, 0..) |col, col_idx| {
                    const forbid = color_forbid.items[col_idx * words ..][0..words];
                    if (hasBit(forbid, c)) continue;
                    const align_bump = s.align_log2 > col.align_log2;
                    const better = if (chosen == none)
                        true
                    else if (align_bump != chosen_align_bump)
                        !align_bump
                    else
                        col.size < chosen_size;
                    if (better) {
                        chosen = @intCast(col_idx);
                        chosen_align_bump = align_bump;
                        chosen_size = col.size;
                    }
                }
            }
            if (chosen == none) {
                chosen = @intCast(colors.items.len);
                try colors.append(scratch, .{ .size = s.size, .align_log2 = s.align_log2 });
                try color_forbid.appendSlice(scratch, interf[c * words ..][0..words]);
            } else {
                const col = &colors.items[chosen];
                col.size = @max(col.size, s.size);
                col.align_log2 = @max(col.align_log2, s.align_log2);
                const forbid = color_forbid.items[chosen * words ..][0..words];
                const crow = interf[c * words ..][0..words];
                for (0..words) |wi| forbid[wi] |= crow[wi];
            }
            cand_color[c] = chosen;
        }
    }

    var unref_dead: u32 = 0;
    var ref_dead: u32 = 0;
    var ref_dead_nonzero: u32 = 0;
    var pinned_count: u32 = 0;
    for (0..slot_count) |s_idx| {
        if (ref_count[s_idx] == 0) {
            unref_dead += 1;
            continue;
        }
        if (pinned[s_idx]) {
            pinned_count += 1;
            continue;
        }
        if (cand_of[s_idx] == none) {
            ref_dead += 1;
            if (f.slots[s_idx].size != 0 or f.slots[s_idx].align_log2 != 0) ref_dead_nonzero += 1;
        }
    }
    const dead_slots: u32 = unref_dead + if (ref_dead > 1) ref_dead - 1 else if (ref_dead == 1 and ref_dead_nonzero != 0) @as(u32, 1) else @as(u32, 0);
    const coalesced_slots: u32 = @intCast(num_cands - colors.items.len);

    const FinalKind = enum(u8) { pinned, color, dead };
    const FinalEntry = struct {
        size: u32,
        align_log2: u8,
        kind: FinalKind,
        id: u32,
    };
    var final_entries: std.ArrayList(FinalEntry) = .empty;
    for (0..slot_count) |s_idx| {
        if (ref_count[s_idx] != 0 and pinned[s_idx]) {
            try final_entries.append(scratch, .{
                .size = f.slots[s_idx].size,
                .align_log2 = f.slots[s_idx].align_log2,
                .kind = .pinned,
                .id = @intCast(s_idx),
            });
        }
    }
    for (colors.items, 0..) |col, col_idx| {
        try final_entries.append(scratch, .{
            .size = col.size,
            .align_log2 = col.align_log2,
            .kind = .color,
            .id = @intCast(col_idx),
        });
    }
    if (ref_dead != 0) {
        try final_entries.append(scratch, .{
            .size = 0,
            .align_log2 = 0,
            .kind = .dead,
            .id = 0,
        });
    }

    const FinalSort = struct {
        fn less(_: void, a: FinalEntry, b: FinalEntry) bool {
            if (a.align_log2 != b.align_log2) return a.align_log2 > b.align_log2;
            if (a.size != b.size) return a.size > b.size;
            if (@backingInt(a.kind) != @backingInt(b.kind)) return @backingInt(a.kind) < @backingInt(b.kind);
            return a.id < b.id;
        }
    };
    std.mem.sort(FinalEntry, final_entries.items, {}, FinalSort.less);

    const preview_slots = try scratch.alloc(Slot, final_entries.items.len);
    for (final_entries.items, preview_slots) |fe, *dst| {
        dst.* = .{ .size = fe.size, .align_log2 = fe.align_log2 };
    }
    const bytes_after = bumpBytes(preview_slots);

    const changed = coalesced_slots != 0 or dead_slots != 0 or final_entries.items.len < slot_count or bytes_after < bytes_before;
    if (!changed) {
        if (report) |r| {
            r.* = .{
                .slots_before = @intCast(slot_count),
                .slots_after = @intCast(slot_count),
                .coalesced_slots = 0,
                .dead_slots = 0,
                .pinned_slots = pinned_count,
                .bytes_before = bytes_before,
                .bytes_after = bytes_before,
            };
        }
        return false;
    }

    const old_to_new = try scratch.alloc(SlotId, slot_count);
    @memset(old_to_new, none);
    const color_to_new = try scratch.alloc(SlotId, colors.items.len);
    @memset(color_to_new, none);
    var dead_new: SlotId = none;

    for (final_entries.items, 0..) |fe, new_idx| {
        const nid: SlotId = @intCast(new_idx);
        switch (fe.kind) {
            .pinned => old_to_new[fe.id] = nid,
            .color => color_to_new[fe.id] = nid,
            .dead => dead_new = nid,
        }
    }
    for (cand_slots.items, 0..) |s, ci| {
        old_to_new[s] = color_to_new[cand_color[ci]];
    }
    for (0..slot_count) |s_idx| {
        if (ref_count[s_idx] != 0 and !pinned[s_idx] and cand_of[s_idx] == none) {
            old_to_new[s_idx] = dead_new;
        }
    }

    const owned_slots = try gpa.alloc(Slot, preview_slots.len);
    @memcpy(owned_slots, preview_slots);
    gpa.free(f.slots);
    f.slots = owned_slots;

    for (ops, as) |o, *av| {
        if (o == .slot_addr) av.* = old_to_new[av.*];
    }
    for (@constCast(f.facts)) |*st| {
        if (st.fact.kind == .mem and st.fact.object == .slot) {
            st.fact.id = old_to_new[st.fact.id];
        }
    }

    if (report) |r| {
        r.* = .{
            .slots_before = @intCast(slot_count),
            .slots_after = @intCast(owned_slots.len),
            .coalesced_slots = coalesced_slots,
            .dead_slots = dead_slots,
            .pinned_slots = pinned_count,
            .bytes_before = bytes_before,
            .bytes_after = bytes_after,
        };
    }
    return true;
}
