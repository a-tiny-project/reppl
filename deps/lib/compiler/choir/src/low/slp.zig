const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");
const legal = @import("legal.zig");
const simplify = @import("simplify.zig");

const Allocator = std.mem.Allocator;
const Op = op_mod.Op;
const Type = op_mod.Type;
const Module = module_mod.Module;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const SlotId = function_mod.SlotId;
const Builder = builder_mod.Builder;
const none = function_mod.none;

pub const Error = builder_mod.Error;

pub const Report = struct {
    copies: u32 = 0,
    trees: u32 = 0,

    pub fn add(self: *Report, other: Report) void {
        self.copies += other.copies;
        self.trees += other.trees;
    }
};

const max_lanes = 16;

const Addr = struct {
    base: Value = none,
    dyn: Value = none,
    slot: SlotId = none,
    off: i64 = 0,
    known: bool = false,
    slot_exact: bool = false,
};

const MemInfo = struct {
    slot_escaped: []const bool,
    addrs: []const Addr,

    fn mayAlias(self: MemInfo, a: Addr, a_bytes: u64, b: Addr, b_bytes: u64) bool {
        if (a.slot != none and b.slot != none and a.slot != b.slot) return false;
        if (a.slot != none and !self.slot_escaped[a.slot] and b.slot != a.slot) return false;
        if (b.slot != none and !self.slot_escaped[b.slot] and a.slot != b.slot) return false;
        if (a.known and b.known and ((a.slot_exact and b.slot_exact and a.slot == b.slot) or (a.base != none and a.base == b.base and a.dyn == b.dyn))) {
            const a0: i128 = a.off;
            const a1: i128 = a0 + a_bytes;
            const b0: i128 = b.off;
            const b1: i128 = b0 + b_bytes;
            if (a1 <= b0 or b1 <= a0) return false;
        }
        return true;
    }
};

fn computeEscapedSlots(a: Allocator, f: *const Function, tree: *const dom.Tree) Allocator.Error![]bool {
    const escaped = try a.alloc(bool, f.slots.len);
    @memset(escaped, false);
    if (f.slots.len == 0) return escaped;
    const slot_of = try a.alloc(SlotId, f.instCount());
    @memset(slot_of, none);
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.end()) |n| {
            const i: Value = @intCast(n);
            switch (f.op(i)) {
                .slot_addr => {
                    slot_of[i] = f.a(i);
                    continue;
                },
                .ptr_add => if (slot_of[f.a(i)] != none) {
                    slot_of[i] = slot_of[f.a(i)];
                    continue;
                },
                .load => continue,
                .store => {
                    if (slot_of[f.a(i)] != none) escaped[slot_of[f.a(i)]] = true;
                    continue;
                },
                else => {},
            }
            var it = f.uses(i);
            while (it.next()) |u| {
                if (slot_of[u] != none) escaped[slot_of[u]] = true;
            }
        }
    }
    return escaped;
}

fn computeAddrs(a: Allocator, f: *const Function, tree: *const dom.Tree) Allocator.Error![]Addr {
    const n = f.instCount();
    const const_known = try a.alloc(bool, n);
    const const_val = try a.alloc(u64, n);
    @memset(const_known, false);
    @memset(const_val, 0);
    const addrs = try a.alloc(Addr, n);
    @memset(addrs, .{});
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        for (bb.first..bb.end()) |idx| {
            const i: Value = @intCast(idx);
            const o = f.op(i);
            const t = f.ty(i);
            if (o == .iconst and t.isInt()) {
                const_known[i] = true;
                const_val[i] = f.iconstValue(i) & t.mask();
            } else if (o == .add and t == .i64 and const_known[f.a(i)] and const_known[f.b(i)]) {
                const_known[i] = true;
                const_val[i] = const_val[f.a(i)] +% const_val[f.b(i)];
            } else if (o == .mul and t == .i64 and const_known[f.a(i)] and const_known[f.b(i)]) {
                const_known[i] = true;
                const_val[i] = const_val[f.a(i)] *% const_val[f.b(i)];
            } else if (o == .shl and t == .i64 and const_known[f.a(i)] and const_known[f.b(i)]) {
                const_known[i] = true;
                const_val[i] = const_val[f.a(i)] << @intCast(const_val[f.b(i)] & 63);
            }
            if (t == .ptr) {
                switch (o) {
                    .slot_addr => addrs[i] = .{ .base = i, .dyn = none, .slot = f.a(i), .off = 0, .known = true, .slot_exact = true },
                    .ptr_add => {
                        const pa = addrs[f.a(i)];
                        if (pa.known and const_known[f.b(i)]) {
                            const delta: i64 = @bitCast(const_val[f.b(i)]);
                            if (std.math.add(i64, pa.off, delta)) |sum_off| {
                                addrs[i] = .{ .base = pa.base, .dyn = pa.dyn, .slot = pa.slot, .off = sum_off, .known = true, .slot_exact = pa.slot_exact };
                            } else |_| {
                                addrs[i] = .{ .base = i, .dyn = none, .slot = pa.slot, .off = 0, .known = true, .slot_exact = false };
                            }
                        } else if (pa.known and pa.dyn == none) {
                            addrs[i] = .{ .base = pa.base, .dyn = f.b(i), .slot = pa.slot, .off = pa.off, .known = true, .slot_exact = false };
                        } else {
                            addrs[i] = .{ .base = i, .dyn = none, .slot = pa.slot, .off = 0, .known = true, .slot_exact = false };
                        }
                    },
                    else => addrs[i] = .{ .base = i, .dyn = none, .slot = none, .off = 0, .known = true, .slot_exact = false },
                }
            }
        }
    }
    return addrs;
}

fn isBarrier(o: Op) bool {
    if (!o.isCore()) return true;
    return switch (o) {
        .call, .call_indirect, .tail_call, .tail_call_indirect, .atomic_rmw, .cmpxchg, .fence, .mem_copy, .mem_set, .trap => true,
        else => false,
    };
}

fn isPlainScalarLoad(f: *const Function, v: Value) bool {
    if (f.op(v) != .load or f.b(v) != 0 or f.isGuarded(v) or f.fact(v) != null) return false;
    const flags = f.memFlags(v);
    if (flags.@"volatile" or flags.ordering != .plain) return false;
    const t = f.ty(v);
    return !t.isVector() and t != .i1 and t != .ptr;
}

fn isPlainScalarStore(f: *const Function, v: Value) bool {
    if (f.op(v) != .store or f.ty(v) != .none or f.isGuarded(v)) return false;
    const flags = f.memFlags(v);
    if (flags.@"volatile" or flags.ordering != .plain) return false;
    const t = f.ty(f.a(v));
    return !t.isVector() and t != .i1 and t != .ptr;
}

const SlotCopy = struct {
    valid: bool = false,
    blk: BlockId = none,
    src_load: Value = none,
    src_ptr: Value = none,
    store_inst: Value = none,
    bytes: u8 = 0,
};

const DotKind = enum { i8_to_i32, bf16_to_f32 };

const DotNode = struct {
    kind: DotKind,
    lanes: u8,
    init: Value,
    outer_add: Value = none,
    a_base: Value,
    a_off: i64,
    b_base: Value,
    b_off: i64,
};

const LaneSource = union(enum) {
    scalar: Value,
    dot: DotNode,
};

const NodeKind = union(enum) {
    load_contig: struct {
        base_ptr: Value,
        loads: []const Value,
        elem_ty: Type,
    },
    bf16_stride4: struct {
        base_ptr: Value,
        dyn: Value,
        slot: SlotId,
        base_off: i64,
        parity: u8,
        loads: []const Value,
    },
    splat: Value,
    zero_hi_pair: struct {
        lo: Value,
        zero: Value,
    },
    existing_vec: Value,
    build: []const LaneSource,
    unary: struct {
        op: Op,
        child: *const TreeNode,
    },
    binary: struct {
        op: Op,
        lhs: *const TreeNode,
        rhs: *const TreeNode,
    },
    fma: struct {
        a: *const TreeNode,
        b: *const TreeNode,
        c: *const TreeNode,
    },
};

const TreeNode = struct {
    ty: Type,
    kind: NodeKind,
};

const Pack = struct {
    is_copy: bool,
    emit_at: Value,
    lanes: u8,
    vec_ty: Type,
    dst_ptr: Value,
    dst_align: u3,
    stores: []const Value,
    loads: []const Value,
    root: *const TreeNode,
};

const Bf16Lane = struct {
    load_inst: Value,
    addr: Addr,
};

fn computeSlotCopies(a: Allocator, f: *const Function, mem: MemInfo, home: []const BlockId, tree: *const dom.Tree) Allocator.Error![]SlotCopy {
    const out = try a.alloc(SlotCopy, f.slots.len);
    @memset(out, .{});
    if (f.slots.len == 0) return out;
    const writes = try a.alloc(u32, f.slots.len);
    @memset(writes, 0);
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.terminator()) |n| {
            const i: Value = @intCast(n);
            if (f.op(i) != .store) continue;
            const da = mem.addrs[f.b(i)];
            if (da.slot == none or mem.slot_escaped[da.slot]) continue;
            writes[da.slot] += 1;
            if (writes[da.slot] > 1) {
                out[da.slot] = .{};
                continue;
            }
            const sflags = f.memFlags(i);
            if (f.isGuarded(i) or sflags.@"volatile" or sflags.ordering != .plain) continue;
            if (!da.slot_exact or da.off != 0) continue;
            const sv = f.a(i);
            if (home[sv] != blk or f.op(sv) != .load or f.b(sv) != 0 or f.isGuarded(sv) or f.fact(sv) != null) continue;
            const lflags = f.memFlags(sv);
            if (lflags.@"volatile" or lflags.ordering != .plain) continue;
            const bytes = f.memoryType(i).bytes();
            if (f.ty(sv).bytes() != bytes or bytes > f.slots[da.slot].size) continue;
            const sa = mem.addrs[f.a(sv)];
            if (!sa.known) continue;
            out[da.slot] = .{
                .valid = true,
                .blk = blk,
                .src_load = sv,
                .src_ptr = f.a(sv),
                .store_inst = i,
                .bytes = bytes,
            };
        }
    }
    return out;
}

fn resolveWideningBase(
    f: *const Function,
    mem: MemInfo,
    slot_copies: []const SlotCopy,
    blk: BlockId,
    emit_at: Value,
    load0: Value,
    min_load: Value,
    addr0: Addr,
    load_bytes: u8,
) struct { base: Value, off: i64 } {
    if (addr0.slot_exact and addr0.slot < slot_copies.len) {
        const sc = slot_copies[addr0.slot];
        if (sc.valid and sc.blk == blk and sc.src_load < sc.store_inst and sc.store_inst < min_load and sc.store_inst < emit_at and
            addr0.off >= 0 and @as(i128, addr0.off) + @as(i128, load_bytes) <= @as(i128, sc.bytes))
        {
            const src_addr = mem.addrs[sc.src_ptr];
            var clear = true;
            var cur: Value = sc.src_load + 1;
            while (cur < emit_at) : (cur += 1) {
                const o = f.op(cur);
                if (isBarrier(o) or f.isGuarded(cur)) {
                    clear = false;
                    break;
                }
                if (o == .load or o == .store) {
                    const flags = f.memFlags(cur);
                    if (flags.@"volatile" or flags.ordering != .plain) {
                        clear = false;
                        break;
                    }
                    if (o == .store) {
                        const sa = mem.addrs[f.b(cur)];
                        if (mem.mayAlias(sa, f.memoryType(cur).bytes(), src_addr, sc.bytes)) {
                            clear = false;
                            break;
                        }
                    }
                }
            }
            if (clear) return .{ .base = sc.src_ptr, .off = addr0.off };
        }
    }
    return .{ .base = f.a(load0), .off = 0 };
}

fn matchI8SextLoad(f: *const Function, mem: MemInfo, home: []const BlockId, blk: BlockId, v: Value) ?Bf16Lane {
    if (home[v] != blk or f.isGuarded(v) or f.ty(v) != .i32) return null;
    if (f.op(v) == .load and f.memoryType(v) == .i8 and f.memFlags(v).sign and !f.memFlags(v).@"volatile" and f.memFlags(v).ordering == .plain and f.fact(v) == null) {
        const addr = mem.addrs[f.a(v)];
        if (!addr.known) return null;
        return .{ .load_inst = v, .addr = addr };
    }
    if (f.op(v) != .sext) return null;
    const ld = f.a(v);
    if (home[ld] != blk or !isPlainScalarLoad(f, ld) or f.ty(ld) != .i8) return null;
    const addr = mem.addrs[f.a(ld)];
    if (!addr.known) return null;
    return .{ .load_inst = ld, .addr = addr };
}

fn matchDotI8(
    a: Allocator,
    f: *const Function,
    target: *const legal.Target,
    mem: MemInfo,
    slot_copies: []const SlotCopy,
    home: []const BlockId,
    blk: BlockId,
    emit_at: Value,
    root_val: Value,
    loads_out: *std.ArrayList(Value),
) Allocator.Error!?DotNode {
    if (home[root_val] != blk or f.ty(root_val) != .i32 or f.isGuarded(root_val)) return null;
    const Pair = struct { a: Bf16Lane, b: Bf16Lane };
    var rev_terms: [8]Pair = undefined;
    var count: u8 = 0;
    var cur = root_val;
    while (count < 8 and home[cur] == blk and f.op(cur) == .add and !f.isGuarded(cur)) {
        const lhs = f.a(cur);
        const rhs = f.b(cur);
        if (home[rhs] == blk and f.op(rhs) == .mul and !f.isGuarded(rhs)) {
            if (matchI8SextLoad(f, mem, home, blk, f.a(rhs))) |la| {
                if (matchI8SextLoad(f, mem, home, blk, f.b(rhs))) |lb| {
                    rev_terms[count] = .{ .a = la, .b = lb };
                    count += 1;
                    cur = lhs;
                    continue;
                }
            }
        }
        if (home[lhs] == blk and f.op(lhs) == .mul and !f.isGuarded(lhs)) {
            if (matchI8SextLoad(f, mem, home, blk, f.a(lhs))) |la| {
                if (matchI8SextLoad(f, mem, home, blk, f.b(lhs))) |lb| {
                    rev_terms[count] = .{ .a = la, .b = lb };
                    count += 1;
                    cur = rhs;
                    continue;
                }
            }
        }
        break;
    }
    var init_val: Value = cur;
    if (count < 8 and home[cur] == blk and f.op(cur) == .mul and !f.isGuarded(cur)) {
        if (matchI8SextLoad(f, mem, home, blk, f.a(cur))) |la| {
            if (matchI8SextLoad(f, mem, home, blk, f.b(cur))) |lb| {
                rev_terms[count] = .{ .a = la, .b = lb };
                count += 1;
                init_val = none;
            }
        }
    }
    if (count != 4 and count != 8) return null;
    if (init_val != none and f.op(init_val) == .iconst and (f.iconstValue(init_val) & 0xffff_ffff) == 0) {
        init_val = none;
    }

    const i32x4 = Type.vector(.i32, 4);
    const i8x4 = Type.vector(.i8, 4);
    const i32x8 = Type.vector(.i32, 8);
    const i8x8 = Type.vector(.i8, 8);
    const can_v8 = count == 8 and target.acceptsWideningLoad(i32x8, i8x8, true) and target.nativeAt(.mul, i32x8) and target.nativeAt(.add, i32x4);
    const can_v4 = target.acceptsWideningLoad(i32x4, i8x4, true) and target.nativeAt(.mul, i32x4) and target.nativeAt(.add, i32x4);
    if (!can_v8 and !can_v4) return null;

    var terms: [8]Pair = undefined;
    for (0..count) |k| terms[k] = rev_terms[count - 1 - k];
    const a0 = terms[0].a.addr;
    const b0 = terms[0].b.addr;
    for (1..count) |k| {
        const want_a = @as(i128, a0.off) + @as(i128, @intCast(k));
        const want_b = @as(i128, b0.off) + @as(i128, @intCast(k));
        const ta = terms[k].a;
        const tb = terms[k].b;
        const direct = sameAddrBase(a0, ta.addr) and @as(i128, ta.addr.off) == want_a and
            sameAddrBase(b0, tb.addr) and @as(i128, tb.addr.off) == want_b;
        if (!direct) {
            const swapped = sameAddrBase(a0, tb.addr) and @as(i128, tb.addr.off) == want_a and
                sameAddrBase(b0, ta.addr) and @as(i128, ta.addr.off) == want_b;
            if (!swapped) return null;
            terms[k] = .{ .a = tb, .b = ta };
        }
    }
    var min_a: Value = terms[0].a.load_inst;
    var min_b: Value = terms[0].b.load_inst;
    for (0..count) |k| {
        try loads_out.append(a, terms[k].a.load_inst);
        try loads_out.append(a, terms[k].b.load_inst);
        min_a = @min(min_a, terms[k].a.load_inst);
        min_b = @min(min_b, terms[k].b.load_inst);
    }
    const ra = resolveWideningBase(f, mem, slot_copies, blk, emit_at, terms[0].a.load_inst, min_a, a0, count);
    const rb = resolveWideningBase(f, mem, slot_copies, blk, emit_at, terms[0].b.load_inst, min_b, b0, count);
    return .{
        .kind = .i8_to_i32,
        .lanes = count,
        .init = init_val,
        .a_base = ra.base,
        .a_off = ra.off,
        .b_base = rb.base,
        .b_off = rb.off,
    };
}

fn matchDotBf16(
    a: Allocator,
    f: *const Function,
    target: *const legal.Target,
    mem: MemInfo,
    slot_copies: []const SlotCopy,
    home: []const BlockId,
    blk: BlockId,
    emit_at: Value,
    root_val: Value,
    loads_out: *std.ArrayList(Value),
) Allocator.Error!?DotNode {
    if (home[root_val] != blk or f.ty(root_val) != .f32 or f.isGuarded(root_val)) return null;
    const i32x4 = Type.vector(.i32, 4);
    const i16x4 = Type.vector(.i16, 4);
    const f32x4 = Type.vector(.f32, 4);
    if (!target.acceptsWideningLoad(i32x4, i16x4, false) or
        !target.nativeAt(.bitcast, f32x4) or
        !target.nativeAt(.fmul, f32x4) or
        (!target.nativeAt(.shl, i32x4) and !target.nativeAt(.mul, i32x4)))
    {
        return null;
    }
    const Pair = struct { a: Bf16Lane, b: Bf16Lane };
    var rev_terms: [4]Pair = undefined;
    var count: u8 = 0;
    var cur = root_val;
    while (count < 4 and home[cur] == blk and f.op(cur) == .fadd and !f.isGuarded(cur)) {
        const rhs = f.b(cur);
        if (home[rhs] != blk or f.op(rhs) != .fmul or f.isGuarded(rhs)) break;
        const la = matchBf16Lane(f, mem, home, blk, f.a(rhs)) orelse break;
        const lb = matchBf16Lane(f, mem, home, blk, f.b(rhs)) orelse break;
        rev_terms[count] = .{ .a = la, .b = lb };
        count += 1;
        cur = f.a(cur);
    }
    var init_val: Value = cur;
    if (count < 4 and home[cur] == blk and f.op(cur) == .fmul and !f.isGuarded(cur)) {
        if (matchBf16Lane(f, mem, home, blk, f.a(cur))) |la| {
            if (matchBf16Lane(f, mem, home, blk, f.b(cur))) |lb| {
                rev_terms[count] = .{ .a = la, .b = lb };
                count += 1;
                init_val = none;
            }
        }
    }
    if (count != 4) return null;

    var terms: [4]Pair = undefined;
    for (0..4) |k| terms[k] = rev_terms[3 - k];
    const a0 = terms[0].a.addr;
    const b0 = terms[0].b.addr;
    for (1..4) |k| {
        const want_a = @as(i128, a0.off) + @as(i128, @intCast(k)) * 2;
        const want_b = @as(i128, b0.off) + @as(i128, @intCast(k)) * 2;
        const ta = terms[k].a;
        const tb = terms[k].b;
        if (!sameAddrBase(a0, ta.addr) or @as(i128, ta.addr.off) != want_a or
            !sameAddrBase(b0, tb.addr) or @as(i128, tb.addr.off) != want_b)
        {
            return null;
        }
    }
    var min_a: Value = terms[0].a.load_inst;
    var min_b: Value = terms[0].b.load_inst;
    for (0..4) |k| {
        try loads_out.append(a, terms[k].a.load_inst);
        try loads_out.append(a, terms[k].b.load_inst);
        min_a = @min(min_a, terms[k].a.load_inst);
        min_b = @min(min_b, terms[k].b.load_inst);
    }
    const ra = resolveWideningBase(f, mem, slot_copies, blk, emit_at, terms[0].a.load_inst, min_a, a0, 8);
    const rb = resolveWideningBase(f, mem, slot_copies, blk, emit_at, terms[0].b.load_inst, min_b, b0, 8);
    return .{
        .kind = .bf16_to_f32,
        .lanes = 4,
        .init = init_val,
        .a_base = ra.base,
        .a_off = ra.off,
        .b_base = rb.base,
        .b_off = rb.off,
    };
}

fn buildLaneSources(
    a: Allocator,
    f: *const Function,
    target: *const legal.Target,
    mem: MemInfo,
    slot_copies: []const SlotCopy,
    home: []const BlockId,
    blk: BlockId,
    emit_at: Value,
    vals: []const Value,
    loads_out: *std.ArrayList(Value),
    score: *u32,
) Allocator.Error!struct { sources: []LaneSource, any_dot: bool } {
    const out = try a.alloc(LaneSource, vals.len);
    var any_dot = false;
    for (vals, 0..) |v, k| {
        if (try matchDotI8(a, f, target, mem, slot_copies, home, blk, emit_at, v, loads_out)) |dn| {
            out[k] = .{ .dot = dn };
            score.* += 3;
            any_dot = true;
        } else if (home[v] == blk and f.op(v) == .add and !f.isGuarded(v) and f.ty(v) == .i32) {
            if (try matchDotI8(a, f, target, mem, slot_copies, home, blk, emit_at, f.b(v), loads_out)) |dn0| {
                var dn = dn0;
                dn.outer_add = f.a(v);
                out[k] = .{ .dot = dn };
                score.* += 3;
                any_dot = true;
            } else if (try matchDotI8(a, f, target, mem, slot_copies, home, blk, emit_at, f.a(v), loads_out)) |dn0| {
                var dn = dn0;
                dn.outer_add = f.b(v);
                out[k] = .{ .dot = dn };
                score.* += 3;
                any_dot = true;
            } else {
                out[k] = .{ .scalar = v };
            }
        } else if (try matchDotBf16(a, f, target, mem, slot_copies, home, blk, emit_at, v, loads_out)) |dn| {
            out[k] = .{ .dot = dn };
            score.* += 3;
            any_dot = true;
        } else if (home[v] == blk and f.op(v) == .fadd and !f.isGuarded(v) and f.ty(v) == .f32) {
            if (try matchDotBf16(a, f, target, mem, slot_copies, home, blk, emit_at, f.b(v), loads_out)) |dn0| {
                var dn = dn0;
                dn.outer_add = f.a(v);
                out[k] = .{ .dot = dn };
                score.* += 3;
                any_dot = true;
            } else {
                out[k] = .{ .scalar = v };
            }
        } else {
            out[k] = .{ .scalar = v };
        }
    }
    return .{ .sources = out, .any_dot = any_dot };
}

fn isPlainI16Load(f: *const Function, v: Value) bool {
    if (f.op(v) != .load or f.isGuarded(v) or f.fact(v) != null) return false;
    const flags = f.memFlags(v);
    if (flags.@"volatile" or flags.ordering != .plain) return false;
    if (f.ty(v) == .i16 and f.b(v) == 0) return true;
    return f.ty(v) == .i32 and f.memoryType(v) == .i16 and !flags.sign;
}

fn matchBf16Lane(f: *const Function, mem: MemInfo, home: []const BlockId, blk: BlockId, v: Value) ?Bf16Lane {
    if (home[v] != blk or f.op(v) != .bitcast or f.ty(v) != .f32 or f.isGuarded(v)) return null;
    const sh = f.a(v);
    if (home[sh] != blk or f.op(sh) != .shl or f.ty(sh) != .i32 or f.isGuarded(sh)) return null;
    const sh_amt = f.b(sh);
    if (f.op(sh_amt) != .iconst or (f.iconstValue(sh_amt) & 31) != 16) return null;
    const zx = f.a(sh);
    if (home[zx] != blk or f.isGuarded(zx)) return null;
    if (isPlainI16Load(f, zx) and f.ty(zx) == .i32) {
        const addr = mem.addrs[f.a(zx)];
        if (!addr.known) return null;
        return .{ .load_inst = zx, .addr = addr };
    }
    if (f.op(zx) != .zext or f.ty(zx) != .i32) return null;
    const ld = f.a(zx);
    if (home[ld] != blk or !isPlainI16Load(f, ld) or f.ty(ld) != .i16) return null;
    const addr = mem.addrs[f.a(ld)];
    if (!addr.known) return null;
    return .{ .load_inst = ld, .addr = addr };
}

fn sameAddrBase(a: Addr, b: Addr) bool {
    if (!a.known or !b.known) return false;
    if (a.slot_exact and b.slot_exact) return a.slot == b.slot;
    return !a.slot_exact and !b.slot_exact and a.base != none and a.base == b.base and a.dyn == b.dyn;
}

fn hasSiblingEdgeLoad(f: *const Function, mem: MemInfo, blk: BlockId, emit_at: Value, ref_addr: Addr, want_off: i128) bool {
    const bb = f.blocks[blk];
    if (emit_at <= bb.first + bb.params or emit_at > bb.terminator()) return false;
    for (bb.first + bb.params..emit_at) |n| {
        const v: Value = @intCast(n);
        if (!isPlainI16Load(f, v)) continue;
        const a = mem.addrs[f.a(v)];
        if (!sameAddrBase(ref_addr, a) or @as(i128, a.off) != want_off) continue;
        var clear = true;
        var cur: Value = v;
        while (cur <= emit_at) : (cur += 1) {
            if (isBarrier(f.op(cur)) or f.isGuarded(cur)) {
                clear = false;
                break;
            }
        }
        if (clear) return true;
    }
    return false;
}

fn buildTree(
    a: Allocator,
    f: *const Function,
    target: *const legal.Target,
    mem: MemInfo,
    slot_copies: []const SlotCopy,
    home: []const BlockId,
    blk: BlockId,
    emit_at: Value,
    vals: []const Value,
    depth: u8,
    loads_out: *std.ArrayList(Value),
    score: *u32,
) Allocator.Error!?*TreeNode {
    const n: u8 = @intCast(vals.len);
    const elem_ty = f.ty(vals[0]);
    const vt = Type.vector(elem_ty, n);
    if (!target.keeps(vt)) return null;

    var all_same = true;
    for (vals[1..]) |v| {
        if (v != vals[0]) {
            all_same = false;
            break;
        }
    }
    if (all_same) {
        const node = try a.create(TreeNode);
        node.* = .{ .ty = vt, .kind = .{ .splat = vals[0] } };
        return node;
    }

    if (elem_ty == .f32 and target.keeps(Type.vector(.i32, n)) and
        target.nativeAt(.load, Type.vector(.i32, n)) and
        target.nativeAt(.bitcast, vt) and
        target.nativeAt(.shl, Type.vector(.i32, n)) and
        target.nativeAt(.@"and", Type.vector(.i32, n)))
    {
        var bf: [max_lanes]Bf16Lane = undefined;
        var ok = true;
        for (vals, 0..) |v, k| {
            bf[k] = matchBf16Lane(f, mem, home, blk, v) orelse {
                ok = false;
                break;
            };
        }
        if (ok) {
            const first_off: i128 = bf[0].addr.off;
            var stride_ok = true;
            for (1..n) |k| {
                if (!sameAddrBase(bf[0].addr, bf[k].addr) or @as(i128, bf[k].addr.off) != first_off + @as(i128, @intCast(k)) * 4) {
                    stride_ok = false;
                    break;
                }
            }
            if (stride_ok) {
                const parity: u8 = @intCast(@mod(bf[0].addr.off, 4));
                if (parity == 0 or parity == 2) {
                    const base_off_wide = first_off - @as(i128, parity);
                    if (std.math.cast(i64, base_off_wide)) |base_off| {
                        const slot_ok = bf[0].addr.slot_exact and base_off >= 0 and @as(i128, base_off) + @as(i128, n) * 4 <= @as(i128, f.slots[bf[0].addr.slot].size);
                        const want_edge_off: i128 = if (parity == 0) base_off_wide + @as(i128, n) * 4 - 2 else base_off_wide;
                        const bounds_ok = slot_ok or hasSiblingEdgeLoad(f, mem, blk, emit_at, bf[0].addr, want_edge_off);
                        if (bounds_ok) {
                            const ld_slice = try a.alloc(Value, n);
                            for (0..n) |k| {
                                ld_slice[k] = bf[k].load_inst;
                                try loads_out.append(a, bf[k].load_inst);
                            }
                            score.* += 3;
                            const node = try a.create(TreeNode);
                            node.* = .{
                                .ty = vt,
                                .kind = .{ .bf16_stride4 = .{
                                    .base_ptr = bf[0].addr.base,
                                    .dyn = bf[0].addr.dyn,
                                    .slot = bf[0].addr.slot,
                                    .base_off = base_off,
                                    .parity = parity,
                                    .loads = ld_slice,
                                } },
                            };
                            return node;
                        }
                    }
                }
            }
        }
    }

    if (f.op(vals[0]) == .extract and f.aux(vals[0]) == 0) {
        const src_vec = f.a(vals[0]);
        if (f.ty(src_vec) == vt) {
            var all_ext = true;
            for (vals[1..], 1..) |v, k| {
                if (f.op(v) != .extract or f.a(v) != src_vec or f.aux(v) != k) {
                    all_ext = false;
                    break;
                }
            }
            if (all_ext) {
                score.* += 2;
                const node = try a.create(TreeNode);
                node.* = .{ .ty = vt, .kind = .{ .existing_vec = src_vec } };
                return node;
            }
        }
    }

    var all_loads = true;
    for (vals) |v| {
        if (home[v] != blk or !isPlainScalarLoad(f, v) or f.ty(v) != elem_ty) {
            all_loads = false;
            break;
        }
    }
    if (all_loads and target.nativeAt(.load, vt)) {
        const a0 = mem.addrs[f.a(vals[0])];
        var contig = a0.known;
        const eb: i128 = elem_ty.bytes();
        if (contig) {
            for (1..n) |k| {
                const ak = mem.addrs[f.a(vals[k])];
                if (!sameAddrBase(a0, ak) or @as(i128, ak.off) != @as(i128, a0.off) + @as(i128, @intCast(k)) * eb) {
                    contig = false;
                    break;
                }
            }
        }
        if (contig) {
            const ld_slice = try a.dupe(Value, vals);
            try loads_out.appendSlice(a, ld_slice);
            score.* += 2;
            const node = try a.create(TreeNode);
            node.* = .{
                .ty = vt,
                .kind = .{ .load_contig = .{
                    .base_ptr = f.a(vals[0]),
                    .loads = ld_slice,
                    .elem_ty = elem_ty,
                } },
            };
            return node;
        }
    }

    if (depth >= 8) {
        const built = try buildLaneSources(a, f, target, mem, slot_copies, home, blk, emit_at, vals, loads_out, score);
        const node = try a.create(TreeNode);
        node.* = .{ .ty = vt, .kind = .{ .build = built.sources } };
        return node;
    }

    const op0 = f.op(vals[0]);
    var same_op = home[vals[0]] == blk and op0.isCore() and !f.isGuarded(vals[0]);
    if (same_op) {
        for (vals[1..]) |v| {
            if (home[v] != blk or f.op(v) != op0 or f.isGuarded(v) or f.ty(v) != elem_ty) {
                same_op = false;
                break;
            }
        }
    }
    if (same_op and (op0 == .add or op0 == .fadd)) {
        var dot_probe_loads: std.ArrayList(Value) = .empty;
        var dot_probe_score: u32 = 0;
        const built = try buildLaneSources(a, f, target, mem, slot_copies, home, blk, emit_at, vals, &dot_probe_loads, &dot_probe_score);
        if (built.any_dot) {
            try loads_out.appendSlice(a, dot_probe_loads.items);
            score.* += dot_probe_score;
            const node = try a.create(TreeNode);
            node.* = .{ .ty = vt, .kind = .{ .build = built.sources } };
            return node;
        }
    }
    if (same_op and target.nativeAt(op0, vt)) {
        switch (op0) {
            .fma => {
                var a_vals: [max_lanes]Value = undefined;
                var b_vals: [max_lanes]Value = undefined;
                var c_vals: [max_lanes]Value = undefined;
                for (vals, 0..) |v, k| {
                    const ops = f.operandList(v);
                    a_vals[k] = ops[0];
                    b_vals[k] = ops[1];
                    c_vals[k] = ops[2];
                }
                const ca = try buildTree(a, f, target, mem, slot_copies, home, blk, emit_at, a_vals[0..n], depth + 1, loads_out, score);
                const cb = try buildTree(a, f, target, mem, slot_copies, home, blk, emit_at, b_vals[0..n], depth + 1, loads_out, score);
                const cc = try buildTree(a, f, target, mem, slot_copies, home, blk, emit_at, c_vals[0..n], depth + 1, loads_out, score);
                if (ca != null and cb != null and cc != null) {
                    score.* += 2;
                    const node = try a.create(TreeNode);
                    node.* = .{ .ty = vt, .kind = .{ .fma = .{ .a = ca.?, .b = cb.?, .c = cc.? } } };
                    return node;
                }
            },
            .fadd, .fsub, .fmul, .fdiv, .add, .sub, .mul, .@"and", .@"or", .xor => {
                var l_vals: [max_lanes]Value = undefined;
                var r_vals: [max_lanes]Value = undefined;
                for (vals, 0..) |v, k| {
                    l_vals[k] = f.a(v);
                    r_vals[k] = f.b(v);
                }
                const cl = try buildTree(a, f, target, mem, slot_copies, home, blk, emit_at, l_vals[0..n], depth + 1, loads_out, score);
                const cr = try buildTree(a, f, target, mem, slot_copies, home, blk, emit_at, r_vals[0..n], depth + 1, loads_out, score);
                if (cl != null and cr != null) {
                    score.* += 1;
                    const node = try a.create(TreeNode);
                    node.* = .{ .ty = vt, .kind = .{ .binary = .{ .op = op0, .lhs = cl.?, .rhs = cr.? } } };
                    return node;
                }
            },
            .fsqrt, .fneg, .fabs => {
                var c_vals: [max_lanes]Value = undefined;
                for (vals, 0..) |v, k| c_vals[k] = f.a(v);
                if (try buildTree(a, f, target, mem, slot_copies, home, blk, emit_at, c_vals[0..n], depth + 1, loads_out, score)) |ch| {
                    score.* += 1;
                    const node = try a.create(TreeNode);
                    node.* = .{ .ty = vt, .kind = .{ .unary = .{ .op = op0, .child = ch } } };
                    return node;
                }
            },
            .bitcast => {
                const src_ty = f.ty(f.a(vals[0]));
                var same_src = !src_ty.isVector() and src_ty != .i1 and src_ty != .ptr;
                if (same_src) {
                    for (vals[1..]) |v| {
                        if (f.ty(f.a(v)) != src_ty) {
                            same_src = false;
                            break;
                        }
                    }
                }
                if (same_src and target.keeps(Type.vector(src_ty, n))) {
                    var c_vals: [max_lanes]Value = undefined;
                    for (vals, 0..) |v, k| c_vals[k] = f.a(v);
                    if (try buildTree(a, f, target, mem, slot_copies, home, blk, emit_at, c_vals[0..n], depth + 1, loads_out, score)) |ch| {
                        score.* += 1;
                        const node = try a.create(TreeNode);
                        node.* = .{ .ty = vt, .kind = .{ .unary = .{ .op = .bitcast, .child = ch } } };
                        return node;
                    }
                }
            },
            else => {},
        }
    }

    const built = try buildLaneSources(a, f, target, mem, slot_copies, home, blk, emit_at, vals, loads_out, score);
    if (depth == 0 and !built.any_dot) return null;
    const node = try a.create(TreeNode);
    node.* = .{ .ty = vt, .kind = .{ .build = built.sources } };
    return node;
}

fn containsVal(slice: []const Value, v: Value) bool {
    for (slice) |x| if (x == v) return true;
    return false;
}

fn verifyDependencies(
    f: *const Function,
    mem: MemInfo,
    stores: []const Value,
    loads: []const Value,
) bool {
    var min_store: Value = stores[0];
    var max_store: Value = stores[0];
    for (stores[1..]) |st| {
        if (st < min_store) min_store = st;
        if (st > max_store) max_store = st;
    }
    var min_pos: Value = min_store;
    for (loads) |ld| {
        if (ld >= max_store) return false;
        if (ld < min_pos) min_pos = ld;
    }

    for (loads) |ld| {
        const la = mem.addrs[f.a(ld)];
        const lbytes = f.memoryType(ld).bytes();
        for (stores) |st| {
            if (ld > st) {
                const sa = mem.addrs[f.b(st)];
                const sbytes = f.ty(f.a(st)).bytes();
                if (mem.mayAlias(la, lbytes, sa, sbytes)) return false;
            }
        }
    }

    var idx: Value = min_pos;
    while (idx <= max_store) : (idx += 1) {
        if (containsVal(stores, idx) or containsVal(loads, idx)) continue;
        const o = f.op(idx);
        if (isBarrier(o) or f.isGuarded(idx)) return false;
        if (o == .store) {
            const flags = f.memFlags(idx);
            if (flags.@"volatile" or flags.ordering != .plain) return false;
            const sa = mem.addrs[f.b(idx)];
            const sbytes = f.memoryType(idx).bytes();
            for (loads) |ld| {
                if (idx > ld and mem.mayAlias(sa, sbytes, mem.addrs[f.a(ld)], f.memoryType(ld).bytes())) return false;
            }
            for (stores) |st| {
                if (idx > st and mem.mayAlias(sa, sbytes, mem.addrs[f.b(st)], f.ty(f.a(st)).bytes())) return false;
            }
        } else if (o == .load) {
            const flags = f.memFlags(idx);
            if (flags.@"volatile" or flags.ordering != .plain) return false;
            if (idx > min_store) {
                const la = mem.addrs[f.a(idx)];
                const lbytes = f.memoryType(idx).bytes();
                for (stores) |st| {
                    if (idx > st and mem.mayAlias(la, lbytes, mem.addrs[f.b(st)], f.ty(f.a(st)).bytes())) return false;
                }
            }
        }
    }
    return true;
}

fn isZeroI64(f: *const Function, v: Value) bool {
    return f.op(v) == .iconst and f.ty(v) == .i64 and f.iconstValue(v) == 0;
}

fn sameI64Value(f: *const Function, a: Value, b: Value) bool {
    return a == b or (f.op(a) == .iconst and f.op(b) == .iconst and f.ty(a) == .i64 and f.ty(b) == .i64 and f.iconstValue(a) == f.iconstValue(b));
}

fn pickCopyVecType(target: *const legal.Target, total_bytes: u32) ?Type {
    if (total_bytes == 32) {
        const t = Type.vector(.i32, 8);
        if (target.keeps(t) and target.nativeAt(.load, t) and target.nativeAt(.store, t)) return t;
    }
    if (total_bytes == 16) {
        const t = Type.vector(.i32, 4);
        if (target.keeps(t) and target.nativeAt(.load, t) and target.nativeAt(.store, t)) return t;
    }
    return null;
}

fn planBlock(
    a: Allocator,
    f: *const Function,
    target: *const legal.Target,
    mem: MemInfo,
    slot_copies: []const SlotCopy,
    home: []const BlockId,
    blk: BlockId,
    packs_out: *std.ArrayList(Pack),
) Allocator.Error!void {
    const bb = f.blocks[blk];
    if (bb.count - bb.params < 3) return;

    var store_list: std.ArrayList(Value) = .empty;
    for (bb.first + bb.params..bb.terminator()) |n| {
        const v: Value = @intCast(n);
        if (isPlainScalarStore(f, v) and mem.addrs[f.b(v)].known) {
            try store_list.append(a, v);
        }
    }
    if (store_list.items.len < 2 or store_list.items.len > 256) return;

    const used = try a.alloc(bool, store_list.items.len);
    @memset(used, false);

    for (0..store_list.items.len) |si| {
        if (used[si]) continue;
        const st0 = store_list.items[si];
        const elem_ty = f.ty(f.a(st0));
        const eb: u32 = elem_ty.bytes();
        const a0 = mem.addrs[f.b(st0)];

        for ([_]u8{ 16, 8, 4, 2 }) |want| {
            const total_bytes: u32 = @as(u32, want) * eb;
            if (total_bytes != 16 and total_bytes != 32) continue;

            var matched: [max_lanes]Value = undefined;
            var matched_idx: [max_lanes]usize = undefined;
            matched[0] = st0;
            matched_idx[0] = si;
            var found: u8 = 1;
            if (want == 2) {
                const target_off = @as(i128, a0.off) + @as(i128, eb);
                for (0..store_list.items.len) |scan| {
                    if (scan == si or used[scan]) continue;
                    const cand = store_list.items[scan];
                    if (f.ty(f.a(cand)) != elem_ty) continue;
                    const ac = mem.addrs[f.b(cand)];
                    if (!sameAddrBase(a0, ac)) continue;
                    if (@as(i128, ac.off) == target_off) {
                        matched[1] = cand;
                        matched_idx[1] = scan;
                        found = 2;
                        break;
                    }
                }
            } else {
                var scan = si + 1;
                while (scan < store_list.items.len and found < want) : (scan += 1) {
                    if (used[scan]) continue;
                    const cand = store_list.items[scan];
                    if (f.ty(f.a(cand)) != elem_ty) continue;
                    const ac = mem.addrs[f.b(cand)];
                    if (!sameAddrBase(a0, ac)) continue;
                    if (@as(i128, ac.off) == @as(i128, a0.off) + @as(i128, found) * @as(i128, eb)) {
                        matched[found] = cand;
                        matched_idx[found] = scan;
                        found += 1;
                    }
                }
            }
            if (found != want) continue;

            var emit_at = matched[0];
            for (matched[1..want]) |st| {
                if (st > emit_at) emit_at = st;
            }

            var is_copy = true;
            var copy_loads: [max_lanes]Value = undefined;
            const src0_val = f.a(matched[0]);
            if (home[src0_val] != blk or !isPlainScalarLoad(f, src0_val) or f.ty(src0_val) != elem_ty) {
                is_copy = false;
            } else {
                const s0_addr = mem.addrs[f.a(src0_val)];
                if (!s0_addr.known) {
                    is_copy = false;
                } else {
                    copy_loads[0] = src0_val;
                    for (1..want) |k| {
                        const lv = f.a(matched[k]);
                        if (home[lv] != blk or !isPlainScalarLoad(f, lv) or f.ty(lv) != elem_ty) {
                            is_copy = false;
                            break;
                        }
                        const lk = mem.addrs[f.a(lv)];
                        if (!sameAddrBase(s0_addr, lk) or @as(i128, lk.off) != @as(i128, s0_addr.off) + @as(i128, @intCast(k)) * @as(i128, eb)) {
                            is_copy = false;
                            break;
                        }
                        copy_loads[k] = lv;
                    }
                }
            }

            if (is_copy) {
                if (pickCopyVecType(target, total_bytes)) |cvt| {
                    if (verifyDependencies(f, mem, matched[0..want], copy_loads[0..want])) {
                        for (0..want) |k| used[matched_idx[k]] = true;
                        const ld_slice = try a.dupe(Value, copy_loads[0..want]);
                        const st_slice = try a.dupe(Value, matched[0..want]);
                        const node = try a.create(TreeNode);
                        node.* = .{
                            .ty = cvt,
                            .kind = .{ .load_contig = .{
                                .base_ptr = f.a(copy_loads[0]),
                                .loads = ld_slice,
                                .elem_ty = elem_ty,
                            } },
                        };
                        try packs_out.append(a, .{
                            .is_copy = true,
                            .emit_at = emit_at,
                            .lanes = want,
                            .vec_ty = cvt,
                            .dst_ptr = f.b(matched[0]),
                            .dst_align = f.memFlags(matched[0]).align_log2,
                            .stores = st_slice,
                            .loads = ld_slice,
                            .root = node,
                        });
                        break;
                    }
                }
            }

            if (want == 2) {
                if (elem_ty != .i64) continue;
                const vt = Type.vector(.i64, 2);
                if (!target.keeps(vt) or !target.nativeAt(.store, vt) or !target.nativeAt(.splat, vt)) continue;
                const v0 = f.a(matched[0]);
                const v1 = f.a(matched[1]);
                const pair_node: ?*TreeNode = if (sameI64Value(f, v0, v1)) blk_p: {
                    const node = try a.create(TreeNode);
                    node.* = .{ .ty = vt, .kind = .{ .splat = v0 } };
                    break :blk_p node;
                } else if (isZeroI64(f, v1) and target.nativeAt(.insert, vt)) blk_p: {
                    const node = try a.create(TreeNode);
                    node.* = .{ .ty = vt, .kind = .{ .zero_hi_pair = .{ .lo = v0, .zero = v1 } } };
                    break :blk_p node;
                } else null;
                if (pair_node) |root| {
                    if (verifyDependencies(f, mem, matched[0..2], &.{})) {
                        used[matched_idx[0]] = true;
                        used[matched_idx[1]] = true;
                        try packs_out.append(a, .{
                            .is_copy = false,
                            .emit_at = emit_at,
                            .lanes = 2,
                            .vec_ty = vt,
                            .dst_ptr = f.b(matched[0]),
                            .dst_align = f.memFlags(matched[0]).align_log2,
                            .stores = try a.dupe(Value, matched[0..2]),
                            .loads = &.{},
                            .root = root,
                        });
                        break;
                    }
                }
                continue;
            }

            if (want > 8) continue;
            const vt = Type.vector(elem_ty, want);
            if (!target.keeps(vt) or !target.nativeAt(.store, vt)) continue;

            var vals: [max_lanes]Value = undefined;
            for (0..want) |k| vals[k] = f.a(matched[k]);
            var loads: std.ArrayList(Value) = .empty;
            var score: u32 = 0;
            const root = try buildTree(a, f, target, mem, slot_copies, home, blk, emit_at, vals[0..want], 0, &loads, &score) orelse continue;
            if (score < 2) continue;
            if (!verifyDependencies(f, mem, matched[0..want], loads.items)) continue;

            for (0..want) |k| used[matched_idx[k]] = true;
            try packs_out.append(a, .{
                .is_copy = false,
                .emit_at = emit_at,
                .lanes = want,
                .vec_ty = vt,
                .dst_ptr = f.b(matched[0]),
                .dst_align = f.memFlags(matched[0]).align_log2,
                .stores = try a.dupe(Value, matched[0..want]),
                .loads = loads.items,
                .root = root,
            });
            break;
        }
    }
}

fn pinTree(node: *const TreeNode, pinned: []bool) void {
    switch (node.kind) {
        .load_contig => |lc| pinned[lc.base_ptr] = true,
        .bf16_stride4 => |bf| {
            pinned[bf.base_ptr] = true;
            if (bf.dyn != none) pinned[bf.dyn] = true;
        },
        .splat => |v| pinned[v] = true,
        .zero_hi_pair => |zp| {
            pinned[zp.lo] = true;
            pinned[zp.zero] = true;
        },
        .existing_vec => |v| pinned[v] = true,
        .build => |vs| for (vs) |ls| switch (ls) {
            .scalar => |v| pinned[v] = true,
            .dot => |dn| {
                pinned[dn.a_base] = true;
                pinned[dn.b_base] = true;
                if (dn.init != none) pinned[dn.init] = true;
                if (dn.outer_add != none) pinned[dn.outer_add] = true;
            },
        },
        .unary => |u| pinTree(u.child, pinned),
        .binary => |bi| {
            pinTree(bi.lhs, pinned);
            pinTree(bi.rhs, pinned);
        },
        .fma => |fm| {
            pinTree(fm.a, pinned);
            pinTree(fm.b, pinned);
            pinTree(fm.c, pinned);
        },
    }
}

fn emitPtrOff(b: *Builder, base: Value, off: i64) Error!Value {
    if (off == 0) return base;
    return b.ptrAdd(base, try b.iconst(.i64, off));
}

fn emitDot(b: *Builder, target: *const legal.Target, map: []const Value, dn: DotNode) Error!Value {
    const ptr_a = try emitPtrOff(b, map[dn.a_base], dn.a_off);
    const ptr_b = try emitPtrOff(b, map[dn.b_base], dn.b_off);
    switch (dn.kind) {
        .i8_to_i32 => {
            const i32x4 = Type.vector(.i32, 4);
            const i8x4 = Type.vector(.i8, 4);
            const i32x8 = Type.vector(.i32, 8);
            const i8x8 = Type.vector(.i8, 8);
            const sum = if (dn.lanes == 8 and target.acceptsWideningLoad(i32x8, i8x8, true) and target.nativeAt(.mul, i32x8)) blk: {
                const va = try b.loadNarrow(i32x8, i8x8, ptr_a, .{ .sign = true });
                const vb = try b.loadNarrow(i32x8, i8x8, ptr_b, .{ .sign = true });
                break :blk try b.reduce(.add, try b.binary(.mul, va, vb));
            } else if (dn.lanes == 8) blk: {
                const va0 = try b.loadNarrow(i32x4, i8x4, ptr_a, .{ .sign = true });
                const vb0 = try b.loadNarrow(i32x4, i8x4, ptr_b, .{ .sign = true });
                const p0 = try b.binary(.mul, va0, vb0);
                const va1 = try b.loadNarrow(i32x4, i8x4, try emitPtrOff(b, ptr_a, 4), .{ .sign = true });
                const vb1 = try b.loadNarrow(i32x4, i8x4, try emitPtrOff(b, ptr_b, 4), .{ .sign = true });
                const p1 = try b.binary(.mul, va1, vb1);
                break :blk try b.reduce(.add, try b.binary(.add, p0, p1));
            } else blk: {
                const va = try b.loadNarrow(i32x4, i8x4, ptr_a, .{ .sign = true });
                const vb = try b.loadNarrow(i32x4, i8x4, ptr_b, .{ .sign = true });
                break :blk try b.reduce(.add, try b.binary(.mul, va, vb));
            };
            const with_init = if (dn.init == none) sum else try b.binary(.add, map[dn.init], sum);
            return if (dn.outer_add == none) with_init else b.binary(.add, map[dn.outer_add], with_init);
        },
        .bf16_to_f32 => {
            const i32x4 = Type.vector(.i32, 4);
            const i16x4 = Type.vector(.i16, 4);
            const f32x4 = Type.vector(.f32, 4);
            const va_raw = try b.loadNarrow(i32x4, i16x4, ptr_a, .{});
            const vb_raw = try b.loadNarrow(i32x4, i16x4, ptr_b, .{});
            const use_shl = target.nativeAt(.shl, i32x4);
            const va_sh = if (use_shl)
                try b.binary(.shl, va_raw, try b.splat(i32x4, try b.iconst(.i32, 16)))
            else
                try b.binary(.mul, va_raw, try b.splat(i32x4, try b.iconst(.i32, 65536)));
            const vb_sh = if (use_shl)
                try b.binary(.shl, vb_raw, try b.splat(i32x4, try b.iconst(.i32, 16)))
            else
                try b.binary(.mul, vb_raw, try b.splat(i32x4, try b.iconst(.i32, 65536)));
            const prod = try b.binary(.fmul, try b.convert(.bitcast, f32x4, va_sh), try b.convert(.bitcast, f32x4, vb_sh));
            var acc = if (dn.init != none)
                try b.binary(.fadd, map[dn.init], try b.extract(prod, 0))
            else
                try b.extract(prod, 0);
            for (1..4) |k| {
                acc = try b.binary(.fadd, acc, try b.extract(prod, @intCast(k)));
            }
            return if (dn.outer_add == none) acc else b.binary(.fadd, map[dn.outer_add], acc);
        },
    }
}

fn emitTree(b: *Builder, target: *const legal.Target, f: *const Function, map: []const Value, node: *const TreeNode) Error!Value {
    switch (node.kind) {
        .load_contig => |lc| {
            const addr = map[lc.base_ptr];
            return b.load(node.ty, addr, .{ .align_log2 = 0 });
        },
        .bf16_stride4 => |bf| {
            const it = Type.vector(.i32, node.ty.lanes());
            const base = map[bf.base_ptr];
            const p0 = if (bf.base_off == 0) base else try b.ptrAdd(base, try b.iconst(.i64, bf.base_off));
            const ptr = if (bf.dyn == none) p0 else try b.ptrAdd(p0, map[bf.dyn]);
            const raw = try b.load(it, ptr, .{ .align_log2 = 0 });
            const shifted = if (bf.parity == 0)
                try b.binary(.shl, raw, try b.splat(it, try b.iconst(.i32, 16)))
            else
                try b.binary(.@"and", raw, try b.splat(it, try b.iconstBits(.i32, 0xffff0000)));
            return b.convert(.bitcast, node.ty, shifted);
        },
        .splat => |v| return b.splat(node.ty, map[v]),
        .zero_hi_pair => |zp| return b.insert(try b.splat(node.ty, map[zp.zero]), map[zp.lo], 0),
        .existing_vec => |v| return map[v],
        .build => |vs| {
            const lane0 = switch (vs[0]) {
                .scalar => |v| map[v],
                .dot => |dn| try emitDot(b, target, map, dn),
            };
            var vec = try b.splat(node.ty, lane0);
            for (vs[1..], 1..) |ls, k| {
                const lv = switch (ls) {
                    .scalar => |v| blk: {
                        if (vs[0] == .scalar and v == vs[0].scalar) continue;
                        break :blk map[v];
                    },
                    .dot => |dn| try emitDot(b, target, map, dn),
                };
                vec = try b.insert(vec, lv, @intCast(k));
            }
            return vec;
        },
        .unary => |u| {
            const child = try emitTree(b, target, f, map, u.child);
            if (u.op == .bitcast) return b.convert(.bitcast, node.ty, child);
            return b.unary(u.op, child);
        },
        .binary => |bi| {
            const lhs = try emitTree(b, target, f, map, bi.lhs);
            const rhs = try emitTree(b, target, f, map, bi.rhs);
            return b.binary(bi.op, lhs, rhs);
        },
        .fma => |fm| {
            const va = try emitTree(b, target, f, map, fm.a);
            const vb = try emitTree(b, target, f, map, fm.b);
            const vc = try emitTree(b, target, f, map, fm.c);
            return b.fma(va, vb, vc);
        },
    }
}

pub fn run(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, target: *const legal.Target, report: *Report) Error!?Function {
    const escaped = try computeEscapedSlots(a, f, tree);
    const addrs = try computeAddrs(a, f, tree);
    const mem: MemInfo = .{ .slot_escaped = escaped, .addrs = addrs };

    const home = try a.alloc(BlockId, f.instCount());
    @memset(home, none);
    for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));
    const slot_copies = try computeSlotCopies(a, f, mem, home, tree);

    var packs: std.ArrayList(Pack) = .empty;
    for (tree.order) |blk| {
        try planBlock(a, f, target, mem, slot_copies, home, blk, &packs);
    }
    if (packs.items.len == 0) return null;

    const insts = f.instCount();
    const dead = try a.alloc(bool, insts);
    @memset(dead, false);
    const is_packed_load = try a.alloc(bool, insts);
    @memset(is_packed_load, false);
    const pinned = try a.alloc(bool, insts);
    @memset(pinned, false);
    const emit_pack = try a.alloc(u32, insts);
    @memset(emit_pack, none);

    for (packs.items, 0..) |p, pi| {
        for (p.stores) |st| dead[st] = true;
        for (p.loads) |ld| is_packed_load[ld] = true;
        pinned[p.dst_ptr] = true;
        pinTree(p.root, pinned);
        emit_pack[p.emit_at] = @intCast(pi);
        if (p.is_copy) report.copies += 1 else report.trees += 1;
    }

    const uses = try a.alloc(u32, insts);
    @memset(uses, 0);
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.end()) |n| {
            const i: Value = @intCast(n);
            if (dead[i]) continue;
            var it = f.uses(i);
            while (it.next()) |u| uses[u] += 1;
        }
    }
    var bi: usize = tree.order.len;
    while (bi > 0) {
        bi -= 1;
        const bb = f.blocks[tree.order[bi]];
        var n = bb.terminator();
        while (n > bb.first + bb.params) {
            n -= 1;
            const i: Value = @intCast(n);
            if (dead[i] or pinned[i] or uses[i] != 0) continue;
            const o = f.op(i);
            const droppable = is_packed_load[i] or (o.isCore() and o != .proj and o.effect() == .pure and !f.isGuarded(i));
            if (!droppable) continue;
            dead[i] = true;
            var it = f.uses(i);
            while (it.next()) |u| uses[u] -= 1;
        }
    }

    b.begin(m, f.sig);
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
    const fresh = try a.alloc(BlockId, f.blockCount());
    @memset(fresh, none);
    for (tree.order) |blk| fresh[blk] = try b.block();

    const map = try a.alloc(Value, insts);
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;

    for (tree.order) |blk| {
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| map[n] = try b.param(f.ty(@intCast(n)));
        for (old.first + old.params..old.terminator()) |n| {
            const i: Value = @intCast(n);
            if (emit_pack[i] != none) {
                const p = packs.items[emit_pack[i]];
                b.at(f.loc(i));
                const vec_val = try emitTree(b, target, f, map, p.root);
                try b.store(vec_val, map[p.dst_ptr], .{ .align_log2 = 0 });
                b.at(0);
                continue;
            }
            if (dead[i]) continue;
            map[i] = try simplify.copyMapped(a, b, f, i, map, &scratch);
        }
        const term = old.terminator();
        dests.clearRetainingCapacity();
        for (0..f.succCount(term)) |k| try dests.append(a, fresh[f.succ(term, @intCast(k)).block]);
        try simplify.emitTerminator(a, b, f, term, map, dests.items, &scratch);
    }
    for (f.facts) |stated| {
        if (map[stated.value] != none) try b.fact(map[stated.value], stated.fact);
    }
    return try b.finish();
}

pub fn function(gpa: Allocator, a: Allocator, m: *const Module, f: *Function, target: *const legal.Target, report: ?*Report) Error!bool {
    var b = Builder.init(a);
    const tree = try dom.Tree.init(a, f);
    var one: Report = .{};
    const next = try run(a, m, &b, f, &tree, target, &one) orelse return false;
    var settled = next;
    try f.assign(gpa, &settled);
    if (report) |r| r.add(one);
    return true;
}

pub fn module(gpa: Allocator, m: *Module, target: *const legal.Target, report: ?*Report) Error!void {
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    for (m.symbols.items) |s| {
        if (s.kind != .function or s.def == none) continue;
        _ = scratch.clearRetainingCapacityLimit(4 << 20);
        _ = try function(gpa, scratch.allocator(), m, &m.bodies.items[s.def], target, report);
    }
}
