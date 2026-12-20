const std = @import("std");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const legal = @import("legal.zig");
const fact_mod = @import("fact/root.zig");
const discipline_primitives = @import("discipline/primitives.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Op = op_mod.Op;
const MemFlags = op_mod.MemFlags;
const Ordering = op_mod.Ordering;
const Rmw = op_mod.Rmw;
const Module = module_mod.Module;
const SigId = module_mod.SigId;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const Builder = builder_mod.Builder;
const Target = legal.Target;
const none = function_mod.none;

pub const Reason = enum { runtime_symbol };

pub const Refusal = struct {
    reason: Reason,
    name: []const u8,
};

pub const Error = builder_mod.Error || error{ DuplicateSymbol, DuplicateConvention, DuplicateIntrinsic, NotAFunction, AlreadyDefined, RuntimeSymbol, RuntimeSymbolDeferred };

const Runtime = enum {
    memcpy,
    memmove,
    memset,
    fma,
    fmaf,

    fn params(r: Runtime) []const Type {
        return switch (r) {
            .memcpy, .memmove => &.{ .ptr, .ptr, .i64 },
            .memset => &.{ .ptr, .i32, .i64 },
            .fma => &.{ .f64, .f64, .f64 },
            .fmaf => &.{ .f32, .f32, .f32 },
        };
    }

    fn span(r: Runtime, k: usize) u16 {
        return switch (r) {
            .memcpy, .memmove => if (k < 2) 2 else module_mod.no_span,
            .memset => if (k == 0) 2 else module_mod.no_span,
            else => module_mod.no_span,
        };
    }

    fn result(r: Runtime) Type {
        return switch (r) {
            .memcpy, .memmove, .memset => .ptr,
            .fma => .f64,
            .fmaf => .f32,
        };
    }
};

fn vectorial(f: *const Function, i: Value) bool {
    return f.ty(i).isVector() or f.op(i) == .extract or f.op(i) == .reduce or f.op(i) == .bitmask or (f.op(i) == .store and f.ty(f.a(i)).isVector());
}

fn bitmaskWord(vt: Type) Type {
    return if (vt.lanes() > 32) .i64 else .i32;
}

fn laneBits(n: u8) u64 {
    return if (n >= 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(n)) - 1;
}

pub fn rep(t: Type) Type {
    return switch (t) {
        .i8, .i16 => .i32,
        else => t,
    };
}

pub fn unsignedToFloat(b: *Builder, target: *const Target, to: Type, x: Value) builder_mod.Error!Value {
    const w = b.typeOf(x).?;
    if (target.nativeAt(.uitofp, w)) return b.convert(.uitofp, to, x);
    const negative = try b.icmp(.slt, x, try b.iconst(w, 0));
    const one = try b.iconst(w, 1);
    const half = try b.binary(.@"or", try b.binary(.lshr, x, one), try b.binary(.@"and", x, one));
    const f = try b.convert(.sitofp, to, half);
    return b.select(negative, try b.binary(.fadd, f, f), try b.convert(.sitofp, to, x));
}

pub const Legalizer = struct {
    gpa: Allocator,
    target: *const Target,
    m: *const Module,
    out: *Module,
    b: Builder,
    sigs: std.ArrayList(SigId) = .empty,
    runtime: [@typeInfo(Runtime).@"enum".field_names.len]SymbolId = @splat(none),
    refused: ?Refusal = null,
    defer_runtime: bool = false,
    map: std.ArrayList(Value) = .empty,
    blocks: std.ArrayList(BlockId) = .empty,
    order: std.ArrayList(BlockId) = .empty,
    stack: std.ArrayList(BlockId) = .empty,
    seen: std.ArrayList(bool) = .empty,
    args: std.ArrayList(Value) = .empty,
    traps: [4]BlockId = @splat(none),
    promised: bool = false,
    f: *const Function = undefined,
    whole: *const Function = undefined,
    view: Function = undefined,
    view_types: std.ArrayList(Type) = .empty,
    lane_of: std.ArrayList(u32) = .empty,
    lanes: std.ArrayList(Value) = .empty,
    kept: std.ArrayList(bool) = .empty,
    mask_types: std.ArrayList(Type) = .empty,
    wants: std.ArrayList(u2) = .empty,
    pending: std.ArrayList(Value) = .empty,
    joins: std.ArrayList(u32) = .empty,
    zeroed: std.ArrayList(bool) = .empty,
    narrow_clean: std.ArrayList(bool) = .empty,
    clean_bits: std.ArrayList(u8) = .empty,
    zeroes_block: BlockId = none,
    zeroes: std.ArrayList([3]Value) = .empty,
    flipped: std.AutoHashMapUnmanaged(Value, Value) = .empty,
    bases: std.AutoHashMapUnmanaged(Value, Value) = .empty,
    erased: std.ArrayList(bool) = .empty,

    pub fn init(gpa: Allocator, target: *const Target, m: *const Module, out: *Module) Legalizer {
        return .{ .gpa = gpa, .target = target, .m = m, .out = out, .b = Builder.init(gpa) };
    }

    pub fn deinit(self: *Legalizer) void {
        self.b.deinit();
        self.sigs.deinit(self.gpa);
        self.map.deinit(self.gpa);
        self.blocks.deinit(self.gpa);
        self.order.deinit(self.gpa);
        self.stack.deinit(self.gpa);
        self.seen.deinit(self.gpa);
        self.args.deinit(self.gpa);
        self.view_types.deinit(self.gpa);
        self.lane_of.deinit(self.gpa);
        self.lanes.deinit(self.gpa);
        self.kept.deinit(self.gpa);
        self.mask_types.deinit(self.gpa);
        self.wants.deinit(self.gpa);
        self.pending.deinit(self.gpa);
        self.joins.deinit(self.gpa);
        self.zeroed.deinit(self.gpa);
        self.narrow_clean.deinit(self.gpa);
        self.clean_bits.deinit(self.gpa);
        self.zeroes.deinit(self.gpa);
        self.flipped.deinit(self.gpa);
        self.bases.deinit(self.gpa);
        self.erased.deinit(self.gpa);
    }

    fn fork(self: *const Legalizer, gpa: Allocator) Allocator.Error!Legalizer {
        var w = Legalizer.init(gpa, self.target, self.m, self.out);
        errdefer w.deinit();
        try w.sigs.appendSlice(gpa, self.sigs.items);
        w.runtime = self.runtime;
        w.defer_runtime = true;
        return w;
    }

    fn legalizeSig(self: *Legalizer, s: module_mod.Signature) Error!SigId {
        var needs_split = false;
        for (s.params) |p| {
            if (p.ty.isVector() and !self.target.keeps(p.ty)) {
                needs_split = true;
                break;
            }
        }
        if (!needs_split) for (s.results) |r| {
            if (r.ty.isVector() and !self.target.keeps(r.ty)) {
                needs_split = true;
                break;
            }
        };
        if (!needs_split) return self.out.signature(s);
        var params: std.ArrayList(module_mod.Param) = .empty;
        defer params.deinit(self.gpa);
        var results: std.ArrayList(module_mod.Param) = .empty;
        defer results.deinit(self.gpa);
        var param_map = try self.gpa.alloc(u16, s.params.len);
        defer self.gpa.free(param_map);
        var new_fixed: u16 = module_mod.all_fixed;
        const old_fixed = s.fixedCount();
        for (s.params, 0..) |p, k| {
            if (s.variadic() and k == old_fixed) new_fixed = @intCast(params.items.len);
            param_map[k] = @intCast(params.items.len);
            if (p.ty.isVector() and !self.target.keeps(p.ty)) {
                try params.appendNTimes(self.gpa, .scalar(p.ty.element()), p.ty.lanes());
            } else {
                try params.append(self.gpa, p);
            }
        }
        if (s.variadic() and old_fixed == s.params.len) new_fixed = @intCast(params.items.len);
        for (params.items) |*p| {
            if (p.span != module_mod.no_span) p.span = param_map[p.span];
        }
        for (s.results) |r| {
            if (r.ty.isVector() and !self.target.keeps(r.ty)) {
                try results.appendNTimes(self.gpa, .scalar(r.ty.element()), r.ty.lanes());
            } else {
                try results.append(self.gpa, r);
            }
        }
        return self.out.signature(.{
            .params = params.items,
            .results = results.items,
            .conv = s.conv,
            .fixed = new_fixed,
        });
    }

    fn declare(self: *Legalizer) Error!void {
        const m = self.m;
        const out = self.out;
        for (m.conventions.items[module_mod.builtin_conventions.len..]) |c| _ = try out.convention(c.name);
        for (m.layouts.items) |l| _ = try out.layout(l.size, l.align_log2, l.fields);
        for (m.intrinsics.items) |d| _ = try out.intrinsic(d);
        try out.adoptDebug(m);
        for (m.signatures.items) |s| try self.sigs.append(self.gpa, try self.legalizeSig(s));
        for (m.symbols.items) |s| {
            _ = switch (s.kind) {
                .function => kept: {
                    const id = try out.function(s.name, self.sigs.items[s.sig], s.linkage);
                    out.alignCode(id, s.code_align_log2);
                    break :kept id;
                },
                .absolute => try out.absolute(s.name, self.sigs.items[s.sig]),
                .data, .tls => if (s.def == none) kept: {
                    const id = try out.importDataExtent(s.name, s.kind, s.extent);
                    out.symbols.items[id].linkage = s.linkage;
                    break :kept id;
                } else try out.dataObject(s.name, s.kind, s.linkage, m.data.items[s.def]),
            };
        }
    }

    fn runtimeSigCompatible(self: *const Legalizer, have_id: SigId, r: Runtime) bool {
        const have = self.out.sig(have_id);
        const expected = r.params();
        if (have.fixed != module_mod.all_fixed) return false;
        if (!std.mem.eql(u8, self.out.conventions.items[have.conv].name, "c")) return false;
        if (have.params.len != expected.len) return false;
        const allows_void = switch (r) {
            .memcpy, .memmove, .memset => true,
            .fma, .fmaf => false,
        };
        if (have.results.len == 0) {
            if (!allows_void) return false;
        } else if (have.results.len == 1) {
            const res = have.results[0];
            if (res.ty != r.result() or res.layout != none or res.extent != 0 or res.span != module_mod.no_span or res.sret) return false;
        } else {
            return false;
        }
        var all_spanned = true;
        var all_unspanned = true;
        for (have.params, expected, 0..) |p, ty, idx| {
            const size32 = idx == 2 and ty == .i64 and self.target.pointer_bits == 32 and p.ty == .i32;
            if ((!size32 and p.ty != ty) or p.layout != none or p.extent != 0 or p.sret) return false;
            if (p.span != r.span(idx)) all_spanned = false;
            if (p.span != module_mod.no_span) all_unspanned = false;
        }
        return all_spanned or all_unspanned;
    }

    fn runtimeSymbol(self: *Legalizer, r: Runtime) Error!SymbolId {
        const k = @backingInt(r);
        if (self.runtime[k] != none) return self.runtime[k];
        if (self.defer_runtime) return error.RuntimeSymbolDeferred;
        const name = @tagName(r);
        if (self.m.find(name)) |id| {
            const s = self.m.symbols.items[id];
            const have = self.out.symbols.items[id].sig;
            if (s.kind != .function or !self.runtimeSigCompatible(have, r)) {
                self.refused = .{ .reason = .runtime_symbol, .name = name };
                return error.RuntimeSymbol;
            }
            self.runtime[k] = id;
            return id;
        }
        var params: [3]module_mod.Param = undefined;
        for (r.params(), 0..) |t, n| params[n] = .{ .ty = t, .span = r.span(n) };
        const results = [_]module_mod.Param{.scalar(r.result())};
        const sig = try self.out.signature(.{ .params = params[0..r.params().len], .results = &results, .conv = module_mod.conv_c });
        const id = try self.out.function(name, sig, .import);
        self.runtime[k] = id;
        return id;
    }

    fn reversePostorder(self: *Legalizer, f: *const Function) Allocator.Error!void {
        const n = f.blockCount();
        self.order.clearRetainingCapacity();
        self.seen.clearRetainingCapacity();
        try self.seen.appendNTimes(self.gpa, false, n);
        self.stack.clearRetainingCapacity();
        var next: std.ArrayList(u32) = .empty;
        defer next.deinit(self.gpa);
        var starts: std.ArrayList(u32) = .empty;
        defer starts.deinit(self.gpa);
        var counts: std.ArrayList(u32) = .empty;
        defer counts.deinit(self.gpa);
        var succ_buf: std.ArrayList(BlockId) = .empty;
        defer succ_buf.deinit(self.gpa);
        const pushBlock = struct {
            fn go(alloc: Allocator, func: *const Function, st: *std.ArrayList(BlockId), nx: *std.ArrayList(u32), ss: *std.ArrayList(u32), cs: *std.ArrayList(u32), sb: *std.ArrayList(BlockId), blk: BlockId) Allocator.Error!void {
                const term = func.terminator(blk);
                const count = func.succCount(term);
                var start: u32 = none;
                if (count > 2) {
                    start = @intCast(sb.items.len);
                    try sb.ensureUnusedCapacity(alloc, count);
                    var sit = func.successors(term);
                    while (sit.next()) |e| sb.appendAssumeCapacity(e.block);
                }
                try st.append(alloc, blk);
                try nx.append(alloc, 0);
                try ss.append(alloc, start);
                try cs.append(alloc, count);
            }
        }.go;
        try pushBlock(self.gpa, f, &self.stack, &next, &starts, &counts, &succ_buf, 0);
        self.seen.items[0] = true;
        while (self.stack.items.len != 0) {
            const last = self.stack.items.len - 1;
            const top = self.stack.items[last];
            const k = &next.items[last];
            const count = counts.items[last];
            const start = starts.items[last];
            if (k.* < count) {
                const idx = count - 1 - k.*;
                const s = if (start != none) succ_buf.items[start + idx] else f.succ(f.terminator(top), idx).block;
                k.* += 1;
                if (!self.seen.items[s]) {
                    self.seen.items[s] = true;
                    try pushBlock(self.gpa, f, &self.stack, &next, &starts, &counts, &succ_buf, s);
                }
                continue;
            }
            if (start != none) succ_buf.shrinkRetainingCapacity(start);
            try self.order.append(self.gpa, top);
            _ = self.stack.pop();
            _ = next.pop();
            _ = starts.pop();
            _ = counts.pop();
        }
        std.mem.reverse(BlockId, self.order.items);
    }

    fn function(self: *Legalizer, symbol: SymbolId, f: *const Function) Error!Function {
        _ = symbol;
        self.f = f;
        self.whole = f;
        const b = &self.b;
        b.begin(self.out, self.sigs.items[f.sig]);
        try self.prepareLanes(f);
        self.joins.clearRetainingCapacity();
        try self.joins.appendNTimes(self.gpa, 0, f.blockCount());
        for (0..f.blockCount()) |k| {
            var it = f.successors(f.terminator(@intCast(k)));
            while (it.next()) |e| self.joins.items[e.block] += 1;
        }
        try self.zeroedParams(f);
        self.zeroes_block = none;
        self.zeroes.clearRetainingCapacity();
        self.flipped.clearRetainingCapacity();
        self.traps = @splat(none);
        try self.reversePostorder(f);
        try self.prepareErased(f);
        self.map.clearRetainingCapacity();
        try self.map.appendNTimes(self.gpa, none, f.instCount());
        self.blocks.clearRetainingCapacity();
        try self.blocks.appendNTimes(self.gpa, none, f.blockCount());
        for (self.order.items) |ob| self.blocks.items[ob] = try b.block();
        self.bases.clearRetainingCapacity();
        for (f.slots) |s| {
            const most = self.target.stack_align_log2;
            if (s.align_log2 <= most) {
                _ = try b.slot(s.size, s.align_log2);
                continue;
            }
            _ = try b.slot(s.size + (@as(u32, 1) << @intCast(s.align_log2)) - 1, most);
        }
        for (self.order.items) |ob| {
            try b.start(self.blocks.items[ob]);
            if (f.blocks[ob].cold) b.markCold(self.blocks.items[ob]);
            const blk = f.blocks[ob];
            var i = blk.first;
            if (ob == 0) {
                const params = self.m.sig(f.sig).params;
                for (params, 0..) |p, k| {
                    if (p.ty.isVector() and !self.target.keeps(p.ty)) {
                        const at: u32 = @intCast(self.lanes.items.len);
                        try self.lanes.ensureUnusedCapacity(self.gpa, p.ty.lanes());
                        for (0..p.ty.lanes()) |_| self.lanes.appendAssumeCapacity(try b.param(p.ty.element()));
                        self.lane_of.items[i + k] = at;
                    } else {
                        self.map.items[i + k] = try b.param(p.ty);
                    }
                }
                for (params, 0..) |p, k| {
                    const pid: Value = i + @as(u32, @intCast(k));
                    if (p.ty.isVector()) {
                        if (!self.target.keeps(p.ty)) {
                            const at = self.lane_of.items[pid];
                            for (self.lanes.items[at..][0..p.ty.lanes()]) |*lane| {
                                lane.* = try self.incoming(lane.*, p.ty.element(), .none);
                            }
                        }
                        try self.reform(pid);
                    } else {
                        self.map.items[pid] = try self.incoming(self.map.items[pid], p.ty, p.ext);
                    }
                }
                i += @intCast(params.len);
            }
            while (i < blk.end()) : (i += 1) {
                if (f.op(i) == .proj) continue;
                if (self.erased.items.len != 0 and self.erased.items[i]) {
                    const o = f.op(i);
                    if (!o.isCore() and discipline_primitives.classifyOp(self.m, o) == .acquire) {
                        self.map.items[i] = try self.outgoing(f.operand(i, 3));
                    }
                    continue;
                }
                if (f.op(i) != .param) try self.flush();
                b.at(f.loc(i));
                const op = f.op(i);
                if (self.view_types.items.len != 0 and vectorial(f, i) and op != .call and op != .call_indirect) {
                    if (self.kept.items[i]) try self.keep(i) else try self.scalarize(i);
                    if (op == .param) try self.pending.append(self.gpa, i) else try self.reform(i);
                    continue;
                }
                try self.instruction(i);
            }
            b.at(0);
        }
        try self.carry();
        for (self.traps, 0..) |tb, code| {
            if (tb == none) continue;
            try b.start(tb);
            b.markCold(tb);
            try b.trap(@intCast(code));
        }
        return b.finish();
    }

    fn resolveAcquire(self: *const Legalizer, f: *const Function, val: Value) Value {
        var cur = val;
        while (true) {
            const o = f.op(cur);
            if (!o.isCore() and discipline_primitives.classifyOp(self.m, o) == .acquire) {
                cur = f.operand(cur, 3);
                continue;
            }
            return cur;
        }
    }

    fn prepareErased(self: *Legalizer, f: *const Function) Allocator.Error!void {
        self.erased.clearRetainingCapacity();
        const n = f.instCount();
        var has_discipline = false;
        for (self.order.items) |ob| {
            const blk = f.blocks[ob];
            for (blk.first..blk.end()) |k| {
                const o = f.op(@intCast(k));
                if (!o.isCore() and discipline_primitives.classifyOp(self.m, o) != null) {
                    has_discipline = true;
                    break;
                }
            }
            if (has_discipline) break;
        }
        if (!has_discipline) return;
        try self.erased.appendNTimes(self.gpa, false, n);
        const uses = try self.gpa.alloc(u32, n);
        defer self.gpa.free(uses);
        @memset(uses, 0);
        for (self.order.items) |ob| {
            const blk = f.blocks[ob];
            for (blk.first..blk.end()) |k| {
                const i: Value = @intCast(k);
                const o = f.op(i);
                if (!o.isCore() and discipline_primitives.classifyOp(self.m, o) != null) {
                    self.erased.items[i] = true;
                    continue;
                }
                for (0..f.operandCount(i)) |a| uses[self.resolveAcquire(f, f.operand(i, @intCast(a)))] += 1;
                if (o.isTerminator()) {
                    for (0..f.succCount(i)) |s| {
                        for (f.succ(i, @intCast(s)).args) |arg| uses[self.resolveAcquire(f, arg)] += 1;
                    }
                }
            }
        }
        var changed = true;
        while (changed) {
            changed = false;
            var bi = self.order.items.len;
            while (bi > 0) {
                bi -= 1;
                const blk = f.blocks[self.order.items[bi]];
                var k = blk.end();
                while (k > blk.first) {
                    k -= 1;
                    const i: Value = @intCast(k);
                    if (self.erased.items[i] or uses[i] != 0) continue;
                    const o = f.op(i);
                    if (o == .param or o == .proj or self.m.opEffect(o) != .pure) continue;
                    self.erased.items[i] = true;
                    changed = true;
                    for (0..f.operandCount(i)) |a| uses[self.resolveAcquire(f, f.operand(i, @intCast(a)))] -= 1;
                }
            }
        }
    }

    fn slotAddr(self: *Legalizer, i: Value) Error!Value {
        const f = self.f;
        const b = &self.b;
        const base = try b.slotAddr(f.a(i));
        const align_log2 = f.slots[f.a(i)].align_log2;
        if (align_log2 <= self.target.stack_align_log2) return base;
        try self.bases.put(self.gpa, i, base);
        const below = try b.binary(.sub, try b.iconst(.i64, 0), try b.convert(.ptr_to_int, .i64, base));
        const gap = try b.binary(.@"and", below, try b.iconst(.i64, (@as(i64, 1) << @intCast(align_log2)) - 1));
        return b.ptrAdd(base, gap);
    }

    fn realized(self: *const Legalizer, x: fact_mod.Fact) ?fact_mod.Fact {
        if (x.kind != .mem or x.object != .slot) return x;
        const align_log2 = self.whole.slots[x.id].align_log2;
        if (align_log2 <= self.target.stack_align_log2) return x;
        const hi = std.math.add(u64, x.hi, (@as(u64, 1) << @intCast(align_log2)) - 1) catch return null;
        return .mem(.slot, x.id, x.lo, hi);
    }

    fn carry(self: *Legalizer) Error!void {
        const f = self.whole;
        const b = &self.b;
        for (f.facts) |s| {
            const t = f.ty(s.value);
            if (rep(t) != t or t.isVector()) continue;
            const image = self.bases.get(s.value) orelse self.map.items[s.value];
            if (image == none or b.typeOf(image) != t) continue;
            try b.fact(image, if (self.bases.contains(s.value)) s.fact else self.realized(s.fact) orelse continue);
        }
        for (f.blocks[1..], 1..) |blk, k| {
            if (self.joins.items[k] == 1) continue;
            for (blk.first..blk.first + blk.params) |p| {
                const image = self.map.items[p];
                if (image == none or !self.zeroed.items[p]) continue;
                try b.fact(image, f.fact(@intCast(p)).?);
            }
        }
        const list = &b.facts;
        std.sort.insertion(fact_mod.Stated, list.items, {}, struct {
            fn less(_: void, x: fact_mod.Stated, y: fact_mod.Stated) bool {
                return x.value < y.value;
            }
        }.less);
        var n: usize = 0;
        for (list.items) |s| {
            if (n != 0 and list.items[n - 1].value == s.value) continue;
            list.items[n] = s;
            n += 1;
        }
        list.shrinkRetainingCapacity(n);
    }

    fn zeroedParams(self: *Legalizer, f: *const Function) Error!void {
        self.zeroed.clearRetainingCapacity();
        try self.zeroed.appendNTimes(self.gpa, false, f.instCount());
        for (0..f.blockCount()) |k| {
            const term = f.terminator(@intCast(k));
            for (0..f.succCount(term)) |n| {
                const e = f.succ(term, @intCast(n));
                for (e.args, 0..) |u, j| {
                    const p = f.blocks[e.block].first + @as(Value, @intCast(j));
                    const t = f.ty(p);
                    if (t != .i8 and t != .i16) continue;
                    self.zeroed.items[p] = if (self.joins.items[e.block] != 1) f.fact(p) != null else narrows(f, term, @intCast(n), u);
                }
            }
        }
        self.narrow_clean.clearRetainingCapacity();
        self.clean_bits.clearRetainingCapacity();
        try self.narrow_clean.appendNTimes(self.gpa, false, f.instCount());
        for (f.blocks, 0..) |blk, bi| {
            for (blk.first..blk.terminator()) |n| {
                const i: Value = @intCast(n);
                const t = f.ty(i);
                if (t != .i8 and t != .i16) continue;
                self.narrow_clean.items[i] = switch (f.op(i)) {
                    .iconst => true,
                    .load => f.b(i) == 0 or (!f.memFlags(i).sign and f.memoryType(i).bits() <= t.bits()),
                    .zext => f.ty(f.a(i)).bits() < t.bits(),
                    .param => bi != 0,
                    .select => true,
                    else => false,
                };
            }
        }
        var changed = true;
        while (changed) {
            changed = false;
            for (0..f.blockCount()) |k| {
                const blk = f.blocks[k];
                for (blk.first + blk.params..blk.terminator()) |n| {
                    const i: Value = @intCast(n);
                    if (f.op(i) == .select and self.narrow_clean.items[i]) {
                        const vs = f.operandList(i);
                        if (!self.narrow_clean.items[vs[1]] or !self.narrow_clean.items[vs[2]]) {
                            self.narrow_clean.items[i] = false;
                            changed = true;
                        }
                    }
                }
                const term = blk.terminator();
                for (0..f.succCount(term)) |s| {
                    const e = f.succ(term, @intCast(s));
                    for (e.args, 0..) |u, j| {
                        const p = f.blocks[e.block].first + @as(Value, @intCast(j));
                        if (!self.narrow_clean.items[p] or self.zeroed.items[p]) continue;
                        if (!self.narrow_clean.items[u]) {
                            self.narrow_clean.items[p] = false;
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    fn markClean(self: *Legalizer, x: Value, bits: u8) Error!void {
        if (x >= self.clean_bits.items.len) {
            try self.clean_bits.appendNTimes(self.gpa, 0, x - self.clean_bits.items.len + 1);
        }
        if (self.clean_bits.items[x] == 0 or bits < self.clean_bits.items[x]) {
            self.clean_bits.items[x] = bits;
        }
    }

    fn narrows(f: *const Function, term: Value, n: u32, u: Value) bool {
        switch (f.op(term)) {
            .cond_br => {
                const c = f.a(term);
                if (f.op(c) != .icmp or (f.a(c) != u and f.b(c) != u)) return false;
                return switch (f.intCond(c)) {
                    .slt, .sle, .sgt, .sge => false,
                    else => true,
                };
            },
            .@"switch" => return n != 0 and f.a(term) == u,
            else => return false,
        }
    }

    fn moved(self: *Legalizer, old: Value, image: Value, off: u64) Error!void {
        if (off == 0) return;
        const s = self.whole.fact(old) orelse return;
        if (s.kind != .mem) return;
        const lo = std.math.add(u64, s.lo, off) catch return;
        const hi = std.math.add(u64, s.hi, off) catch return;
        try self.b.fact(image, self.realized(.mem(s.object, s.id, lo, hi)) orelse return);
    }

    fn v(self: *const Legalizer, old: Value) Value {
        return self.map.items[old];
    }

    fn int(self: *Legalizer, t: Type, value: i128) Error!Value {
        return self.b.iconst(t, value);
    }

    fn bin(self: *Legalizer, o: Op, x: Value, y: Value) Error!Value {
        return self.b.binary(o, x, y);
    }

    fn known(self: *const Legalizer, x: Value) ?u64 {
        if (!self.isConstant(x)) return null;
        return @as(u64, self.b.insts.items(.a)[x]) | (@as(u64, self.b.insts.items(.b)[x]) << 32);
    }

    fn conv(self: *Legalizer, o: Op, to: Type, x: Value) Error!Value {
        if (self.known(x)) |bits| switch (o) {
            .zext => return self.b.iconstBits(to, bits),
            .sext => return self.b.iconstBits(to, extend(bits, self.b.typeOf(x).?.bits()) & to.mask()),
            .trunc => if (legal.has(self.target.values, to)) return self.b.iconstBits(to, bits & to.mask()),
            .bitcast => if (to.isFloat()) return self.b.fconstBits(to, bits),
            else => {},
        };
        return self.b.convert(o, to, x);
    }

    fn extend(bits: u64, n: u32) u64 {
        const s: u6 = @intCast(64 - n);
        return @bitCast(@as(i64, @bitCast(bits << s)) >> s);
    }

    fn zx(self: *Legalizer, x: Value, t: Type) Error!Value {
        if (t.bits() < 32) if (self.known(x)) |bits| return self.b.iconstBits(.i32, bits & t.mask());
        switch (t) {
            .i1 => return self.conv(.zext, .i32, x),
            .i8, .i16 => {
                if (x < self.clean_bits.items.len and self.clean_bits.items[x] != 0 and self.clean_bits.items[x] <= t.bits()) return x;
                if (self.b.insts.items(.op)[x] == .load) {
                    const mem_raw = self.b.insts.items(.b)[x];
                    if (mem_raw != 0) {
                        const flags: MemFlags = @bitCast(self.b.insts.items(.aux)[x]);
                        const mem_ty: Type = @fromBackingInt(@intCast(mem_raw));
                        if (!flags.sign and mem_ty.isInt() and mem_ty.bits() <= t.bits()) return x;
                    }
                }
                if (self.zeroes_block != self.b.current) {
                    self.zeroes_block = self.b.current;
                    self.zeroes.clearRetainingCapacity();
                }
                for (self.zeroes.items) |z| {
                    if (z[0] == x and z[2] == t.bits()) return z[1];
                }
                const r = try self.bin(.@"and", x, try self.int(.i32, @intCast(t.mask())));
                try self.markClean(r, @intCast(t.bits()));
                try self.zeroes.append(self.gpa, .{ x, r, t.bits() });
                return r;
            },
            else => return x,
        }
    }

    fn sx(self: *Legalizer, x: Value, t: Type) Error!Value {
        if (t.bits() < 32) if (self.known(x)) |bits| return self.b.iconstBits(.i32, extend(bits, t.bits()) & Type.i32.mask());
        return switch (t) {
            .i1 => self.bin(.sub, try self.int(.i32, 0), try self.conv(.zext, .i32, x)),
            .i8, .i16 => self.signIn(x, t.bits()),
            else => x,
        };
    }

    fn signIn(self: *Legalizer, x: Value, n: u32) Error!Value {
        const s = try self.int(.i32, 32 - n);
        return self.bin(.ashr, try self.bin(.shl, x, s), s);
    }

    fn loose(self: *Legalizer, x: Value, t: Type) Error!Value {
        return if (t == .i1) self.conv(.zext, .i32, x) else x;
    }

    fn back(self: *Legalizer, r: Value, t: Type) Error!Value {
        return if (t == .i1) self.conv(.trunc, .i1, r) else r;
    }

    fn trapIf(self: *Legalizer, c: Value, code: op_mod.TrapCode) Error!void {
        const index = @backingInt(code);
        if (self.traps[index] == none) self.traps[index] = try self.b.block();
        const cont = try self.b.block();
        try self.b.condBr(c, .{ .block = self.traps[index] }, .{ .block = cont });
        try self.b.start(cont);
    }

    fn instruction(self: *Legalizer, i: Value) Error!void {
        const f = self.f;
        const b = &self.b;
        const o = f.op(i);
        const t = f.ty(i);
        if (!o.isCore()) {
            if (discipline_primitives.classifyOp(self.m, o)) |kind| {
                if (kind == .acquire) self.map.items[i] = try self.outgoing(f.operand(i, 3));
                return;
            }
            const start = self.args.items.len;
            defer self.args.shrinkRetainingCapacity(start);
            for (f.operandList(i)) |u| try self.args.append(self.gpa, try self.outgoing(u));
            self.map.items[i] = try self.incoming(try b.intrinsic(o, self.args.items[start..]), t, .none);
            return;
        }
        switch (o) {
            .param => {
                const res = try b.param(rep(t));
                self.map.items[i] = res;
                if (i < self.narrow_clean.items.len and self.narrow_clean.items[i]) try self.markClean(res, @intCast(t.bits()));
            },
            .br, .cond_br, .@"switch" => try self.branch(i),
            .ret => {
                const start = self.args.items.len;
                defer self.args.shrinkRetainingCapacity(start);
                for (f.operandList(i)) |u| try self.appendOutgoingArg(u);
                try b.ret(self.args.items[start..]);
            },
            .trap => try b.trap(f.a(i)),
            .@"unreachable" => try b.unreachable_(),
            .call, .call_indirect, .tail_call, .tail_call_indirect => try self.call(i),
            .store => try self.store(i),
            .fence => try b.fence(@fromBackingInt(@intCast(@as(u3, @truncate(f.aux(i)))))),
            .prefetch => if (self.target.nativeAt(.prefetch, .none)) try b.prefetch(self.v(f.a(i)), @bitCast(@as(u8, @truncate(f.aux(i))))),
            .mem_copy, .mem_set => try self.memoryOp(i),
            else => {
                const res = try self.compute(i);
                self.map.items[i] = res;
                if (i < self.narrow_clean.items.len and self.narrow_clean.items[i]) try self.markClean(res, @intCast(t.bits()));
            },
        }
    }

    fn prepareLanes(self: *Legalizer, f: *const Function) Error!void {
        self.view_types.clearRetainingCapacity();
        self.lanes.clearRetainingCapacity();
        self.lane_of.clearRetainingCapacity();
        self.kept.clearRetainingCapacity();
        self.mask_types.clearRetainingCapacity();
        self.wants.clearRetainingCapacity();
        self.pending.clearRetainingCapacity();
        const types = f.insts.items(.ty);
        for (types) |t| {
            if (t.isVector()) break;
        } else return;
        try self.view_types.ensureTotalCapacity(self.gpa, types.len);
        for (types) |t| self.view_types.appendAssumeCapacity(t.element());
        self.view = f.*;
        self.view.insts.ptrs[@backingInt(std.MultiArrayList(function_mod.Inst).Field.ty)] = @ptrCast(self.view_types.items.ptr);
        try self.lane_of.appendNTimes(self.gpa, none, types.len);
        try self.kept.appendNTimes(self.gpa, false, types.len);
        try self.mask_types.appendNTimes(self.gpa, .none, types.len);
        try self.wants.appendNTimes(self.gpa, 0, types.len);
        for (0..types.len) |k| {
            const i: Value = @intCast(k);
            const t = f.ty(i);
            if (!legal.isBits(t) or self.target.keeps(t)) continue;
            switch (f.op(i)) {
                .icmp, .fcmp => self.mask_types.items[i] = self.target.maskOf(f.ty(f.a(i))) orelse .none,
                .@"and", .@"or", .xor => {
                    const ma = self.mask_types.items[f.a(i)];
                    const mb = self.mask_types.items[f.b(i)];
                    if (ma != .none and (mb == .none or mb == ma)) {
                        self.mask_types.items[i] = ma;
                    } else if (mb != .none and ma == .none) {
                        self.mask_types.items[i] = mb;
                    }
                },
                .insert => self.mask_types.items[i] = self.mask_types.items[f.a(i)],
                else => {},
            }
        }
        for (0..types.len) |k| {
            const i: Value = @intCast(k);
            const o = f.op(i);
            if (o == .select) {
                const c = f.operandList(i)[0];
                const ct = f.ty(c);
                if (legal.isBits(ct) and !self.target.keeps(ct) and self.mask_types.items[c] == .none) {
                    if (self.target.maskOf(f.ty(i))) |m| self.mask_types.items[c] = m;
                }
            } else if (o == .sext or o == .zext) {
                const c = f.a(i);
                const ct = f.ty(c);
                if (legal.isBits(ct) and !self.target.keeps(ct) and self.mask_types.items[c] == .none and self.target.keeps(f.ty(i))) {
                    self.mask_types.items[c] = f.ty(i);
                }
            }
        }
        for (0..types.len) |k| {
            const i: Value = @intCast(k);
            const t = f.ty(i);
            if (legal.isBits(t) and !self.target.keeps(t) and self.mask_types.items[i] == .none) {
                self.mask_types.items[i] = self.target.mask(t) orelse .none;
            }
        }
        for (0..types.len) |k| {
            const i: Value = @intCast(k);
            if (vectorial(f, i) and f.op(i) != .extract and f.op(i) != .reduce and f.op(i) != .bitmask) self.kept.items[i] = self.keepable(f, i);
        }
        for (0..types.len) |k| {
            const i: Value = @intCast(k);
            const o = f.op(i);
            if (o == .br or o == .cond_br or o == .@"switch") {
                for (0..f.succCount(i)) |s| {
                    const e = f.succ(i, @intCast(s));
                    for (e.args, 0..) |u, n| {
                        const p: Value = @intCast(f.blocks[e.block].first + n);
                        const pt = f.ty(p);
                        if (legal.isBits(pt) and !self.target.keeps(pt) and self.kept.items[p]) {
                            if (self.mask_types.items[u] != self.mask_types.items[p]) self.kept.items[p] = false;
                        }
                    }
                }
            }
        }
        var uses: []u32 = &.{};
        defer self.gpa.free(uses);
        for (0..types.len) |k| {
            const i: Value = @intCast(k);
            if (f.op(i) == .extract) {
                self.kept.items[i] = self.target.held(f.ty(f.a(i))) and self.kept.items[f.a(i)];
            } else if (f.op(i) == .reduce) {
                const src = f.a(i);
                if (self.kept.items[src] and f.ty(src).lanes() == 2 and (f.op(src) == .insert or f.op(src) == .splat)) {
                    if (uses.len == 0) uses = try f.useCounts(self.gpa);
                    var base = src;
                    while (uses[base] == 1 and f.op(base) == .insert) base = f.a(base);
                    if (uses[base] == 1 and f.op(base) == .splat) {
                        self.kept.items[base] = false;
                        var cur = src;
                        while (cur != base) : (cur = f.a(cur)) self.kept.items[cur] = false;
                    }
                }
                self.kept.items[i] = self.kept.items[src] and self.canKeepReduceSrc(src, f.reduceKind(i));
            } else if (f.op(i) == .bitmask) {
                self.kept.items[i] = self.kept.items[f.a(i)] and self.bitmaskAt(f.a(i)) != null;
            }
        }
        for (0..types.len) |k| {
            const i: Value = @intCast(k);
            const o = f.op(i);
            if (o == .br or o == .cond_br or o == .@"switch") {
                for (0..f.succCount(i)) |s| {
                    const e = f.succ(i, @intCast(s));
                    for (e.args, 0..) |u, n| self.want(u, self.kept.items[f.blocks[e.block].first + n]);
                }
            } else if (o == .call or o == .call_indirect or o == .tail_call or o == .tail_call_indirect or o == .ret) {
                const start: usize = @intFromBool(o == .call_indirect or o == .tail_call_indirect);
                for (f.operandList(i)[start..]) |u| {
                    if (f.ty(u).isVector()) self.want(u, self.target.keeps(f.ty(u)));
                }
            } else if (o != .param) {
                for (0..f.operandCount(i)) |n| self.want(f.operand(i, @intCast(n)), self.kept.items[i]);
            }
        }
    }

    fn maskFor(self: *const Legalizer, i: Value) ?Type {
        const t = self.whole.ty(i);
        if (!legal.isBits(t) or self.target.keeps(t)) return null;
        const m = self.mask_types.items[i];
        return if (m != .none) m else self.target.mask(t);
    }

    fn throughOf(self: *const Legalizer, i: Value) Type {
        return self.maskFor(i) orelse self.whole.ty(i);
    }

    fn canVecSelect(self: *const Legalizer, vt: Type) bool {
        const t = self.target;
        if (t.keeps(vt.withElement(.i1))) return t.nativeAt(.select, vt);
        const m = t.maskOf(vt) orelse return false;
        if (!t.nativeAt(.@"and", m) or !t.nativeAt(.@"or", m) or !t.nativeAt(.xor, m)) return false;
        return vt == m or (t.nativeAt(.bitcast, vt) and t.nativeAt(.bitcast, m));
    }

    fn bitmaskAt(self: *const Legalizer, src: Value) ?Type {
        const held = self.throughOf(src);
        return if (self.target.nativeAt(.bitmask, held)) held else null;
    }

    fn canKeepReduceSrc(self: *const Legalizer, src: Value, kind: op_mod.ReduceKind) bool {
        const vt = self.whole.ty(src);
        if (!legal.isBits(vt)) return self.canKeepReduce(vt, kind);
        if (kind != .@"and" and kind != .@"or" and kind != .xor) return false;
        if (self.bitmaskAt(src) != null and (kind != .xor or self.target.nativeAt(.popcnt, bitmaskWord(vt)))) return true;
        if (!self.target.keeps(vt)) {
            const m = self.maskFor(src) orelse return false;
            return self.canKeepReduce(m, kind);
        }
        const m = self.target.mask(vt) orelse return false;
        return self.target.nativeAt(.sext, m) and self.canKeepReduce(m, kind);
    }

    fn canKeepReduce(self: *const Legalizer, vt: Type, kind: op_mod.ReduceKind) bool {
        const target = self.target;
        if (target.nativeAt(.reduce, vt) and legal.holds(target.lane_reduce, kind)) return true;
        if (!target.keeps(vt) or legal.isBits(vt)) return false;
        if (vt.bytes() < 16 or vt.bytes() % 16 != 0 or !std.math.isPowerOfTwo(vt.lanes())) return false;
        const e = vt.element();
        const vec128 = Type.vector(e, 16 / e.bytes());
        if (!target.keeps(vec128) or !target.nativeAt(.shuffle, vec128)) return false;
        if (vt.bytes() > 16 and target.shuffle_two_source) return false;
        if (target.nativeAt(.reduce, vec128) and legal.holds(target.lane_reduce, kind)) {
            return switch (kind) {
                .add => target.nativeAt(if (e.isFloat()) .fadd else .add, vec128),
                .smin, .smax, .umin, .umax => self.canVecSelect(vec128) and target.nativeAt(.icmp, vec128),
                else => false,
            };
        }
        return switch (kind) {
            .add => target.nativeAt(if (e.isFloat()) .fadd else .add, vec128),
            .mul => target.nativeAt(if (e.isFloat()) .fmul else .mul, vec128),
            .@"and" => target.nativeAt(.@"and", vec128),
            .@"or" => target.nativeAt(.@"or", vec128),
            .xor => target.nativeAt(.xor, vec128),
            .smin, .smax, .umin, .umax => self.canVecSelect(vec128) and target.nativeAt(.icmp, vec128),
            .fmin, .fmax => blk: {
                if (target.nativeAt(if (kind == .fmin) .fmin else .fmax, vec128)) break :blk true;
                const it = Type.vector(if (e == .f32) .i32 else .i64, vec128.lanes());
                break :blk self.canVecSelect(vec128) and target.nativeAt(.fcmp, vec128) and target.nativeAt(.fadd, vec128) and target.nativeAt(.bitcast, vec128) and target.nativeAt(.bitcast, it) and target.nativeAt(.@"and", it) and target.nativeAt(.@"or", it);
            },
        };
    }

    fn keepable(self: *const Legalizer, f: *const Function, i: Value) bool {
        const target = self.target;
        const o = f.op(i);
        const t = f.ty(i);
        if (o == .param) return target.held(t);
        if (o == .call or o == .call_indirect or o == .proj) return target.keeps(t);
        if (o == .shuffle) {
            const vs = f.operandList(i);
            const src = f.ty(vs[0]);
            if (legal.isBits(t) or !target.keeps(t) or !target.keeps(src) or !target.nativeAt(.shuffle, t)) return false;
            if (src == t) {
                if (target.shuffle_two_source) return true;
                var has_lhs = false;
                var has_rhs = false;
                const n = src.lanes();
                for (0..n) |k| {
                    if (f.shuffleLane(i, @intCast(k)) < n) has_lhs = true else has_rhs = true;
                }
                if (vs[0] == vs[1] or !(has_lhs and has_rhs)) return true;
                return target.blendsAt(t) or self.canVecSelect(t);
            }
            return !target.shuffle_two_source and legal.isQuarterSlice(f, i) != null;
        }
        if (o == .store and t.isVector()) return target.acceptsTruncatingStore(f.ty(f.a(i)), t);
        if (t.isVector() and !target.held(t)) return false;
        var bits = legal.isBits(t);
        for (0..f.operandCount(i)) |n| {
            const u = f.ty(f.operand(i, @intCast(n)));
            if (u.isVector() and !target.held(u)) return false;
            bits = bits or legal.isBits(u);
        }
        if (!bits) {
            if (o == .load and t.isVector() and f.b(i) != 0) {
                return target.acceptsWideningLoad(t, f.memoryType(i), f.memFlags(i).sign);
            }
            if ((o == .shl or o == .lshr or o == .ashr) and target.uniformShiftOnly(t)) {
                return target.nativeAt(o, t) and self.uniformShift(f, f.b(i), t);
            }
            if (saturating(o) and !target.nativeAt(o, t)) return self.expandsSaturating(t);
            if (minmax(o) and !target.nativeAt(o, t)) return self.expandsMinMax(t);
            return target.nativeAt(o, legal.judged(f, i));
        }
        switch (o) {
            .icmp, .fcmp => {
                if (!target.nativeAt(o, f.ty(f.a(i)))) return false;
                if (target.keeps(t)) return true;
                return self.maskFor(i) != null and self.maskFor(i) == target.maskOf(f.ty(f.a(i)));
            },
            .@"and", .@"or", .xor => {
                if (target.keeps(t)) return target.nativeAt(o, t);
                const m = self.maskFor(i) orelse return false;
                if (self.maskFor(f.a(i)) != m or self.maskFor(f.b(i)) != m) return false;
                return target.nativeAt(o, m);
            },
            .splat => {
                if (target.keeps(t)) return target.nativeAt(o, t);
                const m = self.maskFor(i) orelse return false;
                return target.nativeAt(o, m);
            },
            .insert => {
                if (target.keeps(t)) return target.nativeAt(o, t);
                const m = self.maskFor(i) orelse return false;
                if (self.maskFor(f.a(i)) != m) return false;
                return target.nativeAt(o, m);
            },
            .select => {
                const c = f.operandList(i)[0];
                const ct = f.ty(c);
                if (target.keeps(ct)) return target.nativeAt(.select, t);
                const m = self.maskFor(c) orelse return false;
                const image = self.throughOf(i);
                if (legal.isBits(t)) {
                    if (image != m or self.maskFor(f.operandList(i)[1]) != m or self.maskFor(f.operandList(i)[2]) != m) return false;
                } else {
                    const expected = target.maskOf(t) orelse return false;
                    if (m != expected) return false;
                }
                if (!target.nativeAt(.@"and", m) or !target.nativeAt(.@"or", m) or !target.nativeAt(.xor, m)) return false;
                return image == m or (target.nativeAt(.bitcast, image) and target.nativeAt(.bitcast, m));
            },
            .zext => {
                const ct = f.ty(f.a(i));
                if (target.keeps(ct)) return target.nativeAt(.zext, t);
                const m = self.maskFor(f.a(i)) orelse return false;
                return t == m and target.nativeAt(.@"and", t);
            },
            .sext => {
                const ct = f.ty(f.a(i));
                if (target.keeps(ct)) return target.nativeAt(.sext, t);
                const m = self.maskFor(f.a(i)) orelse return false;
                return t == m;
            },
            else => return false,
        }
    }

    fn saturating(o: Op) bool {
        return switch (o) {
            .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat => true,
            else => false,
        };
    }

    fn minmax(o: Op) bool {
        return switch (o) {
            .smin, .smax, .umin, .umax => true,
            else => false,
        };
    }

    fn expandsMinMax(self: *const Legalizer, t: Type) bool {
        const target = self.target;
        if (!target.keeps(t) or !target.nativeAt(.icmp, t)) return false;
        if (target.keeps(t.withElement(.i1))) return target.nativeAt(.select, t);
        if (target.maskOf(t) != t) return false;
        for ([_]Op{ .@"and", .@"or", .xor, .sext, .splat }) |o| {
            if (!target.nativeAt(o, t)) return false;
        }
        return true;
    }

    fn minmaxLanes(self: *Legalizer, o: Op, t: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        const c: op_mod.IntCond = switch (o) {
            .smin => .slt,
            .smax => .sgt,
            .umin => .ult,
            .umax => .ugt,
            else => unreachable,
        };
        if (self.target.keeps(t.withElement(.i1))) {
            return b.select(try self.laneIcmpNative(c, t, x, y), x, y);
        }
        const mask = try self.laneIcmp(c, t, t, x, y);
        return b.binary(.@"or", try b.binary(.@"and", x, mask), try b.binary(.@"and", y, try self.not(mask)));
    }

    fn expandsSaturating(self: *const Legalizer, t: Type) bool {
        const target = self.target;
        if (!target.keeps(t) or target.maskOf(t) != t) return false;
        for ([_]Op{ .add, .sub, .@"and", .@"or", .xor, .icmp, .sext, .splat }) |o| {
            if (!target.nativeAt(o, t)) return false;
        }
        return true;
    }

    fn saturatingLanes(self: *Legalizer, o: Op, t: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        const e = t.element();
        switch (o) {
            .uadd_sat => {
                const s = try b.binary(.add, x, y);
                return b.binary(.@"or", s, try self.laneIcmp(.ugt, t, t, x, s));
            },
            .usub_sat => return b.binary(.@"and", try b.binary(.sub, x, y), try self.laneIcmp(.uge, t, t, x, y)),
            .sadd_sat, .ssub_sat => {
                const r = try b.binary(if (o == .sadd_sat) .add else .sub, x, y);
                const flips = if (o == .sadd_sat)
                    try b.binary(.@"and", try b.binary(.xor, r, x), try b.binary(.xor, r, y))
                else
                    try b.binary(.@"and", try b.binary(.xor, x, y), try b.binary(.xor, x, r));
                const zero = try b.splat(t, try self.toLane(try b.iconstBits(rep(e), 0), e));
                const over = try self.laneIcmp(.slt, t, t, flips, zero);
                const max = try b.splat(t, try self.toLane(try b.iconstBits(rep(e), e.mask() >> 1), e));
                const limit = try b.binary(.xor, try self.laneIcmp(.slt, t, t, x, zero), max);
                return b.binary(.@"or", try b.binary(.@"and", limit, over), try b.binary(.@"and", r, try self.not(over)));
            },
            else => unreachable,
        }
    }

    fn want(self: *Legalizer, u: Value, whole: bool) void {
        if (!self.whole.ty(u).isVector()) return;
        self.wants.items[u] |= if (whole) 1 else 2;
    }

    fn keep(self: *Legalizer, i: Value) Error!void {
        const f = self.whole;
        const b = &self.b;
        const o = f.op(i);
        const t = f.ty(i);
        const image = self.throughOf(i);
        const native_bits = legal.isBits(t) and self.target.keeps(t);
        switch (o) {
            .param => self.map.items[i] = try b.param(image),
            .splat => self.map.items[i] = if (native_bits)
                try b.splat(t, self.v(f.a(i)))
            else
                try b.splat(image, try self.toLane(try self.laneIn(self.v(f.a(i)), i), image.element())),
            .extract => {
                const src = f.a(i);
                const st = f.ty(src);
                self.map.items[i] = if (legal.isBits(st) and self.target.keeps(st))
                    try b.extract(self.v(src), @intCast(f.aux(i)))
                else
                    try self.laneOut(try self.fromLane(try b.extract(self.v(src), @intCast(f.aux(i)))), src);
            },
            .insert => self.map.items[i] = if (native_bits)
                try b.insert(self.v(f.a(i)), self.v(f.b(i)), @intCast(f.aux(i)))
            else
                try b.insert(self.v(f.a(i)), try self.toLane(try self.laneIn(self.v(f.b(i)), i), image.element()), @intCast(f.aux(i))),
            .shuffle => self.map.items[i] = try self.keepShuffle(i),
            .shl, .lshr, .ashr => {
                const rhs = f.b(i);
                if (self.target.uniformShiftOnly(t) and f.op(rhs) != .splat) {
                    var lanes: [op_mod.max_lanes]u64 = undefined;
                    const ok = self.constLanes(f, rhs, t.element(), lanes[0..t.lanes()]);
                    std.debug.assert(ok);
                    const e = t.element();
                    const count = try b.splat(t, try self.toLane(try b.iconstBits(rep(e), lanes[0] & e.mask()), e));
                    self.map.items[i] = try b.binary(o, self.v(f.a(i)), count);
                } else {
                    self.map.items[i] = try b.binary(o, self.v(f.a(i)), self.v(rhs));
                }
            },
            .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat => self.map.items[i] = if (self.target.nativeAt(o, t))
                try b.binary(o, self.v(f.a(i)), self.v(f.b(i)))
            else
                try self.saturatingLanes(o, t, self.v(f.a(i)), self.v(f.b(i))),
            .smin, .smax, .umin, .umax => self.map.items[i] = if (self.target.nativeAt(o, t))
                try b.binary(o, self.v(f.a(i)), self.v(f.b(i)))
            else
                try self.minmaxLanes(o, t, self.v(f.a(i)), self.v(f.b(i))),
            .reduce => self.map.items[i] = try self.keepReduce(i),
            .bitmask => self.map.items[i] = try self.plainBits(rep(t), self.v(f.a(i)), f.ty(f.a(i)).lanes()),
            .store => try self.store(i),
            .icmp => self.map.items[i] = if (native_bits)
                try self.laneIcmpNative(f.intCond(i), f.ty(f.a(i)), self.v(f.a(i)), self.v(f.b(i)))
            else
                try self.laneIcmp(f.intCond(i), f.ty(f.a(i)), image, self.v(f.a(i)), self.v(f.b(i))),
            .fcmp => self.map.items[i] = if (native_bits)
                try self.laneFcmpNative(f.floatCond(i), self.v(f.a(i)), self.v(f.b(i)))
            else
                try self.laneFcmp(f.floatCond(i), image, self.v(f.a(i)), self.v(f.b(i))),
            .@"and", .@"or", .xor => self.map.items[i] = if (legal.isBits(t)) try b.binary(o, self.v(f.a(i)), self.v(f.b(i))) else try self.compute(i),
            .select => {
                const ct = f.ty(f.operandList(i)[0]);
                self.map.items[i] = if (legal.isBits(ct) and !self.target.keeps(ct)) try self.blend(i) else try self.compute(i);
            },
            .zext, .sext => {
                const ct = f.ty(f.a(i));
                if (!legal.isBits(ct)) {
                    self.map.items[i] = try self.compute(i);
                } else if (self.target.keeps(ct)) {
                    self.map.items[i] = try b.convert(o, t, self.v(f.a(i)));
                } else if (o == .sext) {
                    self.map.items[i] = self.v(f.a(i));
                } else {
                    const e = t.element();
                    self.map.items[i] = try b.binary(.@"and", self.v(f.a(i)), try b.splat(t, try self.toLane(try b.iconstBits(rep(e), 1), e)));
                }
            },
            else => self.map.items[i] = try self.compute(i),
        }
    }

    fn laneIn(self: *Legalizer, x: Value, i: Value) Error!Value {
        const m = self.maskFor(i) orelse return x;
        const t = rep(m.element());
        return self.bin(.sub, try self.int(t, 0), try self.conv(.zext, t, x));
    }

    fn laneOut(self: *Legalizer, x: Value, i: Value) Error!Value {
        return if (self.maskFor(i) != null) self.conv(.trunc, .i1, x) else x;
    }

    fn notNativeMask(self: *Legalizer, x: Value) Error!Value {
        const mt = self.b.typeOf(x).?;
        const all_ones = try self.b.splat(mt, try self.b.iconstBits(.i1, 1));
        return self.b.binary(.xor, x, all_ones);
    }

    fn laneIcmpNative(self: *Legalizer, c: op_mod.IntCond, t: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        const set = self.target.lane_icmp;
        if (legal.holds(set, c)) return b.icmp(c, x, y);
        if (legal.holds(set, c.swapped())) return b.icmp(c.swapped(), y, x);
        const inverse = c.inverted();
        if (legal.holds(set, inverse) or legal.holds(set, inverse.swapped())) return self.notNativeMask(try self.laneIcmpNative(inverse, t, x, y));
        const signed: op_mod.IntCond = switch (c) {
            .ult => .slt,
            .ule => .sle,
            .ugt => .sgt,
            .uge => .sge,
            else => unreachable,
        };
        const e = t.element();
        const sign = try b.splat(t, try self.toLane(try b.iconstBits(rep(e), @as(u64, 1) << @intCast(e.bits() - 1)), e));
        return self.laneIcmpNative(signed, t, try b.binary(.xor, x, sign), try b.binary(.xor, y, sign));
    }

    fn laneFcmpNative(self: *Legalizer, c: op_mod.FloatCond, x: Value, y: Value) Error!Value {
        const b = &self.b;
        const set = self.target.lane_fcmp;
        if (legal.holds(set, c)) return b.fcmp(c, x, y);
        if (legal.holds(set, c.swapped())) return b.fcmp(c.swapped(), y, x);
        const inverse = c.inverted();
        if (legal.holds(set, inverse) or legal.holds(set, inverse.swapped())) return self.notNativeMask(try self.laneFcmpNative(inverse, x, y));
        return switch (c) {
            .one => b.binary(.@"or", try self.laneFcmpNative(.olt, x, y), try self.laneFcmpNative(.ogt, x, y)),
            .ord => b.binary(.@"or", try self.laneFcmpNative(.oge, x, y), try self.laneFcmpNative(.olt, x, y)),
            .ueq => self.notNativeMask(try self.laneFcmpNative(.one, x, y)),
            .uno => self.notNativeMask(try self.laneFcmpNative(.ord, x, y)),
            else => unreachable,
        };
    }

    fn ones(self: *Legalizer, m: Type) Error!Value {
        const e = m.element();
        return self.b.splat(m, try self.toLane(try self.b.iconstBits(rep(e), rep(e).mask()), e));
    }

    fn not(self: *Legalizer, x: Value) Error!Value {
        const n = try self.b.binary(.xor, x, try self.ones(self.b.typeOf(x).?));
        try self.flipped.put(self.gpa, n, x);
        return n;
    }

    fn laneIcmp(self: *Legalizer, c: op_mod.IntCond, t: Type, m: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        const set = self.target.lane_icmp;
        if (legal.holds(set, c)) return b.convert(.sext, m, try b.icmp(c, x, y));
        if (legal.holds(set, c.swapped())) return b.convert(.sext, m, try b.icmp(c.swapped(), y, x));
        const inverse = c.inverted();
        if (legal.holds(set, inverse) or legal.holds(set, inverse.swapped())) return self.not(try self.laneIcmp(inverse, t, m, x, y));
        const signed: op_mod.IntCond = switch (c) {
            .ult => .slt,
            .ule => .sle,
            .ugt => .sgt,
            .uge => .sge,
            else => unreachable,
        };
        const e = t.element();
        const sign = try b.splat(t, try self.toLane(try b.iconstBits(rep(e), @as(u64, 1) << @intCast(e.bits() - 1)), e));
        return self.laneIcmp(signed, t, m, try b.binary(.xor, x, sign), try b.binary(.xor, y, sign));
    }

    fn laneFcmp(self: *Legalizer, c: op_mod.FloatCond, m: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        const set = self.target.lane_fcmp;
        if (legal.holds(set, c)) return b.convert(.sext, m, try b.fcmp(c, x, y));
        if (legal.holds(set, c.swapped())) return b.convert(.sext, m, try b.fcmp(c.swapped(), y, x));
        const inverse = c.inverted();
        if (legal.holds(set, inverse) or legal.holds(set, inverse.swapped())) return self.not(try self.laneFcmp(inverse, m, x, y));
        return switch (c) {
            .one => b.binary(.@"or", try self.laneFcmp(.olt, m, x, y), try self.laneFcmp(.ogt, m, x, y)),
            .ord => b.binary(.@"or", try self.laneFcmp(.oge, m, x, y), try self.laneFcmp(.olt, m, x, y)),
            .ueq => self.not(try self.laneFcmp(.one, m, x, y)),
            .uno => self.not(try self.laneFcmp(.ord, m, x, y)),
            else => unreachable,
        };
    }

    fn blend(self: *Legalizer, i: Value) Error!Value {
        const f = self.whole;
        const b = &self.b;
        const vs = f.operandList(i);
        const c = self.v(vs[0]);
        const m = b.typeOf(c).?;
        const image = self.throughOf(i);
        var x = self.v(vs[1]);
        var y = self.v(vs[2]);
        if (image != m) {
            x = try b.convert(.bitcast, m, x);
            y = try b.convert(.bitcast, m, y);
        }
        const r = if (self.flipped.get(c)) |plain|
            try b.binary(.@"or", try b.binary(.@"and", y, plain), try b.binary(.@"and", x, c))
        else
            try b.binary(.@"or", try b.binary(.@"and", x, c), try b.binary(.@"and", y, try self.not(c)));
        return if (image != m) b.convert(.bitcast, image, r) else r;
    }

    fn vecBlendMask(self: *Legalizer, vt: Type, mask_vec: Value, x: Value, y: Value) Error!Value {
        const b = &self.b;
        const m = self.target.maskOf(vt).?;
        var a = x;
        var d = y;
        if (vt != m) {
            a = try b.convert(.bitcast, m, a);
            d = try b.convert(.bitcast, m, d);
        }
        const inv = try b.binary(.xor, mask_vec, try self.ones(m));
        const r = try b.binary(.@"or", try b.binary(.@"and", a, mask_vec), try b.binary(.@"and", d, inv));
        return if (vt != m) b.convert(.bitcast, vt, r) else r;
    }

    fn keepShuffle(self: *Legalizer, i: Value) Error!Value {
        const f = self.whole;
        const b = &self.b;
        const t = f.ty(i);
        const vs = f.operandList(i);
        const lhs = self.v(vs[0]);
        const rhs = self.v(vs[1]);
        const src = f.ty(vs[0]);
        const n = t.lanes();
        var mask: [op_mod.max_lanes]u8 = undefined;
        for (0..n) |k| mask[k] = f.shuffleLane(i, @intCast(k));
        if (self.target.shuffle_two_source or src != t) {
            return b.shuffle(t, lhs, rhs, mask[0..n]);
        }
        if (vs[0] == vs[1]) {
            for (0..n) |k| mask[k] %= n;
            return b.shuffle(t, lhs, lhs, mask[0..n]);
        }
        var has_lhs = false;
        var has_rhs = false;
        for (0..n) |k| {
            if (mask[k] < n) has_lhs = true else has_rhs = true;
        }
        if (!has_rhs) return b.shuffle(t, lhs, lhs, mask[0..n]);
        if (!has_lhs) {
            for (0..n) |k| mask[k] -= n;
            return b.shuffle(t, rhs, rhs, mask[0..n]);
        }
        var mask_l: [op_mod.max_lanes]u8 = undefined;
        var mask_r: [op_mod.max_lanes]u8 = undefined;
        var lhs_count: u8 = 0;
        for (0..n) |k| {
            mask_l[k] = @intCast(k);
            mask_r[k] = @intCast(k);
            if (mask[k] < n) {
                mask_l[k] = mask[k];
                lhs_count += 1;
            } else {
                mask_r[k] = mask[k] - n;
            }
        }
        if (self.target.blendsAt(t)) {
            var picks: [op_mod.max_lanes]u8 = undefined;
            var same_l = true;
            var same_r = true;
            for (0..n) |k| {
                picks[k] = if (mask[k] < n) @intCast(k) else @intCast(n + k);
                if (mask_l[k] != k) same_l = false;
                if (mask_r[k] != k) same_r = false;
            }
            const bl = if (same_l) lhs else try b.shuffle(t, lhs, lhs, mask_l[0..n]);
            const br = if (same_r) rhs else try b.shuffle(t, rhs, rhs, mask_r[0..n]);
            return b.shuffle(t, bl, br, picks[0..n]);
        }
        const vl = try b.shuffle(t, lhs, lhs, mask_l[0..n]);
        const vr = try b.shuffle(t, rhs, rhs, mask_r[0..n]);
        const major_lhs = lhs_count * 2 >= n;
        if (self.target.keeps(t.withElement(.i1))) {
            const mt = t.withElement(.i1);
            var cond = try b.splat(mt, try b.iconstBits(.i1, @intFromBool(major_lhs)));
            const minor = try b.iconstBits(.i1, @intFromBool(!major_lhs));
            for (0..n) |k| {
                if ((mask[k] < n) != major_lhs) cond = try b.insert(cond, minor, @intCast(k));
            }
            return b.select(cond, vl, vr);
        }
        const m = self.target.maskOf(t).?;
        const e = m.element();
        const zero_lane = try self.toLane(try b.iconstBits(rep(e), 0), e);
        const ones_lane = try self.toLane(try b.iconstBits(rep(e), rep(e).mask()), e);
        var cond = try b.splat(m, if (major_lhs) ones_lane else zero_lane);
        const minor = if (major_lhs) zero_lane else ones_lane;
        for (0..n) |k| {
            if ((mask[k] < n) != major_lhs) cond = try b.insert(cond, minor, @intCast(k));
        }
        return self.vecBlendMask(t, cond, vl, vr);
    }

    fn vecSelectIcmp(self: *Legalizer, c: op_mod.IntCond, vt: Type, x: Value, y: Value, a: Value, d: Value) Error!Value {
        const b = &self.b;
        if (self.target.keeps(vt.withElement(.i1))) {
            return b.select(try self.laneIcmpNative(c, vt, x, y), a, d);
        }
        const m = self.target.maskOf(vt).?;
        return self.vecBlendMask(vt, try self.laneIcmp(c, vt, m, x, y), a, d);
    }

    fn vecSelectFcmp(self: *Legalizer, c: op_mod.FloatCond, vt: Type, x: Value, y: Value, a: Value, d: Value) Error!Value {
        const b = &self.b;
        if (self.target.keeps(vt.withElement(.i1))) {
            return b.select(try self.laneFcmpNative(c, x, y), a, d);
        }
        const m = self.target.maskOf(vt).?;
        return self.vecBlendMask(vt, try self.laneFcmp(c, m, x, y), a, d);
    }

    fn vecReducePair(self: *Legalizer, kind: op_mod.ReduceKind, vt: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        const e = vt.element();
        return switch (kind) {
            .add => b.binary(if (e.isFloat()) .fadd else .add, x, y),
            .mul => b.binary(if (e.isFloat()) .fmul else .mul, x, y),
            .@"and" => b.binary(.@"and", x, y),
            .@"or" => b.binary(.@"or", x, y),
            .xor => b.binary(.xor, x, y),
            .smin => self.vecSelectIcmp(.slt, vt, x, y, x, y),
            .smax => self.vecSelectIcmp(.sgt, vt, x, y, x, y),
            .umin => self.vecSelectIcmp(.ult, vt, x, y, x, y),
            .umax => self.vecSelectIcmp(.ugt, vt, x, y, x, y),
            .fmin, .fmax => blk: {
                const o: Op = if (kind == .fmin) .fmin else .fmax;
                if (self.target.nativeAt(o, vt)) break :blk b.binary(o, x, y);
                const it = Type.vector(if (e == .f32) .i32 else .i64, vt.lanes());
                const cond: op_mod.FloatCond = if (kind == .fmin) .olt else .ogt;
                const one = try self.vecSelectFcmp(cond, vt, x, y, x, y);
                const other = try self.vecSelectFcmp(cond, vt, y, x, y, x);
                const bits = try b.binary(if (kind == .fmin) .@"or" else .@"and", try b.convert(.bitcast, it, one), try b.convert(.bitcast, it, other));
                const r = try b.convert(.bitcast, vt, bits);
                break :blk self.vecSelectFcmp(.uno, vt, x, y, try b.binary(.fadd, x, y), r);
            },
        };
    }

    fn reduceKeptVec(self: *Legalizer, vt: Type, kind: op_mod.ReduceKind, v_src: Value) Error!Value {
        const b = &self.b;
        const e = vt.element();
        if (self.target.nativeAt(.reduce, vt) and legal.holds(self.target.lane_reduce, kind)) {
            return self.fromLane(try b.reduce(kind, v_src));
        }
        const vec128 = Type.vector(e, 16 / e.bytes());
        const m = vec128.lanes();
        var cur = v_src;
        if (vt.bytes() > 16) {
            const quarters = vt.bytes() / 16;
            var qs: [4]Value = undefined;
            for (0..quarters) |q| {
                var slice: [16]u8 = undefined;
                for (0..m) |k| slice[k] = @intCast(q * m + k);
                qs[q] = try b.shuffle(vec128, v_src, v_src, slice[0..m]);
            }
            if (quarters == 4) {
                const lo = try self.vecReducePair(kind, vec128, qs[0], qs[2]);
                const hi = try self.vecReducePair(kind, vec128, qs[1], qs[3]);
                cur = try self.vecReducePair(kind, vec128, lo, hi);
            } else {
                cur = try self.vecReducePair(kind, vec128, qs[0], qs[1]);
            }
        }
        if (self.target.nativeAt(.reduce, vec128) and legal.holds(self.target.lane_reduce, kind)) {
            return self.fromLane(try b.reduce(kind, cur));
        }
        var step: u8 = m / 2;
        while (step >= 1) : (step /= 2) {
            var mask: [16]u8 = @splat(0);
            for (0..step) |k| mask[k] = @intCast(k + step);
            const shifted = try b.shuffle(vec128, cur, cur, mask[0..m]);
            cur = try self.vecReducePair(kind, vec128, cur, shifted);
        }
        return self.fromLane(try b.extract(cur, 0));
    }

    fn keepReduce(self: *Legalizer, i: Value) Error!Value {
        const f = self.whole;
        const b = &self.b;
        const src = f.a(i);
        const vt = f.ty(src);
        const kind = f.reduceKind(i);
        const v_src = self.v(src);
        if (legal.isBits(vt)) {
            if (self.bitmaskAt(src) != null and (kind != .xor or self.target.nativeAt(.popcnt, bitmaskWord(vt)))) {
                const w = bitmaskWord(vt);
                const read = try self.heldBits(w, v_src);
                const all = laneBits(vt.lanes());
                return switch (kind) {
                    .@"or" => b.icmp(.ne, read.bits, try b.iconstBits(w, if (read.inverted) all else 0)),
                    .@"and" => b.icmp(.eq, read.bits, try b.iconstBits(w, if (read.inverted) 0 else all)),
                    .xor => blk: {
                        const parity = try self.conv(.trunc, .i1, try b.unary(.popcnt, read.bits));
                        break :blk if (read.inverted and vt.lanes() % 2 == 1) b.binary(.xor, parity, try b.iconstBits(.i1, 1)) else parity;
                    },
                    else => unreachable,
                };
            }
            if (!self.target.keeps(vt)) {
                const m = self.maskFor(src).?;
                return self.conv(.trunc, .i1, try self.reduceKeptVec(m, kind, v_src));
            }
            const m = self.target.mask(vt).?;
            const wide = try b.convert(.sext, m, v_src);
            return self.conv(.trunc, .i1, try self.reduceKeptVec(m, kind, wide));
        }
        if (try self.maskReduce(i)) |r| return r;
        return self.reduceKeptVec(vt, kind, v_src);
    }

    fn maskReduce(self: *Legalizer, i: Value) Error!?Value {
        const kind = self.whole.reduceKind(i);
        if (kind != .add and kind != .umin and kind != .umax) return null;
        return self.maskTerm(kind, self.whole.a(i), 0);
    }

    fn maskTerm(self: *Legalizer, kind: op_mod.ReduceKind, x: Value, depth: u8) Error!?Value {
        const f = self.whole;
        const b = &self.b;
        if (try self.maskLeaf(kind, x)) |r| return r;
        if (depth >= 3) return null;
        switch (kind) {
            .add => {
                if (f.op(x) != .add) return null;
                const l = try self.maskTerm(kind, f.a(x), depth + 1) orelse return null;
                const r = try self.maskTerm(kind, f.b(x), depth + 1) orelse return null;
                return try b.binary(.add, l, r);
            },
            .umin, .umax => {
                if (f.op(x) != .select) return null;
                const ops = f.operandList(x);
                const order: op_mod.IntCond = if (kind == .umin) .ult else .ugt;
                if (f.op(ops[0]) != .icmp or f.intCond(ops[0]) != order) return null;
                if (f.a(ops[0]) != ops[1] or f.b(ops[0]) != ops[2]) return null;
                const l = try self.maskTerm(kind, ops[1], depth + 1) orelse return null;
                const r = try self.maskTerm(kind, ops[2], depth + 1) orelse return null;
                return try b.select(try b.icmp(order, l, r), l, r);
            },
            else => return null,
        }
    }

    fn maskLeaf(self: *Legalizer, kind: op_mod.ReduceKind, src: Value) Error!?Value {
        const f = self.whole;
        if (f.op(src) != .select) return null;
        const ops = f.operandList(src);
        const c = ops[0];
        const vt = f.ty(src);
        const n: u64 = vt.lanes();
        if (n > 64 or !f.ty(c).isVector() or !legal.isBits(f.ty(c)) or !self.kept.items[c] or self.bitmaskAt(c) == null) return null;
        const len: usize = @intCast(n);
        const e = vt.element();
        if (!e.isInt()) return null;
        var on: [64]u64 = undefined;
        var off: [64]u64 = undefined;
        if (!self.constLanes(f, ops[1], e, on[0..len]) or !self.constLanes(f, ops[2], e, off[0..len])) return null;
        const swapped = !uniform(off[0..len]);
        if (swapped) std.mem.swap([64]u64, &on, &off);
        if (!uniform(off[0..len])) return null;
        const w = bitmaskWord(f.ty(c));
        const r = rep(e);
        const b = &self.b;
        const k = off[0];
        const base = on[0];
        switch (kind) {
            .add => {
                if (!uniform(on[0..len]) or !self.target.nativeAt(.popcnt, w)) return null;
                const count = try self.resize(try b.unary(.popcnt, try self.laneBitsOf(w, c, @intCast(n), swapped)), r);
                const step = (base -% k) & e.mask();
                const rest = (k *% n) & e.mask();
                var x = count;
                if (step != 1) x = try b.binary(.mul, x, try b.iconstBits(r, step));
                if (rest != 0) x = try b.binary(.add, x, try b.iconstBits(r, rest));
                return x;
            },
            .umin => {
                if (!ascending(on[0..len]) or !self.target.nativeAt(.ctz, w)) return null;
                const bits = try self.laneBitsOf(w, c, @intCast(n), swapped);
                const kv = try b.iconstBits(r, k);
                var first = try self.resize(try b.unary(.ctz, bits), r);
                if (base != 0) first = try b.binary(.add, first, try b.iconstBits(r, base));
                const none_set = try b.icmp(.eq, bits, try self.int(w, 0));
                if (k >= base + n - 1) return try b.select(none_set, kv, first);
                const least = try b.select(try b.icmp(.ult, first, kv), first, kv);
                const full = try b.icmp(.eq, bits, try b.iconstBits(w, laneBits(@intCast(n))));
                return try b.select(none_set, kv, try b.select(full, try b.iconstBits(r, base), least));
            },
            .umax => {
                if (!ascending(on[0..len]) or !self.target.nativeAt(.clz, w)) return null;
                const bits = try self.laneBitsOf(w, c, @intCast(n), swapped);
                const kv = try b.iconstBits(r, k);
                const lead = try self.resize(try b.unary(.clz, bits), r);
                const last = try b.binary(.sub, try b.iconstBits(r, base + w.bits() - 1), lead);
                const none_set = try b.icmp(.eq, bits, try self.int(w, 0));
                if (k <= base) return try b.select(none_set, kv, last);
                const most = try b.select(try b.icmp(.ugt, last, kv), last, kv);
                const full = try b.icmp(.eq, bits, try b.iconstBits(w, laneBits(@intCast(n))));
                return try b.select(none_set, kv, try b.select(full, try b.iconstBits(r, base + n - 1), most));
            },
            else => return null,
        }
    }

    fn laneBitsOf(self: *Legalizer, w: Type, c: Value, n: u8, invert: bool) Error!Value {
        const read = try self.heldBits(w, self.v(c));
        return if (invert != read.inverted) self.b.binary(.xor, read.bits, try self.b.iconstBits(w, laneBits(n))) else read.bits;
    }

    const HeldBits = struct { bits: Value, inverted: bool };

    fn heldBits(self: *Legalizer, w: Type, held: Value) Error!HeldBits {
        if (self.flipped.get(held)) |plain| return .{ .bits = try self.b.bitmask(w, plain), .inverted = true };
        return .{ .bits = try self.b.bitmask(w, held), .inverted = false };
    }

    fn plainBits(self: *Legalizer, w: Type, held: Value, n: u8) Error!Value {
        const read = try self.heldBits(w, held);
        return if (read.inverted) self.b.binary(.xor, read.bits, try self.b.iconstBits(w, laneBits(n))) else read.bits;
    }

    fn resize(self: *Legalizer, x: Value, to: Type) Error!Value {
        const from = self.b.typeOf(x).?;
        if (from == to) return x;
        return self.conv(if (to.bits() > from.bits()) .zext else .trunc, to, x);
    }

    fn constLanes(self: *const Legalizer, f: *const Function, at: Value, e: Type, out: []u64) bool {
        switch (f.op(at)) {
            .splat => {
                const x = f.a(at);
                if (f.op(x) != .iconst) return false;
                @memset(out, f.iconstValue(x) & e.mask());
                return true;
            },
            .insert => {
                const y = f.b(at);
                if (f.op(y) != .iconst or f.aux(at) >= out.len) return false;
                if (!self.constLanes(f, f.a(at), e, out)) return false;
                out[f.aux(at)] = f.iconstValue(y) & e.mask();
                return true;
            },
            .load => {
                var addr = f.a(at);
                var skip: u64 = 0;
                if (f.op(addr) == .ptr_add) {
                    if (f.op(f.b(addr)) != .iconst) return false;
                    skip = f.iconstValue(f.b(addr));
                    addr = f.a(addr);
                }
                if (f.op(addr) != .symbol_addr or f.memoryType(at) != f.ty(at)) return false;
                const sym = self.m.symbol(f.a(addr));
                if (sym.kind != .data or sym.def == none) return false;
                const d = self.m.data.items[sym.def];
                const size: usize = @intCast(e.bytes());
                if (d.writable or d.relocs.len != 0 or skip > d.bytes.len or d.bytes.len - skip < @as(u64, out.len) * @as(u64, size)) return false;
                const base: usize = @intCast(skip);
                for (out, 0..) |*x, k| {
                    var lane: u64 = 0;
                    for (0..size) |j| lane |= @as(u64, d.bytes[base + k * size + j]) << @intCast(8 * j);
                    x.* = lane & e.mask();
                }
                return true;
            },
            else => return false,
        }
    }

    fn uniform(xs: []const u64) bool {
        for (xs[1..]) |x| if (x != xs[0]) return false;
        return true;
    }

    fn uniformShift(self: *const Legalizer, f: *const Function, rhs: Value, t: Type) bool {
        if (f.op(rhs) == .splat) return true;
        var lanes: [op_mod.max_lanes]u64 = undefined;
        const n: usize = t.lanes();
        return self.constLanes(f, rhs, t.element(), lanes[0..n]) and uniform(lanes[0..n]);
    }

    fn ascending(xs: []const u64) bool {
        for (xs, 0..) |x, k| if (x != xs[0] + k) return false;
        return true;
    }

    fn reform(self: *Legalizer, u: Value) Error!void {
        const t = self.whole.ty(u);
        if (!t.isVector()) return;
        const b = &self.b;
        const w = self.wants.items[u];
        if (self.kept.items[u] and w & 2 != 0) {
            const at: u32 = @intCast(self.lanes.items.len);
            for (0..t.lanes()) |k| {
                const extracted = try b.extract(self.map.items[u], @intCast(k));
                const lane = if (legal.isBits(t) and self.target.keeps(t))
                    extracted
                else
                    try self.laneOut(try self.fromLane(extracted), u);
                try self.lanes.append(self.gpa, lane);
            }
            self.lane_of.items[u] = at;
        }
        if (!self.kept.items[u] and w & 1 != 0) {
            const at = self.lane_of.items[u];
            const image = self.throughOf(u);
            const e = image.element();
            if (legal.isBits(t) and self.target.keeps(t)) {
                var x = try b.splat(image, self.lanes.items[at]);
                for (1..t.lanes()) |k| x = try b.insert(x, self.lanes.items[at + k], @intCast(k));
                self.map.items[u] = x;
            } else {
                var x = try b.splat(image, try self.toLane(try self.laneIn(self.lanes.items[at], u), e));
                for (1..t.lanes()) |k| x = try b.insert(x, try self.toLane(try self.laneIn(self.lanes.items[at + k], u), e), @intCast(k));
                self.map.items[u] = x;
            }
        }
    }

    fn toLane(self: *Legalizer, x: Value, e: Type) Error!Value {
        return if (e == .i8 or e == .i16) self.conv(.trunc, e, x) else x;
    }

    fn fromLane(self: *Legalizer, x: Value) Error!Value {
        const e = self.b.typeOf(x).?;
        return if (e == .i8 or e == .i16) self.conv(.zext, .i32, x) else x;
    }

    fn flush(self: *Legalizer) Error!void {
        for (self.pending.items) |u| try self.reform(u);
        self.pending.clearRetainingCapacity();
    }

    fn lanesOf(self: *const Legalizer, old: Value) ?[]const Value {
        if (self.lane_of.items.len == 0) return null;
        const at = self.lane_of.items[old];
        if (at == none) return null;
        return self.lanes.items[at..][0..self.whole.ty(old).lanes()];
    }

    fn scalarize(self: *Legalizer, i: Value) Error!void {
        const f = self.whole;
        const b = &self.b;
        const o = f.op(i);
        const t = f.ty(i);
        const e = t.element();
        if (o == .extract) {
            self.map.items[i] = self.lanesOf(f.a(i)).?[f.aux(i)];
            return;
        }
        if (o == .reduce) {
            const src = f.a(i);
            const vt = f.ty(src);
            const re = vt.element();
            const kind = f.reduceKind(i);
            const list = self.lanesOf(src).?;
            var buf: [op_mod.max_lanes]Value = undefined;
            var n: usize = vt.lanes();
            for (0..n) |k| buf[k] = list[k];
            if (std.math.isPowerOfTwo(n)) {
                while (n > 1) {
                    const half = n / 2;
                    for (0..half) |k| buf[k] = try self.scalarReducePair(kind, re, buf[k], buf[k + half]);
                    n = half;
                }
                self.map.items[i] = buf[0];
            } else if (re.isInt()) {
                self.map.items[i] = try self.reduceIntTree(kind, re, buf[0..n]);
            } else {
                var acc = buf[0];
                for (1..n) |k| acc = try self.scalarReducePair(kind, re, acc, buf[k]);
                self.map.items[i] = acc;
            }
            return;
        }
        if (o == .bitmask) {
            const src = f.a(i);
            const se = f.ty(src).element();
            const w = rep(t);
            var acc = try self.int(w, 0);
            for (self.lanesOf(src).?, 0..) |x, k| {
                const bit = if (se == .i1) try self.conv(.zext, w, x) else blk: {
                    const top = try self.bin(.lshr, x, try self.int(rep(se), se.bits() - 1));
                    const fitted = if (rep(se).bits() > w.bits()) try self.conv(.trunc, w, top) else if (rep(se).bits() < w.bits()) try self.conv(.zext, w, top) else top;
                    break :blk try self.bin(.@"and", fitted, try self.int(w, 1));
                };
                acc = try self.bin(.@"or", acc, if (k == 0) bit else try self.bin(.shl, bit, try self.int(w, @intCast(k))));
            }
            self.map.items[i] = acc;
            return;
        }
        if (o == .store) {
            const vt = f.ty(f.a(i));
            const me = f.memoryType(i).element();
            const base = self.v(f.b(i));
            for (0..vt.lanes()) |k| {
                const value = self.lanesOf(f.a(i)).?[k];
                const at = try self.laneAddress(base, me, k);
                try self.moved(f.b(i), at, k * me.bytes());
                try self.storeAs(vt.element(), me, f.memFlags(i).lane(me, k), value, at);
            }
            return;
        }
        const at: u32 = @intCast(self.lanes.items.len);
        try self.lanes.ensureUnusedCapacity(self.gpa, t.lanes());
        for (0..t.lanes()) |k| {
            const lane: Value = switch (o) {
                .param => try b.param(rep(e)),
                .splat => self.v(f.a(i)),
                .insert => if (k == f.aux(i)) self.v(f.b(i)) else self.lanesOf(f.a(i)).?[k],
                .shuffle => blk: {
                    const vs = f.operandList(i);
                    const src_lanes = f.ty(vs[0]).lanes();
                    const idx = f.shuffleLane(i, @intCast(k));
                    break :blk if (idx < src_lanes) self.lanesOf(vs[0]).?[idx] else self.lanesOf(vs[1]).?[idx - src_lanes];
                },
                .load => blk: {
                    const me = f.memoryType(i).element();
                    const addr = try self.laneAddress(self.v(f.a(i)), me, k);
                    try self.moved(f.a(i), addr, k * me.bytes());
                    break :blk try self.loadAs(e, me, f.memFlags(i).lane(me, k), addr);
                },
                .bitcast => try self.scalarBitcastLane(i, k),
                else => try self.lanewise(i, k),
            };
            self.lanes.appendAssumeCapacity(lane);
        }
        self.lane_of.items[i] = at;
    }

    fn scalarBitcastLane(self: *Legalizer, i: Value, k: usize) Error!Value {
        const f = self.whole;
        const src = f.a(i);
        const st = f.ty(src);
        const dt = f.ty(i);
        const se = st.element();
        const de = dt.element();
        const sb = se.bytes();
        const db = de.bytes();
        if (sb == db) return self.lanewise(i, k);
        const src_lanes = self.lanesOf(src).?;
        if (sb > db) {
            const ratio: usize = sb / db;
            const src_idx = k / ratio;
            const sub = k % ratio;
            const shift_bits: u64 = @as(u64, @intCast(sub)) * db * 8;
            const raw = src_lanes[src_idx];
            const wide_int: Type = if (sb == 8) .i64 else .i32;
            const bits_val = if (se.isFloat()) try self.conv(.bitcast, wide_int, raw) else raw;
            const shifted = if (shift_bits == 0) bits_val else try self.bin(.lshr, bits_val, try self.int(wide_int, shift_bits));
            const narrowed = if (sb == 8 and db <= 4) try self.conv(.trunc, .i32, shifted) else shifted;
            return if (de.isFloat()) self.conv(.bitcast, de, narrowed) else narrowed;
        }
        const ratio: usize = db / sb;
        const wide_int: Type = if (db == 8) .i64 else .i32;
        var acc: Value = undefined;
        for (0..ratio) |j| {
            const raw = src_lanes[k * ratio + j];
            const clean = if (se.isFloat())
                try self.conv(.zext, .i64, try self.conv(.bitcast, .i32, raw))
            else if (sb < 4) blk: {
                const masked = try self.zx(raw, se);
                break :blk if (wide_int == .i64) try self.conv(.zext, .i64, masked) else masked;
            } else try self.conv(.zext, .i64, raw);
            const part = if (j == 0) clean else try self.bin(.shl, clean, try self.int(wide_int, @as(u64, @intCast(j)) * sb * 8));
            acc = if (j == 0) part else try self.bin(.@"or", acc, part);
        }
        return if (de.isFloat()) self.conv(.bitcast, de, acc) else acc;
    }

    fn reduceIntTree(self: *Legalizer, kind: op_mod.ReduceKind, e: Type, lanes: []const Value) Error!Value {
        if (lanes.len == 1) return lanes[0];
        const mid = (lanes.len + 1) / 2;
        const lhs = try self.reduceIntTree(kind, e, lanes[0..mid]);
        const rhs = try self.reduceIntTree(kind, e, lanes[mid..]);
        return self.scalarReducePair(kind, e, lhs, rhs);
    }

    fn scalarReducePair(self: *Legalizer, kind: op_mod.ReduceKind, e: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        return switch (kind) {
            .add => if (e.isFloat()) b.binary(.fadd, x, y) else self.intBinary(.add, e, x, y),
            .mul => if (e.isFloat()) b.binary(.fmul, x, y) else self.intBinary(.mul, e, x, y),
            .@"and" => self.intBinary(.@"and", e, x, y),
            .@"or" => self.intBinary(.@"or", e, x, y),
            .xor => self.intBinary(.xor, e, x, y),
            .smin => b.select(try self.icmp(.slt, e, x, y), x, y),
            .smax => b.select(try self.icmp(.sgt, e, x, y), x, y),
            .umin => b.select(try self.icmp(.ult, e, x, y), x, y),
            .umax => b.select(try self.icmp(.ugt, e, x, y), x, y),
            .fmin => if (self.target.nativeAt(.fmin, e)) b.binary(.fmin, x, y) else self.minMax(.fmin, e, x, y),
            .fmax => if (self.target.nativeAt(.fmax, e)) b.binary(.fmax, x, y) else self.minMax(.fmax, e, x, y),
        };
    }

    fn lanewise(self: *Legalizer, i: Value, k: usize) Error!Value {
        const f = self.whole;
        const n = f.operandCount(i);
        var saved: [4]Value = undefined;
        for (0..n) |j| {
            const u = f.operand(i, @intCast(j));
            saved[j] = self.map.items[u];
        }
        for (0..n) |j| {
            const u = f.operand(i, @intCast(j));
            if (self.lanesOf(u)) |list| self.map.items[u] = list[k];
        }
        self.f = &self.view;
        defer self.f = f;
        const r = try self.compute(i);
        for (0..n) |j| self.map.items[f.operand(i, @intCast(j))] = saved[j];
        return r;
    }

    fn laneAddress(self: *Legalizer, base: Value, e: Type, k: usize) Error!Value {
        if (k == 0) return base;
        return self.b.ptrAdd(base, try self.int(.i64, @intCast(k * e.bytes())));
    }

    fn edge(self: *Legalizer, e: function_mod.Edge) Error!builder_mod.Target {
        const start = self.args.items.len;
        const first = self.whole.blocks[e.block].first;
        for (e.args, 0..) |u, n| {
            const p: Value = @intCast(first + n);
            const split = self.whole.ty(u).isVector() and !self.kept.items[p];
            if (split) {
                try self.args.appendSlice(self.gpa, self.lanesOf(u).?);
            } else if (self.zeroed.items[p]) {
                try self.args.append(self.gpa, try self.zx(self.v(u), self.whole.ty(p)));
            } else try self.args.append(self.gpa, self.v(u));
        }
        return .{ .block = self.blocks.items[e.block], .args = self.args.items[start..] };
    }

    fn branch(self: *Legalizer, i: Value) Error!void {
        const f = self.f;
        const b = &self.b;
        const start = self.args.items.len;
        defer self.args.shrinkRetainingCapacity(start);
        const n = f.succCount(i);
        var targets: std.ArrayList(builder_mod.Target) = .empty;
        defer targets.deinit(self.gpa);
        var total: usize = 0;
        for (0..n) |s| {
            for (f.succ(i, @intCast(s)).args) |u| total += f.ty(u).lanes();
        }
        try self.args.ensureUnusedCapacity(self.gpa, total);
        for (0..n) |s| try targets.append(self.gpa, try self.edge(f.succ(i, @intCast(s))));
        switch (f.op(i)) {
            .br => try b.br(targets.items[0]),
            .cond_br => try b.condBr(self.v(f.a(i)), targets.items[0], targets.items[1]),
            else => {
                const x = try self.zx(self.v(f.a(i)), f.ty(f.a(i)));
                var cases: std.ArrayList(builder_mod.Case) = .empty;
                defer cases.deinit(self.gpa);
                for (1..n) |s| try cases.append(self.gpa, .{ .value = f.caseValue(i, @intCast(s - 1)), .target = targets.items[s] });
                if (self.target.nativeAt(.@"switch", .none) and self.target.switch_bound == null) return b.switch_(x, targets.items[0], cases.items);
                std.mem.sort(builder_mod.Case, cases.items, {}, struct {
                    fn less(_: void, p: builder_mod.Case, q: builder_mod.Case) bool {
                        return p.value < q.value;
                    }
                }.less);
                var runs: std.ArrayList(Run) = .empty;
                defer runs.deinit(self.gpa);
                try self.partition(self.b.typeOf(x).?, cases.items, &runs);
                try self.decide(x, targets.items[0], runs.items);
            },
        }
    }

    const RunKind = enum { single, table, bit };
    const Run = struct { cases: []const builder_mod.Case, kind: RunKind };

    fn sameTarget(a: builder_mod.Target, b: builder_mod.Target) bool {
        return a.block == b.block and std.mem.eql(Value, a.args, b.args);
    }

    fn bitTestThreshold(distinct: usize) usize {
        return switch (distinct) {
            1 => 3,
            2 => 5,
            3 => 6,
            else => std.math.maxInt(usize),
        };
    }

    fn distinctTargets(cases: []const builder_mod.Case) usize {
        var unique: [3]builder_mod.Target = undefined;
        var n: usize = 0;
        for (cases) |c| {
            const found = for (unique[0..n]) |u| {
                if (sameTarget(u, c.target)) break true;
            } else false;
            if (!found) {
                if (n == 3) return 4;
                unique[n] = c.target;
                n += 1;
            }
        }
        return n;
    }

    fn tryBitRun(cases: []const builder_mod.Case, start: usize) ?usize {
        var unique: [3]builder_mod.Target = undefined;
        var n: usize = 0;
        var best: ?usize = null;
        var j = start;
        while (j < cases.len) : (j += 1) {
            if (cases[j].value - cases[start].value >= 64) break;
            const found = for (unique[0..n]) |u| {
                if (sameTarget(u, cases[j].target)) break true;
            } else false;
            if (!found) {
                if (n == 3) break;
                unique[n] = cases[j].target;
                n += 1;
            }
            if (j + 1 - start >= bitTestThreshold(n)) best = j + 1;
        }
        return best;
    }

    fn partition(self: *Legalizer, t: Type, cases: []const builder_mod.Case, runs: *std.ArrayList(Run)) Error!void {
        const bound = self.target.switch_bound orelse 0;
        const allow_bit = t == .i32 or t == .i64;
        var i: usize = 0;
        while (i < cases.len) {
            var end = i + 1;
            var j = i + 4;
            while (j <= cases.len) : (j += 1) {
                const span = cases[j - 1].value - cases[i].value + 1;
                if (span > bound) break;
                if (10 * (j - i) >= span) end = j;
            }
            const dense = end - i >= 4;
            if (dense) {
                const span_diff = cases[end - 1].value - cases[i].value;
                const distinct = if (allow_bit and span_diff < 64) distinctTargets(cases[i..end]) else 4;
                if (distinct <= 3 and end - i >= bitTestThreshold(distinct)) {
                    const bit_end = @max(end, tryBitRun(cases, i) orelse end);
                    try runs.append(self.gpa, .{ .cases = cases[i..bit_end], .kind = .bit });
                    i = bit_end;
                } else {
                    try runs.append(self.gpa, .{ .cases = cases[i..end], .kind = .table });
                    i = end;
                }
            } else if (allow_bit) {
                if (tryBitRun(cases, i)) |bit_end| {
                    try runs.append(self.gpa, .{ .cases = cases[i..bit_end], .kind = .bit });
                    i = bit_end;
                } else {
                    try runs.append(self.gpa, .{ .cases = cases[i .. i + 1], .kind = .single });
                    i += 1;
                }
            } else {
                try runs.append(self.gpa, .{ .cases = cases[i .. i + 1], .kind = .single });
                i += 1;
            }
        }
    }

    fn decide(self: *Legalizer, x: Value, default: builder_mod.Target, runs: []const Run) Error!void {
        const b = &self.b;
        const t = b.typeOf(x).?;
        if (runs.len == 0) return b.br(default);
        if (runs.len == 1) switch (runs[0].kind) {
            .table => return self.jumpTable(x, default, runs[0].cases),
            .bit => return self.bitTest(x, default, runs[0].cases),
            .single => {},
        };
        const singles = for (runs) |r| {
            if (r.kind != .single) break false;
        } else true;
        if (singles and runs.len <= 3) {
            for (runs, 0..) |r, k| {
                const c = r.cases[0];
                const hit = try b.icmp(.eq, x, try b.iconstBits(t, c.value));
                if (k + 1 == runs.len) return b.condBr(hit, c.target, default);
                const next = try b.block();
                try b.condBr(hit, c.target, .{ .block = next });
                try b.start(next);
            }
        }
        const mid = runs.len / 2;
        const below = try b.block();
        const above = try b.block();
        try b.condBr(try b.icmp(.ult, x, try b.iconstBits(t, runs[mid].cases[0].value)), .{ .block = below }, .{ .block = above });
        try b.start(below);
        try self.decide(x, default, runs[0..mid]);
        try b.start(above);
        try self.decide(x, default, runs[mid..]);
    }

    fn bitTest(self: *Legalizer, x: Value, default: builder_mod.Target, cases: []const builder_mod.Case) Error!void {
        const b = &self.b;
        const t = b.typeOf(x).?;
        const last_value = cases[cases.len - 1].value;
        const zero_limit: u64 = if (t == .i32) 32 else 64;
        const low_value: u64 = if (last_value < zero_limit) 0 else cases[0].value;
        const span: u64 = last_value - low_value + 1;
        const index = if (low_value == 0) x else try b.binary(.sub, x, try b.iconstBits(t, low_value));
        const test_block = try b.block();
        try b.condBr(try b.icmp(.ult, index, try b.iconstBits(t, span)), .{ .block = test_block }, default);
        try b.start(test_block);
        var unique: [3]builder_mod.Target = undefined;
        var masks: [3]u64 = @splat(0);
        var count: usize = 0;
        for (cases) |c| {
            const slot = for (unique[0..count], 0..) |u, k| {
                if (sameTarget(u, c.target)) break k;
            } else blk: {
                unique[count] = c.target;
                const k = count;
                count += 1;
                break :blk k;
            };
            masks[slot] |= @as(u64, 1) << @intCast(c.value - low_value);
        }
        const use_i32 = t == .i32 and span <= 32;
        const mt: Type = if (use_i32) .i32 else .i64;
        const shift_idx = if (use_i32 or t == .i64) index else try b.convert(.zext, .i64, index);
        for (0..count) |k| {
            const shifted = try b.binary(.lshr, try b.iconstBits(mt, masks[k]), shift_idx);
            const bit = try b.binary(.@"and", shifted, try b.iconstBits(mt, 1));
            const hit = try b.icmp(.ne, bit, try b.iconstBits(mt, 0));
            if (k + 1 == count) return b.condBr(hit, unique[k], default);
            const next = try b.block();
            try b.condBr(hit, unique[k], .{ .block = next });
            try b.start(next);
        }
    }

    fn jumpTable(self: *Legalizer, x: Value, default: builder_mod.Target, cases: []const builder_mod.Case) Error!void {
        const b = &self.b;
        const t = b.typeOf(x).?;
        const low_value = cases[0].value;
        var index = if (t != .i64) try b.convert(.zext, .i64, x) else x;
        if (low_value != 0) index = try b.binary(.sub, index, try b.iconstBits(.i64, low_value));
        const rebased = try self.gpa.alloc(builder_mod.Case, cases.len);
        defer self.gpa.free(rebased);
        for (rebased, cases) |*r, c| r.* = .{ .value = c.value - low_value, .target = c.target };
        try b.switch_(index, default, rebased);
    }

    fn appendOutgoingArg(self: *Legalizer, u: Value) Error!void {
        const ut = self.whole.ty(u);
        if (ut.isVector() and !self.target.keeps(ut)) {
            for (self.lanesOf(u).?) |lane| try self.args.append(self.gpa, try self.outgoingVal(lane, ut.element()));
        } else {
            try self.args.append(self.gpa, try self.outgoing(u));
        }
    }

    fn call(self: *Legalizer, i: Value) Error!void {
        const f = self.f;
        const b = &self.b;
        const o = f.op(i);
        const start = self.args.items.len;
        defer self.args.shrinkRetainingCapacity(start);
        const list = f.operandList(i);
        const indirect = o == .call_indirect or o == .tail_call_indirect;
        for (list[@intFromBool(indirect)..]) |u| try self.appendOutgoingArg(u);
        const args = self.args.items[start..];
        switch (o) {
            .tail_call => return b.tailCall(f.callee(i), args),
            .tail_call_indirect => return b.tailCallIndirect(self.sigs.items[f.extra[f.a(i)]], self.v(list[0]), args),
            else => {},
        }
        const c = if (o == .call) try b.call(f.callee(i), args) else try b.callIndirect(self.sigs.items[f.extra[f.a(i)]], self.v(list[0]), args);
        b.setCallFlags(c, f.callFlags(i));
        const results = self.m.sig(f.callSig(self.m, i)).results;
        var out_k: u32 = 0;
        for (results, 0..) |r, orig_k| {
            const target_inst: Value = if (results.len == 1) i else i + 1 + @as(u32, @intCast(orig_k));
            if (r.ty.isVector() and !self.target.keeps(r.ty)) {
                const at: u32 = @intCast(self.lanes.items.len);
                try self.lanes.ensureUnusedCapacity(self.gpa, r.ty.lanes());
                for (0..r.ty.lanes()) |_| {
                    const raw = b.result(c, out_k);
                    out_k += 1;
                    self.lanes.appendAssumeCapacity(try self.incoming(raw, r.ty.element(), .none));
                }
                self.lane_of.items[target_inst] = at;
                try self.reform(target_inst);
            } else {
                const raw = b.result(c, out_k);
                out_k += 1;
                self.map.items[target_inst] = try self.incoming(raw, r.ty, r.ext);
                if (r.ty.isVector()) try self.reform(target_inst);
            }
        }
    }

    fn outgoingVal(self: *Legalizer, val: Value, t: Type) Error!Value {
        if (t == .i8 or t == .i16) return self.conv(.trunc, t, val);
        return val;
    }

    fn outgoing(self: *Legalizer, u: Value) Error!Value {
        return self.outgoingVal(self.v(u), self.f.ty(u));
    }

    fn incoming(self: *Legalizer, x: Value, t: Type, ext: module_mod.Extension) Error!Value {
        if (t != .i8 and t != .i16) return x;
        return self.conv(if (ext == .sign) .sext else .zext, .i32, x);
    }

    fn natural(t: Type) u3 {
        return @intCast(std.math.log2_int(u8, t.bytes()));
    }

    fn store(self: *Legalizer, i: Value) Error!void {
        const f = self.f;
        return self.storeAs(f.ty(f.a(i)), f.memoryType(i), f.memFlags(i), self.v(f.a(i)), self.v(f.b(i)));
    }

    fn storeAs(self: *Legalizer, vt: Type, memory: Type, flags: MemFlags, value: Value, addr: Value) Error!void {
        const b = &self.b;
        if (memory == vt) {
            if (vt == .i8 or vt == .i16) return b.storeNarrow(value, addr, vt, flags);
            return b.store(value, addr, flags);
        }
        return b.storeNarrow(value, addr, memory, flags);
    }

    fn load(self: *Legalizer, i: Value) Error!Value {
        const f = self.f;
        return self.loadAs(f.ty(i), f.memoryType(i), f.memFlags(i), self.v(f.a(i)));
    }

    fn loadAs(self: *Legalizer, t: Type, memory: Type, flags: MemFlags, addr: Value) Error!Value {
        const b = &self.b;
        switch (t) {
            .i1 => return self.conv(.trunc, .i1, try b.loadNarrow(.i32, .i8, addr, flags)),
            .i8, .i16 => {
                if (memory == t) {
                    var plain = flags;
                    plain.sign = false;
                    return b.loadNarrow(.i32, t, addr, plain);
                }
                return b.loadNarrow(.i32, memory, addr, flags);
            },
            else => return if (memory == t) b.load(t, addr, flags) else b.loadNarrow(t, memory, addr, flags),
        }
    }

    fn compute(self: *Legalizer, i: Value) Error!Value {
        const f = self.f;
        const b = &self.b;
        const o = f.op(i);
        const t = f.ty(i);
        switch (o.family()) {
            .iconst => return b.iconstBits(rep(t), f.iconstValue(i)),
            .fconst => return b.fconstBits(t, f.fconstBits(i)),
            .int_binary => {
                self.promised = f.isGuarded(i);
                return self.intBinary(o, t, self.v(f.a(i)), self.v(f.b(i)));
            },
            .int_unary => return self.intUnary(o, t, self.v(f.a(i))),
            .overflow => return self.overflowOp(o, f.ty(f.a(i)), self.v(f.a(i)), self.v(f.b(i))),
            .icmp => return self.icmp(f.intCond(i), f.ty(f.a(i)), self.v(f.a(i)), self.v(f.b(i))),
            .fcmp => return b.fcmp(f.floatCond(i), self.v(f.a(i)), self.v(f.b(i))),
            .select => {
                const vs = f.operandList(i);
                return self.b.select(self.v(vs[0]), self.v(vs[1]), self.v(vs[2]));
            },
            .convert => {
                self.promised = f.isGuarded(i);
                return self.convert(o, f.ty(f.a(i)), t, self.v(f.a(i)));
            },
            .float_binary => {
                const x = self.v(f.a(i));
                const y = self.v(f.b(i));
                if ((o == .fmin or o == .fmax) and !self.target.nativeAt(o, t)) return self.minMax(o, t, x, y);
                if (o == .fcopysign and !self.target.nativeAt(o, t)) return self.copySign(t, x, y);
                return b.binary(o, x, y);
            },
            .float_unary => return b.unary(o, self.v(f.a(i))),
            .fma => {
                const vs = f.operandList(i);
                const x = self.v(vs[0]);
                const y = self.v(vs[1]);
                const z = self.v(vs[2]);
                if (self.target.nativeAt(.fma, t)) return b.fma(x, y, z);
                return b.call(try self.runtimeSymbol(if (t == .f32) .fmaf else .fma), &.{ x, y, z });
            },
            .slot_addr => return self.slotAddr(i),
            .symbol_addr => return b.symbolAddr(f.a(i)),
            .tls_addr => return b.tlsAddr(f.a(i)),
            .frame_addr => return b.frameAddr(),
            .ptr_add => return b.ptrAdd(self.v(f.a(i)), self.v(f.b(i))),
            .load => return self.load(i),
            .atomic_rmw => return self.atomicRmw(i),
            .cmpxchg => {
                const vs = f.operandList(i);
                const flags: op_mod.CasFlags = @bitCast(f.aux(i));
                const p = self.v(vs[0]);
                if (t == .i8 or t == .i16) {
                    const e = try self.conv(.trunc, t, self.v(vs[1]));
                    const r = try self.conv(.trunc, t, self.v(vs[2]));
                    return self.conv(.zext, .i32, try b.cmpxchg(p, e, r, flags.success, flags.failure));
                }
                return b.cmpxchg(p, self.v(vs[1]), self.v(vs[2]), flags.success, flags.failure);
            },
            else => unreachable,
        }
    }

    fn isConstant(self: *const Legalizer, x: Value) bool {
        return self.b.insts.items(.op)[x] == .iconst;
    }

    fn commutative(o: Op) bool {
        return switch (o) {
            .add, .mul, .@"and", .@"or", .xor, .umulh, .smulh, .uaddo, .saddo, .umulo, .smulo, .uadd_sat, .sadd_sat, .smin, .smax, .umin, .umax => true,
            else => false,
        };
    }

    fn intBinary(self: *Legalizer, o: Op, t: Type, x0: Value, y0: Value) Error!Value {
        const b = &self.b;
        const swap = commutative(o) and self.isConstant(x0) and !self.isConstant(y0);
        const x = if (swap) y0 else x0;
        const y = if (swap) x0 else y0;
        if (self.target.nativeAt(o, t)) {
            if (op_mod.guardable(o)) return self.division(o, t, x, y);
            return b.binary(o, x, y);
        }
        if (t == .i32 or t == .i64) return self.wideBinary(o, t, x, y);
        const n = t.bits();
        switch (o) {
            .add, .sub, .mul, .@"and", .@"or", .xor => return self.back(try self.bin(o, try self.loose(x, t), try self.loose(y, t)), t),
            .shl, .lshr, .ashr => {
                const c = try self.bin(.@"and", try self.loose(y, t), try self.int(.i32, n - 1));
                const z = switch (o) {
                    .shl => try self.loose(x, t),
                    .lshr => try self.zx(x, t),
                    else => try self.sx(x, t),
                };
                return self.back(try self.bin(o, z, c), t);
            },
            .rotl, .rotr => {
                const c = try self.bin(.@"and", try self.loose(y, t), try self.int(.i32, n - 1));
                const z = try self.zx(x, t);
                const rest = try self.bin(.sub, try self.int(.i32, n), c);
                const first: Op = if (o == .rotl) .shl else .lshr;
                const second: Op = if (o == .rotl) .lshr else .shl;
                return self.back(try self.bin(.@"or", try self.bin(first, z, c), try self.bin(second, z, rest)), t);
            },
            .umulh => return self.back(try self.bin(.lshr, try self.bin(.mul, try self.zx(x, t), try self.zx(y, t)), try self.int(.i32, n)), t),
            .smulh => return self.back(try self.bin(.ashr, try self.bin(.mul, try self.sx(x, t), try self.sx(y, t)), try self.int(.i32, n)), t),
            .udiv, .urem => return self.back(try self.division(o, t, try self.zx(x, t), try self.zx(y, t)), t),
            .sdiv, .srem => return self.back(try self.division(o, t, try self.sx(x, t), try self.sx(y, t)), t),
            .uadd_sat, .usub_sat => {
                const wx = try self.zx(x, t);
                const wy = try self.zx(y, t);
                if (o == .usub_sat) return self.back(try b.select(try b.icmp(.ult, wx, wy), try self.int(.i32, 0), try self.bin(.sub, wx, wy)), t);
                const max = try self.int(.i32, @intCast(t.mask()));
                const s = try self.bin(.add, wx, wy);
                return self.back(try b.select(try b.icmp(.ugt, s, max), max, s), t);
            },
            .sadd_sat, .ssub_sat => {
                const p = try self.bin(if (o == .sadd_sat) .add else .sub, try self.sx(x, t), try self.sx(y, t));
                const max = try self.int(.i32, @intCast(t.mask() >> 1));
                const min = try self.int(.i32, -@as(i128, @intCast(t.mask() >> 1)) - 1);
                const low = try b.select(try b.icmp(.slt, p, min), min, p);
                return self.back(try b.select(try b.icmp(.sgt, low, max), max, low), t);
            },
            .umin, .umax => {
                const wx = try self.zx(x, t);
                const wy = try self.zx(y, t);
                return self.back(try b.select(try b.icmp(if (o == .umin) .ult else .ugt, wx, wy), wx, wy), t);
            },
            .smin, .smax => {
                const wx = try self.sx(x, t);
                const wy = try self.sx(y, t);
                return self.back(try b.select(try b.icmp(if (o == .smin) .slt else .sgt, wx, wy), wx, wy), t);
            },
            else => unreachable,
        }
    }

    fn wideBinary(self: *Legalizer, o: Op, t: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        switch (o) {
            .rotl, .rotr => {
                const other: Op = if (o == .rotl) .rotr else .rotl;
                if (self.target.nativeAt(other, t)) return b.binary(other, x, try self.bin(.sub, try self.int(t, 0), y));
                const m = try self.int(t, t.bits() - 1);
                const c = try self.bin(.@"and", y, m);
                const rest = try self.bin(.@"and", try self.bin(.sub, try self.int(t, 0), c), m);
                const first: Op = if (o == .rotl) .shl else .lshr;
                const second: Op = if (o == .rotl) .lshr else .shl;
                return self.bin(.@"or", try self.bin(first, x, c), try self.bin(second, x, rest));
            },
            .umulh, .smulh => {
                std.debug.assert(t == .i32);
                const ext: Op = if (o == .umulh) .zext else .sext;
                const p = try self.bin(.mul, try self.conv(ext, .i64, x), try self.conv(ext, .i64, y));
                return self.conv(.trunc, .i32, try self.bin(if (o == .umulh) .lshr else .ashr, p, try self.int(.i64, 32)));
            },
            .uadd_sat => return b.select(try self.overflowOp(.uaddo, t, x, y), try b.iconstBits(t, t.mask()), try self.bin(.add, x, y)),
            .usub_sat => return b.select(try self.icmp(.ult, t, x, y), try self.int(t, 0), try self.bin(.sub, x, y)),
            .sadd_sat, .ssub_sat => {
                const wrapped = try self.bin(if (o == .sadd_sat) .add else .sub, x, y);
                const over = try self.overflowOp(if (o == .sadd_sat) .saddo else .ssubo, t, x, y);
                const limit = try self.bin(.xor, try self.bin(.ashr, x, try self.int(t, t.bits() - 1)), try b.iconstBits(t, t.mask() >> 1));
                return b.select(over, limit, wrapped);
            },
            .smin => return b.select(try self.icmp(.slt, t, x, y), x, y),
            .smax => return b.select(try self.icmp(.sgt, t, x, y), x, y),
            .umin => return b.select(try self.icmp(.ult, t, x, y), x, y),
            .umax => return b.select(try self.icmp(.ugt, t, x, y), x, y),
            else => unreachable,
        }
    }

    fn division(self: *Legalizer, o: Op, t: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        const w = b.typeOf(x).?;
        if (self.promised) return b.guardedBinary(o, x, y);
        if (self.known(y)) |d| {
            if (d != 0 and d != w.mask()) return b.guardedBinary(o, x, y);
        }
        try self.trapIf(try b.icmp(.eq, y, try self.int(w, 0)), .divide_by_zero);
        switch (o) {
            .sdiv => {
                const min = try self.int(w, -(@as(i128, 1) << @intCast(t.bits() - 1)));
                const overflow = try self.bin(.@"and", try b.icmp(.eq, x, min), try b.icmp(.eq, y, try self.int(w, -1)));
                try self.trapIf(overflow, .signed_overflow);
                return b.guardedBinary(o, x, y);
            },
            .srem => {
                const minus_one = try b.icmp(.eq, y, try self.int(w, -1));
                return b.guardedBinary(o, x, try self.b.select(minus_one, try self.int(w, 1), y));
            },
            else => return b.guardedBinary(o, x, y),
        }
    }

    fn intUnary(self: *Legalizer, o: Op, t: Type, x: Value) Error!Value {
        if (self.target.nativeAt(o, t)) return self.b.unary(o, x);
        const n = t.bits();
        return switch (o) {
            .clz => self.back(try self.bin(.sub, try self.b.unary(.clz, try self.zx(x, t)), try self.int(.i32, 32 - n)), t),
            .ctz => self.back(try self.b.unary(.ctz, try self.bin(.@"or", try self.zx(x, t), try self.int(.i32, @as(i128, 1) << @intCast(n)))), t),
            .popcnt => self.back(try self.b.unary(.popcnt, try self.zx(x, t)), t),
            .bswap => self.bin(.lshr, try self.b.unary(.bswap, try self.zx(x, t)), try self.int(.i32, 32 - n)),
            else => unreachable,
        };
    }

    fn overflowOp(self: *Legalizer, o: Op, t: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        if (self.target.nativeAt(o, t)) {
            if (commutative(o) and self.isConstant(x) and !self.isConstant(y)) return b.binary(o, y, x);
            return b.binary(o, x, y);
        }
        if (t == .i64) {
            if (o == .umulo) return b.icmp(.ne, try self.bin(.umulh, x, y), try self.int(.i64, 0));
            std.debug.assert(o == .smulo);
            const low = try self.bin(.mul, x, y);
            return b.icmp(.ne, try self.bin(.smulh, x, y), try self.bin(.ashr, low, try self.int(.i64, 63)));
        }
        if (t == .i32) {
            const ext: Op = if (o == .umulo) .zext else .sext;
            const p = try self.bin(.mul, try self.conv(ext, .i64, x), try self.conv(ext, .i64, y));
            if (o == .umulo) return b.icmp(.ugt, p, try self.int(.i64, 0xffffffff));
            std.debug.assert(o == .smulo);
            return b.icmp(.ne, p, try self.conv(.sext, .i64, try self.conv(.trunc, .i32, p)));
        }
        const n = t.bits();
        return switch (o) {
            .uaddo => b.icmp(.ugt, try self.bin(.add, try self.zx(x, t), try self.zx(y, t)), try self.int(.i32, @intCast(t.mask()))),
            .usubo => b.icmp(.ult, try self.zx(x, t), try self.zx(y, t)),
            .umulo => b.icmp(.ugt, try self.bin(.mul, try self.zx(x, t), try self.zx(y, t)), try self.int(.i32, @intCast(t.mask()))),
            .saddo, .ssubo, .smulo => blk: {
                const arith: Op = switch (o) {
                    .saddo => .add,
                    .ssubo => .sub,
                    else => .mul,
                };
                const p = try self.bin(arith, try self.sx(x, t), try self.sx(y, t));
                break :blk b.icmp(.ne, p, try self.signIn(p, n));
            },
            else => unreachable,
        };
    }

    fn icmp(self: *Legalizer, c: op_mod.IntCond, t: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        if (self.target.nativeAt(.icmp, t)) {
            if (self.isConstant(x) and !self.isConstant(y)) return b.icmp(c.swapped(), y, x);
            return b.icmp(c, x, y);
        }
        const signed = switch (c) {
            .slt, .sle, .sgt, .sge => true,
            else => false,
        };
        if (signed) return b.icmp(c, try self.sx(x, t), try self.sx(y, t));
        return b.icmp(c, try self.zx(x, t), try self.zx(y, t));
    }

    fn convert(self: *Legalizer, o: Op, from: Type, to: Type, x: Value) Error!Value {
        const b = &self.b;
        const values = self.target.values;
        switch (o) {
            .zext, .sext => {
                if (legal.has(values, from) and legal.has(values, to)) return self.conv(o, to, x);
                const e = if (o == .zext) try self.zx(x, from) else try self.sx(x, from);
                if (to == .i64 and b.typeOf(e).? != .i64) return self.conv(o, .i64, e);
                return e;
            },
            .trunc => {
                if (to == .i1) return self.conv(.trunc, .i1, x);
                if (legal.has(values, to)) return self.conv(.trunc, to, x);
                if (from == .i64) return self.conv(.trunc, .i32, x);
                return x;
            },
            .sitofp => return self.conv(o, to, if (from == .i32 or from == .i64) x else try self.sx(x, from)),
            .uitofp => {
                if (from == .i32 or from == .i64) return unsignedToFloat(&self.b, self.target, to, x);
                return self.conv(o, to, try self.zx(x, from));
            },
            .fptosi, .fptoui => {
                const signed = o == .fptosi;
                if (self.promised) return self.back(try self.exact(signed, rep(if (to == .i1) .i32 else to), x), to);
                const valid = try self.inRange(from, signed, to.bits(), x);
                try self.trapIf(try self.bin(.xor, valid, try self.int(.i1, 1)), .float_to_int);
                return self.back(try self.exact(signed, rep(if (to == .i1) .i32 else to), x), to);
            },
            .fptosi_sat, .fptoui_sat => {
                const signed = o == .fptosi_sat;
                if (to == .i32 or to == .i64) return self.saturate(o, signed, from, to, x);
                const r = try self.saturate(o, signed, from, .i32, x);
                const max = try self.int(.i32, if (signed) @as(i128, @intCast(to.mask() >> 1)) else @as(i128, @intCast(to.mask())));
                if (!signed) return self.back(try self.b.select(try b.icmp(.ugt, r, max), max, r), to);
                const min = try self.int(.i32, -(@as(i128, 1) << @intCast(to.bits() - 1)));
                const low = try self.b.select(try b.icmp(.slt, r, min), min, r);
                return self.back(try self.b.select(try b.icmp(.sgt, low, max), max, low), to);
            },
            else => return self.conv(o, to, x),
        }
    }

    fn inRange(self: *Legalizer, ft: Type, signed: bool, n: u32, x: Value) Error!Value {
        const b = &self.b;
        const top: f64 = std.math.ldexp(@as(f64, 1), @intCast(if (signed) n - 1 else n));
        const upper = try b.fcmp(.olt, x, try b.fconst(ft, top));
        const significand: u32 = if (ft == .f32) 24 else 53;
        const lower = if (!signed)
            try b.fcmp(.ogt, x, try b.fconst(ft, -1))
        else if (n <= significand)
            try b.fcmp(.ogt, x, try b.fconst(ft, -top - 1))
        else
            try b.fcmp(.oge, x, try b.fconst(ft, -top));
        return self.bin(.@"and", upper, lower);
    }

    fn exact(self: *Legalizer, signed: bool, w: Type, x: Value) Error!Value {
        const b = &self.b;
        if (signed) return b.guardedConvert(.fptosi, w, x);
        if (self.target.nativeAt(.fptoui, w)) return b.guardedConvert(.fptoui, w, x);
        std.debug.assert(w == .i64);
        const ft = b.typeOf(x).?;
        const half = try b.fconst(ft, std.math.ldexp(@as(f64, 1), 63));
        const big = try b.fcmp(.oge, x, half);
        const shifted = try self.b.select(big, try b.binary(.fsub, x, half), x);
        const c = try b.guardedConvert(.fptosi, .i64, shifted);
        return self.b.select(big, try self.bin(.xor, c, try self.int(.i64, std.math.minInt(i64))), c);
    }

    fn saturate(self: *Legalizer, o: Op, signed: bool, ft: Type, w: Type, x: Value) Error!Value {
        const b = &self.b;
        if (self.target.nativeAt(o, w)) return self.conv(o, w, x);
        const valid = try self.inRange(ft, signed, w.bits(), x);
        const zero = try b.fconst(ft, 0);
        const c = try self.exact(signed, w, try self.b.select(valid, x, zero));
        const min = try self.int(w, if (signed) -(@as(i128, 1) << @intCast(w.bits() - 1)) else 0);
        const max = try b.iconstBits(w, if (signed) w.mask() >> 1 else w.mask());
        const clamped = try self.b.select(try b.fcmp(.olt, x, zero), min, max);
        const r = try self.b.select(valid, c, clamped);
        return self.b.select(try b.fcmp(.uno, x, x), try self.int(w, 0), r);
    }

    fn copySign(self: *Legalizer, t: Type, x: Value, y: Value) Error!Value {
        const it: Type = if (t == .f32) .i32 else .i64;
        const sign = try self.b.iconstBits(it, @as(u64, 1) << @intCast(it.bits() - 1));
        const rest = try self.b.iconstBits(it, (@as(u64, 1) << @intCast(it.bits() - 1)) - 1);
        const magnitude = try self.bin(.@"and", try self.conv(.bitcast, it, x), rest);
        return self.conv(.bitcast, t, try self.bin(.@"or", magnitude, try self.bin(.@"and", try self.conv(.bitcast, it, y), sign)));
    }

    fn minMax(self: *Legalizer, o: Op, t: Type, x: Value, y: Value) Error!Value {
        const b = &self.b;
        const it: Type = if (t == .f32) .i32 else .i64;
        const cond: op_mod.FloatCond = if (o == .fmin) .olt else .ogt;
        const one = try b.select(try b.fcmp(cond, x, y), x, y);
        const other = try b.select(try b.fcmp(cond, y, x), y, x);
        const bits = try self.bin(if (o == .fmin) .@"or" else .@"and", try self.conv(.bitcast, it, one), try self.conv(.bitcast, it, other));
        const r = try self.conv(.bitcast, t, bits);
        return b.select(try b.fcmp(.uno, x, y), try b.binary(.fadd, x, y), r);
    }

    fn atomicRmw(self: *Legalizer, i: Value) Error!Value {
        const f = self.f;
        const b = &self.b;
        const t = f.ty(i);
        const flags: op_mod.RmwFlags = @bitCast(f.aux(i));
        const p = self.v(f.a(i));
        const x = self.v(f.b(i));
        const narrow = t == .i8 or t == .i16;
        if (self.target.rmw & (@as(legal.Rmws, 1) << @backingInt(flags.rmw)) != 0) {
            if (!narrow) return b.atomicRmw(flags.rmw, flags.ordering, p, x);
            return self.conv(.zext, .i32, try b.atomicRmw(flags.rmw, flags.ordering, p, try self.conv(.trunc, t, x)));
        }
        const w = rep(t);
        const relaxed: MemFlags = .{ .align_log2 = natural(t), .ordering = .relaxed };
        const first = if (narrow) try b.loadNarrow(.i32, t, p, relaxed) else try b.load(t, p, relaxed);
        const loop = try b.block();
        const done = try b.block();
        try b.br(.{ .block = loop, .args = &.{first} });
        try b.start(loop);
        const old = try b.param(w);
        const new = try self.rmwValue(flags.rmw, t, old, x);
        const expected = if (narrow) try self.conv(.trunc, t, old) else old;
        const replacement = if (narrow) try self.conv(.trunc, t, new) else new;
        const failure: Ordering = switch (flags.ordering) {
            .acquire, .acq_rel => .acquire,
            .seq_cst => .seq_cst,
            else => .relaxed,
        };
        const seen = try b.cmpxchg(p, expected, replacement, flags.ordering, failure);
        const prev = if (narrow) try self.conv(.zext, .i32, seen) else seen;
        try b.condBr(try b.icmp(.eq, prev, old), .{ .block = done, .args = &.{prev} }, .{ .block = loop, .args = &.{prev} });
        try b.start(done);
        return b.param(w);
    }

    fn rmwValue(self: *Legalizer, r: Rmw, t: Type, old: Value, x: Value) Error!Value {
        const b = &self.b;
        return switch (r) {
            .xchg => x,
            .add => self.bin(.add, old, x),
            .sub => self.bin(.sub, old, x),
            .@"and" => self.bin(.@"and", old, x),
            .@"or" => self.bin(.@"or", old, x),
            .xor => self.bin(.xor, old, x),
            .nand => self.bin(.xor, try self.bin(.@"and", old, x), try self.int(rep(t), -1)),
            .umin, .umax => self.b.select(try b.icmp(if (r == .umin) .ult else .ugt, old, try self.zx(x, t)), old, x),
            .smin, .smax => self.b.select(try b.icmp(if (r == .smin) .slt else .sgt, try self.sx(old, t), try self.sx(x, t)), old, x),
            _ => unreachable,
        };
    }

    const Place = struct { slot: u32, off: u64 };

    fn place(f: *const Function, ptr: Value) Place {
        var at = ptr;
        var off: u64 = 0;
        while (f.op(at) == .ptr_add and f.op(f.b(at)) == .iconst) {
            off +%= f.iconstValue(f.b(at));
            at = f.a(at);
        }
        return .{ .slot = if (f.op(at) == .slot_addr) f.a(at) else none, .off = off };
    }

    fn inPlace(f: *const Function, dst: Value, src: Value, len: Value) bool {
        if (f.op(len) != .iconst) return false;
        const d = place(f, dst);
        const s = place(f, src);
        if (d.slot == none or d.slot != s.slot or d.off != s.off) return false;
        const end = std.math.add(u64, d.off, f.iconstValue(len)) catch return false;
        return end <= f.slots[d.slot].size;
    }

    fn memoryCall(self: *Legalizer, runtime: Runtime, dst: Value, source: Value, len: Value) Error!void {
        const sym = try self.runtimeSymbol(runtime);
        const sig = self.out.sig(self.out.symbol(sym).sig);
        const size = if (sig.params[2].ty == .i32) try self.b.convert(.trunc, .i32, len) else len;
        _ = try self.b.call(sym, &.{ dst, source, size });
    }

    fn memoryOp(self: *Legalizer, i: Value) Error!void {
        const f = self.f;
        const b = &self.b;
        const vs = f.operandList(i);
        const flags = f.memFlags(i);
        if (f.op(i) == .mem_copy and !flags.@"volatile" and inPlace(f, vs[0], vs[1], vs[2])) return;
        const len = vs[2];
        const dst = self.v(vs[0]);
        const constant: ?u64 = if (f.op(len) == .iconst) f.iconstValue(len) else null;
        const most = if (self.widestMove() >= 16)
            @max(self.target.copy_inline_max, if (f.op(i) == .mem_set) @as(u64, 256) else @as(u64, 128))
        else
            self.target.copy_inline_max;
        if (constant) |n| if (n <= most) {
            const chunk: MemFlags = .{ .@"volatile" = flags.@"volatile" };
            if (f.op(i) == .mem_copy) {
                const src = self.v(vs[1]);
                const start = self.args.items.len;
                defer self.args.shrinkRetainingCapacity(start);
                var off: u64 = 0;
                while (off < n) {
                    const size = self.piece(n - off);
                    const at = try self.offset(src, off);
                    try self.moved(vs[1], at, off);
                    try self.args.append(self.gpa, switch (size) {
                        16, 32, 64 => try b.load(.vector(.i64, @intCast(size / 8)), at, chunk),
                        8 => try b.load(.i64, at, chunk),
                        4 => try b.load(.i32, at, chunk),
                        2 => try b.loadNarrow(.i32, .i16, at, chunk),
                        else => try b.loadNarrow(.i32, .i8, at, chunk),
                    });
                    off += size;
                }
                off = 0;
                var k: usize = start;
                while (off < n) : (k += 1) {
                    const size = self.piece(n - off);
                    const at = try self.offset(dst, off);
                    try self.moved(vs[0], at, off);
                    const piece_value = self.args.items[k];
                    switch (size) {
                        16, 32, 64, 8, 4 => try b.store(piece_value, at, chunk),
                        2 => try b.storeNarrow(piece_value, at, .i16, chunk),
                        else => try b.storeNarrow(piece_value, at, .i8, chunk),
                    }
                    off += size;
                }
                return;
            }
            if (n == 0) return;
            const byte = try self.conv(.zext, .i64, try self.bin(.@"and", try self.loose(self.v(vs[1]), f.ty(vs[1])), try self.int(.i32, 0xff)));
            var pattern = byte;
            var shift: u32 = 8;
            while (shift < 64) : (shift *= 2) pattern = try self.bin(.@"or", pattern, try self.bin(.shl, pattern, try self.int(.i64, shift)));
            var splats: [4]Value = @splat(none);
            var off: u64 = 0;
            while (off < n) {
                const size = self.piece(n - off);
                const at = try self.offset(dst, off);
                try self.moved(vs[0], at, off);
                switch (size) {
                    16, 32, 64 => {
                        const k = std.math.log2_int(u64, size) - 4;
                        if (splats[k] == none) splats[k] = try b.splat(.vector(.i64, @intCast(size / 8)), pattern);
                        try b.store(splats[k], at, chunk);
                    },
                    8 => try b.store(pattern, at, chunk),
                    4 => try b.storeNarrow(pattern, at, .i32, chunk),
                    2 => try b.storeNarrow(pattern, at, .i16, chunk),
                    else => try b.storeNarrow(pattern, at, .i8, chunk),
                }
                off += size;
            }
            return;
        };
        if (constant) |n| if (self.knownCopy(f, i, n)) |source| {
            try self.memoryCall(.memset, dst, try self.int(.i32, 0), self.v(len));
            const chunk: MemFlags = .{};
            var off: u64 = 0;
            while (off < n) {
                const size: u64 = if (n - off >= 8) 8 else if (n - off >= 4) 4 else if (n - off >= 2) 2 else 1;
                const word = source.word(off, size);
                if (word != 0) {
                    const at = try self.offset(dst, off);
                    try self.moved(vs[0], at, off);
                    switch (size) {
                        8 => try b.store(try self.int(.i64, word), at, chunk),
                        4 => try b.store(try self.int(.i32, word), at, chunk),
                        2 => try b.storeNarrow(try self.int(.i32, word), at, .i16, chunk),
                        else => try b.storeNarrow(try self.int(.i32, word), at, .i8, chunk),
                    }
                }
                off += size;
            }
            return;
        };
        if (f.op(i) == .mem_copy) {
            try self.memoryCall(if (flags.sign) .memcpy else .memmove, dst, self.v(vs[1]), self.v(len));
        } else {
            try self.memoryCall(.memset, dst, try self.loose(self.v(vs[1]), f.ty(vs[1])), self.v(len));
        }
    }

    const KnownBytes = struct {
        bytes: []const u8,
        skip: u64,

        fn word(self: KnownBytes, off: u64, size: u64) u64 {
            std.debug.assert(size <= 8);
            var w: u64 = 0;
            const len: usize = @intCast(size);
            for (0..len) |k| {
                const at = self.skip + off + k;
                if (at < self.bytes.len) w |= @as(u64, self.bytes[@intCast(at)]) << @intCast(8 * k);
            }
            return w;
        }
    };

    fn knownCopy(self: *const Legalizer, f: *const Function, i: Value, n: u64) ?KnownBytes {
        if (f.op(i) != .mem_copy or f.memFlags(i).@"volatile") return null;
        var addr = f.operandList(i)[1];
        var skip: u64 = 0;
        if (f.op(addr) == .ptr_add) {
            if (f.op(f.b(addr)) != .iconst) return null;
            skip = f.iconstValue(f.b(addr));
            addr = f.a(addr);
        }
        if (f.op(addr) != .symbol_addr) return null;
        const sym = self.m.symbol(f.a(addr));
        if (sym.kind != .data or sym.def == none) return null;
        const d = self.m.data.items[sym.def];
        if (d.writable or skip > d.size or n > d.size - skip) return null;
        for (d.relocs) |r| if (r.offset + 8 > skip and r.offset < skip + n) return null;
        const bytes: KnownBytes = .{ .bytes = d.bytes, .skip = skip };
        var stores: u64 = 0;
        var off: u64 = 0;
        while (off < n) : (off += 8) {
            if (bytes.word(off, @min(8, n - off)) != 0) stores += 1;
            if (stores > 64 or stores * 32 > n) return null;
        }
        return bytes;
    }

    fn moves(self: *const Legalizer, lanes: u8) bool {
        const t: Type = .vector(.i64, lanes);
        return self.target.keeps(t) and self.target.nativeAt(.load, t) and self.target.nativeAt(.store, t) and self.target.nativeAt(.splat, t);
    }

    fn widestMove(self: *const Legalizer) u64 {
        for ([_]u8{ 8, 4, 2 }) |lanes| if (self.moves(lanes)) return @as(u64, lanes) * 8;
        return 8;
    }

    fn piece(self: *const Legalizer, rest: u64) u64 {
        for ([_]u8{ 8, 4, 2 }) |lanes| if (rest >= @as(u64, lanes) * 8 and self.moves(lanes)) return @as(u64, lanes) * 8;
        return if (rest >= 8) 8 else if (rest >= 4) 4 else if (rest >= 2) 2 else 1;
    }

    fn neededRuntime(self: *const Legalizer, f: *const Function, i: Value) ?Runtime {
        const o = f.op(i);
        switch (o) {
            .mem_copy, .mem_set => {
                const vs = f.operandList(i);
                if (o == .mem_copy and !f.memFlags(i).@"volatile" and inPlace(f, vs[0], vs[1], vs[2])) return null;
                const len = vs[2];
                const constant: ?u64 = if (f.op(len) == .iconst) f.iconstValue(len) else null;
                const most = if (self.widestMove() >= 16)
                    @max(self.target.copy_inline_max, if (o == .mem_set) @as(u64, 256) else @as(u64, 128))
                else
                    self.target.copy_inline_max;
                if (constant) |n| if (n <= most) return null;
                if (o == .mem_set) return .memset;
                if (constant) |n| if (self.knownCopy(f, i, n) != null) return .memset;
                return if (f.memFlags(i).sign) .memcpy else .memmove;
            },
            .fma => {
                const t = f.ty(i);
                const e = t.element();
                if (t.isVector()) {
                    if (self.target.keeps(t) and self.target.nativeAt(.fma, t)) return null;
                    if (self.target.nativeAt(.fma, e)) return null;
                } else {
                    if (self.target.nativeAt(.fma, t)) return null;
                }
                return if (e == .f32) .fmaf else .fma;
            },
            else => return null,
        }
    }

    fn predeclareRuntime(self: *Legalizer, symbols: []const SymbolId) Error!void {
        const all_mask: u8 = (@as(u8, 1) << @typeInfo(Runtime).@"enum".field_names.len) - 1;
        var resolved_mask: u8 = 0;
        for (self.runtime, 0..) |id, k| {
            if (id != none) resolved_mask |= @as(u8, 1) << @intCast(k);
        }
        if (self.target.nativeAt(.fma, .f64)) resolved_mask |= @as(u8, 1) << @backingInt(Runtime.fma);
        if (self.target.nativeAt(.fma, .f32)) resolved_mask |= @as(u8, 1) << @backingInt(Runtime.fmaf);
        const fma_bits: u8 = (@as(u8, 1) << @backingInt(Runtime.fma)) | (@as(u8, 1) << @backingInt(Runtime.fmaf));
        const check_fma = (resolved_mask & fma_bits) != fma_bits;

        for (symbols) |k| {
            if (resolved_mask == all_mask) return;
            const f = &self.m.bodies.items[self.m.symbols.items[k].def];
            var candidate = false;
            for (f.insts.items(.op)) |o| {
                if (o == .mem_copy or o == .mem_set or (check_fma and o == .fma)) {
                    candidate = true;
                    break;
                }
            }
            if (!candidate) continue;
            try self.reversePostorder(f);
            try self.prepareErased(f);
            for (self.order.items) |ob| {
                const blk = f.blocks[ob];
                for (blk.first..blk.end()) |n| {
                    const i: Value = @intCast(n);
                    if (self.erased.items.len != 0 and self.erased.items[i]) continue;
                    const r = self.neededRuntime(f, i) orelse continue;
                    const bit = @as(u8, 1) << @backingInt(r);
                    if (resolved_mask & bit != 0) continue;
                    _ = try self.runtimeSymbol(r);
                    resolved_mask |= bit;
                    if (resolved_mask == all_mask) return;
                }
            }
        }
    }

    fn offset(self: *Legalizer, p: Value, off: u64) Error!Value {
        if (off == 0) return p;
        return self.b.ptrAdd(p, try self.int(.i64, off));
    }
};

pub const Outcome = union(enum) {
    legalized,
    refused: Refusal,
};

pub fn module(gpa: Allocator, target: *const Target, m: *const Module, out: *Module) Error!Outcome {
    return moduleOn(gpa, target, m, out, Serial{});
}

pub fn moduleReleasing(gpa: Allocator, target: *const Target, m: *Module, out: *Module) Error!Outcome {
    return moduleOnTrackedReleasing(gpa, target, m, out, null, Serial{});
}

const Serial = struct {
    pub fn workers(_: Serial, _: usize) usize {
        return 1;
    }

    pub fn allocator(_: Serial) Allocator {
        unreachable;
    }

    pub fn run(_: Serial, count: usize, ctx: anytype) void {
        for (0..count) |i| ctx.work(0, i);
    }
};

const Slot = union(enum) {
    deferred,
    built: struct { func: Function, changed: bool },
    failed: Error,
    defined,
};

const Fan = struct {
    forks: []Legalizer,
    m: *const Module,
    out: *const Module,
    symbols: []const SymbolId,
    order: []const usize,
    slots: []Slot,
    track: bool,
    release_bodies: ?[]Function = null,
    release_gpa: ?Allocator = null,

    pub fn work(self: Fan, worker: usize, pos: usize) void {
        const i = self.order[pos];
        const k = self.symbols[i];
        const def = self.m.symbols.items[k].def;
        const f = &self.m.bodies.items[def];
        self.slots[i] = if (self.forks[worker].function(k, f)) |built| blk: {
            const changed = if (self.track) !built.eql(self.out, f, self.m) else true;
            if (self.release_bodies) |bodies| {
                bodies[def].release(self.release_gpa.?);
            }
            break :blk .{ .built = .{ .func = built, .changed = changed } };
        } else |err| switch (err) {
            error.RuntimeSymbolDeferred => .deferred,
            else => .{ .failed = err },
        };
    }
};

pub fn moduleOn(gpa: Allocator, target: *const Target, m: *const Module, out: *Module, pool: anytype) Error!Outcome {
    return moduleOnTracked(gpa, target, m, out, null, pool);
}

pub fn moduleOnTracked(gpa: Allocator, target: *const Target, m: *const Module, out: *Module, changed_defs: ?*std.ArrayList(u32), pool: anytype) Error!Outcome {
    return moduleOnTrackedInner(gpa, target, m, null, out, changed_defs, pool);
}

pub fn moduleOnTrackedReleasing(gpa: Allocator, target: *const Target, m: *Module, out: *Module, changed_defs: ?*std.ArrayList(u32), pool: anytype) Error!Outcome {
    return moduleOnTrackedInner(gpa, target, m, m, out, changed_defs, pool);
}

fn moduleOnTrackedInner(gpa: Allocator, target: *const Target, m: *const Module, releasable: ?*Module, out: *Module, changed_defs: ?*std.ArrayList(u32), pool: anytype) Error!Outcome {
    var l = Legalizer.init(gpa, target, m, out);
    defer l.deinit();
    try l.declare();
    var symbols: std.ArrayList(SymbolId) = .empty;
    defer symbols.deinit(gpa);
    for (m.symbols.items, 0..) |s, k| {
        if (s.kind == .function and s.def != none) try symbols.append(gpa, @intCast(k));
    }
    const slots = try gpa.alloc(Slot, symbols.items.len);
    defer {
        for (slots) |*slot| if (slot.* == .built) slot.built.func.deinit(gpa);
        gpa.free(slots);
    }
    @memset(slots, .deferred);
    const track = changed_defs != null;
    const can_release_par = if (releasable) |rm| rm.gpa.ptr == gpa.ptr and rm.gpa.vtable == gpa.vtable else false;
    const workers = pool.workers(symbols.items.len);
    if (workers > 1) {
        l.predeclareRuntime(symbols.items) catch |err| switch (err) {
            error.RuntimeSymbol => return .{ .refused = l.refused.? },
            else => return err,
        };
        const order = try gpa.alloc(usize, symbols.items.len);
        defer gpa.free(order);
        for (order, 0..) |*slot, idx| slot.* = idx;
        const SortCtx = struct {
            m: *const Module,
            symbols: []const SymbolId,
            fn less(ctx: @This(), a: usize, b: usize) bool {
                const ca = ctx.m.bodies.items[ctx.m.symbols.items[ctx.symbols[a]].def].instCount();
                const cb = ctx.m.bodies.items[ctx.m.symbols.items[ctx.symbols[b]].def].instCount();
                if (ca != cb) return ca > cb;
                return a < b;
            }
        };
        std.mem.sort(usize, order, SortCtx{ .m = m, .symbols = symbols.items }, SortCtx.less);
        const wa = pool.allocator();
        const forks = try gpa.alloc(Legalizer, workers);
        var made: usize = 0;
        defer {
            for (forks[0..made]) |*w| w.deinit();
            gpa.free(forks);
        }
        while (made < workers) : (made += 1) forks[made] = try l.fork(wa);
        pool.run(symbols.items.len, Fan{
            .forks = forks,
            .m = m,
            .out = out,
            .symbols = symbols.items,
            .order = order,
            .slots = slots,
            .track = track,
            .release_bodies = if (can_release_par) releasable.?.bodies.items else null,
            .release_gpa = if (can_release_par) wa else null,
        });
    }
    for (symbols.items, slots) |k, *slot| {
        var changed = true;
        var f = switch (slot.*) {
            .built => |b_slot| blk: {
                changed = b_slot.changed;
                break :blk b_slot.func;
            },
            .failed => |err| return err,
            .deferred => blk: {
                const def = m.symbols.items[k].def;
                const orig = &m.bodies.items[def];
                const built = l.function(k, orig) catch |err| switch (err) {
                    error.RuntimeSymbol => return .{ .refused = l.refused.? },
                    else => return err,
                };
                if (track) changed = !built.eql(out, orig, m);
                if (releasable) |rm| {
                    rm.bodies.items[def].release(rm.gpa);
                }
                break :blk built;
            },
            .defined => unreachable,
        };
        slot.* = .defined;
        out.define(k, f) catch |err| {
            f.deinit(gpa);
            return err;
        };
        if (changed_defs) |list| {
            if (changed) try list.append(gpa, out.symbols.items[k].def);
        }
    }
    if (releasable) |rm| {
        for (rm.bodies.items) |*b| b.deinit(rm.gpa);
        rm.bodies.clearAndFree(rm.gpa);
        for (rm.symbols.items) |*s| s.def = none;
    }
    return .legalized;
}
