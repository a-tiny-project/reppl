const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");
const fact_mod = @import("fact/root.zig");
const promote = @import("promote.zig");
const dse = @import("dse.zig");
const simplify = @import("simplify.zig");
const parallel = @import("work").parallel;

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const SlotId = function_mod.SlotId;
const Builder = builder_mod.Builder;
const none = function_mod.none;

const retain_limit: usize = 256 << 10;
const parallel_insts_per_worker: usize = 128;

const CleanScope = struct {
    fn enter(ctx: *anyopaque) Allocator {
        const bump: *alloc_arena.Bump = @ptrCast(@alignCast(ctx));
        return bump.allocator();
    }

    fn leave(ctx: *anyopaque) void {
        const bump: *alloc_arena.Bump = @ptrCast(@alignCast(ctx));
        _ = bump.clearRetainingCapacityLimit(retain_limit);
    }

    fn of(bump: *alloc_arena.Bump) simplify.Scope {
        return .{ .ctx = bump, .enter = enter, .leave = leave };
    }
};

pub const Error = builder_mod.Error;

pub const FuncInfo = struct {
    weight: u32 = none,
    callsite_count: u32 = 0,
    caller0: []const u8 = "",
    caller1: []const u8 = "",
    addr_taken: bool = false,
    is_leaf: bool = false,
    swept: bool = false,
};

pub const Edge = struct {
    callee: []const u8,
    caller: []const u8,
};

pub const ExternalInfo = struct {
    callsites: u32 = 0,
    addr_taken: bool = false,
};

pub const Observed = struct {
    funcs: std.StringHashMapUnmanaged(FuncInfo) = .empty,
    edges: std.ArrayListUnmanaged(Edge) = .empty,

    pub fn deinit(self: *Observed, gpa: Allocator) void {
        var it = self.funcs.iterator();
        while (it.next()) |e| {
            gpa.free(e.key_ptr.*);
            if (e.value_ptr.caller0.len != 0) gpa.free(e.value_ptr.caller0);
            if (e.value_ptr.caller1.len != 0) gpa.free(e.value_ptr.caller1);
        }
        self.funcs.deinit(gpa);
        for (self.edges.items) |edge| {
            gpa.free(edge.callee);
            gpa.free(edge.caller);
        }
        self.edges.deinit(gpa);
        self.* = undefined;
    }
};

pub const FuncMeta = struct {
    name: []const u8,
    info: FuncInfo = .{},

    pub fn externalCallsiteCount(self: FuncMeta, dirty_names: *const std.StringHashMapUnmanaged(void)) u32 {
        if (self.info.callsite_count == 0) return 0;
        if (self.info.callsite_count <= 2) {
            var ext: u32 = 0;
            if (self.info.caller0.len != 0 and !dirty_names.contains(self.info.caller0)) ext += 1;
            if (self.info.caller1.len != 0 and !dirty_names.contains(self.info.caller1)) ext += 1;
            return ext;
        }
        return 3;
    }
};

pub const Bundle = struct {
    funcs: []const FuncMeta = &.{},
    edges: []const Edge = &.{},

    pub fn fromObserved(arena: Allocator, obs: *const Observed) Allocator.Error!Bundle {
        const funcs = try arena.alloc(FuncMeta, obs.funcs.count());
        var fi: usize = 0;
        var it = obs.funcs.iterator();
        while (it.next()) |e| : (fi += 1) {
            const v = e.value_ptr.*;
            funcs[fi] = .{
                .name = try arena.dupe(u8, e.key_ptr.*),
                .info = .{
                    .weight = v.weight,
                    .callsite_count = v.callsite_count,
                    .caller0 = if (v.caller0.len != 0) try arena.dupe(u8, v.caller0) else "",
                    .caller1 = if (v.caller1.len != 0) try arena.dupe(u8, v.caller1) else "",
                    .addr_taken = v.addr_taken,
                    .is_leaf = v.is_leaf,
                    .swept = v.swept,
                },
            };
        }
        std.mem.sort(FuncMeta, funcs, {}, struct {
            fn less(_: void, a: FuncMeta, b: FuncMeta) bool {
                return std.mem.lessThan(u8, a.name, b.name);
            }
        }.less);
        const edges = try arena.alloc(Edge, obs.edges.items.len);
        for (obs.edges.items, edges) |src, *dst| {
            dst.* = .{
                .callee = try arena.dupe(u8, src.callee),
                .caller = try arena.dupe(u8, src.caller),
            };
        }
        return .{ .funcs = funcs, .edges = edges };
    }
};

pub const Options = struct {
    weight: u32 = 24,
    size: bool = false,
    sweep: bool = true,
    observed: ?*Observed = null,
    external_info: ?*const std.StringHashMapUnmanaged(ExternalInfo) = null,
};

pub const Report = struct {
    calls: u32 = 0,
    inlined: u32 = 0,
    functions: u32 = 0,
};

const Spare = struct {
    slot: SlotId,
    size: u32,
    align_log2: u8,
    taken: bool,
};

const Piece = struct {
    offset: u32,
    ty: Type,
};

fn appendGap(out: *[8]Piece, len: *usize, start: u32, end: u32) bool {
    var at = start;
    while (at < end) {
        if (len.* == out.len) return false;
        const left = end - at;
        const ty: Type = if (left >= 8) .i64 else if (left >= 4) .i32 else if (left >= 2) .i16 else .i8;
        out[len.*] = .{ .offset = at, .ty = ty };
        len.* += 1;
        at += ty.bytes();
    }
    return true;
}

fn layoutPieces(l: module_mod.Layout, out: *[8]Piece) ?[]const Piece {
    if (l.size == 0) return out[0..0];
    if (l.size > 64) return null;
    if (l.fields.len != 0 and l.fields.len <= out.len) {
        var fields: [8]Piece = undefined;
        var ok = true;
        for (l.fields, 0..) |field, k| {
            const ty: Type = if (field.ty == .i1) .i8 else field.ty;
            if (!ty.isValue() or ty.isVector() or @as(u64, field.offset) + ty.bytes() > l.size) {
                ok = false;
                break;
            }
            fields[k] = .{ .offset = field.offset, .ty = ty };
        }
        if (ok) {
            std.mem.sort(Piece, fields[0..l.fields.len], {}, struct {
                fn less(_: void, x: Piece, y: Piece) bool {
                    return x.offset < y.offset;
                }
            }.less);
            var cursor: u32 = 0;
            var n: usize = 0;
            for (fields[0..l.fields.len]) |field| {
                if (field.offset < cursor) {
                    ok = false;
                    break;
                }
                if (!appendGap(out, &n, cursor, field.offset) or n == out.len) {
                    ok = false;
                    break;
                }
                out[n] = field;
                n += 1;
                cursor = field.offset + field.ty.bytes();
            }
            if (ok and appendGap(out, &n, cursor, l.size)) return out[0..n];
        }
    }
    var n: usize = 0;
    if (!appendGap(out, &n, 0, l.size)) return null;
    return out[0..n];
}

fn pieceAlign(offset: u32, align_log2: u8, ty: Type) u3 {
    const natural: u8 = std.math.log2_int(u8, ty.bytes());
    const base: u8 = @min(align_log2, natural);
    if (offset == 0) return @intCast(base);
    return @intCast(@min(base, @as(u8, @ctz(offset))));
}

const local_bit: u32 = 0x8000_0000;
const local_mask: u32 = 0x7fff_ffff;

const DebugDelta = struct {
    empty_file_id: u32 = 0,
    touched_local: bool = false,
    locs: std.ArrayList(module_mod.LocationEntry) = .empty,
    loc_map: std.AutoHashMapUnmanaged(module_mod.LocationEntry, u32) = .empty,
    frames: std.ArrayList(module_mod.FrameEntry) = .empty,
    frame_map: std.AutoHashMapUnmanaged(module_mod.FrameEntry, u32) = .empty,
    names: std.ArrayList([]const u8) = .empty,
    name_map: std.StringHashMapUnmanaged(u32) = .empty,
    patched_defs: std.ArrayList(u32) = .empty,

    fn deinit(self: *DebugDelta, alloc: Allocator) void {
        self.locs.deinit(alloc);
        self.loc_map.deinit(alloc);
        self.frames.deinit(alloc);
        self.frame_map.deinit(alloc);
        self.names.deinit(alloc);
        self.name_map.deinit(alloc);
        self.patched_defs.deinit(alloc);
    }

    fn clearRetainingCapacity(self: *DebugDelta) void {
        self.touched_local = false;
        self.locs.clearRetainingCapacity();
        self.loc_map.clearRetainingCapacity();
        self.frames.clearRetainingCapacity();
        self.frame_map.clearRetainingCapacity();
        self.names.clearRetainingCapacity();
        self.name_map.clearRetainingCapacity();
        self.patched_defs.clearRetainingCapacity();
    }

    fn locationEntry(self: *const DebugDelta, m: *const Module, loc: module_mod.Loc) ?module_mod.LocationEntry {
        if (loc == 0) return null;
        if ((loc & local_bit) != 0) return self.locs.items[loc & local_mask];
        return m.locationEntry(loc);
    }

    fn frameEntry(self: *const DebugDelta, m: *const Module, frame: u32) ?module_mod.FrameEntry {
        if (frame == 0) return null;
        if ((frame & local_bit) != 0) return self.frames.items[frame & local_mask];
        return m.inlineFrameEntry(frame);
    }

    fn internName(self: *DebugDelta, alloc: Allocator, name: []const u8) Allocator.Error!u32 {
        const gop = try self.name_map.getOrPut(alloc, name);
        if (gop.found_existing) return gop.value_ptr.*;
        errdefer self.name_map.removeByPtr(gop.key_ptr);
        const idx: u32 = @intCast(self.names.items.len);
        try self.names.append(alloc, name);
        const tagged = local_bit | idx;
        gop.value_ptr.* = tagged;
        return tagged;
    }

    fn internFrame(self: *DebugDelta, alloc: Allocator, name_id: u32, call: module_mod.Loc) Allocator.Error!u32 {
        const key: module_mod.FrameEntry = .{ .name = name_id, .call = call };
        const gop = try self.frame_map.getOrPut(alloc, key);
        if (gop.found_existing) return gop.value_ptr.*;
        errdefer self.frame_map.removeByPtr(gop.key_ptr);
        const idx: u32 = @intCast(self.frames.items.len);
        try self.frames.append(alloc, key);
        const tagged = local_bit | idx;
        gop.value_ptr.* = tagged;
        return tagged;
    }

    fn internLoc(self: *DebugDelta, alloc: Allocator, file_id: u32, line: u32, column: u32, frame: u32) Allocator.Error!module_mod.Loc {
        const key: module_mod.LocationEntry = .{ .file = file_id, .line = line, .column = column, .frame = frame };
        const gop = try self.loc_map.getOrPut(alloc, key);
        if (gop.found_existing) {
            self.touched_local = true;
            return gop.value_ptr.*;
        }
        errdefer self.loc_map.removeByPtr(gop.key_ptr);
        const idx: u32 = @intCast(self.locs.items.len);
        try self.locs.append(alloc, key);
        const tagged = local_bit | idx;
        gop.value_ptr.* = tagged;
        self.touched_local = true;
        return tagged;
    }

    fn mergeInto(self: *DebugDelta, alloc: Allocator, m: *Module) Allocator.Error!void {
        if (self.locs.items.len == 0) {
            self.clearRetainingCapacity();
            return;
        }
        const name_remap = try alloc.alloc(u32, self.names.items.len);
        defer alloc.free(name_remap);
        for (self.names.items, name_remap) |name, *dst| {
            dst.* = try m.internDebugNameId(name);
        }
        const frame_remap = try alloc.alloc(u32, self.frames.items.len);
        defer alloc.free(frame_remap);
        @memset(frame_remap, 0);
        const loc_remap = try alloc.alloc(module_mod.Loc, self.locs.items.len);
        defer alloc.free(loc_remap);
        @memset(loc_remap, 0);

        const Resolver = struct {
            m: *Module,
            delta: *const DebugDelta,
            name_remap: []const u32,
            frame_remap: []u32,
            loc_remap: []module_mod.Loc,

            fn frame(r: *@This(), raw: u32) Allocator.Error!u32 {
                if ((raw & local_bit) == 0) return raw;
                const idx = raw & local_mask;
                if (r.frame_remap[idx] != 0) return r.frame_remap[idx];
                const fe = r.delta.frames.items[idx];
                const name_id = if ((fe.name & local_bit) != 0) r.name_remap[fe.name & local_mask] else fe.name;
                const call_loc = try r.loc(fe.call);
                const resolved = try r.m.inlineFrameByNameId(name_id, call_loc);
                r.frame_remap[idx] = resolved;
                return resolved;
            }

            fn loc(r: *@This(), raw: module_mod.Loc) Allocator.Error!module_mod.Loc {
                if ((raw & local_bit) == 0) return raw;
                const idx = raw & local_mask;
                if (r.loc_remap[idx] != 0) return r.loc_remap[idx];
                const le = r.delta.locs.items[idx];
                const fr = try r.frame(le.frame);
                const resolved = try r.m.locationByFileId(le.file, le.line, le.column, fr);
                r.loc_remap[idx] = resolved;
                return resolved;
            }
        };

        var resolver: Resolver = .{
            .m = m,
            .delta = self,
            .name_remap = name_remap,
            .frame_remap = frame_remap,
            .loc_remap = loc_remap,
        };
        for (0..self.locs.items.len) |idx| {
            _ = try resolver.loc(local_bit | @as(u32, @intCast(idx)));
        }
        for (self.patched_defs.items) |def| {
            const locs = @constCast(m.bodies.items[def].locs);
            for (locs) |*slot| {
                if ((slot.* & local_bit) != 0) slot.* = loc_remap[slot.* & local_mask];
            }
        }
        self.clearRetainingCapacity();
    }
};

const Pass = struct {
    gpa: Allocator,
    a: Allocator,
    clean_arena: *alloc_arena.Bump,
    pass_arena: *alloc_arena.Bump,
    m: *Module,
    debug_delta: ?*DebugDelta = null,
    b: *Builder,
    options: Options,
    weights: []const u32,
    is_leaf: []const bool,
    callsite_count: []const u32,
    single_callsite: []const bool,
    has_caller: []const bool,
    report: Report = .{},
    scratch: std.ArrayList(u32) = .empty,
    stated: std.ArrayList(fact_mod.Stated) = .empty,
    spare: std.ArrayList(Spare) = .empty,
    inlined_callees: std.ArrayList(SymbolId) = .empty,

    fn lend(self: *Pass, size: u32, align_log2: u8) Error!SlotId {
        if (size <= 64 and self.b.slots.items.len < 4096) return self.b.slot(size, align_log2);
        for (self.spare.items) |*s| {
            if (s.taken or s.size != size or s.align_log2 != align_log2) continue;
            s.taken = true;
            return s.slot;
        }
        const slot = try self.b.slot(size, align_log2);
        try self.spare.append(self.a, .{ .slot = slot, .size = size, .align_log2 = align_log2, .taken = true });
        return slot;
    }

    fn body(self: *const Pass, s: SymbolId) ?*const Function {
        if (s >= self.m.symbols.items.len) return null;
        const symbol = self.m.symbols.items[s];
        if (symbol.kind != .function or symbol.def == none) return null;
        return &self.m.bodies.items[symbol.def];
    }

    fn instWeight(self: *const Pass, o: op_mod.Op) u32 {
        if (!o.isCore()) return 1;
        if (o.shape() == .leaf or o == .br) return 0;
        if (self.options.weight >= 24) switch (o) {
            .bitcast, .ptr_to_int, .int_to_ptr, .uaddo, .saddo, .usubo, .ssubo, .umulo, .smulo => return 0,
            else => {},
        };
        return 1;
    }

    fn measureWeight(self: *Pass, s: SymbolId, f: *const Function) Allocator.Error!?u32 {
        const symbol = self.m.symbols.items[s];
        if (!symbol.inlinable) return null;
        const sig = self.m.sig(symbol.sig);
        if (sig.variadic()) return null;
        for (f.facts) |stated| {
            if (stated.fact.kind == .mem and stated.fact.object == .param) return null;
        }
        var returns = false;
        const blocks = f.blockCount();
        if (blocks == 1) {
            var weight: u32 = 0;
            const block = f.blocks[0];
            for (block.first..block.end()) |n| {
                const o = f.op(@intCast(n));
                switch (o) {
                    .frame_addr, .tail_call, .tail_call_indirect => return null,
                    .ret => returns = true,
                    else => {},
                }
                weight += self.instWeight(o);
            }
            if (!returns) return null;
            return weight;
        }
        const visited = try self.a.alloc(bool, blocks);
        @memset(visited, false);
        const blk_w = try self.a.alloc(u32, blocks);
        @memset(blk_w, 0);
        const in_deg = try self.a.alloc(u32, blocks);
        @memset(in_deg, 0);
        var stack: std.ArrayList(BlockId) = .empty;
        try stack.ensureTotalCapacity(self.a, blocks);
        visited[0] = true;
        stack.appendAssumeCapacity(0);
        while (stack.items.len != 0) {
            const blk = stack.pop().?;
            const block = f.blocks[blk];
            var bw: u32 = 0;
            for (block.first..block.end()) |n| {
                const o = f.op(@intCast(n));
                switch (o) {
                    .frame_addr, .tail_call, .tail_call_indirect => return null,
                    .ret => returns = true,
                    else => {},
                }
                if (!block.cold or self.options.size) bw += self.instWeight(o);
            }
            blk_w[blk] = bw;
            var has_cold_succ = false;
            var it = f.successors(block.terminator());
            while (it.next()) |e| {
                in_deg[e.block] +|= 1;
                if (f.blocks[e.block].cold) has_cold_succ = true;
                if (!visited[e.block]) {
                    visited[e.block] = true;
                    stack.appendAssumeCapacity(e.block);
                }
            }
            if (self.options.weight >= 24 and !block.cold and has_cold_succ and f.op(block.terminator()) == .cond_br) {
                blk_w[blk] -|= 1;
                const cond = f.a(block.terminator());
                if (cond >= block.first and cond < block.terminator() and f.op(cond) == .icmp) blk_w[blk] -|= 1;
            }
        }
        if (!returns) return null;
        var weight: u32 = 0;
        if (self.options.weight < 24) {
            for (0..blocks) |k| {
                if (visited[k]) weight += blk_w[k];
            }
            return weight;
        }
        const discounted = try self.a.alloc(bool, blocks);
        @memset(discounted, false);
        for (0..blocks) |k| {
            if (!visited[k] or f.blocks[k].cold) continue;
            const term = f.blocks[k].terminator();
            if (f.op(term) != .@"switch" or f.succCount(term) < 3) continue;
            var max_arm: u32 = 0;
            var sum_arms: u32 = 0;
            var it = f.successors(term);
            while (it.next()) |e| {
                const arm = e.block;
                if (arm == 0 or arm == k or f.blocks[arm].cold or in_deg[arm] != 1 or discounted[arm]) continue;
                const arm_term = f.op(f.blocks[arm].terminator());
                if (arm_term != .ret and arm_term != .br and arm_term != .@"unreachable" and arm_term != .trap) continue;
                discounted[arm] = true;
                const aw = blk_w[arm];
                if (aw > max_arm) max_arm = aw;
                sum_arms += aw;
            }
            weight += max_arm + ((sum_arms - max_arm) >> 2);
        }
        for (0..blocks) |k| {
            if (visited[k] and !discounted[k]) weight += blk_w[k];
        }
        return weight;
    }

    fn simplifyCalleeBody(self: *Pass, s: SymbolId, f: *Function) Error!void {
        _ = try promote.functionInPlace(self.gpa, self.clean_arena, self.m, self.b, f, null);
        _ = try dse.functionInPlace(self.gpa, self.clean_arena, self.m, self.b, f, s, .{}, null);
        const scope = CleanScope.of(self.pass_arena);
        _ = self.clean_arena.clearRetainingCapacityLimit(retain_limit);
        _ = self.pass_arena.clearRetainingCapacityLimit(retain_limit);
        _ = try simplify.functionScoped(self.gpa, self.clean_arena.allocator(), scope, self.m, none, f, .empty, null);
        if (f.facts.len != 0) {
            _ = self.clean_arena.clearRetainingCapacityLimit(retain_limit);
            if (try fact_mod.elideFunction(self.gpa, self.clean_arena.allocator(), self.m, f, null)) {
                _ = self.clean_arena.clearRetainingCapacityLimit(retain_limit);
                _ = self.pass_arena.clearRetainingCapacityLimit(retain_limit);
                _ = try simplify.functionScoped(self.gpa, self.clean_arena.allocator(), scope, self.m, none, f, .empty, null);
            }
        }
    }

    fn copyLayout(self: *Pass, layout_id: module_mod.LayoutId, dst: Value, src: Value) Error!void {
        const b = self.b;
        const l = self.m.layouts.items[layout_id];
        if (l.size == 0) return;
        var buf: [8]Piece = undefined;
        if (layoutPieces(l, &buf)) |pieces| {
            var vals: [8]Value = undefined;
            for (pieces, 0..) |p, k| {
                const from = if (p.offset == 0) src else try b.ptrAdd(src, try b.iconst(.i64, p.offset));
                vals[k] = try b.load(p.ty, from, .{ .align_log2 = 0 });
            }
            for (pieces, 0..) |p, k| {
                const to = if (p.offset == 0) dst else try b.ptrAdd(dst, try b.iconst(.i64, p.offset));
                try b.store(vals[k], to, .{ .align_log2 = pieceAlign(p.offset, l.align_log2, p.ty) });
            }
            return;
        }
        try b.memCopyDisjoint(dst, src, try b.iconst(.i64, l.size), @intCast(@min(l.align_log2, 7)));
    }

    fn copy(self: *Pass, f: *const Function, map: []const Value, i: Value) Error!Value {
        var inst = f.inst(i);
        const start = self.scratch.items.len;
        defer self.scratch.shrinkRetainingCapacity(start);
        if (!inst.op.isCore()) {
            for (f.operandList(i)) |u| try self.scratch.append(self.a, map[u]);
            inst.a = try self.b.words(self.scratch.items[start..]);
            return self.b.emit(inst);
        }
        switch (inst.op.shape()) {
            .leaf => {},
            .unary, .proj => inst.a = map[inst.a],
            .binary => {
                inst.a = map[inst.a];
                inst.b = map[inst.b];
            },
            .list => {
                for (f.operandList(i)) |u| try self.scratch.append(self.a, map[u]);
                for (f.extraTail(i)) |w| try self.scratch.append(self.a, w);
                inst.a = try self.b.words(self.scratch.items[start..]);
            },
            .call => {
                try self.scratch.append(self.a, f.extra[inst.a]);
                for (f.operandList(i)) |u| try self.scratch.append(self.a, map[u]);
                inst.a = try self.b.words(self.scratch.items[start..]);
            },
            .br, .cond_br, .switch_ => unreachable,
        }
        return self.b.emit(inst);
    }

    fn target(self: *Pass, f: *const Function, map: []const Value, fresh: []const BlockId, term: Value, k: u32) Error!builder_mod.Target {
        const e = f.succ(term, k);
        const args = try self.a.alloc(Value, e.args.len);
        for (e.args, args) |v, *out| out.* = map[v];
        return .{ .block = fresh[e.block], .args = args };
    }

    fn leave(self: *Pass, f: *const Function, map: []const Value, fresh: []const BlockId, term: Value) Error!void {
        switch (f.op(term)) {
            .br => try self.b.br(try self.target(f, map, fresh, term, 0)),
            .cond_br => try self.b.condBr(map[f.a(term)], try self.target(f, map, fresh, term, 0), try self.target(f, map, fresh, term, 1)),
            .@"switch" => {
                const cases = try self.a.alloc(builder_mod.Case, f.succCount(term) - 1);
                const default = try self.target(f, map, fresh, term, 0);
                for (cases, 1..) |*case, k| case.* = .{ .value = f.caseValue(term, @intCast(k - 1)), .target = try self.target(f, map, fresh, term, @intCast(k)) };
                try self.b.switch_(map[f.a(term)], default, cases);
            },
            else => _ = try self.copy(f, map, term),
        }
    }

    fn calleeDebugName(self: *const Pass, callee: SymbolId) []const u8 {
        const d = self.m.symbolDebug(callee);
        if (d.name.len != 0) return d.name;
        return self.m.symbols.items[callee].name;
    }

    fn internFrameName(self: *Pass, name: []const u8, call: module_mod.Loc) Allocator.Error!u32 {
        if (self.debug_delta) |d| {
            const name_id = try d.internName(self.gpa, name);
            return d.internFrame(self.gpa, name_id, call);
        }
        return self.m.inlineFrame(name, call);
    }

    fn rebaseFrame(
        self: *Pass,
        frame: u32,
        base_frame: u32,
        loc_map: *std.AutoHashMapUnmanaged(module_mod.Loc, module_mod.Loc),
        frame_map: *std.AutoHashMapUnmanaged(u32, u32),
    ) Allocator.Error!u32 {
        if (frame == 0) return base_frame;
        if (frame_map.get(frame)) |known| return known;
        if (self.debug_delta) |d| {
            const fr = d.frameEntry(self.m, frame) orelse return base_frame;
            const call = if (fr.call == 0)
                try d.internLoc(self.gpa, d.empty_file_id, 0, 0, base_frame)
            else
                try self.rebaseLoc(fr.call, base_frame, loc_map, frame_map);
            const rebased = try d.internFrame(self.gpa, fr.name, call);
            try frame_map.put(self.a, frame, rebased);
            return rebased;
        }
        const fr = self.m.inlineFrameEntry(frame) orelse return base_frame;
        const call = if (fr.call == 0)
            try self.m.location(.{ .file = "", .line = 0, .column = 0, .frame = base_frame })
        else
            try self.rebaseLoc(fr.call, base_frame, loc_map, frame_map);
        const rebased = try self.m.inlineFrameByNameId(fr.name, call);
        try frame_map.put(self.a, frame, rebased);
        return rebased;
    }

    fn rebaseLoc(
        self: *Pass,
        loc: module_mod.Loc,
        base_frame: u32,
        loc_map: *std.AutoHashMapUnmanaged(module_mod.Loc, module_mod.Loc),
        frame_map: *std.AutoHashMapUnmanaged(u32, u32),
    ) Allocator.Error!module_mod.Loc {
        if (loc == 0) return 0;
        if (loc_map.get(loc)) |known| return known;
        if (self.debug_delta) |d| {
            const at = d.locationEntry(self.m, loc) orelse return 0;
            const frame = try self.rebaseFrame(at.frame, base_frame, loc_map, frame_map);
            const rebased = try d.internLoc(self.gpa, at.file, at.line, at.column, frame);
            try loc_map.put(self.a, loc, rebased);
            return rebased;
        }
        const at = self.m.locationEntry(loc) orelse return 0;
        const frame = try self.rebaseFrame(at.frame, base_frame, loc_map, frame_map);
        const rebased = try self.m.locationByFileId(at.file, at.line, at.column, frame);
        try loc_map.put(self.a, loc, rebased);
        return rebased;
    }

    fn remapLoc(
        self: *Pass,
        loc: module_mod.Loc,
        callee_name: []const u8,
        call_loc: module_mod.Loc,
        base_frame: *u32,
        last_src_loc: *module_mod.Loc,
        last_dst_loc: *module_mod.Loc,
        loc_map: *std.AutoHashMapUnmanaged(module_mod.Loc, module_mod.Loc),
        frame_map: *std.AutoHashMapUnmanaged(u32, u32),
    ) Allocator.Error!module_mod.Loc {
        if (loc == 0 or callee_name.len == 0) return loc;
        if (loc == last_src_loc.*) return last_dst_loc.*;
        if (loc_map.get(loc)) |known| {
            last_src_loc.* = loc;
            last_dst_loc.* = known;
            return known;
        }
        if (base_frame.* == 0) base_frame.* = try self.internFrameName(callee_name, call_loc);
        const mapped = try self.rebaseLoc(loc, base_frame.*, loc_map, frame_map);
        last_src_loc.* = loc;
        last_dst_loc.* = mapped;
        return mapped;
    }

    fn splice(self: *Pass, callee: SymbolId, f: *const Function, args: []const Value, sig: module_mod.Signature, cold: bool, call_loc: module_mod.Loc) Error![]Value {
        const b = self.b;
        const callee_name = if (f.locs.len != 0) self.calleeDebugName(callee) else "";
        var base_frame: u32 = 0;
        var loc_map: std.AutoHashMapUnmanaged(module_mod.Loc, module_mod.Loc) = .empty;
        var frame_map: std.AutoHashMapUnmanaged(u32, u32) = .empty;
        const tree = try dom.Tree.init(self.a, f);
        var last_src_loc: module_mod.Loc = 0;
        var last_dst_loc: module_mod.Loc = 0;
        const map = try self.a.alloc(Value, f.instCount());
        const fresh = try self.a.alloc(BlockId, f.blockCount());
        const slots = try self.a.alloc(SlotId, f.slots.len);
        const incoming = try self.a.alloc(Value, args.len);
        @memset(map, none);
        @memset(fresh, none);
        defer for (self.spare.items) |*s| {
            s.taken = false;
        };
        for (f.slots, slots) |s, *out| out.* = try self.lend(s.size, s.align_log2);
        for (sig.params, args, incoming) |p, arg, *in| {
            if (p.layout == none) {
                in.* = arg;
                continue;
            }
            const l = self.m.layouts.items[p.layout];
            const slot = if (l.size <= 512 and b.slots.items.len < 256) try b.slot(l.size, l.align_log2) else try self.lend(l.size, l.align_log2);
            const addr = try b.slotAddr(slot);
            try self.copyLayout(p.layout, addr, arg);
            in.* = addr;
        }
        const out = try self.a.alloc(Value, sig.results.len);
        for (sig.results, out) |r, *res| {
            if (r.layout == none) {
                res.* = none;
                continue;
            }
            const l = self.m.layouts.items[r.layout];
            const slot = try b.slot(l.size, l.align_log2);
            res.* = try b.slotAddr(slot);
        }
        var returns: u32 = 0;
        var returning: BlockId = none;
        var entered = false;
        for (tree.order) |blk| {
            const term = f.terminator(blk);
            if (f.op(term) == .ret) {
                returns += 1;
                returning = blk;
            }
            var it = f.successors(term);
            while (it.next()) |e| entered = entered or e.block == 0;
        }
        const joined = returns != 1;
        const after: BlockId = if (joined) try b.block() else none;
        for (tree.order) |blk| {
            if (blk != 0 or entered) fresh[blk] = try b.block();
        }
        if (entered) try b.br(.{ .block = fresh[0], .args = incoming });
        var last = false;
        while (true) : (last = true) {
            for (tree.order) |blk| {
                if (!joined and (blk == returning) != last) continue;
                const old = f.blocks[blk];
                if (fresh[blk] != none) {
                    try b.start(fresh[blk]);
                    if (cold or old.cold) b.markCold(fresh[blk]);
                }
                for (old.first..old.first + old.params) |n| {
                    map[n] = if (fresh[blk] != none) try b.param(f.ty(@intCast(n))) else incoming[f.a(@intCast(n))];
                }
                for (old.first + old.params..old.terminator()) |n| {
                    const i: Value = @intCast(n);
                    b.at(try self.remapLoc(f.loc(i), callee_name, call_loc, &base_frame, &last_src_loc, &last_dst_loc, &loc_map, &frame_map));
                    map[i] = if (f.op(i) == .slot_addr) try b.slotAddr(slots[f.a(i)]) else try self.copy(f, map, i);
                }
                const term = old.terminator();
                b.at(try self.remapLoc(f.loc(term), callee_name, call_loc, &base_frame, &last_src_loc, &last_dst_loc, &loc_map, &frame_map));
                if (f.op(term) != .ret) {
                    try self.leave(f, map, fresh, term);
                    continue;
                }
                const start = self.scratch.items.len;
                defer self.scratch.shrinkRetainingCapacity(start);
                for (f.operandList(term), sig.results, out) |v, r, *res| {
                    if (r.layout != none) {
                        try self.copyLayout(r.layout, res.*, map[v]);
                    } else if (joined) {
                        try self.scratch.append(self.a, map[v]);
                    } else {
                        res.* = map[v];
                    }
                }
                if (joined) try b.br(.{ .block = after, .args = self.scratch.items[start..] });
            }
            if (joined or last) break;
        }
        if (joined) {
            try b.start(after);
            if (cold) b.markCold(after);
            for (sig.results, out) |r, *v| {
                if (r.layout == none) v.* = try b.param(r.ty);
            }
        }
        const entry = f.blocks[0];
        for (f.facts) |stated| {
            if (map[stated.value] == none) continue;
            if (!entered and stated.value >= entry.first and stated.value < entry.first + entry.params) continue;
            var fact = stated.fact;
            if (fact.kind == .mem and fact.object == .slot) fact.id = slots[fact.id];
            try self.stated.append(self.a, .{ .value = map[stated.value], .fact = fact });
        }
        return out;
    }

    fn singleWeightCap(self: *const Pass) u32 {
        return if (self.options.weight >= 24 or (self.options.size and self.options.sweep)) 192 else self.options.weight;
    }

    fn leafWeightCap(self: *const Pass) u32 {
        return if (self.options.weight >= 24) 80 else self.options.weight;
    }

    fn constArgWeightCap(self: *const Pass) u32 {
        return if (self.options.weight >= 24) 56 else self.options.weight;
    }

    fn wanted(self: *const Pass, f: *const Function, i: Value, cold: bool) bool {
        if (f.op(i) != .call or f.callFlags(i).no_inline) return false;
        const callee = f.callee(i);
        if (callee >= self.weights.len) return false;
        const w = self.weights[callee];
        if (w == none) return false;
        if (self.options.size) {
            if (cold) return false;
            if (w <= self.options.weight) return true;
            return self.options.sweep and self.single_callsite[callee] and w <= self.singleWeightCap() and f.instCount() <= 8192;
        }
        if (w <= self.options.weight) return true;
        if (self.options.weight < 24) return false;
        if (!cold and self.is_leaf[callee] and w <= self.leafWeightCap() and f.instCount() <= 4096) return true;
        if (self.single_callsite[callee] and w <= self.singleWeightCap() and f.instCount() <= 8192) return true;
        if (!cold and self.single_callsite[callee] and w <= 1536 and f.instCount() <= 1024) return true;
        if (!cold and self.options.weight >= 24 and self.callsite_count[callee] <= 2 and w <= 96 and f.instCount() <= 4096) return true;
        if (!cold and w <= self.constArgWeightCap() and f.instCount() <= 4096) {
            const small_caller = f.instCount() <= 1024;
            for (f.operandList(i)) |a| {
                const ao = f.op(a);
                if (ao == .iconst or (small_caller and ao == .slot_addr)) return true;
            }
        }
        return false;
    }

    fn rebuild(self: *Pass, f: *const Function) Error!?Function {
        const b = self.b;
        const m = self.m;
        const tree = try dom.Tree.init(self.a, f);
        const map = try self.a.alloc(Value, f.instCount());
        const skip_fact = try self.a.alloc(bool, f.instCount());
        const fresh = try self.a.alloc(BlockId, f.blockCount());
        @memset(map, none);
        @memset(skip_fact, false);
        @memset(fresh, none);
        b.begin(m, f.sig);
        for (tree.order) |blk| fresh[blk] = try b.block();
        for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
        var spliced: Value = none;
        var splice_start: Value = 0;
        var held: []const Value = &.{};
        const already = self.report.inlined;
        for (tree.order) |blk| {
            const old = f.blocks[blk];
            try b.start(fresh[blk]);
            if (old.cold) b.markCold(fresh[blk]);
            for (old.first..old.first + old.params) |n| map[n] = try b.param(f.ty(@intCast(n)));
            for (old.first + old.params..old.terminator()) |n| {
                const i: Value = @intCast(n);
                b.at(f.loc(i));
                if (f.op(i) == .proj and f.a(i) == spliced) {
                    map[i] = held[f.b(i)];
                    if (map[i] < splice_start) skip_fact[i] = true;
                    continue;
                }
                if (!self.wanted(f, i, old.cold)) {
                    map[i] = try self.copy(f, map, i);
                    continue;
                }
                const callee = f.callee(i);
                const args = try self.a.alloc(Value, f.operandList(i).len);
                for (f.operandList(i), args) |v, *out| out.* = map[v];
                const sig = m.sig(m.symbols.items[callee].sig);
                splice_start = @intCast(b.insts.len);
                held = try self.splice(callee, self.body(callee).?, args, sig, old.cold, f.loc(i));
                b.at(f.loc(i));
                spliced = i;
                if (held.len == 1) {
                    map[i] = held[0];
                    if (map[i] < splice_start) skip_fact[i] = true;
                }
                self.report.inlined += 1;
                if (self.options.observed != null) {
                    var seen_callee = false;
                    for (self.inlined_callees.items) |prev| {
                        if (prev == callee) {
                            seen_callee = true;
                            break;
                        }
                    }
                    if (!seen_callee) try self.inlined_callees.append(self.a, callee);
                }
            }
            b.at(f.loc(old.terminator()));
            try self.leave(f, map, fresh, old.terminator());
            b.at(0);
        }
        for (f.facts) |stated| {
            if (map[stated.value] != none and !skip_fact[stated.value]) try self.stated.append(self.a, .{ .value = map[stated.value], .fact = stated.fact });
        }
        std.mem.sort(fact_mod.Stated, self.stated.items, {}, struct {
            fn before(_: void, x: fact_mod.Stated, y: fact_mod.Stated) bool {
                return x.value < y.value;
            }
        }.before);
        var prev: Value = none;
        for (self.stated.items) |stated| {
            if (stated.value == prev) continue;
            prev = stated.value;
            try b.fact(stated.value, stated.fact);
        }
        var settled = try b.finish();
        if (self.report.inlined != already) return settled;
        settled.deinit(self.gpa);
        return null;
    }

    const Settled = struct {
        body: ?Function = null,
        weight: u32 = none,
        leaf: bool = false,
        calls: u32 = 0,
        inlined: u32 = 0,
        inlined_callees: []SymbolId = &.{},
    };

    fn isLeafBody(f: *const Function) bool {
        for (0..f.instCount()) |n| {
            switch (f.op(@intCast(n))) {
                .call, .call_indirect, .tail_call, .tail_call_indirect => return false,
                else => {},
            }
        }
        return true;
    }

    fn settleOne(self: *Pass, s: SymbolId) Error!Settled {
        self.inlined_callees.clearRetainingCapacity();
        const orig = self.body(s).?;
        var any = false;
        var calls: u32 = 0;
        for (orig.blocks) |block| {
            for (block.first + block.params..block.terminator()) |n| {
                const i: Value = @intCast(n);
                if (orig.op(i) != .call or self.body(orig.callee(i)) == null) continue;
                calls += 1;
                any = any or self.wanted(orig, i, block.cold);
            }
        }
        const before_inlined = self.report.inlined;
        if (any) if (try self.rebuild(orig)) |built| {
            var settled = built;
            errdefer settled.deinit(self.gpa);
            const inlined = self.report.inlined - before_inlined;
            const recorded: []SymbolId = if (self.inlined_callees.items.len != 0)
                try self.gpa.dupe(SymbolId, self.inlined_callees.items)
            else
                &.{};
            errdefer if (recorded.len != 0) self.gpa.free(recorded);
            var weight: u32 = none;
            if (try self.measureWeight(s, &settled)) |raw_weight| {
                if (raw_weight <= self.options.weight or (self.single_callsite[s] and raw_weight <= self.singleWeightCap())) {
                    weight = raw_weight;
                } else if (self.has_caller[s]) {
                    const cap = @max(self.options.weight *| 16, 256);
                    if (settled.instCount() <= cap) {
                        try self.simplifyCalleeBody(s, &settled);
                        weight = (try self.measureWeight(s, &settled)) orelse none;
                    } else {
                        weight = raw_weight;
                    }
                }
            }
            return .{ .body = settled, .weight = weight, .leaf = isLeafBody(&settled), .calls = calls, .inlined = inlined, .inlined_callees = recorded };
        };
        const weight = (try self.measureWeight(s, orig)) orelse none;
        return .{ .body = null, .weight = weight, .leaf = isLeafBody(orig), .calls = calls, .inlined = 0 };
    }
};

pub fn module(gpa: Allocator, m: *Module, options: Options, touched: ?[]bool, report: ?*Report) Error!void {
    return moduleJobs(gpa, m, options, touched, report, 1);
}

pub fn moduleJobs(gpa: Allocator, m: *Module, options: Options, touched: ?[]bool, report: ?*Report, jobs: usize) Error!void {
    const count = m.symbols.items.len;
    if (touched) |t| @memset(t, false);
    if (count == 0) {
        if (report) |r| r.* = .{};
        return;
    }

    const defined = try gpa.alloc(bool, count);
    defer gpa.free(defined);
    const closed = try gpa.alloc(bool, count);
    defer gpa.free(closed);
    const weights = try gpa.alloc(u32, count);
    defer gpa.free(weights);
    const is_leaf = try gpa.alloc(bool, count);
    defer gpa.free(is_leaf);
    const callsite_count = try gpa.alloc(u32, count);
    defer gpa.free(callsite_count);
    const addr_taken = try gpa.alloc(bool, count);
    defer gpa.free(addr_taken);
    const single_callsite = try gpa.alloc(bool, count);
    defer gpa.free(single_callsite);
    const has_caller = try gpa.alloc(bool, count);
    defer gpa.free(has_caller);
    const unsettled = try gpa.alloc(u32, count);
    defer gpa.free(unsettled);
    @memset(defined, false);
    @memset(closed, false);
    @memset(weights, none);
    @memset(is_leaf, false);
    @memset(callsite_count, 0);
    @memset(addr_taken, false);
    @memset(single_callsite, false);
    @memset(has_caller, false);
    @memset(unsettled, 0);

    var total_defined: usize = 0;
    for (m.symbols.items, 0..) |sym, k| {
        if (sym.kind == .function and sym.def != none) {
            defined[k] = true;
            total_defined += 1;
        }
        if ((sym.kind == .data or sym.kind == .tls) and sym.def != none) {
            for (m.data.items[sym.def].relocs) |r| {
                if (r.symbol < count) addr_taken[r.symbol] = true;
            }
        }
    }
    if (total_defined == 0) {
        if (report) |r| r.* = .{};
        return;
    }

    const caller_count = try gpa.alloc(u32, count);
    defer gpa.free(caller_count);
    @memset(caller_count, 0);

    const seen_stamp = try gpa.alloc(u32, count);
    defer gpa.free(seen_stamp);
    @memset(seen_stamp, 0);
    var stamp: u32 = 0;

    var edge_from: std.ArrayList(SymbolId) = .empty;
    defer edge_from.deinit(gpa);
    var edge_to: std.ArrayList(SymbolId) = .empty;
    defer edge_to.deinit(gpa);

    const first_caller: []SymbolId = if (options.observed != null) try gpa.alloc(SymbolId, count) else &.{};
    defer if (first_caller.len != 0) gpa.free(first_caller);
    const second_caller: []SymbolId = if (options.observed != null) try gpa.alloc(SymbolId, count) else &.{};
    defer if (second_caller.len != 0) gpa.free(second_caller);
    if (first_caller.len != 0) {
        @memset(first_caller, none);
        @memset(second_caller, none);
    }

    for (0..count) |s_usize| {
        if (!defined[s_usize]) continue;
        const s: SymbolId = @intCast(s_usize);
        stamp += 1;
        const f = &m.bodies.items[m.symbols.items[s].def];
        for (0..f.instCount()) |n| {
            const i: Value = @intCast(n);
            switch (f.op(i)) {
                .symbol_addr, .tls_addr => {
                    const target = f.a(i);
                    if (target < count) addr_taken[target] = true;
                    continue;
                },
                .tail_call => {
                    const target = f.callee(i);
                    if (target < count) addr_taken[target] = true;
                    continue;
                },
                .call => {},
                else => continue,
            }
            const callee = f.callee(i);
            if (callee >= count) continue;
            if (first_caller.len != 0) {
                if (callsite_count[callee] == 0) {
                    first_caller[callee] = s;
                } else if (callsite_count[callee] == 1) {
                    second_caller[callee] = s;
                }
            }
            callsite_count[callee] +|= 1;
            has_caller[callee] = true;
            if (!defined[callee] or callee == s) continue;
            if (seen_stamp[callee] == stamp) continue;
            seen_stamp[callee] = stamp;
            unsettled[s] += 1;
            caller_count[callee] += 1;
            try edge_from.append(gpa, s);
            try edge_to.append(gpa, callee);
        }
    }
    if (options.external_info) |ext| {
        for (m.symbols.items, 0..) |sym, k| {
            if (!defined[k]) continue;
            if (ext.get(sym.name)) |ei| {
                callsite_count[k] +|= ei.callsites;
                if (ei.callsites != 0) has_caller[k] = true;
                if (ei.addr_taken) addr_taken[k] = true;
            }
        }
    }
    for (0..count) |k| {
        if (defined[k] and m.symbols.items[k].linkage == .local and !addr_taken[k] and callsite_count[k] == 1) {
            single_callsite[k] = true;
        }
    }

    const caller_start = try gpa.alloc(u32, count + 1);
    defer gpa.free(caller_start);
    caller_start[0] = 0;
    for (0..count) |k| caller_start[k + 1] = caller_start[k] + caller_count[k];
    const callers = try gpa.alloc(SymbolId, caller_start[count]);
    defer gpa.free(callers);
    const caller_fill = try gpa.dupe(u32, caller_start[0..count]);
    defer gpa.free(caller_fill);
    for (edge_from.items, edge_to.items) |from, to| {
        callers[caller_fill[to]] = from;
        caller_fill[to] += 1;
    }

    var wave: std.ArrayList(SymbolId) = .empty;
    defer wave.deinit(gpa);
    var next_wave: std.ArrayList(SymbolId) = .empty;
    defer next_wave.deinit(gpa);
    for (0..count) |s_usize| {
        if (defined[s_usize] and unsettled[s_usize] == 0) try wave.append(gpa, @intCast(s_usize));
    }

    const Worker = struct {
        b: Builder,
        arena: alloc_arena.Bump,
        clean_arena: alloc_arena.Bump,
        pass_arena: alloc_arena.Bump,
        delta: DebugDelta = .{},
        err: ?Error = null,

        fn trim(self: *@This(), alloc: Allocator) void {
            _ = self.arena.clearRetainingCapacityLimit(retain_limit);
            _ = self.clean_arena.clearRetainingCapacityLimit(retain_limit);
            _ = self.pass_arena.clearRetainingCapacityLimit(retain_limit);
            if (self.b.insts.capacity > 4096 or self.b.extra.capacity > 16384) {
                self.b.deinit();
                self.b = Builder.init(alloc);
            }
        }
    };

    const WaveResult = struct {
        replaced: bool = false,
        weight: u32 = none,
        leaf: bool = false,
        calls: u32 = 0,
        inlined: u32 = 0,
        inlined_callees: []SymbolId = &.{},
    };

    const max_w = parallel.effectiveWorkers(jobs, total_defined);
    var wa_state = parallel.WorkerAllocator.init(gpa);
    const la = if (max_w <= 1) gpa else wa_state.allocator();

    const workers = try gpa.alloc(Worker, max_w);
    defer {
        for (workers) |*w| {
            w.b.deinit();
            w.arena.deinit();
            w.clean_arena.deinit();
            w.pass_arena.deinit();
            w.delta.deinit(la);
        }
        gpa.free(workers);
    }
    for (workers) |*w| {
        w.* = .{
            .b = Builder.init(la),
            .arena = alloc_arena.Bump.init(la),
            .clean_arena = alloc_arena.Bump.init(la),
            .pass_arena = alloc_arena.Bump.init(la),
        };
    }

    var wave_out: std.ArrayList(WaveResult) = .empty;
    defer wave_out.deinit(gpa);
    var order: std.ArrayList(usize) = .empty;
    defer order.deinit(gpa);

    var total: Report = .{};
    var closed_count: usize = 0;

    while (closed_count < total_defined) {
        if (wave.items.len == 0) {
            var best: SymbolId = none;
            var best_deg: u32 = std.math.maxInt(u32);
            for (0..count) |s_usize| {
                if (!defined[s_usize] or closed[s_usize]) continue;
                const deg = unsettled[s_usize];
                if (deg < best_deg) {
                    best_deg = deg;
                    best = @intCast(s_usize);
                    if (deg == 1) break;
                }
            }
            try wave.append(gpa, best);
        }

        const wlen = wave.items.len;
        const actual = if (max_w > 1 and wlen > 1) blk: {
            var wave_insts: usize = 0;
            for (wave.items) |s| {
                wave_insts += m.bodies.items[m.symbols.items[s].def].instCount();
            }
            const desired = wave_insts / parallel_insts_per_worker;
            break :blk if (desired >= 2) parallel.effectiveWorkers(max_w, @min(wlen, desired)) else 1;
        } else 1;
        if (actual <= 1) {
            const w = &workers[0];
            for (wave.items) |s| {
                var pass: Pass = .{
                    .gpa = la,
                    .a = w.arena.allocator(),
                    .clean_arena = &w.clean_arena,
                    .pass_arena = &w.pass_arena,
                    .m = m,
                    .b = &w.b,
                    .options = options,
                    .weights = weights,
                    .is_leaf = is_leaf,
                    .callsite_count = callsite_count,
                    .single_callsite = single_callsite,
                    .has_caller = has_caller,
                };
                const res = try pass.settleOne(s);
                defer if (res.inlined_callees.len != 0) la.free(res.inlined_callees);
                if (res.body) |settled| {
                    const def = m.symbols.items[s].def;
                    m.bodies.items[def].deinit(gpa);
                    m.bodies.items[def] = settled;
                    total.functions += 1;
                    if (touched) |t| t[def] = true;
                }
                if (options.observed) |obs| {
                    for (res.inlined_callees) |callee| {
                        const callee_dup = try gpa.dupe(u8, m.symbols.items[callee].name);
                        errdefer gpa.free(callee_dup);
                        const caller_dup = try gpa.dupe(u8, m.symbols.items[s].name);
                        errdefer gpa.free(caller_dup);
                        try obs.edges.append(gpa, .{ .callee = callee_dup, .caller = caller_dup });
                    }
                }
                w.trim(la);
                total.calls += res.calls;
                total.inlined += res.inlined;
                weights[s] = res.weight;
                is_leaf[s] = res.leaf;
                closed[s] = true;
                closed_count += 1;
                for (callers[caller_start[s]..caller_start[s + 1]]) |caller| {
                    if (closed[caller]) continue;
                    unsettled[caller] -= 1;
                    if (unsettled[caller] == 0) try next_wave.append(gpa, caller);
                }
            }
        } else {
            try wave_out.resize(gpa, wlen);
            @memset(wave_out.items, .{});
            try order.resize(gpa, wlen);
            for (order.items, 0..) |*slot, k| slot.* = k;
            const SortCtx = struct {
                m: *const Module,
                wave: []const SymbolId,
                fn less(ctx: @This(), a: usize, b: usize) bool {
                    const ca = ctx.m.bodies.items[ctx.m.symbols.items[ctx.wave[a]].def].instCount();
                    const cb = ctx.m.bodies.items[ctx.m.symbols.items[ctx.wave[b]].def].instCount();
                    if (ca != cb) return ca > cb;
                    return a < b;
                }
            };
            std.mem.sort(usize, order.items, SortCtx{ .m = m, .wave = wave.items }, SortCtx.less);
            const empty_file_id: u32 = if (m.locations.items.len != 0) try m.internFileId("") else 0;
            for (workers[0..actual]) |*w| {
                w.err = null;
                w.delta.clearRetainingCapacity();
                w.delta.empty_file_id = empty_file_id;
            }

            const Ctx = struct {
                la: Allocator,
                m: *Module,
                options: Options,
                weights: []const u32,
                is_leaf: []const bool,
                callsite_count: []const u32,
                single_callsite: []const bool,
                has_caller: []const bool,
                wave: []const SymbolId,
                order: []const usize,
                out: []WaveResult,
                workers: []Worker,

                pub fn work(self: @This(), worker_id: usize, pos: usize) void {
                    const w = &self.workers[worker_id];
                    if (w.err != null) return;
                    const idx = self.order[pos];
                    const s = self.wave[idx];
                    w.delta.touched_local = false;
                    var pass: Pass = .{
                        .gpa = self.la,
                        .a = w.arena.allocator(),
                        .clean_arena = &w.clean_arena,
                        .pass_arena = &w.pass_arena,
                        .m = self.m,
                        .debug_delta = &w.delta,
                        .b = &w.b,
                        .options = self.options,
                        .weights = self.weights,
                        .is_leaf = self.is_leaf,
                        .callsite_count = self.callsite_count,
                        .single_callsite = self.single_callsite,
                        .has_caller = self.has_caller,
                    };
                    const res = pass.settleOne(s) catch |err| {
                        w.err = err;
                        w.trim(self.la);
                        return;
                    };
                    var replaced = false;
                    if (res.body) |settled| {
                        const def = self.m.symbols.items[s].def;
                        self.m.bodies.items[def].deinit(self.la);
                        self.m.bodies.items[def] = settled;
                        replaced = true;
                        if (w.delta.touched_local and settled.locs.len != 0) {
                            w.delta.patched_defs.append(self.la, def) catch |err| {
                                w.err = err;
                                w.trim(self.la);
                                return;
                            };
                        }
                    }
                    self.out[idx] = .{
                        .replaced = replaced,
                        .weight = res.weight,
                        .leaf = res.leaf,
                        .calls = res.calls,
                        .inlined = res.inlined,
                        .inlined_callees = res.inlined_callees,
                    };
                    w.trim(self.la);
                }
            };
            const ctx: Ctx = .{
                .la = la,
                .m = m,
                .options = options,
                .weights = weights,
                .is_leaf = is_leaf,
                .callsite_count = callsite_count,
                .single_callsite = single_callsite,
                .has_caller = has_caller,
                .wave = wave.items,
                .order = order.items,
                .out = wave_out.items,
                .workers = workers[0..actual],
            };
            parallel.run(actual, wlen, ctx);

            defer for (wave_out.items) |*res| {
                if (res.inlined_callees.len != 0) {
                    la.free(res.inlined_callees);
                    res.inlined_callees = &.{};
                }
            };
            for (workers[0..actual]) |w| {
                if (w.err) |err| return err;
            }
            for (workers[0..actual]) |*w| {
                try w.delta.mergeInto(gpa, m);
            }

            for (wave.items, wave_out.items) |s, res| {
                if (res.replaced) {
                    const def = m.symbols.items[s].def;
                    total.functions += 1;
                    if (touched) |t| t[def] = true;
                }
                if (options.observed) |obs| {
                    for (res.inlined_callees) |callee| {
                        const callee_dup = try gpa.dupe(u8, m.symbols.items[callee].name);
                        errdefer gpa.free(callee_dup);
                        const caller_dup = try gpa.dupe(u8, m.symbols.items[s].name);
                        errdefer gpa.free(caller_dup);
                        try obs.edges.append(gpa, .{ .callee = callee_dup, .caller = caller_dup });
                    }
                }
                total.calls += res.calls;
                total.inlined += res.inlined;
                weights[s] = res.weight;
                is_leaf[s] = res.leaf;
                closed[s] = true;
                closed_count += 1;
                for (callers[caller_start[s]..caller_start[s + 1]]) |caller| {
                    if (closed[caller]) continue;
                    unsettled[caller] -= 1;
                    if (unsettled[caller] == 0) try next_wave.append(gpa, caller);
                }
            }
        }

        wave.clearRetainingCapacity();
        std.mem.swap(std.ArrayList(SymbolId), &wave, &next_wave);
    }

    if (options.observed) |obs| {
        for (m.symbols.items, 0..) |sym, k| {
            if (!defined[k]) continue;
            const c0: []const u8 = if (callsite_count[k] <= 2 and first_caller[k] != none)
                try gpa.dupe(u8, m.symbols.items[first_caller[k]].name)
            else
                "";
            errdefer if (c0.len != 0) gpa.free(c0);
            const c1: []const u8 = if (callsite_count[k] <= 2 and second_caller[k] != none)
                try gpa.dupe(u8, m.symbols.items[second_caller[k]].name)
            else
                "";
            errdefer if (c1.len != 0) gpa.free(c1);
            const info: FuncInfo = .{
                .weight = weights[k],
                .callsite_count = callsite_count[k],
                .caller0 = c0,
                .caller1 = c1,
                .addr_taken = addr_taken[k],
                .is_leaf = is_leaf[k],
                .swept = false,
            };
            const gop = try obs.funcs.getOrPut(gpa, sym.name);
            if (!gop.found_existing) {
                errdefer _ = obs.funcs.remove(sym.name);
                gop.key_ptr.* = try gpa.dupe(u8, sym.name);
            } else {
                if (gop.value_ptr.caller0.len != 0) gpa.free(gop.value_ptr.caller0);
                if (gop.value_ptr.caller1.len != 0) gpa.free(gop.value_ptr.caller1);
            }
            gop.value_ptr.* = info;
        }
    }

    if (report) |r| r.* = total;
}

pub fn sweep(gpa: Allocator, m: *Module, touched: ?[]bool) Allocator.Error!u32 {
    return sweepWith(gpa, m, touched, null);
}

pub fn sweepWith(gpa: Allocator, m: *Module, touched: ?[]bool, observed: ?*Observed) Allocator.Error!u32 {
    const sym_count = m.symbols.items.len;
    const live = try gpa.alloc(bool, sym_count);
    defer gpa.free(live);
    @memset(live, false);
    var queue: std.ArrayList(SymbolId) = .empty;
    defer queue.deinit(gpa);
    for (m.symbols.items, 0..) |s, k| {
        if (s.linkage != .@"export") continue;
        live[k] = true;
        try queue.append(gpa, @intCast(k));
    }
    var head: usize = 0;
    while (head < queue.items.len) : (head += 1) {
        const sym = m.symbols.items[queue.items[head]];
        if (sym.def == none) continue;
        switch (sym.kind) {
            .function => {
                const f = &m.bodies.items[sym.def];
                for (0..f.instCount()) |n| {
                    const i: Value = @intCast(n);
                    const target: SymbolId = switch (f.op(i)) {
                        .call, .tail_call => f.callee(i),
                        .symbol_addr, .tls_addr => f.a(i),
                        else => continue,
                    };
                    if (target < sym_count and !live[target]) {
                        live[target] = true;
                        try queue.append(gpa, target);
                    }
                }
            },
            .data, .tls => {
                for (m.data.items[sym.def].relocs) |r| {
                    if (r.symbol < sym_count and !live[r.symbol]) {
                        live[r.symbol] = true;
                        try queue.append(gpa, r.symbol);
                    }
                }
            },
            .absolute => {},
        }
    }
    const body_count = m.bodies.items.len;
    const dead = try gpa.alloc(bool, body_count);
    defer gpa.free(dead);
    @memset(dead, false);
    var swept: u32 = 0;
    for (m.symbols.items, 0..) |*s, k| {
        if (s.linkage != .local or s.def == none or live[k]) continue;
        switch (s.kind) {
            .function => {
                dead[s.def] = true;
                s.def = none;
                swept += 1;
                if (observed) |obs| {
                    if (obs.funcs.getPtr(s.name)) |fi| fi.swept = true;
                }
            },
            .data, .tls => {
                s.def = none;
            },
            .absolute => {},
        }
    }
    if (swept == 0) return 0;
    const remap = try gpa.alloc(u32, body_count);
    defer gpa.free(remap);
    var write: u32 = 0;
    for (0..body_count) |old| {
        if (dead[old]) {
            m.bodies.items[old].deinit(gpa);
            continue;
        }
        if (write != old) {
            m.bodies.items[write] = m.bodies.items[old];
            if (touched) |t| t[write] = t[old];
        }
        remap[old] = write;
        write += 1;
    }
    m.bodies.items.len = write;
    if (touched) |t| @memset(t[write..], false);
    for (m.symbols.items) |*s| {
        if (s.kind == .function and s.def != none) s.def = remap[s.def];
    }
    return swept;
}
