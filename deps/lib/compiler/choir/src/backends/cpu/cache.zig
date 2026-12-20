const std = @import("std");
const isa = @import("isa");
const low = @import("low");
const fixup = @import("../fixup.zig");
const layout = @import("layout.zig");
const image = @import("image.zig");
const parallel = @import("parallel.zig");

const Allocator = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;

pub const cache_version: u32 = 12;
pub const Digest = [Blake3.digest_length]u8;
const file_magic = "ZFB4";
const max_shard_bytes: usize = 512 << 10;

pub const Recipe = struct {
    architecture: fixup.Architecture,
    format: u8,
    row_name: []const u8,
    required_features: u32,
    vector_bytes: u8,
    slot_mode: layout.Slot,
    frame_pointers: bool = false,
    async_unwind: bool = false,
    optimize_for_size: bool = false,
    include_locs: bool = false,
    pic: bool = false,
    static: bool = false,
    salt: u64 = 0,
};

pub const CalleeSummary = struct {
    writes_global: bool = true,
    may_trap_or_loop: bool = true,
    reads_unknown_mem: bool = true,
    param_written: u16 = 0xffff,
    param_read: u16 = 0xffff,
    param_captured: u16 = 0xffff,

    pub fn fromFnSummary(s: *const low.dse.FnSummary, sym: low.SymbolId) CalleeSummary {
        return .{
            .writes_global = s.writes_global[sym],
            .may_trap_or_loop = s.may_trap_or_loop[sym],
            .reads_unknown_mem = s.reads_unknown_mem[sym],
            .param_written = s.param_written[sym],
            .param_read = s.param_read[sym],
            .param_captured = s.param_captured[sym],
        };
    }

    pub fn eql(a: CalleeSummary, b: CalleeSummary) bool {
        return a.writes_global == b.writes_global and
            a.may_trap_or_loop == b.may_trap_or_loop and
            a.reads_unknown_mem == b.reads_unknown_mem and
            a.param_written == b.param_written and
            a.param_read == b.param_read and
            a.param_captured == b.param_captured;
    }
};

pub const PreRouteContext = struct {
    producer: low.Producer = .{},
    summary: *const low.dse.FnSummary,
};

pub const pre_route_salt: u64 = 0x505245524f555445;

pub const helper_sym_base: u32 = 0xffff_ff00;
pub const helper_names = [_][]const u8{ "memcpy", "memmove", "memset", "fma", "fmaf", "__tls_get_addr" };
pub const tls_get_addr_sym: u32 = helper_sym_base + 5;

pub fn helperIndex(name: []const u8) ?u32 {
    for (helper_names, 0..) |h, i| {
        if (std.mem.eql(u8, name, h)) return @intCast(i);
    }
    return null;
}

pub const Stats = struct {
    served_hits: u64 = 0,
    memory_hits: u64 = 0,
    disk_hits: u64 = 0,
    misses: u64 = 0,
    collisions: u64 = 0,
    sampled_recompiles: u64 = 0,
    sample_mismatches: u64 = 0,
    published: u64 = 0,
    evictions: u64 = 0,
    duplicate_batch_checks: u64 = 0,
};

pub const CanonicalInput = struct {
    canon: []u8,
    digest: Digest,
    ref_symbols: []low.SymbolId,
    ref_locs: []u32,

    pub fn deinit(self: *CanonicalInput, gpa: Allocator) void {
        gpa.free(self.canon);
        gpa.free(self.ref_symbols);
        gpa.free(self.ref_locs);
        self.* = undefined;
    }

    pub fn localSymbolOf(self: *const CanonicalInput, sym: low.SymbolId) ?u32 {
        for (self.ref_symbols, 0..) |s, k| {
            if (s == sym) return @intCast(k);
        }
        return null;
    }

    pub fn localLocOf(self: *const CanonicalInput, loc: u32) ?u32 {
        if (loc == 0) return 0;
        for (self.ref_locs, 0..) |l, k| {
            if (l == loc) return @intCast(k + 1);
        }
        return null;
    }

    pub fn buildBorrowed(
        scratch: Allocator,
        m: *const low.Module,
        symbol: low.SymbolId,
        recipe: Recipe,
        hash_override: ?*const fn ([]const u8) Digest,
    ) Allocator.Error!CanonicalInput {
        return buildWithScratchEx(scratch, scratch, m, symbol, recipe, hash_override, null);
    }

    pub fn buildPreRouteBorrowed(
        scratch: Allocator,
        m: *const low.Module,
        symbol: low.SymbolId,
        recipe: Recipe,
        hash_override: ?*const fn ([]const u8) Digest,
        pre_route: PreRouteContext,
    ) Allocator.Error!CanonicalInput {
        var r = recipe;
        r.salt ^= pre_route_salt;
        return buildWithScratchEx(scratch, scratch, m, symbol, r, hash_override, pre_route);
    }

    pub fn clone(self: *const CanonicalInput, gpa: Allocator) Allocator.Error!CanonicalInput {
        return self.cloneForCache(gpa, true);
    }

    pub fn cloneForCache(self: *const CanonicalInput, gpa: Allocator, keep_canon: bool) Allocator.Error!CanonicalInput {
        const canon: []u8 = if (keep_canon) try gpa.dupe(u8, self.canon) else &.{};
        errdefer gpa.free(canon);
        const ref_symbols = try gpa.dupe(low.SymbolId, self.ref_symbols);
        errdefer gpa.free(ref_symbols);
        const ref_locs = try gpa.dupe(u32, self.ref_locs);
        return .{
            .canon = canon,
            .digest = self.digest,
            .ref_symbols = ref_symbols,
            .ref_locs = ref_locs,
        };
    }

    pub fn build(
        gpa: Allocator,
        m: *const low.Module,
        symbol: low.SymbolId,
        recipe: Recipe,
        hash_override: ?*const fn ([]const u8) Digest,
    ) Allocator.Error!CanonicalInput {
        return buildWithScratchEx(gpa, gpa, m, symbol, recipe, hash_override, null);
    }

    pub fn buildWithScratch(
        out_gpa: Allocator,
        gpa: Allocator,
        m: *const low.Module,
        symbol: low.SymbolId,
        recipe: Recipe,
        hash_override: ?*const fn ([]const u8) Digest,
    ) Allocator.Error!CanonicalInput {
        return buildWithScratchEx(out_gpa, gpa, m, symbol, recipe, hash_override, null);
    }

    fn buildWithScratchEx(
        out_gpa: Allocator,
        gpa: Allocator,
        m: *const low.Module,
        symbol: low.SymbolId,
        recipe: Recipe,
        hash_override: ?*const fn ([]const u8) Digest,
        pre_route: ?PreRouteContext,
    ) Allocator.Error!CanonicalInput {
        const f = m.body(symbol).?;
        var sink = KeySink.init(gpa, hash_override != null);
        defer sink.deinit();
        var ref_syms: std.ArrayList(low.SymbolId) = .empty;
        defer ref_syms.deinit(gpa);
        var sym_map: std.AutoHashMapUnmanaged(low.SymbolId, u32) = .empty;
        defer sym_map.deinit(gpa);
        var ref_sigs: std.ArrayList(low.SigId) = .empty;
        defer ref_sigs.deinit(gpa);
        var sig_map: std.AutoHashMapUnmanaged(low.SigId, u32) = .empty;
        defer sig_map.deinit(gpa);
        var ref_intrinsics: std.ArrayList(low.Op) = .empty;
        defer ref_intrinsics.deinit(gpa);
        var intr_map: std.AutoHashMapUnmanaged(u16, u32) = .empty;
        defer intr_map.deinit(gpa);
        var ref_locs: std.ArrayList(u32) = .empty;
        defer ref_locs.deinit(gpa);
        var loc_map: std.AutoHashMapUnmanaged(u32, u32) = .empty;
        defer loc_map.deinit(gpa);

        try sink.putInt(u32, cache_version);
        try sink.appendByte(@backingInt(recipe.architecture));
        try sink.appendByte(recipe.format);
        try sink.putInt(u32, recipe.required_features);
        try sink.appendByte(recipe.vector_bytes);
        try sink.appendByte(@backingInt(recipe.slot_mode));
        const flags: u8 = @as(u8, @intFromBool(recipe.frame_pointers)) |
            (@as(u8, @intFromBool(recipe.include_locs)) << 1) |
            (@as(u8, @intFromBool(recipe.pic)) << 2) |
            (@as(u8, @intFromBool(recipe.static)) << 3) |
            (@as(u8, @intFromBool(recipe.async_unwind)) << 4) |
            (@as(u8, @intFromBool(recipe.optimize_for_size)) << 5);
        try sink.appendByte(flags);
        try sink.putInt(u64, recipe.salt);
        try sink.putBytes(recipe.row_name);

        try writeSignature(&sink, m, f.sig);

        try sink.putInt(u32, @intCast(f.blocks.len));
        for (f.blocks) |blk| {
            var rec: [11]u8 = undefined;
            std.mem.writeInt(u32, rec[0..4], blk.first, .little);
            std.mem.writeInt(u32, rec[4..8], blk.count, .little);
            std.mem.writeInt(u16, rec[8..10], blk.params, .little);
            rec[10] = @intFromBool(blk.cold);
            try sink.appendSlice(&rec);
        }

        try sink.putInt(u32, @intCast(f.slots.len));
        for (f.slots) |slot| {
            var rec: [5]u8 = undefined;
            std.mem.writeInt(u32, rec[0..4], slot.size, .little);
            rec[4] = slot.align_log2;
            try sink.appendSlice(&rec);
        }

        try sink.putInt(u32, @intCast(f.facts.len));
        for (f.facts) |stated| {
            const fact_id: u32 = if (stated.fact.kind == .mem and stated.fact.object == .data)
                try internSym(gpa, &ref_syms, &sym_map, stated.fact.id)
            else
                stated.fact.id;
            var rec: [26]u8 = undefined;
            std.mem.writeInt(u32, rec[0..4], stated.value, .little);
            rec[4] = @backingInt(stated.fact.kind);
            rec[5] = @backingInt(stated.fact.object);
            std.mem.writeInt(u32, rec[6..10], fact_id, .little);
            std.mem.writeInt(u64, rec[10..18], stated.fact.lo, .little);
            std.mem.writeInt(u64, rec[18..26], stated.fact.hi, .little);
            try sink.appendSlice(&rec);
        }

        var stack_extra_kind: [1024]u8 = undefined;
        const extra_kind = if (f.extra.len <= stack_extra_kind.len)
            stack_extra_kind[0..f.extra.len]
        else
            try gpa.alloc(u8, f.extra.len);
        defer if (f.extra.len > stack_extra_kind.len) gpa.free(extra_kind);
        @memset(extra_kind, 0);

        const inst_len = f.insts.len;
        const ops = f.insts.items(.op);
        const tys = f.insts.items(.ty);
        const auxs = f.insts.items(.aux);
        const as = f.insts.items(.a);
        const bs = f.insts.items(.b);

        try sink.putInt(u32, @intCast(inst_len));
        for (0..inst_len) |i| {
            const o = ops[i];
            var a = as[i];
            const b = bs[i];
            if (o == .symbol_addr or o == .tls_addr) {
                a = try internSym(gpa, &ref_syms, &sym_map, a);
            } else if (o == .call or o == .tail_call) {
                extra_kind[a] = 1;
            } else if (o == .call_indirect or o == .tail_call_indirect) {
                extra_kind[a] = 2;
            }
            if (o.isCore()) {
                var rec: [13]u8 = undefined;
                rec[0] = 0;
                std.mem.writeInt(u16, rec[1..3], @backingInt(o), .little);
                rec[3] = @backingInt(tys[i]);
                rec[4] = auxs[i];
                std.mem.writeInt(u32, rec[5..9], a, .little);
                std.mem.writeInt(u32, rec[9..13], b, .little);
                try sink.appendSlice(&rec);
            } else {
                const local_intr = try internIntrinsic(gpa, &ref_intrinsics, &intr_map, o);
                var rec: [15]u8 = undefined;
                rec[0] = 1;
                std.mem.writeInt(u32, rec[1..5], local_intr, .little);
                rec[5] = @backingInt(tys[i]);
                rec[6] = auxs[i];
                std.mem.writeInt(u32, rec[7..11], a, .little);
                std.mem.writeInt(u32, rec[11..15], b, .little);
                try sink.appendSlice(&rec);
            }
        }

        try sink.putInt(u32, @intCast(f.extra.len));
        for (f.extra, extra_kind) |word, kind| {
            const mapped: u32 = switch (kind) {
                1 => try internSym(gpa, &ref_syms, &sym_map, word),
                2 => try internSig(gpa, &ref_sigs, &sig_map, word),
                else => word,
            };
            try sink.putInt(u32, mapped);
        }

        try sink.putInt(u32, @intCast(ref_syms.items.len));
        for (ref_syms.items) |sid| {
            const s = m.symbol(sid);
            try sink.appendByte(@backingInt(s.kind));
            try sink.appendByte(@intFromBool(s.linkage != .import));
            try sink.putInt(u32, s.extent);
            if (s.sig != low.none) {
                try sink.appendByte(1);
                try writeSignature(&sink, m, s.sig);
            } else {
                try sink.appendByte(0);
            }
            if (pre_route) |pr| {
                const cs = CalleeSummary.fromFnSummary(pr.summary, sid);
                const sbits: u8 = @as(u8, @intFromBool(cs.writes_global)) |
                    (@as(u8, @intFromBool(cs.may_trap_or_loop)) << 1) |
                    (@as(u8, @intFromBool(cs.reads_unknown_mem)) << 2);
                var srec: [7]u8 = undefined;
                srec[0] = sbits;
                std.mem.writeInt(u16, srec[1..3], cs.param_written, .little);
                std.mem.writeInt(u16, srec[3..5], cs.param_read, .little);
                std.mem.writeInt(u16, srec[5..7], cs.param_captured, .little);
                try sink.appendSlice(&srec);
            }
        }
        if (pre_route) |pr| {
            try sink.appendByte(pr.producer.faultBits());
        }

        try sink.putInt(u32, @intCast(ref_sigs.items.len));
        for (ref_sigs.items) |sig_id| try writeSignature(&sink, m, sig_id);

        try sink.putInt(u32, @intCast(ref_intrinsics.items.len));
        for (ref_intrinsics.items) |o| {
            const d = m.intrinsicInfo(o).?;
            try sink.putBytes(d.name);
            try sink.appendByte(@backingInt(d.result));
            try sink.appendByte(@backingInt(d.effect));
            try sink.putInt(u32, @intCast(d.operands.len));
            for (d.operands) |t| try sink.appendByte(@backingInt(t));
        }

        if (recipe.include_locs and f.locs.len != 0) {
            try sink.putInt(u32, @intCast(f.locs.len));
            var last_loc: u32 = 0;
            var last_local_loc: u32 = 0;
            for (f.locs) |loc| {
                const local_loc: u32 = if (loc == 0)
                    0
                else if (loc == last_loc)
                    last_local_loc
                else blk: {
                    const mapped = try internLoc(gpa, &ref_locs, &loc_map, loc);
                    last_loc = loc;
                    last_local_loc = mapped;
                    break :blk mapped;
                };
                try sink.putInt(u32, local_loc);
            }
            try sink.putInt(u32, @intCast(ref_locs.items.len));
            for (ref_locs.items) |loc| {
                if (m.locationOf(loc)) |at| {
                    try sink.putBytes(at.file);
                    try sink.putInt(u32, at.line);
                    try sink.putInt(u32, at.column);
                } else {
                    try sink.putBytes("");
                    try sink.putInt(u32, 0);
                    try sink.putInt(u32, 0);
                }
            }
        } else {
            try sink.putInt(u32, 0);
        }

        const canon: []u8 = if (sink.capture) |*c| try out_gpa.dupe(u8, c.items) else &.{};
        errdefer if (canon.len != 0) out_gpa.free(canon);
        const ref_symbols_owned = try out_gpa.dupe(low.SymbolId, ref_syms.items);
        errdefer out_gpa.free(ref_symbols_owned);
        const ref_locs_owned = try out_gpa.dupe(u32, ref_locs.items);
        errdefer out_gpa.free(ref_locs_owned);
        const digest = if (hash_override) |h| h(canon) else sink.finalDigest();
        return .{
            .canon = canon,
            .digest = digest,
            .ref_symbols = ref_symbols_owned,
            .ref_locs = ref_locs_owned,
        };
    }
};

const KeySink = struct {
    hasher: Blake3,
    buf: [4096]u8 = undefined,
    len: usize = 0,
    capture: ?std.ArrayList(u8),
    gpa: Allocator,

    fn init(gpa: Allocator, capture_bytes: bool) KeySink {
        return .{
            .hasher = Blake3.init(.{}),
            .capture = if (capture_bytes) .empty else null,
            .gpa = gpa,
        };
    }

    fn deinit(self: *KeySink) void {
        if (self.capture) |*c| c.deinit(self.gpa);
    }

    fn flush(self: *KeySink) void {
        if (self.len != 0) {
            self.hasher.update(self.buf[0..self.len]);
            self.len = 0;
        }
    }

    fn appendByte(self: *KeySink, b: u8) Allocator.Error!void {
        if (self.capture) |*c| {
            try c.append(self.gpa, b);
            return;
        }
        if (self.len == self.buf.len) self.flush();
        self.buf[self.len] = b;
        self.len += 1;
    }

    fn appendSlice(self: *KeySink, data: []const u8) Allocator.Error!void {
        if (self.capture) |*c| {
            try c.appendSlice(self.gpa, data);
            return;
        }
        if (data.len <= self.buf.len - self.len) {
            @memcpy(self.buf[self.len..][0..data.len], data);
            self.len += data.len;
            return;
        }
        self.flush();
        if (data.len >= self.buf.len) {
            self.hasher.update(data);
        } else {
            @memcpy(self.buf[0..data.len], data);
            self.len = data.len;
        }
    }

    fn putInt(self: *KeySink, comptime T: type, value: T) Allocator.Error!void {
        var bytes: [@sizeOf(T)]u8 = undefined;
        std.mem.writeInt(T, &bytes, value, .little);
        try self.appendSlice(&bytes);
    }

    fn putBytes(self: *KeySink, data: []const u8) Allocator.Error!void {
        try self.putInt(u32, @intCast(data.len));
        try self.appendSlice(data);
    }

    fn finalDigest(self: *KeySink) Digest {
        self.flush();
        var d: Digest = undefined;
        self.hasher.final(&d);
        return d;
    }
};

fn internSym(gpa: Allocator, list: *std.ArrayList(low.SymbolId), map: *std.AutoHashMapUnmanaged(low.SymbolId, u32), id: low.SymbolId) Allocator.Error!u32 {
    const gop = try map.getOrPut(gpa, id);
    if (gop.found_existing) return gop.value_ptr.*;
    const idx: u32 = @intCast(list.items.len);
    try list.append(gpa, id);
    gop.value_ptr.* = idx;
    return idx;
}

fn internSig(gpa: Allocator, list: *std.ArrayList(low.SigId), map: *std.AutoHashMapUnmanaged(low.SigId, u32), id: low.SigId) Allocator.Error!u32 {
    const gop = try map.getOrPut(gpa, id);
    if (gop.found_existing) return gop.value_ptr.*;
    const idx: u32 = @intCast(list.items.len);
    try list.append(gpa, id);
    gop.value_ptr.* = idx;
    return idx;
}

fn internIntrinsic(gpa: Allocator, list: *std.ArrayList(low.Op), map: *std.AutoHashMapUnmanaged(u16, u32), op: low.Op) Allocator.Error!u32 {
    const raw: u16 = @backingInt(op);
    const gop = try map.getOrPut(gpa, raw);
    if (gop.found_existing) return gop.value_ptr.*;
    const idx: u32 = @intCast(list.items.len);
    try list.append(gpa, op);
    gop.value_ptr.* = idx;
    return idx;
}

fn internLoc(gpa: Allocator, list: *std.ArrayList(u32), map: *std.AutoHashMapUnmanaged(u32, u32), loc: u32) Allocator.Error!u32 {
    const gop = try map.getOrPut(gpa, loc);
    if (gop.found_existing) return gop.value_ptr.*;
    const idx: u32 = @intCast(list.items.len + 1);
    try list.append(gpa, loc);
    gop.value_ptr.* = idx;
    return idx;
}

fn writeSignature(sink: *KeySink, m: *const low.Module, sig_id: low.SigId) Allocator.Error!void {
    const sig = m.sig(sig_id);
    try sink.putBytes(m.conventions.items[sig.conv].name);
    try sink.putInt(u16, sig.fixed);
    try sink.putInt(u32, @intCast(sig.params.len));
    for (sig.params) |p| try writeParam(sink, m, p);
    try sink.putInt(u32, @intCast(sig.results.len));
    for (sig.results) |r| try writeParam(sink, m, r);
}

fn writeParam(sink: *KeySink, m: *const low.Module, p: low.Param) Allocator.Error!void {
    try sink.appendByte(@backingInt(p.ty));
    try sink.appendByte(@backingInt(p.ext));
    try sink.putInt(u32, p.extent);
    try sink.putInt(u16, p.span);
    if (p.layout != low.none) {
        const l = m.layouts.items[p.layout];
        try sink.appendByte(1);
        try sink.putInt(u32, l.size);
        try sink.appendByte(l.align_log2);
        try sink.putInt(u32, @intCast(l.fields.len));
        for (l.fields) |field| {
            try sink.putInt(u32, field.offset);
            try sink.appendByte(@backingInt(field.ty));
        }
    } else {
        try sink.appendByte(0);
    }
}

pub fn encodeCode(gpa: Allocator, code: *const layout.Code, input: *const CanonicalInput) Allocator.Error!?[]u8 {
    return encodeCodeWithModule(gpa, null, code, input);
}

pub fn encodeCodeWithModule(gpa: Allocator, m: ?*const low.Module, code: *const layout.Code, input: *const CanonicalInput) Allocator.Error!?[]u8 {
    var buf: std.ArrayList(u8) = .empty;
    errdefer buf.deinit(gpa);
    try putInt(&buf, gpa, u32, code.instructions);
    try putInt(&buf, gpa, u32, code.moves);
    try putInt(&buf, gpa, u32, code.frame_bytes);
    try buf.append(gpa, @intFromBool(code.bare_entry));
    try putInt(&buf, gpa, u32, code.alignment);
    try putInt(&buf, gpa, u32, code.literal_bytes);
    try putInt(&buf, gpa, u32, code.required_features);
    if (code.direct) |d| {
        try buf.append(gpa, 1);
        try putInt(&buf, gpa, u32, d);
    } else {
        try buf.append(gpa, 0);
    }
    try putBytes(&buf, gpa, code.bytes.items);

    try putInt(&buf, gpa, u32, @intCast(code.relocs.items.len));
    for (code.relocs.items) |r| {
        const local_sym: u32 = if (r.symbol == layout.Code.Reloc.own or (r.symbol >= helper_sym_base and r.symbol - helper_sym_base < helper_names.len))
            r.symbol
        else
            input.localSymbolOf(@intCast(r.symbol)) orelse blk: {
                if (m) |mod| {
                    const sid: low.SymbolId = @intCast(r.symbol);
                    if (sid < mod.symbols.items.len) {
                        if (helperIndex(mod.symbol(sid).name)) |hidx| break :blk helper_sym_base + hidx;
                    }
                }
                buf.deinit(gpa);
                return null;
            };
        try putInt(&buf, gpa, u32, r.offset);
        try putInt(&buf, gpa, u32, local_sym);
        try putInt(&buf, gpa, u64, @bitCast(r.addend));
        try buf.append(gpa, @intFromBool(r.branch));
        try buf.append(gpa, @backingInt(r.site.kind));
        try buf.append(gpa, r.site.at);
        try buf.append(gpa, r.site.bytes);
        for (r.site.pieces) |p| {
            try buf.append(gpa, p.lo);
            try buf.append(gpa, p.len);
        }
        try buf.append(gpa, r.site.shift);
        const sflags: u8 = @as(u8, @intFromBool(r.site.signed)) |
            (@as(u8, @intFromBool(r.site.check)) << 1) |
            (@as(u8, @intFromBool(r.site.got)) << 2) |
            (@as(u8, @intFromBool(r.site.thread)) << 3);
        try buf.append(gpa, sflags);
        try buf.append(gpa, r.site.origin);
    }

    try putInt(&buf, gpa, u32, @intCast(code.lines.items.len));
    for (code.lines.items) |row| {
        const local_loc = input.localLocOf(row.loc) orelse {
            buf.deinit(gpa);
            return null;
        };
        try putInt(&buf, gpa, u32, row.offset);
        try putInt(&buf, gpa, u32, local_loc);
    }
    try putBytes(&buf, gpa, code.unwind.items);
    try putInt(&buf, gpa, u32, @intCast(code.tables.items.len));
    for (code.tables.items) |t| {
        try putInt(&buf, gpa, u32, t.jump);
        try putInt(&buf, gpa, u32, t.at);
        try putInt(&buf, gpa, u32, t.count);
        try buf.append(gpa, @intFromBool(t.absolute));
    }

    return try buf.toOwnedSlice(gpa);
}

pub fn decodeCode(gpa: Allocator, payload: []const u8, input: *const CanonicalInput) Allocator.Error!?layout.Code {
    var cursor: usize = 0;
    var code: layout.Code = .{};
    errdefer code.deinit(gpa);

    code.instructions = readInt(payload, &cursor, u32) orelse return null;
    code.moves = readInt(payload, &cursor, u32) orelse return null;
    code.frame_bytes = readInt(payload, &cursor, u32) orelse return null;
    code.bare_entry = (readByte(payload, &cursor) orelse return null) != 0;
    code.alignment = readInt(payload, &cursor, u32) orelse return null;
    code.literal_bytes = readInt(payload, &cursor, u32) orelse return null;
    code.required_features = readInt(payload, &cursor, u32) orelse return null;
    const has_direct = readByte(payload, &cursor) orelse return null;
    if (has_direct != 0) {
        code.direct = readInt(payload, &cursor, u32) orelse return null;
    }
    const raw_bytes = readBytes(payload, &cursor) orelse return null;
    if (code.literal_bytes > raw_bytes.len) return null;
    code.bytes = .fromOwnedSlice(try gpa.dupe(u8, raw_bytes));

    const reloc_count = readInt(payload, &cursor, u32) orelse return null;
    try code.relocs.ensureTotalCapacityPrecise(gpa, reloc_count);
    for (0..reloc_count) |_| {
        const offset = readInt(payload, &cursor, u32) orelse return null;
        const local_sym = readInt(payload, &cursor, u32) orelse return null;
        const resolved_sym: u32 = if (local_sym == layout.Code.Reloc.own or (local_sym >= helper_sym_base and local_sym - helper_sym_base < helper_names.len))
            local_sym
        else blk: {
            if (local_sym >= input.ref_symbols.len) return null;
            break :blk input.ref_symbols[local_sym];
        };
        const addend: i64 = @bitCast(readInt(payload, &cursor, u64) orelse return null);
        const branch = (readByte(payload, &cursor) orelse return null) != 0;
        const kind_raw = readByte(payload, &cursor) orelse return null;
        if (kind_raw > @backingInt(isa.machine.Reloc.Mode.pcrel_lo12)) return null;
        const at = readByte(payload, &cursor) orelse return null;
        const bytes = readByte(payload, &cursor) orelse return null;
        var pieces: [4]isa.machine.Reloc.Piece = undefined;
        for (&pieces) |*p| {
            const lo = readByte(payload, &cursor) orelse return null;
            const len = readByte(payload, &cursor) orelse return null;
            if (lo > 63 or len > 127) return null;
            p.* = .{ .lo = @intCast(lo), .len = @intCast(len) };
        }
        const shift = readByte(payload, &cursor) orelse return null;
        if (shift > 63) return null;
        const sflags = readByte(payload, &cursor) orelse return null;
        const origin = readByte(payload, &cursor) orelse return null;
        code.relocs.appendAssumeCapacity(.{
            .offset = offset,
            .symbol = resolved_sym,
            .branch = branch,
            .addend = addend,
            .site = .{
                .kind = @fromBackingInt(@as(u3, @intCast(kind_raw))),
                .at = at,
                .bytes = bytes,
                .pieces = pieces,
                .shift = @intCast(shift),
                .signed = (sflags & 1) != 0,
                .check = (sflags & 2) != 0,
                .got = (sflags & 4) != 0,
                .thread = (sflags & 8) != 0,
                .origin = origin,
            },
        });
    }

    const line_count = readInt(payload, &cursor, u32) orelse return null;
    if (line_count != 0) {
        try code.lines.ensureTotalCapacityPrecise(gpa, line_count);
        for (0..line_count) |_| {
            const offset = readInt(payload, &cursor, u32) orelse return null;
            const local_loc = readInt(payload, &cursor, u32) orelse return null;
            const loc: u32 = if (local_loc == 0) 0 else blk: {
                if (local_loc > input.ref_locs.len) return null;
                break :blk input.ref_locs[local_loc - 1];
            };
            code.lines.appendAssumeCapacity(.{ .offset = offset, .loc = loc });
        }
    }

    const raw_unwind = readBytes(payload, &cursor) orelse return null;
    if (raw_unwind.len != 0) code.unwind = .fromOwnedSlice(try gpa.dupe(u8, raw_unwind));

    const table_count = readInt(payload, &cursor, u32) orelse return null;
    try code.tables.ensureTotalCapacityPrecise(gpa, table_count);
    for (0..table_count) |_| {
        const jump = readInt(payload, &cursor, u32) orelse return null;
        const at = readInt(payload, &cursor, u32) orelse return null;
        const count = readInt(payload, &cursor, u32) orelse return null;
        const absolute = (readByte(payload, &cursor) orelse return null) != 0;
        code.tables.appendAssumeCapacity(.{ .jump = jump, .at = at, .count = count, .absolute = absolute });
    }

    if (cursor != payload.len) return null;
    return code;
}

pub fn codesEqual(a: *const layout.Code, b: *const layout.Code) bool {
    if (a.frame_bytes != b.frame_bytes or
        a.bare_entry != b.bare_entry or
        a.alignment != b.alignment or
        a.literal_bytes != b.literal_bytes or
        a.required_features != b.required_features or
        a.direct != b.direct) return false;
    if (!std.mem.eql(u8, a.bytes.items, b.bytes.items)) return false;
    if (!std.mem.eql(u8, a.unwind.items, b.unwind.items)) return false;
    if (a.tables.items.len != b.tables.items.len) return false;
    for (a.tables.items, b.tables.items) |ta, tb| if (!std.meta.eql(ta, tb)) return false;
    if (a.relocs.items.len != b.relocs.items.len) return false;
    for (a.relocs.items, b.relocs.items) |ra, rb| {
        if (ra.offset != rb.offset or ra.symbol != rb.symbol or ra.branch != rb.branch or ra.addend != rb.addend) return false;
        if (!std.meta.eql(ra.site, rb.site)) return false;
    }
    if (a.lines.items.len != b.lines.items.len) return false;
    for (a.lines.items, b.lines.items) |la, lb| {
        if (la.offset != lb.offset or la.loc != lb.loc) return false;
    }
    return true;
}

pub const LookupResult = union(enum) {
    hit_memory: []const u8,
    hit_disk_cached: struct { payload: []const u8, entry_idx: usize },
    hit_disk: []u8,
    collision,
    miss,
};

pub const stripe_count: usize = 64;

fn stripeIndex(digest: Digest) usize {
    return digest[0] & (stripe_count - 1);
}

fn shardSlot(shard_byte: u8) usize {
    return shard_byte >> 6;
}

pub const Cache = struct {
    gpa: Allocator,
    dir_path: ?[]const u8 = null,
    io: ?std.Io = null,
    max_entries: usize = 65536,
    sample_every: u32 = 0,
    hash_override: ?*const fn ([]const u8) Digest = null,
    stats: Stats = .{},
    entries: std.ArrayListUnmanaged(Entry) = .empty,
    live_count: usize = 0,
    evict_cursor: usize = 0,
    disk_seq: u64 = 0,
    dir_loaded: bool = false,
    batch_mode: bool = false,
    loaded_shards: [256]bool = @splat(false),
    dirty_shards: [256]bool = @splat(false),
    shard_storage: [256]?[]u8 = @splat(null),
    sync: *Sync,

    const StripeEntry = struct {
        digest: Digest,
        canon: []const u8,
        payload: []const u8,
        entry_idx: usize,
        owned: bool = true,
        pinned: bool = false,
        alive: bool = true,
        from_disk: bool = false,
        disk_counted: bool = false,
    };

    const Stripe = struct {
        mutex: parallel.Mutex align(std.atomic.cache_line) = .{},
        items: std.ArrayListUnmanaged(StripeEntry) = .empty,
        free_slots: std.ArrayListUnmanaged(usize) = .empty,
        buckets: std.AutoHashMapUnmanaged(Digest, std.ArrayListUnmanaged(usize)) = .empty,
        shard_refs: [4]usize = @splat(0),

        fn deinit(self: *Stripe, gpa: Allocator) void {
            self.items.deinit(gpa);
            self.free_slots.deinit(gpa);
            var it = self.buckets.valueIterator();
            while (it.next()) |list| list.deinit(gpa);
            self.buckets.deinit(gpa);
        }

        fn findLocal(self: *const Stripe, digest: Digest, canon: []const u8, check_canon: bool) ?usize {
            const list = self.buckets.get(digest) orelse return null;
            for (list.items) |local_idx| {
                const e = self.items.items[local_idx];
                if (!e.alive) continue;
                if (!check_canon or std.mem.eql(u8, e.canon, canon)) return local_idx;
            }
            return null;
        }
    };

    const Sync = struct {
        stripes: [stripe_count]Stripe = @splat(.{}),
        entries_mutex: parallel.Mutex align(std.atomic.cache_line) = .{},
        preload_mutex: parallel.Mutex = .{},
        free_entry_slots: std.ArrayListUnmanaged(usize) = .empty,
        wa: parallel.WorkerAllocator,
        disk_seq: std.atomic.Value(u64) = std.atomic.Value(u64).init(0),
        dir_loaded: std.atomic.Value(bool) = std.atomic.Value(bool).init(false),
    };

    pub const Entry = struct {
        digest: Digest,
        canon: []const u8,
        payload: []const u8,
        owned: bool = true,
        pinned: bool = false,
        alive: bool = true,
        from_disk: bool = false,
        disk_counted: bool = false,
        stripe_local: usize = 0,
    };

    pub const Config = struct {
        dir_path: ?[]const u8 = null,
        io: ?std.Io = null,
        max_entries: usize = 65536,
        sample_every: u32 = 0,
        hash_override: ?*const fn ([]const u8) Digest = null,
    };

    pub fn init(gpa: Allocator, config: Config) Allocator.Error!Cache {
        const dir_path = if (config.dir_path) |p| try gpa.dupe(u8, p) else null;
        errdefer if (dir_path) |p| gpa.free(p);
        const sync = try gpa.create(Sync);
        sync.* = .{ .wa = parallel.WorkerAllocator.init(gpa) };
        return .{
            .gpa = gpa,
            .dir_path = dir_path,
            .io = config.io,
            .max_entries = config.max_entries,
            .sample_every = config.sample_every,
            .hash_override = config.hash_override,
            .sync = sync,
        };
    }

    pub fn deinit(self: *Cache) void {
        if (self.dir_path) |p| self.gpa.free(p);
        for (self.entries.items) |*e| {
            if (e.alive and e.owned) {
                self.gpa.free(e.canon);
                self.gpa.free(e.payload);
            }
        }
        for (self.shard_storage) |maybe| if (maybe) |b| self.gpa.free(b);
        self.entries.deinit(self.gpa);
        for (&self.sync.stripes) |*stripe| stripe.deinit(self.gpa);
        self.sync.free_entry_slots.deinit(self.gpa);
        self.gpa.destroy(self.sync);
        self.* = undefined;
    }

    fn alloc(self: *const Cache) Allocator {
        return self.sync.wa.allocator();
    }

    pub fn preloadDir(self: *Cache, jobs: usize) Allocator.Error!void {
        if (self.sync.dir_loaded.load(.acquire)) return;
        self.sync.preload_mutex.lock();
        defer self.sync.preload_mutex.unlock();
        if (self.sync.dir_loaded.load(.acquire)) return;
        const dir = self.dir_path orelse return;
        const io = self.io orelse return;
        self.dir_loaded = true;
        self.sync.dir_loaded.store(true, .release);
        if (self.max_entries == 0) return;

        var raw: [256]?[]u8 = @splat(null);
        const la = self.alloc();
        errdefer {
            for (raw) |maybe| if (maybe) |b| la.free(b);
        }
        var oom = std.atomic.Value(bool).init(false);
        const ReadCtx = struct {
            la: Allocator,
            io: std.Io,
            dir: []const u8,
            raw: *[256]?[]u8,
            oom: *std.atomic.Value(bool),

            pub fn work(ctx: @This(), _: usize, shard_idx: usize) void {
                if (ctx.oom.load(.monotonic)) return;
                var path_buf: [512]u8 = undefined;
                const path = std.fmt.bufPrint(&path_buf, "{s}/s/{x:0>2}.zfb", .{ ctx.dir, shard_idx }) catch return;
                const bytes = std.Io.Dir.cwd().readFileAlloc(ctx.io, path, ctx.la, .limited(max_shard_bytes)) catch |err| switch (err) {
                    error.OutOfMemory => {
                        ctx.oom.store(true, .monotonic);
                        return;
                    },
                    else => return,
                };
                ctx.raw[shard_idx] = bytes;
            }
        };
        parallel.run(jobs, 256, ReadCtx{ .la = la, .io = io, .dir = dir, .raw = &raw, .oom = &oom });
        if (oom.load(.monotonic)) return error.OutOfMemory;

        const check_canon = self.hash_override != null;
        for (&raw, 0..) |*maybe, shard_idx| {
            const stripe = &self.sync.stripes[shard_idx & (stripe_count - 1)];
            const slot = shardSlot(@intCast(shard_idx));
            const bytes = maybe.* orelse {
                stripe.mutex.lock();
                self.loaded_shards[shard_idx] = true;
                stripe.mutex.unlock();
                continue;
            };
            stripe.mutex.lock();
            defer stripe.mutex.unlock();
            const full = blk: {
                self.sync.entries_mutex.lock();
                defer self.sync.entries_mutex.unlock();
                break :blk self.live_count >= self.max_entries;
            };
            if (bytes.len < file_magic.len or !std.mem.eql(u8, bytes[0..file_magic.len], file_magic) or full) {
                la.free(bytes);
                maybe.* = null;
                self.loaded_shards[shard_idx] = !full;
                continue;
            }
            var cursor: usize = file_magic.len;
            var complete = true;
            var added: usize = 0;
            while (cursor < bytes.len) {
                if (cursor + Blake3.digest_length > bytes.len) break;
                var digest: Digest = undefined;
                @memcpy(&digest, bytes[cursor..][0..Blake3.digest_length]);
                cursor += Blake3.digest_length;
                const stored_canon = readBytes(bytes, &cursor) orelse break;
                const stored_payload = readBytes(bytes, &cursor) orelse break;
                if (digest[0] != @as(u8, @intCast(shard_idx))) continue;
                if (stripe.findLocal(digest, stored_canon, check_canon) != null) continue;
                const inserted = try self.insertUnderStripeLocked(stripe, digest, stored_canon, stored_payload, false, false, true);
                if (!inserted) {
                    complete = false;
                    break;
                }
                added += 1;
            }
            if (added != 0) {
                self.shard_storage[shard_idx] = bytes;
                stripe.shard_refs[slot] += added;
            } else {
                la.free(bytes);
            }
            maybe.* = null;
            self.loaded_shards[shard_idx] = complete;
        }
    }

    pub fn retained(self: *const Cache, digest: Digest, canon: []const u8) ?[]const u8 {
        const stripe = &self.sync.stripes[stripeIndex(digest)];
        const check_canon = self.hash_override != null;
        stripe.mutex.lock();
        defer stripe.mutex.unlock();
        const local_idx = stripe.findLocal(digest, canon, check_canon) orelse return null;
        return stripe.items.items[local_idx].payload;
    }

    fn insertUnderStripeLocked(
        self: *Cache,
        stripe: *Stripe,
        digest: Digest,
        canon: []const u8,
        payload: []const u8,
        owned: bool,
        pinned: bool,
        from_disk: bool,
    ) Allocator.Error!bool {
        const la = self.alloc();
        const reuse_local = stripe.free_slots.items.len != 0;
        const local_idx = if (reuse_local)
            stripe.free_slots.items[stripe.free_slots.items.len - 1]
        else
            stripe.items.items.len;

        if (!reuse_local) try stripe.items.ensureUnusedCapacity(la, 1);
        const gop = try stripe.buckets.getOrPut(la, digest);
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        try gop.value_ptr.ensureUnusedCapacity(la, 1);

        var entry_idx: usize = 0;
        {
            self.sync.entries_mutex.lock();
            defer self.sync.entries_mutex.unlock();
            if (self.live_count >= self.max_entries) {
                if (gop.value_ptr.items.len == 0) {
                    gop.value_ptr.deinit(la);
                    _ = stripe.buckets.remove(digest);
                }
                return false;
            }
            const entry: Entry = .{
                .digest = digest,
                .canon = canon,
                .payload = payload,
                .owned = owned,
                .pinned = pinned,
                .alive = true,
                .from_disk = from_disk,
                .disk_counted = false,
                .stripe_local = local_idx,
            };
            if (self.sync.free_entry_slots.pop()) |free_idx| {
                entry_idx = free_idx;
                self.entries.items[free_idx] = entry;
            } else {
                entry_idx = self.entries.items.len;
                self.entries.append(la, entry) catch |err| {
                    if (gop.value_ptr.items.len == 0) {
                        gop.value_ptr.deinit(la);
                        _ = stripe.buckets.remove(digest);
                    }
                    return err;
                };
            }
            self.live_count += 1;
        }

        const se: StripeEntry = .{
            .digest = digest,
            .canon = canon,
            .payload = payload,
            .entry_idx = entry_idx,
            .owned = owned,
            .pinned = pinned,
            .alive = true,
            .from_disk = from_disk,
            .disk_counted = false,
        };
        if (reuse_local) {
            _ = stripe.free_slots.pop();
            stripe.items.items[local_idx] = se;
        } else {
            stripe.items.appendAssumeCapacity(se);
        }
        gop.value_ptr.appendAssumeCapacity(local_idx);
        return true;
    }

    pub fn pin(self: *Cache, digest: Digest, canon: []const u8) bool {
        const stripe = &self.sync.stripes[stripeIndex(digest)];
        const check_canon = self.hash_override != null;
        stripe.mutex.lock();
        defer stripe.mutex.unlock();
        const local_idx = stripe.findLocal(digest, canon, check_canon) orelse return false;
        const se = &stripe.items.items[local_idx];
        se.pinned = true;
        self.sync.entries_mutex.lock();
        self.entries.items[se.entry_idx].pinned = true;
        self.sync.entries_mutex.unlock();
        return true;
    }

    pub fn unpin(self: *Cache, digest: Digest, canon: []const u8) bool {
        const stripe = &self.sync.stripes[stripeIndex(digest)];
        const check_canon = self.hash_override != null;
        stripe.mutex.lock();
        defer stripe.mutex.unlock();
        const local_idx = stripe.findLocal(digest, canon, check_canon) orelse return false;
        const se = &stripe.items.items[local_idx];
        se.pinned = false;
        self.sync.entries_mutex.lock();
        self.entries.items[se.entry_idx].pinned = false;
        self.sync.entries_mutex.unlock();
        return true;
    }

    pub fn markDiskCounted(self: *Cache, entry_idx: usize) bool {
        const meta = blk: {
            self.sync.entries_mutex.lock();
            defer self.sync.entries_mutex.unlock();
            const e = self.entries.items[entry_idx];
            if (!e.alive or e.disk_counted) return false;
            break :blk .{ .digest = e.digest, .local = e.stripe_local };
        };
        const stripe = &self.sync.stripes[stripeIndex(meta.digest)];
        stripe.mutex.lock();
        defer stripe.mutex.unlock();
        self.sync.entries_mutex.lock();
        defer self.sync.entries_mutex.unlock();
        const e = &self.entries.items[entry_idx];
        if (!e.alive or e.disk_counted) return false;
        e.disk_counted = true;
        stripe.items.items[meta.local].disk_counted = true;
        return true;
    }

    pub fn lookupFrozen(self: *const Cache, alloc_in: Allocator, input: *const CanonicalInput) Allocator.Error!LookupResult {
        const stripe = &self.sync.stripes[stripeIndex(input.digest)];
        const check_canon = self.hash_override != null;
        var saw_collision = false;
        var shard_loaded = false;
        {
            stripe.mutex.lock();
            defer stripe.mutex.unlock();
            if (stripe.buckets.get(input.digest)) |list| {
                for (list.items) |local_idx| {
                    const e = stripe.items.items[local_idx];
                    if (!e.alive) continue;
                    if (!check_canon or std.mem.eql(u8, e.canon, input.canon)) {
                        if (e.from_disk and !e.disk_counted) {
                            return .{ .hit_disk_cached = .{ .payload = e.payload, .entry_idx = e.entry_idx } };
                        }
                        return .{ .hit_memory = e.payload };
                    }
                    saw_collision = true;
                }
            }
            shard_loaded = self.loaded_shards[input.digest[0]];
        }
        if (!shard_loaded) if (self.dir_path) |dir| if (self.io) |io| {
            const disk = try readDiskShard(alloc_in, io, dir, input.digest, input.canon, check_canon);
            switch (disk) {
                .hit => |bytes| return .{ .hit_disk = bytes },
                .collision => saw_collision = true,
                .miss => {},
            }
        };
        return if (saw_collision) .collision else .miss;
    }

    pub fn publishMemoryOnly(self: *Cache, input: *const CanonicalInput, payload: []const u8) Allocator.Error!void {
        if (self.max_entries == 0) return;
        const stripe = &self.sync.stripes[stripeIndex(input.digest)];
        const check_canon = self.hash_override != null;
        {
            stripe.mutex.lock();
            defer stripe.mutex.unlock();
            if (stripe.findLocal(input.digest, input.canon, check_canon) != null) return;
        }
        const la = self.alloc();
        const owned_canon: []const u8 = if (check_canon) try la.dupe(u8, input.canon) else &.{};
        var take_ownership = false;
        defer if (!take_ownership) {
            if (owned_canon.len != 0) la.free(owned_canon);
        };
        const owned_payload = try la.dupe(u8, payload);
        defer if (!take_ownership) {
            la.free(owned_payload);
        };

        while (true) {
            stripe.mutex.lock();
            if (stripe.findLocal(input.digest, input.canon, check_canon) != null) {
                stripe.mutex.unlock();
                return;
            }
            const inserted = self.insertUnderStripeLocked(stripe, input.digest, owned_canon, owned_payload, true, false, false) catch |err| {
                stripe.mutex.unlock();
                return err;
            };
            stripe.mutex.unlock();
            if (inserted) {
                take_ownership = true;
                return;
            }
            if (!self.evictOne()) return;
        }
    }

    pub const PublishResult = struct {
        ok: bool,
        retained: bool,
    };

    pub fn publish(self: *Cache, input: *const CanonicalInput, payload: []const u8, pinned: bool) Allocator.Error!bool {
        return (try self.publishRetained(input, payload, pinned)).ok;
    }

    pub fn publishRetained(self: *Cache, input: *const CanonicalInput, payload: []const u8, pinned: bool) Allocator.Error!PublishResult {
        const stripe = &self.sync.stripes[stripeIndex(input.digest)];
        const check_canon = self.hash_override != null;
        {
            stripe.mutex.lock();
            defer stripe.mutex.unlock();
            if (stripe.findLocal(input.digest, input.canon, check_canon)) |local_idx| {
                const se = &stripe.items.items[local_idx];
                if (pinned) {
                    se.pinned = true;
                    self.sync.entries_mutex.lock();
                    self.entries.items[se.entry_idx].pinned = true;
                    self.sync.entries_mutex.unlock();
                }
                return .{ .ok = std.mem.eql(u8, se.payload, payload), .retained = true };
            }
        }

        const la = self.alloc();
        var in_mem = false;
        if (self.max_entries != 0) {
            const owned_canon: []const u8 = if (check_canon) try la.dupe(u8, input.canon) else &.{};
            var take_ownership = false;
            defer if (!take_ownership) {
                if (owned_canon.len != 0) la.free(owned_canon);
            };
            const owned_payload = try la.dupe(u8, payload);
            defer if (!take_ownership) {
                la.free(owned_payload);
            };

            while (true) {
                stripe.mutex.lock();
                if (stripe.findLocal(input.digest, input.canon, check_canon)) |local_idx| {
                    const se = &stripe.items.items[local_idx];
                    if (pinned) {
                        se.pinned = true;
                        self.sync.entries_mutex.lock();
                        self.entries.items[se.entry_idx].pinned = true;
                        self.sync.entries_mutex.unlock();
                    }
                    const eq = std.mem.eql(u8, se.payload, payload);
                    stripe.mutex.unlock();
                    return .{ .ok = eq, .retained = true };
                }
                const inserted = self.insertUnderStripeLocked(stripe, input.digest, owned_canon, owned_payload, true, pinned, false) catch |err| {
                    stripe.mutex.unlock();
                    return err;
                };
                if (inserted) {
                    take_ownership = true;
                    in_mem = true;
                    if (self.dir_path != null and self.io != null and self.batch_mode) {
                        self.dirty_shards[input.digest[0]] = true;
                    }
                    stripe.mutex.unlock();
                    break;
                }
                stripe.mutex.unlock();
                if (!self.evictOne()) break;
            }
        }

        if (self.dir_path) |dir| if (self.io) |io| {
            if (!(self.batch_mode and in_mem)) {
                const seq = self.sync.disk_seq.fetchAdd(1, .monotonic) + 1;
                const disk_canon: []const u8 = if (check_canon) input.canon else &.{};
                stripe.mutex.lock();
                defer stripe.mutex.unlock();
                writeDiskSingleRecord(la, io, dir, input.digest, disk_canon, payload, check_canon, seq) catch {};
            }
        };

        _ = @atomicRmw(u64, &self.stats.published, .Add, 1, .monotonic);
        return .{ .ok = true, .retained = in_mem };
    }

    pub fn flush(self: *Cache, jobs: usize) Allocator.Error!void {
        const dir = self.dir_path orelse return;
        const io = self.io orelse return;
        var dirty: [256]u8 = undefined;
        var dirty_count: usize = 0;
        for (self.dirty_shards, 0..) |is_dirty, b| {
            if (is_dirty) {
                dirty[dirty_count] = @intCast(b);
                dirty_count += 1;
            }
        }
        if (dirty_count == 0) return;

        var shard_dir_buf: [512]u8 = undefined;
        const shard_dir = std.fmt.bufPrint(&shard_dir_buf, "{s}/s", .{dir}) catch return;
        std.Io.Dir.cwd().createDirPath(io, shard_dir) catch return;

        var shard_lists: [256]std.ArrayListUnmanaged(usize) = @splat(.empty);
        defer for (&shard_lists) |*l| l.deinit(self.gpa);
        for (self.entries.items, 0..) |e, idx| {
            if (!e.alive) continue;
            const b = e.digest[0];
            if (!self.dirty_shards[b]) continue;
            try shard_lists[b].append(self.gpa, idx);
        }

        const seq = self.sync.disk_seq.fetchAdd(1, .monotonic) + 1;
        self.disk_seq = seq;
        const la = self.alloc();

        const FlushCtx = struct {
            la: Allocator,
            io: std.Io,
            dir: []const u8,
            entries: []const Entry,
            shard_lists: *const [256]std.ArrayListUnmanaged(usize),
            loaded_shards: *const [256]bool,
            dirty: []const u8,
            check_canon: bool,
            seq: u64,

            pub fn work(ctx: @This(), _: usize, pos: usize) void {
                const shard_byte = ctx.dirty[pos];
                writeDiskShardBatch(ctx.la, ctx.io, ctx.dir, shard_byte, ctx.entries, ctx.shard_lists[shard_byte].items, ctx.loaded_shards[shard_byte], ctx.check_canon, ctx.seq) catch {};
            }
        };
        parallel.run(jobs, dirty_count, FlushCtx{
            .la = la,
            .io = io,
            .dir = dir,
            .entries = self.entries.items,
            .shard_lists = &shard_lists,
            .loaded_shards = &self.loaded_shards,
            .dirty = dirty[0..dirty_count],
            .check_canon = self.hash_override != null,
            .seq = seq,
        });
        @memset(&self.dirty_shards, false);
    }

    fn evictOne(self: *Cache) bool {
        const la = self.alloc();
        var attempts: usize = 0;
        while (true) : (attempts += 1) {
            const candidate = blk: {
                self.sync.entries_mutex.lock();
                defer self.sync.entries_mutex.unlock();
                const n = self.entries.items.len;
                if (n == 0 or attempts >= n) return false;
                var checked: usize = 0;
                while (checked < n) : (checked += 1) {
                    const idx = self.evict_cursor % n;
                    self.evict_cursor = (idx + 1) % n;
                    const e = self.entries.items[idx];
                    if (!e.alive or e.pinned) continue;
                    break :blk .{ .idx = idx, .digest = e.digest };
                }
                return false;
            };

            const stripe = &self.sync.stripes[stripeIndex(candidate.digest)];
            var canon_to_free: []const u8 = &.{};
            var payload_to_free: []const u8 = &.{};
            var slab_to_free: ?[]u8 = null;
            var evicted = false;

            {
                stripe.mutex.lock();
                defer stripe.mutex.unlock();
                self.sync.entries_mutex.lock();
                defer self.sync.entries_mutex.unlock();

                if (candidate.idx < self.entries.items.len) {
                    const e = &self.entries.items[candidate.idx];
                    if (e.alive and !e.pinned and std.mem.eql(u8, &e.digest, &candidate.digest)) {
                        const local_idx = e.stripe_local;
                        const shard_byte = e.digest[0];
                        self.loaded_shards[shard_byte] = false;
                        if (stripe.buckets.getPtr(e.digest)) |list| {
                            for (list.items, 0..) |item_idx, pos| {
                                if (item_idx == local_idx) {
                                    _ = list.swapRemove(pos);
                                    break;
                                }
                            }
                            if (list.items.len == 0) {
                                list.deinit(la);
                                _ = stripe.buckets.remove(e.digest);
                            }
                        }
                        const se = &stripe.items.items[local_idx];
                        se.canon = &.{};
                        se.payload = &.{};
                        se.alive = false;
                        stripe.free_slots.append(la, local_idx) catch {};

                        if (e.owned) {
                            canon_to_free = e.canon;
                            payload_to_free = e.payload;
                        } else {
                            const slot = shardSlot(shard_byte);
                            std.debug.assert(stripe.shard_refs[slot] > 0);
                            stripe.shard_refs[slot] -= 1;
                            if (stripe.shard_refs[slot] == 0) {
                                slab_to_free = self.shard_storage[shard_byte];
                                self.shard_storage[shard_byte] = null;
                            }
                        }
                        e.canon = &.{};
                        e.payload = &.{};
                        e.alive = false;
                        self.live_count -= 1;
                        self.stats.evictions += 1;
                        self.sync.free_entry_slots.append(la, candidate.idx) catch {};
                        evicted = true;
                    }
                }
            }

            if (canon_to_free.len != 0) la.free(canon_to_free);
            if (payload_to_free.len != 0) la.free(payload_to_free);
            if (slab_to_free) |slab| la.free(slab);
            if (evicted) return true;
        }
    }
};

const DiskLookup = union(enum) {
    hit: []u8,
    collision,
    miss,
};

fn readDiskShard(alloc: Allocator, io: std.Io, dir: []const u8, digest: Digest, canon: []const u8, check_canon: bool) Allocator.Error!DiskLookup {
    var path_buf: [512]u8 = undefined;
    const path = std.fmt.bufPrint(&path_buf, "{s}/s/{x:0>2}.zfb", .{ dir, digest[0] }) catch return .miss;
    const raw = std.Io.Dir.cwd().readFileAlloc(io, path, alloc, .limited(max_shard_bytes)) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return .miss,
    };
    defer alloc.free(raw);
    if (raw.len < file_magic.len or !std.mem.eql(u8, raw[0..file_magic.len], file_magic)) return .miss;
    var cursor: usize = file_magic.len;
    var saw_collision = false;
    while (cursor < raw.len) {
        if (cursor + Blake3.digest_length > raw.len) return .miss;
        const stored_digest = raw[cursor..][0..Blake3.digest_length];
        cursor += Blake3.digest_length;
        const stored_canon = readBytes(raw, &cursor) orelse return .miss;
        const stored_payload = readBytes(raw, &cursor) orelse return .miss;
        if (!std.mem.eql(u8, stored_digest, &digest)) continue;
        if (!check_canon or std.mem.eql(u8, stored_canon, canon)) {
            return .{ .hit = try alloc.dupe(u8, stored_payload) };
        }
        saw_collision = true;
    }
    return if (saw_collision) .collision else .miss;
}

fn writeDiskSingleRecord(gpa: Allocator, io: std.Io, dir: []const u8, digest: Digest, canon: []const u8, payload: []const u8, check_canon: bool, seq: u64) !void {
    var shard_dir_buf: [512]u8 = undefined;
    const shard_dir = std.fmt.bufPrint(&shard_dir_buf, "{s}/s", .{dir}) catch return;
    try std.Io.Dir.cwd().createDirPath(io, shard_dir);

    var path_buf: [512]u8 = undefined;
    const final_path = std.fmt.bufPrint(&path_buf, "{s}/{x:0>2}.zfb", .{ shard_dir, digest[0] }) catch return;

    const new_rec_len = Blake3.digest_length + 4 + canon.len + 4 + payload.len;
    if (file_magic.len + new_rec_len > max_shard_bytes) return;

    var out: std.ArrayList(u8) = .empty;
    defer out.deinit(gpa);
    try out.appendSlice(gpa, file_magic);
    try out.appendSlice(gpa, &digest);
    try putBytes(&out, gpa, canon);
    try putBytes(&out, gpa, payload);

    if (std.Io.Dir.cwd().readFileAlloc(io, final_path, gpa, .limited(max_shard_bytes))) |existing| {
        defer gpa.free(existing);
        if (existing.len >= file_magic.len and std.mem.eql(u8, existing[0..file_magic.len], file_magic)) {
            var cursor: usize = file_magic.len;
            while (cursor < existing.len) {
                if (cursor + Blake3.digest_length > existing.len) break;
                const sd = existing[cursor..][0..Blake3.digest_length];
                cursor += Blake3.digest_length;
                const sc = readBytes(existing, &cursor) orelse break;
                const sp = readBytes(existing, &cursor) orelse break;
                if (std.mem.eql(u8, sd, &digest) and (!check_canon or std.mem.eql(u8, sc, canon))) continue;
                const rec_len = Blake3.digest_length + 4 + sc.len + 4 + sp.len;
                if (out.items.len + rec_len > max_shard_bytes) break;
                try out.appendSlice(gpa, sd);
                try putBytes(&out, gpa, sc);
                try putBytes(&out, gpa, sp);
            }
        }
    } else |_| {}

    var tmp_buf: [512]u8 = undefined;
    const tmp_path = std.fmt.bufPrint(&tmp_buf, "{s}/{x:0>2}.tmp.{d}", .{ shard_dir, digest[0], seq }) catch return;
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = tmp_path, .data = out.items });
    std.Io.Dir.cwd().rename(tmp_path, std.Io.Dir.cwd(), final_path, io) catch |err| {
        std.Io.Dir.cwd().deleteFile(io, tmp_path) catch {};
        return err;
    };
}

fn writeDiskShardBatch(
    gpa: Allocator,
    io: std.Io,
    dir: []const u8,
    shard_byte: u8,
    entries: []const Cache.Entry,
    indices: []const usize,
    shard_complete: bool,
    check_canon: bool,
    seq: u64,
) !void {
    var path_buf: [512]u8 = undefined;
    const final_path = std.fmt.bufPrint(&path_buf, "{s}/s/{x:0>2}.zfb", .{ dir, shard_byte }) catch return;

    var out: std.ArrayList(u8) = .empty;
    defer out.deinit(gpa);
    try out.appendSlice(gpa, file_magic);

    for (indices) |idx| {
        const e = entries[idx];
        const rec_len = Blake3.digest_length + 4 + e.canon.len + 4 + e.payload.len;
        if (out.items.len + rec_len > max_shard_bytes) break;
        try out.appendSlice(gpa, &e.digest);
        try putBytes(&out, gpa, e.canon);
        try putBytes(&out, gpa, e.payload);
    }

    if (!shard_complete and out.items.len < max_shard_bytes) if (std.Io.Dir.cwd().readFileAlloc(io, final_path, gpa, .limited(max_shard_bytes))) |existing| {
        defer gpa.free(existing);
        if (existing.len >= file_magic.len and std.mem.eql(u8, existing[0..file_magic.len], file_magic)) {
            var cursor: usize = file_magic.len;
            while (cursor < existing.len) {
                if (cursor + Blake3.digest_length > existing.len) break;
                const sd = existing[cursor..][0..Blake3.digest_length];
                cursor += Blake3.digest_length;
                const sc = readBytes(existing, &cursor) orelse break;
                const sp = readBytes(existing, &cursor) orelse break;
                var present = false;
                for (indices) |idx| {
                    const e = entries[idx];
                    if (std.mem.eql(u8, &e.digest, sd) and (!check_canon or std.mem.eql(u8, e.canon, sc))) {
                        present = true;
                        break;
                    }
                }
                if (present) continue;
                const rec_len = Blake3.digest_length + 4 + sc.len + 4 + sp.len;
                if (out.items.len + rec_len > max_shard_bytes) break;
                try out.appendSlice(gpa, sd);
                try putBytes(&out, gpa, sc);
                try putBytes(&out, gpa, sp);
            }
        }
    } else |_| {};

    var tmp_buf: [512]u8 = undefined;
    const tmp_path = std.fmt.bufPrint(&tmp_buf, "{s}/s/{x:0>2}.tmp.{d}", .{ dir, shard_byte, seq }) catch return;
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = tmp_path, .data = out.items });
    std.Io.Dir.cwd().rename(tmp_path, std.Io.Dir.cwd(), final_path, io) catch |err| {
        std.Io.Dir.cwd().deleteFile(io, tmp_path) catch {};
        return err;
    };
}

fn putInt(buf: *std.ArrayList(u8), gpa: Allocator, comptime T: type, value: T) Allocator.Error!void {
    var bytes: [@sizeOf(T)]u8 = undefined;
    std.mem.writeInt(T, &bytes, value, .little);
    try buf.appendSlice(gpa, &bytes);
}

fn putBytes(buf: *std.ArrayList(u8), gpa: Allocator, data: []const u8) Allocator.Error!void {
    try putInt(buf, gpa, u32, @intCast(data.len));
    try buf.appendSlice(gpa, data);
}

fn readByte(data: []const u8, cursor: *usize) ?u8 {
    if (cursor.* >= data.len) return null;
    const b = data[cursor.*];
    cursor.* += 1;
    return b;
}

fn readInt(data: []const u8, cursor: *usize, comptime T: type) ?T {
    const n = @sizeOf(T);
    if (cursor.* > data.len or data.len - cursor.* < n) return null;
    const v = std.mem.readInt(T, data[cursor.*..][0..n], .little);
    cursor.* += n;
    return v;
}

fn readBytes(data: []const u8, cursor: *usize) ?[]const u8 {
    const len = readInt(data, cursor, u32) orelse return null;
    if (cursor.* > data.len or data.len - cursor.* < len) return null;
    const slice = data[cursor.*..][0..len];
    cursor.* += len;
    return slice;
}

pub fn recipeFor(comptime host: image.Machine, format_tag: u8, f: *const low.Function, frame_pointers: bool, include_locs: bool, salt: u64) Recipe {
    return recipeForWith(host, format_tag, f, frame_pointers, false, include_locs, salt);
}

pub fn recipeForWith(comptime host: image.Machine, format_tag: u8, f: *const low.Function, frame_pointers: bool, async_unwind: bool, include_locs: bool, salt: u64) Recipe {
    return recipeForConfigured(host, format_tag, f, frame_pointers, async_unwind, false, include_locs, salt);
}

pub fn recipeForConfigured(comptime host: image.Machine, format_tag: u8, f: *const low.Function, frame_pointers: bool, async_unwind: bool, optimize_for_size: bool, include_locs: bool, salt: u64) Recipe {
    return .{
        .architecture = host.architecture,
        .format = format_tag,
        .row_name = host.select.row.name,
        .required_features = host.requiredFeatures(),
        .vector_bytes = host.vector_bytes,
        .slot_mode = image.slots(f),
        .frame_pointers = frame_pointers,
        .async_unwind = async_unwind,
        .optimize_for_size = optimize_for_size,
        .include_locs = include_locs,
        .pic = host.pic,
        .static = host.static,
        .salt = salt,
    };
}
