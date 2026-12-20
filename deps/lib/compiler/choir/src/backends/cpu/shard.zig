const std = @import("std");
const alloc_arena = @import("alloc_arena");
const low = @import("low");
const fixup_mod = @import("../fixup.zig");
const machine_mod = @import("../machine.zig");
const object_mod = @import("object.zig");
const parallel_mod = @import("parallel.zig");
const route_mod = @import("route.zig");

const Allocator = std.mem.Allocator;
const Io = std.Io;
const Dir = Io.Dir;

pub const max_code_shards: u16 = 256;
pub const pieces_magic = "ZIP7";
pub const oshards_magic = "ZOS2";

pub const default_local_data_dead_prefixes = [_][]const u8{
    "__anon.",
    "__test_functions.",
    "__text.",
};

pub const DataReloc = object_mod.DataReloc;
pub const DataEntry = object_mod.DataEntry;

pub const CachedFunc = struct {
    func: object_mod.Function,
    summary: route_mod.CachedSummary,
    post_summary: route_mod.CachedSummary = .{},
};

pub const ObjectShard = struct {
    name: []const u8,
    bytes: []const u8,
    content_hash: u64 = 0,
    live_sig: u64 = 0,
};

pub const ShardedObjects = struct {
    shards: []ObjectShard,
    code_shard_count: u16,
    uses_function_sections: bool,
};

pub const OwnedShard = struct {
    name: []u8,
    bytes: []u8,
    content_hash: u64 = 0,
    live_sig: u64 = 0,
};

pub const OwnedShardedObjects = struct {
    shards: []OwnedShard = &.{},
    code_shard_count: u16 = 1,
    uses_function_sections: bool = false,

    pub fn deinit(self: *OwnedShardedObjects, gpa: Allocator) void {
        for (self.shards) |s| {
            if (s.name.len != 0) gpa.free(s.name);
            if (s.bytes.len != 0) gpa.free(s.bytes);
        }
        if (self.shards.len != 0) gpa.free(self.shards);
        self.* = .{};
    }

    pub fn asView(self: *const OwnedShardedObjects, arena: Allocator) Allocator.Error!ShardedObjects {
        const out = try arena.alloc(ObjectShard, self.shards.len);
        for (self.shards, out) |src, *dst| {
            dst.* = .{
                .name = src.name,
                .bytes = src.bytes,
                .content_hash = src.content_hash,
                .live_sig = src.live_sig,
            };
        }
        return .{
            .shards = out,
            .code_shard_count = self.code_shard_count,
            .uses_function_sections = self.uses_function_sections,
        };
    }
};

pub const LiveMask = struct {
    live_fn: []bool,
    live_data: []bool,
    live_fn_count: usize,
    live_data_count: usize,

    pub fn deinit(self: *LiveMask, gpa: Allocator) void {
        gpa.free(self.live_fn);
        gpa.free(self.live_data);
    }
};

pub const PiecesBundle = struct {
    funcs: []CachedFunc,
    data: []DataEntry,
    inline_bundle: low.@"inline".Bundle = .{},
};

pub const PiecesLayout = struct {
    file_list: std.ArrayList([]const u8) = .empty,
    file_map: std.StringHashMapUnmanaged(u32) = .empty,
    exact: usize = 0,

    pub fn deinit(self: *PiecesLayout, gpa: Allocator) void {
        self.file_list.deinit(gpa);
        self.file_map.deinit(gpa);
    }
};

pub fn hashObjectBytes(bytes: []const u8) u64 {
    return std.hash.Wyhash.hash(0x544c44, bytes);
}

pub fn extractDataEntries(arena: Allocator, m: *const low.Module) object_mod.Error![]DataEntry {
    return object_mod.extractDataEntries(arena, m, .shard);
}

pub fn buildObjectData(arena: Allocator, entries: []const DataEntry) object_mod.Error!object_mod.Data {
    return object_mod.assembleData(arena, entries, true);
}

pub fn dataEntryEql(a: DataEntry, b: DataEntry) bool {
    if (a.sym.section != b.sym.section or
        a.sym.relro != b.sym.relro or
        a.sym.thread != b.sym.thread or
        a.sym.alignment != b.sym.alignment or
        a.sym.binding != b.sym.binding or
        a.sym.reserved_size != b.sym.reserved_size or
        a.relocs.len != b.relocs.len) return false;
    if (!std.mem.eql(u8, a.sym.name, b.sym.name) or !std.mem.eql(u8, a.section_name, b.section_name)) return false;
    if (a.sym.section.carriesBytes() and !std.mem.eql(u8, a.sym.bytes, b.sym.bytes)) return false;
    for (a.relocs, b.relocs) |ra, rb| {
        if (ra.offset != rb.offset or ra.addend != rb.addend or ra.target != rb.target) return false;
        if (!std.mem.eql(u8, ra.symbol, rb.symbol)) return false;
    }
    return true;
}

pub fn objectUsesFunctionSections(bytes: []const u8) bool {
    if (bytes.len >= 32 and std.mem.readInt(u32, bytes[0..4], .little) == 0xfeedfacf) {
        const flags = std.mem.readInt(u32, bytes[24..28], .little);
        return (flags & 0x2000) != 0;
    }
    if (bytes.len < @sizeOf(std.elf.Elf64_Ehdr)) return false;
    if (!std.mem.eql(u8, bytes[0..4], "\x7fELF") or bytes[4] != std.elf.ELFCLASS64 or bytes[5] != std.elf.ELFDATA2LSB) return false;
    const shoff = std.mem.readInt(u64, bytes[40..48], .little);
    const shentsize = std.mem.readInt(u16, bytes[58..60], .little);
    const e_shnum = std.mem.readInt(u16, bytes[60..62], .little);
    const e_shstrndx = std.mem.readInt(u16, bytes[62..64], .little);
    if (shentsize != @sizeOf(std.elf.Elf64_Shdr)) return false;
    if (shoff > bytes.len or shentsize > bytes.len - shoff) return false;
    const shnum: u64 = if (e_shnum == 0)
        std.mem.readInt(u64, bytes[@intCast(shoff + 32)..][0..8], .little)
    else
        e_shnum;
    const shstrndx: u64 = if (e_shstrndx == 0xffff)
        std.mem.readInt(u32, bytes[@intCast(shoff + 40)..][0..4], .little)
    else
        e_shstrndx;
    if (shnum <= 1 or shstrndx >= shnum) return false;
    const sh_table_size = std.math.mul(u64, shnum, shentsize) catch return false;
    if (sh_table_size > bytes.len - shoff) return false;
    const str_hdr_off = shoff + shstrndx * shentsize;
    const str_off = std.mem.readInt(u64, bytes[@intCast(str_hdr_off + 24)..][0..8], .little);
    const str_size = std.mem.readInt(u64, bytes[@intCast(str_hdr_off + 32)..][0..8], .little);
    if (str_off > bytes.len or str_size > bytes.len - str_off) return false;
    const strtab = bytes[@intCast(str_off)..][0..@intCast(str_size)];
    const sec1_off = shoff + shentsize;
    const name_off = std.mem.readInt(u32, bytes[@intCast(sec1_off)..][0..4], .little);
    if (name_off >= strtab.len) return false;
    return std.mem.startsWith(u8, strtab[name_off..], ".text.");
}

pub fn shardCountFor(live_fn_count: usize) u16 {
    if (live_fn_count == 0) return 1;
    if (live_fn_count <= 512) return 4;
    const raw = (live_fn_count + 127) / 128;
    const pow2 = std.math.ceilPowerOfTwo(usize, raw) catch max_code_shards;
    return @intCast(@min(@max(pow2, @as(usize, 4)), @as(usize, max_code_shards)));
}

pub fn shardIndexForSymbol(name: []const u8, code_shard_count: u16) usize {
    if (code_shard_count <= 1) return 0;
    return @intCast(std.hash.Wyhash.hash(0x5a414753, name) % code_shard_count);
}

pub fn shardName(alloc: Allocator, prefix: []const u8, index: usize, code_shard_count: u16) Allocator.Error![]u8 {
    if (code_shard_count <= 1) return std.fmt.allocPrint(alloc, "{s}.o", .{prefix});
    if (index == code_shard_count) return std.fmt.allocPrint(alloc, "{s}_data.o", .{prefix});
    return std.fmt.allocPrint(alloc, "{s}_{x:0>2}.o", .{ prefix, index });
}

fn hasAnyPrefix(name: []const u8, prefixes: []const []const u8) bool {
    for (prefixes) |prefix| {
        if (std.mem.startsWith(u8, name, prefix)) return true;
    }
    return false;
}

pub fn computeLiveMask(
    gpa: Allocator,
    functions: []const object_mod.Function,
    data_entries: []const DataEntry,
    local_data_dead_prefixes: []const []const u8,
) Allocator.Error!LiveMask {
    var fn_by_name: std.StringHashMapUnmanaged(usize) = .empty;
    defer fn_by_name.deinit(gpa);
    try fn_by_name.ensureTotalCapacity(gpa, @intCast(functions.len));
    for (functions, 0..) |f, i| fn_by_name.putAssumeCapacity(f.name, i);

    var data_by_name: std.StringHashMapUnmanaged(usize) = .empty;
    defer data_by_name.deinit(gpa);
    try data_by_name.ensureTotalCapacity(gpa, @intCast(data_entries.len));
    for (data_entries, 0..) |d, i| data_by_name.putAssumeCapacity(d.sym.name, i);

    const live_fn = try gpa.alloc(bool, functions.len);
    errdefer gpa.free(live_fn);
    @memset(live_fn, false);
    const live_data = try gpa.alloc(bool, data_entries.len);
    errdefer gpa.free(live_data);
    @memset(live_data, false);

    var fn_q: std.ArrayList(usize) = .empty;
    defer fn_q.deinit(gpa);
    var data_q: std.ArrayList(usize) = .empty;
    defer data_q.deinit(gpa);

    for (functions, 0..) |f, i| {
        if (f.binding != .local) {
            live_fn[i] = true;
            try fn_q.append(gpa, i);
        }
    }
    for (data_entries, 0..) |d, i| {
        if (d.sym.binding != .local or !hasAnyPrefix(d.sym.name, local_data_dead_prefixes)) {
            live_data[i] = true;
            try data_q.append(gpa, i);
        }
    }

    var fn_head: usize = 0;
    var data_head: usize = 0;
    while (fn_head < fn_q.items.len or data_head < data_q.items.len) {
        while (fn_head < fn_q.items.len) : (fn_head += 1) {
            const f = functions[fn_q.items[fn_head]];
            for (f.fixups) |fx| {
                if (fn_by_name.get(fx.symbol)) |fi| {
                    if (!live_fn[fi]) {
                        live_fn[fi] = true;
                        try fn_q.append(gpa, fi);
                    }
                }
                if (data_by_name.get(fx.symbol)) |di| {
                    if (!live_data[di]) {
                        live_data[di] = true;
                        try data_q.append(gpa, di);
                    }
                }
            }
        }
        while (data_head < data_q.items.len) : (data_head += 1) {
            const d = data_entries[data_q.items[data_head]];
            for (d.relocs) |r| {
                if (fn_by_name.get(r.symbol)) |fi| {
                    if (!live_fn[fi]) {
                        live_fn[fi] = true;
                        try fn_q.append(gpa, fi);
                    }
                }
                if (data_by_name.get(r.symbol)) |di| {
                    if (!live_data[di]) {
                        live_data[di] = true;
                        try data_q.append(gpa, di);
                    }
                }
            }
        }
    }

    return .{
        .live_fn = live_fn,
        .live_data = live_data,
        .live_fn_count = fn_q.items.len,
        .live_data_count = data_q.items.len,
    };
}

pub fn fnSliceLiveSig(fns: []const object_mod.Function) u64 {
    var h = std.hash.Wyhash.init(0x5a4c5349);
    var len_buf: [8]u8 = undefined;
    std.mem.writeInt(u64, &len_buf, fns.len, .little);
    h.update(&len_buf);
    for (fns) |f| {
        std.mem.writeInt(u64, &len_buf, f.name.len, .little);
        h.update(&len_buf);
        h.update(f.name);
    }
    return h.final();
}

pub fn dataSliceLiveSig(entries: []const DataEntry) u64 {
    var h = std.hash.Wyhash.init(0x5a4c5344);
    var len_buf: [8]u8 = undefined;
    std.mem.writeInt(u64, &len_buf, entries.len, .little);
    h.update(&len_buf);
    for (entries) |d| {
        std.mem.writeInt(u64, &len_buf, d.sym.name.len, .little);
        h.update(&len_buf);
        h.update(d.sym.name);
    }
    return h.final();
}

pub fn buildCodeShardBytes(
    gpa: Allocator,
    format: object_mod.Format,
    arch: fixup_mod.Architecture,
    fns: []const object_mod.Function,
    emit_debug: bool,
    emit_unwind: bool,
    function_sections: bool,
) object_mod.WriteError![]u8 {
    return object_mod.writeWith(gpa, gpa, format, arch, fns, .{ .symbols = &.{}, .fixups = &.{} }, .{
        .emit_debug = emit_debug,
        .emit_unwind = emit_unwind and format == .elf,
        .sort_symbols = false,
        .function_sections = function_sections,
        .promote_locals = true,
        .dwarf_section_relocs = format == .elf and emit_debug,
        .dwarf_bucket_quantum = if (format == .elf and emit_debug and function_sections) 128 else 0,
        .sort_undef_symbols = format == .elf,
    });
}

pub fn buildDataShardBytes(
    gpa: Allocator,
    format: object_mod.Format,
    arch: fixup_mod.Architecture,
    data_entries: []const DataEntry,
) object_mod.WriteError![]u8 {
    var tmp_state = alloc_arena.Arena.init(gpa);
    defer tmp_state.deinit();
    const obj_data = try buildObjectData(tmp_state.allocator(), data_entries);
    return object_mod.writeWith(gpa, gpa, format, arch, &.{}, obj_data, .{
        .emit_debug = false,
        .emit_unwind = false,
        .sort_symbols = false,
        .function_sections = false,
        .promote_locals = true,
        .sort_undef_symbols = format == .elf,
    });
}

pub fn pruneAndBuildShardedObjects(
    gpa: Allocator,
    format: object_mod.Format,
    arch: fixup_mod.Architecture,
    functions: []const object_mod.Function,
    data_entries: []const DataEntry,
    emit_debug: bool,
    emit_unwind: bool,
    function_sections: bool,
    jobs: usize,
    prefix: []const u8,
    local_data_dead_prefixes: []const []const u8,
) object_mod.WriteError!OwnedShardedObjects {
    var live = try computeLiveMask(gpa, functions, data_entries, local_data_dead_prefixes);
    defer live.deinit(gpa);
    const k = shardCountFor(live.live_fn_count);
    return buildShardedFromMask(
        gpa,
        format,
        arch,
        functions,
        data_entries,
        live.live_fn,
        live.live_data,
        live.live_fn_count,
        live.live_data_count,
        k,
        emit_debug,
        emit_unwind,
        function_sections,
        jobs,
        prefix,
    );
}

pub fn buildShardedFromMask(
    gpa: Allocator,
    format: object_mod.Format,
    arch: fixup_mod.Architecture,
    functions: []const object_mod.Function,
    data_entries: []const DataEntry,
    live_fn: []const bool,
    live_data: []const bool,
    live_fn_count: usize,
    live_data_count: usize,
    code_shard_count: u16,
    emit_debug: bool,
    emit_unwind: bool,
    function_sections: bool,
    jobs: usize,
    prefix: []const u8,
) object_mod.WriteError!OwnedShardedObjects {
    if (code_shard_count <= 1) {
        var tmp_state = alloc_arena.Arena.init(gpa);
        defer tmp_state.deinit();
        const tmp = tmp_state.allocator();
        var kept_fns: std.ArrayList(object_mod.Function) = .empty;
        try kept_fns.ensureTotalCapacity(tmp, live_fn_count);
        for (functions, live_fn) |f, keep| {
            if (keep) kept_fns.appendAssumeCapacity(f);
        }
        var kept_data: std.ArrayList(DataEntry) = .empty;
        try kept_data.ensureTotalCapacity(tmp, live_data_count);
        for (data_entries, live_data) |d, keep| {
            if (keep) kept_data.appendAssumeCapacity(d);
        }
        const obj_data = try buildObjectData(tmp, kept_data.items);
        const raw = try object_mod.writeWith(gpa, gpa, format, arch, kept_fns.items, obj_data, .{
            .emit_debug = emit_debug,
            .emit_unwind = emit_unwind,
            .sort_symbols = true,
            .function_sections = function_sections,
        });
        errdefer gpa.free(raw);
        const shards = try gpa.alloc(OwnedShard, 1);
        errdefer gpa.free(shards);
        shards[0] = .{
            .name = try shardName(gpa, prefix, 0, 1),
            .bytes = raw,
            .content_hash = hashObjectBytes(raw),
            .live_sig = 0,
        };
        return .{
            .shards = shards,
            .code_shard_count = 1,
            .uses_function_sections = function_sections and objectUsesFunctionSections(raw),
        };
    }

    const k: usize = code_shard_count;
    const total_shards = k + 1;

    const counts = try gpa.alloc(usize, k);
    defer gpa.free(counts);
    @memset(counts, 0);
    for (functions, live_fn) |f, keep| {
        if (keep) counts[shardIndexForSymbol(f.name, code_shard_count)] += 1;
    }
    const starts = try gpa.alloc(usize, k + 1);
    defer gpa.free(starts);
    starts[0] = 0;
    for (0..k) |si| starts[si + 1] = starts[si] + counts[si];
    const bucketed_fns = try gpa.alloc(object_mod.Function, starts[k]);
    defer gpa.free(bucketed_fns);
    const fill = try gpa.dupe(usize, starts[0..k]);
    defer gpa.free(fill);
    for (functions, live_fn) |f, keep| {
        if (!keep) continue;
        const si = shardIndexForSymbol(f.name, code_shard_count);
        bucketed_fns[fill[si]] = f;
        fill[si] += 1;
    }
    for (0..k) |si| {
        const slice = bucketed_fns[starts[si]..starts[si + 1]];
        if (slice.len > 1) {
            std.mem.sort(object_mod.Function, slice, {}, struct {
                fn less(_: void, a: object_mod.Function, b: object_mod.Function) bool {
                    return std.mem.lessThan(u8, a.name, b.name);
                }
            }.less);
        }
    }

    const kept_data = try gpa.alloc(DataEntry, live_data_count);
    defer gpa.free(kept_data);
    var d_at: usize = 0;
    for (data_entries, live_data) |d, keep| {
        if (keep) {
            kept_data[d_at] = d;
            d_at += 1;
        }
    }
    if (kept_data.len > 1) {
        std.mem.sort(DataEntry, kept_data, {}, struct {
            fn less(_: void, a: DataEntry, b: DataEntry) bool {
                return std.mem.lessThan(u8, a.sym.name, b.sym.name);
            }
        }.less);
    }

    const shards = try gpa.alloc(OwnedShard, total_shards);
    for (shards) |*s| s.* = .{ .name = &.{}, .bytes = &.{} };
    var result: OwnedShardedObjects = .{
        .shards = shards,
        .code_shard_count = code_shard_count,
        .uses_function_sections = function_sections,
    };
    errdefer result.deinit(gpa);

    for (0..total_shards) |si| {
        shards[si].name = try shardName(gpa, prefix, si, code_shard_count);
        shards[si].live_sig = if (si < k)
            fnSliceLiveSig(bucketed_fns[starts[si]..starts[si + 1]])
        else
            dataSliceLiveSig(kept_data);
    }

    const actual = parallel_mod.effectiveWorkers(jobs, total_shards);
    if (actual <= 1) {
        for (0..total_shards) |si| {
            const bytes = if (si < k)
                try buildCodeShardBytes(gpa, format, arch, bucketed_fns[starts[si]..starts[si + 1]], emit_debug, emit_unwind, function_sections)
            else
                try buildDataShardBytes(gpa, format, arch, kept_data);
            shards[si].bytes = bytes;
            shards[si].content_hash = hashObjectBytes(bytes);
        }
    } else {
        var wa_state = parallel_mod.WorkerAllocator.init(gpa);
        const la = wa_state.allocator();
        const WorkerErr = struct {
            err: ?object_mod.WriteError = null,
        };
        const werrs = try gpa.alloc(WorkerErr, actual);
        defer gpa.free(werrs);
        for (werrs) |*w| w.* = .{};

        const Ctx = struct {
            la: Allocator,
            format: object_mod.Format,
            arch: fixup_mod.Architecture,
            bucketed_fns: []const object_mod.Function,
            starts: []const usize,
            kept_data: []const DataEntry,
            k: usize,
            emit_debug: bool,
            emit_unwind: bool,
            function_sections: bool,
            shards: []OwnedShard,
            werrs: []WorkerErr,

            pub fn work(self: @This(), worker_id: usize, si: usize) void {
                if (self.werrs[worker_id].err != null) return;
                const bytes = (if (si < self.k)
                    buildCodeShardBytes(self.la, self.format, self.arch, self.bucketed_fns[self.starts[si]..self.starts[si + 1]], self.emit_debug, self.emit_unwind, self.function_sections)
                else
                    buildDataShardBytes(self.la, self.format, self.arch, self.kept_data)) catch |err| {
                    self.werrs[worker_id].err = err;
                    return;
                };
                self.shards[si].bytes = bytes;
                self.shards[si].content_hash = hashObjectBytes(bytes);
            }
        };
        parallel_mod.run(actual, total_shards, Ctx{
            .la = la,
            .format = format,
            .arch = arch,
            .bucketed_fns = bucketed_fns,
            .starts = starts,
            .kept_data = kept_data,
            .k = k,
            .emit_debug = emit_debug,
            .emit_unwind = emit_unwind,
            .function_sections = function_sections,
            .shards = shards,
            .werrs = werrs,
        });
        for (werrs) |w| {
            if (w.err) |err| return err;
        }
    }

    return result;
}

pub fn pruneAndBuildObjectWith(
    gpa: Allocator,
    arena: Allocator,
    format: object_mod.Format,
    arch: fixup_mod.Architecture,
    functions: []const object_mod.Function,
    data_entries: []const DataEntry,
    emit_debug: bool,
    emit_unwind: bool,
    function_sections: bool,
    local_data_dead_prefixes: []const []const u8,
) object_mod.WriteError![]u8 {
    var live = try computeLiveMask(gpa, functions, data_entries, local_data_dead_prefixes);
    defer live.deinit(gpa);

    var tmp_state = alloc_arena.Arena.init(gpa);
    defer tmp_state.deinit();
    const tmp = tmp_state.allocator();

    var kept_fns: std.ArrayList(object_mod.Function) = .empty;
    try kept_fns.ensureTotalCapacity(tmp, live.live_fn_count);
    for (functions, live.live_fn) |f, keep| {
        if (keep) kept_fns.appendAssumeCapacity(f);
    }
    var kept_data: std.ArrayList(DataEntry) = .empty;
    try kept_data.ensureTotalCapacity(tmp, live.live_data_count);
    for (data_entries, live.live_data) |d, keep| {
        if (keep) kept_data.appendAssumeCapacity(d);
    }

    const obj_data = try buildObjectData(tmp, kept_data.items);
    return object_mod.writeToArenaWith(gpa, arena, format, arch, kept_fns.items, obj_data, .{
        .emit_debug = emit_debug,
        .emit_unwind = emit_unwind,
        .sort_symbols = true,
        .function_sections = function_sections,
    });
}

const Writer = struct {
    gpa: Allocator,
    buf: std.ArrayList(u8) = .empty,

    fn deinit(w: *Writer) void {
        w.buf.deinit(w.gpa);
    }

    fn fixed(w: *Writer, s: []const u8) Allocator.Error!void {
        try w.buf.appendSlice(w.gpa, s);
    }

    fn u8_(w: *Writer, v: u8) Allocator.Error!void {
        try w.buf.append(w.gpa, v);
    }

    fn bool_(w: *Writer, v: bool) Allocator.Error!void {
        try w.u8_(@intFromBool(v));
    }

    fn u16_(w: *Writer, v: u16) Allocator.Error!void {
        var b: [2]u8 = undefined;
        std.mem.writeInt(u16, &b, v, .little);
        try w.buf.appendSlice(w.gpa, &b);
    }

    fn u32_(w: *Writer, v: u32) Allocator.Error!void {
        var b: [4]u8 = undefined;
        std.mem.writeInt(u32, &b, v, .little);
        try w.buf.appendSlice(w.gpa, &b);
    }

    fn u64_(w: *Writer, v: u64) Allocator.Error!void {
        var b: [8]u8 = undefined;
        std.mem.writeInt(u64, &b, v, .little);
        try w.buf.appendSlice(w.gpa, &b);
    }

    fn i64_(w: *Writer, v: i64) Allocator.Error!void {
        try w.u64_(@bitCast(v));
    }

    fn bytes(w: *Writer, s: []const u8) Allocator.Error!void {
        try w.u32_(@intCast(s.len));
        try w.buf.appendSlice(w.gpa, s);
    }
};

const StreamWriter = struct {
    io: Io,
    file: Io.File,
    buf: [64 << 10]u8 = undefined,
    len: usize = 0,
    failed: bool = false,

    fn flush(w: *StreamWriter) void {
        if (w.len == 0 or w.failed) {
            w.len = 0;
            return;
        }
        w.file.writeStreamingAll(w.io, w.buf[0..w.len]) catch {
            w.failed = true;
        };
        w.len = 0;
    }

    fn fixed(w: *StreamWriter, s: []const u8) error{}!void {
        if (w.failed or s.len == 0) return;
        if (s.len <= w.buf.len - w.len) {
            @memcpy(w.buf[w.len..][0..s.len], s);
            w.len += s.len;
            return;
        }
        w.flush();
        if (w.failed) return;
        if (s.len >= w.buf.len) {
            w.file.writeStreamingAll(w.io, s) catch {
                w.failed = true;
            };
            return;
        }
        @memcpy(w.buf[0..s.len], s);
        w.len = s.len;
    }

    fn u8_(w: *StreamWriter, v: u8) error{}!void {
        try w.fixed(&.{v});
    }

    fn bool_(w: *StreamWriter, v: bool) error{}!void {
        try w.u8_(@intFromBool(v));
    }

    fn u16_(w: *StreamWriter, v: u16) error{}!void {
        var b: [2]u8 = undefined;
        std.mem.writeInt(u16, &b, v, .little);
        try w.fixed(&b);
    }

    fn u32_(w: *StreamWriter, v: u32) error{}!void {
        var b: [4]u8 = undefined;
        std.mem.writeInt(u32, &b, v, .little);
        try w.fixed(&b);
    }

    fn u64_(w: *StreamWriter, v: u64) error{}!void {
        var b: [8]u8 = undefined;
        std.mem.writeInt(u64, &b, v, .little);
        try w.fixed(&b);
    }

    fn i64_(w: *StreamWriter, v: i64) error{}!void {
        try w.u64_(@bitCast(v));
    }

    fn bytes(w: *StreamWriter, s: []const u8) error{}!void {
        try w.u32_(@intCast(s.len));
        try w.fixed(s);
    }
};

const Reader = struct {
    raw: []const u8,
    pos: usize = 0,

    fn take(r: *Reader, n: usize) ?[]const u8 {
        if (n > r.raw.len - r.pos) return null;
        const out = r.raw[r.pos..][0..n];
        r.pos += n;
        return out;
    }

    fn fixed(r: *Reader, comptime n: usize) ?[n]u8 {
        const s = r.take(n) orelse return null;
        return s[0..n].*;
    }

    fn u8_(r: *Reader) ?u8 {
        const s = r.take(1) orelse return null;
        return s[0];
    }

    fn bool_(r: *Reader) ?bool {
        const v = r.u8_() orelse return null;
        if (v > 1) return null;
        return v == 1;
    }

    fn u16_(r: *Reader) ?u16 {
        const b = r.fixed(2) orelse return null;
        return std.mem.readInt(u16, &b, .little);
    }

    fn u32_(r: *Reader) ?u32 {
        const b = r.fixed(4) orelse return null;
        return std.mem.readInt(u32, &b, .little);
    }

    fn u64_(r: *Reader) ?u64 {
        const b = r.fixed(8) orelse return null;
        return std.mem.readInt(u64, &b, .little);
    }

    fn i64_(r: *Reader) ?i64 {
        return @bitCast(r.u64_() orelse return null);
    }

    fn bytes(r: *Reader) ?[]const u8 {
        const n = r.u32_() orelse return null;
        return r.take(n);
    }
};

fn enumFromU8(comptime E: type, v: u8) ?E {
    if (v >= @typeInfo(E).@"enum".field_names.len) return null;
    return @fromBackingInt(@as(@typeInfo(E).@"enum".tag_type, @intCast(v)));
}

const StringIntern = struct {
    gpa: Allocator,
    arena: Allocator,
    copy: bool,
    map: std.StringHashMapUnmanaged([]const u8) = .empty,

    fn deinit(self: *StringIntern) void {
        self.map.deinit(self.gpa);
    }

    fn str(self: *StringIntern, r: *Reader) Allocator.Error!?[]const u8 {
        const s = r.bytes() orelse return null;
        if (!self.copy or s.len == 0) return s;
        if (self.map.get(s)) |existing| return existing;
        const owned = try self.arena.dupe(u8, s);
        try self.map.put(self.gpa, owned, owned);
        return owned;
    }

    fn bytes(self: *StringIntern, r: *Reader) Allocator.Error!?[]const u8 {
        const s = r.bytes() orelse return null;
        if (!self.copy or s.len == 0) return s;
        return try self.arena.dupe(u8, s);
    }
};

pub fn writeOshards(gpa: Allocator, key: [32]u8, sharded: ShardedObjects) Allocator.Error![]u8 {
    var w: Writer = .{ .gpa = gpa };
    errdefer w.deinit();
    try w.fixed(oshards_magic);
    try w.fixed(&key);
    try w.u8_(@intFromBool(sharded.uses_function_sections));
    try w.u16_(sharded.code_shard_count);
    try w.u16_(@intCast(sharded.shards.len));
    for (sharded.shards) |s| {
        try w.bytes(s.name);
        try w.u64_(s.content_hash);
        try w.u64_(s.live_sig);
        try w.bytes(s.bytes);
    }
    return w.buf.toOwnedSlice(gpa);
}

pub fn writeOshardsAtomic(io: Io, path: []const u8, key: [32]u8, sharded: ShardedObjects) void {
    var af = Dir.cwd().createFileAtomic(io, path, .{ .make_path = true, .replace = true }) catch return;
    defer af.deinit(io);
    var hdr: [41]u8 = undefined;
    @memcpy(hdr[0..4], oshards_magic);
    @memcpy(hdr[4..36], &key);
    hdr[36] = @intFromBool(sharded.uses_function_sections);
    std.mem.writeInt(u16, hdr[37..39], sharded.code_shard_count, .little);
    std.mem.writeInt(u16, hdr[39..41], @intCast(sharded.shards.len), .little);
    af.file.writeStreamingAll(io, &hdr) catch return;
    for (sharded.shards) |s| {
        var name_len_buf: [4]u8 = undefined;
        std.mem.writeInt(u32, &name_len_buf, @intCast(s.name.len), .little);
        af.file.writeStreamingAll(io, &name_len_buf) catch return;
        af.file.writeStreamingAll(io, s.name) catch return;
        var meta_buf: [20]u8 = undefined;
        std.mem.writeInt(u64, meta_buf[0..8], s.content_hash, .little);
        std.mem.writeInt(u64, meta_buf[8..16], s.live_sig, .little);
        std.mem.writeInt(u32, meta_buf[16..20], @intCast(s.bytes.len), .little);
        af.file.writeStreamingAll(io, &meta_buf) catch return;
        af.file.writeStreamingAll(io, s.bytes) catch return;
    }
    af.replace(io) catch {};
}

pub fn readOshards(arena: Allocator, raw: []const u8, key: [32]u8) Allocator.Error!?ShardedObjects {
    var r: Reader = .{ .raw = raw };
    const magic = r.fixed(4) orelse return null;
    if (!std.mem.eql(u8, &magic, oshards_magic)) return null;
    const stored_key = r.fixed(32) orelse return null;
    if (!std.mem.eql(u8, &stored_key, &key)) return null;
    const flags = r.u8_() orelse return null;
    const code_shard_count = r.u16_() orelse return null;
    const total_shards = r.u16_() orelse return null;
    if (code_shard_count == 0 or total_shards == 0) return null;
    if (code_shard_count == 1 and total_shards != 1) return null;
    if (code_shard_count > 1 and total_shards != code_shard_count + 1) return null;
    const shards = try arena.alloc(ObjectShard, total_shards);
    for (shards) |*s| {
        const name = r.bytes() orelse return null;
        const content_hash = r.u64_() orelse return null;
        const live_sig = r.u64_() orelse return null;
        const bytes = r.bytes() orelse return null;
        s.* = .{
            .name = name,
            .bytes = bytes,
            .content_hash = content_hash,
            .live_sig = live_sig,
        };
    }
    if (r.pos != raw.len) return null;
    return .{
        .shards = shards,
        .code_shard_count = code_shard_count,
        .uses_function_sections = (flags & 1) != 0,
    };
}

fn writeSite(w: anytype, s: fixup_mod.Site) !void {
    try w.u8_(@backingInt(s.kind));
    try w.u8_(s.at);
    try w.u8_(s.bytes);
    for (s.pieces) |p| {
        try w.u8_(p.lo);
        try w.u8_(p.len);
    }
    const flags: u8 = @as(u8, s.shift) |
        (@as(u8, @intFromBool(s.signed)) << 6) |
        (@as(u8, @intFromBool(s.check)) << 7);
    try w.u8_(flags);
    const flags2: u8 = @as(u8, @intFromBool(s.got)) | (@as(u8, @intFromBool(s.thread)) << 1);
    try w.u8_(flags2);
    try w.u8_(s.origin);
}

fn readSite(r: *Reader) ?fixup_mod.Site {
    const kind_raw = r.u8_() orelse return null;
    if (kind_raw >= @typeInfo(fixup_mod.Site.Mode).@"enum".field_names.len) return null;
    const at = r.u8_() orelse return null;
    const bytes_len = r.u8_() orelse return null;
    var pieces: [4]fixup_mod.Piece = @splat(.{});
    for (&pieces) |*p| {
        const lo = r.u8_() orelse return null;
        const len = r.u8_() orelse return null;
        if (lo > 63 or len > 127) return null;
        p.* = .{ .lo = @intCast(lo), .len = @intCast(len) };
    }
    const flags = r.u8_() orelse return null;
    const flags2 = r.u8_() orelse return null;
    const origin = r.u8_() orelse return null;
    return .{
        .kind = @fromBackingInt(@as(u3, @intCast(kind_raw))),
        .at = at,
        .bytes = bytes_len,
        .pieces = pieces,
        .shift = @truncate(flags),
        .signed = (flags & 0x40) != 0,
        .check = (flags & 0x80) != 0,
        .got = (flags2 & 1) != 0,
        .thread = (flags2 & 2) != 0,
        .origin = origin,
    };
}

fn writeSummary(w: anytype, s: route_mod.CachedSummary) !void {
    const flags: u8 = @as(u8, @intFromBool(s.writes_global)) |
        (@as(u8, @intFromBool(s.may_trap_or_loop)) << 1) |
        (@as(u8, @intFromBool(s.reads_unknown_mem)) << 2);
    try w.u8_(flags);
    try w.u16_(s.param_written);
    try w.u16_(s.param_read);
    try w.u16_(s.param_captured);
}

fn readSummary(r: *Reader) ?route_mod.CachedSummary {
    const flags = r.u8_() orelse return null;
    return .{
        .writes_global = (flags & 1) != 0,
        .may_trap_or_loop = (flags & 2) != 0,
        .reads_unknown_mem = (flags & 4) != 0,
        .param_written = r.u16_() orelse return null,
        .param_read = r.u16_() orelse return null,
        .param_captured = r.u16_() orelse return null,
    };
}

pub fn buildPiecesLayout(
    gpa: Allocator,
    funcs: []const CachedFunc,
    data: []const DataEntry,
    inline_bundle: low.@"inline".Bundle,
) Allocator.Error!PiecesLayout {
    var layout: PiecesLayout = .{};
    errdefer layout.deinit(gpa);
    var last_file: []const u8 = "";
    var has_last = false;
    for (funcs) |cf| {
        for (cf.func.files) |path| {
            if (has_last and path.ptr == last_file.ptr and path.len == last_file.len) continue;
            const gop = try layout.file_map.getOrPut(gpa, path);
            if (!gop.found_existing) {
                gop.value_ptr.* = @intCast(layout.file_list.items.len);
                try layout.file_list.append(gpa, path);
            }
            last_file = path;
            has_last = true;
        }
    }

    var exact: usize = 40 + 4 + 4 + 4 + 4 + 4;
    for (layout.file_list.items) |f| exact += 4 + f.len;
    for (funcs) |cf| {
        const f = cf.func;
        exact += 67 + f.name.len + f.bytes.len + f.unwind.len + f.debug_name.len + f.unit.name.len + f.unit.dir.len + f.files.len * 4 + f.lines.len * 20;
        for (f.frames) |fr| exact += 20 + fr.name.len + fr.call_file.len;
        for (f.fixups) |fx| exact += 36 + fx.symbol.len;
    }
    for (data) |d| {
        exact += 24 + d.sym.name.len + d.section_name.len + (if (d.sym.section.carriesBytes()) 4 + d.sym.bytes.len else @as(usize, 8));
        for (d.relocs) |rel| exact += 17 + rel.symbol.len;
    }
    for (inline_bundle.funcs) |im| exact += 21 + im.name.len + im.info.caller0.len + im.info.caller1.len;
    for (inline_bundle.edges) |e| exact += 8 + e.callee.len + e.caller.len;
    layout.exact = exact;
    return layout;
}

fn writePiecesInto(
    w: anytype,
    abi_fingerprint: u32,
    key: [32]u8,
    layout: *const PiecesLayout,
    funcs: []const CachedFunc,
    data: []const DataEntry,
    inline_bundle: low.@"inline".Bundle,
) !void {
    try w.fixed(pieces_magic);
    try w.u32_(abi_fingerprint);
    try w.fixed(&key);
    try w.u32_(@intCast(layout.file_list.items.len));
    for (layout.file_list.items) |f| try w.bytes(f);

    var last_file: []const u8 = "";
    var last_idx: u32 = 0;
    var has_last = false;
    try w.u32_(@intCast(funcs.len));
    for (funcs) |cf| {
        const f = cf.func;
        try w.bytes(f.name);
        try w.u8_(@backingInt(f.binding));
        try w.u32_(f.frame_bytes);
        try w.u32_(f.trailing_data);
        try w.u32_(f.alignment);
        try w.bytes(f.bytes);
        try w.bytes(f.unwind);
        try w.bytes(f.debug_name);
        try w.bytes(f.unit.name);
        try w.bytes(f.unit.dir);
        try w.u32_(@intCast(f.frames.len));
        for (f.frames) |fr| {
            try w.bytes(fr.name);
            try w.bytes(fr.call_file);
            try w.u32_(fr.call_line);
            try w.u32_(fr.call_column);
            try w.u32_(fr.parent);
        }
        try writeSummary(w, cf.summary);
        try writeSummary(w, cf.post_summary);
        try w.u32_(@intCast(f.fixups.len));
        for (f.fixups) |fx| {
            try w.u8_(@backingInt(fx.section));
            try w.u64_(fx.offset);
            try w.bytes(fx.symbol);
            try w.u8_(@backingInt(fx.target));
            try w.i64_(fx.addend);
            try writeSite(w, fx.site);
        }
        try w.u32_(@intCast(f.files.len));
        for (f.files) |path| {
            const fidx = if (has_last and path.ptr == last_file.ptr and path.len == last_file.len) last_idx else blk: {
                const got = layout.file_map.get(path).?;
                last_file = path;
                last_idx = got;
                has_last = true;
                break :blk got;
            };
            try w.u32_(fidx);
        }
        try w.u32_(@intCast(f.lines.len));
        for (f.lines) |ln| {
            try w.u32_(ln.offset);
            try w.u32_(ln.file);
            try w.u32_(ln.line);
            try w.u32_(ln.column);
            try w.u32_(ln.frame);
        }
    }

    try w.u32_(@intCast(data.len));
    for (data) |d| {
        try w.bytes(d.sym.name);
        try w.bytes(d.section_name);
        try w.u64_(d.sym.alignment);
        try w.u8_(@backingInt(d.sym.binding));
        try w.u8_(@backingInt(d.sym.section));
        try w.bool_(d.sym.relro);
        try w.bool_(d.sym.thread);
        if (d.sym.section.carriesBytes()) {
            try w.bytes(d.sym.bytes);
        } else {
            try w.u64_(d.sym.reserved_size orelse 0);
        }
        try w.u32_(@intCast(d.relocs.len));
        for (d.relocs) |rel| {
            try w.u32_(rel.offset);
            try w.i64_(rel.addend);
            try w.bytes(rel.symbol);
            try w.u8_(@backingInt(rel.target));
        }
    }
    try w.u32_(@intCast(inline_bundle.funcs.len));
    for (inline_bundle.funcs) |im| {
        try w.bytes(im.name);
        try w.u32_(im.info.weight);
        try w.u32_(im.info.callsite_count);
        try w.bytes(im.info.caller0);
        try w.bytes(im.info.caller1);
        const flags: u8 = @as(u8, @intFromBool(im.info.addr_taken)) |
            (@as(u8, @intFromBool(im.info.is_leaf)) << 1) |
            (@as(u8, @intFromBool(im.info.swept)) << 2);
        try w.u8_(flags);
    }
    try w.u32_(@intCast(inline_bundle.edges.len));
    for (inline_bundle.edges) |e| {
        try w.bytes(e.callee);
        try w.bytes(e.caller);
    }
}

pub fn writePieces(
    gpa: Allocator,
    abi_fingerprint: u32,
    key: [32]u8,
    funcs: []const CachedFunc,
    data: []const DataEntry,
    inline_bundle: low.@"inline".Bundle,
) Allocator.Error![]u8 {
    var layout = try buildPiecesLayout(gpa, funcs, data, inline_bundle);
    defer layout.deinit(gpa);
    var w: Writer = .{ .gpa = gpa };
    errdefer w.deinit();
    try w.buf.ensureTotalCapacityPrecise(gpa, layout.exact);
    try writePiecesInto(&w, abi_fingerprint, key, &layout, funcs, data, inline_bundle);
    return w.buf.toOwnedSlice(gpa);
}

pub fn writePiecesAtomic(
    gpa: Allocator,
    io: Io,
    path: []const u8,
    abi_fingerprint: u32,
    key: [32]u8,
    funcs: []const CachedFunc,
    data: []const DataEntry,
    inline_bundle: low.@"inline".Bundle,
) Allocator.Error!usize {
    var layout = try buildPiecesLayout(gpa, funcs, data, inline_bundle);
    defer layout.deinit(gpa);
    var af = Dir.cwd().createFileAtomic(io, path, .{ .make_path = true, .replace = true }) catch return layout.exact;
    defer af.deinit(io);
    var sw: StreamWriter = .{ .io = io, .file = af.file };
    writePiecesInto(&sw, abi_fingerprint, key, &layout, funcs, data, inline_bundle) catch unreachable;
    sw.flush();
    if (!sw.failed) af.replace(io) catch {};
    return layout.exact;
}

pub fn readPieces(
    gpa: Allocator,
    arena: Allocator,
    raw: []const u8,
    abi_fingerprint: u32,
    expected_key: [32]u8,
    copy_slices: bool,
) Allocator.Error!?PiecesBundle {
    var r: Reader = .{ .raw = raw };
    const magic = r.take(4) orelse return null;
    if (!std.mem.eql(u8, magic, pieces_magic)) return null;
    if ((r.u32_() orelse return null) != abi_fingerprint) return null;
    const key = r.fixed(32) orelse return null;
    if (!std.mem.eql(u8, &key, &expected_key)) return null;

    var intern: StringIntern = .{ .gpa = gpa, .arena = arena, .copy = copy_slices };
    defer intern.deinit();

    const files_len = r.u32_() orelse return null;
    const file_table = try arena.alloc([]const u8, files_len);
    for (file_table) |*f| f.* = (try intern.str(&r)) orelse return null;

    const fn_len = r.u32_() orelse return null;
    const funcs = try arena.alloc(CachedFunc, fn_len);
    for (funcs) |*cf| {
        const name = (try intern.str(&r)) orelse return null;
        const binding = enumFromU8(machine_mod.DataSymbolBinding, r.u8_() orelse return null) orelse return null;
        const frame_bytes = r.u32_() orelse return null;
        const trailing_data = r.u32_() orelse return null;
        const alignment = r.u32_() orelse return null;
        const bytes = (try intern.bytes(&r)) orelse return null;
        if (trailing_data > bytes.len) return null;
        const unwind = (try intern.bytes(&r)) orelse return null;
        const debug_name = (try intern.str(&r)) orelse return null;
        const unit_name = (try intern.str(&r)) orelse return null;
        const unit_dir = (try intern.str(&r)) orelse return null;
        const frame_len = r.u32_() orelse return null;
        const frames = try arena.alloc(object_mod.Frame, frame_len);
        for (frames) |*fr| {
            fr.* = .{
                .name = (try intern.str(&r)) orelse return null,
                .call_file = (try intern.str(&r)) orelse return null,
                .call_line = r.u32_() orelse return null,
                .call_column = r.u32_() orelse return null,
                .parent = r.u32_() orelse return null,
            };
            if (fr.parent > frame_len) return null;
        }
        const summary = readSummary(&r) orelse return null;
        const post_summary = readSummary(&r) orelse return null;

        const fx_len = r.u32_() orelse return null;
        const fixups = try arena.alloc(fixup_mod.Fixup, fx_len);
        for (fixups) |*fx| {
            const sec = enumFromU8(fixup_mod.Section, r.u8_() orelse return null) orelse return null;
            const offset = r.u64_() orelse return null;
            const sym = (try intern.str(&r)) orelse return null;
            const tgt = enumFromU8(fixup_mod.Target, r.u8_() orelse return null) orelse return null;
            const addend = r.i64_() orelse return null;
            const site = readSite(&r) orelse return null;
            fx.* = .{
                .section = sec,
                .offset = offset,
                .symbol = sym,
                .target = tgt,
                .addend = addend,
                .site = site,
            };
        }

        const fn_files_len = r.u32_() orelse return null;
        const fn_files: []const []const u8 = if (fn_files_len == 0) &.{} else blk: {
            const out = try arena.alloc([]const u8, fn_files_len);
            for (out) |*dst| {
                const fidx = r.u32_() orelse return null;
                if (fidx >= file_table.len) return null;
                dst.* = file_table[fidx];
            }
            break :blk out;
        };

        const ln_len = r.u32_() orelse return null;
        const lines = try arena.alloc(object_mod.Line, ln_len);
        for (lines) |*ln| {
            const offset = r.u32_() orelse return null;
            const fidx = r.u32_() orelse return null;
            const line = r.u32_() orelse return null;
            const column = r.u32_() orelse return null;
            const frame = r.u32_() orelse return null;
            if ((fn_files.len != 0 and fidx >= fn_files.len) or (fn_files.len == 0 and fidx != 0) or frame > frame_len) return null;
            ln.* = .{ .offset = offset, .file = fidx, .line = line, .column = column, .frame = frame };
        }
        cf.* = .{
            .func = .{
                .name = name,
                .binding = binding,
                .bytes = bytes,
                .fixups = fixups,
                .frame_bytes = frame_bytes,
                .trailing_data = trailing_data,
                .alignment = alignment,
                .unwind = unwind,
                .files = fn_files,
                .lines = lines,
                .debug_name = debug_name,
                .unit = .{ .name = unit_name, .dir = unit_dir },
                .frames = frames,
            },
            .summary = summary,
            .post_summary = post_summary,
        };
    }

    const data_len = r.u32_() orelse return null;
    const data = try arena.alloc(DataEntry, data_len);
    for (data) |*d| {
        const name = (try intern.str(&r)) orelse return null;
        const section_name = (try intern.str(&r)) orelse return null;
        const alignment: usize = @intCast(r.u64_() orelse return null);
        const binding = enumFromU8(machine_mod.DataSymbolBinding, r.u8_() orelse return null) orelse return null;
        const section = enumFromU8(machine_mod.DataSection, r.u8_() orelse return null) orelse return null;
        const relro = r.bool_() orelse return null;
        const thread = r.bool_() orelse return null;
        var sym: machine_mod.DataSymbol = .{
            .name = name,
            .alignment = alignment,
            .binding = binding,
            .section = section,
            .relro = relro,
            .thread = thread,
        };
        if (section.carriesBytes()) {
            sym.bytes = (try intern.bytes(&r)) orelse return null;
        } else {
            sym.reserved_size = @intCast(r.u64_() orelse return null);
        }
        const rel_len = r.u32_() orelse return null;
        const relocs = try arena.alloc(DataReloc, rel_len);
        for (relocs) |*rel| {
            const offset = r.u32_() orelse return null;
            const addend = r.i64_() orelse return null;
            const rsym = (try intern.str(&r)) orelse return null;
            const tgt_raw = r.u8_() orelse return null;
            if (tgt_raw >= @typeInfo(fixup_mod.Target).@"enum".field_names.len) return null;
            rel.* = .{
                .offset = offset,
                .addend = addend,
                .symbol = rsym,
                .target = @fromBackingInt(@as(u2, @intCast(tgt_raw))),
            };
        }
        d.* = .{ .sym = sym, .section_name = section_name, .relocs = relocs };
    }
    const if_len = r.u32_() orelse return null;
    const ifuncs = try arena.alloc(low.@"inline".FuncMeta, if_len);
    for (ifuncs) |*im| {
        const iname = (try intern.str(&r)) orelse return null;
        const iweight = r.u32_() orelse return null;
        const ics = r.u32_() orelse return null;
        const ic0 = (try intern.str(&r)) orelse return null;
        const ic1 = (try intern.str(&r)) orelse return null;
        const iflags = r.u8_() orelse return null;
        im.* = .{
            .name = iname,
            .info = .{
                .weight = iweight,
                .callsite_count = ics,
                .caller0 = ic0,
                .caller1 = ic1,
                .addr_taken = (iflags & 1) != 0,
                .is_leaf = (iflags & 2) != 0,
                .swept = (iflags & 4) != 0,
            },
        };
    }
    const ie_len = r.u32_() orelse return null;
    const iedges = try arena.alloc(low.@"inline".Edge, ie_len);
    for (iedges) |*ie| {
        ie.* = .{
            .callee = (try intern.str(&r)) orelse return null,
            .caller = (try intern.str(&r)) orelse return null,
        };
    }
    if (r.pos != raw.len) return null;
    return .{
        .funcs = funcs,
        .data = data,
        .inline_bundle = .{ .funcs = ifuncs, .edges = iedges },
    };
}
