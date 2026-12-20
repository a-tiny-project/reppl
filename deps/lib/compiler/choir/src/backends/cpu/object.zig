const std = @import("std");
const alloc_arena = @import("alloc_arena");
const route = @import("route.zig");
const image = @import("image.zig");
const parallel = @import("parallel.zig");
const cache_mod = @import("cache.zig");
const mcfg = @import("mcfg");
const fixup = @import("../fixup.zig");
const machine = @import("../machine.zig");
const elf = @import("../elf.zig");
const coff = @import("../coff.zig");
const debug = @import("../debug.zig");
const macho = @import("../macho/root.zig");
const low = @import("low");

const Allocator = std.mem.Allocator;
const Fixup = fixup.Fixup;

pub const Error = Allocator.Error || error{DataAlignment};

pub const Line = debug.RelocatableLine;
pub const Frame = debug.RelocatableFrame;

pub const Function = struct {
    name: []const u8,
    binding: machine.DataSymbolBinding,
    bytes: []const u8,
    fixups: []const Fixup,
    frame_bytes: u32,
    trailing_data: u32 = 0,
    alignment: u32,
    unwind: []const u8 = &.{},
    files: []const []const u8 = &.{},
    lines: []const Line = &.{},
    debug_name: []const u8 = "",
    unit: debug.RelocatableUnit = .{},
    frames: []const debug.RelocatableFrame = &.{},

    fn codeSize(self: Function) usize {
        return self.bytes.len - self.trailing_data;
    }
};

pub const DataReloc = struct {
    offset: u32,
    addend: i64,
    symbol: []const u8,
    target: fixup.Target,
};

pub const DataEntry = struct {
    sym: machine.DataSymbol,
    section_name: []const u8 = "",
    relocs: []const DataReloc,
};

pub const Data = struct {
    symbols: []const machine.DataSymbol,
    named: []const DataEntry = &.{},
    fixups: []const Fixup,
};

pub const Format = enum { elf, macho, coff };

fn machoExtraRelocs(arena: Allocator, relocs: []const elf.ExtraRelocation) Allocator.Error![]const macho.ExtraRelocation {
    const out = try arena.alloc(macho.ExtraRelocation, relocs.len);
    for (relocs, out) |r, *dst| {
        std.debug.assert(r.kind == .abs64);
        dst.* = .{ .offset = r.offset, .symbol = r.target.symbol, .addend = r.addend };
    }
    return out;
}

fn machoSections(arena: Allocator, entries: []const DataEntry, extras: []const macho.ExtraSection, promote_locals: bool) macho.ObjectError![]const macho.ExtraSection {
    if (entries.len == 0) return extras;
    const Section = struct {
        alignment: usize = 1,
        bytes: std.ArrayList(u8) = .empty,
        symbols: std.ArrayList(macho.format.TextSymbol) = .empty,
        relocations: std.ArrayList(macho.ExtraRelocation) = .empty,
    };
    var sections: std.StringArrayHashMapUnmanaged(Section) = .empty;
    for (entries) |entry| {
        const sym = entry.sym;
        if (sym.thread or !sym.section.carriesBytes() or !sym.isValid()) return error.InvalidDataSymbol;
        const pos = try sections.getOrPut(arena, entry.section_name);
        const section = pos.value_ptr;
        if (!pos.found_existing) section.* = .{};
        section.alignment = @max(section.alignment, sym.alignment);
        const offset = std.mem.alignForward(usize, section.bytes.items.len, sym.alignment);
        try section.bytes.appendNTimes(arena, 0, offset - section.bytes.items.len);
        try section.bytes.appendSlice(arena, sym.bytes);
        try section.symbols.append(arena, .{
            .name = try std.mem.concat(arena, u8, &.{ "_", sym.name }),
            .offset = offset,
            .size = sym.bytes.len,
            .binding = if (promote_locals or sym.binding == .global) .global else .local,
        });
        for (entry.relocs) |rel| {
            if (rel.offset > sym.bytes.len or sym.bytes.len - rel.offset < 8) return error.InvalidRelocationOffset;
            try section.relocations.append(arena, .{
                .offset = offset + rel.offset,
                .symbol = try std.mem.concat(arena, u8, &.{ "_", rel.symbol }),
                .addend = rel.addend,
            });
        }
    }
    const out = try arena.alloc(macho.ExtraSection, sections.count() + extras.len);
    for (sections.keys(), sections.values(), out[0..sections.count()]) |raw, section, *dst| {
        const name = try macho.format.parseSectionName(raw);
        dst.* = .{
            .name = name.name,
            .segment = name.segment,
            .flags = 0,
            .alignment = section.alignment,
            .bytes = section.bytes.items,
            .symbols = section.symbols.items,
            .relocations = section.relocations.items,
        };
    }
    @memcpy(out[sections.count()..], extras);
    return out;
}

fn binding(linkage: low.module.Linkage) machine.DataSymbolBinding {
    return if (linkage == .local) .local else .global;
}

fn reached(m: *const low.Module, symbol: low.SymbolId, branch: bool) Error!fixup.Target {
    const t = try target(m, symbol);
    return if (t == .function and !branch) .unknown else t;
}

fn target(m: *const low.Module, symbol: low.SymbolId) Error!fixup.Target {
    return switch (m.symbol(symbol).kind) {
        .function => .function,
        .data => .object,
        .tls => .thread,
        .absolute => .unknown,
    };
}

const ArenaStrings = struct {
    gpa: Allocator,
    arena: Allocator,
    m: *const low.Module,
    sym_names: []?[]const u8,
    units: std.AutoHashMapUnmanaged(u32, debug.RelocatableUnit) = .empty,
    files: std.StringHashMapUnmanaged([]const u8) = .empty,

    fn init(gpa: Allocator, arena: Allocator, m: *const low.Module) Allocator.Error!ArenaStrings {
        const sym_names = try gpa.alloc(?[]const u8, m.symbols.items.len);
        @memset(sym_names, null);
        return .{ .gpa = gpa, .arena = arena, .m = m, .sym_names = sym_names };
    }

    fn deinit(self: *ArenaStrings) void {
        self.gpa.free(self.sym_names);
        self.units.deinit(self.gpa);
        self.files.deinit(self.gpa);
    }

    fn symName(self: *ArenaStrings, symbol: low.SymbolId) Allocator.Error![]const u8 {
        if (self.sym_names[symbol]) |cached| return cached;
        const duped = try self.arena.dupe(u8, self.m.symbol(symbol).name);
        self.sym_names[symbol] = duped;
        return duped;
    }

    fn unitOf(self: *ArenaStrings, unit_id: u32) Allocator.Error!debug.RelocatableUnit {
        if (unit_id == 0) return .{};
        if (self.units.get(unit_id)) |cached| return cached;
        const u = self.m.debugUnitOf(unit_id) orelse return .{};
        const owned: debug.RelocatableUnit = .{
            .name = try self.arena.dupe(u8, u.name),
            .dir = try self.arena.dupe(u8, u.dir),
        };
        try self.units.put(self.gpa, unit_id, owned);
        return owned;
    }

    fn fileOf(self: *ArenaStrings, path: []const u8) Allocator.Error![]const u8 {
        if (path.len == 0) return "";
        if (self.files.get(path)) |cached| return cached;
        const duped = try self.arena.dupe(u8, path);
        try self.files.put(self.gpa, duped, duped);
        return duped;
    }
};

pub fn function(arena: Allocator, m: *const low.Module, name: []const u8, compiled: *const route.Compiled) Error!Function {
    return functionFromCode(arena, m, name, &compiled.code);
}

pub fn functionFromCode(arena: Allocator, m: *const low.Module, name: []const u8, code: *const image.Code) Error!Function {
    const symbol = m.find(name).?;
    return functionFromCodeBySymbol(arena, m, symbol, try arena.dupe(u8, name), code, null, false);
}

fn functionFromCodeBySymbol(
    arena: Allocator,
    m: *const low.Module,
    symbol: low.SymbolId,
    owned_name: []const u8,
    code: *const image.Code,
    strings: ?*ArenaStrings,
    compact_debug: bool,
) Error!Function {
    const fixups = try arena.alloc(Fixup, code.relocs.items.len);
    for (code.relocs.items, fixups) |r, *f| {
        if (r.symbol == image.Code.Reloc.own) {
            f.* = .{
                .offset = r.offset,
                .symbol = owned_name,
                .target = .function,
                .addend = r.addend,
                .site = r.site,
            };
        } else if (r.symbol >= cache_mod.helper_sym_base and r.symbol - cache_mod.helper_sym_base < cache_mod.helper_names.len) {
            f.* = .{
                .offset = r.offset,
                .symbol = cache_mod.helper_names[r.symbol - cache_mod.helper_sym_base],
                .target = if (r.branch) .function else .unknown,
                .addend = r.addend,
                .site = r.site,
            };
        } else {
            const referenced: low.SymbolId = @intCast(r.symbol);
            const ref_name = if (strings) |st| try st.symName(referenced) else try arena.dupe(u8, m.symbol(referenced).name);
            f.* = .{
                .offset = r.offset,
                .symbol = ref_name,
                .target = try reached(m, referenced, r.branch),
                .addend = r.addend,
                .site = r.site,
            };
        }
    }
    var files: []const []const u8 = &.{};
    var lines: []Line = &.{};
    var frames: Frames = .{ .arena = arena, .m = m, .strings = strings };
    if (code.lines.items.len != 0) {
        var list: std.ArrayList(Line) = .empty;
        try list.ensureTotalCapacity(arena, code.lines.items.len);
        var stack_ids: [16]u32 = undefined;
        var stack_paths: [16][]const u8 = undefined;
        var file_count: usize = 0;
        var spill_paths: std.ArrayList([]const u8) = .empty;
        var spill_map: std.AutoHashMapUnmanaged(u32, u32) = .empty;
        const tmp_alloc = if (strings) |st| st.gpa else arena;
        defer if (strings != null) {
            spill_paths.deinit(tmp_alloc);
            spill_map.deinit(tmp_alloc);
        };
        var has_last_file = false;
        var last_mod_file: u32 = 0;
        var last_local_file: u32 = 0;
        for (code.lines.items) |row| {
            var entry = m.locationEntry(row.loc) orelse continue;
            if (compact_debug and entry.frame != 0) {
                var frame_id = entry.frame;
                var steps: usize = 0;
                while (frame_id != 0 and steps < 64) : (steps += 1) {
                    const site = m.inlineFrameOf(frame_id) orelse break;
                    const call_entry = m.locationEntry(site.call) orelse break;
                    entry = call_entry;
                    frame_id = call_entry.frame;
                }
            }
            const local_file: u32 = if (has_last_file and entry.file == last_mod_file)
                last_local_file
            else blk: {
                const idx: u32 = find: {
                    if (spill_paths.items.len == 0) {
                        for (stack_ids[0..file_count], 0..) |id, k| {
                            if (id == entry.file) break :find @intCast(k);
                        }
                        const owned = try frames.file(m.location_files.items[entry.file]);
                        if (file_count < stack_ids.len) {
                            const k: u32 = @intCast(file_count);
                            stack_ids[file_count] = entry.file;
                            stack_paths[file_count] = owned;
                            file_count += 1;
                            break :find k;
                        }
                        try spill_paths.ensureTotalCapacity(tmp_alloc, 32);
                        spill_paths.appendSliceAssumeCapacity(stack_paths[0..file_count]);
                        try spill_map.ensureTotalCapacity(tmp_alloc, 32);
                        for (stack_ids[0..file_count], 0..) |id, k| {
                            spill_map.putAssumeCapacityNoClobber(id, @intCast(k));
                        }
                        const k: u32 = @intCast(spill_paths.items.len);
                        spill_paths.appendAssumeCapacity(owned);
                        spill_map.putAssumeCapacityNoClobber(entry.file, k);
                        break :find k;
                    }
                    const gop = try spill_map.getOrPut(tmp_alloc, entry.file);
                    if (gop.found_existing) break :find gop.value_ptr.*;
                    const owned = try frames.file(m.location_files.items[entry.file]);
                    const k: u32 = @intCast(spill_paths.items.len);
                    try spill_paths.append(tmp_alloc, owned);
                    gop.value_ptr.* = k;
                    break :find k;
                };
                has_last_file = true;
                last_mod_file = entry.file;
                last_local_file = idx;
                break :blk idx;
            };
            if (compact_debug) {
                const compact_row: Line = .{
                    .offset = row.offset,
                    .file = local_file,
                    .line = entry.line,
                    .column = 0,
                    .frame = 0,
                };
                if (list.items.len != 0) {
                    const prev = &list.items[list.items.len - 1];
                    if (prev.offset == compact_row.offset) {
                        if (list.items.len >= 2 and list.items[list.items.len - 2].file == compact_row.file and list.items[list.items.len - 2].line == compact_row.line) {
                            list.items.len -= 1;
                        } else {
                            prev.* = compact_row;
                        }
                        continue;
                    }
                    if (prev.file == compact_row.file and prev.line == compact_row.line) continue;
                }
                list.appendAssumeCapacity(compact_row);
            } else {
                list.appendAssumeCapacity(.{
                    .offset = row.offset,
                    .file = local_file,
                    .line = entry.line,
                    .column = entry.column,
                    .frame = try frames.local(entry.frame),
                });
            }
        }
        lines = list.items;
        if (spill_paths.items.len != 0) {
            files = try arena.dupe([]const u8, spill_paths.items);
        } else if (file_count != 0) {
            files = try arena.dupe([]const u8, stack_paths[0..file_count]);
        }
    }
    const symbol_debug = m.symbolDebug(symbol);
    const unit: debug.RelocatableUnit = if (strings) |st|
        try st.unitOf(symbol_debug.unit)
    else if (m.debugUnitOf(symbol_debug.unit)) |u|
        .{ .name = try arena.dupe(u8, u.name), .dir = try arena.dupe(u8, u.dir) }
    else
        .{};
    const debug_name = if (symbol_debug.name.len == 0) "" else if (std.mem.eql(u8, symbol_debug.name, owned_name)) owned_name else try arena.dupe(u8, symbol_debug.name);
    return .{
        .name = owned_name,
        .binding = binding(m.symbol(symbol).linkage),
        .bytes = try arena.dupe(u8, code.bytes.items),
        .fixups = fixups,
        .frame_bytes = code.frame_bytes,
        .trailing_data = code.trailingDataBytes(),
        .alignment = @max(code.alignment, @as(u32, 1) << @intCast(m.symbol(symbol).code_align_log2)),
        .unwind = if (code.unwind.items.len != 0) try arena.dupe(u8, code.unwind.items) else &.{},
        .files = files,
        .lines = lines,
        .debug_name = debug_name,
        .unit = unit,
        .frames = frames.list.items,
    };
}

const Frames = struct {
    arena: Allocator,
    m: *const low.Module,
    strings: ?*ArenaStrings = null,
    list: std.ArrayList(debug.RelocatableFrame) = .empty,
    map: std.AutoHashMapUnmanaged(u32, u32) = .empty,
    last_src: []const u8 = "",
    last_owned: []const u8 = "",

    fn file(self: *Frames, path: []const u8) Error![]const u8 {
        if (path.len == 0) return "";
        if (path.ptr == self.last_src.ptr and path.len == self.last_src.len) return self.last_owned;
        self.last_owned = if (self.strings) |st| try st.fileOf(path) else try self.arena.dupe(u8, path);
        self.last_src = path;
        return self.last_owned;
    }

    fn local(self: *Frames, frame: u32) Error!u32 {
        if (frame == 0) return 0;
        if (self.map.get(frame)) |known| return known;
        const site = self.m.inlineFrameOf(frame).?;
        const call = self.m.locationOf(site.call);
        const parent = if (call) |at| try self.local(at.frame) else 0;
        try self.list.append(self.arena, .{
            .name = try self.arena.dupe(u8, site.name),
            .call_file = if (call) |at| try self.file(at.file) else "",
            .call_line = if (call) |at| at.line else 0,
            .call_column = if (call) |at| at.column else 0,
            .parent = parent,
        });
        const id: u32 = @intCast(self.list.items.len);
        try self.map.put(self.arena, frame, id);
        return id;
    }
};

const Group = struct { section: machine.DataSection, relro: bool, writes: fixup.Section, thread: bool = false };

const groups = [_]Group{
    .{ .section = .rodata, .relro = false, .writes = .rodata },
    .{ .section = .data, .relro = false, .writes = .data },
    .{ .section = .bss, .relro = false, .writes = .data },
    .{ .section = .rodata, .relro = true, .writes = .relro },
    .{ .section = .data, .relro = false, .writes = .thread, .thread = true },
    .{ .section = .bss, .relro = false, .writes = .thread, .thread = true },
};

pub const DataMode = enum { whole, shard };

fn placed(object: low.module.Data, thread: bool, mode: DataMode) Group {
    if (object.section_name.len != 0 and !thread) return if (object.writable) groups[1] else groups[0];
    if (thread) {
        if (object.relocs.len != 0) return groups[4];
        for (object.bytes) |byte| if (byte != 0) return groups[4];
        return groups[5];
    }
    if (object.relocs.len != 0) return if (object.writable) groups[1] else groups[3];
    if (!object.writable) {
        if (mode == .shard or object.size < 64) return groups[0];
        for (object.bytes) |byte| if (byte != 0) return groups[0];
        return groups[2];
    }
    for (object.bytes) |byte| if (byte != 0) return groups[1];
    return groups[2];
}

pub fn data(arena: Allocator, m: *const low.Module) Error!Data {
    return dataOrdered(arena, m, false);
}

pub fn dataSorted(arena: Allocator, m: *const low.Module) Error!Data {
    return dataOrdered(arena, m, true);
}

fn dataOrdered(arena: Allocator, m: *const low.Module, sort_by_name: bool) Error!Data {
    return assembleData(arena, try extractDataEntries(arena, m, .whole), sort_by_name);
}

pub fn extractDataEntries(arena: Allocator, m: *const low.Module, mode: DataMode) Error![]DataEntry {
    var list: std.ArrayList(DataEntry) = .empty;
    for (m.symbols.items) |s| {
        if ((s.kind != .data and s.kind != .tls) or s.linkage == .import or s.def == low.module.none) continue;
        const obj = m.data.items[s.def];
        const group = placed(obj, s.kind == .tls, mode);
        const alignment = @as(usize, 1) << @intCast(obj.align_log2);
        if (alignment > machine.max_data_alignment) return error.DataAlignment;
        const size: usize = @max(obj.size, 1);
        var sym: machine.DataSymbol = .{
            .name = try arena.dupe(u8, s.name),
            .alignment = alignment,
            .binding = binding(s.linkage),
            .section = group.section,
            .relro = group.relro,
            .thread = group.thread,
        };
        if (group.section.carriesBytes()) {
            const bytes = try arena.alloc(u8, size);
            @memset(bytes, 0);
            @memcpy(bytes[0..obj.bytes.len], obj.bytes);
            sym.bytes = bytes;
        } else {
            sym.reserved_size = size;
        }
        const relocs = try arena.alloc(DataReloc, obj.relocs.len);
        for (relocs, obj.relocs) |*dst, r| {
            dst.* = .{
                .offset = r.offset,
                .addend = r.addend,
                .symbol = try arena.dupe(u8, m.symbol(r.symbol).name),
                .target = try target(m, r.symbol),
            };
        }
        try list.append(arena, .{
            .sym = sym,
            .section_name = try arena.dupe(u8, obj.section_name),
            .relocs = relocs,
        });
    }
    return list.items;
}

pub fn assembleData(arena: Allocator, entries: []const DataEntry, sort_by_name: bool) Error!Data {
    var named: std.ArrayList(DataEntry) = .empty;
    for (entries) |e| {
        if (e.section_name.len != 0) try named.append(arena, e);
    }
    if (sort_by_name and named.items.len > 1) {
        const Order = struct {
            fn less(_: void, a: DataEntry, b: DataEntry) bool {
                return std.mem.lessThan(u8, a.sym.name, b.sym.name);
            }
        };
        std.mem.sort(DataEntry, named.items, {}, Order.less);
    }
    var symbols: std.ArrayList(machine.DataSymbol) = .empty;
    var fixups: std.ArrayList(fixup.Fixup) = .empty;
    try symbols.ensureTotalCapacityPrecise(arena, entries.len - named.items.len);
    var idx: std.ArrayList(usize) = .empty;
    for (groups) |group| {
        idx.clearRetainingCapacity();
        for (entries, 0..) |e, k| {
            if (e.section_name.len == 0 and e.sym.section == group.section and e.sym.relro == group.relro and e.sym.thread == group.thread) {
                try idx.append(arena, k);
            }
        }
        if (idx.items.len == 0) continue;
        if (sort_by_name and idx.items.len > 1) {
            const SortCtx = struct {
                entries: []const DataEntry,
                fn less(ctx: @This(), a: usize, b: usize) bool {
                    return std.mem.lessThan(u8, ctx.entries[a].sym.name, ctx.entries[b].sym.name);
                }
            };
            std.mem.sort(usize, idx.items, SortCtx{ .entries = entries }, SortCtx.less);
        }
        const members = symbols.addManyAsSliceAssumeCapacity(idx.items.len);
        for (idx.items, members) |orig, *dst| dst.* = entries[orig].sym;
        const layout = machine.DataLayout.init(arena, members) catch |err| return switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            else => error.DataAlignment,
        };
        for (idx.items, layout.offsets) |orig, at| {
            for (entries[orig].relocs) |r| {
                try fixups.append(arena, .{
                    .section = group.writes,
                    .offset = at + r.offset,
                    .symbol = r.symbol,
                    .target = r.target,
                    .addend = r.addend,
                    .site = fixup.absolute(8, false),
                });
            }
        }
    }
    return .{ .symbols = symbols.items, .named = named.items, .fixups = fixups.items };
}

pub const WriteError = Error || elf.ObjectError || macho.ObjectError || coff.ObjectError;

pub const Declined = struct {
    name: []const u8,
    detail: []const u8,
    operation: ?[]const u8 = null,
};

pub const FrameEntry = struct {
    name: []const u8,
    bytes: u32,
};

pub const Built = struct {
    bytes: []u8,
    defined: []const []const u8,
    declined: []const Declined,
    frames: []const FrameEntry = &.{},
};

pub const Whole = union(enum) {
    object: Built,
    refused: Declined,
};

pub const Options = struct {
    jobs: usize = 1,
    cache: ?*cache_mod.Cache = null,
    recipe_salt: u64 = 0,
    emit_debug: bool = false,
    compact_debug: bool = false,
    emit_unwind: bool = false,
    sort_symbols: bool = false,
    include_module_data: bool = true,
    extra_functions: []const Function = &.{},
};

pub const WriteOptions = struct {
    emit_debug: bool = false,
    emit_unwind: bool = false,
    sort_symbols: bool = false,
    function_sections: bool = false,
    data_sections: bool = false,
    promote_locals: bool = false,
    dwarf_section_relocs: bool = false,
    dwarf_bucket_quantum: u32 = 0,
    sort_undef_symbols: bool = false,
    extra_functions: []const Function = &.{},
};

pub const LowDebugOptions = struct {
    producer: low.Producer = .{},
    jobs: usize = 1,
    cache: ?*cache_mod.Cache = null,
    recipe_salt: u64 = 0,
    emit_debug: bool = false,
    emit_unwind: bool = false,
    sort_symbols: bool = false,
    include_module_data: bool = true,
    extra_functions: []const Function = &.{},
    external_summaries: ?*const std.StringHashMapUnmanaged(route.CachedSummary) = null,
    captured_summaries: ?*std.StringHashMapUnmanaged(route.CachedSummary) = null,
    verify: bool = true,
    frame_pointers: bool = true,
    async_unwind: bool = false,
};

pub const BuiltPieces = struct {
    functions: []Function,
    module_data: Data,
    defined: []const []const u8,
    declined: []const Declined,
    frames: []const FrameEntry = &.{},
};

pub const PiecesOutcome = union(enum) {
    pieces: BuiltPieces,
    refused: Declined,
};

fn appendRouteRefusals(
    gpa: Allocator,
    arena: Allocator,
    legal: *const low.Module,
    refused: *const std.StringHashMapUnmanaged(route.Refusal),
    declined: *std.ArrayList(Declined),
) Allocator.Error!void {
    if (refused.count() == 0) return;
    var names: std.ArrayList([]const u8) = .empty;
    defer names.deinit(gpa);
    var it = refused.iterator();
    while (it.next()) |entry| {
        const name = entry.key_ptr.*;
        if (legal.find(name)) |sym_id| {
            if (legal.symbol(sym_id).def != low.module.none) continue;
        }
        try names.append(gpa, name);
    }
    if (names.items.len == 0) return;
    std.mem.sort([]const u8, names.items, {}, struct {
        fn less(_: void, a: []const u8, b: []const u8) bool {
            return std.mem.lessThan(u8, a, b);
        }
    }.less);
    for (names.items) |name| {
        const refusal = refused.get(name).?;
        try declined.append(arena, .{
            .name = try arena.dupe(u8, name),
            .detail = try std.fmt.allocPrint(arena, "{f}", .{refusal}),
            .operation = if (refusal.operation) |op_name| try arena.dupe(u8, op_name) else null,
        });
    }
}

pub fn ofRoute(comptime host: image.Machine, format: Format, gpa: Allocator, arena: Allocator, through: *const route.Route(host)) Allocator.Error!Whole {
    return ofRouteWith(host, format, gpa, arena, through, .{});
}

pub fn ofRouteWith(comptime host: image.Machine, format: Format, gpa: Allocator, arena: Allocator, through: *const route.Route(host), options: Options) Allocator.Error!Whole {
    return ofRouteImpl(host, format, gpa, arena, through, null, options);
}

pub fn ofOwnedRouteWith(comptime host: image.Machine, format: Format, gpa: Allocator, arena: Allocator, through: *route.Route(host), options: Options) Allocator.Error!Whole {
    return ofRouteImpl(host, format, gpa, arena, through, through, options);
}

pub fn piecesOfRouteWith(comptime host: image.Machine, format: Format, gpa: Allocator, arena: Allocator, through: *const route.Route(host), options: Options) Allocator.Error!PiecesOutcome {
    return ofRoutePiecesImpl(host, format, gpa, arena, arena, through, null, options);
}

pub fn piecesOfOwnedRouteWith(comptime host: image.Machine, format: Format, gpa: Allocator, arena: Allocator, through: *route.Route(host), options: Options) Allocator.Error!PiecesOutcome {
    return ofRoutePiecesImpl(host, format, gpa, arena, arena, through, through, options);
}

fn ofRouteImpl(comptime host: image.Machine, format: Format, gpa: Allocator, arena: Allocator, through: *const route.Route(host), owned_through: ?*route.Route(host), options: Options) Allocator.Error!Whole {
    var obj_arena_state = alloc_arena.Arena.init(gpa);
    defer obj_arena_state.deinit();
    const obj_arena = obj_arena_state.allocator();
    const pieces = switch (try ofRoutePiecesImpl(host, format, gpa, arena, obj_arena, through, owned_through, options)) {
        .pieces => |p| p,
        .refused => |r| return .{ .refused = r },
    };
    const bytes = writeToArenaWith(gpa, arena, format, host.architecture, pieces.functions, pieces.module_data, .{
        .emit_debug = options.emit_debug,
        .emit_unwind = options.emit_unwind,
        .sort_symbols = options.sort_symbols,
    }) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return .{ .refused = .{ .name = "", .detail = try std.fmt.allocPrint(arena, "write: {t}", .{err}) } },
    };
    return .{ .object = .{ .bytes = bytes, .defined = pieces.defined, .declined = pieces.declined, .frames = pieces.frames } };
}

const RouteBridge = struct {
    ctx: *const anyopaque,
    legal: *const low.Module,
    owned_legal: ?*low.Module,
    refused: *const std.StringHashMapUnmanaged(route.Refusal),
    whole: ?route.Refusal,
    frame_pointers: bool,
    async_unwind: bool,
    optimize_for_size: bool,
    recipe_for: *const fn (u8, *const low.Function, bool, bool, bool, bool, u64) cache_mod.Recipe,
    compile_with_scratch: *const fn (*const anyopaque, Allocator, Allocator, *mcfg.Scratch, []const u8) Allocator.Error!route.Outcome,
};

fn ofRoutePiecesImpl(comptime host: image.Machine, format: Format, gpa: Allocator, arena: Allocator, obj_arena: Allocator, through: *const route.Route(host), owned_through: ?*route.Route(host), options: Options) Allocator.Error!PiecesOutcome {
    const H = struct {
        fn recipeFor(format_tag: u8, f: *const low.Function, fp: bool, au: bool, opt_size: bool, locs: bool, salt: u64) cache_mod.Recipe {
            return cache_mod.recipeForConfigured(host, format_tag, f, fp, au, opt_size, locs, salt);
        }
        fn compileWithScratch(ctx: *const anyopaque, la: Allocator, wa: Allocator, scratch: *mcfg.Scratch, name: []const u8) Allocator.Error!route.Outcome {
            const r: *const route.Route(host) = @ptrCast(@alignCast(ctx));
            return r.compileWithScratch(la, wa, scratch, name, null);
        }
    };
    return ofRoutePiecesRuntime(format, gpa, arena, obj_arena, .{
        .ctx = through,
        .legal = &through.legal,
        .owned_legal = if (owned_through) |owned| &owned.legal else null,
        .refused = &through.refused,
        .whole = through.whole,
        .frame_pointers = through.frame_pointers,
        .async_unwind = through.async_unwind,
        .optimize_for_size = through.optimize_for_size,
        .recipe_for = H.recipeFor,
        .compile_with_scratch = H.compileWithScratch,
    }, options);
}

fn ofRoutePiecesRuntime(format: Format, gpa: Allocator, arena: Allocator, obj_arena: Allocator, through: RouteBridge, options: Options) Allocator.Error!PiecesOutcome {
    if (through.whole) |refusal| return .{ .refused = .{ .name = "", .detail = try std.fmt.allocPrint(arena, "{f}", .{refusal}), .operation = refusal.operation } };

    var declined: std.ArrayList(Declined) = .empty;
    var functions: std.ArrayList(Function) = .empty;
    var defined: std.ArrayList([]const u8) = .empty;
    var frames: std.ArrayList(FrameEntry) = .empty;

    {
        var syms: std.ArrayList(low.SymbolId) = .empty;
        defer syms.deinit(gpa);
        for (through.legal.symbols.items, 0..) |s, k| {
            if (s.kind != .function or s.def == low.module.none) continue;
            try syms.append(gpa, @intCast(k));
        }
        const count = syms.items.len;
        const order = try gpa.alloc(usize, count);
        defer gpa.free(order);
        for (order, 0..) |*slot, k| slot.* = k;
        const SortCtx = struct {
            m: *const low.Module,
            syms: []const low.SymbolId,
            fn less(ctx: @This(), a: usize, b: usize) bool {
                const ca = ctx.m.body(ctx.syms[a]).?.instCount();
                const cb = ctx.m.body(ctx.syms[b]).?.instCount();
                if (ca != cb) return ca > cb;
                return a < b;
            }
        };
        std.mem.sort(usize, order, SortCtx{ .m = through.legal, .syms = syms.items }, SortCtx.less);

        const CacheStatus = enum(u8) { none, hit_memory, hit_disk_cached, hit_disk, miss, collision };
        const SlotOutcome = union(enum) {
            none,
            compiled: image.Code,
            refused: route.Refusal,
        };
        const Slot = struct {
            outcome: SlotOutcome = .none,
            input: ?cache_mod.CanonicalInput = null,
            encoded: ?[]u8 = null,
            disk_payload: ?[]u8 = null,
            cache_entry_idx: usize = 0,
            cache_status: CacheStatus = .none,
            sampled: bool = false,
            sample_mismatch: bool = false,
        };
        const slots = try gpa.alloc(Slot, count);
        for (slots) |*s| s.* = .{};
        const actual = parallel.effectiveWorkers(options.jobs, count);
        var wa_state = parallel.WorkerAllocator.init(gpa);
        const la = if (actual > 1) wa_state.allocator() else gpa;
        if (options.cache) |c| try c.preloadDir(actual);
        defer gpa.free(slots);

        const Worker = struct {
            scratch_slot: parallel.PooledScratch,
            arena: alloc_arena.Arena,
            key_arena: alloc_arena.Arena,
            out_arena: alloc_arena.Arena,
            oom: bool = false,
        };
        const workers = try gpa.alloc(Worker, actual);
        defer {
            for (workers) |*w| {
                w.scratch_slot.release(parallel.retained_scratch_cap);
                w.arena.deinit();
                w.key_arena.deinit();
                w.out_arena.deinit();
            }
            gpa.free(workers);
        }
        for (workers) |*w| {
            w.* = .{
                .scratch_slot = parallel.PooledScratch.acquire(gpa, la),
                .arena = .init(la),
                .key_arena = .init(la),
                .out_arena = .init(la),
            };
        }

        const Ctx = struct {
            la: Allocator,
            through: RouteBridge,
            syms: []const low.SymbolId,
            order: []const usize,
            slots: []Slot,
            workers: []Worker,
            cache: ?*const cache_mod.Cache,
            format: Format,
            recipe_salt: u64,

            pub fn work(self: @This(), worker_id: usize, pos: usize) void {
                const w = &self.workers[worker_id];
                if (w.oom) return;
                const decl_idx = self.order[pos];
                const sym_id = self.syms[decl_idx];
                const name = self.through.legal.symbol(sym_id).name;
                const slot = &self.slots[decl_idx];
                const wa = w.arena.allocator();
                const oa = w.out_arena.allocator();

                if (self.cache) |c| {
                    if (self.through.refused.get(name)) |refusal| {
                        slot.outcome = .{ .refused = refusal };
                        return;
                    }
                    const f = self.through.legal.body(sym_id).?;
                    const recipe = self.through.recipe_for(@backingInt(self.format), f, self.through.frame_pointers, self.through.async_unwind, self.through.optimize_for_size, f.locs.len != 0, self.recipe_salt);
                    defer _ = w.key_arena.reset(.{ .retain_with_limit = 256 << 10 });
                    const ka = w.key_arena.allocator();
                    const input = cache_mod.CanonicalInput.buildBorrowed(ka, self.through.legal, sym_id, recipe, c.hash_override) catch {
                        w.oom = true;
                        return;
                    };
                    const looked = c.lookupFrozen(oa, &input) catch {
                        w.oom = true;
                        return;
                    };
                    switch (looked) {
                        .hit_memory => |payload| {
                            const decoded = cache_mod.decodeCode(oa, payload, &input) catch {
                                w.oom = true;
                                return;
                            };
                            if (decoded) |code| {
                                if (c.sample_every != 0 and ((decl_idx + 1) % c.sample_every == 0)) {
                                    slot.sampled = true;
                                    const fresh = self.through.compile_with_scratch(self.through.ctx, self.la, wa, &w.scratch_slot.scratch, name) catch {
                                        w.oom = true;
                                        return;
                                    };
                                    switch (fresh) {
                                        .compiled => |fc| {
                                            var drop_fresh = fc.code;
                                            defer drop_fresh.deinit(self.la);
                                            if (!cache_mod.codesEqual(&code, &drop_fresh)) slot.sample_mismatch = true;
                                        },
                                        .refused => slot.sample_mismatch = true,
                                    }
                                }
                                slot.cache_status = .hit_memory;
                                slot.outcome = .{ .compiled = code };
                                return;
                            }
                            slot.cache_status = .miss;
                        },
                        .hit_disk_cached => |hit| {
                            const decoded = cache_mod.decodeCode(oa, hit.payload, &input) catch {
                                w.oom = true;
                                return;
                            };
                            if (decoded) |code| {
                                if (c.sample_every != 0 and ((decl_idx + 1) % c.sample_every == 0)) {
                                    slot.sampled = true;
                                    const fresh = self.through.compile_with_scratch(self.through.ctx, self.la, wa, &w.scratch_slot.scratch, name) catch {
                                        w.oom = true;
                                        return;
                                    };
                                    switch (fresh) {
                                        .compiled => |fc| {
                                            var drop_fresh = fc.code;
                                            defer drop_fresh.deinit(self.la);
                                            if (!cache_mod.codesEqual(&code, &drop_fresh)) slot.sample_mismatch = true;
                                        },
                                        .refused => slot.sample_mismatch = true,
                                    }
                                }
                                slot.cache_status = .hit_disk_cached;
                                slot.cache_entry_idx = hit.entry_idx;
                                slot.outcome = .{ .compiled = code };
                                return;
                            }
                            slot.cache_status = .miss;
                        },
                        .hit_disk => |payload| {
                            const decoded = cache_mod.decodeCode(oa, payload, &input) catch {
                                w.oom = true;
                                return;
                            };
                            if (decoded) |code| {
                                if (c.sample_every != 0 and ((decl_idx + 1) % c.sample_every == 0)) {
                                    slot.sampled = true;
                                    const fresh = self.through.compile_with_scratch(self.through.ctx, self.la, wa, &w.scratch_slot.scratch, name) catch {
                                        w.oom = true;
                                        return;
                                    };
                                    switch (fresh) {
                                        .compiled => |fc| {
                                            var drop_fresh = fc.code;
                                            defer drop_fresh.deinit(self.la);
                                            if (!cache_mod.codesEqual(&code, &drop_fresh)) slot.sample_mismatch = true;
                                        },
                                        .refused => slot.sample_mismatch = true,
                                    }
                                }
                                slot.cache_status = .hit_disk;
                                slot.outcome = .{ .compiled = code };
                                slot.input = input.cloneForCache(oa, c.hash_override != null) catch {
                                    w.oom = true;
                                    return;
                                };
                                slot.disk_payload = payload;
                                return;
                            }
                            slot.cache_status = .miss;
                        },
                        .collision => slot.cache_status = .collision,
                        .miss => slot.cache_status = .miss,
                    }
                    const outcome = self.through.compile_with_scratch(self.through.ctx, oa, wa, &w.scratch_slot.scratch, name) catch {
                        w.oom = true;
                        return;
                    };
                    switch (outcome) {
                        .compiled => |compiled| {
                            slot.outcome = .{ .compiled = compiled.code };
                            slot.encoded = cache_mod.encodeCode(oa, &slot.outcome.compiled, &input) catch {
                                w.oom = true;
                                return;
                            };
                            if (slot.encoded != null) {
                                slot.input = input.cloneForCache(oa, c.hash_override != null) catch {
                                    w.oom = true;
                                    return;
                                };
                            }
                        },
                        .refused => |refusal| slot.outcome = .{ .refused = refusal },
                    }
                    return;
                }

                const outcome = self.through.compile_with_scratch(self.through.ctx, oa, wa, &w.scratch_slot.scratch, name) catch {
                    w.oom = true;
                    return;
                };
                slot.outcome = switch (outcome) {
                    .compiled => |compiled| .{ .compiled = compiled.code },
                    .refused => |refusal| .{ .refused = refusal },
                };
            }
        };

        {
            parallel.run(actual, count, Ctx{
                .la = la,
                .through = through,
                .syms = syms.items,
                .order = order,
                .slots = slots,
                .workers = workers,
                .cache = options.cache,
                .format = format,
                .recipe_salt = options.recipe_salt,
            });
        }

        for (workers) |w| {
            if (w.oom) return error.OutOfMemory;
        }
        for (workers) |*w| {
            w.scratch_slot.release(parallel.retained_scratch_cap);
            w.key_arena.deinit();
            w.key_arena = .init(la);
        }
        if (through.owned_legal) |owned_legal| {
            var any_refused = false;
            for (slots) |slot| {
                if (slot.outcome == .refused) {
                    any_refused = true;
                    break;
                }
            }
            if (!any_refused) {
                for (owned_legal.bodies.items) |*b| b.deinit(owned_legal.gpa);
                owned_legal.bodies.clearAndFree(owned_legal.gpa);
            }
        }

        var batch_encoded: std.AutoHashMapUnmanaged(cache_mod.Digest, std.ArrayListUnmanaged(struct { canon: []const u8, payload: []const u8 })) = .empty;
        defer {
            var it = batch_encoded.valueIterator();
            while (it.next()) |list| list.deinit(gpa);
            batch_encoded.deinit(gpa);
        }

        if (options.cache) |c| c.batch_mode = true;
        defer if (options.cache) |c| {
            c.batch_mode = false;
        };

        var strings = try ArenaStrings.init(gpa, obj_arena, through.legal);
        defer strings.deinit();
        try appendRouteRefusals(gpa, arena, through.legal, through.refused, &declined);
        for (syms.items, slots) |sym_id, *slot| {
            const s = through.legal.symbol(sym_id);
            const name = try strings.symName(sym_id);
            if (options.cache) |c| {
                if (slot.sampled) c.stats.sampled_recompiles += 1;
                if (slot.sample_mismatch) c.stats.sample_mismatches += 1;
                switch (slot.cache_status) {
                    .hit_memory => {
                        c.stats.served_hits += 1;
                        c.stats.memory_hits += 1;
                    },
                    .hit_disk_cached => {
                        c.stats.served_hits += 1;
                        if (c.markDiskCounted(slot.cache_entry_idx)) {
                            c.stats.disk_hits += 1;
                        } else {
                            c.stats.memory_hits += 1;
                        }
                    },
                    .hit_disk => {
                        c.stats.served_hits += 1;
                        c.stats.disk_hits += 1;
                    },
                    .collision => {
                        c.stats.misses += 1;
                        c.stats.collisions += 1;
                    },
                    .miss => c.stats.misses += 1,
                    .none => {},
                }
            }
            switch (slot.outcome) {
                .none => unreachable,
                .refused => |refusal| try declined.append(arena, .{
                    .name = try arena.dupe(u8, name),
                    .detail = try std.fmt.allocPrint(arena, "{f}", .{refusal}),
                    .operation = if (refusal.operation) |op_name| try arena.dupe(u8, op_name) else null,
                }),
                .compiled => |*code| {
                    if (options.cache) |c| {
                        if (slot.cache_status == .hit_disk) {
                            if (slot.input) |*inp| if (slot.disk_payload) |p| {
                                try c.publishMemoryOnly(inp, p);
                            };
                        } else if (slot.cache_status == .miss or slot.cache_status == .collision) {
                            if (slot.input) |*inp| if (slot.encoded) |encoded| {
                                var release = false;
                                if (c.retained(inp.digest, inp.canon)) |prev| {
                                    c.stats.duplicate_batch_checks += 1;
                                    std.debug.assert(std.mem.eql(u8, prev, encoded));
                                    release = true;
                                } else {
                                    var duplicate = false;
                                    if (batch_encoded.count() != 0) {
                                        if (batch_encoded.get(inp.digest)) |list| {
                                            for (list.items) |prev| {
                                                if (std.mem.eql(u8, prev.canon, inp.canon)) {
                                                    c.stats.duplicate_batch_checks += 1;
                                                    std.debug.assert(std.mem.eql(u8, prev.payload, encoded));
                                                    duplicate = true;
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                    if (!duplicate) {
                                        release = (try c.publishRetained(inp, encoded, false)).retained;
                                        if (!release) {
                                            const gop = try batch_encoded.getOrPut(gpa, inp.digest);
                                            if (!gop.found_existing) gop.value_ptr.* = .empty;
                                            try gop.value_ptr.append(gpa, .{ .canon = inp.canon, .payload = encoded });
                                        }
                                    }
                                }
                                if (release) {
                                    slot.input = null;
                                    slot.encoded = null;
                                }
                            };
                        }
                    }
                    const built = functionFromCodeBySymbol(obj_arena, through.legal, sym_id, name, code, &strings, options.compact_debug) catch |err| switch (err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => {
                            try declined.append(arena, .{ .name = try arena.dupe(u8, name), .detail = @errorName(err) });
                            continue;
                        },
                    };
                    slot.outcome = .none;
                    try functions.append(obj_arena, built);
                    const arena_name = try arena.dupe(u8, name);
                    try frames.append(arena, .{ .name = arena_name, .bytes = built.frame_bytes });
                    if (s.linkage != .local) try defined.append(arena, arena_name);
                },
            }
        }
        for (workers) |*w| {
            w.out_arena.deinit();
            w.out_arena = .init(la);
        }
        if (options.cache) |c| try c.flush(actual);
    }
    for (options.extra_functions) |ef| {
        try functions.append(obj_arena, ef);
        if (ef.binding != .local) try defined.append(arena, ef.name);
    }
    const module_data: Data = if (options.include_module_data)
        dataOrdered(obj_arena, through.legal, options.sort_symbols) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return .{ .refused = .{ .name = "", .detail = try std.fmt.allocPrint(arena, "data: {t}", .{err}) } },
        }
    else
        .{ .symbols = &.{}, .fixups = &.{} };
    if (through.owned_legal) |owned_legal| {
        if (declined.items.len == 0) owned_legal.locations.clearAndFree(owned_legal.gpa);
    }
    return .{ .pieces = .{
        .functions = functions.items,
        .module_data = module_data,
        .defined = defined.items,
        .declined = declined.items,
        .frames = frames.items,
    } };
}

const LowDebugHost = struct {
    row: *const low.legal.Target,
    recipe_for_with: *const fn (u8, *const low.Function, bool, bool, bool, u64) cache_mod.Recipe,
    fallback_pieces: *const fn (Format, Allocator, Allocator, *low.Module, LowDebugOptions) Allocator.Error!PiecesOutcome,
    compile_observed: *const fn (Allocator, *mcfg.Scratch, *const low.Module, low.SymbolId, *?image.Refusal, *image.Observed, image.CompileOptions) image.CompileError!?image.Code,
};

pub fn ofLowDebugPieces(comptime host: image.Machine, format: Format, gpa: Allocator, arena: Allocator, source: *low.Module, options: LowDebugOptions) Allocator.Error!PiecesOutcome {
    const H = struct {
        fn recipeForWith(format_tag: u8, f: *const low.Function, fp: bool, au: bool, locs: bool, salt: u64) cache_mod.Recipe {
            return cache_mod.recipeForWith(host, format_tag, f, fp, au, locs, salt);
        }
        fn fallbackPieces(fmt: Format, g: Allocator, a: Allocator, src: *low.Module, opts: LowDebugOptions) Allocator.Error!PiecesOutcome {
            var through = route.Route(host).fromLowWith(g, a, src, null, .{
                .producer = opts.producer,
                .jobs = opts.jobs,
                .external_summaries = opts.external_summaries,
                .captured_summaries = opts.captured_summaries,
                .verify = opts.verify,
                .frame_pointers = opts.frame_pointers,
                .async_unwind = opts.async_unwind,
            }) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return .{ .refused = .{ .name = "", .detail = @errorName(err) } },
            };
            defer through.deinit();
            if (through.whole) |refusal| return .{ .refused = .{ .name = "", .detail = try std.fmt.allocPrint(a, "{f}", .{refusal}), .operation = refusal.operation } };
            return piecesOfOwnedRouteWith(host, fmt, g, a, &through, .{
                .jobs = opts.jobs,
                .cache = opts.cache,
                .recipe_salt = opts.recipe_salt,
                .emit_debug = opts.emit_debug,
                .emit_unwind = opts.emit_unwind,
                .sort_symbols = opts.sort_symbols,
                .include_module_data = opts.include_module_data,
                .extra_functions = opts.extra_functions,
            });
        }
        fn compileObserved(oa: Allocator, scratch: *mcfg.Scratch, legal: *const low.Module, sym_id: low.SymbolId, refusal: *?image.Refusal, observed: *image.Observed, copts: image.CompileOptions) image.CompileError!?image.Code {
            return image.compileObservedWith(host, oa, scratch, legal, sym_id, refusal, observed, copts);
        }
    };
    return ofLowDebugPiecesRuntime(.{
        .row = &host.select.row,
        .recipe_for_with = H.recipeForWith,
        .fallback_pieces = H.fallbackPieces,
        .compile_observed = H.compileObserved,
    }, format, gpa, arena, source, options);
}

fn ofLowDebugPiecesRuntime(host_ops: LowDebugHost, format: Format, gpa: Allocator, arena: Allocator, source: *low.Module, options: LowDebugOptions) Allocator.Error!PiecesOutcome {
    if (options.cache == null or route.hasDisciplineOps(source)) {
        return host_ops.fallback_pieces(format, gpa, arena, source, options);
    }

    const c = options.cache.?;
    var syms: std.ArrayList(low.SymbolId) = .empty;
    defer syms.deinit(gpa);
    var defs: std.ArrayList(u32) = .empty;
    defer defs.deinit(gpa);
    for (source.symbols.items, 0..) |s, k| {
        if (s.kind != .function or s.def == low.module.none) continue;
        try syms.append(gpa, @intCast(k));
        try defs.append(gpa, s.def);
    }
    const count = syms.items.len;
    const actual = parallel.effectiveWorkers(options.jobs, count);

    route.promoteDefs(gpa, source, defs.items, options.jobs) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return .{ .refused = .{ .name = "", .detail = @errorName(err) } },
    };

    var summary = try route.summarizeModuleWithExternalJobs(gpa, source, options.external_summaries, options.jobs);
    defer summary.deinit(gpa);
    if (options.captured_summaries) |cap| try route.captureSummaries(gpa, source, &summary, cap);

    try c.preloadDir(actual);

    const CacheStatus = enum(u8) { none, hit_memory, hit_disk_cached, hit_disk, miss, collision };
    const SlotOutcome = union(enum) {
        none,
        compiled: image.Code,
        refused: route.Refusal,
    };
    const Slot = struct {
        outcome: SlotOutcome = .none,
        input: ?cache_mod.CanonicalInput = null,
        encoded: ?[]u8 = null,
        disk_payload: ?[]u8 = null,
        cache_entry_idx: usize = 0,
        cache_status: CacheStatus = .none,
        sampled: bool = false,
        sample_mismatch: bool = false,
    };
    const slots = try gpa.alloc(Slot, count);
    for (slots) |*s| s.* = .{};
    var wa_state = parallel.WorkerAllocator.init(gpa);
    const la = if (actual > 1) wa_state.allocator() else gpa;
    defer gpa.free(slots);

    const l_out_arenas = try gpa.alloc(alloc_arena.Arena, actual);
    for (l_out_arenas) |*a| a.* = .init(la);
    defer {
        for (l_out_arenas) |*a| a.deinit();
        gpa.free(l_out_arenas);
    }
    var c_out_arenas: []alloc_arena.Arena = &.{};
    defer {
        for (c_out_arenas) |*a| a.deinit();
        if (c_out_arenas.len != 0) gpa.free(c_out_arenas);
    }

    {
        const LookupWorker = struct {
            key_arena: alloc_arena.Arena,
            oom: bool = false,
        };
        const lworkers = try gpa.alloc(LookupWorker, actual);
        defer {
            for (lworkers) |*w| w.key_arena.deinit();
            gpa.free(lworkers);
        }
        for (lworkers) |*w| w.* = .{ .key_arena = .init(la) };

        const LookupCtx = struct {
            out_arenas: []alloc_arena.Arena,
            source: *const low.Module,
            syms: []const low.SymbolId,
            slots: []Slot,
            workers: []LookupWorker,
            cache: *const cache_mod.Cache,
            format: Format,
            recipe_salt: u64,
            frame_pointers: bool,
            async_unwind: bool,
            pre_route: cache_mod.PreRouteContext,
            recipe_for_with: *const fn (u8, *const low.Function, bool, bool, bool, u64) cache_mod.Recipe,

            pub fn work(self: @This(), worker_id: usize, idx: usize) void {
                const w = &self.workers[worker_id];
                if (w.oom) return;
                const sym_id = self.syms[idx];
                const slot = &self.slots[idx];
                const f = self.source.body(sym_id).?;
                const recipe = self.recipe_for_with(@backingInt(self.format), f, self.frame_pointers, self.async_unwind, f.locs.len != 0, self.recipe_salt);
                defer _ = w.key_arena.reset(.{ .retain_with_limit = 256 << 10 });
                const ka = w.key_arena.allocator();
                const oa = self.out_arenas[worker_id].allocator();
                const input = cache_mod.CanonicalInput.buildPreRouteBorrowed(ka, self.source, sym_id, recipe, self.cache.hash_override, self.pre_route) catch {
                    w.oom = true;
                    return;
                };
                const looked = self.cache.lookupFrozen(oa, &input) catch {
                    w.oom = true;
                    return;
                };
                switch (looked) {
                    .hit_memory => |payload| {
                        const decoded = cache_mod.decodeCode(oa, payload, &input) catch {
                            w.oom = true;
                            return;
                        };
                        if (decoded) |code| {
                            slot.cache_status = .hit_memory;
                            slot.outcome = .{ .compiled = code };
                            return;
                        }
                        slot.cache_status = .miss;
                    },
                    .hit_disk_cached => |hit| {
                        const decoded = cache_mod.decodeCode(oa, hit.payload, &input) catch {
                            w.oom = true;
                            return;
                        };
                        if (decoded) |code| {
                            slot.cache_status = .hit_disk_cached;
                            slot.cache_entry_idx = hit.entry_idx;
                            slot.outcome = .{ .compiled = code };
                            return;
                        }
                        slot.cache_status = .miss;
                    },
                    .hit_disk => |payload| {
                        const decoded = cache_mod.decodeCode(oa, payload, &input) catch {
                            w.oom = true;
                            return;
                        };
                        if (decoded) |code| {
                            slot.cache_status = .hit_disk;
                            slot.outcome = .{ .compiled = code };
                            slot.input = input.cloneForCache(oa, self.cache.hash_override != null) catch {
                                w.oom = true;
                                return;
                            };
                            slot.disk_payload = payload;
                            return;
                        }
                        slot.cache_status = .miss;
                    },
                    .collision => slot.cache_status = .collision,
                    .miss => slot.cache_status = .miss,
                }
                slot.input = input.cloneForCache(oa, self.cache.hash_override != null) catch {
                    w.oom = true;
                    return;
                };
            }
        };
        parallel.run(actual, count, LookupCtx{
            .out_arenas = l_out_arenas,
            .source = source,
            .syms = syms.items,
            .slots = slots,
            .workers = lworkers,
            .cache = c,
            .format = format,
            .recipe_salt = options.recipe_salt,
            .frame_pointers = options.frame_pointers,
            .async_unwind = options.async_unwind,
            .pre_route = .{ .producer = options.producer, .summary = &summary },
            .recipe_for_with = host_ops.recipe_for_with,
        });
        for (lworkers) |w| if (w.oom) return error.OutOfMemory;
    }

    var missed_indices: std.ArrayList(usize) = .empty;
    defer missed_indices.deinit(gpa);
    var missed_defs: std.ArrayList(u32) = .empty;
    defer missed_defs.deinit(gpa);
    for (slots, 0..) |slot, idx| {
        if (slot.outcome == .none) {
            try missed_indices.append(gpa, idx);
            try missed_defs.append(gpa, defs.items[idx]);
        }
    }

    var legal_opt: ?low.Module = null;
    defer if (legal_opt) |*lm| lm.deinit();

    if (missed_indices.items.len != 0) {
        route.dseDefsWithSummary(gpa, source, missed_defs.items, options.producer, &summary, options.jobs) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return .{ .refused = .{ .name = "", .detail = @errorName(err) } },
        };
        var scratch = mcfg.Scratch.init(gpa);
        defer scratch.deinit();
        route.simplifyDefs(gpa, &scratch, source, missed_defs.items, null, options.jobs) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return .{ .refused = .{ .name = "", .detail = @errorName(err) } },
        };

        const saved_defs = try gpa.alloc(u32, count);
        defer gpa.free(saved_defs);
        for (syms.items, slots, saved_defs) |sym_id, slot, *saved| {
            saved.* = source.symbols.items[sym_id].def;
            if (slot.outcome != .none) source.symbols.items[sym_id].def = low.module.none;
        }
        defer {
            for (syms.items, saved_defs) |sym_id, saved| {
                source.symbols.items[sym_id].def = saved;
            }
        }

        legal_opt = low.Module.init(gpa) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return .{ .refused = .{ .name = "", .detail = @errorName(err) } },
        };
        const legal = &legal_opt.?;
        var clean_defs: std.ArrayList(u32) = .empty;
        defer clean_defs.deinit(gpa);
        const outcome = route.legalizeJobsTracked(gpa, host_ops.row, source, legal, &clean_defs, options.jobs) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return .{ .refused = .{ .name = "", .detail = @errorName(err) } },
        };
        switch (outcome) {
            .legalized => {},
            .refused => |r| return .{ .refused = .{ .name = "", .detail = try std.fmt.allocPrint(arena, "{t} {s} for {s}", .{ r.reason, r.name, host_ops.row.name }) } },
        }

        if (clean_defs.items.len != 0) {
            route.cleanupDefs(gpa, &scratch, host_ops.row, legal, clean_defs.items, options.jobs) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return .{ .refused = .{ .name = "", .detail = @errorName(err) } },
            };
        }

        const miss_count = missed_indices.items.len;
        const miss_order = try gpa.alloc(usize, miss_count);
        defer gpa.free(miss_order);
        for (miss_order, 0..) |*s_ord, k| s_ord.* = k;
        const MissSort = struct {
            m: *const low.Module,
            syms: []const low.SymbolId,
            missed: []const usize,
            fn less(ctx: @This(), a: usize, b: usize) bool {
                const ca = ctx.m.body(ctx.syms[ctx.missed[a]]).?.instCount();
                const cb = ctx.m.body(ctx.syms[ctx.missed[b]]).?.instCount();
                if (ca != cb) return ca > cb;
                return a < b;
            }
        };
        std.mem.sort(usize, miss_order, MissSort{ .m = legal, .syms = syms.items, .missed = missed_indices.items }, MissSort.less);

        const miss_actual = parallel.effectiveWorkers(options.jobs, miss_count);
        c_out_arenas = try gpa.alloc(alloc_arena.Arena, miss_actual);
        for (c_out_arenas) |*a| a.* = .init(la);
        const CompileWorker = struct {
            scratch_slot: parallel.PooledScratch,
            arena: alloc_arena.Arena,
            oom: bool = false,
        };
        const cworkers = try gpa.alloc(CompileWorker, miss_actual);
        defer {
            for (cworkers) |*w| {
                w.scratch_slot.release(parallel.retained_scratch_cap);
                w.arena.deinit();
            }
            gpa.free(cworkers);
        }
        for (cworkers) |*w| w.* = .{ .scratch_slot = parallel.PooledScratch.acquire(gpa, la), .arena = .init(la) };

        const CompileCtx = struct {
            out_arenas: []alloc_arena.Arena,
            legal: *const low.Module,
            syms: []const low.SymbolId,
            missed: []const usize,
            order: []const usize,
            slots: []Slot,
            workers: []CompileWorker,
            working_cap: usize,
            verify: bool,
            frame_pointers: bool,
            async_unwind: bool,
            compile_observed: *const fn (Allocator, *mcfg.Scratch, *const low.Module, low.SymbolId, *?image.Refusal, *image.Observed, image.CompileOptions) image.CompileError!?image.Code,

            pub fn work(self: @This(), worker_id: usize, pos: usize) void {
                const w = &self.workers[worker_id];
                if (w.oom) return;
                const decl_idx = self.missed[self.order[pos]];
                const sym_id = self.syms[decl_idx];
                const slot = &self.slots[decl_idx];
                const f_body = self.legal.body(sym_id).?;
                var refusal: ?image.Refusal = null;
                var observed: image.Observed = .{ .timed = false };
                const scratch_ptr = &w.scratch_slot.scratch;
                const need = @max(image.room(f_body), self.working_cap);
                if (scratch_ptr.capacity() < need) {
                    scratch_ptr.reserve(need) catch {
                        w.oom = true;
                        return;
                    };
                }
                defer scratch_ptr.resetWithin(4 << 20);
                const oa = self.out_arenas[worker_id].allocator();
                const compiled = self.compile_observed(oa, scratch_ptr, self.legal, sym_id, &refusal, &observed, .{
                    .verify = self.verify,
                    .frame_pointers = self.frame_pointers,
                    .async_unwind = self.async_unwind,
                }) catch |err| switch (err) {
                    error.OutOfMemory => {
                        w.oom = true;
                        return;
                    },
                    error.Undefined => unreachable,
                };
                if (compiled) |code| {
                    slot.outcome = .{ .compiled = code };
                    if (slot.input) |*inp| {
                        slot.encoded = cache_mod.encodeCodeWithModule(oa, self.legal, &slot.outcome.compiled, inp) catch {
                            w.oom = true;
                            return;
                        };
                    }
                } else {
                    const wa = w.arena.allocator();
                    slot.outcome = .{ .refused = switch (refusal.?) {
                        .select => |selected| .{
                            .stage = .select,
                            .detail = if (selected) |r| std.fmt.allocPrint(wa, "{s} ({t})", .{ r.name, r.reason }) catch {
                                w.oom = true;
                                return;
                            } else "refused",
                            .selected = selected,
                            .operation = if (selected) |r| r.name else null,
                        },
                        .allocate => |err| .{ .stage = .allocate, .detail = @errorName(err) },
                        .check => |kind| .{ .stage = .check, .detail = @tagName(kind) },
                        .encode => |err| .{ .stage = .encode, .detail = @errorName(err) },
                        .verify_bytes => |why| .{ .stage = .verify_bytes, .detail = std.fmt.allocPrint(wa, "{f}", .{why}) catch {
                            w.oom = true;
                            return;
                        } },
                    } };
                }
            }
        };
        {
            parallel.run(miss_actual, miss_count, CompileCtx{
                .out_arenas = c_out_arenas,
                .legal = legal,
                .syms = syms.items,
                .missed = missed_indices.items,
                .order = miss_order,
                .slots = slots,
                .workers = cworkers,
                .working_cap = @min(image.working(legal), 4 << 20),
                .verify = options.verify,
                .frame_pointers = options.frame_pointers,
                .async_unwind = options.async_unwind,
                .compile_observed = host_ops.compile_observed,
            });
        }
        for (cworkers) |w| if (w.oom) return error.OutOfMemory;
        for (legal.bodies.items) |*b| b.deinit(legal.gpa);
        legal.bodies.clearAndFree(legal.gpa);
    }

    var batch_encoded: std.AutoHashMapUnmanaged(cache_mod.Digest, std.ArrayListUnmanaged(struct { canon: []const u8, payload: []const u8 })) = .empty;
    defer {
        var it = batch_encoded.valueIterator();
        while (it.next()) |list| list.deinit(gpa);
        batch_encoded.deinit(gpa);
    }

    c.batch_mode = true;
    defer c.batch_mode = false;

    const sym_module: *const low.Module = if (legal_opt) |*lm| lm else source;
    var strings = try ArenaStrings.init(gpa, arena, sym_module);
    defer strings.deinit();
    var declined: std.ArrayList(Declined) = .empty;
    var functions: std.ArrayList(Function) = .empty;
    var defined: std.ArrayList([]const u8) = .empty;
    var frames: std.ArrayList(FrameEntry) = .empty;
    for (syms.items, slots) |sym_id, *slot| {
        const s = sym_module.symbol(sym_id);
        const name = try strings.symName(sym_id);
        switch (slot.cache_status) {
            .hit_memory => {
                c.stats.served_hits += 1;
                c.stats.memory_hits += 1;
            },
            .hit_disk_cached => {
                c.stats.served_hits += 1;
                if (c.markDiskCounted(slot.cache_entry_idx)) {
                    c.stats.disk_hits += 1;
                } else {
                    c.stats.memory_hits += 1;
                }
            },
            .hit_disk => {
                c.stats.served_hits += 1;
                c.stats.disk_hits += 1;
            },
            .collision => {
                c.stats.misses += 1;
                c.stats.collisions += 1;
            },
            .miss => c.stats.misses += 1,
            .none => {},
        }
        switch (slot.outcome) {
            .none => unreachable,
            .refused => |refusal| try declined.append(arena, .{
                .name = name,
                .detail = try std.fmt.allocPrint(arena, "{f}", .{refusal}),
                .operation = if (refusal.operation) |op_name| try arena.dupe(u8, op_name) else null,
            }),
            .compiled => |*code| {
                if (slot.cache_status == .hit_disk) {
                    if (slot.input) |*inp| if (slot.disk_payload) |p| {
                        try c.publishMemoryOnly(inp, p);
                    };
                } else if (slot.cache_status == .miss or slot.cache_status == .collision) {
                    if (slot.input) |*inp| if (slot.encoded) |encoded| {
                        var release = false;
                        if (c.retained(inp.digest, inp.canon) != null) {
                            c.stats.duplicate_batch_checks += 1;
                            release = true;
                        } else {
                            var duplicate = false;
                            if (batch_encoded.count() != 0) {
                                if (batch_encoded.get(inp.digest)) |list| {
                                    for (list.items) |prev| {
                                        if (std.mem.eql(u8, prev.canon, inp.canon)) {
                                            c.stats.duplicate_batch_checks += 1;
                                            duplicate = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            if (!duplicate) {
                                release = (try c.publishRetained(inp, encoded, false)).retained;
                                if (!release) {
                                    const gop = try batch_encoded.getOrPut(gpa, inp.digest);
                                    if (!gop.found_existing) gop.value_ptr.* = .empty;
                                    try gop.value_ptr.append(gpa, .{ .canon = inp.canon, .payload = encoded });
                                }
                            }
                        }
                        if (release) {
                            slot.input = null;
                            slot.encoded = null;
                        }
                    };
                }
                const built = functionFromCodeBySymbol(arena, sym_module, sym_id, name, code, &strings, false) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => {
                        try declined.append(arena, .{ .name = name, .detail = @errorName(err) });
                        continue;
                    },
                };
                slot.outcome = .none;
                try functions.append(arena, built);
                try frames.append(arena, .{ .name = name, .bytes = built.frame_bytes });
                if (s.linkage != .local) try defined.append(arena, name);
            },
        }
    }
    for (l_out_arenas) |*a| {
        a.deinit();
        a.* = .init(la);
    }
    for (c_out_arenas) |*a| {
        a.deinit();
        a.* = .init(la);
    }
    try c.flush(actual);
    for (options.extra_functions) |ef| {
        try functions.append(arena, ef);
        if (ef.binding != .local) try defined.append(arena, ef.name);
    }
    const module_data: Data = if (options.include_module_data)
        dataOrdered(arena, sym_module, options.sort_symbols) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return .{ .refused = .{ .name = "", .detail = try std.fmt.allocPrint(arena, "data: {t}", .{err}) } },
        }
    else
        .{ .symbols = &.{}, .fixups = &.{} };
    return .{ .pieces = .{
        .functions = functions.items,
        .module_data = module_data,
        .defined = defined.items,
        .declined = declined.items,
        .frames = frames.items,
    } };
}

pub fn ofLowDebugCached(comptime host: image.Machine, format: Format, gpa: Allocator, arena: Allocator, source: *low.Module, options: LowDebugOptions) Allocator.Error!Whole {
    const pieces = switch (try ofLowDebugPieces(host, format, gpa, arena, source, options)) {
        .pieces => |p| p,
        .refused => |r| return .{ .refused = r },
    };
    const bytes = writeToArenaWith(gpa, arena, format, host.architecture, pieces.functions, pieces.module_data, .{
        .emit_debug = options.emit_debug,
        .emit_unwind = options.emit_unwind,
        .sort_symbols = options.sort_symbols,
    }) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return .{ .refused = .{ .name = "", .detail = try std.fmt.allocPrint(arena, "write: {t}", .{err}) } },
    };
    return .{ .object = .{ .bytes = bytes, .defined = pieces.defined, .declined = pieces.declined, .frames = pieces.frames } };
}

pub fn write(gpa: Allocator, arena: Allocator, format: Format, arch: fixup.Architecture, functions: []const Function, module_data: Data) WriteError![]u8 {
    _ = arena;
    return writeInto(gpa, gpa, format, arch, functions, module_data, .{});
}

pub fn ehFrameTerminator(gpa: Allocator, arch: fixup.Architecture) elf.ObjectError![]u8 {
    const zero = [_]u8{ 0, 0, 0, 0 };
    return elf.buildRelocatableObject(gpa, .{
        .architecture = switch (arch) {
            .x86_64 => .x86_64,
            .aarch64 => .aarch64,
            .riscv64 => .riscv64,
        },
        .entry_symbol = "__zag_eh_frame_end",
        .text = &.{},
        .text_symbols = &.{.{ .name = "__zag_eh_frame_end", .offset = 0, .size = 0, .binding = .local }},
        .extra_sections = &.{.{
            .name = ".eh_frame",
            .section_type = if (arch == .x86_64) std.elf.SHT_X86_64_UNWIND else std.elf.SHT_PROGBITS,
            .flags = std.elf.SHF_ALLOC,
            .alignment = 4,
            .bytes = &zero,
        }},
    });
}

pub fn writeToArenaWith(gpa: Allocator, arena: Allocator, format: Format, arch: fixup.Architecture, functions_in: []const Function, module_data: Data, write_options: WriteOptions) WriteError![]u8 {
    return writeInto(gpa, arena, format, arch, functions_in, module_data, write_options);
}

pub fn writeWith(gpa: Allocator, arena: Allocator, format: Format, arch: fixup.Architecture, functions_in: []const Function, module_data: Data, write_options: WriteOptions) WriteError![]u8 {
    _ = arena;
    return writeInto(gpa, gpa, format, arch, functions_in, module_data, write_options);
}

fn writeInto(gpa: Allocator, out_alloc: Allocator, format: Format, arch: fixup.Architecture, functions_in: []const Function, module_data: Data, write_options: WriteOptions) WriteError![]u8 {
    var tmp_state = alloc_arena.Arena.init(gpa);
    defer tmp_state.deinit();
    const tmp = tmp_state.allocator();

    var functions: []const Function = functions_in;
    if (write_options.sort_symbols and functions_in.len > 1) {
        const sorted = try tmp.dupe(Function, functions_in);
        std.mem.sort(Function, sorted, {}, struct {
            fn less(_: void, a: Function, b: Function) bool {
                return std.mem.lessThan(u8, a.name, b.name);
            }
        }.less);
        functions = sorted;
    }
    if (module_data.named.len != 0 and format != .macho) return error.InvalidDataSymbol;
    const prefix: []const u8 = if (format == .macho) "_" else "";
    const use_fn_sections = format == .elf and
        write_options.function_sections and
        functions.len != 0;
    const pad: u8 = if (arch == .x86_64) 0xcc else 0;
    var text: std.ArrayList(u8) = .empty;
    var fixups: std.ArrayList(Fixup) = .empty;
    const names = try tmp.alloc([]const u8, functions.len);
    const starts = try tmp.alloc(u64, functions.len);
    var alignment: u32 = if (functions.len == 0) 16 else 1;
    if (use_fn_sections) {
        try fixups.ensureTotalCapacityPrecise(tmp, module_data.fixups.len);
        for (functions, names, starts) |f, *name, *start| {
            alignment = @max(alignment, f.alignment);
            name.* = f.name;
            start.* = 0;
        }
        fixups.appendSliceAssumeCapacity(module_data.fixups);
    } else {
        var total_text: usize = 0;
        var total_fixups: usize = module_data.fixups.len;
        for (functions) |f| {
            const aligned = std.mem.alignForward(usize, total_text, f.alignment);
            total_text = aligned + f.bytes.len;
            total_fixups += f.fixups.len;
        }
        try text.ensureTotalCapacityPrecise(tmp, total_text);
        try fixups.ensureTotalCapacityPrecise(tmp, total_fixups);
        for (functions, names, starts) |f, *name, *start| {
            alignment = @max(alignment, f.alignment);
            const rem = text.items.len % f.alignment;
            if (rem != 0) text.appendNTimesAssumeCapacity(pad, f.alignment - rem);
            start.* = text.items.len;
            name.* = if (prefix.len == 0) f.name else try std.mem.concat(tmp, u8, &.{ prefix, f.name });
            text.appendSliceAssumeCapacity(f.bytes);
            for (f.fixups) |x| {
                var moved = x;
                moved.offset += start.*;
                if (prefix.len != 0) moved.symbol = try std.mem.concat(tmp, u8, &.{ prefix, x.symbol });
                fixups.appendAssumeCapacity(moved);
            }
        }
        for (module_data.fixups) |x| {
            var renamed = x;
            if (prefix.len != 0) renamed.symbol = try std.mem.concat(tmp, u8, &.{ prefix, x.symbol });
            fixups.appendAssumeCapacity(renamed);
        }
    }
    const symbols: []const machine.DataSymbol = if (prefix.len == 0 and !write_options.promote_locals)
        module_data.symbols
    else blk: {
        const renamed_syms = try tmp.alloc(machine.DataSymbol, module_data.symbols.len);
        for (module_data.symbols, renamed_syms) |s, *renamed| {
            renamed.* = s;
            if (prefix.len != 0) renamed.name = try std.mem.concat(tmp, u8, &.{ prefix, s.name });
            if (write_options.promote_locals and renamed.binding == .local) renamed.binding = .global;
        }
        break :blk renamed_syms;
    };
    switch (format) {
        .elf => {
            const text_symbols: []const elf.TextSymbol = if (use_fn_sections) &.{} else blk: {
                const ts = try tmp.alloc(elf.TextSymbol, functions.len);
                for (functions, names, starts, ts) |f, name, start, *t| t.* = .{
                    .name = name,
                    .offset = start,
                    .size = f.codeSize(),
                    .binding = if (write_options.promote_locals and f.binding == .local) .global else f.binding,
                };
                break :blk ts;
            };
            const text_sections: []const elf.TextSection = if (!use_fn_sections) &.{} else blk: {
                const ts = try tmp.alloc(elf.TextSection, functions.len);
                for (functions, ts) |f, *t| t.* = .{
                    .name = f.name,
                    .bytes = f.bytes,
                    .symbol_size = f.codeSize(),
                    .alignment = f.alignment,
                    .binding = if (write_options.promote_locals and f.binding == .local) .global else f.binding,
                    .fixups = f.fixups,
                };
                break :blk ts;
            };
            var extra_buf: [6]elf.ExtraSection = undefined;
            var extra_len: usize = 0;
            var eh_frame: ?debug.RelocatableEhFrame = null;
            defer if (eh_frame) |*eh| eh.deinit(gpa);
            var dwarf_sec: ?debug.RelocatableDwarf = null;
            defer if (dwarf_sec) |*dw| dw.deinit(gpa);
            if ((write_options.emit_unwind or write_options.emit_debug) and functions.len != 0) {
                const reloc_funcs = try gpa.alloc(debug.RelocatableFunction, functions.len);
                defer gpa.free(reloc_funcs);
                for (functions, names, starts, reloc_funcs) |f, name, start, *rf| {
                    rf.* = .{
                        .name = name,
                        .debug_name = f.debug_name,
                        .unit = f.unit,
                        .text_offset = start,
                        .size = @intCast(f.codeSize()),
                        .unwind = f.unwind,
                        .files = f.files,
                        .lines = f.lines,
                        .frames = f.frames,
                    };
                }
                if (write_options.emit_unwind) {
                    eh_frame = try debug.buildRelocatableEhFrameWith(gpa, arch, reloc_funcs, use_fn_sections);
                    extra_buf[extra_len] = .{
                        .name = ".eh_frame",
                        .section_type = eh_frame.?.section_type,
                        .flags = std.elf.SHF_ALLOC,
                        .alignment = 8,
                        .bytes = eh_frame.?.bytes,
                        .relocations = eh_frame.?.relocations,
                    };
                    extra_len += 1;
                }
                if (write_options.emit_debug) {
                    const dwarf_base = extra_len;
                    const dwarf_section_relocs = write_options.dwarf_section_relocs or write_options.dwarf_bucket_quantum == 0;
                    dwarf_sec = try debug.buildRelocatableDwarfWith(gpa, reloc_funcs, .{
                        .section_relocs = dwarf_section_relocs,
                        .bucket_quantum = write_options.dwarf_bucket_quantum,
                        .abbrev_section = dwarf_base + 1,
                        .str_section = dwarf_base + 2,
                        .line_section = dwarf_base + 3,
                        .ranges_section = dwarf_base + 4,
                    });
                    extra_buf[extra_len] = .{
                        .name = ".debug_info",
                        .section_type = std.elf.SHT_PROGBITS,
                        .flags = 0,
                        .alignment = 1,
                        .bytes = dwarf_sec.?.info,
                        .relocations = dwarf_sec.?.info_relocs,
                    };
                    extra_len += 1;
                    extra_buf[extra_len] = .{
                        .name = ".debug_abbrev",
                        .section_type = std.elf.SHT_PROGBITS,
                        .flags = 0,
                        .alignment = 1,
                        .bytes = dwarf_sec.?.abbrev,
                    };
                    extra_len += 1;
                    const merge_debug_str = dwarf_section_relocs and write_options.dwarf_bucket_quantum == 0 and dwarf_sec.?.str.len != 0 and dwarf_sec.?.str[dwarf_sec.?.str.len - 1] == 0;
                    extra_buf[extra_len] = .{
                        .name = ".debug_str",
                        .section_type = std.elf.SHT_PROGBITS,
                        .flags = if (merge_debug_str) std.elf.SHF_MERGE | std.elf.SHF_STRINGS else 0,
                        .alignment = 1,
                        .entry_size = if (merge_debug_str) 1 else 0,
                        .bytes = dwarf_sec.?.str,
                    };
                    extra_len += 1;
                    extra_buf[extra_len] = .{
                        .name = ".debug_line",
                        .section_type = std.elf.SHT_PROGBITS,
                        .flags = 0,
                        .alignment = 1,
                        .bytes = dwarf_sec.?.line,
                        .relocations = dwarf_sec.?.line_relocs,
                    };
                    extra_len += 1;
                    extra_buf[extra_len] = .{
                        .name = ".debug_ranges",
                        .section_type = std.elf.SHT_PROGBITS,
                        .flags = 0,
                        .alignment = 1,
                        .bytes = dwarf_sec.?.ranges,
                        .relocations = dwarf_sec.?.ranges_relocs,
                    };
                    extra_len += 1;
                }
            }
            return elf.buildRelocatableObjectInto(gpa, out_alloc, .{
                .architecture = switch (arch) {
                    .x86_64 => .x86_64,
                    .aarch64 => .aarch64,
                    .riscv64 => .riscv64,
                },
                .entry_symbol = "",
                .text = text.items,
                .text_alignment = alignment,
                .text_symbols = text_symbols,
                .text_sections = text_sections,
                .data_symbols = symbols,
                .fixups = fixups.items,
                .extra_sections = extra_buf[0..extra_len],
                .sort_undef_symbols = write_options.sort_undef_symbols,
                .data_sections = write_options.data_sections,
            });
        },
        .macho => {
            const text_symbols = try tmp.alloc(macho.TextSymbol, functions.len);
            for (functions, names, starts, text_symbols) |f, name, start, *t| t.* = .{
                .name = name,
                .offset = start,
                .size = f.bytes.len,
                .binding = if (write_options.promote_locals and f.binding == .local) .global else f.binding,
            };
            var extra_buf: [5]macho.ExtraSection = undefined;
            var extra_len: usize = 0;
            var dwarf_sec: ?debug.RelocatableDwarf = null;
            defer if (dwarf_sec) |*dw| dw.deinit(gpa);
            if (write_options.emit_debug and functions.len != 0) {
                const reloc_funcs = try gpa.alloc(debug.RelocatableFunction, functions.len);
                defer gpa.free(reloc_funcs);
                for (functions, names, starts, reloc_funcs) |f, name, start, *rf| {
                    rf.* = .{
                        .name = name,
                        .debug_name = if (f.debug_name.len != 0) f.debug_name else f.name,
                        .unit = f.unit,
                        .text_offset = start,
                        .size = @intCast(f.bytes.len),
                        .unwind = f.unwind,
                        .files = f.files,
                        .lines = f.lines,
                        .frames = f.frames,
                    };
                }
                dwarf_sec = try debug.buildRelocatableDwarf(gpa, reloc_funcs);
                extra_buf[0] = .{
                    .name = "__debug_info",
                    .bytes = dwarf_sec.?.info,
                    .relocations = try machoExtraRelocs(tmp, dwarf_sec.?.info_relocs),
                };
                extra_buf[1] = .{
                    .name = "__debug_abbrev",
                    .bytes = dwarf_sec.?.abbrev,
                };
                extra_buf[2] = .{
                    .name = "__debug_str",
                    .bytes = dwarf_sec.?.str,
                };
                extra_buf[3] = .{
                    .name = "__debug_line",
                    .bytes = dwarf_sec.?.line,
                    .relocations = try machoExtraRelocs(tmp, dwarf_sec.?.line_relocs),
                };
                extra_buf[4] = .{
                    .name = "__debug_ranges",
                    .bytes = dwarf_sec.?.ranges,
                    .relocations = try machoExtraRelocs(tmp, dwarf_sec.?.ranges_relocs),
                };
                extra_len = 5;
            }
            var layout = try macho.Layout.init(gpa, .{
                .architecture = arch,
                .text = text.items,
                .text_alignment = alignment,
                .text_symbols = text_symbols,
                .data_symbols = symbols,
                .fixups = fixups.items,
                .extra_sections = try machoSections(tmp, module_data.named, extra_buf[0..extra_len], write_options.promote_locals),
                .subsections_via_symbols = write_options.function_sections and arch == .aarch64,
            });
            defer layout.deinit(gpa);
            const output = try out_alloc.alloc(u8, layout.requiredBytes());
            switch (layout.write(output)) {
                .written => {},
                .short_buffer => unreachable,
            }
            return output;
        },
        .coff => {
            const text_symbols = try tmp.alloc(coff.TextSymbol, functions.len);
            for (functions, names, starts, text_symbols) |f, name, start, *t| t.* = .{
                .name = name,
                .offset = start,
                .size = f.bytes.len,
                .binding = f.binding,
                .unwind = f.unwind,
            };
            return coff.buildRelocatableObjectInto(gpa, out_alloc, .{
                .architecture = arch,
                .text = text.items,
                .text_alignment = alignment,
                .text_symbols = text_symbols,
                .data_symbols = symbols,
                .fixups = fixups.items,
            });
        },
    }
}
