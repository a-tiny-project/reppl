const std = @import("std");
const root = @import("../../root.zig");
const elf = @import("root.zig");
const image_relocation = @import("tldr_image").relocation;

const Allocator = std.mem.Allocator;
const model = root.model;
const format = elf.format;
const layout = elf.layout;
const parser = elf.parser;
const section_state = elf.section_state;
const shared_module = elf.shared;
const StringTable = elf.string.Table;

const GlobalSymbol = layout.GlobalSymbol;
const GotLayout = layout.GotLayout;
const ObjectFile = parser.ObjectFile;
const ObjectLayout = layout.ObjectLayout;
const OutputSection = layout.OutputSection;
const Rela = format.Rela;
const SharedLibrary = shared_module.SharedLibrary;
const SymbolAddressCache = elf.addressing.Cache;
const SymbolRecord = format.SymbolRecord;
const SymbolRef = layout.SymbolRef;
const alignForwardU64 = format.alignForwardU64;
const copyInto = format.copyInto;
const elfSymbolInfo = format.elfSymbolInfo;
const writeU16 = format.writeU16;
const writeU32 = format.writeU32;
const writeU64 = format.writeU64;

const df_bind_now: u64 = 0x00000008;
const df_1_now: u64 = 0x00000001;
const df_1_pie: u64 = 0x08000000;
const stt_common: u8 = 5;
const stv_internal: u8 = 1;
const stv_hidden: u8 = 2;

pub const SharedHit = struct {
    lib_index: usize,
    sym_index: usize,
};

pub const NeededVersion = struct {
    name: []const u8,
    name_str_offset: u32 = 0,
    hash: u32 = 0,
    ver_index: u16 = 0,
};

pub const NeededLib = struct {
    lib_index: usize,
    soname: []const u8,
    soname_str_offset: u32 = 0,
    versions: std.ArrayListUnmanaged(NeededVersion) = .empty,

    pub fn deinit(self: *NeededLib, allocator: Allocator) void {
        self.versions.deinit(allocator);
    }
};

pub const DynamicImport = struct {
    name: []const u8,
    info: u8,
    size: u64,
    lib_index: usize,
    needed_index: usize = 0,
    version: ?[]const u8 = null,
    ver_index: u16 = 1,
    dynsym_index: u32 = 0,
    name_str_offset: u32 = 0,
    plt_index: ?u32 = null,
    copy_bss_offset: ?u64 = null,
    needs_plt: bool = false,
    needs_canonical_plt: bool = false,
    needs_got: bool = false,
    needs_tls_got: bool = false,
    needs_copy: bool = false,

    pub fn isObject(self: DynamicImport) bool {
        const k = self.info & 0xf;
        return k == std.elf.STT_OBJECT or k == stt_common;
    }

    pub fn isTls(self: DynamicImport) bool {
        return (self.info & 0xf) == std.elf.STT_TLS;
    }
};

pub const ExportSource = union(enum) {
    defined: SymbolRef,
    copy_import: usize,
};

pub const DynamicExport = struct {
    name: []const u8,
    source: ExportSource,
    gnu_hash: u32,
    dynsym_index: u32 = 0,
    name_str_offset: u32 = 0,
};

pub const DynamicRelaKind = enum {
    relative,
    glob_dat,
    tls_tprel,
    copy,
    abs64_sym,
};

pub const DynamicRelaPlace = union(enum) {
    got_offset: u64,
    section_offset: struct {
        object_index: usize,
        section_index: usize,
        offset: u64,
    },
    bss_copy: u64,
};

pub const DynamicRelaTarget = union(enum) {
    none,
    symbol_ref: struct {
        object_index: usize,
        symbol_index: usize,
        addend: i64,
        relocation: Rela,
    },
    got_symbol: SymbolRef,
};

pub const DynamicRela = struct {
    kind: DynamicRelaKind,
    place: DynamicRelaPlace,
    dynsym_index: u32 = 0,
    addend: i64 = 0,
    target: DynamicRelaTarget = .none,
};

pub const DynamicState = struct {
    enabled: bool = false,
    machine: std.elf.EM = .X86_64,
    pie: bool = false,
    is_shared: bool = false,
    interp_path: ?[]const u8 = null,
    rpath_string: []const u8 = "",
    rpath_str_offset: u32 = 0,
    soname: ?[]const u8 = null,
    soname_str_offset: u32 = 0,
    shared_index: std.StringHashMapUnmanaged(SharedHit) = .{},
    imports: std.ArrayListUnmanaged(DynamicImport) = .empty,
    import_by_name: std.StringHashMapUnmanaged(usize) = .{},
    needed_libs: std.ArrayListUnmanaged(NeededLib) = .empty,
    exports: std.ArrayListUnmanaged(DynamicExport) = .empty,
    plt_entries: std.ArrayListUnmanaged(usize) = .empty,
    rela_dyn: std.ArrayListUnmanaged(DynamicRela) = .empty,
    dynstr: StringTable = .{},
    dynstr_initialized: bool = false,
    dynsym_count: u32 = 0,
    symoffset: u32 = 1,
    gnu_hash_nbuckets: u32 = 1,
    gnu_hash_bloom_size: u32 = 1,
    gnu_hash_bloom_shift: u32 = 6,
    verneed_count: u32 = 0,
    verneed_bytes_len: u64 = 0,
    has_versions: bool = false,
    dynamic_entry_count: usize = 0,
    relative_count: usize = 0,

    pub fn deinit(self: *DynamicState, allocator: Allocator) void {
        self.shared_index.deinit(allocator);
        self.imports.deinit(allocator);
        self.import_by_name.deinit(allocator);
        for (self.needed_libs.items) |*lib| lib.deinit(allocator);
        self.needed_libs.deinit(allocator);
        self.exports.deinit(allocator);
        self.plt_entries.deinit(allocator);
        self.rela_dyn.deinit(allocator);
        if (self.dynstr_initialized) self.dynstr.deinit(allocator);
        if (self.rpath_string.len != 0) allocator.free(self.rpath_string);
        self.* = .{};
    }

    pub fn lookupImportIndex(self: *const DynamicState, name: []const u8) ?usize {
        if (!self.enabled) return null;
        return self.import_by_name.get(name);
    }

    pub fn lookupImport(self: *const DynamicState, name: []const u8) ?DynamicImport {
        const index = self.lookupImportIndex(name) orelse return null;
        return self.imports.items[index];
    }

    pub fn lookupSharedHit(self: *const DynamicState, name: []const u8) ?SharedHit {
        return self.shared_index.get(name);
    }

    pub fn pltHeaderSize(self: *const DynamicState) u64 {
        return if (self.machine == .AARCH64) 32 else 16;
    }

    pub fn pltEntryAddress(self: *const DynamicState, output_sections: []const OutputSection, plt_index: u32) u64 {
        const plt = layout.fixedSectionConst(output_sections, .plt);
        return plt.address + self.pltHeaderSize() + @as(u64, plt_index) * 16;
    }

    pub fn isDynamicTlsImport(
        self: *const DynamicState,
        objects: []const ObjectFile,
        globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
        object_index: usize,
        symbol_index: usize,
    ) bool {
        if (!self.enabled) return false;
        if (object_index >= objects.len) return false;
        const object = objects[object_index];
        if (symbol_index >= object.symbols.len) return false;
        const sym = object.symbols[symbol_index];
        if (!sym.isUndefined()) return false;
        if (globals.contains(sym.name)) return false;
        const imp = self.lookupImport(sym.name) orelse return false;
        return imp.needs_tls_got;
    }

    pub fn isImportedNonCopySymbol(
        self: *const DynamicState,
        objects: []const ObjectFile,
        globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
        object_index: usize,
        symbol_index: usize,
    ) bool {
        if (!self.enabled) return false;
        if (object_index >= objects.len) return false;
        const object = objects[object_index];
        if (symbol_index >= object.symbols.len) return false;
        const sym = object.symbols[symbol_index];
        if (!sym.isUndefined()) return false;
        if (globals.contains(sym.name)) return false;
        const imp = self.lookupImport(sym.name) orelse return false;
        return !imp.needs_copy;
    }

    pub fn canRelaxGot(
        self: *const DynamicState,
        objects: []const ObjectFile,
        globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
        object_index: usize,
        symbol_index: usize,
        rewrite: elf.relocation.relax.GotRewrite,
    ) bool {
        if (!self.enabled) return true;
        if (self.pie and rewrite == .immediate) return false;
        if (object_index >= objects.len) return false;
        const object = objects[object_index];
        if (symbol_index >= object.symbols.len) return false;
        const sym = object.symbols[symbol_index];
        if (!sym.isUndefined()) return true;
        if (globals.contains(sym.name)) return true;
        if (self.lookupImport(sym.name)) |imp| {
            return imp.needs_copy;
        }
        if (elf.addressing.boundaryForSymbol(sym.name) != null) return true;
        if (self.pie and sym.isOptionalUndefined()) return false;
        return true;
    }
};

pub fn defaultDynamicLinker(arch: model.Architecture) []const u8 {
    return switch (arch) {
        .aarch64 => "/lib/ld-linux-aarch64.so.1",
        else => "/lib64/ld-linux-x86-64.so.2",
    };
}

pub fn initSharedIndex(
    allocator: Allocator,
    shared_libraries: []const SharedLibrary,
    state: *DynamicState,
) model.Error!void {
    for (shared_libraries, 0..) |lib, lib_index| {
        for (lib.symbols, 0..) |sym, sym_index| {
            const gop = try state.shared_index.getOrPut(allocator, sym.name);
            if (!gop.found_existing) {
                gop.value_ptr.* = .{ .lib_index = lib_index, .sym_index = sym_index };
                continue;
            }
            const prev = gop.value_ptr.*;
            if (prev.lib_index == lib_index) {
                const prev_sym = shared_libraries[prev.lib_index].symbols[prev.sym_index];
                if (prev_sym.binding() == std.elf.STB_WEAK and sym.binding() != std.elf.STB_WEAK) {
                    gop.value_ptr.* = .{ .lib_index = lib_index, .sym_index = sym_index };
                }
            }
        }
    }
}

pub fn collect(
    allocator: Allocator,
    objects: []const ObjectFile,
    shared_libraries: []const SharedLibrary,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    global_symbol_refs: []const SymbolRef,
    options: model.LinkOptions,
    state: *DynamicState,
) model.Error!void {
    const has_shared = shared_libraries.len != 0;
    const is_dynamic = options.requiresDynamicLinking() or has_shared;
    if (!is_dynamic) return;

    state.enabled = true;
    state.machine = if (options.target.architecture == .aarch64) .AARCH64 else .X86_64;
    state.is_shared = options.output_kind == .shared_library;
    state.pie = options.pie or state.is_shared;
    state.interp_path = if (state.is_shared) null else options.dynamic_linker orelse if (has_shared) defaultDynamicLinker(options.target.architecture) else null;
    state.soname = options.soname;
    if (options.rpaths.len != 0) {
        state.rpath_string = try std.mem.join(allocator, ":", options.rpaths);
    }
    state.dynstr = try StringTable.init(allocator);
    state.dynstr_initialized = true;

    try initSharedIndex(allocator, shared_libraries, state);

    for (objects, 0..) |object, object_index| {
        if (object.relocation_count == 0) continue;
        for (object.sections, 0..) |section, section_index| {
            if (!elf.relocation.sectionRelocationsAffectOutput(object, section_index)) continue;
            if (section_state.sectionDiscarded(object, section_index)) continue;
            if (section_state.foldedSection(object, section_index) != null) continue;
            const is_alloc = format.sectionIsAllocated(section);
            const is_writable = (section.flags & std.elf.SHF_WRITE) != 0;
            const relocations = object.relocationsForSection(section_index);
            for (relocations, 0..) |entry, relocation_index| {
                if (elf.relocation.isNone(entry)) continue;
                if (elf.relocation.isRelaxedTlsRuntimeResolver(object, relocations, relocation_index)) continue;
                const sym_idx: usize = @intCast(entry.symbolIndex());
                if (sym_idx >= object.symbols.len) continue;
                const sym = object.symbols[sym_idx];
                const rel_type = entry.relocationType();

                if (sym.isUndefined() and !globals.contains(sym.name)) {
                    if (state.shared_index.get(sym.name)) |hit| {
                        const imp_idx = try ensureImport(allocator, state, shared_libraries, hit);
                        const imp = &state.imports.items[imp_idx];
                        try classifyImportRelocation(allocator, state, imp_idx, imp, object, object_index, section_index, is_alloc, is_writable, entry, rel_type);
                    } else if (state.is_shared and sym.name.len != 0 and !sym.isOptionalUndefined() and elf.addressing.boundaryForSymbol(sym.name) == null) {
                        const imp_idx = try ensureUndefinedSharedImport(allocator, state, sym);
                        const imp = &state.imports.items[imp_idx];
                        try classifyImportRelocation(allocator, state, imp_idx, imp, object, object_index, section_index, is_alloc, is_writable, entry, rel_type);
                    }
                    continue;
                }

                if (state.pie and is_alloc and isAbsolute64Relocation(object.machine, rel_type)) {
                    if (isResolvedAbsoluteOrNull(objects, globals, object_index, sym_idx)) continue;
                    try state.rela_dyn.append(allocator, .{
                        .kind = .relative,
                        .place = .{ .section_offset = .{
                            .object_index = object_index,
                            .section_index = section_index,
                            .offset = entry.offset,
                        } },
                        .target = .{ .symbol_ref = .{
                            .object_index = object_index,
                            .symbol_index = sym_idx,
                            .addend = entry.addend,
                            .relocation = entry,
                        } },
                    });
                }
            }
        }
    }

    var lib_to_needed: std.AutoHashMapUnmanaged(usize, usize) = .{};
    defer lib_to_needed.deinit(allocator);

    for (shared_libraries, 0..) |lib, lib_index| {
        var used = false;
        for (state.imports.items) |imp| {
            if (imp.lib_index == lib_index) {
                used = true;
                break;
            }
        }
        if (!used) continue;
        const needed_index = state.needed_libs.items.len;
        try state.needed_libs.append(allocator, .{
            .lib_index = lib_index,
            .soname = lib.soname,
        });
        try lib_to_needed.put(allocator, lib_index, needed_index);
    }

    var next_ver_index: u16 = 2;
    for (state.imports.items) |*imp| {
        const needed_index = lib_to_needed.get(imp.lib_index) orelse continue;
        imp.needed_index = needed_index;
        if (imp.needs_copy) {
            imp.ver_index = 1;
            continue;
        }
        if (imp.version) |ver_name| {
            const needed = &state.needed_libs.items[needed_index];
            var found: ?u16 = null;
            for (needed.versions.items) |existing| {
                if (std.mem.eql(u8, existing.name, ver_name)) {
                    found = existing.ver_index;
                    break;
                }
            }
            if (found) |ver_idx| {
                imp.ver_index = ver_idx;
            } else {
                const ver_idx = next_ver_index;
                next_ver_index += 1;
                try needed.versions.append(allocator, .{
                    .name = ver_name,
                    .hash = elfHash(ver_name),
                    .ver_index = ver_idx,
                });
                imp.ver_index = ver_idx;
                state.has_versions = true;
            }
        } else {
            imp.ver_index = 1;
        }
    }

    for (state.imports.items, 0..) |*imp, imp_idx| {
        if (imp.needs_copy) {
            try state.exports.append(allocator, .{
                .name = imp.name,
                .source = .{ .copy_import = imp_idx },
                .gnu_hash = gnuHash(imp.name),
            });
        }
    }

    for (global_symbol_refs) |ref| {
        const object = objects[ref.object_index];
        const sym = object.symbols[ref.symbol_index];
        if (section_state.symbolSectionDiscarded(object, sym)) continue;
        if (sym.name.len == 0) continue;
        const vis = sym.other & 0x3;
        if (vis == stv_hidden or vis == stv_internal) continue;
        const should_export = options.export_dynamic or state.shared_index.contains(sym.name);
        if (!should_export) continue;
        if (state.import_by_name.contains(sym.name)) continue;
        try state.exports.append(allocator, .{
            .name = sym.name,
            .source = .{ .defined = ref },
            .gnu_hash = gnuHash(sym.name),
        });
    }

    var undefined_import_count: u32 = 0;
    for (state.imports.items) |*imp| {
        if (imp.needs_copy) continue;
        undefined_import_count += 1;
        imp.dynsym_index = undefined_import_count;
        imp.name_str_offset = try state.dynstr.add(allocator, imp.name);
        if (imp.needs_plt) {
            const plt_idx: u32 = @intCast(state.plt_entries.items.len);
            imp.plt_index = plt_idx;
            try state.plt_entries.append(allocator, state.import_by_name.get(imp.name).?);
        }
    }

    state.symoffset = 1 + undefined_import_count;
    const export_count = state.exports.items.len;
    state.gnu_hash_nbuckets = if (export_count == 0) 1 else @intCast(@max(1, export_count));
    state.gnu_hash_bloom_size = if (export_count <= 4)
        1
    else
        @intCast(std.math.ceilPowerOfTwo(usize, @max(1, export_count / 4)) catch 1);

    if (export_count > 1) {
        const SortCtx = struct {
            nbuckets: u32,
            pub fn lessThan(ctx: @This(), a: DynamicExport, b: DynamicExport) bool {
                const ba = a.gnu_hash % ctx.nbuckets;
                const bb = b.gnu_hash % ctx.nbuckets;
                if (ba != bb) return ba < bb;
                return std.mem.order(u8, a.name, b.name) == .lt;
            }
        };
        std.mem.sort(DynamicExport, state.exports.items, SortCtx{ .nbuckets = state.gnu_hash_nbuckets }, SortCtx.lessThan);
    }

    for (state.exports.items, 0..) |*exp, idx| {
        exp.dynsym_index = state.symoffset + @as(u32, @intCast(idx));
        exp.name_str_offset = try state.dynstr.add(allocator, exp.name);
        switch (exp.source) {
            .copy_import => |imp_idx| {
                state.imports.items[imp_idx].dynsym_index = exp.dynsym_index;
                state.imports.items[imp_idx].name_str_offset = exp.name_str_offset;
            },
            .defined => {},
        }
    }
    state.dynsym_count = state.symoffset + @as(u32, @intCast(export_count));

    for (state.rela_dyn.items) |*rela| {
        if (rela.kind == .abs64_sym) {
            const imp_idx = rela.dynsym_index;
            rela.dynsym_index = state.imports.items[imp_idx].dynsym_index;
        }
    }

    for (state.needed_libs.items) |*lib| {
        lib.soname_str_offset = try state.dynstr.add(allocator, lib.soname);
        for (lib.versions.items) |*ver| {
            ver.name_str_offset = try state.dynstr.add(allocator, ver.name);
        }
    }
    if (state.rpath_string.len != 0) {
        state.rpath_str_offset = try state.dynstr.add(allocator, state.rpath_string);
    }
    if (state.soname) |soname| {
        state.soname_str_offset = try state.dynstr.add(allocator, soname);
    }
}

pub fn reserveSections(
    allocator: Allocator,
    objects: []const ObjectFile,
    output_sections: []OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    got_layout: GotLayout,
    state: *DynamicState,
) model.Error!void {
    if (!state.enabled) return;

    var bss = layout.fixedSection(output_sections, .bss);
    for (state.imports.items) |*imp| {
        if (!imp.needs_copy) continue;
        const copy_align: u64 = 16;
        const aligned = alignForwardU64(bss.memory_size, copy_align);
        const copy_size = @max(imp.size, 8);
        imp.copy_bss_offset = aligned;
        bss.memory_size = aligned + copy_size;
        bss.alignment = @max(bss.alignment, copy_align);
        try state.rela_dyn.append(allocator, .{
            .kind = .copy,
            .place = .{ .bss_copy = aligned },
            .dynsym_index = imp.dynsym_index,
        });
    }

    for (got_layout.entries) |entry| {
        if (entry.import_index) |imp_idx| {
            const imp = state.imports.items[imp_idx];
            if (imp.needs_copy) {
                if (state.pie) {
                    try state.rela_dyn.append(allocator, .{
                        .kind = .relative,
                        .place = .{ .got_offset = entry.offset },
                        .target = .{ .got_symbol = entry.ref },
                    });
                }
            } else if (entry.tls) {
                try state.rela_dyn.append(allocator, .{
                    .kind = .tls_tprel,
                    .place = .{ .got_offset = entry.offset },
                    .dynsym_index = imp.dynsym_index,
                });
            } else {
                try state.rela_dyn.append(allocator, .{
                    .kind = .glob_dat,
                    .place = .{ .got_offset = entry.offset },
                    .dynsym_index = imp.dynsym_index,
                });
            }
            continue;
        }
        if (state.pie) {
            if (isResolvedAbsoluteOrNull(objects, globals, entry.ref.object_index, entry.ref.symbol_index)) continue;
            try state.rela_dyn.append(allocator, .{
                .kind = .relative,
                .place = .{ .got_offset = entry.offset },
                .target = .{ .got_symbol = entry.ref },
            });
        }
    }

    var relative_count: usize = 0;
    if (state.rela_dyn.items.len > 1) {
        const RelaSort = struct {
            pub fn lessThan(_: @This(), a: DynamicRela, b: DynamicRela) bool {
                const ar: u8 = if (a.kind == .relative) 0 else 1;
                const br: u8 = if (b.kind == .relative) 0 else 1;
                return ar < br;
            }
        };
        std.mem.sort(DynamicRela, state.rela_dyn.items, RelaSort{}, RelaSort.lessThan);
    }
    for (state.rela_dyn.items) |rela| {
        if (rela.kind == .relative) relative_count += 1 else break;
    }
    state.relative_count = relative_count;

    if (state.interp_path) |interp_path| {
        var interp = layout.fixedSection(output_sections, .interp);
        interp.file_size = interp_path.len + 1;
        interp.memory_size = interp.file_size;
        interp.alignment = 1;
    }

    const gnu_hash_size: u64 = 16 + @as(u64, state.gnu_hash_bloom_size) * 8 +
        @as(u64, state.gnu_hash_nbuckets) * 4 + @as(u64, @intCast(state.exports.items.len)) * 4;
    var gnu_hash_sec = layout.fixedSection(output_sections, .gnu_hash);
    gnu_hash_sec.file_size = gnu_hash_size;
    gnu_hash_sec.memory_size = gnu_hash_size;
    gnu_hash_sec.alignment = 8;

    var dynsym = layout.fixedSection(output_sections, .dynsym);
    dynsym.file_size = @as(u64, state.dynsym_count) * format.sym_size;
    dynsym.memory_size = dynsym.file_size;
    dynsym.alignment = 8;

    var dynstr = layout.fixedSection(output_sections, .dynstr);
    dynstr.file_size = state.dynstr.bytes().len;
    dynstr.memory_size = dynstr.file_size;
    dynstr.alignment = 1;

    if (state.has_versions) {
        var gnu_ver = layout.fixedSection(output_sections, .gnu_version);
        gnu_ver.file_size = @as(u64, state.dynsym_count) * 2;
        gnu_ver.memory_size = gnu_ver.file_size;
        gnu_ver.alignment = 2;

        var verneed_count: u32 = 0;
        var verneed_bytes: u64 = 0;
        for (state.needed_libs.items) |lib| {
            if (lib.versions.items.len == 0) continue;
            verneed_count += 1;
            verneed_bytes += 16 + @as(u64, @intCast(lib.versions.items.len)) * 16;
        }
        state.verneed_count = verneed_count;
        state.verneed_bytes_len = verneed_bytes;

        var gnu_ver_r = layout.fixedSection(output_sections, .gnu_version_r);
        gnu_ver_r.file_size = verneed_bytes;
        gnu_ver_r.memory_size = verneed_bytes;
        gnu_ver_r.alignment = 8;
    }

    if (state.rela_dyn.items.len != 0) {
        var rela_dyn = layout.fixedSection(output_sections, .rela_dyn);
        rela_dyn.file_size = @as(u64, @intCast(state.rela_dyn.items.len)) * format.rela_size;
        rela_dyn.memory_size = rela_dyn.file_size;
        rela_dyn.alignment = 8;
    }

    if (state.plt_entries.items.len != 0) {
        const plt_count: u64 = @intCast(state.plt_entries.items.len);
        var rela_plt = layout.fixedSection(output_sections, .rela_plt);
        rela_plt.file_size = plt_count * format.rela_size;
        rela_plt.memory_size = rela_plt.file_size;
        rela_plt.alignment = 8;

        var plt = layout.fixedSection(output_sections, .plt);
        plt.file_size = state.pltHeaderSize() + plt_count * 16;
        plt.memory_size = plt.file_size;
        plt.alignment = 16;

        var got_plt = layout.fixedSection(output_sections, .got_plt);
        got_plt.file_size = (3 + plt_count) * 8;
        got_plt.memory_size = got_plt.file_size;
        got_plt.alignment = 8;
    }

    state.dynamic_entry_count = countDynamicEntries(output_sections, state);
    var dyn_sec = layout.fixedSection(output_sections, .dynamic);
    dyn_sec.file_size = @as(u64, @intCast(state.dynamic_entry_count)) * 16;
    dyn_sec.memory_size = dyn_sec.file_size;
    dyn_sec.alignment = 8;
}

pub fn finalizeSymbolCache(
    objects: []const ObjectFile,
    output_sections: []const OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    symbol_addresses: *SymbolAddressCache,
    state: *const DynamicState,
) model.Error!void {
    if (!state.enabled) return;
    const bss = layout.fixedSectionConst(output_sections, .bss);
    for (objects, 0..) |object, object_index| {
        for (object.symbols, 0..) |sym, symbol_index| {
            if (!sym.isUndefined()) continue;
            if (sym.name.len == 0) continue;
            if (globals.contains(sym.name)) continue;
            const imp = state.lookupImport(sym.name) orelse continue;
            const resolved: u64 = if (imp.copy_bss_offset) |bss_off|
                bss.address + bss_off
            else if (imp.plt_index) |plt_idx|
                state.pltEntryAddress(output_sections, plt_idx)
            else
                0;
            _ = try elf.addressing.store(.serial, symbol_addresses.slot(object_index, symbol_index), resolved);
        }
    }
}

pub fn writeSections(
    scratch: Allocator,
    image: []u8,
    objects: []const ObjectFile,
    layouts: []const ObjectLayout,
    output_sections: []const OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    symbol_addresses: *SymbolAddressCache,
    state: *const DynamicState,
) model.Error!void {
    if (!state.enabled) return;

    if (state.interp_path) |interp_path| {
        const interp = layout.fixedSectionConst(output_sections, .interp);
        const off: usize = @intCast(interp.file_offset);
        copyInto(image, off, interp_path);
        image[off + interp_path.len] = 0;
    }

    const dynstr = layout.fixedSectionConst(output_sections, .dynstr);
    copyInto(image, @intCast(dynstr.file_offset), state.dynstr.bytes());

    try writeDynsym(image, objects, layouts, output_sections, globals, symbol_addresses, state);
    try writeGnuHash(scratch, image, output_sections, state);
    if (state.has_versions) {
        writeVersions(image, output_sections, state);
    }
    try writePltAndGotPlt(image, output_sections, state);
    try writeRelaDyn(image, objects, layouts, output_sections, globals, symbol_addresses, state);
    writeDynamicTable(image, output_sections, state);
}

fn writeDynsym(
    image: []u8,
    objects: []const ObjectFile,
    layouts: []const ObjectLayout,
    output_sections: []const OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    symbol_addresses: *SymbolAddressCache,
    state: *const DynamicState,
) model.Error!void {
    const dynsym = layout.fixedSectionConst(output_sections, .dynsym);
    const bss = layout.fixedSectionConst(output_sections, .bss);
    const table = image[@intCast(dynsym.file_offset)..];

    (SymbolRecord{}).write(table, 0);

    for (state.imports.items) |imp| {
        if (imp.needs_copy) continue;
        const val: u64 = if (!state.pie and imp.needs_canonical_plt and imp.plt_index != null)
            state.pltEntryAddress(output_sections, imp.plt_index.?)
        else
            0;
        const rec = SymbolRecord{
            .name_offset = imp.name_str_offset,
            .info = elfSymbolInfo(std.elf.STB_GLOBAL, imp.info & 0xf),
            .other = 0,
            .section_index = std.elf.SHN_UNDEF,
            .value = val,
            .size = 0,
        };
        rec.write(table, @as(usize, imp.dynsym_index) * format.sym_size);
    }

    for (state.exports.items) |exp| {
        const rec: SymbolRecord = switch (exp.source) {
            .copy_import => |imp_idx| blk: {
                const imp = state.imports.items[imp_idx];
                break :blk .{
                    .name_offset = exp.name_str_offset,
                    .info = elfSymbolInfo(std.elf.STB_GLOBAL, imp.info & 0xf),
                    .other = 0,
                    .section_index = bss.section_index,
                    .value = bss.address + imp.copy_bss_offset.?,
                    .size = imp.size,
                };
            },
            .defined => |ref| blk: {
                const object = objects[ref.object_index];
                const sym = object.symbols[ref.symbol_index];
                if (sym.isAbsolute()) {
                    break :blk .{
                        .name_offset = exp.name_str_offset,
                        .info = sym.info,
                        .other = sym.other,
                        .section_index = std.elf.SHN_ABS,
                        .value = sym.value,
                        .size = sym.size,
                    };
                }
                if (elf.addressing.symbolIsTls(object, sym)) {
                    const value = try elf.addressing.tlsOffset(objects, layouts, output_sections, globals, symbol_addresses, ref.object_index, ref.symbol_index);
                    const contrib = try elf.addressing.contribution(objects, layouts, ref.object_index, ref.symbol_index);
                    const out_sec = output_sections[contrib.outputIndex()];
                    break :blk .{
                        .name_offset = exp.name_str_offset,
                        .info = sym.info,
                        .other = sym.other,
                        .section_index = out_sec.section_index,
                        .value = value,
                        .size = sym.size,
                    };
                }
                const value = try elf.addressing.symbolAddress(.serial, objects, layouts, output_sections, globals, symbol_addresses, ref.object_index, ref.symbol_index);
                const contrib = try elf.addressing.contribution(objects, layouts, ref.object_index, ref.symbol_index);
                const out_sec = output_sections[contrib.outputIndex()];
                break :blk .{
                    .name_offset = exp.name_str_offset,
                    .info = sym.info,
                    .other = sym.other,
                    .section_index = out_sec.section_index,
                    .value = value,
                    .size = sym.size,
                };
            },
        };
        rec.write(table, @as(usize, exp.dynsym_index) * format.sym_size);
    }
}

fn writeGnuHash(
    scratch: Allocator,
    image: []u8,
    output_sections: []const OutputSection,
    state: *const DynamicState,
) model.Error!void {
    const sec = layout.fixedSectionConst(output_sections, .gnu_hash);
    const base: usize = @intCast(sec.file_offset);

    writeU32(image, base + 0, state.gnu_hash_nbuckets);
    writeU32(image, base + 4, state.symoffset);
    writeU32(image, base + 8, state.gnu_hash_bloom_size);
    writeU32(image, base + 12, state.gnu_hash_bloom_shift);

    const bloom_offset = base + 16;
    const buckets_offset = bloom_offset + @as(usize, state.gnu_hash_bloom_size) * 8;
    const chains_offset = buckets_offset + @as(usize, state.gnu_hash_nbuckets) * 4;

    if (state.exports.items.len == 0) {
        writeU64(image, bloom_offset, 0);
        writeU32(image, buckets_offset, 0);
        return;
    }

    const bloom = try scratch.alloc(u64, state.gnu_hash_bloom_size);
    defer scratch.free(bloom);
    @memset(bloom, 0);

    const buckets = try scratch.alloc(u32, state.gnu_hash_nbuckets);
    defer scratch.free(buckets);
    @memset(buckets, 0);

    const bloom_mask: u32 = state.gnu_hash_bloom_size - 1;
    for (state.exports.items, 0..) |exp, idx| {
        const h = exp.gnu_hash;
        const word_idx = (h / 64) & bloom_mask;
        const bit1: u6 = @truncate(h);
        const bit2: u6 = @truncate(h >> @intCast(state.gnu_hash_bloom_shift));
        bloom[word_idx] |= (@as(u64, 1) << bit1) | (@as(u64, 1) << bit2);

        const bucket = h % state.gnu_hash_nbuckets;
        if (buckets[bucket] == 0) {
            buckets[bucket] = exp.dynsym_index;
        }
        const is_last = (idx + 1 == state.exports.items.len) or
            ((state.exports.items[idx + 1].gnu_hash % state.gnu_hash_nbuckets) != bucket);
        const chain_val = (h & ~@as(u32, 1)) | @as(u32, @intFromBool(is_last));
        writeU32(image, chains_offset + idx * 4, chain_val);
    }

    for (bloom, 0..) |word, idx| {
        writeU64(image, bloom_offset + idx * 8, word);
    }
    for (buckets, 0..) |head, idx| {
        writeU32(image, buckets_offset + idx * 4, head);
    }
}

fn writeVersions(
    image: []u8,
    output_sections: []const OutputSection,
    state: *const DynamicState,
) void {
    const versym_sec = layout.fixedSectionConst(output_sections, .gnu_version);
    const versym_base: usize = @intCast(versym_sec.file_offset);
    writeU16(image, versym_base, 0);
    for (state.imports.items) |imp| {
        if (imp.needs_copy) continue;
        writeU16(image, versym_base + @as(usize, imp.dynsym_index) * 2, imp.ver_index);
    }
    for (state.exports.items) |exp| {
        writeU16(image, versym_base + @as(usize, exp.dynsym_index) * 2, 1);
    }

    const verneed_sec = layout.fixedSectionConst(output_sections, .gnu_version_r);
    var offset: usize = @intCast(verneed_sec.file_offset);
    var remaining_libs = state.verneed_count;
    for (state.needed_libs.items) |lib| {
        if (lib.versions.items.len == 0) continue;
        remaining_libs -= 1;
        const block_size: u32 = 16 + @as(u32, @intCast(lib.versions.items.len)) * 16;
        writeU16(image, offset + 0, 1);
        writeU16(image, offset + 2, @intCast(lib.versions.items.len));
        writeU32(image, offset + 4, lib.soname_str_offset);
        writeU32(image, offset + 8, 16);
        writeU32(image, offset + 12, if (remaining_libs == 0) 0 else block_size);
        offset += 16;

        for (lib.versions.items, 0..) |ver, idx| {
            const is_last = idx + 1 == lib.versions.items.len;
            writeU32(image, offset + 0, ver.hash);
            writeU16(image, offset + 4, 0);
            writeU16(image, offset + 6, ver.ver_index);
            writeU32(image, offset + 8, ver.name_str_offset);
            writeU32(image, offset + 12, if (is_last) 0 else 16);
            offset += 16;
        }
    }
}

fn writePltAndGotPlt(
    image: []u8,
    output_sections: []const OutputSection,
    state: *const DynamicState,
) model.Error!void {
    if (state.plt_entries.items.len == 0) return;
    const plt = layout.fixedSectionConst(output_sections, .plt);
    const got_plt = layout.fixedSectionConst(output_sections, .got_plt);
    const rela_plt = layout.fixedSectionConst(output_sections, .rela_plt);
    const dyn_sec = layout.fixedSectionConst(output_sections, .dynamic);

    const got_plt_off: usize = @intCast(got_plt.file_offset);
    writeU64(image, got_plt_off + 0, dyn_sec.address);
    writeU64(image, got_plt_off + 8, 0);
    writeU64(image, got_plt_off + 16, 0);

    const plt_base_off: usize = @intCast(plt.file_offset);
    const plt_base_addr = plt.address;

    if (state.machine == .X86_64) {
        const d1 = @as(i128, @intCast(got_plt.address + 8)) - @as(i128, @intCast(plt_base_addr + 6));
        const d2 = @as(i128, @intCast(got_plt.address + 16)) - @as(i128, @intCast(plt_base_addr + 12));
        image[plt_base_off + 0] = 0xff;
        image[plt_base_off + 1] = 0x35;
        writeU32(image, plt_base_off + 2, @bitCast(try image_relocation.signed32(d1)));
        image[plt_base_off + 6] = 0xff;
        image[plt_base_off + 7] = 0x25;
        writeU32(image, plt_base_off + 8, @bitCast(try image_relocation.signed32(d2)));
        image[plt_base_off + 12] = 0x0f;
        image[plt_base_off + 13] = 0x1f;
        image[plt_base_off + 14] = 0x40;
        image[plt_base_off + 15] = 0x00;

        for (state.plt_entries.items, 0..) |imp_idx, i| {
            const imp = state.imports.items[imp_idx];
            const entry_off = plt_base_off + 16 + i * 16;
            const entry_addr = plt_base_addr + 16 + @as(u64, @intCast(i)) * 16;
            const slot_addr = got_plt.address + (3 + @as(u64, @intCast(i))) * 8;
            const slot_off = got_plt_off + (3 + i) * 8;

            const disp_got = @as(i128, @intCast(slot_addr)) - @as(i128, @intCast(entry_addr + 6));
            const disp_plt0 = @as(i128, @intCast(plt_base_addr)) - @as(i128, @intCast(entry_addr + 16));
            image[entry_off + 0] = 0xff;
            image[entry_off + 1] = 0x25;
            writeU32(image, entry_off + 2, @bitCast(try image_relocation.signed32(disp_got)));
            image[entry_off + 6] = 0x68;
            writeU32(image, entry_off + 7, @intCast(i));
            image[entry_off + 11] = 0xe9;
            writeU32(image, entry_off + 12, @bitCast(try image_relocation.signed32(disp_plt0)));

            writeU64(image, slot_off, entry_addr + 6);

            const rela_off: usize = @intCast(rela_plt.file_offset + @as(u64, @intCast(i)) * format.rela_size);
            writeU64(image, rela_off + 0, slot_addr);
            writeU64(image, rela_off + 8, (@as(u64, imp.dynsym_index) << 32) | @backingInt(std.elf.R_X86_64.JUMP_SLOT));
            writeU64(image, rela_off + 16, 0);
        }
    } else {
        const aarch64 = elf.relocation.aarch64;
        const got2_addr = got_plt.address + 16;
        writeU32(image, plt_base_off + 0, 0xa9bf_7bf0);
        writeU32(image, plt_base_off + 4, 0x9000_0010);
        aarch64.patchAdr(image, plt_base_off + 4, (aarch64.pageOf(@intCast(got2_addr)) - aarch64.pageOf(@intCast(plt_base_addr + 4))) >> 12);
        writeU32(image, plt_base_off + 8, 0xf940_0211);
        aarch64.patchImm12(image, plt_base_off + 8, @intCast(got2_addr), 3);
        writeU32(image, plt_base_off + 12, 0x9100_0210);
        aarch64.patchImm12(image, plt_base_off + 12, @intCast(got2_addr), 0);
        writeU32(image, plt_base_off + 16, 0xd61f_0220);
        writeU32(image, plt_base_off + 20, 0xd503_201f);
        writeU32(image, plt_base_off + 24, 0xd503_201f);
        writeU32(image, plt_base_off + 28, 0xd503_201f);

        for (state.plt_entries.items, 0..) |imp_idx, i| {
            const imp = state.imports.items[imp_idx];
            const entry_off = plt_base_off + 32 + i * 16;
            const entry_addr = plt_base_addr + 32 + @as(u64, @intCast(i)) * 16;
            const slot_addr = got_plt.address + (3 + @as(u64, @intCast(i))) * 8;
            const slot_off = got_plt_off + (3 + i) * 8;

            writeU32(image, entry_off + 0, 0x9000_0010);
            aarch64.patchAdr(image, entry_off + 0, (aarch64.pageOf(@intCast(slot_addr)) - aarch64.pageOf(@intCast(entry_addr))) >> 12);
            writeU32(image, entry_off + 4, 0xf940_0211);
            aarch64.patchImm12(image, entry_off + 4, @intCast(slot_addr), 3);
            writeU32(image, entry_off + 8, 0x9100_0210);
            aarch64.patchImm12(image, entry_off + 8, @intCast(slot_addr), 0);
            writeU32(image, entry_off + 12, 0xd61f_0220);

            writeU64(image, slot_off, plt_base_addr);

            const rela_off: usize = @intCast(rela_plt.file_offset + @as(u64, @intCast(i)) * format.rela_size);
            writeU64(image, rela_off + 0, slot_addr);
            writeU64(image, rela_off + 8, (@as(u64, imp.dynsym_index) << 32) | @backingInt(std.elf.R_AARCH64.JUMP_SLOT));
            writeU64(image, rela_off + 16, 0);
        }
    }
}

fn writeRelaDyn(
    image: []u8,
    objects: []const ObjectFile,
    layouts: []const ObjectLayout,
    output_sections: []const OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    symbol_addresses: *SymbolAddressCache,
    state: *const DynamicState,
) model.Error!void {
    if (state.rela_dyn.items.len == 0) return;
    const rela_dyn = layout.fixedSectionConst(output_sections, .rela_dyn);
    const got = layout.fixedSectionConst(output_sections, .got);
    const bss = layout.fixedSectionConst(output_sections, .bss);

    for (state.rela_dyn.items, 0..) |entry, i| {
        const off: usize = @intCast(rela_dyn.file_offset + @as(u64, @intCast(i)) * format.rela_size);
        const place_addr: u64 = switch (entry.place) {
            .got_offset => |goff| got.address + goff,
            .bss_copy => |boff| bss.address + boff,
            .section_offset => |loc| blk: {
                const contrib = layout.contributionAt(layouts[loc.object_index].sections, loc.section_index) orelse return error.MissingSection;
                const out = output_sections[contrib.outputIndex()];
                break :blk out.address + contrib.offset + loc.offset;
            },
        };
        const r_type: u32 = switch (entry.kind) {
            .relative => if (state.machine == .AARCH64) @backingInt(std.elf.R_AARCH64.RELATIVE) else @backingInt(std.elf.R_X86_64.RELATIVE),
            .glob_dat => if (state.machine == .AARCH64) @backingInt(std.elf.R_AARCH64.GLOB_DAT) else @backingInt(std.elf.R_X86_64.GLOB_DAT),
            .tls_tprel => if (state.machine == .AARCH64) @backingInt(std.elf.R_AARCH64.TLS_TPREL) else @backingInt(std.elf.R_X86_64.TPOFF64),
            .copy => if (state.machine == .AARCH64) @backingInt(std.elf.R_AARCH64.COPY) else @backingInt(std.elf.R_X86_64.COPY),
            .abs64_sym => if (state.machine == .AARCH64) @backingInt(std.elf.R_AARCH64.ABS64) else @backingInt(std.elf.R_X86_64.@"64"),
        };
        const r_addend: i64 = switch (entry.kind) {
            .relative => switch (entry.target) {
                .symbol_ref => |ref| blk: {
                    const resolved = try elf.addressing.relocationTarget(
                        .serial,
                        objects,
                        layouts,
                        output_sections,
                        globals,
                        symbol_addresses,
                        ref.object_index,
                        ref.symbol_index,
                        ref.relocation,
                        false,
                    );
                    const total = resolved.address + resolved.addend;
                    break :blk @bitCast(@as(u64, @truncate(@as(u128, @bitCast(total)))));
                },
                .got_symbol => |ref| blk: {
                    const addr = try elf.addressing.symbolAddress(.serial, objects, layouts, output_sections, globals, symbol_addresses, ref.object_index, ref.symbol_index);
                    break :blk @bitCast(addr);
                },
                .none => entry.addend,
            },
            .abs64_sym => entry.addend,
            .glob_dat, .tls_tprel, .copy => 0,
        };
        const sym_idx: u64 = if (entry.kind == .relative) 0 else @as(u64, entry.dynsym_index);
        writeU64(image, off + 0, place_addr);
        writeU64(image, off + 8, (sym_idx << 32) | r_type);
        writeU64(image, off + 16, @bitCast(r_addend));
    }
}

fn countDynamicEntries(output_sections: []const OutputSection, state: *const DynamicState) usize {
    var count: usize = 0;
    count += state.needed_libs.items.len;
    if (state.soname != null) count += 1;
    if (state.rpath_string.len != 0) count += 1;
    if (layout.fixedSectionConst(output_sections, .init).logicalSize() != 0) count += 1;
    if (layout.fixedSectionConst(output_sections, .fini).logicalSize() != 0) count += 1;
    if (layout.fixedSectionConst(output_sections, .preinit_array).logicalSize() != 0) count += 2;
    if (layout.fixedSectionConst(output_sections, .init_array).logicalSize() != 0) count += 2;
    if (layout.fixedSectionConst(output_sections, .fini_array).logicalSize() != 0) count += 2;
    count += 5;
    if (state.rela_dyn.items.len != 0) {
        count += 3;
        if (state.relative_count != 0) count += 1;
    }
    if (state.plt_entries.items.len != 0) {
        count += 4;
    }
    if (state.has_versions) {
        count += 3;
    }
    count += 4;
    count += 1;
    return count;
}

fn writeDynamicTable(
    image: []u8,
    output_sections: []const OutputSection,
    state: *const DynamicState,
) void {
    const dyn_sec = layout.fixedSectionConst(output_sections, .dynamic);
    var offset: usize = @intCast(dyn_sec.file_offset);

    for (state.needed_libs.items) |lib| {
        writeDyn(image, &offset, std.elf.DT_NEEDED, lib.soname_str_offset);
    }
    if (state.soname != null) {
        writeDyn(image, &offset, std.elf.DT_SONAME, state.soname_str_offset);
    }
    if (state.rpath_string.len != 0) {
        writeDyn(image, &offset, std.elf.DT_RUNPATH, state.rpath_str_offset);
    }

    const init_sec = layout.fixedSectionConst(output_sections, .init);
    if (init_sec.logicalSize() != 0) writeDyn(image, &offset, std.elf.DT_INIT, init_sec.address);
    const fini_sec = layout.fixedSectionConst(output_sections, .fini);
    if (fini_sec.logicalSize() != 0) writeDyn(image, &offset, std.elf.DT_FINI, fini_sec.address);

    const preinit_array = layout.fixedSectionConst(output_sections, .preinit_array);
    if (preinit_array.logicalSize() != 0) {
        writeDyn(image, &offset, std.elf.DT_PREINIT_ARRAY, preinit_array.address);
        writeDyn(image, &offset, std.elf.DT_PREINIT_ARRAYSZ, preinit_array.logicalSize());
    }
    const init_array = layout.fixedSectionConst(output_sections, .init_array);
    if (init_array.logicalSize() != 0) {
        writeDyn(image, &offset, std.elf.DT_INIT_ARRAY, init_array.address);
        writeDyn(image, &offset, std.elf.DT_INIT_ARRAYSZ, init_array.logicalSize());
    }
    const fini_array = layout.fixedSectionConst(output_sections, .fini_array);
    if (fini_array.logicalSize() != 0) {
        writeDyn(image, &offset, std.elf.DT_FINI_ARRAY, fini_array.address);
        writeDyn(image, &offset, std.elf.DT_FINI_ARRAYSZ, fini_array.logicalSize());
    }

    const gnu_hash = layout.fixedSectionConst(output_sections, .gnu_hash);
    const dynsym = layout.fixedSectionConst(output_sections, .dynsym);
    const dynstr = layout.fixedSectionConst(output_sections, .dynstr);
    writeDyn(image, &offset, std.elf.DT_GNU_HASH, gnu_hash.address);
    writeDyn(image, &offset, std.elf.DT_STRTAB, dynstr.address);
    writeDyn(image, &offset, std.elf.DT_SYMTAB, dynsym.address);
    writeDyn(image, &offset, std.elf.DT_STRSZ, dynstr.logicalSize());
    writeDyn(image, &offset, std.elf.DT_SYMENT, format.sym_size);

    if (state.rela_dyn.items.len != 0) {
        const rela_dyn = layout.fixedSectionConst(output_sections, .rela_dyn);
        writeDyn(image, &offset, std.elf.DT_RELA, rela_dyn.address);
        writeDyn(image, &offset, std.elf.DT_RELASZ, rela_dyn.logicalSize());
        writeDyn(image, &offset, std.elf.DT_RELAENT, format.rela_size);
        if (state.relative_count != 0) {
            writeDyn(image, &offset, std.elf.DT_RELACOUNT, state.relative_count);
        }
    }

    if (state.plt_entries.items.len != 0) {
        const got_plt = layout.fixedSectionConst(output_sections, .got_plt);
        const rela_plt = layout.fixedSectionConst(output_sections, .rela_plt);
        writeDyn(image, &offset, std.elf.DT_PLTGOT, got_plt.address);
        writeDyn(image, &offset, std.elf.DT_PLTRELSZ, rela_plt.logicalSize());
        writeDyn(image, &offset, std.elf.DT_PLTREL, std.elf.DT_RELA);
        writeDyn(image, &offset, std.elf.DT_JMPREL, rela_plt.address);
    }

    if (state.has_versions) {
        const versym = layout.fixedSectionConst(output_sections, .gnu_version);
        const verneed = layout.fixedSectionConst(output_sections, .gnu_version_r);
        writeDyn(image, &offset, std.elf.DT_VERSYM, versym.address);
        writeDyn(image, &offset, std.elf.DT_VERNEED, verneed.address);
        writeDyn(image, &offset, std.elf.DT_VERNEEDNUM, state.verneed_count);
    }

    writeDyn(image, &offset, std.elf.DT_DEBUG, 0);
    writeDyn(image, &offset, std.elf.DT_BIND_NOW, 0);
    writeDyn(image, &offset, std.elf.DT_FLAGS, df_bind_now);
    writeDyn(image, &offset, std.elf.DT_FLAGS_1, df_1_now | (if (state.pie and !state.is_shared) df_1_pie else 0));
    writeDyn(image, &offset, std.elf.DT_NULL, 0);
}

fn writeDyn(image: []u8, offset: *usize, tag: u64, val: u64) void {
    writeU64(image, offset.* + 0, tag);
    writeU64(image, offset.* + 8, val);
    offset.* += 16;
}

fn ensureUndefinedSharedImport(
    allocator: Allocator,
    state: *DynamicState,
    sym: format.Symbol,
) Allocator.Error!usize {
    const gop = try state.import_by_name.getOrPut(allocator, sym.name);
    if (gop.found_existing) return gop.value_ptr.*;
    const index = state.imports.items.len;
    try state.imports.append(allocator, .{
        .name = sym.name,
        .info = elfSymbolInfo(std.elf.STB_GLOBAL, sym.kind()),
        .size = sym.size,
        .lib_index = std.math.maxInt(usize),
        .version = null,
    });
    gop.value_ptr.* = index;
    return index;
}

fn ensureImport(
    allocator: Allocator,
    state: *DynamicState,
    shared_libraries: []const SharedLibrary,
    hit: SharedHit,
) Allocator.Error!usize {
    const sym = shared_libraries[hit.lib_index].symbols[hit.sym_index];
    const gop = try state.import_by_name.getOrPut(allocator, sym.name);
    if (gop.found_existing) return gop.value_ptr.*;
    const index = state.imports.items.len;
    try state.imports.append(allocator, .{
        .name = sym.name,
        .info = sym.info,
        .size = sym.size,
        .lib_index = hit.lib_index,
        .version = sym.version,
    });
    gop.value_ptr.* = index;
    return index;
}

fn classifyImportRelocation(
    allocator: Allocator,
    state: *DynamicState,
    imp_idx: usize,
    imp: *DynamicImport,
    object: ObjectFile,
    object_index: usize,
    section_index: usize,
    is_alloc: bool,
    is_writable: bool,
    entry: Rela,
    rel_type: u32,
) model.Error!void {
    if (object.machine == .X86_64) {
        switch (rel_type) {
            @backingInt(std.elf.R_X86_64.GOTPCREL),
            @backingInt(std.elf.R_X86_64.GOTPCRELX),
            @backingInt(std.elf.R_X86_64.REX_GOTPCRELX),
            => {
                imp.needs_got = true;
            },
            @backingInt(std.elf.R_X86_64.GOTTPOFF) => {
                imp.needs_tls_got = true;
            },
            @backingInt(std.elf.R_X86_64.PLT32) => {
                imp.needs_plt = true;
            },
            @backingInt(std.elf.R_X86_64.@"64") => {
                if ((is_alloc and is_writable) or state.is_shared) {
                    try state.rela_dyn.append(allocator, .{
                        .kind = .abs64_sym,
                        .place = .{ .section_offset = .{
                            .object_index = object_index,
                            .section_index = section_index,
                            .offset = entry.offset,
                        } },
                        .dynsym_index = @intCast(imp_idx),
                        .addend = entry.addend,
                    });
                } else if (imp.isObject()) {
                    imp.needs_copy = true;
                } else {
                    imp.needs_plt = true;
                    imp.needs_canonical_plt = true;
                }
            },
            else => {
                if (imp.isObject() and !state.is_shared) {
                    imp.needs_copy = true;
                } else {
                    imp.needs_plt = true;
                    if (!state.is_shared and rel_type != @backingInt(std.elf.R_X86_64.PC32)) {
                        imp.needs_canonical_plt = true;
                    }
                }
            },
        }
    } else {
        switch (rel_type) {
            @backingInt(std.elf.R_AARCH64.ADR_GOT_PAGE),
            @backingInt(std.elf.R_AARCH64.LD64_GOT_LO12_NC),
            => {
                imp.needs_got = true;
            },
            @backingInt(std.elf.R_AARCH64.TLSIE_ADR_GOTTPREL_PAGE21),
            @backingInt(std.elf.R_AARCH64.TLSIE_LD64_GOTTPREL_LO12_NC),
            => {
                imp.needs_tls_got = true;
            },
            @backingInt(std.elf.R_AARCH64.CALL26),
            @backingInt(std.elf.R_AARCH64.JUMP26),
            @backingInt(std.elf.R_AARCH64.CONDBR19),
            @backingInt(std.elf.R_AARCH64.TSTBR14),
            => {
                imp.needs_plt = true;
            },
            @backingInt(std.elf.R_AARCH64.ABS64) => {
                if ((is_alloc and is_writable) or state.is_shared) {
                    try state.rela_dyn.append(allocator, .{
                        .kind = .abs64_sym,
                        .place = .{ .section_offset = .{
                            .object_index = object_index,
                            .section_index = section_index,
                            .offset = entry.offset,
                        } },
                        .dynsym_index = @intCast(imp_idx),
                        .addend = entry.addend,
                    });
                } else if (imp.isObject()) {
                    imp.needs_copy = true;
                } else {
                    imp.needs_plt = true;
                    imp.needs_canonical_plt = true;
                }
            },
            else => {
                if (imp.isObject() and !state.is_shared) {
                    imp.needs_copy = true;
                } else {
                    imp.needs_plt = true;
                    if (!state.is_shared) imp.needs_canonical_plt = true;
                }
            },
        }
    }
}

fn isAbsolute64Relocation(machine: std.elf.EM, rel_type: u32) bool {
    return switch (machine) {
        .X86_64 => rel_type == @backingInt(std.elf.R_X86_64.@"64"),
        .AARCH64 => rel_type == @backingInt(std.elf.R_AARCH64.ABS64),
        else => false,
    };
}

fn isResolvedAbsoluteOrNull(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    object_index: usize,
    symbol_index: usize,
) bool {
    if (object_index >= objects.len) return true;
    const object = objects[object_index];
    if (symbol_index >= object.symbols.len) return true;
    const sym = object.symbols[symbol_index];
    if (sym.isAbsolute()) return true;
    if (sym.isUndefined()) {
        const global = globals.get(sym.name) orelse {
            if (elf.addressing.boundaryForSymbol(sym.name) != null) return false;
            return true;
        };
        const target = objects[global.ref.object_index].symbols[global.ref.symbol_index];
        return target.isAbsolute();
    }
    return false;
}

pub fn gnuHash(name: []const u8) u32 {
    var h: u32 = 5381;
    for (name) |c| {
        h = (h << 5) +% h +% c;
    }
    return h;
}

pub fn elfHash(name: []const u8) u32 {
    var h: u32 = 0;
    for (name) |c| {
        h = (h << 4) +% c;
        const g = h & 0xf000_0000;
        if (g != 0) h ^= g >> 24;
        h &= ~g;
    }
    return h;
}
