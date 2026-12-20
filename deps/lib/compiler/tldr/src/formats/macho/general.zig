const std = @import("std");
const root = @import("../../root.zig");
const macho = @import("root.zig");

const Allocator = std.mem.Allocator;
const Error = root.Error;
const vm_page_bytes: u64 = macho.layout.vm_page_bytes;

const n_stab: u8 = std.macho.N_STAB;
const n_pext: u8 = 0x10;
const n_type_mask: u8 = std.macho.N_TYPE;
const n_undf: u8 = std.macho.N_UNDF;
const n_abs: u8 = std.macho.N_ABS;
const n_sect: u8 = std.macho.N_SECT;
const n_ext: u8 = 0x01;
const n_no_dead_strip: u16 = 0x0020;
const n_weak_ref: u16 = 0x0040;
const n_weak_def: u16 = 0x0080;

const s_regular: u32 = 0x0;
const s_zerofill: u32 = 0x1;
const s_coalesced: u32 = 0xb;
const s_mod_init_func_pointers: u32 = 0x9;
const s_mod_term_func_pointers: u32 = 0xa;
const s_thread_local_regular: u32 = 0x11;
const s_thread_local_zerofill: u32 = 0x12;
const s_thread_local_variables: u32 = 0x13;
const skipInputSection = macho.relink.skipInputSection;
const s_attr_no_dead_strip: u32 = 0x1000_0000;
const s_attr_text_code: u32 = 0x8000_0400;
const sg_read_only: u32 = 0x10;

const mh_noundefs: u32 = 0x0000_0001;
const mh_dyldlink: u32 = 0x0000_0004;
const mh_twolevel: u32 = 0x0000_0080;
const mh_binds_to_weak: u32 = 0x0001_0000;
const mh_pie: u32 = 0x0020_0000;
const mh_has_tlv_descriptors: u32 = 0x0080_0000;

const reloc_unsigned: u8 = 0;
const reloc_subtractor: u8 = 1;
const reloc_branch26: u8 = 2;
const reloc_page21: u8 = 3;
const reloc_pageoff12: u8 = 4;
const reloc_got_load_page21: u8 = 5;
const reloc_got_load_pageoff12: u8 = 6;
const reloc_pointer_to_got: u8 = 7;
const reloc_tlvp_load_page21: u8 = 8;
const reloc_tlvp_load_pageoff12: u8 = 9;
const reloc_addend: u8 = 10;

const x86_reloc_unsigned: u8 = 0;
const x86_reloc_signed: u8 = 1;
const x86_reloc_branch: u8 = 2;
const x86_reloc_got_load: u8 = 3;
const x86_reloc_got: u8 = 4;
const x86_reloc_subtractor: u8 = 5;
const x86_reloc_signed_1: u8 = 6;
const x86_reloc_signed_2: u8 = 7;
const x86_reloc_signed_4: u8 = 8;
const x86_reloc_tlv: u8 = 9;
const x86_stub_bytes: u64 = 6;
const x86_vm_page_bytes: u64 = 4096;

const libsystem_install_name = "/usr/lib/libSystem.B.dylib";
const dyld_path = "/usr/lib/dyld";
const tlv_descriptor_bytes: u64 = 24;

const SegKind = enum {
    text,
    data_const,
    data,
};

const LoadedObject = struct {
    name: []const u8,
    bytes: []const u8,
    object: macho.Object,
    input_index: usize = 0,
    from_archive: bool = false,
    atoms: macho.relink.ObjectAtoms = .{},
    atom_placements: []SectionPlacement = &.{},
    live_atoms: []bool = &.{},

    fn sectionDef(self: LoadedObject, obj_idx: usize, sym: macho.Symbol) Error!?DefKind {
        const loc = try self.atoms.sectionSymbol(self.object, sym) orelse return null;
        return .{ .section = .{
            .object_index = obj_idx,
            .section_index = sym.section_index - 1,
            .atom_index = loc.atom_index,
            .offset_in_atom = loc.offset_in_atom,
        } };
    }

    fn isAtomLive(self: LoadedObject, atom_index: usize) bool {
        return self.live_atoms.len == 0 or self.live_atoms[atom_index];
    }
};

const SectionPlacement = struct {
    output_section: usize,
    offset_in_output: u64,
    reserved_size: u64 = 0,
};

const ArchiveCandidate = struct {
    archive_index: usize,
    member_name: []const u8,
    bytes: []const u8,
    object: macho.Object,
    extracted: bool = false,
};

const OutputSection = struct {
    seg: SegKind,
    segment_name: []const u8,
    name: []const u8,
    flags: u32,
    alignment_shift: u32,
    zerofill: bool,
    size: u64 = 0,
    file_offset: u64 = 0,
    vmaddr: u64 = 0,
    ordinal: u8 = 0,
};

const CommonSymbol = struct {
    name: []const u8,
    size: u64,
    alignment: u64,
    offset_in_common: u64 = 0,
};

const DefKind = union(enum) {
    section: struct {
        object_index: usize,
        section_index: usize,
        atom_index: usize,
        offset_in_atom: u64,
    },
    absolute: u64,
    common: usize,
    image_base,
};

const GlobalDef = struct {
    kind: DefKind,
    weak: bool,
    private_extern: bool,
};

const ParsedDylib = struct {
    dylib: macho.dylib.Dylib,
    load_ordinal: ?u16 = null,
};

const ImportSymbol = struct {
    name: []const u8,
    dylib_ordinal: u16,
    weak_import: bool,
};

const Target = union(enum) {
    defined: DefKind,
    import: usize,
    weak_zero,
};

const GotCell = struct {
    target: Target,
};

const GotKey = struct {
    tag: u8,
    a: u64 = 0,
    b: u64 = 0,
    c: u64 = 0,

    fn fromTarget(target: Target) GotKey {
        return switch (target) {
            .defined => |def| switch (def) {
                .section => |s| .{ .tag = 1, .a = s.object_index, .b = s.atom_index, .c = s.offset_in_atom },
                .absolute => |val| .{ .tag = 2, .a = val },
                .common => |idx| .{ .tag = 3, .a = idx },
                .image_base => .{ .tag = 4 },
            },
            .import => |idx| .{ .tag = 5, .a = idx },
            .weak_zero => .{ .tag = 6 },
        };
    }
};

const RelocSite = struct {
    object_index: usize,
    section_index: usize,
    atom_index: usize,
    offset_in_atom: u64,
    kind: enum {
        branch,
        page,
        page_offset,
        got_page,
        got_page_offset,
        pointer_to_got_pcrel32,
        pointer_to_got_abs64,
        tlvp_page,
        tlvp_page_offset,
        unsigned32,
        unsigned64,
        subtractor32,
        subtractor64,
        x86_branch,
        x86_pcrel32,
        x86_got_pcrel32,
        x86_tlv_pcrel32,
    },
    target: Target,
    sub_target: ?Target = null,
    addend: i64 = 0,
    got_slot: usize = 0,
    stub_slot: usize = 0,
    is_tlv_offset_slot: bool = false,
};

const FixupEntry = struct {
    seg_index: u8,
    seg_offset: u64,
    kind: union(enum) {
        rebase,
        bind: struct {
            import_index: usize,
            addend: i64,
        },
    },
};

const OutputSym = struct {
    name: []const u8,
    str_offset: u32,
    n_type: u8,
    n_sect: u8,
    n_desc: u16,
    n_value: u64,
    group: u8,
};

pub fn linkExecutable(
    allocator: Allocator,
    inputs: []const root.Input,
    options: root.LinkOptions,
) Error!root.LinkedImage {
    if (options.diagnostics) |diagnostics| diagnostics.clear();
    if (options.output_kind != .executable) return error.UnsupportedOutputKind;
    if (options.target.object_format != .macho or
        (options.target.architecture != .aarch64 and options.target.architecture != .x86_64) or
        options.target.endianness != .little or
        options.target.pointer_width_bits != 64)
    {
        return error.UnsupportedArchitecture;
    }
    if (inputs.len == 0) return error.NoAllocSections;

    var arena_state = std.heap.ArenaAllocator.init(allocator);
    defer arena_state.deinit();
    const scratch = arena_state.allocator();

    const page_size: u64 = if (options.target.architecture == .x86_64) x86_vm_page_bytes else vm_page_bytes;
    const image_base: u64 = if (options.image_base < 0x100000000)
        0x100000000
    else
        try alignForward(options.image_base, page_size);

    var state = LinkState{
        .scratch = scratch,
        .options = options,
        .image_base = image_base,
    };

    try state.loadInputs(inputs);
    try state.indexAndExtractArchives();
    try state.resolveAllRelocations();
    if (options.gc_sections) try state.deadStripAtoms();
    try state.assignLayout();
    try state.buildSymbolAndFixupTables();

    const total_size = std.math.cast(usize, state.total_file_size) orelse return error.SectionLayoutOverflow;
    const out = try allocator.alloc(u8, total_size);
    errdefer allocator.free(out);
    @memset(out, 0);

    try state.writeImage(out);

    var manifest = try root.incremental.Builder.init(allocator, options);
    errdefer manifest.deinit();
    for (inputs) |input| try manifest.addInput(input);
    try manifest.addSection("__TEXT", state.image_base, 0, state.text_seg_vmsize, state.text_seg_vmsize, page_size);
    if (state.has_data_const) {
        try manifest.addSection("__DATA_CONST", state.data_const_vmaddr, state.data_const_fileoff, state.data_const_filesize, state.data_const_vmsize, page_size);
    }
    if (state.has_data) {
        try manifest.addSection("__DATA", state.data_vmaddr, state.data_fileoff, state.data_filesize, state.data_vmsize, page_size);
    }
    try manifest.addSection("__LINKEDIT", state.linkedit_vmaddr, state.linkedit_fileoff, state.linkedit_filesize, state.linkedit_vmsize, page_size);
    if (macho.relink.isBucketIncremental(options)) {
        try state.recordIncrementalManifest(&manifest);
        manifest.sortTablesForFastRelink();
    }

    return .{
        .bytes = out,
        .manifest = try manifest.finish(),
    };
}

const LinkState = struct {
    scratch: Allocator,
    options: root.LinkOptions,
    image_base: u64,

    objects: std.ArrayListUnmanaged(LoadedObject) = .empty,
    archives: std.ArrayListUnmanaged(ArchiveCandidate) = .empty,
    parsed_dylibs: std.ArrayListUnmanaged(ParsedDylib) = .empty,
    dylib_exports: std.StringHashMapUnmanaged(usize) = .{},
    load_dylibs: std.ArrayListUnmanaged([]const u8) = .empty,

    definitions: std.StringHashMapUnmanaged(GlobalDef) = .{},
    commons: std.ArrayListUnmanaged(CommonSymbol) = .empty,
    imports: std.ArrayListUnmanaged(ImportSymbol) = .empty,
    import_by_name: std.StringHashMapUnmanaged(usize) = .{},

    got_cells: std.ArrayListUnmanaged(GotCell) = .empty,
    got_index: std.AutoHashMapUnmanaged(GotKey, usize) = .{},
    stubs: std.ArrayListUnmanaged(usize) = .empty,
    stub_by_got: std.AutoHashMapUnmanaged(usize, usize) = .{},
    sites: std.ArrayListUnmanaged(RelocSite) = .empty,

    out_sections: std.ArrayListUnmanaged(OutputSection) = .empty,
    text_sec_idx: usize = 0,
    stubs_sec_idx: ?usize = null,
    got_sec_idx: ?usize = null,
    common_sec_idx: ?usize = null,
    thread_vars_sec_idx: ?usize = null,
    thread_data_sec_idx: ?usize = null,
    thread_bss_sec_idx: ?usize = null,

    entry_def: DefKind = undefined,
    has_data_const: bool = false,
    has_data: bool = false,
    has_weak_bind: bool = false,

    text_seg_index: u8 = 1,
    data_const_seg_index: u8 = 0,
    data_seg_index: u8 = 0,

    commands_count: u32 = 0,
    commands_bytes: u32 = 0,
    uuid_file_offset: usize = 0,

    text_seg_filesize: u64 = 0,
    text_seg_vmsize: u64 = 0,
    data_const_vmaddr: u64 = 0,
    data_const_fileoff: u64 = 0,
    data_const_filesize: u64 = 0,
    data_const_vmsize: u64 = 0,
    data_vmaddr: u64 = 0,
    data_fileoff: u64 = 0,
    data_filesize: u64 = 0,
    data_vmsize: u64 = 0,
    thread_template_vmaddr: u64 = 0,
    linkedit_vmaddr: u64 = 0,
    linkedit_fileoff: u64 = 0,
    linkedit_filesize: u64 = 0,
    linkedit_vmsize: u64 = 0,

    rebases: std.ArrayListUnmanaged(u8) = .empty,
    binds: std.ArrayListUnmanaged(u8) = .empty,
    out_syms: std.ArrayListUnmanaged(OutputSym) = .empty,
    sym_groups: [3]u32 = @splat(0),
    strtab: std.ArrayListUnmanaged(u8) = .empty,

    linkedit: macho.layout.Linkedit = undefined,
    signature_plan: macho.signature.Plan = undefined,
    total_file_size: u64 = 0,
    text_order_saved: []const usize = &.{},
    data_const_order_saved: []const usize = &.{},
    data_order_saved: []const usize = &.{},

    fn isX86_64(self: *const LinkState) bool {
        return self.options.target.architecture == .x86_64;
    }

    fn pageBytes(self: *const LinkState) u64 {
        return if (self.isX86_64()) x86_vm_page_bytes else vm_page_bytes;
    }

    fn stubBytes(self: *const LinkState) u64 {
        return if (self.isX86_64()) x86_stub_bytes else macho.fixup.stub_bytes;
    }

    fn loadInputs(self: *LinkState, inputs: []const root.Input) Error!void {
        for (self.options.macho_dylibs) |install_name| {
            _ = try self.ensureLoadDylib(install_name);
        }

        for (inputs, 0..) |input, input_index| {
            if (macho.dylib.isStubInput(input.bytes)) {
                const parsed = try macho.dylib.parse(self.scratch, input);
                const dylib_idx = self.parsed_dylibs.items.len;
                try self.parsed_dylibs.append(self.scratch, .{ .dylib = parsed });
                for (parsed.symbols) |sym_name| {
                    const gop = try self.dylib_exports.getOrPut(self.scratch, sym_name);
                    if (!gop.found_existing) gop.value_ptr.* = dylib_idx;
                }
                continue;
            }
            if (root.archive.isArchive(input.bytes)) {
                const members = try root.archive.parse(self.scratch, input);
                for (members) |member| {
                    if (member.bytes.len < 32) continue;
                    if (std.mem.readInt(u32, member.bytes[0..4], .little) != std.macho.MH_MAGIC_64) continue;
                    if (std.mem.readInt(u32, member.bytes[12..16], .little) != std.macho.MH_OBJECT) continue;
                    const obj = try macho.parseObject(self.scratch, member.bytes);
                    if (obj.target.architecture != self.options.target.architecture) return error.UnsupportedArchitecture;
                    try self.archives.append(self.scratch, .{
                        .archive_index = input_index,
                        .member_name = member.name,
                        .bytes = member.bytes,
                        .object = obj,
                    });
                }
                continue;
            }
            const obj = try macho.parseObject(self.scratch, input.bytes);
            if (obj.target.object_format != .macho) return error.UnsupportedFormat;
            if (obj.target.architecture != self.options.target.architecture) return error.UnsupportedArchitecture;
            const atoms = try macho.relink.buildObjectAtoms(self.scratch, obj, self.options);
            try self.objects.append(self.scratch, .{
                .name = input.name,
                .bytes = input.bytes,
                .object = obj,
                .input_index = input_index,
                .atoms = atoms,
            });
        }
        if (self.objects.items.len == 0) return error.NoAllocSections;
    }

    fn ensureLoadDylib(self: *LinkState, install_name: []const u8) Error!u16 {
        for (self.load_dylibs.items, 0..) |existing, idx| {
            if (std.mem.eql(u8, existing, install_name)) return @intCast(idx + 1);
        }
        try self.load_dylibs.append(self.scratch, install_name);
        return @intCast(self.load_dylibs.items.len);
    }

    fn indexAndExtractArchives(self: *LinkState) Error!void {
        var needed: std.StringHashMapUnmanaged(void) = .{};

        var symbol_estimate: usize = 0;
        for (self.objects.items) |obj| symbol_estimate += obj.object.symbols.len;
        if (symbol_estimate != 0) {
            const cap = std.math.cast(u32, symbol_estimate) orelse return error.InvalidObject;
            try self.definitions.ensureTotalCapacity(self.scratch, cap);
        }

        for (self.objects.items, 0..) |obj, obj_idx| {
            try self.registerObjectSymbols(obj_idx, obj.object, &needed);
        }

        if (self.archives.items.len != 0) {
            var changed = true;
            while (changed) {
                changed = false;
                for (self.archives.items) |*cand| {
                    if (cand.extracted) continue;
                    if (!self.candidateSatisfiesNeeded(cand.object, &needed)) continue;
                    cand.extracted = true;
                    const obj_idx = self.objects.items.len;
                    const atoms = try macho.relink.buildObjectAtoms(self.scratch, cand.object, self.options);
                    try self.objects.append(self.scratch, .{
                        .name = cand.member_name,
                        .bytes = cand.bytes,
                        .object = cand.object,
                        .input_index = cand.archive_index,
                        .from_archive = true,
                        .atoms = atoms,
                    });
                    try self.registerObjectSymbols(obj_idx, cand.object, &needed);
                    changed = true;
                }
            }
        }

        try self.ensureLinkerDefinedSymbol("__mh_execute_header");
        try self.ensureLinkerDefinedSymbol("___dso_handle");

        if (self.definitions.get(self.options.entry_symbol)) |def| {
            self.entry_def = def.kind;
        } else if (std.mem.eql(u8, self.options.entry_symbol, "_start")) {
            if (self.definitions.get("_main")) |def| {
                self.entry_def = def.kind;
            } else {
                return error.MissingEntrySymbol;
            }
        } else {
            return error.MissingEntrySymbol;
        }
    }

    fn ensureLinkerDefinedSymbol(self: *LinkState, name: []const u8) Error!void {
        if (!self.definitions.contains(name)) {
            try self.definitions.put(self.scratch, name, .{
                .kind = .image_base,
                .weak = true,
                .private_extern = true,
            });
        }
    }

    fn candidateSatisfiesNeeded(
        self: *const LinkState,
        obj: macho.Object,
        needed: *const std.StringHashMapUnmanaged(void),
    ) bool {
        for (obj.symbols) |sym| {
            if ((sym.kind & n_stab) != 0) continue;
            if (!sym.external) continue;
            const kind = sym.kind & n_type_mask;
            const is_def = (kind == n_sect and sym.section_index != 0) or
                (kind == n_abs) or
                (kind == n_undf and sym.value != 0);
            if (!is_def) continue;
            if (!needed.contains(sym.name)) continue;
            if (self.definitions.get(sym.name)) |existing| {
                if (!existing.weak and existing.kind != .common) continue;
            }
            return true;
        }
        return false;
    }

    fn registerObjectSymbols(
        self: *LinkState,
        obj_idx: usize,
        obj: macho.Object,
        needed: *std.StringHashMapUnmanaged(void),
    ) Error!void {
        for (obj.symbols) |sym| {
            if ((sym.kind & n_stab) != 0) continue;
            if (!sym.external) continue;
            const kind = sym.kind & n_type_mask;
            const is_weak = (sym.desc & n_weak_def) != 0;
            const is_pext = (sym.kind & n_pext) != 0;

            if (kind == n_undf) {
                if (sym.value != 0) {
                    const align_shift: u6 = @intCast(@min((sym.desc >> 8) & 0xf, 14));
                    const alignment: u64 = if (align_shift != 0)
                        @as(u64, 1) << align_shift
                    else if (sym.value >= 8)
                        8
                    else
                        std.math.ceilPowerOfTwoAssert(u64, @max(sym.value, 1));
                    try self.addCommonDef(sym.name, sym.value, alignment, is_pext);
                } else if ((sym.desc & n_weak_ref) == 0) {
                    try needed.put(self.scratch, sym.name, {});
                }
                continue;
            }

            if (kind == n_sect) {
                const def = try self.objects.items[obj_idx].sectionDef(obj_idx, sym) orelse continue;
                try self.addDef(sym.name, .{
                    .kind = def,
                    .weak = is_weak,
                    .private_extern = is_pext,
                });
                continue;
            }

            if (kind == n_abs) {
                try self.addDef(sym.name, .{
                    .kind = .{ .absolute = sym.value },
                    .weak = is_weak,
                    .private_extern = is_pext,
                });
            }
        }
    }

    fn addDef(self: *LinkState, name: []const u8, new_def: GlobalDef) Error!void {
        const gop = try self.definitions.getOrPut(self.scratch, name);
        if (!gop.found_existing) {
            gop.value_ptr.* = new_def;
            return;
        }
        const cur = gop.value_ptr.*;
        if (cur.kind == .common or cur.weak) {
            if (!new_def.weak) gop.value_ptr.* = new_def;
            return;
        }
        if (new_def.weak) return;
        return error.DuplicateSymbol;
    }

    fn addCommonDef(self: *LinkState, name: []const u8, size: u64, alignment: u64, is_pext: bool) Error!void {
        const gop = try self.definitions.getOrPut(self.scratch, name);
        if (!gop.found_existing) {
            const idx = self.commons.items.len;
            try self.commons.append(self.scratch, .{
                .name = name,
                .size = size,
                .alignment = alignment,
            });
            gop.value_ptr.* = .{
                .kind = .{ .common = idx },
                .weak = false,
                .private_extern = is_pext,
            };
            return;
        }
        if (gop.value_ptr.kind == .common) {
            const c = &self.commons.items[gop.value_ptr.kind.common];
            c.size = @max(c.size, size);
            c.alignment = @max(c.alignment, alignment);
        }
    }

    fn resolveSymbol(self: *LinkState, obj_idx: usize, sym_idx: usize) Error!Target {
        const obj = self.objects.items[obj_idx];
        if (sym_idx >= obj.object.symbols.len) return error.InvalidObject;
        const sym = obj.object.symbols[sym_idx];
        const kind = sym.kind & n_type_mask;

        if (!sym.external) {
            if (kind == n_sect) {
                const def = try obj.sectionDef(obj_idx, sym) orelse return error.InvalidObject;
                return .{ .defined = def };
            }
            if (kind == n_abs) return .{ .defined = .{ .absolute = sym.value } };
            return error.UndefinedSymbol;
        }

        if (self.definitions.get(sym.name)) |def| {
            return .{ .defined = def.kind };
        }

        const weak_ref = (sym.desc & n_weak_ref) != 0;
        if (self.import_by_name.get(sym.name)) |existing_imp| {
            if (!weak_ref) self.imports.items[existing_imp].weak_import = false;
            return .{ .import = existing_imp };
        }

        if (self.dylib_exports.get(sym.name)) |dylib_idx| {
            const pd = &self.parsed_dylibs.items[dylib_idx];
            const ordinal = pd.load_ordinal orelse blk: {
                const ord = try self.ensureLoadDylib(pd.dylib.install_name);
                pd.load_ordinal = ord;
                break :blk ord;
            };
            const imp_idx = self.imports.items.len;
            try self.imports.append(self.scratch, .{
                .name = sym.name,
                .dylib_ordinal = ordinal,
                .weak_import = weak_ref,
            });
            try self.import_by_name.put(self.scratch, sym.name, imp_idx);
            if (weak_ref) self.has_weak_bind = true;
            return .{ .import = imp_idx };
        }

        if (std.mem.eql(u8, sym.name, "__tlv_bootstrap") or std.mem.eql(u8, sym.name, "dyld_stub_binder")) {
            const ord = try self.ensureLoadDylib(libsystem_install_name);
            const imp_idx = self.imports.items.len;
            try self.imports.append(self.scratch, .{
                .name = sym.name,
                .dylib_ordinal = ord,
                .weak_import = false,
            });
            try self.import_by_name.put(self.scratch, sym.name, imp_idx);
            return .{ .import = imp_idx };
        }

        if (weak_ref) {
            return .weak_zero;
        }

        if (self.parsed_dylibs.items.len == 0 and self.load_dylibs.items.len != 0) {
            const imp_idx = self.imports.items.len;
            try self.imports.append(self.scratch, .{
                .name = sym.name,
                .dylib_ordinal = 1,
                .weak_import = false,
            });
            try self.import_by_name.put(self.scratch, sym.name, imp_idx);
            return .{ .import = imp_idx };
        }

        if (self.options.diagnostics) |diagnostics| {
            diagnostics.recordUndefinedSymbol(obj.name, sym.name);
        }
        return error.UndefinedSymbol;
    }

    fn resolveLocalSectionTarget(self: *const LinkState, obj_idx: usize, sec_num_1based: u32) Error!Target {
        return self.resolveLocalSectionTargetAt(obj_idx, sec_num_1based, 0);
    }

    fn resolveLocalSectionTargetAt(self: *const LinkState, obj_idx: usize, sec_num_1based: u32, sec_offset: u64) Error!Target {
        const loaded = self.objects.items[obj_idx];
        if (sec_num_1based == 0 or sec_num_1based > loaded.object.sections.len) return error.InvalidObject;
        const sec_idx: usize = @intCast(sec_num_1based - 1);
        const loc = loaded.atoms.findAtom(sec_idx, sec_offset) orelse return error.InvalidObject;
        return .{ .defined = .{ .section = .{
            .object_index = obj_idx,
            .section_index = sec_idx,
            .atom_index = loc.atom_index,
            .offset_in_atom = loc.offset_in_atom,
        } } };
    }

    fn getOrAddGotCell(self: *LinkState, target: Target) Error!usize {
        const key = GotKey.fromTarget(target);
        const gop = try self.got_index.getOrPut(self.scratch, key);
        if (gop.found_existing) return gop.value_ptr.*;
        const idx = self.got_cells.items.len;
        try self.got_cells.append(self.scratch, .{ .target = target });
        gop.value_ptr.* = idx;
        return idx;
    }

    fn getOrAddStub(self: *LinkState, target: Target) Error!usize {
        const got_slot = try self.getOrAddGotCell(target);
        const gop = try self.stub_by_got.getOrPut(self.scratch, got_slot);
        if (gop.found_existing) return gop.value_ptr.*;
        const idx = self.stubs.items.len;
        try self.stubs.append(self.scratch, got_slot);
        gop.value_ptr.* = idx;
        return idx;
    }

    fn resolveAllRelocations(self: *LinkState) Error!void {
        var reloc_estimate: usize = 0;
        for (self.objects.items) |obj| reloc_estimate += obj.object.relocations.len;
        try self.sites.ensureTotalCapacity(self.scratch, reloc_estimate);
        const is_x86 = self.isX86_64();
        const subtractor_kind = if (is_x86) x86_reloc_subtractor else reloc_subtractor;
        for (self.objects.items, 0..) |obj, obj_idx| {
            var reloc_idx: usize = 0;
            const relocs = obj.object.relocations;
            while (reloc_idx < relocs.len) : (reloc_idx += 1) {
                const rel = relocs[reloc_idx];
                if (rel.section_index >= obj.object.sections.len) return error.InvalidObject;
                const sec = obj.object.sections[rel.section_index];
                if (skipInputSection(sec)) continue;
                if (rel.address < 0) return error.InvalidObject;
                const site_off: u64 = @intCast(rel.address);
                const site_loc = obj.atoms.findAtom(rel.section_index, site_off) orelse return error.InvalidObject;

                var addend: i64 = 0;
                var cur = rel;

                if (!is_x86 and cur.kind == reloc_addend) {
                    const field: i24 = @bitCast(@as(u24, @truncate(cur.symbol_number)));
                    addend = field;
                    reloc_idx += 1;
                    if (reloc_idx >= relocs.len) return error.UnsupportedRelocation;
                    cur = relocs[reloc_idx];
                    if (cur.section_index != rel.section_index or cur.address != rel.address) {
                        return error.UnsupportedRelocation;
                    }
                }

                if (cur.kind == subtractor_kind) {
                    const sub_rel = cur;
                    reloc_idx += 1;
                    if (reloc_idx >= relocs.len) return error.UnsupportedRelocation;
                    const add_rel = relocs[reloc_idx];
                    if (add_rel.kind != reloc_unsigned or
                        add_rel.section_index != sub_rel.section_index or
                        add_rel.address != sub_rel.address)
                    {
                        return error.UnsupportedRelocation;
                    }

                    const sub_target = if (sub_rel.external)
                        try self.resolveSymbol(obj_idx, sub_rel.symbol_number)
                    else
                        try self.resolveLocalSectionTarget(obj_idx, sub_rel.symbol_number);
                    const add_target = if (add_rel.external)
                        try self.resolveSymbol(obj_idx, add_rel.symbol_number)
                    else
                        try self.resolveLocalSectionTarget(obj_idx, add_rel.symbol_number);

                    const sec_data = try sectionBytes(obj.bytes, sec);
                    const at = std.math.cast(usize, site_off) orelse return error.InvalidRange;
                    var embedded: i64 = 0;
                    if (add_rel.length == 2) {
                        if (at + 4 > sec_data.len) return error.InvalidRange;
                        embedded = std.mem.readInt(i32, sec_data[at..][0..4], .little);
                    } else if (add_rel.length == 3) {
                        if (at + 8 > sec_data.len) return error.InvalidRange;
                        embedded = std.mem.readInt(i64, sec_data[at..][0..8], .little);
                    } else {
                        return error.UnsupportedRelocation;
                    }
                    if (!add_rel.external) {
                        const add_sec = obj.object.sections[add_rel.symbol_number - 1];
                        embedded -= @intCast(add_sec.address);
                    }
                    if (!sub_rel.external) {
                        const sub_sec = obj.object.sections[sub_rel.symbol_number - 1];
                        embedded += @intCast(sub_sec.address);
                    }
                    try self.sites.append(self.scratch, .{
                        .object_index = obj_idx,
                        .section_index = cur.section_index,
                        .atom_index = site_loc.atom_index,
                        .offset_in_atom = site_loc.offset_in_atom,
                        .kind = if (add_rel.length == 2) .subtractor32 else .subtractor64,
                        .target = add_target,
                        .sub_target = sub_target,
                        .addend = embedded,
                    });
                    continue;
                }

                const target = if (cur.external)
                    try self.resolveSymbol(obj_idx, cur.symbol_number)
                else
                    try self.resolveLocalSectionTarget(obj_idx, cur.symbol_number);

                if (is_x86) {
                    const sec_data = try sectionBytes(obj.bytes, sec);
                    const at = std.math.cast(usize, site_off) orelse return error.InvalidRange;
                    switch (cur.kind) {
                        x86_reloc_unsigned => {
                            if (cur.length == 2) {
                                if (at + 4 > sec_data.len) return error.InvalidRange;
                                var emb: i64 = std.mem.readInt(i32, sec_data[at..][0..4], .little);
                                if (!cur.external) {
                                    const tsec = obj.object.sections[cur.symbol_number - 1];
                                    emb = @as(i64, @intCast(std.mem.readInt(u32, sec_data[at..][0..4], .little))) - @as(i64, @intCast(tsec.address));
                                }
                                try self.sites.append(self.scratch, .{
                                    .object_index = obj_idx,
                                    .section_index = cur.section_index,
                                    .atom_index = site_loc.atom_index,
                                    .offset_in_atom = site_loc.offset_in_atom,
                                    .kind = .unsigned32,
                                    .target = target,
                                    .addend = emb,
                                });
                            } else if (cur.length == 3) {
                                if (at + 8 > sec_data.len) return error.InvalidRange;
                                var emb = std.mem.readInt(i64, sec_data[at..][0..8], .little);
                                if (!cur.external) {
                                    const tsec = obj.object.sections[cur.symbol_number - 1];
                                    const raw_u64 = std.mem.readInt(u64, sec_data[at..][0..8], .little);
                                    emb = @intCast(if (raw_u64 >= tsec.address) raw_u64 - tsec.address else raw_u64);
                                }
                                const is_tlv_off = (sec.flags & 0xff) == s_thread_local_variables and (site_off % tlv_descriptor_bytes == 16);
                                try self.sites.append(self.scratch, .{
                                    .object_index = obj_idx,
                                    .section_index = cur.section_index,
                                    .atom_index = site_loc.atom_index,
                                    .offset_in_atom = site_loc.offset_in_atom,
                                    .kind = .unsigned64,
                                    .target = target,
                                    .addend = emb,
                                    .is_tlv_offset_slot = is_tlv_off,
                                });
                            } else {
                                return error.UnsupportedRelocation;
                            }
                        },
                        x86_reloc_branch => {
                            if (!cur.pc_relative or cur.length != 2) return error.UnsupportedRelocation;
                            if (at + 4 > sec_data.len) return error.InvalidRange;
                            var emb: i64 = std.mem.readInt(i32, sec_data[at..][0..4], .little);
                            if (!cur.external) {
                                const tsec = obj.object.sections[cur.symbol_number - 1];
                                emb = emb + @as(i64, @intCast(sec.address)) + @as(i64, @intCast(site_off)) + 4 - @as(i64, @intCast(tsec.address));
                            }
                            var stub_slot: usize = 0;
                            if (target == .import or target == .weak_zero) {
                                stub_slot = try self.getOrAddStub(target);
                            }
                            try self.sites.append(self.scratch, .{
                                .object_index = obj_idx,
                                .section_index = cur.section_index,
                                .atom_index = site_loc.atom_index,
                                .offset_in_atom = site_loc.offset_in_atom,
                                .kind = .x86_branch,
                                .target = target,
                                .addend = emb,
                                .stub_slot = stub_slot,
                            });
                        },
                        x86_reloc_signed, x86_reloc_signed_1, x86_reloc_signed_2, x86_reloc_signed_4 => {
                            if (!cur.pc_relative or cur.length != 2) return error.UnsupportedRelocation;
                            if (at + 4 > sec_data.len) return error.InvalidRange;
                            const trail: i64 = switch (cur.kind) {
                                x86_reloc_signed => 0,
                                x86_reloc_signed_1 => 1,
                                x86_reloc_signed_2 => 2,
                                x86_reloc_signed_4 => 4,
                                else => unreachable,
                            };
                            var emb: i64 = std.mem.readInt(i32, sec_data[at..][0..4], .little);
                            if (!cur.external) {
                                const tsec = obj.object.sections[cur.symbol_number - 1];
                                emb = emb + @as(i64, @intCast(sec.address)) + @as(i64, @intCast(site_off)) + 4 + trail - @as(i64, @intCast(tsec.address));
                            }
                            var stub_slot: usize = 0;
                            if (target == .import or target == .weak_zero) {
                                stub_slot = try self.getOrAddStub(target);
                            }
                            try self.sites.append(self.scratch, .{
                                .object_index = obj_idx,
                                .section_index = cur.section_index,
                                .atom_index = site_loc.atom_index,
                                .offset_in_atom = site_loc.offset_in_atom,
                                .kind = .x86_pcrel32,
                                .target = target,
                                .addend = emb - trail,
                                .stub_slot = stub_slot,
                            });
                        },
                        x86_reloc_got_load, x86_reloc_got => {
                            if (!cur.pc_relative or cur.length != 2) return error.UnsupportedRelocation;
                            if (at + 4 > sec_data.len) return error.InvalidRange;
                            const emb: i64 = std.mem.readInt(i32, sec_data[at..][0..4], .little);
                            const got_slot = try self.getOrAddGotCell(target);
                            try self.sites.append(self.scratch, .{
                                .object_index = obj_idx,
                                .section_index = cur.section_index,
                                .atom_index = site_loc.atom_index,
                                .offset_in_atom = site_loc.offset_in_atom,
                                .kind = .x86_got_pcrel32,
                                .target = target,
                                .addend = emb,
                                .got_slot = got_slot,
                            });
                        },
                        x86_reloc_tlv => {
                            if (!cur.pc_relative or cur.length != 2) return error.UnsupportedRelocation;
                            if (at + 4 > sec_data.len) return error.InvalidRange;
                            const emb: i64 = std.mem.readInt(i32, sec_data[at..][0..4], .little);
                            try self.sites.append(self.scratch, .{
                                .object_index = obj_idx,
                                .section_index = cur.section_index,
                                .atom_index = site_loc.atom_index,
                                .offset_in_atom = site_loc.offset_in_atom,
                                .kind = .x86_tlv_pcrel32,
                                .target = target,
                                .addend = emb,
                            });
                        },
                        else => {
                            if (self.options.diagnostics) |diagnostics| {
                                diagnostics.recordUnsupportedRelocation(obj.name, sec.name, "", cur.kind);
                            }
                            return error.UnsupportedRelocation;
                        },
                    }
                    continue;
                }

                switch (cur.kind) {
                    reloc_unsigned => {
                        const sec_data = try sectionBytes(obj.bytes, sec);
                        const at = std.math.cast(usize, site_off) orelse return error.InvalidRange;
                        if (cur.length == 2) {
                            if (at + 4 > sec_data.len) return error.InvalidRange;
                            var emb: i64 = std.mem.readInt(i32, sec_data[at..][0..4], .little);
                            var resolved_target = target;
                            var extra_addend: i64 = emb + addend;
                            if (!cur.external) {
                                const tsec = obj.object.sections[cur.symbol_number - 1];
                                emb = @as(i64, @intCast(std.mem.readInt(u32, sec_data[at..][0..4], .little))) - @as(i64, @intCast(tsec.address));
                                if (emb >= 0 and @as(u64, @intCast(emb)) <= tsec.size) {
                                    resolved_target = try self.resolveLocalSectionTargetAt(obj_idx, cur.symbol_number, @intCast(emb));
                                    extra_addend = addend;
                                } else {
                                    extra_addend = emb + addend;
                                }
                            }
                            try self.sites.append(self.scratch, .{
                                .object_index = obj_idx,
                                .section_index = cur.section_index,
                                .atom_index = site_loc.atom_index,
                                .offset_in_atom = site_loc.offset_in_atom,
                                .kind = .unsigned32,
                                .target = resolved_target,
                                .addend = extra_addend,
                            });
                        } else if (cur.length == 3) {
                            if (at + 8 > sec_data.len) return error.InvalidRange;
                            var emb = std.mem.readInt(i64, sec_data[at..][0..8], .little);
                            var resolved_target = target;
                            var extra_addend: i64 = emb + addend;
                            if (!cur.external) {
                                const tsec = obj.object.sections[cur.symbol_number - 1];
                                const raw_u64 = std.mem.readInt(u64, sec_data[at..][0..8], .little);
                                emb = @intCast(if (raw_u64 >= tsec.address) raw_u64 - tsec.address else raw_u64);
                                if (emb >= 0 and @as(u64, @intCast(emb)) <= tsec.size) {
                                    resolved_target = try self.resolveLocalSectionTargetAt(obj_idx, cur.symbol_number, @intCast(emb));
                                    extra_addend = addend;
                                } else {
                                    extra_addend = emb + addend;
                                }
                            }
                            const is_tlv_off = (sec.flags & 0xff) == s_thread_local_variables and (site_off % tlv_descriptor_bytes == 16);
                            try self.sites.append(self.scratch, .{
                                .object_index = obj_idx,
                                .section_index = cur.section_index,
                                .atom_index = site_loc.atom_index,
                                .offset_in_atom = site_loc.offset_in_atom,
                                .kind = .unsigned64,
                                .target = resolved_target,
                                .addend = extra_addend,
                                .is_tlv_offset_slot = is_tlv_off,
                            });
                        } else {
                            return error.UnsupportedRelocation;
                        }
                    },
                    reloc_branch26 => {
                        var stub_slot: usize = 0;
                        if (target == .import or target == .weak_zero) {
                            stub_slot = try self.getOrAddStub(target);
                        }
                        try self.sites.append(self.scratch, .{
                            .object_index = obj_idx,
                            .section_index = cur.section_index,
                            .atom_index = site_loc.atom_index,
                            .offset_in_atom = site_loc.offset_in_atom,
                            .kind = .branch,
                            .target = target,
                            .addend = addend,
                            .stub_slot = stub_slot,
                        });
                    },
                    reloc_page21 => {
                        var effective_addend = addend;
                        if (!cur.external) {
                            const sec_data = try sectionBytes(obj.bytes, sec);
                            const insn = macho.fixup.word(sec_data, @intCast(site_off));
                            const imm21: i21 = @bitCast(@as(u21, @intCast(((insn >> 5) & 0x7ffff) << 2 | ((insn >> 29) & 3))));
                            if (imm21 != 0 and addend == 0) {
                                effective_addend = @as(i64, imm21) * 4096;
                            }
                        }
                        try self.sites.append(self.scratch, .{
                            .object_index = obj_idx,
                            .section_index = cur.section_index,
                            .atom_index = site_loc.atom_index,
                            .offset_in_atom = site_loc.offset_in_atom,
                            .kind = .page,
                            .target = target,
                            .addend = effective_addend,
                        });
                    },
                    reloc_pageoff12 => {
                        var effective_addend = addend;
                        if (!cur.external and addend == 0) {
                            const sec_data = try sectionBytes(obj.bytes, sec);
                            const insn = macho.fixup.word(sec_data, @intCast(site_off));
                            effective_addend = @intCast(extractPageOffsetAddend(insn));
                        }
                        try self.sites.append(self.scratch, .{
                            .object_index = obj_idx,
                            .section_index = cur.section_index,
                            .atom_index = site_loc.atom_index,
                            .offset_in_atom = site_loc.offset_in_atom,
                            .kind = .page_offset,
                            .target = target,
                            .addend = effective_addend,
                        });
                    },
                    reloc_got_load_page21 => {
                        const got_slot = try self.getOrAddGotCell(target);
                        try self.sites.append(self.scratch, .{
                            .object_index = obj_idx,
                            .section_index = cur.section_index,
                            .atom_index = site_loc.atom_index,
                            .offset_in_atom = site_loc.offset_in_atom,
                            .kind = .got_page,
                            .target = target,
                            .got_slot = got_slot,
                        });
                    },
                    reloc_got_load_pageoff12 => {
                        const got_slot = try self.getOrAddGotCell(target);
                        try self.sites.append(self.scratch, .{
                            .object_index = obj_idx,
                            .section_index = cur.section_index,
                            .atom_index = site_loc.atom_index,
                            .offset_in_atom = site_loc.offset_in_atom,
                            .kind = .got_page_offset,
                            .target = target,
                            .got_slot = got_slot,
                        });
                    },
                    reloc_pointer_to_got => {
                        const got_slot = try self.getOrAddGotCell(target);
                        try self.sites.append(self.scratch, .{
                            .object_index = obj_idx,
                            .section_index = cur.section_index,
                            .atom_index = site_loc.atom_index,
                            .offset_in_atom = site_loc.offset_in_atom,
                            .kind = if (cur.pc_relative and cur.length == 2) .pointer_to_got_pcrel32 else .pointer_to_got_abs64,
                            .target = target,
                            .got_slot = got_slot,
                        });
                    },
                    reloc_tlvp_load_page21 => {
                        try self.sites.append(self.scratch, .{
                            .object_index = obj_idx,
                            .section_index = cur.section_index,
                            .atom_index = site_loc.atom_index,
                            .offset_in_atom = site_loc.offset_in_atom,
                            .kind = .tlvp_page,
                            .target = target,
                            .addend = addend,
                        });
                    },
                    reloc_tlvp_load_pageoff12 => {
                        try self.sites.append(self.scratch, .{
                            .object_index = obj_idx,
                            .section_index = cur.section_index,
                            .atom_index = site_loc.atom_index,
                            .offset_in_atom = site_loc.offset_in_atom,
                            .kind = .tlvp_page_offset,
                            .target = target,
                            .addend = addend,
                        });
                    },
                    else => {
                        if (self.options.diagnostics) |diagnostics| {
                            diagnostics.recordUnsupportedRelocation(obj.name, sec.name, "", cur.kind);
                        }
                        return error.UnsupportedRelocation;
                    },
                }
            }
        }
    }

    fn deadStripAtoms(self: *LinkState) Error!void {
        const AtomRef = struct {
            obj: usize,
            atom: usize,
        };
        const obj_bases = try self.scratch.alloc(usize, self.objects.items.len);
        var total_atoms: usize = 0;
        for (self.objects.items, 0..) |*obj, obj_idx| {
            obj_bases[obj_idx] = total_atoms;
            total_atoms += obj.atoms.atoms.len;
            obj.live_atoms = try self.scratch.alloc(bool, obj.atoms.atoms.len);
            @memset(obj.live_atoms, false);
        }

        const counts = try self.scratch.alloc(usize, total_atoms + 1);
        @memset(counts, 0);
        for (self.sites.items) |site| {
            counts[obj_bases[site.object_index] + site.atom_index + 1] += 1;
        }
        for (1..counts.len) |i| counts[i] += counts[i - 1];
        const site_order = try self.scratch.alloc(usize, self.sites.items.len);
        const cursors = try self.scratch.dupe(usize, counts[0..total_atoms]);
        for (self.sites.items, 0..) |site, site_idx| {
            const flat = obj_bases[site.object_index] + site.atom_index;
            site_order[cursors[flat]] = site_idx;
            cursors[flat] += 1;
        }

        var pending: std.ArrayListUnmanaged(AtomRef) = .empty;
        try pending.ensureTotalCapacity(self.scratch, total_atoms);

        const markAtom = struct {
            fn mark(objects: []LoadedObject, q: *std.ArrayListUnmanaged(AtomRef), obj_idx: usize, atom_idx: usize) void {
                if (obj_idx >= objects.len) return;
                const live = objects[obj_idx].live_atoms;
                if (atom_idx >= live.len or live[atom_idx]) return;
                live[atom_idx] = true;
                q.appendAssumeCapacity(.{ .obj = obj_idx, .atom = atom_idx });
            }
        }.mark;

        switch (self.entry_def) {
            .section => |s| markAtom(self.objects.items, &pending, s.object_index, s.atom_index),
            else => {},
        }

        for (self.objects.items, 0..) |obj, obj_idx| {
            for (obj.atoms.atoms, 0..) |atom, atom_idx| {
                const sec = obj.object.sections[atom.section_index];
                const sec_type = sec.flags & 0xff;
                if (sec_type == s_mod_init_func_pointers or
                    sec_type == s_mod_term_func_pointers or
                    sec_type == s_thread_local_variables or
                    (sec.flags & s_attr_no_dead_strip) != 0)
                {
                    markAtom(self.objects.items, &pending, obj_idx, atom_idx);
                }
            }
            for (obj.object.symbols) |sym| {
                if ((sym.kind & n_stab) != 0) continue;
                if ((sym.kind & n_type_mask) != n_sect) continue;
                if (sym.section_index == 0 or sym.section_index > obj.object.sections.len) continue;
                const keep_sym = (sym.desc & n_no_dead_strip) != 0 or
                    (self.options.export_dynamic and sym.external and (sym.kind & n_pext) == 0);
                if (!keep_sym) continue;
                const sec_idx: usize = @intCast(sym.section_index - 1);
                const sec = obj.object.sections[sec_idx];
                if (skipInputSection(sec)) continue;
                const offset = if (sym.value >= sec.address) sym.value - sec.address else sym.value;
                if (obj.atoms.findAtom(sec_idx, offset)) |loc| {
                    markAtom(self.objects.items, &pending, obj_idx, loc.atom_index);
                }
            }
        }

        var head: usize = 0;
        while (head < pending.items.len) : (head += 1) {
            const cur = pending.items[head];
            const flat = obj_bases[cur.obj] + cur.atom;
            for (site_order[counts[flat]..counts[flat + 1]]) |site_idx| {
                const site = self.sites.items[site_idx];
                switch (site.target) {
                    .defined => |def| switch (def) {
                        .section => |s| markAtom(self.objects.items, &pending, s.object_index, s.atom_index),
                        else => {},
                    },
                    else => {},
                }
                if (site.sub_target) |sub| {
                    switch (sub) {
                        .defined => |def| switch (def) {
                            .section => |s| markAtom(self.objects.items, &pending, s.object_index, s.atom_index),
                            else => {},
                        },
                        else => {},
                    }
                }
            }
        }

        var write_idx: usize = 0;
        for (self.sites.items) |site| {
            if (!self.objects.items[site.object_index].isAtomLive(site.atom_index)) continue;
            self.sites.items[write_idx] = site;
            write_idx += 1;
        }
        self.sites.items.len = write_idx;

        self.got_cells.clearRetainingCapacity();
        self.got_index.clearRetainingCapacity();
        self.stubs.clearRetainingCapacity();
        self.stub_by_got.clearRetainingCapacity();
        for (self.sites.items) |*site| {
            switch (site.kind) {
                .got_page, .got_page_offset, .pointer_to_got_pcrel32, .pointer_to_got_abs64, .x86_got_pcrel32 => {
                    site.got_slot = try self.getOrAddGotCell(site.target);
                },
                .branch, .x86_branch, .x86_pcrel32 => {
                    if (site.target == .import or site.target == .weak_zero) {
                        site.stub_slot = try self.getOrAddStub(site.target);
                    }
                },
                else => {},
            }
        }
    }

    fn findOrCreateOutSection(self: *LinkState, seg: SegKind, seg_name: []const u8, name: []const u8, flags: u32, align_shift: u32, zerofill: bool) Error!usize {
        for (self.out_sections.items, 0..) |*existing, idx| {
            if (existing.seg == seg and std.mem.eql(u8, existing.name, name)) {
                existing.alignment_shift = @max(existing.alignment_shift, align_shift);
                return idx;
            }
        }
        const idx = self.out_sections.items.len;
        try self.out_sections.append(self.scratch, .{
            .seg = seg,
            .segment_name = seg_name,
            .name = name,
            .flags = sanitizeSectionFlags(flags, seg, name),
            .alignment_shift = align_shift,
            .zerofill = zerofill,
        });
        return idx;
    }

    fn assignLayout(self: *LinkState) Error!void {
        _ = try self.ensureLoadDylib(libsystem_install_name);

        self.text_sec_idx = try self.findOrCreateOutSection(.text, "__TEXT", "__text", s_attr_text_code, 4, false);
        if (self.stubs.items.len != 0) {
            self.stubs_sec_idx = try self.findOrCreateOutSection(.text, "__TEXT", "__stubs", s_attr_text_code, if (self.isX86_64()) 1 else 2, false);
        }
        if (self.got_cells.items.len != 0) {
            self.got_sec_idx = try self.findOrCreateOutSection(.data_const, "__DATA_CONST", "__got", s_regular, 3, false);
        }

        for (self.objects.items) |*obj| {
            obj.atom_placements = try self.scratch.alloc(SectionPlacement, obj.atoms.atoms.len);
            for (obj.atoms.atoms, 0..) |atom, atom_idx| {
                if (!obj.isAtomLive(atom_idx)) continue;
                const sec = obj.object.sections[atom.section_index];
                const seg = classifySegment(sec);
                const seg_name: []const u8 = switch (seg) {
                    .text => "__TEXT",
                    .data_const => "__DATA_CONST",
                    .data => "__DATA",
                };
                const sec_type = sec.flags & 0xff;
                const zerofill = sec_type == s_zerofill or sec_type == s_thread_local_zerofill;
                const out_idx = try self.findOrCreateOutSection(seg, seg_name, sec.name, sec.flags, @min(sec.alignment_shift, 14), zerofill);
                const out_sec = &self.out_sections.items[out_idx];
                const aligned_off = try alignForward(out_sec.size, atom.alignment);
                obj.atom_placements[atom_idx] = .{
                    .output_section = out_idx,
                    .offset_in_output = aligned_off,
                    .reserved_size = atom.reserved_size,
                };
                out_sec.size = try checkedAdd(aligned_off, atom.reserved_size);
            }
        }

        if (self.stubs_sec_idx) |idx| {
            self.out_sections.items[idx].size = try checkedMul(self.stubs.items.len, self.stubBytes());
        }
        if (self.got_sec_idx) |idx| {
            self.out_sections.items[idx].size = try checkedMul(self.got_cells.items.len, 8);
        }
        if (self.commons.items.len != 0) {
            const idx = try self.findOrCreateOutSection(.data, "__DATA", "__common", s_zerofill, 3, true);
            self.common_sec_idx = idx;
            const out_sec = &self.out_sections.items[idx];
            for (self.commons.items) |*c| {
                const aligned_off = try alignForward(out_sec.size, c.alignment);
                c.offset_in_common = aligned_off;
                out_sec.size = try checkedAdd(aligned_off, c.size);
                const shift: u32 = @intCast(@ctz(c.alignment));
                out_sec.alignment_shift = @max(out_sec.alignment_shift, shift);
            }
        }

        for (self.out_sections.items, 0..) |sec, idx| {
            const stype = sec.flags & 0xff;
            if (stype == s_thread_local_variables and sec.size != 0) self.thread_vars_sec_idx = idx;
            if (stype == s_thread_local_regular and sec.size != 0) self.thread_data_sec_idx = idx;
            if (stype == s_thread_local_zerofill and sec.size != 0) self.thread_bss_sec_idx = idx;
        }

        var text_order: std.ArrayListUnmanaged(usize) = .empty;
        var data_const_order: std.ArrayListUnmanaged(usize) = .empty;
        var data_order: std.ArrayListUnmanaged(usize) = .empty;

        try text_order.append(self.scratch, self.text_sec_idx);
        if (self.stubs_sec_idx) |idx| try text_order.append(self.scratch, idx);
        for (self.out_sections.items, 0..) |sec, idx| {
            if (sec.seg != .text or idx == self.text_sec_idx or (self.stubs_sec_idx != null and idx == self.stubs_sec_idx.?)) continue;
            if (sec.size == 0) continue;
            try text_order.append(self.scratch, idx);
        }

        if (self.got_sec_idx) |idx| try data_const_order.append(self.scratch, idx);
        for (self.out_sections.items, 0..) |sec, idx| {
            if (sec.seg != .data_const or (self.got_sec_idx != null and idx == self.got_sec_idx.?)) continue;
            if (sec.size == 0) continue;
            try data_const_order.append(self.scratch, idx);
        }

        for (self.out_sections.items, 0..) |sec, idx| {
            if (sec.seg != .data or sec.zerofill or sec.size == 0) continue;
            if (self.thread_data_sec_idx != null and idx == self.thread_data_sec_idx.?) continue;
            try data_order.append(self.scratch, idx);
        }
        if (self.thread_data_sec_idx) |idx| try data_order.append(self.scratch, idx);
        if (self.thread_bss_sec_idx) |idx| try data_order.append(self.scratch, idx);
        for (self.out_sections.items, 0..) |sec, idx| {
            if (sec.seg != .data or !sec.zerofill or sec.size == 0) continue;
            if (self.thread_bss_sec_idx != null and idx == self.thread_bss_sec_idx.?) continue;
            try data_order.append(self.scratch, idx);
        }

        self.has_data_const = data_const_order.items.len != 0;
        self.has_data = data_order.items.len != 0;

        var next_seg_index: u8 = 2;
        if (self.has_data_const) {
            self.data_const_seg_index = next_seg_index;
            next_seg_index += 1;
        }
        if (self.has_data) {
            self.data_seg_index = next_seg_index;
            next_seg_index += 1;
        }

        var next_ordinal: u8 = 1;
        for (text_order.items) |idx| {
            self.out_sections.items[idx].ordinal = next_ordinal;
            next_ordinal += 1;
        }
        for (data_const_order.items) |idx| {
            self.out_sections.items[idx].ordinal = next_ordinal;
            next_ordinal += 1;
        }
        for (data_order.items) |idx| {
            self.out_sections.items[idx].ordinal = next_ordinal;
            next_ordinal += 1;
        }

        const seg_count: u32 = 3 + @as(u32, @intFromBool(self.has_data_const)) + @as(u32, @intFromBool(self.has_data));
        const total_out_secs: usize = text_order.items.len + data_const_order.items.len + data_order.items.len;
        const dylib_cmds: u32 = @intCast(self.load_dylibs.items.len);
        const rpath_cmds: u32 = @intCast(self.options.rpaths.len);

        var cmd_bytes: u64 = @as(u64, seg_count) * 72 + @as(u64, total_out_secs) * 80;
        cmd_bytes += macho.layout.Linkedit.command_bytes + 80 + 24 + 24 + 24 + 16;
        cmd_bytes += try alignedCommandBytes(12, dyld_path);
        for (self.load_dylibs.items) |name| cmd_bytes += try alignedCommandBytes(24, name);
        for (self.options.rpaths) |rpath| cmd_bytes += try alignedCommandBytes(12, rpath);

        self.commands_count = seg_count + 8 + dylib_cmds + rpath_cmds;
        self.commands_bytes = std.math.cast(u32, cmd_bytes) orelse return error.SectionLayoutOverflow;
        const header_end: u64 = 32 + cmd_bytes;

        var cursor = try alignForward(header_end, 16);
        for (text_order.items) |idx| {
            const sec = &self.out_sections.items[idx];
            const alignment = @as(u64, 1) << @intCast(sec.alignment_shift);
            cursor = try alignForward(cursor, alignment);
            sec.file_offset = cursor;
            sec.vmaddr = try checkedAdd(self.image_base, cursor);
            cursor = try checkedAdd(cursor, sec.size);
        }
        const page_size = self.pageBytes();
        self.text_seg_filesize = try alignForward(cursor, page_size);
        self.text_seg_vmsize = self.text_seg_filesize;

        var seg_fileoff = self.text_seg_filesize;
        var seg_vmaddr = try checkedAdd(self.image_base, self.text_seg_vmsize);

        if (self.has_data_const) {
            self.data_const_fileoff = seg_fileoff;
            self.data_const_vmaddr = seg_vmaddr;
            var dc_off = seg_fileoff;
            var dc_vm = seg_vmaddr;
            for (data_const_order.items) |idx| {
                const sec = &self.out_sections.items[idx];
                const alignment = @as(u64, 1) << @intCast(sec.alignment_shift);
                dc_off = try alignForward(dc_off, alignment);
                dc_vm = try alignForward(dc_vm, alignment);
                sec.file_offset = dc_off;
                sec.vmaddr = dc_vm;
                dc_off = try checkedAdd(dc_off, sec.size);
                dc_vm = try checkedAdd(dc_vm, sec.size);
            }
            self.data_const_filesize = try alignForward(dc_off - self.data_const_fileoff, page_size);
            self.data_const_vmsize = self.data_const_filesize;
            seg_fileoff = try checkedAdd(seg_fileoff, self.data_const_filesize);
            seg_vmaddr = try checkedAdd(seg_vmaddr, self.data_const_vmsize);
        }

        if (self.has_data) {
            self.data_fileoff = seg_fileoff;
            self.data_vmaddr = seg_vmaddr;
            var d_file = seg_fileoff;
            var d_vm = seg_vmaddr;
            var seen_zerofill = false;
            for (data_order.items) |idx| {
                const sec = &self.out_sections.items[idx];
                const alignment = @as(u64, 1) << @intCast(sec.alignment_shift);
                if (!sec.zerofill) {
                    d_file = try alignForward(d_file, alignment);
                    d_vm = try alignForward(d_vm, alignment);
                    sec.file_offset = d_file;
                    sec.vmaddr = d_vm;
                    d_file = try checkedAdd(d_file, sec.size);
                    d_vm = try checkedAdd(d_vm, sec.size);
                } else {
                    if (!seen_zerofill) seen_zerofill = true;
                    d_vm = try alignForward(d_vm, alignment);
                    sec.file_offset = 0;
                    sec.vmaddr = d_vm;
                    d_vm = try checkedAdd(d_vm, sec.size);
                }
            }
            if (self.thread_data_sec_idx) |idx| {
                self.thread_template_vmaddr = self.out_sections.items[idx].vmaddr;
            } else if (self.thread_bss_sec_idx) |idx| {
                self.thread_template_vmaddr = self.out_sections.items[idx].vmaddr;
            }
            self.data_filesize = try alignForward(d_file - self.data_fileoff, page_size);
            self.data_vmsize = try alignForward(d_vm - self.data_vmaddr, page_size);
            seg_fileoff = try checkedAdd(seg_fileoff, self.data_filesize);
            seg_vmaddr = try checkedAdd(seg_vmaddr, self.data_vmsize);
        }

        self.linkedit_fileoff = seg_fileoff;
        self.linkedit_vmaddr = seg_vmaddr;

        self.text_order_saved = text_order.items;
        self.data_const_order_saved = data_const_order.items;
        self.data_order_saved = data_order.items;
    }

    fn defVmaddr(self: *const LinkState, def: DefKind) Error!u64 {
        return switch (def) {
            .section => |s| {
                const placement = self.objects.items[s.object_index].atom_placements[s.atom_index];
                const out_sec = self.out_sections.items[placement.output_section];
                return try checkedAdd(out_sec.vmaddr, try checkedAdd(placement.offset_in_output, s.offset_in_atom));
            },
            .absolute => |val| val,
            .common => |idx| {
                const c = self.commons.items[idx];
                const out_sec = self.out_sections.items[self.common_sec_idx.?];
                return try checkedAdd(out_sec.vmaddr, c.offset_in_common);
            },
            .image_base => self.image_base,
        };
    }

    fn defOrdinal(self: *const LinkState, def: DefKind) u8 {
        return switch (def) {
            .section => |s| {
                const placement = self.objects.items[s.object_index].atom_placements[s.atom_index];
                return self.out_sections.items[placement.output_section].ordinal;
            },
            .absolute => 0,
            .common => self.out_sections.items[self.common_sec_idx.?].ordinal,
            .image_base => 1,
        };
    }

    fn gotCellVmaddr(self: *const LinkState, slot: usize) u64 {
        return self.out_sections.items[self.got_sec_idx.?].vmaddr + @as(u64, slot) * 8;
    }

    fn stubVmaddr(self: *const LinkState, slot: usize) u64 {
        return self.out_sections.items[self.stubs_sec_idx.?].vmaddr + @as(u64, slot) * self.stubBytes();
    }

    fn buildSymbolAndFixupTables(self: *LinkState) Error!void {
        var fixups: std.ArrayListUnmanaged(FixupEntry) = .empty;
        try fixups.ensureTotalCapacity(self.scratch, self.got_cells.items.len);

        if (self.got_sec_idx) |got_idx| {
            const got_sec = self.out_sections.items[got_idx];
            const base_off = got_sec.vmaddr - self.data_const_vmaddr;
            for (self.got_cells.items, 0..) |cell, slot| {
                const seg_off = base_off + @as(u64, slot) * 8;
                switch (cell.target) {
                    .defined => |def| {
                        if (def != .absolute) {
                            try fixups.append(self.scratch, .{
                                .seg_index = self.data_const_seg_index,
                                .seg_offset = seg_off,
                                .kind = .rebase,
                            });
                        }
                    },
                    .import => |imp_idx| {
                        try fixups.append(self.scratch, .{
                            .seg_index = self.data_const_seg_index,
                            .seg_offset = seg_off,
                            .kind = .{ .bind = .{ .import_index = imp_idx, .addend = 0 } },
                        });
                    },
                    .weak_zero => {},
                }
            }
        }

        for (self.sites.items) |site| {
            if (site.kind != .unsigned64 and site.kind != .pointer_to_got_abs64) continue;
            if (site.is_tlv_offset_slot) continue;
            const placement = self.objects.items[site.object_index].atom_placements[site.atom_index];
            const out_sec = self.out_sections.items[placement.output_section];
            if (out_sec.seg == .text) continue;
            const seg_idx = if (out_sec.seg == .data_const) self.data_const_seg_index else self.data_seg_index;
            const seg_base = if (out_sec.seg == .data_const) self.data_const_vmaddr else self.data_vmaddr;
            const site_vm = out_sec.vmaddr + placement.offset_in_output + site.offset_in_atom;
            const seg_off = site_vm - seg_base;

            if (site.kind == .pointer_to_got_abs64) {
                try fixups.append(self.scratch, .{
                    .seg_index = seg_idx,
                    .seg_offset = seg_off,
                    .kind = .rebase,
                });
                continue;
            }
            switch (site.target) {
                .defined => |def| {
                    if (def != .absolute) {
                        try fixups.append(self.scratch, .{
                            .seg_index = seg_idx,
                            .seg_offset = seg_off,
                            .kind = .rebase,
                        });
                    }
                },
                .import => |imp_idx| {
                    try fixups.append(self.scratch, .{
                        .seg_index = seg_idx,
                        .seg_offset = seg_off,
                        .kind = .{ .bind = .{ .import_index = imp_idx, .addend = site.addend } },
                    });
                },
                .weak_zero => {},
            }
        }

        std.mem.sort(FixupEntry, fixups.items, {}, struct {
            fn less(_: void, a: FixupEntry, b: FixupEntry) bool {
                if (a.seg_index != b.seg_index) return a.seg_index < b.seg_index;
                return a.seg_offset < b.seg_offset;
            }
        }.less);

        var has_rebase = false;
        for (fixups.items) |f| {
            if (f.kind == .rebase) {
                if (!has_rebase) {
                    try self.rebases.append(self.scratch, 0x11);
                    has_rebase = true;
                }
                try self.rebases.append(self.scratch, 0x20 | f.seg_index);
                try macho.fixup.appendUleb(self.scratch, &self.rebases, f.seg_offset);
                try self.rebases.append(self.scratch, 0x51);
            }
        }
        if (has_rebase) try self.rebases.append(self.scratch, 0);

        var has_bind = false;
        var last_addend: i64 = 0;
        for (fixups.items) |f| {
            switch (f.kind) {
                .bind => |b| {
                    has_bind = true;
                    const imp = self.imports.items[b.import_index];
                    if (imp.dylib_ordinal <= 15) {
                        try self.binds.append(self.scratch, 0x10 | @as(u8, @intCast(imp.dylib_ordinal)));
                    } else {
                        try self.binds.append(self.scratch, 0x20);
                        try macho.fixup.appendUleb(self.scratch, &self.binds, imp.dylib_ordinal);
                    }
                    const sym_flag: u8 = if (imp.weak_import) 0x41 else 0x40;
                    try self.binds.append(self.scratch, sym_flag);
                    try self.binds.appendSlice(self.scratch, imp.name);
                    try self.binds.append(self.scratch, 0);
                    try self.binds.append(self.scratch, 0x51);
                    if (b.addend != last_addend) {
                        try self.binds.append(self.scratch, 0x60);
                        try appendSleb(self.scratch, &self.binds, b.addend);
                        last_addend = b.addend;
                    }
                    try self.binds.append(self.scratch, 0x70 | f.seg_index);
                    try macho.fixup.appendUleb(self.scratch, &self.binds, f.seg_offset);
                    try self.binds.append(self.scratch, 0x90);
                },
                .rebase => {},
            }
        }
        if (has_bind) try self.binds.append(self.scratch, 0);

        var live_imports: []bool = &.{};
        if (self.options.gc_sections and self.imports.items.len != 0) {
            live_imports = try self.scratch.alloc(bool, self.imports.items.len);
            @memset(live_imports, false);
            for (self.got_cells.items) |cell| {
                if (cell.target == .import) live_imports[cell.target.import] = true;
            }
            for (self.sites.items) |site| {
                if (site.target == .import) live_imports[site.target.import] = true;
            }
        }

        try self.out_syms.ensureTotalCapacity(self.scratch, (if (self.options.strip_all) @as(usize, 0) else self.definitions.count()) + self.imports.items.len);
        if (macho.relink.keepLocals(self.options)) {
            for (self.objects.items, 0..) |obj, obj_idx| {
                for (obj.object.symbols) |sym| {
                    if (!macho.relink.isLocalSectionSymbol(sym)) continue;
                    const def = try obj.sectionDef(obj_idx, sym) orelse continue;
                    if (!obj.isAtomLive(def.section.atom_index)) continue;
                    try self.out_syms.append(self.scratch, .{
                        .name = sym.name,
                        .str_offset = 0,
                        .n_type = n_sect,
                        .n_sect = self.defOrdinal(def),
                        .n_desc = sym.desc,
                        .n_value = try self.defVmaddr(def),
                        .group = 0,
                    });
                }
            }
        }

        if (!self.options.strip_all) {
            var def_it = self.definitions.iterator();
            while (def_it.next()) |entry| {
                const name = entry.key_ptr.*;
                const def = entry.value_ptr.*;
                if (def.kind == .image_base) continue;
                if (def.kind == .section) {
                    const s = def.kind.section;
                    if (!self.objects.items[s.object_index].isAtomLive(s.atom_index)) continue;
                }
                const val = try self.defVmaddr(def.kind);
                const ord = self.defOrdinal(def.kind);
                const n_type: u8 = if (def.kind == .absolute)
                    (if (def.private_extern) n_abs | n_pext | n_ext else n_abs | n_ext)
                else
                    (if (def.private_extern) n_sect | n_pext | n_ext else n_sect | n_ext);
                const group: u8 = if (def.private_extern) 0 else 1;
                try self.out_syms.append(self.scratch, .{
                    .name = name,
                    .str_offset = 0,
                    .n_type = n_type,
                    .n_sect = ord,
                    .n_desc = if (def.weak) n_weak_def else 0,
                    .n_value = val,
                    .group = group,
                });
            }
        }

        for (self.imports.items, 0..) |imp, imp_idx| {
            if (live_imports.len != 0 and !live_imports[imp_idx]) continue;
            const desc: u16 = (@as(u16, imp.dylib_ordinal) << 8) | (if (imp.weak_import) n_weak_ref else 0);
            try self.out_syms.append(self.scratch, .{
                .name = imp.name,
                .str_offset = 0,
                .n_type = n_undf | n_ext,
                .n_sect = 0,
                .n_desc = desc,
                .n_value = 0,
                .group = 2,
            });
        }

        std.mem.sort(OutputSym, self.out_syms.items, {}, struct {
            fn less(_: void, a: OutputSym, b: OutputSym) bool {
                if (a.group != b.group) return a.group < b.group;
                return std.mem.lessThan(u8, a.name, b.name);
            }
        }.less);
        var strtab_bytes: usize = 1;
        for (self.out_syms.items) |sym| strtab_bytes += sym.name.len + 1;
        try self.strtab.ensureTotalCapacity(self.scratch, strtab_bytes);
        self.strtab.appendAssumeCapacity(0);
        for (self.out_syms.items) |*sym| {
            sym.str_offset = @intCast(self.strtab.items.len);
            self.strtab.appendSliceAssumeCapacity(sym.name);
            self.strtab.appendAssumeCapacity(0);
            self.sym_groups[sym.group] += 1;
        }

        self.linkedit = try macho.layout.Linkedit.place(self.linkedit_fileoff, self.rebases.items.len, self.binds.items.len, self.out_syms.items.len, self.strtab.items.len);
        const sig_offset = self.linkedit.signature;
        const sig_ident = self.options.macho_signature_identifier orelse "a.out";
        self.signature_plan = try macho.signature.Plan.init(sig_ident, sig_offset, self.text_seg_filesize);
        self.total_file_size = try checkedAdd(sig_offset, self.signature_plan.signature_bytes);
        self.linkedit_filesize = self.total_file_size - self.linkedit_fileoff;
        self.linkedit_vmsize = try alignForward(self.linkedit_filesize, self.pageBytes());
    }

    fn writeImage(self: *LinkState, out: []u8) Error!void {
        try self.writeHeaders(out);

        for (self.objects.items) |obj| {
            for (obj.atoms.atoms, 0..) |atom, atom_idx| {
                if (!obj.isAtomLive(atom_idx)) continue;
                const placement = obj.atom_placements[atom_idx];
                const out_sec = self.out_sections.items[placement.output_section];
                if (out_sec.zerofill or atom.size == 0) continue;
                const sec = obj.object.sections[atom.section_index];
                const sec_data = try sectionBytes(obj.bytes, sec);
                const start = std.math.cast(usize, atom.offset) orelse return error.InvalidRange;
                const len = std.math.cast(usize, atom.size) orelse return error.InvalidRange;
                if (start > sec_data.len or len > sec_data.len - start) return error.InvalidRange;
                const dst_off: usize = @intCast(out_sec.file_offset + placement.offset_in_output);
                @memcpy(out[dst_off..][0..len], sec_data[start..][0..len]);
            }
        }

        if (self.got_sec_idx) |got_idx| {
            const got_sec = self.out_sections.items[got_idx];
            for (self.got_cells.items, 0..) |cell, slot| {
                const off = got_sec.file_offset + @as(u64, slot) * 8;
                switch (cell.target) {
                    .defined => |def| put(u64, out, off, try self.defVmaddr(def)),
                    .import, .weak_zero => put(u64, out, off, 0),
                }
            }
        }

        if (self.stubs_sec_idx) |stubs_idx| {
            const stubs_sec = self.out_sections.items[stubs_idx];
            for (self.stubs.items, 0..) |got_slot, stub_idx| {
                if (self.isX86_64()) {
                    const stub_vm = stubs_sec.vmaddr + @as(u64, stub_idx) * x86_stub_bytes;
                    const stub_file: usize = @intCast(stubs_sec.file_offset + @as(u64, stub_idx) * x86_stub_bytes);
                    const delta: i128 = @as(i128, self.gotCellVmaddr(got_slot)) - @as(i128, stub_vm + x86_stub_bytes);
                    const disp = std.math.cast(i32, delta) orelse return error.RelocationOverflow;
                    out[stub_file] = 0xff;
                    out[stub_file + 1] = 0x25;
                    put(i32, out, stub_file + 2, disp);
                } else {
                    const stub_vm = stubs_sec.vmaddr + @as(u64, stub_idx) * macho.fixup.stub_bytes;
                    const stub_file: usize = @intCast(stubs_sec.file_offset + @as(u64, stub_idx) * macho.fixup.stub_bytes);
                    const words = try macho.fixup.stub(stub_vm, self.gotCellVmaddr(got_slot));
                    for (words, 0..) |word, i| macho.fixup.putWord(out, stub_file + i * 4, word);
                }
            }
        }

        try self.applySites(out);

        self.linkedit.writeTables(out, self.rebases.items, self.binds.items, self.strtab.items);
        for (self.out_syms.items, 0..) |sym, idx| {
            const off = self.linkedit.symbolOffset(idx);
            put(u32, out, off, sym.str_offset);
            out[off + 4] = sym.n_type;
            out[off + 5] = sym.n_sect;
            put(u16, out, off + 6, sym.n_desc);
            put(u64, out, off + 8, sym.n_value);
        }

        self.signature_plan.writeWithUuid(out, self.uuid_file_offset);
    }

    fn applySites(self: *const LinkState, out: []u8) Error!void {
        for (self.sites.items) |site| {
            const placement = self.objects.items[site.object_index].atom_placements[site.atom_index];
            const out_sec = self.out_sections.items[placement.output_section];
            if (out_sec.zerofill) continue;
            const file_off: usize = @intCast(out_sec.file_offset + placement.offset_in_output + site.offset_in_atom);
            const place_vm = out_sec.vmaddr + placement.offset_in_output + site.offset_in_atom;

            switch (site.kind) {
                .branch => {
                    const orig = macho.fixup.word(out, file_off);
                    const dest = switch (site.target) {
                        .defined => |def| try displaced(try self.defVmaddr(def), site.addend),
                        .import, .weak_zero => self.stubVmaddr(site.stub_slot),
                    };
                    macho.fixup.putWord(out, file_off, try macho.fixup.branch(orig, place_vm, dest));
                },
                .page => {
                    const orig = macho.fixup.word(out, file_off);
                    const def = switch (site.target) {
                        .defined => |d| d,
                        else => return error.UnsupportedRelocation,
                    };
                    const dest = try displaced(try self.defVmaddr(def), site.addend);
                    macho.fixup.putWord(out, file_off, try macho.fixup.page(orig, place_vm, dest));
                },
                .page_offset => {
                    const orig = macho.fixup.word(out, file_off);
                    const def = switch (site.target) {
                        .defined => |d| d,
                        else => return error.UnsupportedRelocation,
                    };
                    const dest = try displaced(try self.defVmaddr(def), site.addend);
                    macho.fixup.putWord(out, file_off, try macho.fixup.pageOffset(orig, dest));
                },
                .got_page => {
                    const orig = macho.fixup.word(out, file_off);
                    macho.fixup.putWord(out, file_off, try macho.fixup.page(orig, place_vm, self.gotCellVmaddr(site.got_slot)));
                },
                .got_page_offset => {
                    const orig = macho.fixup.word(out, file_off);
                    macho.fixup.putWord(out, file_off, try macho.fixup.cellOffset(orig, self.gotCellVmaddr(site.got_slot)));
                },
                .pointer_to_got_pcrel32 => {
                    const cell_vm = self.gotCellVmaddr(site.got_slot);
                    const delta: i128 = @as(i128, cell_vm) - @as(i128, place_vm);
                    const val = std.math.cast(i32, delta) orelse return error.RelocationOverflow;
                    put(i32, out, file_off, val);
                },
                .pointer_to_got_abs64 => {
                    put(u64, out, file_off, self.gotCellVmaddr(site.got_slot));
                },
                .tlvp_page => {
                    const orig = macho.fixup.word(out, file_off);
                    const def = switch (site.target) {
                        .defined => |d| d,
                        else => return error.UnsupportedRelocation,
                    };
                    const dest = try displaced(try self.defVmaddr(def), site.addend);
                    macho.fixup.putWord(out, file_off, try macho.fixup.page(orig, place_vm, dest));
                },
                .tlvp_page_offset => {
                    const orig = macho.fixup.word(out, file_off);
                    const def = switch (site.target) {
                        .defined => |d| d,
                        else => return error.UnsupportedRelocation,
                    };
                    const dest = try displaced(try self.defVmaddr(def), site.addend);
                    const patched = if (orig & 0x7fc0_0000 == 0x1100_0000)
                        try macho.fixup.pageOffset(orig, dest)
                    else
                        try macho.fixup.descriptorOffset(orig, dest);
                    macho.fixup.putWord(out, file_off, patched);
                },
                .unsigned32 => {
                    switch (site.target) {
                        .defined => |def| {
                            const val = try displaced(try self.defVmaddr(def), site.addend);
                            put(u32, out, file_off, @truncate(val));
                        },
                        .import, .weak_zero => put(u32, out, file_off, 0),
                    }
                },
                .unsigned64 => {
                    switch (site.target) {
                        .defined => |def| {
                            const dest = try displaced(try self.defVmaddr(def), site.addend);
                            if (site.is_tlv_offset_slot) {
                                if (dest < self.thread_template_vmaddr) return error.RelocationOverflow;
                                put(u64, out, file_off, dest - self.thread_template_vmaddr);
                            } else {
                                put(u64, out, file_off, dest);
                            }
                        },
                        .import, .weak_zero => put(u64, out, file_off, 0),
                    }
                },
                .subtractor32, .subtractor64 => {
                    const add_def = switch (site.target) {
                        .defined => |d| d,
                        else => return error.UnsupportedRelocation,
                    };
                    const sub_def = switch (site.sub_target orelse return error.InvalidObject) {
                        .defined => |d| d,
                        else => return error.UnsupportedRelocation,
                    };
                    const add_vm = try self.defVmaddr(add_def);
                    const sub_vm = try self.defVmaddr(sub_def);
                    const diff: i128 = @as(i128, add_vm) - @as(i128, sub_vm) + site.addend;
                    if (site.kind == .subtractor32) {
                        const val: i32 = std.math.cast(i32, diff) orelse return error.RelocationOverflow;
                        put(i32, out, file_off, val);
                    } else {
                        const val: i64 = std.math.cast(i64, diff) orelse return error.RelocationOverflow;
                        put(i64, out, file_off, val);
                    }
                },
                .x86_branch => {
                    const dest = switch (site.target) {
                        .defined => |def| try displaced(try self.defVmaddr(def), site.addend),
                        .import, .weak_zero => self.stubVmaddr(site.stub_slot),
                    };
                    const delta: i128 = @as(i128, dest) - @as(i128, place_vm + 4);
                    const val = std.math.cast(i32, delta) orelse return error.RelocationOverflow;
                    put(i32, out, file_off, val);
                },
                .x86_pcrel32 => {
                    const dest = switch (site.target) {
                        .defined => |def| try displaced(try self.defVmaddr(def), site.addend),
                        .import, .weak_zero => try displaced(self.stubVmaddr(site.stub_slot), site.addend),
                    };
                    const delta: i128 = @as(i128, dest) - @as(i128, place_vm + 4);
                    const val = std.math.cast(i32, delta) orelse return error.RelocationOverflow;
                    put(i32, out, file_off, val);
                },
                .x86_got_pcrel32 => {
                    const dest = try displaced(self.gotCellVmaddr(site.got_slot), site.addend);
                    const delta: i128 = @as(i128, dest) - @as(i128, place_vm + 4);
                    const val = std.math.cast(i32, delta) orelse return error.RelocationOverflow;
                    put(i32, out, file_off, val);
                },
                .x86_tlv_pcrel32 => {
                    const def = switch (site.target) {
                        .defined => |d| d,
                        else => return error.UnsupportedRelocation,
                    };
                    const dest = try displaced(try self.defVmaddr(def), site.addend);
                    if (file_off >= 2 and out[file_off - 2] == 0x8b) {
                        out[file_off - 2] = 0x8d;
                    }
                    const delta: i128 = @as(i128, dest) - @as(i128, place_vm + 4);
                    const val = std.math.cast(i32, delta) orelse return error.RelocationOverflow;
                    put(i32, out, file_off, val);
                },
            }
        }
    }

    fn writeHeaders(self: *LinkState, out: []u8) Error!void {
        var flags: u32 = mh_noundefs | mh_dyldlink | mh_twolevel | mh_pie;
        if (self.thread_vars_sec_idx != null) flags |= mh_has_tlv_descriptors;
        if (self.has_weak_bind) flags |= mh_binds_to_weak;

        put(u32, out, 0, std.macho.MH_MAGIC_64);
        if (self.isX86_64()) {
            put(u32, out, 4, @as(u32, @bitCast(std.macho.CPU_TYPE_X86_64)));
            put(u32, out, 8, std.macho.CPU_SUBTYPE_X86_64_ALL);
        } else {
            put(u32, out, 4, @as(u32, @bitCast(std.macho.CPU_TYPE_ARM64)));
            put(u32, out, 8, 0);
        }
        put(u32, out, 12, std.macho.MH_EXECUTE);
        put(u32, out, 16, self.commands_count);
        put(u32, out, 20, self.commands_bytes);
        put(u32, out, 24, flags);

        var cursor: usize = 32;
        writeSegment(out, cursor, "__PAGEZERO", 0, self.image_base, 0, 0, 0, 0, 0, 0);
        cursor += 72;

        writeSegment(out, cursor, "__TEXT", self.image_base, self.text_seg_vmsize, 0, self.text_seg_filesize, 5, 5, @intCast(self.text_order_saved.len), 0);
        cursor += 72;
        for (self.text_order_saved) |idx| {
            const sec = self.out_sections.items[idx];
            writeSection(out, cursor, sec.name, "__TEXT", sec.vmaddr, sec.size, sec.file_offset, sec.alignment_shift, sec.flags);
            cursor += 80;
        }

        if (self.has_data_const) {
            writeSegment(out, cursor, "__DATA_CONST", self.data_const_vmaddr, self.data_const_vmsize, self.data_const_fileoff, self.data_const_filesize, 3, 3, @intCast(self.data_const_order_saved.len), sg_read_only);
            cursor += 72;
            for (self.data_const_order_saved) |idx| {
                const sec = self.out_sections.items[idx];
                writeSection(out, cursor, sec.name, "__DATA_CONST", sec.vmaddr, sec.size, sec.file_offset, sec.alignment_shift, sec.flags);
                cursor += 80;
            }
        }

        if (self.has_data) {
            writeSegment(out, cursor, "__DATA", self.data_vmaddr, self.data_vmsize, self.data_fileoff, self.data_filesize, 3, 3, @intCast(self.data_order_saved.len), 0);
            cursor += 72;
            for (self.data_order_saved) |idx| {
                const sec = self.out_sections.items[idx];
                writeSection(out, cursor, sec.name, "__DATA", sec.vmaddr, sec.size, if (sec.zerofill) 0 else sec.file_offset, sec.alignment_shift, sec.flags);
                cursor += 80;
            }
        }

        writeSegment(out, cursor, "__LINKEDIT", self.linkedit_vmaddr, self.linkedit_vmsize, self.linkedit_fileoff, self.linkedit_filesize, 1, 1, 0, 0);
        cursor += 72;

        self.linkedit.writeCommands(out, cursor);
        cursor += macho.layout.Linkedit.command_bytes;
        writeCommand(out, cursor, 0x0b, 80);
        var sym_start: u32 = 0;
        for (self.sym_groups, 0..) |count, group| {
            put(u32, out, cursor + 8 + group * 8, sym_start);
            put(u32, out, cursor + 12 + group * 8, count);
            sym_start += count;
        }
        cursor += 80;

        cursor += writeStringCommand(out, cursor, 0x0e, 12, dyld_path);

        for (self.load_dylibs.items) |dylib_name| {
            const cmd_at = cursor;
            cursor += writeStringCommand(out, cursor, 0x0c, 24, dylib_name);
            put(u32, out, cmd_at + 16, 0x0001_0000);
            put(u32, out, cmd_at + 20, 0x0001_0000);
        }

        for (self.options.rpaths) |rpath| {
            cursor += writeStringCommand(out, cursor, 0x8000_001c, 12, rpath);
        }

        const entry_vm = try self.defVmaddr(self.entry_def);
        if (entry_vm < self.image_base) return error.MissingEntrySymbol;
        writeCommand(out, cursor, 0x8000_0028, 24);
        put(u64, out, cursor + 8, entry_vm - self.image_base);
        put(u64, out, cursor + 16, self.options.stack_size orelse 0);
        cursor += 24;

        writeCommand(out, cursor, 0x32, 24);
        put(u32, out, cursor + 8, 1);
        put(u32, out, cursor + 12, packVersion(self.options.macho_minimum_macos));
        put(u32, out, cursor + 16, packVersion(self.options.macho_sdk_version));
        cursor += 24;

        writeCommand(out, cursor, 0x1b, 24);
        self.uuid_file_offset = cursor + 8;
        cursor += 24;

        writeCommand(out, cursor, 0x1d, 16);
        put(u32, out, cursor + 8, self.signature_plan.code_limit);
        put(u32, out, cursor + 12, self.signature_plan.signature_bytes);
        cursor += 16;

        std.debug.assert(cursor == 32 + self.commands_bytes);
    }

    fn lookupDefinedForRelink(context: *const anyopaque, name: []const u8) ?macho.relink.ExternalDefInfo {
        const self: *const LinkState = @ptrCast(@alignCast(context));
        const def = self.definitions.get(name) orelse return null;
        const addr = self.defVmaddr(def.kind) catch return null;
        return .{
            .address = addr,
            .is_absolute = def.kind == .absolute,
        };
    }

    fn recordIncrementalManifest(self: *LinkState, manifest: *root.incremental.Builder) Error!void {
        const ExternalEntry = struct {
            name: []const u8,
            address: u64,
            is_absolute: bool,
        };
        var externals = try self.scratch.alloc(ExternalEntry, self.definitions.count());
        var ext_count: usize = 0;
        var def_it = self.definitions.iterator();
        while (def_it.next()) |entry| {
            externals[ext_count] = .{
                .name = entry.key_ptr.*,
                .address = try self.defVmaddr(entry.value_ptr.kind),
                .is_absolute = entry.value_ptr.kind == .absolute,
            };
            ext_count += 1;
        }
        std.mem.sort(ExternalEntry, externals[0..ext_count], {}, struct {
            fn less(_: void, a: ExternalEntry, b: ExternalEntry) bool {
                return std.mem.lessThan(u8, a.name, b.name);
            }
        }.less);
        for (externals[0..ext_count]) |ext| {
            try manifest.addExternalTarget(ext.name, ext.address, if (ext.is_absolute) 1 else 0);
        }

        const defined_lookup = macho.relink.DefinedLookup{
            .context = self,
            .lookup_fn = lookupDefinedForRelink,
        };

        for (self.objects.items, 0..) |obj, obj_idx| {
            if (obj.from_archive) continue;
            const link_hash = try macho.relink.linkageHashAlloc(
                self.scratch,
                obj.bytes,
                obj.object,
                obj.atoms,
                self.options,
                defined_lookup,
            );
            manifest.setInputLinkHash(obj.input_index, link_hash);

            const content_hashes = try macho.relink.atomContentHashesAlloc(
                self.scratch,
                obj.bytes,
                obj.object,
                obj.atoms,
            );

            const input_name_id = try manifest.internString(obj.name);
            for (obj.atoms.atoms, 0..) |atom, atom_idx| {
                const placement = obj.atom_placements[atom_idx];
                const out_sec = self.out_sections.items[placement.output_section];
                const address = try checkedAdd(out_sec.vmaddr, placement.offset_in_output);
                const file_offset: u64 = if (out_sec.zerofill) 0 else try checkedAdd(out_sec.file_offset, placement.offset_in_output);
                const file_size: u64 = if (out_sec.zerofill) 0 else atom.size;
                const out_name_id = try manifest.internString(out_sec.name);
                try manifest.addContributionWithIds(
                    input_name_id,
                    obj.input_index,
                    .section,
                    atom.name,
                    @intCast(atom_idx),
                    out_name_id,
                    address,
                    file_offset,
                    atom.size,
                    file_size,
                    content_hashes[atom_idx],
                    placement.reserved_size,
                    atom.alignment,
                );
            }

            try self.recordObjectRelocEntries(manifest, obj_idx, obj, defined_lookup);
        }
    }

    fn recordObjectRelocEntries(
        self: *LinkState,
        manifest: *root.incremental.Builder,
        obj_idx: usize,
        obj: LoadedObject,
        defined_lookup: macho.relink.DefinedLookup,
    ) Error!void {
        var tables: macho.relink.ObjectRelocTables = .{};
        var recorded_gots: u32 = 0;
        var recorded_stubs: u32 = 0;

        var reloc_idx: usize = 0;
        const relocs = obj.object.relocations;
        while (reloc_idx < relocs.len) : (reloc_idx += 1) {
            const rel = relocs[reloc_idx];
            if (rel.section_index >= obj.object.sections.len) return error.InvalidObject;
            if (skipInputSection(obj.object.sections[rel.section_index])) continue;
            var cur = rel;
            if (cur.kind == reloc_addend) {
                reloc_idx += 1;
                if (reloc_idx >= relocs.len) return error.UnsupportedRelocation;
                cur = relocs[reloc_idx];
            }
            if (cur.kind == reloc_subtractor) {
                reloc_idx += 1;
                if (reloc_idx >= relocs.len) return error.UnsupportedRelocation;
                continue;
            }
            const resolved = try macho.relink.resolveTargetKey(obj.object, obj.atoms, cur, defined_lookup);
            switch (cur.kind) {
                reloc_branch26 => {
                    if (resolved.is_import_or_weak) {
                        const target = if (cur.external)
                            try self.resolveSymbol(obj_idx, cur.symbol_number)
                        else
                            try self.resolveLocalSectionTarget(obj_idx, cur.symbol_number);
                        const global_got = self.got_index.get(GotKey.fromTarget(target)) orelse return error.InvalidObject;
                        const global_stub = self.stub_by_got.get(global_got) orelse return error.InvalidObject;
                        const local_got = try tables.ensureGot(self.scratch, resolved.key);
                        if (local_got == recorded_gots) {
                            try manifest.addGotEntry(obj.input_index, macho.relink.got_record_tag, local_got, "", self.gotCellVmaddr(global_got));
                            recorded_gots += 1;
                        }
                        const local_stub = try tables.ensureStub(self.scratch, resolved.key);
                        if (local_stub == recorded_stubs) {
                            try manifest.addGotEntry(obj.input_index, macho.relink.stub_record_tag, local_stub, "", self.stubVmaddr(global_stub));
                            recorded_stubs += 1;
                        }
                    }
                },
                reloc_got_load_page21, reloc_got_load_pageoff12, reloc_pointer_to_got => {
                    const target = if (cur.external)
                        try self.resolveSymbol(obj_idx, cur.symbol_number)
                    else
                        try self.resolveLocalSectionTarget(obj_idx, cur.symbol_number);
                    const global_got = self.got_index.get(GotKey.fromTarget(target)) orelse return error.InvalidObject;
                    const local_got = try tables.ensureGot(self.scratch, resolved.key);
                    if (local_got == recorded_gots) {
                        try manifest.addGotEntry(obj.input_index, macho.relink.got_record_tag, local_got, "", self.gotCellVmaddr(global_got));
                        recorded_gots += 1;
                    }
                },
                else => {},
            }
        }
    }
};

fn classifySegment(sec: macho.Section) SegKind {
    if (std.mem.eql(u8, sec.segment_name, "__TEXT")) return .text;
    if (std.mem.eql(u8, sec.segment_name, "__DATA_CONST")) return .data_const;
    const sec_type = sec.flags & 0xff;
    if (sec_type == s_mod_init_func_pointers or sec_type == s_mod_term_func_pointers) return .data_const;
    return .data;
}

fn sanitizeSectionFlags(flags: u32, seg: SegKind, name: []const u8) u32 {
    if (seg == .text and std.mem.eql(u8, name, "__text")) return s_attr_text_code;
    const sec_type = flags & 0xff;
    if (sec_type == s_coalesced) return s_regular;
    return flags & ~@as(u32, 0x0200_0000);
}

fn sectionBytes(bytes: []const u8, sec: macho.Section) Error![]const u8 {
    const start = std.math.cast(usize, sec.offset) orelse return error.InvalidRange;
    const len = std.math.cast(usize, sec.size) orelse return error.InvalidRange;
    if (start > bytes.len or len > bytes.len - start) return error.InvalidRange;
    return bytes[start..][0..len];
}

fn extractPageOffsetAddend(insn: u32) u64 {
    const imm12: u64 = (insn >> 10) & 0xfff;
    if (insn & 0x7fc0_0000 == 0x1100_0000) return imm12;
    if (insn & 0x3b00_0000 == 0x3900_0000) {
        const wide = insn & 0x0480_0000 == 0x0480_0000;
        const scale: u6 = if (wide) 4 else @intCast(insn >> 30);
        return imm12 << scale;
    }
    return 0;
}

fn appendSleb(allocator: Allocator, bytes: *std.ArrayListUnmanaged(u8), value: i64) Error!void {
    var remaining = value;
    while (true) {
        const byte: u8 = @truncate(@as(u64, @bitCast(remaining)) & 0x7f);
        remaining >>= 7;
        const sign_bit = (byte & 0x40) != 0;
        const done = (remaining == 0 and !sign_bit) or (remaining == -1 and sign_bit);
        try bytes.append(allocator, byte | (if (done) @as(u8, 0) else 0x80));
        if (done) return;
    }
}

fn packVersion(v: root.model.MachOExecutablePolicy.Version) u32 {
    return (@as(u32, v.major) << 16) | (@as(u32, v.minor) << 8) | v.patch;
}

fn displaced(address: u64, addend: i64) Error!u64 {
    const sum = @as(i128, address) + addend;
    return std.math.cast(u64, sum) orelse error.RelocationOverflow;
}

fn checkedAdd(a: u64, b: u64) Error!u64 {
    return std.math.add(u64, a, b) catch error.SectionLayoutOverflow;
}

fn checkedMul(a: u64, b: u64) Error!u64 {
    return std.math.mul(u64, a, b) catch error.SectionLayoutOverflow;
}

fn alignForward(value: u64, alignment: u64) Error!u64 {
    return (try checkedAdd(value, alignment - 1)) & ~(alignment - 1);
}

fn alignedCommandBytes(header: u64, name: []const u8) Error!u64 {
    return alignForward(try checkedAdd(header, try checkedAdd(name.len, 1)), 8);
}

fn put(comptime T: type, bytes: []u8, offset: anytype, value: T) void {
    const start: usize = @intCast(offset);
    std.mem.writeInt(T, bytes[start..][0..@sizeOf(T)], value, .little);
}

fn writeCommand(out: []u8, offset: usize, kind: u32, size: u32) void {
    put(u32, out, offset, kind);
    put(u32, out, offset + 4, size);
}

fn writeName(out: []u8, offset: usize, value: []const u8) void {
    const len = @min(value.len, 16);
    @memcpy(out[offset..][0..len], value[0..len]);
}

fn writeSegment(out: []u8, offset: usize, label: []const u8, vm: u64, vm_size: u64, file: u64, file_size: u64, maximum: u32, initial: u32, sections: u32, flags: u32) void {
    writeCommand(out, offset, 0x19, 72 + sections * 80);
    writeName(out, offset + 8, label);
    put(u64, out, offset + 24, vm);
    put(u64, out, offset + 32, vm_size);
    put(u64, out, offset + 40, file);
    put(u64, out, offset + 48, file_size);
    put(u32, out, offset + 56, maximum);
    put(u32, out, offset + 60, initial);
    put(u32, out, offset + 64, sections);
    put(u32, out, offset + 68, flags);
}

fn writeSection(out: []u8, offset: usize, label: []const u8, segment_label: []const u8, address: u64, size: u64, file: u64, alignment: u32, flags: u32) void {
    writeName(out, offset, label);
    writeName(out, offset + 16, segment_label);
    put(u64, out, offset + 32, address);
    put(u64, out, offset + 40, size);
    put(u32, out, offset + 48, @intCast(file));
    put(u32, out, offset + 52, alignment);
    put(u32, out, offset + 64, flags);
}

fn writeStringCommand(out: []u8, offset: usize, kind: u32, header: usize, value: []const u8) usize {
    const size = std.mem.alignForward(usize, header + value.len + 1, 8);
    writeCommand(out, offset, kind, @intCast(size));
    put(u32, out, offset + 8, @intCast(header));
    @memcpy(out[offset + header ..][0..value.len], value);
    return size;
}
