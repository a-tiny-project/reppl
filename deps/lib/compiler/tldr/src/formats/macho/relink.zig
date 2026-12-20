const std = @import("std");
const root = @import("../../root.zig");
const macho = @import("root.zig");

const Allocator = std.mem.Allocator;
const Error = root.Error;
const incremental = root.incremental;

const n_stab: u8 = std.macho.N_STAB;
const n_type_mask: u8 = std.macho.N_TYPE;
const n_abs: u8 = std.macho.N_ABS;
const n_sect: u8 = std.macho.N_SECT;
const n_weak_ref: u16 = 0x0040;
const n_alt_entry: u16 = 0x0200;

const s_regular: u32 = 0x0;
const s_zerofill: u32 = 0x1;
const s_cstring_literals: u32 = 0x2;
const s_mod_init_func_pointers: u32 = 0x9;
const s_mod_term_func_pointers: u32 = 0xa;
const s_coalesced: u32 = 0xb;
const s_thread_local_regular: u32 = 0x11;
const s_thread_local_zerofill: u32 = 0x12;
const s_thread_local_variables: u32 = 0x13;
const s_attr_debug: u32 = 0x0200_0000;
const s_attr_text_code: u32 = 0x8000_0400;
const tlv_descriptor_bytes: u64 = 24;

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

pub const got_record_tag = "__macho_got";
pub const stub_record_tag = "__macho_stub";

pub const Atom = struct {
    section_index: usize,
    offset: u64,
    size: u64,
    alignment: u64,
    reserved_size: u64,
    name: []const u8,
};

pub const AtomLocation = struct {
    atom_index: usize,
    offset_in_atom: u64,
};

pub const ObjectAtoms = struct {
    atoms: []Atom = &.{},
    section_first_atom: []usize = &.{},
    section_atom_count: []usize = &.{},

    pub fn deinit(self: *ObjectAtoms, allocator: Allocator) void {
        if (self.atoms.len != 0) allocator.free(self.atoms);
        if (self.section_first_atom.len != 0) allocator.free(self.section_first_atom);
        if (self.section_atom_count.len != 0) allocator.free(self.section_atom_count);
        self.* = .{};
    }

    pub fn sectionAtoms(self: ObjectAtoms, sec_idx: usize) []const Atom {
        const start = self.section_first_atom[sec_idx];
        const count = self.section_atom_count[sec_idx];
        return self.atoms[start..][0..count];
    }

    pub fn sectionSymbol(self: ObjectAtoms, obj: macho.Object, sym: macho.Symbol) Error!?AtomLocation {
        if (sym.section_index == 0 or sym.section_index > obj.sections.len) return error.InvalidObject;
        const sec_idx = sym.section_index - 1;
        const sec = obj.sections[sec_idx];
        if (skipInputSection(sec)) return null;
        const offset = if (sym.value >= sec.address) sym.value - sec.address else sym.value;
        return self.findAtom(sec_idx, offset) orelse return error.InvalidObject;
    }

    pub fn findAtom(self: ObjectAtoms, sec_idx: usize, sec_offset: u64) ?AtomLocation {
        if (sec_idx >= self.section_atom_count.len) return null;
        const start = self.section_first_atom[sec_idx];
        const count = self.section_atom_count[sec_idx];
        if (count == 0) return null;
        if (count == 1) {
            return .{
                .atom_index = start,
                .offset_in_atom = sec_offset - self.atoms[start].offset,
            };
        }
        var lo: usize = 0;
        var hi: usize = count;
        while (lo + 1 < hi) {
            const mid = lo + (hi - lo) / 2;
            if (self.atoms[start + mid].offset <= sec_offset) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        const atom_idx = start + lo;
        return .{
            .atom_index = atom_idx,
            .offset_in_atom = sec_offset - self.atoms[atom_idx].offset,
        };
    }
};

pub fn isBucketIncremental(options: root.LinkOptions) bool {
    return options.target.object_format == .macho and
        options.target.architecture == .aarch64 and
        options.output_kind == .executable and
        options.macho_executable == null and
        !options.gc_sections and
        !options.strip_all and
        options.incremental_mode != .off and
        options.incremental_reserve_strategy == .bucket;
}

pub fn keepLocals(options: root.LinkOptions) bool {
    return options.keep_local_symbols and !options.strip_all;
}

pub fn isLocalSectionSymbol(sym: macho.Symbol) bool {
    return !sym.external and
        sym.kind & (n_stab | n_type_mask) == n_sect and sym.name.len != 0;
}

pub fn skipInputSection(sec: macho.Section) bool {
    if (std.mem.eql(u8, sec.segment_name, "__LD")) return true;
    if (std.mem.eql(u8, sec.segment_name, "__DWARF")) return true;
    if ((sec.flags & s_attr_debug) != 0) return true;
    return false;
}

fn hasIndependentAtoms(sec: macho.Section) bool {
    if (sec.size == 0 or skipInputSection(sec)) return false;
    const sec_type = sec.flags & 0xff;
    switch (sec_type) {
        s_regular,
        s_zerofill,
        s_cstring_literals,
        s_coalesced,
        s_thread_local_regular,
        s_thread_local_zerofill,
        => {},
        else => return false,
    }
    if (std.mem.eql(u8, sec.name, "__eh_frame")) return false;
    if (std.mem.eql(u8, sec.name, "__unwind_info")) return false;
    if (std.mem.eql(u8, sec.name, "__gcc_except_tab")) return false;
    return true;
}

pub fn isBucketReservableSection(sec: macho.Section) bool {
    if (!hasIndependentAtoms(sec)) return false;
    if (sec.flags & 0xff != s_regular) return true;
    return std.mem.eql(u8, sec.name, "__text") or std.mem.eql(u8, sec.name, "__data") or std.mem.eql(u8, sec.name, "__const");
}

pub fn isSubsectionSplittableSection(sec: macho.Section) bool {
    if (!hasIndependentAtoms(sec)) return false;
    const sec_type = sec.flags & 0xff;
    return switch (sec_type) {
        s_regular, s_coalesced, s_zerofill => true,
        else => false,
    };
}

pub fn bucketReserveSizeForAtom(size: u64, alignment: u64, reservable: bool, options: root.LinkOptions) u64 {
    if (!isBucketIncremental(options) or !reservable or size == 0) return size;
    const min_align = @max(alignment, 1);
    const floor = @max(size, @max(options.incremental_reserve_quantum, min_align));
    const bucket = std.math.ceilPowerOfTwo(u64, floor) catch alignForwardU64(floor, min_align);
    return alignForwardU64(bucket, min_align);
}

pub fn bucketReserveSize(sec: macho.Section, options: root.LinkOptions) u64 {
    const alignment = @as(u64, 1) << @intCast(@min(sec.alignment_shift, 14));
    return bucketReserveSizeForAtom(sec.size, alignment, isBucketReservableSection(sec), options);
}

pub fn atomAlignment(sec: macho.Section, atom_offset: u64, options: root.LinkOptions) u64 {
    const sec_align: u64 = @as(u64, 1) << @intCast(@min(sec.alignment_shift, 14));
    const offset_align: u64 = if (atom_offset == 0)
        sec_align
    else
        @as(u64, 1) << @intCast(@min(@ctz(atom_offset), 14));
    const raw_align = @min(sec_align, offset_align);
    if (!isBucketIncremental(options)) return raw_align;
    const q = options.incremental_reserve_quantum;
    const q_pow2: u64 = if (q == 0) 1 else @as(u64, 1) << @intCast(63 - @clz(q));
    const floor_align = @min(sec_align, q_pow2);
    return @max(raw_align, floor_align);
}

pub fn buildObjectAtoms(
    allocator: Allocator,
    obj: macho.Object,
    options: root.LinkOptions,
) Error!ObjectAtoms {
    const sec_count = obj.sections.len;
    const first_atom = try allocator.alloc(usize, sec_count);
    errdefer allocator.free(first_atom);
    @memset(first_atom, 0);
    const atom_count = try allocator.alloc(usize, sec_count);
    errdefer allocator.free(atom_count);
    @memset(atom_count, 0);

    const can_split = (isBucketIncremental(options) or options.gc_sections) and obj.subsectionsViaSymbols();
    if (!can_split) {
        var total: usize = 0;
        for (obj.sections) |sec| {
            if (!skipInputSection(sec)) total += 1;
        }
        const atoms = try allocator.alloc(Atom, total);
        var cursor: usize = 0;
        for (obj.sections, 0..) |sec, sec_idx| {
            if (skipInputSection(sec)) continue;
            const sec_align: u64 = @as(u64, 1) << @intCast(@min(sec.alignment_shift, 14));
            first_atom[sec_idx] = cursor;
            atom_count[sec_idx] = 1;
            atoms[cursor] = .{
                .section_index = sec_idx,
                .offset = 0,
                .size = sec.size,
                .alignment = sec_align,
                .reserved_size = bucketReserveSize(sec, options),
                .name = sec.name,
            };
            cursor += 1;
        }
        return .{
            .atoms = atoms,
            .section_first_atom = first_atom,
            .section_atom_count = atom_count,
        };
    }

    const splittable = try allocator.alloc(bool, sec_count);
    defer allocator.free(splittable);
    for (obj.sections, 0..) |sec, sec_idx| {
        splittable[sec_idx] = isSubsectionSplittableSection(sec) and (!isBucketIncremental(options) or isBucketReservableSection(sec));
    }
    var reloc_idx: usize = 0;
    const relocs = obj.relocations;
    while (reloc_idx < relocs.len) : (reloc_idx += 1) {
        const rel = relocs[reloc_idx];
        if (rel.section_index >= sec_count) continue;
        if (skipInputSection(obj.sections[rel.section_index])) continue;
        var cur = rel;
        if (cur.kind == reloc_addend) {
            reloc_idx += 1;
            if (reloc_idx >= relocs.len) break;
            cur = relocs[reloc_idx];
        }
        if (cur.kind == reloc_subtractor) {
            if (!cur.external and cur.symbol_number >= 1 and cur.symbol_number <= sec_count) {
                splittable[cur.symbol_number - 1] = false;
            }
            reloc_idx += 1;
            if (reloc_idx >= relocs.len) break;
            const add_rel = relocs[reloc_idx];
            if (!add_rel.external and add_rel.symbol_number >= 1 and add_rel.symbol_number <= sec_count) {
                splittable[add_rel.symbol_number - 1] = false;
            }
            continue;
        }
        if (!cur.external and cur.symbol_number >= 1 and cur.symbol_number <= sec_count) {
            splittable[cur.symbol_number - 1] = false;
        }
    }

    const Candidate = struct {
        sec_idx: usize,
        offset: u64,
        name: []const u8,
        sym_idx: usize,
    };
    var candidates: std.ArrayListUnmanaged(Candidate) = .empty;
    defer candidates.deinit(allocator);

    for (obj.symbols, 0..) |sym, sym_idx| {
        if ((sym.kind & n_stab) != 0) continue;
        if ((sym.kind & n_type_mask) != n_sect) continue;
        if (sym.section_index == 0 or sym.section_index > sec_count) continue;
        const sec_idx: usize = @intCast(sym.section_index - 1);
        if (!splittable[sec_idx]) continue;
        if ((sym.desc & n_alt_entry) != 0) continue;
        if (sym.name.len == 0) continue;
        if (!sym.external and sym.name[0] == 'L') continue;
        const sec = obj.sections[sec_idx];
        const offset = if (sym.value >= sec.address) sym.value - sec.address else sym.value;
        if (offset >= sec.size) continue;
        try candidates.append(allocator, .{
            .sec_idx = sec_idx,
            .offset = offset,
            .name = sym.name,
            .sym_idx = sym_idx,
        });
    }

    std.mem.sort(Candidate, candidates.items, {}, struct {
        fn less(_: void, a: Candidate, b: Candidate) bool {
            if (a.sec_idx != b.sec_idx) return a.sec_idx < b.sec_idx;
            if (a.offset != b.offset) return a.offset < b.offset;
            const order = std.mem.order(u8, a.name, b.name);
            if (order != .eq) return order == .lt;
            return a.sym_idx < b.sym_idx;
        }
    }.less);

    var atoms: std.ArrayListUnmanaged(Atom) = .empty;
    errdefer atoms.deinit(allocator);
    try atoms.ensureTotalCapacity(allocator, sec_count + candidates.items.len);

    var cand_cursor: usize = 0;
    for (obj.sections, 0..) |sec, sec_idx| {
        while (cand_cursor < candidates.items.len and candidates.items[cand_cursor].sec_idx < sec_idx) {
            cand_cursor += 1;
        }
        const cand_start = cand_cursor;
        while (cand_cursor < candidates.items.len and candidates.items[cand_cursor].sec_idx == sec_idx) {
            cand_cursor += 1;
        }
        const sec_cands = candidates.items[cand_start..cand_cursor];

        if (skipInputSection(sec)) continue;
        first_atom[sec_idx] = atoms.items.len;

        if (!splittable[sec_idx] or sec_cands.len == 0) {
            const sec_align: u64 = @as(u64, 1) << @intCast(@min(sec.alignment_shift, 14));
            try atoms.append(allocator, .{
                .section_index = sec_idx,
                .offset = 0,
                .size = sec.size,
                .alignment = sec_align,
                .reserved_size = bucketReserveSize(sec, options),
                .name = sec.name,
            });
            atom_count[sec_idx] = 1;
            continue;
        }

        if (sec_cands[0].offset > 0) {
            const lead_size = sec_cands[0].offset;
            const lead_align = atomAlignment(sec, 0, options);
            try atoms.append(allocator, .{
                .section_index = sec_idx,
                .offset = 0,
                .size = lead_size,
                .alignment = lead_align,
                .reserved_size = bucketReserveSizeForAtom(lead_size, lead_align, true, options),
                .name = sec.name,
            });
        }

        var idx: usize = 0;
        while (idx < sec_cands.len) {
            const cur = sec_cands[idx];
            var next_idx = idx + 1;
            while (next_idx < sec_cands.len and sec_cands[next_idx].offset == cur.offset) {
                next_idx += 1;
            }
            const next_off = if (next_idx < sec_cands.len) sec_cands[next_idx].offset else sec.size;
            const size = next_off - cur.offset;
            const alignment = atomAlignment(sec, cur.offset, options);
            try atoms.append(allocator, .{
                .section_index = sec_idx,
                .offset = cur.offset,
                .size = size,
                .alignment = alignment,
                .reserved_size = bucketReserveSizeForAtom(size, alignment, true, options),
                .name = cur.name,
            });
            idx = next_idx;
        }
        atom_count[sec_idx] = atoms.items.len - first_atom[sec_idx];
    }

    return .{
        .atoms = try atoms.toOwnedSlice(allocator),
        .section_first_atom = first_atom,
        .section_atom_count = atom_count,
    };
}

pub const TargetKey = struct {
    tag: u8,
    a: u64 = 0,
    b: u64 = 0,
    name: []const u8 = "",

    pub fn hash(self: TargetKey) u64 {
        var hasher = std.hash.Wyhash.init(0x4d4143484f4b4559);
        hashU8(&hasher, self.tag);
        hashU64(&hasher, self.a);
        hashU64(&hasher, self.b);
        hashBytes(&hasher, self.name);
        return hasher.final();
    }

    pub fn eql(a: TargetKey, b: TargetKey) bool {
        return a.tag == b.tag and a.a == b.a and a.b == b.b and std.mem.eql(u8, a.name, b.name);
    }
};

const TargetKeyContext = struct {
    pub fn hash(_: TargetKeyContext, key: TargetKey) u64 {
        return key.hash();
    }

    pub fn eql(_: TargetKeyContext, a: TargetKey, b: TargetKey) bool {
        return a.eql(b);
    }
};

pub const TargetKeyMap = std.HashMapUnmanaged(TargetKey, u32, TargetKeyContext, 80);

pub const DefinedLookup = struct {
    context: *const anyopaque,
    lookup_fn: *const fn (context: *const anyopaque, name: []const u8) ?ExternalDefInfo,

    pub fn get(self: DefinedLookup, name: []const u8) ?ExternalDefInfo {
        return self.lookup_fn(self.context, name);
    }
};

pub const ExternalDefInfo = struct {
    address: u64,
    is_absolute: bool,
};

pub fn sectionContentHash(
    bytes: []const u8,
    obj: macho.Object,
    sec_idx: usize,
) Error!u64 {
    const sec = obj.sections[sec_idx];
    const sec_type = sec.flags & 0xff;
    const zerofill = sec_type == s_zerofill or sec_type == s_thread_local_zerofill;

    var hasher = std.hash.Wyhash.init(0x4d4143484f434e54);
    hashU64(&hasher, sec.size);
    hashU32(&hasher, @min(sec.alignment_shift, 14));
    hashU32(&hasher, sec.flags);
    if (!zerofill) {
        hashBytes(&hasher, try sectionBytes(bytes, sec));
    }

    var reloc_count: u64 = 0;
    for (obj.relocations) |rel| {
        if (rel.section_index != sec_idx) continue;
        reloc_count += 1;
        hashU32(&hasher, @bitCast(rel.address));
        hashU8(&hasher, rel.kind);
        hashU8(&hasher, rel.length);
        hashU8(&hasher, @intFromBool(rel.pc_relative));
        hashU8(&hasher, @intFromBool(rel.external));
        if (rel.kind == reloc_addend) {
            hashU32(&hasher, rel.symbol_number);
        } else if (rel.external) {
            if (rel.symbol_number >= obj.symbols.len) return error.InvalidObject;
            const sym = obj.symbols[rel.symbol_number];
            hashU8(&hasher, @intFromBool(sym.external));
            if (sym.external) {
                hashBytes(&hasher, sym.name);
            } else {
                const sym_kind = sym.kind & n_type_mask;
                hashU8(&hasher, sym_kind);
                if (sym_kind == n_sect) {
                    if (sym.section_index == 0 or sym.section_index > obj.sections.len) return error.InvalidObject;
                    const tsec = obj.sections[sym.section_index - 1];
                    const off = if (sym.value >= tsec.address) sym.value - tsec.address else sym.value;
                    hashU32(&hasher, sym.section_index);
                    hashU64(&hasher, off);
                } else {
                    hashU64(&hasher, sym.value);
                }
            }
        } else {
            if (rel.symbol_number == 0 or rel.symbol_number > obj.sections.len) return error.InvalidObject;
            const tsec = obj.sections[rel.symbol_number - 1];
            hashU32(&hasher, rel.symbol_number);
            hashU64(&hasher, tsec.address);
        }
    }
    hashU64(&hasher, reloc_count);
    const digest = hasher.final();
    return if (digest == 0) 1 else digest;
}

pub fn atomContentHashesAlloc(
    allocator: Allocator,
    bytes: []const u8,
    obj: macho.Object,
    atoms: ObjectAtoms,
) Error![]u64 {
    const count = atoms.atoms.len;
    const hashes = try allocator.alloc(u64, count);
    errdefer allocator.free(hashes);
    if (count == 0) return hashes;

    const hashers = try allocator.alloc(std.hash.Wyhash, count);
    defer allocator.free(hashers);
    const reloc_counts = try allocator.alloc(u64, count);
    defer allocator.free(reloc_counts);
    @memset(reloc_counts, 0);

    for (atoms.atoms, 0..) |atom, atom_idx| {
        const sec = obj.sections[atom.section_index];
        const sec_type = sec.flags & 0xff;
        const zerofill = sec_type == s_zerofill or sec_type == s_thread_local_zerofill;
        var hasher = std.hash.Wyhash.init(0x4d4143484f434e54);
        hashU64(&hasher, atom.size);
        hashU64(&hasher, atom.alignment);
        hashU32(&hasher, sec.flags);
        if (!zerofill and atom.size != 0) {
            const sec_data = try sectionBytes(bytes, sec);
            const start = std.math.cast(usize, atom.offset) orelse return error.InvalidRange;
            const len = std.math.cast(usize, atom.size) orelse return error.InvalidRange;
            if (start > sec_data.len or len > sec_data.len - start) return error.InvalidRange;
            hashBytes(&hasher, sec_data[start..][0..len]);
        }
        hashers[atom_idx] = hasher;
    }

    for (obj.relocations) |rel| {
        if (rel.section_index >= obj.sections.len) return error.InvalidObject;
        if (skipInputSection(obj.sections[rel.section_index])) continue;
        if (rel.address < 0) return error.InvalidObject;
        const site_off: u64 = @intCast(rel.address);
        const site_loc = atoms.findAtom(rel.section_index, site_off) orelse return error.InvalidObject;
        const hasher = &hashers[site_loc.atom_index];
        reloc_counts[site_loc.atom_index] += 1;
        hashU64(hasher, site_loc.offset_in_atom);
        hashU8(hasher, rel.kind);
        hashU8(hasher, rel.length);
        hashU8(hasher, @intFromBool(rel.pc_relative));
        hashU8(hasher, @intFromBool(rel.external));
        if (rel.kind == reloc_addend) {
            hashU32(hasher, rel.symbol_number);
        } else if (rel.external) {
            if (rel.symbol_number >= obj.symbols.len) return error.InvalidObject;
            const sym = obj.symbols[rel.symbol_number];
            hashU8(hasher, @intFromBool(sym.external));
            if (sym.external) {
                hashBytes(hasher, sym.name);
            } else {
                const sym_kind = sym.kind & n_type_mask;
                hashU8(hasher, sym_kind);
                if (sym_kind == n_sect) {
                    if (sym.section_index == 0 or sym.section_index > obj.sections.len) return error.InvalidObject;
                    const tsec_idx: usize = @intCast(sym.section_index - 1);
                    const tsec = obj.sections[tsec_idx];
                    const off = if (sym.value >= tsec.address) sym.value - tsec.address else sym.value;
                    const tloc = atoms.findAtom(tsec_idx, off) orelse return error.InvalidObject;
                    hashU64(hasher, tloc.atom_index);
                    hashU64(hasher, tloc.offset_in_atom);
                } else {
                    hashU64(hasher, sym.value);
                }
            }
        } else {
            if (rel.symbol_number == 0 or rel.symbol_number > obj.sections.len) return error.InvalidObject;
            const tsec = obj.sections[rel.symbol_number - 1];
            hashU32(hasher, rel.symbol_number);
            hashU64(hasher, tsec.address);
        }
    }

    for (0..count) |i| {
        hashU64(&hashers[i], reloc_counts[i]);
        const digest = hashers[i].final();
        hashes[i] = if (digest == 0) 1 else digest;
    }
    return hashes;
}

pub const ObjectRelocTables = struct {
    got_keys: std.ArrayListUnmanaged(TargetKey) = .empty,
    got_index: TargetKeyMap = .empty,
    stub_keys: std.ArrayListUnmanaged(TargetKey) = .empty,
    stub_index: TargetKeyMap = .empty,

    pub fn deinit(self: *ObjectRelocTables, allocator: Allocator) void {
        self.got_keys.deinit(allocator);
        self.got_index.deinit(allocator);
        self.stub_keys.deinit(allocator);
        self.stub_index.deinit(allocator);
    }

    pub fn ensureGot(self: *ObjectRelocTables, allocator: Allocator, key: TargetKey) Error!u32 {
        const gop = try self.got_index.getOrPut(allocator, key);
        if (gop.found_existing) return gop.value_ptr.*;
        const idx = std.math.cast(u32, self.got_keys.items.len) orelse return error.SectionLayoutOverflow;
        try self.got_keys.append(allocator, key);
        gop.value_ptr.* = idx;
        return idx;
    }

    pub fn ensureStub(self: *ObjectRelocTables, allocator: Allocator, key: TargetKey) Error!u32 {
        _ = try self.ensureGot(allocator, key);
        const gop = try self.stub_index.getOrPut(allocator, key);
        if (gop.found_existing) return gop.value_ptr.*;
        const idx = std.math.cast(u32, self.stub_keys.items.len) orelse return error.SectionLayoutOverflow;
        try self.stub_keys.append(allocator, key);
        gop.value_ptr.* = idx;
        return idx;
    }
};

pub fn resolveTargetKey(
    obj: macho.Object,
    atoms: ObjectAtoms,
    rel: macho.Relocation,
    defined: DefinedLookup,
) Error!struct { key: TargetKey, is_import_or_weak: bool, is_absolute: bool, weak_ref: bool } {
    if (!rel.external) {
        if (rel.symbol_number == 0 or rel.symbol_number > obj.sections.len) return error.InvalidObject;
        const loc = atoms.findAtom(rel.symbol_number - 1, 0) orelse return error.InvalidObject;
        return .{
            .key = .{ .tag = 1, .a = loc.atom_index, .b = loc.offset_in_atom },
            .is_import_or_weak = false,
            .is_absolute = false,
            .weak_ref = false,
        };
    }
    if (rel.symbol_number >= obj.symbols.len) return error.InvalidObject;
    const sym = obj.symbols[rel.symbol_number];
    const sym_kind = sym.kind & n_type_mask;
    if (!sym.external) {
        if (sym_kind == n_sect) {
            if (sym.section_index == 0 or sym.section_index > obj.sections.len) return error.InvalidObject;
            const tsec_idx: usize = @intCast(sym.section_index - 1);
            const tsec = obj.sections[tsec_idx];
            const off = if (sym.value >= tsec.address) sym.value - tsec.address else sym.value;
            const loc = atoms.findAtom(tsec_idx, off) orelse return error.InvalidObject;
            return .{
                .key = .{ .tag = 1, .a = loc.atom_index, .b = loc.offset_in_atom },
                .is_import_or_weak = false,
                .is_absolute = false,
                .weak_ref = false,
            };
        }
        if (sym_kind == n_abs) {
            return .{
                .key = .{ .tag = 2, .a = sym.value },
                .is_import_or_weak = false,
                .is_absolute = true,
                .weak_ref = false,
            };
        }
        return error.UndefinedSymbol;
    }
    if (defined.get(sym.name)) |info| {
        return .{
            .key = .{ .tag = 3, .name = sym.name },
            .is_import_or_weak = false,
            .is_absolute = info.is_absolute,
            .weak_ref = false,
        };
    }
    const weak_ref = (sym.desc & n_weak_ref) != 0;
    return .{
        .key = .{ .tag = 4, .a = @intFromBool(weak_ref), .name = sym.name },
        .is_import_or_weak = true,
        .is_absolute = false,
        .weak_ref = weak_ref,
    };
}

pub fn linkageHashAlloc(
    allocator: Allocator,
    bytes: []const u8,
    obj: macho.Object,
    atoms: ObjectAtoms,
    options: root.LinkOptions,
    defined: DefinedLookup,
) Error!u64 {
    var hasher = std.hash.Wyhash.init(0x4d4143484f4c4e4b);

    hashU8(&hasher, @intFromBool(obj.subsectionsViaSymbols()));
    hashU64(&hasher, obj.sections.len);
    hashU64(&hasher, atoms.atoms.len);
    for (obj.sections, 0..) |sec, sec_idx| {
        const skipped = skipInputSection(sec);
        hashU8(&hasher, @intFromBool(skipped));
        if (skipped) continue;
        const seg = classifySegment(sec);
        const sec_type = sec.flags & 0xff;
        const zerofill = sec_type == s_zerofill or sec_type == s_thread_local_zerofill;
        hashU8(&hasher, @backingInt(seg));
        hashBytes(&hasher, sec.name);
        hashU32(&hasher, sanitizeSectionFlags(sec.flags, seg, sec.name));
        hashU32(&hasher, sec_type);
        hashU8(&hasher, @intFromBool(zerofill));
        hashU32(&hasher, @min(sec.alignment_shift, 14));
        const reservable = isBucketReservableSection(sec);
        hashU8(&hasher, @intFromBool(reservable));
        const sec_atoms = atoms.sectionAtoms(sec_idx);
        hashU64(&hasher, sec_atoms.len);
        for (sec_atoms) |atom| {
            hashBytes(&hasher, atom.name);
            hashU64(&hasher, atom.alignment);
            if (isBucketIncremental(options) and reservable) {
                hashU64(&hasher, atom.reserved_size);
            } else {
                hashU64(&hasher, atom.size);
                if (sec_type == s_thread_local_variables) {
                    hashU64(&hasher, try sectionContentHash(bytes, obj, sec_idx));
                }
            }
        }
    }

    var symbol_count: u64 = 0;
    for (obj.symbols) |sym| {
        if ((sym.kind & n_stab) != 0) continue;
        if (!sym.external and !(keepLocals(options) and isLocalSectionSymbol(sym))) continue;
        const sym_kind = sym.kind & n_type_mask;
        if (sym_kind == n_sect) {
            const loc = try atoms.sectionSymbol(obj, sym) orelse continue;
            symbol_count += 1;
            hashBytes(&hasher, sym.name);
            hashU8(&hasher, sym.kind);
            hashU16(&hasher, sym.desc);
            hashU64(&hasher, loc.atom_index);
            hashU64(&hasher, loc.offset_in_atom);
        } else {
            symbol_count += 1;
            hashBytes(&hasher, sym.name);
            hashU8(&hasher, sym.kind);
            hashU16(&hasher, sym.desc);
            hashU64(&hasher, sym.value);
        }
    }
    hashU64(&hasher, symbol_count);

    var tables: ObjectRelocTables = .{};
    defer tables.deinit(allocator);
    var fixup_hasher = std.hash.Wyhash.init(0x4d4143484f464958);
    var fixup_count: u64 = 0;

    var reloc_idx: usize = 0;
    const relocs = obj.relocations;
    while (reloc_idx < relocs.len) : (reloc_idx += 1) {
        const rel = relocs[reloc_idx];
        if (rel.section_index >= obj.sections.len) return error.InvalidObject;
        const sec = obj.sections[rel.section_index];
        if (skipInputSection(sec)) continue;
        if (rel.address < 0) return error.InvalidObject;
        const site_off: u64 = @intCast(rel.address);
        const site_loc = atoms.findAtom(rel.section_index, site_off) orelse return error.InvalidObject;

        var addend: i64 = 0;
        var cur = rel;
        if (cur.kind == reloc_addend) {
            const field: i24 = @bitCast(@as(u24, @truncate(cur.symbol_number)));
            addend = field;
            reloc_idx += 1;
            if (reloc_idx >= relocs.len) return error.UnsupportedRelocation;
            cur = relocs[reloc_idx];
            if (cur.section_index != rel.section_index or cur.address != rel.address) {
                return error.UnsupportedRelocation;
            }
        }

        if (cur.kind == reloc_subtractor) {
            reloc_idx += 1;
            if (reloc_idx >= relocs.len) return error.UnsupportedRelocation;
            const add_rel = relocs[reloc_idx];
            if (add_rel.kind != reloc_unsigned or
                add_rel.section_index != cur.section_index or
                add_rel.address != cur.address)
            {
                return error.UnsupportedRelocation;
            }
            continue;
        }

        const resolved = try resolveTargetKey(obj, atoms, cur, defined);
        switch (cur.kind) {
            reloc_branch26 => {
                if (resolved.is_import_or_weak) {
                    _ = try tables.ensureStub(allocator, resolved.key);
                }
            },
            reloc_got_load_page21, reloc_got_load_pageoff12 => {
                _ = try tables.ensureGot(allocator, resolved.key);
            },
            reloc_pointer_to_got => {
                _ = try tables.ensureGot(allocator, resolved.key);
                if (!(cur.pc_relative and cur.length == 2) and classifySegment(sec) != .text) {
                    fixup_count += 1;
                    hashU64(&fixup_hasher, site_loc.atom_index);
                    hashU64(&fixup_hasher, site_loc.offset_in_atom);
                    hashU8(&fixup_hasher, 1);
                }
            },
            reloc_unsigned => {
                if (cur.length == 3 and classifySegment(sec) != .text) {
                    const is_tlv_off = (sec.flags & 0xff) == s_thread_local_variables and (site_off % tlv_descriptor_bytes == 16);
                    if (!is_tlv_off) {
                        if (resolved.is_import_or_weak) {
                            const sec_data = try sectionBytes(bytes, sec);
                            const at = std.math.cast(usize, site_off) orelse return error.InvalidRange;
                            if (at + 8 > sec_data.len) return error.InvalidRange;
                            const emb = std.mem.readInt(i64, sec_data[at..][0..8], .little);
                            fixup_count += 1;
                            hashU64(&fixup_hasher, site_loc.atom_index);
                            hashU64(&fixup_hasher, site_loc.offset_in_atom);
                            hashU8(&fixup_hasher, 2);
                            hashBytes(&fixup_hasher, resolved.key.name);
                            hashU8(&fixup_hasher, @intFromBool(resolved.weak_ref));
                            hashU64(&fixup_hasher, @bitCast(emb + addend));
                        } else if (!resolved.is_absolute) {
                            fixup_count += 1;
                            hashU64(&fixup_hasher, site_loc.atom_index);
                            hashU64(&fixup_hasher, site_loc.offset_in_atom);
                            hashU8(&fixup_hasher, 1);
                        }
                    }
                }
            },
            else => {},
        }
    }

    hashU64(&hasher, tables.got_keys.items.len);
    for (tables.got_keys.items) |key| hashU64(&hasher, key.hash());
    hashU64(&hasher, tables.stub_keys.items.len);
    for (tables.stub_keys.items) |key| hashU64(&hasher, key.hash());
    hashU64(&hasher, fixup_count);
    hashU64(&hasher, fixup_hasher.final());

    const digest = hasher.final();
    return if (digest == 0) 1 else digest;
}

const ManifestExternalMap = std.StringHashMapUnmanaged(ExternalDefInfo);

fn lookupManifestExternal(context: *const anyopaque, name: []const u8) ?ExternalDefInfo {
    const map: *const ManifestExternalMap = @ptrCast(@alignCast(context));
    return map.get(name);
}

fn lookupManifestExternalSorted(context: *const anyopaque, name: []const u8) ?ExternalDefInfo {
    const manifest: *const incremental.Manifest = @ptrCast(@alignCast(context));
    const record = manifest.findExternalTarget(name) orelse return null;
    const addr = std.math.cast(u64, record.address()) orelse return null;
    return .{
        .address = addr,
        .is_absolute = record.size != 0,
    };
}

pub fn directEvidenceAlloc(
    allocator: Allocator,
    manifest: incremental.Manifest,
    inputs: []const root.Input,
    input_changes: incremental.InputChanges,
    options: root.LinkOptions,
) Error!incremental.DirectRelinkEvidence {
    if (!isBucketIncremental(options)) return .{};
    if (!manifest.canReuseOptions(options)) return .{};
    if (input_changes.summary.added != 0 or input_changes.summary.removed != 0) return .{};
    if (input_changes.summary.changed == 0) return .{ .inputs_proven = true };

    var external_map: ManifestExternalMap = .{};
    defer external_map.deinit(allocator);
    const defined_lookup = if (manifest.sorted_tables.external_targets_by_name) DefinedLookup{
        .context = &manifest,
        .lookup_fn = lookupManifestExternalSorted,
    } else blk: {
        if (manifest.external_targets.len != 0) {
            try external_map.ensureTotalCapacity(allocator, @intCast(manifest.external_targets.len));
            for (manifest.external_targets) |record| {
                const addr = std.math.cast(u64, record.address()) orelse continue;
                external_map.putAssumeCapacity(manifest.string(record.name_id), .{
                    .address = addr,
                    .is_absolute = record.size != 0,
                });
            }
        }
        break :blk DefinedLookup{
            .context = &external_map,
            .lookup_fn = lookupManifestExternal,
        };
    };

    var replacements: std.ArrayListUnmanaged(incremental.ReplacementContribution) = .empty;
    errdefer incremental.freeReplacementContributions(allocator, replacements.items);

    for (input_changes.changes) |change| {
        if (change.kind != .changed) continue;
        const recorded_index = change.recorded_index orelse return .{};
        const current_index = change.current_index orelse return .{};
        if (recorded_index >= manifest.inputs.len or current_index >= inputs.len) return .{};
        const recorded_input = manifest.inputs[recorded_index];
        if (recorded_input.link_hash == 0) return .{};
        const current_input = inputs[current_index];
        if (root.archive.isArchive(current_input.bytes) or macho.dylib.isStubInput(current_input.bytes)) {
            return .{};
        }

        var obj = macho.parseObject(allocator, current_input.bytes) catch return .{};
        defer obj.deinit(allocator);
        if (obj.target.object_format != .macho or obj.target.architecture != .aarch64) return .{};

        var atoms = buildObjectAtoms(allocator, obj, options) catch return .{};
        defer atoms.deinit(allocator);

        const current_hash = linkageHashAlloc(allocator, current_input.bytes, obj, atoms, options, defined_lookup) catch return .{};
        if (current_hash != recorded_input.link_hash) return .{};

        const atom_records = try allocator.alloc(?usize, atoms.atoms.len);
        defer allocator.free(atom_records);
        @memset(atom_records, null);

        var matched_records: usize = 0;
        if (manifest.sorted_tables.contributions_by_input) {
            const range = manifest.contributionIndexRangeForInput(recorded_index);
            for (range.start..range.end) |record_index| {
                const record = manifest.contributions[record_index];
                if (record.kind != .section) return .{};
                if (record.ordinal >= atoms.atoms.len) return .{};
                if (atom_records[record.ordinal] != null) return .{};
                atom_records[record.ordinal] = record_index;
                matched_records += 1;
            }
        } else {
            for (manifest.contributions, 0..) |record, record_index| {
                if (record.input_index != recorded_index) continue;
                if (record.kind != .section) return .{};
                if (record.ordinal >= atoms.atoms.len) return .{};
                if (atom_records[record.ordinal] != null) return .{};
                atom_records[record.ordinal] = record_index;
                matched_records += 1;
            }
        }
        if (matched_records != atoms.atoms.len) return .{};

        var tables: ObjectRelocTables = .{};
        defer tables.deinit(allocator);
        try buildObjectRelocTables(allocator, obj, atoms, defined_lookup, &tables);

        const got_addrs = try allocator.alloc(u64, tables.got_keys.items.len);
        defer allocator.free(got_addrs);
        const got_seen = try allocator.alloc(bool, tables.got_keys.items.len);
        defer allocator.free(got_seen);
        @memset(got_seen, false);

        const stub_addrs = try allocator.alloc(u64, tables.stub_keys.items.len);
        defer allocator.free(stub_addrs);
        const stub_seen = try allocator.alloc(bool, tables.stub_keys.items.len);
        defer allocator.free(stub_seen);
        @memset(stub_seen, false);

        const got_slice = if (manifest.sorted_tables.got_entries_partitioned)
            manifest.localGotEntriesForInput(recorded_index)
        else
            manifest.got_entries;
        for (got_slice) |entry| {
            if (entry.input_index != recorded_index) continue;
            const tag = manifest.string(entry.input_name_id);
            if (std.mem.eql(u8, tag, got_record_tag)) {
                if (entry.ordinal < got_addrs.len) {
                    got_addrs[entry.ordinal] = entry.address;
                    got_seen[entry.ordinal] = true;
                }
            } else if (std.mem.eql(u8, tag, stub_record_tag)) {
                if (entry.ordinal < stub_addrs.len) {
                    stub_addrs[entry.ordinal] = entry.address;
                    stub_seen[entry.ordinal] = true;
                }
            }
        }
        for (got_seen) |seen| if (!seen) return .{};
        for (stub_seen) |seen| if (!seen) return .{};

        const content_hashes = try atomContentHashesAlloc(allocator, current_input.bytes, obj, atoms);
        defer allocator.free(content_hashes);

        var atom_payloads = try allocator.alloc(?[]u8, atoms.atoms.len);
        defer {
            for (atom_payloads) |maybe_buf| {
                if (maybe_buf) |buf| allocator.free(buf);
            }
            allocator.free(atom_payloads);
        }
        @memset(atom_payloads, null);

        const dirty_atoms = try allocator.alloc(bool, atoms.atoms.len);
        defer allocator.free(dirty_atoms);
        @memset(dirty_atoms, false);

        for (atoms.atoms, 0..) |atom, atom_idx| {
            const record_index = atom_records[atom_idx] orelse return .{};
            const record = manifest.contributions[record_index];
            const sec = obj.sections[atom.section_index];
            const sec_type = sec.flags & 0xff;
            const zerofill = sec_type == s_zerofill or sec_type == s_thread_local_zerofill;

            if (atom.reserved_size != record.reserved_size or atom.size > record.reserved_size or atom.alignment > @max(record.alignment, 1)) {
                return .{};
            }

            if (record.content_hash != 0 and record.content_hash == content_hashes[atom_idx] and record.size == atom.size) {
                continue;
            }
            dirty_atoms[atom_idx] = true;
            if (!zerofill and atom.size != 0) {
                const sec_data = try sectionBytes(current_input.bytes, sec);
                const start = std.math.cast(usize, atom.offset) orelse return error.InvalidRange;
                const len = std.math.cast(usize, atom.size) orelse return error.InvalidRange;
                if (start > sec_data.len or len > sec_data.len - start) return error.InvalidRange;
                atom_payloads[atom_idx] = try allocator.dupe(u8, sec_data[start..][0..len]);
            }
        }

        try applyObjectRelocations(
            current_input.bytes,
            obj,
            atoms,
            manifest,
            atom_records,
            dirty_atoms,
            atom_payloads,
            defined_lookup,
            &tables,
            got_addrs,
            stub_addrs,
        );

        for (atoms.atoms, 0..) |atom, atom_idx| {
            const record_index = atom_records[atom_idx] orelse return .{};
            const record = manifest.contributions[record_index];
            if (!dirty_atoms[atom_idx]) {
                try replacements.append(allocator, .{
                    .input_name = manifest.string(record.input_name_id),
                    .input_index = recorded_index,
                    .kind = .section,
                    .name = manifest.string(record.name_id),
                    .ordinal = @intCast(atom_idx),
                    .size = atom.size,
                    .alignment = atom.alignment,
                    .output_section_name = manifest.string(record.output_section_name_id),
                    .address = record.address,
                    .file_offset = record.file_offset,
                    .reserved_size = record.reserved_size,
                    .unchanged = true,
                    .manifest_index = record_index,
                    .content_hash = content_hashes[atom_idx],
                });
                continue;
            }
            const payload = atom_payloads[atom_idx] orelse &.{};
            const owned = atom_payloads[atom_idx] != null;
            atom_payloads[atom_idx] = null;
            try replacements.append(allocator, .{
                .input_name = manifest.string(record.input_name_id),
                .input_index = recorded_index,
                .kind = .section,
                .name = manifest.string(record.name_id),
                .ordinal = @intCast(atom_idx),
                .size = atom.size,
                .alignment = atom.alignment,
                .output_section_name = manifest.string(record.output_section_name_id),
                .address = record.address,
                .file_offset = record.file_offset,
                .reserved_size = record.reserved_size,
                .payload = payload,
                .payload_owned = owned,
                .unchanged = false,
                .padding_byte = 0,
                .manifest_index = record_index,
                .content_hash = content_hashes[atom_idx],
            });
        }
    }

    return .{
        .replacements = try replacements.toOwnedSlice(allocator),
        .inputs_proven = true,
    };
}

fn buildObjectRelocTables(
    allocator: Allocator,
    obj: macho.Object,
    atoms: ObjectAtoms,
    defined: DefinedLookup,
    tables: *ObjectRelocTables,
) Error!void {
    var reloc_idx: usize = 0;
    const relocs = obj.relocations;
    while (reloc_idx < relocs.len) : (reloc_idx += 1) {
        const rel = relocs[reloc_idx];
        if (rel.section_index >= obj.sections.len) return error.InvalidObject;
        if (skipInputSection(obj.sections[rel.section_index])) continue;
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
        const resolved = try resolveTargetKey(obj, atoms, cur, defined);
        switch (cur.kind) {
            reloc_branch26 => {
                if (resolved.is_import_or_weak) {
                    _ = try tables.ensureStub(allocator, resolved.key);
                }
            },
            reloc_got_load_page21, reloc_got_load_pageoff12, reloc_pointer_to_got => {
                _ = try tables.ensureGot(allocator, resolved.key);
            },
            else => {},
        }
    }
}

fn applyObjectRelocations(
    obj_bytes: []const u8,
    obj: macho.Object,
    atoms: ObjectAtoms,
    manifest: incremental.Manifest,
    atom_records: []const ?usize,
    dirty_atoms: []const bool,
    atom_payloads: []const ?[]u8,
    defined: DefinedLookup,
    tables: *const ObjectRelocTables,
    got_addrs: []const u64,
    stub_addrs: []const u64,
) Error!void {
    var reloc_idx: usize = 0;
    const relocs = obj.relocations;
    while (reloc_idx < relocs.len) : (reloc_idx += 1) {
        const rel = relocs[reloc_idx];
        if (rel.section_index >= obj.sections.len) return error.InvalidObject;
        const sec = obj.sections[rel.section_index];
        if (skipInputSection(sec)) continue;
        if (rel.address < 0) return error.InvalidObject;
        const site_off: u64 = @intCast(rel.address);
        const site_loc = atoms.findAtom(rel.section_index, site_off) orelse return error.InvalidObject;

        var addend: i64 = 0;
        var cur = rel;
        if (cur.kind == reloc_addend) {
            const field: i24 = @bitCast(@as(u24, @truncate(cur.symbol_number)));
            addend = field;
            reloc_idx += 1;
            if (reloc_idx >= relocs.len) return error.UnsupportedRelocation;
            cur = relocs[reloc_idx];
            if (cur.section_index != rel.section_index or cur.address != rel.address) {
                return error.UnsupportedRelocation;
            }
        }

        if (cur.kind == reloc_subtractor) {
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
            if (!dirty_atoms[site_loc.atom_index]) continue;
            const out_buf = atom_payloads[site_loc.atom_index] orelse continue;
            const sec_at = std.math.cast(usize, site_off) orelse return error.InvalidRange;
            const at = std.math.cast(usize, site_loc.offset_in_atom) orelse return error.InvalidRange;
            const sec_data = try sectionBytes(obj_bytes, sec);
            var embedded: i64 = 0;
            if (add_rel.length == 2) {
                if (sec_at + 4 > sec_data.len or at + 4 > out_buf.len) return error.InvalidRange;
                embedded = std.mem.readInt(i32, sec_data[sec_at..][0..4], .little);
            } else if (add_rel.length == 3) {
                if (sec_at + 8 > sec_data.len or at + 8 > out_buf.len) return error.InvalidRange;
                embedded = std.mem.readInt(i64, sec_data[sec_at..][0..8], .little);
            } else {
                return error.UnsupportedRelocation;
            }
            if (!add_rel.external) {
                if (add_rel.symbol_number == 0 or add_rel.symbol_number > obj.sections.len) return error.InvalidObject;
                const add_sec = obj.sections[add_rel.symbol_number - 1];
                embedded -= @intCast(add_sec.address);
            }
            if (!sub_rel.external) {
                if (sub_rel.symbol_number == 0 or sub_rel.symbol_number > obj.sections.len) return error.InvalidObject;
                const sub_sec = obj.sections[sub_rel.symbol_number - 1];
                embedded += @intCast(sub_sec.address);
            }
            const add_vm = (try resolveDefinedVmaddr(obj, atoms, add_rel, 0, manifest, atom_records, defined)) orelse return error.UnsupportedRelocation;
            const sub_vm = (try resolveDefinedVmaddr(obj, atoms, sub_rel, 0, manifest, atom_records, defined)) orelse return error.UnsupportedRelocation;
            const diff: i128 = @as(i128, add_vm) - @as(i128, sub_vm) + embedded;
            if (add_rel.length == 2) {
                const val = std.math.cast(i32, diff) orelse return error.RelocationOverflow;
                std.mem.writeInt(i32, out_buf[at..][0..4], val, .little);
            } else {
                const val = std.math.cast(i64, diff) orelse return error.RelocationOverflow;
                std.mem.writeInt(i64, out_buf[at..][0..8], val, .little);
            }
            continue;
        }

        if (!dirty_atoms[site_loc.atom_index]) continue;
        const out_buf = atom_payloads[site_loc.atom_index] orelse continue;
        const record_index = atom_records[site_loc.atom_index] orelse return error.InvalidObject;
        const place_vm = manifest.contributions[record_index].address + site_loc.offset_in_atom;
        const sec_at = std.math.cast(usize, site_off) orelse return error.InvalidRange;
        const at = std.math.cast(usize, site_loc.offset_in_atom) orelse return error.InvalidRange;
        const resolved = try resolveTargetKey(obj, atoms, cur, defined);

        switch (cur.kind) {
            reloc_unsigned => {
                const sec_data = try sectionBytes(obj_bytes, sec);
                if (cur.length == 2) {
                    if (sec_at + 4 > sec_data.len or at + 4 > out_buf.len) return error.InvalidRange;
                    var emb: i64 = std.mem.readInt(i32, sec_data[sec_at..][0..4], .little);
                    var non_ext_off: u64 = 0;
                    var extra_addend: i64 = emb + addend;
                    if (!cur.external) {
                        if (cur.symbol_number == 0 or cur.symbol_number > obj.sections.len) return error.InvalidObject;
                        const tsec = obj.sections[cur.symbol_number - 1];
                        emb = @as(i64, @intCast(std.mem.readInt(u32, sec_data[sec_at..][0..4], .little))) - @as(i64, @intCast(tsec.address));
                        if (emb >= 0 and @as(u64, @intCast(emb)) <= tsec.size) {
                            non_ext_off = @intCast(emb);
                            extra_addend = addend;
                        } else {
                            extra_addend = emb + addend;
                        }
                    }
                    if (try resolveDefinedVmaddr(obj, atoms, cur, non_ext_off, manifest, atom_records, defined)) |vm| {
                        const val = try displaced(vm, extra_addend);
                        std.mem.writeInt(u32, out_buf[at..][0..4], @truncate(val), .little);
                    } else {
                        std.mem.writeInt(u32, out_buf[at..][0..4], 0, .little);
                    }
                } else if (cur.length == 3) {
                    if (sec_at + 8 > sec_data.len or at + 8 > out_buf.len) return error.InvalidRange;
                    var emb = std.mem.readInt(i64, sec_data[sec_at..][0..8], .little);
                    var non_ext_off: u64 = 0;
                    var extra_addend: i64 = emb + addend;
                    if (!cur.external) {
                        if (cur.symbol_number == 0 or cur.symbol_number > obj.sections.len) return error.InvalidObject;
                        const tsec = obj.sections[cur.symbol_number - 1];
                        const raw_u64 = std.mem.readInt(u64, sec_data[sec_at..][0..8], .little);
                        emb = @intCast(if (raw_u64 >= tsec.address) raw_u64 - tsec.address else raw_u64);
                        if (emb >= 0 and @as(u64, @intCast(emb)) <= tsec.size) {
                            non_ext_off = @intCast(emb);
                            extra_addend = addend;
                        } else {
                            extra_addend = emb + addend;
                        }
                    }
                    if (try resolveDefinedVmaddr(obj, atoms, cur, non_ext_off, manifest, atom_records, defined)) |vm| {
                        const dest = try displaced(vm, extra_addend);
                        std.mem.writeInt(u64, out_buf[at..][0..8], dest, .little);
                    } else {
                        std.mem.writeInt(u64, out_buf[at..][0..8], 0, .little);
                    }
                } else {
                    return error.UnsupportedRelocation;
                }
            },
            reloc_branch26 => {
                if (at + 4 > out_buf.len) return error.InvalidRange;
                const orig = macho.fixup.word(out_buf, at);
                const dest = if (resolved.is_import_or_weak) blk: {
                    const slot = tables.stub_index.get(resolved.key) orelse return error.InvalidObject;
                    break :blk stub_addrs[slot];
                } else blk: {
                    const vm = (try resolveDefinedVmaddr(obj, atoms, cur, 0, manifest, atom_records, defined)) orelse return error.InvalidObject;
                    break :blk try displaced(vm, addend);
                };
                macho.fixup.putWord(out_buf, at, try macho.fixup.branch(orig, place_vm, dest));
            },
            reloc_page21 => {
                if (at + 4 > out_buf.len) return error.InvalidRange;
                const orig = macho.fixup.word(out_buf, at);
                var effective_addend = addend;
                if (!cur.external) {
                    const imm21: i21 = @bitCast(@as(u21, @intCast(((orig >> 5) & 0x7ffff) << 2 | ((orig >> 29) & 3))));
                    if (imm21 != 0 and addend == 0) {
                        effective_addend = @as(i64, imm21) * 4096;
                    }
                }
                const vm = (try resolveDefinedVmaddr(obj, atoms, cur, 0, manifest, atom_records, defined)) orelse return error.UnsupportedRelocation;
                const dest = try displaced(vm, effective_addend);
                macho.fixup.putWord(out_buf, at, try macho.fixup.page(orig, place_vm, dest));
            },
            reloc_pageoff12 => {
                if (at + 4 > out_buf.len) return error.InvalidRange;
                const orig = macho.fixup.word(out_buf, at);
                var effective_addend = addend;
                if (!cur.external and addend == 0) {
                    effective_addend = @intCast(extractPageOffsetAddend(orig));
                }
                const vm = (try resolveDefinedVmaddr(obj, atoms, cur, 0, manifest, atom_records, defined)) orelse return error.UnsupportedRelocation;
                const dest = try displaced(vm, effective_addend);
                macho.fixup.putWord(out_buf, at, try macho.fixup.pageOffset(orig, dest));
            },
            reloc_got_load_page21 => {
                if (at + 4 > out_buf.len) return error.InvalidRange;
                const orig = macho.fixup.word(out_buf, at);
                const slot = tables.got_index.get(resolved.key) orelse return error.InvalidObject;
                macho.fixup.putWord(out_buf, at, try macho.fixup.page(orig, place_vm, got_addrs[slot]));
            },
            reloc_got_load_pageoff12 => {
                if (at + 4 > out_buf.len) return error.InvalidRange;
                const orig = macho.fixup.word(out_buf, at);
                const slot = tables.got_index.get(resolved.key) orelse return error.InvalidObject;
                macho.fixup.putWord(out_buf, at, try macho.fixup.cellOffset(orig, got_addrs[slot]));
            },
            reloc_pointer_to_got => {
                const slot = tables.got_index.get(resolved.key) orelse return error.InvalidObject;
                const cell_vm = got_addrs[slot];
                if (cur.pc_relative and cur.length == 2) {
                    if (at + 4 > out_buf.len) return error.InvalidRange;
                    const delta: i128 = @as(i128, cell_vm) - @as(i128, place_vm);
                    const val = std.math.cast(i32, delta) orelse return error.RelocationOverflow;
                    std.mem.writeInt(i32, out_buf[at..][0..4], val, .little);
                } else {
                    if (at + 8 > out_buf.len) return error.InvalidRange;
                    std.mem.writeInt(u64, out_buf[at..][0..8], cell_vm, .little);
                }
            },
            reloc_tlvp_load_page21 => {
                if (at + 4 > out_buf.len) return error.InvalidRange;
                const orig = macho.fixup.word(out_buf, at);
                const vm = (try resolveDefinedVmaddr(obj, atoms, cur, 0, manifest, atom_records, defined)) orelse return error.UnsupportedRelocation;
                const dest = try displaced(vm, addend);
                macho.fixup.putWord(out_buf, at, try macho.fixup.page(orig, place_vm, dest));
            },
            reloc_tlvp_load_pageoff12 => {
                if (at + 4 > out_buf.len) return error.InvalidRange;
                const orig = macho.fixup.word(out_buf, at);
                const vm = (try resolveDefinedVmaddr(obj, atoms, cur, 0, manifest, atom_records, defined)) orelse return error.UnsupportedRelocation;
                const dest = try displaced(vm, addend);
                const patched = if (orig & 0x7fc0_0000 == 0x1100_0000)
                    try macho.fixup.pageOffset(orig, dest)
                else
                    try macho.fixup.descriptorOffset(orig, dest);
                macho.fixup.putWord(out_buf, at, patched);
            },
            else => return error.UnsupportedRelocation,
        }
    }
}

fn resolveDefinedVmaddr(
    obj: macho.Object,
    atoms: ObjectAtoms,
    rel: macho.Relocation,
    non_ext_offset: u64,
    manifest: incremental.Manifest,
    atom_records: []const ?usize,
    defined: DefinedLookup,
) Error!?u64 {
    if (!rel.external) {
        if (rel.symbol_number == 0 or rel.symbol_number > obj.sections.len) return error.InvalidObject;
        const loc = atoms.findAtom(rel.symbol_number - 1, non_ext_offset) orelse return error.InvalidObject;
        const record_index = atom_records[loc.atom_index] orelse return error.InvalidObject;
        return std.math.add(u64, manifest.contributions[record_index].address, loc.offset_in_atom) catch error.SectionLayoutOverflow;
    }
    if (rel.symbol_number >= obj.symbols.len) return error.InvalidObject;
    const sym = obj.symbols[rel.symbol_number];
    const sym_kind = sym.kind & n_type_mask;
    if (!sym.external) {
        if (sym_kind == n_sect) {
            if (sym.section_index == 0 or sym.section_index > obj.sections.len) return error.InvalidObject;
            const sec_idx = sym.section_index - 1;
            const sec = obj.sections[sec_idx];
            const offset = if (sym.value >= sec.address) sym.value - sec.address else sym.value;
            const loc = atoms.findAtom(sec_idx, offset) orelse return error.InvalidObject;
            const record_index = atom_records[loc.atom_index] orelse return error.InvalidObject;
            return std.math.add(u64, manifest.contributions[record_index].address, loc.offset_in_atom) catch error.SectionLayoutOverflow;
        }
        if (sym_kind == n_abs) return sym.value;
        return error.UndefinedSymbol;
    }
    if (defined.get(sym.name)) |info| return info.address;
    return null;
}

const SegKind = enum(u8) {
    text = 0,
    data_const = 1,
    data = 2,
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

fn displaced(address: u64, addend: i64) Error!u64 {
    const sum = @as(i128, address) + addend;
    return std.math.cast(u64, sum) orelse error.RelocationOverflow;
}

fn alignForwardU64(value: u64, alignment: u64) u64 {
    if (alignment == 0) return value;
    const mask = alignment - 1;
    return (value + mask) & ~mask;
}

fn hashU8(hasher: *std.hash.Wyhash, value: u8) void {
    hasher.update(&.{value});
}

fn hashU16(hasher: *std.hash.Wyhash, value: u16) void {
    var buf: [2]u8 = undefined;
    std.mem.writeInt(u16, &buf, value, .little);
    hasher.update(&buf);
}

fn hashU32(hasher: *std.hash.Wyhash, value: u32) void {
    var buf: [4]u8 = undefined;
    std.mem.writeInt(u32, &buf, value, .little);
    hasher.update(&buf);
}

fn hashU64(hasher: *std.hash.Wyhash, value: u64) void {
    var buf: [8]u8 = undefined;
    std.mem.writeInt(u64, &buf, value, .little);
    hasher.update(&buf);
}

fn hashBytes(hasher: *std.hash.Wyhash, bytes: []const u8) void {
    hashU64(hasher, bytes.len);
    hasher.update(bytes);
}
