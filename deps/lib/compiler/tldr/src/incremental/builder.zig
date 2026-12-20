const std = @import("std");
const parent = @import("../root.zig");
const records = @import("records.zig");
const manifest_mod = @import("manifest.zig");
const model = parent.model;

const Allocator = std.mem.Allocator;
const Strings = records.Strings;
const InputRecord = records.InputRecord;
const SectionRecord = records.SectionRecord;
const ContributionKind = records.ContributionKind;
const ContributionRecord = records.ContributionRecord;
const DiscardReason = records.DiscardReason;
const DiscardedContributionRecord = records.DiscardedContributionRecord;
const ExternalTargetRecord = records.ExternalTargetRecord;
const ArchiveMemberRecord = records.ArchiveMemberRecord;
const GotEntryRecord = records.GotEntryRecord;
const MergePieceRecord = records.MergePieceRecord;
const SymtabSymbolRecord = records.SymtabSymbolRecord;
const SortedTables = records.SortedTables;
const hashBytes = records.hashBytes;
const isSortedByInputIndex = records.isSortedByInputIndex;
const Manifest = manifest_mod.Manifest;

pub const Builder = struct {
    allocator: Allocator,
    target: model.Target,
    output_kind: model.OutputKind,
    entry_symbol_id: u32,
    image_base: u64,
    page_size: u64,
    gc_sections: bool,
    icf: model.IcfMode,
    strip_debug: bool,
    strip_all: bool = false,
    keep_local_symbols: bool = false,
    build_id: model.BuildIdMode,
    incremental_reserve_strategy: model.IncrementalReserveStrategy = .proportional,
    incremental_reserve_quantum: u64 = 64,
    exec_padding_byte: u8 = 0,
    eh_frame_header: bool = false,
    has_ifuncs: bool = false,
    has_size_relocations: bool = false,
    section_header_offset: u64 = 0,
    input_hashes_recorded: bool,
    sorted_tables: SortedTables = .{},
    contribution_records_enabled: bool,
    inputs_read_at_ns: i64,
    strings: Strings = .{},
    inputs: std.ArrayListUnmanaged(InputRecord) = .empty,
    sections: std.ArrayListUnmanaged(SectionRecord) = .empty,
    contributions: std.ArrayListUnmanaged(ContributionRecord) = .empty,
    discarded_contributions: std.ArrayListUnmanaged(DiscardedContributionRecord) = .empty,
    external_targets: std.ArrayListUnmanaged(ExternalTargetRecord) = .empty,
    archive_members: std.ArrayListUnmanaged(ArchiveMemberRecord) = .empty,
    got_entries: std.ArrayListUnmanaged(GotEntryRecord) = .empty,
    merge_pieces: std.ArrayListUnmanaged(MergePieceRecord) = .empty,
    symtab_symbols: std.ArrayListUnmanaged(SymtabSymbolRecord) = .empty,

    pub fn init(allocator: Allocator, options: model.LinkOptions) Allocator.Error!Builder {
        const incremental_records_enabled = options.incremental_mode != .off;
        var builder = Builder{
            .allocator = allocator,
            .target = options.target,
            .output_kind = options.output_kind,
            .entry_symbol_id = 0,
            .image_base = options.image_base,
            .page_size = options.page_size,
            .gc_sections = options.gc_sections,
            .icf = options.icf,
            .strip_debug = options.strip_debug,
            .strip_all = options.strip_all,
            .keep_local_symbols = options.keep_local_symbols,
            .build_id = options.build_id,
            .incremental_reserve_strategy = options.incremental_reserve_strategy,
            .incremental_reserve_quantum = options.incremental_reserve_quantum,
            .exec_padding_byte = options.exec_padding_byte,
            .eh_frame_header = options.eh_frame_header,
            .input_hashes_recorded = incremental_records_enabled,
            .contribution_records_enabled = incremental_records_enabled,
            .inputs_read_at_ns = options.inputs_read_at_ns,
        };
        errdefer builder.deinit();
        builder.entry_symbol_id = try builder.strings.intern(allocator, options.entry_symbol);
        return builder;
    }

    pub fn recordsContributions(self: Builder) bool {
        return self.contribution_records_enabled;
    }

    pub fn deinit(self: *Builder) void {
        self.strings.deinit(self.allocator);
        self.inputs.deinit(self.allocator);
        self.sections.deinit(self.allocator);
        self.contributions.deinit(self.allocator);
        self.discarded_contributions.deinit(self.allocator);
        self.external_targets.deinit(self.allocator);
        self.archive_members.deinit(self.allocator);
        self.got_entries.deinit(self.allocator);
        self.merge_pieces.deinit(self.allocator);
        self.symtab_symbols.deinit(self.allocator);
        self.* = undefined;
    }

    pub fn addInput(self: *Builder, input: model.Input) Allocator.Error!void {
        const hash = if (self.input_hashes_recorded) (input.content_hash orelse hashBytes(input.bytes)) else 0;
        const identity = input.identity orelse model.InputIdentity{ .mtime_ns = 0, .inode = 0 };
        try self.inputs.append(self.allocator, .{
            .name_id = try self.strings.intern(self.allocator, input.name),
            .size = input.bytes.len,
            .hash = hash,
            .mtime_ns = identity.mtime_ns,
            .inode = identity.inode,
            .identity_recorded = input.identity != null,
            .link_hash = hash,
        });
    }

    pub fn setInputLinkHash(self: *Builder, input_index: usize, link_hash: u64) void {
        if (!self.input_hashes_recorded) return;
        if (input_index >= self.inputs.items.len) return;
        self.inputs.items[input_index].link_hash = link_hash;
    }

    pub fn setInputSelectionHash(self: *Builder, input_index: usize, selection_hash: u64) void {
        if (!self.input_hashes_recorded) return;
        if (input_index >= self.inputs.items.len) return;
        self.inputs.items[input_index].selection_hash = selection_hash;
    }

    pub fn addArchiveMember(
        self: *Builder,
        input_index: usize,
        name: []const u8,
        hash: u64,
        link_hash: u64,
        selected: bool,
    ) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;

        try self.archive_members.append(self.allocator, .{
            .input_index = input_index,
            .name_id = try self.strings.intern(self.allocator, name),
            .hash = hash,
            .link_hash = link_hash,
            .selected = selected,
        });
    }

    pub fn addSection(
        self: *Builder,
        name: []const u8,
        address: u64,
        file_offset: u64,
        size: u64,
        reserved_size: u64,
        alignment: u64,
    ) Allocator.Error!void {
        try self.sections.append(self.allocator, .{
            .name_id = try self.strings.intern(self.allocator, name),
            .address = address,
            .file_offset = file_offset,
            .size = size,
            .reserved_size = reserved_size,
            .alignment = alignment,
        });
    }

    pub fn addContribution(
        self: *Builder,
        input_name: []const u8,
        input_index: usize,
        kind: ContributionKind,
        name: []const u8,
        ordinal: u32,
        output_section_name: []const u8,
        address: u64,
        file_offset: u64,
        size: u64,
        reserved_size: u64,
        alignment: u64,
    ) Allocator.Error!void {
        return try self.addContributionWithFileSize(
            input_name,
            input_index,
            kind,
            name,
            ordinal,
            output_section_name,
            address,
            file_offset,
            size,
            size,
            reserved_size,
            alignment,
        );
    }

    pub fn addContributionWithFileSize(
        self: *Builder,
        input_name: []const u8,
        input_index: usize,
        kind: ContributionKind,
        name: []const u8,
        ordinal: u32,
        output_section_name: []const u8,
        address: u64,
        file_offset: u64,
        size: u64,
        file_size: u64,
        reserved_size: u64,
        alignment: u64,
    ) Allocator.Error!void {
        return self.addContributionWithHash(
            input_name,
            input_index,
            kind,
            name,
            ordinal,
            output_section_name,
            address,
            file_offset,
            size,
            file_size,
            0,
            reserved_size,
            alignment,
        );
    }

    pub fn internString(self: *Builder, bytes: []const u8) Allocator.Error!u32 {
        return try self.strings.intern(self.allocator, bytes);
    }

    pub fn ensureContributionCapacity(
        self: *Builder,
        extra_contributions: usize,
        extra_strings: usize,
        extra_string_bytes: usize,
    ) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;
        try self.contributions.ensureUnusedCapacity(self.allocator, extra_contributions);
        try self.strings.ensureUnusedCapacity(self.allocator, extra_strings, extra_string_bytes);
    }

    pub fn ensureSymtabCapacity(self: *Builder, extra_symbols: usize) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;
        try self.symtab_symbols.ensureUnusedCapacity(self.allocator, extra_symbols);
    }

    pub fn addContributionWithHash(
        self: *Builder,
        input_name: []const u8,
        input_index: usize,
        kind: ContributionKind,
        name: []const u8,
        ordinal: u32,
        output_section_name: []const u8,
        address: u64,
        file_offset: u64,
        size: u64,
        file_size: u64,
        content_hash: u64,
        reserved_size: u64,
        alignment: u64,
    ) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;
        return self.addContributionWithIds(
            try self.strings.intern(self.allocator, input_name),
            input_index,
            kind,
            name,
            ordinal,
            try self.strings.intern(self.allocator, output_section_name),
            address,
            file_offset,
            size,
            file_size,
            content_hash,
            reserved_size,
            alignment,
        );
    }

    pub fn addContributionWithIds(
        self: *Builder,
        input_name_id: u32,
        input_index: usize,
        kind: ContributionKind,
        name: []const u8,
        ordinal: u32,
        output_section_name_id: u32,
        address: u64,
        file_offset: u64,
        size: u64,
        file_size: u64,
        content_hash: u64,
        reserved_size: u64,
        alignment: u64,
    ) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;

        try self.contributions.append(self.allocator, .{
            .input_name_id = input_name_id,
            .input_index = input_index,
            .kind = kind,
            .name_id = try self.strings.intern(self.allocator, name),
            .ordinal = ordinal,
            .output_section_name_id = output_section_name_id,
            .address = address,
            .file_offset = file_offset,
            .size = size,
            .file_size = file_size,
            .content_hash = content_hash,
            .reserved_size = reserved_size,
            .alignment = alignment,
        });
    }

    pub fn addDiscardedContribution(
        self: *Builder,
        input_name: []const u8,
        input_index: usize,
        name: []const u8,
        ordinal: u32,
        reason: DiscardReason,
        size: u64,
        alignment: u64,
    ) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;

        try self.discarded_contributions.append(self.allocator, .{
            .input_name_id = try self.strings.intern(self.allocator, input_name),
            .input_index = input_index,
            .name_id = try self.strings.intern(self.allocator, name),
            .ordinal = ordinal,
            .reason = reason,
            .size = size,
            .alignment = alignment,
        });
    }

    pub fn addExternalTarget(
        self: *Builder,
        name: []const u8,
        resolved_address: i128,
        size: u64,
    ) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;

        const name_id = try self.strings.intern(self.allocator, name);
        const record = ExternalTargetRecord.fromResolved(name_id, resolved_address, size) orelse return;
        try self.external_targets.append(self.allocator, record);
    }

    pub fn addGotEntry(
        self: *Builder,
        input_index: usize,
        input_name: []const u8,
        ordinal: u32,
        name: []const u8,
        address: u64,
    ) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;

        try self.got_entries.append(self.allocator, .{
            .input_index = input_index,
            .input_name_id = try self.strings.intern(self.allocator, input_name),
            .ordinal = ordinal,
            .name_id = try self.strings.intern(self.allocator, name),
            .address = address,
        });
    }

    pub fn addMergePiece(
        self: *Builder,
        input_index: usize,
        input_name: []const u8,
        ordinal: u32,
        input_offset: u64,
        size: u64,
        address: u64,
    ) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;

        try self.merge_pieces.append(self.allocator, .{
            .input_index = input_index,
            .input_name_id = try self.strings.intern(self.allocator, input_name),
            .ordinal = ordinal,
            .input_offset = input_offset,
            .size = size,
            .address = address,
        });
    }

    pub fn setLinkMetadata(self: *Builder, has_ifuncs: bool, has_size_relocations: bool) void {
        self.has_ifuncs = has_ifuncs;
        self.has_size_relocations = has_size_relocations;
    }

    pub fn setSectionHeaderOffset(self: *Builder, section_header_offset: u64) void {
        self.section_header_offset = section_header_offset;
    }

    pub fn addSymtabSymbol(
        self: *Builder,
        file_offset: u64,
        input_index: usize,
        input_name: []const u8,
        ordinal: u32,
        symbol_size: u64,
    ) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;
        return self.addSymtabSymbolWithNameId(
            file_offset,
            input_index,
            try self.strings.intern(self.allocator, input_name),
            ordinal,
            symbol_size,
        );
    }

    pub fn addSymtabSymbolWithNameId(
        self: *Builder,
        file_offset: u64,
        input_index: usize,
        input_name_id: u32,
        ordinal: u32,
        symbol_size: u64,
    ) Allocator.Error!void {
        if (!self.contribution_records_enabled) return;

        try self.symtab_symbols.append(self.allocator, .{
            .file_offset = file_offset,
            .symbol_size = symbol_size,
            .input_index = input_index,
            .input_name_id = input_name_id,
            .ordinal = ordinal,
        });
    }

    pub fn sortTablesForFastRelink(self: *Builder) void {
        if (!isSortedByInputIndex(ContributionRecord, self.contributions.items)) {
            std.mem.sort(ContributionRecord, self.contributions.items, {}, struct {
                fn less(_: void, a: ContributionRecord, b: ContributionRecord) bool {
                    if (a.input_index != b.input_index) return a.input_index < b.input_index;
                    if (a.input_name_id != b.input_name_id) return a.input_name_id < b.input_name_id;
                    if (a.kind != b.kind) return @backingInt(a.kind) < @backingInt(b.kind);
                    return a.ordinal < b.ordinal;
                }
            }.less);
        }
        self.sorted_tables.contributions_by_input = true;

        if (!isSortedByInputIndex(DiscardedContributionRecord, self.discarded_contributions.items)) {
            std.mem.sort(DiscardedContributionRecord, self.discarded_contributions.items, {}, struct {
                fn less(_: void, a: DiscardedContributionRecord, b: DiscardedContributionRecord) bool {
                    if (a.input_index != b.input_index) return a.input_index < b.input_index;
                    if (a.input_name_id != b.input_name_id) return a.input_name_id < b.input_name_id;
                    return a.ordinal < b.ordinal;
                }
            }.less);
        }
        self.sorted_tables.discarded_by_input = true;

        const strings = &self.strings;
        var ext_sorted = true;
        if (self.external_targets.items.len > 1) {
            for (self.external_targets.items[1..], 0..) |cur, i| {
                const prev = self.external_targets.items[i];
                if (std.mem.order(u8, strings.get(prev.name_id), strings.get(cur.name_id)) == .gt) {
                    ext_sorted = false;
                    break;
                }
            }
        }
        if (!ext_sorted) {
            std.mem.sort(ExternalTargetRecord, self.external_targets.items, strings, struct {
                fn less(s: *const Strings, a: ExternalTargetRecord, b: ExternalTargetRecord) bool {
                    return std.mem.lessThan(u8, s.get(a.name_id), s.get(b.name_id));
                }
            }.less);
        }
        self.sorted_tables.external_targets_by_name = true;

        var got_sorted = true;
        if (self.got_entries.items.len > 1) {
            for (self.got_entries.items[1..], 0..) |cur, i| {
                const prev = self.got_entries.items[i];
                const prev_name = strings.get(prev.name_id);
                const cur_name = strings.get(cur.name_id);
                const prev_named = prev_name.len != 0;
                const cur_named = cur_name.len != 0;
                if (prev_named and !cur_named) {
                    got_sorted = false;
                    break;
                }
                if (!prev_named and !cur_named) {
                    if (prev.input_index > cur.input_index) {
                        got_sorted = false;
                        break;
                    }
                } else if (prev_named and cur_named) {
                    if (std.mem.order(u8, prev_name, cur_name) == .gt) {
                        got_sorted = false;
                        break;
                    }
                }
            }
        }
        if (!got_sorted) {
            std.mem.sort(GotEntryRecord, self.got_entries.items, strings, struct {
                fn less(s: *const Strings, a: GotEntryRecord, b: GotEntryRecord) bool {
                    const a_name = s.get(a.name_id);
                    const b_name = s.get(b.name_id);
                    const a_named = a_name.len != 0;
                    const b_named = b_name.len != 0;
                    if (a_named != b_named) return !a_named;
                    if (!a_named) {
                        if (a.input_index != b.input_index) return a.input_index < b.input_index;
                        if (a.input_name_id != b.input_name_id) return a.input_name_id < b.input_name_id;
                        return a.ordinal < b.ordinal;
                    }
                    return std.mem.lessThan(u8, a_name, b_name);
                }
            }.less);
        }
        self.sorted_tables.got_entries_partitioned = true;

        var merge_sorted = true;
        if (self.merge_pieces.items.len > 1) {
            for (self.merge_pieces.items[1..], 0..) |cur, i| {
                const prev = self.merge_pieces.items[i];
                if (prev.input_index > cur.input_index or
                    (prev.input_index == cur.input_index and prev.input_name_id > cur.input_name_id) or
                    (prev.input_index == cur.input_index and prev.input_name_id == cur.input_name_id and prev.ordinal > cur.ordinal))
                {
                    merge_sorted = false;
                    break;
                }
            }
        }
        if (!merge_sorted) {
            std.mem.sort(MergePieceRecord, self.merge_pieces.items, {}, struct {
                fn less(_: void, a: MergePieceRecord, b: MergePieceRecord) bool {
                    if (a.input_index != b.input_index) return a.input_index < b.input_index;
                    if (a.input_name_id != b.input_name_id) return a.input_name_id < b.input_name_id;
                    if (a.ordinal != b.ordinal) return a.ordinal < b.ordinal;
                    return a.input_offset < b.input_offset;
                }
            }.less);
        }
        self.sorted_tables.merge_pieces_by_input = true;

        if (!isSortedByInputIndex(SymtabSymbolRecord, self.symtab_symbols.items)) {
            std.mem.sort(SymtabSymbolRecord, self.symtab_symbols.items, {}, struct {
                fn less(_: void, a: SymtabSymbolRecord, b: SymtabSymbolRecord) bool {
                    if (a.input_index != b.input_index) return a.input_index < b.input_index;
                    if (a.input_name_id != b.input_name_id) return a.input_name_id < b.input_name_id;
                    return a.ordinal < b.ordinal;
                }
            }.less);
        }
        self.sorted_tables.symtab_by_input = true;
    }

    pub fn finish(self: *Builder) Allocator.Error!Manifest {
        var strings = self.strings;
        self.strings = .{};
        errdefer strings.deinit(self.allocator);
        strings.ids.deinit(self.allocator);
        strings.ids = .empty;
        const inputs = try self.inputs.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(inputs);
        const sections = try self.sections.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(sections);
        const contributions = try self.contributions.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(contributions);
        const discarded_contributions = try self.discarded_contributions.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(discarded_contributions);
        const external_targets = try self.external_targets.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(external_targets);
        const archive_members = try self.archive_members.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(archive_members);
        const got_entries = try self.got_entries.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(got_entries);
        const merge_pieces = try self.merge_pieces.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(merge_pieces);
        const symtab_symbols = try self.symtab_symbols.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(symtab_symbols);
        return .{
            .target = self.target,
            .output_kind = self.output_kind,
            .entry_symbol_id = self.entry_symbol_id,
            .image_base = self.image_base,
            .page_size = self.page_size,
            .gc_sections = self.gc_sections,
            .icf = self.icf,
            .strip_debug = self.strip_debug,
            .strip_all = self.strip_all,
            .keep_local_symbols = self.keep_local_symbols,
            .build_id = self.build_id,
            .incremental_reserve_strategy = self.incremental_reserve_strategy,
            .incremental_reserve_quantum = self.incremental_reserve_quantum,
            .exec_padding_byte = self.exec_padding_byte,
            .eh_frame_header = self.eh_frame_header,
            .has_ifuncs = self.has_ifuncs,
            .has_size_relocations = self.has_size_relocations,
            .section_header_offset = self.section_header_offset,
            .input_hashes_recorded = self.input_hashes_recorded,
            .sorted_tables = self.sorted_tables,
            .inputs_read_at_ns = self.inputs_read_at_ns,
            .strings = strings,
            .inputs = inputs,
            .sections = sections,
            .contributions = contributions,
            .discarded_contributions = discarded_contributions,
            .external_targets = external_targets,
            .archive_members = archive_members,
            .got_entries = got_entries,
            .merge_pieces = merge_pieces,
            .symtab_symbols = symtab_symbols,
            .owned = .{
                .inputs = true,
                .sections = true,
                .contributions = true,
                .discarded_contributions = true,
                .external_targets = true,
                .archive_members = true,
                .got_entries = true,
                .merge_pieces = true,
                .symtab_symbols = true,
            },
        };
    }
};
