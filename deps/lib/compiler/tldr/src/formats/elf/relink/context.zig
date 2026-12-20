const std = @import("std");
const root = @import("../../../root.zig");
const parser = @import("../parser.zig");
const program = @import("../program.zig");
const output_section = @import("../section.zig");
const bucket = @import("bucket.zig");
const relink_hash = @import("hash.zig");

const Allocator = std.mem.Allocator;
const incremental = root.incremental;
const model = root.model;
const ContributionKind = incremental.ContributionKind;
const ContributionRecord = incremental.ContributionRecord;
const InputChanges = incremental.InputChanges;
const Manifest = incremental.Manifest;
const ObjectFile = parser.ObjectFile;
const OutputSectionKind = output_section.OutputSectionKind;

pub const DirectRelocationTarget = struct {
    address: i128,
    size: u64,
};

const DirectExternalMap = std.StringHashMapUnmanaged(DirectRelocationTarget);

const DirectContributionIdKey = struct {
    input_index: u64,
    input_name_id: u32,
    ordinal: u32,
    kind: ContributionKind,

    fn fromContribution(contribution: ContributionRecord) DirectContributionIdKey {
        return .{
            .input_index = contribution.input_index,
            .input_name_id = contribution.input_name_id,
            .ordinal = contribution.ordinal,
            .kind = contribution.kind,
        };
    }

    fn section(input_name_id: u32, input_index: usize, section_index: u32) DirectContributionIdKey {
        return .{
            .input_index = input_index,
            .input_name_id = input_name_id,
            .ordinal = section_index,
            .kind = .section,
        };
    }
};

const DirectContributionIdKeyContext = struct {
    pub fn hash(_: DirectContributionIdKeyContext, key: DirectContributionIdKey) u64 {
        var h = key.input_index *% 0x9e3779b97f4a7c15 ^
            (@as(u64, key.input_name_id) << 32) ^
            @as(u64, key.ordinal) ^
            (@as(u64, @backingInt(key.kind)) << 56);
        h ^= h >> 30;
        h *%= 0xbf58476d1ce4e5b9;
        h ^= h >> 27;
        h *%= 0x94d049bb133111eb;
        return h ^ (h >> 31);
    }

    pub fn eql(_: DirectContributionIdKeyContext, a: DirectContributionIdKey, b: DirectContributionIdKey) bool {
        return a.input_index == b.input_index and
            a.input_name_id == b.input_name_id and
            a.ordinal == b.ordinal and
            a.kind == b.kind;
    }
};

const direct_contribution_id_key_context = DirectContributionIdKeyContext{};
const DirectContributionMap = std.HashMapUnmanaged(DirectContributionIdKey, usize, DirectContributionIdKeyContext, 80);

const DirectInputContributionGroup = struct {
    input_name_id: u32,
    indexes: std.ArrayListUnmanaged(usize) = .empty,
};

const DirectInputKey = struct {
    input_name: []const u8,
    input_index: usize,

    fn fromContribution(manifest: Manifest, contribution: ContributionRecord) DirectInputKey {
        return .{
            .input_name = manifest.string(contribution.input_name_id),
            .input_index = @intCast(contribution.input_index),
        };
    }

    fn init(input_name: []const u8, input_index: usize) DirectInputKey {
        return .{
            .input_name = input_name,
            .input_index = input_index,
        };
    }
};

const DirectInputKeyContext = struct {
    pub fn hash(_: DirectInputKeyContext, key: DirectInputKey) u64 {
        var hasher = std.hash.Wyhash.init(0x544c445244494e50);
        relink_hash.hashBytes(&hasher, key.input_name);
        relink_hash.hashU64(&hasher, key.input_index);
        return hasher.final();
    }

    pub fn eql(_: DirectInputKeyContext, a: DirectInputKey, b: DirectInputKey) bool {
        return a.input_index == b.input_index and std.mem.eql(u8, a.input_name, b.input_name);
    }
};

const direct_input_key_context = DirectInputKeyContext{};

const DirectOrdinalKey = struct {
    input_name: []const u8,
    input_index: usize,
    ordinal: u32,
};

const DirectOrdinalKeyContext = struct {
    pub fn hash(_: DirectOrdinalKeyContext, key: DirectOrdinalKey) u64 {
        var hasher = std.hash.Wyhash.init(0x544c44524f52444e);
        relink_hash.hashBytes(&hasher, key.input_name);
        relink_hash.hashU64(&hasher, key.input_index);
        relink_hash.hashU64(&hasher, key.ordinal);
        return hasher.final();
    }

    pub fn eql(_: DirectOrdinalKeyContext, a: DirectOrdinalKey, b: DirectOrdinalKey) bool {
        return a.input_index == b.input_index and
            a.ordinal == b.ordinal and
            std.mem.eql(u8, a.input_name, b.input_name);
    }
};

const direct_ordinal_key_context = DirectOrdinalKeyContext{};
const DirectOrdinalValueMap = std.HashMapUnmanaged(DirectOrdinalKey, u64, DirectOrdinalKeyContext, 80);
const DirectOrdinalSet = std.HashMapUnmanaged(DirectOrdinalKey, void, DirectOrdinalKeyContext, 80);
const DirectOrdinalSliceMap = std.HashMapUnmanaged(DirectOrdinalKey, []const incremental.MergePieceRecord, DirectOrdinalKeyContext, 80);
const DirectInputContributionMap = std.HashMapUnmanaged(DirectInputKey, DirectInputContributionGroup, DirectInputKeyContext, 80);
const DirectInputIndexListMap = std.HashMapUnmanaged(DirectInputKey, std.ArrayListUnmanaged(usize), DirectInputKeyContext, 80);

pub const DirectRelocationContext = struct {
    manifest: Manifest,
    options: model.LinkOptions,
    contributions: []const ContributionRecord,
    changed_inputs: []const bool,
    contribution_indexes: DirectContributionMap = .{},
    input_contribution_indexes: DirectInputContributionMap = .{},
    input_symtab_indexes: DirectInputIndexListMap = .{},
    proven_input_objects: []std.ArrayListUnmanaged(ObjectFile) = &.{},
    proven_unchanged_members: []std.ArrayListUnmanaged([]const u8) = &.{},
    member_updates: std.ArrayListUnmanaged(incremental.MemberHashUpdate) = .empty,
    metadata_u64_patches: std.ArrayListUnmanaged(incremental.MetadataU64Patch) = .empty,
    section_size_updates: std.ArrayListUnmanaged(incremental.SectionSizeUpdate) = .empty,
    symtab_size_updates: std.ArrayListUnmanaged(incremental.SymtabSizeUpdate) = .empty,
    eh_frame_hdr_section: ?incremental.SectionRecord = null,
    eh_frame_hdr_ranges: std.ArrayListUnmanaged(incremental.EhFrameHdrRange) = .empty,
    eh_frame_hdr_entries: std.ArrayListUnmanaged(incremental.EhFrameHdrEntry) = .empty,
    externals: DirectExternalMap = .{},
    got_named: std.StringHashMapUnmanaged(u64) = .{},
    got_local: DirectOrdinalValueMap = .{},
    discarded_sections: DirectOrdinalSet = .{},
    merge_piece_groups: DirectOrdinalSliceMap = .{},
    tls: ?program.TlsSegment = null,
    has_duplicate_contribution: bool = false,

    pub fn init(
        allocator: Allocator,
        manifest: Manifest,
        changed_inputs: []const bool,
        options: model.LinkOptions,
    ) Allocator.Error!DirectRelocationContext {
        const contributions = manifest.contributions;
        var context = DirectRelocationContext{
            .manifest = manifest,
            .options = options,
            .contributions = contributions,
            .changed_inputs = changed_inputs,
            .tls = recordedTlsSegment(manifest),
        };
        errdefer context.deinit(allocator);
        if (manifest.sorted_tables.contributions_by_input) {
            var changed_count: usize = 0;
            for (changed_inputs, 0..) |is_changed, input_index| {
                if (!is_changed) continue;
                const range = manifest.contributionIndexRangeForInput(input_index);
                changed_count += range.end - range.start;
            }
            try context.contribution_indexes.ensureTotalCapacity(allocator, @intCast(changed_count));
            var last_contrib_input_index: u64 = std.math.maxInt(u64);
            var last_contrib_name_id: u32 = std.math.maxInt(u32);
            var last_contrib_group: ?*DirectInputContributionGroup = null;
            for (changed_inputs, 0..) |is_changed, input_index| {
                if (!is_changed) continue;
                const range = manifest.contributionIndexRangeForInput(input_index);
                for (range.start..range.end) |contribution_index| {
                    const contribution = contributions[contribution_index];
                    const gop = context.contribution_indexes.getOrPutAssumeCapacityContext(
                        DirectContributionIdKey.fromContribution(contribution),
                        direct_contribution_id_key_context,
                    );
                    if (gop.found_existing) {
                        context.has_duplicate_contribution = true;
                    } else {
                        gop.value_ptr.* = contribution_index;
                    }
                    if (last_contrib_group != null and
                        contribution.input_index == last_contrib_input_index and
                        contribution.input_name_id == last_contrib_name_id)
                    {
                        try last_contrib_group.?.indexes.append(allocator, contribution_index);
                    } else {
                        const group = try context.getOrPutInputContributionGroup(allocator, contribution);
                        try group.indexes.append(allocator, contribution_index);
                        last_contrib_input_index = contribution.input_index;
                        last_contrib_name_id = contribution.input_name_id;
                        last_contrib_group = group;
                    }
                }
            }
        } else {
            var changed_count: usize = 0;
            for (contributions) |contribution| {
                if (context.inputChanged(contribution.input_index)) changed_count += 1;
            }
            try context.contribution_indexes.ensureTotalCapacity(allocator, @intCast(changed_count));
            var last_contrib_input_index: u64 = std.math.maxInt(u64);
            var last_contrib_name_id: u32 = std.math.maxInt(u32);
            var last_contrib_group: ?*DirectInputContributionGroup = null;
            for (contributions, 0..) |contribution, contribution_index| {
                if (!context.inputChanged(contribution.input_index)) continue;
                const gop = context.contribution_indexes.getOrPutAssumeCapacityContext(
                    DirectContributionIdKey.fromContribution(contribution),
                    direct_contribution_id_key_context,
                );
                if (gop.found_existing) {
                    context.has_duplicate_contribution = true;
                } else {
                    gop.value_ptr.* = contribution_index;
                }
                if (last_contrib_group != null and
                    contribution.input_index == last_contrib_input_index and
                    contribution.input_name_id == last_contrib_name_id)
                {
                    try last_contrib_group.?.indexes.append(allocator, contribution_index);
                } else {
                    const group = try context.getOrPutInputContributionGroup(allocator, contribution);
                    try group.indexes.append(allocator, contribution_index);
                    last_contrib_input_index = contribution.input_index;
                    last_contrib_name_id = contribution.input_name_id;
                    last_contrib_group = group;
                }
            }
        }
        if (manifest.sorted_tables.discarded_by_input) {
            for (changed_inputs, 0..) |is_changed, input_index| {
                if (!is_changed) continue;
                const range = manifest.discardedIndexRangeForInput(input_index);
                for (manifest.discarded_contributions[range.start..range.end]) |record| {
                    try context.discarded_sections.putContext(allocator, .{
                        .input_name = manifest.string(record.input_name_id),
                        .input_index = @intCast(record.input_index),
                        .ordinal = record.ordinal,
                    }, {}, direct_ordinal_key_context);
                }
            }
        } else {
            for (manifest.discarded_contributions) |record| {
                if (!context.inputChanged(record.input_index)) continue;
                try context.discarded_sections.putContext(allocator, .{
                    .input_name = manifest.string(record.input_name_id),
                    .input_index = @intCast(record.input_index),
                    .ordinal = record.ordinal,
                }, {}, direct_ordinal_key_context);
            }
        }
        if (bucket.isBucketMode(options) and !manifest.has_size_relocations) {
            var last_sym_input_index: u64 = std.math.maxInt(u64);
            var last_sym_name_id: u32 = std.math.maxInt(u32);
            var last_sym_list: ?*std.ArrayListUnmanaged(usize) = null;
            if (manifest.sorted_tables.symtab_by_input) {
                for (changed_inputs, 0..) |is_changed, input_index| {
                    if (!is_changed) continue;
                    const range = manifest.symtabIndexRangeForInput(input_index);
                    for (range.start..range.end) |symtab_index| {
                        const record = manifest.symtab_symbols[symtab_index];
                        if (last_sym_list != null and
                            record.input_index == last_sym_input_index and
                            record.input_name_id == last_sym_name_id)
                        {
                            try last_sym_list.?.append(allocator, symtab_index);
                        } else {
                            const list = try context.getOrPutInputSymtabList(allocator, record);
                            try list.append(allocator, symtab_index);
                            last_sym_input_index = record.input_index;
                            last_sym_name_id = record.input_name_id;
                            last_sym_list = list;
                        }
                    }
                }
            } else {
                for (manifest.symtab_symbols, 0..) |record, symtab_index| {
                    if (!context.inputChanged(record.input_index)) continue;
                    if (last_sym_list != null and
                        record.input_index == last_sym_input_index and
                        record.input_name_id == last_sym_name_id)
                    {
                        try last_sym_list.?.append(allocator, symtab_index);
                    } else {
                        const list = try context.getOrPutInputSymtabList(allocator, record);
                        try list.append(allocator, symtab_index);
                        last_sym_input_index = record.input_index;
                        last_sym_name_id = record.input_name_id;
                        last_sym_list = list;
                    }
                }
            }
        }
        if (options.eh_frame_header) {
            for (manifest.sections) |sec| {
                if (std.mem.eql(u8, manifest.string(sec.name_id), ".eh_frame_hdr") and sec.size != 0) {
                    context.eh_frame_hdr_section = sec;
                    break;
                }
            }
        }
        return context;
    }

    pub fn isSectionDiscarded(
        self: *const DirectRelocationContext,
        input_name: []const u8,
        input_index: usize,
        section_index: usize,
    ) bool {
        const ordinal = std.math.cast(u32, section_index) orelse return false;
        return self.discarded_sections.containsContext(.{
            .input_name = input_name,
            .input_index = input_index,
            .ordinal = ordinal,
        }, direct_ordinal_key_context);
    }

    fn inputChanged(self: *const DirectRelocationContext, input_index: u64) bool {
        return input_index < self.changed_inputs.len and self.changed_inputs[@intCast(input_index)];
    }

    pub fn deinit(self: *DirectRelocationContext, allocator: Allocator) void {
        var input_iterator = self.input_contribution_indexes.iterator();
        while (input_iterator.next()) |entry| entry.value_ptr.indexes.deinit(allocator);
        var symtab_iterator = self.input_symtab_indexes.iterator();
        while (symtab_iterator.next()) |entry| entry.value_ptr.deinit(allocator);
        for (self.proven_input_objects) |*objects| {
            for (objects.items) |*object| object.deinit(allocator);
            objects.deinit(allocator);
        }
        if (self.proven_input_objects.len != 0) allocator.free(self.proven_input_objects);
        for (self.proven_unchanged_members) |*members| members.deinit(allocator);
        if (self.proven_unchanged_members.len != 0) allocator.free(self.proven_unchanged_members);
        self.member_updates.deinit(allocator);
        self.metadata_u64_patches.deinit(allocator);
        self.section_size_updates.deinit(allocator);
        self.symtab_size_updates.deinit(allocator);
        self.eh_frame_hdr_ranges.deinit(allocator);
        self.eh_frame_hdr_entries.deinit(allocator);
        self.contribution_indexes.deinit(allocator);
        self.input_contribution_indexes.deinit(allocator);
        self.input_symtab_indexes.deinit(allocator);
        self.externals.deinit(allocator);
        self.got_named.deinit(allocator);
        self.got_local.deinit(allocator);
        self.discarded_sections.deinit(allocator);
        self.merge_piece_groups.deinit(allocator);
        self.* = .{ .manifest = Manifest.empty(), .options = .{}, .contributions = &.{}, .changed_inputs = &.{} };
    }

    fn getOrPutInputSymtabList(
        self: *DirectRelocationContext,
        allocator: Allocator,
        record: incremental.SymtabSymbolRecord,
    ) Allocator.Error!*std.ArrayListUnmanaged(usize) {
        const gop = try self.input_symtab_indexes.getOrPutContext(
            allocator,
            DirectInputKey.init(self.manifest.string(record.input_name_id), @intCast(record.input_index)),
            direct_input_key_context,
        );
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        return gop.value_ptr;
    }

    pub fn symtabIndexesForInputName(
        self: *const DirectRelocationContext,
        input_name: []const u8,
        input_index: usize,
    ) []const usize {
        const indexes = self.input_symtab_indexes.getContext(
            DirectInputKey.init(input_name, input_index),
            direct_input_key_context,
        ) orelse return &.{};
        return indexes.items;
    }

    fn getOrPutInputContributionGroup(
        self: *DirectRelocationContext,
        allocator: Allocator,
        contribution: ContributionRecord,
    ) Allocator.Error!*DirectInputContributionGroup {
        const gop = try self.input_contribution_indexes.getOrPutContext(
            allocator,
            DirectInputKey.fromContribution(self.manifest, contribution),
            direct_input_key_context,
        );
        if (!gop.found_existing) {
            gop.value_ptr.* = .{ .input_name_id = contribution.input_name_id };
        }
        return gop.value_ptr;
    }

    pub fn seedExternalTargets(
        self: *DirectRelocationContext,
        allocator: Allocator,
        external_targets: []const incremental.ExternalTargetRecord,
    ) Allocator.Error!void {
        try self.externals.ensureTotalCapacity(allocator, std.math.cast(u32, external_targets.len) orelse return error.OutOfMemory);
        for (external_targets) |record| {
            self.externals.putAssumeCapacity(self.manifest.string(record.name_id), .{
                .address = record.address(),
                .size = record.size,
            });
        }
    }

    pub fn seedGotEntries(
        self: *DirectRelocationContext,
        allocator: Allocator,
        got_entries: []const incremental.GotEntryRecord,
    ) Allocator.Error!void {
        if (self.manifest.sorted_tables.got_entries_partitioned) {
            for (self.changed_inputs, 0..) |is_changed, input_index| {
                if (!is_changed) continue;
                for (self.manifest.localGotEntriesForInput(input_index)) |record| {
                    try self.got_local.putContext(allocator, .{
                        .input_name = self.manifest.string(record.input_name_id),
                        .input_index = @intCast(record.input_index),
                        .ordinal = record.ordinal,
                    }, record.address, direct_ordinal_key_context);
                }
            }
            return;
        }
        for (got_entries) |record| {
            const name = self.manifest.string(record.name_id);
            if (name.len != 0) {
                try self.got_named.put(allocator, name, record.address);
                continue;
            }
            if (!self.inputChanged(record.input_index)) continue;
            try self.got_local.putContext(allocator, .{
                .input_name = self.manifest.string(record.input_name_id),
                .input_index = @intCast(record.input_index),
                .ordinal = record.ordinal,
            }, record.address, direct_ordinal_key_context);
        }
    }

    pub fn seedMergePieces(
        self: *DirectRelocationContext,
        allocator: Allocator,
        merge_pieces: []const incremental.MergePieceRecord,
    ) Allocator.Error!void {
        if (self.manifest.sorted_tables.merge_pieces_by_input) {
            for (self.changed_inputs, 0..) |is_changed, input_index| {
                if (!is_changed) continue;
                const slice = self.manifest.mergePieceRangeForInput(input_index);
                if (slice.len == 0) continue;
                var group_start: usize = 0;
                for (slice, 0..) |piece, piece_index| {
                    const start_piece = slice[group_start];
                    if (piece.ordinal == start_piece.ordinal and
                        piece.input_name_id == start_piece.input_name_id) continue;
                    try self.addMergePieceGroup(allocator, slice[group_start..piece_index]);
                    group_start = piece_index;
                }
                if (group_start < slice.len) {
                    try self.addMergePieceGroup(allocator, slice[group_start..]);
                }
            }
            return;
        }
        var group_start: usize = 0;
        for (merge_pieces, 0..) |piece, piece_index| {
            const start_piece = merge_pieces[group_start];
            if (piece.input_index == start_piece.input_index and
                piece.ordinal == start_piece.ordinal and
                piece.input_name_id == start_piece.input_name_id) continue;
            try self.addMergePieceGroup(allocator, merge_pieces[group_start..piece_index]);
            group_start = piece_index;
        }
        if (group_start < merge_pieces.len) {
            try self.addMergePieceGroup(allocator, merge_pieces[group_start..]);
        }
    }

    fn addMergePieceGroup(
        self: *DirectRelocationContext,
        allocator: Allocator,
        group: []const incremental.MergePieceRecord,
    ) Allocator.Error!void {
        const first = group[0];
        if (!self.inputChanged(first.input_index)) return;
        try self.merge_piece_groups.putContext(allocator, .{
            .input_name = self.manifest.string(first.input_name_id),
            .input_index = @intCast(first.input_index),
            .ordinal = first.ordinal,
        }, group, direct_ordinal_key_context);
    }

    pub fn gotSlotAddress(
        self: *const DirectRelocationContext,
        object: ObjectFile,
        recorded_index: usize,
        symbol_index: usize,
    ) ?u64 {
        if (symbol_index >= object.symbols.len) return null;
        const symbol = object.symbols[symbol_index];
        if (symbol.binding() != std.elf.STB_LOCAL) {
            if (self.manifest.sorted_tables.got_entries_partitioned) {
                const record = self.manifest.findNamedGotEntry(symbol.name) orelse return null;
                return record.address;
            }
            return self.got_named.get(symbol.name);
        }
        const ordinal = std.math.cast(u32, symbol_index) orelse return null;
        return self.got_local.getContext(.{
            .input_name = object.name,
            .input_index = recorded_index,
            .ordinal = ordinal,
        }, direct_ordinal_key_context);
    }

    pub fn mergePieceAddress(
        self: *const DirectRelocationContext,
        input_name: []const u8,
        input_index: usize,
        section_index: usize,
        offset: u64,
    ) ?u64 {
        const ordinal = std.math.cast(u32, section_index) orelse return null;
        const group = self.merge_piece_groups.getContext(.{
            .input_name = input_name,
            .input_index = input_index,
            .ordinal = ordinal,
        }, direct_ordinal_key_context) orelse return null;
        for (group) |piece| {
            if (offset < piece.input_offset) continue;
            if (offset >= piece.input_offset + piece.size) continue;
            return piece.address + (offset - piece.input_offset);
        }
        return null;
    }

    pub fn ensureProvenInputObjects(
        self: *DirectRelocationContext,
        allocator: Allocator,
        input_count: usize,
    ) Allocator.Error!void {
        if (input_count > self.proven_input_objects.len) {
            const proven_input_objects = try allocator.alloc(std.ArrayListUnmanaged(ObjectFile), input_count);
            @memset(proven_input_objects, .empty);
            for (self.proven_input_objects, 0..) |objects, input_index| proven_input_objects[input_index] = objects;
            if (self.proven_input_objects.len != 0) allocator.free(self.proven_input_objects);
            self.proven_input_objects = proven_input_objects;
        }
        if (input_count > self.proven_unchanged_members.len) {
            const proven_unchanged_members = try allocator.alloc(std.ArrayListUnmanaged([]const u8), input_count);
            @memset(proven_unchanged_members, .empty);
            for (self.proven_unchanged_members, 0..) |members, input_index| proven_unchanged_members[input_index] = members;
            if (self.proven_unchanged_members.len != 0) allocator.free(self.proven_unchanged_members);
            self.proven_unchanged_members = proven_unchanged_members;
        }
    }

    pub fn addProvenUnchangedMember(
        self: *DirectRelocationContext,
        allocator: Allocator,
        input_index: usize,
        member_name: []const u8,
    ) Allocator.Error!void {
        if (input_index >= self.proven_unchanged_members.len) return;
        try self.proven_unchanged_members[input_index].append(allocator, member_name);
    }

    pub fn addProvenObject(
        self: *DirectRelocationContext,
        allocator: Allocator,
        input_index: usize,
        object: ObjectFile,
    ) Allocator.Error!bool {
        if (input_index >= self.proven_input_objects.len) return false;
        try self.proven_input_objects[input_index].append(allocator, object);
        return true;
    }

    pub fn addProvenObjects(
        self: *DirectRelocationContext,
        allocator: Allocator,
        input_index: usize,
        objects: []const ObjectFile,
    ) Allocator.Error!bool {
        if (input_index >= self.proven_input_objects.len) return false;
        try self.proven_input_objects[input_index].appendSlice(allocator, objects);
        return true;
    }

    pub fn externalTarget(self: *const DirectRelocationContext, name: []const u8) ?DirectRelocationTarget {
        if (self.manifest.sorted_tables.external_targets_by_name) {
            const record = self.manifest.findExternalTarget(name) orelse return null;
            return .{
                .address = record.address(),
                .size = record.size,
            };
        }
        return self.externals.get(name);
    }

    pub fn contributionIndexesForInputName(
        self: *const DirectRelocationContext,
        input_name: []const u8,
        input_index: usize,
    ) []const usize {
        const group = self.input_contribution_indexes.getContext(
            DirectInputKey.init(input_name, input_index),
            direct_input_key_context,
        ) orelse return &.{};
        return group.indexes.items;
    }

    pub fn contributionForSection(
        self: *const DirectRelocationContext,
        input_name: []const u8,
        input_index: usize,
        section_index: usize,
    ) ?ContributionRecord {
        const ordinal = std.math.cast(u32, section_index) orelse return null;
        const group = self.input_contribution_indexes.getContext(
            DirectInputKey.init(input_name, input_index),
            direct_input_key_context,
        ) orelse return null;
        return self.contributionForKey(DirectContributionIdKey.section(group.input_name_id, input_index, ordinal));
    }

    fn contributionForKey(self: *const DirectRelocationContext, key: DirectContributionIdKey) ?ContributionRecord {
        const contribution_index = self.contribution_indexes.getContext(
            key,
            direct_contribution_id_key_context,
        ) orelse return null;
        if (contribution_index >= self.contributions.len) return null;
        const contribution = self.contributions[contribution_index];
        if (!direct_contribution_id_key_context.eql(key, DirectContributionIdKey.fromContribution(contribution))) return null;
        return contribution;
    }
};

fn recordedTlsSegment(manifest: Manifest) ?program.TlsSegment {
    var extent = program.TlsExtent{};
    for (manifest.sections) |section| {
        const name = manifest.string(section.name_id);
        for (std.enums.values(OutputSectionKind)) |kind| {
            if (!kind.isTls()) continue;
            if (!std.mem.eql(u8, name, kind.name())) continue;
            extent.add(section.file_offset, section.address, !kind.isNoBits(), section.reserved_size, section.alignment);
        }
    }
    return extent.segment();
}

pub fn changedInputFilterAlloc(
    allocator: Allocator,
    manifest: Manifest,
    input_changes: InputChanges,
) Allocator.Error![]bool {
    const changed = try allocator.alloc(bool, manifest.inputs.len);
    @memset(changed, false);
    for (input_changes.changes) |change| {
        if (change.kind != .changed) continue;
        const recorded_index = change.recorded_index orelse continue;
        if (recorded_index >= changed.len) continue;
        changed[recorded_index] = true;
    }
    return changed;
}
