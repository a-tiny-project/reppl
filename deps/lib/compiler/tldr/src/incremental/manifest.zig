const std = @import("std");
const parent = @import("../root.zig");
const format = @import("format.zig");
const patch = @import("patch.zig");
const records = @import("records.zig");
const input_changes_mod = @import("input_changes.zig");
const builder_mod = @import("builder.zig");
const model = parent.model;

const Allocator = std.mem.Allocator;

pub const StringSpan = records.StringSpan;
pub const Strings = records.Strings;
pub const InputRecord = records.InputRecord;
pub const SectionRecord = records.SectionRecord;
pub const ContributionKind = records.ContributionKind;
pub const ContributionRecord = records.ContributionRecord;
pub const DiscardReason = records.DiscardReason;
pub const DiscardedContributionRecord = records.DiscardedContributionRecord;
pub const ExternalTargetRecord = records.ExternalTargetRecord;
pub const ArchiveMemberRecord = records.ArchiveMemberRecord;
pub const GotEntryRecord = records.GotEntryRecord;
pub const MergePieceRecord = records.MergePieceRecord;
pub const SymtabSymbolRecord = records.SymtabSymbolRecord;
pub const manifest_binary_protocol = records.manifest_binary_protocol;
pub const SortedTables = records.SortedTables;
pub const IndexRange = records.IndexRange;
pub const RecordOwnership = records.RecordOwnership;
pub const hashBytes = records.hashBytes;
const inputIndexRange = records.inputIndexRange;

pub const InputChangeKind = input_changes_mod.InputChangeKind;
pub const InputChange = input_changes_mod.InputChange;
pub const InputChangeSummary = input_changes_mod.InputChangeSummary;
pub const InputContributionSummary = input_changes_mod.InputContributionSummary;
pub const InputChanges = input_changes_mod.InputChanges;
pub const RecordedInputs = input_changes_mod.RecordedInputs;
pub const InputChangeStorage = input_changes_mod.InputChangeStorage;
pub const inputContentUnchanged = input_changes_mod.inputContentUnchanged;
const identityRecorded = input_changes_mod.identityRecorded;

pub const Builder = builder_mod.Builder;

pub const RelinkDecision = enum {
    reuse_output,
    in_place,
    full_link,
};

pub const RelinkBlocker = enum {
    incremental_disabled,
    input_hashes_unrecorded,
    compatibility_mismatch,
    input_changed,
    input_added,
    input_removed,
    input_reordered,
    replacement_missing,
    replacement_not_changed,
    replacement_unpatchable,
    replacement_layout_changed,
    replacement_grew_past_reserve,
    replacement_alignment_increased,
};

pub const RelinkPlan = struct {
    decision: RelinkDecision,
    blocker: ?RelinkBlocker = null,
    blocking_change_index: ?usize = null,
    blocking_replacement_index: ?usize = null,
    input_summary: InputChangeSummary = .{},
    affected_contributions: InputContributionSummary = .{},
};

pub const ReplacementContribution = patch.ReplacementContribution;
pub const freeReplacementContributions = patch.freeReplacementContributions;
pub const DirectRelinkEvidence = patch.DirectRelinkEvidence;
pub const MemberHashUpdate = patch.MemberHashUpdate;
pub const MetadataU64Patch = patch.MetadataU64Patch;
pub const SectionSizeUpdate = patch.SectionSizeUpdate;
pub const SymtabSizeUpdate = patch.SymtabSizeUpdate;
pub const PatchDecision = patch.PatchDecision;
pub const PatchBlocker = patch.PatchBlocker;
pub const PatchPlan = patch.PatchPlan;
pub const PatchApplication = patch.PatchApplication;
pub const PatchApplyError = patch.PatchApplyError;
pub const IndexError = patch.IndexError;
pub const ContributionIndex = patch.ContributionIndex;

pub const RelinkApplyError = InputChangeStorage.Exhaustion || PatchApplyError;
pub const RelinkManifestUpdateError = Allocator.Error || error{
    RelinkUpdateRequiresInPlacePlan,
    ReplacementMissing,
    MemberMissing,
    SectionMissing,
    SymtabMissing,
};

pub const RelinkApplication = struct {
    plan: RelinkPlan,
    contributions_written: usize = 0,
    bytes_written: usize = 0,
    zero_fill_bytes: usize = 0,
};

const replacement_accounting_index_limit = 512;

pub const Manifest = struct {
    target: model.Target,
    output_kind: model.OutputKind,
    entry_symbol_id: u32 = 0,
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
    inputs_read_at_ns: i64 = 0,
    output_identity: OutputIdentity = .{},
    strings: Strings = .{},
    inputs: []InputRecord = &.{},
    sections: []SectionRecord = &.{},
    contributions: []ContributionRecord = &.{},
    discarded_contributions: []DiscardedContributionRecord = &.{},
    external_targets: []ExternalTargetRecord = &.{},
    archive_members: []ArchiveMemberRecord = &.{},
    got_entries: []GotEntryRecord = &.{},
    merge_pieces: []MergePieceRecord = &.{},
    symtab_symbols: []SymtabSymbolRecord = &.{},
    owned: RecordOwnership = .{},

    pub const OutputIdentity = extern struct {
        size: u64 = 0,
        content_hash: u64 = 0,
        verified_inode: u64 = 0,
        verified_mtime_ns: i64 = 0,
        verified_ctime_ns: i64 = 0,

        pub fn of(bytes: []const u8) OutputIdentity {
            return .{ .size = bytes.len, .content_hash = hashBytes(bytes) };
        }

        pub fn matches(self: OutputIdentity, bytes: []const u8) bool {
            return self.size != 0 and self.size == bytes.len and self.content_hash == hashBytes(bytes);
        }

        pub fn verify(self: OutputIdentity, bytes: []const u8, stat: std.Io.File.Stat, observed_ns: i128) ?OutputIdentity {
            if (self.size == 0 or self.size != bytes.len or self.size != stat.size) return null;
            const mtime = std.math.cast(i64, stat.mtime.nanoseconds) orelse 0;
            const ctime = std.math.cast(i64, stat.ctime.nanoseconds) orelse 0;
            var verified = OutputIdentity{ .size = self.size, .content_hash = self.content_hash };
            if (stat.inode != 0 and mtime > 0 and ctime > 0 and
                observed_ns >= @as(i128, @max(mtime, ctime)) + input_changes_mod.input_timestamp_granularity_ns)
            {
                verified.verified_inode = stat.inode;
                verified.verified_mtime_ns = mtime;
                verified.verified_ctime_ns = ctime;
                if (std.meta.eql(self, verified)) return self;
            }
            return if (self.matches(bytes)) verified else null;
        }
    };

    pub fn empty() Manifest {
        return .{
            .target = .{},
            .output_kind = .executable,
            .image_base = 0,
            .page_size = 0,
            .gc_sections = false,
            .icf = .off,
            .strip_debug = false,
            .build_id = .none,
            .input_hashes_recorded = false,
        };
    }

    pub fn fromBinary(allocator: Allocator, bytes: []u8, worker_budget: usize) !Manifest {
        return try format.manifestFromBinary(allocator, bytes, worker_budget);
    }

    pub fn string(self: *const Manifest, id: u32) []const u8 {
        return self.strings.get(id);
    }

    pub fn entrySymbol(self: *const Manifest) []const u8 {
        if (self.strings.count() == 0) return "";
        return self.strings.get(self.entry_symbol_id);
    }

    pub fn deinit(self: *Manifest, allocator: Allocator) void {
        if (self.owned.inputs and self.inputs.len != 0) allocator.free(self.inputs);
        if (self.owned.sections and self.sections.len != 0) allocator.free(self.sections);
        if (self.owned.contributions and self.contributions.len != 0) allocator.free(self.contributions);
        if (self.owned.discarded_contributions and self.discarded_contributions.len != 0) allocator.free(self.discarded_contributions);
        if (self.owned.external_targets and self.external_targets.len != 0) allocator.free(self.external_targets);
        if (self.owned.archive_members and self.archive_members.len != 0) allocator.free(self.archive_members);
        if (self.owned.got_entries and self.got_entries.len != 0) allocator.free(self.got_entries);
        if (self.owned.merge_pieces and self.merge_pieces.len != 0) allocator.free(self.merge_pieces);
        if (self.owned.symtab_symbols and self.symtab_symbols.len != 0) allocator.free(self.symtab_symbols);
        self.strings.deinit(allocator);
        self.* = empty();
    }

    pub fn take(self: *Manifest) Manifest {
        const manifest = self.*;
        self.* = empty();
        return manifest;
    }

    pub fn canReuseFor(self: Manifest, options: model.LinkOptions, inputs: []const model.Input) bool {
        if (!self.input_hashes_recorded) return false;
        if (!self.canReuseOptions(options)) return false;
        if (self.inputs.len != inputs.len) return false;

        for (inputs, 0..) |input, index| {
            const record = self.inputs[index];
            if (!std.mem.eql(u8, self.string(record.name_id), input.name)) return false;
            if (!inputContentUnchanged(record, input, self.inputs_read_at_ns)) return false;
        }
        return true;
    }

    pub fn canReuseOptions(self: Manifest, options: model.LinkOptions) bool {
        if (options.incremental_mode == .off) return false;
        if (options.linker_script != null or options.emit_relocs) return false;
        if (self.target.object_format != options.target.object_format) return false;
        if (self.target.architecture != options.target.architecture) return false;
        if (self.target.endianness != options.target.endianness) return false;
        if (self.target.pointer_width_bits != options.target.pointer_width_bits) return false;
        if (self.output_kind != options.output_kind) return false;
        if (self.image_base != options.image_base) return false;
        if (self.page_size != options.page_size) return false;
        if (self.gc_sections != options.gc_sections) return false;
        if (self.icf != options.icf) return false;
        if (self.strip_debug != options.strip_debug) return false;
        if (self.strip_all != options.strip_all) return false;
        if (self.keep_local_symbols != options.keep_local_symbols) return false;
        if (self.build_id != options.build_id) return false;
        if (self.incremental_reserve_strategy != options.incremental_reserve_strategy) return false;
        if (options.incremental_reserve_strategy == .bucket and self.incremental_reserve_quantum != options.incremental_reserve_quantum) return false;
        if (self.exec_padding_byte != options.exec_padding_byte) return false;
        if (self.eh_frame_header != options.eh_frame_header) return false;
        if (!std.mem.eql(u8, self.entrySymbol(), options.entry_symbol)) return false;
        return true;
    }

    pub fn planContributionReplacement(
        self: Manifest,
        replacements: []const ReplacementContribution,
    ) PatchPlan {
        return patch.planContributionReplacement(self, replacements);
    }

    pub fn applyContributionReplacement(
        self: Manifest,
        image: []u8,
        replacements: []const ReplacementContribution,
    ) PatchApplyError!PatchApplication {
        return try patch.applyContributionReplacement(self, image, replacements);
    }

    pub fn formatTextAlloc(self: Manifest, allocator: Allocator) ![]u8 {
        return try format.textAlloc(self, allocator);
    }

    pub fn scalarPatchesAlloc(
        self: Manifest,
        allocator: Allocator,
        encoded: []const u8,
        input_indexes: []const usize,
        contribution_indexes: []const usize,
        archive_member_indexes: []const usize,
    ) ![]format.ManifestFieldPatch {
        return format.manifestScalarPatchesWithSectionsAlloc(allocator, encoded, self, input_indexes, &.{}, contribution_indexes, archive_member_indexes);
    }

    pub fn scalarPatchesWithSectionsAlloc(
        self: Manifest,
        allocator: Allocator,
        encoded: []const u8,
        input_indexes: []const usize,
        section_indexes: []const usize,
        contribution_indexes: []const usize,
        archive_member_indexes: []const usize,
    ) ![]format.ManifestFieldPatch {
        return format.manifestScalarPatchesWithUpdatesAlloc(allocator, encoded, self, input_indexes, section_indexes, contribution_indexes, archive_member_indexes, &.{});
    }

    pub fn scalarPatchesWithUpdatesAlloc(
        self: Manifest,
        allocator: Allocator,
        encoded: []const u8,
        input_indexes: []const usize,
        section_indexes: []const usize,
        contribution_indexes: []const usize,
        archive_member_indexes: []const usize,
        symtab_indexes: []const usize,
    ) ![]format.ManifestFieldPatch {
        return format.manifestScalarPatchesWithUpdatesAlloc(allocator, encoded, self, input_indexes, section_indexes, contribution_indexes, archive_member_indexes, symtab_indexes);
    }

    pub fn scalarPatchesForUpdatesAlloc(
        self: Manifest,
        allocator: Allocator,
        encoded: []const u8,
        updates: PreparedState.RecordUpdates,
    ) ![]format.ManifestFieldPatch {
        return format.manifestScalarPatchesWithUpdatesAlloc(
            allocator,
            encoded,
            self,
            updates.input_indexes.items,
            updates.section_indexes.items,
            updates.contribution_indexes.items,
            updates.archive_member_indexes.items,
            updates.symtab_indexes.items,
        );
    }

    pub fn formatBinaryAlloc(self: Manifest, allocator: Allocator) ![]u8 {
        return try format.binaryAlloc(self, allocator);
    }

    pub fn writeBinary(self: Manifest, writer: *std.Io.Writer) !void {
        try format.writeBinary(self, writer);
    }

    pub fn writeText(self: Manifest, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        try format.writeText(self, writer);
    }

    pub fn findExternalTarget(self: Manifest, name: []const u8) ?ExternalTargetRecord {
        std.debug.assert(self.sorted_tables.external_targets_by_name);
        var lo: usize = 0;
        var hi: usize = self.external_targets.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            const rec = self.external_targets[mid];
            switch (std.mem.order(u8, self.string(rec.name_id), name)) {
                .eq => return rec,
                .lt => lo = mid + 1,
                .gt => hi = mid,
            }
        }
        return null;
    }

    pub fn contributionIndexRangeForInput(self: Manifest, input_index: usize) IndexRange {
        std.debug.assert(self.sorted_tables.contributions_by_input);
        return inputIndexRange(ContributionRecord, self.contributions, input_index);
    }

    pub fn discardedIndexRangeForInput(self: Manifest, input_index: usize) IndexRange {
        std.debug.assert(self.sorted_tables.discarded_by_input);
        return inputIndexRange(DiscardedContributionRecord, self.discarded_contributions, input_index);
    }

    pub fn symtabIndexRangeForInput(self: Manifest, input_index: usize) IndexRange {
        std.debug.assert(self.sorted_tables.symtab_by_input);
        return inputIndexRange(SymtabSymbolRecord, self.symtab_symbols, input_index);
    }

    pub fn mergePieceRangeForInput(self: Manifest, input_index: usize) []const MergePieceRecord {
        std.debug.assert(self.sorted_tables.merge_pieces_by_input);
        const range = inputIndexRange(MergePieceRecord, self.merge_pieces, input_index);
        return self.merge_pieces[range.start..range.end];
    }

    fn gotNamedSplitIndex(self: Manifest) usize {
        var lo: usize = 0;
        var hi: usize = self.got_entries.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (self.string(self.got_entries[mid].name_id).len == 0) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    pub fn localGotEntriesForInput(self: Manifest, input_index: usize) []const GotEntryRecord {
        std.debug.assert(self.sorted_tables.got_entries_partitioned);
        const split = self.gotNamedSplitIndex();
        const locals = self.got_entries[0..split];
        const range = inputIndexRange(GotEntryRecord, locals, input_index);
        return locals[range.start..range.end];
    }

    pub fn findNamedGotEntry(self: Manifest, name: []const u8) ?GotEntryRecord {
        std.debug.assert(self.sorted_tables.got_entries_partitioned);
        const split = self.gotNamedSplitIndex();
        const named = self.got_entries[split..];
        var lo: usize = 0;
        var hi: usize = named.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            const rec = named[mid];
            switch (std.mem.order(u8, self.string(rec.name_id), name)) {
                .eq => return rec,
                .lt => lo = mid + 1,
                .gt => hi = mid,
            }
        }
        return null;
    }
};

pub const PreparedState = struct {
    manifest: Manifest,
    contribution_index: ?ContributionIndex = null,
    input_contributions: []InputContributionSummary = &.{},

    pub const RecordUpdates = struct {
        input_indexes: std.ArrayListUnmanaged(usize) = .empty,
        section_indexes: std.ArrayListUnmanaged(usize) = .empty,
        contribution_indexes: std.ArrayListUnmanaged(usize) = .empty,
        archive_member_indexes: std.ArrayListUnmanaged(usize) = .empty,
        symtab_indexes: std.ArrayListUnmanaged(usize) = .empty,

        pub fn deinit(self: *RecordUpdates, allocator: Allocator) void {
            self.input_indexes.deinit(allocator);
            self.section_indexes.deinit(allocator);
            self.contribution_indexes.deinit(allocator);
            self.archive_member_indexes.deinit(allocator);
            self.symtab_indexes.deinit(allocator);
        }
    };

    pub fn fromOwnedManifest(allocator: Allocator, manifest: Manifest) Allocator.Error!PreparedState {
        var owned_manifest = manifest;
        errdefer owned_manifest.deinit(allocator);

        const input_contributions = try buildInputContributionSummaries(allocator, owned_manifest);
        errdefer if (input_contributions.len != 0) allocator.free(input_contributions);

        return .{
            .manifest = owned_manifest,
            .input_contributions = input_contributions,
        };
    }

    pub fn ensureReplacementIndex(
        self: *PreparedState,
        allocator: Allocator,
        replacements: []const ReplacementContribution,
    ) IndexError!void {
        if (replacements.len == 0) return;
        var all_direct = true;
        for (replacements) |replacement| {
            if (patch.directContributionIndex(self.manifest, replacement) == null) {
                all_direct = false;
                break;
            }
        }
        if (all_direct) return;
        if (self.contribution_index) |*index| {
            index.deinit(allocator);
            self.contribution_index = null;
        }
        self.contribution_index = try ContributionIndex.initForReplacements(
            allocator,
            self.manifest,
            replacements,
        );
    }

    pub fn deinit(self: *PreparedState, allocator: Allocator) void {
        if (self.contribution_index) |*index| index.deinit(allocator);
        if (self.input_contributions.len != 0) allocator.free(self.input_contributions);
        self.manifest.deinit(allocator);
        self.* = undefined;
    }

    pub fn canReuseFor(self: *const PreparedState, options: model.LinkOptions, inputs: []const model.Input) bool {
        return self.manifest.canReuseFor(options, inputs);
    }

    pub fn classifyInputs(
        self: *const PreparedState,
        storage: *InputChangeStorage,
        inputs: []const model.Input,
    ) InputChangeStorage.Exhaustion!InputChanges {
        return try storage.classify(RecordedInputs.fromManifest(&self.manifest), inputs);
    }

    pub fn contributionSummaryForInput(self: *const PreparedState, recorded_index: usize) InputContributionSummary {
        if (recorded_index >= self.input_contributions.len) return .{};
        return self.input_contributions[recorded_index];
    }

    pub fn contributionSummaryForChange(self: *const PreparedState, change: InputChange) InputContributionSummary {
        const recorded_index = change.recorded_index orelse return .{};
        return self.contributionSummaryForInput(recorded_index);
    }

    fn relinkPreconditionPlan(self: *const PreparedState, options: model.LinkOptions) ?RelinkPlan {
        if (options.incremental_mode == .off) {
            return .{
                .decision = .full_link,
                .blocker = .incremental_disabled,
            };
        }
        if (!self.manifest.input_hashes_recorded) {
            return .{
                .decision = .full_link,
                .blocker = .input_hashes_unrecorded,
            };
        }
        if (!self.manifest.canReuseOptions(options)) {
            return .{
                .decision = .full_link,
                .blocker = .compatibility_mismatch,
            };
        }
        return null;
    }

    pub fn planInputRelink(
        self: *const PreparedState,
        storage: *InputChangeStorage,
        options: model.LinkOptions,
        inputs: []const model.Input,
    ) InputChangeStorage.Exhaustion!RelinkPlan {
        if (self.relinkPreconditionPlan(options)) |plan| return plan;

        const input_changes = try self.classifyInputs(storage, inputs);
        return planRelinkFromInputChangesWithContributions(input_changes, self.input_contributions);
    }

    pub fn planChangedInputRelink(
        self: *const PreparedState,
        storage: *InputChangeStorage,
        options: model.LinkOptions,
        inputs: []const model.Input,
        replacements: []const ReplacementContribution,
    ) InputChangeStorage.Exhaustion!RelinkPlan {
        if (self.relinkPreconditionPlan(options)) |plan| return plan;

        const input_changes = try self.classifyInputs(storage, inputs);
        return self.planChangedInputRelinkFromInputChanges(options, input_changes, replacements);
    }

    pub fn planChangedInputRelinkFromInputChanges(
        self: *const PreparedState,
        options: model.LinkOptions,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
    ) RelinkPlan {
        if (self.relinkPreconditionPlan(options)) |plan| return plan;
        return self.planChangedInputRelinkFromChanges(input_changes, replacements);
    }

    fn planChangedInputRelinkFromChanges(
        self: *const PreparedState,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
    ) RelinkPlan {
        if (input_changes.summary.added != 0 or input_changes.summary.removed != 0) {
            for (input_changes.changes, 0..) |change, change_index| switch (change.kind) {
                .unchanged, .changed => {},
                .added => return .{
                    .decision = .full_link,
                    .blocker = .input_added,
                    .blocking_change_index = change_index,
                    .input_summary = input_changes.summary,
                },
                .removed => return .{
                    .decision = .full_link,
                    .blocker = .input_removed,
                    .blocking_change_index = change_index,
                    .input_summary = input_changes.summary,
                    .affected_contributions = self.contributionSummaryForChange(change),
                },
            };
        }

        if (inputOrderDriftChangeIndex(input_changes)) |change_index| {
            return .{
                .decision = .full_link,
                .blocker = .input_reordered,
                .blocking_change_index = change_index,
                .input_summary = input_changes.summary,
                .affected_contributions = self.contributionSummaryForChange(input_changes.changes[change_index]),
            };
        }

        if (input_changes.allUnchanged()) {
            if (replacements.len == 0) {
                return .{
                    .decision = .reuse_output,
                    .input_summary = input_changes.summary,
                };
            }
            return self.replacementNotChangedPlan(input_changes, replacements, 0);
        }

        if (input_changes.changes.len <= replacement_accounting_index_limit) {
            return self.planChangedInputRelinkFromIndexedChanges(input_changes, replacements);
        }
        return self.planChangedInputRelinkFromLinearChanges(input_changes, replacements);
    }

    fn planChangedInputRelinkFromLinearChanges(
        self: *const PreparedState,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
    ) RelinkPlan {
        var affected: InputContributionSummary = .{};
        for (input_changes.changes, 0..) |change, change_index| {
            switch (change.kind) {
                .unchanged => {},
                .added => return .{
                    .decision = .full_link,
                    .blocker = .input_added,
                    .blocking_change_index = change_index,
                    .input_summary = input_changes.summary,
                },
                .removed => return .{
                    .decision = .full_link,
                    .blocker = .input_removed,
                    .blocking_change_index = change_index,
                    .input_summary = input_changes.summary,
                    .affected_contributions = self.contributionSummaryForChange(change),
                },
                .changed => {
                    const contribution_summary = self.contributionSummaryForChange(change);
                    addInputContributionSummary(&affected, contribution_summary);
                    const recorded_index = change.recorded_index orelse {
                        return .{
                            .decision = .full_link,
                            .blocker = .replacement_missing,
                            .blocking_change_index = change_index,
                            .input_summary = input_changes.summary,
                            .affected_contributions = contribution_summary,
                        };
                    };
                    if (countRetainedReplacementsForInput(replacements, recorded_index) != contribution_summary.retained) {
                        return .{
                            .decision = .full_link,
                            .blocker = .replacement_missing,
                            .blocking_change_index = change_index,
                            .input_summary = input_changes.summary,
                            .affected_contributions = contribution_summary,
                        };
                    }
                },
            }
        }

        if (replacementIndexOutsideChangedInputs(input_changes, replacements)) |replacement_index| {
            return self.replacementNotChangedPlan(input_changes, replacements, replacement_index);
        }

        return self.planReplacementRelinkFromChanges(input_changes, replacements, affected);
    }

    fn planChangedInputRelinkFromIndexedChanges(
        self: *const PreparedState,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
    ) RelinkPlan {
        var recorded_change_indexes_storage = @as([replacement_accounting_index_limit]?usize, @splat(null));
        var replacement_counts_storage = @as([replacement_accounting_index_limit]usize, @splat(0));
        const recorded_change_indexes = recorded_change_indexes_storage[0..input_changes.changes.len];
        const replacement_counts = replacement_counts_storage[0..input_changes.changes.len];
        @memset(recorded_change_indexes, null);
        @memset(replacement_counts, 0);

        var affected: InputContributionSummary = .{};
        for (input_changes.changes, 0..) |change, change_index| {
            switch (change.kind) {
                .unchanged => {},
                .added => return .{
                    .decision = .full_link,
                    .blocker = .input_added,
                    .blocking_change_index = change_index,
                    .input_summary = input_changes.summary,
                },
                .removed => return .{
                    .decision = .full_link,
                    .blocker = .input_removed,
                    .blocking_change_index = change_index,
                    .input_summary = input_changes.summary,
                    .affected_contributions = self.contributionSummaryForChange(change),
                },
                .changed => {
                    const contribution_summary = self.contributionSummaryForChange(change);
                    addInputContributionSummary(&affected, contribution_summary);
                    const recorded_index = change.recorded_index orelse {
                        return .{
                            .decision = .full_link,
                            .blocker = .replacement_missing,
                            .blocking_change_index = change_index,
                            .input_summary = input_changes.summary,
                            .affected_contributions = contribution_summary,
                        };
                    };
                    if (recorded_index >= recorded_change_indexes.len) {
                        return .{
                            .decision = .full_link,
                            .blocker = .replacement_missing,
                            .blocking_change_index = change_index,
                            .input_summary = input_changes.summary,
                            .affected_contributions = contribution_summary,
                        };
                    }
                    recorded_change_indexes[recorded_index] = change_index;
                },
            }
        }

        var first_outside_replacement_index: ?usize = null;
        for (replacements, 0..) |replacement, replacement_index| {
            if (replacement.input_index >= recorded_change_indexes.len) {
                if (first_outside_replacement_index == null) first_outside_replacement_index = replacement_index;
                continue;
            }
            const change_index = recorded_change_indexes[replacement.input_index] orelse {
                if (first_outside_replacement_index == null) first_outside_replacement_index = replacement_index;
                continue;
            };
            if (input_changes.changes[change_index].kind != .changed) {
                if (first_outside_replacement_index == null) first_outside_replacement_index = replacement_index;
                continue;
            }
            replacement_counts[replacement.input_index] += 1;
        }

        for (input_changes.changes, 0..) |change, change_index| {
            if (change.kind != .changed) continue;
            const recorded_index = change.recorded_index orelse continue;
            const contribution_summary = self.contributionSummaryForChange(change);
            if (recorded_index >= replacement_counts.len or replacement_counts[recorded_index] != contribution_summary.retained) {
                return .{
                    .decision = .full_link,
                    .blocker = .replacement_missing,
                    .blocking_change_index = change_index,
                    .input_summary = input_changes.summary,
                    .affected_contributions = contribution_summary,
                };
            }
        }

        if (first_outside_replacement_index) |replacement_index| {
            return self.replacementNotChangedPlan(input_changes, replacements, replacement_index);
        }

        return self.planReplacementRelinkFromChanges(input_changes, replacements, affected);
    }

    fn replacementNotChangedPlan(
        self: *const PreparedState,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
        replacement_index: usize,
    ) RelinkPlan {
        const blocking_change_index = if (replacement_index < replacements.len)
            changeIndexForRecordedInput(input_changes, replacements[replacement_index].input_index)
        else
            null;
        return .{
            .decision = .full_link,
            .blocker = .replacement_not_changed,
            .blocking_change_index = blocking_change_index,
            .blocking_replacement_index = replacement_index,
            .input_summary = input_changes.summary,
            .affected_contributions = if (blocking_change_index) |change_index|
                self.contributionSummaryForChange(input_changes.changes[change_index])
            else
                .{},
        };
    }

    fn planReplacementRelinkFromChanges(
        self: *const PreparedState,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
        affected: InputContributionSummary,
    ) RelinkPlan {
        const patch_plan = self.planContributionReplacement(replacements);
        if (patch_plan.decision == .in_place) {
            return .{
                .decision = .in_place,
                .input_summary = input_changes.summary,
                .affected_contributions = affected,
            };
        }

        const blocking_replacement_index = patch_plan.blocking_index;
        const blocking_change_index = if (blocking_replacement_index) |replacement_index|
            if (replacement_index < replacements.len)
                changeIndexForRecordedInput(input_changes, replacements[replacement_index].input_index)
            else
                null
        else
            null;

        return .{
            .decision = .full_link,
            .blocker = relinkBlockerForPatchBlocker(patch_plan.blocker),
            .blocking_change_index = blocking_change_index,
            .blocking_replacement_index = blocking_replacement_index,
            .input_summary = input_changes.summary,
            .affected_contributions = if (blocking_change_index) |change_index|
                self.contributionSummaryForChange(input_changes.changes[change_index])
            else
                affected,
        };
    }

    pub fn planContributionReplacement(
        self: *const PreparedState,
        replacements: []const ReplacementContribution,
    ) PatchPlan {
        if (self.contribution_index) |index| {
            return index.planContributionReplacement(self.manifest, replacements);
        }
        return patch.planContributionReplacement(self.manifest, replacements);
    }

    fn contributionIndexForReplacement(
        self: *const PreparedState,
        cursor: *patch.ContributionCursor,
        replacement: ReplacementContribution,
    ) ?usize {
        if (patch.directContributionIndex(self.manifest, replacement)) |direct_index| return direct_index;
        if (self.contribution_index) |index| return index.contributionIndexForReplacement(replacement);
        const match = cursor.find(self.manifest, replacement) orelse return null;
        return match.index;
    }

    pub fn applyChangedInputRelink(
        self: *const PreparedState,
        storage: *InputChangeStorage,
        image: []u8,
        options: model.LinkOptions,
        inputs: []const model.Input,
        replacements: []const ReplacementContribution,
    ) RelinkApplyError!RelinkApplication {
        if (self.relinkPreconditionPlan(options)) |plan| return .{ .plan = plan };

        const input_changes = try self.classifyInputs(storage, inputs);
        return try self.applyChangedInputRelinkFromInputChanges(options, input_changes, image, replacements);
    }

    pub fn applyChangedInputRelinkFromInputChanges(
        self: *const PreparedState,
        options: model.LinkOptions,
        input_changes: InputChanges,
        image: []u8,
        replacements: []const ReplacementContribution,
    ) PatchApplyError!RelinkApplication {
        if (self.relinkPreconditionPlan(options)) |plan| return .{ .plan = plan };
        return try self.applyChangedInputRelinkFromChanges(input_changes, image, replacements);
    }

    fn applyChangedInputRelinkFromChanges(
        self: *const PreparedState,
        input_changes: InputChanges,
        image: []u8,
        replacements: []const ReplacementContribution,
    ) PatchApplyError!RelinkApplication {
        const plan = self.planChangedInputRelinkFromChanges(input_changes, replacements);
        return try self.applyAcceptedChangedInputRelink(image, replacements, plan);
    }

    pub fn acceptChangedInputRelink(
        self: *PreparedState,
        allocator: Allocator,
        inputs: []const model.Input,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
        member_updates: []const MemberHashUpdate,
        inputs_read_at_ns: i64,
        accepted_plan: RelinkPlan,
    ) RelinkManifestUpdateError!RecordUpdates {
        return self.acceptChangedInputRelinkWithSections(
            allocator,
            inputs,
            input_changes,
            replacements,
            member_updates,
            &.{},
            inputs_read_at_ns,
            accepted_plan,
        );
    }

    pub fn acceptChangedInputRelinkWithSections(
        self: *PreparedState,
        allocator: Allocator,
        inputs: []const model.Input,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
        member_updates: []const MemberHashUpdate,
        section_updates: []const SectionSizeUpdate,
        inputs_read_at_ns: i64,
        accepted_plan: RelinkPlan,
    ) RelinkManifestUpdateError!RecordUpdates {
        return self.acceptChangedInputRelinkWithUpdates(
            allocator,
            inputs,
            input_changes,
            replacements,
            member_updates,
            section_updates,
            &.{},
            inputs_read_at_ns,
            accepted_plan,
        );
    }

    pub fn acceptDirectRelink(
        self: *PreparedState,
        allocator: Allocator,
        inputs: []const model.Input,
        input_changes: InputChanges,
        evidence: DirectRelinkEvidence,
        inputs_read_at_ns: i64,
        accepted_plan: RelinkPlan,
    ) RelinkManifestUpdateError!RecordUpdates {
        return self.acceptChangedInputRelinkWithUpdates(
            allocator,
            inputs,
            input_changes,
            evidence.replacements,
            evidence.member_updates,
            evidence.section_size_updates,
            evidence.symtab_size_updates,
            inputs_read_at_ns,
            accepted_plan,
        );
    }

    pub fn acceptChangedInputRelinkWithUpdates(
        self: *PreparedState,
        allocator: Allocator,
        inputs: []const model.Input,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
        member_updates: []const MemberHashUpdate,
        section_updates: []const SectionSizeUpdate,
        symtab_updates: []const SymtabSizeUpdate,
        inputs_read_at_ns: i64,
        accepted_plan: RelinkPlan,
    ) RelinkManifestUpdateError!RecordUpdates {
        var updates = try self.recordsChangedBy(allocator, inputs, input_changes, replacements, member_updates, section_updates, symtab_updates);
        errdefer updates.deinit(allocator);
        try self.recordAcceptedRelink(
            inputs,
            input_changes,
            replacements,
            member_updates,
            section_updates,
            symtab_updates,
            inputs_read_at_ns,
            accepted_plan,
        );
        return updates;
    }

    fn recordsChangedBy(
        self: *const PreparedState,
        allocator: Allocator,
        inputs: []const model.Input,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
        member_updates: []const MemberHashUpdate,
        section_updates: []const SectionSizeUpdate,
        symtab_updates: []const SymtabSizeUpdate,
    ) RelinkManifestUpdateError!RecordUpdates {
        var updates = RecordUpdates{};
        errdefer updates.deinit(allocator);
        for (input_changes.changes) |change| {
            const recorded_index = change.recorded_index orelse continue;
            const current_index = change.current_index orelse continue;
            if (recorded_index >= self.manifest.inputs.len or current_index >= inputs.len) continue;
            if (change.kind == .unchanged and identityRecorded(self.manifest.inputs[recorded_index], inputs[current_index])) continue;
            try updates.input_indexes.append(allocator, recorded_index);
        }
        for (section_updates) |update| {
            if (update.section_index >= self.manifest.sections.len) return error.SectionMissing;
            if (self.manifest.sections[update.section_index].size == update.size) continue;
            try updates.section_indexes.append(allocator, update.section_index);
        }
        var cursor = patch.ContributionCursor{};
        for (replacements) |replacement| {
            if (replacement.unchanged) continue;
            const contribution_index = self.contributionIndexForReplacement(&cursor, replacement) orelse
                return error.ReplacementMissing;
            if (contribution_index >= self.manifest.contributions.len) return error.ReplacementMissing;
            const record = self.manifest.contributions[contribution_index];
            const hash_unchanged = replacement.content_hash == 0 or record.content_hash == replacement.content_hash;
            if (record.size == replacement.size and record.file_size == fileSizeAfter(record, replacement) and hash_unchanged) continue;
            try updates.contribution_indexes.append(allocator, contribution_index);
        }
        for (member_updates) |update| {
            if (update.member_index >= self.manifest.archive_members.len) return error.MemberMissing;
            if (self.manifest.archive_members[update.member_index].hash == update.hash) continue;
            try updates.archive_member_indexes.append(allocator, update.member_index);
        }
        for (symtab_updates) |update| {
            if (update.symtab_index >= self.manifest.symtab_symbols.len) return error.SymtabMissing;
            if (self.manifest.symtab_symbols[update.symtab_index].symbol_size == update.symbol_size) continue;
            try updates.symtab_indexes.append(allocator, update.symtab_index);
        }
        return updates;
    }

    pub fn replacementFileRange(
        self: *const PreparedState,
        replacement: ReplacementContribution,
    ) ?patch.FileRange {
        var cursor = patch.ContributionCursor{};
        const contribution_index = self.contributionIndexForReplacement(&cursor, replacement) orelse return null;
        if (contribution_index >= self.manifest.contributions.len) return null;
        return patch.replacementFileRange(self.manifest.contributions[contribution_index], replacement);
    }

    pub fn applyAcceptedChangedInputRelink(
        self: *const PreparedState,
        image: []u8,
        replacements: []const ReplacementContribution,
        accepted_plan: RelinkPlan,
    ) PatchApplyError!RelinkApplication {
        var application = RelinkApplication{
            .plan = accepted_plan,
        };
        if (accepted_plan.decision != .in_place) return application;
        const patch_application = try self.applyContributionReplacementInPlace(image, replacements);
        if (patch_application.plan.decision == .full_link) {
            application.plan = .{
                .decision = .full_link,
                .blocker = relinkBlockerForPatchBlocker(patch_application.plan.blocker),
                .blocking_replacement_index = patch_application.plan.blocking_index,
                .input_summary = accepted_plan.input_summary,
                .affected_contributions = accepted_plan.affected_contributions,
            };
            return application;
        }
        application.contributions_written = patch_application.contributions_written;
        application.bytes_written = patch_application.bytes_written;
        application.zero_fill_bytes = patch_application.zero_fill_bytes;
        return application;
    }

    pub fn applyContributionReplacement(
        self: *const PreparedState,
        image: []u8,
        replacements: []const ReplacementContribution,
    ) PatchApplyError!PatchApplication {
        if (self.contribution_index) |index| {
            return try index.applyContributionReplacement(image, self.manifest, replacements);
        }
        return try patch.applyContributionReplacement(self.manifest, image, replacements);
    }

    fn applyContributionReplacementInPlace(
        self: *const PreparedState,
        image: []u8,
        replacements: []const ReplacementContribution,
    ) PatchApplyError!PatchApplication {
        if (self.contribution_index) |index| {
            return try index.applyContributionReplacementInPlace(image, self.manifest, replacements);
        }
        return try patch.applyContributionReplacementInPlace(self.manifest, image, replacements);
    }

    fn recordAcceptedRelink(
        self: *PreparedState,
        inputs: []const model.Input,
        input_changes: InputChanges,
        replacements: []const ReplacementContribution,
        member_updates: []const MemberHashUpdate,
        section_updates: []const SectionSizeUpdate,
        symtab_updates: []const SymtabSizeUpdate,
        inputs_read_at_ns: i64,
        accepted_plan: RelinkPlan,
    ) RelinkManifestUpdateError!void {
        if (!self.manifest.input_hashes_recorded) return error.RelinkUpdateRequiresInPlacePlan;
        if (accepted_plan.decision != .in_place) return error.RelinkUpdateRequiresInPlacePlan;

        for (input_changes.changes) |change| {
            const recorded_index = change.recorded_index orelse continue;
            const current_index = change.current_index orelse continue;
            if (recorded_index >= self.manifest.inputs.len or current_index >= inputs.len) continue;
            const input = inputs[current_index];
            const record = &self.manifest.inputs[recorded_index];
            if (change.kind != .unchanged) {
                record.size = input.bytes.len;
                record.hash = input.content_hash orelse hashBytes(input.bytes);
            }
            const identity = input.identity orelse model.InputIdentity{ .mtime_ns = 0, .inode = 0 };
            record.mtime_ns = identity.mtime_ns;
            record.inode = identity.inode;
            record.identity_recorded = input.identity != null;
        }
        self.manifest.inputs_read_at_ns = inputs_read_at_ns;

        for (section_updates) |update| {
            if (update.section_index >= self.manifest.sections.len) return error.SectionMissing;
            self.manifest.sections[update.section_index].size = update.size;
        }

        var cursor = patch.ContributionCursor{};
        for (replacements) |replacement| {
            if (replacement.unchanged) continue;
            const contribution_index = self.contributionIndexForReplacement(&cursor, replacement) orelse
                return error.ReplacementMissing;
            if (contribution_index >= self.manifest.contributions.len) return error.ReplacementMissing;
            const record = &self.manifest.contributions[contribution_index];
            record.file_size = fileSizeAfter(record.*, replacement);
            record.size = replacement.size;
            if (replacement.content_hash != 0) record.content_hash = replacement.content_hash;
        }

        for (member_updates) |update| {
            if (update.member_index >= self.manifest.archive_members.len) return error.MemberMissing;
            self.manifest.archive_members[update.member_index].hash = update.hash;
        }

        for (symtab_updates) |update| {
            if (update.symtab_index >= self.manifest.symtab_symbols.len) return error.SymtabMissing;
            self.manifest.symtab_symbols[update.symtab_index].symbol_size = update.symbol_size;
        }
    }
};

fn fileSizeAfter(record: ContributionRecord, replacement: ReplacementContribution) u64 {
    return if (record.file_size == 0 and replacement.payload.len == 0) 0 else replacement.size;
}

pub fn planRelinkFromInputChanges(input_changes: InputChanges) RelinkPlan {
    return planRelinkFromInputChangesWithContributions(input_changes, &.{});
}

fn planRelinkFromInputChangesWithContributions(
    input_changes: InputChanges,
    input_contributions: []const InputContributionSummary,
) RelinkPlan {
    if (inputOrderDriftChangeIndex(input_changes)) |change_index| {
        return .{
            .decision = .full_link,
            .blocker = .input_reordered,
            .blocking_change_index = change_index,
            .input_summary = input_changes.summary,
            .affected_contributions = contributionSummaryForRecordedInput(input_contributions, input_changes.changes[change_index].recorded_index),
        };
    }

    if (input_changes.allUnchanged()) {
        return .{
            .decision = .reuse_output,
            .input_summary = input_changes.summary,
        };
    }

    for (input_changes.changes, 0..) |change, change_index| {
        const blocker: RelinkBlocker = switch (change.kind) {
            .unchanged => continue,
            .changed => .input_changed,
            .added => .input_added,
            .removed => .input_removed,
        };
        const affected_contributions = contributionSummaryForRecordedInput(input_contributions, change.recorded_index);
        return .{
            .decision = .full_link,
            .blocker = blocker,
            .blocking_change_index = change_index,
            .input_summary = input_changes.summary,
            .affected_contributions = affected_contributions,
        };
    }
    return .{
        .decision = .reuse_output,
        .input_summary = input_changes.summary,
    };
}

fn contributionSummaryForRecordedInput(
    input_contributions: []const InputContributionSummary,
    recorded_index: ?usize,
) InputContributionSummary {
    const index = recorded_index orelse return .{};
    if (index >= input_contributions.len) return .{};
    return input_contributions[index];
}

fn addInputContributionSummary(total: *InputContributionSummary, next: InputContributionSummary) void {
    total.retained += next.retained;
    total.discarded += next.discarded;
    total.retained_size += next.retained_size;
    total.discarded_size += next.discarded_size;
}

fn countRetainedReplacementsForInput(
    replacements: []const ReplacementContribution,
    recorded_index: usize,
) usize {
    var count: usize = 0;
    for (replacements) |replacement| {
        if (replacement.input_index == recorded_index) count += 1;
    }
    return count;
}

fn replacementIndexOutsideChangedInputs(
    input_changes: InputChanges,
    replacements: []const ReplacementContribution,
) ?usize {
    var cached_input_index: ?usize = null;
    var cached_change_index: ?usize = null;
    for (replacements, 0..) |replacement, replacement_index| {
        if (cached_input_index != replacement.input_index) {
            cached_input_index = replacement.input_index;
            cached_change_index = changeIndexForRecordedInput(input_changes, replacement.input_index);
        }
        const change_index = cached_change_index orelse return replacement_index;
        if (input_changes.changes[change_index].kind != .changed) return replacement_index;
    }
    return null;
}

fn changeIndexForRecordedInput(input_changes: InputChanges, recorded_index: usize) ?usize {
    for (input_changes.changes, 0..) |change, change_index| {
        if (change.recorded_index == recorded_index) return change_index;
    }
    return null;
}

fn inputOrderDriftChangeIndex(input_changes: InputChanges) ?usize {
    if (input_changes.summary.added != 0 or input_changes.summary.removed != 0) return null;
    for (input_changes.changes, 0..) |change, change_index| {
        const recorded_index = change.recorded_index orelse continue;
        const current_index = change.current_index orelse continue;
        if (recorded_index != current_index) return change_index;
    }
    return null;
}

fn relinkBlockerForPatchBlocker(blocker: ?PatchBlocker) ?RelinkBlocker {
    const patch_blocker = blocker orelse return null;
    return switch (patch_blocker) {
        .missing_contribution => .replacement_missing,
        .unpatchable_contribution => .replacement_unpatchable,
        .layout_changed => .replacement_layout_changed,
        .grew_past_reserve => .replacement_grew_past_reserve,
        .alignment_increased => .replacement_alignment_increased,
    };
}

fn buildInputContributionSummaries(
    allocator: Allocator,
    manifest: Manifest,
) Allocator.Error![]InputContributionSummary {
    var input_count = manifest.inputs.len;
    for (manifest.contributions) |contribution| {
        input_count = @max(input_count, contribution.input_index + 1);
    }
    for (manifest.discarded_contributions) |contribution| {
        input_count = @max(input_count, contribution.input_index + 1);
    }
    if (input_count == 0) return &.{};

    const summaries = try allocator.alloc(InputContributionSummary, input_count);
    @memset(summaries, .{});

    for (manifest.contributions) |contribution| {
        summaries[contribution.input_index].retained += 1;
        summaries[contribution.input_index].retained_size += contribution.size;
    }
    for (manifest.discarded_contributions) |contribution| {
        summaries[contribution.input_index].discarded += 1;
        summaries[contribution.input_index].discarded_size += contribution.size;
    }
    return summaries;
}
