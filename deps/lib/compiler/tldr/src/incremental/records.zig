const std = @import("std");

const Allocator = std.mem.Allocator;

pub const StringSpan = extern struct {
    offset: u32 align(1),
    len: u32 align(1),
};

pub const Strings = struct {
    spans: []const StringSpan = &.{},
    blob: []const u8 = &.{},
    owned: bool = false,
    appendix_spans: std.ArrayListUnmanaged(StringSpan) = .empty,
    appendix: std.ArrayListUnmanaged(u8) = .empty,
    ids: IdMap = .empty,

    const IdMap: type = std.HashMapUnmanaged(u32, void, IdContext, 80);

    const IdContext = struct {
        strings: *const Strings,

        pub fn hash(context: IdContext, id: u32) u64 {
            return std.hash.Wyhash.hash(0, context.strings.get(id));
        }

        pub fn eql(context: IdContext, a: u32, b: u32) bool {
            if (a == b) return true;
            return std.mem.eql(u8, context.strings.get(a), context.strings.get(b));
        }
    };

    const BytesContext = struct {
        strings: *const Strings,

        pub fn hash(context: BytesContext, bytes: []const u8) u64 {
            _ = context;
            return std.hash.Wyhash.hash(0, bytes);
        }

        pub fn eql(context: BytesContext, bytes: []const u8, id: u32) bool {
            return std.mem.eql(u8, bytes, context.strings.get(id));
        }
    };

    pub fn deinit(self: *Strings, allocator: Allocator) void {
        if (self.owned) {
            if (self.spans.len != 0) allocator.free(self.spans);
            if (self.blob.len != 0) allocator.free(self.blob);
        }
        self.appendix_spans.deinit(allocator);
        self.appendix.deinit(allocator);
        self.ids.deinit(allocator);
        self.* = .{};
    }

    pub fn count(self: *const Strings) usize {
        return self.spans.len + self.appendix_spans.items.len;
    }

    pub fn get(self: *const Strings, id: u32) []const u8 {
        if (id < self.spans.len) {
            const span = self.spans[id];
            return self.blob[span.offset..][0..span.len];
        }
        const span = self.appendix_spans.items[id - self.spans.len];
        return self.appendix.items[span.offset..][0..span.len];
    }

    pub fn ensureUnusedCapacity(
        self: *Strings,
        allocator: Allocator,
        extra_strings: usize,
        extra_bytes: usize,
    ) Allocator.Error!void {
        if (extra_strings != 0) {
            try self.appendix_spans.ensureUnusedCapacity(allocator, extra_strings);
            const total_strings = std.math.add(usize, self.count(), extra_strings) catch return error.OutOfMemory;
            const total_u32 = std.math.cast(u32, total_strings) orelse return error.OutOfMemory;
            if (self.ids.size == 0 and self.count() != 0) try self.rebuildIds(allocator);
            try self.ids.ensureTotalCapacityContext(allocator, total_u32, IdContext{ .strings = self });
        }
        if (extra_bytes != 0) {
            try self.appendix.ensureUnusedCapacity(allocator, extra_bytes);
        }
    }

    pub fn intern(self: *Strings, allocator: Allocator, bytes: []const u8) Allocator.Error!u32 {
        if (self.ids.size == 0 and self.count() != 0) try self.rebuildIds(allocator);
        const gop = try self.ids.getOrPutContextAdapted(
            allocator,
            bytes,
            BytesContext{ .strings = self },
            IdContext{ .strings = self },
        );
        if (gop.found_existing) return gop.key_ptr.*;
        errdefer self.ids.removeByPtr(gop.key_ptr);

        const id = std.math.cast(u32, self.count()) orelse return error.OutOfMemory;
        const offset = std.math.cast(u32, self.appendix.items.len) orelse return error.OutOfMemory;
        const len = std.math.cast(u32, bytes.len) orelse return error.OutOfMemory;
        try self.appendix.appendSlice(allocator, bytes);
        errdefer self.appendix.shrinkRetainingCapacity(offset);
        try self.appendix_spans.append(allocator, .{ .offset = offset, .len = len });
        gop.key_ptr.* = id;
        return id;
    }

    fn rebuildIds(self: *Strings, allocator: Allocator) Allocator.Error!void {
        const total = std.math.cast(u32, self.count()) orelse return error.OutOfMemory;
        try self.ids.ensureTotalCapacityContext(allocator, total, IdContext{ .strings = self });
        var id: u32 = 0;
        while (id < total) : (id += 1) {
            const gop = self.ids.getOrPutAssumeCapacityContext(id, IdContext{ .strings = self });
            if (!gop.found_existing) gop.key_ptr.* = id;
        }
    }
};

pub const InputRecord = extern struct {
    size: u64 align(1),
    hash: u64 align(1),
    mtime_ns: i64 align(1) = 0,
    inode: u64 align(1) = 0,
    identity_recorded: bool = false,
    _pad: [3]u8 = @splat(0),
    name_id: u32 align(1),
    link_hash: u64 align(1),
    selection_hash: u64 align(1) = 0,
};

pub const SectionRecord = extern struct {
    address: u64 align(1),
    file_offset: u64 align(1),
    size: u64 align(1),
    reserved_size: u64 align(1),
    alignment: u64 align(1),
    name_id: u32 align(1),
};

pub const ContributionKind = enum(u8) {
    section,
    common_symbol,
};

pub const ContributionRecord = extern struct {
    address: u64 align(1),
    file_offset: u64 align(1),
    size: u64 align(1),
    file_size: u64 align(1),
    content_hash: u64 align(1) = 0,
    reserved_size: u64 align(1),
    alignment: u64 align(1),
    input_index: u64 align(1),
    input_name_id: u32 align(1),
    name_id: u32 align(1),
    output_section_name_id: u32 align(1),
    ordinal: u32 align(1),
    kind: ContributionKind,
};

pub const DiscardReason = enum(u8) {
    discarded,
    identical_code_folded,
};

pub const DiscardedContributionRecord = extern struct {
    size: u64 align(1),
    alignment: u64 align(1),
    input_index: u64 align(1),
    input_name_id: u32 align(1),
    name_id: u32 align(1),
    ordinal: u32 align(1),
    reason: DiscardReason,
};

pub const ExternalTargetRecord = extern struct {
    address_bits: u64 align(1),
    size: u64 align(1),
    name_id: u32 align(1),
    address_signed: bool = false,

    pub fn fromResolved(name_id: u32, resolved_address: i128, size: u64) ?ExternalTargetRecord {
        if (resolved_address < 0) {
            const signed = std.math.cast(i64, resolved_address) orelse return null;
            return .{
                .name_id = name_id,
                .address_bits = @bitCast(signed),
                .address_signed = true,
                .size = size,
            };
        }
        return .{
            .name_id = name_id,
            .address_bits = std.math.cast(u64, resolved_address) orelse return null,
            .size = size,
        };
    }

    pub fn address(self: ExternalTargetRecord) i128 {
        if (self.address_signed) return @as(i64, @bitCast(self.address_bits));
        return self.address_bits;
    }
};

pub const ArchiveMemberRecord = extern struct {
    hash: u64 align(1),
    link_hash: u64 align(1) = 0,
    input_index: u64 align(1),
    name_id: u32 align(1),
    selected: bool,
};

pub const GotEntryRecord = extern struct {
    address: u64 align(1),
    input_index: u64 align(1),
    input_name_id: u32 align(1),
    name_id: u32 align(1),
    ordinal: u32 align(1),
};

pub const MergePieceRecord = extern struct {
    input_offset: u64 align(1),
    size: u64 align(1),
    address: u64 align(1),
    input_index: u64 align(1),
    input_name_id: u32 align(1),
    ordinal: u32 align(1),
};

pub const SymtabSymbolRecord = extern struct {
    file_offset: u64 align(1),
    symbol_size: u64 align(1) = 0,
    input_index: u64 align(1),
    input_name_id: u32 align(1),
    ordinal: u32 align(1),
};

pub const manifest_binary_protocol = "tldr.incremental-manifest.bin/v18";

pub const SortedTables = packed struct(u8) {
    contributions_by_input: bool = false,
    discarded_by_input: bool = false,
    external_targets_by_name: bool = false,
    got_entries_partitioned: bool = false,
    merge_pieces_by_input: bool = false,
    symtab_by_input: bool = false,
    _reserved: u2 = 0,
};

pub const IndexRange = struct {
    start: usize,
    end: usize,
};

pub const RecordOwnership = packed struct {
    inputs: bool = false,
    sections: bool = false,
    contributions: bool = false,
    discarded_contributions: bool = false,
    external_targets: bool = false,
    archive_members: bool = false,
    got_entries: bool = false,
    merge_pieces: bool = false,
    symtab_symbols: bool = false,
};

pub fn inputIndexRange(comptime Record: type, records: []const Record, input_index: usize) IndexRange {
    const target: u64 = @intCast(input_index);
    var lo: usize = 0;
    var hi: usize = records.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        if (records[mid].input_index < target) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    const start = lo;
    hi = records.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        if (records[mid].input_index <= target) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return .{ .start = start, .end = lo };
}

pub fn hashBytes(bytes: []const u8) u64 {
    return std.hash.Wyhash.hash(0x544c44, bytes);
}

pub fn isSortedByInputIndex(comptime Record: type, records: []const Record) bool {
    if (records.len <= 1) return true;
    for (records[1..], 0..) |cur, i| {
        if (records[i].input_index > cur.input_index) return false;
    }
    return true;
}
