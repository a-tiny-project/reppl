const symbol = @import("symbol.zig");

const SymbolRef = symbol.SymbolRef;

pub const GotEntry = struct {
    ref: SymbolRef,
    offset: u64,
    import_index: ?usize = null,
    tls: bool = false,
};

pub const GotLayout = struct {
    entries: []GotEntry = &.{},

    pub fn deinit(self: *GotLayout, allocator: anytype) void {
        if (self.entries.len != 0) allocator.free(self.entries);
    }

    pub fn entryOffset(self: GotLayout, ref: SymbolRef) ?u64 {
        for (self.entries) |entry| {
            if (entry.import_index == null and !entry.tls and entry.ref.eql(ref)) return entry.offset;
        }
        return null;
    }

    pub fn importEntryOffset(self: GotLayout, import_index: usize, tls: bool) ?u64 {
        for (self.entries) |entry| {
            if (entry.import_index == import_index and entry.tls == tls) return entry.offset;
        }
        return null;
    }
};
