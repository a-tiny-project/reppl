const std = @import("std");

const Allocator = std.mem.Allocator;

pub const CallRelocation = struct {
    offset: usize,
    target: []const u8,
    width_bits: u16 = 64,
};

pub const ImageFunctions = std.StringHashMapUnmanaged(void);

pub const data_symbol_attr_names = @import("lower").data_symbol_attr_names;

pub const max_data_alignment = 4096;

pub const DataSymbolError = error{ InvalidDataSymbol, ConflictingDataSymbol };

pub const DataSymbolBinding = enum {
    local,
    global,
};

pub const DataSection = enum {
    rodata,
    data,
    bss,

    pub fn carriesBytes(self: DataSection) bool {
        return self != .bss;
    }
};

pub const DataSymbol = struct {
    name: []const u8,
    bytes: []const u8 = &.{},
    reserved_size: ?usize = null,
    alignment: usize = 1,
    binding: DataSymbolBinding = .local,
    section: DataSection = .rodata,
    relro: bool = false,
    thread: bool = false,

    pub fn size(self: DataSymbol) usize {
        return self.reserved_size orelse self.bytes.len;
    }

    pub fn isValid(self: DataSymbol) bool {
        if (self.name.len == 0) return false;
        if (self.alignment == 0 or self.alignment > max_data_alignment) return false;
        if (self.relro and self.section != .rodata) return false;
        if (self.thread and self.section == .rodata) return false;
        if (!std.math.isPowerOfTwo(self.alignment)) return false;
        if (self.section.carriesBytes()) {
            if (self.bytes.len == 0) return false;
            if (self.reserved_size) |reserved| return reserved == self.bytes.len;
            return true;
        }
        if (self.bytes.len != 0) return false;
        const reserved = self.reserved_size orelse return false;
        return reserved != 0;
    }

    pub fn eql(self: DataSymbol, other: DataSymbol) bool {
        return std.mem.eql(u8, self.name, other.name) and
            std.mem.eql(u8, self.bytes, other.bytes) and
            self.size() == other.size() and
            self.alignment == other.alignment and
            self.binding == other.binding and
            self.section == other.section and
            self.relro == other.relro;
    }
};

pub const DataSymbolSet = struct {
    symbols: std.StringArrayHashMapUnmanaged(DataSymbol) = .empty,

    pub fn deinit(self: *DataSymbolSet, allocator: Allocator) void {
        self.symbols.deinit(allocator);
        self.* = undefined;
    }

    pub fn put(
        self: *DataSymbolSet,
        allocator: Allocator,
        symbol: DataSymbol,
    ) (Allocator.Error || DataSymbolError)!void {
        if (!symbol.isValid()) return error.InvalidDataSymbol;
        const entry = try self.symbols.getOrPut(allocator, symbol.name);
        if (!entry.found_existing) {
            entry.value_ptr.* = symbol;
            return;
        }
        if (!entry.value_ptr.eql(symbol)) return error.ConflictingDataSymbol;
    }

    pub fn items(self: *const DataSymbolSet) []const DataSymbol {
        return self.symbols.values();
    }

    pub fn indexOf(self: *const DataSymbolSet, name: []const u8) ?usize {
        return self.symbols.getIndex(name);
    }

    pub fn clearRetainingCapacity(self: *DataSymbolSet) void {
        self.symbols.clearRetainingCapacity();
    }
};

pub const DataLayout = struct {
    offsets: []usize,
    size: usize,
    alignment: usize,

    pub const Error = Allocator.Error || error{ InvalidDataSymbol, DataTooLarge };

    pub fn init(allocator: Allocator, symbols: []const DataSymbol) Error!DataLayout {
        const offsets = try allocator.alloc(usize, symbols.len);
        errdefer allocator.free(offsets);
        var size: usize = 0;
        var alignment: usize = 1;
        for (symbols, offsets) |symbol, *offset| {
            if (!symbol.isValid()) return error.InvalidDataSymbol;
            const mask = symbol.alignment - 1;
            const padded = std.math.add(usize, size, mask) catch return error.DataTooLarge;
            offset.* = padded & ~mask;
            std.debug.assert(offset.* >= size);
            std.debug.assert(std.mem.isAligned(offset.*, symbol.alignment));
            size = std.math.add(usize, offset.*, symbol.size()) catch return error.DataTooLarge;
            alignment = @max(alignment, symbol.alignment);
        }
        return .{ .offsets = offsets, .size = size, .alignment = alignment };
    }

    pub fn deinit(self: *DataLayout, allocator: Allocator) void {
        allocator.free(self.offsets);
        self.* = undefined;
    }

    pub fn write(self: *const DataLayout, symbols: []const DataSymbol, out: []u8) void {
        std.debug.assert(symbols.len == self.offsets.len);
        std.debug.assert(out.len >= self.size);
        @memset(out[0..self.size], 0);
        for (symbols, self.offsets) |symbol, offset| {
            std.debug.assert(offset + symbol.size() <= self.size);
            @memcpy(out[offset..][0..symbol.bytes.len], symbol.bytes);
        }
    }
};

pub const DataRelocation = struct {
    offset: usize,
    target: []const u8,
    addend: i64 = 0,
    width_bits: u16 = 64,
};

pub const MachineCode = struct {
    code: []u8,
    relocations: []CallRelocation,
    data_symbols: []DataSymbol = &.{},
    data_relocations: []DataRelocation = &.{},
    outgoing_bytes: u32 = 0,

    pub fn deinit(self: *MachineCode, allocator: Allocator) void {
        allocator.free(self.code);
        allocator.free(self.relocations);
        allocator.free(self.data_symbols);
        allocator.free(self.data_relocations);
    }
};
