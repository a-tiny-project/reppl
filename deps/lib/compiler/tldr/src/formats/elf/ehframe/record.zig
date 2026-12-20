const std = @import("std");
const elf_format = @import("elf");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");

const model = root.model;
const Rela = elf.format.Rela;
const writeU32 = elf.format.writeU32;

pub const alignment: u64 = 8;

pub const Record = struct {
    offset: u64,
    size: u64,
    kind: Kind,
    id: u32 = 0,

    pub const Kind = enum { terminator, cie, fde };

    pub fn end(self: Record) u64 {
        return self.offset + self.size;
    }

    pub fn initialLocationOffset(self: Record) u64 {
        return self.offset + 8;
    }
};

pub fn read(bytes: []const u8, offset: u64) model.Error!?Record {
    const start = std.math.cast(usize, offset) orelse return null;
    const wire = (elf_format.eh_frame.readRecord(bytes, start) catch |err| switch (err) {
        error.UnsupportedEhEncoding => return error.UnsupportedFormat,
        else => return error.InvalidObject,
    }) orelse return null;
    return .{
        .offset = wire.offset,
        .size = wire.size,
        .kind = switch (wire.kind) {
            .terminator => .terminator,
            .cie => .cie,
            .fde => .fde,
        },
        .id = wire.cie_pointer,
    };
}

pub fn extend(bytes: []u8, offset: u64, size: u64, end: u64) model.Error!void {
    if (size <= 4) return;
    if (end <= offset + size) return;
    const length = std.math.cast(u32, end - offset - 4) orelse return error.InvalidRange;
    if (length == 0xffffffff) return error.InvalidRange;
    writeU32(bytes, @intCast(offset), length);
}

pub fn cover(bytes: []u8, end: u64) model.Error!void {
    var last: ?Record = null;
    var offset: u64 = 0;
    while (try read(bytes, offset)) |entry| : (offset = entry.end()) {
        last = entry;
        if (entry.kind == .terminator) break;
    }
    const entry = last orelse return;
    try extend(bytes, entry.offset, entry.size, end);
}

pub const Window = struct {
    relocations: []const Rela,
    start_offset: u64,
    end_offset: u64,
    index: usize = 0,

    pub fn next(self: *Window) ?Rela {
        while (self.index < self.relocations.len) {
            const relocation = self.relocations[self.index];
            self.index += 1;
            if (relocation.offset >= self.start_offset and relocation.offset < self.end_offset) return relocation;
        }
        return null;
    }
};

pub const Cursor = struct {
    relocations: []const Rela,
    index: usize = 0,
    sorted: bool,

    pub fn init(relocations: []const Rela) Cursor {
        return .{
            .relocations = relocations,
            .sorted = sortedByOffset(relocations),
        };
    }

    pub fn at(self: *Cursor, offset: u64) ?Rela {
        if (!self.sorted) return scanAt(self.relocations, offset);
        while (self.index < self.relocations.len and self.relocations[self.index].offset < offset) self.index += 1;
        var run = self.index;
        while (run < self.relocations.len and self.relocations[run].offset == offset) : (run += 1) {
            if (!elf.relocation.isNone(self.relocations[run])) return self.relocations[run];
        }
        return null;
    }

    pub fn window(self: *Cursor, start_offset: u64, end_offset: u64) ?[]const Rela {
        if (!self.sorted) return null;
        while (self.index < self.relocations.len and self.relocations[self.index].offset < start_offset) self.index += 1;
        const window_start = self.index;
        while (self.index < self.relocations.len and self.relocations[self.index].offset < end_offset) self.index += 1;
        return self.relocations[window_start..self.index];
    }

    pub fn within(self: *Cursor, start_offset: u64, end_offset: u64) Window {
        return .{
            .relocations = self.window(start_offset, end_offset) orelse self.relocations,
            .start_offset = start_offset,
            .end_offset = end_offset,
        };
    }
};

pub fn hasHeaderEntry(
    bytes: []const u8,
    input_offset: u64,
    size: u64,
    output_offset: u64,
    cursor: *Cursor,
) model.Error!bool {
    if (size < 4) return error.InvalidObject;
    const start: usize = @intCast(input_offset);
    const span: usize = @intCast(size);
    if (start > bytes.len or span > bytes.len - start) return error.InvalidObject;
    const entry = (try read(bytes[start..][0..span], 0)) orelse return false;
    if (entry.kind != .fde) return false;
    return cursor.at(output_offset + 8) != null;
}

fn sortedByOffset(relocations: []const Rela) bool {
    if (relocations.len < 2) return true;
    for (relocations[0 .. relocations.len - 1], relocations[1..]) |previous, next| {
        if (next.offset < previous.offset) return false;
    }
    return true;
}

fn scanAt(relocations: []const Rela, offset: u64) ?Rela {
    for (relocations) |relocation| {
        if (relocation.offset == offset and !elf.relocation.isNone(relocation)) return relocation;
    }
    return null;
}
