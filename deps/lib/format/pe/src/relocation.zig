const std = @import("std");
const image_module = @import("image.zig");
const model = @import("model.zig");
const raw = @import("raw.zig");

const Error = model.Error;
const Image = image_module.Image;
const Relocation = model.Relocation;

const block_header_bytes: usize = 8;

pub const Relocations = struct {
    bytes: []const u8,
    position: usize = 0,
    end: usize = 0,
    page: u32 = 0,

    pub fn next(self: *Relocations) Error!?Relocation {
        while (true) {
            if (self.position == self.end) {
                if (self.position == self.bytes.len) return null;
                if (self.bytes.len - self.position < block_header_bytes) return error.BadRelocation;
                const page = raw.read32(self.bytes, self.position);
                const size = raw.read32(self.bytes, self.position + 4);
                if (size < block_header_bytes or size % 2 != 0 or size > self.bytes.len - self.position) {
                    return error.BadRelocation;
                }
                self.page = page;
                self.end = self.position + size;
                self.position += block_header_bytes;
                continue;
            }
            const entry = raw.read16(self.bytes, self.position);
            self.position += 2;
            const kind: Relocation.Kind = @fromBackingInt(@as(u4, @truncate(entry >> 12)));
            if (kind == .absolute) continue;
            const address = std.math.add(u32, self.page, entry & 0xfff) catch return error.BadRelocation;
            var adjust: u16 = 0;
            if (kind == .highadj) {
                if (self.position == self.end) return error.BadRelocation;
                adjust = raw.read16(self.bytes, self.position);
                self.position += 2;
            }
            return .{ .kind = kind, .address = address, .adjust = adjust };
        }
    }
};

pub fn relocations(image: *const Image) Error!Relocations {
    const directory = image.directory(.base_relocations);
    if (directory.size == 0) return .{ .bytes = &.{} };
    const bytes = image.rvaBytes(directory.address, directory.size) orelse return error.BadDirectory;
    return .{ .bytes = bytes };
}

pub fn relocate(image: *const Image, memory: []u8, base: u64) Error!void {
    const size = image.optional.size_of_image;
    if (memory.len < size) return error.MemoryTooSmall;
    const delta = base -% image.optional.image_base;
    var entries = try relocations(image);
    var present = false;
    while (try entries.next()) |entry| {
        const width = try siteBytes(entry.kind);
        if (@as(u64, entry.address) + width > size) return error.BadRelocation;
        present = true;
    }
    if (delta == 0) return;
    if (image.header.characteristics.relocs_stripped) return error.NotRelocatable;
    if (!present) return;
    entries = try relocations(image);
    while (try entries.next()) |entry| apply(memory[entry.address..], entry.kind, delta);
}

fn siteBytes(kind: Relocation.Kind) Error!usize {
    return switch (kind) {
        .high, .low => 2,
        .highlow => 4,
        .dir64 => 8,
        else => error.UnsupportedRelocation,
    };
}

fn apply(site: []u8, kind: Relocation.Kind, delta: u64) void {
    switch (kind) {
        .high => add(u16, site, @truncate(delta >> 16)),
        .low => add(u16, site, @truncate(delta)),
        .highlow => add(u32, site, @truncate(delta)),
        .dir64 => add(u64, site, delta),
        else => unreachable,
    }
}

fn add(comptime T: type, site: []u8, delta: T) void {
    const field = site[0..@sizeOf(T)];
    std.mem.writeInt(T, field, std.mem.readInt(T, field, .little) +% delta, .little);
}
