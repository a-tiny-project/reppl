const std = @import("std");
const description = @import("description.zig");

const Allocator = std.mem.Allocator;
const Architecture = description.Architecture;
const Description = description.Description;
const Relocation = description.Relocation;
const Section = description.Section;

pub const stub_bytes = 16;

pub fn stubSize(architecture: Architecture) u8 {
    return switch (architecture) {
        .x86_64, .aarch64 => 16,
        .riscv64 => 24,
    };
}

pub fn stubAlign(architecture: Architecture) usize {
    return switch (architecture) {
        .x86_64, .aarch64 => 16,
        .riscv64 => 8,
    };
}

pub fn writeStub(architecture: Architecture, target: u64, out: []u8) void {
    std.debug.assert(out.len == stubSize(architecture));
    switch (architecture) {
        .x86_64 => {
            @memset(out, 0xcc);
            out[0..6].* = .{ 0xff, 0x25, 0, 0, 0, 0 };
        },
        .aarch64 => {
            std.mem.writeInt(u32, out[0..4], 0x58000050, .little);
            std.mem.writeInt(u32, out[4..8], 0xd61f0200, .little);
        },
        .riscv64 => {
            std.mem.writeInt(u32, out[0..4], 0x00000f97, .little);
            std.mem.writeInt(u32, out[4..8], 0x010fbf83, .little);
            std.mem.writeInt(u32, out[8..12], 0x000f8067, .little);
            std.mem.writeInt(u32, out[12..16], 0x00000013, .little);
        },
    }
    std.mem.writeInt(u64, out[literal(architecture)..][0..8], target, .little);
}

pub fn stub(architecture: Architecture, target: u64) [stub_bytes]u8 {
    var bytes: [stub_bytes]u8 = undefined;
    writeStub(architecture, target, &bytes);
    return bytes;
}

pub fn literal(architecture: Architecture) u8 {
    return switch (architecture) {
        .x86_64 => 6,
        .aarch64 => 8,
        .riscv64 => 16,
    };
}

pub fn pad(architecture: Architecture) u8 {
    return switch (architecture) {
        .x86_64 => 0xcc,
        .aarch64, .riscv64 => 0,
    };
}

pub fn crosses(self: *const Description, relocation: Relocation) bool {
    switch (relocation.target) {
        .local => return false,
        .import => {},
    }
    if (relocation.section >= self.sections.len or self.sections[relocation.section].access != .code) return false;
    return switch (relocation.kind) {
        .x86_64_branch32 => true,
        .branch => if (relocation.site) |site| site.kind == .relative else false,
        .abs64, .x86_64_pc32, .site => false,
    };
}

const Key = struct { section: u16, import: u32 };

pub fn bridged(arena: Allocator, self: *const Description) Allocator.Error!Description {
    var stubs: std.AutoArrayHashMapUnmanaged(Key, u64) = .empty;
    for (self.relocations) |relocation| {
        if (!crosses(self, relocation)) continue;
        try stubs.put(arena, .{ .section = relocation.section, .import = relocation.target.import }, 0);
    }
    if (stubs.count() == 0) return self.*;

    const sections = try arena.dupe(Section, self.sections);
    const counts = try arena.alloc(usize, sections.len);
    @memset(counts, 0);
    for (stubs.keys()) |key| counts[key.section] += 1;
    const step = stubSize(self.architecture);
    const align_to = stubAlign(self.architecture);
    for (sections, self.sections, counts, 0..) |*section, given, count, index| {
        if (count == 0) continue;
        const size: usize = @intCast(given.size);
        const start = std.mem.alignForward(usize, size, align_to);
        const bytes = try arena.alloc(u8, start + count * step);
        @memcpy(bytes[0..given.bytes.len], given.bytes);
        @memset(bytes[given.bytes.len..size], 0);
        @memset(bytes[size..start], pad(self.architecture));
        var next = start;
        for (stubs.keys(), stubs.values()) |key, *at| {
            if (key.section != index) continue;
            at.* = next;
            writeStub(self.architecture, 0, bytes[next..][0..step]);
            next += step;
        }
        section.bytes = bytes;
        section.size = bytes.len;
    }

    const relocations = try arena.alloc(Relocation, self.relocations.len + stubs.count());
    for (self.relocations, relocations[0..self.relocations.len]) |relocation, *out| {
        out.* = relocation;
        if (!crosses(self, relocation)) continue;
        const key: Key = .{ .section = relocation.section, .import = relocation.target.import };
        out.target = .{ .local = .{ .section = key.section, .offset = stubs.get(key).? } };
    }
    for (stubs.keys(), stubs.values(), relocations[self.relocations.len..]) |key, at, *out| out.* = .{
        .section = key.section,
        .offset = at + literal(self.architecture),
        .target = .{ .import = key.import },
        .kind = .abs64,
        .addend = 0,
    };

    return .{
        .architecture = self.architecture,
        .required_features = self.required_features,
        .sections = sections,
        .symbols = self.symbols,
        .imports = self.imports,
        .relocations = relocations,
    };
}

const call = [_]u8{ 0xe8, 0, 0, 0, 0, 0xc3 };

fn branch(section: u16, offset: u64, import: u32) Relocation {
    return .{ .section = section, .offset = offset, .target = .{ .import = import }, .kind = .x86_64_branch32, .addend = -4 };
}
