const std = @import("std");
const isa = @import("isa");

pub const Architecture = enum { x86_64, aarch64, riscv64 };

pub const Access = enum { code, rodata, data };

pub const Section = struct {
    access: Access,
    bytes: []const u8,
    size: u64,
    alignment: u32,
};

pub const SymbolKind = enum { function, object };

pub const Symbol = struct {
    name: []const u8,
    section: u16,
    offset: u64,
    size: u64,
    kind: SymbolKind,
};

pub const Kind = enum {
    abs64,
    x86_64_pc32,
    x86_64_branch32,
    site,
    branch,

    pub fn width(self: Kind) u8 {
        return switch (self) {
            .abs64 => 8,
            .x86_64_pc32, .x86_64_branch32 => 4,
            .site, .branch => unreachable,
        };
    }

    pub fn admits(self: Kind, architecture: Architecture) bool {
        return switch (self) {
            .abs64, .site, .branch => true,
            .x86_64_pc32, .x86_64_branch32 => architecture == .x86_64,
        };
    }

    pub fn relative(self: Kind) bool {
        return switch (self) {
            .abs64 => false,
            .x86_64_pc32, .x86_64_branch32 => true,
            .site, .branch => unreachable,
        };
    }
};

pub const Site = isa.machine.Reloc;

pub const Import = struct {
    name: []const u8,
    kind: SymbolKind,
};

pub const Target = union(enum) {
    local: Local,
    import: u32,

    pub const Local = struct { section: u16, offset: u64 };
};

pub const Relocation = struct {
    section: u16,
    offset: u64,
    target: Target,
    kind: Kind,
    addend: i64,
    site: ?Site = null,

    pub fn width(self: Relocation) u8 {
        if (self.site) |site| return site.at + site.bytes;
        return self.kind.width();
    }

    pub fn relative(self: Relocation) bool {
        if (self.site) |site| return site.kind != .absolute;
        return self.kind.relative();
    }

    fn wellFormed(self: Relocation) bool {
        const sited = self.kind == .site or self.kind == .branch;
        const site = self.site orelse return !sited;
        return sited and site.bytes != 0 and @as(u16, site.at) + site.bytes <= 8 and
            site.width() != 0 and site.width() <= 8 * @as(u16, site.bytes);
    }
};

pub const Description = struct {
    architecture: Architecture,
    required_features: u32 = 0,
    sections: []const Section,
    symbols: []const Symbol,
    imports: []const Import,
    relocations: []const Relocation,

    pub fn isEmpty(self: *const Description) bool {
        return self.sections.len == 0 and self.symbols.len == 0 and
            self.imports.len == 0 and self.relocations.len == 0;
    }
};

pub const max_alignment: u32 = std.heap.page_size_min;

pub const Error = error{
    InvalidDescription,
    UnsupportedRelocation,
    ArchitectureMismatch,
    UnsupportedFeatures,
    RelativeImport,
};

pub fn validFeatureMask(architecture: Architecture) u32 {
    return switch (architecture) {
        .x86_64 => isa.x86.spec.v4_features.bits(),
        .aarch64 => isa.aarch64.spec.v8_1_features.bits(),
        .riscv64 => 0,
    };
}

pub fn validate(
    description: *const Description,
    architecture: Architecture,
    windows: []Window,
) Error!void {
    return validateFor(description, architecture, validFeatureMask(architecture), windows);
}

pub fn validateFor(
    description: *const Description,
    architecture: Architecture,
    available_features: u32,
    windows: []Window,
) Error!void {
    if (description.architecture != architecture) return error.ArchitectureMismatch;
    if ((description.required_features & ~validFeatureMask(architecture)) != 0) return error.InvalidDescription;
    if ((description.required_features & ~available_features) != 0) return error.UnsupportedFeatures;
    std.debug.assert(windows.len >= description.relocations.len);

    var code_bytes: u64 = 0;
    for (description.sections) |section| {
        if (section.bytes.len > section.size) return error.InvalidDescription;
        if (section.alignment == 0 or !std.math.isPowerOfTwo(section.alignment) or
            section.alignment > max_alignment) return error.InvalidDescription;
        if (section.access == .code) code_bytes +|= section.size;
    }
    if (code_bytes == 0 and !description.isEmpty()) return error.InvalidDescription;
    if (description.sections.len > std.math.maxInt(u16)) return error.InvalidDescription;

    for (description.symbols, 0..) |symbol, index| {
        if (symbol.name.len == 0) return error.InvalidDescription;
        if (symbol.section >= description.sections.len) return error.InvalidDescription;
        const section = description.sections[symbol.section];
        if (symbol.offset > section.size or symbol.size > section.size - symbol.offset)
            return error.InvalidDescription;
        if (symbol.kind == .function and section.access != .code) return error.InvalidDescription;
        for (description.symbols[0..index]) |earlier| {
            if (std.mem.eql(u8, earlier.name, symbol.name)) return error.InvalidDescription;
        }
    }
    for (description.imports) |import| {
        if (import.name.len == 0) return error.InvalidDescription;
    }

    for (description.relocations, windows[0..description.relocations.len]) |relocation, *window| {
        if (!relocation.wellFormed()) return error.InvalidDescription;
        if (!relocation.kind.admits(description.architecture)) return error.UnsupportedRelocation;
        if (relocation.section >= description.sections.len) return error.InvalidDescription;
        const section = description.sections[relocation.section];
        const width = relocation.width();
        if (relocation.offset > section.bytes.len or width > section.bytes.len - relocation.offset)
            return error.InvalidDescription;
        switch (relocation.target) {
            .local => |local| {
                if (local.section >= description.sections.len) return error.InvalidDescription;
                if (local.offset > description.sections[local.section].size) return error.InvalidDescription;
            },
            .import => |index| {
                if (index >= description.imports.len) return error.InvalidDescription;
                if (relocation.relative()) return error.RelativeImport;
            },
        }
        window.* = .{ .section = relocation.section, .start = relocation.offset, .end = relocation.offset + width };
    }
    const sorted = windows[0..description.relocations.len];
    std.mem.sortUnstable(Window, sorted, {}, Window.lessThan);
    if (sorted.len > 1) {
        for (sorted[0 .. sorted.len - 1], sorted[1..]) |previous, next| {
            if (previous.section == next.section and next.start < previous.end) return error.InvalidDescription;
        }
    }
}

pub const Window = struct {
    section: u16,
    start: u64,
    end: u64,

    fn lessThan(_: void, a: Window, b: Window) bool {
        if (a.section != b.section) return a.section < b.section;
        return a.start < b.start;
    }
};

fn oneFunction(code: []const u8) [1]Section {
    return .{.{ .access = .code, .bytes = code, .size = code.len, .alignment = 16 }};
}
