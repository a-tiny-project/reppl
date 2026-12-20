const std = @import("std");
const image = @import("tldr_image");
const classic = @import("classic.zig");
const model = @import("../../model.zig");

const Allocator = std.mem.Allocator;

pub const Error = model.Error || error{UnsupportedSymbol};
pub const Loadable = @import("../../loadable.zig").Owned;

pub fn describe(allocator: Allocator, bytes: []const u8) Error!Loadable {
    var object = try classic.parseObject(allocator, bytes);
    defer object.deinit(allocator);
    return describeParsed(allocator, bytes, object);
}

fn describeParsed(allocator: Allocator, bytes: []const u8, object: classic.Object) Error!Loadable {
    if (object.target.architecture != .aarch64) return error.UnsupportedArchitecture;
    if (object.sections.len >= std.math.maxInt(u16)) return error.InvalidObject;
    var slots: std.AutoArrayHashMapUnmanaged(u32, void) = .empty;
    defer slots.deinit(allocator);
    var described: usize = 0;
    for (object.relocations) |relocation| switch (relocation.kind) {
        addend_kind => {},
        got_page, got_offset => {
            try slots.put(allocator, relocation.symbol_number, {});
            described += 1;
        },
        else => described += 1,
    };
    const table_section: u16 = @intCast(object.sections.len);
    const storage = try allocator.alloc(u8, slots.count() * 8);
    errdefer allocator.free(storage);
    @memset(storage, 0);
    const sections = try allocator.alloc(image.Section, object.sections.len + @intFromBool(slots.count() != 0));
    errdefer allocator.free(sections);
    if (slots.count() != 0) sections[table_section] = .{ .access = .data, .bytes = storage, .size = storage.len, .alignment = 8 };
    for (object.sections, sections[0..object.sections.len]) |section, *output| {
        if (section.alignment_shift >= 32) return error.InvalidAlignment;
        const alignment = @as(u32, 1) << @intCast(section.alignment_shift);
        if (alignment > image.max_alignment) return error.InvalidAlignment;
        const kind = section.flags & 0xff;
        if (kind != std.macho.S_REGULAR and kind != std.macho.S_ZEROFILL)
            return error.UnsupportedFormat;
        const code = section.flags & (std.macho.S_ATTR_PURE_INSTRUCTIONS | std.macho.S_ATTR_SOME_INSTRUCTIONS) != 0;
        const start = std.math.cast(usize, section.offset) orelse return error.InvalidRange;
        const size = std.math.cast(usize, section.size) orelse return error.InvalidRange;
        const contents = if (kind == std.macho.S_ZEROFILL) &.{} else content: {
            if (start > bytes.len or size > bytes.len - start) return error.InvalidRange;
            break :content bytes[start..][0..size];
        };
        output.* = .{
            .access = if (code) .code else if (std.mem.eql(u8, section.segment_name, "__TEXT")) .rodata else .data,
            .bytes = contents,
            .size = section.size,
            .alignment = alignment,
        };
    }
    const targets = try allocator.alloc(image.Target, object.symbols.len);
    defer allocator.free(targets);
    var definitions: usize = 0;
    var undefined_symbols: usize = 0;
    for (object.symbols) |symbol| {
        if (symbol.kind & std.macho.N_STAB != 0) return error.UnsupportedSymbol;
        switch (symbol.kind & std.macho.N_TYPE) {
            std.macho.N_UNDF => {
                if (!symbol.external or symbol.value != 0 or symbol.name.len == 0) return error.UnsupportedSymbol;
                undefined_symbols += 1;
            },
            std.macho.N_SECT => {
                if (symbol.section_index == 0 or symbol.section_index > object.sections.len or symbol.name.len == 0)
                    return error.InvalidObject;
                const section = object.sections[symbol.section_index - 1];
                if (symbol.value < section.address or symbol.value - section.address > section.size)
                    return error.InvalidRange;
                definitions += 1;
            },
            else => return error.UnsupportedSymbol,
        }
    }
    const symbols = try allocator.alloc(image.Symbol, definitions);
    errdefer allocator.free(symbols);
    const imports = try allocator.alloc(image.Import, undefined_symbols);
    errdefer allocator.free(imports);
    var next_symbol: usize = 0;
    var next_import: u32 = 0;
    for (object.symbols, targets) |symbol, *target| {
        if (symbol.kind & std.macho.N_TYPE == std.macho.N_UNDF) {
            imports[next_import] = .{
                .name = if (std.mem.startsWith(u8, symbol.name, "_")) symbol.name[1..] else symbol.name,
                .kind = .function,
            };
            target.* = .{ .import = next_import };
            next_import += 1;
        } else {
            const section: u16 = symbol.section_index - 1;
            const offset = symbol.value - object.sections[section].address;
            target.* = .{ .local = .{ .section = section, .offset = offset } };
            symbols[next_symbol] = .{
                .name = if (std.mem.startsWith(u8, symbol.name, "_")) symbol.name[1..] else symbol.name,
                .section = section,
                .offset = offset,
                .size = 0,
                .kind = if (sections[section].access == .code) .function else .object,
            };
            next_symbol += 1;
        }
    }
    const relocations = try allocator.alloc(image.Relocation, described + slots.count());
    errdefer allocator.free(relocations);
    var next: usize = 0;
    var pending: ?i64 = null;
    for (object.relocations) |relocation| {
        if (relocation.kind == addend_kind) {
            if (pending != null or relocation.external or relocation.pc_relative or relocation.length != 2)
                return error.UnsupportedRelocation;
            pending = @as(i24, @bitCast(@as(u24, @truncate(relocation.symbol_number))));
            continue;
        }
        if (!relocation.external) return error.UnsupportedRelocation;
        if (relocation.section_index >= object.sections.len or relocation.symbol_number >= targets.len or relocation.address < 0)
            return error.InvalidRange;
        const section: u16 = @intCast(relocation.section_index);
        const at: usize = @intCast(relocation.address);
        const contents = sections[section].bytes;
        const absolute = relocation.kind == 0;
        const width: usize = if (absolute) 8 else 4;
        if (at > contents.len or width > contents.len - at) return error.InvalidRange;
        if (absolute) {
            if (relocation.pc_relative or relocation.length != 3 or pending != null) return error.UnsupportedRelocation;
            relocations[next] = .{
                .section = section,
                .offset = at,
                .target = targets[relocation.symbol_number],
                .kind = .abs64,
                .addend = std.mem.readInt(i64, contents[at..][0..8], .little),
            };
            next += 1;
            continue;
        }
        if (relocation.length != 2) return error.UnsupportedRelocation;
        const word = std.mem.readInt(u32, contents[at..][0..4], .little);
        const through_table = relocation.kind == got_page or relocation.kind == got_offset;
        if (through_table and pending != null) return error.UnsupportedRelocation;
        const site: image.Site = switch (relocation.kind) {
            branch_kind => .{ .kind = .relative, .bytes = 4, .pieces = .{ imm26, .{}, .{}, .{} }, .shift = 2, .signed = true },
            page_kind, got_page => .{ .kind = .page, .bytes = 4, .pieces = .{ adr_low, imm19, .{}, .{} }, .shift = 12, .signed = true, .got = through_table },
            offset_kind, got_offset => .{
                .kind = .page_offset,
                .bytes = 4,
                .pieces = .{ imm12, .{}, .{}, .{} },
                .shift = offsetShift(word) orelse return error.UnsupportedRelocation,
                .got = through_table,
            },
            else => return error.UnsupportedRelocation,
        };
        if (relocation.pc_relative != (site.kind != .page_offset)) return error.UnsupportedRelocation;
        if (through_table and site.kind == .page_offset and site.shift != 3) return error.UnsupportedRelocation;
        relocations[next] = .{
            .section = section,
            .offset = at,
            .target = if (through_table)
                .{ .local = .{ .section = table_section, .offset = slots.getIndex(relocation.symbol_number).? * 8 } }
            else
                targets[relocation.symbol_number],
            .kind = if (relocation.kind == branch_kind) .branch else .site,
            .addend = pending orelse 0,
            .site = site,
        };
        pending = null;
        next += 1;
    }
    if (pending != null) return error.UnsupportedRelocation;
    for (slots.keys(), 0..) |symbol, slot| {
        if (symbol >= targets.len) return error.InvalidRange;
        relocations[next] = .{ .section = table_section, .offset = slot * 8, .target = targets[symbol], .kind = .abs64, .addend = 0 };
        next += 1;
    }
    std.debug.assert(next == relocations.len);
    return .{
        .description = .{ .architecture = .aarch64, .sections = sections, .symbols = symbols, .imports = imports, .relocations = relocations },
        .sections = sections,
        .symbols = symbols,
        .imports = imports,
        .relocations = relocations,
        .storage = storage,
    };
}

const Arm64 = std.macho.reloc_type_arm64;
const branch_kind: u8 = @backingInt(Arm64.ARM64_RELOC_BRANCH26);
const page_kind: u8 = @backingInt(Arm64.ARM64_RELOC_PAGE21);
const offset_kind: u8 = @backingInt(Arm64.ARM64_RELOC_PAGEOFF12);
const got_page: u8 = @backingInt(Arm64.ARM64_RELOC_GOT_LOAD_PAGE21);
const got_offset: u8 = @backingInt(Arm64.ARM64_RELOC_GOT_LOAD_PAGEOFF12);
const addend_kind: u8 = @backingInt(Arm64.ARM64_RELOC_ADDEND);

const Piece = image.Site.Piece;
const imm26: Piece = .{ .lo = 0, .len = 26 };
const imm19: Piece = .{ .lo = 5, .len = 19 };
const imm12: Piece = .{ .lo = 10, .len = 12 };
const adr_low: Piece = .{ .lo = 29, .len = 2 };

fn offsetShift(word: u32) ?u6 {
    if (word & 0x1f80_0000 == 0x1100_0000) return 0;
    if (word & 0x3b00_0000 != 0x3900_0000) return null;
    const size: u6 = @intCast(word >> 30);
    const vector = word & (1 << 26) != 0;
    const wide = word & (1 << 23) != 0;
    if (vector and wide) return if (size == 0) 4 else null;
    return size;
}

fn fixture(bytes: []const u8, sections: []classic.Section, symbols: []classic.Symbol, relocations: []classic.Relocation) classic.Object {
    return .{
        .target = .{ .object_format = .macho, .architecture = .aarch64, .endianness = .little, .pointer_width_bits = 64 },
        .sections = sections,
        .symbols = symbols,
        .relocations = relocations,
        .string_table = bytes,
    };
}
