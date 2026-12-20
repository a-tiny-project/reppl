const std = @import("std");
const image = @import("tldr_image");
const root = @import("../../root.zig");
const format = @import("format.zig");
const view_mod = @import("view.zig");

const Allocator = std.mem.Allocator;
const SectionHeader = format.SectionHeader;
const model = root.model;

pub const Error = model.Error || error{UnsupportedSymbol};

pub const Detail = struct {
    relocation_type: ?u32 = null,
    symbol: ?u32 = null,
    section: ?u16 = null,
};

pub const Loadable = @import("../../loadable.zig").Owned;

const none = std.math.maxInt(u16);

const Mapped = union(enum) {
    nothing,
    local: image.Target.Local,
    import: u32,
};

pub fn describe(allocator: Allocator, bytes: []const u8, detail: *Detail) Error!Loadable {
    detail.* = .{};
    const view = try view_mod.View.parse(bytes);
    if (view.header.type != .REL) return error.UnsupportedOutputKind;
    const architecture: image.Architecture = switch (view.header.machine) {
        .X86_64 => .x86_64,
        .AARCH64 => .aarch64,
        .RISCV => .riscv64,
        else => return error.UnsupportedArchitecture,
    };

    const section_count = view.sectionCount();
    var selected: u32 = 0;
    var relocation_count: u64 = 0;
    var symtab_index: ?u32 = null;
    var symtab_shndx_index: ?u32 = null;
    for (0..section_count) |index_usize| {
        const index: u32 = @intCast(index_usize);
        const header = view.section(index);
        switch (header.section_type) {
            std.elf.SHT_SYMTAB => {
                if (symtab_index != null) return refuseSection(detail, index, error.InvalidObject);
                symtab_index = index;
            },
            std.elf.SHT_SYMTAB_SHNDX => {
                if (symtab_shndx_index != null) return refuseSection(detail, index, error.InvalidObject);
                symtab_shndx_index = index;
            },
            std.elf.SHT_REL => if (try appliesToAllocated(view, header))
                return refuseSection(detail, index, error.UnsupportedRelocation),
            std.elf.SHT_RELA => if (try appliesToAllocated(view, header)) {
                if (header.entry_size != format.rela_size or header.size % format.rela_size != 0)
                    return refuseSection(detail, index, error.InvalidObject);
                relocation_count += header.size / format.rela_size;
            },
            else => if (try loadedSection(header, index, detail)) {
                selected += 1;
            },
        }
    }
    if (selected > std.math.maxInt(u16) - 1) return error.TooManySections;

    const sections = try allocator.alloc(image.Section, selected);
    errdefer allocator.free(sections);
    const section_map = try allocator.alloc(u16, section_count);
    defer allocator.free(section_map);
    @memset(section_map, none);
    var next_section: u16 = 0;
    for (0..section_count) |index_usize| {
        const index: u32 = @intCast(index_usize);
        const header = view.section(index);
        if (header.section_type == std.elf.SHT_SYMTAB or
            header.section_type == std.elf.SHT_SYMTAB_SHNDX or
            header.section_type == std.elf.SHT_REL or
            header.section_type == std.elf.SHT_RELA) continue;
        if (!try loadedSection(header, index, detail)) continue;
        sections[next_section] = .{
            .access = accessOf(header),
            .bytes = if (header.section_type == std.elf.SHT_NOBITS) &.{} else try view.sectionBytes(header),
            .size = header.size,
            .alignment = @intCast(@max(header.alignment, 1)),
        };
        section_map[index] = next_section;
        next_section += 1;
    }

    const symtab_header: ?SectionHeader = if (symtab_index) |index| view.section(index) else null;
    const symtab_bytes: []const u8 = if (symtab_header) |header| try view.sectionBytes(header) else &.{};
    const symbol_count: usize = if (symtab_header) |header| try view.symbolCount(header) else 0;
    const symtab_shndx_bytes: ?[]const u8 = if (symtab_shndx_index) |idx| shndx_blk: {
        const shndx_header = view.section(idx);
        if (symtab_index == null or shndx_header.link != symtab_index.?) return refuseSection(detail, idx, error.InvalidObject);
        if (shndx_header.entry_size != 0 and shndx_header.entry_size != 4) return refuseSection(detail, idx, error.InvalidObject);
        const shndx_data = try view.sectionBytes(shndx_header);
        if (shndx_data.len != symbol_count * 4) return refuseSection(detail, idx, error.InvalidObject);
        break :shndx_blk shndx_data;
    } else null;
    const strtab: ?SectionHeader = if (symtab_header) |header| strtab: {
        if (header.link >= section_count) return error.MissingStringTable;
        break :strtab view.section(header.link);
    } else null;

    const targets = try allocator.alloc(Mapped, symbol_count);
    defer allocator.free(targets);
    var export_count: usize = 0;
    var import_count: usize = 0;
    for (0..symbol_count) |index| {
        const symbol = try readSymbol(view, strtab.?, symtab_bytes, symtab_shndx_bytes, index);
        targets[index] = .nothing;
        if (index == 0 or symbol.kind() == std.elf.STT_FILE) continue;
        if (symbol.isUndefined()) {
            if (symbol.name.len == 0) return refuseSymbol(detail, index, error.InvalidObject);
            import_count += 1;
            continue;
        }
        if (symbol.isSpecialSection())
            return refuseSymbol(detail, index, error.UnsupportedSymbol);
        const section_index = symbol.definedSectionIndex(section_count) orelse return refuseSymbol(detail, index, error.InvalidObject);
        const section = section_map[section_index];
        if (section == none) continue;
        targets[index] = .{ .local = .{ .section = section, .offset = symbol.value } };
        if (symbol.isGlobalDefinition()) export_count += 1;
    }

    const symbols = try allocator.alloc(image.Symbol, export_count);
    errdefer allocator.free(symbols);
    const imports = try allocator.alloc(image.Import, import_count);
    errdefer allocator.free(imports);
    var next_symbol: usize = 0;
    var next_import: u32 = 0;
    for (0..symbol_count) |index| {
        const symbol = try readSymbol(view, strtab.?, symtab_bytes, symtab_shndx_bytes, index);
        if (index == 0 or symbol.kind() == std.elf.STT_FILE) continue;
        if (symbol.isUndefined()) {
            const existing = for (imports[0..next_import], 0..) |import, position| {
                if (std.mem.eql(u8, import.name, symbol.name)) break @as(u32, @intCast(position));
            } else null;
            targets[index] = .{ .import = existing orelse import: {
                imports[next_import] = .{
                    .name = symbol.name,
                    .kind = if (symbol.kind() == std.elf.STT_FUNC) .function else .object,
                };
                next_import += 1;
                break :import next_import - 1;
            } };
            continue;
        }
        const local = switch (targets[index]) {
            .local => |local| local,
            else => continue,
        };
        if (!symbol.isGlobalDefinition()) continue;
        const in_code = sections[local.section].access == .code;
        symbols[next_symbol] = .{
            .name = symbol.name,
            .section = local.section,
            .offset = symbol.value,
            .size = symbol.size,
            .kind = if (in_code and (symbol.kind() == std.elf.STT_FUNC or symbol.kind() == std.elf.STT_NOTYPE))
                .function
            else
                .object,
        };
        next_symbol += 1;
    }

    const relocations = try allocator.alloc(image.Relocation, @intCast(relocation_count));
    errdefer allocator.free(relocations);
    var next_relocation: usize = 0;
    for (0..section_count) |index_usize| {
        const index: u32 = @intCast(index_usize);
        const header = view.section(index);
        if (header.section_type != std.elf.SHT_RELA or !try appliesToAllocated(view, header)) continue;
        if (symtab_index == null or header.link != symtab_index.?) return refuseSection(detail, index, error.InvalidObject);
        const applies = section_map[header.info];
        if (applies == none) return refuseSection(detail, index, error.InvalidObject);
        const table = try view.sectionBytes(header);
        var offset: usize = 0;
        while (offset < table.len) : (offset += format.rela_size) {
            const rela = format.Rela{
                .offset = format.readU64(table, offset),
                .info = format.readU64(table, offset + 8),
                .addend = @bitCast(format.readU64(table, offset + 16)),
            };
            const relocation_type = rela.relocationType();
            switch (architecture) {
                .x86_64 => {
                    if (relocation_type == @backingInt(std.elf.R_X86_64.NONE)) continue;
                    const kind: image.Kind = switch (relocation_type) {
                        @backingInt(std.elf.R_X86_64.@"64") => .abs64,
                        @backingInt(std.elf.R_X86_64.PC32) => .x86_64_pc32,
                        @backingInt(std.elf.R_X86_64.PLT32) => .x86_64_branch32,
                        else => {
                            detail.relocation_type = relocation_type;
                            return refuseSection(detail, index, error.UnsupportedRelocation);
                        },
                    };
                    const symbol_index = rela.symbolIndex();
                    if (symbol_index >= targets.len) return refuseSymbol(detail, symbol_index, error.InvalidObject);
                    const target: image.Target = switch (targets[symbol_index]) {
                        .local => |local| .{ .local = local },
                        .import => |import| .{ .import = import },
                        .nothing => return refuseSymbol(detail, symbol_index, error.InvalidObject),
                    };
                    relocations[next_relocation] = .{
                        .section = applies,
                        .offset = rela.offset,
                        .target = target,
                        .kind = kind,
                        .addend = rela.addend,
                    };
                    next_relocation += 1;
                },
                .riscv64 => {
                    const R = std.elf.R_RISCV;
                    if (relocation_type == @backingInt(R.NONE) or relocation_type == @backingInt(R.RELAX)) continue;
                    const symbol_index = rela.symbolIndex();
                    if (symbol_index >= targets.len) return refuseSymbol(detail, symbol_index, error.InvalidObject);
                    var target: image.Target = switch (targets[symbol_index]) {
                        .local => |local| .{ .local = local },
                        .import => |import| .{ .import = import },
                        .nothing => return refuseSymbol(detail, symbol_index, error.InvalidObject),
                    };
                    var addend = rela.addend;
                    var kind: image.Kind = .site;
                    var site: ?image.Site = null;
                    switch (relocation_type) {
                        @backingInt(R.@"64") => {
                            kind = .abs64;
                        },
                        @backingInt(R.JAL) => {
                            kind = .branch;
                            site = .{
                                .kind = .relative,
                                .bytes = 4,
                                .pieces = .{
                                    .{ .lo = 21, .len = 10 },
                                    .{ .lo = 20, .len = 1 },
                                    .{ .lo = 12, .len = 8 },
                                    .{ .lo = 31, .len = 1 },
                                },
                                .shift = 1,
                                .signed = true,
                            };
                        },
                        @backingInt(R.BRANCH) => {
                            site = .{
                                .kind = .relative,
                                .bytes = 4,
                                .pieces = .{
                                    .{ .lo = 8, .len = 4 },
                                    .{ .lo = 25, .len = 6 },
                                    .{ .lo = 7, .len = 1 },
                                    .{ .lo = 31, .len = 1 },
                                },
                                .shift = 1,
                                .signed = true,
                            };
                        },
                        @backingInt(R.PCREL_HI20) => {
                            site = .{
                                .kind = .pcrel_hi20,
                                .bytes = 4,
                                .pieces = .{ .{ .lo = 12, .len = 20 }, .{}, .{}, .{} },
                                .shift = 12,
                                .signed = true,
                            };
                        },
                        @backingInt(R.PCREL_LO12_I), @backingInt(R.PCREL_LO12_S) => {
                            const hi_local = switch (target) {
                                .local => |local| local,
                                .import => {
                                    detail.relocation_type = relocation_type;
                                    return refuseSection(detail, index, error.UnsupportedRelocation);
                                },
                            };
                            if (hi_local.section != applies or rela.offset < hi_local.offset or rela.offset - hi_local.offset > std.math.maxInt(u8)) {
                                detail.relocation_type = relocation_type;
                                return refuseSection(detail, index, error.UnsupportedRelocation);
                            }
                            const origin: u8 = @intCast(rela.offset - hi_local.offset);
                            const paired = findPcrelHi20(table, hi_local.offset, targets) orelse {
                                detail.relocation_type = relocation_type;
                                return refuseSection(detail, index, error.UnsupportedRelocation);
                            };
                            target = paired.target;
                            addend = paired.addend;
                            site = .{
                                .kind = .pcrel_lo12,
                                .bytes = 4,
                                .pieces = if (relocation_type == @backingInt(R.PCREL_LO12_I))
                                    .{ .{ .lo = 20, .len = 12 }, .{}, .{}, .{} }
                                else
                                    .{ .{ .lo = 7, .len = 5 }, .{ .lo = 25, .len = 7 }, .{}, .{} },
                                .shift = 0,
                                .signed = true,
                                .check = false,
                                .origin = origin,
                            };
                        },
                        else => {
                            detail.relocation_type = relocation_type;
                            return refuseSection(detail, index, error.UnsupportedRelocation);
                        },
                    }
                    relocations[next_relocation] = .{
                        .section = applies,
                        .offset = rela.offset,
                        .target = target,
                        .kind = kind,
                        .addend = addend,
                        .site = site,
                    };
                    next_relocation += 1;
                },
                .aarch64 => {
                    const R = std.elf.R_AARCH64;
                    if (relocation_type == @backingInt(R.NONE)) continue;
                    const symbol_index = rela.symbolIndex();
                    if (symbol_index >= targets.len) return refuseSymbol(detail, symbol_index, error.InvalidObject);
                    const target: image.Target = switch (targets[symbol_index]) {
                        .local => |local| .{ .local = local },
                        .import => |import| .{ .import = import },
                        .nothing => return refuseSymbol(detail, symbol_index, error.InvalidObject),
                    };
                    var kind: image.Kind = .site;
                    var site: ?image.Site = null;
                    switch (relocation_type) {
                        @backingInt(R.ABS64),
                        @backingInt(R.GLOB_DAT),
                        @backingInt(R.JUMP_SLOT),
                        => {
                            kind = .abs64;
                        },
                        @backingInt(R.CALL26),
                        @backingInt(R.JUMP26),
                        => {
                            kind = .branch;
                            site = image.relocation.aarch64.site(relocation_type);
                        },
                        @backingInt(R.ADR_PREL_PG_HI21),
                        @backingInt(R.ADR_PREL_PG_HI21_NC),
                        @backingInt(R.ADD_ABS_LO12_NC),
                        @backingInt(R.LDST8_ABS_LO12_NC),
                        @backingInt(R.LDST16_ABS_LO12_NC),
                        @backingInt(R.LDST32_ABS_LO12_NC),
                        @backingInt(R.LDST64_ABS_LO12_NC),
                        @backingInt(R.LDST128_ABS_LO12_NC),
                        => {
                            site = image.relocation.aarch64.site(relocation_type);
                        },
                        else => {
                            detail.relocation_type = relocation_type;
                            return refuseSection(detail, index, error.UnsupportedRelocation);
                        },
                    }
                    relocations[next_relocation] = .{
                        .section = applies,
                        .offset = rela.offset,
                        .target = target,
                        .kind = kind,
                        .addend = rela.addend,
                        .site = site,
                    };
                    next_relocation += 1;
                },
            }
        }
    }

    const shrunk_imports = imports[0..next_import];
    const kept_relocations = relocations[0..next_relocation];
    return .{
        .description = .{
            .architecture = architecture,
            .sections = sections,
            .symbols = symbols,
            .imports = shrunk_imports,
            .relocations = kept_relocations,
        },
        .sections = sections,
        .symbols = symbols,
        .imports = imports,
        .relocations = relocations,
    };
}

fn readSymbol(
    view: view_mod.View,
    strtab: SectionHeader,
    symtab_bytes: []const u8,
    symtab_shndx_bytes: ?[]const u8,
    index: usize,
) Error!format.Symbol {
    var symbol = try format.readSymbolWithShndx(symtab_bytes, symtab_shndx_bytes, index);
    symbol.name = try view.string(strtab, symbol.name_offset);
    return symbol;
}

const PairedTarget = struct {
    target: image.Target,
    addend: i64,
};

fn findPcrelHi20(table: []const u8, hi_offset: u64, targets: []const Mapped) ?PairedTarget {
    var offset: usize = 0;
    while (offset < table.len) : (offset += format.rela_size) {
        const rela = format.Rela{
            .offset = format.readU64(table, offset),
            .info = format.readU64(table, offset + 8),
            .addend = @bitCast(format.readU64(table, offset + 16)),
        };
        if (rela.offset != hi_offset) continue;
        if (rela.relocationType() != @backingInt(std.elf.R_RISCV.PCREL_HI20)) continue;
        const symbol_index = rela.symbolIndex();
        if (symbol_index >= targets.len) return null;
        const target: image.Target = switch (targets[symbol_index]) {
            .local => |local| .{ .local = local },
            .import => |import| .{ .import = import },
            .nothing => return null,
        };
        return .{ .target = target, .addend = rela.addend };
    }
    return null;
}

fn loadedSection(header: SectionHeader, index: u32, detail: *Detail) Error!bool {
    if (header.flags & std.elf.SHF_ALLOC == 0) return false;
    switch (header.section_type) {
        std.elf.SHT_PROGBITS, std.elf.SHT_NOBITS, std.elf.SHT_X86_64_UNWIND => {},
        else => return refuseSection(detail, index, error.UnsupportedFormat),
    }
    if (header.alignment > image.max_alignment) return refuseSection(detail, index, error.InvalidAlignment);
    if (header.flags & std.elf.SHF_TLS != 0) return refuseSection(detail, index, error.UnsupportedFormat);
    return true;
}

fn appliesToAllocated(view: view_mod.View, header: SectionHeader) Error!bool {
    if (header.info >= view.sectionCount()) return error.InvalidObject;
    return view.section(header.info).flags & std.elf.SHF_ALLOC != 0;
}

fn accessOf(header: SectionHeader) image.Access {
    if (header.flags & std.elf.SHF_EXECINSTR != 0) return .code;
    if (header.flags & std.elf.SHF_WRITE != 0) return .data;
    return .rodata;
}

fn refuseSection(detail: *Detail, index: u32, failure: Error) Error {
    detail.section = std.math.cast(u16, index) orelse std.math.maxInt(u16);
    return failure;
}

fn refuseSymbol(detail: *Detail, index: usize, failure: Error) Error {
    detail.symbol = std.math.cast(u32, index) orelse std.math.maxInt(u32);
    return failure;
}

const object = @import("object/root.zig");

const ObjectSection = object.Section;
const ObjectSymbol = object.Symbol;
const ObjectRelocation = object.Relocation;

const call_nine = "\x48\xb8\x00\x00\x00\x00\x00\x00\x00\x00\xff\xe0";
const read_both = "\x8b\x05\x00\x00\x00\x00\x03\x05\x00\x00\x00\x00\xc3";
const text = call_nine ++ read_both;
const constants = "\x01\x00\x00\x00\x05\x00\x00\x00";

fn witness(allocator: std.mem.Allocator, extra: []const ObjectRelocation, extra_symbols: []const ObjectSymbol) ![]u8 {
    var symbols: std.ArrayList(ObjectSymbol) = .empty;
    defer symbols.deinit(allocator);
    try symbols.appendSlice(allocator, &.{
        ObjectSymbol.section(1),
        ObjectSymbol.section(2),
        ObjectSymbol.section(3),
        ObjectSymbol.section(4),
        .{ .section_index = 3, .value = 0 },
        ObjectSymbol.function("call_nine", 1, 0, call_nine.len),
        ObjectSymbol.function("read_both", 1, call_nine.len, read_both.len),
        ObjectSymbol.object("counter", 4, 8, 4),
        ObjectSymbol.undefinedFunction("nine"),
    });
    try symbols.appendSlice(allocator, extra_symbols);
    var relocations: std.ArrayList(ObjectRelocation) = .empty;
    defer relocations.deinit(allocator);
    try relocations.appendSlice(allocator, &.{
        ObjectRelocation.x86_64(1, 2, 9, .@"64", 0),
        ObjectRelocation.x86_64(1, call_nine.len + 2, 2, .PC32, 0),
        ObjectRelocation.x86_64(1, call_nine.len + 8, 8, .PC32, -4),
        ObjectRelocation.x86_64(3, 0, 5, .@"64", 0),
        ObjectRelocation.x86_64(3, 8, 7, .@"64", 0),
    });
    try relocations.appendSlice(allocator, extra);
    return object.build(allocator, .{
        .sections = &.{
            ObjectSection.progbits(".text", text, std.elf.SHF_ALLOC | std.elf.SHF_EXECINSTR, 16),
            ObjectSection.progbits(".rodata", constants, std.elf.SHF_ALLOC, 4),
            ObjectSection.progbits(".data", &(@as([16]u8, @splat(0))), std.elf.SHF_ALLOC | std.elf.SHF_WRITE, 8),
            ObjectSection.nobits(".bss", 16, std.elf.SHF_ALLOC | std.elf.SHF_WRITE, 8),
        },
        .symbols = symbols.items,
        .relocations = relocations.items,
    });
}
