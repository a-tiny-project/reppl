const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const Allocator = std.mem.Allocator;
const Error = root.model.Error;
const Job = elf.relocation.application.RelocationJob;
const Rela = elf.format.Rela;
const SymbolRef = elf.layout.SymbolRef;

const Table = struct {
    name: u32 = 0,
    offset: u64 = 0,
    size: u64 = 0,
};

pub const Tables = struct {
    by_section: []const Table = &.{},
    count: usize = 0,

    pub fn writeHeaders(self: Tables, sections: []const elf.layout.OutputSection, headers: []u8, first: u16, symtab: u16) void {
        var index: usize = first;
        for (self.by_section, sections) |table, section| {
            if (table.size == 0) continue;
            (elf.format.SectionHeader{
                .name_offset = table.name,
                .section_type = std.elf.SHT_RELA,
                .flags = std.elf.SHF_INFO_LINK,
                .offset = table.offset,
                .size = table.size,
                .link = symtab,
                .info = section.section_index,
                .alignment = 8,
                .entry_size = elf.format.rela_size,
            }).write(headers, index * elf.format.shdr_size);
            index += 1;
        }
        std.debug.assert(index == symtab);
    }
};

pub const Source = struct {
    jobs: []const Job,
    objects: []const elf.parser.ObjectFile,
    layouts: []const elf.layout.ObjectLayout,
    sections: []const elf.layout.OutputSection,
    globals: *const std.StringHashMapUnmanaged(elf.layout.GlobalSymbol),
    addresses: *elf.addressing.Cache,

    fn outputIndex(self: Source, job: Job) usize {
        return self.layouts[job.object_index].sections[job.section_index].outputIndex();
    }

    pub fn plan(self: Source, scratch: Allocator, names: *elf.string.Table, cursor: *u64) Error!Tables {
        if (self.jobs.len == 0) return .{};
        const tables = try scratch.alloc(Table, self.sections.len);
        errdefer scratch.free(tables);
        @memset(tables, .{});
        for (self.jobs) |job| {
            const bytes = std.math.mul(u64, job.relocations.len, elf.format.rela_size) catch return error.SectionLayoutOverflow;
            const table = &tables[self.outputIndex(job)];
            table.size = std.math.add(u64, table.size, bytes) catch return error.SectionLayoutOverflow;
        }
        var count: usize = 0;
        for (tables, self.sections) |*table, section| {
            if (table.size == 0) continue;
            const name = try std.fmt.allocPrint(scratch, ".rela{s}", .{section.name()});
            defer scratch.free(name);
            table.name = try names.add(scratch, name);
            table.offset = cursor.*;
            cursor.* = std.math.add(u64, cursor.*, table.size) catch return error.SectionLayoutOverflow;
            count += 1;
        }
        return .{ .by_section = tables, .count = count };
    }

    pub fn indexSymbols(
        self: Source,
        scratch: Allocator,
        symbols: *std.ArrayListUnmanaged(elf.format.SymbolRecord),
        strings: *elf.string.Table,
        refs: []const SymbolRef,
        named_start: usize,
    ) Error![]const u32 {
        if (self.jobs.len == 0) return &.{};
        const indices = try scratch.alloc(u32, self.addresses.entries.len);
        errdefer scratch.free(indices);
        @memset(indices, 0);
        for (refs, named_start..) |ref, output_index| {
            indices[self.addresses.index(ref.object_index, ref.symbol_index)] = std.math.cast(u32, output_index) orelse return error.SectionLayoutOverflow;
        }
        var undefined_symbols: std.StringHashMapUnmanaged(u32) = .{};
        defer undefined_symbols.deinit(scratch);
        for (self.jobs) |job| {
            const object = self.objects[job.object_index];
            for (job.relocations, 0..) |rel, i| {
                if (elf.relocation.isNone(rel)) continue;
                const input = rel.symbolIndex();
                if (input == 0) continue;
                if (input >= object.symbols.len) return error.UndefinedSymbol;
                const index = &indices[self.addresses.index(job.object_index, input)];
                if (index.* != 0) continue;
                const symbol = object.symbols[input];
                if (!symbol.isUndefined() or symbol.name.len == 0) continue;
                if (!symbol.isWeakUndefined() and !elf.relocation.isRelaxedTlsRuntimeResolver(object, job.relocations, i)) continue;
                if (self.globals.contains(symbol.name) or elf.addressing.boundaryForSymbol(symbol.name) != null) continue;
                const entry = try undefined_symbols.getOrPut(scratch, symbol.name);
                if (!entry.found_existing) {
                    entry.value_ptr.* = std.math.cast(u32, symbols.items.len) orelse return error.SectionLayoutOverflow;
                    try symbols.append(scratch, .{
                        .name_offset = try strings.add(scratch, symbol.name),
                        .info = symbol.info,
                        .other = symbol.other,
                        .section_index = std.elf.SHN_UNDEF,
                    });
                }
                index.* = entry.value_ptr.*;
            }
        }
        return indices;
    }

    pub fn write(self: Source, scratch: Allocator, tables: Tables, indices: []const u32, image: []u8) Error!void {
        const cursors = try scratch.alloc(u64, tables.by_section.len);
        defer scratch.free(cursors);
        for (cursors, tables.by_section) |*cursor, table| cursor.* = table.offset;
        for (self.jobs) |job| {
            const cursor = &cursors[self.outputIndex(job)];
            for (job.relocations) |rel| {
                const output = self.translate(indices, job, rel) catch |err| switch (err) {
                    error.MissingSection => if (job.ignore_missing_targets) Rela{} else return err,
                    else => return err,
                };
                output.write(image, @intCast(cursor.*));
                cursor.* += elf.format.rela_size;
            }
        }
        for (cursors, tables.by_section) |cursor, table| std.debug.assert(cursor == table.offset + table.size);
    }

    fn translate(self: Source, indices: []const u32, job: Job, rel: Rela) Error!Rela {
        if (elf.relocation.isNone(rel)) return .{};
        var result = rel;
        result.offset = std.math.add(u64, job.base_address, rel.offset) catch return error.RelocationOverflow;
        if (rel.symbolIndex() == 0) return result;
        const ref = try elf.got_table.canonicalSymbolRef(self.objects, self.globals, job.object_index, rel.symbolIndex());
        var index = indices[self.addresses.index(ref.object_index, ref.symbol_index)];
        if (index == 0) {
            const object = self.objects[ref.object_index];
            const symbol = object.symbols[ref.symbol_index];
            const size = object.machine == .X86_64 and switch (rel.relocationType()) {
                @backingInt(std.elf.R_X86_64.SIZE32), @backingInt(std.elf.R_X86_64.SIZE64) => true,
                else => false,
            };
            const target = try elf.addressing.relocationTarget(.serial, self.objects, self.layouts, self.sections, self.globals, self.addresses, ref.object_index, ref.symbol_index, rel, size);
            var base: u64 = 0;
            if (!symbol.isUndefined() and !symbol.isAbsolute()) {
                const contribution = try elf.addressing.contribution(self.objects, self.layouts, ref.object_index, ref.symbol_index);
                const section = self.sections[contribution.outputIndex()];
                index = section.section_index;
                if (!size) base = section.address;
            }
            const value = if (size) @as(i128, target.size) else target.address;
            result.addend = std.math.cast(i64, value + target.addend - base) orelse return error.RelocationOverflow;
        }
        result.info = @import("elf").Rela.makeInfo(index, rel.relocationType());
        return result;
    }
};
