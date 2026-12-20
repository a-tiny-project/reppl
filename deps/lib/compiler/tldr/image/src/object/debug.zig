const std = @import("std");
const elf_format = @import("elf");
const elf = @import("elf.zig");
const fixup = @import("fixup.zig");

const Allocator = std.mem.Allocator;

pub const LineInfo = struct {
    file: ?[]const u8,
    line: u32,
    column: u32,
    name: ?[]const u8,
    op_name: []const u8,
};

pub const LineEntry = struct {
    offset: u32,
    info: LineInfo,
};

pub const dwarf = struct {
    pub const version: u16 = 4;
    pub const addr_size: u8 = 8;

    pub const TAG_compile_unit: u64 = 0x11;
    pub const TAG_inlined_subroutine: u64 = 0x1d;
    pub const TAG_subprogram: u64 = 0x2e;
    pub const TAG_unspecified_type: u64 = 0x3b;

    pub const CHILDREN_no: u8 = 0;
    pub const CHILDREN_yes: u8 = 1;

    pub const AT_name: u64 = 0x03;
    pub const AT_stmt_list: u64 = 0x10;
    pub const AT_low_pc: u64 = 0x11;
    pub const AT_high_pc: u64 = 0x12;
    pub const AT_comp_dir: u64 = 0x1b;
    pub const AT_const_value: u64 = 0x1c;
    pub const AT_inline: u64 = 0x20;
    pub const AT_abstract_origin: u64 = 0x31;
    pub const AT_decl_file: u64 = 0x3a;
    pub const AT_decl_line: u64 = 0x3b;
    pub const AT_ranges: u64 = 0x55;
    pub const AT_call_column: u64 = 0x57;
    pub const AT_call_file: u64 = 0x58;
    pub const AT_call_line: u64 = 0x59;
    pub const AT_linkage_name: u64 = 0x6e;

    pub const INL_inlined: u8 = 1;

    pub const FORM_addr: u64 = 0x01;
    pub const FORM_block4: u64 = 0x04;
    pub const FORM_data1: u64 = 0x0b;
    pub const FORM_data4: u64 = 0x06;
    pub const FORM_ref4: u64 = 0x13;
    pub const FORM_strp: u64 = 0x0e;
    pub const FORM_sec_offset: u64 = 0x17;
    pub const FORM_string: u64 = 0x08;

    pub const LNS_copy: u8 = 1;
    pub const LNS_advance_pc: u8 = 2;
    pub const LNS_advance_line: u8 = 3;
    pub const LNS_set_file: u8 = 4;
    pub const LNS_set_column: u8 = 5;
    pub const LNS_negate_stmt: u8 = 6;
    pub const LNS_const_add_pc: u8 = 8;
    pub const LNS_fixed_advance_pc: u8 = 9;
    pub const LNS_set_prologue_end: u8 = 10;

    pub const LNE_end_sequence: u8 = 1;
    pub const LNE_set_address: u8 = 2;
};

const ElfStringTable = struct {
    data: std.ArrayListUnmanaged(u8) = .empty,

    fn init(allocator: Allocator) !ElfStringTable {
        var table = ElfStringTable{};
        try table.data.append(allocator, 0);
        return table;
    }

    fn deinit(self: *ElfStringTable, allocator: Allocator) void {
        self.data.deinit(allocator);
    }

    fn add(self: *ElfStringTable, allocator: Allocator, name: []const u8) !u32 {
        const offset: u32 = @intCast(self.data.items.len);
        try self.data.appendSlice(allocator, name);
        try self.data.append(allocator, 0);
        return offset;
    }
};

const DebugLineSection = struct {
    bytes: []u8,
    primary_name: []const u8,
    primary_dir: []const u8,
    primary_file_index: u32,
    primary_line: u32,
};

const FileEntry = struct {
    name: []const u8,
    dir_index: u32,
};

pub fn buildElfDebugObject(
    allocator: Allocator,
    arch: std.Target.Cpu.Arch,
    code_addr: usize,
    code: []const u8,
    entries: []const LineEntry,
    func_name: []const u8,
) Allocator.Error![]u8 {
    const machine = elfMachineForArch(arch) orelse return error.OutOfMemory;

    var line_section = try buildDebugLineSection(allocator, code_addr, entries);
    defer allocator.free(line_section.bytes);

    const abbrev = try buildDebugAbbrev(allocator);
    defer allocator.free(abbrev);

    const debug_info = try buildDebugInfo(
        allocator,
        code_addr,
        code.len,
        &line_section,
        func_name,
    );
    defer allocator.free(debug_info);

    var shstrtab = try ElfStringTable.init(allocator);
    defer shstrtab.deinit(allocator);

    const sh_name_text = try shstrtab.add(allocator, ".text");
    const sh_name_debug_info = try shstrtab.add(allocator, ".debug_info");
    const sh_name_debug_abbrev = try shstrtab.add(allocator, ".debug_abbrev");
    const sh_name_debug_line = try shstrtab.add(allocator, ".debug_line");
    const sh_name_symtab = try shstrtab.add(allocator, ".symtab");
    const sh_name_strtab = try shstrtab.add(allocator, ".strtab");
    const sh_name_shstrtab = try shstrtab.add(allocator, ".shstrtab");

    var strtab = try ElfStringTable.init(allocator);
    defer strtab.deinit(allocator);
    const func_name_offset = try strtab.add(allocator, func_name);

    const sym_records = [_]elf_format.SymbolRecord{
        .{},
        .{
            .info = elf_format.symbolInfo(std.elf.STB_LOCAL, std.elf.STT_SECTION),
            .section_index = 1,
        },
        .{
            .name_offset = func_name_offset,
            .info = elf_format.symbolInfo(std.elf.STB_GLOBAL, std.elf.STT_FUNC),
            .section_index = 1,
            .value = @intCast(code_addr),
            .size = @intCast(code.len),
        },
    };
    const symtab_size = sym_records.len * elf_format.symbol_bytes;
    const strtab_bytes = strtab.data.items;
    const shstrtab_bytes = shstrtab.data.items;

    const header_size = elf_format.header_bytes;
    const shdr_size = elf_format.section_header_bytes;

    var offset: usize = alignForward(header_size, 16);
    const text_offset = offset;
    offset = alignForward(offset + code.len, 8);

    const debug_info_offset = offset;
    offset = alignForward(offset + debug_info.len, 8);

    const debug_abbrev_offset = offset;
    offset = alignForward(offset + abbrev.len, 8);

    const debug_line_offset = offset;
    offset = alignForward(offset + line_section.bytes.len, 8);

    const symtab_offset = offset;
    offset = alignForward(offset + symtab_size, 8);

    const strtab_offset = offset;
    offset = alignForward(offset + strtab_bytes.len, 8);

    const shstrtab_offset = offset;
    offset = alignForward(offset + shstrtab_bytes.len, 8);

    const shoff = offset;
    const shnum: u16 = 8;
    const total_size = shoff + shdr_size * shnum;

    const buffer = try allocator.alloc(u8, total_size);
    @memset(buffer, 0);

    std.mem.copyForwards(u8, buffer[text_offset..][0..code.len], code);
    std.mem.copyForwards(u8, buffer[debug_info_offset..][0..debug_info.len], debug_info);
    std.mem.copyForwards(u8, buffer[debug_abbrev_offset..][0..abbrev.len], abbrev);
    std.mem.copyForwards(u8, buffer[debug_line_offset..][0..line_section.bytes.len], line_section.bytes);
    for (sym_records, 0..) |sym, idx| {
        sym.write(buffer[symtab_offset + idx * elf_format.symbol_bytes ..][0..elf_format.symbol_bytes]) catch unreachable;
    }
    std.mem.copyForwards(u8, buffer[strtab_offset..][0..strtab_bytes.len], strtab_bytes);
    std.mem.copyForwards(u8, buffer[shstrtab_offset..][0..shstrtab_bytes.len], shstrtab_bytes);

    (elf_format.Header{
        .type = .DYN,
        .machine = machine,
        .shoff = @intCast(shoff),
        .shentsize = shdr_size,
        .shnum = shnum,
        .shstrndx = 7,
    }).write(buffer[0..header_size]) catch unreachable;

    const shdrs = [_]elf_format.SectionHeader{
        .{},
        .{
            .name_offset = sh_name_text,
            .section_type = std.elf.SHT_PROGBITS,
            .flags = std.elf.SHF_ALLOC | std.elf.SHF_EXECINSTR,
            .address = @intCast(code_addr),
            .offset = @intCast(text_offset),
            .size = @intCast(code.len),
            .alignment = 16,
        },
        .{
            .name_offset = sh_name_debug_info,
            .section_type = std.elf.SHT_PROGBITS,
            .offset = @intCast(debug_info_offset),
            .size = @intCast(debug_info.len),
            .alignment = 1,
        },
        .{
            .name_offset = sh_name_debug_abbrev,
            .section_type = std.elf.SHT_PROGBITS,
            .offset = @intCast(debug_abbrev_offset),
            .size = @intCast(abbrev.len),
            .alignment = 1,
        },
        .{
            .name_offset = sh_name_debug_line,
            .section_type = std.elf.SHT_PROGBITS,
            .offset = @intCast(debug_line_offset),
            .size = @intCast(line_section.bytes.len),
            .alignment = 1,
        },
        .{
            .name_offset = sh_name_symtab,
            .section_type = std.elf.SHT_SYMTAB,
            .offset = @intCast(symtab_offset),
            .size = @intCast(symtab_size),
            .link = 6,
            .info = 2,
            .alignment = 8,
            .entry_size = elf_format.symbol_bytes,
        },
        .{
            .name_offset = sh_name_strtab,
            .section_type = std.elf.SHT_STRTAB,
            .offset = @intCast(strtab_offset),
            .size = @intCast(strtab_bytes.len),
            .alignment = 1,
        },
        .{
            .name_offset = sh_name_shstrtab,
            .section_type = std.elf.SHT_STRTAB,
            .offset = @intCast(shstrtab_offset),
            .size = @intCast(shstrtab_bytes.len),
            .alignment = 1,
        },
    };
    for (shdrs, 0..) |shdr, idx| {
        shdr.write(buffer[shoff + idx * shdr_size ..][0..shdr_size]) catch unreachable;
    }

    return buffer;
}

fn buildDebugLineSection(
    allocator: Allocator,
    code_addr: usize,
    entries: []const LineEntry,
) Allocator.Error!DebugLineSection {
    var dirs = std.ArrayListUnmanaged([]const u8).empty;
    defer dirs.deinit(allocator);
    var files = std.ArrayListUnmanaged(FileEntry).empty;
    defer files.deinit(allocator);

    var dir_index = std.StringHashMapUnmanaged(u32){};
    defer dir_index.deinit(allocator);
    var file_index = std.StringHashMapUnmanaged(u32){};
    defer file_index.deinit(allocator);

    for (entries) |entry| {
        const full_path = entry.info.file orelse "<unknown>";
        if (file_index.contains(full_path)) continue;

        const dir = std.fs.path.dirname(full_path) orelse "";
        const base = std.fs.path.basename(full_path);

        var dir_idx: u32 = 0;
        if (dir.len != 0) {
            if (dir_index.get(dir)) |idx| {
                dir_idx = idx;
            } else {
                try dirs.append(allocator, dir);
                dir_idx = @intCast(dirs.items.len);
                try dir_index.put(allocator, dir, dir_idx);
            }
        }

        try files.append(allocator, .{ .name = base, .dir_index = dir_idx });
        try file_index.put(allocator, full_path, @intCast(files.items.len));
    }

    if (files.items.len == 0) {
        try files.append(allocator, .{ .name = "<unknown>", .dir_index = 0 });
        try file_index.put(allocator, "<unknown>", 1);
    }

    const primary_file = files.items[0];
    const primary_name = primary_file.name;
    const primary_dir = if (primary_file.dir_index > 0) dirs.items[primary_file.dir_index - 1] else ".";

    var out = std.ArrayListUnmanaged(u8).empty;
    errdefer out.deinit(allocator);

    const unit_length_offset = out.items.len;
    try appendInt(&out, allocator, u32, 0);
    try appendInt(&out, allocator, u16, dwarf.version);
    const header_length_offset = out.items.len;
    try appendInt(&out, allocator, u32, 0);

    const header_start = out.items.len;
    try appendInt(&out, allocator, u8, 1);
    try appendInt(&out, allocator, u8, 1);
    try appendInt(&out, allocator, u8, 1);
    try appendInt(&out, allocator, u8, @bitCast(@as(i8, -5)));
    try appendInt(&out, allocator, u8, 14);
    try appendInt(&out, allocator, u8, 13);
    const std_op_lengths = [_]u8{ 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1 };
    try out.appendSlice(allocator, &std_op_lengths);

    for (dirs.items) |dir| try appendString(&out, allocator, dir);
    try out.append(allocator, 0);

    for (files.items) |file| {
        try appendString(&out, allocator, file.name);
        try appendUleb128(&out, allocator, file.dir_index);
        try appendUleb128(&out, allocator, 0);
        try appendUleb128(&out, allocator, 0);
    }
    try out.append(allocator, 0);

    const header_length: u32 = @intCast(out.items.len - header_start);
    std.mem.writeInt(u32, out.items[header_length_offset..][0..4], header_length, .little);

    var current_line: i64 = 1;
    var current_file: u32 = 1;
    var current_column: u32 = 0;

    for (entries) |entry| {
        const info = entry.info;
        const full_path = info.file orelse "<unknown>";
        const file_idx = file_index.get(full_path) orelse 1;
        if (file_idx != current_file) {
            try out.append(allocator, dwarf.LNS_set_file);
            try appendUleb128(&out, allocator, file_idx);
            current_file = file_idx;
        }

        if (info.column != current_column) {
            try out.append(allocator, dwarf.LNS_set_column);
            try appendUleb128(&out, allocator, info.column);
            current_column = info.column;
        }

        const addr = code_addr + entry.offset;
        try appendExtendedOpcode(&out, allocator, dwarf.LNE_set_address, dwarf.addr_size, addr);

        const next_line: i64 = if (info.line == 0) 1 else @intCast(info.line);
        const line_delta = next_line - current_line;
        if (line_delta != 0) {
            try out.append(allocator, dwarf.LNS_advance_line);
            try appendSleb128(&out, allocator, line_delta);
            current_line = next_line;
        }

        try out.append(allocator, dwarf.LNS_copy);
    }

    try appendExtendedOpcode(&out, allocator, dwarf.LNE_end_sequence, dwarf.addr_size, 0);

    const unit_length: u32 = @intCast(out.items.len - unit_length_offset - 4);
    std.mem.writeInt(u32, out.items[unit_length_offset..][0..4], unit_length, .little);

    return .{
        .bytes = try out.toOwnedSlice(allocator),
        .primary_name = primary_name,
        .primary_dir = primary_dir,
        .primary_file_index = if (files.items.len > 0) 1 else 0,
        .primary_line = if (entries.len > 0) @max(@as(u32, 1), entries[0].info.line) else 1,
    };
}

fn buildDebugAbbrev(allocator: Allocator) Allocator.Error![]u8 {
    var out = std.ArrayListUnmanaged(u8).empty;
    errdefer out.deinit(allocator);

    try appendUleb128(&out, allocator, 1);
    try appendUleb128(&out, allocator, dwarf.TAG_compile_unit);
    try out.append(allocator, dwarf.CHILDREN_yes);
    try appendUleb128(&out, allocator, dwarf.AT_name);
    try appendUleb128(&out, allocator, dwarf.FORM_string);
    try appendUleb128(&out, allocator, dwarf.AT_comp_dir);
    try appendUleb128(&out, allocator, dwarf.FORM_string);
    try appendUleb128(&out, allocator, dwarf.AT_low_pc);
    try appendUleb128(&out, allocator, dwarf.FORM_addr);
    try appendUleb128(&out, allocator, dwarf.AT_high_pc);
    try appendUleb128(&out, allocator, dwarf.FORM_addr);
    try appendUleb128(&out, allocator, dwarf.AT_stmt_list);
    try appendUleb128(&out, allocator, dwarf.FORM_sec_offset);
    try appendUleb128(&out, allocator, 0);
    try appendUleb128(&out, allocator, 0);

    try appendUleb128(&out, allocator, 2);
    try appendUleb128(&out, allocator, dwarf.TAG_subprogram);
    try out.append(allocator, dwarf.CHILDREN_no);
    try appendUleb128(&out, allocator, dwarf.AT_name);
    try appendUleb128(&out, allocator, dwarf.FORM_string);
    try appendUleb128(&out, allocator, dwarf.AT_low_pc);
    try appendUleb128(&out, allocator, dwarf.FORM_addr);
    try appendUleb128(&out, allocator, dwarf.AT_high_pc);
    try appendUleb128(&out, allocator, dwarf.FORM_addr);
    try appendUleb128(&out, allocator, dwarf.AT_decl_file);
    try appendUleb128(&out, allocator, dwarf.FORM_data1);
    try appendUleb128(&out, allocator, dwarf.AT_decl_line);
    try appendUleb128(&out, allocator, dwarf.FORM_data4);
    try appendUleb128(&out, allocator, 0);
    try appendUleb128(&out, allocator, 0);

    try appendUleb128(&out, allocator, 0);

    return out.toOwnedSlice(allocator);
}

fn buildDebugInfo(
    allocator: Allocator,
    code_addr: usize,
    code_size: usize,
    line_section: *const DebugLineSection,
    func_name: []const u8,
) Allocator.Error![]u8 {
    var out = std.ArrayListUnmanaged(u8).empty;
    errdefer out.deinit(allocator);

    const unit_length_offset = out.items.len;
    try appendInt(&out, allocator, u32, 0);
    try appendInt(&out, allocator, u16, dwarf.version);
    try appendInt(&out, allocator, u32, 0);
    try appendInt(&out, allocator, u8, dwarf.addr_size);

    try appendUleb128(&out, allocator, 1);
    const cu_name = if (line_section.primary_name.len == 0) func_name else line_section.primary_name;
    try appendString(&out, allocator, cu_name);
    try appendString(&out, allocator, line_section.primary_dir);
    try appendAddress(&out, allocator, code_addr);
    try appendAddress(&out, allocator, code_addr + code_size);
    try appendInt(&out, allocator, u32, 0);

    try appendUleb128(&out, allocator, 2);
    try appendString(&out, allocator, func_name);
    try appendAddress(&out, allocator, code_addr);
    try appendAddress(&out, allocator, code_addr + code_size);
    const decl_file: u8 = if (line_section.primary_file_index <= std.math.maxInt(u8))
        @intCast(line_section.primary_file_index)
    else
        0;
    try appendInt(&out, allocator, u8, decl_file);
    try appendInt(&out, allocator, u32, line_section.primary_line);

    try out.append(allocator, 0);

    const unit_length: u32 = @intCast(out.items.len - unit_length_offset - 4);
    std.mem.writeInt(u32, out.items[unit_length_offset..][0..4], unit_length, .little);

    return out.toOwnedSlice(allocator);
}

pub fn elfMachineForArch(arch: std.Target.Cpu.Arch) ?std.elf.EM {
    return switch (arch) {
        .x86_64 => std.elf.EM.X86_64,
        .aarch64 => std.elf.EM.AARCH64,
        else => null,
    };
}

fn appendInt(list: *std.ArrayListUnmanaged(u8), allocator: Allocator, comptime T: type, value: T) Allocator.Error!void {
    var buf: [@sizeOf(T)]u8 = undefined;
    std.mem.writeInt(T, &buf, value, .little);
    try list.appendSlice(allocator, &buf);
}

fn appendString(list: *std.ArrayListUnmanaged(u8), allocator: Allocator, value: []const u8) Allocator.Error!void {
    try list.appendSlice(allocator, value);
    try list.append(allocator, 0);
}

fn appendAddress(list: *std.ArrayListUnmanaged(u8), allocator: Allocator, value: usize) Allocator.Error!void {
    var buf: [dwarf.addr_size]u8 = undefined;
    std.mem.writeInt(u64, &buf, @intCast(value), .little);
    try list.appendSlice(allocator, &buf);
}

fn appendUleb128(list: *std.ArrayListUnmanaged(u8), allocator: Allocator, value: u64) Allocator.Error!void {
    var val = value;
    while (true) {
        var byte: u8 = @intCast(val & 0x7f);
        val >>= 7;
        if (val != 0) byte |= 0x80;
        try list.append(allocator, byte);
        if (val == 0) break;
    }
}

fn appendSleb128(list: *std.ArrayListUnmanaged(u8), allocator: Allocator, value: i64) Allocator.Error!void {
    var val = value;
    while (true) {
        var byte: u8 = @intCast(val & 0x7f);
        const sign_bit = (byte & 0x40) != 0;
        val >>= 7;
        const done = (val == 0 and !sign_bit) or (val == -1 and sign_bit);
        if (!done) byte |= 0x80;
        try list.append(allocator, byte);
        if (done) break;
    }
}

fn appendExtendedOpcode(
    list: *std.ArrayListUnmanaged(u8),
    allocator: Allocator,
    opcode: u8,
    addr_size: u8,
    addr: usize,
) Allocator.Error!void {
    try list.append(allocator, 0);
    const payload_len: u64 = if (opcode == dwarf.LNE_set_address) 1 + addr_size else 1;
    try appendUleb128(list, allocator, payload_len);
    try list.append(allocator, opcode);
    if (opcode == dwarf.LNE_set_address) {
        var buf: [dwarf.addr_size]u8 = undefined;
        std.mem.writeInt(u64, &buf, @intCast(addr), .little);
        try list.appendSlice(allocator, &buf);
    }
}

fn alignForward(value: usize, alignment: usize) usize {
    const mask = alignment - 1;
    return (value + mask) & ~mask;
}

pub const RelocatableLine = struct {
    offset: u32,
    file: u32 = 0,
    line: u32,
    column: u32,
    frame: u32 = 0,
};

pub const RelocatableFrame = struct {
    name: []const u8,
    call_file: []const u8,
    call_line: u32,
    call_column: u32,
    parent: u32 = 0,
};

pub const RelocatableUnit = struct {
    name: []const u8 = "",
    dir: []const u8 = "",
};

pub const RelocatableFunction = struct {
    name: []const u8,
    debug_name: []const u8 = "",
    unit: RelocatableUnit = .{},
    text_offset: u64,
    size: u32,
    unwind: []const u8 = &.{},
    files: []const []const u8 = &.{},
    lines: []const RelocatableLine = &.{},
    frames: []const RelocatableFrame = &.{},

    pub fn lineFile(self: RelocatableFunction, row: RelocatableLine) []const u8 {
        return if (row.file < self.files.len) self.files[row.file] else "";
    }
};

pub const RelocatableEhFrame = struct {
    bytes: []u8,
    relocations: []elf.ExtraRelocation,
    section_type: u32,

    pub fn deinit(self: *RelocatableEhFrame, allocator: Allocator) void {
        allocator.free(self.bytes);
        allocator.free(self.relocations);
        self.* = undefined;
    }
};

pub const RelocatableDwarf = struct {
    info: []u8,
    info_relocs: []elf.ExtraRelocation,
    abbrev: []u8,
    str: []u8,
    line: []u8,
    line_relocs: []elf.ExtraRelocation,
    ranges: []u8,
    ranges_relocs: []elf.ExtraRelocation,

    pub fn deinit(self: *RelocatableDwarf, allocator: Allocator) void {
        allocator.free(self.info);
        allocator.free(self.info_relocs);
        allocator.free(self.abbrev);
        allocator.free(self.str);
        allocator.free(self.line);
        allocator.free(self.line_relocs);
        allocator.free(self.ranges);
        allocator.free(self.ranges_relocs);
        self.* = undefined;
    }
};

pub fn buildRelocatableEhFrame(
    allocator: Allocator,
    arch: fixup.Architecture,
    functions: []const RelocatableFunction,
) Allocator.Error!RelocatableEhFrame {
    return buildRelocatableEhFrameWith(allocator, arch, functions, false);
}

pub fn buildRelocatableEhFrameWith(
    allocator: Allocator,
    arch: fixup.Architecture,
    functions: []const RelocatableFunction,
    per_function_sections: bool,
) Allocator.Error!RelocatableEhFrame {
    var out = std.ArrayListUnmanaged(u8).empty;
    errdefer out.deinit(allocator);
    var relocs = std.ArrayListUnmanaged(elf.ExtraRelocation).empty;
    errdefer relocs.deinit(allocator);

    const code_align: u64 = switch (arch) {
        .x86_64 => 1,
        .aarch64 => 4,
        .riscv64 => 2,
    };
    const ret_reg: u64 = switch (arch) {
        .x86_64 => 16,
        .aarch64 => 30,
        .riscv64 => 1,
    };

    try appendInt(&out, allocator, u32, 0);
    try appendInt(&out, allocator, u32, 0);
    try appendInt(&out, allocator, u8, 1);
    try appendString(&out, allocator, "zR");
    try appendUleb128(&out, allocator, code_align);
    try appendSleb128(&out, allocator, -8);
    try appendUleb128(&out, allocator, ret_reg);
    try appendUleb128(&out, allocator, 1);
    try out.append(allocator, 0x1b);
    switch (arch) {
        .x86_64 => {
            try out.append(allocator, 0x0c);
            try appendUleb128(&out, allocator, 7);
            try appendUleb128(&out, allocator, 8);
            try out.append(allocator, 0x80 | 16);
            try appendUleb128(&out, allocator, 1);
        },
        .aarch64 => {
            try out.append(allocator, 0x0c);
            try appendUleb128(&out, allocator, 31);
            try appendUleb128(&out, allocator, 0);
        },
        .riscv64 => {
            try out.append(allocator, 0x0c);
            try appendUleb128(&out, allocator, 2);
            try appendUleb128(&out, allocator, 0);
        },
    }
    while (out.items.len % 8 != 0) try out.append(allocator, 0);
    std.mem.writeInt(u32, out.items[0..4], @intCast(out.items.len - 4), .little);

    for (functions) |f| {
        if (f.size == 0) continue;
        const fde_start = out.items.len;
        try appendInt(&out, allocator, u32, 0);
        try appendInt(&out, allocator, u32, @intCast(fde_start + 4));
        const pc_begin_off = out.items.len;
        try appendInt(&out, allocator, i32, 0);
        try relocs.append(allocator, .{
            .offset = pc_begin_off,
            .target = if (per_function_sections) .{ .symbol = f.name } else .text_section,
            .kind = .pc32,
            .addend = if (per_function_sections) 0 else @intCast(f.text_offset),
        });
        try appendInt(&out, allocator, u32, f.size);
        try out.append(allocator, 0);
        if (f.unwind.len != 0) try out.appendSlice(allocator, f.unwind);
        while (out.items.len % 8 != 0) try out.append(allocator, 0);
        std.mem.writeInt(u32, out.items[fde_start..][0..4], @intCast(out.items.len - fde_start - 4), .little);
    }

    return .{
        .bytes = try out.toOwnedSlice(allocator),
        .relocations = try relocs.toOwnedSlice(allocator),
        .section_type = if (arch == .x86_64) std.elf.SHT_X86_64_UNWIND else std.elf.SHT_PROGBITS,
    };
}

const DebugStrBuilder = struct {
    data: std.ArrayListUnmanaged(u8) = .empty,
    index: std.StringHashMapUnmanaged(u32) = .empty,

    fn init(allocator: Allocator) Allocator.Error!DebugStrBuilder {
        var b: DebugStrBuilder = .{};
        try b.data.append(allocator, 0);
        return b;
    }

    fn deinit(self: *DebugStrBuilder, allocator: Allocator) void {
        self.data.deinit(allocator);
        self.index.deinit(allocator);
    }

    fn intern(self: *DebugStrBuilder, allocator: Allocator, s: []const u8) Allocator.Error!u32 {
        if (s.len == 0) return 0;
        if (self.index.get(s)) |off| return off;
        const off: u32 = @intCast(self.data.items.len);
        try self.data.appendSlice(allocator, s);
        try self.data.append(allocator, 0);
        try self.index.put(allocator, s, off);
        return off;
    }
};

const LineFiles = struct {
    dirs: std.ArrayListUnmanaged([]const u8) = .empty,
    files: std.ArrayListUnmanaged(FileEntry) = .empty,
    dir_index: std.StringHashMapUnmanaged(u32) = .empty,
    file_index: std.StringHashMapUnmanaged(u32) = .empty,
    last_add: []const u8 = "",

    fn deinit(self: *LineFiles, allocator: Allocator) void {
        self.dirs.deinit(allocator);
        self.files.deinit(allocator);
        self.dir_index.deinit(allocator);
        self.file_index.deinit(allocator);
    }

    fn add(self: *LineFiles, allocator: Allocator, comp_dir: []const u8, path: []const u8) Allocator.Error!void {
        if (path.len != 0 and path.ptr == self.last_add.ptr and path.len == self.last_add.len) return;
        const full_path = if (path.len != 0) path else "<unknown>";
        if (self.file_index.contains(full_path)) {
            if (path.len != 0) self.last_add = path;
            return;
        }
        const dir = if (path.len != 0) (std.fs.path.dirname(full_path) orelse ".") else "";
        var dir_idx: u32 = 0;
        if (dir.len != 0 and !std.mem.eql(u8, dir, comp_dir)) {
            if (self.dir_index.get(dir)) |idx| {
                dir_idx = idx;
            } else {
                try self.dirs.append(allocator, dir);
                dir_idx = @intCast(self.dirs.items.len);
                try self.dir_index.put(allocator, dir, dir_idx);
            }
        }
        try self.files.append(allocator, .{ .name = std.fs.path.basename(full_path), .dir_index = dir_idx });
        try self.file_index.put(allocator, full_path, @intCast(self.files.items.len));
        if (path.len != 0) self.last_add = path;
    }

    fn get(self: *const LineFiles, path: []const u8) u32 {
        return self.file_index.get(if (path.len != 0) path else "<unknown>") orelse 1;
    }
};

const UnitContext = struct {
    pub fn hash(_: UnitContext, unit: RelocatableUnit) u64 {
        var h = std.hash.Wyhash.init(0);
        h.update(unit.name);
        h.update(&.{0});
        h.update(unit.dir);
        return h.final();
    }

    pub fn eql(_: UnitContext, a: RelocatableUnit, b: RelocatableUnit) bool {
        return std.mem.eql(u8, a.name, b.name) and std.mem.eql(u8, a.dir, b.dir);
    }
};

pub const RelocatableDwarfOptions = struct {
    section_relocs: bool = false,
    bucket_quantum: u32 = 0,
    abbrev_section: usize = 0,
    str_section: usize = 0,
    line_section: usize = 0,
    ranges_section: usize = 0,
};

const relocatable_abbrev = struct {
    const compile_unit: u8 = 1;
    const abstract_subprogram: u8 = 2;
    const inlined_subroutine: u8 = 3;
    const inlined_leaf: u8 = 4;
    const pad_block: u8 = 5;
    const pad_byte: u8 = 6;

    fn subprogram(linkage: bool, decl: bool, leaf: bool) u8 {
        return 8 + @as(u8, @intFromBool(linkage)) * 4 + @as(u8, @intFromBool(decl)) * 2 + @intFromBool(leaf);
    }
};

fn appendAbbrev(out: *std.ArrayListUnmanaged(u8), allocator: Allocator, code: u64, tag: u64, children: u8, attrs: []const [2]u64) Allocator.Error!void {
    try appendUleb128(out, allocator, code);
    try appendUleb128(out, allocator, tag);
    try out.append(allocator, children);
    for (attrs) |attr| {
        try appendUleb128(out, allocator, attr[0]);
        try appendUleb128(out, allocator, attr[1]);
    }
    try appendUleb128(out, allocator, 0);
    try appendUleb128(out, allocator, 0);
}

fn relocatableAbbrevs(allocator: Allocator, include_padding: bool) Allocator.Error!std.ArrayListUnmanaged(u8) {
    var out = std.ArrayListUnmanaged(u8).empty;
    errdefer out.deinit(allocator);
    try appendAbbrev(&out, allocator, relocatable_abbrev.compile_unit, dwarf.TAG_compile_unit, dwarf.CHILDREN_yes, &.{
        .{ dwarf.AT_name, dwarf.FORM_strp },
        .{ dwarf.AT_comp_dir, dwarf.FORM_strp },
        .{ dwarf.AT_low_pc, dwarf.FORM_addr },
        .{ dwarf.AT_ranges, dwarf.FORM_sec_offset },
        .{ dwarf.AT_stmt_list, dwarf.FORM_sec_offset },
    });
    try appendAbbrev(&out, allocator, relocatable_abbrev.abstract_subprogram, dwarf.TAG_subprogram, dwarf.CHILDREN_no, &.{
        .{ dwarf.AT_name, dwarf.FORM_strp },
        .{ dwarf.AT_inline, dwarf.FORM_data1 },
    });
    const inlined_attrs = [_][2]u64{
        .{ dwarf.AT_abstract_origin, dwarf.FORM_ref4 },
        .{ dwarf.AT_low_pc, dwarf.FORM_addr },
        .{ dwarf.AT_high_pc, dwarf.FORM_data4 },
        .{ dwarf.AT_call_file, dwarf.FORM_data4 },
        .{ dwarf.AT_call_line, dwarf.FORM_data4 },
        .{ dwarf.AT_call_column, dwarf.FORM_data4 },
    };
    try appendAbbrev(&out, allocator, relocatable_abbrev.inlined_subroutine, dwarf.TAG_inlined_subroutine, dwarf.CHILDREN_yes, &inlined_attrs);
    try appendAbbrev(&out, allocator, relocatable_abbrev.inlined_leaf, dwarf.TAG_inlined_subroutine, dwarf.CHILDREN_no, &inlined_attrs);
    if (include_padding) {
        try appendAbbrev(&out, allocator, relocatable_abbrev.pad_block, dwarf.TAG_unspecified_type, dwarf.CHILDREN_no, &.{
            .{ dwarf.AT_const_value, dwarf.FORM_block4 },
        });
        try appendAbbrev(&out, allocator, relocatable_abbrev.pad_byte, dwarf.TAG_unspecified_type, dwarf.CHILDREN_no, &.{});
    }
    for ([_]bool{ false, true }) |linkage| for ([_]bool{ false, true }) |decl| for ([_]bool{ false, true }) |leaf| {
        var attrs: [6][2]u64 = undefined;
        var len: usize = 0;
        attrs[len] = .{ dwarf.AT_name, dwarf.FORM_strp };
        len += 1;
        if (linkage) {
            attrs[len] = .{ dwarf.AT_linkage_name, dwarf.FORM_strp };
            len += 1;
        }
        attrs[len] = .{ dwarf.AT_low_pc, dwarf.FORM_addr };
        attrs[len + 1] = .{ dwarf.AT_high_pc, dwarf.FORM_data4 };
        len += 2;
        if (decl) {
            attrs[len] = .{ dwarf.AT_decl_file, dwarf.FORM_data4 };
            attrs[len + 1] = .{ dwarf.AT_decl_line, dwarf.FORM_data4 };
            len += 2;
        }
        try appendAbbrev(&out, allocator, relocatable_abbrev.subprogram(linkage, decl, leaf), dwarf.TAG_subprogram, if (leaf) dwarf.CHILDREN_no else dwarf.CHILDREN_yes, attrs[0..len]);
    };
    try appendUleb128(&out, allocator, 0);
    return out;
}

const LineProgramSpan = struct {
    unit_len_off: usize,
    hdr_len_off: usize,
    dirs_end_off: usize,
    reloc_start: usize,
    has_end_seq: bool,
};

fn appendLineProgram(
    out: *std.ArrayListUnmanaged(u8),
    relocs: *std.ArrayListUnmanaged(elf.ExtraRelocation),
    allocator: Allocator,
    files: *const LineFiles,
    functions: []const RelocatableFunction,
    members: []const u32,
) Allocator.Error!LineProgramSpan {
    const unit_len_off = out.items.len;
    try appendInt(out, allocator, u32, 0);
    try appendInt(out, allocator, u16, dwarf.version);
    const hdr_len_off = out.items.len;
    try appendInt(out, allocator, u32, 0);
    const hdr_start = out.items.len;
    try appendInt(out, allocator, u8, 1);
    try appendInt(out, allocator, u8, 1);
    try appendInt(out, allocator, u8, 1);
    try appendInt(out, allocator, u8, @bitCast(@as(i8, -5)));
    try appendInt(out, allocator, u8, 14);
    try appendInt(out, allocator, u8, 13);
    const std_op_lengths = [_]u8{ 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1 };
    try out.appendSlice(allocator, &std_op_lengths);
    for (files.dirs.items) |dir| try appendString(out, allocator, dir);
    const dirs_end_off = out.items.len;
    try out.append(allocator, 0);
    for (files.files.items) |file| {
        try appendString(out, allocator, file.name);
        try appendUleb128(out, allocator, file.dir_index);
        try appendUleb128(out, allocator, 0);
        try appendUleb128(out, allocator, 0);
    }
    try out.append(allocator, 0);
    std.mem.writeInt(u32, out.items[hdr_len_off..][0..4], @intCast(out.items.len - hdr_start), .little);

    const reloc_start = relocs.items.len;
    var has_end_seq = false;
    for (members) |member| {
        const f = functions[member];
        if (f.size == 0 or f.lines.len == 0) continue;
        try out.append(allocator, 0);
        try appendUleb128(out, allocator, 1 + dwarf.addr_size);
        try out.append(allocator, dwarf.LNE_set_address);
        try relocs.append(allocator, .{ .offset = out.items.len, .target = .{ .symbol = f.name }, .kind = .abs64, .addend = 0 });
        try appendInt(out, allocator, u64, 0);
        var cur_off: u32 = 0;
        var cur_file: u32 = 1;
        var cur_line: i64 = 1;
        var cur_col: u32 = 0;
        var last_file: u32 = std.math.maxInt(u32);
        var last_fidx: u32 = 0;
        for (f.lines) |row| {
            if (row.offset < cur_off) continue;
            if (row.offset > cur_off) {
                try out.append(allocator, dwarf.LNS_advance_pc);
                try appendUleb128(out, allocator, row.offset - cur_off);
                cur_off = row.offset;
            }
            const fidx: u32 = if (last_fidx != 0 and row.file == last_file)
                last_fidx
            else blk: {
                const idx = files.get(f.lineFile(row));
                last_file = row.file;
                last_fidx = idx;
                break :blk idx;
            };
            if (fidx != cur_file) {
                try out.append(allocator, dwarf.LNS_set_file);
                try appendUleb128(out, allocator, fidx);
                cur_file = fidx;
            }
            if (row.column != cur_col) {
                try out.append(allocator, dwarf.LNS_set_column);
                try appendUleb128(out, allocator, row.column);
                cur_col = row.column;
            }
            const next_line: i64 = if (row.line == 0) 1 else @intCast(row.line);
            if (next_line != cur_line) {
                try out.append(allocator, dwarf.LNS_advance_line);
                try appendSleb128(out, allocator, next_line - cur_line);
                cur_line = next_line;
            }
            try out.append(allocator, dwarf.LNS_copy);
        }
        if (f.size > cur_off) {
            try out.append(allocator, dwarf.LNS_advance_pc);
            try appendUleb128(out, allocator, f.size - cur_off);
        }
        try appendExtendedOpcode(out, allocator, dwarf.LNE_end_sequence, dwarf.addr_size, 0);
        has_end_seq = true;
    }
    std.mem.writeInt(u32, out.items[unit_len_off..][0..4], @intCast(out.items.len - unit_len_off - 4), .little);
    return .{
        .unit_len_off = unit_len_off,
        .hdr_len_off = hdr_len_off,
        .dirs_end_off = dirs_end_off,
        .reloc_start = reloc_start,
        .has_end_seq = has_end_seq,
    };
}

const InlineWriter = struct {
    allocator: Allocator,
    info: *std.ArrayListUnmanaged(u8),
    relocs: *std.ArrayListUnmanaged(elf.ExtraRelocation),
    files: *const LineFiles,
    abstract: *const std.StringHashMapUnmanaged(u32),
    open: std.ArrayListUnmanaged(Open) = .empty,
    chain: std.ArrayListUnmanaged(u32) = .empty,

    const Open = struct { frame: u32, start: u32, code_at: usize, high_pc_at: usize, attrs_end: usize };

    fn deinit(self: *InlineWriter) void {
        self.open.deinit(self.allocator);
        self.chain.deinit(self.allocator);
    }

    fn function(self: *InlineWriter, f: RelocatableFunction) Allocator.Error!void {
        self.open.clearRetainingCapacity();
        var floor: u32 = 0;
        for (f.lines, 0..) |row, i| {
            if (row.offset < floor) continue;
            if (i + 1 < f.lines.len and f.lines[i + 1].offset == row.offset) continue;
            floor = row.offset;
            self.chain.clearRetainingCapacity();
            var frame = row.frame;
            while (frame != 0 and frame <= f.frames.len and self.chain.items.len < f.frames.len) : (frame = f.frames[frame - 1].parent) {
                try self.chain.append(self.allocator, frame);
            }
            std.mem.reverse(u32, self.chain.items);
            var keep: usize = 0;
            while (keep < self.open.items.len and keep < self.chain.items.len and self.open.items[keep].frame == self.chain.items[keep]) keep += 1;
            while (self.open.items.len > keep) try self.close(self.open.pop().?, row.offset);
            for (self.chain.items[keep..]) |entered| try self.enter(f, entered, row.offset);
        }
        while (self.open.pop()) |open| try self.close(open, f.size);
    }

    fn enter(self: *InlineWriter, f: RelocatableFunction, frame: u32, start: u32) Allocator.Error!void {
        const site = f.frames[frame - 1];
        const code_at = self.info.items.len;
        try self.info.append(self.allocator, relocatable_abbrev.inlined_subroutine);
        try appendInt(self.info, self.allocator, u32, self.abstract.get(site.name).?);
        try self.relocs.append(self.allocator, .{ .offset = self.info.items.len, .target = .{ .symbol = f.name }, .kind = .abs64, .addend = start });
        try appendInt(self.info, self.allocator, u64, 0);
        const high_pc_at = self.info.items.len;
        try appendInt(self.info, self.allocator, u32, 0);
        try appendInt(self.info, self.allocator, u32, self.files.get(site.call_file));
        try appendInt(self.info, self.allocator, u32, site.call_line);
        try appendInt(self.info, self.allocator, u32, site.call_column);
        try self.open.append(self.allocator, .{ .frame = frame, .start = start, .code_at = code_at, .high_pc_at = high_pc_at, .attrs_end = self.info.items.len });
    }

    fn close(self: *InlineWriter, open: Open, end: u32) Allocator.Error!void {
        std.mem.writeInt(u32, self.info.items[open.high_pc_at..][0..4], end -| open.start, .little);
        if (self.info.items.len == open.attrs_end) {
            self.info.items[open.code_at] = relocatable_abbrev.inlined_leaf;
        } else {
            try self.info.append(self.allocator, 0);
        }
    }
};

pub fn dwarfBucketSize(len: usize, quantum: u32) usize {
    if (len == 0 or quantum == 0) return len;
    const floor = @max(len, @as(usize, quantum));
    const cap: usize = 8192;
    if (floor <= cap / 2) return std.math.ceilPowerOfTwo(usize, floor) catch floor;
    return std.mem.alignForward(usize, floor, cap);
}

fn appendSectionOffset32(
    out: *std.ArrayListUnmanaged(u8),
    relocs: *std.ArrayListUnmanaged(elf.ExtraRelocation),
    allocator: Allocator,
    section: usize,
    offset: u32,
    section_relocs: bool,
) Allocator.Error!void {
    if (section_relocs) {
        try relocs.append(allocator, .{
            .offset = out.items.len,
            .target = .{ .extra_section = section },
            .kind = .abs32,
            .addend = @intCast(offset),
        });
        try appendInt(out, allocator, u32, 0);
    } else {
        try appendInt(out, allocator, u32, offset);
    }
}

pub fn buildRelocatableDwarf(
    allocator: Allocator,
    functions: []const RelocatableFunction,
) Allocator.Error!RelocatableDwarf {
    return buildRelocatableDwarfWith(allocator, functions, .{});
}

pub fn buildRelocatableDwarfWith(
    allocator: Allocator,
    functions: []const RelocatableFunction,
    options: RelocatableDwarfOptions,
) Allocator.Error!RelocatableDwarf {
    var unit_ids = std.HashMapUnmanaged(RelocatableUnit, u32, UnitContext, std.hash_map.default_max_load_percentage).empty;
    defer unit_ids.deinit(allocator);
    var units = std.ArrayListUnmanaged(RelocatableUnit).empty;
    defer units.deinit(allocator);
    const unit_of = try allocator.alloc(u32, functions.len);
    defer allocator.free(unit_of);
    for (functions, unit_of) |f, *u| {
        const found = try unit_ids.getOrPut(allocator, f.unit);
        if (!found.found_existing) {
            found.value_ptr.* = @intCast(units.items.len);
            try units.append(allocator, f.unit);
        }
        u.* = found.value_ptr.*;
    }
    const starts = try allocator.alloc(u32, units.items.len + 1);
    defer allocator.free(starts);
    @memset(starts, 0);
    for (unit_of) |u| starts[u + 1] += 1;
    for (1..starts.len) |k| starts[k] += starts[k - 1];
    const members = try allocator.alloc(u32, functions.len);
    defer allocator.free(members);
    const fill = try allocator.dupe(u32, starts[0..units.items.len]);
    defer allocator.free(fill);
    for (unit_of, 0..) |u, k| {
        members[fill[u]] = @intCast(k);
        fill[u] += 1;
    }

    var abbrev_out = try relocatableAbbrevs(allocator, options.bucket_quantum != 0);
    errdefer abbrev_out.deinit(allocator);
    var str_tab = try DebugStrBuilder.init(allocator);
    defer str_tab.deinit(allocator);
    var info_out = std.ArrayListUnmanaged(u8).empty;
    errdefer info_out.deinit(allocator);
    var info_relocs = std.ArrayListUnmanaged(elf.ExtraRelocation).empty;
    errdefer info_relocs.deinit(allocator);
    var line_out = std.ArrayListUnmanaged(u8).empty;
    errdefer line_out.deinit(allocator);
    var line_relocs = std.ArrayListUnmanaged(elf.ExtraRelocation).empty;
    errdefer line_relocs.deinit(allocator);
    var ranges_out = std.ArrayListUnmanaged(u8).empty;
    errdefer ranges_out.deinit(allocator);
    var ranges_relocs = std.ArrayListUnmanaged(elf.ExtraRelocation).empty;
    errdefer ranges_relocs.deinit(allocator);
    var abstract = std.StringHashMapUnmanaged(u32).empty;
    defer abstract.deinit(allocator);

    var last_unit_start: usize = 0;
    var last_line_span: ?LineProgramSpan = null;

    for (units.items, 0..) |unit, ui| {
        const unit_members = members[starts[ui]..starts[ui + 1]];
        var has_relative_file = false;
        if (unit.dir.len != 0 and std.fs.path.isAbsolute(unit.dir)) {
            outer: for (unit_members) |member| {
                const f = functions[member];
                var has_prev = false;
                var prev_file: u32 = 0;
                for (f.lines) |row| {
                    if (has_prev and row.file == prev_file) continue;
                    has_prev = true;
                    prev_file = row.file;
                    const path = f.lineFile(row);
                    if (path.len != 0 and !std.fs.path.isAbsolute(path)) {
                        has_relative_file = true;
                        break :outer;
                    }
                }
                for (f.frames) |frame| {
                    if (frame.call_file.len != 0 and !std.fs.path.isAbsolute(frame.call_file)) {
                        has_relative_file = true;
                        break :outer;
                    }
                }
            }
        }
        const comp_dir = if (unit.dir.len != 0 and !has_relative_file) unit.dir else ".";
        var files: LineFiles = .{};
        defer files.deinit(allocator);
        for (unit_members) |member| {
            const f = functions[member];
            var has_prev = false;
            var prev_file: u32 = 0;
            for (f.lines) |row| {
                if (has_prev and row.file == prev_file) continue;
                has_prev = true;
                prev_file = row.file;
                try files.add(allocator, comp_dir, f.lineFile(row));
            }
            for (f.frames) |frame| try files.add(allocator, comp_dir, frame.call_file);
        }
        if (files.files.items.len == 0) try files.add(allocator, comp_dir, "");

        const stmt_list: u32 = @intCast(line_out.items.len);
        last_line_span = try appendLineProgram(&line_out, &line_relocs, allocator, &files, functions, unit_members);

        const ranges_at: u32 = @intCast(ranges_out.items.len);
        for (unit_members) |member| {
            const f = functions[member];
            if (f.size == 0) continue;
            try ranges_relocs.append(allocator, .{ .offset = ranges_out.items.len, .target = .{ .symbol = f.name }, .kind = .abs64, .addend = 0 });
            try appendInt(&ranges_out, allocator, u64, 0);
            try ranges_relocs.append(allocator, .{ .offset = ranges_out.items.len, .target = .{ .symbol = f.name }, .kind = .abs64, .addend = f.size });
            try appendInt(&ranges_out, allocator, u64, 0);
        }
        try appendInt(&ranges_out, allocator, u64, 0);
        try appendInt(&ranges_out, allocator, u64, 0);

        const unit_start = info_out.items.len;
        last_unit_start = unit_start;
        try appendInt(&info_out, allocator, u32, 0);
        try appendInt(&info_out, allocator, u16, dwarf.version);
        try appendSectionOffset32(&info_out, &info_relocs, allocator, options.abbrev_section, 0, options.section_relocs);
        try appendInt(&info_out, allocator, u8, dwarf.addr_size);
        try info_out.append(allocator, relocatable_abbrev.compile_unit);
        const cu_name_off = try str_tab.intern(allocator, if (unit.name.len != 0) unit.name else files.files.items[0].name);
        try appendSectionOffset32(&info_out, &info_relocs, allocator, options.str_section, cu_name_off, options.section_relocs);
        const comp_dir_off = try str_tab.intern(allocator, comp_dir);
        try appendSectionOffset32(&info_out, &info_relocs, allocator, options.str_section, comp_dir_off, options.section_relocs);
        try appendInt(&info_out, allocator, u64, 0);
        try appendSectionOffset32(&info_out, &info_relocs, allocator, options.ranges_section, ranges_at, options.section_relocs);
        try appendSectionOffset32(&info_out, &info_relocs, allocator, options.line_section, stmt_list, options.section_relocs);

        abstract.clearRetainingCapacity();
        for (unit_members) |member| {
            for (functions[member].frames) |frame| {
                const found = try abstract.getOrPut(allocator, frame.name);
                if (found.found_existing) continue;
                found.value_ptr.* = @intCast(info_out.items.len - unit_start);
                try info_out.append(allocator, relocatable_abbrev.abstract_subprogram);
                const fname_off = try str_tab.intern(allocator, frame.name);
                try appendSectionOffset32(&info_out, &info_relocs, allocator, options.str_section, fname_off, options.section_relocs);
                try appendInt(&info_out, allocator, u8, dwarf.INL_inlined);
            }
        }

        var inlined: InlineWriter = .{ .allocator = allocator, .info = &info_out, .relocs = &info_relocs, .files = &files, .abstract = &abstract };
        defer inlined.deinit();
        for (unit_members) |member| {
            const f = functions[member];
            if (f.size == 0) continue;
            const linkage = f.debug_name.len != 0 and !std.mem.eql(u8, f.debug_name, f.name);
            const decl: ?RelocatableLine = for (f.lines) |row| {
                if (row.frame == 0) break row;
            } else if (f.lines.len != 0) f.lines[0] else null;
            const code_at = info_out.items.len;
            try info_out.append(allocator, relocatable_abbrev.subprogram(linkage, decl != null, false));
            const sub_name_off = try str_tab.intern(allocator, if (linkage) f.debug_name else f.name);
            try appendSectionOffset32(&info_out, &info_relocs, allocator, options.str_section, sub_name_off, options.section_relocs);
            if (linkage) {
                const link_name_off = try str_tab.intern(allocator, f.name);
                try appendSectionOffset32(&info_out, &info_relocs, allocator, options.str_section, link_name_off, options.section_relocs);
            }
            try info_relocs.append(allocator, .{ .offset = info_out.items.len, .target = .{ .symbol = f.name }, .kind = .abs64, .addend = 0 });
            try appendInt(&info_out, allocator, u64, 0);
            try appendInt(&info_out, allocator, u32, f.size);
            if (decl) |row| {
                try appendInt(&info_out, allocator, u32, files.get(f.lineFile(row)));
                try appendInt(&info_out, allocator, u32, @max(@as(u32, 1), row.line));
            }
            const attrs_end = info_out.items.len;
            try inlined.function(f);
            if (info_out.items.len == attrs_end) {
                info_out.items[code_at] = relocatable_abbrev.subprogram(linkage, decl != null, true);
            } else {
                try info_out.append(allocator, 0);
            }
        }
        try info_out.append(allocator, 0);
        std.mem.writeInt(u32, info_out.items[unit_start..][0..4], @intCast(info_out.items.len - unit_start - 4), .little);
    }

    if (options.bucket_quantum != 0 and units.items.len != 0) {
        const info_target = dwarfBucketSize(info_out.items.len, options.bucket_quantum);
        if (info_target > info_out.items.len) {
            const pad = info_target - info_out.items.len;
            std.debug.assert(info_out.items.len > last_unit_start and info_out.items[info_out.items.len - 1] == 0);
            info_out.items.len -= 1;
            if (pad >= 5) {
                try info_out.append(allocator, relocatable_abbrev.pad_block);
                try appendInt(&info_out, allocator, u32, @intCast(pad - 5));
                try info_out.appendNTimes(allocator, 0, pad - 5);
            } else {
                try info_out.appendNTimes(allocator, relocatable_abbrev.pad_byte, pad);
            }
            try info_out.append(allocator, 0);
            std.mem.writeInt(u32, info_out.items[last_unit_start..][0..4], @intCast(info_out.items.len - last_unit_start - 4), .little);
        }

        if (last_line_span) |span| {
            const line_target = dwarfBucketSize(line_out.items.len, options.bucket_quantum);
            if (line_target > line_out.items.len) {
                const pad = line_target - line_out.items.len;
                if (pad >= 2) {
                    const old_len = line_out.items.len;
                    try line_out.resize(allocator, old_len + pad);
                    std.mem.copyBackwards(u8, line_out.items[span.dirs_end_off + pad .. old_len + pad], line_out.items[span.dirs_end_off..old_len]);
                    @memset(line_out.items[span.dirs_end_off .. span.dirs_end_off + pad - 1], '_');
                    line_out.items[span.dirs_end_off + pad - 1] = 0;
                    const old_hdr = std.mem.readInt(u32, line_out.items[span.hdr_len_off..][0..4], .little);
                    std.mem.writeInt(u32, line_out.items[span.hdr_len_off..][0..4], old_hdr + @as(u32, @intCast(pad)), .little);
                    const old_unit = std.mem.readInt(u32, line_out.items[span.unit_len_off..][0..4], .little);
                    std.mem.writeInt(u32, line_out.items[span.unit_len_off..][0..4], old_unit + @as(u32, @intCast(pad)), .little);
                    for (line_relocs.items[span.reloc_start..]) |*r| r.offset += pad;
                } else {
                    if (span.has_end_seq) {
                        const insert_at = line_out.items.len - 3;
                        try line_out.insert(allocator, insert_at, dwarf.LNS_set_prologue_end);
                    } else {
                        try line_out.append(allocator, dwarf.LNS_negate_stmt);
                    }
                    const old_unit = std.mem.readInt(u32, line_out.items[span.unit_len_off..][0..4], .little);
                    std.mem.writeInt(u32, line_out.items[span.unit_len_off..][0..4], old_unit + 1, .little);
                }
            }
        }

        const str_target = dwarfBucketSize(str_tab.data.items.len, options.bucket_quantum);
        if (str_target > str_tab.data.items.len) {
            try str_tab.data.appendNTimes(allocator, 0, str_target - str_tab.data.items.len);
        }

        const ranges_target = dwarfBucketSize(ranges_out.items.len, options.bucket_quantum);
        if (ranges_target > ranges_out.items.len) {
            try ranges_out.appendNTimes(allocator, 0, ranges_target - ranges_out.items.len);
        }
    }

    return .{
        .info = try info_out.toOwnedSlice(allocator),
        .info_relocs = try info_relocs.toOwnedSlice(allocator),
        .abbrev = try abbrev_out.toOwnedSlice(allocator),
        .str = try str_tab.data.toOwnedSlice(allocator),
        .line = try line_out.toOwnedSlice(allocator),
        .line_relocs = try line_relocs.toOwnedSlice(allocator),
        .ranges = try ranges_out.toOwnedSlice(allocator),
        .ranges_relocs = try ranges_relocs.toOwnedSlice(allocator),
    };
}
