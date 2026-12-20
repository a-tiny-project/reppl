const std = @import("std");
const cursor = @import("cursor");

pub const magic_64: u32 = std.macho.MH_MAGIC_64;
pub const header_bytes: usize = 32;
pub const load_command_bytes: usize = 8;
pub const segment_command_bytes: usize = 72;
pub const section_bytes: usize = 80;
pub const symtab_command_bytes: usize = 24;
pub const entry_point_command_bytes: usize = 24;
pub const symbol_bytes: usize = 16;
pub const relocation_bytes: usize = 8;

pub const mh_subsections_via_symbols: u32 = 0x2000;
pub const s_attr_debug: u32 = 0x0200_0000;

pub const Error = error{
    Truncated,
    BadMagic,
    BadCommand,
    BadSegment,
    BadSection,
    BadSymtab,
    BadStringTable,
    BadRelocation,
};

pub fn paddedName(raw: *const [16]u8) []const u8 {
    const end = std.mem.findScalar(u8, raw, 0) orelse raw.len;
    return raw[0..end];
}

pub fn encodePaddedName(name: []const u8) [16]u8 {
    std.debug.assert(name.len <= 16);
    var out: [16]u8 = @splat(0);
    @memcpy(out[0..name.len], name);
    return out;
}

pub fn stringAt(table: []const u8, offset: u32) Error![]const u8 {
    if (offset >= table.len) return error.BadStringTable;
    const start: usize = @intCast(offset);
    const tail = table[start..];
    const end = std.mem.findScalar(u8, tail, 0) orelse return error.BadStringTable;
    return tail[0..end];
}

pub const Header = struct {
    cpu_type: u32,
    cpu_subtype: u32 = 0,
    filetype: u32 = std.macho.MH_OBJECT,
    ncmds: u32 = 0,
    sizeofcmds: u32 = 0,
    flags: u32 = 0,
    reserved: u32 = 0,

    pub fn parse(bytes: []const u8) Error!Header {
        if (bytes.len < header_bytes) return error.Truncated;
        var reader = cursor.Read.init(bytes[0..header_bytes]);
        const magic = reader.intLittle(u32) catch return error.Truncated;
        if (magic != magic_64) return error.BadMagic;
        const header = Header{
            .cpu_type = reader.intLittle(u32) catch return error.Truncated,
            .cpu_subtype = reader.intLittle(u32) catch return error.Truncated,
            .filetype = reader.intLittle(u32) catch return error.Truncated,
            .ncmds = reader.intLittle(u32) catch return error.Truncated,
            .sizeofcmds = reader.intLittle(u32) catch return error.Truncated,
            .flags = reader.intLittle(u32) catch return error.Truncated,
            .reserved = reader.intLittle(u32) catch return error.Truncated,
        };
        std.debug.assert(reader.atEnd());
        return header;
    }

    pub fn write(self: Header, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < header_bytes) return error.NoSpace;
        var writer = cursor.Write.init(buffer[0..header_bytes]);
        try writer.intLittle(u32, magic_64);
        try writer.intLittle(u32, self.cpu_type);
        try writer.intLittle(u32, self.cpu_subtype);
        try writer.intLittle(u32, self.filetype);
        try writer.intLittle(u32, self.ncmds);
        try writer.intLittle(u32, self.sizeofcmds);
        try writer.intLittle(u32, self.flags);
        try writer.intLittle(u32, self.reserved);
        std.debug.assert(writer.position() == header_bytes);
    }

    pub fn subsectionsViaSymbols(self: Header) bool {
        return (self.flags & mh_subsections_via_symbols) != 0;
    }
};

pub const LoadCommand = struct {
    cmd: u32,
    cmdsize: u32,
    offset: usize,
    bytes: []const u8,
};

pub const Segment64 = struct {
    name: [16]u8 = @splat(0),
    vmaddr: u64 = 0,
    vmsize: u64 = 0,
    fileoff: u64 = 0,
    filesize: u64 = 0,
    maxprot: i32 = 0,
    initprot: i32 = 0,
    nsects: u32 = 0,
    flags: u32 = 0,

    pub fn segmentName(self: *const Segment64) []const u8 {
        return paddedName(&self.name);
    }

    pub fn parse(bytes: []const u8) Error!Segment64 {
        if (bytes.len < segment_command_bytes) return error.BadSegment;
        var reader = cursor.Read.init(bytes[0..segment_command_bytes]);
        const cmd = reader.intLittle(u32) catch return error.BadSegment;
        const cmdsize = reader.intLittle(u32) catch return error.BadSegment;
        if (cmd != @backingInt(std.macho.LC.SEGMENT_64) or cmdsize < segment_command_bytes) {
            return error.BadSegment;
        }
        const name = (reader.takeArray(16) catch return error.BadSegment).*;
        const segment = Segment64{
            .name = name,
            .vmaddr = reader.intLittle(u64) catch return error.BadSegment,
            .vmsize = reader.intLittle(u64) catch return error.BadSegment,
            .fileoff = reader.intLittle(u64) catch return error.BadSegment,
            .filesize = reader.intLittle(u64) catch return error.BadSegment,
            .maxprot = reader.intLittle(i32) catch return error.BadSegment,
            .initprot = reader.intLittle(i32) catch return error.BadSegment,
            .nsects = reader.intLittle(u32) catch return error.BadSegment,
            .flags = reader.intLittle(u32) catch return error.BadSegment,
        };
        std.debug.assert(reader.atEnd());
        return segment;
    }

    pub fn write(self: Segment64, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < segment_command_bytes) return error.NoSpace;
        const cmdsize: u32 = @intCast(
            segment_command_bytes + @as(usize, self.nsects) * section_bytes,
        );
        var writer = cursor.Write.init(buffer[0..segment_command_bytes]);
        try writer.intLittle(u32, @backingInt(std.macho.LC.SEGMENT_64));
        try writer.intLittle(u32, cmdsize);
        try writer.put(&self.name);
        try writer.intLittle(u64, self.vmaddr);
        try writer.intLittle(u64, self.vmsize);
        try writer.intLittle(u64, self.fileoff);
        try writer.intLittle(u64, self.filesize);
        try writer.intLittle(i32, self.maxprot);
        try writer.intLittle(i32, self.initprot);
        try writer.intLittle(u32, self.nsects);
        try writer.intLittle(u32, self.flags);
        std.debug.assert(writer.position() == segment_command_bytes);
    }
};

pub const Section64 = struct {
    sectname: [16]u8 = @splat(0),
    segname: [16]u8 = @splat(0),
    addr: u64 = 0,
    size: u64 = 0,
    offset: u32 = 0,
    alignment_shift: u32 = 0,
    reloff: u32 = 0,
    nreloc: u32 = 0,
    flags: u32 = 0,
    reserved1: u32 = 0,
    reserved2: u32 = 0,
    reserved3: u32 = 0,

    pub fn sectionName(self: *const Section64) []const u8 {
        return paddedName(&self.sectname);
    }

    pub fn segmentName(self: *const Section64) []const u8 {
        return paddedName(&self.segname);
    }

    pub fn sectionType(self: Section64) u8 {
        return @truncate(self.flags & 0xff);
    }

    pub fn isZerofill(self: Section64) bool {
        return switch (self.sectionType()) {
            0x1, 0xc, 0x12 => true,
            else => false,
        };
    }

    pub fn parse(bytes: []const u8) Error!Section64 {
        if (bytes.len < section_bytes) return error.BadSection;
        var reader = cursor.Read.init(bytes[0..section_bytes]);
        const sectname = (reader.takeArray(16) catch return error.BadSection).*;
        const segname = (reader.takeArray(16) catch return error.BadSection).*;
        const section = Section64{
            .sectname = sectname,
            .segname = segname,
            .addr = reader.intLittle(u64) catch return error.BadSection,
            .size = reader.intLittle(u64) catch return error.BadSection,
            .offset = reader.intLittle(u32) catch return error.BadSection,
            .alignment_shift = reader.intLittle(u32) catch return error.BadSection,
            .reloff = reader.intLittle(u32) catch return error.BadSection,
            .nreloc = reader.intLittle(u32) catch return error.BadSection,
            .flags = reader.intLittle(u32) catch return error.BadSection,
            .reserved1 = reader.intLittle(u32) catch return error.BadSection,
            .reserved2 = reader.intLittle(u32) catch return error.BadSection,
            .reserved3 = reader.intLittle(u32) catch return error.BadSection,
        };
        std.debug.assert(reader.atEnd());
        return section;
    }

    pub fn write(self: Section64, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < section_bytes) return error.NoSpace;
        var writer = cursor.Write.init(buffer[0..section_bytes]);
        try writer.put(&self.sectname);
        try writer.put(&self.segname);
        try writer.intLittle(u64, self.addr);
        try writer.intLittle(u64, self.size);
        try writer.intLittle(u32, self.offset);
        try writer.intLittle(u32, self.alignment_shift);
        try writer.intLittle(u32, self.reloff);
        try writer.intLittle(u32, self.nreloc);
        try writer.intLittle(u32, self.flags);
        try writer.intLittle(u32, self.reserved1);
        try writer.intLittle(u32, self.reserved2);
        try writer.intLittle(u32, self.reserved3);
        std.debug.assert(writer.position() == section_bytes);
    }
};

pub const SymtabCommand = struct {
    symoff: u32 = 0,
    nsyms: u32 = 0,
    stroff: u32 = 0,
    strsize: u32 = 0,

    pub fn parse(bytes: []const u8) Error!SymtabCommand {
        if (bytes.len < symtab_command_bytes) return error.BadSymtab;
        var reader = cursor.Read.init(bytes[0..symtab_command_bytes]);
        const cmd = reader.intLittle(u32) catch return error.BadSymtab;
        const cmdsize = reader.intLittle(u32) catch return error.BadSymtab;
        if (cmd != @backingInt(std.macho.LC.SYMTAB) or cmdsize < symtab_command_bytes) {
            return error.BadSymtab;
        }
        const value = SymtabCommand{
            .symoff = reader.intLittle(u32) catch return error.BadSymtab,
            .nsyms = reader.intLittle(u32) catch return error.BadSymtab,
            .stroff = reader.intLittle(u32) catch return error.BadSymtab,
            .strsize = reader.intLittle(u32) catch return error.BadSymtab,
        };
        std.debug.assert(reader.atEnd());
        return value;
    }

    pub fn write(self: SymtabCommand, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < symtab_command_bytes) return error.NoSpace;
        var writer = cursor.Write.init(buffer[0..symtab_command_bytes]);
        try writer.intLittle(u32, @backingInt(std.macho.LC.SYMTAB));
        try writer.intLittle(u32, symtab_command_bytes);
        try writer.intLittle(u32, self.symoff);
        try writer.intLittle(u32, self.nsyms);
        try writer.intLittle(u32, self.stroff);
        try writer.intLittle(u32, self.strsize);
        std.debug.assert(writer.position() == symtab_command_bytes);
    }
};

pub const EntryPointCommand = struct {
    entryoff: u64 = 0,
    stacksize: u64 = 0,

    pub fn parse(bytes: []const u8) Error!EntryPointCommand {
        if (bytes.len < entry_point_command_bytes) return error.BadCommand;
        var reader = cursor.Read.init(bytes[0..entry_point_command_bytes]);
        const cmd = reader.intLittle(u32) catch return error.BadCommand;
        const cmdsize = reader.intLittle(u32) catch return error.BadCommand;
        if (cmd != @backingInt(std.macho.LC.MAIN) or cmdsize < entry_point_command_bytes) {
            return error.BadCommand;
        }
        return .{
            .entryoff = reader.intLittle(u64) catch return error.BadCommand,
            .stacksize = reader.intLittle(u64) catch return error.BadCommand,
        };
    }

    pub fn write(self: EntryPointCommand, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < entry_point_command_bytes) return error.NoSpace;
        var writer = cursor.Write.init(buffer[0..entry_point_command_bytes]);
        try writer.intLittle(u32, @backingInt(std.macho.LC.MAIN));
        try writer.intLittle(u32, entry_point_command_bytes);
        try writer.intLittle(u64, self.entryoff);
        try writer.intLittle(u64, self.stacksize);
        std.debug.assert(writer.position() == entry_point_command_bytes);
    }
};

pub const Symbol = struct {
    strx: u32 = 0,
    kind: u8 = 0,
    sect: u8 = 0,
    desc: u16 = 0,
    value: u64 = 0,

    pub fn isExternal(self: Symbol) bool {
        return (self.kind & 0x01) != 0;
    }

    pub fn isStab(self: Symbol) bool {
        return (self.kind & std.macho.N_STAB) != 0;
    }

    pub fn symbolType(self: Symbol) u8 {
        return self.kind & std.macho.N_TYPE;
    }

    pub fn parse(bytes: []const u8) Error!Symbol {
        if (bytes.len < symbol_bytes) return error.Truncated;
        var reader = cursor.Read.init(bytes[0..symbol_bytes]);
        const value = Symbol{
            .strx = reader.intLittle(u32) catch return error.Truncated,
            .kind = reader.byte() catch return error.Truncated,
            .sect = reader.byte() catch return error.Truncated,
            .desc = reader.intLittle(u16) catch return error.Truncated,
            .value = reader.intLittle(u64) catch return error.Truncated,
        };
        std.debug.assert(reader.atEnd());
        return value;
    }

    pub fn write(self: Symbol, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < symbol_bytes) return error.NoSpace;
        var writer = cursor.Write.init(buffer[0..symbol_bytes]);
        try writer.intLittle(u32, self.strx);
        try writer.byte(self.kind);
        try writer.byte(self.sect);
        try writer.intLittle(u16, self.desc);
        try writer.intLittle(u64, self.value);
        std.debug.assert(writer.position() == symbol_bytes);
    }
};

pub const Relocation = struct {
    address: i32 = 0,
    symbol_number: u32 = 0,
    pc_relative: bool = false,
    length: u8 = 0,
    external: bool = false,
    kind: u8 = 0,

    pub fn isScattered(self: Relocation) bool {
        return (@as(u32, @bitCast(self.address)) & 0x8000_0000) != 0;
    }

    pub fn parse(bytes: []const u8) Error!Relocation {
        if (bytes.len < relocation_bytes) return error.Truncated;
        var reader = cursor.Read.init(bytes[0..relocation_bytes]);
        const address = reader.intLittle(i32) catch return error.Truncated;
        const word = reader.intLittle(u32) catch return error.Truncated;
        std.debug.assert(reader.atEnd());
        return .{
            .address = address,
            .symbol_number = word & 0x00ff_ffff,
            .pc_relative = ((word >> 24) & 0x1) != 0,
            .length = @truncate((word >> 25) & 0x3),
            .external = ((word >> 27) & 0x1) != 0,
            .kind = @truncate((word >> 28) & 0xf),
        };
    }

    pub fn write(self: Relocation, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < relocation_bytes) return error.NoSpace;
        std.debug.assert(self.symbol_number <= 0x00ff_ffff);
        std.debug.assert(self.length <= 0x3);
        std.debug.assert(self.kind <= 0xf);
        const word: u32 = (self.symbol_number & 0x00ff_ffff) |
            (@as(u32, @intFromBool(self.pc_relative)) << 24) |
            (@as(u32, self.length & 0x3) << 25) |
            (@as(u32, @intFromBool(self.external)) << 27) |
            (@as(u32, self.kind & 0xf) << 28);
        var writer = cursor.Write.init(buffer[0..relocation_bytes]);
        try writer.intLittle(i32, self.address);
        try writer.intLittle(u32, word);
        std.debug.assert(writer.position() == relocation_bytes);
    }
};
