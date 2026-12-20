const std = @import("std");
const model = @import("model.zig");

const Error = model.Error;
const Header = model.Header;
const LoadCommand = model.LoadCommand;
const Segment64 = model.Segment64;
const Section64 = model.Section64;
const SymtabCommand = model.SymtabCommand;
const Symbol = model.Symbol;
const Relocation = model.Relocation;

pub fn isMachO64(bytes: []const u8) bool {
    return bytes.len >= 4 and std.mem.readInt(u32, bytes[0..4], .little) == model.magic_64;
}

pub fn within(bytes: []const u8, offset: u64, size: u64) bool {
    if (offset > bytes.len) return false;
    return size <= bytes.len - offset;
}

pub const File = struct {
    bytes: []const u8,
    header: Header,
    command_bytes: []const u8,

    pub fn parse(bytes: []const u8) Error!File {
        const header = try Header.parse(bytes);
        if (!within(bytes, model.header_bytes, header.sizeofcmds)) return error.Truncated;
        const command_bytes = bytes[model.header_bytes..][0..header.sizeofcmds];

        var cursor_offset: usize = 0;
        var index: u32 = 0;
        while (index < header.ncmds) : (index += 1) {
            if (command_bytes.len - cursor_offset < model.load_command_bytes) {
                return error.BadCommand;
            }
            const cmd = std.mem.readInt(u32, command_bytes[cursor_offset..][0..4], .little);
            const cmdsize = std.mem.readInt(
                u32,
                command_bytes[cursor_offset + 4 ..][0..4],
                .little,
            );
            if (cmdsize < model.load_command_bytes or
                cmdsize > command_bytes.len - cursor_offset)
            {
                return error.BadCommand;
            }
            const slice = command_bytes[cursor_offset..][0..cmdsize];
            if (cmd == @backingInt(std.macho.LC.SEGMENT_64)) {
                const seg = try Segment64.parse(slice);
                const sections_bytes = std.math.mul(u64, seg.nsects, model.section_bytes) catch {
                    return error.BadSegment;
                };
                const required = std.math.add(
                    u64,
                    model.segment_command_bytes,
                    sections_bytes,
                ) catch {
                    return error.BadSegment;
                };
                if (cmdsize < required) return error.BadSegment;
            } else if (cmd == @backingInt(std.macho.LC.SYMTAB)) {
                _ = try SymtabCommand.parse(slice);
            }
            cursor_offset += cmdsize;
        }
        if (cursor_offset != command_bytes.len) return error.BadCommand;

        return .{
            .bytes = bytes,
            .header = header,
            .command_bytes = command_bytes,
        };
    }

    pub fn commands(self: File) Commands {
        return .{
            .bytes = self.command_bytes,
            .remaining = self.header.ncmds,
        };
    }

    pub fn segments(self: File) Segments {
        return .{ .commands = self.commands() };
    }

    pub fn sections(self: File) Sections {
        return .{ .segments = self.segments() };
    }

    pub fn sectionCount(self: File) usize {
        var total: usize = 0;
        var it = self.segments();
        while (it.next()) |seg| {
            total += seg.sectionCount();
        }
        return total;
    }

    pub fn findSection(self: File, segment: []const u8, section: []const u8) ?SectionEntry {
        var it = self.sections();
        while (it.next()) |entry| {
            if (std.mem.eql(u8, entry.segment_name, segment) and
                std.mem.eql(u8, entry.name, section))
            {
                return entry;
            }
        }
        return null;
    }

    pub fn sectionBytes(self: File, section: Section64) Error![]const u8 {
        if (section.size == 0 or section.offset == 0 or section.isZerofill()) return &.{};
        if (!within(self.bytes, section.offset, section.size)) return error.BadSection;
        const start: usize = @intCast(section.offset);
        const size: usize = @intCast(section.size);
        return self.bytes[start..][0..size];
    }

    pub fn relocations(self: File, section: Section64) Error!Relocations {
        if (section.nreloc == 0) return .{ .bytes = &.{} };
        const total = std.math.mul(u64, section.nreloc, model.relocation_bytes) catch {
            return error.BadRelocation;
        };
        if (!within(self.bytes, section.reloff, total)) return error.BadRelocation;
        const start: usize = @intCast(section.reloff);
        return .{ .bytes = self.bytes[start..][0..@intCast(total)] };
    }

    pub fn symtab(self: File) Error!?SymtabCommand {
        var found: ?SymtabCommand = null;
        var it = self.commands();
        while (it.next()) |command| {
            if (command.cmd != @backingInt(std.macho.LC.SYMTAB)) continue;
            if (found != null) return error.BadSymtab;
            found = try SymtabCommand.parse(command.bytes);
        }
        return found;
    }

    pub fn symbols(self: File, command: SymtabCommand) Error!Symbols {
        if (command.nsyms == 0) return .{ .bytes = &.{} };
        const total = std.math.mul(u64, command.nsyms, model.symbol_bytes) catch {
            return error.BadSymtab;
        };
        if (!within(self.bytes, command.symoff, total)) return error.BadSymtab;
        const start: usize = @intCast(command.symoff);
        return .{ .bytes = self.bytes[start..][0..@intCast(total)] };
    }

    pub fn stringTable(self: File, command: SymtabCommand) Error![]const u8 {
        if (!within(self.bytes, command.stroff, command.strsize)) return error.BadStringTable;
        const start: usize = @intCast(command.stroff);
        return self.bytes[start..][0..command.strsize];
    }

    pub fn string(self: File, command: SymtabCommand, offset: u32) Error![]const u8 {
        const table = try self.stringTable(command);
        return model.stringAt(table, offset);
    }
};

pub const Commands = struct {
    bytes: []const u8,
    offset: usize = 0,
    remaining: u32,

    pub fn next(self: *Commands) ?LoadCommand {
        if (self.remaining == 0) return null;
        const cmd = std.mem.readInt(u32, self.bytes[self.offset..][0..4], .little);
        const cmdsize = std.mem.readInt(u32, self.bytes[self.offset + 4 ..][0..4], .little);
        const start = self.offset;
        self.offset += cmdsize;
        self.remaining -= 1;
        return .{
            .cmd = cmd,
            .cmdsize = cmdsize,
            .offset = model.header_bytes + start,
            .bytes = self.bytes[start..][0..cmdsize],
        };
    }
};

pub const SegmentView = struct {
    command: Segment64,
    name: []const u8,
    sections_bytes: []const u8,

    pub fn sectionCount(self: SegmentView) usize {
        return self.command.nsects;
    }

    pub fn section(self: SegmentView, index: usize) Section64 {
        std.debug.assert(index < self.command.nsects);
        const start = index * model.section_bytes;
        return Section64.parse(self.sections_bytes[start..]) catch unreachable;
    }

    pub fn sectionName(self: SegmentView, index: usize) []const u8 {
        std.debug.assert(index < self.command.nsects);
        const start = index * model.section_bytes;
        return model.paddedName(self.sections_bytes[start..][0..16]);
    }

    pub fn sectionSegmentName(self: SegmentView, index: usize) []const u8 {
        std.debug.assert(index < self.command.nsects);
        const start = index * model.section_bytes;
        return model.paddedName(self.sections_bytes[start + 16 ..][0..16]);
    }

    pub fn sections(self: SegmentView) SegmentSections {
        return .{ .view = self };
    }
};

pub const SegmentSections = struct {
    view: SegmentView,
    index: usize = 0,

    pub fn next(self: *SegmentSections) ?Section64 {
        if (self.index >= self.view.sectionCount()) return null;
        defer self.index += 1;
        return self.view.section(self.index);
    }
};

pub const Segments = struct {
    commands: Commands,

    pub fn next(self: *Segments) ?SegmentView {
        while (self.commands.next()) |command| {
            if (command.cmd != @backingInt(std.macho.LC.SEGMENT_64)) continue;
            const seg = Segment64.parse(command.bytes) catch unreachable;
            const total = @as(usize, seg.nsects) * model.section_bytes;
            return .{
                .command = seg,
                .name = model.paddedName(command.bytes[8..][0..16]),
                .sections_bytes = command.bytes[model.segment_command_bytes..][0..total],
            };
        }
        return null;
    }
};

pub const SectionEntry = struct {
    index: usize,
    section: Section64,
    name: []const u8,
    segment_name: []const u8,
};

pub const Sections = struct {
    segments: Segments,
    current: ?SegmentSections = null,
    index: usize = 0,

    pub fn next(self: *Sections) ?SectionEntry {
        while (true) {
            if (self.current) |*iter| {
                const seg_index = iter.index;
                if (iter.next()) |sec| {
                    const idx = self.index;
                    self.index += 1;
                    return .{
                        .index = idx,
                        .section = sec,
                        .name = iter.view.sectionName(seg_index),
                        .segment_name = iter.view.sectionSegmentName(seg_index),
                    };
                }
                self.current = null;
            }
            const seg = self.segments.next() orelse return null;
            self.current = seg.sections();
        }
    }
};

pub const Symbols = struct {
    bytes: []const u8,
    index: usize = 0,

    pub fn count(self: Symbols) usize {
        return self.bytes.len / model.symbol_bytes;
    }

    pub fn at(self: Symbols, index: usize) Symbol {
        std.debug.assert(index < self.count());
        const start = index * model.symbol_bytes;
        return Symbol.parse(self.bytes[start..]) catch unreachable;
    }

    pub fn next(self: *Symbols) ?Symbol {
        if (self.index >= self.count()) return null;
        defer self.index += 1;
        return self.at(self.index);
    }
};

pub const Relocations = struct {
    bytes: []const u8,
    index: usize = 0,

    pub fn count(self: Relocations) usize {
        return self.bytes.len / model.relocation_bytes;
    }

    pub fn at(self: Relocations, index: usize) Relocation {
        std.debug.assert(index < self.count());
        const start = index * model.relocation_bytes;
        return Relocation.parse(self.bytes[start..]) catch unreachable;
    }

    pub fn next(self: *Relocations) ?Relocation {
        if (self.index >= self.count()) return null;
        defer self.index += 1;
        return self.at(self.index);
    }
};
