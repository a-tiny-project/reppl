const std = @import("std");
const root = @import("../../root.zig");
const format = @import("format.zig");
const layout = @import("layout/root.zig");

const model = root.model;
const ehdr_size = format.ehdr_size;
const phdr_size = format.phdr_size;
const Header = format.Header;
const OutputSection = layout.OutputSection;
const alignForwardU64 = format.alignForwardU64;
const writeU32 = format.writeU32;
const writeU64 = format.writeU64;

pub const HeaderFields = struct {
    elf_type: std.elf.ET = .EXEC,
    machine: std.elf.EM = .X86_64,
    entry_address: u64,
    program_header_count: u16,
    section_header_offset: u64,
    section_count: u16,
    section_string_table_index: u16,
};

pub const TlsSegment = struct {
    offset: u64,
    address: u64,
    file_size: u64,
    memory_size: u64,
    alignment: u64,

    pub fn threadPointerOffset(self: TlsSegment) u64 {
        return alignForwardU64(self.address + self.memory_size, self.alignment) - self.address;
    }

    pub fn offsetOf(self: TlsSegment, address: i128) ?u64 {
        if (address < self.address or address > self.address + self.memory_size) return null;
        return @intCast(address - self.address);
    }
};

pub const TlsExtent = struct {
    found: bool = false,
    start_offset: u64 = 0,
    start_address: u64 = 0,
    file_end: u64 = 0,
    memory_end: u64 = 0,
    alignment: u64 = 1,

    pub fn add(self: *TlsExtent, file_offset: u64, address: u64, in_file: bool, reserved_size: u64, alignment: u64) void {
        if (!self.found) {
            self.start_offset = file_offset;
            self.start_address = address;
            self.file_end = file_offset;
            self.memory_end = address;
            self.found = true;
        }
        if (in_file) self.file_end = @max(self.file_end, file_offset + reserved_size);
        self.memory_end = @max(self.memory_end, address + reserved_size);
        self.alignment = @max(self.alignment, alignment);
    }

    pub fn segment(self: TlsExtent) ?TlsSegment {
        if (!self.found) return null;
        return .{
            .offset = self.start_offset,
            .address = self.start_address,
            .file_size = self.file_end - self.start_offset,
            .memory_size = self.memory_end - self.start_address,
            .alignment = self.alignment,
        };
    }
};

pub fn needsHeaderLoad(output_sections: []const OutputSection, options: model.LinkOptions) bool {
    if (!options.separate_code) return false;
    const first = firstLoadSection(output_sections) orelse return false;
    return (first.programFlags() & std.elf.PF_X) != 0;
}

pub fn countHeaders(output_sections: []const OutputSection, options: model.LinkOptions) model.Error!usize {
    const count = 1 +
        @as(usize, @intFromBool(interpSegment(output_sections) != null)) +
        @as(usize, @intFromBool(noteSegment(output_sections) != null)) +
        @as(usize, @intFromBool(ehFrameHeaderSegment(output_sections) != null)) +
        @as(usize, @intFromBool(needsHeaderLoad(output_sections, options))) +
        countLoadSegments(output_sections, options) +
        @as(usize, @intFromBool(dynamicSegment(output_sections) != null)) +
        @as(usize, @intFromBool(tlsSegment(output_sections) != null)) +
        @as(usize, @intFromBool(options.stack_size != null));
    if (count > std.math.maxInt(u16)) return error.TooManyProgramHeaders;
    return count;
}

pub fn writeElfHeader(image: []u8, fields: HeaderFields) void {
    const header = Header{
        .type = fields.elf_type,
        .machine = fields.machine,
        .entry = fields.entry_address,
        .phoff = ehdr_size,
        .phnum = fields.program_header_count,
        .shoff = fields.section_header_offset,
        .shnum = fields.section_count,
        .shstrndx = fields.section_string_table_index,
    };
    header.write(image);
}

pub fn writeProgramHeaders(image: []u8, output_sections: []const OutputSection, options: model.LinkOptions, program_header_count: usize) void {
    const first_load = firstLoadSection(output_sections) orelse return;
    const header_load = needsHeaderLoad(output_sections, options);
    const first_load_base = if (header_load) (if (options.pie) 0 else options.image_base) else first_load.address - first_load.file_offset;

    writeU32(image, ehdr_size + 0, @backingInt(std.elf.PT.PHDR));
    writeU32(image, ehdr_size + 4, std.elf.PF_R);
    writeU64(image, ehdr_size + 8, ehdr_size);
    writeU64(image, ehdr_size + 16, first_load_base + ehdr_size);
    writeU64(image, ehdr_size + 24, first_load_base + ehdr_size);
    writeU64(image, ehdr_size + 32, program_header_count * phdr_size);
    writeU64(image, ehdr_size + 40, program_header_count * phdr_size);
    writeU64(image, ehdr_size + 48, 8);

    var index: usize = 1;
    if (interpSegment(output_sections)) |interp| {
        const offset = ehdr_size + index * phdr_size;
        writeU32(image, offset + 0, @backingInt(std.elf.PT.INTERP));
        writeU32(image, offset + 4, std.elf.PF_R);
        writeU64(image, offset + 8, interp.file_offset);
        writeU64(image, offset + 16, interp.address);
        writeU64(image, offset + 24, interp.address);
        writeU64(image, offset + 32, interp.logicalSize());
        writeU64(image, offset + 40, interp.logicalSize());
        writeU64(image, offset + 48, 1);
        index += 1;
    }
    if (noteSegment(output_sections)) |note| {
        const offset = ehdr_size + index * phdr_size;
        writeU32(image, offset + 0, @backingInt(std.elf.PT.NOTE));
        writeU32(image, offset + 4, std.elf.PF_R);
        writeU64(image, offset + 8, note.file_offset);
        writeU64(image, offset + 16, note.address);
        writeU64(image, offset + 24, note.address);
        writeU64(image, offset + 32, note.logicalSize());
        writeU64(image, offset + 40, note.logicalSize());
        writeU64(image, offset + 48, note.alignment);
        index += 1;
    }
    if (ehFrameHeaderSegment(output_sections)) |header| {
        const offset = ehdr_size + index * phdr_size;
        writeU32(image, offset + 0, @backingInt(std.elf.PT.GNU_EH_FRAME));
        writeU32(image, offset + 4, std.elf.PF_R);
        writeU64(image, offset + 8, header.file_offset);
        writeU64(image, offset + 16, header.address);
        writeU64(image, offset + 24, header.address);
        writeU64(image, offset + 32, header.logicalSize());
        writeU64(image, offset + 40, header.logicalSize());
        writeU64(image, offset + 48, header.alignment);
        index += 1;
    }
    var first_load_written = false;
    if (header_load) {
        const headers_end = ehdr_size + program_header_count * phdr_size;
        writeLoadHeader(image, ehdr_size + index * phdr_size, .{
            .file_offset = 0,
            .address = first_load_base,
            .file_end = headers_end,
            .memory_end = first_load_base + headers_end,
            .flags = std.elf.PF_R,
            .last_section = first_load,
        }, options.page_size);
        index += 1;
        first_load_written = true;
    }
    var run: ?LoadRun = null;
    for (output_sections) |section| {
        if (section.logicalSize() == 0) continue;
        if (!section.isAllocated()) continue;
        if (run) |*current| {
            if (sectionContinuesLoadWith(current.last_section, section, options.separate_code)) {
                if (!section.isNoBits()) {
                    current.file_end = @max(current.file_end, section.file_offset + section.fileLoadSize());
                }
                current.memory_end = section.address + section.reserved_size;
                current.last_section = section;
                continue;
            }
            writeLoadHeader(image, ehdr_size + index * phdr_size, current.*, options.page_size);
            index += 1;
            run = null;
        }
        const load_file_offset = if (!first_load_written) 0 else section.file_offset;
        const load_address = if (!first_load_written) first_load_base else section.address;
        run = .{
            .file_offset = load_file_offset,
            .address = load_address,
            .file_end = if (section.isNoBits()) load_file_offset else section.file_offset + section.fileLoadSize(),
            .memory_end = section.address + section.reserved_size,
            .flags = section.programFlags(),
            .last_section = section,
        };
        first_load_written = true;
    }
    if (run) |current| {
        writeLoadHeader(image, ehdr_size + index * phdr_size, current, options.page_size);
        index += 1;
    }
    if (dynamicSegment(output_sections)) |dyn| {
        const offset = ehdr_size + index * phdr_size;
        writeU32(image, offset + 0, @backingInt(std.elf.PT.DYNAMIC));
        writeU32(image, offset + 4, std.elf.PF_R | std.elf.PF_W);
        writeU64(image, offset + 8, dyn.file_offset);
        writeU64(image, offset + 16, dyn.address);
        writeU64(image, offset + 24, dyn.address);
        writeU64(image, offset + 32, dyn.logicalSize());
        writeU64(image, offset + 40, dyn.logicalSize());
        writeU64(image, offset + 48, 8);
        index += 1;
    }
    if (tlsSegment(output_sections)) |segment| {
        const offset = ehdr_size + index * phdr_size;
        writeU32(image, offset + 0, @backingInt(std.elf.PT.TLS));
        writeU32(image, offset + 4, std.elf.PF_R);
        writeU64(image, offset + 8, segment.offset);
        writeU64(image, offset + 16, segment.address);
        writeU64(image, offset + 24, segment.address);
        writeU64(image, offset + 32, segment.file_size);
        writeU64(image, offset + 40, segment.memory_size);
        writeU64(image, offset + 48, segment.alignment);
        index += 1;
    }
    if (options.stack_size) |stack_bytes| {
        const offset = ehdr_size + index * phdr_size;
        writeU32(image, offset + 0, @backingInt(std.elf.PT.GNU_STACK));
        writeU32(image, offset + 4, std.elf.PF_R | std.elf.PF_W);
        writeU64(image, offset + 8, 0);
        writeU64(image, offset + 16, 0);
        writeU64(image, offset + 24, 0);
        writeU64(image, offset + 32, 0);
        writeU64(image, offset + 40, stack_bytes);
        writeU64(image, offset + 48, 16);
    }
}

pub fn firstLoadSection(output_sections: []const OutputSection) ?OutputSection {
    for (output_sections) |section| {
        if (section.logicalSize() == 0) continue;
        if (section.isAllocated()) return section;
    }
    return null;
}

pub fn tlsAlignment(output_sections: []const OutputSection) u64 {
    var alignment: u64 = 1;
    for (output_sections) |section| {
        if (!section.isTls()) continue;
        if (section.logicalSize() == 0) continue;
        alignment = @max(alignment, section.alignment);
    }
    return alignment;
}

pub fn tlsSegment(output_sections: []const OutputSection) ?TlsSegment {
    var extent = TlsExtent{};
    for (output_sections) |section| {
        if (!section.isTls()) continue;
        if (section.logicalSize() == 0) continue;
        extent.add(section.file_offset, section.address, !section.isNoBits(), section.reserved_size, section.alignment);
    }
    return extent.segment();
}

pub fn tlsThreadPointerOffset(output_sections: []const OutputSection) u64 {
    const segment = tlsSegment(output_sections) orelse return 0;
    return segment.threadPointerOffset();
}

const LoadRun = struct {
    file_offset: u64,
    address: u64,
    file_end: u64,
    memory_end: u64,
    flags: u32,
    last_section: OutputSection,
};

pub fn sectionContinuesLoad(previous: OutputSection, current: OutputSection) bool {
    return sectionContinuesLoadWith(previous, current, false);
}

pub fn sectionContinuesLoadWith(previous: OutputSection, current: OutputSection, separate_code: bool) bool {
    if (current.isTls() and previous.isTls()) return true;
    if (current.isTls() or previous.isTls()) return false;
    if (previous.isNoBits()) return false;
    if (previous.programFlags() != current.programFlags()) return false;
    if (separate_code) return true;
    if (current.isNoBits()) return false;
    return previous.isDynamicMetadata() or current.isDynamicMetadata();
}

fn writeLoadHeader(image: []u8, offset: usize, run: LoadRun, page_size: u64) void {
    writeU32(image, offset + 0, @backingInt(std.elf.PT.LOAD));
    writeU32(image, offset + 4, run.flags);
    writeU64(image, offset + 8, run.file_offset);
    writeU64(image, offset + 16, run.address);
    writeU64(image, offset + 24, run.address);
    writeU64(image, offset + 32, run.file_end - run.file_offset);
    writeU64(image, offset + 40, run.memory_end - run.address);
    writeU64(image, offset + 48, page_size);
}

fn countLoadSegments(output_sections: []const OutputSection, options: model.LinkOptions) usize {
    var count: usize = 0;
    var previous_section: ?OutputSection = null;
    for (output_sections) |section| {
        if (section.logicalSize() == 0 or !section.isAllocated()) continue;
        if (previous_section == null or !sectionContinuesLoadWith(previous_section.?, section, options.separate_code)) count += 1;
        previous_section = section;
    }
    return count;
}

fn interpSegment(output_sections: []const OutputSection) ?OutputSection {
    const section = layout.fixedSectionConst(output_sections, .interp);
    if (section.logicalSize() == 0) return null;
    return section;
}

fn dynamicSegment(output_sections: []const OutputSection) ?OutputSection {
    const section = layout.fixedSectionConst(output_sections, .dynamic);
    if (section.logicalSize() == 0) return null;
    return section;
}

fn noteSegment(output_sections: []const OutputSection) ?OutputSection {
    const section = layout.fixedSectionConst(output_sections, .build_id_note);
    if (section.logicalSize() == 0) return null;
    return section;
}

fn ehFrameHeaderSegment(output_sections: []const OutputSection) ?OutputSection {
    const section = layout.fixedSectionConst(output_sections, .eh_frame_hdr);
    if (section.logicalSize() == 0) return null;
    return section;
}
