const root = @import("../../../root.zig");
const elf = @import("../root.zig");

const model = root.model;
const OutputSection = elf.layout.OutputSection;
const ehdr_size = elf.format.ehdr_size;
const phdr_size = elf.format.phdr_size;
const alignForward = elf.format.alignForward;
const alignForwardU64 = elf.format.alignForwardU64;
const reserveSize = elf.layout.reserveSize;

pub fn countLive(output_sections: []const OutputSection) usize {
    var count: usize = 0;
    for (output_sections) |section| {
        if (section.logicalSize() != 0) count += 1;
    }
    return count;
}

pub fn assign(
    output_sections: []OutputSection,
    options: model.LinkOptions,
    program_header_count: usize,
) model.Error!void {
    const tls_alignment = elf.program.tlsAlignment(output_sections);
    var file_offset = ehdr_size + program_header_count * phdr_size;
    var address_cursor: u64 = if (options.pie) 0 else options.image_base;
    if (elf.program.needsHeaderLoad(output_sections, options)) {
        file_offset = alignForward(file_offset, @intCast(options.page_size));
        address_cursor += options.page_size;
    }
    var section_index: u16 = 1;
    var previous_alloc: ?OutputSection = null;
    for (output_sections) |*section| {
        const logical_size = section.logicalSize();
        if (logical_size == 0) continue;
        const continues_load = if (previous_alloc) |prev|
            section.isAllocated() and elf.program.sectionContinuesLoadWith(prev, section.*, options.separate_code)
        else
            false;
        const continues_tls = continues_load and section.isTls();
        const alignment: u64 = if (section.isTls() and !continues_tls) tls_alignment else @max(section.alignment, 1);
        file_offset = alignForward(file_offset, @intCast(alignment));
        section.file_offset = @intCast(file_offset);
        section.address = if (!section.isAllocated())
            0
        else if (continues_tls)
            alignForwardU64(address_cursor, alignment)
        else if (continues_load)
            (previous_alloc.?.address - previous_alloc.?.file_offset) + section.file_offset
        else
            loadAddressForFileOffset(address_cursor, section.file_offset, options.page_size, alignment);
        section.reserved_size = if (section.fixed_size)
            logical_size
        else if (options.incremental_mode != .off and options.incremental_reserve_strategy == .bucket)
            if (!section.isAllocated() and !section.isNoBits())
                reserveSize(logical_size, section.alignment, options)
            else if (options.separate_code)
                logical_size
            else
                alignForwardU64(logical_size, section.alignment)
        else
            reserveSize(logical_size, section.alignment, options);
        section.section_index = section_index;
        section_index += 1;
        if (section.isAllocated()) {
            address_cursor = section.address + section.reserved_size;
            previous_alloc = section.*;
        }
        file_offset += @intCast(section.fileLoadSize());
    }
}

fn loadAddressForFileOffset(address_cursor: u64, file_offset: u64, page_size: u64, alignment: u64) u64 {
    if (page_size <= 1) return address_cursor + file_offset;
    return alignForwardU64(address_cursor, @max(page_size, alignment)) + file_offset % page_size;
}
