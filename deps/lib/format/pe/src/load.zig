const image_module = @import("image.zig");
const model = @import("model.zig");

const Error = model.Error;
const Image = image_module.Image;

pub fn load(image: *const Image, memory: []u8) Error!void {
    const size = image.optional.size_of_image;
    if (memory.len < size) return error.MemoryTooSmall;
    const headers = image.optional.size_of_headers;
    const table_end = image.sectionTable() +
        @as(usize, image.header.number_of_sections) * image_module.section_header_bytes;
    if (headers > size or headers > image.bytes.len or headers < table_end) return error.BadLayout;
    var end: u64 = headers;
    var sections = image.sections();
    while (sections.next()) |section| {
        const span = section.memorySize();
        if (span == 0) continue;
        if (section.virtual_address < end) return error.BadLayout;
        end = @as(u64, section.virtual_address) + span;
        if (end > size) return error.BadLayout;
    }
    const target = memory[0..size];
    @memcpy(target[0..headers], image.bytes[0..headers]);
    var cursor: usize = headers;
    sections = image.sections();
    while (sections.next()) |section| {
        if (section.memorySize() == 0) continue;
        const start: usize = section.virtual_address;
        @memset(target[cursor..start], 0);
        const bytes = image.contents(section);
        @memcpy(target[start..][0..bytes.len], bytes);
        cursor = start + bytes.len;
    }
    @memset(target[cursor..], 0);
}
