const std = @import("std");

pub const Error = error{InvalidArtifact};

pub fn admit(image: []const u8) Error!u32 {
    if (image.len < 64 or !std.mem.eql(u8, image[0..4], "\x7fELF"))
        return error.InvalidArtifact;
    if (image[4] != 2 or image[5] != 1 or image[6] != 1 or
        integer(u16, image, 16) != 2 or integer(u16, image, 18) != 190 or
        integer(u32, image, 20) != 1 or integer(u16, image, 52) != 64)
        return error.InvalidArtifact;
    const section_offset = integer(u64, image, 40);
    const section_count = integer(u16, image, 60);
    const names_index = integer(u16, image, 62);
    if (section_count == 0 or section_count >= 0xff00 or names_index >= section_count or
        integer(u16, image, 58) != 64 or section_offset < 64)
        return error.InvalidArtifact;
    try extent(image, section_offset, @as(u64, section_count) * 64);
    const sections = image[@intCast(section_offset)..][0 .. @as(usize, section_count) * 64];
    const names = if (names_index == 0) "" else blk: {
        const header = sections[@as(usize, names_index) * 64 ..][0..64];
        if (integer(u32, header, 4) != 3) return error.InvalidArtifact;
        const offset = integer(u64, header, 24);
        const size = integer(u64, header, 32);
        try extent(image, offset, size);
        break :blk image[@intCast(offset)..][0..@intCast(size)];
    };
    for (0..section_count) |index| {
        const header = sections[index * 64 ..][0..64];
        const kind = integer(u32, header, 4);
        if (kind != 8) try extent(image, integer(u64, header, 24), integer(u64, header, 32));
        if (integer(u32, header, 40) >= section_count) return error.InvalidArtifact;
        const alignment = integer(u64, header, 48);
        if (alignment != 0 and !std.math.isPowerOfTwo(alignment)) return error.InvalidArtifact;
        const entry_size = integer(u64, header, 56);
        if (entry_size != 0 and integer(u64, header, 32) % entry_size != 0)
            return error.InvalidArtifact;
        if (names_index != 0) {
            const name = integer(u32, header, 0);
            if (name >= names.len or std.mem.indexOfScalar(u8, names[name..], 0) == null)
                return error.InvalidArtifact;
        }
    }
    const program_count = integer(u16, image, 56);
    const program_offset = integer(u64, image, 32);
    if (program_count == 0xffff) return error.InvalidArtifact;
    if (program_count == 0) {
        if (program_offset != 0) return error.InvalidArtifact;
    } else {
        if (integer(u16, image, 54) != 56 or program_offset < 64) return error.InvalidArtifact;
        try extent(image, program_offset, @as(u64, program_count) * 56);
        for (0..program_count) |index| {
            const offset: usize = @intCast(program_offset + index * 56);
            const header = image[offset..][0..56];
            const file_size = integer(u64, header, 32);
            try extent(image, integer(u64, header, 8), file_size);
            if (integer(u32, header, 0) == 1 and file_size > integer(u64, header, 40))
                return error.InvalidArtifact;
        }
    }
    const flags = integer(u32, image, 48);
    const sm = if (image[8] >= 8) (flags >> 8) & 0xff else flags & 0xff;
    if (sm == 0) return error.InvalidArtifact;
    return sm;
}

fn integer(comptime T: type, bytes: []const u8, offset: usize) T {
    return std.mem.readInt(T, bytes[offset..][0..@sizeOf(T)], .little);
}

fn extent(image: []const u8, offset: u64, size: u64) Error!void {
    if (offset > image.len or size > image.len - offset) return error.InvalidArtifact;
}
