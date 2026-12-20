const std = @import("std");
const root = @import("../../../root.zig");
const image_relocation = @import("tldr_image").relocation;

const model = root.model;

pub fn checkedU64(value: i128) model.Error!u64 {
    return image_relocation.unsigned64(value);
}

pub fn checkedU32(value: i128) model.Error!u32 {
    return image_relocation.unsigned32(value);
}

pub const width = image_relocation.x86_64.width;
pub const write = image_relocation.x86_64.write;

pub fn field(relocation_type: u32, value: i128) model.Error!u64 {
    return image_relocation.x86_64.field(relocation_type, value);
}

fn expectField(relocation_type: std.elf.R_X86_64, value: i128, expected: model.Error!u64) !void {
    try std.testing.expectEqual(expected, field(@backingInt(relocation_type), value));
}
