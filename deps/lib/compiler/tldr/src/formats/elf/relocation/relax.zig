const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const image_relocation = @import("tldr_image").relocation;

const model = root.model;
const ObjectFile = elf.parser.ObjectFile;
const Rela = elf.format.Rela;
const sectionBytes = elf.format.sectionBytes;
const copyInto = elf.format.copyInto;
const writeU32 = elf.format.writeU32;

fn checkedRelocationPatchOffset(
    contribution_size: u64,
    base_file_offset: u64,
    patch_offset: u64,
    patch_size: u64,
) model.Error!usize {
    if (patch_offset > contribution_size or
        patch_size > contribution_size - patch_offset) return error.InvalidRange;
    return @intCast(base_file_offset + patch_offset);
}

pub fn tlsGdToLocalExec(
    image: []u8,
    contribution_size: u64,
    base_file_offset: u64,
    relocation: Rela,
    value: i128,
) model.Error!void {
    if (relocation.offset < 4) return error.InvalidRange;
    const patch_offset = try checkedRelocationPatchOffset(contribution_size, base_file_offset, relocation.offset - 4, 16);
    const replacement = [_]u8{
        0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00,
        0x00, 0x48, 0x8d, 0x80, 0x00, 0x00, 0x00, 0x00,
    };
    copyInto(image, patch_offset, &replacement);
    writeU32(image, patch_offset + 12, @bitCast(try image_relocation.signed32(value)));
}

pub fn tlsLdToLocalExec(
    image: []u8,
    contribution_size: u64,
    base_file_offset: u64,
    relocation: Rela,
) model.Error!void {
    if (relocation.offset < 3) return error.InvalidRange;
    const probe_offset = try checkedRelocationPatchOffset(contribution_size, base_file_offset, relocation.offset - 3, 9);
    const direct_call_opcode_offset = probe_offset + 7;
    const replacement = [_]u8{
        0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25,
        0x00, 0x00, 0x00, 0x00,
    };
    if (image[direct_call_opcode_offset] == 0xe8) {
        const patch_offset = try checkedRelocationPatchOffset(contribution_size, base_file_offset, relocation.offset - 3, replacement.len);
        copyInto(image, patch_offset, &replacement);
        return;
    }
    if (image[direct_call_opcode_offset] == 0xff and image[direct_call_opcode_offset + 1] == 0x15) {
        const patch_offset = try checkedRelocationPatchOffset(contribution_size, base_file_offset, relocation.offset - 3, replacement.len + 1);
        image[patch_offset] = 0x66;
        copyInto(image, patch_offset + 1, &replacement);
        return;
    }
    return error.UnsupportedRelocation;
}

pub const GotRewrite = image_relocation.x86_64.GotRewrite;
pub const applyGotRewrite = image_relocation.x86_64.applyGotRewrite;

pub fn gotRewriteIn(object: ObjectFile, section_index: usize, relocation: Rela) ?GotRewrite {
    if (section_index >= object.sections.len) return null;
    const section = object.sections[section_index];
    const executable = (section.flags & std.elf.SHF_EXECINSTR) != 0;
    if (relocation.addend != -4) return null;
    if (relocation.relocationType() == image_relocation.x86_64.r_gotpcrel and !executable) return null;
    const bytes = sectionBytes(object.bytes, section) catch return null;
    return gotRewrite(bytes, executable, relocation);
}

pub fn gotRewrite(bytes: []const u8, executable: bool, relocation: Rela) ?GotRewrite {
    const place = std.math.cast(usize, relocation.offset) orelse return null;
    return image_relocation.x86_64.classifyGotRewrite(
        bytes,
        executable,
        place,
        relocation.relocationType(),
        relocation.addend,
    );
}

pub fn gottpoffToLocalExec(image: []u8, place_offset: usize, value: i128) model.Error!void {
    if (place_offset >= 2 and place_offset <= image.len and image[place_offset - 2] == 0x03) return ripOperandToImmediate(image, place_offset, 0x03, 0x81, value);
    return ripOperandToImmediate(image, place_offset, 0x8b, 0xc7, value);
}

pub fn tlsDescriptorToLocalExec(image: []u8, place_offset: usize, value: i128) model.Error!void {
    return ripOperandToImmediate(image, place_offset, 0x8d, 0xc7, value);
}

pub fn tlsDescriptorCallToNop(
    image: []u8,
    contribution_size: u64,
    base_file_offset: u64,
    relocation: Rela,
) model.Error!void {
    const patch_offset = try checkedRelocationPatchOffset(contribution_size, base_file_offset, relocation.offset, 2);
    if (image[patch_offset] != 0xff or image[patch_offset + 1] != 0x10) return error.UnsupportedRelocation;
    image[patch_offset] = 0x66;
    image[patch_offset + 1] = 0x90;
}

fn ripOperandToImmediate(image: []u8, place_offset: usize, opcode: u8, immediate_opcode: u8, value: i128) model.Error!void {
    if (place_offset < 3 or place_offset > image.len or 4 > image.len - place_offset) return error.InvalidRange;
    const rex_offset = place_offset - 3;
    const rex = image[rex_offset];
    if (!image_relocation.x86_64.isRexPrefix(rex) or (rex & 0x08) == 0) return error.UnsupportedRelocation;
    if (image[place_offset - 2] != opcode) return error.UnsupportedRelocation;
    const modrm = image[place_offset - 1];
    if (!image_relocation.x86_64.isRipRelativeMemoryOperand(modrm)) return error.UnsupportedRelocation;
    const reg = (modrm >> 3) & 0x7;
    const high_reg = (rex >> 2) & 0x1;
    image[rex_offset] = 0x48 | high_reg;
    image[place_offset - 2] = immediate_opcode;
    image[place_offset - 1] = 0xc0 | reg;
    writeU32(image, place_offset, @bitCast(try image_relocation.signed32(value)));
}
