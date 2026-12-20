const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");

const model = root.model;
const format = elf.format;
const Rela = format.Rela;
const readU32 = format.readU32;
const writeU16 = format.writeU16;
const writeU32 = format.writeU32;
const writeU64 = format.writeU64;

pub fn applicationSupported(relocation_type: u32) bool {
    return switch (relocation_type) {
        @backingInt(std.elf.R_AARCH64.NONE),
        @backingInt(std.elf.R_AARCH64.ABS64),
        @backingInt(std.elf.R_AARCH64.ABS32),
        @backingInt(std.elf.R_AARCH64.ABS16),
        @backingInt(std.elf.R_AARCH64.PREL64),
        @backingInt(std.elf.R_AARCH64.PREL32),
        @backingInt(std.elf.R_AARCH64.PREL16),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G0),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G0_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G1),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G1_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G2),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G2_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G3),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G0),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G0_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G1),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G1_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G2),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G2_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G3),
        @backingInt(std.elf.R_AARCH64.LD_PREL_LO19),
        @backingInt(std.elf.R_AARCH64.ADR_PREL_LO21),
        @backingInt(std.elf.R_AARCH64.ADR_PREL_PG_HI21),
        @backingInt(std.elf.R_AARCH64.ADR_PREL_PG_HI21_NC),
        @backingInt(std.elf.R_AARCH64.ADD_ABS_LO12_NC),
        @backingInt(std.elf.R_AARCH64.LDST8_ABS_LO12_NC),
        @backingInt(std.elf.R_AARCH64.LDST16_ABS_LO12_NC),
        @backingInt(std.elf.R_AARCH64.LDST32_ABS_LO12_NC),
        @backingInt(std.elf.R_AARCH64.LDST64_ABS_LO12_NC),
        @backingInt(std.elf.R_AARCH64.LDST128_ABS_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TSTBR14),
        @backingInt(std.elf.R_AARCH64.CONDBR19),
        @backingInt(std.elf.R_AARCH64.JUMP26),
        @backingInt(std.elf.R_AARCH64.CALL26),
        @backingInt(std.elf.R_AARCH64.ADR_GOT_PAGE),
        @backingInt(std.elf.R_AARCH64.LD64_GOT_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G2),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G1),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G1_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G0),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G0_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_ADD_TPREL_HI12),
        @backingInt(std.elf.R_AARCH64.TLSLE_ADD_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_ADD_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST8_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST8_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST16_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST16_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST32_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST32_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST64_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST64_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST128_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST128_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSIE_ADR_GOTTPREL_PAGE21),
        @backingInt(std.elf.R_AARCH64.TLSIE_LD64_GOTTPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSDESC_ADR_PAGE21),
        @backingInt(std.elf.R_AARCH64.TLSDESC_LD64_LO12),
        @backingInt(std.elf.R_AARCH64.TLSDESC_ADD_LO12),
        @backingInt(std.elf.R_AARCH64.TLSDESC_CALL),
        => true,
        else => false,
    };
}

pub fn needsGotEntry(relocation_type: u32) bool {
    return switch (relocation_type) {
        @backingInt(std.elf.R_AARCH64.ADR_GOT_PAGE),
        @backingInt(std.elf.R_AARCH64.LD64_GOT_LO12_NC),
        => true,
        else => false,
    };
}

pub fn applyOne(
    resolver: anytype,
    image: []u8,
    contribution_size: u64,
    base_address: u64,
    base_file_offset: u64,
    relocation: Rela,
) model.Error!bool {
    const relocation_type = relocation.relocationType();
    const symbol_index: usize = @intCast(relocation.symbolIndex());

    switch (relocation_type) {
        @backingInt(std.elf.R_AARCH64.ABS64) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 8);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const bits: u64 = @truncate(@as(u128, @bitCast(target.address + target.addend)));
            writeU64(image, @intCast(place.offset), bits);
        },
        @backingInt(std.elf.R_AARCH64.ABS32) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const value = target.address + target.addend;
            if (value < std.math.minInt(i32) or value > std.math.maxInt(u32)) return error.RelocationOverflow;
            writeU32(image, @intCast(place.offset), @truncate(@as(u128, @bitCast(value))));
        },
        @backingInt(std.elf.R_AARCH64.ABS16) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 2);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const value = target.address + target.addend;
            if (value < std.math.minInt(i16) or value > std.math.maxInt(u16)) return error.RelocationOverflow;
            writeU16(image, @intCast(place.offset), @truncate(@as(u128, @bitCast(value))));
        },
        @backingInt(std.elf.R_AARCH64.PREL64) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 8);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const value = target.address + target.addend - @as(i128, @intCast(place.address));
            writeU64(image, @intCast(place.offset), @truncate(@as(u128, @bitCast(value))));
        },
        @backingInt(std.elf.R_AARCH64.PREL32) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const value = target.address + target.addend - @as(i128, @intCast(place.address));
            if (value < std.math.minInt(i32) or value > std.math.maxInt(u32)) return error.RelocationOverflow;
            writeU32(image, @intCast(place.offset), @truncate(@as(u128, @bitCast(value))));
        },
        @backingInt(std.elf.R_AARCH64.PREL16) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 2);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const value = target.address + target.addend - @as(i128, @intCast(place.address));
            if (value < std.math.minInt(i16) or value > std.math.maxInt(u16)) return error.RelocationOverflow;
            writeU16(image, @intCast(place.offset), @truncate(@as(u128, @bitCast(value))));
        },
        @backingInt(std.elf.R_AARCH64.JUMP26),
        @backingInt(std.elf.R_AARCH64.CALL26),
        => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const delta = target.address + target.addend - @as(i128, @intCast(place.address));
            if ((delta & 3) != 0) return error.RelocationOverflow;
            if (delta < -(@as(i128, 1) << 27) or delta >= (@as(i128, 1) << 27)) return error.RelocationOverflow;
            const imm26: u32 = @as(u32, @truncate(@as(u128, @bitCast(delta >> 2)))) & 0x03ff_ffff;
            const insn = readU32(image, @intCast(place.offset));
            writeU32(image, @intCast(place.offset), (insn & 0xfc00_0000) | imm26);
        },
        @backingInt(std.elf.R_AARCH64.CONDBR19),
        @backingInt(std.elf.R_AARCH64.LD_PREL_LO19),
        => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const delta = target.address + target.addend - @as(i128, @intCast(place.address));
            if ((delta & 3) != 0) return error.RelocationOverflow;
            if (delta < -(@as(i128, 1) << 20) or delta >= (@as(i128, 1) << 20)) return error.RelocationOverflow;
            const imm19: u32 = @as(u32, @truncate(@as(u128, @bitCast(delta >> 2)))) & 0x0007_ffff;
            const insn = readU32(image, @intCast(place.offset));
            writeU32(image, @intCast(place.offset), (insn & 0xff00_001f) | (imm19 << 5));
        },
        @backingInt(std.elf.R_AARCH64.TSTBR14) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const delta = target.address + target.addend - @as(i128, @intCast(place.address));
            if ((delta & 3) != 0) return error.RelocationOverflow;
            if (delta < -(@as(i128, 1) << 15) or delta >= (@as(i128, 1) << 15)) return error.RelocationOverflow;
            const imm14: u32 = @as(u32, @truncate(@as(u128, @bitCast(delta >> 2)))) & 0x3fff;
            const insn = readU32(image, @intCast(place.offset));
            writeU32(image, @intCast(place.offset), (insn & 0xfff8_001f) | (imm14 << 5));
        },
        @backingInt(std.elf.R_AARCH64.ADR_PREL_LO21) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const delta = target.address + target.addend - @as(i128, @intCast(place.address));
            if (delta < -(@as(i128, 1) << 20) or delta >= (@as(i128, 1) << 20)) return error.RelocationOverflow;
            patchAdr(image, @intCast(place.offset), delta);
        },
        @backingInt(std.elf.R_AARCH64.ADR_PREL_PG_HI21),
        @backingInt(std.elf.R_AARCH64.ADR_PREL_PG_HI21_NC),
        => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const delta = pageOf(target.address + target.addend) - pageOf(@as(i128, @intCast(place.address)));
            if (relocation_type == @backingInt(std.elf.R_AARCH64.ADR_PREL_PG_HI21)) {
                if (delta < -(@as(i128, 1) << 32) or delta >= (@as(i128, 1) << 32)) return error.RelocationOverflow;
            }
            patchAdr(image, @intCast(place.offset), delta >> 12);
        },
        @backingInt(std.elf.R_AARCH64.ADD_ABS_LO12_NC) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            patchImm12(image, @intCast(place.offset), target.address + target.addend, 0);
        },
        @backingInt(std.elf.R_AARCH64.LDST8_ABS_LO12_NC),
        @backingInt(std.elf.R_AARCH64.LDST16_ABS_LO12_NC),
        @backingInt(std.elf.R_AARCH64.LDST32_ABS_LO12_NC),
        @backingInt(std.elf.R_AARCH64.LDST64_ABS_LO12_NC),
        @backingInt(std.elf.R_AARCH64.LDST128_ABS_LO12_NC),
        => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            const shift: u4 = switch (relocation_type) {
                @backingInt(std.elf.R_AARCH64.LDST8_ABS_LO12_NC) => 0,
                @backingInt(std.elf.R_AARCH64.LDST16_ABS_LO12_NC) => 1,
                @backingInt(std.elf.R_AARCH64.LDST32_ABS_LO12_NC) => 2,
                @backingInt(std.elf.R_AARCH64.LDST64_ABS_LO12_NC) => 3,
                @backingInt(std.elf.R_AARCH64.LDST128_ABS_LO12_NC) => 4,
                else => unreachable,
            };
            patchImm12(image, @intCast(place.offset), target.address + target.addend, shift);
        },
        @backingInt(std.elf.R_AARCH64.ADR_GOT_PAGE) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const slot = (try resolver.gotSlot(symbol_index)) orelse return false;
            const delta = pageOf(@as(i128, @intCast(slot)) + relocation.addend) - pageOf(@as(i128, @intCast(place.address)));
            if (delta < -(@as(i128, 1) << 32) or delta >= (@as(i128, 1) << 32)) return error.RelocationOverflow;
            patchAdr(image, @intCast(place.offset), delta >> 12);
        },
        @backingInt(std.elf.R_AARCH64.LD64_GOT_LO12_NC) => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const slot = (try resolver.gotSlot(symbol_index)) orelse return false;
            patchImm12(image, @intCast(place.offset), @as(i128, @intCast(slot)) + relocation.addend, 3);
        },
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G0),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G0_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G1),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G1_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G2),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G2_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G3),
        => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            try patchMovwUnsigned(image, @intCast(place.offset), relocation_type, target.address + target.addend);
        },
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G0),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G0_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G1),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G1_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G2),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G2_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G3),
        => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .address)) orelse return false;
            try patchMovwSigned(image, @intCast(place.offset), relocation_type, target.address + target.addend - @as(i128, @intCast(place.address)));
        },
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G2),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G1),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G1_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G0),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G0_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_ADD_TPREL_HI12),
        @backingInt(std.elf.R_AARCH64.TLSLE_ADD_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_ADD_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST8_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST8_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST16_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST16_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST32_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST32_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST64_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST64_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST128_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST128_TPREL_LO12_NC),
        => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .thread_offset)) orelse return false;
            const tcb_base: i128 = @intCast(format.alignForwardU64(16, @max(resolver.tlsAlignment(), 1)));
            const tpoff = tcb_base + target.address + target.addend;
            try patchTlsLe(image, @intCast(place.offset), relocation_type, tpoff);
        },
        @backingInt(std.elf.R_AARCH64.TLSIE_ADR_GOTTPREL_PAGE21),
        @backingInt(std.elf.R_AARCH64.TLSIE_LD64_GOTTPREL_LO12_NC),
        => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            if (resolver.isDynamicTls(symbol_index)) {
                const slot = (try resolver.tlsGotSlot(symbol_index)) orelse return false;
                if (relocation_type == @backingInt(std.elf.R_AARCH64.TLSIE_ADR_GOTTPREL_PAGE21)) {
                    const delta = pageOf(@as(i128, @intCast(slot)) + relocation.addend) - pageOf(@as(i128, @intCast(place.address)));
                    if (delta < -(@as(i128, 1) << 32) or delta >= (@as(i128, 1) << 32)) return error.RelocationOverflow;
                    patchAdr(image, @intCast(place.offset), delta >> 12);
                } else {
                    patchImm12(image, @intCast(place.offset), @as(i128, @intCast(slot)) + relocation.addend, 3);
                }
                return true;
            }
            const target = (try resolver.target(symbol_index, relocation, .thread_offset)) orelse return false;
            const tcb_base: i128 = @intCast(format.alignForwardU64(16, @max(resolver.tlsAlignment(), 1)));
            const tpoff = tcb_base + target.address + target.addend;
            if (tpoff < 0 or tpoff > std.math.maxInt(u32)) return error.RelocationOverflow;
            const value: u32 = @intCast(tpoff);
            const insn = readU32(image, @intCast(place.offset));
            const rd = insn & 0x1f;
            if (relocation_type == @backingInt(std.elf.R_AARCH64.TLSIE_ADR_GOTTPREL_PAGE21)) {
                writeU32(image, @intCast(place.offset), 0xd2a0_0000 | (((value >> 16) & 0xffff) << 5) | rd);
            } else {
                writeU32(image, @intCast(place.offset), 0xf280_0000 | ((value & 0xffff) << 5) | rd);
            }
        },
        @backingInt(std.elf.R_AARCH64.TLSDESC_ADR_PAGE21),
        @backingInt(std.elf.R_AARCH64.TLSDESC_CALL),
        => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            writeU32(image, @intCast(place.offset), 0xd503_201f);
        },
        @backingInt(std.elf.R_AARCH64.TLSDESC_LD64_LO12),
        @backingInt(std.elf.R_AARCH64.TLSDESC_ADD_LO12),
        => {
            const place = try checkedPlace(contribution_size, base_address, base_file_offset, relocation, 4);
            const target = (try resolver.target(symbol_index, relocation, .thread_offset)) orelse return false;
            const tcb_base: i128 = @intCast(format.alignForwardU64(16, @max(resolver.tlsAlignment(), 1)));
            const tpoff = tcb_base + target.address + target.addend;
            if (tpoff < 0 or tpoff > std.math.maxInt(u32)) return error.RelocationOverflow;
            const value: u32 = @intCast(tpoff);
            if (relocation_type == @backingInt(std.elf.R_AARCH64.TLSDESC_LD64_LO12)) {
                writeU32(image, @intCast(place.offset), 0xd2a0_0000 | (((value >> 16) & 0xffff) << 5));
            } else {
                writeU32(image, @intCast(place.offset), 0xf280_0000 | ((value & 0xffff) << 5));
            }
        },
        else => {
            std.debug.assert(!applicationSupported(relocation_type));
            return error.UnsupportedRelocation;
        },
    }
    return true;
}

const Place = struct {
    address: u64,
    offset: u64,
};

fn checkedPlace(
    contribution_size: u64,
    base_address: u64,
    base_file_offset: u64,
    relocation: Rela,
    write_size: u64,
) model.Error!Place {
    if (relocation.offset > contribution_size or
        write_size > contribution_size - relocation.offset) return error.InvalidRange;
    return .{
        .address = base_address + relocation.offset,
        .offset = base_file_offset + relocation.offset,
    };
}

pub fn pageOf(value: i128) i128 {
    return value & ~@as(i128, 0xfff);
}

pub fn patchAdr(image: []u8, offset: usize, imm: i128) void {
    const uval: u32 = @truncate(@as(u128, @bitCast(imm)));
    const immlo = uval & 0x3;
    const immhi = (uval >> 2) & 0x7ffff;
    const insn = readU32(image, offset);
    writeU32(image, offset, (insn & 0x9f00_001f) | (immlo << 29) | (immhi << 5));
}

pub fn patchImm12(image: []u8, offset: usize, value: i128, shift: u4) void {
    const low12: u32 = @as(u32, @truncate(@as(u128, @bitCast(value)))) & 0xfff;
    const scaled = low12 >> shift;
    const insn = readU32(image, offset);
    writeU32(image, offset, (insn & 0xffc0_03ff) | (scaled << 10));
}

fn patchMovwUnsigned(image: []u8, offset: usize, relocation_type: u32, value: i128) model.Error!void {
    const bits: u64 = @truncate(@as(u128, @bitCast(value)));
    const shift: u6 = switch (relocation_type) {
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G0) => blk: {
            if (value < 0 or value >= (@as(i128, 1) << 16)) return error.RelocationOverflow;
            break :blk 0;
        },
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G0_NC) => 0,
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G1) => blk: {
            if (value < 0 or value >= (@as(i128, 1) << 32)) return error.RelocationOverflow;
            break :blk 16;
        },
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G1_NC) => 16,
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G2) => blk: {
            if (value < 0 or value >= (@as(i128, 1) << 48)) return error.RelocationOverflow;
            break :blk 32;
        },
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G2_NC) => 32,
        @backingInt(std.elf.R_AARCH64.MOVW_UABS_G3) => 48,
        else => unreachable,
    };
    const imm16: u32 = @truncate((bits >> shift) & 0xffff);
    const insn = readU32(image, offset);
    writeU32(image, offset, (insn & 0xffe0_001f) | (imm16 << 5));
}

fn patchMovwSigned(image: []u8, offset: usize, relocation_type: u32, value: i128) model.Error!void {
    const shift: u6 = switch (relocation_type) {
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G0) => blk: {
            if (value < -(@as(i128, 1) << 16) or value >= (@as(i128, 1) << 16)) return error.RelocationOverflow;
            break :blk 0;
        },
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G0_NC) => 0,
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G1) => blk: {
            if (value < -(@as(i128, 1) << 32) or value >= (@as(i128, 1) << 32)) return error.RelocationOverflow;
            break :blk 16;
        },
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G1_NC) => 16,
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G2) => blk: {
            if (value < -(@as(i128, 1) << 48) or value >= (@as(i128, 1) << 48)) return error.RelocationOverflow;
            break :blk 32;
        },
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G2_NC) => 32,
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G3) => 48,
        else => unreachable,
    };
    const is_nc = switch (relocation_type) {
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G0_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G1_NC),
        @backingInt(std.elf.R_AARCH64.MOVW_PREL_G2_NC),
        => true,
        else => false,
    };
    var insn = readU32(image, offset);
    var encoded: u64 = @truncate(@as(u128, @bitCast(value)));
    if (!is_nc) {
        if (value < 0) {
            encoded = ~encoded;
            insn = (insn & ~@as(u32, 0x6000_0000)) | 0x0000_0000;
        } else {
            insn = (insn & ~@as(u32, 0x6000_0000)) | 0x4000_0000;
        }
    }
    const imm16: u32 = @truncate((encoded >> shift) & 0xffff);
    writeU32(image, offset, (insn & 0xffe0_001f) | (imm16 << 5));
}

fn patchTlsLe(image: []u8, offset: usize, relocation_type: u32, tpoff: i128) model.Error!void {
    switch (relocation_type) {
        @backingInt(std.elf.R_AARCH64.TLSLE_ADD_TPREL_HI12) => {
            if (tpoff < 0 or tpoff >= (@as(i128, 1) << 24)) return error.RelocationOverflow;
            const imm12: u32 = @intCast((tpoff >> 12) & 0xfff);
            const insn = readU32(image, offset);
            writeU32(image, offset, (insn & 0xffc0_03ff) | (imm12 << 10));
        },
        @backingInt(std.elf.R_AARCH64.TLSLE_ADD_TPREL_LO12) => {
            if (tpoff < 0 or tpoff >= (@as(i128, 1) << 12)) return error.RelocationOverflow;
            patchImm12(image, offset, tpoff, 0);
        },
        @backingInt(std.elf.R_AARCH64.TLSLE_ADD_TPREL_LO12_NC) => patchImm12(image, offset, tpoff, 0),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST8_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST16_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST32_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST64_TPREL_LO12),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST128_TPREL_LO12),
        => {
            if (tpoff < 0 or tpoff >= (@as(i128, 1) << 12)) return error.RelocationOverflow;
            const shift: u4 = switch (relocation_type) {
                @backingInt(std.elf.R_AARCH64.TLSLE_LDST8_TPREL_LO12) => 0,
                @backingInt(std.elf.R_AARCH64.TLSLE_LDST16_TPREL_LO12) => 1,
                @backingInt(std.elf.R_AARCH64.TLSLE_LDST32_TPREL_LO12) => 2,
                @backingInt(std.elf.R_AARCH64.TLSLE_LDST64_TPREL_LO12) => 3,
                @backingInt(std.elf.R_AARCH64.TLSLE_LDST128_TPREL_LO12) => 4,
                else => unreachable,
            };
            patchImm12(image, offset, tpoff, shift);
        },
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST8_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST16_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST32_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST64_TPREL_LO12_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_LDST128_TPREL_LO12_NC),
        => {
            const shift: u4 = switch (relocation_type) {
                @backingInt(std.elf.R_AARCH64.TLSLE_LDST8_TPREL_LO12_NC) => 0,
                @backingInt(std.elf.R_AARCH64.TLSLE_LDST16_TPREL_LO12_NC) => 1,
                @backingInt(std.elf.R_AARCH64.TLSLE_LDST32_TPREL_LO12_NC) => 2,
                @backingInt(std.elf.R_AARCH64.TLSLE_LDST64_TPREL_LO12_NC) => 3,
                @backingInt(std.elf.R_AARCH64.TLSLE_LDST128_TPREL_LO12_NC) => 4,
                else => unreachable,
            };
            patchImm12(image, offset, tpoff, shift);
        },
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G0),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G0_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G1),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G1_NC),
        @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G2),
        => {
            const mapped: u32 = switch (relocation_type) {
                @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G0) => @backingInt(std.elf.R_AARCH64.MOVW_UABS_G0),
                @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G0_NC) => @backingInt(std.elf.R_AARCH64.MOVW_UABS_G0_NC),
                @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G1) => @backingInt(std.elf.R_AARCH64.MOVW_UABS_G1),
                @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G1_NC) => @backingInt(std.elf.R_AARCH64.MOVW_UABS_G1_NC),
                @backingInt(std.elf.R_AARCH64.TLSLE_MOVW_TPREL_G2) => @backingInt(std.elf.R_AARCH64.MOVW_UABS_G2),
                else => unreachable,
            };
            try patchMovwUnsigned(image, offset, mapped, tpoff);
        },
        else => unreachable,
    }
}
