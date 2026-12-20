// Portions derived from tinygrad's NVIDIA metadata reader.
// Copyright (c) 2024, the tiny corp
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
// THE SOFTWARE.

const std = @import("std");
const qmd = @import("qmd.zig");

pub const max_parameters: usize = 512;
pub const max_constant_banks: usize = qmd.max_constant_banks;
pub const max_code_sections: usize = 64;
pub const max_reloc_sections: usize = 64;
pub const max_image_bytes: usize = 16 * 1024 * 1024;
pub const parameter_base_offset: u16 = 0x160;
pub const hopper_parameter_base_offset: u16 = 0x210;
pub const blackwell_parameter_base_offset: u16 = 0x380;

pub fn parameterBaseOffsetForSm(sm_version: u32) u16 {
    if (sm_version >= 100) return blackwell_parameter_base_offset;
    if (sm_version >= 90) return hopper_parameter_base_offset;
    return parameter_base_offset;
}
pub const code_section_align: u32 = 128;
pub const max_local_memory_per_thread: u32 = 0x00ff_ff00;

pub const Error = error{
    TruncatedHeader,
    InvalidElf,
    UnsupportedAbiVersion,
    UnsupportedArchitecture,
    InvalidSectionTable,
    InvalidSectionNames,
    SectionOutOfBounds,
    EntryNameTooLong,
    EntryNotFound,
    DuplicateEntry,
    InvalidExecutableSection,
    InvalidConstantSection,
    UnsupportedAllocatedSection,
    UnsupportedRelocation,
    InvalidSymbolTable,
    MissingFunctionSymbol,
    InvalidMetadata,
    MissingMetadata,
    UnsupportedLocalMemory,
    UnsupportedParameterCount,
    InvalidParameterLayout,
    OverlappingParameters,
    ImageTooLarge,
};

pub const Parameter = struct {
    offset: u16 = 0,
    size: u16 = 0,
};

pub const CodeSection = struct {
    section_index: u16 = 0,
    packed_offset: u32 = 0,
    bytes: []const u8 = &.{},
};

pub const RelocSection = struct {
    section_index: u16 = 0,
    target_section: u16 = 0,
    is_rela: bool = false,
    offset: u32 = 0,
    size: u32 = 0,
};

pub const SectionAddresses = struct {
    code_base: u64 = 0,
    global_init_base: u64 = 0,
    global_bss_base: u64 = 0,
    constant_bases: [max_constant_banks]u64 = @splat(0),
};

pub const RelocType = enum(u32) {
    r_cuda_32 = 1,
    r_cuda_64 = 2,
    r_cuda_g32 = 3,
    r_cuda_g64 = 4,
    r_cuda_pcrel_imm24_26 = 40,
    r_cuda_pcrel_imm24_23 = 41,
    r_cuda_abs32_32 = 55,
    r_cuda_abs32_lo_32 = 56,
    r_cuda_abs32_hi_32 = 57,
    r_cuda_abs47_34 = 58,
    r_cuda_abs16_32 = 59,
    r_cuda_abs24_32 = 60,
    r_cuda_const_field19_40 = 64,
    r_cuda_const_field21_38 = 66,
    r_cuda_32_lo = 70,
    r_cuda_32_hi = 71,
    r_cuda_unused_clear32 = 72,
    r_cuda_unused_clear64 = 73,
    r_cuda_abs24_40 = 74,
    r_cuda_abs55_16_34 = 75,
    r_cuda_8_0 = 76,
    r_cuda_8_8 = 77,
    r_cuda_8_16 = 78,
    r_cuda_8_24 = 79,
    r_cuda_8_32 = 80,
    r_cuda_8_40 = 81,
    r_cuda_8_48 = 82,
    r_cuda_8_56 = 83,
    r_cuda_g8_0 = 84,
    r_cuda_g8_8 = 85,
    r_cuda_g8_16 = 86,
    r_cuda_g8_24 = 87,
    r_cuda_g8_32 = 88,
    r_cuda_g8_40 = 89,
    r_cuda_g8_48 = 90,
    r_cuda_g8_56 = 91,
    r_cuda_const_field22_37 = 115,

    pub fn fromRaw(raw: u32) ?RelocType {
        return switch (raw) {
            1 => .r_cuda_32,
            2 => .r_cuda_64,
            3 => .r_cuda_g32,
            4 => .r_cuda_g64,
            40 => .r_cuda_pcrel_imm24_26,
            41 => .r_cuda_pcrel_imm24_23,
            55 => .r_cuda_abs32_32,
            56 => .r_cuda_abs32_lo_32,
            57 => .r_cuda_abs32_hi_32,
            58 => .r_cuda_abs47_34,
            59 => .r_cuda_abs16_32,
            60 => .r_cuda_abs24_32,
            64 => .r_cuda_const_field19_40,
            66 => .r_cuda_const_field21_38,
            70 => .r_cuda_32_lo,
            71 => .r_cuda_32_hi,
            72 => .r_cuda_unused_clear32,
            73 => .r_cuda_unused_clear64,
            74 => .r_cuda_abs24_40,
            75 => .r_cuda_abs55_16_34,
            76 => .r_cuda_8_0,
            77 => .r_cuda_8_8,
            78 => .r_cuda_8_16,
            79 => .r_cuda_8_24,
            80 => .r_cuda_8_32,
            81 => .r_cuda_8_40,
            82 => .r_cuda_8_48,
            83 => .r_cuda_8_56,
            84 => .r_cuda_g8_0,
            85 => .r_cuda_g8_8,
            86 => .r_cuda_g8_16,
            87 => .r_cuda_g8_24,
            88 => .r_cuda_g8_32,
            89 => .r_cuda_g8_40,
            90 => .r_cuda_g8_48,
            91 => .r_cuda_g8_56,
            115 => .r_cuda_const_field22_37,
            else => null,
        };
    }

    pub fn byteWidth(self: RelocType) usize {
        return switch (self) {
            .r_cuda_8_0,
            .r_cuda_8_8,
            .r_cuda_8_16,
            .r_cuda_8_24,
            .r_cuda_8_32,
            .r_cuda_8_40,
            .r_cuda_8_48,
            .r_cuda_8_56,
            .r_cuda_g8_0,
            .r_cuda_g8_8,
            .r_cuda_g8_16,
            .r_cuda_g8_24,
            .r_cuda_g8_32,
            .r_cuda_g8_40,
            .r_cuda_g8_48,
            .r_cuda_g8_56,
            => 1,
            .r_cuda_32,
            .r_cuda_g32,
            .r_cuda_32_lo,
            .r_cuda_32_hi,
            .r_cuda_unused_clear32,
            => 4,
            .r_cuda_64,
            .r_cuda_g64,
            .r_cuda_unused_clear64,
            .r_cuda_pcrel_imm24_26,
            .r_cuda_pcrel_imm24_23,
            => 8,
            .r_cuda_abs32_32,
            .r_cuda_abs32_lo_32,
            .r_cuda_abs32_hi_32,
            .r_cuda_abs47_34,
            .r_cuda_abs16_32,
            .r_cuda_abs24_32,
            .r_cuda_abs24_40,
            .r_cuda_abs55_16_34,
            .r_cuda_const_field19_40,
            .r_cuda_const_field21_38,
            .r_cuda_const_field22_37,
            => 16,
        };
    }

    pub fn requiredAlign(self: RelocType) usize {
        return switch (self) {
            .r_cuda_abs32_32,
            .r_cuda_abs32_lo_32,
            .r_cuda_abs32_hi_32,
            .r_cuda_abs47_34,
            .r_cuda_abs16_32,
            .r_cuda_abs24_32,
            .r_cuda_abs24_40,
            .r_cuda_abs55_16_34,
            .r_cuda_const_field19_40,
            .r_cuda_const_field21_38,
            .r_cuda_const_field22_37,
            => 16,
            .r_cuda_pcrel_imm24_26,
            .r_cuda_pcrel_imm24_23,
            => 8,
            else => 1,
        };
    }

    pub fn isConstantField(self: RelocType) bool {
        return self == .r_cuda_const_field19_40 or
            self == .r_cuda_const_field21_38 or
            self == .r_cuda_const_field22_37;
    }

    pub fn isUnusedClear(self: RelocType) bool {
        return self == .r_cuda_unused_clear32 or self == .r_cuda_unused_clear64;
    }

    pub fn isPcrel(self: RelocType) bool {
        return self == .r_cuda_pcrel_imm24_26 or self == .r_cuda_pcrel_imm24_23;
    }
};

pub const KernelImage = struct {
    sm_version: u32,
    abi_version: u8,
    elf_image: []const u8 = &.{},
    symtab_offset: u32 = 0,
    symtab_count: u32 = 0,
    code: []const u8,
    total_code_bytes: u32 = 0,
    code_section_count: u16 = 0,
    code_sections: [max_code_sections]CodeSection = @splat(.{}),
    constant_banks: [max_constant_banks]?[]const u8 = @splat(null),
    constant_section_indices: [max_constant_banks]?u16 = @splat(null),
    global_init: ?[]const u8 = null,
    global_init_section: ?u16 = null,
    global_bss_bytes: u32 = 0,
    global_bss_section: ?u16 = null,
    reloc_section_count: u16 = 0,
    reloc_sections: [max_reloc_sections]RelocSection = @splat(.{}),
    relocation_count: u32 = 0,
    registers: u32,
    barriers: u8,
    static_shared_bytes: u32,
    frame_size: u32,
    min_stack_size: u32,
    crs_stack_size: u32 = 0,
    max_callee_frame_size: u32 = 0,
    has_device_calls: bool = false,
    local_memory_bytes: u32,
    parameter_offset: u16,
    parameter_size: u16,
    parameter_count: u32,
    parameters: [max_parameters]Parameter = @splat(.{}),

    pub fn constants0(self: *const KernelImage) []const u8 {
        return self.constant_banks[0].?;
    }

    pub fn maxThreadsPerBlock(self: *const KernelImage) u32 {
        const reg_granule = (self.registers * 32 + 255) & ~@as(u32, 255);
        if (reg_granule == 0) return 0;
        const raw = (65536 / reg_granule / 4) * 128;
        return @min(raw, 1024);
    }

    pub fn requiredLocalMemoryPerThread(self: *const KernelImage, default_call_stack_bytes: u32) Error!u32 {
        if (self.local_memory_bytes == 0 and
            self.frame_size == 0 and
            self.min_stack_size == 0 and
            self.crs_stack_size == 0 and
            self.max_callee_frame_size == 0 and
            !self.has_device_calls)
        {
            return 0;
        }
        const static_local = alignUpU32(self.local_memory_bytes, 16) orelse return error.UnsupportedLocalMemory;
        const combined_frames = std.math.add(u32, self.frame_size, self.max_callee_frame_size) catch return error.UnsupportedLocalMemory;
        var stack: u32 = @max(combined_frames, self.min_stack_size);
        if (self.has_device_calls) {
            stack = @max(stack, default_call_stack_bytes);
        }
        const stack_plus_crs = std.math.add(u32, stack, self.crs_stack_size) catch return error.UnsupportedLocalMemory;
        const aligned_stack = alignUpU32(stack_plus_crs, 16) orelse return error.UnsupportedLocalMemory;
        const total = std.math.add(u32, static_local, aligned_stack) catch return error.UnsupportedLocalMemory;
        const final_bytes = alignUpU32(total, 16) orelse return error.UnsupportedLocalMemory;
        if (final_bytes > max_local_memory_per_thread) return error.UnsupportedLocalMemory;
        return final_bytes;
    }

    pub fn hasRelocationsForSection(self: *const KernelImage, target_section: u16) bool {
        for (self.reloc_sections[0..self.reloc_section_count]) |rs| {
            if (rs.target_section == target_section) return true;
        }
        return false;
    }

    pub fn applySectionRelocations(
        self: *const KernelImage,
        target_section: u16,
        source_bytes: []const u8,
        chunk_offset: usize,
        chunk: []u8,
        addrs: SectionAddresses,
    ) Error!void {
        if (self.reloc_section_count > max_reloc_sections) return error.UnsupportedRelocation;
        const chunk_end = std.math.add(usize, chunk_offset, chunk.len) catch return error.UnsupportedRelocation;
        for (self.reloc_sections[0..self.reloc_section_count]) |rs| {
            if (rs.target_section != target_section) continue;
            const entry_size: usize = if (rs.is_rela) elf64_rela_size else elf64_rel_size;
            if (!within(self.elf_image.len, rs.offset, rs.size) or (rs.size % entry_size) != 0) {
                return error.UnsupportedRelocation;
            }
            var pos: usize = rs.offset;
            const end: usize = @as(usize, rs.offset) + @as(usize, rs.size);
            while (pos < end) : (pos += entry_size) {
                const r_offset_u64 = readInt(u64, self.elf_image, pos);
                const r_info = readInt(u64, self.elf_image, pos + 8);
                const r_addend: i64 = if (rs.is_rela) readInt(i64, self.elf_image, pos + 16) else 0;
                const r_type = RelocType.fromRaw(@truncate(r_info)) orelse return error.UnsupportedRelocation;
                const r_sym: u32 = @truncate(r_info >> 32);

                const r_offset = std.math.cast(usize, r_offset_u64) orelse return error.UnsupportedRelocation;
                const width = r_type.byteWidth();
                const r_end = std.math.add(usize, r_offset, width) catch return error.UnsupportedRelocation;
                if (r_end <= chunk_offset or r_offset >= chunk_end) continue;
                if (r_end > source_bytes.len) return error.UnsupportedRelocation;

                var patch_buf: [16]u8 = @splat(0);
                for (0..width) |b| {
                    const abs_i = r_offset + b;
                    if (abs_i >= chunk_offset and abs_i < chunk_end) {
                        patch_buf[b] = chunk[abs_i - chunk_offset];
                    } else {
                        patch_buf[b] = source_bytes[abs_i];
                    }
                }

                const resolved = try self.resolveSymbolAddress(r_sym, r_type, addrs);
                const target_pc_base = self.sectionBaseAddress(target_section, addrs) orelse 0;
                const pc_va = target_pc_base + r_offset_u64;
                try applyRelocToBytes(
                    patch_buf[0..width],
                    r_type,
                    rs.is_rela,
                    resolved,
                    r_addend,
                    pc_va,
                );

                for (0..width) |b| {
                    const abs_i = r_offset + b;
                    if (abs_i >= chunk_offset and abs_i < chunk_end) {
                        chunk[abs_i - chunk_offset] = patch_buf[b];
                    }
                }
            }
        }
    }

    const ResolvedSymbol = struct {
        address: u64 = 0,
        const_bank: ?u3 = null,
        section_offset: u64 = 0,
    };

    fn resolveSymbolAddress(
        self: *const KernelImage,
        sym_index: u32,
        r_type: RelocType,
        addrs: SectionAddresses,
    ) Error!ResolvedSymbol {
        if (r_type.isUnusedClear()) return .{};
        if (sym_index == 0 or sym_index >= self.symtab_count) return error.UnsupportedRelocation;
        const off = @as(usize, self.symtab_offset) + @as(usize, sym_index) * elf64_sym_size;
        if (!within(self.elf_image.len, off, elf64_sym_size)) return error.UnsupportedRelocation;
        const st_shndx = readInt(u16, self.elf_image, off + 6);
        const st_value = readInt(u64, self.elf_image, off + 8);

        for (self.code_sections[0..self.code_section_count]) |cs| {
            if (cs.section_index == st_shndx) {
                return .{
                    .address = addrs.code_base + @as(u64, cs.packed_offset) + st_value,
                    .section_offset = st_value,
                };
            }
        }
        if (self.global_init_section) |gis| {
            if (st_shndx == gis) {
                return .{
                    .address = addrs.global_init_base + st_value,
                    .section_offset = st_value,
                };
            }
        }
        if (self.global_bss_section) |gbs| {
            if (st_shndx == gbs) {
                return .{
                    .address = addrs.global_bss_base + st_value,
                    .section_offset = st_value,
                };
            }
        }
        for (self.constant_section_indices, 0..) |maybe_idx, bank_i| {
            if (maybe_idx) |idx| {
                if (st_shndx == idx) {
                    return .{
                        .address = addrs.constant_bases[bank_i] + st_value,
                        .const_bank = @intCast(bank_i),
                        .section_offset = st_value,
                    };
                }
            }
        }
        return error.UnsupportedRelocation;
    }

    fn sectionBaseAddress(self: *const KernelImage, shndx: u16, addrs: SectionAddresses) ?u64 {
        for (self.code_sections[0..self.code_section_count]) |cs| {
            if (cs.section_index == shndx) return addrs.code_base + @as(u64, cs.packed_offset);
        }
        if (self.global_init_section) |gis| {
            if (shndx == gis) return addrs.global_init_base;
        }
        if (self.global_bss_section) |gbs| {
            if (shndx == gbs) return addrs.global_bss_base;
        }
        for (self.constant_section_indices, 0..) |maybe_idx, bank_i| {
            if (maybe_idx) |idx| {
                if (shndx == idx) return addrs.constant_bases[bank_i];
            }
        }
        return null;
    }
};

const em_cuda: u16 = 190;
const et_exec: u16 = 2;
const elfclass64: u8 = 2;
const elfdata2lsb: u8 = 1;
const ev_current: u8 = 1;
const elfosabi_cuda: u8 = 0x41;
const cuda_abi_v8: u8 = 8;

const sht_progbits: u32 = 1;
const sht_symtab: u32 = 2;
const sht_strtab: u32 = 3;
const sht_rela: u32 = 4;
const sht_nobits: u32 = 8;
const sht_rel: u32 = 9;

const shf_alloc: u64 = 0x2;
const shf_execinstr: u64 = 0x4;

const stt_func: u8 = 2;

const eifmt_nval: u8 = 1;
const eifmt_bval: u8 = 2;
const eifmt_hval: u8 = 3;
const eifmt_sval: u8 = 4;

const eiattr_param_cbank: u8 = 0x0a;
const eiattr_frame_size: u8 = 0x11;
const eiattr_min_stack_size: u8 = 0x12;
const eiattr_kparam_info: u8 = 0x17;
const eiattr_crs_stack_size: u8 = 0x1e;
const eiattr_max_stack_size: u8 = 0x23;
const eiattr_regcount: u8 = 0x2f;
const eiattr_num_barriers: u8 = 0x4c;

const elf64_ehdr_size: usize = 64;
const elf64_shdr_size: usize = 64;
const elf64_sym_size: usize = 24;
const elf64_rel_size: usize = 16;
const elf64_rela_size: usize = 24;

const SectionHeader = struct {
    sh_name: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
};

const ElfHeader = struct {
    abi_version: u8,
    sm_version: u32,
    shoff: u64,
    shnum: u16,
    shstrndx: u16,
};

pub fn inspectSm(image: []const u8) Error!u32 {
    const header = try parseHeader(image);
    return header.sm_version;
}

pub fn parse(image: []const u8, entry: []const u8) Error!KernelImage {
    if (image.len == 0 or image.len > max_image_bytes) return error.ImageTooLarge;
    if (entry.len == 0 or entry.len >= 220) return error.EntryNameTooLong;
    const header = try parseHeader(image);

    const strings_hdr = readSectionHeader(image, header.shoff, header.shstrndx);
    if (strings_hdr.sh_type != sht_strtab or !within(image.len, strings_hdr.sh_offset, strings_hdr.sh_size)) {
        return error.InvalidSectionNames;
    }
    const strings = image[@intCast(strings_hdr.sh_offset)..][0..@intCast(strings_hdr.sh_size)];

    var text_name_buf: [256]u8 = undefined;
    var info_name_buf: [256]u8 = undefined;
    var shared_name_buf: [256]u8 = undefined;
    var local_name_buf: [256]u8 = undefined;
    const text_name = std.fmt.bufPrint(&text_name_buf, ".text.{s}", .{entry}) catch return error.EntryNameTooLong;
    const info_name = std.fmt.bufPrint(&info_name_buf, ".nv.info.{s}", .{entry}) catch return error.EntryNameTooLong;
    const shared_name = std.fmt.bufPrint(&shared_name_buf, ".nv.shared.{s}", .{entry}) catch return error.EntryNameTooLong;
    const local_name = std.fmt.bufPrint(&local_name_buf, ".nv.local.{s}", .{entry}) catch return error.EntryNameTooLong;

    var text_index: ?u16 = null;
    var info_index: ?u16 = null;
    var code_slice: ?[]const u8 = null;
    var constant_banks: [max_constant_banks]?[]const u8 = @splat(null);
    var constant_indices: [max_constant_banks]?u16 = @splat(null);
    var global_init: ?[]const u8 = null;
    var global_init_section: ?u16 = null;
    var global_bss_bytes: u32 = 0;
    var global_bss_section: ?u16 = null;
    var static_shared_bytes: u32 = 0;
    var found_shared = false;
    var local_memory_bytes: u32 = 0;
    var found_local = false;

    for (0..header.shnum) |i| {
        const s = readSectionHeader(image, header.shoff, i);
        if (s.sh_type != sht_nobits and !within(image.len, s.sh_offset, s.sh_size)) {
            return error.SectionOutOfBounds;
        }
        const name = try readSectionName(strings, s.sh_name);

        if (std.mem.eql(u8, name, text_name)) {
            if (text_index != null or s.sh_type != sht_progbits or (s.sh_flags & shf_execinstr) == 0 or s.sh_size == 0 or (s.sh_size % 16) != 0) {
                return error.InvalidExecutableSection;
            }
            text_index = @intCast(i);
            code_slice = image[@intCast(s.sh_offset)..][0..@intCast(s.sh_size)];
        } else if (std.mem.eql(u8, name, shared_name)) {
            if (found_shared or s.sh_type != sht_nobits) return error.UnsupportedAllocatedSection;
            static_shared_bytes = std.math.cast(u32, s.sh_size) orelse return error.UnsupportedAllocatedSection;
            found_shared = true;
        } else if (std.mem.eql(u8, name, local_name)) {
            if (found_local or s.sh_type != sht_nobits) return error.UnsupportedAllocatedSection;
            local_memory_bytes = std.math.cast(u32, s.sh_size) orelse return error.UnsupportedLocalMemory;
            found_local = true;
        } else if (std.mem.eql(u8, name, ".nv.global.init")) {
            if (global_init_section != null or s.sh_type != sht_progbits) return error.UnsupportedAllocatedSection;
            global_init = image[@intCast(s.sh_offset)..][0..@intCast(s.sh_size)];
            global_init_section = @intCast(i);
        } else if (std.mem.eql(u8, name, ".nv.global")) {
            if (global_bss_section != null or s.sh_type != sht_nobits) return error.UnsupportedAllocatedSection;
            global_bss_bytes = std.math.cast(u32, s.sh_size) orelse return error.UnsupportedAllocatedSection;
            global_bss_section = @intCast(i);
        } else if (matchConstantBank(name, entry)) |bank| {
            if (constant_banks[bank] != null or s.sh_type != sht_progbits) return error.InvalidConstantSection;
            constant_banks[bank] = image[@intCast(s.sh_offset)..][0..@intCast(s.sh_size)];
            constant_indices[bank] = @intCast(i);
        } else if ((s.sh_flags & shf_alloc) != 0) {
            if (!isOtherEntryAllocSection(name, entry)) {
                return error.UnsupportedAllocatedSection;
            }
        }

        if (std.mem.eql(u8, name, info_name)) {
            if (info_index != null) return error.DuplicateEntry;
            info_index = @intCast(i);
        }
    }

    const expected_param_base = parameterBaseOffsetForSm(header.sm_version);
    const active_text_index = text_index orelse return error.EntryNotFound;
    const active_info_index = info_index orelse return error.EntryNotFound;
    const bank0 = constant_banks[0] orelse return error.InvalidConstantSection;
    if (bank0.len < expected_param_base or bank0.len > 0x1_0000) return error.InvalidConstantSection;

    const text_hdr = readSectionHeader(image, header.shoff, active_text_index);
    if (text_hdr.sh_link >= header.shnum) return error.InvalidSymbolTable;
    const symtab_hdr = readSectionHeader(image, header.shoff, text_hdr.sh_link);
    if (symtab_hdr.sh_type != sht_symtab or
        symtab_hdr.sh_entsize != elf64_sym_size or
        (symtab_hdr.sh_size % elf64_sym_size) != 0 or
        symtab_hdr.sh_link >= header.shnum)
    {
        return error.InvalidSymbolTable;
    }
    const sym_strtab_hdr = readSectionHeader(image, header.shoff, symtab_hdr.sh_link);
    if (sym_strtab_hdr.sh_type != sht_strtab or !within(image.len, sym_strtab_hdr.sh_offset, sym_strtab_hdr.sh_size)) {
        return error.InvalidSymbolTable;
    }
    const sym_strings = image[@intCast(sym_strtab_hdr.sh_offset)..][0..@intCast(sym_strtab_hdr.sh_size)];

    var symbol_index: ?u32 = null;
    var extra_entry_funcs: bool = false;
    const sym_count: usize = @intCast(symtab_hdr.sh_size / elf64_sym_size);
    const symtab_base: usize = @intCast(symtab_hdr.sh_offset);
    for (0..sym_count) |sym_i| {
        const off = symtab_base + sym_i * elf64_sym_size;
        const st_name = readInt(u32, image, off + 0);
        const st_info = image[off + 4];
        const st_shndx = readInt(u16, image, off + 6);
        const st_value = readInt(u64, image, off + 8);
        const st_size = readInt(u64, image, off + 16);
        if (st_shndx == active_text_index and (st_info & 0xf) == stt_func) {
            const sym_name = readSectionName(sym_strings, st_name) catch return error.InvalidSymbolTable;
            if (std.mem.eql(u8, sym_name, entry)) {
                if (symbol_index != null or st_value != 0 or st_size == 0 or st_size > code_slice.?.len) {
                    return error.InvalidExecutableSection;
                }
                symbol_index = @intCast(sym_i);
            } else {
                if (!within(code_slice.?.len, st_value, st_size)) {
                    return error.InvalidExecutableSection;
                }
                extra_entry_funcs = true;
            }
        }
    }
    const active_symbol_index = symbol_index orelse return error.MissingFunctionSymbol;

    var code_sections: [max_code_sections]CodeSection = @splat(.{});
    var code_section_count: u16 = 1;
    const entry_code_len = std.math.cast(u32, code_slice.?.len) orelse return error.InvalidExecutableSection;
    code_sections[0] = .{
        .section_index = active_text_index,
        .packed_offset = 0,
        .bytes = code_slice.?,
    };
    var total_code_bytes: u32 = entry_code_len;
    var has_device_calls: bool = extra_entry_funcs;

    var added_new_code = true;
    while (added_new_code) {
        added_new_code = false;
        for (0..header.shnum) |i| {
            const s = readSectionHeader(image, header.shoff, i);
            if (s.sh_type != sht_rel and s.sh_type != sht_rela) continue;
            if (s.sh_info >= header.shnum) return error.UnsupportedRelocation;
            const target_shndx: u16 = @intCast(s.sh_info);
            if (!isActiveLoadedSection(
                target_shndx,
                code_sections[0..code_section_count],
                constant_indices,
                global_init_section,
                global_bss_section,
            )) continue;

            const is_rela = s.sh_type == sht_rela;
            const entsize: usize = if (is_rela) elf64_rela_size else elf64_rel_size;
            if (s.sh_entsize != entsize or (s.sh_size % entsize) != 0) return error.UnsupportedRelocation;
            if (s.sh_link != text_hdr.sh_link) return error.UnsupportedRelocation;

            var pos: usize = @intCast(s.sh_offset);
            const end: usize = pos + @as(usize, @intCast(s.sh_size));
            while (pos < end) : (pos += entsize) {
                const r_info = readInt(u64, image, pos + 8);
                const r_type = RelocType.fromRaw(@truncate(r_info)) orelse return error.UnsupportedRelocation;
                if (r_type.isUnusedClear()) continue;
                const r_sym: u32 = @truncate(r_info >> 32);
                if (r_sym == 0 or r_sym >= sym_count) return error.UnsupportedRelocation;
                const sym_off = symtab_base + @as(usize, r_sym) * elf64_sym_size;
                const st_shndx = readInt(u16, image, sym_off + 6);
                if (st_shndx == 0 or st_shndx >= header.shnum) return error.UnsupportedRelocation;

                if (!isActiveLoadedSection(
                    st_shndx,
                    code_sections[0..code_section_count],
                    constant_indices,
                    global_init_section,
                    global_bss_section,
                )) {
                    const sym_sec = readSectionHeader(image, header.shoff, st_shndx);
                    const sym_sec_name = try readSectionName(strings, sym_sec.sh_name);
                    if (!std.mem.startsWith(u8, sym_sec_name, ".text.") or
                        sym_sec.sh_type != sht_progbits or
                        (sym_sec.sh_flags & shf_execinstr) == 0 or
                        sym_sec.sh_size == 0 or
                        (sym_sec.sh_size % 16) != 0)
                    {
                        return error.UnsupportedRelocation;
                    }
                    if (code_section_count >= max_code_sections) return error.UnsupportedRelocation;
                    const aligned_off = alignUpU32(total_code_bytes, code_section_align) orelse return error.InvalidExecutableSection;
                    const sec_len = std.math.cast(u32, sym_sec.sh_size) orelse return error.InvalidExecutableSection;
                    const next_total = std.math.add(u32, aligned_off, sec_len) catch return error.InvalidExecutableSection;
                    code_sections[code_section_count] = .{
                        .section_index = st_shndx,
                        .packed_offset = aligned_off,
                        .bytes = image[@intCast(sym_sec.sh_offset)..][0..sec_len],
                    };
                    code_section_count += 1;
                    total_code_bytes = next_total;
                    has_device_calls = true;
                    added_new_code = true;
                }
            }
        }
    }

    var reloc_sections: [max_reloc_sections]RelocSection = @splat(.{});
    var reloc_section_count: u16 = 0;
    var relocation_count: u32 = 0;

    for (0..header.shnum) |i| {
        const s = readSectionHeader(image, header.shoff, i);
        if (s.sh_type != sht_rel and s.sh_type != sht_rela) continue;
        if (s.sh_info >= header.shnum) return error.UnsupportedRelocation;
        const target_shndx: u16 = @intCast(s.sh_info);
        const target_hdr = readSectionHeader(image, header.shoff, target_shndx);
        const target_name = try readSectionName(strings, target_hdr.sh_name);

        if (!isActiveLoadedSection(
            target_shndx,
            code_sections[0..code_section_count],
            constant_indices,
            global_init_section,
            global_bss_section,
        )) {
            if ((target_hdr.sh_flags & shf_alloc) != 0 and !isOtherEntryAllocSection(target_name, entry)) {
                return error.UnsupportedRelocation;
            }
            continue;
        }
        if (target_hdr.sh_type == sht_nobits) return error.UnsupportedRelocation;

        const is_rela = s.sh_type == sht_rela;
        const entsize: usize = if (is_rela) elf64_rela_size else elf64_rel_size;
        if (s.sh_entsize != entsize or (s.sh_size % entsize) != 0) return error.UnsupportedRelocation;
        if (s.sh_link != text_hdr.sh_link) return error.UnsupportedRelocation;
        if (reloc_section_count >= max_reloc_sections) return error.UnsupportedRelocation;

        var pos: usize = @intCast(s.sh_offset);
        const end: usize = pos + @as(usize, @intCast(s.sh_size));
        while (pos < end) : (pos += entsize) {
            const r_offset = readInt(u64, image, pos);
            const r_info = readInt(u64, image, pos + 8);
            const r_type = RelocType.fromRaw(@truncate(r_info)) orelse return error.UnsupportedRelocation;
            const r_sym: u32 = @truncate(r_info >> 32);

            const req_align = r_type.requiredAlign();
            if ((r_offset % req_align) != 0 or !within(@intCast(target_hdr.sh_size), r_offset, r_type.byteWidth())) {
                return error.UnsupportedRelocation;
            }

            if (!r_type.isUnusedClear()) {
                if (r_sym == 0 or r_sym >= sym_count) return error.UnsupportedRelocation;
                const sym_off = symtab_base + @as(usize, r_sym) * elf64_sym_size;
                const st_shndx = readInt(u16, image, sym_off + 6);
                const st_value = readInt(u64, image, sym_off + 8);
                if (!isActiveLoadedSection(
                    st_shndx,
                    code_sections[0..code_section_count],
                    constant_indices,
                    global_init_section,
                    global_bss_section,
                )) {
                    return error.UnsupportedRelocation;
                }
                const sym_sec_hdr = readSectionHeader(image, header.shoff, st_shndx);
                if (sym_sec_hdr.sh_size == 0 or st_value > sym_sec_hdr.sh_size) return error.UnsupportedRelocation;
                if (constant_indices[0]) |c0| {
                    if (st_shndx == c0 and !r_type.isConstantField() and r_type != .r_cuda_abs16_32) {
                        return error.UnsupportedRelocation;
                    }
                }
                if (r_type.isConstantField() and !isConstantSection(st_shndx, constant_indices)) {
                    return error.UnsupportedRelocation;
                }
                if (r_type.isPcrel() and (!isCodeSection(st_shndx, code_sections[0..code_section_count]) or
                    !isCodeSection(target_shndx, code_sections[0..code_section_count])))
                {
                    return error.UnsupportedRelocation;
                }
            }
            relocation_count = std.math.add(u32, relocation_count, 1) catch return error.UnsupportedRelocation;
        }

        reloc_sections[reloc_section_count] = .{
            .section_index = @intCast(i),
            .target_section = target_shndx,
            .is_rela = is_rela,
            .offset = @intCast(s.sh_offset),
            .size = @intCast(s.sh_size),
        };
        reloc_section_count += 1;
    }

    var found_parameters = false;
    var found_registers = false;
    var registers: u32 = 0;
    var barriers: u8 = 1;
    var frame_size: u32 = 0;
    var min_stack_size: u32 = 0;
    var crs_stack_size: u32 = 0;
    var max_callee_frame_size: u32 = 0;
    var parameter_offset: u16 = expected_param_base;
    var parameter_size: u16 = 0;
    var parameter_count: u32 = 0;
    var parameters: [max_parameters]Parameter = @splat(.{});

    for (0..header.shnum) |i| {
        const s = readSectionHeader(image, header.shoff, i);
        const name = try readSectionName(strings, s.sh_name);
        const is_entry_info = (i == active_info_index);
        const is_global_info = std.mem.eql(u8, name, ".nv.info");
        if (!is_entry_info and !is_global_info) continue;
        if (s.sh_type == sht_nobits) return error.InvalidMetadata;

        const base: usize = @intCast(s.sh_offset);
        const end: usize = base + @as(usize, @intCast(s.sh_size));
        var cursor: usize = base;
        while (cursor < end) {
            if (end - cursor < 4) return error.InvalidMetadata;
            const format = image[cursor];
            const attribute = image[cursor + 1];
            if (format < eifmt_nval or format > eifmt_sval) return error.InvalidMetadata;
            const payload_size: usize = if (format == eifmt_sval) readInt(u16, image, cursor + 2) else 0;
            if (payload_size > end - cursor - 4) return error.InvalidMetadata;

            if (is_entry_info and attribute == eiattr_param_cbank) {
                if (format != eifmt_sval or payload_size != 8 or found_parameters) return error.InvalidMetadata;
                parameter_offset = readInt(u16, image, cursor + 8);
                parameter_size = readInt(u16, image, cursor + 10);
                found_parameters = true;
            } else if (is_entry_info and attribute == eiattr_kparam_info) {
                if (format != eifmt_sval or payload_size != 12) return error.InvalidMetadata;
                const ordinal = readInt(u16, image, cursor + 8);
                if (ordinal >= max_parameters) return error.UnsupportedParameterCount;
                if (parameters[ordinal].size != 0) return error.InvalidParameterLayout;
                const param_off = readInt(u16, image, cursor + 10);
                const param_size: u16 = @intCast((readInt(u32, image, cursor + 12) >> 18) & 0x3fff);
                if (param_size == 0) return error.InvalidParameterLayout;
                parameters[ordinal] = .{ .offset = param_off, .size = param_size };
                parameter_count += 1;
            } else if (is_entry_info and attribute == eiattr_num_barriers) {
                if (format == eifmt_bval) {
                    const v = image[cursor + 2];
                    if (v > 16) return error.InvalidMetadata;
                    barriers = @max(barriers, v);
                } else if (format == eifmt_hval) {
                    const v = readInt(u16, image, cursor + 2);
                    if (v > 16) return error.InvalidMetadata;
                    barriers = @max(barriers, @as(u8, @intCast(v)));
                } else {
                    return error.InvalidMetadata;
                }
            } else if (is_entry_info and attribute == eiattr_crs_stack_size) {
                if (format != eifmt_sval or payload_size != 4) return error.InvalidMetadata;
                crs_stack_size = @max(crs_stack_size, readInt(u32, image, cursor + 4));
                has_device_calls = true;
            } else if (is_entry_info and attribute == eiattr_max_stack_size) {
                if (format != eifmt_sval or payload_size != 4) return error.InvalidMetadata;
                min_stack_size = @max(min_stack_size, readInt(u32, image, cursor + 4));
            } else if (is_global_info and (attribute == eiattr_regcount or attribute == eiattr_frame_size or attribute == eiattr_min_stack_size)) {
                if (format != eifmt_sval or payload_size != 8) return error.InvalidMetadata;
                const fn_sym = readInt(u32, image, cursor + 4);
                const value = readInt(u32, image, cursor + 8);
                if (fn_sym == active_symbol_index) {
                    if (attribute == eiattr_regcount) {
                        if (found_registers or value == 0 or value > 255) return error.InvalidMetadata;
                        registers = value;
                        found_registers = true;
                    } else if (attribute == eiattr_frame_size) {
                        frame_size = @max(frame_size, value);
                    } else if (attribute == eiattr_min_stack_size) {
                        min_stack_size = @max(min_stack_size, value);
                    }
                } else if (fn_sym < sym_count and (attribute == eiattr_frame_size or attribute == eiattr_min_stack_size)) {
                    const sym_off = symtab_base + @as(usize, fn_sym) * elf64_sym_size;
                    const sym_shndx = readInt(u16, image, sym_off + 6);
                    if (isCodeSection(sym_shndx, code_sections[0..code_section_count])) {
                        max_callee_frame_size = @max(max_callee_frame_size, value);
                    }
                }
            }

            cursor += 4 + payload_size;
        }
    }

    if (!found_registers) return error.MissingMetadata;
    if (parameter_count != 0 and !found_parameters) return error.MissingMetadata;
    if (parameter_offset != expected_param_base or !within(bank0.len, parameter_offset, parameter_size)) {
        return error.InvalidParameterLayout;
    }

    for (0..parameter_count) |i| {
        const param = parameters[i];
        if (param.size == 0 or !within(parameter_size, param.offset, param.size)) {
            return error.InvalidParameterLayout;
        }
        for (0..i) |j| {
            const other = parameters[j];
            const no_overlap = (@as(u32, param.offset) >= @as(u32, other.offset) + other.size) or
                (@as(u32, other.offset) >= @as(u32, param.offset) + param.size);
            if (!no_overlap) return error.OverlappingParameters;
        }
    }

    return .{
        .sm_version = header.sm_version,
        .abi_version = header.abi_version,
        .elf_image = image,
        .symtab_offset = @intCast(symtab_hdr.sh_offset),
        .symtab_count = @intCast(sym_count),
        .code = code_slice.?,
        .total_code_bytes = total_code_bytes,
        .code_section_count = code_section_count,
        .code_sections = code_sections,
        .constant_banks = constant_banks,
        .constant_section_indices = constant_indices,
        .global_init = global_init,
        .global_init_section = global_init_section,
        .global_bss_bytes = global_bss_bytes,
        .global_bss_section = global_bss_section,
        .reloc_section_count = reloc_section_count,
        .reloc_sections = reloc_sections,
        .relocation_count = relocation_count,
        .registers = registers,
        .barriers = barriers,
        .static_shared_bytes = static_shared_bytes,
        .frame_size = frame_size,
        .min_stack_size = min_stack_size,
        .crs_stack_size = crs_stack_size,
        .max_callee_frame_size = max_callee_frame_size,
        .has_device_calls = has_device_calls,
        .local_memory_bytes = local_memory_bytes,
        .parameter_offset = parameter_offset,
        .parameter_size = parameter_size,
        .parameter_count = parameter_count,
        .parameters = parameters,
    };
}

fn applyRelocToBytes(
    target: []u8,
    r_type: RelocType,
    is_rela: bool,
    resolved: KernelImage.ResolvedSymbol,
    addend: i64,
    pc_va: u64,
) Error!void {
    const addend_u64: u64 = @bitCast(addend);
    switch (r_type) {
        .r_cuda_32, .r_cuda_g32, .r_cuda_32_lo => {
            const existing = readInt(u32, target, 0);
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address +% existing;
            writeInt(u32, target, 0, @truncate(val));
        },
        .r_cuda_32_hi => {
            const existing = readInt(u32, target, 0);
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address +% (@as(u64, existing) << 32);
            writeInt(u32, target, 0, @truncate(val >> 32));
        },
        .r_cuda_64, .r_cuda_g64 => {
            const existing = readInt(u64, target, 0);
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address +% existing;
            writeInt(u64, target, 0, val);
        },
        .r_cuda_unused_clear32 => {
            @memset(target[0..4], 0);
        },
        .r_cuda_unused_clear64 => {
            @memset(target[0..8], 0);
        },
        .r_cuda_8_0,
        .r_cuda_8_8,
        .r_cuda_8_16,
        .r_cuda_8_24,
        .r_cuda_8_32,
        .r_cuda_8_40,
        .r_cuda_8_48,
        .r_cuda_8_56,
        => {
            const shift: u6 = @intCast((@backingInt(r_type) - @backingInt(RelocType.r_cuda_8_0)) * 8);
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address;
            target[0] = @truncate(val >> shift);
        },
        .r_cuda_g8_0,
        .r_cuda_g8_8,
        .r_cuda_g8_16,
        .r_cuda_g8_24,
        .r_cuda_g8_32,
        .r_cuda_g8_40,
        .r_cuda_g8_48,
        .r_cuda_g8_56,
        => {
            const shift: u6 = @intCast((@backingInt(r_type) - @backingInt(RelocType.r_cuda_g8_0)) * 8);
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address;
            target[0] = @truncate(val >> shift);
        },
        .r_cuda_abs32_32, .r_cuda_abs32_lo_32 => {
            const existing = readInt(u32, target, 4);
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address +% existing;
            writeInt(u32, target, 4, @truncate(val));
        },
        .r_cuda_abs32_hi_32 => {
            const existing = readInt(u32, target, 4);
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address +% (@as(u64, existing) << 32);
            writeInt(u32, target, 4, @truncate(val >> 32));
        },
        .r_cuda_abs16_32 => {
            const existing = readInt(u16, target, 4);
            const base = if (resolved.const_bank != null) resolved.section_offset else resolved.address;
            const val = if (is_rela) base +% addend_u64 else base +% existing;
            if (resolved.const_bank != null and val > 0xffff) return error.UnsupportedRelocation;
            writeInt(u16, target, 4, @truncate(val));
        },
        .r_cuda_abs24_32 => {
            var lo = readInt(u64, target, 0);
            const existing = (lo >> 32) & 0xff_ffff;
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address +% existing;
            lo = (lo & ~(@as(u64, 0xff_ffff) << 32)) | ((val & 0xff_ffff) << 32);
            writeInt(u64, target, 0, lo);
        },
        .r_cuda_abs24_40 => {
            var lo = readInt(u64, target, 0);
            const existing = (lo >> 40) & 0xff_ffff;
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address +% existing;
            lo = (lo & ~(@as(u64, 0xff_ffff) << 40)) | ((val & 0xff_ffff) << 40);
            writeInt(u64, target, 0, lo);
        },
        .r_cuda_abs47_34 => {
            var lo = readInt(u64, target, 0);
            var hi = readInt(u64, target, 8);
            const lo_mask: u64 = (@as(u64, 1) << 30) - 1;
            const hi_mask: u64 = (@as(u64, 1) << 17) - 1;
            const existing_shifted = ((lo >> 34) & lo_mask) | ((hi & hi_mask) << 30);
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address +% (existing_shifted << 2);
            if ((val & 3) != 0 or (val >> 49) != 0) return error.UnsupportedRelocation;
            const enc = val >> 2;
            lo = (lo & ((@as(u64, 1) << 34) - 1)) | ((enc & lo_mask) << 34);
            hi = (hi & ~hi_mask) | ((enc >> 30) & hi_mask);
            writeInt(u64, target, 0, lo);
            writeInt(u64, target, 8, hi);
        },
        .r_cuda_abs55_16_34 => {
            var lo = readInt(u64, target, 0);
            var hi = readInt(u64, target, 8);
            const mid_mask: u64 = (@as(u64, 1) << 30) - 1;
            const hi_mask: u64 = (@as(u64, 1) << 17) - 1;
            const existing_enc = ((lo >> 16) & 0xff) | (((lo >> 34) & mid_mask) << 8) | ((hi & hi_mask) << 38);
            const val = if (is_rela) resolved.address +% addend_u64 else resolved.address +% (existing_enc << 2);
            if ((val & 3) != 0 or (val >> 57) != 0) return error.UnsupportedRelocation;
            const enc = val >> 2;
            lo = (lo & ~(@as(u64, 0xff) << 16) & ((@as(u64, 1) << 34) - 1)) |
                ((enc & 0xff) << 16) |
                (((enc >> 8) & mid_mask) << 34);
            hi = (hi & ~hi_mask) | ((enc >> 38) & hi_mask);
            writeInt(u64, target, 0, lo);
            writeInt(u64, target, 8, hi);
        },
        .r_cuda_const_field19_40 => {
            const bank = resolved.const_bank orelse return error.UnsupportedRelocation;
            var lo = readInt(u64, target, 0);
            const existing_off = ((lo >> 40) & 0x3fff) << 2;
            const off_val = if (is_rela) resolved.section_offset +% addend_u64 else resolved.section_offset +% existing_off;
            if ((off_val & 3) != 0 or off_val > 0xffff) return error.UnsupportedRelocation;
            const field_mask: u64 = ((@as(u64, 1) << 19) - 1) << 40;
            lo = (lo & ~field_mask) | (((off_val >> 2) & 0x3fff) << 40) | (@as(u64, bank) << 54);
            writeInt(u64, target, 0, lo);
        },
        .r_cuda_const_field21_38 => {
            const bank = resolved.const_bank orelse return error.UnsupportedRelocation;
            var lo = readInt(u64, target, 0);
            const existing_off = (lo >> 38) & 0xffff;
            const off_val = if (is_rela) resolved.section_offset +% addend_u64 else resolved.section_offset +% existing_off;
            if (off_val > 0xffff) return error.UnsupportedRelocation;
            const field_mask: u64 = ((@as(u64, 1) << 21) - 1) << 38;
            lo = (lo & ~field_mask) | ((off_val & 0xffff) << 38) | (@as(u64, bank) << 54);
            writeInt(u64, target, 0, lo);
        },
        .r_cuda_const_field22_37 => {
            const bank = resolved.const_bank orelse return error.UnsupportedRelocation;
            var lo = readInt(u64, target, 0);
            const existing_off = (lo >> 37) & 0x1ffff;
            const off_val = if (is_rela) resolved.section_offset +% addend_u64 else resolved.section_offset +% existing_off;
            if (off_val > 0x1ffff) return error.UnsupportedRelocation;
            const field_mask: u64 = ((@as(u64, 1) << 22) - 1) << 37;
            lo = (lo & ~field_mask) | ((off_val & 0x1ffff) << 37) | (@as(u64, bank) << 54);
            writeInt(u64, target, 0, lo);
        },
        .r_cuda_pcrel_imm24_26, .r_cuda_pcrel_imm24_23 => {
            const bit_pos: u6 = if (r_type == .r_cuda_pcrel_imm24_26) 26 else 23;
            var lo = readInt(u64, target, 0);
            const existing_raw: u24 = @truncate(lo >> bit_pos);
            const existing_signed: i64 = @as(i24, @bitCast(existing_raw));
            const target_va = if (is_rela) resolved.address +% addend_u64 else resolved.address +% @as(u64, @bitCast(existing_signed));
            const delta: i64 = @bitCast(target_va -% (pc_va +% 8));
            if (delta < std.math.minInt(i24) or delta > std.math.maxInt(i24)) {
                return error.UnsupportedRelocation;
            }
            const enc: u24 = @bitCast(@as(i24, @intCast(delta)));
            const mask: u64 = @as(u64, 0xff_ffff) << bit_pos;
            lo = (lo & ~mask) | (@as(u64, enc) << bit_pos);
            writeInt(u64, target, 0, lo);
        },
    }
}

fn isCodeSection(shndx: u16, code_sections: []const CodeSection) bool {
    for (code_sections) |cs| {
        if (cs.section_index == shndx) return true;
    }
    return false;
}

fn isConstantSection(shndx: u16, constant_indices: [max_constant_banks]?u16) bool {
    for (constant_indices) |maybe_idx| {
        if (maybe_idx) |idx| {
            if (shndx == idx) return true;
        }
    }
    return false;
}

fn isActiveLoadedSection(
    shndx: u16,
    code_sections: []const CodeSection,
    constant_indices: [max_constant_banks]?u16,
    global_init_section: ?u16,
    global_bss_section: ?u16,
) bool {
    if (isCodeSection(shndx, code_sections)) return true;
    if (isConstantSection(shndx, constant_indices)) return true;
    if (global_init_section) |gis| {
        if (shndx == gis) return true;
    }
    if (global_bss_section) |gbs| {
        if (shndx == gbs) return true;
    }
    return false;
}

fn alignUpU32(value: u32, alignment: u32) ?u32 {
    const mask = alignment - 1;
    const sum = std.math.add(u32, value, mask) catch return null;
    return sum & ~mask;
}

fn parseHeader(image: []const u8) Error!ElfHeader {
    if (image.len < elf64_ehdr_size) return error.TruncatedHeader;
    if (!std.mem.eql(u8, image[0..4], "\x7fELF") or
        image[4] != elfclass64 or
        image[5] != elfdata2lsb or
        image[6] != ev_current or
        readInt(u16, image, 16) != et_exec or
        readInt(u16, image, 18) != em_cuda or
        readInt(u32, image, 20) != ev_current)
    {
        return error.InvalidElf;
    }
    const osabi = image[7];
    const abi_version = image[8];
    if (osabi != elfosabi_cuda or abi_version != cuda_abi_v8) {
        return error.UnsupportedAbiVersion;
    }
    const flags = readInt(u32, image, 48);
    const sm_version = (flags >> 8) & 0xff;
    if (sm_version == 0) return error.UnsupportedArchitecture;

    const shoff = readInt(u64, image, 40);
    const shentsize = readInt(u16, image, 58);
    const shnum = readInt(u16, image, 60);
    const shstrndx = readInt(u16, image, 62);
    if (shentsize != elf64_shdr_size or shnum == 0 or shstrndx >= shnum or
        !within(image.len, shoff, @as(u64, shnum) * elf64_shdr_size))
    {
        return error.InvalidSectionTable;
    }
    return .{
        .abi_version = abi_version,
        .sm_version = sm_version,
        .shoff = shoff,
        .shnum = shnum,
        .shstrndx = shstrndx,
    };
}

fn matchConstantBank(name: []const u8, entry: []const u8) ?u3 {
    const prefix = ".nv.constant";
    if (!std.mem.startsWith(u8, name, prefix)) return null;
    const rest = name[prefix.len..];
    if (rest.len == 0 or rest[0] < '0' or rest[0] > '7') return null;
    const bank: u3 = @intCast(rest[0] - '0');
    const tail = rest[1..];
    if (tail.len == 0) {
        if (bank == 0) return null;
        return bank;
    }
    if (tail[0] == '.' and std.mem.eql(u8, tail[1..], entry)) return bank;
    return null;
}

fn isOtherEntryAllocSection(name: []const u8, entry: []const u8) bool {
    if (std.mem.startsWith(u8, name, ".text.")) {
        return !std.mem.eql(u8, name[".text.".len..], entry);
    }
    if (std.mem.startsWith(u8, name, ".nv.shared.")) {
        return !std.mem.eql(u8, name[".nv.shared.".len..], entry);
    }
    if (std.mem.startsWith(u8, name, ".nv.local.")) {
        return !std.mem.eql(u8, name[".nv.local.".len..], entry);
    }
    if (std.mem.startsWith(u8, name, ".nv.constant")) {
        const rest = name[".nv.constant".len..];
        if (rest.len >= 2 and rest[0] >= '0' and rest[0] <= '7' and rest[1] == '.') {
            return !std.mem.eql(u8, rest[2..], entry);
        }
    }
    return false;
}

fn readSectionHeader(image: []const u8, shoff: u64, index: usize) SectionHeader {
    const off: usize = @intCast(shoff + @as(u64, index) * elf64_shdr_size);
    return .{
        .sh_name = readInt(u32, image, off + 0),
        .sh_type = readInt(u32, image, off + 4),
        .sh_flags = readInt(u64, image, off + 8),
        .sh_addr = readInt(u64, image, off + 16),
        .sh_offset = readInt(u64, image, off + 24),
        .sh_size = readInt(u64, image, off + 32),
        .sh_link = readInt(u32, image, off + 40),
        .sh_info = readInt(u32, image, off + 44),
        .sh_addralign = readInt(u64, image, off + 48),
        .sh_entsize = readInt(u64, image, off + 56),
    };
}

fn readSectionName(strings: []const u8, offset: u32) Error![]const u8 {
    if (offset >= strings.len) return error.InvalidSectionNames;
    const tail = strings[offset..];
    const zero = std.mem.indexOfScalar(u8, tail, 0) orelse return error.InvalidSectionNames;
    return tail[0..zero];
}

fn within(size: usize, offset: u64, length: u64) bool {
    return offset <= size and length <= size - offset;
}

fn readInt(comptime T: type, bytes: []const u8, offset: usize) T {
    return std.mem.readInt(T, bytes[offset..][0..@sizeOf(T)], .little);
}

fn writeInt(comptime T: type, bytes: []u8, offset: usize, value: T) void {
    std.mem.writeInt(T, bytes[offset..][0..@sizeOf(T)], value, .little);
}
