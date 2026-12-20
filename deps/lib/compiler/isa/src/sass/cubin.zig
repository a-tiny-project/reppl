const std = @import("std");
const types = @import("types.zig");

pub const parameter_base_offset: u16 = 0x160;
pub const max_constant0_bytes: usize = 0x1_0000;
pub const max_local_memory_per_thread: u32 = 0x00ff_ff00;
pub const sm80: u8 = 80;
pub const sm86: u8 = 86;
pub const sm89: u8 = 89;
pub const sm90: u8 = 90;
pub const sm100: u8 = 100;
pub const sm120: u8 = 120;

pub fn parameterBaseOffset(sm_version: u8) Error!u16 {
    const arch = types.Arch.fromSmVersion(sm_version) orelse return error.UnsupportedArchitecture;
    return arch.parameterBaseOffset();
}

pub const Error = error{
    UnsupportedArchitecture,
    InvalidEntryName,
    InvalidCodeSection,
    InvalidRegisterCount,
    InvalidBarrierCount,
    InvalidSharedLayout,
    InvalidLocalLayout,
    InvalidConstantLayout,
    InvalidParameterLayout,
    OverlappingParameters,
    OutOfMemory,
};

pub const Parameter = struct {
    offset: u16,
    size: u16,
};

pub const KernelSpec = struct {
    entry: []const u8,
    sm_version: u8 = sm89,
    code: []const u8,
    registers: u32,
    barriers: u8 = 0,
    static_shared_bytes: u32 = 0,
    static_shared_align: u32 = 16,
    frame_size: u32 = 0,
    min_stack_size: u32 = 0,
    constant3: []const u8 = &.{},
    parameters: []const Parameter = &.{},
    parameter_size: u16 = 0,
    exit_offsets: []const u32 = &.{},
    max_reg_count: u16 = 0xff,
};

const em_cuda: u16 = 190;
const et_exec: u16 = 2;
const elfclass64: u8 = 2;
const elfdata2lsb: u8 = 1;
const ev_current: u8 = 1;
const elfosabi_cuda: u8 = 0x41;
const cuda_abi_v8: u8 = 8;

const sht_null: u32 = 0;
const sht_progbits: u32 = 1;
const sht_symtab: u32 = 2;
const sht_strtab: u32 = 3;
const sht_note: u32 = 7;
const sht_nobits: u32 = 8;
const sht_cuda_info: u32 = 0x7000_0000;
const sht_cuda_compat: u32 = 0x7000_0086;

const shf_write: u64 = 0x1;
const shf_alloc: u64 = 0x2;
const shf_execinstr: u64 = 0x4;
const shf_info_link: u64 = 0x40;
const shf_nv_cuinfo: u64 = 0x0100_0000;
const shf_nv_tkinfo: u64 = 0x0200_0000;

const stt_section: u8 = 3;
const stt_func: u8 = 2;
const stb_global: u8 = 1;
const sto_cuda_entry: u8 = 0x10;

const eifmt_bval: u8 = 2;
const eifmt_hval: u8 = 3;
const eifmt_sval: u8 = 4;

const eiattr_param_cbank: u8 = 0x0a;
const eiattr_frame_size: u8 = 0x11;
const eiattr_min_stack_size: u8 = 0x12;
const eiattr_kparam_info: u8 = 0x17;
const eiattr_cbank_param_size: u8 = 0x19;
const eiattr_maxreg_count: u8 = 0x1b;
const eiattr_exit_instr_offsets: u8 = 0x1c;
const eiattr_regcount: u8 = 0x2f;
const eiattr_cuda_api_version: u8 = 0x37;
const eiattr_num_barriers: u8 = 0x4c;
const eiattr_mercury_isa_version: u8 = 0x5f;

const elf64_ehdr_size: usize = 64;
const elf64_shdr_size: usize = 64;
const elf64_sym_size: usize = 24;

const StringTable = struct {
    bytes: std.ArrayListUnmanaged(u8) = .empty,

    fn init(allocator: std.mem.Allocator) std.mem.Allocator.Error!StringTable {
        var self: StringTable = .{};
        try self.bytes.append(allocator, 0);
        return self;
    }

    fn deinit(self: *StringTable, allocator: std.mem.Allocator) void {
        self.bytes.deinit(allocator);
    }

    fn add(self: *StringTable, allocator: std.mem.Allocator, text: []const u8) std.mem.Allocator.Error!u32 {
        const off: u32 = @intCast(self.bytes.items.len);
        try self.bytes.appendSlice(allocator, text);
        try self.bytes.append(allocator, 0);
        return off;
    }
};

fn validateSpec(spec: KernelSpec) Error!types.Arch {
    const arch = types.Arch.fromSmVersion(spec.sm_version) orelse return error.UnsupportedArchitecture;
    const param_base = arch.parameterBaseOffset();
    if (spec.entry.len == 0 or spec.entry.len >= 220) return error.InvalidEntryName;
    for (spec.entry) |ch| {
        if (ch == 0) return error.InvalidEntryName;
    }
    if (spec.code.len == 0 or (spec.code.len % 16) != 0) return error.InvalidCodeSection;
    for (spec.exit_offsets) |off| {
        if ((off % 16) != 0 or off >= spec.code.len) return error.InvalidCodeSection;
    }
    if (spec.registers == 0 or spec.registers > 255) return error.InvalidRegisterCount;
    if (spec.barriers > 16) return error.InvalidBarrierCount;
    if (spec.static_shared_bytes != 0 and spec.static_shared_align != 0 and !std.math.isPowerOfTwo(spec.static_shared_align)) {
        return error.InvalidSharedLayout;
    }
    if (spec.frame_size != 0 and ((spec.frame_size % 16) != 0 or spec.frame_size > max_local_memory_per_thread)) {
        return error.InvalidLocalLayout;
    }
    if (spec.min_stack_size != 0 and ((spec.min_stack_size % 16) != 0 or spec.min_stack_size > max_local_memory_per_thread)) {
        return error.InvalidLocalLayout;
    }
    if (spec.constant3.len > max_constant0_bytes) {
        return error.InvalidConstantLayout;
    }
    if (@as(usize, param_base) + spec.parameter_size > max_constant0_bytes) {
        return error.InvalidParameterLayout;
    }
    if (spec.parameters.len > 0 and spec.parameter_size == 0) return error.InvalidParameterLayout;
    for (spec.parameters, 0..) |param, i| {
        if (param.size == 0 or param.size > 0x3fff) return error.InvalidParameterLayout;
        if (@as(u32, param.offset) + param.size > spec.parameter_size) {
            return error.InvalidParameterLayout;
        }
        for (spec.parameters[0..i]) |other| {
            const disjoint = (@as(u32, param.offset) >= @as(u32, other.offset) + other.size) or
                (@as(u32, other.offset) >= @as(u32, param.offset) + param.size);
            if (!disjoint) return error.OverlappingParameters;
        }
    }
    return arch;
}

fn appendInt(comptime T: type, list: *std.ArrayListUnmanaged(u8), allocator: std.mem.Allocator, value: T) std.mem.Allocator.Error!void {
    var buf: [@sizeOf(T)]u8 = undefined;
    std.mem.writeInt(T, &buf, value, .little);
    try list.appendSlice(allocator, &buf);
}

fn alignBuf(list: *std.ArrayListUnmanaged(u8), allocator: std.mem.Allocator, alignment: usize) std.mem.Allocator.Error!void {
    const rem = list.items.len % alignment;
    if (rem == 0) return;
    try list.appendNTimes(allocator, 0, alignment - rem);
}

fn appendSym(
    list: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
    name: u32,
    info: u8,
    other: u8,
    shndx: u16,
    value: u64,
    size: u64,
) std.mem.Allocator.Error!void {
    try appendInt(u32, list, allocator, name);
    try list.append(allocator, info);
    try list.append(allocator, other);
    try appendInt(u16, list, allocator, shndx);
    try appendInt(u64, list, allocator, value);
    try appendInt(u64, list, allocator, size);
}

fn appendShdr(
    list: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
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
) std.mem.Allocator.Error!void {
    try appendInt(u32, list, allocator, sh_name);
    try appendInt(u32, list, allocator, sh_type);
    try appendInt(u64, list, allocator, sh_flags);
    try appendInt(u64, list, allocator, sh_addr);
    try appendInt(u64, list, allocator, sh_offset);
    try appendInt(u64, list, allocator, sh_size);
    try appendInt(u32, list, allocator, sh_link);
    try appendInt(u32, list, allocator, sh_info);
    try appendInt(u64, list, allocator, sh_addralign);
    try appendInt(u64, list, allocator, sh_entsize);
}

pub fn emit(allocator: std.mem.Allocator, spec: KernelSpec) Error![]u8 {
    const arch = try validateSpec(spec);
    const param_base = arch.parameterBaseOffset();

    var text_name_buf: [256]u8 = undefined;
    var info_name_buf: [256]u8 = undefined;
    var const0_name_buf: [256]u8 = undefined;
    var shared_name_buf: [256]u8 = undefined;
    const text_name = std.fmt.bufPrint(&text_name_buf, ".text.{s}", .{spec.entry}) catch return error.InvalidEntryName;
    const info_name = std.fmt.bufPrint(&info_name_buf, ".nv.info.{s}", .{spec.entry}) catch return error.InvalidEntryName;
    const const0_name = std.fmt.bufPrint(&const0_name_buf, ".nv.constant0.{s}", .{spec.entry}) catch return error.InvalidEntryName;
    const shared_name = std.fmt.bufPrint(&shared_name_buf, ".nv.shared.{s}", .{spec.entry}) catch return error.InvalidEntryName;

    const has_compat = arch.isHopperOrLater();
    const has_const3 = spec.constant3.len != 0;
    const has_shared = spec.static_shared_bytes != 0;

    const sec_shstrtab: u16 = 1;
    const sec_strtab: u16 = 2;
    const sec_symtab: u16 = 3;
    const sec_tkinfo: u16 = 4;
    const sec_cuinfo: u16 = 5;
    var next_sec: u16 = 7;
    const sec_compat: u16 = if (has_compat) blk: {
        const s = next_sec;
        next_sec += 1;
        break :blk s;
    } else 0;
    next_sec += 1;
    const sec_const0: u16 = next_sec;
    next_sec += 1;
    const sec_text: u16 = next_sec;
    next_sec += 1;
    const sec_const3: u16 = if (has_const3) blk: {
        const s = next_sec;
        next_sec += 1;
        break :blk s;
    } else 0;
    const sec_shared: u16 = if (has_shared) blk: {
        const s = next_sec;
        next_sec += 1;
        break :blk s;
    } else 0;
    const shnum: u16 = next_sec;

    var shstrtab = try StringTable.init(allocator);
    defer shstrtab.deinit(allocator);
    const shn_shstrtab = try shstrtab.add(allocator, ".shstrtab");
    const shn_strtab = try shstrtab.add(allocator, ".strtab");
    const shn_symtab = try shstrtab.add(allocator, ".symtab");
    const shn_tkinfo = try shstrtab.add(allocator, ".note.nv.tkinfo");
    const shn_cuinfo = try shstrtab.add(allocator, ".note.nv.cuinfo");
    const shn_nv_info = try shstrtab.add(allocator, ".nv.info");
    const shn_compat = if (has_compat) try shstrtab.add(allocator, ".nv.compat") else 0;
    const shn_nv_info_entry = try shstrtab.add(allocator, info_name);
    const shn_const0 = try shstrtab.add(allocator, const0_name);
    const shn_text = try shstrtab.add(allocator, text_name);
    const shn_const3 = if (has_const3) try shstrtab.add(allocator, ".nv.constant3") else 0;
    const shn_shared = if (has_shared) try shstrtab.add(allocator, shared_name) else 0;

    var strtab = try StringTable.init(allocator);
    defer strtab.deinit(allocator);
    const stn_tkinfo = try strtab.add(allocator, ".note.nv.tkinfo");
    const stn_cuinfo = try strtab.add(allocator, ".note.nv.cuinfo");
    const stn_text = try strtab.add(allocator, text_name);
    const stn_const0 = try strtab.add(allocator, const0_name);
    const stn_const3 = if (has_const3) try strtab.add(allocator, ".nv.constant3") else 0;
    const stn_shared = if (has_shared) try strtab.add(allocator, shared_name) else 0;
    const stn_entry = try strtab.add(allocator, spec.entry);

    var symtab: std.ArrayListUnmanaged(u8) = .empty;
    defer symtab.deinit(allocator);
    try appendSym(&symtab, allocator, 0, 0, 0, 0, 0, 0);
    try appendSym(&symtab, allocator, stn_tkinfo, stt_section, 0, sec_tkinfo, 0, 0);
    try appendSym(&symtab, allocator, stn_cuinfo, stt_section, 0, sec_cuinfo, 0, 0);
    try appendSym(&symtab, allocator, stn_text, stt_section, 0, sec_text, 0, 0);
    const sym_const0: u32 = 4;
    try appendSym(&symtab, allocator, stn_const0, stt_section, 0, sec_const0, 0, 0);
    var local_syms: u32 = 5;
    if (has_const3) {
        try appendSym(&symtab, allocator, stn_const3, stt_section, 0, sec_const3, 0, 0);
        local_syms += 1;
    }
    if (has_shared) {
        try appendSym(&symtab, allocator, stn_shared, stt_section, 0, sec_shared, 0, 0);
        local_syms += 1;
    }
    const sym_func: u32 = local_syms;
    try appendSym(&symtab, allocator, stn_entry, (stb_global << 4) | stt_func, sto_cuda_entry, sec_text, 0, spec.code.len);

    var tk_args_buf: [24]u8 = undefined;
    const tk_args = std.fmt.bufPrint(&tk_args_buf, "-arch sm_{d}", .{spec.sm_version}) catch return error.UnsupportedArchitecture;
    var tk_strings = try StringTable.init(allocator);
    defer tk_strings.deinit(allocator);
    const tk_off_name = try tk_strings.add(allocator, "tiny");
    const tk_off_ver = try tk_strings.add(allocator, "1.0");
    const tk_off_branch = try tk_strings.add(allocator, "sass");
    const tk_off_args = try tk_strings.add(allocator, tk_args);
    try alignBuf(&tk_strings.bytes, allocator, 4);
    const tk_desc_len: u32 = @intCast(24 + tk_strings.bytes.items.len);
    var tkinfo: std.ArrayListUnmanaged(u8) = .empty;
    defer tkinfo.deinit(allocator);
    try appendInt(u32, &tkinfo, allocator, 12);
    try appendInt(u32, &tkinfo, allocator, tk_desc_len);
    try appendInt(u32, &tkinfo, allocator, 2000);
    try tkinfo.appendSlice(allocator, "NVIDIA Corp\x00");
    try appendInt(u16, &tkinfo, allocator, 2);
    try appendInt(u16, &tkinfo, allocator, 0);
    try appendInt(u32, &tkinfo, allocator, 0);
    try appendInt(u32, &tkinfo, allocator, tk_off_name);
    try appendInt(u32, &tkinfo, allocator, tk_off_ver);
    try appendInt(u32, &tkinfo, allocator, tk_off_branch);
    try appendInt(u32, &tkinfo, allocator, tk_off_args);
    try tkinfo.appendSlice(allocator, tk_strings.bytes.items);

    var cuinfo: [32]u8 = undefined;
    std.mem.writeInt(u32, cuinfo[0..4], 12, .little);
    std.mem.writeInt(u32, cuinfo[4..8], 8, .little);
    std.mem.writeInt(u32, cuinfo[8..12], 1000, .little);
    @memcpy(cuinfo[12..24], "NVIDIA Corp\x00");
    std.mem.writeInt(u16, cuinfo[24..26], 2, .little);
    std.mem.writeInt(u16, cuinfo[26..28], spec.sm_version, .little);
    std.mem.writeInt(u32, cuinfo[28..32], 130, .little);

    var nv_info: std.ArrayListUnmanaged(u8) = .empty;
    defer nv_info.deinit(allocator);
    try nv_info.appendSlice(allocator, &.{ eifmt_sval, eiattr_regcount });
    try appendInt(u16, &nv_info, allocator, 8);
    try appendInt(u32, &nv_info, allocator, sym_func);
    try appendInt(u32, &nv_info, allocator, spec.registers);

    try nv_info.appendSlice(allocator, &.{ eifmt_sval, eiattr_frame_size });
    try appendInt(u16, &nv_info, allocator, 8);
    try appendInt(u32, &nv_info, allocator, sym_func);
    try appendInt(u32, &nv_info, allocator, spec.frame_size);

    try nv_info.appendSlice(allocator, &.{ eifmt_sval, eiattr_min_stack_size });
    try appendInt(u16, &nv_info, allocator, 8);
    try appendInt(u32, &nv_info, allocator, sym_func);
    try appendInt(u32, &nv_info, allocator, spec.min_stack_size);

    var nv_info_entry: std.ArrayListUnmanaged(u8) = .empty;
    defer nv_info_entry.deinit(allocator);
    try nv_info_entry.appendSlice(allocator, &.{ eifmt_sval, eiattr_cuda_api_version });
    try appendInt(u16, &nv_info_entry, allocator, 4);
    try appendInt(u32, &nv_info_entry, allocator, 130);

    try nv_info_entry.appendSlice(allocator, &.{ eifmt_sval, eiattr_param_cbank });
    try appendInt(u16, &nv_info_entry, allocator, 8);
    try appendInt(u32, &nv_info_entry, allocator, sym_const0);
    try appendInt(u16, &nv_info_entry, allocator, param_base);
    try appendInt(u16, &nv_info_entry, allocator, spec.parameter_size);

    try nv_info_entry.appendSlice(allocator, &.{ eifmt_hval, eiattr_cbank_param_size });
    try appendInt(u16, &nv_info_entry, allocator, spec.parameter_size);

    var idx = spec.parameters.len;
    while (idx > 0) {
        idx -= 1;
        const param = spec.parameters[idx];
        const flags_and_size: u32 = (@as(u32, param.size) << 18) | (@as(u32, 0x1f) << 12);
        try nv_info_entry.appendSlice(allocator, &.{ eifmt_sval, eiattr_kparam_info });
        try appendInt(u16, &nv_info_entry, allocator, 12);
        try appendInt(u32, &nv_info_entry, allocator, 0);
        try appendInt(u16, &nv_info_entry, allocator, @intCast(idx));
        try appendInt(u16, &nv_info_entry, allocator, param.offset);
        try appendInt(u32, &nv_info_entry, allocator, flags_and_size);
    }

    try nv_info_entry.appendSlice(allocator, &.{ eifmt_hval, eiattr_maxreg_count });
    try appendInt(u16, &nv_info_entry, allocator, spec.max_reg_count);

    try nv_info_entry.appendSlice(allocator, &.{ eifmt_hval, eiattr_mercury_isa_version });
    try appendInt(u16, &nv_info_entry, allocator, if (has_compat) 0x0101 else 0x0000);

    if (spec.barriers > 0) {
        try nv_info_entry.appendSlice(allocator, &.{ eifmt_bval, eiattr_num_barriers, spec.barriers, 0 });
    }

    if (spec.exit_offsets.len > 0) {
        const byte_len: u16 = std.math.cast(u16, spec.exit_offsets.len * 4) orelse return error.InvalidCodeSection;
        try nv_info_entry.appendSlice(allocator, &.{ eifmt_sval, eiattr_exit_instr_offsets });
        try appendInt(u16, &nv_info_entry, allocator, byte_len);
        for (spec.exit_offsets) |off| {
            try appendInt(u32, &nv_info_entry, allocator, off);
        }
    }

    var nv_compat: [36]u8 = .{
        0x02, 0x09, 0x00, 0x00,
        0x02, 0x02, 0x01, 0x00,
        0x02, 0x05, 0x05, 0x00,
        0x03, 0x07, 0x01, 0x01,
        0x02, 0x03, 0x00, 0x00,
        0x02, 0x06, 0x01, 0x00,
        0x04, 0x0b, 0x08, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,
    };
    const fastpath_finalize: u32 = switch (arch) {
        .sm_100 => 0x09,
        .sm_120 => 0x50,
        else => 0x00,
    };
    std.mem.writeInt(u32, nv_compat[28..32], fastpath_finalize, .little);

    const const0_size: usize = @as(usize, param_base) + spec.parameter_size;

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);
    try out.appendNTimes(allocator, 0, elf64_ehdr_size);

    const off_shstrtab = out.items.len;
    try out.appendSlice(allocator, shstrtab.bytes.items);

    const off_strtab = out.items.len;
    try out.appendSlice(allocator, strtab.bytes.items);

    try alignBuf(&out, allocator, 8);
    const off_symtab = out.items.len;
    try out.appendSlice(allocator, symtab.items);

    try alignBuf(&out, allocator, 4);
    const off_tkinfo = out.items.len;
    try out.appendSlice(allocator, tkinfo.items);

    try alignBuf(&out, allocator, 4);
    const off_cuinfo = out.items.len;
    try out.appendSlice(allocator, &cuinfo);

    try alignBuf(&out, allocator, 4);
    const off_nv_info = out.items.len;
    try out.appendSlice(allocator, nv_info.items);

    var off_compat: usize = 0;
    if (has_compat) {
        try alignBuf(&out, allocator, 4);
        off_compat = out.items.len;
        try out.appendSlice(allocator, &nv_compat);
    }

    try alignBuf(&out, allocator, 4);
    const off_nv_info_entry = out.items.len;
    try out.appendSlice(allocator, nv_info_entry.items);

    try alignBuf(&out, allocator, 4);
    const off_const0 = out.items.len;
    try out.appendNTimes(allocator, 0, const0_size);

    try alignBuf(&out, allocator, 128);
    const off_text = out.items.len;
    try out.appendSlice(allocator, spec.code);

    var off_const3: usize = 0;
    if (has_const3) {
        try alignBuf(&out, allocator, 8);
        off_const3 = out.items.len;
        try out.appendSlice(allocator, spec.constant3);
    }

    const off_shared = out.items.len;
    try alignBuf(&out, allocator, 8);
    const off_shdrs = out.items.len;

    try appendShdr(&out, allocator, 0, sht_null, 0, 0, 0, 0, 0, 0, 0, 0);
    try appendShdr(&out, allocator, shn_shstrtab, sht_strtab, 0, 0, off_shstrtab, shstrtab.bytes.items.len, 0, 0, 1, 0);
    try appendShdr(&out, allocator, shn_strtab, sht_strtab, 0, 0, off_strtab, strtab.bytes.items.len, 0, 0, 1, 0);
    try appendShdr(&out, allocator, shn_symtab, sht_symtab, 0, 0, off_symtab, symtab.items.len, sec_strtab, sym_func, 8, elf64_sym_size);
    try appendShdr(&out, allocator, shn_tkinfo, sht_note, shf_nv_tkinfo, 0, off_tkinfo, tkinfo.items.len, 0, 0, 4, 0);
    const cuinfo_flags: u64 = if (has_compat) shf_nv_cuinfo | shf_info_link else shf_nv_cuinfo;
    const cuinfo_info: u32 = if (has_compat) sec_compat else 0;
    try appendShdr(&out, allocator, shn_cuinfo, sht_note, cuinfo_flags, 0, off_cuinfo, cuinfo.len, sec_tkinfo, cuinfo_info, 4, 0);
    try appendShdr(&out, allocator, shn_nv_info, sht_cuda_info, 0, 0, off_nv_info, nv_info.items.len, sec_symtab, 0, 4, 0);
    if (has_compat) {
        try appendShdr(&out, allocator, shn_compat, sht_cuda_compat, 0, 0, off_compat, nv_compat.len, 0, 0, 4, 0);
    }
    try appendShdr(&out, allocator, shn_nv_info_entry, sht_cuda_info, shf_info_link, 0, off_nv_info_entry, nv_info_entry.items.len, sec_symtab, sec_text, 4, 0);
    try appendShdr(&out, allocator, shn_const0, sht_progbits, shf_alloc | shf_info_link, 0, off_const0, const0_size, 0, sec_text, 4, 0);
    const text_sh_info: u32 = if (arch.isHopperOrLater())
        sym_func
    else
        (spec.registers << 24) | sym_func;
    try appendShdr(&out, allocator, shn_text, sht_progbits, shf_alloc | shf_execinstr, 0, off_text, spec.code.len, sec_symtab, text_sh_info, 128, 0);
    if (has_const3) {
        try appendShdr(&out, allocator, shn_const3, sht_progbits, shf_alloc, 0, off_const3, spec.constant3.len, 0, 0, 8, 0);
    }
    if (has_shared) {
        const shared_align: u64 = @max(spec.static_shared_align, 1);
        try appendShdr(&out, allocator, shn_shared, sht_nobits, shf_write | shf_alloc | shf_info_link, 0, off_shared, spec.static_shared_bytes, 0, sec_text, shared_align, 0);
    }

    const ehdr = out.items[0..elf64_ehdr_size];
    @memcpy(ehdr[0..4], "\x7fELF");
    ehdr[4] = elfclass64;
    ehdr[5] = elfdata2lsb;
    ehdr[6] = ev_current;
    ehdr[7] = elfosabi_cuda;
    ehdr[8] = cuda_abi_v8;
    std.mem.writeInt(u16, ehdr[16..18], et_exec, .little);
    std.mem.writeInt(u16, ehdr[18..20], em_cuda, .little);
    std.mem.writeInt(u32, ehdr[20..24], ev_current, .little);
    std.mem.writeInt(u64, ehdr[24..32], 0, .little);
    std.mem.writeInt(u64, ehdr[32..40], 0, .little);
    std.mem.writeInt(u64, ehdr[40..48], off_shdrs, .little);
    const e_flags: u32 = arch.elfFlags();
    std.mem.writeInt(u32, ehdr[48..52], e_flags, .little);
    std.mem.writeInt(u16, ehdr[52..54], elf64_ehdr_size, .little);
    std.mem.writeInt(u16, ehdr[54..56], 0, .little);
    std.mem.writeInt(u16, ehdr[56..58], 0, .little);
    std.mem.writeInt(u16, ehdr[58..60], elf64_shdr_size, .little);
    std.mem.writeInt(u16, ehdr[60..62], shnum, .little);
    std.mem.writeInt(u16, ehdr[62..64], sec_shstrtab, .little);

    return out.toOwnedSlice(allocator);
}
