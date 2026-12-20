const archive = @import("gpu_abi").agx_archive;
const std = @import("std");

pub const mh_magic_64 = archive.mh_magic_64;
pub const cpu_type_applegpu = archive.cpu_type_applegpu;
pub const cpu_subtype_g16s: u32 = 0x1d3;
pub const mh_object: u32 = 1;
pub const lc_symtab = archive.lc_symtab;
pub const lc_segment_64 = archive.lc_segment_64;

pub const max_uniforms = archive.max_uniforms;
pub const max_buffers = archive.max_buffers;
pub const max_cp_buffers: usize = 16;
pub const max_uniform_slots: u32 = 64;
pub const max_tgmem_bytes: u32 = 64 * 1024;
pub const max_cscratch_bytes: u32 = 0x7f_ffff;
pub const max_stack_bytes: u32 = 0xfff0;
pub const max_name_bytes = archive.max_name_bytes;

pub const Error = error{
    InvalidEntryName,
    InvalidCodeSection,
    InvalidRegisterCount,
    InvalidUniformLayout,
    InvalidBufferLayout,
    InvalidSharedMemory,
    InvalidScratchMemory,
    OutOfMemory,
};

pub const ReadError = error{
    MalformedArchive,
    KernelNotFound,
    BufferTooSmall,
};

pub const max_parsed_cp_buffers = archive.max_parsed_cp_buffers;

const reader = archive.Reader(UniformBinding, max_uniform_slots, ReadError);
pub const KernelImage = reader.KernelImage;
pub const findKernel = reader.findKernel;
pub const listKernels = reader.listKernels;
pub const BufferBinding = archive.BufferBinding;

pub const UniformKind = enum(u32) {
    arg_buffer = 3,
    inline_buffer = 5,
    constant_pool = 6,
};

pub const UniformBinding = struct {
    kind: UniformKind,
    buffer_index: u32 = 0,
    count: u32,
    u_start: u32,
    word_offset: u32 = 0,
};

pub const KernelSpec = struct {
    entry: []const u8,
    main_code: []const u8,
    cp_code: []const u8 = &.{ 0x0e, 0x00, 0x00, 0x00 },
    pconst_data: []const u8 = &.{},
    num_regs: u32,
    unif_words: u32 = 0,
    tgmem_bytes: u32 = 0,
    cscratch_bytes: u32 = 0,
    stack_bytes: u32 = 0,
    uniforms: []const UniformBinding = &.{},
    buffers: []const BufferBinding = &.{},
    cp_buffers: []const u32 = &.{},
    cpusubtype: u32 = cpu_subtype_g16s,
};

fn appendInt(
    comptime T: type,
    list: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
    value: T,
) std.mem.Allocator.Error!void {
    var buf: [@sizeOf(T)]u8 = undefined;
    std.mem.writeInt(T, &buf, value, .little);
    try list.appendSlice(allocator, &buf);
}

fn writeInt(comptime T: type, dst: []u8, off: usize, value: T) void {
    std.mem.writeInt(T, dst[off..][0..@sizeOf(T)], value, .little);
}

fn alignBuf(
    list: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
    alignment: usize,
) std.mem.Allocator.Error!void {
    const rem = list.items.len % alignment;
    if (rem == 0) return;
    try list.appendNTimes(allocator, 0, alignment - rem);
}

fn appendFixedName(
    list: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
    name: []const u8,
) std.mem.Allocator.Error!void {
    var field: [16]u8 = @splat(0);
    const n = @min(field.len, name.len);
    @memcpy(field[0..n], name[0..n]);
    try list.appendSlice(allocator, &field);
}

fn validateSpec(spec: KernelSpec) Error!void {
    if (spec.entry.len == 0 or spec.entry.len > max_name_bytes) return error.InvalidEntryName;
    for (spec.entry) |ch| {
        if (ch == 0) return error.InvalidEntryName;
    }
    if (spec.main_code.len == 0 or (spec.main_code.len & 1) != 0) return error.InvalidCodeSection;
    if ((spec.cp_code.len & 1) != 0) return error.InvalidCodeSection;
    if (spec.num_regs == 0 or spec.num_regs > 128) return error.InvalidRegisterCount;
    if (spec.unif_words > max_uniform_slots) return error.InvalidUniformLayout;
    if (spec.uniforms.len > max_uniforms) return error.InvalidUniformLayout;
    for (spec.uniforms) |u| {
        if (u.u_start > max_uniform_slots or u.count > max_uniform_slots - u.u_start) {
            return error.InvalidUniformLayout;
        }
    }
    if (spec.buffers.len > max_buffers) return error.InvalidBufferLayout;
    if (spec.cp_buffers.len > max_cp_buffers) return error.InvalidBufferLayout;
    if (spec.tgmem_bytes > max_tgmem_bytes) return error.InvalidSharedMemory;
    if (spec.cscratch_bytes > max_cscratch_bytes) return error.InvalidScratchMemory;
    if (spec.stack_bytes > max_stack_bytes) return error.InvalidScratchMemory;
}

fn alignedStackBytes(stack_bytes: u32) u32 {
    if (stack_bytes == 0) return 0;
    return (stack_bytes + 15) & ~@as(u32, 15);
}

fn buildComputeMetadata(allocator: std.mem.Allocator, spec: KernelSpec) std.mem.Allocator.Error![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);

    try appendInt(u32, &out, allocator, 16);

    try appendInt(u16, &out, allocator, 6);
    try appendInt(u16, &out, allocator, 8);
    try appendInt(u16, &out, allocator, 4);
    try appendInt(u16, &out, allocator, 0);
    try appendInt(u32, &out, allocator, 0);

    const root_pos = out.items.len;
    std.debug.assert(root_pos == 16);
    try appendInt(i32, &out, allocator, 12);
    const root_f0_pos = out.items.len;
    try appendInt(u32, &out, allocator, 0);

    const sub_vt = out.items.len;
    const stack_size = alignedStackBytes(spec.stack_bytes);
    const sub_field_count: usize = if (stack_size > 0) 42 else 32;
    const sub_vt_size: u16 = @intCast(4 + sub_field_count * 2);
    const sub_table_size: u16 = if (stack_size > 0) 44 else 36;
    try appendInt(u16, &out, allocator, sub_vt_size);
    try appendInt(u16, &out, allocator, sub_table_size);
    for (0..sub_field_count) |field| {
        const fo: u16 = switch (field) {
            0 => 4,
            1 => 8,
            2 => if (spec.uniforms.len > 0) 12 else 0,
            4 => if (spec.buffers.len > 0) 16 else 0,
            13 => if (spec.pconst_data.len > 0) 20 else 0,
            14 => if (stack_size > 0) 36 else 0,
            27 => if (spec.cp_buffers.len > 0) 24 else 0,
            28 => 28,
            31 => 32,
            41 => if (stack_size > 0) 40 else 0,
            else => 0,
        };
        try appendInt(u16, &out, allocator, fo);
    }

    try alignBuf(&out, allocator, 4);
    const sub_pos = out.items.len;
    writeInt(u32, out.items, root_f0_pos, @intCast(sub_pos - root_f0_pos));

    try appendInt(i32, &out, allocator, @intCast(sub_pos - sub_vt));
    try appendInt(u32, &out, allocator, spec.num_regs);
    try appendInt(u32, &out, allocator, spec.unif_words);
    const sub_f2_pos = out.items.len;
    try appendInt(u32, &out, allocator, 0);
    const sub_f4_pos = out.items.len;
    try appendInt(u32, &out, allocator, 0);
    const sub_f13_pos = out.items.len;
    try appendInt(u32, &out, allocator, 0);
    const sub_f27_pos = out.items.len;
    try appendInt(u32, &out, allocator, 0);
    try appendInt(u32, &out, allocator, spec.tgmem_bytes);
    try appendInt(u32, &out, allocator, spec.cscratch_bytes);
    if (stack_size > 0) {
        try appendInt(u32, &out, allocator, stack_size);
        try appendInt(u32, &out, allocator, stack_size);
    }

    if (spec.uniforms.len > 0) {
        try alignBuf(&out, allocator, 4);
        const u_vt = out.items.len;
        try appendInt(u16, &out, allocator, 14);
        try appendInt(u16, &out, allocator, 24);
        try appendInt(u16, &out, allocator, 4);
        try appendInt(u16, &out, allocator, 8);
        try appendInt(u16, &out, allocator, 12);
        try appendInt(u16, &out, allocator, 16);
        try appendInt(u16, &out, allocator, 20);
        try alignBuf(&out, allocator, 4);

        const vec_pos = out.items.len;
        writeInt(u32, out.items, sub_f2_pos, @intCast(vec_pos - sub_f2_pos));
        try appendInt(u32, &out, allocator, @intCast(spec.uniforms.len));
        const elem_off_start = out.items.len;
        for (0..spec.uniforms.len) |_| {
            try appendInt(u32, &out, allocator, 0);
        }
        for (spec.uniforms, 0..) |u, idx| {
            const ep = elem_off_start + idx * 4;
            const tp = out.items.len;
            writeInt(u32, out.items, ep, @intCast(tp - ep));
            try appendInt(i32, &out, allocator, @intCast(tp - u_vt));
            try appendInt(u32, &out, allocator, @backingInt(u.kind));
            try appendInt(u32, &out, allocator, u.buffer_index);
            try appendInt(u32, &out, allocator, u.count);
            try appendInt(u32, &out, allocator, u.u_start);
            try appendInt(u32, &out, allocator, u.word_offset);
        }
    }

    if (spec.buffers.len > 0) {
        try alignBuf(&out, allocator, 4);
        const b_vt = out.items.len;
        try appendInt(u16, &out, allocator, 10);
        try appendInt(u16, &out, allocator, 16);
        try appendInt(u16, &out, allocator, 4);
        try appendInt(u16, &out, allocator, 8);
        try appendInt(u16, &out, allocator, 12);
        try alignBuf(&out, allocator, 4);

        const vec_pos = out.items.len;
        writeInt(u32, out.items, sub_f4_pos, @intCast(vec_pos - sub_f4_pos));
        try appendInt(u32, &out, allocator, @intCast(spec.buffers.len));
        const elem_off_start = out.items.len;
        for (0..spec.buffers.len) |_| {
            try appendInt(u32, &out, allocator, 0);
        }
        for (spec.buffers, 0..) |b, idx| {
            const ep = elem_off_start + idx * 4;
            const tp = out.items.len;
            writeInt(u32, out.items, ep, @intCast(tp - ep));
            try appendInt(i32, &out, allocator, @intCast(tp - b_vt));
            try appendInt(u32, &out, allocator, 5);
            try appendInt(u32, &out, allocator, b.buffer_index);
            try appendInt(u32, &out, allocator, b.word_offset);
        }
    }

    if (spec.pconst_data.len > 0) {
        try alignBuf(&out, allocator, 4);
        const vec_pos = out.items.len;
        writeInt(u32, out.items, sub_f13_pos, @intCast(vec_pos - sub_f13_pos));
        try appendInt(u32, &out, allocator, @intCast(spec.pconst_data.len));
        try out.appendSlice(allocator, spec.pconst_data);
    }

    if (spec.cp_buffers.len > 0) {
        try alignBuf(&out, allocator, 4);
        const vec_pos = out.items.len;
        writeInt(u32, out.items, sub_f27_pos, @intCast(vec_pos - sub_f27_pos));
        try appendInt(u32, &out, allocator, @intCast(spec.cp_buffers.len));
        for (spec.cp_buffers) |cb| {
            try appendInt(u32, &out, allocator, cb);
        }
    }

    try alignBuf(&out, allocator, 8);
    return out.toOwnedSlice(allocator);
}

fn buildLdmdMetadata(allocator: std.mem.Allocator, entry: []const u8) std.mem.Allocator.Error![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);

    try appendInt(u32, &out, allocator, 16);

    try appendInt(u16, &out, allocator, 6);
    try appendInt(u16, &out, allocator, 8);
    try appendInt(u16, &out, allocator, 4);
    try appendInt(u16, &out, allocator, 0);
    try appendInt(u32, &out, allocator, 0);

    try appendInt(i32, &out, allocator, 12);
    const root_f0_pos = out.items.len;
    try appendInt(u32, &out, allocator, 0);

    const lvt = out.items.len;
    try appendInt(u16, &out, allocator, 4 + 8 * 2);
    try appendInt(u16, &out, allocator, 8);
    for (0..8) |field| {
        try appendInt(u16, &out, allocator, if (field == 7) 4 else 0);
    }

    try alignBuf(&out, allocator, 4);
    const lsub = out.items.len;
    writeInt(u32, out.items, root_f0_pos, @intCast(lsub - root_f0_pos));
    try appendInt(i32, &out, allocator, @intCast(lsub - lvt));
    const str_fpos = out.items.len;
    try appendInt(u32, &out, allocator, 0);

    const str_pos = out.items.len;
    writeInt(u32, out.items, str_fpos, @intCast(str_pos - str_fpos));
    try appendInt(u32, &out, allocator, @intCast(entry.len));
    try out.appendSlice(allocator, entry);
    try out.append(allocator, 0);
    try alignBuf(&out, allocator, 8);
    return out.toOwnedSlice(allocator);
}

fn buildInnerMachO(allocator: std.mem.Allocator, spec: KernelSpec) std.mem.Allocator.Error![]u8 {
    const meta = try buildComputeMetadata(allocator, spec);
    defer allocator.free(meta);
    const ldmd = try buildLdmdMetadata(allocator, spec.entry);
    defer allocator.free(ldmd);

    var text: std.ArrayListUnmanaged(u8) = .empty;
    defer text.deinit(allocator);

    const has_cp = spec.cp_code.len > 0;
    if (has_cp) {
        try text.appendSlice(allocator, spec.cp_code);
        try alignBuf(&text, allocator, 64);
    }
    const main_rel: u64 = text.items.len;
    try text.appendSlice(allocator, spec.main_code);
    try alignBuf(&text, allocator, 8);

    const seg_cmd_size: u32 = 72 + 3 * 80;
    const sym_cmd_size: u32 = 24;
    const sizeofcmds: u32 = seg_cmd_size + sym_cmd_size;
    const header_and_cmds: usize = 32 + sizeofcmds;

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);
    try out.appendNTimes(allocator, 0, header_and_cmds);

    try alignBuf(&out, allocator, 64);
    const text_off: u32 = @intCast(out.items.len);
    try out.appendSlice(allocator, text.items);

    try alignBuf(&out, allocator, 8);
    const meta_off: u32 = @intCast(out.items.len);
    try out.appendSlice(allocator, meta);

    try alignBuf(&out, allocator, 8);
    const ldmd_off: u32 = @intCast(out.items.len);
    try out.appendSlice(allocator, ldmd);

    const s_cp = "_agc.main.constant_program";
    const s_main = "_agc.main";
    var strtab: std.ArrayListUnmanaged(u8) = .empty;
    defer strtab.deinit(allocator);
    try strtab.append(allocator, 0);
    const cp_strx: u32 = @intCast(strtab.items.len);
    if (has_cp) {
        try strtab.appendSlice(allocator, s_cp);
        try strtab.append(allocator, 0);
    }
    const main_strx: u32 = @intCast(strtab.items.len);
    try strtab.appendSlice(allocator, s_main);
    try strtab.append(allocator, 0);

    try alignBuf(&out, allocator, 8);
    const sym_off: u32 = @intCast(out.items.len);
    const nsyms: u32 = if (has_cp) 2 else 1;
    const text_addr: u64 = 0x1000;
    if (has_cp) {
        try appendInt(u32, &out, allocator, cp_strx);
        try out.appendSlice(allocator, &.{ 0x0f, 1, 0, 0 });
        try appendInt(u64, &out, allocator, text_addr);
    }
    try appendInt(u32, &out, allocator, main_strx);
    try out.appendSlice(allocator, &.{ 0x0f, 1, 0, 0 });
    try appendInt(u64, &out, allocator, text_addr + main_rel);

    const str_off: u32 = @intCast(out.items.len);
    try out.appendSlice(allocator, strtab.items);
    try alignBuf(&out, allocator, 8);

    writeInt(u32, out.items, 0, mh_magic_64);
    writeInt(u32, out.items, 4, cpu_type_applegpu);
    writeInt(u32, out.items, 8, spec.cpusubtype);
    writeInt(u32, out.items, 12, mh_object);
    writeInt(u32, out.items, 16, 2);
    writeInt(u32, out.items, 20, sizeofcmds);

    const seg_off: usize = 32;
    writeInt(u32, out.items, seg_off + 0, lc_segment_64);
    writeInt(u32, out.items, seg_off + 4, seg_cmd_size);
    writeInt(u64, out.items, seg_off + 24, text_addr);
    writeInt(u64, out.items, seg_off + 32, text.items.len);
    writeInt(u64, out.items, seg_off + 40, text_off);
    writeInt(u64, out.items, seg_off + 48, out.items.len - text_off);
    writeInt(u32, out.items, seg_off + 56, 7);
    writeInt(u32, out.items, seg_off + 60, 7);
    writeInt(u32, out.items, seg_off + 64, 3);

    const s0 = seg_off + 72;
    @memcpy(out.items[s0..][0..6], "__text");
    @memcpy(out.items[s0 + 16 ..][0..6], "__TEXT");
    writeInt(u64, out.items, s0 + 32, text_addr);
    writeInt(u64, out.items, s0 + 40, text.items.len);
    writeInt(u32, out.items, s0 + 48, text_off);
    writeInt(u32, out.items, s0 + 52, 6);

    const s1 = s0 + 80;
    @memcpy(out.items[s1..][0..9], "__compute");
    @memcpy(out.items[s1 + 16 ..][0..14], "__GPU_METADATA");
    writeInt(u64, out.items, s1 + 40, meta.len);
    writeInt(u32, out.items, s1 + 48, meta_off);
    writeInt(u32, out.items, s1 + 52, 3);

    const s2 = s1 + 80;
    @memcpy(out.items[s2..][0..9], "__compute");
    @memcpy(out.items[s2 + 16 ..][0..11], "__GPU_LD_MD");
    writeInt(u64, out.items, s2 + 40, ldmd.len);
    writeInt(u32, out.items, s2 + 48, ldmd_off);
    writeInt(u32, out.items, s2 + 52, 3);

    const sym_cmd = seg_off + seg_cmd_size;
    writeInt(u32, out.items, sym_cmd + 0, lc_symtab);
    writeInt(u32, out.items, sym_cmd + 4, sym_cmd_size);
    writeInt(u32, out.items, sym_cmd + 8, sym_off);
    writeInt(u32, out.items, sym_cmd + 12, nsyms);
    writeInt(u32, out.items, sym_cmd + 16, str_off);
    writeInt(u32, out.items, sym_cmd + 20, @intCast(strtab.items.len));

    return out.toOwnedSlice(allocator);
}

pub fn emit(allocator: std.mem.Allocator, spec: KernelSpec) Error![]u8 {
    try validateSpec(spec);
    const inner = try buildInnerMachO(allocator, spec);
    defer allocator.free(inner);

    const seg_cmd_size: u32 = 72 + 80;
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);

    try appendInt(u32, &out, allocator, mh_magic_64);
    try appendInt(u32, &out, allocator, cpu_type_applegpu);
    try appendInt(u32, &out, allocator, spec.cpusubtype);
    try appendInt(u32, &out, allocator, mh_object);
    try appendInt(u32, &out, allocator, 1);
    try appendInt(u32, &out, allocator, seg_cmd_size);
    try appendInt(u32, &out, allocator, 0);
    try appendInt(u32, &out, allocator, 0);

    const seg_pos = out.items.len;
    try appendInt(u32, &out, allocator, lc_segment_64);
    try appendInt(u32, &out, allocator, seg_cmd_size);
    try appendFixedName(&out, allocator, "__TEXT");
    try appendInt(u64, &out, allocator, 0);
    try appendInt(u64, &out, allocator, inner.len);
    const seg_fileoff_pos = out.items.len;
    try appendInt(u64, &out, allocator, 0);
    try appendInt(u64, &out, allocator, inner.len);
    try appendInt(u32, &out, allocator, 7);
    try appendInt(u32, &out, allocator, 7);
    try appendInt(u32, &out, allocator, 1);
    try appendInt(u32, &out, allocator, 0);

    try appendFixedName(&out, allocator, "__compute");
    try appendFixedName(&out, allocator, "__TEXT");
    try appendInt(u64, &out, allocator, 0);
    try appendInt(u64, &out, allocator, inner.len);
    const sect_fileoff_pos = out.items.len;
    try appendInt(u32, &out, allocator, 0);
    try appendInt(u32, &out, allocator, 4);
    try appendInt(u32, &out, allocator, 0);
    try appendInt(u32, &out, allocator, 0);
    try appendInt(u32, &out, allocator, 0);
    try appendInt(u32, &out, allocator, 0);
    try appendInt(u32, &out, allocator, 0);
    try appendInt(u32, &out, allocator, 0);
    _ = seg_pos;

    try alignBuf(&out, allocator, 16);
    const inner_off: u32 = @intCast(out.items.len);
    writeInt(u64, out.items, seg_fileoff_pos, inner_off);
    writeInt(u32, out.items, sect_fileoff_pos, inner_off);
    try out.appendSlice(allocator, inner);

    return out.toOwnedSlice(allocator);
}
