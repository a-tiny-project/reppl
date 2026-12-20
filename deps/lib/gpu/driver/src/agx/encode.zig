const std = @import("std");
const abi = @import("abi.zig");
const archive = @import("archive.zig");

pub const Error = abi.Error;
pub const KernelImage = archive.KernelImage;
pub const SegmentResource = abi.SegmentResource;

pub const Dimensions = struct {
    x: u32 = 1,
    y: u32 = 1,
    z: u32 = 1,

    pub fn valid(self: Dimensions) bool {
        return self.x > 0 and self.y > 0 and self.z > 0;
    }
};

fn writeInt(comptime T: type, dst: []u8, off: usize, val: T) void {
    std.mem.writeInt(T, dst[off..][0..@sizeOf(T)], val, .little);
}

pub fn encodeMovImm(reg: u8, val: u32) [8]u8 {
    return .{
        ((reg & 0x0f) << 4) | 0x0c,
        @as(u8, 0x80) | @as(u8, @truncate(val & 0x7f)),
        ((reg >> 4) << 6) | 0x02,
        @as(u8, @truncate((val >> 25) & 0x7f)) << 1,
        @as(u8, @truncate((val >> 7) & 0x0f)) << 1,
        @as(u8, @truncate((val >> 11) & 0x03)) << 2,
        @truncate((val >> 13) & 0xff),
        @truncate((val >> 21) & 0x0f),
    };
}

pub fn encodePutUniform(u_slot: u32, hreg: u8, is32: bool, wait: bool) Error![4]u8 {
    if (u_slot >= 64) return error.InvalidArgument;
    return .{
        @as(u8, @truncate((u_slot & 0x0f) << 4)) | 0x0b,
        hreg,
        @as(u8, @truncate((u_slot >> 4) << 6)) | (if (is32) @as(u8, 0x09) else @as(u8, 0x01)),
        if (wait) 0x44 else 0x04,
    };
}

pub fn encodePutUniformExt(u_slot: u32, hreg: u8, wait: bool) Error![10]u8 {
    if (u_slot < 64 or u_slot >= abi.max_uniform_slots) return error.InvalidArgument;
    return .{
        @as(u8, @truncate((u_slot & 0x0f) << 4)) | 0x0b,
        (hreg & 0x7e) | 0x01,
        @as(u8, @truncate(((u_slot >> 4) & 0x03) << 6)) | 0x0f,
        0x00,
        @as(u8, @truncate((u_slot >> 6) << 6)) | 0x02,
        (if (wait) @as(u8, 0x40) else @as(u8, 0x00)) | 0x10 | (hreg >> 7),
        0x00,
        0x00,
        0x00,
        0x00,
    };
}

fn emitPutUniform32(dst: []u8, ho: *usize, u_slot: u32, hreg: u8, wait: bool) Error!void {
    if (u_slot < 64) {
        if (ho.* + 4 > dst.len) return error.BufferTooSmall;
        const ins = try encodePutUniform(u_slot, hreg, true, wait);
        @memcpy(dst[ho.*..][0..4], &ins);
        ho.* += 4;
    } else {
        if (ho.* + 10 > dst.len) return error.BufferTooSmall;
        const ins = try encodePutUniformExt(u_slot, hreg, wait);
        @memcpy(dst[ho.*..][0..10], &ins);
        ho.* += 10;
    }
}

pub fn encodeDevLoad(dst_hreg: u8, base_reg: u8, word_count: u32) Error![14]u8 {
    const smask: u8 = switch (word_count) {
        1 => 0x51,
        2 => 0x59,
        3 => 0x5d,
        4 => 0x57,
        else => return error.InvalidArgument,
    };
    return .{
        0x67,  0x00, 0x54, dst_hreg, base_reg, 0x00, 0x00, 0x00,
        smask, 0x00, 0x00, 0x40,     0x26,     0x00,
    };
}

pub const max_tgmem_bytes: u32 = 64 * 1024;
pub const max_stack_bytes: u32 = 0xfff0;
pub const max_cp_slot_buffers: usize = 16;
pub const cdm_barrier_full: u32 = 0x60000160;
pub const cdm_terminate: u32 = 0x40000000;

pub fn maxPreambleBytes(kernel: *const KernelImage) Error!usize {
    if (kernel.unif_words > abi.max_uniform_slots) return error.UnsupportedKernel;
    var total: usize = 36;
    for (kernel.uniforms()) |u| {
        if (u.u_start > abi.max_uniform_slots or u.count > abi.max_uniform_slots - u.u_start) {
            return error.UnsupportedKernel;
        }
        const count: usize = @intCast(u.count);
        switch (u.kind) {
            .constant_pool => {
                total += count * 18;
            },
            .arg_buffer, .inline_buffer => {
                const chunks = (count + 3) / 4;
                total += chunks * 30 + count * 14;
            },
            _ => return error.UnsupportedKernel,
        }
    }
    total += @as(usize, kernel.unif_words) * 10;
    total += if (kernel.cp_code.len > 0) kernel.cp_code.len else 4;
    return (total + 63) & ~@as(usize, 63);
}

pub fn stackWord(stack_bytes: u32) Error!u16 {
    if (stack_bytes == 0) return 0;
    const aligned = std.math.add(u32, stack_bytes, 15) catch return error.UnsupportedKernel;
    const rounded = aligned & ~@as(u32, 15);
    if (rounded > max_stack_bytes) return error.UnsupportedKernel;
    return @intCast(rounded);
}

pub fn threadgroupMemoryWord(tgmem_bytes: u32) Error!u32 {
    if (tgmem_bytes == 0) return 0;
    if (tgmem_bytes > max_tgmem_bytes) return error.UnsupportedKernel;
    const aligned = (tgmem_bytes + 63) & ~@as(u32, 63);
    return (aligned << 2) | 0x80;
}

pub fn prefetchHint(main_code_bytes: usize) u64 {
    if (main_code_bytes <= 63) return 4;
    if (main_code_bytes <= 128) return 0;
    if (main_code_bytes <= 256) return 2;
    return 6;
}

pub fn encodePreamble(
    dst: []u8,
    kernel: *const KernelImage,
    shader_gpu: u64,
    arg_table_gpu: u64,
    buffers: *const [abi.max_bindings]u64,
) Error!usize {
    if (kernel.unif_words > abi.max_uniform_slots) return error.UnsupportedKernel;
    if (kernel.cp_uniform_count > 60) return error.UnsupportedKernel;
    if (kernel.cp_uniform_count == 0 and kernel.cp_buffer_count > max_cp_slot_buffers) return error.UnsupportedKernel;
    const tgmem_word = try threadgroupMemoryWord(kernel.tgmem_bytes);
    const stack_word = try stackWord(kernel.stack_bytes);
    var cp_slot: [abi.max_uniform_slots]i16 = @splat(-1);
    if (kernel.cp_uniform_count > 0) {
        for (kernel.cpUniforms(), 0..) |us, idx| {
            if (us >= abi.max_uniform_slots) return error.UnsupportedKernel;
            cp_slot[us] = @intCast(4 + idx);
        }
    } else {
        for (kernel.cpBuffers(), 0..) |cp_buf, c| {
            for (kernel.buffers()) |b| {
                if (b.buffer_index == cp_buf) {
                    if (b.word_offset >= abi.max_uniform_slots - 1) return error.UnsupportedKernel;
                    const wo = b.word_offset;
                    cp_slot[wo] = @intCast(4 + c * 2);
                    cp_slot[wo + 1] = @intCast(4 + c * 2 + 1);
                }
            }
        }
    }

    var ho: usize = 0;
    if (dst.len < 36) return error.BufferTooSmall;
    dst[ho] = 0x77;
    dst[ho + 1] = 0x00;
    dst[ho + 2] = 0x2a;
    dst[ho + 3] = 0x41;
    writeInt(u32, dst, ho + 4, tgmem_word);
    ho += 8;

    dst[ho] = 0x77;
    dst[ho + 1] = 0x01;
    const launch_addr = ((shader_gpu << 1) | 0x2a) | (prefetchHint(kernel.main_code.len) << 48);
    writeInt(u64, dst, ho + 2, launch_addr);
    ho += 10;

    var f7_00 = [_]u8{ 0xf7, 0x00, 0x2a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 };
    if (stack_word != 0) {
        writeInt(u16, &f7_00, 5, stack_word);
        writeInt(u16, &f7_00, 7, stack_word);
    }
    @memcpy(dst[ho..][0..f7_00.len], &f7_00);
    ho += f7_00.len;

    const z0 = encodeMovImm(0, 0);
    @memcpy(dst[ho..][0..8], &z0);
    ho += 8;

    var covered: [abi.max_uniform_slots]bool = @splat(false);
    for (kernel.uniforms()) |u| {
        if (u.u_start > abi.max_uniform_slots or u.count > abi.max_uniform_slots - u.u_start) {
            return error.UnsupportedKernel;
        }
        for (0..u.count) |k| covered[u.u_start + k] = true;
        switch (u.kind) {
            .constant_pool => {
                for (0..u.count) |k| {
                    const us = u.u_start + @as(u32, @intCast(k));
                    const boff = (@as(u64, u.word_offset) + @as(u64, k)) * 4;
                    const val: u32 = if (boff + 4 <= kernel.pconst_data.len)
                        std.mem.readInt(u32, kernel.pconst_data[@intCast(boff)..][0..4], .little)
                    else
                        0;
                    if (val == 0) {
                        try emitPutUniform32(dst, &ho, us, 0x00, false);
                    } else {
                        if (ho + 8 > dst.len) return error.BufferTooSmall;
                        const mov = encodeMovImm(1, val);
                        @memcpy(dst[ho..][0..8], &mov);
                        ho += 8;
                        try emitPutUniform32(dst, &ho, us, 0x02, false);
                    }
                }
            },
            .arg_buffer, .inline_buffer => {
                if (u.kind == .inline_buffer and u.buffer_index >= abi.max_bindings) {
                    return error.UnsupportedKernel;
                }
                const base_gpu = if (u.kind == .arg_buffer) arg_table_gpu else buffers[u.buffer_index];
                var done: u32 = 0;
                while (done < u.count) {
                    const chunk: u32 = @min(4, u.count - done);
                    const addr = std.math.add(
                        u64,
                        base_gpu,
                        (@as(u64, u.word_offset) + @as(u64, done)) * 4,
                    ) catch return error.InvalidArgument;
                    if (ho + 30 + @as(usize, chunk) * 14 > dst.len) return error.BufferTooSmall;
                    const mlo = encodeMovImm(2, @truncate(addr));
                    const mhi = encodeMovImm(3, @truncate(addr >> 32));
                    const ld = try encodeDevLoad(0x24, 2, chunk);
                    @memcpy(dst[ho..][0..8], &mlo);
                    ho += 8;
                    @memcpy(dst[ho..][0..8], &mhi);
                    ho += 8;
                    @memcpy(dst[ho..][0..14], &ld);
                    ho += 14;
                    for (0..chunk) |j| {
                        const us = u.u_start + done + @as(u32, @intCast(j));
                        const hreg: u8 = @intCast(0x24 + j * 2);
                        const wait = (j == 0);
                        if (u.kind == .arg_buffer and cp_slot[us] >= 0) {
                            if (us >= 64) return error.UnsupportedKernel;
                            const p1 = try encodePutUniform(us, hreg, false, wait);
                            @memcpy(dst[ho..][0..4], &p1);
                            ho += 4;
                            const cps: u32 = @intCast(cp_slot[us]);
                            if (cps >= 64) return error.UnsupportedKernel;
                            dst[ho] = @as(u8, @truncate((cps & 0x0f) << 4)) | 0x0b;
                            dst[ho + 1] = hreg + 1;
                            dst[ho + 2] = @as(u8, @truncate(((cps >> 4) & 0x03) << 6)) | 0x0f;
                            const ext = [_]u8{ 0x00, 0x22, 0x00, 0x00, 0x14, 0x00, 0x00 };
                            @memcpy(dst[ho + 3 ..][0..ext.len], &ext);
                            ho += 10;
                        } else {
                            try emitPutUniform32(dst, &ho, us, hreg, wait);
                        }
                    }
                    done += chunk;
                }
            },
            _ => return error.UnsupportedKernel,
        }
    }

    for (0..kernel.unif_words) |us_usize| {
        if (!covered[us_usize]) {
            try emitPutUniform32(dst, &ho, @intCast(us_usize), 0x00, false);
        }
    }

    if (kernel.cp_code.len > 0) {
        if (ho + kernel.cp_code.len > dst.len) return error.BufferTooSmall;
        @memcpy(dst[ho..][0..kernel.cp_code.len], kernel.cp_code);
        ho += kernel.cp_code.len;
    } else {
        if (ho + 4 > dst.len) return error.BufferTooSmall;
        const stop = [_]u8{ 0x0e, 0x00, 0x00, 0x00 };
        @memcpy(dst[ho..][0..4], &stop);
        ho += 4;
    }
    return ho;
}

pub fn encodeCdmDispatch(
    dst: []u8,
    kernel: *const KernelImage,
    helper_gpu: u64,
    code_base_gpu: u64,
    groups: Dimensions,
    threads_per_group: Dimensions,
) Error!usize {
    if (dst.len < @sizeOf(abi.CdmDispatch)) return error.BufferTooSmall;
    if (!groups.valid() or !threads_per_group.valid()) return error.InvalidArgument;
    if (kernel.cscratch_bytes > 0x7fffff) return error.UnsupportedKernel;
    if (helper_gpu < code_base_gpu or ((helper_gpu - code_base_gpu) & 63) != 0) return error.InvalidArgument;
    const tx = std.math.mul(u32, groups.x, threads_per_group.x) catch return error.InvalidArgument;
    const ty = std.math.mul(u32, groups.y, threads_per_group.y) catch return error.InvalidArgument;
    const tz = std.math.mul(u32, groups.z, threads_per_group.z) catch return error.InvalidArgument;
    const delta = (helper_gpu - code_base_gpu) >> 6;
    if (delta > std.math.maxInt(u32)) return error.InvalidArgument;

    writeInt(u32, dst, 0x00, if (kernel.num_regs > 8) 0x00880000 else 0x00080000);
    writeInt(u32, dst, 0x04, 0x01000000 | (kernel.cscratch_bytes << 1));
    writeInt(u32, dst, 0x08, @intCast(delta));
    writeInt(u32, dst, 0x0c, 0x40000001);
    writeInt(u32, dst, 0x10, tx);
    writeInt(u32, dst, 0x14, ty);
    writeInt(u32, dst, 0x18, tz);
    writeInt(u32, dst, 0x1c, threads_per_group.x);
    writeInt(u32, dst, 0x20, threads_per_group.y);
    writeInt(u32, dst, 0x24, threads_per_group.z);
    writeInt(u32, dst, 0x28, cdm_barrier_full);
    return @sizeOf(abi.CdmDispatch);
}

pub fn encodeCdmBarrier(dst: []u8) Error!usize {
    if (dst.len < 4) return error.BufferTooSmall;
    writeInt(u32, dst, 0, cdm_barrier_full);
    return 4;
}

pub fn encodeCdmTerminate(dst: []u8) Error!usize {
    if (dst.len < 4) return error.BufferTooSmall;
    writeInt(u32, dst, 0, cdm_terminate);
    return 4;
}

pub fn encodeSegmentList(
    seg: *[abi.shared_region_bytes]u8,
    seg_id: u64,
    cmd_id: u64,
    cmd_len: u32,
    entries: []const SegmentResource,
) Error!void {
    if (entries.len > abi.max_segment_resources) return error.TooManyResources;
    @memset(seg, 0);
    const count: u32 = @intCast(entries.len);
    const groups: u32 = (count + 5) / 6;
    writeInt(u64, seg, 0x00, seg_id);
    writeInt(u32, seg, 0x08, 1);
    writeInt(u32, seg, 0x0c, 0x40000001);
    writeInt(u32, seg, 0x14, 0xac);
    writeInt(u64, seg, 0x18, seg_id);
    writeInt(u32, seg, 0x20, 1);
    writeInt(u32, seg, 0x24, 0x80000000 | (0x30 + groups * 0x40));
    writeInt(u64, seg, 0x28, cmd_id);
    writeInt(u32, seg, 0x30, 0xac);
    writeInt(u32, seg, 0x34, 0xac + cmd_len);
    writeInt(u32, seg, 0x40, count);
    writeInt(u32, seg, 0x44, groups);
    for (0..groups) |g| {
        const base = 0x48 + g * 0x40;
        const rem = entries.len - g * 6;
        const cnt: usize = @min(6, rem);
        for (0..cnt) |j| {
            const e = entries[g * 6 + j];
            writeInt(u32, seg, base + j * 4, e.handle);
            writeInt(u32, seg, base + 0x18 + j * 4, e.access);
            writeInt(u16, seg, base + 0x30 + j * 2, e.flags);
        }
        writeInt(u16, seg, base + 0x3e, @intCast(cnt));
    }
}

pub fn encodeComputeCommand(
    cmd: *[abi.shared_region_bytes]u8,
    cmd_id: u64,
    stream_start: u64,
    stream_end: u64,
    arg_gpu: u64,
    aux_gpu: u64,
) void {
    @memset(cmd, 0);
    writeInt(u32, cmd, 0x00, 15);
    writeInt(u32, cmd, 0x04, 0xac);
    writeInt(u32, cmd, 0xac, 0x10000);
    writeInt(u32, cmd, 0xb0, 0x330);
    writeInt(u32, cmd, 0x134, 4);
    writeInt(u32, cmd, 0x150, 0x268);
    writeInt(u32, cmd, 0x154, 3);
    writeInt(u32, cmd, 0x168, 1);
    writeInt(u64, cmd, 0x174, stream_start);
    writeInt(u64, cmd, 0x1cc, arg_gpu);
    writeInt(u64, cmd, 0x1d4, stream_end);
    writeInt(u64, cmd, 0x1e4, arg_gpu + 0x2980);
    writeInt(u64, cmd, 0x1ec, arg_gpu + 0x2988);
    writeInt(u64, cmd, 0x1f4, arg_gpu + 0x2990);
    writeInt(u64, cmd, 0x1fc, arg_gpu + 0x2998);
    writeInt(u32, cmd, 0x204, 1);
    writeInt(u64, cmd, 0x20c, aux_gpu);
    writeInt(u32, cmd, 0x214, 2);
    writeInt(u32, cmd, 0x218, 0x1c);
    writeInt(u32, cmd, 0x234, @truncate(cmd_id));
    writeInt(u32, cmd, 0x240, 0xffffffff);
    writeInt(u32, cmd, 0x2c4, 0x045f0000);
    writeInt(u32, cmd, 0x2cc, 0x07a60000);
    writeInt(u32, cmd, 0x2d4, 0x00000264);
    writeInt(u32, cmd, 0x2dc, 0x00400020);
    writeInt(u32, cmd, 0x2e0, 0x00fd0060);
    writeInt(u32, cmd, 0x2e4, 0xc20000fe);
    writeInt(u32, cmd, 0x2e8, 0x00000002);
    writeInt(u32, cmd, 0x3a8, 8);
    writeInt(u32, cmd, 0x3c8, 0xffffffff);
    writeInt(u32, cmd, 0x3cc, 0xffffffff);
    writeInt(u32, cmd, 0x3d0, 0xffffffff);
}
