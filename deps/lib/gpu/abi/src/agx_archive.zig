const std = @import("std");

pub const mh_magic_64: u32 = 0xfeedfacf;
pub const cpu_type_applegpu: u32 = 0x0100_0013;
pub const lc_symtab: u32 = 0x2;
pub const lc_segment_64: u32 = 0x19;
pub const max_uniforms: usize = 32;
pub const max_buffers: usize = 32;
pub const max_name_bytes: usize = 128;
pub const max_parsed_cp_buffers: usize = 24;

pub const BufferBinding = struct {
    buffer_index: u32,
    word_offset: u32,
};

fn readInt(comptime T: type, buf: []const u8, off: usize) ?T {
    const n = @sizeOf(T);
    if (off > buf.len or n > buf.len - off) return null;
    return std.mem.readInt(T, buf[off..][0..n], .little);
}

fn cstrEq(field: []const u8, expected: []const u8) bool {
    const end = std.mem.indexOfScalar(u8, field, 0) orelse field.len;
    return std.mem.eql(u8, field[0..end], expected);
}

const FbVTable = struct {
    pos: usize,
    vsize: u16,
    tsize: u16,
};

fn fbVtable(buf: []const u8, tpos: usize) ?FbVTable {
    const voff = readInt(i32, buf, tpos) orelse return null;
    const vt_signed = @as(i64, @intCast(tpos)) - @as(i64, voff);
    if (vt_signed < 0 or vt_signed > buf.len) return null;
    const vt: usize = @intCast(vt_signed);
    const vsize = readInt(u16, buf, vt) orelse return null;
    const tsize = readInt(u16, buf, vt + 2) orelse return null;
    if (vsize < 4 or vsize > buf.len - vt) return null;
    if (tsize > buf.len - tpos) return null;
    return .{ .pos = vt, .vsize = vsize, .tsize = tsize };
}

fn fbFieldPos(buf: []const u8, tpos: usize, field: usize) ?usize {
    const vt = fbVtable(buf, tpos) orelse return null;
    if (4 + field * 2 + 2 > vt.vsize) return null;
    const fo = readInt(u16, buf, vt.pos + 4 + field * 2) orelse return null;
    if (fo == 0 or fo > buf.len - tpos or 4 > buf.len - (tpos + fo)) return null;
    return tpos + fo;
}

fn fbFieldVal(buf: []const u8, tpos: usize, field: usize, default_val: u32) u32 {
    const vt = fbVtable(buf, tpos) orelse return default_val;
    if (4 + field * 2 + 2 > vt.vsize) return default_val;
    const fo = readInt(u16, buf, vt.pos + 4 + field * 2) orelse return default_val;
    if (fo == 0) return default_val;
    const nfields = (vt.vsize - 4) / 2;
    var next_fo: u16 = vt.tsize;
    for (0..nfields) |i| {
        const f2 = readInt(u16, buf, vt.pos + 4 + i * 2) orelse continue;
        if (f2 > fo and f2 < next_fo) next_fo = f2;
    }
    if (next_fo <= fo) return default_val;
    const width = next_fo - fo;
    const pos = tpos + fo;
    if (width >= 4) return readInt(u32, buf, pos) orelse default_val;
    if (width >= 2) return readInt(u16, buf, pos) orelse default_val;
    if (pos < buf.len) return buf[pos];
    return default_val;
}

fn fbReadString(buf: []const u8, fpos: usize) ?[]const u8 {
    const rel = readInt(u32, buf, fpos) orelse return null;
    if (rel > buf.len - fpos) return null;
    const spos = fpos + rel;
    const len = readInt(u32, buf, spos) orelse return null;
    if (spos + 4 > buf.len or len > buf.len - (spos + 4)) return null;
    return buf[spos + 4 ..][0..len];
}

fn fbSubtable(buf: []const u8) ?usize {
    const root = readInt(u32, buf, 0) orelse return null;
    const f0 = fbFieldPos(buf, root, 0) orelse return null;
    const rel = readInt(u32, buf, f0) orelse return null;
    if (rel > buf.len - f0) return null;
    return f0 + rel;
}

fn parseLdmdName(buf: []const u8) ?[]const u8 {
    const sub = fbSubtable(buf) orelse return null;
    const f7 = fbFieldPos(buf, sub, 7) orelse return null;
    return fbReadString(buf, f7);
}

pub const Entry = struct {
    name: []const u8,
    cpusubtype: u32,
    text: []const u8,
    main_offset: usize,
    cp_offset: ?usize,
    metadata: []const u8,
    compute: usize,

    pub fn validMetadata(self: Entry) bool {
        return fbVtable(self.metadata, self.compute) != null;
    }
};

pub const Iterator = struct {
    data: []const u8,
    offset: usize = 0,

    pub fn next(self: *Iterator) ?Entry {
        while (self.offset <= self.data.len and self.data.len - self.offset >= 32) {
            const off = self.offset;
            self.offset += 4;
            if (parseEntry(self.data, off)) |entry| return entry;
        }
        return null;
    }
};

fn parseEntry(data: []const u8, off: usize) ?Entry {
    const magic = readInt(u32, data, off) orelse return null;
    if (magic != mh_magic_64) return null;
    const cputype = readInt(u32, data, off + 4) orelse return null;
    if (cputype != cpu_type_applegpu) return null;
    const cpusubtype = readInt(u32, data, off + 8) orelse return null;
    const ncmds = readInt(u32, data, off + 16) orelse return null;
    const scmds = readInt(u32, data, off + 20) orelse return null;
    if (ncmds == 0 or ncmds >= 64 or scmds > data.len - off - 32) return null;

    var cur: usize = off + 32;
    const cmd_end = cur + scmds;
    var text_addr: u64 = 0;
    var text_slice: []const u8 = &.{};
    var meta_slice: []const u8 = &.{};
    var ldmd_slice: []const u8 = &.{};
    var symoff: u32 = 0;
    var nsyms: u32 = 0;
    var stroff: u32 = 0;
    var strsize: u32 = 0;

    for (0..ncmds) |_| {
        if (cmd_end - cur < 8) return null;
        const cmd = readInt(u32, data, cur) orelse return null;
        const csz = readInt(u32, data, cur + 4) orelse return null;
        if (csz < 8 or csz > cmd_end - cur) return null;
        if (cmd == lc_segment_64 and csz >= 72) {
            const nsects = readInt(u32, data, cur + 64) orelse return null;
            if (nsects > (csz - 72) / 80) return null;
            var sc = cur + 72;
            for (0..nsects) |_| {
                const sname = data[sc..][0..16];
                const seg = data[sc + 16 ..][0..16];
                const saddr = readInt(u64, data, sc + 32) orelse return null;
                const ssz = readInt(u64, data, sc + 40) orelse return null;
                const soff = readInt(u32, data, sc + 48) orelse return null;
                if (soff <= data.len - off and ssz <= data.len - off - soff) {
                    const bytes = data[off + soff ..][0..@intCast(ssz)];
                    if (cstrEq(seg, "__TEXT") and cstrEq(sname, "__text")) {
                        text_addr = saddr;
                        text_slice = bytes;
                    } else if (cstrEq(seg, "__GPU_METADATA") and cstrEq(sname, "__compute")) {
                        meta_slice = bytes;
                    } else if (cstrEq(seg, "__GPU_LD_MD") and cstrEq(sname, "__compute")) {
                        ldmd_slice = bytes;
                    }
                }
                sc += 80;
            }
        } else if (cmd == lc_symtab and csz >= 24) {
            symoff = readInt(u32, data, cur + 8) orelse return null;
            nsyms = readInt(u32, data, cur + 12) orelse return null;
            stroff = readInt(u32, data, cur + 16) orelse return null;
            strsize = readInt(u32, data, cur + 20) orelse return null;
        }
        cur += csz;
    }

    if (meta_slice.len == 0 or text_slice.len == 0 or nsyms == 0) return null;
    if (symoff > data.len - off or nsyms > (data.len - off - symoff) / 16) return null;
    if (stroff > data.len - off or strsize > data.len - off - stroff) return null;

    const strtab = data[off + stroff ..][0..strsize];
    var main_sym: ?u64 = null;
    var cp_sym: ?u64 = null;
    for (0..nsyms) |i| {
        const e = off + symoff + i * 16;
        const strx = readInt(u32, data, e) orelse return null;
        if (strx >= strtab.len) continue;
        const tail = strtab[strx..];
        const nul = std.mem.indexOfScalar(u8, tail, 0) orelse continue;
        const sym_name = tail[0..nul];
        if (std.mem.eql(u8, sym_name, "_agc.main")) {
            main_sym = readInt(u64, data, e + 8);
        } else if (std.mem.eql(u8, sym_name, "_agc.main.constant_program")) {
            cp_sym = readInt(u64, data, e + 8);
        }
    }

    const mval = main_sym orelse return null;
    if (mval < text_addr or mval - text_addr >= text_slice.len) return null;
    const main_rel: usize = @intCast(mval - text_addr);

    const name = parseLdmdName(ldmd_slice) orelse "";
    const cp_offset: ?usize = if (cp_sym) |value|
        if (value >= text_addr and value - text_addr < text_slice.len) @intCast(value - text_addr) else null
    else
        null;
    return .{
        .name = name[0..@min(name.len, max_name_bytes)],
        .cpusubtype = cpusubtype,
        .text = text_slice,
        .main_offset = main_rel,
        .cp_offset = cp_offset,
        .metadata = meta_slice,
        .compute = fbSubtable(meta_slice) orelse return null,
    };
}

pub fn Reader(comptime UniformBinding: type, comptime max_uniform_slots: u32, comptime ReadError: type) type {
    return struct {
        const UniformKind = @FieldType(UniformBinding, "kind");

        pub const KernelImage = struct {
            name_buf: [max_name_bytes]u8 = @splat(0),
            name_len: u8 = 0,
            cputype: u32 = 0,
            cpusubtype: u32 = 0,
            code_bytes: []const u8 = &.{},
            main_offset: usize = 0,
            main_code: []const u8 = &.{},
            cp_code: []const u8 = &.{},
            pconst_data: []const u8 = &.{},
            num_regs: u32 = 0,
            unif_words: u32 = 0,
            tgmem_bytes: u32 = 0,
            cscratch_bytes: u32 = 0,
            stack_bytes: u32 = 0,
            uniforms_buf: [max_uniforms]UniformBinding = undefined,
            uniform_count: u8 = 0,
            buffers_buf: [max_buffers]BufferBinding = undefined,
            buffer_count: u8 = 0,
            cp_buffers_buf: [max_parsed_cp_buffers]u32 = @splat(0),
            cp_buffer_count: u8 = 0,
            cp_uniforms_buf: [max_uniform_slots]u16 = @splat(0),
            cp_uniform_count: u8 = 0,

            pub fn name(self: *const KernelImage) []const u8 {
                return self.name_buf[0..self.name_len];
            }

            pub fn uniforms(self: *const KernelImage) []const UniformBinding {
                return self.uniforms_buf[0..self.uniform_count];
            }

            pub fn buffers(self: *const KernelImage) []const BufferBinding {
                return self.buffers_buf[0..self.buffer_count];
            }

            pub fn cpBuffers(self: *const KernelImage) []const u32 {
                return self.cp_buffers_buf[0..self.cp_buffer_count];
            }

            pub fn cpUniforms(self: *const KernelImage) []const u16 {
                return self.cp_uniforms_buf[0..self.cp_uniform_count];
            }
        };

        fn parseComputeMeta(meta: []const u8, sub: usize, out: *KernelImage) bool {
            out.num_regs = fbFieldVal(meta, sub, 0, 0);
            out.unif_words = fbFieldVal(meta, sub, 1, 0);
            out.tgmem_bytes = fbFieldVal(meta, sub, 28, 0);
            out.cscratch_bytes = fbFieldVal(meta, sub, 31, 0);
            out.stack_bytes = fbFieldVal(meta, sub, 14, 0);

            if (fbFieldPos(meta, sub, 13)) |fp13| {
                const vrel = readInt(u32, meta, fp13) orelse return false;
                if (vrel > meta.len - fp13) return false;
                const vp = fp13 + vrel;
                const n = readInt(u32, meta, vp) orelse return false;
                if (vp + 4 > meta.len or n > meta.len - (vp + 4)) return false;
                out.pconst_data = meta[vp + 4 ..][0..n];
            }

            if (fbFieldPos(meta, sub, 2)) |fp2| {
                const vrel = readInt(u32, meta, fp2) orelse return false;
                if (vrel > meta.len - fp2) return false;
                const vp = fp2 + vrel;
                const n = readInt(u32, meta, vp) orelse return false;
                if (n > max_uniforms or vp + 4 > meta.len or n > (meta.len - (vp + 4)) / 4) return false;
                for (0..n) |i| {
                    const ep = vp + 4 + i * 4;
                    const erel = readInt(u32, meta, ep) orelse return false;
                    if (erel > meta.len - ep) return false;
                    const tp = ep + erel;
                    const kind = std.enums.fromInt(UniformKind, fbFieldVal(meta, tp, 0, 0)) orelse return false;
                    out.uniforms_buf[out.uniform_count] = .{
                        .kind = kind,
                        .buffer_index = fbFieldVal(meta, tp, 1, 0),
                        .count = fbFieldVal(meta, tp, 2, 0),
                        .u_start = fbFieldVal(meta, tp, 3, 0),
                        .word_offset = fbFieldVal(meta, tp, 4, 0),
                    };
                    out.uniform_count += 1;
                }
            }

            if (fbFieldPos(meta, sub, 4)) |fp4| {
                const vrel = readInt(u32, meta, fp4) orelse return false;
                if (vrel > meta.len - fp4) return false;
                const vp = fp4 + vrel;
                const n = readInt(u32, meta, vp) orelse return false;
                if (n > max_buffers or vp + 4 > meta.len or n > (meta.len - (vp + 4)) / 4) return false;
                for (0..n) |i| {
                    const ep = vp + 4 + i * 4;
                    const erel = readInt(u32, meta, ep) orelse return false;
                    if (erel > meta.len - ep) return false;
                    const tp = ep + erel;
                    out.buffers_buf[out.buffer_count] = .{
                        .buffer_index = fbFieldVal(meta, tp, 1, 0),
                        .word_offset = fbFieldVal(meta, tp, 2, 0),
                    };
                    out.buffer_count += 1;
                }
            }

            if (fbFieldPos(meta, sub, 26)) |fp26| {
                const vrel = readInt(u32, meta, fp26) orelse return false;
                if (vrel > meta.len - fp26) return false;
                const vp = fp26 + vrel;
                const n = readInt(u32, meta, vp) orelse return false;
                if (n > 0 and vp + 4 <= meta.len and n <= (meta.len - (vp + 4)) / 4) {
                    const ep = vp + 4;
                    const erel = readInt(u32, meta, ep) orelse return false;
                    if (erel <= meta.len - ep) {
                        const tp = ep + erel;
                        if (fbFieldPos(meta, tp, 3)) |fp_in| {
                            const irel = readInt(u32, meta, fp_in) orelse return false;
                            if (irel <= meta.len - fp_in) {
                                const ivp = fp_in + irel;
                                const nhalf = readInt(u32, meta, ivp) orelse return false;
                                if ((nhalf & 1) == 0 and ivp + 4 <= meta.len and nhalf <= (meta.len - (ivp + 4)) / 4) {
                                    const pairs = nhalf / 2;
                                    if (pairs <= max_uniform_slots) {
                                        var valid = true;
                                        for (0..pairs) |p| {
                                            const h0 = readInt(u32, meta, ivp + 4 + (p * 2) * 4) orelse return false;
                                            const h1 = readInt(u32, meta, ivp + 4 + (p * 2 + 1) * 4) orelse return false;
                                            if ((h0 & 1) != 0 or h1 != h0 + 1 or (h0 / 2) >= max_uniform_slots) {
                                                valid = false;
                                                break;
                                            }
                                            out.cp_uniforms_buf[p] = @intCast(h0 / 2);
                                        }
                                        if (valid) out.cp_uniform_count = @intCast(pairs);
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if (fbFieldPos(meta, sub, 27)) |fp27| {
                const vrel = readInt(u32, meta, fp27) orelse return false;
                if (vrel > meta.len - fp27) return false;
                const vp = fp27 + vrel;
                const n = readInt(u32, meta, vp) orelse return false;
                if (n > max_parsed_cp_buffers or vp + 4 > meta.len or n > (meta.len - (vp + 4)) / 4) return false;
                for (0..n) |i| {
                    out.cp_buffers_buf[out.cp_buffer_count] = readInt(u32, meta, vp + 4 + i * 4) orelse return false;
                    out.cp_buffer_count += 1;
                }
            }
            return true;
        }

        fn decode(entry: Entry) ?KernelImage {
            var img: KernelImage = .{
                .cputype = cpu_type_applegpu,
                .cpusubtype = entry.cpusubtype,
                .code_bytes = entry.text,
                .main_offset = entry.main_offset,
                .main_code = entry.text[entry.main_offset..],
                .name_len = @intCast(entry.name.len),
            };
            @memcpy(img.name_buf[0..entry.name.len], entry.name);
            if (entry.cp_offset) |cp_rel| {
                const cp_end = if (cp_rel < entry.main_offset) entry.main_offset else entry.text.len;
                const raw = entry.text[cp_rel..cp_end];
                var csz: usize = raw.len;
                var i: usize = 0;
                while (i + 4 <= raw.len) : (i += 2) {
                    if (raw[i] == 0x0e and raw[i + 1] == 0 and raw[i + 2] == 0 and raw[i + 3] == 0) {
                        csz = i + 4;
                        break;
                    }
                }
                img.cp_code = raw[0..csz];
            }
            if (!parseComputeMeta(entry.metadata, entry.compute, &img)) return null;
            return img;
        }

        pub fn findKernel(data: []const u8, wanted_name: ?[]const u8) ReadError!KernelImage {
            var found_any = false;
            var entries: Iterator = .{ .data = data };
            while (entries.next()) |entry| {
                const image = decode(entry) orelse continue;
                found_any = true;
                if (wanted_name == null or std.mem.eql(u8, entry.name, wanted_name.?)) return image;
            }
            return if (found_any) error.KernelNotFound else error.MalformedArchive;
        }

        pub fn listKernels(data: []const u8, out: []KernelImage) ReadError!usize {
            var count: usize = 0;
            var entries: Iterator = .{ .data = data };
            while (entries.next()) |entry| {
                const image = decode(entry) orelse continue;
                if (count >= out.len) return error.BufferTooSmall;
                out[count] = image;
                count += 1;
            }
            if (count == 0) return error.MalformedArchive;
            return count;
        }
    };
}
