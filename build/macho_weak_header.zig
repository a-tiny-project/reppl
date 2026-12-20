const std = @import("std");

const mh_magic_64: u32 = 0xfeedfacf;
const lc_symtab: u32 = 0x2;
const n_type_mask: u8 = 0x0e;
const n_sect: u8 = 0x0e;
const n_ext: u8 = 0x01;
const n_weak_def: u16 = 0x0080;

fn patchMachoObject(data: []u8) void {
    if (data.len < 32) return;
    if (std.mem.readInt(u32, data[0..4], .little) != mh_magic_64) return;
    const ncmds = std.mem.readInt(u32, data[16..20], .little);
    var off: usize = 32;
    var cmd_idx: u32 = 0;
    while (cmd_idx < ncmds and off + 8 <= data.len) : (cmd_idx += 1) {
        const cmd = std.mem.readInt(u32, data[off..][0..4], .little);
        const cmdsize = std.mem.readInt(u32, data[off + 4 ..][0..4], .little);
        if (cmdsize < 8 or off + cmdsize > data.len) break;
        if (cmd == lc_symtab and cmdsize >= 24) {
            const symoff = std.mem.readInt(u32, data[off + 8 ..][0..4], .little);
            const nsyms = std.mem.readInt(u32, data[off + 12 ..][0..4], .little);
            const stroff = std.mem.readInt(u32, data[off + 16 ..][0..4], .little);
            const strsize = std.mem.readInt(u32, data[off + 20 ..][0..4], .little);
            if (@as(u64, symoff) + @as(u64, nsyms) * 16 <= data.len and
                @as(u64, stroff) + @as(u64, strsize) <= data.len)
            {
                const strtab = data[stroff..][0..strsize];
                var sym_idx: u32 = 0;
                while (sym_idx < nsyms) : (sym_idx += 1) {
                    const entry_off = @as(usize, symoff) + @as(usize, sym_idx) * 16;
                    const n_strx = std.mem.readInt(u32, data[entry_off..][0..4], .little);
                    const n_type = data[entry_off + 4];
                    if ((n_type & n_type_mask) != n_sect or (n_type & n_ext) == 0) continue;
                    if (n_strx >= strtab.len) continue;
                    const tail = strtab[n_strx..];
                    const end = std.mem.indexOfScalar(u8, tail, 0) orelse tail.len;
                    if (std.mem.eql(u8, tail[0..end], "__mh_execute_header")) {
                        const n_desc = std.mem.readInt(u16, data[entry_off + 6 ..][0..2], .little);
                        std.mem.writeInt(u16, data[entry_off + 6 ..][0..2], n_desc | n_weak_def, .little);
                    }
                }
            }
        }
        off += cmdsize;
    }
}

fn patchArchive(bytes: []u8) !void {
    if (bytes.len < 8 or !std.mem.eql(u8, bytes[0..8], "!<arch>\n")) return error.InvalidArchive;
    var pos: usize = 8;
    while (pos + 60 <= bytes.len) {
        const hdr = bytes[pos..][0..60];
        if (hdr[58] != '`' or hdr[59] != '\n') return error.InvalidArchive;
        const size_field = std.mem.trim(u8, hdr[48..58], " ");
        const member_size = try std.fmt.parseInt(usize, size_field, 10);
        const body_start = pos + 60;
        if (body_start + member_size > bytes.len) return error.InvalidArchive;
        var payload = bytes[body_start..][0..member_size];
        const name_field = std.mem.trimEnd(u8, hdr[0..16], " ");
        if (std.mem.startsWith(u8, name_field, "#1/")) {
            const ext_len = try std.fmt.parseInt(usize, name_field[3..], 10);
            if (ext_len <= payload.len) payload = payload[ext_len..];
        }
        patchMachoObject(payload);
        pos = body_start + member_size + (member_size & 1);
    }
}

pub fn main(init: std.process.Init) !void {
    const allocator = init.arena.allocator();
    const args = try init.minimal.args.toSlice(allocator);
    if (args.len != 3) return error.ExpectedInputAndOutputPaths;
    const bytes = try std.Io.Dir.cwd().readFileAlloc(init.io, args[1], allocator, .limited(512 * 1024 * 1024));
    try patchArchive(bytes);
    try std.Io.Dir.cwd().writeFile(init.io, .{ .sub_path = args[2], .data = bytes });
}
