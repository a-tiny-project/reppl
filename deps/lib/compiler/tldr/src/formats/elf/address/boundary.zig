const std = @import("std");

pub const Boundary = struct {
    extent: Extent,
    section_name: []const u8 = "",
    stop: bool,

    pub const Extent = enum {
        set,
        family,
        output,
        memory,
        code,
        contents,
        zero,
        thread,
    };

    pub fn optional(self: Boundary) bool {
        return self.extent != .set;
    }

    pub const Context = struct {
        pub fn hash(_: Context, boundary: Boundary) u64 {
            var value = hashU64(0xd297a1b0a6e8d5f3, @intFromBool(boundary.stop));
            value = hashU64(value, @backingInt(boundary.extent));
            return std.hash.Wyhash.hash(value, boundary.section_name);
        }

        pub fn eql(_: Context, left: Boundary, right: Boundary) bool {
            return left.stop == right.stop and
                left.extent == right.extent and
                std.mem.eql(u8, left.section_name, right.section_name);
        }
    };
};

const named = std.StaticStringMap(Boundary).initComptime(.{
    .{ "__ehdr_start", Boundary{ .extent = .memory, .stop = false } },
    .{ "__executable_start", Boundary{ .extent = .memory, .stop = false } },
    .{ "end", Boundary{ .extent = .memory, .stop = true } },
    .{ "_end", Boundary{ .extent = .memory, .stop = true } },
    .{ "etext", Boundary{ .extent = .code, .stop = true } },
    .{ "_etext", Boundary{ .extent = .code, .stop = true } },
    .{ "__etext", Boundary{ .extent = .code, .stop = true } },
    .{ "edata", Boundary{ .extent = .contents, .stop = true } },
    .{ "_edata", Boundary{ .extent = .contents, .stop = true } },
    .{ "__bss_start", Boundary{ .extent = .zero, .stop = false } },
    .{ "_TLS_MODULE_BASE_", Boundary{ .extent = .thread, .stop = true } },
    .{ "_DYNAMIC", Boundary{ .extent = .output, .section_name = ".dynamic", .stop = false } },
    .{ "_GLOBAL_OFFSET_TABLE_", Boundary{ .extent = .output, .section_name = ".got.plt", .stop = false } },
    .{ "__rela_iplt_start", Boundary{ .extent = .output, .section_name = ".rela.iplt", .stop = false } },
    .{ "__rela_iplt_end", Boundary{ .extent = .output, .section_name = ".rela.iplt", .stop = true } },
    .{ "__preinit_array_start", Boundary{ .extent = .family, .section_name = ".preinit_array", .stop = false } },
    .{ "__preinit_array_end", Boundary{ .extent = .family, .section_name = ".preinit_array", .stop = true } },
    .{ "__init_array_start", Boundary{ .extent = .family, .section_name = ".init_array", .stop = false } },
    .{ "__init_array_end", Boundary{ .extent = .family, .section_name = ".init_array", .stop = true } },
    .{ "__fini_array_start", Boundary{ .extent = .family, .section_name = ".fini_array", .stop = false } },
    .{ "__fini_array_end", Boundary{ .extent = .family, .section_name = ".fini_array", .stop = true } },
});

pub fn forSymbol(symbol_name: []const u8) ?Boundary {
    if (named.get(symbol_name)) |boundary| return boundary;

    const start_prefix = "__start_";
    const stop_prefix = "__stop_";
    if (std.mem.startsWith(u8, symbol_name, start_prefix)) {
        const section_name = symbol_name[start_prefix.len..];
        if (isCIdentifier(section_name)) return .{ .extent = .set, .section_name = section_name, .stop = false };
    }
    if (std.mem.startsWith(u8, symbol_name, stop_prefix)) {
        const section_name = symbol_name[stop_prefix.len..];
        if (isCIdentifier(section_name)) return .{ .extent = .set, .section_name = section_name, .stop = true };
    }
    return null;
}

pub fn sectionNameMatches(boundary: Boundary, section_name: []const u8) bool {
    return switch (boundary.extent) {
        .set => std.mem.eql(u8, section_name, boundary.section_name),
        .family => std.mem.eql(u8, section_name, boundary.section_name) or
            (section_name.len > boundary.section_name.len and
                std.mem.startsWith(u8, section_name, boundary.section_name) and
                section_name[boundary.section_name.len] == '.'),
        .output, .memory, .code, .contents, .zero, .thread => false,
    };
}

pub fn isCIdentifier(name: []const u8) bool {
    if (name.len == 0) return false;
    if (!isCIdentifierStart(name[0])) return false;
    for (name[1..]) |byte| {
        if (!isCIdentifierContinue(byte)) return false;
    }
    return true;
}

fn isCIdentifierStart(byte: u8) bool {
    return byte == '_' or (byte >= 'a' and byte <= 'z') or (byte >= 'A' and byte <= 'Z');
}

fn isCIdentifierContinue(byte: u8) bool {
    return isCIdentifierStart(byte) or (byte >= '0' and byte <= '9');
}

fn hashU64(seed: u64, value: u64) u64 {
    var bytes: [8]u8 = undefined;
    std.mem.writeInt(u64, &bytes, value, .little);
    return std.hash.Wyhash.hash(seed, &bytes);
}
