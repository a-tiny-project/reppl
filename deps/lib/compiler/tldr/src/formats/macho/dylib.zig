const std = @import("std");
const root = @import("../../root.zig");

const Allocator = std.mem.Allocator;
const Error = root.Error;

const lc_id_dylib: u32 = 0x0d;
const lc_symtab: u32 = 0x02;
const lc_dyld_info: u32 = 0x22;
const lc_dyld_info_only: u32 = 0x80000022;
const lc_dyld_exports_trie: u32 = 0x80000033;
const fat_magic_be: u32 = 0xcafebabe;
const fat_magic_64_be: u32 = 0xcafebabf;
const arm64_cpu_type: u32 = 0x0100000c;

pub const Dylib = struct {
    install_name: []u8,
    symbols: [][]u8,
    reexports: [][]u8 = &.{},

    pub fn deinit(self: *Dylib, allocator: Allocator) void {
        allocator.free(self.install_name);
        for (self.symbols) |sym| allocator.free(sym);
        if (self.symbols.len != 0) allocator.free(self.symbols);
        for (self.reexports) |re| allocator.free(re);
        if (self.reexports.len != 0) allocator.free(self.reexports);
        self.* = undefined;
    }
};

pub fn isTbd(bytes: []const u8) bool {
    const trimmed = trimUtf8Start(bytes);
    if (std.mem.startsWith(u8, trimmed, "--- !tapi-tbd")) return true;
    if (trimmed.len > 0 and trimmed[0] == '{') {
        const probe = trimmed[0..@min(trimmed.len, 1024)];
        if (std.mem.indexOf(u8, probe, "\"tapi_tbd_version\"") != null) return true;
        if (std.mem.indexOf(u8, probe, "\"main_library\"") != null) return true;
    }
    return false;
}

pub fn isDylibOrFat(bytes: []const u8) bool {
    if (bytes.len >= 8) {
        const magic_be = std.mem.readInt(u32, bytes[0..4], .big);
        if (magic_be == fat_magic_be or magic_be == fat_magic_64_be) return true;
    }
    if (bytes.len >= 16) {
        const magic_le = std.mem.readInt(u32, bytes[0..4], .little);
        if (magic_le == std.macho.MH_MAGIC_64) {
            return std.mem.readInt(u32, bytes[12..16], .little) == std.macho.MH_DYLIB;
        }
    }
    return false;
}

pub fn isStubInput(bytes: []const u8) bool {
    return isTbd(bytes) or isDylibOrFat(bytes);
}

pub fn parse(allocator: Allocator, input: root.Input) Error!Dylib {
    if (isTbd(input.bytes)) {
        const trimmed = trimUtf8Start(input.bytes);
        if (trimmed.len > 0 and trimmed[0] == '{') {
            return parseTbdJson(allocator, trimmed, input.name);
        }
        return parseTbdYaml(allocator, trimmed, input.name);
    }
    return parseBinaryDylib(allocator, input.bytes, input.name);
}

fn trimUtf8Start(bytes: []const u8) []const u8 {
    var slice = bytes;
    if (slice.len >= 3 and slice[0] == 0xef and slice[1] == 0xbb and slice[2] == 0xbf) {
        slice = slice[3..];
    }
    return std.mem.trimStart(u8, slice, " \t\r\n");
}

const SymbolBag = struct {
    allocator: Allocator,
    seen: std.StringHashMapUnmanaged(void) = .{},
    list: std.ArrayListUnmanaged([]u8) = .empty,

    fn deinit(self: *SymbolBag) void {
        self.seen.deinit(self.allocator);
        for (self.list.items) |item| self.allocator.free(item);
        self.list.deinit(self.allocator);
    }

    fn addRaw(self: *SymbolBag, name: []const u8) Error!void {
        if (name.len == 0) return;
        if (self.seen.contains(name)) return;
        const owned = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(owned);
        try self.list.append(self.allocator, owned);
        errdefer _ = self.list.pop();
        try self.seen.put(self.allocator, owned, {});
    }

    fn addPrefixed(self: *SymbolBag, prefix: []const u8, raw: []const u8) Error!void {
        if (raw.len == 0) return;
        const stripped = if (raw[0] == '_') raw[1..] else raw;
        if (stripped.len == 0) return;
        const combined = try std.mem.concat(self.allocator, u8, &.{ prefix, stripped });
        errdefer self.allocator.free(combined);
        if (self.seen.contains(combined)) {
            self.allocator.free(combined);
            return;
        }
        try self.list.append(self.allocator, combined);
        errdefer _ = self.list.pop();
        try self.seen.put(self.allocator, combined, {});
    }

    fn addObjcClass(self: *SymbolBag, raw: []const u8) Error!void {
        try self.addPrefixed("_OBJC_CLASS_$_", raw);
        try self.addPrefixed("_OBJC_METACLASS_$_", raw);
    }

    fn toOwnedSlice(self: *SymbolBag) Error![][]u8 {
        self.seen.deinit(self.allocator);
        self.seen = .{};
        return try self.list.toOwnedSlice(self.allocator);
    }
};

fn targetMatchesArm64Macos(target: []const u8) bool {
    if (std.mem.indexOf(u8, target, "arm64") == null) return false;
    if (std.mem.indexOf(u8, target, "maccatalyst") != null) return false;
    if (std.mem.indexOf(u8, target, "ios") != null) return false;
    if (std.mem.indexOf(u8, target, "tvos") != null) return false;
    if (std.mem.indexOf(u8, target, "watchos") != null) return false;
    if (std.mem.indexOf(u8, target, "xros") != null) return false;
    if (std.mem.indexOf(u8, target, "driverkit") != null) return false;
    return true;
}

fn parseTbdJson(allocator: Allocator, bytes: []const u8, fallback_name: []const u8) Error!Dylib {
    var parsed = std.json.parseFromSlice(std.json.Value, allocator, bytes, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.InvalidObject,
    };
    defer parsed.deinit();

    const root_obj = switch (parsed.value) {
        .object => |obj| obj,
        else => return error.InvalidObject,
    };

    var bag: SymbolBag = .{ .allocator = allocator };
    errdefer bag.deinit();
    var reexports: SymbolBag = .{ .allocator = allocator };
    errdefer reexports.deinit();

    var install_name_slice: []const u8 = fallback_name;
    if (root_obj.get("main_library")) |main_lib| {
        if (main_lib == .object) {
            if (extractJsonInstallName(main_lib.object)) |name| {
                install_name_slice = name;
            }
            try collectJsonLibraryExports(&bag, main_lib.object);
            try collectJsonReexports(&reexports, main_lib.object);
        }
    }
    if (root_obj.get("libraries")) |libs| {
        if (libs == .array) {
            for (libs.array.items) |lib_val| {
                if (lib_val == .object) {
                    try collectJsonLibraryExports(&bag, lib_val.object);
                    try collectJsonReexports(&reexports, lib_val.object);
                }
            }
        }
    }

    const install_name = try allocator.dupe(u8, install_name_slice);
    errdefer allocator.free(install_name);
    const symbols = try bag.toOwnedSlice();
    errdefer {
        for (symbols) |s| allocator.free(s);
        if (symbols.len != 0) allocator.free(symbols);
    }
    return .{
        .install_name = install_name,
        .symbols = symbols,
        .reexports = try reexports.toOwnedSlice(),
    };
}

fn collectJsonReexports(reexports: *SymbolBag, lib_obj: std.json.ObjectMap) Error!void {
    const val = lib_obj.get("reexported_libraries") orelse return;
    if (val != .array) return;
    for (val.array.items) |entry| {
        if (entry != .object) continue;
        if (entry.object.get("names")) |names| {
            if (names == .array) {
                for (names.array.items) |n| {
                    if (n == .string) try reexports.addRaw(n.string);
                }
            }
        }
    }
}

fn extractJsonInstallName(lib_obj: std.json.ObjectMap) ?[]const u8 {
    if (lib_obj.get("install_names")) |names_val| {
        if (names_val == .array) {
            for (names_val.array.items) |entry| {
                if (entry == .object) {
                    if (entry.object.get("name")) |n| {
                        if (n == .string and n.string.len != 0) return n.string;
                    }
                }
            }
        }
    }
    return null;
}

fn collectJsonLibraryExports(bag: *SymbolBag, lib_obj: std.json.ObjectMap) Error!void {
    const exported = lib_obj.get("exported_symbols") orelse return;
    if (exported != .array) return;
    for (exported.array.items) |group_val| {
        if (group_val != .object) continue;
        const group = group_val.object;
        if (group.get("targets")) |targets_val| {
            if (targets_val == .array and targets_val.array.items.len != 0) {
                var matched = false;
                for (targets_val.array.items) |t_val| {
                    switch (t_val) {
                        .string => |s| if (targetMatchesArm64Macos(s)) {
                            matched = true;
                            break;
                        },
                        .object => |tobj| {
                            if (tobj.get("target")) |ts| {
                                if (ts == .string and targetMatchesArm64Macos(ts.string)) {
                                    matched = true;
                                    break;
                                }
                            }
                        },
                        else => {},
                    }
                }
                if (!matched) continue;
            }
        }
        if (group.get("text")) |text_val| {
            if (text_val == .object) try collectJsonSectionSymbols(bag, text_val.object);
        }
        if (group.get("data")) |data_val| {
            if (data_val == .object) try collectJsonSectionSymbols(bag, data_val.object);
        }
    }
}

fn collectJsonSectionSymbols(bag: *SymbolBag, sec: std.json.ObjectMap) Error!void {
    for ([_][]const u8{ "global", "weak", "thread_local", "symbols" }) |key| {
        if (sec.get(key)) |val| {
            if (val == .array) {
                for (val.array.items) |item| {
                    if (item == .string) try bag.addRaw(item.string);
                }
            }
        }
    }
    if (sec.get("objc_class")) |val| {
        if (val == .array) {
            for (val.array.items) |item| {
                if (item == .string) try bag.addObjcClass(item.string);
            }
        }
    }
    if (sec.get("objc_eh_type")) |val| {
        if (val == .array) {
            for (val.array.items) |item| {
                if (item == .string) try bag.addPrefixed("_OBJC_EHTYPE_$_", item.string);
            }
        }
    }
    if (sec.get("objc_ivar")) |val| {
        if (val == .array) {
            for (val.array.items) |item| {
                if (item == .string) try bag.addPrefixed("_OBJC_IVAR_$_", item.string);
            }
        }
    }
}

const YamlListKind = enum {
    none,
    targets,
    raw,
    objc_class,
    objc_eh_type,
    objc_ivar,
    reexport_lib,
};

fn parseTbdYaml(allocator: Allocator, bytes: []const u8, fallback_name: []const u8) Error!Dylib {
    var bag: SymbolBag = .{ .allocator = allocator };
    errdefer bag.deinit();
    var reexports: SymbolBag = .{ .allocator = allocator };
    errdefer reexports.deinit();

    var install_name_slice: ?[]const u8 = null;
    var in_exports = false;
    var in_reexported_libs = false;
    var block_matches = true;
    var list_kind: YamlListKind = .none;
    var in_brackets = false;
    var list_indent: usize = 0;

    var lines = std.mem.splitScalar(u8, bytes, '\n');
    while (lines.next()) |raw_line| {
        const line = std.mem.trimEnd(u8, raw_line, "\r");
        const trimmed = std.mem.trim(u8, line, " \t");
        if (trimmed.len == 0 or trimmed[0] == '#') continue;

        if (std.mem.startsWith(u8, trimmed, "---") or std.mem.eql(u8, trimmed, "...")) {
            in_exports = false;
            in_reexported_libs = false;
            block_matches = true;
            list_kind = .none;
            in_brackets = false;
            continue;
        }

        if (in_brackets) {
            try consumeBracketChunk(&bag, &reexports, list_kind, &block_matches, &in_brackets, trimmed);
            if (!in_brackets) list_kind = .none;
            continue;
        }

        const indent = leadingSpaces(line);

        if (indent == 0) {
            list_kind = .none;
            in_exports = false;
            in_reexported_libs = false;
            if (std.mem.startsWith(u8, trimmed, "install-name:")) {
                if (install_name_slice == null) {
                    const val = stripQuotes(std.mem.trim(u8, trimmed["install-name:".len..], " \t"));
                    if (val.len != 0) install_name_slice = val;
                }
            } else if (std.mem.startsWith(u8, trimmed, "exports:") or std.mem.startsWith(u8, trimmed, "reexports:")) {
                in_exports = true;
                block_matches = true;
            } else if (std.mem.startsWith(u8, trimmed, "reexported-libraries:")) {
                in_reexported_libs = true;
                block_matches = true;
            }
            continue;
        }

        if (!in_exports and !in_reexported_libs) continue;

        if (std.mem.startsWith(u8, trimmed, "- ")) {
            const after_dash = std.mem.trim(u8, trimmed[2..], " \t");
            if (std.mem.indexOfScalar(u8, after_dash, ':')) |colon| {
                const key = std.mem.trim(u8, after_dash[0..colon], " \t");
                const val = std.mem.trim(u8, after_dash[colon + 1 ..], " \t");
                block_matches = true;
                list_kind = .none;
                try handleExportKeyValue(&bag, &reexports, in_reexported_libs, key, val, indent, &block_matches, &list_kind, &in_brackets, &list_indent);
                continue;
            }
            if (list_kind != .none and indent >= list_indent) {
                try emitYamlToken(&bag, &reexports, list_kind, &block_matches, stripQuotes(after_dash));
            }
            continue;
        }

        if (std.mem.indexOfScalar(u8, trimmed, ':')) |colon| {
            const key = std.mem.trim(u8, trimmed[0..colon], " \t");
            const val = std.mem.trim(u8, trimmed[colon + 1 ..], " \t");
            list_kind = .none;
            try handleExportKeyValue(&bag, &reexports, in_reexported_libs, key, val, indent, &block_matches, &list_kind, &in_brackets, &list_indent);
            continue;
        }
    }

    const install_name = try allocator.dupe(u8, install_name_slice orelse fallback_name);
    errdefer allocator.free(install_name);
    const symbols = try bag.toOwnedSlice();
    errdefer {
        for (symbols) |s| allocator.free(s);
        if (symbols.len != 0) allocator.free(symbols);
    }
    return .{
        .install_name = install_name,
        .symbols = symbols,
        .reexports = try reexports.toOwnedSlice(),
    };
}

fn handleExportKeyValue(
    bag: *SymbolBag,
    reexports: *SymbolBag,
    in_reexported_libs: bool,
    key: []const u8,
    val: []const u8,
    indent: usize,
    block_matches: *bool,
    list_kind: *YamlListKind,
    in_brackets: *bool,
    list_indent: *usize,
) Error!void {
    const kind: YamlListKind = if (std.mem.eql(u8, key, "archs") or std.mem.eql(u8, key, "targets"))
        .targets
    else if (in_reexported_libs and std.mem.eql(u8, key, "libraries"))
        .reexport_lib
    else if (!in_reexported_libs and (std.mem.eql(u8, key, "symbols") or
        std.mem.eql(u8, key, "weak-symbols") or
        std.mem.eql(u8, key, "weak-def-symbols") or
        std.mem.eql(u8, key, "thread-local-symbols")))
        .raw
    else if (!in_reexported_libs and std.mem.eql(u8, key, "objc-classes"))
        .objc_class
    else if (!in_reexported_libs and std.mem.eql(u8, key, "objc-eh-types"))
        .objc_eh_type
    else if (!in_reexported_libs and std.mem.eql(u8, key, "objc-ivars"))
        .objc_ivar
    else
        .none;

    if (kind == .none) return;
    if (kind == .targets) block_matches.* = false;

    if (val.len == 0) {
        list_kind.* = kind;
        list_indent.* = indent;
        return;
    }

    if (val[0] == '[') {
        in_brackets.* = true;
        list_kind.* = kind;
        try consumeBracketChunk(bag, reexports, kind, block_matches, in_brackets, val[1..]);
        if (!in_brackets.*) list_kind.* = .none;
    } else {
        try emitYamlToken(bag, reexports, kind, block_matches, stripQuotes(val));
    }
}

fn consumeBracketChunk(
    bag: *SymbolBag,
    reexports: *SymbolBag,
    kind: YamlListKind,
    block_matches: *bool,
    in_brackets: *bool,
    chunk: []const u8,
) Error!void {
    var slice = chunk;
    if (std.mem.indexOfScalar(u8, slice, ']')) |close_idx| {
        slice = slice[0..close_idx];
        in_brackets.* = false;
    }
    var i: usize = 0;
    while (i < slice.len) {
        while (i < slice.len and (slice[i] == ' ' or slice[i] == '\t' or slice[i] == ',')) : (i += 1) {}
        if (i >= slice.len) break;
        const start = i;
        if (slice[i] == '\'' or slice[i] == '"') {
            const quote = slice[i];
            i += 1;
            while (i < slice.len and slice[i] != quote) : (i += 1) {}
            if (i < slice.len) i += 1;
            const tok = stripQuotes(slice[start..i]);
            try emitYamlToken(bag, reexports, kind, block_matches, tok);
        } else {
            while (i < slice.len and slice[i] != ',') : (i += 1) {}
            const tok = stripQuotes(std.mem.trim(u8, slice[start..i], " \t"));
            try emitYamlToken(bag, reexports, kind, block_matches, tok);
        }
    }
}

fn emitYamlToken(bag: *SymbolBag, reexports: *SymbolBag, kind: YamlListKind, block_matches: *bool, tok: []const u8) Error!void {
    if (tok.len == 0) return;
    switch (kind) {
        .none => {},
        .targets => {
            if (targetMatchesArm64Macos(tok)) block_matches.* = true;
        },
        .raw => if (block_matches.*) try bag.addRaw(tok),
        .objc_class => if (block_matches.*) try bag.addObjcClass(tok),
        .objc_eh_type => if (block_matches.*) try bag.addPrefixed("_OBJC_EHTYPE_$_", tok),
        .objc_ivar => if (block_matches.*) try bag.addPrefixed("_OBJC_IVAR_$_", tok),
        .reexport_lib => if (block_matches.*) try reexports.addRaw(tok),
    }
}

fn leadingSpaces(line: []const u8) usize {
    var count: usize = 0;
    for (line) |ch| {
        if (ch == ' ') {
            count += 1;
        } else if (ch == '\t') {
            count += 2;
        } else {
            break;
        }
    }
    return count;
}

fn stripQuotes(s: []const u8) []const u8 {
    if (s.len >= 2 and ((s[0] == '\'' and s[s.len - 1] == '\'') or (s[0] == '"' and s[s.len - 1] == '"'))) {
        return s[1 .. s.len - 1];
    }
    return s;
}

fn parseBinaryDylib(allocator: Allocator, raw_bytes: []const u8, fallback_name: []const u8) Error!Dylib {
    const slice = try selectArm64Slice(raw_bytes);
    if (slice.len < 32) return error.InvalidObject;
    if (std.mem.readInt(u32, slice[0..4], .little) != std.macho.MH_MAGIC_64) return error.UnsupportedFormat;
    if (std.mem.readInt(u32, slice[4..8], .little) != arm64_cpu_type) return error.UnsupportedArchitecture;
    if (std.mem.readInt(u32, slice[12..16], .little) != std.macho.MH_DYLIB) return error.UnsupportedFormat;

    const ncmds = std.mem.readInt(u32, slice[16..20], .little);
    const sizeofcmds = std.mem.readInt(u32, slice[20..24], .little);
    if (32 + @as(usize, sizeofcmds) > slice.len) return error.InvalidRange;

    var install_name_slice: []const u8 = fallback_name;
    var export_off: u32 = 0;
    var export_size: u32 = 0;
    var symoff: u32 = 0;
    var nsyms: u32 = 0;
    var stroff: u32 = 0;
    var strsize: u32 = 0;

    var offset: usize = 32;
    const end_cmds = 32 + @as(usize, sizeofcmds);
    var cmd_idx: u32 = 0;
    while (cmd_idx < ncmds) : (cmd_idx += 1) {
        if (offset + 8 > end_cmds) return error.InvalidObject;
        const cmd = std.mem.readInt(u32, slice[offset..][0..4], .little);
        const cmdsize = std.mem.readInt(u32, slice[offset + 4 ..][0..4], .little);
        if (cmdsize < 8 or offset + cmdsize > end_cmds) return error.InvalidObject;
        switch (cmd) {
            lc_id_dylib => {
                if (cmdsize >= 24) {
                    const name_off = std.mem.readInt(u32, slice[offset + 8 ..][0..4], .little);
                    if (name_off < cmdsize) {
                        const raw = slice[offset + name_off .. offset + cmdsize];
                        const nul = std.mem.indexOfScalar(u8, raw, 0) orelse raw.len;
                        if (nul != 0) install_name_slice = raw[0..nul];
                    }
                }
            },
            lc_dyld_exports_trie => {
                if (cmdsize >= 16) {
                    export_off = std.mem.readInt(u32, slice[offset + 8 ..][0..4], .little);
                    export_size = std.mem.readInt(u32, slice[offset + 12 ..][0..4], .little);
                }
            },
            lc_dyld_info, lc_dyld_info_only => {
                if (cmdsize >= 48 and export_size == 0) {
                    export_off = std.mem.readInt(u32, slice[offset + 40 ..][0..4], .little);
                    export_size = std.mem.readInt(u32, slice[offset + 44 ..][0..4], .little);
                }
            },
            lc_symtab => {
                if (cmdsize >= 24) {
                    symoff = std.mem.readInt(u32, slice[offset + 8 ..][0..4], .little);
                    nsyms = std.mem.readInt(u32, slice[offset + 12 ..][0..4], .little);
                    stroff = std.mem.readInt(u32, slice[offset + 16 ..][0..4], .little);
                    strsize = std.mem.readInt(u32, slice[offset + 20 ..][0..4], .little);
                }
            },
            else => {},
        }
        offset += cmdsize;
    }

    var bag: SymbolBag = .{ .allocator = allocator };
    errdefer bag.deinit();

    if (export_size != 0) {
        if (@as(usize, export_off) > slice.len or @as(usize, export_size) > slice.len - export_off) {
            return error.InvalidRange;
        }
        const trie = slice[export_off..][0..export_size];
        var prefix: std.ArrayListUnmanaged(u8) = .empty;
        defer prefix.deinit(allocator);
        try walkExportTrie(allocator, trie, 0, &prefix, &bag, 0);
    } else if (nsyms != 0) {
        const sym_bytes = std.math.mul(usize, nsyms, 16) catch return error.InvalidRange;
        if (@as(usize, symoff) > slice.len or sym_bytes > slice.len - symoff) return error.InvalidRange;
        if (@as(usize, stroff) > slice.len or @as(usize, strsize) > slice.len - stroff) return error.InvalidRange;
        const strtab = slice[stroff..][0..strsize];
        var i: usize = 0;
        while (i < nsyms) : (i += 1) {
            const sym_at = @as(usize, symoff) + i * 16;
            const n_type = slice[sym_at + 4];
            if ((n_type & std.macho.N_STAB) != 0) continue;
            if ((n_type & 0x01) == 0) continue;
            if ((n_type & std.macho.N_TYPE) != std.macho.N_SECT) continue;
            const strx = std.mem.readInt(u32, slice[sym_at..][0..4], .little);
            if (strx == 0 or strx >= strtab.len) continue;
            const end = std.mem.indexOfScalarPos(u8, strtab, strx, 0) orelse continue;
            try bag.addRaw(strtab[strx..end]);
        }
    }

    const install_name = try allocator.dupe(u8, install_name_slice);
    errdefer allocator.free(install_name);
    return .{
        .install_name = install_name,
        .symbols = try bag.toOwnedSlice(),
    };
}

fn selectArm64Slice(bytes: []const u8) Error![]const u8 {
    if (bytes.len < 8) return error.InvalidObject;
    const magic_be = std.mem.readInt(u32, bytes[0..4], .big);
    if (magic_be == fat_magic_be) {
        const count = std.mem.readInt(u32, bytes[4..8], .big);
        var i: usize = 0;
        while (i < count) : (i += 1) {
            const entry = 8 + i * 20;
            if (entry + 20 > bytes.len) return error.InvalidRange;
            const cputype = std.mem.readInt(u32, bytes[entry..][0..4], .big);
            const off = std.mem.readInt(u32, bytes[entry + 8 ..][0..4], .big);
            const sz = std.mem.readInt(u32, bytes[entry + 12 ..][0..4], .big);
            if (cputype == arm64_cpu_type) {
                if (@as(usize, off) > bytes.len or @as(usize, sz) > bytes.len - off) return error.InvalidRange;
                return bytes[off..][0..sz];
            }
        }
        return error.UnsupportedArchitecture;
    }
    if (magic_be == fat_magic_64_be) {
        const count = std.mem.readInt(u32, bytes[4..8], .big);
        var i: usize = 0;
        while (i < count) : (i += 1) {
            const entry = 8 + i * 32;
            if (entry + 32 > bytes.len) return error.InvalidRange;
            const cputype = std.mem.readInt(u32, bytes[entry..][0..4], .big);
            const off = std.math.cast(usize, std.mem.readInt(u64, bytes[entry + 8 ..][0..8], .big)) orelse return error.InvalidRange;
            const sz = std.math.cast(usize, std.mem.readInt(u64, bytes[entry + 16 ..][0..8], .big)) orelse return error.InvalidRange;
            if (cputype == arm64_cpu_type) {
                if (off > bytes.len or sz > bytes.len - off) return error.InvalidRange;
                return bytes[off..][0..sz];
            }
        }
        return error.UnsupportedArchitecture;
    }
    return bytes;
}

fn readUleb(bytes: []const u8, cursor: *usize) Error!u64 {
    var result: u64 = 0;
    var shift: u6 = 0;
    while (true) {
        if (cursor.* >= bytes.len) return error.InvalidObject;
        const byte = bytes[cursor.*];
        cursor.* += 1;
        result |= @as(u64, byte & 0x7f) << shift;
        if ((byte & 0x80) == 0) return result;
        if (shift >= 56) return error.InvalidObject;
        shift += 7;
    }
}

fn walkExportTrie(
    allocator: Allocator,
    trie: []const u8,
    node_offset: usize,
    prefix: *std.ArrayListUnmanaged(u8),
    bag: *SymbolBag,
    depth: usize,
) Error!void {
    if (depth > 128 or node_offset >= trie.len) return error.InvalidObject;
    var cursor = node_offset;
    const terminal_size = std.math.cast(usize, try readUleb(trie, &cursor)) orelse return error.InvalidObject;
    if (terminal_size != 0) {
        if (terminal_size > trie.len - cursor) return error.InvalidRange;
        if (prefix.items.len != 0) try bag.addRaw(prefix.items);
        cursor += terminal_size;
    }
    if (cursor >= trie.len) return;
    const child_count = trie[cursor];
    cursor += 1;
    var child_idx: usize = 0;
    while (child_idx < child_count) : (child_idx += 1) {
        const nul = std.mem.indexOfScalarPos(u8, trie, cursor, 0) orelse return error.InvalidObject;
        const edge = trie[cursor..nul];
        cursor = nul + 1;
        const child_offset = std.math.cast(usize, try readUleb(trie, &cursor)) orelse return error.InvalidObject;
        const saved_len = prefix.items.len;
        try prefix.appendSlice(allocator, edge);
        try walkExportTrie(allocator, trie, child_offset, prefix, bag, depth + 1);
        prefix.shrinkRetainingCapacity(saved_len);
    }
}
