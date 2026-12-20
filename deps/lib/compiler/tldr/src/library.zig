const std = @import("std");
const archive = @import("archive.zig");

const Allocator = std.mem.Allocator;
const max_linker_script_bytes = 64 * 1024;

pub fn resolvePath(
    allocator: Allocator,
    io: std.Io,
    search_paths: []const []const u8,
    library: []const u8,
    static_library_search: bool,
) ![]const u8 {
    if (search_paths.len == 0) return error.LibraryNotFound;
    for (search_paths) |dir| {
        if (std.mem.startsWith(u8, library, ":")) {
            const path = try std.fs.path.join(allocator, &.{ dir, library[1..] });
            if (fileExists(io, path)) return path;
            continue;
        }
        if (!static_library_search) {
            const shared_path = try std.fmt.allocPrint(allocator, "{s}/lib{s}.so", .{ dir, library });
            if (fileExists(io, shared_path)) return shared_path;
            const dylib_path = try std.fmt.allocPrint(allocator, "{s}/lib{s}.dylib", .{ dir, library });
            if (fileExists(io, dylib_path)) return dylib_path;
            const tbd_path = try std.fmt.allocPrint(allocator, "{s}/lib{s}.tbd", .{ dir, library });
            if (fileExists(io, tbd_path)) return tbd_path;
        }
        const archive_path = try std.fmt.allocPrint(allocator, "{s}/lib{s}.a", .{ dir, library });
        if (fileExists(io, archive_path)) return archive_path;
    }
    return error.LibraryNotFound;
}

pub fn resolveFrameworkPath(
    allocator: Allocator,
    io: std.Io,
    search_paths: []const []const u8,
    framework: []const u8,
) ![]const u8 {
    for (search_paths) |dir| {
        const candidates = [_][]const u8{
            try std.fmt.allocPrint(allocator, "{s}/{s}.framework/{s}.tbd", .{ dir, framework, framework }),
            try std.fmt.allocPrint(allocator, "{s}/{s}.framework/{s}", .{ dir, framework, framework }),
            try std.fmt.allocPrint(allocator, "{s}/{s}.framework/Versions/A/{s}.tbd", .{ dir, framework, framework }),
            try std.fmt.allocPrint(allocator, "{s}/{s}.framework/Versions/A/{s}", .{ dir, framework, framework }),
        };
        for (candidates) |path| {
            if (fileExists(io, path)) return path;
        }
    }
    return error.LibraryNotFound;
}

pub fn resolveInputPaths(
    allocator: Allocator,
    io: std.Io,
    search_paths: []const []const u8,
    library: []const u8,
    static_library_search: bool,
) anyerror![]const []const u8 {
    const path = try resolvePath(allocator, io, search_paths, library, static_library_search);
    if (pathLooksLikeBinaryInput(io, path)) return try allocator.dupe([]const u8, &.{path});
    if (try linkerScriptGroupPaths(allocator, io, path, search_paths, static_library_search)) |group_paths| {
        if (group_paths.len == 0) return error.InvalidArguments;
        return group_paths;
    }
    return error.InvalidArguments;
}

pub fn appendResolvedInputPaths(
    allocator: Allocator,
    io: std.Io,
    input_paths: *std.ArrayListUnmanaged([]const u8),
    search_paths: []const []const u8,
    library: []const u8,
    static_library_search: bool,
) !void {
    const paths = try resolveInputPaths(allocator, io, search_paths, library, static_library_search);
    try input_paths.appendSlice(allocator, paths);
}

pub fn pathLooksLikeBinaryInput(io: std.Io, path: []const u8) bool {
    var header: [16]u8 = undefined;
    const len = readFileHeader(io, path, &header) orelse return false;
    if (archive.isArchive(header[0..len])) return true;
    if (len >= std.elf.MAGIC.len and std.mem.eql(u8, header[0..std.elf.MAGIC.len], std.elf.MAGIC)) return true;
    if (len >= 4) {
        const magic = std.mem.readInt(u32, header[0..4], .little);
        if (magic == std.macho.MH_MAGIC_64 or magic == std.macho.FAT_MAGIC or magic == std.macho.FAT_CIGAM or magic == std.macho.FAT_MAGIC_64 or magic == std.macho.FAT_CIGAM_64) {
            return true;
        }
    }
    if (std.mem.endsWith(u8, path, ".tbd")) return true;
    return false;
}

pub fn linkerScriptGroupPaths(
    allocator: Allocator,
    io: std.Io,
    path: []const u8,
    search_paths: []const []const u8,
    static_library_search: bool,
) anyerror!?[]const []const u8 {
    const bytes = try readSmallPathAlloc(allocator, io, path);
    return try parseLinkerScriptGroupPaths(allocator, io, path, bytes, search_paths, static_library_search);
}

fn fileExists(io: std.Io, path: []const u8) bool {
    var file = if (std.fs.path.isAbsolute(path))
        std.Io.Dir.openFileAbsolute(io, path, .{}) catch return false
    else
        std.Io.Dir.cwd().openFile(io, path, .{}) catch return false;
    file.close(io);
    return true;
}

fn readFileHeader(io: std.Io, path: []const u8, header: []u8) ?usize {
    var file = if (std.fs.path.isAbsolute(path))
        std.Io.Dir.openFileAbsolute(io, path, .{}) catch return null
    else
        std.Io.Dir.cwd().openFile(io, path, .{}) catch return null;
    defer file.close(io);
    return file.readPositionalAll(io, header, 0) catch null;
}

fn readSmallPathAlloc(allocator: Allocator, io: std.Io, path: []const u8) ![]const u8 {
    if (!std.fs.path.isAbsolute(path)) {
        return try std.Io.Dir.cwd().readFileAlloc(io, path, allocator, .limited(max_linker_script_bytes));
    }
    const parent = std.fs.path.dirname(path) orelse "/";
    const name = std.fs.path.basename(path);
    var dir = try std.Io.Dir.openDirAbsolute(io, parent, .{});
    defer dir.close(io);
    return try dir.readFileAlloc(io, name, allocator, .limited(max_linker_script_bytes));
}

fn parseLinkerScriptGroupPaths(
    allocator: Allocator,
    io: std.Io,
    script_path: []const u8,
    bytes: []const u8,
    search_paths: []const []const u8,
    static_library_search: bool,
) anyerror!?[]const []const u8 {
    var index: usize = 0;
    while (nextLinkerScriptToken(bytes, &index)) |token| {
        if (!linkerScriptGroupCommand(token)) continue;
        const open = nextLinkerScriptToken(bytes, &index) orelse return error.InvalidArguments;
        if (!std.mem.eql(u8, open, "(")) return error.InvalidArguments;
        var depth: usize = 1;
        var paths: std.ArrayListUnmanaged([]const u8) = .empty;
        while (nextLinkerScriptToken(bytes, &index)) |group_token| {
            if (std.mem.eql(u8, group_token, "(")) {
                depth += 1;
                continue;
            }
            if (std.mem.eql(u8, group_token, ")")) {
                depth -= 1;
                if (depth == 0) return try paths.toOwnedSlice(allocator);
                continue;
            }
            if (linkerScriptNestingCommand(group_token)) continue;
            try appendLinkerScriptGroupTokenPaths(allocator, io, &paths, script_path, group_token, search_paths, static_library_search);
        }
        return error.InvalidArguments;
    }
    return null;
}

fn nextLinkerScriptToken(bytes: []const u8, index: *usize) ?[]const u8 {
    while (index.* < bytes.len) {
        const byte = bytes[index.*];
        if (std.ascii.isWhitespace(byte)) {
            index.* += 1;
            continue;
        }
        if (byte == '/' and index.* + 1 < bytes.len and bytes[index.* + 1] == '*') {
            index.* += 2;
            while (index.* + 1 < bytes.len and !(bytes[index.*] == '*' and bytes[index.* + 1] == '/')) index.* += 1;
            if (index.* + 1 >= bytes.len) return null;
            index.* += 2;
            continue;
        }
        break;
    }
    if (index.* >= bytes.len) return null;
    const start = index.*;
    const byte = bytes[index.*];
    if (byte == '(' or byte == ')') {
        index.* += 1;
        return bytes[start..index.*];
    }
    if (byte == '\'' or byte == '"') {
        index.* += 1;
        const token_start = index.*;
        while (index.* < bytes.len and bytes[index.*] != byte) index.* += 1;
        const token = bytes[token_start..index.*];
        if (index.* < bytes.len) index.* += 1;
        return token;
    }
    while (index.* < bytes.len and !std.ascii.isWhitespace(bytes[index.*]) and bytes[index.*] != '(' and bytes[index.*] != ')') index.* += 1;
    return bytes[start..index.*];
}

fn linkerScriptGroupCommand(token: []const u8) bool {
    return std.mem.eql(u8, token, "GROUP") or std.mem.eql(u8, token, "INPUT");
}

fn linkerScriptNestingCommand(token: []const u8) bool {
    return std.mem.eql(u8, token, "AS_NEEDED");
}

fn appendLinkerScriptGroupTokenPaths(
    allocator: Allocator,
    io: std.Io,
    paths: *std.ArrayListUnmanaged([]const u8),
    script_path: []const u8,
    token: []const u8,
    search_paths: []const []const u8,
    static_library_search: bool,
) anyerror!void {
    if (token.len == 0) return error.InvalidArguments;
    if (std.mem.startsWith(u8, token, "-l") and token.len > 2) {
        const resolved = try resolveInputPaths(allocator, io, search_paths, token[2..], static_library_search);
        try paths.appendSlice(allocator, resolved);
        return;
    }
    if (std.mem.startsWith(u8, token, "-")) return error.InvalidArguments;
    try paths.append(allocator, try resolveLinkerScriptGroupPath(allocator, io, script_path, token, search_paths));
}

fn resolveLinkerScriptGroupPath(
    allocator: Allocator,
    io: std.Io,
    script_path: []const u8,
    token: []const u8,
    search_paths: []const []const u8,
) ![]const u8 {
    if (std.fs.path.isAbsolute(token)) return try allocator.dupe(u8, token);
    const parent = std.fs.path.dirname(script_path);
    if (parent) |dir| {
        const relative_to_script = try std.fs.path.join(allocator, &.{ dir, token });
        if (fileExists(io, relative_to_script)) return relative_to_script;
    }
    for (search_paths) |dir| {
        const relative_to_search = try std.fs.path.join(allocator, &.{ dir, token });
        if (fileExists(io, relative_to_search)) return relative_to_search;
    }
    if (parent) |dir| return try std.fs.path.join(allocator, &.{ dir, token });
    return try allocator.dupe(u8, token);
}
