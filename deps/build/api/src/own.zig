const std = @import("std");

pub const Package = struct {};

pub const source_bytes_max = 128 * 1024;

pub fn bytes(b: *std.Build, comptime sub_path: []const u8) []const u8 {
    comptime std.debug.assert(std.mem.startsWith(u8, sub_path, "src/"));
    if (comptime !@hasDecl(@import("root"), "dependencies")) return @embedFile(sub_path["src/".len..]);
    const file, const input = if (comptime dependency()) |hash| located: {
        const file = b.pathJoin(&.{ std.Build.package_map.get(hash).?.build_root, sub_path });
        break :located .{ file, b.graph.cwdRelativePath(file) };
    } else located: {
        std.debug.assert(b.isRoot());
        const file = b.root.joinString(b.graph.arena, sub_path) catch @panic("OOM");
        break :located .{ file, b.path(sub_path) };
    };
    b.dependOnFileContents(input);
    return std.Io.Dir.cwd().readFileAlloc(b.graph.io, file, b.graph.arena, .limited(source_bytes_max)) catch |err|
        std.debug.panic("build_api tool source {s}: {t}", .{ file, err });
}

pub fn mirror(
    b: *std.Build,
    files: *std.Build.Step.WriteFile,
    comptime sub_path: []const u8,
) std.Build.LazyPath {
    return files.add(sub_path["src/".len..], bytes(b, sub_path));
}

fn dependency() ?[]const u8 {
    const packages = @import("root").dependencies.packages;
    for (@typeInfo(packages).@"struct".decl_names) |hash| {
        const candidate = @field(packages, hash);
        if (!@hasDecl(candidate, "build_zig")) continue;
        if (!@hasDecl(candidate.build_zig, "BuildApiPackage")) continue;
        if (candidate.build_zig.BuildApiPackage == Package) return hash;
    }
    return null;
}
