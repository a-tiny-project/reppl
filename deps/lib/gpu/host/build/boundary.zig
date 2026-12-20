const std = @import("std");

pub fn requireCompilerFreeBoundary(b: *std.Build, runtime: *std.Build.Module) void {
    const host_dir = canonicalPath(b, b.root.toString(b.graph.arena) catch @panic("OOM"));
    const repo_root = std.fs.path.resolve(b.graph.arena, &.{ host_dir, "../../.." }) catch @panic("OOM");
    const compiler_root = std.fs.path.resolve(b.graph.arena, &.{ repo_root, "lib/compiler" }) catch @panic("OOM");
    var visited: std.AutoHashMapUnmanaged(*std.Build.Module, void) = .empty;
    visit(b, &visited, compiler_root, runtime, "gpu_host");
}

fn visit(
    b: *std.Build,
    visited: *std.AutoHashMapUnmanaged(*std.Build.Module, void),
    compiler_root: []const u8,
    module: *std.Build.Module,
    path: []const u8,
) void {
    const entry = visited.getOrPut(b.graph.arena, module) catch @panic("OOM");
    if (entry.found_existing) return;
    const package = packageDirectory(b, module);
    if (isForbidden(package, compiler_root)) {
        std.debug.panic("gpu_host reaches compiler module {s} from {s}", .{ path, package });
    }
    if (sourcePath(b, module)) |source| {
        if (isForbidden(source, compiler_root)) {
            std.debug.panic("gpu_host reaches compiler module {s} from {s}", .{ path, source });
        }
    }
    for (module.import_table.keys(), module.import_table.values()) |name, imported| {
        visit(b, visited, compiler_root, imported, b.fmt("{s}.{s}", .{ path, name }));
    }
}

fn isForbidden(candidate: []const u8, compiler_root: []const u8) bool {
    if (isWithin(candidate, compiler_root)) return true;
    return containsTree(candidate, "lib/compiler");
}

fn sourcePath(b: *std.Build, module: *std.Build.Module) ?[]const u8 {
    const root_file = module.root_source_file orelse return null;
    return switch (root_file) {
        .src_path => |src| blk: {
            const owner_dir = canonicalPath(b, src.owner.root.toString(b.graph.arena) catch @panic("OOM"));
            break :blk std.fs.path.resolve(b.graph.arena, &.{ owner_dir, src.sub_path }) catch @panic("OOM");
        },
        else => null,
    };
}

fn isWithin(package: []const u8, root: []const u8) bool {
    if (std.mem.eql(u8, package, root)) return true;
    return std.mem.startsWith(u8, package, root) and
        package.len > root.len and
        package[root.len] == std.fs.path.sep;
}

fn containsTree(candidate: []const u8, subtree: []const u8) bool {
    var start: usize = 0;
    while (std.mem.indexOfPos(u8, candidate, start, subtree)) |index| {
        const before_ok = index == 0 or candidate[index - 1] == std.fs.path.sep;
        const end = index + subtree.len;
        const after_ok = end == candidate.len or candidate[end] == std.fs.path.sep;
        if (before_ok and after_ok) return true;
        start = index + 1;
    }
    return false;
}

fn packageDirectory(b: *std.Build, module: *std.Build.Module) []const u8 {
    const directory = module.owner.root.toString(b.graph.arena) catch @panic("OOM");
    return canonicalPath(b, directory);
}

fn canonicalPath(b: *std.Build, directory: []const u8) []const u8 {
    const target = if (directory.len == 0) "." else directory;
    return std.Io.Dir.cwd().realPathFileAlloc(b.graph.io, target, b.graph.arena) catch
        (std.fs.path.resolve(b.graph.arena, &.{target}) catch @panic("OOM"));
}
