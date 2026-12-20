const std = @import("std");
const build = @import("../root.zig");
const emit = @import("emit.zig");

pub const Input = struct {
    name: []const u8,
    directory: std.Build.LazyPath,
};

pub const SourceTree = struct {
    path: std.Build.LazyPath,
    input: std.Build.LazyPath,

    pub fn init(b: *std.Build, path: std.Build.LazyPath) SourceTree {
        const root = switch (path) {
            .src_path => path,
            .dependency => |dep| dep.dependency.builder.path(dep.sub_path),
            else => @panic("a source tree must belong to a package"),
        };
        const input = manifest(b, root) catch |err| {
            std.debug.panic("cannot track source tree {f} ({t})", .{ root, err });
        };
        return .{ .path = path, .input = input };
    }

    const Entry = struct {
        name: []const u8,
        directory: bool,

        fn lessThan(_: void, a: Entry, b: Entry) bool {
            return std.mem.lessThan(u8, a.name, b.name);
        }
    };

    fn manifest(b: *std.Build, root: std.Build.LazyPath) !std.Build.LazyPath {
        const io = b.graph.io;
        const arena = b.graph.arena;
        const source = root.src_path;
        const name = if (source.sub_path.len == 0) "." else source.sub_path;
        b.dependOnDirectoryContents(root);
        var dir = try source.owner.root.openDir(io, name, .{ .iterate = true });
        defer dir.close(io);
        var walker = try dir.walk(arena);
        defer walker.deinit();
        var entries: std.ArrayList(Entry) = .empty;
        while (try walker.next(io)) |entry| {
            switch (entry.kind) {
                .file, .directory => try entries.append(arena, .{
                    .name = try arena.dupe(u8, entry.path),
                    .directory = entry.kind == .directory,
                }),
                else => std.debug.panic("unsupported {t} in {f}", .{ entry.kind, root.path(b, entry.path) }),
            }
        }
        std.mem.sort(Entry, entries.items, {}, Entry.lessThan);
        const inputs = b.addOptions();
        inputs.step.name = b.fmt("track files in {s}", .{name});
        for (entries.items) |entry| {
            const path = root.path(b, entry.name);
            if (entry.directory) {
                b.dependOnDirectoryContents(path);
                inputs.addOptionPathDirectory(entry.name, path);
            } else {
                inputs.addOptionPath(entry.name, path);
            }
        }
        return inputs.getOutput();
    }
};

pub fn addOptions(b: *std.Build, inputs: []const Input) std.Build.LazyPath {
    std.debug.assert(inputs.len > 0);
    std.debug.assert(inputs.len <= emit.maximum_inputs);
    const source = b.addWriteFiles().add("directory-options.zig", @embedFile("emit.zig"));
    const options = build.ModuleOptions.host(b, .debug, "");
    const executable = b.addExecutable(.{
        .name = "tiny-directory-options",
        .root_module = b.createModule(options.createOptionsWithRoot(source, &.{})),
        .use_llvm = build.hostToolBackend(b),
    });
    const run = b.addRunArtifact(executable);
    const output = run.addOutputFileArg2("directories.zig", .{ .make_absolute = true });
    for (inputs) |input| {
        std.debug.assert(input.name.len > 0);
        std.debug.assert(input.name.len <= emit.maximum_name_bytes);
        run.addArg(input.name);
        run.addDirectoryArg2(input.directory, .{ .make_absolute = true });
    }
    return output;
}
