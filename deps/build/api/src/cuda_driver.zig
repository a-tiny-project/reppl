const std = @import("std");

pub fn directory(b: *std.Build, path: ?[]const u8) ?std.Build.LazyPath {
    const supplied = path orelse return null;
    return isolate(b, supplied) catch |err|
        std.debug.panic("cuda-host-library-path: {s}: {s}", .{ supplied, @errorName(err) });
}

fn isolate(b: *std.Build, path: []const u8) !std.Build.LazyPath {
    const io = b.graph.io;
    const arena = b.allocator;
    var source = try std.Io.Dir.cwd().openDir(io, path, .{ .iterate = true });
    defer source.close(io);
    const absolute = try source.realPathFileAlloc(io, ".", arena);
    var names: std.ArrayList([]const u8) = .empty;
    var found_driver = false;
    var iterator = source.iterate();
    while (try iterator.next(io)) |entry| {
        if (!driverLibrary(entry.name)) continue;
        const stat = try source.statFile(io, entry.name, .{});
        if (stat.kind != .file) continue;
        if (std.mem.eql(u8, entry.name, "libcuda.so") or
            std.mem.eql(u8, entry.name, "libcuda.so.1")) found_driver = true;
        try names.append(arena, try arena.dupe(u8, entry.name));
    }
    if (!found_driver) return error.CudaDriverLibraryNotFound;
    std.mem.sort([]const u8, names.items, {}, lessThan);
    const script = "destination=$1; shift; mkdir -p \"$destination\"; " ++
        "for library do ln -s \"$library\" \"$destination/${library##*/}\"; done";
    const links = b.addSystemCommand(&.{ "sh", "-eu", "-c", script, "cuda-driver-libraries" });
    const output = links.addOutputDirectoryArg("cuda-driver-libraries");
    for (names.items) |name| links.addArg(try std.fs.path.join(arena, &.{ absolute, name }));
    return output;
}

fn driverLibrary(name: []const u8) bool {
    return std.mem.eql(u8, name, "libcuda.so") or
        std.mem.startsWith(u8, name, "libcuda.so.") or
        (std.mem.startsWith(u8, name, "libnvidia-") and
            (std.mem.endsWith(u8, name, ".so") or std.mem.indexOf(u8, name, ".so.") != null));
}

fn lessThan(_: void, a: []const u8, b: []const u8) bool {
    return std.mem.lessThan(u8, a, b);
}
