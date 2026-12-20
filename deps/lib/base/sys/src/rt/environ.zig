const std = @import("std");
const builtin = @import("builtin");

const Allocator = std.mem.Allocator;

pub const PosixEntry = struct {
    index: usize,
    value: [:0]const u8,
};

const Hosted = struct {
    var entries: ?[]const [*:0]const u8 = null;

    fn load() []const [*:0]const u8 {
        if (entries) |found| return found;
        entries = read() catch &.{};
        return entries.?;
    }

    fn read() Allocator.Error![]const [*:0]const u8 {
        const wasi = std.os.wasi;
        var count: usize = 0;
        var size: usize = 0;
        if (wasi.environ_sizes_get(&count, &size) != .SUCCESS or count == 0) return &.{};
        const pointers = try std.heap.page_allocator.alloc([*:0]u8, count);
        const bytes = try std.heap.page_allocator.alloc(u8, size);
        if (wasi.environ_get(pointers.ptr, bytes.ptr) != .SUCCESS) return &.{};
        return pointers;
    }
};

pub fn processEnviron() std.process.Environ {
    const threaded = std.Options.debug_threaded_io orelse return .empty;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    return threaded.environ.process_environ;
}

pub fn get(name: []const u8) ?[:0]const u8 {
    if (!validPosixName(name)) return null;
    if (comptime builtin.os.tag == .wasi) return lookupPosixEntries(Hosted.load(), name);
    if (comptime !@hasDecl(std.process.Environ.Block, "view")) return null;
    const threaded = std.Options.debug_threaded_io orelse return null;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    return lookupPosixEntries(threaded.environ.process_environ.block.view().slice, name);
}

pub fn lookupPosixEntries(entries: []const [*:0]const u8, name: []const u8) ?[:0]const u8 {
    return if (findPosixEntry(entries, name)) |match| match.value else null;
}

pub fn findPosixEntry(entries: []const [*:0]const u8, name: []const u8) ?PosixEntry {
    for (entries, 0..) |entry, index| {
        var separator_index: usize = 0;
        while (entry[separator_index] != 0 and entry[separator_index] != '=') : (separator_index += 1) {}
        if (entry[separator_index] != '=') continue;
        if (!std.mem.eql(u8, name, entry[0..separator_index])) continue;

        const value_start = separator_index + 1;
        var value_end = value_start;
        while (entry[value_end] != 0) : (value_end += 1) {}
        return .{ .index = index, .value = entry[value_start..value_end :0] };
    }
    return null;
}

pub fn validPosixName(name: []const u8) bool {
    return name.len > 0 and std.mem.indexOfAny(u8, name, "\x00=") == null;
}
