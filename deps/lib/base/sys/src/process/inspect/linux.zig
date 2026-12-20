const std = @import("std");
const types = @import("types.zig");
const time = @import("../../time/time.zig");

const io = std.Options.debug_io;
const linux = std.os.linux;
const stat_bytes_max: usize = 4096;
const statm_bytes_max: usize = 128;
const task_visits_max: usize = 64;
const child_text_bytes_max: usize = 12 * 1024;
const status_bytes_max: usize = 8 * 1024;
const namespace_bytes_max: usize = 64;

const Stat = struct {
    parent_pid: types.ProcessId,
    state: u8,
    threads: u32,
    start_ticks: u64,

    fn running(self: Stat) bool {
        std.debug.assert(self.threads > 0);
        return switch (self.state) {
            'X' => false,
            'Z' => self.threads > 1,
            else => true,
        };
    }

    fn released(self: Stat) bool {
        return self.threads == 0;
    }

    fn liveness(self: Stat) error{ProcessNotFound}!bool {
        if (self.released()) return error.ProcessNotFound;
        return self.running();
    }

    fn leaderExited(self: Stat) bool {
        return self.state == 'Z' and self.threads > 1;
    }
};

pub fn list(storage: []types.ProcessId) types.Error![]types.ProcessId {
    var directory = std.Io.Dir.openDirAbsolute(io, "/proc", .{ .iterate = true }) catch
        return error.QueryFailed;
    defer directory.close(io);
    var iterator = directory.iterate();
    var count: usize = 0;
    while (iterator.next(io) catch return error.QueryFailed) |entry| {
        const pid = std.fmt.parseUnsigned(types.ProcessId, entry.name, 10) catch continue;
        if (pid <= 0) continue;
        if (count == storage.len) return error.BufferTooSmall;
        storage[count] = pid;
        count += 1;
    }
    std.mem.sort(types.ProcessId, storage[0..count], {}, std.sort.asc(types.ProcessId));
    return storage[0..count];
}

pub fn children(
    pid: types.ProcessId,
    storage: []types.ProcessId,
) types.Error![]types.ProcessId {
    if (pid <= 0) return error.ProcessNotFound;
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const path = std.fmt.bufPrint(&path_storage, "/proc/{d}/task", .{pid}) catch
        return error.BufferTooSmall;
    var directory = std.Io.Dir.openDirAbsolute(
        io,
        path,
        .{ .iterate = true },
    ) catch |err| switch (err) {
        error.FileNotFound => return error.ProcessNotFound,
        error.AccessDenied => return error.PermissionDenied,
        else => return error.QueryFailed,
    };
    defer directory.close(io);
    var iterator = directory.iterate();
    var count: usize = 0;
    while (iterator.next(io) catch return error.QueryFailed) |entry| {
        const task = std.fmt.parseUnsigned(types.ProcessId, entry.name, 10) catch continue;
        if (task <= 0) continue;
        count = taskChildren(pid, task, storage, count) catch |err| switch (err) {
            error.ProcessNotFound => if (task == pid) return err else continue,
            else => return err,
        };
    }
    return storage[0..count];
}

fn taskChildren(
    pid: types.ProcessId,
    task: types.ProcessId,
    storage: []types.ProcessId,
    start: usize,
) types.Error!usize {
    std.debug.assert(start <= storage.len);
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const path = std.fmt.bufPrint(
        &path_storage,
        "/proc/{d}/task/{d}/children",
        .{ pid, task },
    ) catch return error.BufferTooSmall;
    var text_storage: [child_text_bytes_max]u8 = undefined;
    const text = try readAbsolute(path, &text_storage);
    var fields = std.mem.tokenizeAny(u8, text, " \t\r\n");
    var count = start;
    while (fields.next()) |field| {
        const child = std.fmt.parseUnsigned(types.ProcessId, field, 10) catch
            return error.InvalidData;
        if (child <= 0) return error.InvalidData;
        if (count == storage.len) return error.BufferTooSmall;
        storage[count] = child;
        count += 1;
    }
    return count;
}

pub fn info(pid: types.ProcessId) types.Error!types.Info {
    if (pid <= 0) return error.ProcessNotFound;
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const path = std.fmt.bufPrint(&path_storage, "/proc/{d}/stat", .{pid}) catch
        return error.BufferTooSmall;
    var stat_storage: [stat_bytes_max]u8 = undefined;
    const observed = try parseStat(try readAbsolute(path, &stat_storage));
    const alive = try observed.liveness();
    return .{
        .parent_pid = observed.parent_pid,
        .start = .{ .linux_ticks = observed.start_ticks },
        .alive = alive,
        .private_bytes = if (observed.leaderExited())
            threadPrivateBytes(pid)
        else
            privateBytes(pid),
    };
}

pub fn group(pid: types.ProcessId) types.Error!types.ProcessId {
    if (pid <= 0) return error.ProcessNotFound;
    const rc = linux.getpgid(pid);
    return switch (linux.errno(rc)) {
        .SUCCESS => @intCast(rc),
        .SRCH => error.ProcessNotFound,
        else => error.QueryFailed,
    };
}

pub fn exists(pid: types.ProcessId) types.Error!bool {
    _ = info(pid) catch |err| switch (err) {
        error.ProcessNotFound => return false,
        else => return err,
    };
    return true;
}

pub fn exitDescriptor(pid: types.ProcessId) types.Error!types.Descriptor {
    if (pid <= 0) return error.ProcessNotFound;
    const rc = linux.pidfd_open(pid, 0);
    return switch (linux.errno(rc)) {
        .SUCCESS => @intCast(rc),
        .SRCH => error.ProcessNotFound,
        .PERM, .ACCES => error.PermissionDenied,
        else => error.QueryFailed,
    };
}

pub fn name(pid: types.ProcessId, storage: []u8) types.Error![]const u8 {
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const path = std.fmt.bufPrint(&path_storage, "/proc/{d}/comm", .{pid}) catch
        return error.BufferTooSmall;
    const value = std.mem.trimEnd(u8, try readAbsolute(path, storage), "\n");
    if (value.len == 0 or std.mem.indexOfScalar(u8, value, '\n') != null) {
        return error.InvalidData;
    }
    return value;
}

pub fn cwd(pid: types.ProcessId, storage: []u8) types.Error![]const u8 {
    if (storage.len == 0) return error.BufferTooSmall;
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const path = std.fmt.bufPrint(&path_storage, "/proc/{d}/cwd", .{pid}) catch
        return error.BufferTooSmall;
    const count = std.Io.Dir.cwd().readLink(io, path, storage) catch |err| return linkError(err);
    if (count == storage.len) return error.BufferTooSmall;
    return storage[0..count];
}

pub fn executable(pid: types.ProcessId, storage: []u8) types.Error![]const u8 {
    if (storage.len == 0) return error.BufferTooSmall;
    var path_storage: [64]u8 = undefined;
    const path = std.fmt.bufPrint(&path_storage, "/proc/{d}/exe", .{pid}) catch
        return error.BufferTooSmall;
    const count = std.Io.Dir.cwd().readLink(io, path, storage) catch |err| return linkError(err);
    if (count == storage.len) return error.BufferTooSmall;
    return storage[0..count];
}

pub fn fds(
    pid: types.ProcessId,
    storage: []types.Descriptor,
) types.Error![]types.Descriptor {
    if (pid <= 0) return error.ProcessNotFound;
    if (storage.len == 0) return error.BufferTooSmall;
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const path = std.fmt.bufPrint(&path_storage, "/proc/{d}/fd", .{pid}) catch
        return error.BufferTooSmall;
    var directory = std.Io.Dir.openDirAbsolute(
        io,
        path,
        .{ .iterate = true },
    ) catch |err| switch (err) {
        error.FileNotFound => return error.ProcessNotFound,
        error.AccessDenied => return error.PermissionDenied,
        else => return error.QueryFailed,
    };
    defer directory.close(io);
    var iterator = directory.iterate();
    var count: usize = 0;
    while (iterator.next(io) catch return error.QueryFailed) |entry| {
        const descriptor = std.fmt.parseInt(types.Descriptor, entry.name, 10) catch
            continue;
        if (descriptor < 0) continue;
        if (count == storage.len) break;
        storage[count] = descriptor;
        count += 1;
    }
    std.mem.sort(
        types.Descriptor,
        storage[0..count],
        {},
        std.sort.asc(types.Descriptor),
    );
    return storage[0..count];
}

pub fn fdPath(
    pid: types.ProcessId,
    descriptor: types.Descriptor,
    storage: []u8,
) types.Error![]const u8 {
    if (pid <= 0 or descriptor < 0) return error.ProcessNotFound;
    if (storage.len == 0) return error.BufferTooSmall;
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const path = std.fmt.bufPrint(
        &path_storage,
        "/proc/{d}/fd/{d}",
        .{ pid, descriptor },
    ) catch return error.BufferTooSmall;
    const count = std.Io.Dir.cwd().readLink(io, path, storage) catch |err| return linkError(err);
    if (count == storage.len) return error.BufferTooSmall;
    return storage[0..count];
}

pub fn fdFlock(pid: types.ProcessId, descriptor: types.Descriptor) types.Error!bool {
    if (pid <= 0 or descriptor < 0) return error.ProcessNotFound;
    var name_storage: [48]u8 = undefined;
    const file = std.fmt.bufPrint(&name_storage, "fdinfo/{d}", .{descriptor}) catch
        return error.BufferTooSmall;
    var storage: [4096]u8 = undefined;
    return hasFlock(try readProcessFile(pid, file, &storage));
}

fn hasFlock(bytes: []const u8) bool {
    var lines = std.mem.splitScalar(u8, bytes, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.tokenizeAny(u8, line, " \t");
        if (!std.mem.eql(u8, fields.next() orelse continue, "lock:")) continue;
        _ = fields.next() orelse continue;
        if (!std.mem.eql(u8, fields.next() orelse continue, "FLOCK")) continue;
        if (!std.mem.eql(u8, fields.next() orelse continue, "ADVISORY")) continue;
        const mode = fields.next() orelse continue;
        if (std.mem.eql(u8, mode, "READ") or std.mem.eql(u8, mode, "WRITE")) return true;
    }
    return false;
}

pub fn command(pid: types.ProcessId, storage: []u8) types.Error![]const u8 {
    return readProcessFile(pid, "cmdline", storage);
}

pub fn environment(pid: types.ProcessId, storage: []u8) types.Error![]const u8 {
    return readProcessFile(pid, "environ", storage);
}

pub fn hostname(storage: []u8) types.Error![]const u8 {
    const value = std.mem.trim(u8, try readAbsolute(
        "/proc/sys/kernel/hostname",
        storage,
    ), " \t\r\n");
    return if (value.len == 0) error.InvalidData else value;
}

pub fn pidNamespace(storage: []u8) types.Error![]const u8 {
    if (storage.len == 0) return error.BufferTooSmall;
    const count = std.Io.Dir.cwd().readLink(io, "/proc/self/ns/pid", storage) catch
        return error.QueryFailed;
    if (count == storage.len) return error.BufferTooSmall;
    return storage[0..count];
}

pub fn cgroup(storage: []u8) types.Error![]const u8 {
    return readAbsolute("/proc/self/cgroup", storage);
}

pub fn namespaceInit(pid: types.ProcessId) types.Error!bool {
    if (pid <= 1) return error.ProcessNotFound;
    var status_storage: [status_bytes_max]u8 = undefined;
    const status = try readProcessFile(pid, "status", &status_storage);
    const line = statusField(status, "NSpid:") orelse return false;
    var fields = std.mem.tokenizeAny(u8, line, " \t");
    var levels: usize = 0;
    var last: []const u8 = "";
    while (fields.next()) |field| {
        levels += 1;
        last = field;
    }
    if (levels < 2 or !std.mem.eql(u8, last, "1")) return false;
    var own_storage: [namespace_bytes_max]u8 = undefined;
    const own = try pidNamespace(&own_storage);
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const path = std.fmt.bufPrint(&path_storage, "/proc/{d}/ns/pid", .{pid}) catch
        return error.BufferTooSmall;
    var other_storage: [namespace_bytes_max]u8 = undefined;
    const count = std.Io.Dir.cwd().readLink(io, path, &other_storage) catch |err| switch (err) {
        error.FileNotFound => return error.ProcessNotFound,
        else => return error.QueryFailed,
    };
    if (count == other_storage.len) return error.BufferTooSmall;
    return !std.mem.eql(u8, own, other_storage[0..count]);
}

fn statusField(status: []const u8, label: []const u8) ?[]const u8 {
    std.debug.assert(label.len > 0);
    var lines = std.mem.splitScalar(u8, status, '\n');
    while (lines.next()) |line| {
        if (std.mem.startsWith(u8, line, label)) return line[label.len..];
    }
    return null;
}

fn readProcessFile(
    pid: types.ProcessId,
    name_value: []const u8,
    storage: []u8,
) types.Error![]const u8 {
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const path = std.fmt.bufPrint(
        &path_storage,
        "/proc/{d}/{s}",
        .{ pid, name_value },
    ) catch return error.BufferTooSmall;
    return readAbsolute(path, storage);
}

fn readAbsolute(path: []const u8, storage: []u8) types.Error![]const u8 {
    if (storage.len == 0) return error.BufferTooSmall;
    var file = std.Io.Dir.openFileAbsolute(io, path, .{}) catch |err|
        return openError(err);
    defer file.close(io);
    const count = try readAll(file.handle, storage);
    if (count == storage.len) return error.BufferTooSmall;
    return storage[0..count];
}

fn readAll(descriptor: linux.fd_t, storage: []u8) types.Error!usize {
    std.debug.assert(descriptor >= 0);
    std.debug.assert(storage.len > 0);
    var count: usize = 0;
    while (count < storage.len) {
        const result = linux.pread(
            descriptor,
            storage[count..].ptr,
            storage.len - count,
            @intCast(count),
        );
        switch (linux.errno(result)) {
            .SUCCESS => {
                std.debug.assert(result <= storage.len - count);
                if (result == 0) break;
                count += result;
            },
            .INTR => continue,
            else => |errno_value| return readError(errno_value),
        }
    }
    return count;
}

fn openError(err: std.Io.File.OpenError) types.Error {
    return switch (err) {
        error.FileNotFound => error.ProcessNotFound,
        error.AccessDenied, error.PermissionDenied => error.PermissionDenied,
        else => error.QueryFailed,
    };
}

fn linkError(err: std.Io.Dir.ReadLinkError) types.Error {
    return switch (err) {
        error.FileNotFound => error.ProcessNotFound,
        error.AccessDenied, error.PermissionDenied => error.PermissionDenied,
        else => error.QueryFailed,
    };
}

fn readError(errno_value: linux.E) types.Error {
    std.debug.assert(errno_value != .SUCCESS);
    std.debug.assert(errno_value != .INTR);
    return switch (errno_value) {
        .NOENT, .SRCH => error.ProcessNotFound,
        .ACCES, .PERM => error.PermissionDenied,
        else => error.QueryFailed,
    };
}

fn parseStat(data: []const u8) types.Error!Stat {
    const separator = std.mem.lastIndexOf(u8, data, ") ") orelse
        return error.InvalidData;
    var fields = std.mem.tokenizeAny(u8, data[separator + 2 ..], " \t\r\n");
    const state = fields.next() orelse return error.InvalidData;
    if (state.len != 1) return error.InvalidData;
    var parent_pid: ?types.ProcessId = null;
    var threads: ?u32 = null;
    var start_ticks: ?u64 = null;
    var index: usize = 0;
    while (fields.next()) |field| : (index += 1) {
        if (index == 0) parent_pid = std.fmt.parseInt(types.ProcessId, field, 10) catch
            return error.InvalidData;
        if (index == 16) threads = std.fmt.parseUnsigned(u32, field, 10) catch
            return error.InvalidData;
        if (index == 18) start_ticks = std.fmt.parseUnsigned(u64, field, 10) catch
            return error.InvalidData;
        if (start_ticks != null) break;
    }
    return .{
        .parent_pid = parent_pid orelse return error.InvalidData,
        .state = state[0],
        .threads = threads orelse return error.InvalidData,
        .start_ticks = start_ticks orelse return error.InvalidData,
    };
}

fn privateBytes(pid: types.ProcessId) ?u64 {
    var storage: [statm_bytes_max]u8 = undefined;
    const pages = parseStatm(readProcessFile(pid, "statm", &storage) catch return null) orelse
        return null;
    return pageBytes(pages.private, std.heap.pageSize());
}

fn threadPrivateBytes(pid: types.ProcessId) ?u64 {
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const tasks = std.fmt.bufPrint(&path_storage, "/proc/{d}/task", .{pid}) catch return null;
    var directory = std.Io.Dir.openDirAbsolute(io, tasks, .{ .iterate = true }) catch
        return null;
    defer directory.close(io);
    var iterator = directory.iterate();
    return readThreadPrivateBytes(pid, &iterator, ThreadResidentReader{});
}

const ThreadResidentReader = struct {
    fn read(_: ThreadResidentReader, pid: types.ProcessId, thread: types.ProcessId) types.Error!StatmPages {
        var path_storage: [std.fs.max_path_bytes]u8 = undefined;
        const path = std.fmt.bufPrint(
            &path_storage,
            "/proc/{d}/task/{d}/statm",
            .{ pid, thread },
        ) catch return error.BufferTooSmall;
        var storage: [statm_bytes_max]u8 = undefined;
        return parseStatm(try readAbsolute(path, &storage)) orelse error.InvalidData;
    }
};

fn readThreadPrivateBytes(pid: types.ProcessId, iterator: anytype, reader: anytype) ?u64 {
    var visits: usize = 0;
    var unreadable = false;
    while (visits < task_visits_max) : (visits += 1) {
        const entry = (iterator.next(io) catch return null) orelse return if (unreadable) null else 0;
        const thread = std.fmt.parseUnsigned(types.ProcessId, entry.name, 10) catch continue;
        if (thread == pid) continue;
        const pages = reader.read(pid, thread) catch |err| {
            if (err != error.ProcessNotFound) unreadable = true;
            continue;
        };
        if (pages.mapped == 0) continue;
        return pageBytes(pages.private, std.heap.pageSize());
    }
    std.debug.assert(visits == task_visits_max);
    return null;
}

const StatmPages = struct {
    mapped: u64,
    private: u64,
};

fn parseStatm(data: []const u8) ?StatmPages {
    var fields = std.mem.tokenizeAny(u8, data, " \t\r\n");
    const mapped = std.fmt.parseUnsigned(u64, fields.next() orelse return null, 10) catch
        return null;
    const resident = std.fmt.parseUnsigned(u64, fields.next() orelse return null, 10) catch
        return null;
    const shared = std.fmt.parseUnsigned(u64, fields.next() orelse return null, 10) catch
        return null;
    return .{ .mapped = mapped, .private = resident -| shared };
}

fn pageBytes(pages: u64, page_size: usize) u64 {
    std.debug.assert(page_size > 0);
    return std.math.mul(u64, pages, page_size) catch std.math.maxInt(u64);
}

fn waitTestChild(pid: linux.pid_t) error{WaitFailed}!usize {
    std.debug.assert(pid > 0);
    var status: i32 = undefined;
    while (true) {
        const result = linux.waitpid(pid, &status, 0);
        switch (linux.errno(result)) {
            .SUCCESS => return result,
            .INTR => continue,
            else => return error.WaitFailed,
        }
    }
}

const ScriptedTasks = struct {
    entries: []const Entry,
    index: usize = 0,
    iteration_failed: bool = false,

    const Entry = struct {
        name: []const u8,
        pages: types.Error!StatmPages,
    };

    fn next(self: *ScriptedTasks, _: std.Io) types.Error!?Entry {
        if (self.index == self.entries.len) {
            if (self.iteration_failed) return error.QueryFailed;
            return null;
        }
        const entry = self.entries[self.index];
        self.index += 1;
        return entry;
    }

    fn read(self: *ScriptedTasks, _: types.ProcessId, _: types.ProcessId) types.Error!StatmPages {
        return self.entries[self.index - 1].pages;
    }

    fn privateBytes(self: *ScriptedTasks) ?u64 {
        return readThreadPrivateBytes(10, self, self);
    }
};

fn holdThread(hold: linux.fd_t, ready: linux.fd_t) void {
    const byte = [_]u8{1};
    _ = linux.write(ready, &byte, byte.len);
    var sink: [1]u8 = undefined;
    while (linux.errno(linux.read(hold, &sink, sink.len)) == .INTR) {}
}

fn awaitLeaderExit(child: types.ProcessId, threads: u32) !void {
    for (0..5_000) |_| {
        var storage: [stat_bytes_max]u8 = undefined;
        const observed = try parseStat(try readProcessFile(child, "stat", &storage));
        if (observed.state == 'Z' and observed.threads == threads) return;
        time.sleepMilliseconds(1);
    }
    return error.ChildDidNotExit;
}
