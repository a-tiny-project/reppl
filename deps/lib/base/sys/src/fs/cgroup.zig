const std = @import("std");
const builtin = @import("builtin");
const capabilities = @import("../rt/capabilities.zig");

const linux = std.os.linux;
const native_os = builtin.os.tag;

pub const required_capabilities = capabilities.host(&.{
    .descriptors,
    .filesystem,
});

pub const Descriptor = std.posix.fd_t;

pub const mount_point = "/sys/fs/cgroup";
pub const name_bytes_max: usize = 255;
pub const value_bytes_max: usize = 4096;
pub const membership_bytes_max: usize = 4096;
pub const mount_line_bytes_max: usize = 3 * std.fs.max_path_bytes;
pub const depth_max: usize = membership_bytes_max / 2;

pub const Error = error{
    UnsupportedPlatform,
    AccessDenied,
    NotFound,
    Exists,
    Busy,
    LimitReached,
    NoSpace,
    NameTooLong,
    BufferTooSmall,
    InvalidData,
    SystemResources,
    Unexpected,
};

pub const Controller = enum {
    cpu,
    cpuset,
    io,
    memory,
    pids,
    hugetlb,
    rdma,
    misc,
    perf_event,
    dmem,
};

pub const Controllers = std.EnumSet(Controller);

pub fn parseControllers(text: []const u8) Controllers {
    var result: Controllers = .empty;
    var names = std.mem.tokenizeAny(u8, text, " \t\r\n");
    while (names.next()) |name| {
        if (std.meta.stringToEnum(Controller, name)) |controller| result.insert(controller);
    }
    return result;
}

pub const Membership = union(enum) {
    unified: []const u8,
    none,
};

pub fn parseMembership(text: []const u8) Error!Membership {
    const trimmed = std.mem.trimEnd(u8, text, "\n");
    if (trimmed.len == 0) return error.InvalidData;
    if (std.mem.indexOfScalar(u8, trimmed, '\n') != null) return .none;
    const prefix = "0::";
    if (!std.mem.startsWith(u8, trimmed, prefix)) return .none;
    const path = trimmed[prefix.len..];
    if (path.len == 0 or path[0] != '/') return error.InvalidData;
    return .{ .unified = path };
}

pub fn membership(storage: []u8) Error!Membership {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    const descriptor = try openZ(linux.AT.FDCWD, "/proc/self/cgroup", .{
        .ACCMODE = .RDONLY,
        .CLOEXEC = true,
    });
    defer _ = linux.close(descriptor);
    return parseMembership(try readAll(descriptor, storage));
}

pub fn within(path: []const u8, root: []const u8) bool {
    if (!std.mem.startsWith(u8, path, root)) return false;
    return path.len == root.len or path[root.len] == '/';
}

pub const Mount = struct {
    root: []const u8,
    point: []const u8,

    pub fn relative(self: Mount, path: []const u8) ?[]const u8 {
        if (std.mem.eql(u8, self.root, "/")) return path;
        if (!within(path, self.root)) return null;
        return path[self.root.len..];
    }
};

pub fn parseMountLine(line: []u8) Error!?Mount {
    var fields = std.mem.splitScalar(u8, line, ' ');
    var index: usize = 0;
    var root: ?[]u8 = null;
    var point: ?[]u8 = null;
    while (fields.next()) |field| : (index += 1) {
        switch (index) {
            3 => root = @constCast(field),
            4 => point = @constCast(field),
            else => {},
        }
        if (index < 6 or !std.mem.eql(u8, field, "-")) continue;
        const kind = fields.next() orelse return error.InvalidData;
        if (!std.mem.eql(u8, kind, "cgroup2")) return null;
        const root_path = try unescapeMountPath(root.?);
        const point_path = try unescapeMountPath(point.?);
        return .{ .root = root_path, .point = point_path };
    }
    return error.InvalidData;
}

fn unescapeMountPath(field: []u8) Error![]const u8 {
    if (field.len == 0 or field[0] != '/') return error.InvalidData;
    var read: usize = 0;
    var written: usize = 0;
    while (read < field.len) : (written += 1) {
        if (field[read] != '\\') {
            field[written] = field[read];
            read += 1;
            continue;
        }
        if (read + 4 > field.len) return error.InvalidData;
        field[written] = std.fmt.parseUnsigned(u8, field[read + 1 .. read + 4], 8) catch
            return error.InvalidData;
        read += 4;
    }
    return field[0..written];
}

pub fn parseCpuMax(text: []const u8) Error!?u64 {
    var fields = std.mem.tokenizeAny(u8, text, " \t\r\n");
    const quota_text = fields.next() orelse return error.InvalidData;
    const period_text = fields.next() orelse return error.InvalidData;
    if (fields.next() != null) return error.InvalidData;
    const period = std.fmt.parseUnsigned(u64, period_text, 10) catch return error.InvalidData;
    if (period == 0) return error.InvalidData;
    if (std.mem.eql(u8, quota_text, "max")) return null;
    const quota = std.fmt.parseUnsigned(u64, quota_text, 10) catch return error.InvalidData;
    if (quota == 0) return error.InvalidData;
    return std.math.divCeil(u64, quota, period) catch unreachable;
}

pub fn unifiedMount(path: []const u8, storage: *[mount_line_bytes_max]u8) Error!?Mount {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    const descriptor = try openZ(linux.AT.FDCWD, "/proc/self/mountinfo", .{
        .ACCMODE = .RDONLY,
        .CLOEXEC = true,
    });
    defer _ = linux.close(descriptor);
    var start: usize = 0;
    var filled: usize = 0;
    var ended = false;
    while (true) {
        if (std.mem.indexOfScalar(u8, storage[start..filled], '\n')) |offset| {
            const end = start + offset;
            if (try mountShowing(storage[start..end], path)) |mount| return mount;
            start = end + 1;
            continue;
        }
        if (ended) {
            if (start == filled) return null;
            return mountShowing(storage[start..filled], path);
        }
        if (start == 0 and filled == storage.len) return error.BufferTooSmall;
        std.mem.copyForwards(u8, storage[0 .. filled - start], storage[start..filled]);
        filled -= start;
        start = 0;
        const count = try readSome(descriptor, storage[filled..]);
        ended = count == 0;
        filled += count;
    }
}

fn mountShowing(line: []u8, path: []const u8) Error!?Mount {
    const mount = (try parseMountLine(line)) orelse return null;
    return if (mount.relative(path) != null) mount else null;
}

pub fn cpuLimitAlong(top: Group, relative: []const u8) Error!?u64 {
    var limit = try groupCpuLimit(top);
    var group = top;
    defer if (group.descriptor != top.descriptor) group.close();
    var components = std.mem.tokenizeScalar(u8, relative, '/');
    var depth: usize = 0;
    while (components.next()) |name| : (depth += 1) {
        if (depth == depth_max) return error.LimitReached;
        const child = try group.openChild(name);
        if (group.descriptor != top.descriptor) group.close();
        group = child;
        limit = tighter(limit, try groupCpuLimit(group));
    }
    return limit;
}

pub fn cpuLimit() Error!?u64 {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    var membership_storage: [membership_bytes_max]u8 = undefined;
    const path = switch (try membership(&membership_storage)) {
        .unified => |unified| unified,
        .none => return null,
    };
    var line_storage: [mount_line_bytes_max]u8 = undefined;
    const mount = (try unifiedMount(path, &line_storage)) orelse return null;
    const top = try Group.open(mount.point);
    defer top.close();
    return cpuLimitAlong(top, mount.relative(path).?);
}

fn groupCpuLimit(group: Group) Error!?u64 {
    var storage: [64]u8 = undefined;
    const text = group.read("cpu.max", &storage) catch |err| switch (err) {
        error.NotFound => return null,
        else => return err,
    };
    return parseCpuMax(text);
}

fn tighter(left: ?u64, right: ?u64) ?u64 {
    const a = left orelse return right;
    const b = right orelse return left;
    return @min(a, b);
}

pub fn parseKeyed(text: []const u8, key: []const u8) Error!u64 {
    var found: ?u64 = null;
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.tokenizeAny(u8, line, " \t\r");
        const name = fields.next() orelse continue;
        if (!std.mem.eql(u8, name, key)) continue;
        if (found != null) return error.InvalidData;
        const value = fields.next() orelse return error.InvalidData;
        if (fields.next() != null) return error.InvalidData;
        found = std.fmt.parseUnsigned(u64, value, 10) catch return error.InvalidData;
    }
    return found orelse error.InvalidData;
}

pub fn parseCount(text: []const u8) Error!u64 {
    const value = std.mem.trim(u8, text, " \t\r\n");
    if (value.len == 0) return error.InvalidData;
    return std.fmt.parseUnsigned(u64, value, 10) catch error.InvalidData;
}

pub const Usage = struct {
    memory_peak_bytes: u64,
    cpu_user_usec: u64,
    cpu_system_usec: u64,
    oom_kills: u64,
};

pub fn parseUsage(peak: []const u8, cpu: []const u8, events: []const u8) Error!Usage {
    return .{
        .memory_peak_bytes = try parseCount(peak),
        .cpu_user_usec = try parseKeyed(cpu, "user_usec"),
        .cpu_system_usec = try parseKeyed(cpu, "system_usec"),
        .oom_kills = try parseKeyed(events, "oom_kill"),
    };
}

pub const Census = struct {
    descendants: u64,
    dying_descendants: u64,
};

pub fn parseCensus(text: []const u8) Error!Census {
    return .{
        .descendants = try parseKeyed(text, "nr_descendants"),
        .dying_descendants = try parseKeyed(text, "nr_dying_descendants"),
    };
}

pub const Group = struct {
    descriptor: Descriptor,

    pub fn open(path: []const u8) Error!Group {
        if (comptime native_os != .linux) return error.UnsupportedPlatform;
        var storage: [std.fs.max_path_bytes + 1]u8 = undefined;
        const text = try terminated(&storage, path);
        return .{ .descriptor = try openZ(linux.AT.FDCWD, text, directory_flags) };
    }

    pub fn openChild(self: Group, name: []const u8) Error!Group {
        if (comptime native_os != .linux) return error.UnsupportedPlatform;
        var storage: [name_bytes_max + 1]u8 = undefined;
        const text = try component(&storage, name);
        return .{ .descriptor = try openZ(self.descriptor, text, directory_flags) };
    }

    pub fn close(self: Group) void {
        if (comptime native_os != .linux) return;
        _ = linux.close(self.descriptor);
    }

    pub fn createChild(self: Group, name: []const u8) Error!void {
        if (comptime native_os != .linux) return error.UnsupportedPlatform;
        var storage: [name_bytes_max + 1]u8 = undefined;
        const text = try component(&storage, name);
        return switch (linux.errno(linux.mkdirat(self.descriptor, text, 0o755))) {
            .SUCCESS => {},
            .EXIST => error.Exists,
            .AGAIN => error.LimitReached,
            else => |code| mapErrno(code),
        };
    }

    pub fn removeChild(self: Group, name: []const u8) Error!void {
        if (comptime native_os != .linux) return error.UnsupportedPlatform;
        var storage: [name_bytes_max + 1]u8 = undefined;
        const text = try component(&storage, name);
        const rc = linux.unlinkat(self.descriptor, text, linux.AT.REMOVEDIR);
        return switch (linux.errno(rc)) {
            .SUCCESS => {},
            .NOTEMPTY => error.Busy,
            else => |code| mapErrno(code),
        };
    }

    pub fn read(self: Group, name: []const u8, storage: []u8) Error![]const u8 {
        if (comptime native_os != .linux) return error.UnsupportedPlatform;
        var name_storage: [name_bytes_max + 1]u8 = undefined;
        const text = try component(&name_storage, name);
        const descriptor = try openZ(self.descriptor, text, .{ .ACCMODE = .RDONLY, .CLOEXEC = true });
        defer _ = linux.close(descriptor);
        return readAll(descriptor, storage);
    }

    pub fn write(self: Group, name: []const u8, bytes: []const u8) Error!void {
        if (comptime native_os != .linux) return error.UnsupportedPlatform;
        var name_storage: [name_bytes_max + 1]u8 = undefined;
        const text = try component(&name_storage, name);
        const descriptor = try openZ(self.descriptor, text, .{ .ACCMODE = .WRONLY, .CLOEXEC = true });
        defer _ = linux.close(descriptor);
        while (true) {
            const rc = linux.write(descriptor, bytes.ptr, bytes.len);
            switch (linux.errno(rc)) {
                .SUCCESS => return if (rc == bytes.len) {} else error.Unexpected,
                .INTR => continue,
                else => |code| return mapErrno(code),
            }
        }
    }

    pub fn controllers(self: Group) Error!Controllers {
        var storage: [value_bytes_max]u8 = undefined;
        return parseControllers(try self.read("cgroup.controllers", &storage));
    }

    pub fn subtreeControl(self: Group) Error!Controllers {
        var storage: [value_bytes_max]u8 = undefined;
        return parseControllers(try self.read("cgroup.subtree_control", &storage));
    }

    pub fn enable(self: Group, set: Controllers) Error!void {
        var storage: [128]u8 = undefined;
        var writer = std.Io.Writer.fixed(&storage);
        var iterator = set.iterator();
        var first = true;
        while (iterator.next()) |controller| {
            if (!first) writer.writeByte(' ') catch return error.BufferTooSmall;
            first = false;
            writer.print("+{s}", .{@tagName(controller)}) catch return error.BufferTooSmall;
        }
        if (first) return;
        return self.write("cgroup.subtree_control", writer.buffered());
    }

    pub fn limitDescendants(self: Group, count: u32) Error!void {
        var storage: [16]u8 = undefined;
        const text = std.fmt.bufPrint(&storage, "{d}", .{count}) catch unreachable;
        return self.write("cgroup.max.descendants", text);
    }

    pub fn populated(self: Group) Error!bool {
        var storage: [value_bytes_max]u8 = undefined;
        return switch (try parseKeyed(try self.read("cgroup.events", &storage), "populated")) {
            0 => false,
            1 => true,
            else => error.InvalidData,
        };
    }

    pub fn frozen(self: Group) Error!bool {
        var storage: [value_bytes_max]u8 = undefined;
        return switch (try parseKeyed(try self.read("cgroup.events", &storage), "frozen")) {
            0 => false,
            1 => true,
            else => error.InvalidData,
        };
    }

    pub fn census(self: Group) Error!Census {
        var storage: [value_bytes_max]u8 = undefined;
        return parseCensus(try self.read("cgroup.stat", &storage));
    }

    pub fn usage(self: Group) Error!Usage {
        var peak: [64]u8 = undefined;
        var cpu: [value_bytes_max]u8 = undefined;
        var events: [value_bytes_max]u8 = undefined;
        return parseUsage(
            try self.read("memory.peak", &peak),
            try self.read("cpu.stat", &cpu),
            try self.read("memory.events", &events),
        );
    }

    pub fn children(self: Group, buffer: []align(8) u8) Error!Children {
        if (comptime native_os != .linux) return error.UnsupportedPlatform;
        return .{
            .descriptor = try openZ(self.descriptor, ".", directory_flags),
            .buffer = buffer,
        };
    }
};

pub const Children = struct {
    descriptor: Descriptor,
    buffer: []align(8) u8,
    offset: usize = 0,
    filled: usize = 0,

    pub fn next(self: *Children) Error!?[]const u8 {
        if (comptime native_os != .linux) return error.UnsupportedPlatform;
        while (true) {
            if (self.offset >= self.filled) {
                const rc = linux.getdents64(
                    self.descriptor,
                    self.buffer.ptr,
                    @intCast(@min(self.buffer.len, std.math.maxInt(c_uint))),
                );
                switch (linux.errno(rc)) {
                    .SUCCESS => {},
                    .INVAL => return error.BufferTooSmall,
                    else => |code| return mapErrno(code),
                }
                if (rc == 0) return null;
                self.filled = rc;
                self.offset = 0;
            }
            const entry: *align(1) const linux.dirent64 = @ptrCast(&self.buffer[self.offset]);
            self.offset += entry.reclen;
            if (entry.type != linux.DT.DIR) continue;
            const name = std.mem.sliceTo(@as([*:0]const u8, @ptrCast(&entry.name)), 0);
            if (std.mem.eql(u8, name, ".") or std.mem.eql(u8, name, "..")) continue;
            return name;
        }
    }

    pub fn close(self: *Children) void {
        if (comptime native_os != .linux) return;
        _ = linux.close(self.descriptor);
        self.* = undefined;
    }
};

const directory_flags: linux.O = .{ .ACCMODE = .RDONLY, .DIRECTORY = true, .CLOEXEC = true };

fn openZ(directory: Descriptor, path: [*:0]const u8, flags: linux.O) Error!Descriptor {
    while (true) {
        const rc = linux.openat(directory, path, flags, 0);
        switch (linux.errno(rc)) {
            .SUCCESS => return @intCast(rc),
            .INTR => continue,
            else => |code| return mapErrno(code),
        }
    }
}

fn readSome(descriptor: Descriptor, storage: []u8) Error!usize {
    while (true) {
        const rc = linux.read(descriptor, storage.ptr, storage.len);
        switch (linux.errno(rc)) {
            .SUCCESS => return rc,
            .INTR => continue,
            else => |code| return mapErrno(code),
        }
    }
}

fn readAll(descriptor: Descriptor, storage: []u8) Error![]const u8 {
    var count: usize = 0;
    while (count < storage.len) {
        const rc = linux.read(descriptor, storage[count..].ptr, storage.len - count);
        switch (linux.errno(rc)) {
            .SUCCESS => {
                if (rc == 0) return storage[0..count];
                count += rc;
            },
            .INTR => continue,
            else => |code| return mapErrno(code),
        }
    }
    return error.BufferTooSmall;
}

fn terminated(storage: []u8, text: []const u8) Error![*:0]const u8 {
    if (text.len >= storage.len) return error.NameTooLong;
    if (std.mem.indexOfScalar(u8, text, 0) != null) return error.InvalidData;
    @memcpy(storage[0..text.len], text);
    storage[text.len] = 0;
    return storage[0..text.len :0].ptr;
}

fn component(storage: *[name_bytes_max + 1]u8, name: []const u8) Error![*:0]const u8 {
    if (name.len == 0 or std.mem.indexOfScalar(u8, name, '/') != null or
        std.mem.eql(u8, name, ".") or std.mem.eql(u8, name, ".."))
    {
        return error.InvalidData;
    }
    return terminated(storage, name);
}

fn mapErrno(code: linux.E) Error {
    return switch (code) {
        .ACCES, .PERM, .ROFS => error.AccessDenied,
        .NOENT, .NOTDIR, .NODEV => error.NotFound,
        .EXIST => error.Exists,
        .BUSY, .NOTEMPTY => error.Busy,
        .AGAIN => error.LimitReached,
        .NOSPC => error.NoSpace,
        .NAMETOOLONG => error.NameTooLong,
        .NOMEM, .MFILE, .NFILE => error.SystemResources,
        .INVAL, .OPNOTSUPP => error.InvalidData,
        else => error.Unexpected,
    };
}

fn writeCpuMax(directory: std.Io.Dir, group: []const u8, text: []const u8) !void {
    var storage: [64]u8 = undefined;
    const path = try std.fmt.bufPrint(&storage, "{s}/cpu.max", .{group});
    try directory.writeFile(std.testing.io, .{ .sub_path = path, .data = text });
}
