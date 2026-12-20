const std = @import("std");
const Sha256 = std.crypto.hash.sha2.Sha256;

pub const option = "tiny-membership";
pub const schema = "tiny.membership/v1";
pub const directory = ".zig-cache/tiny/membership";
pub const request_name = "request";
const root_bytes_max = 4096;
pub const bytes_max = 32 * 1024 * 1024;
pub const entries_max = 32 * 1024;
pub const retained_max = 16;
pub const Digest = [Sha256.digest_length * 2]u8;

pub fn arguments(root: []const u8) [10][]const u8 {
    std.debug.assert(std.fs.path.isAbsolute(root));
    return .{
        "git",                "-C", root, "ls-files", "-z", "--cached", "--others",
        "--exclude-standard", "--", ".",
    };
}

pub fn canonical(allocator: std.mem.Allocator, raw: []const u8) ![]u8 {
    if (raw.len > bytes_max) return error.MembershipTooLarge;
    var paths: std.ArrayList([]const u8) = .empty;
    defer paths.deinit(allocator);
    var entries = std.mem.splitScalar(u8, raw, 0);
    while (entries.next()) |path| {
        if (path.len == 0) continue;
        if (paths.items.len == entries_max) return error.MembershipEntryLimit;
        try paths.append(allocator, path);
    }
    std.mem.sortUnstable([]const u8, paths.items, {}, less);
    var bytes: std.ArrayList(u8) = .empty;
    errdefer bytes.deinit(allocator);
    try bytes.ensureTotalCapacityPrecise(allocator, raw.len + 1);
    for (paths.items) |path| {
        bytes.appendSliceAssumeCapacity(path);
        bytes.appendAssumeCapacity(0);
    }
    return bytes.toOwnedSlice(allocator);
}

fn less(_: void, left: []const u8, right: []const u8) bool {
    return std.mem.lessThan(u8, left, right);
}

pub fn check(bytes: []const u8) !void {
    if (bytes.len > bytes_max) return error.MembershipTooLarge;
    if (bytes.len != 0 and bytes[bytes.len - 1] != 0) return error.MembershipNotCanonical;
    var previous: ?[]const u8 = null;
    var count: usize = 0;
    var entries = std.mem.splitScalar(u8, bytes, 0);
    while (entries.next()) |path| {
        if (entries.index == null) break;
        if (path.len == 0) return error.MembershipNotCanonical;
        if (previous) |before| {
            if (std.mem.lessThan(u8, path, before)) return error.MembershipNotCanonical;
        }
        count += 1;
        if (count > entries_max) return error.MembershipEntryLimit;
        previous = path;
    }
}

pub const Membership = struct {
    root: []const u8,
    paths: []const u8,
};

pub fn encode(allocator: std.mem.Allocator, membership: Membership) ![]u8 {
    try checkRoot(membership.root);
    try check(membership.paths);
    return std.mem.concat(allocator, u8, &.{
        schema, "\n", membership.root, "\n", membership.paths,
    });
}

pub fn decode(bytes: []const u8) !Membership {
    const header_end = std.mem.indexOfScalar(u8, bytes, '\n') orelse
        return error.MembershipNotCanonical;
    if (!std.mem.eql(u8, bytes[0..header_end], schema)) return error.MembershipNotCanonical;
    const rest = bytes[header_end + 1 ..];
    const root_end = std.mem.indexOfScalar(u8, rest, '\n') orelse
        return error.MembershipNotCanonical;
    const decoded = Membership{ .root = rest[0..root_end], .paths = rest[root_end + 1 ..] };
    try checkRoot(decoded.root);
    const paths = decoded.paths;
    if (paths.len != 0 and paths[paths.len - 1] != 0) return error.MembershipNotCanonical;
    return decoded;
}

fn checkRoot(root: []const u8) !void {
    if (root.len == 0 or root.len > root_bytes_max) return error.MembershipRootUnnamed;
    if (!std.fs.path.isAbsolute(root)) return error.MembershipRootUnnamed;
    if (std.mem.indexOfScalar(u8, root, '\n') != null) return error.MembershipRootUnnamed;
}

pub fn digest(bytes: []const u8) Digest {
    var raw: [Sha256.digest_length]u8 = undefined;
    Sha256.hash(bytes, &raw, .{});
    return std.fmt.bytesToHex(raw, .lower);
}

pub fn publish(io: std.Io, store: std.Io.Dir, encoded: []const u8) !Digest {
    const name = digest(encoded);
    var created = false;
    if (store.access(io, &name, .{})) |_| {
        try store.setTimestampsNow(io, &name, .{});
    } else |err| switch (err) {
        error.FileNotFound => {
            var atomic = try store.createFileAtomic(io, &name, .{ .replace = true });
            defer atomic.deinit(io);
            try atomic.file.writeStreamingAll(io, encoded);
            try atomic.replace(io);
            created = true;
        },
        else => |e| return e,
    }
    if (created) try evict(io, store, &name);
    return name;
}

const Retained = struct { name: Digest, modified: std.Io.Timestamp };

fn evict(io: std.Io, store: std.Io.Dir, kept: *const Digest) !void {
    var retained: [retained_max - 1]Retained = undefined;
    var count: usize = 0;
    var iterator = store.iterate();
    while (try iterator.next(io)) |entry| {
        if (entry.kind != .file or entry.name.len != @sizeOf(Digest)) continue;
        if (std.mem.eql(u8, entry.name, kept)) continue;
        const status = store.statFile(io, entry.name, .{}) catch |err| switch (err) {
            error.FileNotFound => continue,
            else => |e| return e,
        };
        var candidate = Retained{ .name = undefined, .modified = status.mtime };
        @memcpy(&candidate.name, entry.name);
        if (count < retained.len) {
            retained[count] = candidate;
            count += 1;
            continue;
        }
        const oldest = oldestIndex(&retained);
        if (candidate.modified.nanoseconds > retained[oldest].modified.nanoseconds) {
            try remove(io, store, &retained[oldest].name);
            retained[oldest] = candidate;
        } else {
            try remove(io, store, &candidate.name);
        }
    }
    std.debug.assert(count + 1 <= retained_max);
}

fn oldestIndex(items: []const Retained) usize {
    std.debug.assert(items.len != 0);
    var oldest: usize = 0;
    for (items[1..], 1..) |item, index| {
        if (item.modified.nanoseconds < items[oldest].modified.nanoseconds) oldest = index;
    }
    return oldest;
}

fn remove(io: std.Io, store: std.Io.Dir, name: []const u8) !void {
    store.deleteFile(io, name) catch |err| switch (err) {
        error.FileNotFound => {},
        else => |e| return e,
    };
}

pub fn load(allocator: std.mem.Allocator, io: std.Io, path: []const u8) !Membership {
    const name = std.fs.path.basename(path);
    if (name.len != @sizeOf(Digest)) return error.MembershipUnnamed;
    const limit: std.Io.Limit = .limited(bytes_max + 4096);
    const bytes = try std.Io.Dir.cwd().readFileAlloc(io, path, allocator, limit);
    const actual = digest(bytes);
    if (!std.mem.eql(u8, &actual, name)) return error.MembershipDigestMismatch;
    return decode(bytes);
}

pub fn contains(root: []const u8, working_directory: []const u8) bool {
    if (!std.mem.startsWith(u8, working_directory, root)) return false;
    const rest = working_directory[root.len..];
    return rest.len == 0 or rest[0] == '/' or std.mem.endsWith(u8, root, "/");
}

pub fn request(io: std.Io, working_directory: []const u8, root: []const u8) !void {
    try checkRoot(root);
    if (!contains(root, working_directory)) return;
    var cwd = try std.Io.Dir.openDirAbsolute(io, working_directory, .{});
    defer cwd.close(io);
    try cwd.createDirPath(io, directory);
    var store = try cwd.openDir(io, directory, .{});
    defer store.close(io);
    var existing: [root_bytes_max]u8 = undefined;
    if (store.readFile(io, request_name, &existing)) |named| {
        if (std.mem.eql(u8, named, root)) return;
    } else |err| switch (err) {
        error.FileNotFound => {},
        else => |e| return e,
    }
    var atomic = try store.createFileAtomic(io, request_name, .{ .replace = true });
    defer atomic.deinit(io);
    try atomic.file.writeStreamingAll(io, root);
    try atomic.replace(io);
}

pub fn derive(
    allocator: std.mem.Allocator,
    io: std.Io,
    environment: *const std.process.Environ.Map,
    working_directory: []const u8,
) !?[]u8 {
    std.debug.assert(std.fs.path.isAbsolute(working_directory));
    var cwd = try std.Io.Dir.openDirAbsolute(io, working_directory, .{});
    defer cwd.close(io);
    var store = cwd.openDir(io, directory, .{ .iterate = true }) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => |e| return e,
    };
    defer store.close(io);
    var root_storage: [root_bytes_max]u8 = undefined;
    const root = store.readFile(io, request_name, &root_storage) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => |e| return e,
    };
    try checkRoot(root);
    if (!contains(root, working_directory)) return error.MembershipRootUnnamed;
    const argv = arguments(root);
    const listed = try std.process.run(allocator, io, .{
        .argv = &argv,
        .environ_map = environment,
        .stdout_limit = .limited(bytes_max),
        .stderr_limit = .limited(64 * 1024),
    });
    defer allocator.free(listed.stdout);
    defer allocator.free(listed.stderr);
    switch (listed.term) {
        .exited => |status| if (status != 0) return error.MembershipQueryFailed,
        else => return error.MembershipQueryFailed,
    }
    const paths = try canonical(allocator, listed.stdout);
    defer allocator.free(paths);
    const encoded = try encode(allocator, .{ .root = root, .paths = paths });
    defer allocator.free(encoded);
    const name = try publish(io, store, encoded);
    const path = try std.fs.path.join(allocator, &.{ working_directory, directory, &name });
    recordRecent(io, root, path);
    return path;
}

const recent_ttl_ns: i128 = 2 * std.time.ns_per_s;

const RecentState = struct {
    lock: std.atomic.Value(bool) = .init(false),
    valid: bool = false,
    recorded_ns: i128 = 0,
    root_len: usize = 0,
    path_len: usize = 0,
    root: [root_bytes_max]u8 = undefined,
    path: [std.fs.max_path_bytes]u8 = undefined,

    fn acquire(self: *RecentState) void {
        while (self.lock.cmpxchgWeak(false, true, .acquire, .monotonic) != null) {
            std.atomic.spinLoopHint();
        }
    }

    fn release(self: *RecentState) void {
        self.lock.store(false, .release);
    }
};

var recent_state: RecentState = .{};

fn recordRecent(io: std.Io, root: []const u8, path: []const u8) void {
    if (root.len == 0 or root.len > recent_state.root.len) return;
    if (path.len == 0 or path.len > recent_state.path.len) return;
    const now = std.Io.Clock.real.now(io).nanoseconds;
    recent_state.acquire();
    defer recent_state.release();
    @memcpy(recent_state.root[0..root.len], root);
    @memcpy(recent_state.path[0..path.len], path);
    recent_state.root_len = root.len;
    recent_state.path_len = path.len;
    recent_state.recorded_ns = now;
    recent_state.valid = true;
}

pub fn takeRecentPath(
    io: std.Io,
    root: []const u8,
    storage: *[std.fs.max_path_bytes]u8,
) ?[]const u8 {
    if (root.len == 0 or root.len > recent_state.root.len) return null;
    const now = std.Io.Clock.real.now(io).nanoseconds;
    recent_state.acquire();
    defer recent_state.release();
    if (!recent_state.valid) return null;
    if (!std.mem.eql(u8, recent_state.root[0..recent_state.root_len], root)) return null;
    recent_state.valid = false;
    if (now < recent_state.recorded_ns or now - recent_state.recorded_ns > recent_ttl_ns) {
        return null;
    }
    const len = recent_state.path_len;
    @memcpy(storage[0..len], recent_state.path[0..len]);
    return storage[0..len];
}
