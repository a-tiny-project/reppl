const std = @import("std");
const capabilities = @import("../rt/capabilities.zig");
const environ = @import("../rt/environ.zig");

const Allocator = std.mem.Allocator;

pub const required_capabilities = capabilities.host(&.{.environment});

pub const Map = std.process.Environ.Map;
pub const CreateMapError = std.process.Environ.CreateMapError;
pub const ClaimError = error{
    ConditionRejected,
    GenerationStorageAlreadyUsed,
    GenerationStorageTooSmall,
};

pub const GenerationStorage = struct {
    entries: []?[*:0]const u8,
    used: bool = false,

    pub fn init(entries: []?[*:0]const u8) GenerationStorage {
        return .{ .entries = entries };
    }
};

pub fn get(name: []const u8) ?[:0]const u8 {
    return environ.get(name);
}

pub fn getConstant(comptime name: []const u8) ?[]const u8 {
    const name_z: [:0]const u8 = name ++ "";
    return get(name_z);
}

pub fn contains(name: [:0]const u8) bool {
    return get(name) != null;
}

pub fn containsNonEmpty(name: [:0]const u8) bool {
    const value = get(name) orelse return false;
    return value.len != 0;
}

pub fn installProcessEnvironment(env_value: std.process.Environ) void {
    const threaded = std.Options.debug_threaded_io orelse return;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    if (comptime @hasDecl(std.process.Environ.Block, "view")) {
        if (mutable_entries.len != 0 and env_value.block.slice.ptr != mutable_entries.ptr) {
            mutable_entries = &.{};
        }
    }
    threaded.environ = .{ .process_environ = env_value };
    threaded.environ_initialized = env_value.block.isEmpty();
}

pub fn processEnviron() std.process.Environ {
    return environ.processEnviron();
}

pub fn getOwned(allocator: Allocator, name: []const u8) Allocator.Error!?[]u8 {
    if (!environ.validPosixName(name)) return null;
    if (comptime !@hasDecl(std.process.Environ.Block, "view")) return null;
    const threaded = std.Options.debug_threaded_io orelse return null;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    const block = threaded.environ.process_environ.block;
    if (environ.lookupPosixEntries(block.view().slice, name)) |value| return try allocator.dupe(u8, value);
    return null;
}

pub fn claimIf(
    storage: *GenerationStorage,
    name: []const u8,
    context: anytype,
    comptime condition: fn (@TypeOf(context), []const u8) bool,
) ClaimError!bool {
    if (!environ.validPosixName(name)) return false;
    if (comptime !@hasDecl(std.process.Environ.Block, "view")) return false;
    const threaded = std.Options.debug_threaded_io orelse return false;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);

    const entries = threaded.environ.process_environ.block.view().slice;
    const match = environ.findPosixEntry(entries, name) orelse return false;
    if (storage.used) return error.GenerationStorageAlreadyUsed;
    if (entries.len > storage.entries.len) return error.GenerationStorageTooSmall;
    if (!condition(context, match.value)) return error.ConditionRejected;
    commitClaim(storage, threaded, entries, match);
    return true;
}

fn commitClaim(
    storage: *GenerationStorage,
    threaded: *std.Io.Threaded,
    entries: []const [*:0]const u8,
    match: environ.PosixEntry,
) void {
    std.debug.assert(!storage.used);
    std.debug.assert(entries.len <= storage.entries.len);
    var write_index: usize = 0;
    for (entries, 0..) |entry, read_index| {
        if (read_index == match.index) continue;
        storage.entries[write_index] = entry;
        write_index += 1;
    }
    storage.entries[write_index] = null;
    storage.used = true;
    const slice: [:null]const ?[*:0]const u8 = storage.entries[0..write_index :null];
    threaded.environ = .{ .process_environ = .{ .block = .{ .slice = slice } } };
    threaded.environ_initialized = slice.len == 0;
}

pub const SetError = error{ InvalidName, InvalidValue } || Allocator.Error;

var mutable_entries: []?[*:0]const u8 = &.{};

pub fn set(allocator: Allocator, name: []const u8, value: []const u8) SetError!void {
    if (!environ.validPosixName(name)) return error.InvalidName;
    if (std.mem.indexOfScalar(u8, value, 0) != null) return error.InvalidValue;
    if (comptime !@hasDecl(std.process.Environ.Block, "view")) return;
    const threaded = std.Options.debug_threaded_io orelse return;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);

    const entry = try allocator.allocSentinel(u8, name.len + 1 + value.len, 0);
    errdefer allocator.free(entry);
    @memcpy(entry[0..name.len], name);
    entry[name.len] = '=';
    @memcpy(entry[name.len + 1 ..], value);

    const count = try ownEntries(allocator, threaded, 1);
    const entries: []const [*:0]const u8 = @ptrCast(mutable_entries[0..count]);
    if (environ.findPosixEntry(entries, name)) |match| {
        mutable_entries[match.index] = entry.ptr;
        return;
    }
    mutable_entries[count + 1] = null;
    mutable_entries[count] = entry.ptr;
    installEntries(threaded, count + 1);
}

pub fn unset(allocator: Allocator, name: []const u8) SetError!void {
    if (!environ.validPosixName(name)) return error.InvalidName;
    if (comptime !@hasDecl(std.process.Environ.Block, "view")) return;
    const threaded = std.Options.debug_threaded_io orelse return;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);

    if (environ.findPosixEntry(threaded.environ.process_environ.block.view().slice, name) == null) return;
    var count = try ownEntries(allocator, threaded, 0);
    while (environ.findPosixEntry(@ptrCast(mutable_entries[0..count]), name)) |match| {
        std.mem.copyForwards(?[*:0]const u8, mutable_entries[match.index..count], mutable_entries[match.index + 1 .. count + 1]);
        count -= 1;
    }
    installEntries(threaded, count);
}

fn ownEntries(allocator: Allocator, threaded: *std.Io.Threaded, extra: usize) Allocator.Error!usize {
    const present = threaded.environ.process_environ.block.slice;
    const owned = mutable_entries.len != 0 and present.ptr == mutable_entries.ptr;
    if (owned and present.len + extra < mutable_entries.len) return present.len;
    const grown = try allocator.alloc(?[*:0]const u8, @max(16, (present.len + extra + 1) * 2));
    @memcpy(grown[0..present.len], present);
    grown[present.len] = null;
    mutable_entries = grown;
    installEntries(threaded, present.len);
    return present.len;
}

fn installEntries(threaded: *std.Io.Threaded, count: usize) void {
    const slice: [:null]const ?[*:0]const u8 = mutable_entries[0..count :null];
    threaded.environ = .{ .process_environ = .{ .block = .{ .slice = slice } } };
    threaded.environ_initialized = slice.len == 0;
}

pub fn createMap(allocator: Allocator) CreateMapError!Map {
    const threaded = std.Options.debug_threaded_io orelse return .init(allocator);
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    return threaded.environ.process_environ.createMap(allocator);
}

pub fn current() std.process.Environ {
    const threaded = std.Options.debug_threaded_io orelse return .empty;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    return threaded.environ.process_environ;
}
