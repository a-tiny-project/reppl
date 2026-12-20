const std = @import("std");
const builtin = @import("builtin");
const sys = @import("sys");

pub const memory_profile_env = "TINY_MEMORY_PROFILE";

pub const MemoryProfile = enum(u8) {
    standard = 1,
    toaster = 2,

    pub fn parse(text: []const u8) ?MemoryProfile {
        if (std.mem.eql(u8, text, "standard") or std.mem.eql(u8, text, "default")) return .standard;
        if (std.mem.eql(u8, text, "toaster")) return .toaster;
        return null;
    }
};

var override_cell: std.atomic.Value(u8) = .init(0);

pub fn set(profile: ?MemoryProfile) void {
    const encoded: u8 = if (profile) |value| @backingInt(value) else 0;
    override_cell.store(encoded, .release);
}

pub fn current() MemoryProfile {
    const override = override_cell.load(.acquire);
    if (override != 0) return @fromBackingInt(@intCast(override));
    if (comptime builtin.cpu.arch.isWasm() or builtin.os.tag == .freestanding) {
        return .standard;
    }
    const value = sys.env.get(memory_profile_env) orelse return .standard;
    return MemoryProfile.parse(value) orelse .standard;
}

pub fn isToaster() bool {
    return current() == .toaster;
}
