const std = @import("std");
const target = @import("target.zig");

const BackendKind = target.BackendKind;
const TargetProfile = target.TargetProfile;

pub const DeviceMemoryKind = enum(u8) {
    host_shared = 0,
    discrete = 1,
    unified = 2,
};

pub const max_device_name_bytes: usize = 128;

pub const DeviceName = struct {
    pub const capacity = max_device_name_bytes;

    bytes: [capacity]u8 = @splat(0),
    len: u8 = 0,

    pub fn init(text: []const u8) DeviceName {
        var out: DeviceName = .{};
        const nul_end = std.mem.indexOfScalar(u8, text, 0) orelse text.len;
        const trimmed = text[0..nul_end];
        const copy_len = clampUtf8Boundary(trimmed, capacity);
        @memcpy(out.bytes[0..copy_len], trimmed[0..copy_len]);
        out.len = @intCast(copy_len);
        return out;
    }

    pub fn initSanitized(text: []const u8) DeviceName {
        const nul_end = std.mem.indexOfScalar(u8, text, 0) orelse text.len;
        const trimmed = text[0..nul_end];
        if (std.unicode.utf8ValidateSlice(trimmed)) {
            return init(trimmed);
        }
        var out: DeviceName = .{};
        const copy_len = @min(trimmed.len, capacity);
        for (trimmed[0..copy_len], 0..) |byte, i| {
            out.bytes[i] = if (byte >= 0x20 and byte <= 0x7e) byte else '?';
        }
        out.len = @intCast(copy_len);
        return out;
    }

    pub fn slice(self: *const DeviceName) []const u8 {
        return self.bytes[0..@min(@as(usize, self.len), capacity)];
    }

    pub fn eql(self: DeviceName, other: DeviceName) bool {
        return std.mem.eql(u8, self.slice(), other.slice());
    }
};

pub const DeviceValidationError = error{
    BackendMismatch,
    InvalidDeviceName,
    AvailableMemoryExceedsTotal,
};

pub const DeviceDescriptor = struct {
    backend_kind: BackendKind,
    ordinal: u32,
    target_profile: TargetProfile,
    memory_kind: DeviceMemoryKind,
    total_memory_bytes: u64,
    available_memory_bytes: ?u64 = null,
    direct_submission: bool = false,
    device_name: DeviceName = .{},

    pub fn name(self: *const DeviceDescriptor) []const u8 {
        return self.device_name.slice();
    }

    pub fn setName(self: *DeviceDescriptor, text: []const u8) void {
        self.device_name = DeviceName.init(text);
    }

    pub fn validate(self: DeviceDescriptor) DeviceValidationError!void {
        if (self.target_profile.backend_kind != self.backend_kind) return error.BackendMismatch;
        if (self.device_name.len > DeviceName.capacity) return error.InvalidDeviceName;
        if (!std.unicode.utf8ValidateSlice(self.device_name.slice())) return error.InvalidDeviceName;
        if (self.available_memory_bytes) |available| {
            if (available > self.total_memory_bytes) return error.AvailableMemoryExceedsTotal;
        }
    }

    pub fn eql(self: DeviceDescriptor, other: DeviceDescriptor) bool {
        return self.backend_kind == other.backend_kind and
            self.ordinal == other.ordinal and
            self.target_profile.eql(other.target_profile) and
            self.memory_kind == other.memory_kind and
            self.total_memory_bytes == other.total_memory_bytes and
            self.available_memory_bytes == other.available_memory_bytes and
            self.direct_submission == other.direct_submission and
            self.device_name.eql(other.device_name);
    }
};

fn clampUtf8Boundary(text: []const u8, limit: usize) usize {
    if (text.len <= limit) return text.len;
    var end = limit;
    while (end > 0 and (text[end] & 0xc0) == 0x80) : (end -= 1) {}
    return end;
}
