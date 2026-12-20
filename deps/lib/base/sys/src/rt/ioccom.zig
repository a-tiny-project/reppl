const std = @import("std");
const builtin = @import("builtin");
const posix = std.posix;

const c = struct {
    extern "c" fn ioctl(fd: posix.fd_t, request: c_ulong, ...) c_int;
};

const parameter_mask: u32 = 0x1fff;
const no_argument: u32 = 0x20000000;
const out: u32 = 0x40000000;
const in: u32 = 0x80000000;

pub fn ioctl(descriptor: posix.fd_t, request: u32, argument: usize) posix.E {
    if (comptime builtin.link_libc) {
        return posix.errno(c.ioctl(descriptor, request, argument));
    }
    if (comptime builtin.os.tag == .linux) {
        return posix.errno(std.os.linux.ioctl(descriptor, request, argument));
    }
    return posix.errno(posix.system.ioctl(descriptor, @bitCast(request), argument));
}

pub fn code(value: anytype) u32 {
    const T = @TypeOf(value);
    if (T == comptime_int) return if (value < 0) @bitCast(@as(i32, value)) else value;
    return switch (@typeInfo(T)) {
        .int => |info| if (info.signedness == .signed) @bitCast(@as(i32, @intCast(value))) else @intCast(value),
        else => @compileError("expected integer ioctl request"),
    };
}

fn encode(direction: u32, group: u8, number: u8, size: usize) u32 {
    std.debug.assert(switch (direction) {
        no_argument, out, in => true,
        else => false,
    });
    std.debug.assert(std.ascii.isAlphabetic(group));
    std.debug.assert((direction == no_argument) == (size == 0));
    std.debug.assert(size <= parameter_mask);
    const length: u32 = @intCast(size);
    return direction | length << 16 | @as(u32, group) << 8 | number;
}

pub fn none(group: u8, number: u8) u32 {
    return encode(no_argument, group, number, 0);
}

pub fn read(group: u8, number: u8, size: usize) u32 {
    return encode(out, group, number, size);
}

pub fn write(group: u8, number: u8, size: usize) u32 {
    return encode(in, group, number, size);
}
