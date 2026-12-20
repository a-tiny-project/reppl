const std = @import("std");
const builtin = @import("builtin");

const capabilities = @import("../rt/capabilities.zig");
const fd = @import("../fs/fd.zig");
const ioccom = @import("../rt/ioccom.zig");
const linux = std.os.linux;

pub const required_capabilities = capabilities.noLibc(&.{ .descriptors, .networking });
pub const supported = builtin.os.tag == .linux;
pub const name_bytes_max: usize = 15;
pub const address_bytes: usize = 16;

pub const Error = error{
    UnsupportedPlatform,
    UnsupportedOperation,
    AccessDenied,
    NoDevice,
    Busy,
    InvalidName,
    OpenFailed,
    ConfigureFailed,
};

pub const Mode = enum {
    tun,
    tap,
};

pub const if_flag = struct {
    pub const tun: u16 = 0x0001;
    pub const tap: u16 = 0x0002;
    pub const multi_queue: u16 = 0x0100;
    pub const no_pi: u16 = 0x1000;
    pub const vnet_hdr: u16 = 0x4000;
    pub const tun_excl: u16 = 0x8000;
};

pub const offload_flag = struct {
    pub const csum: u32 = 0x01;
    pub const tso4: u32 = 0x02;
    pub const tso6: u32 = 0x04;
    pub const tso_ecn: u32 = 0x08;
    pub const ufo: u32 = 0x10;
    pub const uso4: u32 = 0x20;
    pub const uso6: u32 = 0x40;
};

pub const OpenOptions = struct {
    mode: Mode = .tun,
    no_pi: bool = true,
    vnet_hdr: bool = false,
    multi_queue: bool = false,
    exclusive: bool = false,

    pub fn flags(self: OpenOptions) u16 {
        var value: u16 = switch (self.mode) {
            .tun => if_flag.tun,
            .tap => if_flag.tap,
        };
        if (self.no_pi) value |= if_flag.no_pi;
        if (self.vnet_hdr) value |= if_flag.vnet_hdr;
        if (self.multi_queue) value |= if_flag.multi_queue;
        if (self.exclusive) value |= if_flag.tun_excl;
        return value;
    }
};

pub const Offloads = struct {
    csum: bool = false,
    tso4: bool = false,
    tso6: bool = false,
    tso_ecn: bool = false,
    ufo: bool = false,
    uso4: bool = false,
    uso6: bool = false,

    pub fn bits(self: Offloads) u32 {
        var value: u32 = 0;
        if (self.csum) value |= offload_flag.csum;
        if (self.tso4) value |= offload_flag.tso4;
        if (self.tso6) value |= offload_flag.tso6;
        if (self.tso_ecn) value |= offload_flag.tso_ecn;
        if (self.ufo) value |= offload_flag.ufo;
        if (self.uso4) value |= offload_flag.uso4;
        if (self.uso6) value |= offload_flag.uso6;
        return value;
    }
};

pub const Settings = struct {
    mtu: u32,
    address: [address_bytes]u8,
    prefix_bits: u8,
};

pub const Ipv4Settings = struct {
    mtu: ?u32 = null,
    address: [4]u8,
    mask: [4]u8,
};

pub const Device = struct {
    descriptor: fd.Descriptor,
    name_bytes: [name_bytes_max + 1]u8,

    pub fn name(self: *const Device) []const u8 {
        return std.mem.sliceTo(&self.name_bytes, 0);
    }

    pub fn close(self: Device) void {
        fd.close(self.descriptor);
    }

    pub fn configure(self: *const Device, settings: Settings) Error!void {
        if (comptime !supported) return error.UnsupportedPlatform;
        return configureLinux(self, settings);
    }

    pub fn configureIpv4(self: *const Device, settings: Ipv4Settings) Error!void {
        if (comptime !supported) return error.UnsupportedPlatform;
        return configureIpv4Linux(self, settings);
    }

    pub fn features(self: *const Device) Error!u32 {
        if (comptime !supported) return error.UnsupportedPlatform;
        var value: u32 = 0;
        try settle(control(self.descriptor, get_features, @intFromPtr(&value)));
        return value;
    }

    pub fn getVnetHeaderSize(self: *const Device) Error!u32 {
        if (comptime !supported) return error.UnsupportedPlatform;
        var value: c_int = 0;
        try settle(control(self.descriptor, get_vnet_hdr_sz, @intFromPtr(&value)));
        return std.math.cast(u32, value) orelse error.ConfigureFailed;
    }

    pub fn setVnetHeaderSize(self: *const Device, bytes: u32) Error!void {
        if (comptime !supported) return error.UnsupportedPlatform;
        var value: c_int = std.math.cast(c_int, bytes) orelse return error.ConfigureFailed;
        try settle(control(self.descriptor, set_vnet_hdr_sz, @intFromPtr(&value)));
    }

    pub fn setOffload(self: *const Device, offloads: Offloads) Error!void {
        if (comptime !supported) return error.UnsupportedPlatform;
        try settle(control(self.descriptor, set_offload, offloads.bits()));
    }

    pub fn getMtu(self: *const Device) Error!u32 {
        if (comptime !supported) return error.UnsupportedPlatform;
        return getMtuLinux(self);
    }

    pub fn setMtu(self: *const Device, mtu: u32) Error!void {
        if (comptime !supported) return error.UnsupportedPlatform;
        return setMtuLinux(self, mtu);
    }

    pub fn getMacAddress(self: *const Device) Error![6]u8 {
        if (comptime !supported) return error.UnsupportedPlatform;
        return getMacAddressLinux(self);
    }

    pub fn setUp(self: *const Device, up: bool) Error!void {
        if (comptime !supported) return error.UnsupportedPlatform;
        return setUpLinux(self, up);
    }

    pub fn read(self: *const Device, buffer: []u8) fd.ReadError!usize {
        return fd.read(self.descriptor, buffer);
    }

    pub fn write(self: *const Device, packet: []const u8) fd.WriteError!usize {
        return fd.write(self.descriptor, packet);
    }

    pub fn writeParts(self: *const Device, parts: []const fd.IoVecConst) fd.WriteError!usize {
        if (comptime !supported) return error.UnsupportedPlatform;
        if (parts.len == 0) return 0;
        while (true) {
            const rc = linux.writev(self.descriptor, parts.ptr, parts.len);
            switch (linux.errno(rc)) {
                .SUCCESS => return rc,
                .INTR => continue,
                .AGAIN => return error.WouldBlock,
                .PIPE => return error.BrokenPipe,
                else => return error.WriteFailed,
            }
        }
    }

    pub fn readParts(self: *const Device, parts: []const fd.IoVec) fd.ReadError!usize {
        if (comptime !supported) return error.UnsupportedPlatform;
        if (parts.len == 0) return 0;
        while (true) {
            const rc = linux.readv(self.descriptor, parts.ptr, parts.len);
            switch (linux.errno(rc)) {
                .SUCCESS => return rc,
                .INTR => continue,
                .AGAIN => return error.WouldBlock,
                .IO => return error.InputOutput,
                else => return error.ReadFailed,
            }
        }
    }
};

pub fn open(name: []const u8) Error!Device {
    return openWithOptions(name, .{});
}

pub fn openTap(name: []const u8, vnet_hdr: bool) Error!Device {
    return openWithOptions(name, .{
        .mode = .tap,
        .no_pi = true,
        .vnet_hdr = vnet_hdr,
    });
}

pub fn openWithOptions(name: []const u8, options: OpenOptions) Error!Device {
    if (comptime !supported) return error.UnsupportedPlatform;
    return openLinux(name, options);
}

const path = "/dev/net/tun";
const set_interface: u32 = 0x400454ca;
const get_features: u32 = 0x800454cf;
const set_offload: u32 = 0x400454d0;
const get_vnet_hdr_sz: u32 = 0x800454d7;
const set_vnet_hdr_sz: u32 = 0x400454d8;
const get_index: u32 = 0x8933;
const get_mtu: u32 = 0x8921;
const set_mtu: u32 = 0x8922;
const get_hwaddr: u32 = 0x8927;
const set_address: u32 = 0x8916;
const set_netmask: u32 = 0x891c;
const get_flags: u32 = 0x8913;
const set_flags: u32 = 0x8914;
const flag_up: u16 = 0x0001;

const SockAddr = extern struct {
    family: u16,
    data: [14]u8,
};

const Request = extern struct {
    name: [name_bytes_max + 1]u8,
    value: extern union {
        flags: u16,
        number: c_int,
        sockaddr: SockAddr,
        sockaddr_in: std.posix.sockaddr.in,
        bytes: [24]u8,
    },
};

const AddressRequest = extern struct {
    address: [address_bytes]u8,
    prefix_bits: u32,
    index: c_int,
};

fn openLinux(name: []const u8, options: OpenOptions) Error!Device {
    if (comptime !supported) return error.UnsupportedPlatform;
    if (name.len > name_bytes_max) return error.InvalidName;
    if (std.mem.indexOfScalar(u8, name, 0) != null) return error.InvalidName;
    const descriptor: fd.Descriptor = while (true) {
        const result = linux.open(path, .{
            .ACCMODE = .RDWR,
            .CLOEXEC = true,
            .NONBLOCK = true,
        }, 0);
        switch (linux.errno(result)) {
            .SUCCESS => break @intCast(result),
            .INTR => continue,
            .ACCES, .PERM => return error.AccessDenied,
            .NOENT, .NODEV, .NXIO => return error.NoDevice,
            else => return error.OpenFailed,
        }
    };
    errdefer fd.close(descriptor);
    var request = std.mem.zeroes(Request);
    @memcpy(request.name[0..name.len], name);
    request.value.flags = options.flags();
    switch (control(descriptor, set_interface, @intFromPtr(&request))) {
        .SUCCESS => {},
        .ACCES, .PERM => return error.AccessDenied,
        .BUSY => return error.Busy,
        .INVAL => return error.InvalidName,
        else => return error.OpenFailed,
    }
    request.name[name_bytes_max] = 0;
    return .{ .descriptor = descriptor, .name_bytes = request.name };
}

fn openControlSocket(family: u32) Error!fd.Descriptor {
    const opened = linux.socket(family, linux.SOCK.DGRAM | linux.SOCK.CLOEXEC, 0);
    return switch (linux.errno(opened)) {
        .SUCCESS => @intCast(opened),
        .ACCES, .PERM => error.AccessDenied,
        else => error.ConfigureFailed,
    };
}

fn getMtuLinux(device: *const Device) Error!u32 {
    const socket = try openControlSocket(linux.AF.INET);
    defer fd.close(socket);
    var request = std.mem.zeroes(Request);
    request.name = device.name_bytes;
    try settle(control(socket, get_mtu, @intFromPtr(&request)));
    return std.math.cast(u32, request.value.number) orelse error.ConfigureFailed;
}

fn setMtuLinux(device: *const Device, mtu: u32) Error!void {
    const socket = try openControlSocket(linux.AF.INET);
    defer fd.close(socket);
    var request = std.mem.zeroes(Request);
    request.name = device.name_bytes;
    request.value.number = std.math.cast(c_int, mtu) orelse return error.ConfigureFailed;
    try settle(control(socket, set_mtu, @intFromPtr(&request)));
}

fn getMacAddressLinux(device: *const Device) Error![6]u8 {
    const socket = try openControlSocket(linux.AF.INET);
    defer fd.close(socket);
    var request = std.mem.zeroes(Request);
    request.name = device.name_bytes;
    try settle(control(socket, get_hwaddr, @intFromPtr(&request)));
    return request.value.sockaddr.data[0..6].*;
}

fn setUpLinux(device: *const Device, up: bool) Error!void {
    const socket = try openControlSocket(linux.AF.INET);
    defer fd.close(socket);
    var request = std.mem.zeroes(Request);
    request.name = device.name_bytes;
    try settle(control(socket, get_flags, @intFromPtr(&request)));
    if (up) {
        request.value.flags |= flag_up;
    } else {
        request.value.flags &= ~flag_up;
    }
    try settle(control(socket, set_flags, @intFromPtr(&request)));
}

fn configureIpv4Linux(device: *const Device, settings: Ipv4Settings) Error!void {
    const socket = try openControlSocket(linux.AF.INET);
    defer fd.close(socket);

    var request = std.mem.zeroes(Request);
    request.name = device.name_bytes;
    if (settings.mtu) |mtu| {
        request.value.number = std.math.cast(c_int, mtu) orelse return error.ConfigureFailed;
        try settle(control(socket, set_mtu, @intFromPtr(&request)));
    }

    request.value = .{ .sockaddr_in = .{
        .family = linux.AF.INET,
        .port = 0,
        .addr = @bitCast(settings.address),
        .zero = @splat(0),
    } };
    try settle(control(socket, set_address, @intFromPtr(&request)));

    request.value = .{ .sockaddr_in = .{
        .family = linux.AF.INET,
        .port = 0,
        .addr = @bitCast(settings.mask),
        .zero = @splat(0),
    } };
    try settle(control(socket, set_netmask, @intFromPtr(&request)));

    request.value = .{ .bytes = @splat(0) };
    try settle(control(socket, get_flags, @intFromPtr(&request)));
    request.value.flags |= flag_up;
    try settle(control(socket, set_flags, @intFromPtr(&request)));
}

fn configureLinux(device: *const Device, settings: Settings) Error!void {
    if (comptime !supported) return error.UnsupportedPlatform;
    if (settings.prefix_bits > 8 * address_bytes) return error.ConfigureFailed;
    const opened = linux.socket(linux.AF.INET6, linux.SOCK.DGRAM | linux.SOCK.CLOEXEC, 0);
    switch (linux.errno(opened)) {
        .SUCCESS => {},
        .ACCES, .PERM => return error.AccessDenied,
        else => return error.ConfigureFailed,
    }
    const socket: fd.Descriptor = @intCast(opened);
    defer fd.close(socket);

    var request = std.mem.zeroes(Request);
    request.name = device.name_bytes;
    try settle(control(socket, get_index, @intFromPtr(&request)));
    const index = request.value.number;

    request.value.number = std.math.cast(c_int, settings.mtu) orelse return error.ConfigureFailed;
    try settle(control(socket, set_mtu, @intFromPtr(&request)));

    var assigned: AddressRequest = .{
        .address = settings.address,
        .prefix_bits = settings.prefix_bits,
        .index = index,
    };
    switch (control(socket, set_address, @intFromPtr(&assigned))) {
        .SUCCESS, .EXIST => {},
        else => |code| try settle(code),
    }

    request.value = .{ .bytes = @splat(0) };
    try settle(control(socket, get_flags, @intFromPtr(&request)));
    request.value.flags |= flag_up;
    try settle(control(socket, set_flags, @intFromPtr(&request)));
}

fn control(descriptor: fd.Descriptor, request: u32, argument: usize) std.posix.E {
    while (true) {
        const code = ioccom.ioctl(descriptor, request, argument);
        if (code != .INTR) return code;
    }
}

fn settle(code: std.posix.E) Error!void {
    return switch (code) {
        .SUCCESS => {},
        .ACCES, .PERM => error.AccessDenied,
        .NODEV, .NXIO => error.NoDevice,
        .OPNOTSUPP, .NOSYS => error.UnsupportedOperation,
        else => error.ConfigureFailed,
    };
}

fn sum(start: u32, bytes: []const u8) u32 {
    var total = start;
    var index: usize = 0;
    while (index + 1 < bytes.len) : (index += 2) total += std.mem.readInt(u16, bytes[index..][0..2], .big);
    if (index < bytes.len) total += @as(u32, bytes[index]) << 8;
    return total;
}

fn checksum(packet: []const u8) u16 {
    var total = sum(0, packet[8..40]);
    total += @intCast(packet.len - 40);
    total += packet[6];
    total = sum(total, packet[40..]);
    while (total >> 16 != 0) total = (total & 0xffff) + (total >> 16);
    return ~@as(u16, @intCast(total));
}
