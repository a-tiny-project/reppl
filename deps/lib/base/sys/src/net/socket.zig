const std = @import("std");
const builtin = @import("builtin");
const net = @import("ops.zig");

const linux = std.os.linux;
const posix = std.posix;
const supported = builtin.os.tag == .linux;

pub const Code = linux.E;
pub const Descriptor = net.Socket;
pub const Address = net.IpAddress;
pub const Family = enum { ip4, ip6 };
pub const Kind = enum { stream, datagram };

pub fn Outcome(comptime T: type) type {
    return union(enum) {
        value: T,
        code: Code,
    };
}

pub const Received = struct {
    len: usize,
    from: ?Address,
    truncated: bool,
};

pub const Option = struct {
    level: i32,
    name: u32,

    pub const reuse_address: Option = .{ .level = linux.SOL.SOCKET, .name = linux.SO.REUSEADDR };
    pub const broadcast: Option = .{ .level = linux.SOL.SOCKET, .name = linux.SO.BROADCAST };
    pub const keep_alive: Option = .{ .level = linux.SOL.SOCKET, .name = linux.SO.KEEPALIVE };
    pub const no_delay: Option = .{ .level = linux.IPPROTO.TCP, .name = linux.TCP.NODELAY };
    pub const keep_idle: Option = .{ .level = linux.IPPROTO.TCP, .name = linux.TCP.KEEPIDLE };
    pub const keep_interval: Option = .{ .level = linux.IPPROTO.TCP, .name = linux.TCP.KEEPINTVL };
    pub const keep_count: Option = .{ .level = linux.IPPROTO.TCP, .name = linux.TCP.KEEPCNT };
    pub const ip4_ttl: Option = .{ .level = linux.IPPROTO.IP, .name = 2 };
    pub const ip4_multicast_interface: Option = .{ .level = linux.IPPROTO.IP, .name = 32 };
    pub const ip4_multicast_ttl: Option = .{ .level = linux.IPPROTO.IP, .name = 33 };
    pub const ip4_multicast_loop: Option = .{ .level = linux.IPPROTO.IP, .name = 34 };
    pub const ip4_join: Option = .{ .level = linux.IPPROTO.IP, .name = 35 };
    pub const ip4_leave: Option = .{ .level = linux.IPPROTO.IP, .name = 36 };
    pub const ip6_hops: Option = .{ .level = linux.IPPROTO.IPV6, .name = 16 };
    pub const ip6_multicast_interface: Option = .{ .level = linux.IPPROTO.IPV6, .name = 17 };
    pub const ip6_multicast_hops: Option = .{ .level = linux.IPPROTO.IPV6, .name = 18 };
    pub const ip6_multicast_loop: Option = .{ .level = linux.IPPROTO.IPV6, .name = 19 };
    pub const ip6_join: Option = .{ .level = linux.IPPROTO.IPV6, .name = 20 };
    pub const ip6_leave: Option = .{ .level = linux.IPPROTO.IPV6, .name = 21 };
    pub const ip6_only: Option = .{ .level = linux.IPPROTO.IPV6, .name = 26 };
};

const Raw = extern union {
    any: posix.sockaddr,
    ip4: posix.sockaddr.in,
    ip6: posix.sockaddr.in6,
    storage: posix.sockaddr.storage,
};

fn failure(rc: usize) ?Code {
    const code = linux.errno(rc);
    return if (code == .SUCCESS) null else code;
}

fn rawOf(address: Address, raw: *Raw) posix.socklen_t {
    switch (address) {
        .ip4 => |ip4| {
            raw.ip4 = ip4;
            return @sizeOf(posix.sockaddr.in);
        },
        .ip6 => |ip6| {
            raw.ip6 = ip6;
            return @sizeOf(posix.sockaddr.in6);
        },
    }
}

fn addressOf(raw: *const Raw) ?Address {
    return switch (raw.any.family) {
        linux.AF.INET => .{ .ip4 = raw.ip4 },
        linux.AF.INET6 => .{ .ip6 = raw.ip6 },
        else => null,
    };
}

pub fn familyOf(address: Address) Family {
    return switch (address) {
        .ip4 => .ip4,
        .ip6 => .ip6,
    };
}

pub fn open(family: Family, kind: Kind) Outcome(Descriptor) {
    if (comptime !supported) return .{ .code = .NOSYS };
    const domain: u32 = switch (family) {
        .ip4 => linux.AF.INET,
        .ip6 => linux.AF.INET6,
    };
    const mode: u32 = switch (kind) {
        .stream => linux.SOCK.STREAM,
        .datagram => linux.SOCK.DGRAM,
    };
    const rc = linux.socket(domain, mode | linux.SOCK.NONBLOCK | linux.SOCK.CLOEXEC, 0);
    if (failure(rc)) |code| return .{ .code = code };
    return .{ .value = @intCast(rc) };
}

pub fn close(descriptor: Descriptor) void {
    if (comptime !supported) return;
    _ = linux.close(descriptor);
}

pub fn bind(descriptor: Descriptor, address: Address) ?Code {
    if (comptime !supported) return .NOSYS;
    var raw: Raw = undefined;
    const len = rawOf(address, &raw);
    return failure(linux.bind(descriptor, &raw.any, len));
}

pub fn listen(descriptor: Descriptor, backlog: u32) ?Code {
    if (comptime !supported) return .NOSYS;
    return failure(linux.listen(descriptor, backlog));
}

pub fn connect(descriptor: Descriptor, address: Address) ?Code {
    if (comptime !supported) return .NOSYS;
    var raw: Raw = undefined;
    const len = rawOf(address, &raw);
    while (true) {
        const code = failure(linux.connect(descriptor, &raw, len)) orelse return null;
        if (code != .INTR) return code;
    }
}

pub fn disconnect(descriptor: Descriptor) ?Code {
    if (comptime !supported) return .NOSYS;
    var raw: Raw = undefined;
    raw.storage = std.mem.zeroes(posix.sockaddr.storage);
    raw.any.family = linux.AF.UNSPEC;
    while (true) {
        const code = failure(linux.connect(descriptor, &raw, @sizeOf(posix.sockaddr))) orelse return null;
        if (code != .INTR) return code;
    }
}

pub fn accept(descriptor: Descriptor) Outcome(Descriptor) {
    if (comptime !supported) return .{ .code = .NOSYS };
    while (true) {
        const rc = linux.accept4(descriptor, null, null, linux.SOCK.NONBLOCK | linux.SOCK.CLOEXEC);
        const code = failure(rc) orelse return .{ .value = @intCast(rc) };
        if (code != .INTR) return .{ .code = code };
    }
}

pub fn pending(descriptor: Descriptor) ?Code {
    if (comptime !supported) return .NOSYS;
    var value: c_int = 0;
    var len: posix.socklen_t = @sizeOf(c_int);
    if (failure(linux.getsockopt(descriptor, linux.SOL.SOCKET, linux.SO.ERROR, @ptrCast(&value), &len))) |code| return code;
    if (value == 0) return null;
    return @fromBackingInt(@intCast(value));
}

pub fn send(descriptor: Descriptor, bytes: []const u8) Outcome(usize) {
    return sendTo(descriptor, bytes, null);
}

pub fn sendTo(descriptor: Descriptor, bytes: []const u8, address: ?Address) Outcome(usize) {
    if (comptime !supported) return .{ .code = .NOSYS };
    var raw: Raw = undefined;
    const len: posix.socklen_t = if (address) |target| rawOf(target, &raw) else 0;
    while (true) {
        const rc = linux.sendto(
            descriptor,
            bytes.ptr,
            bytes.len,
            linux.MSG.NOSIGNAL,
            if (address != null) &raw.any else null,
            len,
        );
        const code = failure(rc) orelse return .{ .value = rc };
        if (code != .INTR) return .{ .code = code };
    }
}

pub const Part = posix.iovec_const;

pub fn sendParts(descriptor: Descriptor, parts: []const Part, address: ?Address) Outcome(usize) {
    if (comptime !supported) return .{ .code = .NOSYS };
    var raw: Raw = undefined;
    const len: posix.socklen_t = if (address) |target| rawOf(target, &raw) else 0;
    const message: linux.msghdr_const = .{
        .name = if (address != null) &raw.any else null,
        .namelen = len,
        .iov = parts.ptr,
        .iovlen = parts.len,
        .control = null,
        .controllen = 0,
        .flags = 0,
    };
    while (true) {
        const rc = linux.sendmsg(descriptor, &message, linux.MSG.NOSIGNAL);
        const code = failure(rc) orelse return .{ .value = rc };
        if (code != .INTR) return .{ .code = code };
    }
}

pub fn receive(descriptor: Descriptor, buffer: []u8) Outcome(usize) {
    if (comptime !supported) return .{ .code = .NOSYS };
    while (true) {
        const rc = linux.recvfrom(descriptor, buffer.ptr, buffer.len, 0, null, null);
        const code = failure(rc) orelse return .{ .value = rc };
        if (code != .INTR) return .{ .code = code };
    }
}

pub fn receiveFrom(descriptor: Descriptor, buffer: []u8) Outcome(Received) {
    if (comptime !supported) return .{ .code = .NOSYS };
    var raw: Raw = undefined;
    raw.storage = std.mem.zeroes(posix.sockaddr.storage);
    while (true) {
        var len: posix.socklen_t = @sizeOf(posix.sockaddr.storage);
        const rc = linux.recvfrom(descriptor, buffer.ptr, buffer.len, linux.MSG.TRUNC, &raw.any, &len);
        if (failure(rc)) |code| {
            if (code == .INTR) continue;
            return .{ .code = code };
        }
        return .{ .value = .{
            .len = @min(rc, buffer.len),
            .from = if (len == 0) null else addressOf(&raw),
            .truncated = rc > buffer.len,
        } };
    }
}

pub fn shutdownWrite(descriptor: Descriptor) ?Code {
    if (comptime !supported) return .NOSYS;
    return failure(linux.shutdown(descriptor, linux.SHUT.WR));
}

pub fn localAddress(descriptor: Descriptor) Outcome(Address) {
    if (comptime !supported) return .{ .code = .NOSYS };
    var raw: Raw = undefined;
    var len: posix.socklen_t = @sizeOf(posix.sockaddr.storage);
    if (failure(linux.getsockname(descriptor, &raw.any, &len))) |code| return .{ .code = code };
    return if (addressOf(&raw)) |address| .{ .value = address } else .{ .code = .AFNOSUPPORT };
}

pub fn peerAddress(descriptor: Descriptor) Outcome(Address) {
    if (comptime !supported) return .{ .code = .NOSYS };
    var raw: Raw = undefined;
    var len: posix.socklen_t = @sizeOf(posix.sockaddr.storage);
    if (failure(linux.getpeername(descriptor, &raw.any, &len))) |code| return .{ .code = code };
    return if (addressOf(&raw)) |address| .{ .value = address } else .{ .code = .AFNOSUPPORT };
}

pub fn set(descriptor: Descriptor, option: Option, value: c_int) ?Code {
    return setBytes(descriptor, option, std.mem.asBytes(&value));
}

pub fn setBytes(descriptor: Descriptor, option: Option, bytes: []const u8) ?Code {
    if (comptime !supported) return .NOSYS;
    return failure(linux.setsockopt(descriptor, option.level, option.name, bytes.ptr, @intCast(bytes.len)));
}
