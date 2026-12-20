const std = @import("std");
const builtin = @import("builtin");
const net = @import("ops.zig");

const name_max = 16;

pub const Address = union(enum) {
    ip4: [4]u8,
    ip6: [16]u8,
};

pub const Entry = struct {
    name_bytes: [name_max]u8 = @splat(0),
    name_len: u8 = 0,
    index: u32,
    flags: u32,
    hardware: [6]u8 = @splat(0),
    address: Address,
    prefix: u8,

    pub fn name(entry: *const Entry) []const u8 {
        return entry.name_bytes[0..entry.name_len];
    }

    pub fn up(entry: Entry) bool {
        return entry.flags & flag_up != 0;
    }

    pub fn running(entry: Entry) bool {
        return entry.flags & flag_running != 0;
    }

    pub fn loopback(entry: Entry) bool {
        return entry.flags & flag_loopback != 0;
    }

    pub fn mask(entry: Entry) Address {
        return switch (entry.address) {
            .ip4 => .{ .ip4 = prefixMask(4, entry.prefix) },
            .ip6 => .{ .ip6 = prefixMask(16, entry.prefix) },
        };
    }
};

pub const Error = error{ UnsupportedPlatform, QueryFailed, OutOfMemory };

const flag_up = 0x1;
const flag_loopback = 0x8;
const flag_running = 0x40;

const family_netlink = 16;
const family_ip4 = 2;
const family_ip6 = 10;
const socket_raw = 3;
const socket_datagram = 2;
const request_interface_index = 0x8933;
const socket_close_on_exec = 0o2000000;

const message_error = 2;
const message_done = 3;
const message_new_link = 16;
const message_get_link = 18;
const message_new_address = 20;
const message_get_address = 22;
const request_dump = 0x1 | 0x100 | 0x200;

const link_hardware = 1;
const link_name = 3;
const address_remote = 1;
const address_local = 2;
const address_label = 3;

const Header = extern struct {
    len: u32,
    kind: u16,
    flags: u16,
    sequence: u32,
    port: u32,
};

const LinkMessage = extern struct {
    family: u8,
    pad: u8 = 0,
    kind: u16,
    index: i32,
    flags: u32,
    change: u32,
};

const AddressMessage = extern struct {
    family: u8,
    prefix: u8,
    flags: u8,
    scope: u8,
    index: u32,
};

const Attribute = extern struct {
    len: u16,
    kind: u16,
};

const Link = struct {
    index: u32,
    flags: u32,
    hardware: [6]u8 = @splat(0),
    name_bytes: [name_max]u8 = @splat(0),
    name_len: u8 = 0,
};

fn prefixMask(comptime size: usize, prefix: u8) [size]u8 {
    var bytes: [size]u8 = @splat(0);
    var remaining: usize = @min(prefix, size * 8);
    for (&bytes) |*byte| {
        if (remaining >= 8) {
            byte.* = 0xff;
            remaining -= 8;
        } else {
            byte.* = if (remaining == 0) 0 else @as(u8, 0xff) << @intCast(8 - remaining);
            break;
        }
    }
    return bytes;
}

fn aligned(len: usize) usize {
    return (len + 3) & ~@as(usize, 3);
}

fn storeName(target: *[name_max]u8, len: *u8, text: []const u8) void {
    const trimmed = std.mem.sliceTo(text, 0);
    const count = @min(trimmed.len, name_max);
    @memcpy(target[0..count], trimmed[0..count]);
    len.* = @intCast(count);
}

const Attributes = struct {
    rest: []const u8,

    fn next(attributes: *Attributes) ?struct { kind: u16, payload: []const u8 } {
        if (attributes.rest.len < @sizeOf(Attribute)) return null;
        const header = std.mem.bytesToValue(Attribute, attributes.rest[0..@sizeOf(Attribute)]);
        if (header.len < @sizeOf(Attribute) or header.len > attributes.rest.len) return null;
        const payload = attributes.rest[@sizeOf(Attribute)..header.len];
        attributes.rest = attributes.rest[@min(aligned(header.len), attributes.rest.len)..];
        return .{ .kind = header.kind, .payload = payload };
    }
};

fn dump(
    socket: net.Socket,
    comptime Request: type,
    kind: u16,
    family: u8,
    context: anytype,
    comptime each: fn (@TypeOf(context), kind: u16, body: []const u8) Error!void,
) Error!void {
    var request: extern struct { header: Header, body: Request } = .{
        .header = .{
            .len = @sizeOf(Header) + @sizeOf(Request),
            .kind = kind,
            .flags = request_dump,
            .sequence = kind,
            .port = 0,
        },
        .body = std.mem.zeroes(Request),
    };
    request.body.family = family;
    const sent = net.send(socket, std.mem.asBytes(&request), 0) catch return error.QueryFailed;
    if (sent != @sizeOf(@TypeOf(request))) return error.QueryFailed;

    var buffer: [32768]u8 align(4) = undefined;
    while (true) {
        const received = net.recv(socket, &buffer, 0) catch return error.QueryFailed;
        if (received == 0) return error.QueryFailed;
        var rest: []const u8 = buffer[0..received];
        while (rest.len >= @sizeOf(Header)) {
            const header = std.mem.bytesToValue(Header, rest[0..@sizeOf(Header)]);
            if (header.len < @sizeOf(Header) or header.len > rest.len) return error.QueryFailed;
            if (header.kind == message_done) return;
            if (header.kind == message_error) return error.QueryFailed;
            try each(context, header.kind, rest[@sizeOf(Header)..header.len]);
            rest = rest[@min(aligned(header.len), rest.len)..];
        }
    }
}

const Collector = struct {
    allocator: std.mem.Allocator,
    links: std.ArrayList(Link) = .empty,
    entries: std.ArrayList(Entry) = .empty,

    fn link(collector: *Collector, kind: u16, body: []const u8) Error!void {
        if (kind != message_new_link or body.len < @sizeOf(LinkMessage)) return;
        const message = std.mem.bytesToValue(LinkMessage, body[0..@sizeOf(LinkMessage)]);
        var found: Link = .{ .index = @intCast(message.index), .flags = message.flags };
        var attributes: Attributes = .{ .rest = body[aligned(@sizeOf(LinkMessage))..] };
        while (attributes.next()) |attribute| switch (attribute.kind) {
            link_name => storeName(&found.name_bytes, &found.name_len, attribute.payload),
            link_hardware => if (attribute.payload.len == found.hardware.len) {
                @memcpy(&found.hardware, attribute.payload);
            },
            else => {},
        };
        try collector.links.append(collector.allocator, found);
    }

    fn address(collector: *Collector, kind: u16, body: []const u8) Error!void {
        if (kind != message_new_address or body.len < @sizeOf(AddressMessage)) return;
        const message = std.mem.bytesToValue(AddressMessage, body[0..@sizeOf(AddressMessage)]);
        const size: usize = switch (message.family) {
            family_ip4 => 4,
            family_ip6 => 16,
            else => return,
        };
        var local: ?[]const u8 = null;
        var remote: ?[]const u8 = null;
        var label: ?[]const u8 = null;
        var attributes: Attributes = .{ .rest = body[aligned(@sizeOf(AddressMessage))..] };
        while (attributes.next()) |attribute| switch (attribute.kind) {
            address_local => local = attribute.payload,
            address_remote => remote = attribute.payload,
            address_label => label = attribute.payload,
            else => {},
        };
        const bytes = local orelse remote orelse return;
        if (bytes.len != size) return;
        var entry: Entry = .{
            .index = message.index,
            .flags = 0,
            .address = if (size == 4) .{ .ip4 = bytes[0..4].* } else .{ .ip6 = bytes[0..16].* },
            .prefix = message.prefix,
        };
        for (collector.links.items) |found| {
            if (found.index != message.index) continue;
            entry.flags = found.flags;
            entry.hardware = found.hardware;
            entry.name_bytes = found.name_bytes;
            entry.name_len = found.name_len;
            break;
        }
        if (label) |text| storeName(&entry.name_bytes, &entry.name_len, text);
        try collector.entries.append(collector.allocator, entry);
    }
};

const DarwinIfAddrs = extern struct {
    next: ?*DarwinIfAddrs,
    name: ?[*:0]u8,
    flags: c_uint,
    addr: ?*std.posix.sockaddr,
    netmask: ?*std.posix.sockaddr,
    dstaddr: ?*std.posix.sockaddr,
    data: ?*anyopaque,
};

const darwin_c = struct {
    extern "c" fn getifaddrs(ifap: *?*DarwinIfAddrs) c_int;
    extern "c" fn freeifaddrs(ifa: ?*DarwinIfAddrs) void;
    extern "c" fn if_nametoindex(ifname: [*:0]const u8) c_uint;
};

fn prefixBits(bytes: []const u8) u8 {
    var total: u8 = 0;
    for (bytes) |byte| {
        if (byte == 0xff) {
            total += 8;
        } else {
            total += @clz(~byte);
            break;
        }
    }
    return total;
}

fn addressesDarwin(allocator: std.mem.Allocator) Error![]Entry {
    var head: ?*DarwinIfAddrs = null;
    if (darwin_c.getifaddrs(&head) != 0) return error.QueryFailed;
    defer if (head) |ptr| darwin_c.freeifaddrs(ptr);

    var entries: std.ArrayList(Entry) = .empty;
    errdefer entries.deinit(allocator);

    var cursor = head;
    while (cursor) |item| : (cursor = item.next) {
        const raw = item.addr orelse continue;
        const family = raw.family;
        const addr: Address = switch (family) {
            std.posix.AF.INET => blk: {
                const in: *const std.posix.sockaddr.in = @ptrCast(@alignCast(raw));
                break :blk .{ .ip4 = @bitCast(in.addr) };
            },
            std.posix.AF.INET6 => blk: {
                const in6: *const std.posix.sockaddr.in6 = @ptrCast(@alignCast(raw));
                break :blk .{ .ip6 = in6.addr };
            },
            else => continue,
        };
        const prefix: u8 = if (item.netmask) |mask_raw| switch (family) {
            std.posix.AF.INET => blk: {
                const in: *const std.posix.sockaddr.in = @ptrCast(@alignCast(mask_raw));
                const bytes: [4]u8 = @bitCast(in.addr);
                break :blk prefixBits(&bytes);
            },
            std.posix.AF.INET6 => blk: {
                const in6: *const std.posix.sockaddr.in6 = @ptrCast(@alignCast(mask_raw));
                break :blk prefixBits(&in6.addr);
            },
            else => 0,
        } else 0;
        var entry: Entry = .{
            .index = if (item.name) |n| @intCast(darwin_c.if_nametoindex(n)) else 0,
            .flags = @intCast(item.flags),
            .address = addr,
            .prefix = prefix,
        };
        if (item.name) |n| storeName(&entry.name_bytes, &entry.name_len, std.mem.span(n));
        try entries.append(allocator, entry);
    }
    return entries.toOwnedSlice(allocator);
}

pub fn index(name: []const u8) ?u32 {
    if (comptime builtin.os.tag.isDarwin()) {
        if (name.len == 0 or name.len >= name_max) return null;
        var z: [name_max]u8 = @splat(0);
        @memcpy(z[0..name.len], name);
        const value = darwin_c.if_nametoindex(@ptrCast(&z));
        return if (value > 0) @intCast(value) else null;
    }
    if (comptime builtin.os.tag != .linux) return null;
    if (name.len == 0 or name.len >= name_max) return null;
    const socket = net.socket(family_ip4, socket_datagram | socket_close_on_exec, 0) catch return null;
    defer net.close(socket);
    var request: extern struct {
        name: [name_max]u8 = @splat(0),
        index: i32 = 0,
        rest: [20]u8 = @splat(0),
    } = .{};
    @memcpy(request.name[0..name.len], name);
    if (std.os.linux.errno(std.os.linux.ioctl(socket, request_interface_index, @intFromPtr(&request))) != .SUCCESS) return null;
    return if (request.index > 0) @intCast(request.index) else null;
}

pub fn addresses(allocator: std.mem.Allocator) Error![]Entry {
    if (comptime builtin.os.tag.isDarwin()) return addressesDarwin(allocator);
    if (comptime builtin.os.tag != .linux) return error.UnsupportedPlatform;
    const socket = net.socket(family_netlink, socket_raw | socket_close_on_exec, 0) catch
        return error.QueryFailed;
    defer net.close(socket);

    var collector: Collector = .{ .allocator = allocator };
    defer collector.links.deinit(allocator);
    errdefer collector.entries.deinit(allocator);
    try dump(socket, LinkMessage, message_get_link, 0, &collector, Collector.link);
    try dump(socket, AddressMessage, message_get_address, 0, &collector, Collector.address);
    return collector.entries.toOwnedSlice(allocator);
}
