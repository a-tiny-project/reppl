const std = @import("std");
const builtin = @import("builtin");
const net = @import("ops.zig");
const fd = @import("../fs/fd.zig");
const text = @import("sys_net_wire").literal;
const interfaces = @import("interfaces.zig");
const socket = @import("socket.zig");

const posix = std.posix;

pub const Ip = interfaces.Address;
pub const Family = enum { ip4, ip6 };

pub const Options = struct {
    hosts_path: ?[]const u8 = "/etc/hosts",
    nameservers: []const net.IpAddress = &.{},
    timeout_ms: u32 = 1500,
};

pub const Status = enum(u8) {
    not_found,
    failed,
    try_again,
    no_data,
    found,

    fn stronger(left: Status, right: Status) Status {
        return if (@backingInt(left) >= @backingInt(right)) left else right;
    }
};

pub const Addresses = struct {
    buffer: [capacity]Ip = undefined,
    len: usize = 0,

    pub const capacity = 64;

    pub fn slice(self: *Addresses) []Ip {
        return self.buffer[0..self.len];
    }

    fn append(self: *Addresses, ip: Ip) void {
        if (self.len == capacity) return;
        self.buffer[self.len] = ip;
        self.len += 1;
    }
};

const Lines = struct {
    file: posix.fd_t,
    chunk: [4096]u8 = undefined,
    start: usize = 0,
    end: usize = 0,
    line: [1024]u8 = undefined,
    finished: bool = false,

    fn open(path: []const u8) ?Lines {
        const file = posix.openat(posix.AT.FDCWD, path, .{ .CLOEXEC = true }, 0) catch return null;
        return .{ .file = file };
    }

    fn close(self: *Lines) void {
        fd.close(self.file);
    }

    fn next(self: *Lines) ?[]const u8 {
        var len: usize = 0;
        var overlong = false;
        while (!self.finished) {
            if (self.start == self.end) {
                self.start = 0;
                self.end = fd.read(self.file, &self.chunk) catch 0;
                if (self.end == 0) {
                    self.finished = true;
                    break;
                }
            }
            const byte = self.chunk[self.start];
            self.start += 1;
            if (byte == '\n') {
                if (!overlong) return stripped(self.line[0..len]);
                len = 0;
                overlong = false;
            } else if (len == self.line.len) {
                overlong = true;
            } else {
                self.line[len] = byte;
                len += 1;
            }
        }
        return if (len != 0 and !overlong) stripped(self.line[0..len]) else null;
    }

    fn stripped(line: []const u8) []const u8 {
        return line[0 .. std.mem.indexOfScalar(u8, line, '#') orelse line.len];
    }
};

const blank = " \t\r";

fn cNumber(digits: []const u8) struct { value: u64, len: usize } {
    var base: u64 = 10;
    var index: usize = 0;
    if (digits.len != 0 and digits[0] == '0') {
        base = 8;
        if (digits.len > 2 and (digits[1] == 'x' or digits[1] == 'X') and std.ascii.isHex(digits[2])) {
            base = 16;
            index = 2;
        }
    }
    var value: u64 = 0;
    while (index < digits.len) : (index += 1) {
        const digit = std.fmt.charToDigit(digits[index], @intCast(base)) catch break;
        value = std.math.add(u64, std.math.mul(u64, value, base) catch std.math.maxInt(u64), digit) catch std.math.maxInt(u64);
    }
    return .{ .value = value, .len = index };
}

pub fn looseIp4(source: []const u8) ?[4]u8 {
    const limits = [_]u64{ 0xffff_ffff, 0xff_ffff, 0xffff, 0xff };
    var bytes: [4]u8 = @splat(0);
    var count: usize = 0;
    var rest = source;
    while (true) {
        if (rest.len == 0 or !std.ascii.isDigit(rest[0])) return null;
        const number = cNumber(rest);
        if (number.value > 0xffff_ffff) return null;
        rest = rest[number.len..];
        if (rest.len != 0 and rest[0] == '.') {
            if (count > 2 or number.value > 0xff) return null;
            bytes[count] = @intCast(number.value);
            count += 1;
            rest = rest[1..];
            continue;
        }
        if (rest.len != 0 or number.value > limits[count]) return null;
        const word = std.mem.readInt(u32, &bytes, .big) | @as(u32, @intCast(number.value));
        std.mem.writeInt(u32, &bytes, word, .big);
        return bytes;
    }
}

pub const Literal = struct {
    address: Ip,
    zone: ?[]const u8 = null,
};

pub fn literal(source: []const u8) ?Literal {
    if (looseIp4(source)) |octets| return .{ .address = .{ .ip4 = octets } };
    const cut = std.mem.indexOfScalar(u8, source, '%');
    const bytes = text.parseIp6(source[0 .. cut orelse source.len]) orelse return null;
    return .{ .address = .{ .ip6 = bytes }, .zone = if (cut) |index| source[index + 1 ..] else null };
}

pub fn zoneIndex(address: [16]u8, zone: []const u8) ?u32 {
    const link_local = (address[0] == 0xfe and address[1] & 0xc0 == 0x80) or
        (address[0] == 0xff and address[1] & 0x0f == 0x02);
    if (link_local) {
        if (interfaces.index(zone)) |index| return index;
    }
    if (zone.len == 0 or !std.ascii.isDigit(zone[0])) return null;
    return std.fmt.parseInt(u32, zone, 10) catch null;
}

fn hostsIp(field: []const u8) ?Ip {
    if (text.parseIp4(field)) |octets| return .{ .ip4 = octets };
    if (std.mem.indexOfScalar(u8, field, '%') != null) return null;
    if (text.parseIp6(field)) |bytes| return .{ .ip6 = bytes };
    return null;
}

const loopback6: [16]u8 = @as([15]u8, @splat(0)) ++ [1]u8{1};
const mapped_prefix: [12]u8 = @as([10]u8, @splat(0)) ++ [2]u8{ 0xff, 0xff };

fn inFamily(ip: Ip, family: ?Family) ?Ip {
    const wanted = family orelse return ip;
    switch (ip) {
        .ip4 => return if (wanted == .ip4) ip else null,
        .ip6 => |bytes| {
            if (wanted == .ip6) return ip;
            if (std.mem.eql(u8, &bytes, &loopback6)) return .{ .ip4 = .{ 127, 0, 0, 1 } };
            if (std.mem.eql(u8, bytes[0..12], &mapped_prefix)) return .{ .ip4 = bytes[12..16].* };
            return null;
        },
    }
}

fn hostsAddresses(path: []const u8, host: []const u8, family: ?Family, found: *Addresses) void {
    var lines = Lines.open(path) orelse return;
    defer lines.close();
    while (lines.next()) |line| {
        var fields = std.mem.tokenizeAny(u8, line, blank);
        const ip = inFamily(hostsIp(fields.next() orelse continue) orelse continue, family) orelse continue;
        while (fields.next()) |alias| {
            if (!std.ascii.eqlIgnoreCase(alias, host)) continue;
            found.append(ip);
            break;
        }
    }
}

fn sameIp(left: Ip, right: Ip) bool {
    return switch (left) {
        .ip4 => |octets| right == .ip4 and std.mem.eql(u8, &octets, &right.ip4),
        .ip6 => |bytes| right == .ip6 and std.mem.eql(u8, &bytes, &right.ip6),
    };
}

fn hostsName(path: []const u8, address: Ip, buffer: []u8) ?[]const u8 {
    var lines = Lines.open(path) orelse return null;
    defer lines.close();
    while (lines.next()) |line| {
        var fields = std.mem.tokenizeAny(u8, line, blank);
        const ip = hostsIp(fields.next() orelse continue) orelse continue;
        if (!sameIp(ip, address)) continue;
        const canonical = fields.next() orelse continue;
        if (canonical.len > buffer.len) return null;
        @memcpy(buffer[0..canonical.len], canonical);
        return buffer[0..canonical.len];
    }
    return null;
}

fn ask(
    host: []const u8,
    kind: net.dns.RecordType,
    servers: []const net.IpAddress,
    timeout_ms: u32,
    found: *Addresses,
) Status {
    var worst: Status = .try_again;
    var reply: net.dns.Reply = .{};
    for (servers) |server| {
        net.dns.exchange(host, kind, server, timeout_ms, &reply) catch |failure| switch (failure) {
            error.InvalidHostName, error.QueryTooLarge => return .not_found,
            else => continue,
        };
        switch (reply.code() catch continue) {
            0 => {},
            2 => continue,
            3 => return .not_found,
            else => {
                worst = .failed;
                continue;
            },
        }
        var records = reply.records() catch continue;
        const before = found.len;
        while (records.next() catch null) |record| switch (kind) {
            .a => if (record.data.len == 4) found.append(.{ .ip4 = record.data[0..4].* }),
            .aaaa => if (record.data.len == 16) found.append(.{ .ip6 = record.data[0..16].* }),
            .ptr => {},
        };
        return if (found.len != before) .found else .no_data;
    }
    return worst;
}

fn askFamily(
    host: []const u8,
    family: ?Family,
    servers: []const net.IpAddress,
    timeout_ms: u32,
    found: *Addresses,
) Status {
    var status: Status = .not_found;
    if (family != .ip6) status = status.stronger(ask(host, .a, servers, timeout_ms, found));
    if (family != .ip4) status = status.stronger(ask(host, .aaaa, servers, timeout_ms, found));
    return status;
}

fn dnsAddresses(host: []const u8, family: ?Family, options: Options, found: *Addresses) Status {
    if (options.nameservers.len != 0) return askFamily(host, family, options.nameservers, options.timeout_ms, found);
    const config = net.dns.config() catch return .try_again;
    const servers = config.nameservers.slice();
    const absolute = host.len > 1 and host[host.len - 1] == '.';

    var first: ?Status = null;
    if (absolute or std.mem.count(u8, host, ".") >= config.ndots) {
        const status = askFamily(host, family, servers, options.timeout_ms, found);
        if (status == .found) return .found;
        first = status;
    }
    var seen: Status = .not_found;
    if (!absolute) {
        var index: usize = 0;
        search: while (index < config.search_domains.count()) : (index += 1) {
            const domain = config.search_domains.get(index);
            var candidate: [253]u8 = undefined;
            if (host.len + 1 + domain.len > candidate.len) continue;
            @memcpy(candidate[0..host.len], host);
            candidate[host.len] = '.';
            @memcpy(candidate[host.len + 1 ..][0..domain.len], domain);
            const status = askFamily(candidate[0 .. host.len + 1 + domain.len], family, servers, options.timeout_ms, found);
            switch (status) {
                .found => return .found,
                .failed => break :search,
                else => seen = seen.stronger(status),
            }
        }
    }
    if (first) |status| return status;
    const last = askFamily(host, family, servers, options.timeout_ms, found);
    if (last == .found or seen == .not_found) return last;
    return seen;
}

pub fn addresses(host: []const u8, family: ?Family, options: Options, found: *Addresses) Status {
    found.len = 0;
    if (options.hosts_path) |path| hostsAddresses(path, host, family, found);
    if (found.len != 0) return .found;
    return dnsAddresses(host, family, options, found);
}

fn reverseName(address: Ip, buffer: *[73]u8) []const u8 {
    var writer: std.Io.Writer = .fixed(buffer);
    switch (address) {
        .ip4 => |octets| writer.print("{d}.{d}.{d}.{d}.in-addr.arpa", .{ octets[3], octets[2], octets[1], octets[0] }) catch unreachable,
        .ip6 => |bytes| {
            var index: usize = bytes.len;
            while (index != 0) {
                index -= 1;
                writer.print("{x}.{x}.", .{ bytes[index] & 0xf, bytes[index] >> 4 }) catch unreachable;
            }
            writer.writeAll("ip6.arpa") catch unreachable;
        },
    }
    return writer.buffered();
}

fn hostText(candidate: []const u8) bool {
    if (candidate.len == 0) return false;
    var parts = std.mem.splitScalar(u8, candidate, '.');
    while (parts.next()) |label| {
        if (label.len == 0) return false;
        for (label) |byte| {
            if (!std.ascii.isAlphanumeric(byte) and byte != '-' and byte != '_') return false;
        }
    }
    return true;
}

fn dnsName(address: Ip, options: Options, buffer: []u8) ?[]const u8 {
    var question: [73]u8 = undefined;
    const reverse = reverseName(address, &question);
    const config = if (options.nameservers.len != 0) null else net.dns.config() catch return null;
    const servers = if (config) |*found| found.nameservers.slice() else options.nameservers;
    var reply: net.dns.Reply = .{};
    for (servers) |server| {
        net.dns.exchange(reverse, .ptr, server, options.timeout_ms, &reply) catch continue;
        const code = reply.code() catch continue;
        if (code == 2) continue;
        if (code != 0) return null;
        var records = reply.records() catch continue;
        const record = (records.next() catch null) orelse return null;
        const found = records.name(record, buffer) catch return null;
        return if (hostText(found)) found else null;
    }
    return null;
}

pub fn name(address: Ip, options: Options, buffer: []u8) ?[]const u8 {
    if (options.hosts_path) |path| {
        if (hostsName(path, address, buffer)) |found| return found;
    }
    return dnsName(address, options, buffer);
}

pub const services = struct {
    pub const Protocol = enum { tcp, udp };
    pub const default_path = "/etc/services";

    const Entry = struct {
        official: []const u8,
        number: u16,
        aliases: std.mem.TokenIterator(u8, .any),
    };

    fn entry(line: []const u8, protocol: Protocol) ?Entry {
        var fields = std.mem.tokenizeAny(u8, line, blank);
        const official = fields.next() orelse return null;
        const assignment = fields.next() orelse return null;
        const slash = std.mem.indexOfScalar(u8, assignment, '/') orelse return null;
        if (!std.mem.eql(u8, assignment[slash + 1 ..], @tagName(protocol))) return null;
        const number = std.fmt.parseInt(u16, assignment[0..slash], 10) catch return null;
        return .{ .official = official, .number = number, .aliases = fields };
    }

    pub fn port(wanted: []const u8, protocol: Protocol, path: []const u8) ?u16 {
        var lines = Lines.open(path) orelse return null;
        defer lines.close();
        while (lines.next()) |line| {
            var found = entry(line, protocol) orelse continue;
            if (std.mem.eql(u8, found.official, wanted)) return found.number;
            while (found.aliases.next()) |alias| {
                if (std.mem.eql(u8, alias, wanted)) return found.number;
            }
        }
        return null;
    }

    pub fn name(number: u16, protocol: Protocol, path: []const u8, buffer: []u8) ?[]const u8 {
        var lines = Lines.open(path) orelse return null;
        defer lines.close();
        while (lines.next()) |line| {
            const found = entry(line, protocol) orelse continue;
            if (found.number != number) continue;
            if (found.official.len > buffer.len) return null;
            @memcpy(buffer[0..found.official.len], found.official);
            return buffer[0..found.official.len];
        }
        return null;
    }
};

const Prefix = struct {
    bytes: [16]u8,
    bits: u8,
    value: u8,
};

fn prefixOf(comptime head: []const u8, bits: u8, value: u8) Prefix {
    var bytes: [16]u8 = @splat(0);
    @memcpy(bytes[0..head.len], head);
    return .{ .bytes = bytes, .bits = bits, .value = value };
}

const labels = [_]Prefix{
    .{ .bytes = loopback6, .bits = 128, .value = 0 },
    prefixOf(&.{ 0x20, 0x02 }, 16, 2),
    prefixOf(&.{}, 96, 3),
    .{ .bytes = mapped_prefix ++ [4]u8{ 0, 0, 0, 0 }, .bits = 96, .value = 4 },
    prefixOf(&.{ 0xfe, 0xc0 }, 10, 5),
    prefixOf(&.{0xfc}, 7, 6),
    prefixOf(&.{ 0x20, 0x01, 0, 0 }, 32, 7),
    prefixOf(&.{}, 0, 1),
};

const precedences = [_]Prefix{
    .{ .bytes = loopback6, .bits = 128, .value = 50 },
    prefixOf(&.{ 0x20, 0x02 }, 16, 30),
    prefixOf(&.{}, 96, 20),
    .{ .bytes = mapped_prefix ++ [4]u8{ 0, 0, 0, 0 }, .bits = 96, .value = 10 },
    prefixOf(&.{}, 0, 40),
};

fn widened(ip: Ip) [16]u8 {
    return switch (ip) {
        .ip4 => |octets| mapped_prefix ++ octets,
        .ip6 => |bytes| bytes,
    };
}

fn classify(table: []const Prefix, ip: Ip) u8 {
    const bytes = widened(ip);
    for (table) |prefix| {
        const whole = prefix.bits / 8;
        if (!std.mem.eql(u8, bytes[0..whole], prefix.bytes[0..whole])) continue;
        const partial: u3 = @intCast(prefix.bits % 8);
        if (partial != 0) {
            const mask = @as(u8, 0xff) << @intCast(8 - @as(u4, partial));
            if ((bytes[whole] ^ prefix.bytes[whole]) & mask != 0) continue;
        }
        return prefix.value;
    }
    unreachable;
}

fn scopeOf(ip: Ip) u8 {
    switch (ip) {
        .ip4 => |octets| {
            if (octets[0] == 169 and octets[1] == 254) return 2;
            if (octets[0] == 127) return 2;
            return 14;
        },
        .ip6 => |bytes| {
            if (bytes[0] == 0xff) return bytes[1] & 0xf;
            if (bytes[0] == 0xfe and bytes[1] & 0xc0 == 0x80) return 2;
            if (std.mem.eql(u8, &bytes, &loopback6)) return 2;
            if (bytes[0] == 0xfe and bytes[1] & 0xc0 == 0xc0) return 5;
            return 14;
        },
    }
}

fn sourceFor(destination: Ip) ?Ip {
    const target: net.IpAddress = switch (destination) {
        .ip4 => |octets| .{ .ip4 = net.ip4Address(octets, 0) },
        .ip6 => |bytes| .{ .ip6 = net.ip6Address(bytes, 0) },
    };
    const descriptor = switch (socket.open(socket.familyOf(target), .datagram)) {
        .value => |opened| opened,
        .code => return null,
    };
    defer socket.close(descriptor);
    if (socket.connect(descriptor, target) != null) return null;
    return switch (socket.localAddress(descriptor)) {
        .value => |local| switch (local) {
            .ip4 => |ip4| .{ .ip4 = @bitCast(ip4.addr) },
            .ip6 => |ip6| .{ .ip6 = ip6.addr },
        },
        .code => null,
    };
}

const Ranked = struct {
    destination: Ip,
    source: ?Ip,
    prefix: u8,
};

fn highestBit(word: u32) u8 {
    return @intCast(32 - @clz(word));
}

fn precedes(_: void, left: Ranked, right: Ranked) bool {
    const left_source = left.source orelse return false;
    const right_source = right.source orelse return true;

    const left_scope = scopeOf(left.destination);
    const right_scope = scopeOf(right.destination);
    const left_scoped = left_scope == scopeOf(left_source);
    const right_scoped = right_scope == scopeOf(right_source);
    if (left_scoped != right_scoped) return left_scoped;

    const left_labelled = classify(&labels, left.destination) == classify(&labels, left_source);
    const right_labelled = classify(&labels, right.destination) == classify(&labels, right_source);
    if (left_labelled != right_labelled) return left_labelled;

    const left_precedence = classify(&precedences, left.destination);
    const right_precedence = classify(&precedences, right.destination);
    if (left_precedence != right_precedence) return left_precedence > right_precedence;

    if (left_scope != right_scope) return left_scope < right_scope;

    var left_bit: u8 = 0;
    var right_bit: u8 = 0;
    if (left.destination == .ip4 and right.destination == .ip4) {
        if (left_source != .ip4 or right_source != .ip4) return false;
        left_bit = sharedSubnetBit(left.destination.ip4, left_source.ip4, left.prefix);
        right_bit = sharedSubnetBit(right.destination.ip4, right_source.ip4, right.prefix);
    } else if (left.destination == .ip6 and right.destination == .ip6) {
        if (left_source != .ip6 or right_source != .ip6) return false;
        var word: usize = 0;
        while (word < 4) : (word += 1) {
            const range = word * 4;
            const left_differs = !std.mem.eql(u8, left.destination.ip6[range..][0..4], left_source.ip6[range..][0..4]);
            const right_differs = !std.mem.eql(u8, right.destination.ip6[range..][0..4], right_source.ip6[range..][0..4]);
            if (!left_differs and !right_differs) continue;
            left_bit = highestBit(std.mem.readInt(u32, left.destination.ip6[range..][0..4], .big) ^
                std.mem.readInt(u32, left_source.ip6[range..][0..4], .big));
            right_bit = highestBit(std.mem.readInt(u32, right.destination.ip6[range..][0..4], .big) ^
                std.mem.readInt(u32, right_source.ip6[range..][0..4], .big));
            break;
        }
    }
    return left_bit > right_bit;
}

fn sharedSubnetBit(destination: [4]u8, source: [4]u8, prefix: u8) u8 {
    const target = std.mem.readInt(u32, &destination, .big);
    const origin = std.mem.readInt(u32, &source, .big);
    const mask: u32 = if (prefix == 0 or prefix >= 32) 0xffff_ffff else @as(u32, 0xffff_ffff) << @intCast(32 - prefix);
    return if (target & mask == origin & mask) highestBit(target ^ origin) else 0;
}

pub fn order(allocator: std.mem.Allocator, list: []Ip) void {
    if (list.len < 2 or list.len > Addresses.capacity) return;
    const local: []const interfaces.Entry = interfaces.addresses(allocator) catch &.{};
    defer allocator.free(local);

    var ranked: [Addresses.capacity]Ranked = undefined;
    for (list, ranked[0..list.len]) |destination, *slot| {
        slot.* = .{ .destination = destination, .source = sourceFor(destination), .prefix = 0 };
        const source = slot.source orelse continue;
        const owner: Ip = if (source == .ip4 and source.ip4[0] == 127) .{ .ip4 = .{ 127, 0, 0, 1 } } else source;
        for (local) |candidate| {
            if (!sameIp(candidate.address, owner)) continue;
            slot.prefix = candidate.prefix;
            break;
        }
    }
    std.sort.insertion(Ranked, ranked[0..list.len], {}, precedes);
    for (list, ranked[0..list.len]) |*slot, entry| slot.* = entry.destination;
}

fn scratchFile(directory: *std.testing.TmpDir, comptime leaf: []const u8, contents: []const u8, buffer: []u8) ![]const u8 {
    if (comptime builtin.os.tag != .linux) return error.SkipZigTest;
    try directory.dir.writeFile(std.Options.debug_io, .{ .sub_path = leaf, .data = contents });
    return std.fmt.bufPrint(buffer, "/proc/self/fd/{d}/{s}", .{ directory.dir.handle, leaf });
}
