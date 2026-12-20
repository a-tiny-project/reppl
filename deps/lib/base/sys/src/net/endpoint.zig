const std = @import("std");
const literal = @import("text.zig");

pub const port_text_bytes_max: usize = 5;
pub const ip4_text_bytes_max: usize = literal.ip4_text_max + 1 + port_text_bytes_max;
pub const ip6_text_bytes_max: usize = 1 + literal.ip6_text_max + 2 + port_text_bytes_max;
pub const text_bytes_max: usize = ip6_text_bytes_max;

pub const ParseError = error{
    InvalidAddress,
    InvalidPort,
};

pub const FormatError = error{OutputTooSmall};

pub const Ip4 = struct {
    addr: [4]u8,
    port: u16,

    pub fn eql(left: Ip4, right: Ip4) bool {
        return left.port == right.port and std.mem.eql(u8, &left.addr, &right.addr);
    }

    pub fn sameAddress(left: Ip4, right: Ip4) bool {
        return std.mem.eql(u8, &left.addr, &right.addr);
    }

    pub fn isUnspecified(self: Ip4) bool {
        return std.mem.allEqual(u8, &self.addr, 0);
    }

    pub fn withPort(self: Ip4, next_port: u16) Ip4 {
        return .{ .addr = self.addr, .port = next_port };
    }

    pub fn format(self: Ip4, output: []u8) FormatError![]const u8 {
        var host_buf: [literal.ip4_text_max]u8 = undefined;
        const host = literal.formatIp4(self.addr, &host_buf);
        return std.fmt.bufPrint(output, "{s}:{d}", .{ host, self.port }) catch error.OutputTooSmall;
    }
};

pub const Ip6 = struct {
    addr: [16]u8,
    port: u16,

    pub fn eql(left: Ip6, right: Ip6) bool {
        return left.port == right.port and std.mem.eql(u8, &left.addr, &right.addr);
    }

    pub fn sameAddress(left: Ip6, right: Ip6) bool {
        return std.mem.eql(u8, &left.addr, &right.addr);
    }

    pub fn isUnspecified(self: Ip6) bool {
        return std.mem.allEqual(u8, &self.addr, 0);
    }

    pub fn withPort(self: Ip6, next_port: u16) Ip6 {
        return .{ .addr = self.addr, .port = next_port };
    }

    pub fn format(self: Ip6, output: []u8) FormatError![]const u8 {
        var host_buf: [literal.ip6_text_max]u8 = undefined;
        const host = literal.formatIp6(self.addr, &host_buf);
        return std.fmt.bufPrint(output, "[{s}]:{d}", .{ host, self.port }) catch error.OutputTooSmall;
    }
};

pub const Ip = union(enum) {
    v4: Ip4,
    v6: Ip6,

    pub fn port(self: Ip) u16 {
        return switch (self) {
            inline else => |value| value.port,
        };
    }

    pub fn eql(left: Ip, right: Ip) bool {
        return left.sameAddress(right) and left.port() == right.port();
    }

    pub fn sameAddress(left: Ip, right: Ip) bool {
        return switch (left) {
            .v4 => |value| right == .v4 and value.sameAddress(right.v4),
            .v6 => |value| right == .v6 and value.sameAddress(right.v6),
        };
    }

    pub fn isUnspecified(self: Ip) bool {
        return switch (self) {
            inline else => |value| value.isUnspecified(),
        };
    }

    pub fn wildcard(self: Ip) Ip {
        return switch (self) {
            .v4 => .{ .v4 = .{ .addr = @splat(0), .port = 0 } },
            .v6 => .{ .v6 = .{ .addr = @splat(0), .port = 0 } },
        };
    }

    pub fn withPort(self: Ip, next_port: u16) Ip {
        return switch (self) {
            .v4 => |value| .{ .v4 = value.withPort(next_port) },
            .v6 => |value| .{ .v6 = value.withPort(next_port) },
        };
    }

    pub fn format(self: Ip, output: []u8) FormatError![]const u8 {
        return switch (self) {
            inline else => |value| value.format(output),
        };
    }

    pub fn parse(source: []const u8) ParseError!Ip {
        if (std.mem.startsWith(u8, source, "[")) {
            const close = std.mem.indexOfScalar(u8, source, ']') orelse
                return error.InvalidAddress;
            if (close == 1) return error.InvalidAddress;
            const suffix = source[close + 1 ..];
            if (suffix.len < 2 or suffix[0] != ':') return error.InvalidAddress;
            const parsed_port = try parsePort(suffix[1..]);
            const host = source[1..close];
            if (std.mem.indexOfScalar(u8, host, '%') != null) return error.InvalidAddress;
            const addr = literal.parseIp6(host) orelse return error.InvalidAddress;
            return .{ .v6 = .{ .addr = addr, .port = parsed_port } };
        }
        const separator = std.mem.lastIndexOfScalar(u8, source, ':') orelse
            return error.InvalidAddress;
        const parsed_port = try parsePort(source[separator + 1 ..]);
        const addr = literal.parseIp4(source[0..separator]) orelse return error.InvalidAddress;
        return .{ .v4 = .{ .addr = addr, .port = parsed_port } };
    }
};

pub fn parsePort(source: []const u8) error{InvalidPort}!u16 {
    if (source.len == 0 or source.len > port_text_bytes_max) return error.InvalidPort;
    if (source.len > 1 and source[0] == '0') return error.InvalidPort;
    for (source) |byte| {
        if (!std.ascii.isDigit(byte)) return error.InvalidPort;
    }
    return std.fmt.parseUnsigned(u16, source, 10) catch |err| switch (err) {
        error.Overflow => return error.InvalidPort,
        error.InvalidCharacter => unreachable,
    };
}
