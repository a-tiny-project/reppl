const std = @import("std");

pub const ip4_text_max = 15;
pub const ip6_text_max = 45;

pub fn parseIp4(text: []const u8) ?[4]u8 {
    var octets: [4]u8 = @splat(0);
    var count: usize = 0;
    var in_octet = false;
    for (text) |byte| {
        if (byte >= '0' and byte <= '9') {
            if (in_octet) {
                if (octets[count - 1] == 0) return null;
            } else {
                if (count == octets.len) return null;
                count += 1;
                in_octet = true;
            }
            const widened = @as(u16, octets[count - 1]) * 10 + (byte - '0');
            if (widened > 255) return null;
            octets[count - 1] = @intCast(widened);
        } else if (byte == '.' and in_octet) {
            if (count == octets.len) return null;
            in_octet = false;
        } else return null;
    }
    if (count != octets.len or !in_octet) return null;
    return octets;
}

fn hexDigit(byte: u8) ?u4 {
    return switch (byte) {
        '0'...'9' => @intCast(byte - '0'),
        'a'...'f' => @intCast(byte - 'a' + 10),
        'A'...'F' => @intCast(byte - 'A' + 10),
        else => null,
    };
}

pub fn parseIp6(text: []const u8) ?[16]u8 {
    const scope = std.mem.indexOfScalar(u8, text, '%');
    if (scope) |index| if (index > ip6_text_max) return null;
    const source = text[0 .. scope orelse text.len];

    var bytes: [16]u8 = @splat(0);
    var filled: usize = 0;
    var gap: ?usize = null;
    var position: usize = 0;
    if (source.len != 0 and source[0] == ':') {
        if (source.len < 2 or source[1] != ':') return null;
        position = 1;
    }
    var group_start = position;
    var digits: usize = 0;
    var group: u16 = 0;
    while (position < source.len) {
        const byte = source[position];
        position += 1;
        if (hexDigit(byte)) |digit| {
            digits += 1;
            if (digits > 4) return null;
            group = (group << 4) | digit;
            continue;
        }
        if (byte == ':') {
            group_start = position;
            if (digits == 0) {
                if (gap != null) return null;
                gap = filled;
                continue;
            }
            if (position == source.len) return null;
            if (filled + 2 > bytes.len) return null;
            std.mem.writeInt(u16, bytes[filled..][0..2], group, .big);
            filled += 2;
            digits = 0;
            group = 0;
            continue;
        }
        if (byte == '.' and filled + 4 <= bytes.len) {
            const tail = parseIp4(source[group_start..]) orelse return null;
            @memcpy(bytes[filled..][0..4], &tail);
            filled += 4;
            digits = 0;
            break;
        }
        return null;
    }
    if (digits != 0) {
        if (filled + 2 > bytes.len) return null;
        std.mem.writeInt(u16, bytes[filled..][0..2], group, .big);
        filled += 2;
    }
    if (gap) |start| {
        if (filled == bytes.len) return null;
        const moved = filled - start;
        std.mem.copyBackwards(u8, bytes[bytes.len - moved ..], bytes[start..filled]);
        @memset(bytes[start .. bytes.len - moved], 0);
        filled = bytes.len;
    }
    if (filled != bytes.len) return null;
    return bytes;
}

pub fn formatIp4(octets: [4]u8, buffer: *[ip4_text_max]u8) []const u8 {
    return std.fmt.bufPrint(buffer, "{d}.{d}.{d}.{d}", .{ octets[0], octets[1], octets[2], octets[3] }) catch unreachable;
}

pub fn formatIp6(bytes: [16]u8, buffer: *[ip6_text_max]u8) []const u8 {
    var groups: [8]u16 = undefined;
    for (&groups, 0..) |*group, index| group.* = std.mem.readInt(u16, bytes[2 * index ..][0..2], .big);

    var best_start: usize = 0;
    var best_len: usize = 0;
    var index: usize = 0;
    while (index < groups.len) {
        if (groups[index] != 0) {
            index += 1;
            continue;
        }
        const start = index;
        while (index < groups.len and groups[index] == 0) index += 1;
        if (index - start > best_len) {
            best_start = start;
            best_len = index - start;
        }
    }
    if (best_len < 2) best_len = 0;

    const embeds_ip4 = best_len != 0 and best_start == 0 and
        (best_len == 6 or (best_len == 7 and groups[7] != 1) or (best_len == 5 and groups[5] == 0xffff));

    var writer: std.Io.Writer = .fixed(buffer);
    index = 0;
    while (index < groups.len) : (index += 1) {
        if (best_len != 0 and index >= best_start and index < best_start + best_len) {
            if (index == best_start) writer.writeByte(':') catch unreachable;
            continue;
        }
        if (index != 0) writer.writeByte(':') catch unreachable;
        if (index == 6 and embeds_ip4) {
            var tail: [ip4_text_max]u8 = undefined;
            writer.writeAll(formatIp4(bytes[12..16].*, &tail)) catch unreachable;
            break;
        }
        writer.print("{x}", .{groups[index]}) catch unreachable;
    }
    if (best_len != 0 and best_start + best_len == groups.len) writer.writeByte(':') catch unreachable;
    return writer.buffered();
}

fn expectIp6(text: []const u8, expected: ?[]const u8) !void {
    const parsed = parseIp6(text) orelse {
        try std.testing.expect(expected == null);
        return;
    };
    var buffer: [ip6_text_max]u8 = undefined;
    try std.testing.expectEqualStrings(expected orelse return error.TestUnexpectedResult, formatIp6(parsed, &buffer));
}
