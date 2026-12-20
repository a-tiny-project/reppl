const std = @import("std");
const gpu = @import("../root.zig");

/// Distinct bytes expose prefix substitution, truncation and guard overwrites.
pub fn expectRangedReads(handle: gpu.BackendHandle) !void {
    const source = [_]u8{ 3, 17, 29, 43, 61, 79, 101, 127, 151 };
    const buffer = try handle.allocateBuffer(.{
        .byte_size = source.len,
        .alignment = 256,
    });
    defer handle.destroyObject(buffer.id);
    try handle.writeBuffer(.{ .handle = buffer, .bytes = &source });

    // Exhaust every valid and overflowing range, including empty reads at EOF.
    for (0..source.len + 2) |offset| {
        for (0..source.len + 2) |len| {
            var destination: [source.len + 3]u8 = @splat(0xcc);
            const bytes = destination[1..][0..len];
            const request = gpu.BufferReadRequest{
                .handle = buffer,
                .byte_offset = offset,
                .bytes = bytes,
            };
            if (offset > source.len or len > source.len - offset) {
                try std.testing.expectError(
                    error.BufferSpanOutOfBounds,
                    handle.readBuffer(request),
                );
                const unchanged: [source.len + 3]u8 = @splat(0xcc);
                try std.testing.expectEqualSlices(u8, &unchanged, &destination);
            } else {
                try handle.readBuffer(request);
                try std.testing.expectEqualSlices(u8, source[offset..][0..len], bytes);
                try std.testing.expectEqual(@as(u8, 0xcc), destination[0]);
                for (destination[1 + len ..]) |byte| {
                    try std.testing.expectEqual(@as(u8, 0xcc), byte);
                }
            }
        }
    }
    var prefix: [3]u8 = undefined;
    try handle.readBuffer(.{ .handle = buffer, .bytes = &prefix });
    try std.testing.expectEqualSlices(u8, source[0..prefix.len], &prefix);
    try std.testing.expectError(error.BufferSpanOutOfBounds, handle.readBuffer(.{
        .handle = buffer,
        .byte_offset = std.math.maxInt(usize),
        .bytes = &prefix,
    }));
    var forged = buffer;
    forged.byte_size += 1;
    try std.testing.expectError(error.BufferSpanOutOfBounds, handle.readBuffer(.{
        .handle = forged,
        .bytes = &prefix,
    }));
    forged.byte_size = buffer.byte_size - 1;
    try std.testing.expectError(error.BufferSpanOutOfBounds, handle.readBuffer(.{
        .handle = forged,
        .bytes = &prefix,
    }));
}
