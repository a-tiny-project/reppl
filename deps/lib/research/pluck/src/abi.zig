const std = @import("std");
const builtin = @import("builtin");
const certify = @import("certify.zig");

pub const Status = enum(i32) {
    certified = 0,
    refused = 1,
    short = 2,
    memory = 3,
};

pub fn certifyBytes(
    request: [*]const u8,
    request_length: usize,
    answer: [*]u8,
    answer_capacity: usize,
    needed: *usize,
) callconv(.c) i32 {
    needed.* = 0;
    const backing_allocator = if (builtin.cpu.arch.isWasm())
        std.heap.wasm_allocator
    else
        std.heap.page_allocator;
    var arena = std.heap.ArenaAllocator.init(backing_allocator);
    defer arena.deinit();
    const produced = produce(arena.allocator(), request[0..request_length]) catch
        return @backingInt(Status.memory);
    needed.* = produced.text.len;
    if (produced.text.len > answer_capacity) return @backingInt(Status.short);
    @memcpy(answer[0..produced.text.len], produced.text);
    return @backingInt(produced.status);
}

const Produced = struct {
    status: Status,
    text: []const u8,
};

fn produce(allocator: std.mem.Allocator, request: []const u8) !Produced {
    var certificate = std.Io.Writer.Allocating.init(allocator);
    var refusal = std.Io.Writer.Allocating.init(allocator);
    const outcome = certify.compile(allocator, request, .strict, .{}, &certificate.writer) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        try refusal.writer.print("the request was refused: {s}", .{@errorName(err)});
        return .{ .status = .refused, .text = refusal.written() };
    };
    switch (outcome) {
        .success => return .{ .status = .certified, .text = certificate.written() },
        .overflow => |overflow| {
            try refusal.writer.print(
                "capacity {s} is {d}; {d} in use, {d} requested",
                .{ @tagName(overflow.capacity), overflow.limit, overflow.used, overflow.requested },
            );
            return .{ .status = .refused, .text = refusal.written() };
        },
    }
}
