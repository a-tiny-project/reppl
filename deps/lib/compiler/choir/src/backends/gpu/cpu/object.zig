const std = @import("std");
const alloc_arena = @import("alloc_arena");
const choir = struct {
    pub const backends = @import("../../root.zig");
    pub const ir = @import("core");
};
const stage = @import("stage.zig");

const ir = choir.ir;
const cpu = choir.backends.cpu;

pub const Error = error{ OutOfMemory, UnsupportedOperation };

pub const machine = cpu.image.x86_64_linux;

pub fn hostObject(allocator: std.mem.Allocator, host: *ir.Operation, refusal: ?*stage.Refusal) Error![]u8 {
    var held = alloc_arena.Arena.init(allocator);
    defer held.deinit();
    const arena = held.allocator();
    if (try cpu.route.prepare(allocator, arena, host)) |refused| return declined(refusal, refused.operation);
    var through = cpu.route.Route(machine).ofModule(allocator, arena, host, null) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return declined(refusal, null),
    };
    defer through.deinit();
    const whole = try cpu.object.ofRoute(machine, .elf, allocator, arena, &through);
    switch (whole) {
        .refused => |module| return declined(refusal, module.operation),
        .object => |built| {
            if (built.declined.len != 0) return declined(refusal, built.declined[0].operation);
            return allocator.dupe(u8, built.bytes);
        },
    }
}

fn declined(refusal: ?*stage.Refusal, operation: ?[]const u8) error{UnsupportedOperation} {
    if (refusal) |why| why.operation = operation orelse "cpu route";
    return error.UnsupportedOperation;
}
