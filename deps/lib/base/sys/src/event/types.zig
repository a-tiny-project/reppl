const std = @import("std");
const allocator_mod = @import("../mem/allocator.zig");
const net = @import("../net/ops.zig");
const time = @import("../time/time.zig");

pub const AcceptError = error{
    Canceled,
    Again,
    Unexpected,
};

pub const CloseError = error{
    Canceled,
    Unexpected,
};

pub const PollError = error{
    Canceled,
    Unexpected,
};

pub const ReadError = error{
    EOF,
    Canceled,
    ConnectionResetByPeer,
    Unexpected,
};

pub const RecvError = error{
    Canceled,
    ConnectionResetByPeer,
    Unexpected,
};

pub const SendError = error{
    Canceled,
    BrokenPipe,
    ConnectionResetByPeer,
    MessageTooLarge,
    HostUnreachable,
    NetworkUnreachable,
    AccessDenied,
    Unexpected,
};

pub const WriteError = error{
    Canceled,
    BrokenPipe,
    ConnectionResetByPeer,
    Unexpected,
};

pub const Datagram = struct {
    address: net.IpAddress,
    bytes: usize,
    truncated: bool,
};

pub const Options = struct {
    entries: u32 = 256,
    allocator: std.mem.Allocator = allocator_mod.processAllocator(),
    awake_clock: time.AwakeClock = .system(),
};

pub const RunMode = enum {
    no_wait,
    once,
    until_done,
};

pub const CallbackAction = enum {
    disarm,
    rearm,
};

pub const PollEvent = enum {
    read,
    write,
};

pub const ReadBuffer = union(enum) {
    slice: []u8,
    array: [32]u8,
};

pub const WriteBuffer = union(enum) {
    slice: []const u8,
    array: struct {
        array: [32]u8,
        len: usize,
    },
};
