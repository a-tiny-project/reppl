const std = @import("std");

fn ChannelSink(comptime Event: type) type {
    return struct {
        context: *anyopaque,
        record: *const fn (context: *anyopaque, event: Event) void,
    };
}

fn ChannelSession(comptime Event: type) type {
    return struct {
        sink: ?*const Owner.Sink = null,
        active: bool = false,

        const Self: type = @This();
        const Owner: type = Channel(Event);

        pub fn deinit(self: *Self) void {
            std.debug.assert(Owner.callback_depth == 0);
            std.debug.assert(self.active);
            const address = @intFromPtr(self.sink.?);
            const previous = Owner.active_sink.cmpxchgStrong(
                address,
                0,
                .seq_cst,
                .seq_cst,
            );
            std.debug.assert(previous == null);
            while (Owner.active_operations.load(.seq_cst) != 0) {
                std.atomic.spinLoopHint();
            }
            self.active = false;
            self.sink = null;
        }
    };
}

fn ChannelSuppression(comptime Event: type) type {
    return struct {
        active: bool = true,

        const Self: type = @This();
        const Owner: type = Channel(Event);

        pub fn deinit(self: *Self) void {
            if (!self.active) return;
            std.debug.assert(Owner.callback_depth > 0);
            Owner.callback_depth -= 1;
            self.active = false;
        }
    };
}

pub fn Channel(comptime Event: type) type {
    return struct {
        pub const Sink: type = ChannelSink(Event);
        pub const Session: type = ChannelSession(Event);
        pub const Suppression: type = ChannelSuppression(Event);

        var active_sink = std.atomic.Value(usize).init(0);
        var active_operations = std.atomic.Value(usize).init(0);
        threadlocal var callback_depth: u8 = 0;

        pub fn install(sink: *const Sink) error{AlreadyInstalled}!Session {
            std.debug.assert(callback_depth == 0);
            const address = @intFromPtr(sink);
            std.debug.assert(address != 0);
            const claimed = active_sink.cmpxchgStrong(0, address, .acq_rel, .acquire);
            if (claimed != null) return error.AlreadyInstalled;
            return .{ .sink = sink, .active = true };
        }

        pub inline fn suppress() Suppression {
            std.debug.assert(callback_depth < std.math.maxInt(u8));
            callback_depth += 1;
            return .{};
        }

        pub inline fn suppressed() bool {
            return callback_depth != 0;
        }

        pub inline fn acquire() ?*const Sink {
            if (callback_depth != 0) return null;
            if (active_sink.load(.monotonic) == 0) return null;
            const held = active_operations.fetchAdd(1, .seq_cst);
            std.debug.assert(held < std.math.maxInt(usize));
            const sink_address = active_sink.load(.seq_cst);
            if (sink_address == 0) {
                release();
                return null;
            }
            return @ptrFromInt(sink_address);
        }

        pub inline fn deliver(sink: *const Sink, event: Event) void {
            std.debug.assert(callback_depth < std.math.maxInt(u8));
            callback_depth += 1;
            sink.record(sink.context, event);
            callback_depth -= 1;
        }

        pub inline fn release() void {
            const held = active_operations.fetchSub(1, .release);
            std.debug.assert(held > 0);
        }

        pub inline fn record(event: Event) void {
            const sink = acquire() orelse return;
            deliver(sink, event);
            release();
        }
    };
}
