const std = @import("std");
const types = @import("types.zig");
const backend = @import("loop.zig");

const errno = @import("../rt/errno.zig");
const fd = @import("../fs/fd.zig");
const signals = @import("../process/signal.zig");
const thread = @import("../sync/thread.zig");
const Loop = backend.Loop;
const Completion = backend.Completion;
const File = backend.File;

const number_end = 65;
const station_count = 8;
const closed: fd.Descriptor = -1;

const Station = struct {
    loop: ?*Loop = null,
    watchers: usize = 0,
    read_end: fd.Descriptor = closed,
    write_end: std.atomic.Value(fd.Descriptor) = .init(closed),
};

const Installed = struct {
    watchers: usize = 0,
    previous: signals.SignalAction = undefined,
};

var guard: thread.Mutex = .{};
var stations: [station_count]Station = @splat(.{});
var installed: [number_end]Installed = @splat(.{});
var deliveries: [number_end]std.atomic.Value(u32) = @splat(.init(0));

fn deliver(signal: signals.RawSignal) callconv(.c) void {
    const saved = errno.currentHostInterop();
    defer errno.setHostInterop(saved);
    const number: usize = @intCast(@backingInt(signal));
    if (number >= number_end) return;
    _ = deliveries[number].fetchAdd(1, .seq_cst);
    for (&stations) |*station| {
        const write_end = station.write_end.load(.seq_cst);
        if (write_end == closed) continue;
        _ = fd.write(write_end, &.{1}) catch {};
    }
}

fn stationOf(loop: *Loop) Signal.StartError!*Station {
    var vacant: ?*Station = null;
    for (&stations) |*station| {
        if (station.loop == loop) return station;
        if (station.loop == null and vacant == null) vacant = station;
    }
    const station = vacant orelse return error.SystemResources;
    if (station.read_end == closed) {
        const ends = fd.pipeWithOptions(.{ .close_on_exec = true, .nonblocking = true }) catch
            return error.SystemResources;
        station.read_end = ends[0];
        station.write_end.store(ends[1], .seq_cst);
    }
    station.loop = loop;
    return station;
}

fn drain(read_end: fd.Descriptor) void {
    var buffer: [64]u8 = undefined;
    while (true) {
        const count = fd.read(read_end, &buffer) catch return;
        if (count < buffer.len) return;
    }
}

fn watchable(number: u8) bool {
    if (number == 0 or number >= number_end) return false;
    const signal: signals.RawSignal = @fromBackingInt(@intCast(number));
    return signal != .KILL and signal != .STOP;
}

pub const Signal = struct {
    number: u8,
    seen: u32 = 0,
    station: ?*Station = null,
    userdata: ?*anyopaque = null,

    pub const StartError = error{ InvalidSignal, SystemResources, UnsupportedPlatform };
    pub const WaitError = types.PollError;

    pub fn init(number: u8) Signal {
        return .{ .number = number };
    }

    pub fn wait(
        self: *Signal,
        loop: *Loop,
        completion: *Completion,
        comptime Userdata: type,
        userdata: ?*Userdata,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            result: WaitError!void,
        ) types.CallbackAction,
    ) StartError!void {
        if (!watchable(self.number)) return error.InvalidSignal;
        {
            guard.lock();
            defer guard.unlock();
            const station = try stationOf(loop);
            if (self.station == null) {
                const record = &installed[self.number];
                if (record.watchers == 0) {
                    const action = signals.handlerAction(deliver, .{ .restart = true });
                    signals.installAction(@fromBackingInt(@intCast(self.number)), &action, &record.previous) catch |failure|
                        return switch (failure) {
                            error.UnsupportedPlatform => error.UnsupportedPlatform,
                            error.InvalidSignal, error.ActionFailed => error.InvalidSignal,
                        };
                }
                record.watchers += 1;
                station.watchers += 1;
                self.station = station;
            }
            std.debug.assert(self.station == station);
        }
        self.seen = deliveries[self.number].load(.seq_cst);
        self.userdata = userdata;
        File.initFd(self.station.?.read_end).poll(loop, completion, .read, Signal, self, Relay(Userdata, cb).ready);
    }

    pub fn stop(self: *Signal, loop: *Loop, completion: *Completion) void {
        loop.disarm(completion);
        self.unwatch();
    }

    fn unwatch(self: *Signal) void {
        guard.lock();
        defer guard.unlock();
        const station = self.station orelse return;
        self.station = null;
        station.watchers -= 1;
        if (station.watchers == 0) station.loop = null;
        const record = &installed[self.number];
        record.watchers -= 1;
        if (record.watchers != 0) return;
        signals.installAction(@fromBackingInt(@intCast(self.number)), &record.previous, null) catch {};
    }

    fn Relay(
        comptime Userdata: type,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            result: WaitError!void,
        ) types.CallbackAction,
    ) type {
        return struct {
            fn ready(
                watcher: ?*Signal,
                loop: *Loop,
                completion: *Completion,
                _: File,
                result: types.PollError!types.PollEvent,
            ) types.CallbackAction {
                const self = watcher.?;
                const context: ?*Userdata = @ptrCast(@alignCast(self.userdata));
                if (result) |_| {
                    drain(self.station.?.read_end);
                    const count = deliveries[self.number].load(.seq_cst);
                    if (count == self.seen) return .rearm;
                    self.seen = count;
                    return cb(context, loop, completion, {});
                } else |failure| {
                    return cb(context, loop, completion, failure);
                }
            }
        };
    }
};

const Caught = struct {
    watcher: *Signal,
    count: usize = 0,
    limit: usize,

    fn callback(
        caught: ?*Caught,
        loop: *Loop,
        completion: *Completion,
        result: Signal.WaitError!void,
    ) types.CallbackAction {
        const self = caught.?;
        if (result) |_| self.count += 1 else |_| self.count = self.limit;
        if (self.count < self.limit) return .rearm;
        self.watcher.stop(loop, completion);
        return .disarm;
    }
};
