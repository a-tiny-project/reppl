const std = @import("std");
const types = @import("types.zig");

const fd = @import("../fs/fd.zig");
const net = @import("../net/ops.zig");
const descriptor_poll = @import("poll.zig");
const time = @import("../time/time.zig");

pub const AcceptError = types.AcceptError;
pub const CallbackAction = types.CallbackAction;
pub const CloseError = types.CloseError;
pub const Datagram = types.Datagram;
pub const Options = types.Options;
pub const PollError = types.PollError;
pub const PollEvent = types.PollEvent;
pub const ReadBuffer = types.ReadBuffer;
pub const ReadError = types.ReadError;
pub const RecvError = types.RecvError;
pub const RunMode = types.RunMode;
pub const SendError = types.SendError;
pub const WriteBuffer = types.WriteBuffer;
pub const WriteError = types.WriteError;

const Callback = *const fn (?*anyopaque, *Loop, *Completion, Result) CallbackAction;

const Result = union(enum) {
    async_wait: Async.WaitError!void,
    timer: Timer.RunError!void,
    tcp_accept: AcceptError!TCP,
    tcp_read: struct {
        socket: TCP,
        buffer: ReadBuffer,
        result: ReadError!usize,
    },
    tcp_write: struct {
        socket: TCP,
        buffer: WriteBuffer,
        result: WriteError!usize,
    },
    udp_recv_from: struct {
        socket: UDP,
        buffer: ReadBuffer,
        result: RecvError!Datagram,
    },
    udp_send_to: struct {
        socket: UDP,
        buffer: WriteBuffer,
        result: SendError!usize,
    },
    tcp_close: struct {
        socket: TCP,
        result: CloseError!void,
    },
    file_poll: struct {
        file: File,
        result: PollError!PollEvent,
    },
};

const Operation = union(enum) {
    none,
    async_wait: Async,
    timer: TimerState,
    tcp_accept: TCP,
    tcp_read: TcpReadState,
    tcp_write: TcpWriteState,
    udp_recv_from: UdpRecvFromState,
    udp_send_to: UdpSendToState,
    file_poll: FilePollState,

    fn descriptor(self: Operation) ?fd.Descriptor {
        return switch (self) {
            .none, .timer => null,
            .async_wait => |async_watcher| async_watcher.read_fd,
            .tcp_accept => |socket| socket.fd,
            .tcp_read => |state| state.socket.fd,
            .tcp_write => |state| state.socket.fd,
            .udp_recv_from => |state| state.socket.fd,
            .udp_send_to => |state| state.socket.fd,
            .file_poll => |state| state.file.fd,
        };
    }

    fn events(self: Operation) i16 {
        return switch (self) {
            .tcp_write, .udp_send_to => descriptor_poll.Event.output,
            .file_poll => |state| switch (state.event) {
                .read => descriptor_poll.Event.input,
                .write => descriptor_poll.Event.output,
            },
            else => descriptor_poll.Event.input,
        };
    }
};

const TimerState = struct {
    deadline: time.AwakeInstant,
    repeat: ?Timer.Repeat,
    sequence: u64 = 0,
};

const TcpReadState = struct {
    socket: TCP,
    buffer: ReadBuffer,
};

const TcpWriteState = struct {
    socket: TCP,
    buffer: WriteBuffer,
};

const UdpRecvFromState = struct {
    socket: UDP,
    buffer: ReadBuffer,
};

const UdpSendToState = struct {
    socket: UDP,
    buffer: WriteBuffer,
    address: net.IpAddress,
};

const FilePollState = struct {
    file: File,
    event: PollEvent,
};

const ReadinessSnapshot = struct {
    poll_count: usize,
    pending_count: usize,
    timeout_ms: i32,
};

pub const Completion = struct {
    active: bool = false,
    entry_index: usize = 0,
    pending_index: ?usize = null,
    op: Operation = .none,
    userdata: ?*anyopaque = null,
    callback: ?Callback = null,
};

pub const Loop = struct {
    allocator: std.mem.Allocator,
    awake_clock: time.AwakeClock,
    last_instant: ?time.AwakeInstant,
    entries: []?*Completion,
    timers: []*Completion,
    pollfds: []descriptor_poll.Descriptor,
    pending_completions: []?*Completion,
    pending_polls: []usize,
    active_count: usize = 0,
    vacant_from: usize = 0,
    occupied_end: usize = 0,
    timer_count: usize = 0,
    timer_sequence: u64 = 0,
    firing_count: usize = 0,

    pub fn init(options: Options) !Loop {
        const allocator = options.allocator;
        const count: usize = @intCast(options.entries);
        const entries = try allocator.alloc(?*Completion, count);
        errdefer allocator.free(entries);
        @memset(entries, null);

        const timers = try allocator.alloc(*Completion, count);
        errdefer allocator.free(timers);

        const pollfds = try allocator.alloc(descriptor_poll.Descriptor, count);
        errdefer allocator.free(pollfds);

        const pending_completions = try allocator.alloc(?*Completion, count);
        errdefer allocator.free(pending_completions);

        const pending_polls = try allocator.alloc(usize, count);
        errdefer allocator.free(pending_polls);

        return .{
            .allocator = allocator,
            .awake_clock = options.awake_clock,
            .last_instant = null,
            .entries = entries,
            .timers = timers,
            .pollfds = pollfds,
            .pending_completions = pending_completions,
            .pending_polls = pending_polls,
        };
    }

    pub fn deinit(self: *Loop) void {
        self.allocator.free(self.pending_polls);
        self.allocator.free(self.pending_completions);
        self.allocator.free(self.pollfds);
        self.allocator.free(self.timers);
        self.allocator.free(self.entries);
        self.* = undefined;
    }

    pub fn reserve(self: *Loop, additional: usize) std.mem.Allocator.Error!void {
        const needed = self.active_count + self.firing_count + additional;
        const held = self.entries.len;
        if (needed <= held) return;
        const count = @max(needed, held * 2);

        const entries = try self.allocator.alloc(?*Completion, count);
        errdefer self.allocator.free(entries);
        const timers = try self.allocator.alloc(*Completion, count);
        errdefer self.allocator.free(timers);
        const pollfds = try self.allocator.alloc(descriptor_poll.Descriptor, count);
        errdefer self.allocator.free(pollfds);
        const pending_completions = try self.allocator.alloc(?*Completion, count);
        errdefer self.allocator.free(pending_completions);
        const pending_polls = try self.allocator.alloc(usize, count);

        @memcpy(entries[0..held], self.entries);
        @memset(entries[held..], null);
        @memcpy(timers[0..self.timer_count], self.timers[0..self.timer_count]);
        @memcpy(pollfds[0..held], self.pollfds);
        @memcpy(pending_completions[0..held], self.pending_completions);
        @memcpy(pending_polls[0..held], self.pending_polls);

        self.allocator.free(self.pending_polls);
        self.allocator.free(self.pending_completions);
        self.allocator.free(self.pollfds);
        self.allocator.free(self.timers);
        self.allocator.free(self.entries);
        self.entries = entries;
        self.timers = timers;
        self.pollfds = pollfds;
        self.pending_completions = pending_completions;
        self.pending_polls = pending_polls;
    }

    pub fn run(self: *Loop, mode: RunMode) !void {
        while (self.hasActive()) {
            const snapshot = self.preparePoll(mode, try self.readInstant());
            var ready_count: usize = 0;
            if (snapshot.poll_count == 0) {
                if (snapshot.timeout_ms < 0) return;
                if (snapshot.timeout_ms > 0) {
                    const timeout_ns = @as(u64, @intCast(snapshot.timeout_ms)) *
                        std.time.ns_per_ms;
                    std.Io.sleep(
                        std.Options.debug_io,
                        .fromNanoseconds(timeout_ns),
                        .awake,
                    ) catch {};
                }
            } else {
                ready_count = descriptor_poll.wait(
                    self.pollfds[0..snapshot.poll_count],
                    snapshot.timeout_ms,
                ) catch return error.Unexpected;
            }

            const now = try self.readInstant();
            try self.fireDueTimers(now);
            try self.fireAllReady(snapshot.pending_count, ready_count);
            if (mode != .until_done) return;
        }
    }

    pub fn currentInstant(self: *const Loop) time.AwakeInstant {
        return self.last_instant orelse @panic("sys.event loop has not sampled its awake clock");
    }

    pub fn awakeClock(self: *const Loop) time.AwakeClock {
        return self.awake_clock;
    }

    pub fn disarm(self: *Loop, completion: *Completion) void {
        self.deactivate(completion);
        completion.* = .{};
    }

    fn activate(self: *Loop, completion: *Completion) void {
        if (completion.active) {
            self.assertOwner(completion);
            return;
        }
        if (self.active_count == self.entries.len) {
            @panic("sys.event loop completion capacity exhausted");
        }
        switch (completion.op) {
            .timer => |*timer| {
                timer.sequence = self.timer_sequence;
                self.timer_sequence += 1;
                self.timers[self.timer_count] = completion;
                self.timer_count += 1;
                self.siftTimerUp(self.timer_count - 1);
            },
            else => {
                const index = for (self.entries[self.vacant_from..], self.vacant_from..) |slot, index| {
                    if (slot == null) break index;
                } else unreachable;
                self.entries[index] = completion;
                completion.entry_index = index;
                self.vacant_from = index + 1;
                self.occupied_end = @max(self.occupied_end, index + 1);
            },
        }
        completion.active = true;
        self.active_count += 1;
    }

    fn assertOwner(self: *const Loop, completion: *const Completion) void {
        const index = completion.entry_index;
        const owned = switch (completion.op) {
            .timer => if (completion.pending_index) |pending|
                pending < self.pending_completions.len and self.pending_completions[pending] == completion
            else
                index < self.timer_count and self.timers[index] == completion,
            else => index < self.entries.len and self.entries[index] == completion,
        };
        if (!owned) @panic("sys.event active completion belongs to another loop");
    }

    fn invalidatePending(self: *Loop, completion: *Completion) void {
        const index = completion.pending_index orelse return;
        std.debug.assert(self.pending_completions[index] == completion);
        self.pending_completions[index] = null;
        completion.pending_index = null;
    }

    fn arm(
        self: *Loop,
        completion: *Completion,
        op: Operation,
        userdata: ?*anyopaque,
        callback: Callback,
    ) void {
        const keeps_entry = completion.active and completion.op != .timer and op != .timer;
        if (keeps_entry) {
            self.assertOwner(completion);
            self.invalidatePending(completion);
        } else {
            self.deactivate(completion);
        }
        completion.* = .{
            .active = keeps_entry,
            .entry_index = completion.entry_index,
            .op = op,
            .userdata = userdata,
            .callback = callback,
        };
        self.activate(completion);
    }

    fn deactivate(self: *Loop, completion: *Completion) void {
        if (!completion.active) return;
        self.assertOwner(completion);
        switch (completion.op) {
            .timer => if (completion.pending_index == null) self.removeTimer(completion.entry_index),
            else => {
                const index = completion.entry_index;
                self.entries[index] = null;
                self.vacant_from = @min(self.vacant_from, index);
                while (self.occupied_end != 0 and self.entries[self.occupied_end - 1] == null) {
                    self.occupied_end -= 1;
                }
            },
        }
        self.invalidatePending(completion);
        completion.active = false;
        std.debug.assert(self.active_count > 0);
        self.active_count -= 1;
    }

    fn deactivateDescriptor(self: *Loop, descriptor: fd.Descriptor) void {
        var index = self.occupied_end;
        while (index != 0) {
            index -= 1;
            const completion = self.entries[index] orelse continue;
            if (completion.op.descriptor()) |active_descriptor| {
                if (active_descriptor == descriptor) self.deactivate(completion);
            }
        }
    }

    fn hasActive(self: *const Loop) bool {
        return self.active_count != 0;
    }

    fn timerPrecedes(left: *const Completion, right: *const Completion) bool {
        const left_timer = left.op.timer;
        const right_timer = right.op.timer;
        if (left_timer.deadline.isBefore(right_timer.deadline)) return true;
        if (right_timer.deadline.isBefore(left_timer.deadline)) return false;
        return left_timer.sequence < right_timer.sequence;
    }

    fn placeTimer(self: *Loop, index: usize, completion: *Completion) void {
        self.timers[index] = completion;
        completion.entry_index = index;
    }

    fn siftTimerUp(self: *Loop, start: usize) void {
        const moving = self.timers[start];
        var index = start;
        while (index != 0) {
            const parent = (index - 1) / 2;
            if (!timerPrecedes(moving, self.timers[parent])) break;
            self.placeTimer(index, self.timers[parent]);
            index = parent;
        }
        self.placeTimer(index, moving);
    }

    fn siftTimerDown(self: *Loop, start: usize) void {
        const moving = self.timers[start];
        var index = start;
        while (true) {
            var child = 2 * index + 1;
            if (child >= self.timer_count) break;
            if (child + 1 < self.timer_count and timerPrecedes(self.timers[child + 1], self.timers[child])) {
                child += 1;
            }
            if (!timerPrecedes(self.timers[child], moving)) break;
            self.placeTimer(index, self.timers[child]);
            index = child;
        }
        self.placeTimer(index, moving);
    }

    fn removeTimer(self: *Loop, index: usize) void {
        self.timer_count -= 1;
        if (index == self.timer_count) return;
        self.timers[index] = self.timers[self.timer_count];
        self.siftTimerDown(index);
        self.siftTimerUp(self.timers[index].entry_index);
    }

    fn preparePoll(self: *Loop, mode: RunMode, now: time.AwakeInstant) ReadinessSnapshot {
        var poll_count: usize = 0;
        var pending_count: usize = 0;
        for (self.entries[0..self.occupied_end]) |slot| {
            const completion = slot orelse continue;
            completion.pending_index = null;
            const descriptor = completion.op.descriptor() orelse continue;
            const events = completion.op.events();
            const poll_index = for (self.pollfds[0..poll_count], 0..) |*entry, index| {
                if (entry.fd != descriptor) continue;
                entry.events |= events;
                break index;
            } else appended: {
                self.pollfds[poll_count] = .{ .fd = descriptor, .events = events, .revents = 0 };
                poll_count += 1;
                break :appended poll_count - 1;
            };
            self.pending_completions[pending_count] = completion;
            self.pending_polls[pending_count] = poll_index;
            completion.pending_index = pending_count;
            pending_count += 1;
        }
        std.debug.assert(poll_count <= pending_count);
        const timeout_ms: i32 = if (mode == .no_wait)
            0
        else if (self.timer_count != 0)
            @intCast(@min(
                now.remainingUntil(self.timers[0].op.timer.deadline).asMillisecondsCeil(),
                std.math.maxInt(i32),
            ))
        else
            -1;
        return .{
            .poll_count = poll_count,
            .pending_count = pending_count,
            .timeout_ms = timeout_ms,
        };
    }

    fn fireDueTimers(self: *Loop, now: time.AwakeInstant) time.ClockError!void {
        const end = self.pending_completions.len;
        var begin = end;
        while (self.timer_count != 0) {
            const due = self.timers[0];
            if (!now.reached(due.op.timer.deadline)) break;
            self.removeTimer(0);
            begin -= 1;
            self.pending_completions[begin] = due;
            due.pending_index = begin;
        }
        var index = end;
        errdefer while (index != begin) {
            index -= 1;
            const completion = self.pending_completions[index] orelse continue;
            self.invalidatePending(completion);
            self.timers[self.timer_count] = completion;
            self.timer_count += 1;
            self.siftTimerUp(self.timer_count - 1);
        };
        while (index != begin) {
            index -= 1;
            const completion = self.pending_completions[index] orelse continue;
            std.debug.assert(completion.active);
            try self.fire(completion, .{ .timer = {} });
        }
    }

    fn fireAllReady(self: *Loop, pending_count: usize, ready_count: usize) time.ClockError!void {
        if (ready_count == 0) return;
        const conditions = descriptor_poll.Event.error_condition | descriptor_poll.Event.hangup |
            descriptor_poll.Event.invalid;
        for (0..pending_count) |index| {
            const completion = self.pending_completions[index] orelse continue;
            std.debug.assert(completion.active);
            const reported = self.pollfds[self.pending_polls[index]];
            if (completion.op.descriptor() != reported.fd) continue;
            if (reported.revents & (completion.op.events() | conditions) == 0) continue;
            try self.fireReady(completion);
        }
    }

    fn fireReady(self: *Loop, completion: *Completion) time.ClockError!void {
        switch (completion.op) {
            .async_wait => |async_watcher| {
                async_watcher.drain();
                try self.fire(completion, .{ .async_wait = {} });
            },
            .tcp_accept => |socket| {
                const result = acceptSocket(socket);
                try self.fire(completion, .{ .tcp_accept = result });
            },
            .tcp_read => |*state| {
                const result = readSocket(state);
                try self.fire(completion, .{ .tcp_read = .{
                    .socket = state.socket,
                    .buffer = state.buffer,
                    .result = result,
                } });
            },
            .tcp_write => |*state| {
                const result = writeSocket(state);
                try self.fire(completion, .{ .tcp_write = .{
                    .socket = state.socket,
                    .buffer = state.buffer,
                    .result = result,
                } });
            },
            .udp_recv_from => |*state| try self.fireUdpRecvFrom(completion, state),
            .udp_send_to => |*state| try self.fireUdpSendTo(completion, state),
            .file_poll => |state| {
                try self.fire(completion, .{ .file_poll = .{
                    .file = state.file,
                    .result = state.event,
                } });
            },
            .none, .timer => {},
        }
    }

    fn fireUdpRecvFrom(
        self: *Loop,
        completion: *Completion,
        state: *UdpRecvFromState,
    ) time.ClockError!void {
        const received = net.recvFromIpAddress(
            state.socket.fd,
            readSlice(&state.buffer),
            0,
        ) catch |err| {
            if (err == error.WouldBlock) return;
            const result: RecvError = switch (err) {
                error.ConnectionResetByPeer => error.ConnectionResetByPeer,
                else => error.Unexpected,
            };
            try self.fire(completion, .{ .udp_recv_from = .{
                .socket = state.socket,
                .buffer = state.buffer,
                .result = result,
            } });
            return;
        };
        try self.fire(completion, .{ .udp_recv_from = .{
            .socket = state.socket,
            .buffer = state.buffer,
            .result = Datagram{
                .address = received.address,
                .bytes = received.bytes,
                .truncated = received.truncated,
            },
        } });
    }

    fn fireUdpSendTo(
        self: *Loop,
        completion: *Completion,
        state: *const UdpSendToState,
    ) time.ClockError!void {
        const bytes = writeSlice(&state.buffer);
        const sent = net.sendToIpAddress(state.socket.fd, bytes, 0, state.address) catch |err| {
            if (err == error.WouldBlock) return;
            const result: SendError = switch (err) {
                error.BrokenPipe => error.BrokenPipe,
                error.ConnectionResetByPeer => error.ConnectionResetByPeer,
                error.MessageTooLarge => error.MessageTooLarge,
                error.HostUnreachable => error.HostUnreachable,
                error.NetworkUnreachable => error.NetworkUnreachable,
                error.AccessDenied => error.AccessDenied,
                else => error.Unexpected,
            };
            try self.fire(completion, .{ .udp_send_to = .{
                .socket = state.socket,
                .buffer = state.buffer,
                .result = result,
            } });
            return;
        };
        std.debug.assert(sent == bytes.len);
        try self.fire(completion, .{ .udp_send_to = .{
            .socket = state.socket,
            .buffer = state.buffer,
            .result = sent,
        } });
    }

    fn fire(self: *Loop, completion: *Completion, result: Result) time.ClockError!void {
        const callback = completion.callback orelse return;
        self.deactivate(completion);
        self.firing_count += 1;
        const action = callback(completion.userdata, self, completion, result);
        self.firing_count -= 1;
        if (action == .rearm) {
            switch (completion.op) {
                .timer => |*timer| {
                    const deadline = try self.rearmDeadline(timer.*);
                    self.deactivate(completion);
                    timer.deadline = deadline;
                },
                else => {},
            }
            self.activate(completion);
        }
    }

    fn readInstant(self: *Loop) time.ClockError!time.AwakeInstant {
        const current = try self.awake_clock.now();
        if (self.last_instant) |previous| _ = try current.elapsedSince(previous);
        self.last_instant = current;
        return current;
    }

    fn rearmDeadline(self: *Loop, timer: TimerState) time.ClockError!time.AwakeInstant {
        const repeat = timer.repeat orelse @panic("sys.event timer rearm needs a repeat policy");
        const now = try self.readInstant();
        const interval = switch (repeat) {
            .fixed_delay, .fixed_rate => |value| value,
        };
        const deadline = switch (repeat) {
            .fixed_delay => now.deadlineAfter(interval),
            .fixed_rate => fixedRateDeadline(timer.deadline, now, interval),
        };
        if (!interval.isZero() and now.reached(deadline)) return error.ClockOverflow;
        return deadline;
    }
};

pub const Async = struct {
    read_fd: fd.Descriptor,
    write_fd: fd.Descriptor,

    pub const WaitError: type = ReadError;

    pub fn init() !Async {
        const pipe_fds = try fd.pipeWithOptions(.{ .close_on_exec = true, .nonblocking = true });
        return .{ .read_fd = pipe_fds[0], .write_fd = pipe_fds[1] };
    }

    pub fn deinit(self: *Async) void {
        fd.close(self.read_fd);
        fd.close(self.write_fd);
        self.* = undefined;
    }

    pub fn wait(
        self: Async,
        loop: *Loop,
        completion: *Completion,
        comptime Userdata: type,
        userdata: ?*Userdata,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            result: WaitError!void,
        ) CallbackAction,
    ) void {
        loop.arm(
            completion,
            .{ .async_wait = self },
            userdata,
            AsyncWaitCallback(Userdata, cb).callback,
        );
    }

    pub fn notify(self: Async) !void {
        _ = fd.write(self.write_fd, &.{1}) catch |err| switch (err) {
            error.WouldBlock => return,
            else => return err,
        };
    }

    fn drain(self: Async) void {
        var buffer: [64]u8 = undefined;
        while (true) {
            _ = fd.read(self.read_fd, &buffer) catch |err| switch (err) {
                error.WouldBlock => return,
                else => return,
            };
        }
    }
};

pub const Timer = struct {
    pub const delayed_tick_slots_max: u8 = 1;

    pub const RunError = error{
        Canceled,
        Unexpected,
    };

    pub const Repeat = union(enum) {
        fixed_delay: time.Duration,
        fixed_rate: time.Duration,
    };

    pub const Schedule = struct {
        after: time.Duration,
        repeat: ?Repeat = null,
    };

    pub fn init() !Timer {
        return .{};
    }

    pub fn deinit(self: *Timer) void {
        self.* = undefined;
    }

    pub fn run(
        self: Timer,
        loop: *Loop,
        completion: *Completion,
        schedule: Schedule,
        comptime Userdata: type,
        userdata: ?*Userdata,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            result: RunError!void,
        ) CallbackAction,
    ) time.ClockError!void {
        _ = self;
        if (schedule.repeat) |repeat| switch (repeat) {
            .fixed_delay => {},
            .fixed_rate => |interval| std.debug.assert(!interval.isZero()),
        };
        const now = try loop.readInstant();
        loop.arm(
            completion,
            .{ .timer = .{
                .deadline = now.deadlineAfter(schedule.after),
                .repeat = schedule.repeat,
            } },
            userdata,
            TimerRunCallback(Userdata, cb).callback,
        );
    }
};

pub const TCP = struct {
    fd: net.Socket,

    pub fn initFd(socket_fd: anytype) TCP {
        return .{ .fd = @intCast(socket_fd) };
    }

    pub fn accept(
        self: TCP,
        loop: *Loop,
        completion: *Completion,
        comptime Userdata: type,
        userdata: ?*Userdata,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            result: AcceptError!TCP,
        ) CallbackAction,
    ) void {
        loop.arm(
            completion,
            .{ .tcp_accept = self },
            userdata,
            TcpAcceptCallback(Userdata, cb).callback,
        );
    }

    pub fn read(
        self: TCP,
        loop: *Loop,
        completion: *Completion,
        buffer: ReadBuffer,
        comptime Userdata: type,
        userdata: ?*Userdata,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            socket: TCP,
            buffer: ReadBuffer,
            result: ReadError!usize,
        ) CallbackAction,
    ) void {
        loop.arm(
            completion,
            .{ .tcp_read = .{ .socket = self, .buffer = buffer } },
            userdata,
            TcpReadCallback(Userdata, cb).callback,
        );
    }

    pub fn write(
        self: TCP,
        loop: *Loop,
        completion: *Completion,
        buffer: WriteBuffer,
        comptime Userdata: type,
        userdata: ?*Userdata,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            socket: TCP,
            buffer: WriteBuffer,
            result: WriteError!usize,
        ) CallbackAction,
    ) void {
        loop.arm(
            completion,
            .{ .tcp_write = .{ .socket = self, .buffer = buffer } },
            userdata,
            TcpWriteCallback(Userdata, cb).callback,
        );
    }

    pub fn close(
        self: TCP,
        loop: *Loop,
        completion: *Completion,
        comptime Userdata: type,
        userdata: ?*Userdata,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            socket: TCP,
            result: CloseError!void,
        ) CallbackAction,
    ) void {
        loop.deactivateDescriptor(self.fd);
        loop.deactivate(completion);
        net.close(self.fd);
        completion.* = .{
            .userdata = userdata,
            .callback = TcpCloseCallback(Userdata, cb).callback,
        };
        loop.fire(
            completion,
            .{ .tcp_close = .{ .socket = self, .result = {} } },
        ) catch unreachable;
    }
};

pub const UDP = struct {
    fd: net.Socket,

    pub const BindError = net.SocketError || net.BindError;

    pub fn initFd(socket_fd: anytype) UDP {
        return .{ .fd = @intCast(socket_fd) };
    }

    pub fn bind(address: net.IpAddress) BindError!UDP {
        const socket_fd = try net.udpDatagramSocketForAddress(address, .{
            .close_on_exec = true,
            .nonblocking = true,
        });
        errdefer net.close(socket_fd);
        try net.bindIpAddress(socket_fd, address);
        return initFd(socket_fd);
    }

    pub fn recvFrom(
        self: UDP,
        loop: *Loop,
        completion: *Completion,
        buffer: ReadBuffer,
        comptime Userdata: type,
        userdata: ?*Userdata,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            socket: UDP,
            buffer: ReadBuffer,
            result: RecvError!Datagram,
        ) CallbackAction,
    ) void {
        std.debug.assert(readBufferLength(buffer) > 0);
        loop.arm(
            completion,
            .{ .udp_recv_from = .{ .socket = self, .buffer = buffer } },
            userdata,
            UdpRecvFromCallback(Userdata, cb).callback,
        );
    }

    pub fn sendTo(
        self: UDP,
        loop: *Loop,
        completion: *Completion,
        buffer: WriteBuffer,
        address: net.IpAddress,
        comptime Userdata: type,
        userdata: ?*Userdata,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            socket: UDP,
            buffer: WriteBuffer,
            result: SendError!usize,
        ) CallbackAction,
    ) void {
        loop.arm(
            completion,
            .{ .udp_send_to = .{
                .socket = self,
                .buffer = buffer,
                .address = address,
            } },
            userdata,
            UdpSendToCallback(Userdata, cb).callback,
        );
    }

    pub fn close(self: UDP) void {
        net.close(self.fd);
    }
};

pub const File = struct {
    fd: fd.Descriptor,

    pub fn initFd(file_fd: std.Io.File.Handle) File {
        return .{ .fd = file_fd };
    }

    pub fn poll(
        self: File,
        loop: *Loop,
        completion: *Completion,
        event: PollEvent,
        comptime Userdata: type,
        userdata: ?*Userdata,
        comptime cb: *const fn (
            ud: ?*Userdata,
            loop: *Loop,
            completion: *Completion,
            file: File,
            result: PollError!PollEvent,
        ) CallbackAction,
    ) void {
        loop.arm(
            completion,
            .{ .file_poll = .{ .file = self, .event = event } },
            userdata,
            FilePollCallback(Userdata, cb).callback,
        );
    }
};

fn acceptSocket(socket: TCP) AcceptError!TCP {
    const accepted = net.acceptNonBlocking(socket.fd) catch |err| switch (err) {
        error.WouldBlock => return error.Again,
        else => return error.Unexpected,
    };
    return TCP.initFd(accepted);
}

fn readSocket(state: *TcpReadState) ReadError!usize {
    const buffer = readSlice(&state.buffer);
    if (buffer.len == 0) return 0;
    const count = net.recv(state.socket.fd, buffer, 0) catch |err| switch (err) {
        error.ConnectionResetByPeer => return error.ConnectionResetByPeer,
        else => return error.Unexpected,
    };
    if (count == 0) return error.EOF;
    return count;
}

fn writeSocket(state: *const TcpWriteState) WriteError!usize {
    return net.sendNoSignal(state.socket.fd, writeSlice(&state.buffer)) catch |err| switch (err) {
        error.BrokenPipe => error.BrokenPipe,
        error.ConnectionResetByPeer => error.ConnectionResetByPeer,
        else => error.Unexpected,
    };
}

fn readSlice(buffer: *ReadBuffer) []u8 {
    return switch (buffer.*) {
        .slice => |slice| slice,
        .array => |*array| array,
    };
}

fn readBufferLength(buffer: ReadBuffer) usize {
    return switch (buffer) {
        .slice => |slice| slice.len,
        .array => |array| array.len,
    };
}

fn writeSlice(buffer: *const WriteBuffer) []const u8 {
    return switch (buffer.*) {
        .slice => |slice| slice,
        .array => |*array| array.array[0..array.len],
    };
}

fn fixedRateDeadline(
    previous: time.AwakeInstant,
    now: time.AwakeInstant,
    interval: time.Duration,
) time.AwakeInstant {
    std.debug.assert(!interval.isZero());
    const first = previous.deadlineAfter(interval);
    if (!now.reached(first)) return first;
    const late = now.elapsedSince(first) catch unreachable;
    const missed = late.asNanoseconds() / interval.asNanoseconds() +| 1;
    const advance = interval.asNanoseconds() *| missed;
    return first.deadlineAfter(.fromNanoseconds(advance));
}

fn AsyncWaitCallback(
    comptime Userdata: type,
    comptime cb: *const fn (
        ud: ?*Userdata,
        event_loop: *Loop,
        completion: *Completion,
        result: Async.WaitError!void,
    ) CallbackAction,
) type {
    return struct {
        fn callback(
            ud: ?*anyopaque,
            loop: *Loop,
            completion: *Completion,
            result: Result,
        ) CallbackAction {
            return cb(castUserdata(Userdata, ud), loop, completion, result.async_wait);
        }
    };
}

fn TimerRunCallback(
    comptime Userdata: type,
    comptime cb: *const fn (
        ud: ?*Userdata,
        event_loop: *Loop,
        completion: *Completion,
        result: Timer.RunError!void,
    ) CallbackAction,
) type {
    return struct {
        fn callback(
            ud: ?*anyopaque,
            loop: *Loop,
            completion: *Completion,
            result: Result,
        ) CallbackAction {
            return cb(castUserdata(Userdata, ud), loop, completion, result.timer);
        }
    };
}

fn TcpAcceptCallback(
    comptime Userdata: type,
    comptime cb: *const fn (
        ud: ?*Userdata,
        event_loop: *Loop,
        completion: *Completion,
        result: AcceptError!TCP,
    ) CallbackAction,
) type {
    return struct {
        fn callback(
            ud: ?*anyopaque,
            loop: *Loop,
            completion: *Completion,
            result: Result,
        ) CallbackAction {
            return cb(castUserdata(Userdata, ud), loop, completion, result.tcp_accept);
        }
    };
}

fn TcpReadCallback(
    comptime Userdata: type,
    comptime cb: *const fn (
        ud: ?*Userdata,
        event_loop: *Loop,
        completion: *Completion,
        socket: TCP,
        buffer: ReadBuffer,
        result: ReadError!usize,
    ) CallbackAction,
) type {
    return struct {
        fn callback(
            ud: ?*anyopaque,
            loop: *Loop,
            completion: *Completion,
            result: Result,
        ) CallbackAction {
            const read = result.tcp_read;
            return cb(castUserdata(Userdata, ud), loop, completion, read.socket, read.buffer, read.result);
        }
    };
}

fn TcpWriteCallback(
    comptime Userdata: type,
    comptime cb: *const fn (
        ud: ?*Userdata,
        event_loop: *Loop,
        completion: *Completion,
        socket: TCP,
        buffer: WriteBuffer,
        result: WriteError!usize,
    ) CallbackAction,
) type {
    return struct {
        fn callback(
            ud: ?*anyopaque,
            loop: *Loop,
            completion: *Completion,
            result: Result,
        ) CallbackAction {
            const write = result.tcp_write;
            return cb(castUserdata(Userdata, ud), loop, completion, write.socket, write.buffer, write.result);
        }
    };
}

fn UdpRecvFromCallback(
    comptime Userdata: type,
    comptime cb: *const fn (
        ud: ?*Userdata,
        event_loop: *Loop,
        completion: *Completion,
        socket: UDP,
        buffer: ReadBuffer,
        result: RecvError!Datagram,
    ) CallbackAction,
) type {
    return struct {
        fn callback(
            ud: ?*anyopaque,
            loop: *Loop,
            completion: *Completion,
            result: Result,
        ) CallbackAction {
            const received = result.udp_recv_from;
            return cb(
                castUserdata(Userdata, ud),
                loop,
                completion,
                received.socket,
                received.buffer,
                received.result,
            );
        }
    };
}

fn UdpSendToCallback(
    comptime Userdata: type,
    comptime cb: *const fn (
        ud: ?*Userdata,
        event_loop: *Loop,
        completion: *Completion,
        socket: UDP,
        buffer: WriteBuffer,
        result: SendError!usize,
    ) CallbackAction,
) type {
    return struct {
        fn callback(
            ud: ?*anyopaque,
            loop: *Loop,
            completion: *Completion,
            result: Result,
        ) CallbackAction {
            const sent = result.udp_send_to;
            return cb(
                castUserdata(Userdata, ud),
                loop,
                completion,
                sent.socket,
                sent.buffer,
                sent.result,
            );
        }
    };
}

fn TcpCloseCallback(
    comptime Userdata: type,
    comptime cb: *const fn (
        ud: ?*Userdata,
        event_loop: *Loop,
        completion: *Completion,
        socket: TCP,
        result: CloseError!void,
    ) CallbackAction,
) type {
    return struct {
        fn callback(
            ud: ?*anyopaque,
            loop: *Loop,
            completion: *Completion,
            result: Result,
        ) CallbackAction {
            const close = result.tcp_close;
            return cb(castUserdata(Userdata, ud), loop, completion, close.socket, close.result);
        }
    };
}

fn FilePollCallback(
    comptime Userdata: type,
    comptime cb: *const fn (
        ud: ?*Userdata,
        event_loop: *Loop,
        completion: *Completion,
        file: File,
        result: PollError!PollEvent,
    ) CallbackAction,
) type {
    return struct {
        fn callback(
            ud: ?*anyopaque,
            loop: *Loop,
            completion: *Completion,
            result: Result,
        ) CallbackAction {
            const poll = result.file_poll;
            return cb(castUserdata(Userdata, ud), loop, completion, poll.file, poll.result);
        }
    };
}

fn castUserdata(comptime Userdata: type, userdata: ?*anyopaque) ?*Userdata {
    if (Userdata == void) return null;
    return if (userdata) |ptr| @ptrCast(@alignCast(ptr)) else null;
}

fn timer_test_callback(
    state: ?*bool,
    _: *Loop,
    _: *Completion,
    result: Timer.RunError!void,
) CallbackAction {
    _ = result catch return .disarm;
    state.?.* = true;
    return .disarm;
}

const SendOrder = struct {
    first_bytes: [2]u8 = @splat(0),
    count: usize = 0,
};

fn sendOrderCallback(
    state: ?*SendOrder,
    _: *Loop,
    _: *Completion,
    _: UDP,
    buffer: WriteBuffer,
    result: SendError!usize,
) CallbackAction {
    const order = state.?;
    _ = result catch return .disarm;
    if (order.count < order.first_bytes.len) order.first_bytes[order.count] = buffer.slice[0];
    order.count += 1;
    return .disarm;
}

const TimerCount = struct {
    hits: usize = 0,
};

const TimerOrder = struct {
    id: u8,
    log: *[2]u8,
    count: *u8,
};

fn timer_order_callback(
    state: ?*TimerOrder,
    _: *Loop,
    _: *Completion,
    result: Timer.RunError!void,
) CallbackAction {
    _ = result catch return .disarm;
    const order = state.?;
    order.log[order.count.*] = order.id;
    order.count.* += 1;
    return .disarm;
}

const TimerRearmState = struct {
    clock: *time.FakeClock,
    late: time.Duration,
    hits: u8 = 0,
};

fn timer_rearm_callback(
    state: ?*TimerRearmState,
    _: *Loop,
    _: *Completion,
    result: Timer.RunError!void,
) CallbackAction {
    _ = result catch return .disarm;
    const rearm = state.?;
    rearm.hits += 1;
    if (rearm.hits != 1) return .disarm;
    rearm.clock.advance(rearm.late);
    return .rearm;
}

fn timer_count_callback(
    state: ?*TimerCount,
    _: *Loop,
    _: *Completion,
    result: Timer.RunError!void,
) CallbackAction {
    _ = result catch return .disarm;
    state.?.hits += 1;
    return .disarm;
}

const ReadResultState = struct {
    hits: usize = 0,
    count: ?usize = null,
    err: ?ReadError = null,
};

fn read_result_callback(
    state: ?*ReadResultState,
    _: *Loop,
    _: *Completion,
    _: TCP,
    _: ReadBuffer,
    result: ReadError!usize,
) CallbackAction {
    const read_state = state.?;
    read_state.hits += 1;
    if (result) |count| {
        read_state.count = count;
    } else |err| {
        read_state.err = err;
    }
    return .disarm;
}

const AcceptResultState = struct {
    hits: usize = 0,
    accepted: ?TCP = null,
    err: ?AcceptError = null,
};

fn accept_result_callback(
    state: ?*AcceptResultState,
    _: *Loop,
    _: *Completion,
    result: AcceptError!TCP,
) CallbackAction {
    const accept_state = state.?;
    accept_state.hits += 1;
    if (result) |accepted| {
        accept_state.accepted = accepted;
    } else |err| {
        accept_state.err = err;
    }
    return .disarm;
}

const CloseResultState = struct {
    hits: usize = 0,
    err: ?CloseError = null,
};

fn close_result_callback(
    state: ?*CloseResultState,
    _: *Loop,
    _: *Completion,
    _: TCP,
    result: CloseError!void,
) CallbackAction {
    const close_state = state.?;
    close_state.hits += 1;
    _ = result catch |err| {
        close_state.err = err;
    };
    return .disarm;
}
