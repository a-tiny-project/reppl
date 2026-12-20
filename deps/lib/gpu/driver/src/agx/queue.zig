const std = @import("std");
const abi = @import("abi.zig");
const iokit = @import("iokit.zig");
const memory = @import("memory.zig");

pub const Error = abi.Error;
pub const Stamp = abi.Stamp;
pub const Connection = iokit.Connection;
pub const SharedRegion = memory.SharedRegion;

pub const Completion = struct {
    token0: u64 = 0,
    token1: u64 = 0,
    timestamps0: [2]u64 = .{ 0, 0 },
    timestamps1: [2]u64 = .{ 0, 0 },
};

const PendingSubmission = struct {
    stamp: Stamp = 0,
    token0: u64 = 0,
    token1: u64 = 0,
    slot: u8 = 0,
    active: bool = false,
    got_first: bool = false,
    got_second: bool = false,
    timestamps0: [2]u64 = .{ 0, 0 },
    timestamps1: [2]u64 = .{ 0, 0 },
};

pub const NotificationRing = struct {
    handle: u32 = 0,
    cpu: u64 = 0,
    port: u32 = 0,

    pub fn create(conn: Connection) Error!NotificationRing {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        const input = [2]u64{ 256, @sizeOf(abi.NotificationRecord) };
        var res: abi.NotificationCreateResponse = .{};
        const out_len = conn.callMethodScalarToStruct(
            abi.selector_create_notification,
            &input,
            std.mem.asBytes(&res),
        ) orelse return error.NotificationCreateFailed;
        if (out_len != @sizeOf(abi.NotificationCreateResponse) or res.cpu_address == 0 or res.handle == 0) {
            if (res.handle != 0) {
                const h = [1]u64{res.handle};
                _ = conn.callScalar(abi.selector_release_notification, &h);
            }
            return error.NotificationCreateFailed;
        }
        const q: *abi.IoDataQueueMemory = @ptrFromInt(@as(usize, @intCast(res.cpu_address)));
        if (q.queue_size == 0 or q.queue_size > 16384 or q.head != q.tail) {
            const h = [1]u64{res.handle};
            _ = conn.callScalar(abi.selector_release_notification, &h);
            return error.NotificationCreateFailed;
        }
        const port = iokit.allocateNotificationPort() orelse {
            const h = [1]u64{res.handle};
            _ = conn.callScalar(abi.selector_release_notification, &h);
            return error.NotificationCreateFailed;
        };
        if (!conn.setNotificationPort(0, port, res.handle)) {
            iokit.releaseNotificationPort(port);
            const h = [1]u64{res.handle};
            _ = conn.callScalar(abi.selector_release_notification, &h);
            return error.NotificationCreateFailed;
        }
        return .{ .handle = res.handle, .cpu = res.cpu_address, .port = port };
    }

    pub fn bind(self: NotificationRing, conn: Connection, queue_handle: u32) Error!void {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        const bind_args = [2]u64{ queue_handle, self.handle };
        if (!conn.callScalar(abi.selector_bind_notification, &bind_args)) {
            return error.NotificationCreateFailed;
        }
    }

    pub fn header(self: NotificationRing) *abi.IoDataQueueMemory {
        return @ptrFromInt(@as(usize, @intCast(self.cpu)));
    }

    pub fn hasData(self: NotificationRing) bool {
        if (comptime !abi.supported) return false;
        return iokit.dataQueueAvailable(self.header());
    }

    pub fn tryDequeue(self: NotificationRing) Error!?abi.NotificationRecord {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        const q = self.header();
        if (!iokit.dataQueueAvailable(q)) return null;
        var rec: abi.NotificationRecord = .{};
        const got = iokit.dataQueueDequeue(q, std.mem.asBytes(&rec)) orelse return error.CompletionError;
        if (got != @sizeOf(abi.NotificationRecord)) return error.CompletionError;
        return rec;
    }

    pub fn waitAndDequeue(self: NotificationRing, timeout_ms: u32) Error!abi.NotificationRecord {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        const start_ns = iokit.monotonicNs();
        const q = self.header();
        while (!iokit.dataQueueAvailable(q)) {
            const now_ns = iokit.monotonicNs();
            const elapsed_ms = (now_ns -| start_ns) / std.time.ns_per_ms;
            if (elapsed_ms >= timeout_ms) return error.Timeout;
            const remain: u32 = @intCast(timeout_ms - elapsed_ms);
            switch (iokit.waitMachNotification(self.port, remain)) {
                .signaled => {},
                .timed_out => if (!iokit.dataQueueAvailable(q)) return error.Timeout,
                .failed => return error.CompletionError,
            }
        }
        var rec: abi.NotificationRecord = .{};
        const got = iokit.dataQueueDequeue(q, std.mem.asBytes(&rec)) orelse return error.CompletionError;
        if (got != @sizeOf(abi.NotificationRecord)) return error.CompletionError;
        return rec;
    }

    pub fn release(self: *NotificationRing, conn: Connection) void {
        if (comptime !abi.supported) return;
        if (self.handle != 0) {
            const h = [1]u64{self.handle};
            _ = conn.callScalar(abi.selector_release_notification, &h);
            self.handle = 0;
        }
        if (self.port != 0) {
            iokit.releaseNotificationPort(self.port);
            self.port = 0;
        }
        self.cpu = 0;
    }
};

pub const CommandQueue = struct {
    conn: Connection = .{},
    handle: u32 = 0,
    opaque_id: u64 = 0,
    notification: NotificationRing = .{},
    segment_shared: [abi.max_in_flight_slots]SharedRegion = @splat(.{}),
    command_shared: [abi.max_in_flight_slots]SharedRegion = @splat(.{}),
    pending: [abi.max_in_flight_slots]PendingSubmission = @splat(.{}),
    pending_head: usize = 0,
    pending_count: usize = 0,
    submitted_stamp: Stamp = 0,
    completed_stamp: Stamp = 0,
    last_completion: Completion = .{},
    id_next: u64 = 0,
    id_last: u64 = 0,
    token_seq: u64 = 0x5100000000000001,
    quarantined: bool = false,

    pub fn open() Error!CommandQueue {
        return openWithLabel("tiny-sys-agx");
    }

    pub fn openWithLabel(label: []const u8) Error!CommandQueue {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        var q: CommandQueue = .{};
        q.conn = try Connection.openQualified();
        errdefer q.deinit();

        const qreq = abi.QueueCreateRequest.init(label);
        var qres: abi.QueueCreateResponse = .{};
        const qlen = q.conn.callStruct(
            abi.selector_create_queue,
            std.mem.asBytes(&qreq),
            std.mem.asBytes(&qres),
        ) orelse return error.QueueCreateFailed;
        if (qlen != @sizeOf(abi.QueueCreateResponse) or qres.handle == 0) return error.QueueCreateFailed;
        q.handle = qres.handle;
        q.opaque_id = qres.opaque_id;

        q.notification = try NotificationRing.create(q.conn);
        try q.notification.bind(q.conn, q.handle);

        for (0..abi.max_in_flight_slots) |slot| {
            q.segment_shared[slot] = try SharedRegion.create(q.conn, 0, abi.shared_region_bytes);
            q.command_shared[slot] = try SharedRegion.create(q.conn, 1, abi.shared_region_bytes);
        }
        try q.refillIds();
        return q;
    }

    pub fn deinit(self: *CommandQueue) void {
        if (comptime !abi.supported) return;
        if (!self.quarantined and self.pending_count > 0) {
            self.waitIdle(5000) catch {};
        }
        if (self.quarantined) return;
        if (self.handle != 0) {
            const h = [1]u64{self.handle};
            _ = self.conn.callScalar(abi.selector_release_queue, &h);
            self.handle = 0;
        }
        self.notification.release(self.conn);
        for (0..abi.max_in_flight_slots) |slot| {
            self.command_shared[slot].release(self.conn);
            self.segment_shared[slot].release(self.conn);
        }
        self.conn.close();
        self.* = .{};
    }

    pub fn refillIds(self: *CommandQueue) Error!void {
        if (self.quarantined) return error.Quarantined;
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        var ids = [2]u64{ 0, 0 };
        const len = self.conn.callStruct(
            abi.selector_id_range,
            null,
            std.mem.asBytes(&ids),
        ) orelse return error.IdRangeFailed;
        if (len != @sizeOf([2]u64) or ids[1] <= ids[0] + 2) return error.IdRangeFailed;
        self.id_next = ids[0] + 1;
        self.id_last = ids[1];
    }

    pub fn nextSubmissionIds(self: *CommandQueue) Error!struct { seg_id: u64, cmd_id: u64 } {
        if (self.quarantined) return error.Quarantined;
        if (self.id_next + 2 > self.id_last) try self.refillIds();
        const seg_id = self.id_next;
        const cmd_id = self.id_next + 1;
        self.id_next += 2;
        return .{ .seg_id = seg_id, .cmd_id = cmd_id };
    }

    pub fn segmentBytesForSlot(self: *const CommandQueue, slot: usize) *[abi.shared_region_bytes]u8 {
        return self.segment_shared[slot].fixedBytes();
    }

    pub fn commandBytesForSlot(self: *const CommandQueue, slot: usize) *[abi.shared_region_bytes]u8 {
        return self.command_shared[slot].fixedBytes();
    }

    pub fn acquireSlot(self: *CommandQueue, timeout_ms: u32) Error!usize {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        if (self.quarantined) return error.Quarantined;
        _ = try self.pollCompletions();
        if (self.pending_count >= abi.max_in_flight_slots) {
            const oldest_stamp = self.pending[self.pending_head].stamp;
            _ = try self.waitForStamp(oldest_stamp, timeout_ms);
        }
        return (self.pending_head + self.pending_count) % abi.max_in_flight_slots;
    }

    pub fn submitSlotAsync(self: *CommandQueue, slot: usize) Error!Stamp {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        if (self.quarantined) return error.Quarantined;
        if (slot >= abi.max_in_flight_slots or self.pending_count >= abi.max_in_flight_slots) {
            return error.InvalidArgument;
        }
        const expected_slot = (self.pending_head + self.pending_count) % abi.max_in_flight_slots;
        if (slot != expected_slot or self.pending[slot].active) return error.InvalidArgument;

        const tok0 = self.token_seq;
        const tok1 = self.token_seq + 1;
        self.token_seq += 2;

        var packet: abi.SubmissionPacket = .{
            .command_shared = self.command_shared[slot].handle,
            .segment_shared = self.segment_shared[slot].handle,
            .token0 = tok0,
            .token1 = tok1,
        };
        iokit.memoryBarrier();

        var trap_result: u32 = 0;
        const ok = self.conn.trap4(
            abi.trap_submit,
            self.handle,
            @sizeOf(abi.SubmissionPacket),
            @intFromPtr(&packet),
            @intFromPtr(&trap_result),
        );
        if (!ok or trap_result != 0) {
            self.quarantined = true;
            return error.SubmitFailed;
        }

        const stamp = self.submitted_stamp + 1;
        self.submitted_stamp = stamp;
        self.pending[slot] = .{
            .stamp = stamp,
            .token0 = tok0,
            .token1 = tok1,
            .slot = @intCast(slot),
            .active = true,
            .got_first = false,
        };
        self.pending_count += 1;
        return stamp;
    }

    fn processRecord(self: *CommandQueue, rec: abi.NotificationRecord) Error!void {
        if (self.pending_count == 0 or rec.status != 0 or rec.reserved != 0) {
            self.quarantined = true;
            return error.CompletionError;
        }
        var matched = false;
        for (0..self.pending_count) |offset| {
            const idx = (self.pending_head + offset) % abi.max_in_flight_slots;
            const entry = &self.pending[idx];
            if (!entry.active) {
                self.quarantined = true;
                return error.CompletionError;
            }
            if (rec.token == entry.token0 and !entry.got_first) {
                entry.got_first = true;
                entry.timestamps0 = .{ rec.timestamp0, rec.timestamp1 };
                matched = true;
                break;
            }
            if (rec.token == entry.token1 and !entry.got_second) {
                entry.got_second = true;
                entry.timestamps1 = .{ rec.timestamp0, rec.timestamp1 };
                matched = true;
                break;
            }
        }
        if (!matched) {
            self.quarantined = true;
            return error.CompletionError;
        }
        while (self.pending_count > 0) {
            const head = &self.pending[self.pending_head];
            if (!head.active or !head.got_first or !head.got_second) break;
            self.last_completion = .{
                .token0 = head.token0,
                .token1 = head.token1,
                .timestamps0 = head.timestamps0,
                .timestamps1 = head.timestamps1,
            };
            self.completed_stamp = head.stamp;
            head.* = .{};
            self.pending_head = (self.pending_head + 1) % abi.max_in_flight_slots;
            self.pending_count -= 1;
        }
    }

    pub fn pollCompletions(self: *CommandQueue) Error!Stamp {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        if (self.quarantined) return error.Quarantined;
        while (try self.notification.tryDequeue()) |rec| {
            try self.processRecord(rec);
        }
        return self.completed_stamp;
    }

    pub fn isStampCompleted(self: *CommandQueue, stamp: Stamp) Error!bool {
        if (self.quarantined) return error.Quarantined;
        if (stamp == 0 or self.completed_stamp >= stamp) return true;
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        _ = try self.pollCompletions();
        return self.completed_stamp >= stamp;
    }

    pub fn waitForStamp(self: *CommandQueue, stamp: Stamp, timeout_ms: u32) Error!Completion {
        if (self.quarantined) return error.Quarantined;
        if (stamp == 0) return .{};
        if (stamp > self.submitted_stamp) return error.InvalidArgument;
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        _ = try self.pollCompletions();
        if (self.completed_stamp >= stamp) return self.last_completion;

        const start_ns = iokit.monotonicNs();
        while (self.completed_stamp < stamp) {
            const now_ns = iokit.monotonicNs();
            const elapsed_ms = (now_ns -| start_ns) / std.time.ns_per_ms;
            if (elapsed_ms >= timeout_ms) {
                self.quarantined = true;
                return error.Timeout;
            }
            const remain: u32 = @intCast(timeout_ms - elapsed_ms);
            const rec = self.notification.waitAndDequeue(remain) catch |err| {
                self.quarantined = true;
                return err;
            };
            try self.processRecord(rec);
        }
        return self.last_completion;
    }

    pub fn waitIdle(self: *CommandQueue, timeout_ms: u32) Error!void {
        if (self.quarantined) return error.Quarantined;
        if (self.submitted_stamp == self.completed_stamp) return;
        _ = try self.waitForStamp(self.submitted_stamp, timeout_ms);
    }

    pub fn submitPreparedAndWait(self: *CommandQueue, timeout_ms: u32) Error!Completion {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        if (self.quarantined) return error.Quarantined;
        try self.waitIdle(timeout_ms);
        const slot = self.pending_head;
        const stamp = try self.submitSlotAsync(slot);
        const comp = try self.waitForStamp(stamp, timeout_ms);
        if (self.notification.hasData()) {
            self.quarantined = true;
            return error.CompletionError;
        }
        return comp;
    }
};

pub const SharedEvent = struct {
    queue: ?*CommandQueue = null,
    stamp: Stamp = 0,
    signaled_value: u64 = 0,
    recorded: bool = false,
    completed_timestamps: [2]u64 = .{ 0, 0 },

    pub fn record(self: *SharedEvent, queue: *CommandQueue, stamp: Stamp) void {
        self.queue = queue;
        self.stamp = stamp;
        self.recorded = true;
    }

    pub fn recordCurrent(self: *SharedEvent, queue: *CommandQueue) void {
        self.record(queue, queue.submitted_stamp);
    }

    pub fn isComplete(self: *SharedEvent) Error!bool {
        if (!self.recorded) return false;
        const queue = self.queue orelse return true;
        if (self.stamp == 0) return true;
        const done = try queue.isStampCompleted(self.stamp);
        if (done) {
            self.completed_timestamps = queue.last_completion.timestamps1;
            if (self.stamp > self.signaled_value) self.signaled_value = self.stamp;
        }
        return done;
    }

    pub fn wait(self: *SharedEvent, timeout_ms: u32) Error!Completion {
        if (!self.recorded) return error.InvalidArgument;
        const queue = self.queue orelse return .{};
        if (self.stamp == 0) return .{};
        const comp = try queue.waitForStamp(self.stamp, timeout_ms);
        self.completed_timestamps = comp.timestamps1;
        if (self.stamp > self.signaled_value) self.signaled_value = self.stamp;
        return comp;
    }
};
