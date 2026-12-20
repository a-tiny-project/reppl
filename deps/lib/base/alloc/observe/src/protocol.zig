const std = @import("std");
const build_options = @import("build_options");
const Channel = @import("alloc_observe_channel").Channel(Event);

pub const enabled: bool = build_options.allocation_observation_enabled;

pub const Producer = enum(u8) {
    arena,
    bump,
    buffer_first,
    fixed_buffer,
    debug,
    pool,
    process,
    phase,
    limit,
    boundary,
    sys_memory,
    custom,
};

pub const Operation = enum(u8) {
    alloc,
    resize,
    remap,
    free,
    lifecycle,
};

pub const LifecycleDisposition = enum(u8) {
    none,
    invalidate,
    end,
};

pub const LifecycleReason = enum(u8) {
    none,
    reset,
    clear_and_free,
    clear_retaining_current,
    clear_retaining_largest,
    clear_retaining_capacity,
    clear_retaining_capacity_limit,
    deinit,
};

pub const Identity = struct {
    producer_id: u64,
    producer: Producer,
    generation: u64,
    owner_cookie: usize,

    pub fn movable(
        producer_id: u64,
        producer: Producer,
        generation: u64,
    ) Identity {
        std.debug.assert(producer_id != 0);
        const folded = if (comptime @bitSizeOf(usize) < @bitSizeOf(u64))
            producer_id ^ (producer_id >> @bitSizeOf(usize))
        else
            producer_id;
        const cookie: usize = @truncate(folded);
        return .{
            .producer_id = producer_id,
            .producer = producer,
            .generation = generation,
            .owner_cookie = if (cookie == 0) 1 else cookie,
        };
    }
};

pub const Outcome = struct {
    address: usize = 0,
    succeeded: bool,
};

pub const Event = struct {
    operation_id: u64,
    parent_operation_id: u64,
    producer_id: u64,
    producer: Producer,
    generation: u64,
    owner_cookie: usize,
    operation: Operation,
    lifecycle_disposition: LifecycleDisposition,
    lifecycle_reason: LifecycleReason,
    address: usize,
    old_address: usize,
    len: usize,
    old_len: usize,
    alignment: usize,
    return_address: usize,
    succeeded: bool,
};

pub const Sink = Channel.Sink;

const EnabledSpan = struct {
    sink: *const Sink,
    operation_id: u64,
    parent_operation_id: u64,
    producer_id: u64,
    producer: Producer,
    generation: u64,
    owner_cookie: usize,
    operation: Operation,
    lifecycle_disposition: LifecycleDisposition,
    lifecycle_reason: LifecycleReason,
    old_address: usize,
    old_len: usize,
    len: usize,
    alignment: usize,
    return_address: usize,
    active: bool = true,

    pub fn finish(self: *EnabledSpan, outcome: Outcome) void {
        if (!self.active) return;
        std.debug.assert(self.active);
        std.debug.assert(current_operation_id == self.operation_id);
        Channel.deliver(self.sink, .{
            .operation_id = self.operation_id,
            .parent_operation_id = self.parent_operation_id,
            .producer_id = self.producer_id,
            .producer = self.producer,
            .generation = self.generation,
            .owner_cookie = self.owner_cookie,
            .operation = self.operation,
            .lifecycle_disposition = self.lifecycle_disposition,
            .lifecycle_reason = self.lifecycle_reason,
            .address = outcome.address,
            .old_address = self.old_address,
            .len = self.len,
            .old_len = self.old_len,
            .alignment = self.alignment,
            .return_address = self.return_address,
            .succeeded = outcome.succeeded,
        });
        current_operation_id = self.parent_operation_id;
        self.active = false;
        Channel.release();
    }
};

const DisabledSpan = struct {
    pub inline fn finish(_: *DisabledSpan, outcome: Outcome) void {
        _ = outcome;
    }
};

pub const Span = if (enabled) EnabledSpan else DisabledSpan;

const EnabledContext = struct {
    operation_id: u64,
    parent_operation_id: u64,
    active: bool = true,

    pub fn id(self: EnabledContext) u64 {
        return self.operation_id;
    }

    pub fn parentId(self: EnabledContext) u64 {
        return self.parent_operation_id;
    }

    pub fn finish(self: *EnabledContext) void {
        if (!self.active) return;
        std.debug.assert(current_operation_id == self.operation_id);
        current_operation_id = self.parent_operation_id;
        self.active = false;
        Channel.release();
    }
};

const DisabledContext = struct {
    pub inline fn id(_: DisabledContext) u64 {
        return 0;
    }

    pub inline fn parentId(_: DisabledContext) u64 {
        return 0;
    }

    pub inline fn finish(_: *DisabledContext) void {}
};

pub const Context = if (enabled) EnabledContext else DisabledContext;

const DisabledSuppression = struct {
    pub inline fn deinit(_: *DisabledSuppression) void {}
};

pub const Suppression = if (enabled)
    Channel.Suppression
else
    DisabledSuppression;

pub const Session = struct {
    channel: if (enabled) Channel.Session else void =
        if (enabled) .{} else {},
    producer_id_floor: if (enabled) u64 else void =
        if (enabled) 0 else {},

    pub fn deinit(self: *Session) void {
        if (comptime !enabled) return;
        self.channel.deinit();
    }

    pub fn producerIdFloor(self: *const Session) u64 {
        if (comptime !enabled) return 0;
        return self.producer_id_floor;
    }
};

var next_operation_id = std.atomic.Value(u64).init(1);
var next_producer_id = std.atomic.Value(u64).init(1);
var producer_registry_lock: std.atomic.Mutex = .unlocked;
threadlocal var current_operation_id: u64 = 0;

pub fn install(sink: *const Sink) error{AlreadyInstalled}!Session {
    if (comptime !enabled) {
        return .{};
    }
    lockProducerRegistry();
    defer producer_registry_lock.unlock();
    const producer_id_floor = next_producer_id.load(.acquire);
    return .{
        .channel = try Channel.install(sink),
        .producer_id_floor = producer_id_floor,
    };
}

pub inline fn producerId() u64 {
    if (comptime !enabled) return 0;
    lockProducerRegistry();
    defer producer_registry_lock.unlock();
    return takeId(&next_producer_id);
}

pub inline fn currentOperationId() u64 {
    if (comptime !enabled) return 0;
    return current_operation_id;
}

pub inline fn suppressed() bool {
    if (comptime !enabled) return false;
    return Channel.suppressed();
}

pub inline fn begin(
    producer_id: u64,
    producer: Producer,
    operation: Operation,
    old_address: usize,
    old_len: usize,
    len: usize,
    alignment: usize,
    return_address: usize,
) Span {
    return beginOwned(
        .{
            .producer_id = producer_id,
            .producer = producer,
            .generation = 0,
            .owner_cookie = 0,
        },
        operation,
        old_address,
        old_len,
        len,
        alignment,
        return_address,
    );
}

pub inline fn beginOwned(
    identity: Identity,
    operation: Operation,
    old_address: usize,
    old_len: usize,
    len: usize,
    alignment: usize,
    return_address: usize,
) Span {
    return beginEvent(
        identity,
        operation,
        .none,
        .none,
        old_address,
        old_len,
        len,
        alignment,
        return_address,
    );
}

pub inline fn beginLifecycle(
    identity: Identity,
    disposition: LifecycleDisposition,
    reason: LifecycleReason,
    return_address: usize,
) Span {
    std.debug.assert(disposition != .none);
    std.debug.assert(reason != .none);
    return beginEvent(
        identity,
        .lifecycle,
        disposition,
        reason,
        0,
        0,
        0,
        1,
        return_address,
    );
}

inline fn beginEvent(
    identity: Identity,
    operation: Operation,
    lifecycle_disposition: LifecycleDisposition,
    lifecycle_reason: LifecycleReason,
    old_address: usize,
    old_len: usize,
    len: usize,
    alignment: usize,
    return_address: usize,
) Span {
    if (comptime !enabled) {
        return .{};
    }
    std.debug.assert(identity.producer_id != 0);
    if (identity.owner_cookie == 0) {
        std.debug.assert(identity.generation == 0);
    }
    const sink = Channel.acquire() orelse return inactiveSpan();
    const operation_id = takeId(&next_operation_id);
    const parent_operation_id = current_operation_id;
    current_operation_id = operation_id;
    return .{
        .sink = sink,
        .operation_id = operation_id,
        .parent_operation_id = parent_operation_id,
        .producer_id = identity.producer_id,
        .producer = identity.producer,
        .generation = identity.generation,
        .owner_cookie = identity.owner_cookie,
        .operation = operation,
        .lifecycle_disposition = lifecycle_disposition,
        .lifecycle_reason = lifecycle_reason,
        .old_address = old_address,
        .old_len = old_len,
        .len = len,
        .alignment = alignment,
        .return_address = return_address,
    };
}

pub inline fn beginContext() Context {
    if (comptime !enabled) return .{};
    _ = Channel.acquire() orelse return inactiveContext();
    const operation_id = takeId(&next_operation_id);
    const parent_operation_id = current_operation_id;
    current_operation_id = operation_id;
    return .{
        .operation_id = operation_id,
        .parent_operation_id = parent_operation_id,
    };
}

pub inline fn suppress() Suppression {
    if (comptime !enabled) return .{};
    return Channel.suppress();
}

fn inactiveSpan() EnabledSpan {
    return .{
        .sink = undefined,
        .operation_id = 0,
        .parent_operation_id = 0,
        .producer_id = 0,
        .producer = .custom,
        .generation = 0,
        .owner_cookie = 0,
        .operation = .alloc,
        .lifecycle_disposition = .none,
        .lifecycle_reason = .none,
        .old_address = 0,
        .old_len = 0,
        .len = 0,
        .alignment = 0,
        .return_address = 0,
        .active = false,
    };
}

fn lockProducerRegistry() void {
    while (!producer_registry_lock.tryLock()) std.atomic.spinLoopHint();
}

fn inactiveContext() EnabledContext {
    return .{
        .operation_id = 0,
        .parent_operation_id = 0,
        .active = false,
    };
}

fn takeId(counter: *std.atomic.Value(u64)) u64 {
    const id = counter.fetchAdd(1, .monotonic);
    if (id == 0 or id == std.math.maxInt(u64)) {
        @panic("allocator observation identifier exhausted");
    }
    return id;
}
