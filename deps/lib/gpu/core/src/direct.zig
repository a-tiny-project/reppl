const std = @import("std");
const builtin = @import("builtin");
const gpu = @import("root.zig");
const abi = @import("gpu_abi");

pub const Error = gpu.BackendError;
pub const StateId = u128;
pub const OwnerKey = struct { value: u128, generation: u64 };
pub const ObjectKind = enum { kernel, buffer, stream };
pub const ObjectRef = struct { state: StateId, kind: ObjectKind, id: u64, generation: u64 };
pub const InvocationRef = struct { state: StateId, service: u64, generation: u64 };
pub const SnapshotRef = struct { invocation: InvocationRef, generation: u64 };
pub const max_site_bytes = 128;
pub const max_arguments = gpu.contract.max_launch_arguments;
pub const max_scalar_bytes = max_arguments * @sizeOf(u64);

pub const Site = struct {
    bytes: [max_site_bytes]u8 = undefined,
    len: usize = 0,

    pub fn init(value: []const u8) Error!Site {
        if (value.len > max_site_bytes) return error.CapacityExceeded;
        var result = Site{};
        @memcpy(result.bytes[0..value.len], value);
        result.len = value.len;
        return result;
    }

    pub fn text(self: *const Site) []const u8 {
        return self.bytes[0..self.len];
    }
};
pub const Stage = enum { preparation, launch, fill, transfer, completion, caller };
pub const Failure = struct { cause: anyerror, stage: Stage, site: Site };
pub const StepOutcome = union(enum) { accepted, failed: Failure };

pub const Prefix = struct {
    launches: u64 = 0,
    fills: u64 = 0,
    attempted_launches: u64 = 0,
    attempted_fills: u64 = 0,
    writes: u64 = 0,
    attempted_writes: u64 = 0,
};
pub const Release = union(enum) { released, unknown: Failure };
pub const Result = struct {
    invocation: InvocationRef,
    owner: OwnerKey,
    failure: ?Failure,
    prefix: Prefix,
    outputs_may_be_modified: bool,
    release: Release,
};
pub const CapacityDetail = struct {
    class: enum { retained_objects, arguments, scalar_bytes, site_bytes },
    limit: usize,
    used: usize,
    requested: usize,
};
pub const Limits = struct {
    retained_objects: usize,
    arguments: usize,
    scalar_bytes: usize,
    site_bytes: usize,
};
pub const StepLimits = struct { arguments: usize, scalar_bytes: usize, site_bytes: usize };
pub const Admission = struct { resources: []const ObjectRef, step: StepLimits };
pub const Requirements = struct {
    service_bytes: usize,
    retained_bytes: usize,
    host_reserved_bytes: usize,
    driver_private_bytes: enum { unmeasured } = .unmeasured,
};

pub fn requirements(limits: Limits) error{ Overflow, CapacityExceeded }!Requirements {
    if (limits.arguments > max_arguments or limits.scalar_bytes > max_scalar_bytes or
        limits.site_bytes > max_site_bytes) return error.CapacityExceeded;
    const retained = try std.math.mul(usize, limits.retained_objects, @sizeOf(ObjectRef));
    return .{
        .service_bytes = @sizeOf(Service),
        .retained_bytes = retained,
        .host_reserved_bytes = try std.math.add(usize, @sizeOf(Service), retained),
    };
}

const identity_threads = builtin.os.tag != .freestanding and builtin.os.tag != .wasi and !builtin.single_threaded;
const IdentityCounter = if (!identity_threads) struct {
    value: u64 = 1,

    fn next(self: *@This()) error{IdentityExhausted}!u64 {
        return takeIdentity(&self.value);
    }
} else if (@bitSizeOf(usize) >= 64) struct {
    value: std.atomic.Value(u64) = .init(1),

    fn next(self: *@This()) error{IdentityExhausted}!u64 {
        var current = self.value.load(.monotonic);
        while (current != std.math.maxInt(u64)) {
            if (self.value.cmpxchgWeak(current, current + 1, .monotonic, .monotonic)) |observed| {
                current = observed;
            } else return current;
        }
        return error.IdentityExhausted;
    }
} else struct {
    guard: std.atomic.Value(u32) = .init(0),
    value: u64 = 1,

    fn next(self: *@This()) error{IdentityExhausted}!u64 {
        while (self.guard.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) {
            std.atomic.spinLoopHint();
        }
        defer self.guard.store(0, .release);
        return takeIdentity(&self.value);
    }
};

var identity_counter: IdentityCounter = .{};
pub fn issueIdentity() error{IdentityExhausted}!u64 {
    return identity_counter.next();
}

fn takeIdentity(next: *u64) error{IdentityExhausted}!u64 {
    if (next.* == std.math.maxInt(u64)) return error.IdentityExhausted;
    const id = next.*;
    next.* += 1;
    return id;
}

pub const Guard = struct {
    identity: StateId = 0,
    service: ?*Service = null,
    poisoned: bool = false,
    closed: bool = false,

    pub fn ensureIdentity(self: *Guard) Error!StateId {
        if (self.closed) return error.ClosedState;
        if (self.identity == 0) self.identity = try issueIdentity();
        return self.identity;
    }

    pub fn rawAdmission(self: *const Guard) Error!void {
        if (self.closed) return error.ClosedState;
        if (self.poisoned) return error.RuntimePoisoned;
        if (self.service) |service| if (service.phase != .idle) return error.InvocationBusy;
    }

    pub fn mutable(self: *const Guard, id: u64) Error!void {
        if (self.service) |service| {
            for (service.retained[0..service.retained_count]) |object| {
                if (object.id == id) return error.InvocationBusy;
            }
        }
    }

    pub fn readAdmission(self: *const Guard) Error!void {
        if (self.closed) return error.ClosedState;
        if (self.service) |service| {
            if (service.phase == .entered) return error.InvocationBusy;
            if (service.phase == .quarantined) return error.ReleaseUnknown;
        }
    }

    pub fn destroyable(self: *const Guard) Error!void {
        if (self.service != null) return error.InvocationBusy;
    }
};

pub const Buffer = struct {
    object: ObjectRef,
    descriptor_offset: usize = 0,
    descriptor_bytes: usize,
    access: gpu.contract.BufferAccess,
};
pub const TupleInput = struct {
    loaded_kernel: ObjectRef,
    buffers: []const Buffer,
    scalars: []const abi.ScalarArgument,
    argument_order: []const gpu.PhysicalArgument,
    geometry: abi.LaunchGeometry,
    binding_revision: u64,
    diagnostic_identity: []const u8,
};
pub const Tuple = struct {
    loaded_kernel: ObjectRef,
    buffers: [max_arguments]Buffer = undefined,
    scalars: [max_arguments]abi.ScalarArgument = undefined,
    argument_order: [max_arguments]gpu.PhysicalArgument = undefined,
    buffer_count: usize,
    scalar_count: usize,
    geometry: abi.LaunchGeometry,
    binding_revision: u64,
    site: Site,
    words: [max_arguments]u64 = undefined,
    entry: usize = 0,
};
pub const ObjectInfo = struct {
    bytes: usize = 0,
    ownership: gpu.BufferOwnership = .backend,
    word_aligned: bool = true,
};
pub const Effect = struct { published: bool, failure: ?anyerror = null, stage: Stage = .launch };
pub const Adapter = struct {
    ptr: *anyopaque,
    guard: *Guard,
    kind: gpu.BackendKind,
    vtable: *const VTable,

    pub const VTable = struct {
        inspect: *const fn (*anyopaque, ObjectKind, u64) Error!ObjectInfo,
        prepare: *const fn (*anyopaque, *Tuple) Error!void,
        launch: *const fn (*anyopaque, *const Tuple, ?ObjectRef) Effect,
        fill: *const fn (*anyopaque, ObjectRef, u32, ?ObjectRef) Effect,
        write: *const fn (*anyopaque, ObjectRef, []const u8, ?ObjectRef) Effect,
        complete: *const fn (*anyopaque, ?ObjectRef) anyerror!void,
        destroy: *const fn (*anyopaque, u64) void,
    };
};
pub const Capability = enum {
    recordInvocation,
    CaptureRef,
    graph_rebind,
    epochs,
    external_waits,
    WaitRecord,
    pollWait,
    recoverBundle,
    recovery_protocol,
    polling,
    budgeted_drain,
};
pub fn requireCapability(_: Capability) error{UnsupportedCapability}!void {
    return error.UnsupportedCapability;
}

pub const Status = struct {
    phase: enum { idle, entered, terminal, quarantined },
    closing: bool,
    poisoned: bool,
    retained_objects: usize,
    delivered: bool,
};

pub const Service = struct {
    allocator: std.mem.Allocator,
    identity: u64,
    limits: Limits,
    admitted: StepLimits = undefined,
    adapter: Adapter,
    retained: []ObjectRef,
    retained_count: usize = 0,
    phase: @FieldType(Status, "phase") = .idle,
    closing: bool = false,
    delivered: bool = false,
    generation: u64 = 0,
    snapshot_generation: u64 = 0,
    snapshot_ready: bool = false,
    owner: OwnerKey = .{ .value = 0, .generation = 0 },
    stream: ?ObjectRef = null,
    tuple: Tuple = undefined,
    prefix: Prefix = .{},
    failure: ?Failure = null,
    terminal: Result = undefined,
    capacity_detail: ?CapacityDetail = null,

    pub fn reserve(
        allocator: std.mem.Allocator,
        handle: gpu.BackendHandle,
        limits: Limits,
    ) Error!*Service {
        const get = handle.vtable.direct_adapter orelse return error.UnsupportedPreparedBackend;
        const adapter = get(handle.ptr);
        if (adapter.kind != .cpu and adapter.kind != .cuda) return error.UnsupportedPreparedBackend;
        if (limits.arguments > max_arguments or limits.scalar_bytes > max_scalar_bytes or
            limits.site_bytes > max_site_bytes) return error.CapacityExceeded;
        _ = try requirements(limits);
        _ = try adapter.guard.ensureIdentity();
        try adapter.guard.rawAdmission();
        if (adapter.guard.service != null) return error.InvocationBusy;
        const service_identity = try issueIdentity();
        const self = try allocator.create(Service);
        errdefer allocator.destroy(self);
        const retained = try allocator.alloc(ObjectRef, limits.retained_objects);
        self.* = .{
            .allocator = allocator,
            .identity = service_identity,
            .limits = limits,
            .adapter = adapter,
            .retained = retained,
        };
        adapter.guard.service = self;
        return self;
    }

    pub fn status(self: *const Service) Status {
        return .{
            .phase = self.phase,
            .closing = self.closing,
            .poisoned = self.adapter.guard.poisoned,
            .retained_objects = self.retained_count,
            .delivered = self.delivered,
        };
    }

    pub fn object(self: *Service, kind: ObjectKind, id: u64) Error!ObjectRef {
        if (self.adapter.guard.closed) return error.ClosedState;
        _ = try self.adapter.vtable.inspect(self.adapter.ptr, kind, id);
        return .{ .state = self.adapter.guard.identity, .kind = kind, .id = id, .generation = id };
    }

    fn inspect(self: *Service, object_ref: ObjectRef, kind: ObjectKind) Error!ObjectInfo {
        if (self.adapter.guard.closed) return error.ClosedState;
        if (object_ref.state != self.adapter.guard.identity) return error.ForeignState;
        if (object_ref.kind != kind) return error.WrongObjectKind;
        if (object_ref.generation != object_ref.id) return error.StaleObject;
        return self.adapter.vtable.inspect(self.adapter.ptr, kind, object_ref.id);
    }

    fn retain(self: *Service, value: ObjectRef) Error!void {
        for (self.retained[0..self.retained_count]) |existing| {
            if (std.meta.eql(existing, value)) return;
        }
        if (self.retained_count == self.retained.len) {
            self.capacity_detail = .{
                .class = .retained_objects,
                .limit = self.retained.len,
                .used = self.retained_count,
                .requested = 1,
            };
            return error.CapacityExceeded;
        }
        self.retained[self.retained_count] = value;
        self.retained_count += 1;
    }

    pub fn begin(
        self: *Service,
        owner: OwnerKey,
        stream: ?ObjectRef,
        lane: u32,
        admission: Admission,
    ) Error!InvocationRef {
        if (self.closing or self.adapter.guard.closed) return error.ClosedState;
        if (self.adapter.guard.poisoned) return error.RuntimePoisoned;
        if (self.phase != .idle) return error.InvocationBusy;
        if (lane != 0) return error.UnsupportedLane;
        if ((self.adapter.kind == .cuda) != (stream != null)) return error.InvalidStream;
        if (self.generation == std.math.maxInt(u64)) return error.IdentityExhausted;
        self.capacity_detail = null;
        inline for (.{ "arguments", "scalar_bytes", "site_bytes" }) |field| {
            const requested = @field(admission.step, field);
            const limit = @field(self.limits, field);
            if (requested > limit) {
                self.capacity_detail = .{
                    .class = @field(@FieldType(CapacityDetail, "class"), field),
                    .limit = limit,
                    .used = 0,
                    .requested = requested,
                };
                return error.CapacityExceeded;
            }
        }
        std.debug.assert(self.retained_count == 0);
        const previous_owner = self.owner;
        self.owner = owner;
        errdefer {
            self.retained_count = 0;
            self.owner = previous_owner;
        }
        if (stream) |value| {
            _ = try self.inspect(value, .stream);
            try self.retain(value);
        }
        for (admission.resources) |resource| {
            _ = try self.inspect(resource, resource.kind);
            try self.retain(resource);
        }
        self.generation += 1;
        self.admitted = admission.step;
        self.stream = stream;
        self.phase = .entered;
        self.prefix = .{};
        self.failure = null;
        self.delivered = false;
        return self.current();
    }

    fn requireRetained(self: *const Service, value: ObjectRef) Error!void {
        for (self.retained[0..self.retained_count]) |existing| {
            if (std.meta.eql(existing, value)) return;
        }
        return error.UnadmittedObject;
    }

    fn current(self: *const Service) InvocationRef {
        return .{
            .state = self.adapter.guard.identity,
            .service = self.identity,
            .generation = self.generation,
        };
    }

    fn check(self: *const Service, invocation: InvocationRef) Error!void {
        if (invocation.state != self.adapter.guard.identity) return error.ForeignState;
        if (invocation.service != self.identity or invocation.generation != self.generation or
            self.phase == .idle) return error.StaleInvocation;
    }

    fn entered(self: *const Service, invocation: InvocationRef) Error!void {
        try self.check(invocation);
        if (self.phase != .entered or self.failure != null) return error.RuntimePoisoned;
        if (self.closing) return error.ClosedState;
    }

    pub fn prepareTuple(
        self: *Service,
        invocation: InvocationRef,
        input: TupleInput,
    ) Error!SnapshotRef {
        try self.entered(invocation);
        if (self.snapshot_ready) return error.SnapshotBusy;
        if (self.snapshot_generation == std.math.maxInt(u64)) return error.IdentityExhausted;
        self.capacity_detail = null;
        if (input.diagnostic_identity.len > self.admitted.site_bytes) {
            self.capacity_detail = .{
                .class = .site_bytes,
                .limit = self.admitted.site_bytes,
                .used = 0,
                .requested = input.diagnostic_identity.len,
            };
            return error.CapacityExceeded;
        }
        if (input.buffers.len > self.admitted.arguments) {
            self.capacity_detail = .{
                .class = .arguments,
                .limit = self.admitted.arguments,
                .used = 0,
                .requested = input.buffers.len,
            };
            return error.CapacityExceeded;
        }
        if (input.scalars.len > self.admitted.arguments - input.buffers.len) {
            self.capacity_detail = .{
                .class = .arguments,
                .limit = self.admitted.arguments,
                .used = input.buffers.len,
                .requested = input.scalars.len,
            };
            return error.CapacityExceeded;
        }
        var scalar_bytes: usize = 0;
        for (input.scalars) |scalar| scalar_bytes += scalar.byteSize();
        if (scalar_bytes > self.admitted.scalar_bytes) {
            self.capacity_detail = .{
                .class = .scalar_bytes,
                .limit = self.admitted.scalar_bytes,
                .used = 0,
                .requested = scalar_bytes,
            };
            return error.CapacityExceeded;
        }
        _ = try gpu.arguments.Layout.init(
            input.buffers.len,
            input.scalars.len,
            input.argument_order,
        );
        _ = try self.inspect(input.loaded_kernel, .kernel);
        try self.requireRetained(input.loaded_kernel);
        var candidate = Tuple{
            .loaded_kernel = input.loaded_kernel,
            .buffer_count = input.buffers.len,
            .scalar_count = input.scalars.len,
            .geometry = input.geometry,
            .binding_revision = input.binding_revision,
            .site = try Site.init(input.diagnostic_identity),
        };
        @memcpy(candidate.buffers[0..input.buffers.len], input.buffers);
        @memcpy(candidate.scalars[0..input.scalars.len], input.scalars);
        @memcpy(candidate.argument_order[0..input.argument_order.len], input.argument_order);
        for (input.buffers) |buffer| {
            const info = try self.inspect(buffer.object, .buffer);
            try self.requireRetained(buffer.object);
            if (buffer.descriptor_offset != 0 or buffer.descriptor_bytes != info.bytes) {
                return error.InvalidBuffer;
            }
        }
        try self.adapter.vtable.prepare(self.adapter.ptr, &candidate);
        self.tuple.loaded_kernel = candidate.loaded_kernel;
        self.tuple.buffer_count = candidate.buffer_count;
        self.tuple.scalar_count = candidate.scalar_count;
        self.tuple.geometry = candidate.geometry;
        self.tuple.binding_revision = candidate.binding_revision;
        self.tuple.entry = candidate.entry;
        self.tuple.site.len = candidate.site.len;
        @memcpy(self.tuple.site.bytes[0..candidate.site.len], candidate.site.text());
        @memcpy(self.tuple.buffers[0..input.buffers.len], candidate.buffers[0..input.buffers.len]);
        @memcpy(self.tuple.scalars[0..input.scalars.len], candidate.scalars[0..input.scalars.len]);
        @memcpy(
            self.tuple.argument_order[0..input.argument_order.len],
            candidate.argument_order[0..input.argument_order.len],
        );
        @memcpy(
            self.tuple.words[0..input.argument_order.len],
            candidate.words[0..input.argument_order.len],
        );
        self.snapshot_generation += 1;
        self.snapshot_ready = true;
        return .{ .invocation = invocation, .generation = self.snapshot_generation };
    }

    pub fn describe(self: *const Service, snapshot: SnapshotRef) Error!*const Tuple {
        try self.check(snapshot.invocation);
        if (!self.snapshot_ready or snapshot.generation != self.snapshot_generation) {
            return error.StaleSnapshot;
        }
        return &self.tuple;
    }

    pub fn submit(self: *Service, snapshot: SnapshotRef) Error!StepOutcome {
        try self.entered(snapshot.invocation);
        if (!self.snapshot_ready or snapshot.generation != self.snapshot_generation) {
            return error.StaleSnapshot;
        }
        if (self.prefix.attempted_launches == std.math.maxInt(u64)) return error.IdentityExhausted;
        const effect = self.adapter.vtable.launch(self.adapter.ptr, &self.tuple, self.stream);
        self.snapshot_ready = false;
        if (effect.published) self.prefix.attempted_launches += 1;
        if (effect.failure) |err| {
            self.fail(err, effect.stage, self.tuple.site);
            return .{ .failed = self.failure.? };
        }
        self.prefix.launches += 1;
        return .accepted;
    }

    pub fn fill(
        self: *Service,
        invocation: InvocationRef,
        buffer: ObjectRef,
        pattern: u32,
        diagnostic: []const u8,
    ) Error!StepOutcome {
        try self.entered(invocation);
        if (self.snapshot_ready) return error.SnapshotBusy;
        self.capacity_detail = null;
        if (diagnostic.len > self.admitted.site_bytes) {
            self.capacity_detail = .{
                .class = .site_bytes,
                .limit = self.admitted.site_bytes,
                .used = 0,
                .requested = diagnostic.len,
            };
            return error.CapacityExceeded;
        }
        const site = try Site.init(diagnostic);
        const info = try self.inspect(buffer, .buffer);
        try self.requireRetained(buffer);
        if (info.bytes % @sizeOf(u32) != 0 or !info.word_aligned) return error.InvalidBuffer;
        if (self.prefix.attempted_fills == std.math.maxInt(u64)) return error.IdentityExhausted;
        const effect = self.adapter.vtable.fill(self.adapter.ptr, buffer, pattern, self.stream);
        if (effect.published) self.prefix.attempted_fills += 1;
        if (effect.failure) |err| {
            self.fail(err, .fill, site);
            return .{ .failed = self.failure.? };
        }
        self.prefix.fills += 1;
        return .accepted;
    }

    fn fail(self: *Service, cause: anyerror, stage: Stage, site: Site) void {
        if (self.failure == null) self.failure = .{ .cause = cause, .stage = stage, .site = site };
        self.adapter.guard.poisoned = true;
    }

    pub fn writeBuffer(
        self: *Service,
        invocation: InvocationRef,
        buffer: ObjectRef,
        bytes: []const u8,
        diagnostic: []const u8,
    ) Error!StepOutcome {
        try self.entered(invocation);
        if (self.snapshot_ready) return error.SnapshotBusy;
        self.capacity_detail = null;
        if (diagnostic.len > self.admitted.site_bytes) {
            self.capacity_detail = .{
                .class = .site_bytes,
                .limit = self.admitted.site_bytes,
                .used = 0,
                .requested = diagnostic.len,
            };
            return error.CapacityExceeded;
        }
        const site = try Site.init(diagnostic);
        const info = try self.inspect(buffer, .buffer);
        try self.requireRetained(buffer);
        if (bytes.len > info.bytes) return error.InvalidBuffer;
        if (bytes.len == 0) return .accepted;
        if (self.prefix.attempted_writes == std.math.maxInt(u64)) return error.IdentityExhausted;
        const effect = self.adapter.vtable.write(self.adapter.ptr, buffer, bytes, self.stream);
        if (effect.published) self.prefix.attempted_writes += 1;
        if (effect.failure) |err| {
            self.fail(err, effect.stage, site);
            return .{ .failed = self.failure.? };
        }
        self.prefix.writes += 1;
        return .accepted;
    }

    pub fn abort(
        self: *Service,
        invocation: InvocationRef,
        cause: anyerror,
        diagnostic: []const u8,
    ) Error!void {
        try self.check(invocation);
        if (self.phase != .entered) return error.StaleInvocation;
        self.fail(cause, .caller, try Site.init(diagnostic));
    }

    pub fn complete(self: *Service, invocation: InvocationRef) Error!Result {
        try self.check(invocation);
        if (self.delivered) return error.ResultAlreadyDelivered;
        if (self.snapshot_ready and self.failure == null) return error.SnapshotBusy;
        if (self.phase == .entered) {
            var release: Release = .released;
            self.adapter.vtable.complete(self.adapter.ptr, self.stream) catch |err| {
                const failure = Failure{
                    .cause = err,
                    .stage = .completion,
                    .site = try Site.init("completion"),
                };
                self.fail(err, .completion, failure.site);
                release = .{ .unknown = failure };
            };
            self.snapshot_ready = false;
            self.terminal = .{
                .invocation = invocation,
                .owner = self.owner,
                .failure = self.failure,
                .prefix = self.prefix,
                .outputs_may_be_modified = self.prefix.attempted_launches != 0 or
                    self.prefix.attempted_fills != 0 or self.prefix.attempted_writes != 0,
                .release = release,
            };
            self.phase = if (release == .released) .terminal else .quarantined;
        }
        self.delivered = true;
        return self.terminal;
    }

    pub fn failAndComplete(
        self: *Service,
        invocation: InvocationRef,
        failure: Failure,
    ) Error!Result {
        try self.check(invocation);
        if (self.delivered) return error.ResultAlreadyDelivered;
        self.fail(failure.cause, failure.stage, failure.site);
        if (self.phase != .entered) self.terminal.failure = self.failure;
        return self.complete(invocation);
    }

    pub fn acknowledge(self: *Service, invocation: InvocationRef) Error!void {
        try self.check(invocation);
        if (!self.delivered) return error.ResultNotDelivered;
        if (self.phase == .quarantined) return error.ReleaseUnknown;
        if (self.phase != .terminal) return error.InvocationBusy;
        self.retained_count = 0;
        self.phase = .idle;
    }

    pub fn close(self: *Service) Error!Status {
        self.closing = true;
        if (self.phase == .entered) {
            if (self.snapshot_ready) self.fail(error.ClosedState, .caller, self.tuple.site);
            const delivered = self.delivered;
            _ = try self.complete(self.current());
            self.delivered = delivered;
        }
        return self.status();
    }

    pub fn destroyObject(self: *Service, value: ObjectRef) Error!void {
        _ = try self.inspect(value, value.kind);
        try self.adapter.guard.mutable(value.id);
        self.adapter.vtable.destroy(self.adapter.ptr, value.id);
    }

    pub fn deinit(self: *Service) Error!void {
        if (self.phase == .quarantined) return error.ReleaseUnknown;
        if (self.phase != .idle) return error.InvocationBusy;
        self.adapter.guard.service = null;
        if (self.closing) self.adapter.guard.closed = true;
        const allocator = self.allocator;
        allocator.free(self.retained);
        allocator.destroy(self);
    }
};

const Fixture = struct {
    guard: Guard = .{},
    observed: [2]Tuple = undefined,
    launches: usize = 0,
    fills: usize = 0,
    fill_failure: ?anyerror = null,
    completions: usize = 0,
    destructions: usize = 0,
    launch_failure: ?anyerror = null,
    completion_failure: ?anyerror = null,
    publish: bool = true,

    fn handle(self: *Fixture) gpu.BackendHandle {
        return .{ .ptr = self, .kind = .cpu, .vtable = &handle_vtable };
    }
    fn adapter(ptr: *anyopaque) Adapter {
        const self: *Fixture = @ptrCast(@alignCast(ptr));
        return .{ .ptr = self, .guard = &self.guard, .kind = .cpu, .vtable = &adapter_vtable };
    }
    fn caps(_: *anyopaque) gpu.BackendError!gpu.BackendCapabilities {
        return .{
            .identity = .{ .backend = .cpu, .family = .native_cpu, .name = "direct fixture" },
        };
    }
    fn inspect(_: *anyopaque, kind: ObjectKind, id: u64) Error!ObjectInfo {
        if (id == 1) {
            if (kind != .kernel) return error.WrongObjectKind;
            return .{};
        }
        if (id == 2 or id == 3) {
            if (kind != .buffer) return error.WrongObjectKind;
            return .{ .bytes = 32 };
        }
        return error.StaleObject;
    }
    fn prepare(_: *anyopaque, tuple: *Tuple) Error!void {
        const layout = try gpu.arguments.Layout.init(
            tuple.buffer_count,
            tuple.scalar_count,
            tuple.argument_order[0 .. tuple.buffer_count + tuple.scalar_count],
        );
        for (tuple.buffers[0..tuple.buffer_count], 0..) |buffer, index| {
            tuple.words[layout.buffers[index]] = buffer.object.id;
        }
        for (tuple.scalars[0..tuple.scalar_count], 0..) |scalar, index| tuple.words[layout.scalars[index]] = switch (scalar) {
            .i32 => |v| @as(u32, @bitCast(v)),
            .u32 => |v| v,
            .i64 => |v| @bitCast(v),
            .u64 => |v| v,
            .f32 => |v| @as(u32, @bitCast(v)),
            .f64 => |v| @bitCast(v),
        };
    }
    fn launch(ptr: *anyopaque, tuple: *const Tuple, _: ?ObjectRef) Effect {
        const self: *Fixture = @ptrCast(@alignCast(ptr));
        std.debug.assert(self.guard.service.?.snapshot_ready);
        if (self.launches < self.observed.len) self.observed[self.launches] = tuple.*;
        self.launches += 1;
        return .{ .published = self.publish, .failure = self.launch_failure };
    }
    fn fill(ptr: *anyopaque, _: ObjectRef, _: u32, _: ?ObjectRef) Effect {
        const self: *Fixture = @ptrCast(@alignCast(ptr));
        self.fills += 1;
        return .{ .published = true, .failure = self.fill_failure };
    }
    fn complete(ptr: *anyopaque, _: ?ObjectRef) anyerror!void {
        const self: *Fixture = @ptrCast(@alignCast(ptr));
        self.completions += 1;
        if (self.completion_failure) |err| return err;
    }
    fn write(_: *anyopaque, _: ObjectRef, _: []const u8, _: ?ObjectRef) Effect {
        return .{ .published = true, .stage = .transfer };
    }
    fn destroy(ptr: *anyopaque, _: u64) void {
        const self: *Fixture = @ptrCast(@alignCast(ptr));
        self.destructions += 1;
    }
    fn begin(
        service: *Service,
        owner: OwnerKey,
        stream: ?ObjectRef,
        lane: u32,
        mask: u3,
    ) Error!InvocationRef {
        var refs: [3]ObjectRef = undefined;
        var used: usize = 0;
        for (1..4) |id| {
            if (mask & (@as(u3, 1) << @as(u2, @intCast(id - 1))) != 0) {
                refs[used] = try service.object(if (id == 1) .kernel else .buffer, id);
                used += 1;
            }
        }
        return service.begin(owner, stream, lane, .{ .resources = refs[0..used], .step = .{
            .arguments = service.limits.arguments,
            .scalar_bytes = service.limits.scalar_bytes,
            .site_bytes = service.limits.site_bytes,
        } });
    }
    fn input(
        service: *Service,
        buffers: []const Buffer,
        scalars: []const abi.ScalarArgument,
        order: []const gpu.PhysicalArgument,
    ) !TupleInput {
        return .{
            .loaded_kernel = try service.object(.kernel, 1),
            .buffers = buffers,
            .scalars = scalars,
            .argument_order = order,
            .geometry = .{
                .grid = .{ 2, 3, 4 },
                .threadgroup = .{ 5, 6, 7 },
                .dynamic_shared_memory_bytes = 16,
            },
            .binding_revision = 0x1_0000_0001,
            .diagnostic_identity = "initial16",
        };
    }
    const handle_vtable: gpu.BackendVTable = .{
        .query_capabilities = caps,
        .direct_adapter = adapter,
    };
    const adapter_vtable: Adapter.VTable = .{
        .inspect = inspect,
        .prepare = prepare,
        .launch = launch,
        .fill = fill,
        .write = write,
        .complete = complete,
        .destroy = destroy,
    };
};
