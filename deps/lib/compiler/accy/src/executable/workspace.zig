const std = @import("std");
const builtin = @import("builtin");
const choir = @import("choir");
const gpu = @import("gpu");
const gpu_cpu = @import("gpu_cpu");
const gpu_abi = @import("gpu_abi");
const executable = @import("root.zig");
const artifact = @import("../artifact/root.zig");
const topology_mod = @import("topology.zig");
const control_mod = @import("control.zig");
const preparation = @import("../preparation/root.zig");

pub const Limits = struct {
    max_in_flight: usize,
    control: control_mod.Limits = .{
        .depth = std.math.maxInt(usize),
        .carries = std.math.maxInt(usize),
        .work = std.math.maxInt(u64),
        .arguments = gpu.contract.max_launch_arguments,
    },
    pub const single: Limits = .{ .max_in_flight = 1 };
};

pub const Overload = struct {
    limit_name: enum { max_in_flight, slot_generation, slot_drain_failed },
    limit: usize,
    used: usize,
    requested: usize,
    byte_limit: usize,
    bytes_used: usize,
    bytes_requested: usize,
};

pub const Requirements = struct {
    max_in_flight: usize,
    binding_entries_per_slot: usize,
    buffer_handles_per_slot: usize,
    runtime_scalars_per_slot: usize,
    carry_entries: usize,
    max_launch_arguments: usize,
    streams_per_slot: usize,
    events_per_slot: usize,
    wait_entries_per_slot: usize,
    slot_metadata_bytes: usize,
    slot_lease_bytes: usize,
    slot_buffer_bytes: usize,
    slot_backend_record_bytes: usize,
    program_metadata_bytes: usize,
    total_bytes: usize,
    control: executable.binding.ControlRequirements,
};

pub const Usage = struct {
    slots: usize,
    leased: usize,
    retired: usize,
    drain_failed: usize,
    buffer_handles_reserved: usize,
    buffer_handles_used: usize,
    binding_entries_reserved: usize,
    binding_entries_used: usize,
};

fn bytesOf(comptime T: type, count: usize) error{Overflow}!usize {
    return std.math.mul(usize, count, @sizeOf(T));
}

pub const PreparedProgram = struct {
    allocator: std.mem.Allocator,
    fragment: *executable.LoadedFragment,
    graph: executable.OwnedLaunchGraphPlan,
    control: control_mod.Program,
    kernel_abis: []control_mod.OwnedAbi,
    memory: artifact.plan.BackendMemoryPlan,
    generation: u64,
    buffer_bytes: usize,
    metadata_bytes: usize,
    topology: topology_mod.Topology,
    owned_queues: bool,
    backend_kind: gpu.BackendKind,
    minimum_buffer_alignment: u32,
    runtime_offsets: []usize,

    pub fn init(fragment: *executable.LoadedFragment, allocator: std.mem.Allocator, template: ?executable.LaunchGraphPlan, refusal: ?*topology_mod.Refusal, control_limits: control_mod.Limits) !PreparedProgram {
        var graph = try fragment.createLaunchGraphPlan(allocator, .{});
        errdefer graph.deinit();
        const output_roots = try allocator.alloc(preparation.control.Value, fragment.artifactPlan().output_slot_ids.len);
        defer allocator.free(output_roots);
        for (fragment.artifactPlan().output_slot_ids, output_roots) |source, *destination| destination.* = std.math.cast(preparation.control.Value, source) orelse return error.InvalidControl;
        var control = try control_mod.Program.initRooted(
            allocator,
            graph.control,
            fragment.artifactPlan().slots.len,
            graph.nodes.len,
            output_roots,
            control_limits,
        );
        errdefer control.deinit();
        const kernel_abis = try allocator.alloc(control_mod.OwnedAbi, fragment.kernelCount());
        errdefer allocator.free(kernel_abis);
        var abi_count: usize = 0;
        errdefer for (kernel_abis[0..abi_count]) |*abi| abi.deinit();
        for (fragment.artifactPlan().kernels.items, kernel_abis) |kernel, *abi| {
            abi.* = try control_mod.OwnedAbi.init(allocator, kernel.control_arguments);
            abi_count += 1;
        }
        var memory = try artifact.createBackendMemoryPlan(allocator, fragment.artifactPlan());
        errdefer memory.deinit();
        var bytes: usize = 0;
        for (fragment.artifactPlan().slots) |slot| {
            if (slot.role.input or (slot.role.constant and slot.constantBytes() != null)) {
                bytes = try std.math.add(usize, bytes, try executable.binding.physicalByteSize(slot.byte_size orelse return error.UnsupportedOperation));
            }
        }
        for (memory.allocations) |allocation| {
            bytes = try std.math.add(usize, bytes, try executable.binding.physicalByteSize(allocation.byte_size));
        }
        for (fragment.artifactPlan().kernels.items) |kernel| {
            if (kernel.element_count_argument == .device_buffer_u32) bytes = try std.math.add(usize, bytes, @sizeOf(u32));
        }
        const runtime_offsets = try allocator.alloc(usize, fragment.kernelCount() + 1);
        errdefer allocator.free(runtime_offsets);
        var runtime_total: usize = 0;
        for (fragment.artifactPlan().kernels.items, runtime_offsets[0 .. runtime_offsets.len - 1]) |kernel, *offset| {
            offset.* = runtime_total;
            runtime_total = try std.math.add(usize, runtime_total, kernel.runtime_scalar_argument_count);
        }
        runtime_offsets[runtime_offsets.len - 1] = runtime_total;
        var metadata: usize = @sizeOf(PreparedProgram);
        metadata = try std.math.add(usize, metadata, try bytesOf(control_mod.OwnedAbi, kernel_abis.len));
        for (kernel_abis) |*abi| metadata = try std.math.add(usize, metadata, try abi.metadataBytes());
        metadata = try std.math.add(usize, metadata, try graph.controlMetadataBytes());
        for ([_]usize{
            try control.metadataBytes(),
            try bytesOf(executable.LaunchGraphNode, graph.nodes.len),
            try bytesOf(executable.LaunchGraphDependency, graph.dependencies.len),
            try bytesOf(executable.LaunchTuningSelection, graph.tuning_selections.len),
            try bytesOf(artifact.plan.BackendSlotLifetime, memory.lifetimes.len),
            try bytesOf(artifact.plan.BackendBufferAllocationPlan, memory.allocations.len),
            try bytesOf(artifact.plan.BackendBufferReuseAssignment, memory.assignments.len),
            try bytesOf(usize, runtime_offsets.len),
        }) |bytes_of| metadata = try std.math.add(usize, metadata, bytes_of);
        const capabilities = try fragment.backendHandle().queryCapabilities();
        const backend_kind = capabilities.identity.backend;
        const work_items = try allocator.alloc(usize, fragment.artifactPlan().kernels.items.len);
        defer allocator.free(work_items);
        for (fragment.artifactPlan().kernels.items, work_items) |kernel, *work| work.* = kernel.work_item_id;
        var topology = try topology_mod.Topology.init(
            allocator,
            work_items,
            graph.plan(),
            template,
            fragment.artifactPlan().input_slot_ids.len != 0,
            refusal,
        );
        errdefer topology.deinit();
        const owned_queues = capabilities.runtime.streams and capabilities.runtime.events and capabilities.runtime.stream_writes;
        if (!owned_queues and topology.lane_count > 1) {
            if (refusal) |cited| cited.* = .{ .lanes_need_owned_queues = .{ .backend = backend_kind, .lane_count = topology.lane_count } };
            return error.LaunchLanesNeedOwnedQueues;
        }
        if (topology.lane_count > 1 and control.frames.len != 0) {
            if (refusal) |cited| cited.* = .{ .loops_across_lanes = .{ .lane_count = topology.lane_count } };
            return error.LaunchLoopsAcrossLanes;
        }
        metadata = try std.math.add(usize, metadata, try topology.metadataBytes());
        fragment.retain();
        return .{ .allocator = allocator, .fragment = fragment, .graph = graph, .control = control, .kernel_abis = kernel_abis, .memory = memory, .generation = fragment.compiledFingerprint(), .buffer_bytes = bytes, .metadata_bytes = metadata, .topology = topology, .owned_queues = owned_queues, .backend_kind = backend_kind, .minimum_buffer_alignment = capabilities.memory.min_buffer_alignment, .runtime_offsets = runtime_offsets };
    }

    pub fn deinit(self: *PreparedProgram) void {
        self.topology.deinit();
        self.allocator.free(self.runtime_offsets);
        self.memory.deinit();
        for (self.kernel_abis) |*abi| abi.deinit();
        self.allocator.free(self.kernel_abis);
        self.control.deinit();
        self.graph.deinit();
        self.fragment.deinit();
        self.* = undefined;
    }
};

pub fn requirements(program: *const PreparedProgram, limits: Limits) !Requirements {
    if (limits.max_in_flight == 0) return error.InvalidWorkspaceLimits;
    const binding_storage = try executable.binding.storageRequirements(program.fragment.artifactPlan(), &program.memory);
    const control_storage = try executable.binding.ControlStorage.requirements(
        &program.control,
        program.fragment.artifactPlan(),
        program.minimum_buffer_alignment,
    );
    const streams: usize = if (program.owned_queues) program.topology.lane_count else 0;
    const events: usize = if (program.owned_queues) program.topology.event_count else 0;
    const waits: usize = if (program.owned_queues) program.topology.wait_events.len else 0;
    var slot_bytes = try std.math.add(usize, try std.math.add(usize, @sizeOf(Slot), binding_storage.metadata_bytes), try bytesOf(gpu_abi.ScalarArgument, program.runtime_offsets[program.runtime_offsets.len - 1]));
    slot_bytes = try std.math.add(usize, slot_bytes, try bytesOf(bool, program.runtime_offsets.len - 1));
    slot_bytes = try std.math.add(usize, slot_bytes, control_storage.scratch_bytes);
    slot_bytes = try std.math.add(usize, slot_bytes, control_storage.additional_handle_bytes);
    slot_bytes = try std.math.add(usize, slot_bytes, try bytesOf(gpu.StreamHandle, streams));
    slot_bytes = try std.math.add(usize, slot_bytes, try bytesOf(gpu.EventHandle, try std.math.add(usize, events, waits)));
    const record_bytes = if (comptime gpu.native_backend_modules)
        if (program.backend_kind == .cpu) try gpu_cpu.bufferRecordBytes(control_storage.buffer_handles) else 0
    else
        0;
    const buffer_bytes = try std.math.add(usize, program.buffer_bytes, control_storage.tensor_bytes);
    const per_slot = try std.math.add(usize, try std.math.add(usize, slot_bytes, buffer_bytes), record_bytes);
    var total = try std.math.add(usize, @sizeOf(Workspace) - @sizeOf(PreparedProgram), program.metadata_bytes);
    total = try std.math.add(usize, total, try std.math.mul(usize, limits.max_in_flight, per_slot));
    total = try std.math.add(usize, total, try bytesOf(Lease.Cell, limits.max_in_flight));
    return .{
        .max_in_flight = limits.max_in_flight,
        .binding_entries_per_slot = binding_storage.slot_bindings,
        .buffer_handles_per_slot = control_storage.buffer_handles,
        .runtime_scalars_per_slot = program.runtime_offsets[program.runtime_offsets.len - 1],
        .carry_entries = program.control.needed.carries,
        .max_launch_arguments = gpu.contract.max_launch_arguments,
        .streams_per_slot = streams,
        .events_per_slot = events,
        .wait_entries_per_slot = waits,
        .slot_metadata_bytes = slot_bytes,
        .slot_lease_bytes = @sizeOf(Lease.Cell),
        .slot_buffer_bytes = buffer_bytes,
        .slot_backend_record_bytes = record_bytes,
        .program_metadata_bytes = program.metadata_bytes,
        .total_bytes = total,
        .control = control_storage,
    };
}

pub const Lease = struct {
    pub const max_generation: u64 = std.math.maxInt(u63);

    pub const Cell64 = if (!choir.work.parallel.threads_supported)
        struct {
            value: u64,

            pub fn init(value: u64) @This() {
                return .{ .value = value };
            }

            pub fn load(self: *const @This(), _: std.builtin.AtomicOrder) u64 {
                return self.value;
            }

            pub fn store(self: *@This(), value: u64, _: std.builtin.AtomicOrder) void {
                self.value = value;
            }

            pub fn cmpxchgStrong(
                self: *@This(),
                expected: u64,
                desired: u64,
                _: std.builtin.AtomicOrder,
                _: std.builtin.AtomicOrder,
            ) ?u64 {
                if (self.value != expected) return self.value;
                self.value = desired;
                return null;
            }
        }
    else if (@bitSizeOf(usize) >= @bitSizeOf(u64))
        std.atomic.Value(u64)
    else
        struct {
            guard: std.atomic.Value(u32) = .init(0),
            value: u64,

            pub fn init(value: u64) @This() {
                return .{ .value = value };
            }

            fn lockGuard(self: *@This()) void {
                while (self.guard.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) {
                    std.atomic.spinLoopHint();
                }
            }

            pub fn load(self: *@This(), _: std.builtin.AtomicOrder) u64 {
                self.lockGuard();
                defer self.guard.store(0, .release);
                return self.value;
            }

            pub fn store(self: *@This(), value: u64, _: std.builtin.AtomicOrder) void {
                self.lockGuard();
                defer self.guard.store(0, .release);
                self.value = value;
            }

            pub fn cmpxchgStrong(
                self: *@This(),
                expected: u64,
                desired: u64,
                _: std.builtin.AtomicOrder,
                _: std.builtin.AtomicOrder,
            ) ?u64 {
                self.lockGuard();
                defer self.guard.store(0, .release);
                if (self.value != expected) return self.value;
                self.value = desired;
                return null;
            }
        };

    pub const Cell = struct {
        word: Cell64 = .init(0),
    };

    pub fn held(word: u64) bool {
        return word & 1 != 0;
    }

    pub fn generation(word: u64) u64 {
        return word >> 1;
    }

    pub const drain_failed: u64 = 1;

    pub fn retired(word: u64) bool {
        return !held(word) and generation(word) == max_generation;
    }
};

pub const PreparedLaunch = struct {
    views: []control_mod.View,
    scalars: []gpu_abi.ScalarArgument,
};

pub const TransferStatistics = struct {
    input_upload_bytes: u64 = 0,
    output_readback_bytes: u64 = 0,
    state_commits: u64 = 0,
};

const max_replay_phases: usize = 4;

const ReplaySegment = struct {
    fills: [gpu.prepared.max_ordered_fills]gpu.OrderedFill = undefined,
    fill_count: u8 = 0,
    sequence: gpu.SequenceHandle,
    statistics: executable.LaunchStatistics = .{},
};

const ReplayPhase = struct {
    watched_ids: []gpu.BackendObjectId = &.{},
    segments: []ReplaySegment = &.{},
};

const SlotReplay = struct {
    watched_allocs: []usize = &.{},
    phases: []ReplayPhase = &.{},
    active_phase: usize = 0,
};

pub const Slot = struct {
    launch_statistics: executable.LaunchStatistics = .{},
    transfer_statistics: TransferStatistics = .{},
    bindings: *executable.binding.PreparedLaunchBindings,
    control_storage: executable.binding.ControlStorage,
    runtime_scalars: []gpu_abi.ScalarArgument,
    runtime_bound: []bool,
    prepared: []?PreparedLaunch = &.{},
    prepared_views: []control_mod.View = &.{},
    prepared_scalars: []gpu_abi.ScalarArgument = &.{},
    replay: SlotReplay = .{},
    streams: []gpu.StreamHandle = &.{},
    events: []gpu.EventHandle = &.{},
    waits: []gpu.EventHandle = &.{},
    status: executable.InvocationState = .prepared,
    failure: ?gpu.BackendError = null,
    control_failure: ?control_mod.Error = null,
    outputs_bound: bool = false,
    inputs_bound: bool = false,
    state_committed: bool = false,
    pending: bool = false,
};

pub const Acquisition = union(enum) {
    ready: executable.Invocation,
    overload: Overload,
};

pub const Workspace = struct {
    allocator: std.mem.Allocator,
    program: PreparedProgram,
    limits: Limits,
    mode: executable.binding.BindingMode,
    slots: []Slot,
    leases: []Lease.Cell,
    needed: Requirements,

    pub fn init(fragment: *executable.LoadedFragment, allocator: std.mem.Allocator, limits: Limits, mode: executable.binding.BindingMode) !Workspace {
        return initShaped(fragment, allocator, limits, mode, null, null);
    }

    pub fn initLanes(fragment: *executable.LoadedFragment, allocator: std.mem.Allocator, limits: Limits, mode: executable.binding.BindingMode, template: executable.LaunchGraphPlan, refusal: ?*topology_mod.Refusal) !Workspace {
        return initShaped(fragment, allocator, limits, mode, template, refusal);
    }

    fn initShaped(fragment: *executable.LoadedFragment, allocator: std.mem.Allocator, limits: Limits, mode: executable.binding.BindingMode, template: ?executable.LaunchGraphPlan, refusal: ?*topology_mod.Refusal) !Workspace {
        var program = try PreparedProgram.init(fragment, allocator, template, refusal, limits.control);
        errdefer program.deinit();
        const needed = try requirements(&program, limits);
        const leases = try allocator.alloc(Lease.Cell, limits.max_in_flight);
        errdefer allocator.free(leases);
        @memset(leases, .{});
        const slots = try allocator.alloc(Slot, limits.max_in_flight);
        errdefer allocator.free(slots);
        var initialized: usize = 0;
        errdefer for (slots[0..initialized]) |*slot| freeSlot(allocator, fragment.backendHandle(), slot);
        for (slots) |*slot| {
            const bindings = try executable.binding.reserve(allocator, fragment.backendHandle(), fragment.artifactPlan(), &program.memory, mode);
            errdefer bindings.deinit();
            var control_storage = try executable.binding.ControlStorage.init(
                allocator,
                bindings,
                &program.control,
                fragment.artifactPlan(),
            );
            errdefer control_storage.deinit();
            const runtime_scalars = try allocator.alloc(gpu_abi.ScalarArgument, program.runtime_offsets[program.runtime_offsets.len - 1]);
            errdefer allocator.free(runtime_scalars);
            const runtime_bound = try allocator.alloc(bool, program.runtime_offsets.len - 1);
            errdefer allocator.free(runtime_bound);
            @memset(runtime_bound, false);
            slot.* = .{ .bindings = bindings, .control_storage = control_storage, .runtime_scalars = runtime_scalars, .runtime_bound = runtime_bound };
            errdefer freePrepared(allocator, slot);
            try prepareStaticLaunches(allocator, &program, slot);
            errdefer freeReplay(allocator, fragment.backendHandle(), &slot.replay);
            try prepareReplayPlans(allocator, &program, mode, slot);
            if (program.owned_queues) try createQueues(allocator, fragment.backendHandle(), &program.topology, slot);
            initialized += 1;
        }
        if (program.owned_queues) {
            try fragment.backendHandle().synchronize(.{ .scope = .default_stream });
        }
        return .{ .allocator = allocator, .program = program, .limits = limits, .mode = mode, .slots = slots, .leases = leases, .needed = needed };
    }

    pub fn deinit(self: *Workspace) void {
        self.tryDeinit() catch @panic("Accy workspace teardown requires completion");
    }

    pub fn tryDeinit(self: *Workspace) gpu.BackendError!void {
        var unproven = false;
        for (self.leases, self.slots) |*lease, *slot| {
            const word = lease.word.load(.monotonic);
            if (word == Lease.drain_failed) {
                unproven = unproven or slot.pending;
            } else std.debug.assert(!Lease.held(word));
        }
        if (unproven) {
            try self.program.fragment.backendHandle().synchronize(.{ .scope = .device });
            for (self.slots) |*slot| slot.pending = false;
        }
        for (self.slots) |*slot| freeSlot(self.allocator, self.program.fragment.backendHandle(), slot);
        self.allocator.free(self.slots);
        self.allocator.free(self.leases);
        self.program.deinit();
        self.* = undefined;
    }

    pub fn acquire(self: *Workspace) Acquisition {
        var retired: usize = 0;
        var drain_failed: usize = 0;
        for (self.leases, 0..) |*lease, index| {
            const word = lease.word.load(.monotonic);
            if (word == Lease.drain_failed) {
                drain_failed += 1;
                continue;
            }
            if (Lease.held(word)) continue;
            if (Lease.generation(word) == Lease.max_generation) {
                retired += 1;
                continue;
            }
            if (lease.word.cmpxchgStrong(word, word + 3, .acquire, .monotonic) != null) continue;
            const slot = &self.slots[index];
            slot.status = .prepared;
            slot.failure = null;
            slot.control_failure = null;
            slot.launch_statistics = .{};
            slot.transfer_statistics = .{};
            @memset(slot.runtime_bound, false);
            slot.outputs_bound = false;
            slot.state_committed = false;
            slot.inputs_bound = executable.binding.allInputsBound(slot.bindings) and
                self.program.topology.upload_event == topology_mod.none;
            return .{ .ready = .{ .workspace = self, .index = index, .generation = Lease.generation(word) + 1, .program_generation = self.program.generation } };
        }
        const per_slot = self.needed.slot_metadata_bytes + self.needed.slot_buffer_bytes + self.needed.slot_backend_record_bytes;
        return .{ .overload = .{
            .limit_name = if (drain_failed != 0) .slot_drain_failed else if (retired != 0) .slot_generation else .max_in_flight,
            .limit = self.slots.len,
            .used = self.slots.len,
            .requested = 1,
            .byte_limit = self.needed.total_bytes,
            .bytes_used = self.slots.len * per_slot,
            .bytes_requested = per_slot,
        } };
    }

    pub fn submit(self: *Workspace, inputs: []const []const u8, outputs: []const []u8) executable.InvocationError!Acquisition {
        const result = self.acquire();
        switch (result) {
            .overload => {},
            .ready => |ticket| ticket.run(inputs, outputs) catch |err| {
                if ((try ticket.slot()).status != .running) ticket.deinit();
                return err;
            },
        }
        return result;
    }

    pub fn release(self: *Workspace, ticket: executable.Invocation) executable.InvocationError!void {
        if (ticket.workspace != self) return error.InvalidInvocationTicket;
        const slot = try ticket.slot();
        if (slot.status == .running) return error.InvalidInvocationState;
        const drained = if (slot.pending) self.drain(slot) else {};
        const lease = &self.leases[ticket.index].word;
        const held = (ticket.generation << 1) | 1;
        const next = if (drained) |_| held - 1 else |_| Lease.drain_failed;
        if (std.debug.runtime_safety) {
            std.debug.assert(lease.cmpxchgStrong(held, next, .release, .monotonic) == null);
        } else {
            lease.store(next, .release);
        }
        return drained;
    }

    pub fn usage(self: *Workspace) Usage {
        var result: Usage = .{ .slots = self.slots.len, .leased = 0, .retired = 0, .drain_failed = 0, .buffer_handles_reserved = 0, .buffer_handles_used = 0, .binding_entries_reserved = 0, .binding_entries_used = 0 };
        for (self.slots, self.leases) |*slot, *lease| {
            const word = lease.word.load(.monotonic);
            result.drain_failed += @intFromBool(word == Lease.drain_failed);
            result.leased += @intFromBool(Lease.held(word) and word != Lease.drain_failed);
            result.retired += @intFromBool(Lease.retired(word));
            const extent = executable.binding.storageUse(slot.bindings);
            result.buffer_handles_reserved += extent.buffer_handles_reserved;
            result.buffer_handles_used += extent.buffer_handles_used;
            result.binding_entries_reserved += extent.slot_bindings_reserved;
            result.binding_entries_used += extent.slot_bindings_used;
        }
        return result;
    }

    pub fn enqueue(self: *Workspace, slot: *Slot) gpu.BackendError!void {
        if (findMatchingReplayPhase(slot)) |phase| {
            try self.enqueueReplayPhase(slot, phase);
            return;
        }
        const fragment = self.program.fragment;
        const storage = &slot.control_storage;
        var cursor = storage.cursor(&self.program.control) catch |err| return controlFailure(slot, err);
        while (cursor.peek()) |instruction| {
            if (cursor.predicate()) |value| {
                const proceed = try self.readPredicate(slot, value);
                cursor.decide(proceed) catch |err| return controlFailure(slot, err);
            }
            storage.bindings.before(&cursor);
            switch (instruction) {
                .begin => storage.bindings.begin(&cursor) catch |err| return controlFailure(slot, err),
                .end => storage.bindings.end(&cursor) catch |err| return controlFailure(slot, err),
                .launch => |launch| try self.launchInstruction(slot, &cursor, launch),
            }
            cursor.commit() catch |err| return controlFailure(slot, err);
        }
        if (!self.program.owned_queues and self.program.backend_kind != .cpu) {
            try fragment.backendHandle().synchronize(.{ .scope = .default_stream });
        }
    }

    fn enqueueReplayPhase(self: *Workspace, slot: *Slot, phase: *const ReplayPhase) gpu.BackendError!void {
        const fragment = self.program.fragment;
        const handle = fragment.backendHandle();
        slot.control_storage.bindings.reset();
        const stream: ?gpu.StreamHandle = if (self.program.owned_queues) slot.streams[0] else null;
        for (phase.segments) |segment| {
            if (segment.fill_count != 0) {
                try fragment.executeOrderedFills(segment.fills[0..segment.fill_count], stream);
            }
            try handle.submitSequence(.{
                .sequence = segment.sequence,
                .stream = stream,
            });
            slot.launch_statistics.merge(segment.statistics);
        }
        if (!self.program.owned_queues and self.program.backend_kind != .cpu) {
            try handle.synchronize(.{ .scope = .default_stream });
        }
    }

    fn readPredicate(self: *Workspace, slot: *Slot, value: preparation.control.Value) gpu.BackendError!bool {
        const handle = self.program.fragment.backendHandle();
        if (self.program.owned_queues) {
            for (slot.streams) |stream| try handle.synchronize(.{ .scope = .stream, .stream = stream });
        } else if (self.program.backend_kind != .cpu) {
            try handle.synchronize(.{ .scope = .default_stream });
        }
        const view = slot.control_storage.bindings.value(value) catch |err| return controlFailure(slot, err);
        const buffer = (slot.control_storage.bufferHandle(view) catch |err| return controlFailure(slot, err)) orelse return error.InvalidBuffer;
        var byte: [1]u8 = undefined;
        try handle.readBuffer(.{
            .handle = buffer,
            .byte_offset = std.math.cast(usize, view.byte_offset) orelse return error.InvalidArtifact,
            .bytes = &byte,
        });
        return byte[0] != 0;
    }

    pub fn poll(self: *Workspace, slot: *Slot) gpu.BackendError!bool {
        const handle = self.program.fragment.backendHandle();
        for (slot.streams) |stream| {
            if (!try handle.queryStream(.{ .stream = stream })) return false;
        }
        return true;
    }

    pub fn drain(self: *Workspace, slot: *Slot) gpu.BackendError!void {
        std.debug.assert(slot.pending);
        const handle = self.program.fragment.backendHandle();
        if (self.program.owned_queues) {
            for (slot.streams) |stream| try handle.synchronize(.{ .scope = .stream, .stream = stream });
        } else if (self.program.backend_kind != .cpu) {
            try handle.synchronize(.{ .scope = .default_stream });
        }
        slot.pending = false;
    }

    pub fn launchOnStreamForTest(self: *Workspace, slot: *Slot, stream: gpu.StreamHandle) gpu.BackendError!void {
        const held = self.program.owned_queues;
        self.program.owned_queues = true;
        defer self.program.owned_queues = held;
        const lanes = [_]gpu.StreamHandle{stream};
        const streams = slot.streams;
        slot.streams = @constCast(&lanes);
        defer slot.streams = streams;
        try self.enqueue(slot);
    }

    fn launchInstruction(self: *Workspace, slot: *Slot, cursor: *const control_mod.Cursor, launch: preparation.control.Launch) gpu.BackendError!void {
        const program = &self.program;
        const node = program.graph.nodes[launch.node];
        const planned = &program.fragment.artifactPlan().kernels.items[node.kernel_index];
        const owned = &program.kernel_abis[node.kernel_index];
        const abi = owned.abi;
        const storage = &slot.control_storage;
        const runtime = if (slot.runtime_bound[node.kernel_index])
            slot.runtime_scalars[program.runtime_offsets[node.kernel_index]..program.runtime_offsets[node.kernel_index + 1]]
        else
            node.runtime_scalar_arguments;
        const views, const scalars = if (slot.prepared[cursor.pc]) |prepared| .{ prepared.views, prepared.scalars } else resolve: {
            const views = storage.scratch.views[0..abi.buffer_types.len];
            const scalars = storage.scratch.scalars[0..abi.scalar_types.len];
            _ = abi.prepareLaunch(cursor, &storage.bindings, launch, runtime, planned.control_offsets, .{
                .views = views,
                .scalars = scalars,
                .identity = storage.scratch.identity,
                .bound = storage.scratch.bound,
            }) catch |err| return controlFailure(slot, err);
            break :resolve .{ views, scalars };
        };
        const buffers = storage.buffers[0..views.len];
        const handles = executable.binding.bufferHandles(slot.bindings);
        storage.bindLaunch(planned, handles, views, buffers) catch |err| return controlFailure(slot, err);
        const shape = &program.topology;
        const signal = shape.node_signal[launch.node];
        try program.fragment.launchResolvedKernel(.{
            .statistics = &slot.launch_statistics,
            .kernel_index = node.kernel_index,
            .buffers = buffers,
            .views = views,
            .scalars = scalars,
            .order = owned.order,
            .runtime_scalars = runtime,
        }, if (program.owned_queues) .{
            .stream = slot.streams[shape.node_lane[launch.node]],
            .wait_events = slot.waits[shape.wait_offsets[launch.node]..shape.wait_offsets[launch.node + 1]],
            .signal_event = if (signal == topology_mod.none) null else slot.events[signal],
            .tuning = node.tuning,
        } else .{ .tuning = node.tuning });
    }

    pub fn outputView(self: *Workspace, slot: *Slot, index: usize) gpu.BackendError!control_mod.View {
        const outputs = self.program.fragment.artifactPlan().output_slot_ids;
        if (index >= outputs.len) return error.InvalidArtifact;
        const id = std.math.cast(preparation.control.Value, outputs[index]) orelse return error.InvalidArtifact;
        return slot.control_storage.bindings.value(id) catch |err| return controlFailure(slot, err);
    }

    fn ensureNoLeasedSlots(self: *const Workspace) executable.InvocationError!void {
        for (self.leases) |*lease| {
            const word = lease.word.load(.monotonic);
            if (Lease.held(word) or word == Lease.drain_failed) return error.InvalidInvocationState;
        }
    }

    pub fn inputCount(self: *const Workspace) usize {
        return self.program.fragment.inputCount();
    }

    pub fn outputCount(self: *const Workspace) usize {
        return self.program.fragment.outputCount();
    }

    pub fn inputByteSize(self: *const Workspace, input_index: usize) gpu.BackendError!usize {
        if (self.slots.len == 0) return error.InvalidBuffer;
        return executable.binding.inputByteSize(self.slots[0].bindings, input_index);
    }

    pub fn isInputPersistent(self: *const Workspace, input_index: usize) bool {
        if (self.slots.len == 0) return false;
        return executable.binding.isInputPersistent(self.slots[0].bindings, input_index);
    }

    pub fn isOutputAliased(self: *const Workspace, output_index: usize) bool {
        if (self.slots.len == 0) return false;
        return executable.binding.isOutputAliased(self.slots[0].bindings, output_index);
    }

    pub fn dynamicInputCount(self: *const Workspace) usize {
        if (self.slots.len == 0) return 0;
        return executable.binding.dynamicInputCount(self.slots[0].bindings);
    }

    pub fn dynamicOutputCount(self: *const Workspace) usize {
        if (self.slots.len == 0) return 0;
        return executable.binding.dynamicOutputCount(self.slots[0].bindings);
    }

    pub fn stateAliases(self: *const Workspace) []const executable.binding.StateAlias {
        if (self.slots.len == 0) return &.{};
        return executable.binding.stateAliases(self.slots[0].bindings);
    }

    pub fn bindPersistentInput(self: *Workspace, input_index: usize, bytes: []const u8) executable.InvocationError!usize {
        try self.ensureNoLeasedSlots();
        var uploaded: usize = 0;
        for (self.slots) |*slot| {
            uploaded += try executable.binding.bindPersistentInput(slot.bindings, input_index, bytes, null);
        }
        if (self.program.owned_queues and uploaded != 0) {
            try self.program.fragment.backendHandle().synchronize(.{ .scope = .default_stream });
        }
        return uploaded;
    }

    pub fn rebindPersistentInput(self: *Workspace, input_index: usize, bytes: []const u8) executable.InvocationError!usize {
        return self.bindPersistentInput(input_index, bytes);
    }

    pub fn unbindPersistentInput(self: *Workspace, input_index: usize) executable.InvocationError!void {
        try self.ensureNoLeasedSlots();
        for (self.slots) |*slot| {
            try executable.binding.unbindPersistentInput(slot.bindings, input_index);
        }
    }

    pub fn readPersistentInput(self: *const Workspace, input_index: usize, host_bytes: []u8) executable.InvocationError!void {
        try self.ensureNoLeasedSlots();
        if (self.slots.len == 0) return error.InvalidInvocationState;
        try executable.binding.readPersistentInput(self.slots[0].bindings, input_index, host_bytes);
    }

    pub fn configureStateAliases(self: *Workspace, aliases: []const executable.binding.StateAlias) executable.InvocationError!void {
        try self.ensureNoLeasedSlots();
        if (aliases.len != 0 and self.slots.len != 1) return error.UnsupportedOperation;
        const plan = self.program.fragment.artifactPlan();
        for (self.slots) |*slot| {
            try executable.binding.configureStateAliases(slot.bindings, plan, aliases);
            try prepareReplayPlans(self.allocator, &self.program, self.mode, slot);
        }
    }

    pub fn commitStateAliases(self: *Workspace, slot: *Slot) gpu.BackendError!void {
        const wrote_constant = try executable.binding.commitStateAliases(
            slot.bindings,
            &slot.control_storage,
            self.program.fragment.artifactPlan(),
            null,
        );
        if (wrote_constant and self.program.owned_queues) {
            try self.program.fragment.backendHandle().synchronize(.{ .scope = .default_stream });
        }
        if (slot.replay.phases.len > 1) {
            slot.replay.active_phase = (slot.replay.active_phase + 1) % slot.replay.phases.len;
        }
        slot.transfer_statistics.state_commits += 1;
    }

    pub fn readOutput(self: *Workspace, slot: *Slot, index: usize, host_bytes: []u8) gpu.BackendError!void {
        const outputs = self.program.fragment.artifactPlan().output_slot_ids;
        if (index >= outputs.len) return error.InvalidArtifact;
        const logical = self.program.fragment.artifactPlan().slotById(outputs[index]) orelse return error.InvalidArtifact;
        const byte_size_u64 = logical.byte_size orelse return error.UnsupportedOperation;
        const byte_size = std.math.cast(usize, byte_size_u64) orelse return error.InvalidArtifact;
        if (host_bytes.len < byte_size) return error.ReadBufferDestinationTooSmall;
        if (host_bytes.len > byte_size) return error.InvalidBuffer;
        if (byte_size == 0) return;
        const view = try self.outputView(slot, index);
        const handle = (slot.control_storage.bufferHandle(view) catch |err| return controlFailure(slot, err)) orelse return error.InvalidBuffer;
        try self.program.fragment.backendHandle().readBuffer(.{
            .handle = handle,
            .byte_offset = std.math.cast(usize, view.byte_offset) orelse return error.InvalidArtifact,
            .bytes = host_bytes,
        });
        slot.transfer_statistics.output_readback_bytes += byte_size;
    }

    pub fn completeBorrowed(self: *Workspace, slot: *Slot, outputs: []const []u8) gpu.BackendError!void {
        for (outputs, 0..) |output, index| {
            if (output.len == 0) continue;
            const view = try self.outputView(slot, index);
            const handle = (slot.control_storage.bufferHandle(view) catch |err| return controlFailure(slot, err)) orelse return error.InvalidBuffer;
            if (executable.binding.outputImported(slot.bindings, index, handle) and view.byte_offset == 0) continue;
            try self.readOutput(slot, index, output);
        }
    }

    pub fn completeBorrowedOptional(self: *Workspace, slot: *Slot, outputs: []const ?[]u8) gpu.BackendError!void {
        for (outputs, 0..) |maybe_output, index| {
            const output = maybe_output orelse continue;
            if (output.len == 0) continue;
            const view = try self.outputView(slot, index);
            const handle = (slot.control_storage.bufferHandle(view) catch |err| return controlFailure(slot, err)) orelse return error.InvalidBuffer;
            if (executable.binding.outputImported(slot.bindings, index, handle) and view.byte_offset == 0) continue;
            try self.readOutput(slot, index, output);
        }
    }

    pub fn completeBorrowedDynamic(self: *Workspace, slot: *Slot, dynamic_outputs: []const []u8) gpu.BackendError!void {
        const total = self.program.fragment.artifactPlan().output_slot_ids.len;
        var dynamic_index: usize = 0;
        for (0..total) |index| {
            if (executable.binding.isOutputAliased(slot.bindings, index)) continue;
            const output = dynamic_outputs[dynamic_index];
            dynamic_index += 1;
            if (output.len == 0) continue;
            const view = try self.outputView(slot, index);
            const handle = (slot.control_storage.bufferHandle(view) catch |err| return controlFailure(slot, err)) orelse return error.InvalidBuffer;
            if (executable.binding.outputImported(slot.bindings, index, handle) and view.byte_offset == 0) continue;
            try self.readOutput(slot, index, output);
        }
    }
};

fn controlFailure(slot: *Slot, err: control_mod.Error) gpu.BackendError {
    if (err == error.OutOfMemory) return error.OutOfMemory;
    slot.control_failure = err;
    return error.LaunchArgumentMismatch;
}

fn createQueues(allocator: std.mem.Allocator, handle: gpu.BackendHandle, shape: *const topology_mod.Topology, slot: *Slot) !void {
    const streams = try allocator.alloc(gpu.StreamHandle, shape.lane_count);
    errdefer allocator.free(streams);
    var stream_count: usize = 0;
    errdefer for (streams[0..stream_count]) |stream| handle.destroyObject(stream.id);
    for (streams) |*stream| {
        stream.* = try handle.createStream(.{ .non_blocking = true });
        stream_count += 1;
    }
    const events = try allocator.alloc(gpu.EventHandle, shape.event_count);
    errdefer allocator.free(events);
    var event_count: usize = 0;
    errdefer for (events[0..event_count]) |event| handle.destroyObject(event.id);
    for (events) |*event| {
        event.* = try handle.createEvent(.{});
        event_count += 1;
    }
    const waits = try allocator.alloc(gpu.EventHandle, shape.wait_events.len);
    for (shape.wait_events, waits) |event, *wait| wait.* = events[event];
    slot.streams = streams;
    slot.events = events;
    slot.waits = waits;
}

fn prepareStaticLaunches(allocator: std.mem.Allocator, program: *const PreparedProgram, slot: *Slot) !void {
    const control = &program.control;
    const instructions = control.tape.instructions;
    var view_count: usize = 0;
    var scalar_count: usize = 0;
    for (instructions) |instruction| {
        const launch = switch (instruction) {
            .launch => |launch| launch,
            .begin, .end => continue,
        };
        if (!control.staticLaunch(launch)) continue;
        const abi = program.kernel_abis[program.graph.nodes[launch.node].kernel_index].abi;
        view_count += abi.buffer_types.len;
        scalar_count += abi.scalar_types.len;
    }
    slot.prepared = try allocator.alloc(?PreparedLaunch, instructions.len);
    @memset(slot.prepared, null);
    slot.prepared_views = try allocator.alloc(control_mod.View, view_count);
    slot.prepared_scalars = try allocator.alloc(gpu_abi.ScalarArgument, scalar_count);
    const storage = &slot.control_storage;
    var cursor = try storage.cursor(control);
    var views_used: usize = 0;
    var scalars_used: usize = 0;
    for (instructions, 0..) |instruction, pc| {
        const launch = switch (instruction) {
            .launch => |launch| launch,
            .begin, .end => continue,
        };
        if (!control.staticLaunch(launch)) continue;
        const node = program.graph.nodes[launch.node];
        const abi = program.kernel_abis[node.kernel_index].abi;
        const planned = &program.fragment.artifactPlan().kernels.items[node.kernel_index];
        const views = slot.prepared_views[views_used..][0..abi.buffer_types.len];
        const scalars = slot.prepared_scalars[scalars_used..][0..abi.scalar_types.len];
        views_used += views.len;
        scalars_used += scalars.len;
        _ = abi.prepareLaunch(&cursor, &storage.bindings, launch, &.{}, planned.control_offsets, .{
            .views = views,
            .scalars = scalars,
            .identity = storage.scratch.identity,
            .bound = storage.scratch.bound,
        }) catch continue;
        slot.prepared[pc] = .{ .views = views, .scalars = scalars };
    }
}

fn freePrepared(allocator: std.mem.Allocator, slot: *Slot) void {
    allocator.free(slot.prepared_scalars);
    allocator.free(slot.prepared_views);
    allocator.free(slot.prepared);
    slot.prepared = &.{};
    slot.prepared_views = &.{};
    slot.prepared_scalars = &.{};
}

fn freeReplay(allocator: std.mem.Allocator, handle: gpu.BackendHandle, replay: *SlotReplay) void {
    for (replay.phases) |*phase| {
        for (phase.segments) |segment| handle.destroyObject(segment.sequence.id);
        if (phase.segments.len != 0) allocator.free(phase.segments);
        if (phase.watched_ids.len != 0) allocator.free(phase.watched_ids);
    }
    if (replay.phases.len != 0) allocator.free(replay.phases);
    if (replay.watched_allocs.len != 0) allocator.free(replay.watched_allocs);
    replay.* = .{};
}

fn replayEligible(program: *const PreparedProgram, mode: executable.binding.BindingMode, slot: *const Slot) bool {
    if (mode != .copied) return false;
    if (program.backend_kind == .cpu) return false;
    const handle = program.fragment.backendHandle();
    if (handle.vtable.record_sequence == null or handle.vtable.submit_sequence == null) return false;
    if (program.control.frames.len != 0) return false;
    if (program.topology.lane_count != 1) return false;
    if (program.runtime_offsets[program.runtime_offsets.len - 1] != 0) return false;
    const instructions = program.control.tape.instructions;
    if (instructions.len < 2) return false;
    const kernels = program.fragment.artifactPlan().kernels.items;
    for (instructions, 0..) |instruction, pc| {
        const launch = switch (instruction) {
            .launch => |launch| launch,
            .begin, .end => return false,
        };
        if (slot.prepared[pc] == null) return false;
        const node = program.graph.nodes[launch.node];
        if (node.kernel_index >= kernels.len) return false;
        if (kernels[node.kernel_index].kernel_call_launch) |call_launch| {
            if (call_launch == .derived) return false;
        }
    }
    return true;
}

fn phaseMatchesLiveBuffers(
    watched_allocs: []const usize,
    phase: *const ReplayPhase,
    live: []const gpu.BufferHandle,
) bool {
    for (watched_allocs, phase.watched_ids) |alloc, expected_id| {
        if (alloc >= live.len or live[alloc].id != expected_id) return false;
    }
    return true;
}

fn findMatchingReplayPhase(slot: *Slot) ?*const ReplayPhase {
    const replay = &slot.replay;
    if (replay.phases.len == 0) return null;
    const live = executable.binding.bufferHandles(slot.bindings);
    const active = &replay.phases[replay.active_phase];
    if (phaseMatchesLiveBuffers(replay.watched_allocs, active, live)) return active;
    for (replay.phases, 0..) |*phase, idx| {
        if (idx == replay.active_phase) continue;
        if (phaseMatchesLiveBuffers(replay.watched_allocs, phase, live)) {
            replay.active_phase = idx;
            return phase;
        }
    }
    return null;
}

fn handlesIdsEqual(lhs: []const gpu.BufferHandle, rhs: []const gpu.BufferHandle) bool {
    if (lhs.len != rhs.len) return false;
    for (lhs, rhs) |a, b| {
        if (a.id != b.id) return false;
    }
    return true;
}

fn recordReplayPhase(
    allocator: std.mem.Allocator,
    program: *const PreparedProgram,
    slot: *const Slot,
    handles: []const gpu.BufferHandle,
) !?[]ReplaySegment {
    const instructions = program.control.tape.instructions;
    const artifact_plan = program.fragment.artifactPlan();
    const handle = program.fragment.backendHandle();

    var total_buffers: usize = 0;
    for (instructions, 0..) |_, pc| {
        total_buffers += slot.prepared[pc].?.views.len;
    }
    const all_buffers = try allocator.alloc(gpu.BufferBinding, total_buffers);
    defer allocator.free(all_buffers);
    const dispatches = try allocator.alloc(gpu.contract.SequenceDispatch, instructions.len);
    defer allocator.free(dispatches);
    const fill_storage = try allocator.alloc([gpu.prepared.max_ordered_fills]gpu.OrderedFill, instructions.len);
    defer allocator.free(fill_storage);
    const fill_counts = try allocator.alloc(u8, instructions.len);
    defer allocator.free(fill_counts);

    var buf_cursor: usize = 0;
    for (instructions, 0..) |instruction, pc| {
        const launch = instruction.launch;
        const node = program.graph.nodes[launch.node];
        const planned = &artifact_plan.kernels.items[node.kernel_index];
        const owned = &program.kernel_abis[node.kernel_index];
        const prepared = slot.prepared[pc].?;
        const buffers = all_buffers[buf_cursor..][0..prepared.views.len];
        buf_cursor += prepared.views.len;
        slot.control_storage.bindLaunch(planned, handles, prepared.views, buffers) catch return null;
        const prepared_dispatch = program.fragment.prepareSequenceDispatch(.{
            .kernel_index = node.kernel_index,
            .buffers = buffers,
            .views = prepared.views,
            .scalars = prepared.scalars,
            .order = owned.order,
            .runtime_scalars = node.runtime_scalar_arguments,
        }, node.tuning) catch return null;
        dispatches[pc] = prepared_dispatch.dispatch;
        fill_storage[pc] = prepared_dispatch.fills;
        fill_counts[pc] = prepared_dispatch.fill_count;
    }

    var segment_count: usize = 0;
    var has_multi_dispatch = false;
    var scan: usize = 0;
    while (scan < instructions.len) {
        const start = scan;
        scan += 1;
        while (scan < instructions.len and fill_counts[scan] == 0) : (scan += 1) {}
        if (scan - start >= 2) has_multi_dispatch = true;
        segment_count += 1;
    }
    if (!has_multi_dispatch) return null;

    const segments = try allocator.alloc(ReplaySegment, segment_count);
    var recorded_count: usize = 0;
    errdefer {
        for (segments[0..recorded_count]) |seg| handle.destroyObject(seg.sequence.id);
        allocator.free(segments);
    }

    var seg_idx: usize = 0;
    scan = 0;
    while (scan < instructions.len) : (seg_idx += 1) {
        const start = scan;
        scan += 1;
        while (scan < instructions.len and fill_counts[scan] == 0) : (scan += 1) {}
        const seg_dispatches = dispatches[start..scan];
        var arg_total: usize = 0;
        var stats: executable.LaunchStatistics = .{};
        for (seg_dispatches) |d| {
            arg_total += d.launch.buffers.len + d.launch.scalar_arguments.len;
            stats.record(d.launch.geometry);
        }
        const cap_dispatches = std.math.cast(u32, seg_dispatches.len) orelse {
            for (segments[0..recorded_count]) |seg| handle.destroyObject(seg.sequence.id);
            allocator.free(segments);
            return null;
        };
        const cap_args = std.math.cast(u32, arg_total) orelse {
            for (segments[0..recorded_count]) |seg| handle.destroyObject(seg.sequence.id);
            allocator.free(segments);
            return null;
        };
        const seq = handle.recordSequence(.{
            .capacity = .{ .dispatches = cap_dispatches, .arguments = cap_args },
            .dispatches = seg_dispatches,
        }) catch {
            for (segments[0..recorded_count]) |seg| handle.destroyObject(seg.sequence.id);
            allocator.free(segments);
            return null;
        };
        segments[seg_idx] = .{
            .fills = fill_storage[start],
            .fill_count = fill_counts[start],
            .sequence = seq,
            .statistics = stats,
        };
        recorded_count = seg_idx + 1;
    }
    return segments;
}

fn prepareReplayPlans(
    allocator: std.mem.Allocator,
    program: *const PreparedProgram,
    mode: executable.binding.BindingMode,
    slot: *Slot,
) !void {
    const handle = program.fragment.backendHandle();
    freeReplay(allocator, handle, &slot.replay);
    if (!replayEligible(program, mode, slot)) return;

    slot.control_storage.bindings.reset();
    const live = executable.binding.bufferHandles(slot.bindings);
    var phase_handles: [max_replay_phases][]gpu.BufferHandle = undefined;
    var phase_count: usize = 0;
    defer for (phase_handles[0..phase_count]) |bufs| allocator.free(bufs);

    phase_handles[0] = try allocator.dupe(gpu.BufferHandle, live);
    phase_count = 1;

    if (executable.binding.stateAliases(slot.bindings).len != 0) {
        const artifact_plan = program.fragment.artifactPlan();
        while (phase_count < max_replay_phases) {
            const next = try allocator.dupe(gpu.BufferHandle, phase_handles[phase_count - 1]);
            const swapped = executable.binding.simulateStateAliasStep(
                slot.bindings,
                &slot.control_storage,
                artifact_plan,
                next,
            ) catch {
                allocator.free(next);
                return;
            };
            if (!swapped or handlesIdsEqual(next, phase_handles[0])) {
                allocator.free(next);
                break;
            }
            phase_handles[phase_count] = next;
            phase_count += 1;
        }
    }

    var watched_count: usize = 0;
    if (phase_count > 1) {
        for (0..live.len) |alloc| {
            for (1..phase_count) |p| {
                if (phase_handles[p][alloc].id != phase_handles[0][alloc].id) {
                    watched_count += 1;
                    break;
                }
            }
        }
    }

    var replay: SlotReplay = .{};
    errdefer freeReplay(allocator, handle, &replay);
    if (watched_count != 0) {
        replay.watched_allocs = try allocator.alloc(usize, watched_count);
        var wi: usize = 0;
        for (0..live.len) |alloc| {
            for (1..phase_count) |p| {
                if (phase_handles[p][alloc].id != phase_handles[0][alloc].id) {
                    replay.watched_allocs[wi] = alloc;
                    wi += 1;
                    break;
                }
            }
        }
    }

    replay.phases = try allocator.alloc(ReplayPhase, phase_count);
    @memset(replay.phases, .{});
    for (0..phase_count) |p| {
        const segments = (try recordReplayPhase(allocator, program, slot, phase_handles[p])) orelse {
            freeReplay(allocator, handle, &replay);
            return;
        };
        var watched_ids: []gpu.BackendObjectId = &.{};
        if (watched_count != 0) {
            watched_ids = allocator.alloc(gpu.BackendObjectId, watched_count) catch |err| {
                for (segments) |seg| handle.destroyObject(seg.sequence.id);
                allocator.free(segments);
                return err;
            };
            for (replay.watched_allocs, watched_ids) |alloc, *out_id| {
                out_id.* = phase_handles[p][alloc].id;
            }
        }
        replay.phases[p] = .{
            .watched_ids = watched_ids,
            .segments = segments,
        };
    }
    slot.replay = replay;
}

fn freeSlot(allocator: std.mem.Allocator, handle: gpu.BackendHandle, slot: *Slot) void {
    std.debug.assert(!slot.pending);
    freeReplay(allocator, handle, &slot.replay);
    freePrepared(allocator, slot);
    for (slot.events) |event| handle.destroyObject(event.id);
    for (slot.streams) |stream| handle.destroyObject(stream.id);
    allocator.free(slot.waits);
    allocator.free(slot.events);
    allocator.free(slot.streams);
    allocator.free(slot.runtime_bound);
    allocator.free(slot.runtime_scalars);
    slot.control_storage.deinit();
    slot.bindings.deinit();
}

fn loadFanOutFanIn(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    name: []const u8,
    elements: i64,
    format: gpu_abi.ArtifactFormat,
) !*executable.LoadedFragment {
    const module = try @import("../fixture/root.zig").executable.fanOutFanInSemanticModule(allocator, name, elements);
    const compiled = try executable.compileFragmentFromSemanticModule(allocator, handle, module, .{ .artifact_format = format });
    return try executable.loadFragment(allocator, handle, compiled, .{ .artifact_format = format });
}

fn fanOutFanInLanes(fragment: *executable.LoadedFragment, allocator: std.mem.Allocator) !executable.OwnedLaunchGraphPlan {
    var template = try fragment.createLaunchGraphPlan(allocator, .{});
    errdefer template.deinit();
    try std.testing.expectEqual(@as(usize, 4), template.nodes.len);
    try std.testing.expectEqual(@as(usize, 4), template.dependencies.len);
    for (template.nodes, [_]gpu.BackendObjectId{ 71, 72, 73, 71 }) |*node, stream| node.stream = .{ .id = stream, .backend = .cuda };
    return template;
}

fn checkFanOutFanIn(ticket: executable.Invocation, output: []f32, round: usize) !void {
    const z: f32 = 3;
    for (0..4) |result| {
        try ticket.readOutput(result, std.mem.sliceAsBytes(output));
        for (output, 0..) |actual, index| {
            const a: f32 = @as(f32, @floatFromInt(round + index % 7)) + 2;
            const expected = switch (result) {
                0 => a,
                1 => a * z,
                2 => a - z,
                else => a * z + (a - z),
            };
            try std.testing.expectEqual(expected, actual);
        }
    }
}
