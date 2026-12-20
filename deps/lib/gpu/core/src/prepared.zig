const std = @import("std");
const gpu_abi = @import("gpu_abi");

const backend = @import("root.zig");
const prepared_mod = @This();

const Allocator = std.mem.Allocator;

pub const max_launch_arguments: usize = backend.contract.max_launch_arguments;
pub const max_ordered_fills: usize = 2;
pub const max_fallback_fill_bytes: usize = 4096;

const PreparedCallSlot = backend.contract.PreparedCallSlot;

pub const BodyAdmissionFailure = struct {
    kernel_index: ?usize = null,
    refusal: gpu_abi.body.Refusal,
    measured: ?gpu_abi.body.Snapshot = null,
};

pub const Requirements = struct {
    kernel_table_bytes: usize,
    host_reserved_bytes: usize,
};

pub fn requirements(kernel_count: usize) error{Overflow}!Requirements {
    const kernel_table_bytes = try std.math.mul(usize, kernel_count, @sizeOf(LoadedKernel));
    const host_reserved_bytes = try std.math.add(usize, @sizeOf(LoadedKernels), kernel_table_bytes);
    return .{
        .kernel_table_bytes = kernel_table_bytes,
        .host_reserved_bytes = host_reserved_bytes,
    };
}

pub const KernelLoadSpec = struct {
    artifact: *const backend.KernelArtifact,
    geometry: gpu_abi.LaunchGeometry,
    compilation_body: ?gpu_abi.body.CompilationResources = null,
};

pub const LoadOptions = struct {
    refusal: ?*gpu_abi.Refusal = null,
    compilation_policy: gpu_abi.body.CompilationPolicy = .{},
    body_policy: ?gpu_abi.body.Policy = null,
    body_failure: ?*?BodyAdmissionFailure = null,
    borrowed_slots: ?[]LoadedKernel = null,
};

pub const LoadedKernel = struct {
    loaded_artifact: backend.LoadedArtifact,
    body: ?gpu_abi.body.Snapshot = null,
    body_geometry: ?gpu_abi.LaunchGeometry = null,

    pub fn deinit(self: *LoadedKernel, handle: backend.BackendHandle) void {
        handle.destroyObject(self.loaded_artifact.id);
        self.* = undefined;
    }
};

pub const OrderedFill = struct {
    buffer: backend.BufferHandle,
    byte_size: u64,
    pattern: u32,

    fn request(self: OrderedFill, stream: ?backend.contract.StreamHandle) backend.BackendError!backend.BufferFillRequest {
        const fill = backend.BufferFillRequest{
            .handle = self.buffer,
            .pattern = self.pattern,
            .stream = stream,
            .byte_size = std.math.cast(usize, self.byte_size) orelse return error.InvalidArtifact,
        };
        _ = fill.byteSize() catch return error.InvalidArtifact;
        return fill;
    }
};

pub const PrepareRequest = struct {
    kernel_index: usize,
    artifact: *const backend.KernelArtifact,
    buffers: []const backend.BufferBinding,
    scalars: []const gpu_abi.ScalarArgument,
    argument_order: ?[]const backend.PhysicalArgument = null,
    runtime_scalar_offset: usize = 0,
    runtime_scalar_count: usize = 0,
    runtime_bound: bool = true,
    geometry: gpu_abi.LaunchGeometry,
    parallel_host_loop: bool = false,
    fills: []const OrderedFill = &.{},
    body_failure: ?*?BodyAdmissionFailure = null,
};

pub const LaunchOptions = struct {
    stream: ?backend.contract.StreamHandle = null,
    wait_events: []const backend.contract.EventHandle = &.{},
    signal_event: ?backend.contract.EventHandle = null,
    body_failure: ?*?BodyAdmissionFailure = null,
};

pub const DirectLaunchRequest = struct {
    kernel_index: usize,
    artifact: *const backend.KernelArtifact,
    buffers: []const backend.BufferBinding,
    scalars: []const gpu_abi.ScalarArgument,
    argument_order: ?[]const backend.PhysicalArgument = null,
    geometry: gpu_abi.LaunchGeometry,
    parallel_host_loop: bool = false,
    fills: []const OrderedFill = &.{},
    admit_body: bool = true,
    stream: ?backend.contract.StreamHandle = null,
    wait_events: []const backend.contract.EventHandle = &.{},
    signal_event: ?backend.contract.EventHandle = null,
    body_failure: ?*?BodyAdmissionFailure = null,
};

pub const PreparedKernelLaunch = struct {
    kernel_index: usize,
    buffers: [max_launch_arguments]backend.BufferBinding,
    buffer_count: usize,
    scalars: [max_launch_arguments]gpu_abi.ScalarArgument,
    scalar_count: usize,
    argument_order: [max_launch_arguments]backend.PhysicalArgument = undefined,
    argument_order_count: usize = 0,
    runtime_scalar_offset: usize,
    runtime_scalar_count: usize,
    runtime_bound: bool,
    geometry: gpu_abi.LaunchGeometry,
    body_admitted_geometry: ?gpu_abi.LaunchGeometry = null,
    parallel_host_loop: bool = false,
    fills: [max_ordered_fills]OrderedFill = undefined,
    fill_count: usize = 0,
    native_call: PreparedCallSlot = .{},

    pub fn bufferSlice(self: *const PreparedKernelLaunch) []const backend.BufferBinding {
        return self.buffers[0..self.buffer_count];
    }

    pub fn scalarSlice(self: *const PreparedKernelLaunch) []const gpu_abi.ScalarArgument {
        return self.scalars[0..self.scalar_count];
    }

    pub fn argumentOrderSlice(self: *const PreparedKernelLaunch) ?[]const backend.PhysicalArgument {
        if (self.argument_order_count == 0) return null;
        return self.argument_order[0..self.argument_order_count];
    }

    pub fn fillSlice(self: *const PreparedKernelLaunch) []const OrderedFill {
        return self.fills[0..self.fill_count];
    }

    pub fn hasNativeCall(self: *const PreparedKernelLaunch) bool {
        return self.native_call.isActive();
    }

    pub fn bindScalarRange(
        self: *PreparedKernelLaunch,
        offset: usize,
        values: []const gpu_abi.ScalarArgument,
    ) backend.BackendError!void {
        if (offset > self.scalar_count or values.len > self.scalar_count - offset) {
            return error.LaunchArgumentMismatch;
        }
        if (values.len == 0) return;
        if (self.native_call.isActive()) {
            try self.native_call.bindScalars(offset, values);
        }
        @memcpy(self.scalars[offset..][0..values.len], values);
    }
};

pub fn bodyGeometryEqual(left: gpu_abi.LaunchGeometry, right: gpu_abi.LaunchGeometry) bool {
    return std.mem.eql(u32, &left.threadgroup, &right.threadgroup) and
        left.dynamic_shared_memory_bytes == right.dynamic_shared_memory_bytes;
}

pub fn admitBodyGeometry(
    handle: backend.BackendHandle,
    loaded_artifact: backend.LoadedArtifact,
    geometry: gpu_abi.LaunchGeometry,
    policy: ?gpu_abi.body.Policy,
    kernel_index: ?usize,
    failure: ?*?BodyAdmissionFailure,
) backend.BackendError!?gpu_abi.body.Snapshot {
    if (handle.vtable.query_body_resources == null and policy == null) return null;
    const resources = handle.queryBodyResources(loaded_artifact, geometry) catch |err| switch (err) {
        error.UnsupportedOperation => {
            if (failure) |report| report.* = .{
                .kernel_index = kernel_index,
                .refusal = .{
                    .kind = .missing_measurement,
                    .resource = .target_profile,
                    .limit = 0,
                    .observed = null,
                },
                .measured = null,
            };
            return error.BodyAdmissionRefused;
        },
        else => return err,
    };
    const measured = gpu_abi.body.Snapshot.init(resources);
    if (gpu_abi.body.admit(resources, policy orelse .{})) |refused| {
        if (failure) |report| report.* = .{
            .kernel_index = kernel_index,
            .refusal = refused,
            .measured = measured,
        };
        return error.BodyAdmissionRefused;
    }
    return measured;
}

pub const LoadedKernels = struct {
    allocator: Allocator,
    handle: backend.BackendHandle,
    kernels: []LoadedKernel,
    owns_kernels: bool = true,
    body_policy: ?gpu_abi.body.Policy = null,
    capabilities: backend.BackendCapabilities,

    pub fn init(
        allocator: Allocator,
        handle: backend.BackendHandle,
        specs: []const KernelLoadSpec,
        options: LoadOptions,
    ) backend.BackendError!LoadedKernels {
        if (options.body_failure) |report| report.* = null;
        _ = requirements(specs.len) catch return error.CapacityExceeded;
        if (options.borrowed_slots) |slots| {
            if (slots.len < specs.len) return error.CapacityExceeded;
        }
        for (specs, 0..) |spec, index| {
            if (gpu_abi.body.admitRetainedCompilation(spec.compilation_body, options.compilation_policy)) |refused| {
                if (options.body_failure) |report| report.* = .{
                    .kernel_index = index,
                    .refusal = refused,
                    .measured = null,
                };
                return error.BodyAdmissionRefused;
            }
        }
        handle.reserveArtifactLoads(specs.len) catch |err| {
            if (handle.artifactBodyLoadRefusal()) |refused| {
                if (options.body_failure) |report| report.* = .{
                    .kernel_index = null,
                    .refusal = refused,
                    .measured = null,
                };
            }
            return err;
        };

        const owns_kernels = options.borrowed_slots == null;
        const kernels: []LoadedKernel = if (options.borrowed_slots) |slots|
            slots[0..specs.len]
        else if (specs.len == 0)
            &.{}
        else
            allocator.alloc(LoadedKernel, specs.len) catch return error.OutOfMemory;
        var loaded_count: usize = 0;
        errdefer {
            for (kernels[0..loaded_count]) |*kernel| kernel.deinit(handle);
            if (owns_kernels and kernels.len != 0) allocator.free(kernels);
        }

        for (specs, 0..) |spec, index| {
            const loaded = handle.loadArtifactDiagnosed(spec.artifact, options.refusal) catch |err| {
                if (err == error.LoadedCodeCapacityExceeded) {
                    if (handle.artifactBodyLoadRefusal()) |refused| {
                        if (options.body_failure) |report| report.* = .{
                            .kernel_index = index,
                            .refusal = refused,
                            .measured = null,
                        };
                    }
                }
                return err;
            };
            kernels[index] = .{
                .loaded_artifact = loaded,
            };
            loaded_count += 1;
            const measured = try prepared_mod.admitBodyGeometry(
                handle,
                loaded,
                spec.geometry,
                options.body_policy,
                index,
                options.body_failure,
            );
            kernels[index].body = measured;
            if (measured != null) kernels[index].body_geometry = spec.geometry;
        }

        return .{
            .allocator = allocator,
            .handle = handle,
            .kernels = kernels,
            .owns_kernels = owns_kernels,
            .body_policy = options.body_policy,
            .capabilities = try handle.queryCapabilities(),
        };
    }

    pub fn deinit(self: *LoadedKernels) void {
        for (self.kernels) |*kernel| kernel.deinit(self.handle);
        if (self.owns_kernels and self.kernels.len != 0) {
            self.allocator.free(self.kernels);
        }
        self.* = undefined;
    }

    pub fn count(self: LoadedKernels) usize {
        return self.kernels.len;
    }

    pub fn items(self: *const LoadedKernels) []const LoadedKernel {
        return self.kernels;
    }

    pub fn validateArtifact(
        self: *const LoadedKernels,
        kernel_index: usize,
        artifact: *const backend.KernelArtifact,
    ) backend.BackendError!void {
        if (kernel_index >= self.kernels.len) return error.InvalidArtifact;
        try self.handle.validateLoadedArtifact(artifact, self.kernels[kernel_index].loaded_artifact);
    }

    pub fn admitBodyGeometry(
        self: *const LoadedKernels,
        kernel_index: usize,
        geometry: gpu_abi.LaunchGeometry,
        failure: ?*?BodyAdmissionFailure,
    ) backend.BackendError!void {
        if (failure) |report| report.* = null;
        if (kernel_index >= self.kernels.len) return error.InvalidArtifact;
        try self.capabilities.validateLaunchGeometry(geometry);
        const kernel = &self.kernels[kernel_index];
        if (kernel.body_geometry) |prior| {
            if (bodyGeometryEqual(prior, geometry)) return;
        }
        _ = try prepared_mod.admitBodyGeometry(
            self.handle,
            kernel.loaded_artifact,
            geometry,
            self.body_policy,
            kernel_index,
            failure,
        );
    }

    pub fn prepareLaunch(
        self: *const LoadedKernels,
        request: PrepareRequest,
    ) backend.BackendError!PreparedKernelLaunch {
        if (request.kernel_index >= self.kernels.len) return error.InvalidArtifact;
        const loaded = self.kernels[request.kernel_index];
        try self.handle.validateLoadedArtifact(request.artifact, loaded.loaded_artifact);

        if (request.buffers.len > max_launch_arguments or
            request.scalars.len > max_launch_arguments or
            request.buffers.len + request.scalars.len > max_launch_arguments or
            request.fills.len > max_ordered_fills or
            request.runtime_scalar_offset > request.scalars.len or
            request.runtime_scalar_count > request.scalars.len - request.runtime_scalar_offset)
        {
            return error.LaunchArgumentMismatch;
        }
        if (request.argument_order) |order| {
            if (order.len > max_launch_arguments) return error.LaunchArgumentMismatch;
        }
        for (request.fills) |fill| _ = try fill.request(null);

        try self.admitBodyGeometry(request.kernel_index, request.geometry, request.body_failure);

        var buffer_storage: [max_launch_arguments]backend.BufferBinding = undefined;
        if (request.buffers.len != 0) @memcpy(buffer_storage[0..request.buffers.len], request.buffers);
        var scalar_storage: [max_launch_arguments]gpu_abi.ScalarArgument = undefined;
        if (request.scalars.len != 0) @memcpy(scalar_storage[0..request.scalars.len], request.scalars);
        var order_storage: [max_launch_arguments]backend.PhysicalArgument = undefined;
        const order_count = if (request.argument_order) |order| blk: {
            if (order.len != 0) @memcpy(order_storage[0..order.len], order);
            break :blk order.len;
        } else 0;
        var fill_storage: [max_ordered_fills]OrderedFill = undefined;
        if (request.fills.len != 0) @memcpy(fill_storage[0..request.fills.len], request.fills);

        var native_call: PreparedCallSlot = .{};
        if (self.handle.vtable.prepare_call) |prepare_fn| {
            const prepared_ok = try prepare_fn(
                self.handle.ptr,
                loaded.loaded_artifact,
                buffer_storage[0..request.buffers.len],
                scalar_storage[0..request.scalars.len],
                if (order_count != 0) order_storage[0..order_count] else null,
                &native_call,
            );
            if (!prepared_ok) native_call.vtable = null;
        }
        if (native_call.isActive()) {
            native_call.setParallelHostLoop(request.parallel_host_loop);
        }

        return .{
            .kernel_index = request.kernel_index,
            .buffers = buffer_storage,
            .buffer_count = request.buffers.len,
            .scalars = scalar_storage,
            .scalar_count = request.scalars.len,
            .argument_order = order_storage,
            .argument_order_count = order_count,
            .runtime_scalar_offset = request.runtime_scalar_offset,
            .runtime_scalar_count = request.runtime_scalar_count,
            .runtime_bound = request.runtime_bound,
            .geometry = request.geometry,
            .body_admitted_geometry = request.geometry,
            .parallel_host_loop = request.parallel_host_loop,
            .fills = fill_storage,
            .fill_count = request.fills.len,
            .native_call = native_call,
        };
    }

    pub fn bindPreparedScalars(
        self: *const LoadedKernels,
        prepared: *PreparedKernelLaunch,
        values: []const gpu_abi.ScalarArgument,
        geometry: gpu_abi.LaunchGeometry,
        failure: ?*?BodyAdmissionFailure,
    ) backend.BackendError!void {
        if (prepared.kernel_index >= self.kernels.len) return error.InvalidArtifact;
        if (values.len != prepared.runtime_scalar_count) return error.LaunchArgumentMismatch;
        try self.admitBodyGeometry(prepared.kernel_index, geometry, failure);
        try prepared.bindScalarRange(prepared.runtime_scalar_offset, values);
        prepared.geometry = geometry;
        prepared.body_admitted_geometry = geometry;
        prepared.runtime_bound = true;
    }

    pub fn launchPrepared(
        self: *const LoadedKernels,
        prepared: *PreparedKernelLaunch,
        artifact: *const backend.KernelArtifact,
        options: LaunchOptions,
    ) backend.BackendError!void {
        if (prepared.kernel_index >= self.kernels.len) return error.InvalidArtifact;
        if (!prepared.runtime_bound) return error.LaunchArgumentMismatch;
        if (prepared.body_admitted_geometry == null or !bodyGeometryEqual(prepared.body_admitted_geometry.?, prepared.geometry)) {
            try self.admitBodyGeometry(prepared.kernel_index, prepared.geometry, options.body_failure);
            prepared.body_admitted_geometry = prepared.geometry;
        }
        const loaded = self.kernels[prepared.kernel_index].loaded_artifact;
        try self.handle.validateLoadedArtifact(artifact, loaded);

        const launch_wait_events = try self.executeOrderedFills(
            prepared.fillSlice(),
            options.stream,
            options.wait_events,
        );

        if (options.stream == null and options.wait_events.len == 0 and options.signal_event == null) {
            if (prepared.native_call.isActive()) {
                try prepared.native_call.launch();
                return;
            }
        }
        try self.handle.launchWith(self.capabilities, .{
            .artifact = artifact,
            .loaded_artifact = loaded,
            .buffers = prepared.bufferSlice(),
            .scalar_arguments = prepared.scalarSlice(),
            .argument_order = prepared.argumentOrderSlice(),
            .geometry = prepared.geometry,
            .diagnostic_id = artifact.diagnostic_id,
            .stream = options.stream,
            .wait_events = launch_wait_events,
            .signal_event = options.signal_event,
            .parallel_host_loop = prepared.parallel_host_loop,
        });
    }

    pub fn launchDirect(
        self: *const LoadedKernels,
        request: DirectLaunchRequest,
    ) backend.BackendError!void {
        if (request.kernel_index >= self.kernels.len) return error.InvalidArtifact;
        const loaded = self.kernels[request.kernel_index].loaded_artifact;
        try self.handle.validateLoadedArtifact(request.artifact, loaded);
        if (request.admit_body) {
            try self.admitBodyGeometry(request.kernel_index, request.geometry, request.body_failure);
        }
        const launch_wait_events = try self.executeOrderedFills(
            request.fills,
            request.stream,
            request.wait_events,
        );
        try self.handle.launchWith(self.capabilities, .{
            .artifact = request.artifact,
            .loaded_artifact = loaded,
            .buffers = request.buffers,
            .scalar_arguments = request.scalars,
            .argument_order = request.argument_order,
            .geometry = request.geometry,
            .diagnostic_id = request.artifact.diagnostic_id,
            .stream = request.stream,
            .wait_events = launch_wait_events,
            .signal_event = request.signal_event,
            .parallel_host_loop = request.parallel_host_loop,
        });
    }

    pub fn executeOrderedFills(
        self: *const LoadedKernels,
        fills: []const OrderedFill,
        stream: ?backend.contract.StreamHandle,
        wait_events: []const backend.contract.EventHandle,
    ) backend.BackendError![]const backend.contract.EventHandle {
        if (fills.len == 0) return wait_events;
        var launch_wait_events = wait_events;
        if (launch_wait_events.len != 0) {
            if (stream) |active_stream| {
                try self.handle.waitEvents(.{
                    .stream = active_stream,
                    .wait_events = launch_wait_events,
                });
                launch_wait_events = &.{};
            }
        }
        for (fills) |fill| {
            try self.fillBufferOrdered(fill, stream);
        }
        return launch_wait_events;
    }

    fn fillBufferOrdered(
        self: *const LoadedKernels,
        fill: OrderedFill,
        stream: ?backend.contract.StreamHandle,
    ) backend.BackendError!void {
        if (self.handle.fillBuffer(try fill.request(stream))) |_| {
            return;
        } else |err| switch (err) {
            error.UnsupportedOperation => {},
            else => return err,
        }
        if (fill.byte_size > max_fallback_fill_bytes) return error.UnsupportedOperation;
        const byte_size: usize = @intCast(fill.byte_size);
        var storage: [max_fallback_fill_bytes]u8 = undefined;
        @memset(std.mem.bytesAsSlice(u32, storage[0..byte_size]), fill.pattern);
        try self.handle.writeBuffer(.{
            .handle = fill.buffer,
            .bytes = storage[0..byte_size],
            .stream = if (self.capabilities.runtime.stream_writes) stream else null,
        });
    }
};

const ProbeState = struct {
    recording: backend.recording.BackendState,
    queries: usize = 0,
    fail_at: usize = 0,
    reject_identity: bool = false,
    fill_unsupported: bool = false,

    fn init(allocator: Allocator) ProbeState {
        return .{
            .recording = .{
                .allocator = allocator,
                .kind = .cuda,
                .format = .cuda_ptx,
            },
        };
    }

    fn handle(self: *ProbeState) backend.BackendHandle {
        return .{
            .ptr = self,
            .vtable = &probe_vtable,
            .kind = .cuda,
        };
    }

    fn queryCapabilities(ptr: *anyopaque) backend.BackendError!backend.BackendCapabilities {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        return self.recording.handle().queryCapabilities();
    }

    fn loadArtifact(ptr: *anyopaque, artifact: *const backend.KernelArtifact) backend.BackendError!backend.LoadedArtifact {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        return self.recording.handle().loadArtifact(artifact);
    }

    fn validateLoadedArtifact(ptr: *anyopaque, artifact: *const backend.KernelArtifact, loaded: backend.LoadedArtifact) backend.BackendError!void {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        if (self.reject_identity) return error.ArtifactIdentityMismatch;
        return self.recording.handle().validateLoadedArtifact(artifact, loaded);
    }

    fn queryBodyResources(ptr: *anyopaque, _: backend.LoadedArtifact, geometry: gpu_abi.LaunchGeometry) backend.BackendError!gpu_abi.body.Resources {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        self.queries += 1;
        const threads = geometry.threadgroup[0] * geometry.threadgroup[1] * geometry.threadgroup[2];
        return .{
            .profile = .{ .name = "prepared-probe", .target = .cuda, .cuda_sm = 89, .driver_version = 12080 },
            .registers_per_thread = 32,
            .local_bytes_per_thread = 0,
            .static_shared_bytes = 0,
            .max_threads_per_block = 1024,
            .threads_per_block = threads,
            .active_blocks_per_multiprocessor = if (threads > 64 or self.fail_at == self.queries) 0 else 8,
        };
    }

    fn allocateBuffer(ptr: *anyopaque, request: backend.BufferAllocation) backend.BackendError!backend.BufferHandle {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        return self.recording.handle().allocateBuffer(request);
    }

    fn writeBuffer(ptr: *anyopaque, request: backend.BufferWriteRequest) backend.BackendError!void {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        return self.recording.handle().writeBuffer(request);
    }

    fn fillBuffer(ptr: *anyopaque, request: backend.BufferFillRequest) backend.BackendError!void {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        if (self.fill_unsupported) return error.UnsupportedOperation;
        return self.recording.handle().fillBuffer(request);
    }

    fn createStream(ptr: *anyopaque, request: backend.contract.StreamAllocation) backend.BackendError!backend.contract.StreamHandle {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        return self.recording.handle().createStream(request);
    }

    fn createEvent(ptr: *anyopaque, request: backend.contract.EventAllocation) backend.BackendError!backend.contract.EventHandle {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        return self.recording.handle().createEvent(request);
    }

    fn waitEvents(ptr: *anyopaque, request: backend.contract.StreamWaitRequest) backend.BackendError!void {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        return self.recording.handle().waitEvents(request);
    }

    fn launch(ptr: *anyopaque, request: backend.LaunchRequest) backend.BackendError!void {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        return self.recording.handle().launch(request);
    }

    fn destroyObject(ptr: *anyopaque, id: backend.BackendObjectId) void {
        const self: *ProbeState = @ptrCast(@alignCast(ptr));
        self.recording.handle().destroyObject(id);
    }

    const probe_vtable = backend.BackendVTable{
        .query_capabilities = queryCapabilities,
        .load_artifact = loadArtifact,
        .validate_loaded_artifact = validateLoadedArtifact,
        .query_body_resources = queryBodyResources,
        .allocate_buffer = allocateBuffer,
        .write_buffer = writeBuffer,
        .fill_buffer = fillBuffer,
        .create_stream = createStream,
        .create_event = createEvent,
        .wait_events = waitEvents,
        .launch = launch,
        .destroy_object = destroyObject,
    };
};
