const std = @import("std");
const gpu_abi = @import("gpu_abi");

const backend = @import("root.zig");
const host = @import("host.zig");
const ring_transport = @import("ring_transport.zig");

const Allocator = std.mem.Allocator;

pub const RingClient = ring_transport.RingClient;
pub const RingLimits = ring_transport.RingLimits;
pub const RingStats = ring_transport.RingStats;
pub const WaitHook = ring_transport.WaitHook;

pub const State = struct {
    allocator: Allocator,
    ring: ?ring_transport.RingClient = null,

    pub fn init(allocator: Allocator) State {
        return .{
            .allocator = allocator,
            .ring = null,
        };
    }

    pub fn initWithRing(allocator: Allocator, client: ring_transport.RingClient) State {
        return .{
            .allocator = allocator,
            .ring = client,
        };
    }

    pub fn attachRing(self: *State, client: ring_transport.RingClient) void {
        self.ring = client;
    }

    pub fn detachRing(self: *State) void {
        self.ring = null;
    }

    pub fn isAvailable(self: *const State) bool {
        const client = if (self.ring) |*c| c else return false;
        return client.isAvailable();
    }

    pub fn isRevoked(self: *const State) bool {
        const client = if (self.ring) |*c| c else return false;
        return client.isRevoked();
    }

    pub fn ringStats(self: *const State) ?ring_transport.RingStats {
        const client = if (self.ring) |*c| c else return null;
        return client.stats();
    }

    pub fn deinit(self: *State) void {
        self.ring = null;
    }

    pub fn handle(self: *State) backend.BackendHandle {
        return .{
            .ptr = self,
            .vtable = &vtable,
            .kind = .webgpu,
        };
    }
};

pub fn staticCapabilities() backend.BackendCapabilities {
    return .{
        .identity = .{
            .backend = .webgpu,
            .family = .webgpu,
            .name = "webgpu",
        },
        .memory = .{
            .shared_memory_per_threadgroup_bytes = 16 * 1024,
            .min_buffer_alignment = 4,
        },
        .threadgroup = .{
            .max_threads = 256,
            .max_blocks = .{ 65_535, 65_535, 65_535 },
            .max_threads_per_dim = .{ 256, 256, 64 },
            .max_grid_per_dim = .{ 65_535, 65_535, 65_535 },
            .shared_memory_bytes = 16 * 1024,
        },
        .dtypes = gpu_abi.DTypeSet.init(&.{ .i1, .i32, .u32, .f32 }),
        .layouts = .{
            .row_major = true,
            .compact_strides = true,
            .broadcast_strides = true,
            .tiled = true,
            .opaque_backend_layouts = true,
        },
        .runtime = .{
            .driver_loaded = false,
            .device_context = false,
        },
        .artifact_formats = gpu_abi.ArtifactFormatSet.init(&.{.webgpu_wgsl}),
    };
}

fn queryCapabilities(ptr: *anyopaque) backend.BackendError!backend.BackendCapabilities {
    const state: *State = @ptrCast(@alignCast(ptr));
    var caps = staticCapabilities();
    if (state.ring) |*client| {
        if (client.isAvailable()) {
            const limits = client.queryLimits() catch return caps;
            caps.runtime.driver_loaded = true;
            caps.runtime.device_context = true;
            caps.memory.max_storage_binding_bytes = if (limits.max_storage_binding_bytes == 0) null else limits.max_storage_binding_bytes;
            if (limits.max_workgroups_per_dim != 0) {
                const wg = @min(limits.max_workgroups_per_dim, 65_535);
                caps.threadgroup.max_blocks = .{ wg, wg, wg };
                caps.threadgroup.max_grid_per_dim = .{ wg, wg, wg };
            }
            if (limits.max_threads_per_group != 0) {
                caps.threadgroup.max_threads = @min(limits.max_threads_per_group, 256);
            }
        }
    }
    return caps;
}

fn createArtifact(ptr: *anyopaque, request: backend.CompileRequest) backend.BackendError!backend.KernelArtifact {
    if (request.requested_format != .webgpu_wgsl) return error.UnsupportedOperation;
    const state: *State = @ptrCast(@alignCast(ptr));
    return switch (request.payload) {
        .text => |source| createWgslArtifact(state, request, source),
        .bytes => |source| createWgslArtifact(state, request, source),
        .none => error.UnsupportedOperation,
        .words_u32 => error.UnsupportedArtifactFormat,
    };
}

fn createWgslArtifact(
    state: *State,
    request: backend.CompileRequest,
    source: []const u8,
) backend.BackendError!backend.KernelArtifact {
    if (request.kernel_name.len == 0) return error.InvalidArtifact;
    if (source.len == 0) return error.InvalidArtifact;

    var artifact = backend.KernelArtifact.init(state.allocator, .{
        .backend = .webgpu,
        .format = .webgpu_wgsl,
        .entry_name = request.kernel_name,
        .argument_count = request.argument_count,
        .scalar_argument_count = request.scalar_argument_count,
        .diagnostic_id = request.diagnostic_id,
    }) catch return error.OutOfMemory;
    errdefer artifact.deinit();
    try artifact.setOwnedText(source);
    return artifact;
}

fn activeRing(ptr: *anyopaque) backend.BackendError!*ring_transport.RingClient {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.ring) |*client| {
        try client.checkFence();
        return client;
    }
    return error.RuntimeUnavailable;
}

fn loadArtifact(ptr: *anyopaque, artifact: *const backend.KernelArtifact) backend.BackendError!backend.LoadedArtifact {
    if (artifact.backend != .webgpu or artifact.format != .webgpu_wgsl) return error.InvalidArtifact;
    if (artifact.entry_name.len == 0) return error.InvalidArtifact;
    const source = switch (artifact.payload) {
        .text => |payload| payload,
        else => return error.InvalidArtifact,
    };
    if (source.len == 0) return error.InvalidArtifact;
    const client = try activeRing(ptr);

    const id = try client.artifactLoad(source, artifact.entry_name, artifact.argument_count);
    return .{
        .id = id,
        .backend = .webgpu,
        .format = .webgpu_wgsl,
    };
}

fn allocateBuffer(ptr: *anyopaque, request: backend.BufferAllocation) backend.BackendError!backend.BufferHandle {
    const client = try activeRing(ptr);
    const id = try client.bufferAlloc(request.byte_size, request.alignment);
    return .{
        .id = id,
        .backend = .webgpu,
        .byte_size = request.byte_size,
        .ownership = .backend,
    };
}

fn writeBuffer(ptr: *anyopaque, request: backend.BufferWriteRequest) backend.BackendError!void {
    if (request.stream != null) return error.UnsupportedOperation;
    const client = try activeRing(ptr);
    try client.bufferWrite(request.handle.id, 0, request.bytes);
}

fn readBuffer(ptr: *anyopaque, request: backend.BufferReadRequest) backend.BackendError!void {
    const client = try activeRing(ptr);
    try client.bufferRead(request.handle.id, request.byte_offset, request.bytes);
}

fn launch(ptr: *anyopaque, request: backend.LaunchRequest) backend.BackendError!void {
    const client = try activeRing(ptr);
    const loaded = request.loaded_artifact orelse return error.InvalidArtifact;
    if (loaded.backend != .webgpu or loaded.format != .webgpu_wgsl) return error.InvalidArtifact;

    var arguments: host.Arguments = .{};
    try arguments.marshal(request);
    try client.launch(loaded.id, arguments.bindingSlice(), arguments.scalarSlice(), request.geometry);
}

fn synchronize(ptr: *anyopaque, _: backend.SyncRequest) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.ring) |*client| {
        try client.synchronize();
    }
}

fn destroyObject(ptr: *anyopaque, id: backend.BackendObjectId) void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.ring) |*client| {
        client.objectDestroy(id);
    }
}

const vtable = backend.BackendVTable{
    .query_capabilities = queryCapabilities,
    .create_artifact = createArtifact,
    .load_artifact = loadArtifact,
    .allocate_buffer = allocateBuffer,
    .write_buffer = writeBuffer,
    .read_buffer = readBuffer,
    .launch = launch,
    .synchronize = synchronize,
    .destroy_object = destroyObject,
};

fn addBiasKernel(
    entry_name: []const u8,
    buffers: []const []u8,
    scalars: []const host.Scalar,
    _: gpu_abi.LaunchGeometry,
) bool {
    if (!std.mem.eql(u8, entry_name, "add_bias")) return false;
    if (buffers.len != 2 or scalars.len != 1) return false;
    const bias: f32 = @bitCast(@as(u32, @truncate(scalars[0].bits)));
    const count = @min(buffers[0].len, buffers[1].len) / 4;
    for (0..count) |i| {
        const v: f32 = @bitCast(std.mem.readInt(u32, buffers[0][i * 4 ..][0..4], .little));
        std.mem.writeInt(u32, buffers[1][i * 4 ..][0..4], @bitCast(v + bias), .little);
    }
    return true;
}
