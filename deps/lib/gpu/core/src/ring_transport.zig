const std = @import("std");
const builtin = @import("builtin");
const gpu_abi = @import("gpu_abi");

const backend = @import("root.zig");
const host = @import("host.zig");

pub const ring_magic: u32 = 0x57475052;
pub const ring_version: u32 = 2;
pub const default_req_capacity: u32 = 16;
pub const default_resp_capacity: u32 = 16;
pub const default_wait_timeout_ns: i64 = 5_000_000_000;
pub const max_spin_iterations: u32 = 1_000_000;

pub const flag_ready: u32 = 1 << 0;
pub const flag_revoked: u32 = 1 << 1;
pub const flag_device_lost: u32 = 1 << 2;

pub const Opcode = enum(u16) {
    query_limits = 1,
    artifact_load = 2,
    buffer_alloc = 3,
    buffer_write = 4,
    buffer_read = 5,
    launch = 6,
    synchronize = 7,
    object_destroy = 8,
};

pub const Status = enum(i32) {
    ok = 0,
    invalid_artifact = 1,
    invalid_buffer = 2,
    launch_failed = 3,
    out_of_memory = 4,
    runtime_unavailable = 5,
    scope_revoked = 6,
    device_lost = 7,
    caveat_exceeded = 8,
};

pub const Control = extern struct {
    magic: u32,
    version: u32,
    req_capacity: u32,
    resp_capacity: u32,
    req_offset: u32,
    resp_offset: u32,
    slab_offset: u32,
    slab_bytes: u32,
    flags: u32,
    generation: u32,
    max_workgroups_per_dim: u32,
    max_threads_per_group: u32,
    max_storage_binding_bytes: u64,
    max_memory_bytes: u64,
};

pub const Request = extern struct {
    sent: u32,
    received: u32,
    doorbell: u32,
    reserved: [52]u8 = @splat(0),
};

pub const Response = extern struct {
    received: u32,
    sent: u32,
    doorbell: u32,
    flags: u32,
    max_workgroups_per_dim: u32,
    max_threads_per_group: u32,
    max_storage_binding_bytes: u64,
    allocated_bytes: u64,
    launch_count: u64,
    reserved: [16]u8 = @splat(0),
};

pub const Header = extern struct {
    control: Control,
    request: Request,
    response: Response,
};

pub const RequestSlot = extern struct {
    seq: u32 = 0,
    opcode: u16 = 0,
    flags: u16 = 0,
    object_id: u64 = 0,
    slab_offset: u32 = 0,
    slab_len: u32 = 0,
    aux0: u32 = 0,
    aux1: u32 = 0,
    grid_x: u32 = 0,
    grid_y: u32 = 0,
    grid_z: u32 = 0,
    tg_x: u32 = 0,
    tg_y: u32 = 0,
    tg_z: u32 = 0,
    byte_size: u64 = 0,
};

pub const ResponseSlot = extern struct {
    seq: u32 = 0,
    status: i32 = 0,
    object_id: u64 = 0,
    slab_offset: u32 = 0,
    slab_len: u32 = 0,
    aux_u64: u64 = 0,
};

comptime {
    if (@sizeOf(Control) != 64) @compileError("Control must be one 64-byte line");
    if (@sizeOf(Request) != 64) @compileError("Request must be one 64-byte line");
    if (@sizeOf(Response) != 64) @compileError("Response must be one 64-byte line");
    if (@sizeOf(Header) != 192) @compileError("Header must be 192 bytes");
    if (@sizeOf(RequestSlot) != 64) @compileError("RequestSlot must be 64 bytes");
    if (@sizeOf(ResponseSlot) != 32) @compileError("ResponseSlot must be 32 bytes");
}

pub const RingLimits = struct {
    max_storage_binding_bytes: u64 = 128 * 1024 * 1024,
    max_memory_bytes: u64 = 0,
    max_workgroups_per_dim: u32 = 65_535,
    max_threads_per_group: u32 = 256,
    initial_generation: u32 = 1,
    ready: bool = true,
};

pub const EffectiveLimits = struct {
    max_storage_binding_bytes: u64,
    max_memory_bytes: u64,
    max_workgroups_per_dim: u32,
    max_threads_per_group: u32,
};

fn bound(comptime T: type, caveat: T, device: T) T {
    if (caveat == 0) return device;
    if (device == 0) return caveat;
    return @min(caveat, device);
}

pub fn effectiveLimits(header: *const Header) EffectiveLimits {
    const max_memory = @atomicLoad(u64, &header.control.max_memory_bytes, .acquire);
    const caveat_storage = @atomicLoad(u64, &header.control.max_storage_binding_bytes, .acquire);
    const device_storage = @atomicLoad(u64, &header.response.max_storage_binding_bytes, .acquire);
    return .{
        .max_storage_binding_bytes = bound(u64, caveat_storage, device_storage),
        .max_memory_bytes = max_memory,
        .max_workgroups_per_dim = bound(
            u32,
            @atomicLoad(u32, &header.control.max_workgroups_per_dim, .acquire),
            @atomicLoad(u32, &header.response.max_workgroups_per_dim, .acquire),
        ),
        .max_threads_per_group = bound(
            u32,
            @atomicLoad(u32, &header.control.max_threads_per_group, .acquire),
            @atomicLoad(u32, &header.response.max_threads_per_group, .acquire),
        ),
    };
}

pub fn ringFlags(header: *const Header) u32 {
    return @atomicLoad(u32, &header.control.flags, .acquire) | @atomicLoad(u32, &header.response.flags, .acquire);
}

pub const RingStats = struct {
    allocated_bytes: u64,
    launch_count: u64,
    capability_generation: u32,
    flags: u32,
};

pub const WaitHook = struct {
    ctx: ?*anyopaque = null,
    wait_fn: *const fn (ctx: ?*anyopaque, header: *Header, observed_doorbell: u32) bool,
};

pub const FormatError = error{
    InvalidCapacity,
    BufferTooSmall,
    InvalidHeader,
};

pub fn isPowerOfTwo(n: u32) bool {
    return n >= 2 and (n & (n - 1)) == 0;
}

pub fn requiredBytes(req_capacity: u32, resp_capacity: u32, slab_bytes: u32) FormatError!usize {
    if (!isPowerOfTwo(req_capacity) or !isPowerOfTwo(resp_capacity)) return error.InvalidCapacity;
    if (slab_bytes < 64) return error.BufferTooSmall;
    const req_bytes = std.math.mul(usize, req_capacity, @sizeOf(RequestSlot)) catch return error.BufferTooSmall;
    const resp_bytes = std.math.mul(usize, resp_capacity, @sizeOf(ResponseSlot)) catch return error.BufferTooSmall;
    const step1 = std.math.add(usize, @sizeOf(Header), req_bytes) catch return error.BufferTooSmall;
    const step2 = std.math.add(usize, step1, resp_bytes) catch return error.BufferTooSmall;
    const slab_off = std.mem.alignForward(usize, step2, 16);
    return std.math.add(usize, slab_off, slab_bytes) catch return error.BufferTooSmall;
}

pub fn formatRegion(
    buffer: []align(8) u8,
    req_capacity: u32,
    resp_capacity: u32,
    limits: RingLimits,
) FormatError!*Header {
    if (!isPowerOfTwo(req_capacity) or !isPowerOfTwo(resp_capacity)) return error.InvalidCapacity;
    const req_offset: usize = @sizeOf(Header);
    const req_bytes = std.math.mul(usize, req_capacity, @sizeOf(RequestSlot)) catch return error.BufferTooSmall;
    const resp_offset = std.math.add(usize, req_offset, req_bytes) catch return error.BufferTooSmall;
    const resp_bytes = std.math.mul(usize, resp_capacity, @sizeOf(ResponseSlot)) catch return error.BufferTooSmall;
    const raw_slab_offset = std.math.add(usize, resp_offset, resp_bytes) catch return error.BufferTooSmall;
    const slab_offset = std.mem.alignForward(usize, raw_slab_offset, 16);
    if (buffer.len < slab_offset + 64) return error.BufferTooSmall;
    const slab_bytes_usize = buffer.len - slab_offset;
    const slab_bytes = std.math.cast(u32, slab_bytes_usize) orelse return error.BufferTooSmall;

    @memset(buffer, 0);
    const header: *Header = @ptrCast(buffer.ptr);
    header.* = .{
        .control = .{
            .magic = ring_magic,
            .version = ring_version,
            .req_capacity = req_capacity,
            .resp_capacity = resp_capacity,
            .req_offset = @intCast(req_offset),
            .resp_offset = @intCast(resp_offset),
            .slab_offset = @intCast(slab_offset),
            .slab_bytes = slab_bytes,
            .flags = 0,
            .generation = limits.initial_generation,
            .max_workgroups_per_dim = limits.max_workgroups_per_dim,
            .max_threads_per_group = limits.max_threads_per_group,
            .max_storage_binding_bytes = limits.max_storage_binding_bytes,
            .max_memory_bytes = limits.max_memory_bytes,
        },
        .request = .{ .sent = 0, .received = 0, .doorbell = 0 },
        .response = .{
            .received = 0,
            .sent = 0,
            .doorbell = 0,
            .flags = if (limits.ready) flag_ready else 0,
            .max_workgroups_per_dim = 0,
            .max_threads_per_group = 0,
            .max_storage_binding_bytes = 0,
            .allocated_bytes = 0,
            .launch_count = 0,
        },
    };
    return header;
}

pub fn revokeScope(header: *Header) void {
    _ = @atomicRmw(u32, &header.control.flags, .Or, flag_revoked, .acq_rel);
    _ = @atomicRmw(u32, &header.control.generation, .Add, 1, .acq_rel);
    _ = @atomicRmw(u32, &header.response.doorbell, .Add, 1, .seq_cst);
    notifyDoorbell(&header.response.doorbell);
    _ = @atomicRmw(u32, &header.request.doorbell, .Add, 1, .seq_cst);
    notifyDoorbell(&header.request.doorbell);
}

pub fn markDeviceLost(header: *Header) void {
    _ = @atomicRmw(u32, &header.response.flags, .Or, flag_device_lost, .acq_rel);
    _ = @atomicRmw(u32, &header.response.doorbell, .Add, 1, .seq_cst);
    notifyDoorbell(&header.response.doorbell);
}

fn notifyDoorbell(doorbell: *u32) void {
    if (comptime builtin.target.cpu.arch.isWasm() and std.Target.wasm.featureSetHas(builtin.target.cpu.features, .atomics)) {
        asm volatile (
            \\ local.get %[ptr]
            \\ i32.const 1
            \\ memory.atomic.notify 0
            \\ drop
            :
            : [ptr] "r" (doorbell),
        );
    }
}

fn mapStatus(code: i32) backend.BackendError!void {
    return switch (code) {
        @backingInt(Status.ok) => {},
        @backingInt(Status.invalid_artifact) => error.InvalidArtifact,
        @backingInt(Status.invalid_buffer) => error.InvalidBuffer,
        @backingInt(Status.launch_failed) => error.LaunchFailed,
        @backingInt(Status.out_of_memory) => error.OutOfMemory,
        @backingInt(Status.caveat_exceeded) => error.OutOfMemory,
        @backingInt(Status.scope_revoked) => error.RuntimeUnavailable,
        @backingInt(Status.device_lost) => error.RuntimeUnavailable,
        @backingInt(Status.runtime_unavailable) => error.RuntimeUnavailable,
        else => error.RuntimeUnavailable,
    };
}

pub const ValidatedLayout = struct {
    req_capacity: u32,
    resp_capacity: u32,
    req_offset: usize,
    resp_offset: usize,
    slab_offset: usize,
    slab_bytes: usize,
};

pub fn validateLayout(buffer_len: usize, header: *const Header) FormatError!ValidatedLayout {
    if (buffer_len < @sizeOf(Header)) return error.BufferTooSmall;
    if (@atomicLoad(u32, &header.control.magic, .acquire) != ring_magic) return error.InvalidHeader;
    if (@atomicLoad(u32, &header.control.version, .acquire) != ring_version) return error.InvalidHeader;
    const req_capacity = @atomicLoad(u32, &header.control.req_capacity, .acquire);
    const resp_capacity = @atomicLoad(u32, &header.control.resp_capacity, .acquire);
    if (!isPowerOfTwo(req_capacity) or !isPowerOfTwo(resp_capacity)) return error.InvalidCapacity;
    const req_offset: usize = @atomicLoad(u32, &header.control.req_offset, .acquire);
    const resp_offset: usize = @atomicLoad(u32, &header.control.resp_offset, .acquire);
    const slab_offset: usize = @atomicLoad(u32, &header.control.slab_offset, .acquire);
    const slab_bytes: usize = @atomicLoad(u32, &header.control.slab_bytes, .acquire);

    const req_total = std.math.mul(usize, req_capacity, @sizeOf(RequestSlot)) catch return error.InvalidHeader;
    const resp_total = std.math.mul(usize, resp_capacity, @sizeOf(ResponseSlot)) catch return error.InvalidHeader;
    const req_end = std.math.add(usize, req_offset, req_total) catch return error.InvalidHeader;
    const resp_end = std.math.add(usize, resp_offset, resp_total) catch return error.InvalidHeader;
    const slab_end = std.math.add(usize, slab_offset, slab_bytes) catch return error.InvalidHeader;

    if (req_offset < @sizeOf(Header) or (req_offset % @alignOf(RequestSlot)) != 0) return error.InvalidHeader;
    if (resp_offset < req_end or (resp_offset % @alignOf(ResponseSlot)) != 0) return error.InvalidHeader;
    if (slab_offset < resp_end or slab_bytes < 64) return error.InvalidHeader;
    if (slab_end > buffer_len) return error.BufferTooSmall;

    return .{
        .req_capacity = req_capacity,
        .resp_capacity = resp_capacity,
        .req_offset = req_offset,
        .resp_offset = resp_offset,
        .slab_offset = slab_offset,
        .slab_bytes = slab_bytes,
    };
}

pub const RingClient = struct {
    base: [*]align(8) u8,
    byte_len: usize,
    header: *Header,
    layout: ValidatedLayout,
    bound_generation: u32,
    next_seq: u32 = 1,
    wait_hook: ?WaitHook = null,
    wait_timeout_ns: i64 = default_wait_timeout_ns,

    pub fn attach(buffer: []align(8) u8, wait_hook: ?WaitHook) FormatError!RingClient {
        if (buffer.len < @sizeOf(Header)) return error.BufferTooSmall;
        const header: *Header = @ptrCast(buffer.ptr);
        const layout = try validateLayout(buffer.len, header);

        return .{
            .base = buffer.ptr,
            .byte_len = buffer.len,
            .header = header,
            .layout = layout,
            .bound_generation = @atomicLoad(u32, &header.control.generation, .acquire),
            .wait_hook = wait_hook,
        };
    }

    pub fn isRevoked(self: *const RingClient) bool {
        const flags = @atomicLoad(u32, &self.header.control.flags, .acquire);
        const gen = @atomicLoad(u32, &self.header.control.generation, .acquire);
        return (flags & flag_revoked) != 0 or gen != self.bound_generation;
    }

    pub fn isDeviceLost(self: *const RingClient) bool {
        const flags = @atomicLoad(u32, &self.header.response.flags, .acquire);
        return (flags & flag_device_lost) != 0;
    }

    pub fn isAvailable(self: *const RingClient) bool {
        const flags = ringFlags(self.header);
        const gen = @atomicLoad(u32, &self.header.control.generation, .acquire);
        if ((flags & flag_ready) == 0) return false;
        if ((flags & (flag_revoked | flag_device_lost)) != 0) return false;
        return gen == self.bound_generation;
    }

    pub fn stats(self: *const RingClient) RingStats {
        return .{
            .allocated_bytes = @atomicLoad(u64, &self.header.response.allocated_bytes, .acquire),
            .launch_count = @atomicLoad(u64, &self.header.response.launch_count, .acquire),
            .capability_generation = @atomicLoad(u32, &self.header.control.generation, .acquire),
            .flags = ringFlags(self.header),
        };
    }

    pub fn checkFence(self: *const RingClient) backend.BackendError!void {
        if (!self.isAvailable()) return error.RuntimeUnavailable;
    }

    fn requestSlots(self: *const RingClient) [*]RequestSlot {
        const ptr: [*]u8 = @ptrCast(self.base);
        return @ptrCast(@alignCast(ptr + self.layout.req_offset));
    }

    fn responseSlots(self: *const RingClient) [*]ResponseSlot {
        const ptr: [*]u8 = @ptrCast(self.base);
        return @ptrCast(@alignCast(ptr + self.layout.resp_offset));
    }

    pub fn slab(self: *const RingClient) []u8 {
        const ptr: [*]u8 = @ptrCast(self.base);
        return (ptr + self.layout.slab_offset)[0..self.layout.slab_bytes];
    }

    fn call(self: *RingClient, req_in: RequestSlot) backend.BackendError!ResponseSlot {
        try self.checkFence();

        const cap = self.layout.req_capacity;
        const mask = cap - 1;
        const head = @atomicLoad(u32, &self.header.request.sent, .monotonic);
        const tail = @atomicLoad(u32, &self.header.response.received, .acquire);
        if (head -% tail >= cap) return error.RuntimeUnavailable;

        const seq = self.next_seq;
        self.next_seq +%= 1;
        if (self.next_seq == 0) self.next_seq = 1;

        var req = req_in;
        req.seq = seq;

        const slot = &self.requestSlots()[head & mask];
        slot.* = req;
        @atomicStore(u32, &self.header.request.sent, head +% 1, .release);
        _ = @atomicRmw(u32, &self.header.request.doorbell, .Add, 1, .seq_cst);
        notifyDoorbell(&self.header.request.doorbell);

        return self.awaitResponse(seq);
    }

    fn awaitResponse(self: *RingClient, expected_seq: u32) backend.BackendError!ResponseSlot {
        const resp_mask = self.layout.resp_capacity - 1;
        var spins: u32 = 0;

        while (true) {
            const observed = @atomicLoad(u32, &self.header.response.doorbell, .seq_cst);
            const resp_tail = @atomicLoad(u32, &self.header.request.received, .monotonic);
            const resp_head = @atomicLoad(u32, &self.header.response.sent, .acquire);
            if (resp_head != resp_tail) {
                const resp = self.responseSlots()[resp_tail & resp_mask];
                @atomicStore(u32, &self.header.request.received, resp_tail +% 1, .release);
                if (resp.seq == expected_seq) return resp;
                continue;
            }

            try self.checkFence();

            if (self.wait_hook) |hook| {
                if (!hook.wait_fn(hook.ctx, self.header, observed)) {
                    const tail_after = @atomicLoad(u32, &self.header.request.received, .monotonic);
                    const head_after = @atomicLoad(u32, &self.header.response.sent, .acquire);
                    if (head_after == tail_after) return error.RuntimeUnavailable;
                }
                continue;
            }

            if (comptime builtin.target.cpu.arch.isWasm() and std.Target.wasm.featureSetHas(builtin.target.cpu.features, .atomics)) {
                const wait_rc = asm volatile (
                    \\ local.get %[ptr]
                    \\ local.get %[expected]
                    \\ local.get %[timeout]
                    \\ memory.atomic.wait32 0
                    \\ local.set %[ret]
                    : [ret] "=r" (-> u32),
                    : [ptr] "r" (&self.header.response.doorbell),
                      [expected] "r" (observed),
                      [timeout] "r" (self.wait_timeout_ns),
                );
                if (wait_rc == 2) return error.RuntimeUnavailable;
                continue;
            }

            spins += 1;
            if (spins >= max_spin_iterations) return error.RuntimeUnavailable;
            std.atomic.spinLoopHint();
        }
    }

    pub fn queryLimits(self: *RingClient) backend.BackendError!RingLimits {
        try self.checkFence();
        const resp = try self.call(.{ .opcode = @backingInt(Opcode.query_limits) });
        try mapStatus(resp.status);
        const limits = effectiveLimits(self.header);
        return .{
            .max_storage_binding_bytes = if (resp.aux_u64 != 0) resp.aux_u64 else limits.max_storage_binding_bytes,
            .max_memory_bytes = limits.max_memory_bytes,
            .max_workgroups_per_dim = limits.max_workgroups_per_dim,
            .max_threads_per_group = limits.max_threads_per_group,
            .initial_generation = self.bound_generation,
            .ready = true,
        };
    }

    pub fn artifactLoad(
        self: *RingClient,
        source: []const u8,
        entry_name: []const u8,
        argument_count: u32,
    ) backend.BackendError!u64 {
        try self.checkFence();
        const total = std.math.add(usize, source.len, entry_name.len) catch return error.InvalidArtifact;
        const buf = self.slab();
        if (total > buf.len) return error.OutOfMemory;
        @memcpy(buf[0..source.len], source);
        @memcpy(buf[source.len..total], entry_name);

        const resp = try self.call(.{
            .opcode = @backingInt(Opcode.artifact_load),
            .slab_offset = 0,
            .slab_len = @intCast(total),
            .aux0 = @intCast(entry_name.len),
            .aux1 = argument_count,
        });
        try mapStatus(resp.status);
        if (resp.object_id == 0) return error.RuntimeUnavailable;
        return resp.object_id;
    }

    pub fn bufferAlloc(self: *RingClient, byte_size: usize, alignment: u32) backend.BackendError!u64 {
        try self.checkFence();
        const max_mem = @atomicLoad(u64, &self.header.control.max_memory_bytes, .acquire);
        if (max_mem != 0) {
            const live = @atomicLoad(u64, &self.header.response.allocated_bytes, .acquire);
            const projected = std.math.add(u64, live, byte_size) catch return error.OutOfMemory;
            if (projected > max_mem) return error.OutOfMemory;
        }
        const resp = try self.call(.{
            .opcode = @backingInt(Opcode.buffer_alloc),
            .aux0 = alignment,
            .byte_size = byte_size,
        });
        try mapStatus(resp.status);
        if (resp.object_id == 0) return error.OutOfMemory;
        return resp.object_id;
    }

    pub fn bufferWrite(self: *RingClient, id: u64, byte_offset: usize, bytes: []const u8) backend.BackendError!void {
        try self.checkFence();
        const buf = self.slab();
        if (bytes.len == 0) {
            const resp = try self.call(.{
                .opcode = @backingInt(Opcode.buffer_write),
                .object_id = id,
                .slab_offset = 0,
                .slab_len = 0,
                .aux0 = std.math.cast(u32, byte_offset) orelse return error.InvalidBuffer,
                .byte_size = 0,
            });
            return mapStatus(resp.status);
        }

        var done: usize = 0;
        while (done < bytes.len) {
            const chunk = @min(bytes.len - done, buf.len);
            const cur_off = std.math.add(usize, byte_offset, done) catch return error.InvalidBuffer;
            const cur_off_u32 = std.math.cast(u32, cur_off) orelse return error.InvalidBuffer;
            @memcpy(buf[0..chunk], bytes[done .. done + chunk]);
            const resp = try self.call(.{
                .opcode = @backingInt(Opcode.buffer_write),
                .object_id = id,
                .slab_offset = 0,
                .slab_len = @intCast(chunk),
                .aux0 = cur_off_u32,
                .byte_size = chunk,
            });
            try mapStatus(resp.status);
            done += chunk;
        }
    }

    pub fn bufferRead(self: *RingClient, id: u64, byte_offset: usize, out_bytes: []u8) backend.BackendError!void {
        try self.checkFence();
        const buf = self.slab();
        if (out_bytes.len == 0) return;

        var done: usize = 0;
        while (done < out_bytes.len) {
            const chunk = @min(out_bytes.len - done, buf.len);
            const cur_off = std.math.add(usize, byte_offset, done) catch return error.InvalidBuffer;
            const cur_off_u32 = std.math.cast(u32, cur_off) orelse return error.InvalidBuffer;
            const resp = try self.call(.{
                .opcode = @backingInt(Opcode.buffer_read),
                .object_id = id,
                .slab_offset = 0,
                .slab_len = 0,
                .aux0 = cur_off_u32,
                .byte_size = chunk,
            });
            try mapStatus(resp.status);
            if (resp.slab_len != chunk) return error.InvalidBuffer;
            const end_off = std.math.add(usize, resp.slab_offset, resp.slab_len) catch return error.InvalidBuffer;
            if (end_off > buf.len) return error.InvalidBuffer;
            @memcpy(out_bytes[done .. done + chunk], buf[resp.slab_offset..end_off]);
            done += chunk;
        }
    }

    pub fn launch(
        self: *RingClient,
        artifact_id: u64,
        bindings_slice: []const host.Binding,
        scalars_slice: []const host.Scalar,
        geometry: gpu_abi.LaunchGeometry,
    ) backend.BackendError!void {
        try self.checkFence();
        const limits = effectiveLimits(self.header);
        const max_wg = limits.max_workgroups_per_dim;
        if (max_wg != 0) {
            if (geometry.grid[0] > max_wg or geometry.grid[1] > max_wg or geometry.grid[2] > max_wg) {
                return error.LaunchFailed;
            }
        }
        const max_tg = limits.max_threads_per_group;
        if (max_tg != 0) {
            const tg_xy = std.math.mul(u64, geometry.threadgroup[0], geometry.threadgroup[1]) catch return error.LaunchFailed;
            const tg_total = std.math.mul(u64, tg_xy, geometry.threadgroup[2]) catch return error.LaunchFailed;
            if (tg_total > max_tg) return error.LaunchFailed;
        }

        const bind_bytes = std.mem.sliceAsBytes(bindings_slice);
        const scalar_bytes = std.mem.sliceAsBytes(scalars_slice);
        const total = std.math.add(usize, bind_bytes.len, scalar_bytes.len) catch return error.LaunchArgumentMismatch;
        const buf = self.slab();
        if (total > buf.len) return error.OutOfMemory;
        @memcpy(buf[0..bind_bytes.len], bind_bytes);
        @memcpy(buf[bind_bytes.len..total], scalar_bytes);

        const resp = try self.call(.{
            .opcode = @backingInt(Opcode.launch),
            .object_id = artifact_id,
            .slab_offset = 0,
            .slab_len = @intCast(total),
            .aux0 = @intCast(bindings_slice.len),
            .aux1 = @intCast(scalars_slice.len),
            .grid_x = geometry.grid[0],
            .grid_y = geometry.grid[1],
            .grid_z = geometry.grid[2],
            .tg_x = geometry.threadgroup[0],
            .tg_y = geometry.threadgroup[1],
            .tg_z = geometry.threadgroup[2],
            .byte_size = geometry.dynamic_shared_memory_bytes,
        });
        return mapStatus(resp.status);
    }

    pub fn synchronize(self: *RingClient) backend.BackendError!void {
        try self.checkFence();
        const resp = try self.call(.{ .opcode = @backingInt(Opcode.synchronize) });
        return mapStatus(resp.status);
    }

    pub fn objectDestroy(self: *RingClient, id: u64) void {
        if (!self.isAvailable()) return;
        _ = self.call(.{
            .opcode = @backingInt(Opcode.object_destroy),
            .object_id = id,
        }) catch {};
    }
};

pub const LoopbackKernelFn = *const fn (
    entry_name: []const u8,
    buffers: []const []u8,
    scalars: []const host.Scalar,
    geometry: gpu_abi.LaunchGeometry,
) bool;

pub const LoopbackServer = struct {
    allocator: std.mem.Allocator,
    base: [*]align(8) u8,
    header: *Header,
    layout: ValidatedLayout,
    kernel_fn: ?LoopbackKernelFn = null,
    next_id: u64 = 1,
    artifacts: std.AutoHashMapUnmanaged(u64, ArtifactEntry) = .empty,
    buffers: std.AutoHashMapUnmanaged(u64, []u8) = .empty,

    const ArtifactEntry = struct {
        source: []u8,
        entry_name: []u8,
        argument_count: u32,
    };

    pub fn init(allocator: std.mem.Allocator, buffer: []align(8) u8, kernel_fn: ?LoopbackKernelFn) FormatError!LoopbackServer {
        if (buffer.len < @sizeOf(Header)) return error.BufferTooSmall;
        const header: *Header = @ptrCast(buffer.ptr);
        const layout = try validateLayout(buffer.len, header);
        return .{
            .allocator = allocator,
            .base = buffer.ptr,
            .header = header,
            .layout = layout,
            .kernel_fn = kernel_fn,
        };
    }

    pub fn deinit(self: *LoopbackServer) void {
        var ait = self.artifacts.valueIterator();
        while (ait.next()) |a| {
            self.allocator.free(a.source);
            self.allocator.free(a.entry_name);
        }
        self.artifacts.deinit(self.allocator);
        var bit = self.buffers.valueIterator();
        while (bit.next()) |b| self.allocator.free(b.*);
        self.buffers.deinit(self.allocator);
    }

    pub fn waitHook(self: *LoopbackServer) WaitHook {
        return .{
            .ctx = self,
            .wait_fn = onWait,
        };
    }

    fn onWait(ctx: ?*anyopaque, _: *Header, _: u32) bool {
        const self: *LoopbackServer = @ptrCast(@alignCast(ctx.?));
        return self.stepOnce();
    }

    fn requestSlots(self: *const LoopbackServer) [*]RequestSlot {
        const ptr: [*]u8 = @ptrCast(self.base);
        return @ptrCast(@alignCast(ptr + self.layout.req_offset));
    }

    fn responseSlots(self: *const LoopbackServer) [*]ResponseSlot {
        const ptr: [*]u8 = @ptrCast(self.base);
        return @ptrCast(@alignCast(ptr + self.layout.resp_offset));
    }

    fn slab(self: *const LoopbackServer) []u8 {
        const ptr: [*]u8 = @ptrCast(self.base);
        return (ptr + self.layout.slab_offset)[0..self.layout.slab_bytes];
    }

    pub fn stepOnce(self: *LoopbackServer) bool {
        const tail = @atomicLoad(u32, &self.header.response.received, .monotonic);
        const head = @atomicLoad(u32, &self.header.request.sent, .acquire);
        if (head == tail) return false;

        const rhead = @atomicLoad(u32, &self.header.response.sent, .monotonic);
        const rtail = @atomicLoad(u32, &self.header.request.received, .acquire);
        if (rhead -% rtail >= self.layout.resp_capacity) return false;

        const req = self.requestSlots()[tail & (self.layout.req_capacity - 1)];
        @atomicStore(u32, &self.header.response.received, tail +% 1, .release);

        const resp = self.dispatch(req);
        self.responseSlots()[rhead & (self.layout.resp_capacity - 1)] = resp;
        @atomicStore(u32, &self.header.response.sent, rhead +% 1, .release);
        _ = @atomicRmw(u32, &self.header.response.doorbell, .Add, 1, .seq_cst);
        notifyDoorbell(&self.header.response.doorbell);
        return true;
    }

    fn dispatch(self: *LoopbackServer, req: RequestSlot) ResponseSlot {
        const flags = ringFlags(self.header);
        if ((flags & flag_revoked) != 0) return .{ .seq = req.seq, .status = @backingInt(Status.scope_revoked) };
        if ((flags & flag_device_lost) != 0) return .{ .seq = req.seq, .status = @backingInt(Status.device_lost) };

        const op = std.enums.fromInt(Opcode, req.opcode) orelse {
            return .{ .seq = req.seq, .status = @backingInt(Status.runtime_unavailable) };
        };
        const mem = self.slab();

        switch (op) {
            .query_limits => return .{
                .seq = req.seq,
                .status = @backingInt(Status.ok),
                .aux_u64 = effectiveLimits(self.header).max_storage_binding_bytes,
            },
            .artifact_load => {
                const end = std.math.add(usize, req.slab_offset, req.slab_len) catch return .{ .seq = req.seq, .status = @backingInt(Status.invalid_artifact) };
                if (end > mem.len or req.aux0 == 0 or req.aux0 >= req.slab_len) {
                    return .{ .seq = req.seq, .status = @backingInt(Status.invalid_artifact) };
                }
                const payload = mem[req.slab_offset..end];
                const src_len = payload.len - req.aux0;
                const src = self.allocator.dupe(u8, payload[0..src_len]) catch return .{ .seq = req.seq, .status = @backingInt(Status.out_of_memory) };
                errdefer self.allocator.free(src);
                const entry = self.allocator.dupe(u8, payload[src_len..]) catch return .{ .seq = req.seq, .status = @backingInt(Status.out_of_memory) };
                errdefer self.allocator.free(entry);
                const id = self.next_id;
                self.next_id += 1;
                self.artifacts.put(self.allocator, id, .{
                    .source = src,
                    .entry_name = entry,
                    .argument_count = req.aux1,
                }) catch return .{ .seq = req.seq, .status = @backingInt(Status.out_of_memory) };
                return .{ .seq = req.seq, .status = @backingInt(Status.ok), .object_id = id };
            },
            .buffer_alloc => {
                const byte_size = std.math.cast(usize, req.byte_size) orelse return .{ .seq = req.seq, .status = @backingInt(Status.out_of_memory) };
                const max_memory = @atomicLoad(u64, &self.header.control.max_memory_bytes, .acquire);
                if (max_memory != 0) {
                    const live = @atomicLoad(u64, &self.header.response.allocated_bytes, .acquire);
                    const projected = std.math.add(u64, live, req.byte_size) catch return .{ .seq = req.seq, .status = @backingInt(Status.caveat_exceeded) };
                    if (projected > max_memory) return .{ .seq = req.seq, .status = @backingInt(Status.caveat_exceeded) };
                }
                const storage = self.allocator.alloc(u8, byte_size) catch return .{ .seq = req.seq, .status = @backingInt(Status.out_of_memory) };
                errdefer self.allocator.free(storage);
                @memset(storage, 0);
                const id = self.next_id;
                self.next_id += 1;
                self.buffers.put(self.allocator, id, storage) catch return .{ .seq = req.seq, .status = @backingInt(Status.out_of_memory) };
                _ = @atomicRmw(u64, &self.header.response.allocated_bytes, .Add, req.byte_size, .acq_rel);
                return .{ .seq = req.seq, .status = @backingInt(Status.ok), .object_id = id };
            },
            .buffer_write => {
                const target = self.buffers.get(req.object_id) orelse return .{ .seq = req.seq, .status = @backingInt(Status.invalid_buffer) };
                const src_end = std.math.add(usize, req.slab_offset, req.slab_len) catch return .{ .seq = req.seq, .status = @backingInt(Status.invalid_buffer) };
                const dst_end = std.math.add(usize, req.aux0, req.slab_len) catch return .{ .seq = req.seq, .status = @backingInt(Status.invalid_buffer) };
                if (src_end > mem.len or dst_end > target.len) return .{ .seq = req.seq, .status = @backingInt(Status.invalid_buffer) };
                @memcpy(target[req.aux0..dst_end], mem[req.slab_offset..src_end]);
                return .{ .seq = req.seq, .status = @backingInt(Status.ok) };
            },
            .buffer_read => {
                const target = self.buffers.get(req.object_id) orelse return .{ .seq = req.seq, .status = @backingInt(Status.invalid_buffer) };
                const len = std.math.cast(usize, req.byte_size) orelse return .{ .seq = req.seq, .status = @backingInt(Status.invalid_buffer) };
                const src_end = std.math.add(usize, req.aux0, len) catch return .{ .seq = req.seq, .status = @backingInt(Status.invalid_buffer) };
                if (src_end > target.len or len > mem.len) return .{ .seq = req.seq, .status = @backingInt(Status.invalid_buffer) };
                @memcpy(mem[0..len], target[req.aux0..src_end]);
                return .{
                    .seq = req.seq,
                    .status = @backingInt(Status.ok),
                    .slab_offset = 0,
                    .slab_len = @intCast(len),
                };
            },
            .launch => {
                const art = self.artifacts.get(req.object_id) orelse return .{ .seq = req.seq, .status = @backingInt(Status.invalid_artifact) };
                const bind_count = req.aux0;
                const scalar_count = req.aux1;
                if (bind_count > backend.contract.max_launch_arguments or scalar_count > backend.contract.max_launch_arguments) {
                    return .{ .seq = req.seq, .status = @backingInt(Status.launch_failed) };
                }
                const bind_bytes = @as(usize, bind_count) * @sizeOf(host.Binding);
                const scalar_bytes = @as(usize, scalar_count) * @sizeOf(host.Scalar);
                const total = std.math.add(usize, bind_bytes, scalar_bytes) catch return .{ .seq = req.seq, .status = @backingInt(Status.launch_failed) };
                const end = std.math.add(usize, req.slab_offset, total) catch return .{ .seq = req.seq, .status = @backingInt(Status.launch_failed) };
                if (total != req.slab_len or end > mem.len) return .{ .seq = req.seq, .status = @backingInt(Status.launch_failed) };

                var bufs: [backend.contract.max_launch_arguments][]u8 = undefined;
                for (0..bind_count) |i| {
                    const off = req.slab_offset + i * @sizeOf(host.Binding);
                    var b: host.Binding = undefined;
                    @memcpy(std.mem.asBytes(&b), mem[off .. off + @sizeOf(host.Binding)]);
                    bufs[i] = self.buffers.get(b.handle_id) orelse return .{ .seq = req.seq, .status = @backingInt(Status.invalid_buffer) };
                }
                var scalars: [backend.contract.max_launch_arguments]host.Scalar = undefined;
                for (0..scalar_count) |i| {
                    const off = req.slab_offset + bind_bytes + i * @sizeOf(host.Scalar);
                    @memcpy(std.mem.asBytes(&scalars[i]), mem[off .. off + @sizeOf(host.Scalar)]);
                }
                if (self.kernel_fn) |exec| {
                    const dyn_smem = std.math.cast(u32, req.byte_size) orelse return .{ .seq = req.seq, .status = @backingInt(Status.launch_failed) };
                    const ok = exec(
                        art.entry_name,
                        bufs[0..bind_count],
                        scalars[0..scalar_count],
                        .{
                            .grid = .{ req.grid_x, req.grid_y, req.grid_z },
                            .threadgroup = .{ req.tg_x, req.tg_y, req.tg_z },
                            .dynamic_shared_memory_bytes = dyn_smem,
                        },
                    );
                    if (!ok) return .{ .seq = req.seq, .status = @backingInt(Status.launch_failed) };
                }
                _ = @atomicRmw(u64, &self.header.response.launch_count, .Add, 1, .acq_rel);
                return .{ .seq = req.seq, .status = @backingInt(Status.ok) };
            },
            .synchronize => return .{ .seq = req.seq, .status = @backingInt(Status.ok) },
            .object_destroy => {
                if (self.buffers.fetchRemove(req.object_id)) |kv| {
                    const n = kv.value.len;
                    self.allocator.free(kv.value);
                    _ = @atomicRmw(u64, &self.header.response.allocated_bytes, .Sub, n, .acq_rel);
                } else if (self.artifacts.fetchRemove(req.object_id)) |kv| {
                    self.allocator.free(kv.value.source);
                    self.allocator.free(kv.value.entry_name);
                }
                return .{ .seq = req.seq, .status = @backingInt(Status.ok) };
            },
        }
    }
};

fn testScaleKernel(
    entry_name: []const u8,
    buffers: []const []u8,
    scalars: []const host.Scalar,
    _: gpu_abi.LaunchGeometry,
) bool {
    if (!std.mem.eql(u8, entry_name, "scale_f32")) return false;
    if (buffers.len != 2 or scalars.len != 1) return false;
    if (buffers[0].len != buffers[1].len or (buffers[0].len % 4) != 0) return false;
    const scale: f32 = @bitCast(@as(u32, @truncate(scalars[0].bits)));
    const count = buffers[0].len / 4;
    for (0..count) |i| {
        const bits = std.mem.readInt(u32, buffers[0][i * 4 ..][0..4], .little);
        const val: f32 = @bitCast(bits);
        const out_bits: u32 = @bitCast(val * scale);
        std.mem.writeInt(u32, buffers[1][i * 4 ..][0..4], out_bits, .little);
    }
    return true;
}
