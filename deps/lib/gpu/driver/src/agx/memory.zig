const std = @import("std");
const abi = @import("abi.zig");
const iokit = @import("iokit.zig");
const iosurface = @import("sys").apple.iosurface;

pub const Error = abi.Error;
pub const BufferKind = abi.BufferKind;
pub const Connection = iokit.Connection;
pub const IOSurface = iosurface.Surface;

pub const Buffer = struct {
    handle: u32 = 0,
    gpu: u64 = 0,
    cpu: u64 = 0,
    size: u64 = 0,
    kind: BufferKind = .data_rw,
    iosurface_id: u32 = 0,
    width: u32 = 0,
    height: u32 = 0,
    bytes_per_row: u32 = 0,
    bytes_per_element: u32 = 0,

    pub fn allocate(conn: Connection, size: u64, kind: BufferKind) Error!Buffer {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        if (size == 0 or kind == .iosurface) return error.InvalidArgument;
        const req = abi.AllocateRequest.forKind(size, kind);
        var res: abi.AllocateResponse = .{};
        const out_len = conn.callStruct(
            abi.selector_allocate,
            std.mem.asBytes(&req),
            std.mem.asBytes(&res),
        ) orelse return error.AllocateFailed;
        if (out_len != @sizeOf(abi.AllocateResponse)) return error.AllocateFailed;
        if (res.handle == 0 or res.cpu_address == 0 or res.gpu_address == 0 or res.mapped_size < size) {
            if (res.handle != 0) _ = conn.trap1(abi.trap_free, res.handle);
            return error.AllocateFailed;
        }
        return .{
            .handle = res.handle,
            .gpu = res.gpu_address,
            .cpu = res.cpu_address,
            .size = res.mapped_size,
            .kind = kind,
        };
    }

    pub fn allocateAlias(conn: Connection, parent: Buffer, offset: u64) Error!Buffer {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        if (parent.handle == 0 or offset >= parent.size) return error.InvalidArgument;
        const req = abi.AllocateRequest.forAlias(parent.cpu, parent.size, parent.handle, offset);
        var res: abi.AllocateResponse = .{};
        const out_len = conn.callStruct(
            abi.selector_allocate,
            std.mem.asBytes(&req),
            std.mem.asBytes(&res),
        ) orelse return error.AllocateFailed;
        if (out_len != @sizeOf(abi.AllocateResponse)) return error.AllocateFailed;
        if (res.handle == 0 or
            res.gpu_address != parent.gpu + offset or
            (res.cpu_address != 0 and res.cpu_address != parent.cpu + offset) or
            res.mapped_size != parent.size - offset)
        {
            if (res.handle != 0) _ = conn.trap1(abi.trap_free, res.handle);
            return error.AllocateFailed;
        }
        return .{
            .handle = res.handle,
            .gpu = res.gpu_address,
            .cpu = parent.cpu + offset,
            .size = res.mapped_size,
            .kind = parent.kind,
        };
    }

    pub fn fromIOSurface(conn: Connection, surface: IOSurface) Error!Buffer {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        const surface_id = iosurface.id(surface);
        const alloc_size = iosurface.allocSize(surface);
        const row_bytes = iosurface.bytesPerRow(surface);
        const elem_bytes = iosurface.bytesPerElement(surface);
        const dims = iosurface.size(surface);
        if (surface_id == 0 or alloc_size == 0 or row_bytes == 0 or dims[0] == 0 or dims[1] == 0) {
            return error.InvalidArgument;
        }
        const width = std.math.cast(u32, dims[0]) orelse return error.InvalidArgument;
        const height = std.math.cast(u32, dims[1]) orelse return error.InvalidArgument;
        const bpr = std.math.cast(u32, row_bytes) orelse return error.InvalidArgument;
        const bpe = std.math.cast(u32, elem_bytes) orelse return error.InvalidArgument;

        const cpu_ptr: [*]u8 = iosurface.baseAddress(surface) orelse blk: {
            const mapped = iosurface.lock(surface) orelse return error.AllocateFailed;
            iosurface.unlock(surface);
            break :blk mapped.base;
        };

        const req = abi.AllocateRequest.forIOSurface(surface_id);
        var res: abi.AllocateResponse = .{};
        const out_len = conn.callStruct(
            abi.selector_allocate,
            std.mem.asBytes(&req),
            std.mem.asBytes(&res),
        ) orelse return error.AllocateFailed;
        if (out_len != @sizeOf(abi.AllocateResponse)) return error.AllocateFailed;
        if (res.handle == 0 or res.gpu_address == 0 or res.mapped_size < alloc_size) {
            if (res.handle != 0) _ = conn.trap1(abi.trap_free, res.handle);
            return error.AllocateFailed;
        }
        return .{
            .handle = res.handle,
            .gpu = res.gpu_address,
            .cpu = if (res.cpu_address != 0) res.cpu_address else @intFromPtr(cpu_ptr),
            .size = res.mapped_size,
            .kind = .iosurface,
            .iosurface_id = surface_id,
            .width = width,
            .height = height,
            .bytes_per_row = bpr,
            .bytes_per_element = bpe,
        };
    }

    pub fn free(self: *Buffer, conn: Connection) void {
        if (comptime !abi.supported) return;
        if (self.handle != 0) {
            _ = conn.trap1(abi.trap_free, self.handle);
            self.* = .{};
        }
    }

    pub fn bytes(self: Buffer) []u8 {
        if (self.cpu == 0 or self.size == 0) return &.{};
        const ptr: [*]u8 = @ptrFromInt(@as(usize, @intCast(self.cpu)));
        return ptr[0..@intCast(self.size)];
    }

    pub fn sliceTyped(self: Buffer, comptime T: type, byte_offset: usize, count: usize) Error![]T {
        if (self.cpu == 0) return error.InvalidArgument;
        const byte_len = std.math.mul(usize, count, @sizeOf(T)) catch return error.InvalidArgument;
        if (byte_offset > self.size or byte_len > self.size - byte_offset) return error.InvalidArgument;
        const base = std.math.cast(usize, self.cpu) orelse return error.InvalidArgument;
        const addr = std.math.add(usize, base, byte_offset) catch return error.InvalidArgument;
        if (addr % @alignOf(T) != 0) return error.InvalidArgument;
        const ptr: [*]align(@alignOf(T)) u8 = @ptrFromInt(addr);
        return std.mem.bytesAsSlice(T, ptr[0..byte_len]);
    }

    pub fn gpuAt(self: Buffer, byte_offset: u64) Error!u64 {
        if (byte_offset >= self.size) return error.InvalidArgument;
        return self.gpu + byte_offset;
    }
};

pub const SharedRegion = struct {
    handle: u32 = 0,
    cpu: u64 = 0,
    size: u32 = 0,
    kind: u32 = 0,

    pub fn create(conn: Connection, kind: u32, size: u32) Error!SharedRegion {
        if (comptime !abi.supported) return error.UnsupportedPlatform;
        const input = [2]u64{ size, kind };
        var res: abi.SharedCreateResponse = .{};
        const out_len = conn.callMethodScalarToStruct(
            abi.selector_create_shared,
            &input,
            std.mem.asBytes(&res),
        ) orelse return error.SharedCreateFailed;
        if (out_len != @sizeOf(abi.SharedCreateResponse) or res.cpu_address == 0 or res.size != size or res.handle == 0) {
            if (res.handle != 0) {
                const h = [1]u64{res.handle};
                _ = conn.callScalar(abi.selector_release_shared, &h);
            }
            return error.SharedCreateFailed;
        }
        const words_ptr: [*]volatile u32 = @ptrFromInt(@as(usize, @intCast(res.cpu_address)));
        const n_words = size / 4;
        for (0..n_words) |j| {
            words_ptr[j] = 0x72510000 ^ (kind << 16) ^ @as(u32, @intCast(j));
        }
        for (0..n_words) |j| {
            if (words_ptr[j] != (0x72510000 ^ (kind << 16) ^ @as(u32, @intCast(j)))) {
                const h = [1]u64{res.handle};
                _ = conn.callScalar(abi.selector_release_shared, &h);
                return error.SharedCreateFailed;
            }
        }
        return .{
            .handle = res.handle,
            .cpu = res.cpu_address,
            .size = res.size,
            .kind = kind,
        };
    }

    pub fn release(self: *SharedRegion, conn: Connection) void {
        if (comptime !abi.supported) return;
        if (self.handle != 0) {
            const h = [1]u64{self.handle};
            _ = conn.callScalar(abi.selector_release_shared, &h);
            self.* = .{};
        }
    }

    pub fn fixedBytes(self: SharedRegion) *[abi.shared_region_bytes]u8 {
        return @ptrFromInt(@as(usize, @intCast(self.cpu)));
    }
};
