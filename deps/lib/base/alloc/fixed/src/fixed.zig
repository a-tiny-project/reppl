const std = @import("std");
const observe = @import("alloc_observe");

const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

pub const FixedBuffer = if (observe.enabled)
    ObservedFixedBuffer
else
    std.heap.FixedBufferAllocator;

pub fn used(owner: *const FixedBuffer) usize {
    return if (comptime observe.enabled)
        owner.inner.end_index
    else
        owner.end_index;
}

pub const Tracked = struct {
    fixed: FixedBuffer,
    peak_bytes: usize = 0,
    high_water_bytes: usize = 0,
    exhausted: bool = false,

    const Self = @This();

    pub const Status = struct {
        used_bytes: usize,
        peak_bytes: usize,
        high_water_bytes: usize,
        exhausted: bool,
    };

    pub fn init(bytes: []u8) Self {
        return .{ .fixed = FixedBuffer.init(bytes) };
    }

    pub fn reset(self: *Self) void {
        self.fixed.reset();
        self.peak_bytes = 0;
        self.exhausted = false;
    }

    pub fn allocator(self: *Self) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    pub fn status(self: *const Self) Status {
        return .{
            .used_bytes = used(&self.fixed),
            .peak_bytes = self.peak_bytes,
            .high_water_bytes = self.high_water_bytes,
            .exhausted = self.exhausted,
        };
    }

    fn observeUsage(self: *Self) void {
        const used_bytes = used(&self.fixed);
        self.peak_bytes = @max(self.peak_bytes, used_bytes);
        self.high_water_bytes = @max(self.high_water_bytes, used_bytes);
    }

    fn rawAlloc(
        context: *anyopaque,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        const result = self.fixed.allocator().rawAlloc(
            len,
            alignment,
            return_address,
        ) orelse {
            self.exhausted = true;
            return null;
        };
        self.observeUsage();
        return result;
    }

    fn rawResize(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        const self: *Self = @ptrCast(@alignCast(context));
        const resized = self.fixed.allocator().rawResize(
            memory,
            alignment,
            new_len,
            return_address,
        );
        if (resized) self.observeUsage();
        return resized;
    }

    fn rawRemap(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        const result = self.fixed.allocator().rawRemap(
            memory,
            alignment,
            new_len,
            return_address,
        );
        if (result != null) self.observeUsage();
        return result;
    }

    fn rawFree(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        return_address: usize,
    ) void {
        const self: *Self = @ptrCast(@alignCast(context));
        self.fixed.allocator().rawFree(
            memory,
            alignment,
            return_address,
        );
    }

    const vtable: Allocator.VTable = .{
        .alloc = rawAlloc,
        .resize = rawResize,
        .remap = rawRemap,
        .free = rawFree,
    };
};

fn storage(owner: *const FixedBuffer) []u8 {
    return if (comptime observe.enabled)
        owner.inner.buffer
    else
        owner.buffer;
}

fn placement(owner: *const FixedBuffer, len: usize, alignment: Alignment) ?usize {
    const bytes = storage(owner);
    const cursor = used(owner);
    const padding = (0 -% @intFromPtr(bytes.ptr + cursor)) & (alignment.toByteUnits() - 1);
    const size = std.math.add(usize, len, padding) catch return null;
    if (size > bytes.len - cursor) return null;
    return cursor + padding;
}

fn commit(
    owner: *FixedBuffer,
    start: usize,
    len: usize,
    alignment: Alignment,
    return_address: usize,
) [*]u8 {
    if (comptime observe.enabled) {
        return owner.allocator().rawAlloc(len, alignment, return_address) orelse unreachable;
    }
    owner.end_index = start + len;
    return owner.buffer.ptr + start;
}

pub const Chunks = struct {
    inner: ChunkStorage,

    const Self = @This();
    pub const maximum_chunk_count = ChunkStorage.maximum_chunk_count;

    pub fn init(
        backing: Allocator,
        initial_capacity: usize,
        maximum_capacity: usize,
    ) Self {
        return .{ .inner = .init(
            backing,
            initial_capacity,
            maximum_capacity,
        ) };
    }

    pub fn allocator(self: *Self) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    pub fn isAllocator(candidate: Allocator) bool {
        return candidate.vtable == &vtable;
    }

    pub fn retain(self: *Self) void {
        self.inner.retain();
    }

    pub fn discard(self: *Self) void {
        self.inner.discard();
    }

    fn rawAlloc(
        context: *anyopaque,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        return self.inner.allocate(.retained, len, alignment, return_address);
    }

    fn rawResize(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        const self: *Self = @ptrCast(@alignCast(context));
        return self.inner.resize(memory, alignment, new_len, return_address);
    }

    fn rawRemap(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        return self.inner.remap(
            .retained,
            memory,
            alignment,
            new_len,
            return_address,
        );
    }

    fn rawFree(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        return_address: usize,
    ) void {
        const self: *Self = @ptrCast(@alignCast(context));
        self.inner.free(.retained, memory, alignment, return_address);
    }

    const vtable: Allocator.VTable = .{
        .alloc = rawAlloc,
        .resize = rawResize,
        .remap = rawRemap,
        .free = rawFree,
    };
};

pub const Recycling = struct {
    inner: ChunkStorage,

    const Self = @This();
    pub const maximum_chunk_count = ChunkStorage.maximum_chunk_count;

    pub fn init(
        backing: Allocator,
        initial_capacity: usize,
        maximum_capacity: usize,
    ) Self {
        return .{ .inner = .init(
            backing,
            initial_capacity,
            maximum_capacity,
        ) };
    }

    pub fn allocator(self: *Self) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    pub fn reset(self: *Self) void {
        self.inner.reset();
    }

    pub fn discard(self: *Self) void {
        self.inner.discard();
    }

    pub fn metadataExhausted(self: *const Self) bool {
        return self.inner.metadata_exhausted;
    }

    fn rawAlloc(
        context: *anyopaque,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        return self.inner.allocate(.recycling, len, alignment, return_address);
    }

    fn rawResize(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        const self: *Self = @ptrCast(@alignCast(context));
        return self.inner.resize(memory, alignment, new_len, return_address);
    }

    fn rawRemap(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        return self.inner.remap(
            .recycling,
            memory,
            alignment,
            new_len,
            return_address,
        );
    }

    fn rawFree(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        return_address: usize,
    ) void {
        const self: *Self = @ptrCast(@alignCast(context));
        self.inner.free(.recycling, memory, alignment, return_address);
    }

    const vtable: Allocator.VTable = .{
        .alloc = rawAlloc,
        .resize = rawResize,
        .remap = rawRemap,
        .free = rawFree,
    };
};

const ChunkMode = enum {
    retained,
    recycling,
};

const ChunkStorage = struct {
    backing: Allocator,
    initial_capacity: usize,
    maximum_capacity: usize,
    next_capacity: usize,
    chunks: [maximum_chunk_count]Chunk = undefined,
    chunk_count: usize = 0,
    active_indices: [maximum_chunk_count]u8 = undefined,
    active_chunk_count: usize = 0,
    metadata_exhausted: bool = false,

    const Self = @This();
    const maximum_chunk_count = 64;

    const Chunk = struct {
        fixed: FixedBuffer,
        alignment: Alignment,
        live_allocations: usize,
        active: bool,
    };

    fn init(
        backing: Allocator,
        initial_capacity: usize,
        maximum_capacity: usize,
    ) Self {
        std.debug.assert(initial_capacity > 0);
        std.debug.assert(maximum_capacity >= initial_capacity);
        return .{
            .backing = backing,
            .initial_capacity = initial_capacity,
            .maximum_capacity = maximum_capacity,
            .next_capacity = initial_capacity,
        };
    }

    fn reset(self: *Self) void {
        for (self.chunks[0..self.chunk_count]) |*chunk| {
            chunk.fixed.reset();
            chunk.live_allocations = 0;
            chunk.active = false;
        }
        self.active_chunk_count = 0;
        self.metadata_exhausted = false;
    }

    fn retain(self: *Self) void {
        self.chunk_count = 0;
        self.active_chunk_count = 0;
        self.metadata_exhausted = false;
    }

    fn discard(self: *Self) void {
        while (self.chunk_count != 0) {
            self.chunk_count -= 1;
            const chunk = &self.chunks[self.chunk_count];
            self.backing.rawFree(
                storage(&chunk.fixed),
                chunk.alignment,
                @returnAddress(),
            );
        }
        self.active_chunk_count = 0;
        self.next_capacity = self.initial_capacity;
        self.metadata_exhausted = false;
    }

    fn allocate(
        self: *Self,
        mode: ChunkMode,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        if (self.current()) |active| {
            if (placement(&active.fixed, len, alignment)) |start| {
                return allocateFrom(mode, active, start, len, alignment, return_address);
            }
        }
        const start = self.refill(mode, len, alignment) orelse return null;
        return allocateFrom(mode, self.current().?, start, len, alignment, return_address);
    }

    fn resize(
        self: *Self,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        if (new_len <= memory.len) return true;
        if (self.current()) |active| {
            if (active.fixed.ownsSlice(memory)) {
                return active.fixed.allocator().rawResize(
                    memory,
                    alignment,
                    new_len,
                    return_address,
                );
            }
        }
        return false;
    }

    fn remap(
        self: *Self,
        mode: ChunkMode,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        if (new_len <= memory.len) return memory.ptr;
        if (self.current()) |active| {
            if (active.fixed.ownsSlice(memory)) {
                if (active.fixed.allocator().rawRemap(
                    memory,
                    alignment,
                    new_len,
                    return_address,
                )) |result| return result;
            }
        }
        if (mode == .recycling) return null;
        const result = self.allocate(
            mode,
            new_len,
            alignment,
            return_address,
        ) orelse return null;
        @memcpy(result[0..memory.len], memory);
        return result;
    }

    fn free(
        self: *Self,
        mode: ChunkMode,
        memory: []u8,
        alignment: Alignment,
        return_address: usize,
    ) void {
        if (mode == .retained) {
            if (self.current()) |active| {
                if (!active.fixed.ownsSlice(memory)) return;
                active.fixed.allocator().rawFree(
                    memory,
                    alignment,
                    return_address,
                );
            }
            return;
        }

        var active_position = self.active_chunk_count;
        while (active_position != 0) {
            active_position -= 1;
            const active_index = self.active_indices[active_position];
            const active = &self.chunks[active_index];
            if (!active.fixed.ownsSlice(memory)) continue;
            std.debug.assert(active.live_allocations > 0);
            active.fixed.allocator().rawFree(
                memory,
                alignment,
                return_address,
            );
            active.live_allocations -= 1;
            self.deactivateEmptyTail();
            return;
        }
    }

    fn current(self: *Self) ?*Chunk {
        if (self.active_chunk_count == 0) return null;
        const active_index = self.active_indices[self.active_chunk_count - 1];
        return &self.chunks[active_index];
    }

    noinline fn refill(
        self: *Self,
        mode: ChunkMode,
        len: usize,
        alignment: Alignment,
    ) ?usize {
        if (self.active_chunk_count < self.chunk_count) {
            for (self.chunks[0..self.chunk_count], 0..) |*retained, retained_index| {
                if (retained.active) continue;
                retained.fixed.reset();
                if (mode == .recycling and
                    retained.alignment.toByteUnits() < alignment.toByteUnits())
                {
                    continue;
                }
                const start = placement(&retained.fixed, len, alignment) orelse continue;
                self.activate(retained_index);
                return start;
            }
        }
        if (self.chunk_count == self.chunks.len) {
            if (mode == .recycling) self.metadata_exhausted = true;
            return null;
        }
        const scheduled_capacity = self.next_capacity;
        const capacity = @max(scheduled_capacity, len);
        const chunk_alignment = Alignment.max(alignment, .@"16");
        const pointer = self.backing.rawAlloc(
            capacity,
            chunk_alignment,
            @returnAddress(),
        ) orelse return null;
        const bytes = pointer[0..capacity];
        self.chunks[self.chunk_count] = .{
            .fixed = FixedBuffer.init(bytes),
            .alignment = chunk_alignment,
            .live_allocations = 0,
            .active = false,
        };
        self.chunk_count += 1;
        self.activate(self.chunk_count - 1);
        const doubled = std.math.mul(usize, scheduled_capacity, 2) catch
            std.math.maxInt(usize);
        self.next_capacity = @min(doubled, self.maximum_capacity);
        return 0;
    }

    fn activate(self: *Self, chunk_index: usize) void {
        std.debug.assert(chunk_index < self.chunk_count);
        std.debug.assert(!self.chunks[chunk_index].active);
        std.debug.assert(self.chunks[chunk_index].live_allocations == 0);
        std.debug.assert(self.active_chunk_count < self.active_indices.len);
        self.chunks[chunk_index].active = true;
        self.active_indices[self.active_chunk_count] = @intCast(chunk_index);
        self.active_chunk_count += 1;
    }

    fn deactivateEmptyTail(self: *Self) void {
        while (self.current()) |active| {
            if (active.live_allocations != 0) return;
            active.fixed.reset();
            active.active = false;
            self.active_chunk_count -= 1;
        }
    }

    fn allocateFrom(
        mode: ChunkMode,
        chunk: *Chunk,
        start: usize,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) [*]u8 {
        const result = commit(&chunk.fixed, start, len, alignment, return_address);
        if (mode == .recycling) {
            std.debug.assert(
                chunk.live_allocations < std.math.maxInt(usize),
            );
            chunk.live_allocations += 1;
        }
        return result;
    }
};

pub const Monotonic = struct {
    backing: Allocator,
    chunk_capacity: usize,
    current: ?FixedBuffer = null,

    const Self = @This();

    pub fn init(backing: Allocator, chunk_capacity: usize) Self {
        std.debug.assert(chunk_capacity > 0);
        return .{
            .backing = backing,
            .chunk_capacity = chunk_capacity,
        };
    }

    pub fn allocator(self: *Self) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    pub fn isBackedBy(self: *const Self, candidate: Allocator) bool {
        return self.backing.ptr == candidate.ptr and
            self.backing.vtable == candidate.vtable;
    }

    fn rawAlloc(
        context: *anyopaque,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        if (self.current) |*current| {
            if (placement(current, len, alignment)) |start| {
                return commit(current, start, len, alignment, return_address);
            }
        }
        if (len > self.chunk_capacity) {
            return self.backing.rawAlloc(
                len,
                alignment,
                @returnAddress(),
            );
        }
        const chunk_alignment = Alignment.max(alignment, .@"16");
        const pointer = self.backing.rawAlloc(
            self.chunk_capacity,
            chunk_alignment,
            @returnAddress(),
        ) orelse return null;
        self.current = FixedBuffer.init(pointer[0..self.chunk_capacity]);
        return commit(&self.current.?, 0, len, alignment, return_address);
    }

    fn rawResize(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        if (new_len <= memory.len) return true;
        const self: *Self = @ptrCast(@alignCast(context));
        if (self.current) |*current| {
            if (current.ownsSlice(memory)) {
                return current.allocator().rawResize(
                    memory,
                    alignment,
                    new_len,
                    return_address,
                );
            }
        }
        return false;
    }

    fn rawRemap(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        if (new_len <= memory.len) return memory.ptr;
        const self: *Self = @ptrCast(@alignCast(context));
        if (self.current) |*current| {
            if (current.ownsSlice(memory)) {
                if (current.allocator().rawRemap(
                    memory,
                    alignment,
                    new_len,
                    return_address,
                )) |result| return result;
            }
        }
        const result = rawAlloc(
            self,
            new_len,
            alignment,
            return_address,
        ) orelse return null;
        @memcpy(result[0..memory.len], memory);
        return result;
    }

    fn rawFree(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        return_address: usize,
    ) void {
        const self: *Self = @ptrCast(@alignCast(context));
        if (self.current) |*current| {
            if (current.ownsSlice(memory)) {
                current.allocator().rawFree(
                    memory,
                    alignment,
                    return_address,
                );
            }
        }
    }

    const vtable: Allocator.VTable = .{
        .alloc = rawAlloc,
        .resize = rawResize,
        .remap = rawRemap,
        .free = rawFree,
    };
};

pub const Fallback = struct {
    fixed: FixedBuffer,
    backing: Allocator,

    const Self = @This();

    pub fn init(storage_bytes: []u8, backing: Allocator) Self {
        return .{
            .fixed = FixedBuffer.init(storage_bytes),
            .backing = backing,
        };
    }

    pub fn allocator(self: *Self) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    fn rawAlloc(
        context: *anyopaque,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        if (placement(&self.fixed, len, alignment)) |start| {
            return commit(&self.fixed, start, len, alignment, return_address);
        }
        return self.backing.rawAlloc(
            len,
            alignment,
            return_address,
        );
    }

    fn rawResize(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        const self: *Self = @ptrCast(@alignCast(context));
        if (self.fixed.ownsSlice(memory)) {
            return self.fixed.allocator().rawResize(
                memory,
                alignment,
                new_len,
                return_address,
            );
        }
        return self.backing.rawResize(
            memory,
            alignment,
            new_len,
            return_address,
        );
    }

    fn rawRemap(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        if (!self.fixed.ownsSlice(memory)) {
            return self.backing.rawRemap(
                memory,
                alignment,
                new_len,
                return_address,
            );
        }
        if (self.fixed.allocator().rawRemap(
            memory,
            alignment,
            new_len,
            return_address,
        )) |result| return result;
        const result = rawAlloc(
            self,
            new_len,
            alignment,
            return_address,
        ) orelse return null;
        @memcpy(result[0..@min(memory.len, new_len)], memory[0..@min(memory.len, new_len)]);
        self.fixed.allocator().rawFree(
            memory,
            alignment,
            return_address,
        );
        return result;
    }

    fn rawFree(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        return_address: usize,
    ) void {
        const self: *Self = @ptrCast(@alignCast(context));
        if (self.fixed.ownsSlice(memory)) {
            self.fixed.allocator().rawFree(
                memory,
                alignment,
                return_address,
            );
            return;
        }
        self.backing.rawFree(
            memory,
            alignment,
            return_address,
        );
    }

    const vtable: Allocator.VTable = .{
        .alloc = rawAlloc,
        .resize = rawResize,
        .remap = rawRemap,
        .free = rawFree,
    };
};

const ObservedFixedBuffer = struct {
    inner: std.heap.FixedBufferAllocator,
    producer_id: u64,

    const Self = @This();

    pub fn init(buffer: []u8) Self {
        return .{
            .inner = std.heap.FixedBufferAllocator.init(buffer),
            .producer_id = observe.producerId(),
        };
    }

    pub fn allocator(self: *Self) Allocator {
        return .{
            .ptr = self,
            .vtable = &VTable(false).vtable,
        };
    }

    pub fn threadSafeAllocator(self: *Self) Allocator {
        return .{
            .ptr = self,
            .vtable = &VTable(true).vtable,
        };
    }

    pub fn ownsPtr(self: *Self, ptr: [*]u8) bool {
        return self.inner.ownsPtr(ptr);
    }

    pub fn ownsSlice(self: *Self, slice: []u8) bool {
        return self.inner.ownsSlice(slice);
    }

    pub fn isLastAllocation(self: *Self, buffer: []u8) bool {
        return self.inner.isLastAllocation(buffer);
    }

    pub fn reset(self: *Self) void {
        self.inner.reset();
    }

    fn VTable(comptime thread_safe: bool) type {
        return struct {
            const vtable: Allocator.VTable = .{
                .alloc = rawAlloc,
                .resize = rawResize,
                .remap = rawRemap,
                .free = rawFree,
            };

            fn innerAllocator(self: *Self) Allocator {
                return if (thread_safe)
                    self.inner.threadSafeAllocator()
                else
                    self.inner.allocator();
            }

            fn rawAlloc(
                context: *anyopaque,
                len: usize,
                alignment: Alignment,
                return_address: usize,
            ) ?[*]u8 {
                const self: *Self = @ptrCast(@alignCast(context));
                var span = observe.begin(
                    self.producer_id,
                    .fixed_buffer,
                    .alloc,
                    0,
                    0,
                    len,
                    alignment.toByteUnits(),
                    return_address,
                );
                const result = innerAllocator(self).rawAlloc(
                    len,
                    alignment,
                    return_address,
                );
                span.finish(.{
                    .address = if (result) |ptr| @intFromPtr(ptr) else 0,
                    .succeeded = result != null,
                });
                return result;
            }

            fn rawResize(
                context: *anyopaque,
                memory: []u8,
                alignment: Alignment,
                new_len: usize,
                return_address: usize,
            ) bool {
                const self: *Self = @ptrCast(@alignCast(context));
                var span = observe.begin(
                    self.producer_id,
                    .fixed_buffer,
                    .resize,
                    @intFromPtr(memory.ptr),
                    memory.len,
                    new_len,
                    alignment.toByteUnits(),
                    return_address,
                );
                const succeeded = innerAllocator(self).rawResize(
                    memory,
                    alignment,
                    new_len,
                    return_address,
                );
                span.finish(.{
                    .address = if (succeeded) @intFromPtr(memory.ptr) else 0,
                    .succeeded = succeeded,
                });
                return succeeded;
            }

            fn rawRemap(
                context: *anyopaque,
                memory: []u8,
                alignment: Alignment,
                new_len: usize,
                return_address: usize,
            ) ?[*]u8 {
                const self: *Self = @ptrCast(@alignCast(context));
                var span = observe.begin(
                    self.producer_id,
                    .fixed_buffer,
                    .remap,
                    @intFromPtr(memory.ptr),
                    memory.len,
                    new_len,
                    alignment.toByteUnits(),
                    return_address,
                );
                const result = innerAllocator(self).rawRemap(
                    memory,
                    alignment,
                    new_len,
                    return_address,
                );
                span.finish(.{
                    .address = if (result) |ptr| @intFromPtr(ptr) else 0,
                    .succeeded = result != null,
                });
                return result;
            }

            fn rawFree(
                context: *anyopaque,
                memory: []u8,
                alignment: Alignment,
                return_address: usize,
            ) void {
                const self: *Self = @ptrCast(@alignCast(context));
                var span = observe.begin(
                    self.producer_id,
                    .fixed_buffer,
                    .free,
                    @intFromPtr(memory.ptr),
                    memory.len,
                    0,
                    alignment.toByteUnits(),
                    return_address,
                );
                innerAllocator(self).rawFree(
                    memory,
                    alignment,
                    return_address,
                );
                span.finish(.{
                    .address = @intFromPtr(memory.ptr),
                    .succeeded = true,
                });
            }
        };
    }
};
