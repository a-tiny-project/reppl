const std = @import("std");
const observe = @import("alloc_observe");

const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

pub const Bump = BumpAllocator(1);

pub fn BumpAllocator(comptime min_alignment: usize) type {
    comptime {
        std.debug.assert(min_alignment > 0 and std.math.isPowerOfTwo(min_alignment));
    }
    return if (observe.enabled)
        ObservedBump(min_alignment)
    else
        UnobservedBump(min_alignment);
}

fn UnobservedBump(comptime min_alignment: usize) type {
    return struct {
        backing: Allocator,
        current: ?*Chunk = null,
        total_capacity: usize = 0,

        const Self = @This();
        const chunk_alignment_bytes = @max(@alignOf(Chunk), min_alignment);
        const chunk_alignment = Alignment.fromByteUnits(chunk_alignment_bytes);
        const header_bytes = chunk_alignment.forward(@sizeOf(Chunk));
        const initial_chunk_bytes = @max(@as(usize, 4096), header_bytes + 64);

        pub const ResetMode = std.heap.ArenaAllocator.ResetMode;

        const Chunk = struct {
            size: usize,
            end_index: usize,
            previous: ?*Chunk,

            fn allocatedSlice(self: *Chunk) []u8 {
                return @as([*]u8, @ptrCast(self))[0..self.size];
            }

            fn buffer(self: *Chunk) []u8 {
                return self.allocatedSlice()[header_bytes..];
            }

            fn constBuffer(self: *const Chunk) []const u8 {
                return @as([*]const u8, @ptrCast(self))[header_bytes..self.size];
            }

            fn capacity(self: *const Chunk) usize {
                return self.size - header_bytes;
            }

            fn remaining(self: *const Chunk) usize {
                return self.capacity() - self.end_index;
            }

            fn usedSlice(self: *const Chunk) []const u8 {
                return self.constBuffer()[0..self.end_index];
            }
        };

        pub const ChunkIterator = struct {
            current: ?*const Chunk,

            pub fn next(it: *ChunkIterator) ?[]const u8 {
                while (it.current) |chunk| {
                    it.current = chunk.previous;
                    if (chunk.end_index != 0) return chunk.usedSlice();
                }
                return null;
            }
        };

        pub fn init(backing: Allocator) Self {
            return .{ .backing = backing };
        }

        pub fn deinit(self: *Self) void {
            self.freeAll(@returnAddress());
        }

        pub fn allocator(self: *Self) Allocator {
            return .{ .ptr = self, .vtable = &vtable };
        }

        pub inline fn allocBytes(
            self: *Self,
            len: usize,
            alignment: Alignment,
        ) Allocator.Error![*]u8 {
            return self.allocWithReturnAddress(len, alignment, @returnAddress()) orelse error.OutOfMemory;
        }

        pub fn reset(self: *Self, mode: ResetMode) bool {
            const ra = @returnAddress();
            switch (mode) {
                .free_all => {
                    self.freeAll(ra);
                    return true;
                },
                .retain_capacity => {
                    const current = self.current orelse return true;
                    var retained = current;
                    var candidate = current.previous;
                    while (candidate) |chunk| : (candidate = chunk.previous) {
                        if (chunk.capacity() > retained.capacity()) retained = chunk;
                    }
                    self.freeExcept(retained, ra);
                    retained.previous = null;
                    retained.end_index = 0;
                    self.current = retained;
                    self.total_capacity = retained.capacity();
                    return true;
                },
                .retain_with_limit => |limit| {
                    const current = self.current orelse return true;
                    if (limit == 0) {
                        self.freeAll(ra);
                        return true;
                    }
                    var best_fit: ?*Chunk = null;
                    var smallest: *Chunk = current;
                    var candidate: ?*Chunk = current;
                    while (candidate) |chunk| : (candidate = chunk.previous) {
                        const cap = chunk.capacity();
                        if (cap <= limit) {
                            if (best_fit == null or cap > best_fit.?.capacity()) best_fit = chunk;
                        }
                        if (cap < smallest.capacity()) smallest = chunk;
                    }
                    if (best_fit) |retained| {
                        self.freeExcept(retained, ra);
                        retained.previous = null;
                        retained.end_index = 0;
                        self.current = retained;
                        self.total_capacity = retained.capacity();
                        return true;
                    }
                    self.freeExcept(smallest, ra);
                    smallest.previous = null;
                    smallest.end_index = 0;
                    const target_size = std.math.add(usize, header_bytes, limit) catch {
                        self.current = smallest;
                        self.total_capacity = smallest.capacity();
                        return true;
                    };
                    if (self.backing.rawResize(smallest.allocatedSlice(), chunk_alignment, target_size, ra)) {
                        smallest.size = target_size;
                        self.current = smallest;
                        self.total_capacity = smallest.capacity();
                        return true;
                    }
                    self.backing.rawFree(smallest.allocatedSlice(), chunk_alignment, ra);
                    self.current = null;
                    self.total_capacity = 0;
                    return false;
                },
            }
        }

        pub fn clearRetainingCapacityLimit(self: *Self, limit: usize) bool {
            return self.reset(.{ .retain_with_limit = limit });
        }

        pub fn queryCapacity(self: *const Self) usize {
            return self.total_capacity;
        }

        pub fn queryUsedCapacity(self: *const Self) usize {
            var used: usize = 0;
            var cursor = self.current;
            while (cursor) |chunk| : (cursor = chunk.previous) {
                used = std.math.add(usize, used, chunk.end_index) catch return std.math.maxInt(usize);
            }
            return used;
        }

        pub fn queryCurrentChunkAvailable(self: *const Self) usize {
            const current = self.current orelse return 0;
            return current.remaining();
        }

        pub fn iterAllocatedChunks(self: *const Self) ChunkIterator {
            return .{ .current = self.current };
        }

        inline fn allocWithReturnAddress(
            self: *Self,
            len: usize,
            alignment: Alignment,
            return_address: usize,
        ) ?[*]u8 {
            const effective = Alignment.fromByteUnits(@max(alignment.toByteUnits(), min_alignment));
            if (len == 0) return @ptrFromInt(effective.toByteUnits());
            if (self.current) |chunk| {
                const buf = chunk.buffer();
                if (alignedIndex(buf.ptr, chunk.end_index, effective)) |index| {
                    if (std.math.add(usize, index, len)) |end| {
                        if (end <= buf.len) {
                            chunk.end_index = end;
                            return buf[index..end].ptr;
                        }
                    } else |_| {}
                }
            }
            return self.allocSlow(len, effective, return_address);
        }

        noinline fn allocSlow(
            self: *Self,
            len: usize,
            alignment: Alignment,
            return_address: usize,
        ) ?[*]u8 {
            const align_bytes = alignment.toByteUnits();
            const slack = if (align_bytes <= chunk_alignment_bytes) 0 else align_bytes - chunk_alignment_bytes;
            const payload = std.math.add(usize, len, slack) catch return null;
            const min_size = std.math.add(usize, header_bytes, payload) catch return null;
            const grown_size = if (self.current) |prev|
                std.math.mul(usize, prev.size, 2) catch std.math.maxInt(usize)
            else
                initial_chunk_bytes;
            var alloc_size = @max(min_size, grown_size);
            var raw = self.backing.rawAlloc(alloc_size, chunk_alignment, return_address);
            if (raw == null and alloc_size > min_size) {
                alloc_size = min_size;
                raw = self.backing.rawAlloc(alloc_size, chunk_alignment, return_address);
            }
            const ptr = raw orelse return null;
            const chunk: *Chunk = @ptrCast(@alignCast(ptr));
            chunk.* = .{
                .size = alloc_size,
                .end_index = 0,
                .previous = self.current,
            };
            const buf = chunk.buffer();
            const index = alignedIndex(buf.ptr, 0, alignment) orelse {
                self.backing.rawFree(chunk.allocatedSlice(), chunk_alignment, return_address);
                return null;
            };
            const end = std.math.add(usize, index, len) catch {
                self.backing.rawFree(chunk.allocatedSlice(), chunk_alignment, return_address);
                return null;
            };
            std.debug.assert(end <= buf.len);
            chunk.end_index = end;
            self.current = chunk;
            self.total_capacity = std.math.add(
                usize,
                self.total_capacity,
                chunk.capacity(),
            ) catch std.math.maxInt(usize);
            return buf[index..end].ptr;
        }

        fn freeAll(self: *Self, return_address: usize) void {
            var cursor = self.current;
            while (cursor) |chunk| {
                cursor = chunk.previous;
                self.backing.rawFree(chunk.allocatedSlice(), chunk_alignment, return_address);
            }
            self.current = null;
            self.total_capacity = 0;
        }

        fn freeExcept(self: *Self, keep: *Chunk, return_address: usize) void {
            var cursor = self.current;
            while (cursor) |chunk| {
                cursor = chunk.previous;
                if (chunk != keep) {
                    self.backing.rawFree(chunk.allocatedSlice(), chunk_alignment, return_address);
                }
            }
        }

        fn rawAlloc(
            context: *anyopaque,
            len: usize,
            alignment: Alignment,
            return_address: usize,
        ) ?[*]u8 {
            const self: *Self = @ptrCast(@alignCast(context));
            return self.allocWithReturnAddress(len, alignment, return_address);
        }

        fn rawResize(
            context: *anyopaque,
            memory: []u8,
            alignment: Alignment,
            new_len: usize,
            return_address: usize,
        ) bool {
            const self: *Self = @ptrCast(@alignCast(context));
            _ = alignment;
            _ = return_address;
            if (memory.len == 0) return new_len == 0;
            const chunk = self.current orelse return new_len <= memory.len;
            const buf = chunk.buffer();
            if (buf.ptr + chunk.end_index != memory.ptr + memory.len) {
                return new_len <= memory.len;
            }
            if (new_len <= memory.len) {
                chunk.end_index -= memory.len - new_len;
                return true;
            }
            const extra = new_len - memory.len;
            if (extra > buf.len - chunk.end_index) return false;
            chunk.end_index += extra;
            return true;
        }

        fn rawRemap(
            context: *anyopaque,
            memory: []u8,
            alignment: Alignment,
            new_len: usize,
            return_address: usize,
        ) ?[*]u8 {
            return if (rawResize(context, memory, alignment, new_len, return_address)) memory.ptr else null;
        }

        fn rawFree(
            context: *anyopaque,
            memory: []u8,
            alignment: Alignment,
            return_address: usize,
        ) void {
            const self: *Self = @ptrCast(@alignCast(context));
            _ = alignment;
            _ = return_address;
            if (memory.len == 0) return;
            const chunk = self.current orelse return;
            const buf = chunk.buffer();
            if (buf.ptr + chunk.end_index != memory.ptr + memory.len) return;
            chunk.end_index -= memory.len;
        }

        const vtable: Allocator.VTable = .{
            .alloc = rawAlloc,
            .resize = rawResize,
            .remap = rawRemap,
            .free = rawFree,
        };
    };
}

fn ObservedBump(comptime min_alignment: usize) type {
    return struct {
        inner: Inner,
        producer_id: u64,
        generation: u64 = 0,

        const Self = @This();
        const Inner = UnobservedBump(min_alignment);

        pub const ResetMode = Inner.ResetMode;
        pub const ChunkIterator = Inner.ChunkIterator;

        pub fn init(backing: Allocator) Self {
            return .{
                .inner = Inner.init(backing),
                .producer_id = observe.producerId(),
            };
        }

        pub fn deinit(self: *Self) void {
            var span = observe.beginLifecycle(
                self.identity(),
                .end,
                .deinit,
                @returnAddress(),
            );
            self.inner.deinit();
            span.finish(.{ .succeeded = true });
        }

        pub fn allocator(self: *Self) Allocator {
            return .{ .ptr = self, .vtable = &vtable };
        }

        pub fn allocBytes(
            self: *Self,
            len: usize,
            alignment: Alignment,
        ) Allocator.Error![*]u8 {
            const effective = Alignment.fromByteUnits(@max(alignment.toByteUnits(), min_alignment));
            var span = observe.beginOwned(
                self.identity(),
                .alloc,
                0,
                0,
                len,
                effective.toByteUnits(),
                @returnAddress(),
            );
            const result = self.inner.allocWithReturnAddress(len, effective, @returnAddress());
            span.finish(.{
                .address = if (result) |ptr| @intFromPtr(ptr) else 0,
                .succeeded = result != null,
            });
            return result orelse error.OutOfMemory;
        }

        pub fn reset(self: *Self, mode: ResetMode) bool {
            var span = observe.beginLifecycle(
                self.identity(),
                .invalidate,
                .reset,
                @returnAddress(),
            );
            const succeeded = self.inner.reset(mode);
            span.finish(.{ .succeeded = succeeded });
            self.generation = nextGeneration(self.generation);
            return succeeded;
        }

        pub fn clearRetainingCapacityLimit(self: *Self, limit: usize) bool {
            return self.reset(.{ .retain_with_limit = limit });
        }

        pub fn queryCapacity(self: *const Self) usize {
            return self.inner.queryCapacity();
        }

        pub fn queryUsedCapacity(self: *const Self) usize {
            return self.inner.queryUsedCapacity();
        }

        pub fn queryCurrentChunkAvailable(self: *const Self) usize {
            return self.inner.queryCurrentChunkAvailable();
        }

        pub fn iterAllocatedChunks(self: *const Self) ChunkIterator {
            return self.inner.iterAllocatedChunks();
        }

        fn rawAlloc(
            context: *anyopaque,
            len: usize,
            alignment: Alignment,
            return_address: usize,
        ) ?[*]u8 {
            const self: *Self = @ptrCast(@alignCast(context));
            const effective = Alignment.fromByteUnits(@max(alignment.toByteUnits(), min_alignment));
            var span = observe.beginOwned(
                self.identity(),
                .alloc,
                0,
                0,
                len,
                effective.toByteUnits(),
                return_address,
            );
            const result = self.inner.allocWithReturnAddress(len, effective, return_address);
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
            var span = observe.beginOwned(
                self.identity(),
                .resize,
                @intFromPtr(memory.ptr),
                memory.len,
                new_len,
                alignment.toByteUnits(),
                return_address,
            );
            const succeeded = self.inner.allocator().rawResize(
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
            var span = observe.beginOwned(
                self.identity(),
                .remap,
                @intFromPtr(memory.ptr),
                memory.len,
                new_len,
                alignment.toByteUnits(),
                return_address,
            );
            const result = self.inner.allocator().rawRemap(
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
            var span = observe.beginOwned(
                self.identity(),
                .free,
                @intFromPtr(memory.ptr),
                memory.len,
                0,
                alignment.toByteUnits(),
                return_address,
            );
            self.inner.allocator().rawFree(
                memory,
                alignment,
                return_address,
            );
            span.finish(.{
                .address = @intFromPtr(memory.ptr),
                .succeeded = true,
            });
        }

        const vtable: Allocator.VTable = .{
            .alloc = rawAlloc,
            .resize = rawResize,
            .remap = rawRemap,
            .free = rawFree,
        };

        fn identity(self: *const Self) observe.Identity {
            return observe.Identity.movable(
                self.producer_id,
                .arena,
                self.generation,
            );
        }
    };
}

fn alignedIndex(buffer: [*]u8, end_index: usize, alignment: Alignment) ?usize {
    const base = @intFromPtr(buffer);
    const address = std.math.add(usize, base, end_index) catch return null;
    const aligned = alignment.forward(address);
    if (aligned < address) return null;
    return aligned - base;
}

fn nextGeneration(generation: u64) u64 {
    return std.math.add(u64, generation, 1) catch
        @panic("allocator observation generation exhausted");
}
