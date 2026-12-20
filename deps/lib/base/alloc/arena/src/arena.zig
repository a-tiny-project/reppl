const std = @import("std");
const observe = @import("alloc_observe");

const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

pub const Arena = if (observe.enabled)
    ObservedArena
else
    std.heap.ArenaAllocator;

const ObservedArena = struct {
    inner: std.heap.ArenaAllocator,
    producer_id: u64,
    generation: u64 = 0,

    const Self = @This();

    pub const ResetMode = std.heap.ArenaAllocator.ResetMode;

    pub fn init(backing: Allocator) Self {
        return .{
            .inner = std.heap.ArenaAllocator.init(backing),
            .producer_id = observe.producerId(),
        };
    }

    pub fn allocator(self: *Self) Allocator {
        return .{
            .ptr = self,
            .vtable = &vtable,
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

    pub fn queryCapacity(self: Self) usize {
        return self.inner.queryCapacity();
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

    fn rawAlloc(
        context: *anyopaque,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        var span = observe.beginOwned(
            self.identity(),
            .alloc,
            0,
            0,
            len,
            alignment.toByteUnits(),
            return_address,
        );
        const result = self.inner.allocator().rawAlloc(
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

fn nextGeneration(generation: u64) u64 {
    return std.math.add(u64, generation, 1) catch
        @panic("allocator observation generation exhausted");
}
