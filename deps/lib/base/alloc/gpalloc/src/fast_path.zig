const tls = @import("gpalloc_thread_cache_slot");
const local = @import("cache/local.zig");
const GpAllocator = @import("allocator.zig").GpAllocator;

const ThreadCache = local.ThreadCache;

pub const owner_offset = @offsetOf(ThreadCache, "owner");
pub const tops_offset = @offsetOf(ThreadCache, "tops");
pub const top_size = @sizeOf(@FieldType(ThreadCache, "tops")) / @typeInfo(@FieldType(ThreadCache, "tops")).array.len;
pub const slot_size = @sizeOf(?[*]u8);

pub inline fn threadCacheSlot() *?*anyopaque {
    return tls.address();
}

pub fn owner(allocator: *GpAllocator) *anyopaque {
    return @ptrCast(allocator);
}
