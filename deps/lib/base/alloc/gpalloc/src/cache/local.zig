const std = @import("std");
const tls = @import("gpalloc_thread_cache_slot");
const sys = @import("sys");
const size_class = @import("../root.zig").class;
const thread = @import("thread.zig");

const sys_thread = sys.thread;
const Slot = ?[*]u8;

const Layout = struct {
    first: [size_class.count]u32,
    total: u32,
};

const layout = buildLayout();

fn buildLayout() Layout {
    var result: Layout = .{ .first = undefined, .total = 0 };
    for (&result.first, 0..) |*first, class_index| {
        first.* = result.total + 1;
        result.total = first.* + thread.classLimit(class_index);
    }
    return result;
}

pub const ThreadCache = struct {
    owner: ?*anyopaque,
    storage_owner: ?*anyopaque,
    next_retained: ?*ThreadCache,
    tops: [size_class.count][*]Slot,
    ends: [size_class.count][*]Slot,
    slots: [layout.total]Slot,

    pub fn init(cache: *ThreadCache) void {
        cache.owner = null;
        cache.storage_owner = null;
        cache.next_retained = null;
        for (0..size_class.count) |class_index| {
            const first = layout.first[class_index];
            cache.slots[first - 1] = null;
            cache.tops[class_index] = cache.slots[first..].ptr;
            cache.ends[class_index] = cache.fullEnd(class_index);
        }
    }

    fn fullEnd(cache: *ThreadCache, class_index: usize) [*]Slot {
        const base = cache.slots[layout.first[class_index]..].ptr;
        return base + thread.classLimit(class_index);
    }

    pub fn refillRemaining(cache: *ThreadCache, class_index: usize) usize {
        return cache.fullEnd(class_index) - cache.ends[class_index];
    }

    pub fn setRefillRemaining(cache: *ThreadCache, class_index: usize, count: usize) void {
        std.debug.assert(count <= thread.refillCount(class_index));
        std.debug.assert(count + localThreadCacheBinCount(cache, class_index) <= thread.classLimit(class_index));
        cache.ends[class_index] = cache.fullEnd(class_index) - count;
    }

    pub fn cachedSlots(cache: *ThreadCache, class_index: usize) []Slot {
        const base = cache.slots[layout.first[class_index]..].ptr;
        return base[0..localThreadCacheBinCount(cache, class_index)];
    }

    pub fn truncate(cache: *ThreadCache, class_index: usize, count: usize) void {
        std.debug.assert(count <= localThreadCacheBinCount(cache, class_index));
        cache.tops[class_index] = cache.slots[layout.first[class_index]..].ptr + count;
    }

    pub fn refillSlots(cache: *ThreadCache, class_index: usize) []Slot {
        std.debug.assert(localThreadCacheBinCount(cache, class_index) == 0);
        const left = cache.refillRemaining(class_index);
        const limit = if (left != 0) left else thread.refillCount(class_index);
        return cache.tops[class_index][0..limit];
    }

    pub fn finishRefill(cache: *ThreadCache, class_index: usize, count: usize) [*]u8 {
        std.debug.assert(count > 0 and count <= thread.refillCount(class_index));
        cache.tops[class_index] += count - 1;
        return cache.tops[class_index][0].?;
    }

    pub fn reset(cache: *ThreadCache, owner: *anyopaque) void {
        cache.init();
        cache.owner = owner;
        cache.storage_owner = owner;
    }
};

pub inline fn loadThreadCache() ?*ThreadCache {
    return @ptrCast(@alignCast(tls.load()));
}

pub inline fn storeThreadCache(cache: ?*ThreadCache) void {
    tls.store(cache);
}

pub inline fn localThreadCacheBinCount(cache: *const ThreadCache, class_index: usize) usize {
    const base = @intFromPtr(&cache.slots[layout.first[class_index]]);
    return (@intFromPtr(cache.tops[class_index]) - base) / @sizeOf(Slot);
}

pub inline fn popLocalThreadCacheBin(cache: *ThreadCache, class_index: usize) ?[*]u8 {
    const top = cache.tops[class_index] - 1;
    const ptr = top[0] orelse return null;
    cache.tops[class_index] = top;
    return ptr;
}

pub inline fn pushLocalThreadCacheBin(cache: *ThreadCache, class_index: usize, ptr: [*]u8) bool {
    const top = cache.tops[class_index];
    if (top == cache.ends[class_index]) return false;
    top[0] = ptr;
    cache.tops[class_index] = top + 1;
    return true;
}

pub fn cpuCountThreadCacheActiveLimit() usize {
    return sys_thread.cpuCount();
}

pub fn defaultThreadCacheActiveLimit() usize {
    return cpuCountThreadCacheActiveLimit();
}
