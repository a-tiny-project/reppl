const std = @import("std");
const pointer_cache = @import("../../cache/root.zig");
const large_cache = @import("../cache.zig");
const class_policy = @import("class.zig");
const model = @import("../root.zig").model;

const Allocator = std.mem.Allocator;
const Bin = pointer_cache.PointerBin(model.bin_capacity);
const Class = model.Class;
const Entry = model.Entry;

pub const Cache = struct {
    bins: [model.medium_class_count]Bin = @as([model.medium_class_count]Bin, @splat(.{})),
    cached_bytes: usize = 0,
    eviction_cursor: usize = 0,

    pub fn pop(self: *Cache, class: Class) ?[*]u8 {
        const ptr = self.bins[class.index].pop() orelse return null;
        self.cached_bytes -= class.size;
        return ptr;
    }

    pub fn popAtLeast(self: *Cache, class: Class) ?Entry {
        var index = class.index;
        while (index < self.bins.len) : (index += 1) {
            const cached_class = class_policy.classForIndex(index);
            const ptr = self.pop(cached_class) orelse continue;
            large_cache.discardUnusedTail(ptr, class.size, cached_class.size);
            return .{ .class = cached_class, .ptr = ptr };
        }
        return null;
    }

    pub fn push(
        self: *Cache,
        class: Class,
        ptr: [*]u8,
        byte_limit: usize,
        allocator: Allocator,
        ret_addr: usize,
    ) bool {
        if (class.size > byte_limit) return false;
        if (self.bins[class.index].count >= model.bin_capacity) return false;
        while (self.cached_bytes + class.size > byte_limit) {
            if (!self.evictOne(allocator, ret_addr)) return false;
        }
        if (!self.bins[class.index].push(ptr, model.bin_capacity)) return false;
        self.cached_bytes += class.size;
        return true;
    }

    pub fn cachedBlockCount(self: *const Cache) usize {
        var total: usize = 0;
        for (&self.bins) |*bin| total += bin.count;
        return total;
    }

    pub fn trimTo(
        self: *Cache,
        target_bytes: usize,
        allocator: Allocator,
        ret_addr: usize,
    ) model.TrimResult {
        if (self.cached_bytes <= target_bytes) return .{};
        var result: model.TrimResult = .{};
        var index: usize = self.bins.len;
        while (index > 0 and self.cached_bytes > target_bytes) {
            index -= 1;
            const class_size = class_policy.sizeForIndex(index);
            const backing_size = class_policy.backingSizeForClassSize(class_size);
            while (self.cached_bytes > target_bytes) {
                const ptr = self.bins[index].pop() orelse break;
                self.cached_bytes -= class_size;
                allocator.rawFree(ptr[0..backing_size], model.alignment, ret_addr);
                result.bytes += class_size;
                result.blocks += 1;
            }
        }
        if (self.cached_bytes == 0) self.eviction_cursor = 0;
        return result;
    }

    pub fn destroyAll(self: *Cache, allocator: Allocator, ret_addr: usize) void {
        _ = self.trimTo(0, allocator, ret_addr);
        self.eviction_cursor = 0;
    }

    fn evictOne(self: *Cache, allocator: Allocator, ret_addr: usize) bool {
        var offset: usize = 0;
        while (offset < self.bins.len) : (offset += 1) {
            const index = (self.eviction_cursor + offset) % self.bins.len;
            const class_size = class_policy.sizeForIndex(index);
            const ptr = self.bins[index].pop() orelse continue;
            self.cached_bytes -= class_size;
            self.eviction_cursor = (index + 1) % self.bins.len;
            allocator.rawFree(
                ptr[0..class_policy.backingSizeForClassSize(class_size)],
                model.alignment,
                ret_addr,
            );
            return true;
        }
        return false;
    }
};
