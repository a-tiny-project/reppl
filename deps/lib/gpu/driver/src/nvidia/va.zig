const std = @import("std");

pub const page_size_min: u64 = 0x1000;
pub const control_va_limit: u64 = @as(u64, 1) << 40;
pub const data_va_limit: u64 = @as(u64, 1) << 49;
pub const default_control_begin: u64 = 0x10_0000_0000;
pub const default_control_end: u64 = 0x70_0000_0000;
pub const default_data_begin: u64 = 0x100_0000_0000;
pub const default_data_end: u64 = 0x7000_0000_0000;

pub const VaDomain = enum {
    control_40bit,
    data_49bit,
};

pub const VaRange = struct {
    base: u64 = 0,
    size: u64 = 0,

    pub fn end(self: VaRange) u64 {
        return self.base + self.size;
    }
};

pub const VaError = error{
    InvalidRange,
    InvalidSize,
    InvalidAlignment,
    AddressSpaceExhausted,
    AllocationLimitReached,
    OverlappingFree,
    AddressOutOfRange,
};

pub const VaPool = struct {
    begin: u64 = 0,
    end: u64 = 0,
    cursor: u64 = 0,
    allocated_bytes: u64 = 0,
    live_count: usize = 0,
    count: usize = 0,

    pub fn maxLiveAllocations(extent_capacity: usize) usize {
        return if (extent_capacity > 1) extent_capacity - 1 else 0;
    }

    pub fn init(begin: u64, end: u64, extents: []VaRange) VaError!VaPool {
        if (extents.len < 2 or begin == 0 or end <= begin) return error.InvalidRange;
        if ((begin & (page_size_min - 1)) != 0 or (end & (page_size_min - 1)) != 0) return error.InvalidRange;
        extents[0] = .{ .base = begin, .size = end - begin };
        return .{
            .begin = begin,
            .end = end,
            .cursor = begin,
            .allocated_bytes = 0,
            .live_count = 0,
            .count = 1,
        };
    }

    pub fn initControl(begin: u64, end: u64, extents: []VaRange) VaError!VaPool {
        if (end > control_va_limit) return error.InvalidRange;
        return init(begin, end, extents);
    }

    pub fn initData(begin: u64, end: u64, extents: []VaRange) VaError!VaPool {
        if (end > data_va_limit) return error.InvalidRange;
        return init(begin, end, extents);
    }

    pub fn totalBytes(self: VaPool) u64 {
        return self.end - self.begin;
    }

    pub fn availableBytes(self: VaPool) u64 {
        return self.totalBytes() - self.allocated_bytes;
    }

    pub fn liveCount(self: VaPool) usize {
        return self.live_count;
    }

    pub fn contains(self: VaPool, base: u64, size: u64) bool {
        if (size == 0) return false;
        const limit = std.math.add(u64, base, size) catch return false;
        return base >= self.begin and limit <= self.end;
    }

    pub fn alloc(self: *VaPool, extents: []VaRange, size: u64, alignment: u64) VaError!u64 {
        if (size == 0 or (size & (page_size_min - 1)) != 0) return error.InvalidSize;
        if (alignment < page_size_min or !std.math.isPowerOfTwo(alignment)) return error.InvalidAlignment;
        if (self.live_count >= maxLiveAllocations(extents.len)) return error.AllocationLimitReached;
        if (self.count == 0 or size > self.availableBytes()) return error.AddressSpaceExhausted;

        var pass: u2 = 0;
        while (pass < 2) : (pass += 1) {
            const min_addr: u64 = if (pass == 0) self.cursor else self.begin;
            const max_start: u64 = if (pass == 0) self.end else self.cursor;
            for (0..self.count) |i| {
                const ext = extents[i];
                const ext_end = ext.end();
                if (ext_end <= min_addr) continue;
                if (pass == 1 and ext.base >= max_start) break;

                const search_base = @max(ext.base, min_addr);
                const aligned = alignForward(search_base, alignment) orelse continue;
                if (pass == 1 and aligned >= max_start) break;
                const alloc_end = std.math.add(u64, aligned, size) catch continue;
                if (alloc_end > ext_end) continue;

                const has_prefix = aligned > ext.base;
                const has_suffix = alloc_end < ext_end;
                if (has_prefix and has_suffix) {
                    std.debug.assert(self.count < extents.len);
                    var j = self.count;
                    while (j > i + 1) : (j -= 1) {
                        extents[j] = extents[j - 1];
                    }
                    extents[i] = .{ .base = ext.base, .size = aligned - ext.base };
                    extents[i + 1] = .{ .base = alloc_end, .size = ext_end - alloc_end };
                    self.count += 1;
                } else if (has_prefix) {
                    extents[i] = .{ .base = ext.base, .size = aligned - ext.base };
                } else if (has_suffix) {
                    extents[i] = .{ .base = alloc_end, .size = ext_end - alloc_end };
                } else {
                    var j = i;
                    while (j + 1 < self.count) : (j += 1) {
                        extents[j] = extents[j + 1];
                    }
                    self.count -= 1;
                }

                self.cursor = if (alloc_end >= self.end) self.begin else alloc_end;
                self.allocated_bytes += size;
                self.live_count += 1;
                return aligned;
            }
        }

        return error.AddressSpaceExhausted;
    }

    pub fn free(self: *VaPool, extents: []VaRange, base: u64, size: u64) VaError!void {
        if (size == 0 or (size & (page_size_min - 1)) != 0) return error.InvalidSize;
        if ((base & (page_size_min - 1)) != 0) return error.AddressOutOfRange;
        if (!self.contains(base, size)) return error.AddressOutOfRange;
        if (self.live_count == 0 or size > self.allocated_bytes) return error.OverlappingFree;
        const limit = base + size;

        var lo: usize = 0;
        var hi: usize = self.count;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (extents[mid].base < base) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        const idx = lo;

        const merge_left = if (idx > 0) blk: {
            const left_end = extents[idx - 1].end();
            if (left_end > base) return error.OverlappingFree;
            break :blk left_end == base;
        } else false;

        const merge_right = if (idx < self.count) blk: {
            const right_base = extents[idx].base;
            if (limit > right_base) return error.OverlappingFree;
            break :blk limit == right_base;
        } else false;

        if (merge_left and merge_right) {
            extents[idx - 1].size += size + extents[idx].size;
            var j = idx;
            while (j + 1 < self.count) : (j += 1) {
                extents[j] = extents[j + 1];
            }
            self.count -= 1;
        } else if (merge_left) {
            extents[idx - 1].size += size;
        } else if (merge_right) {
            extents[idx].base = base;
            extents[idx].size += size;
        } else {
            std.debug.assert(self.count < extents.len);
            var j = self.count;
            while (j > idx) : (j -= 1) {
                extents[j] = extents[j - 1];
            }
            extents[idx] = .{ .base = base, .size = size };
            self.count += 1;
        }

        self.allocated_bytes -= size;
        self.live_count -= 1;
    }
};

pub fn FixedVaAllocator(comptime capacity: usize) type {
    comptime {
        std.debug.assert(capacity >= 2);
    }
    return struct {
        const Self = @This();

        pub const max_live_allocations: usize = capacity - 1;

        pool: VaPool = .{},
        storage: [capacity]VaRange = @splat(.{}),

        pub fn init(begin: u64, end: u64) VaError!Self {
            var self: Self = .{};
            self.pool = try VaPool.init(begin, end, &self.storage);
            return self;
        }

        pub fn initControl() VaError!Self {
            var self: Self = .{};
            self.pool = try VaPool.initControl(default_control_begin, default_control_end, &self.storage);
            return self;
        }

        pub fn initControlRange(begin: u64, end: u64) VaError!Self {
            var self: Self = .{};
            self.pool = try VaPool.initControl(begin, end, &self.storage);
            return self;
        }

        pub fn initData() VaError!Self {
            var self: Self = .{};
            self.pool = try VaPool.initData(default_data_begin, default_data_end, &self.storage);
            return self;
        }

        pub fn initDataRange(begin: u64, end: u64) VaError!Self {
            var self: Self = .{};
            self.pool = try VaPool.initData(begin, end, &self.storage);
            return self;
        }

        pub fn alloc(self: *Self, size: u64, alignment: u64) VaError!u64 {
            return self.pool.alloc(&self.storage, size, alignment);
        }

        pub fn free(self: *Self, base: u64, size: u64) VaError!void {
            return self.pool.free(&self.storage, base, size);
        }

        pub fn availableBytes(self: *const Self) u64 {
            return self.pool.availableBytes();
        }

        pub fn allocatedBytes(self: *const Self) u64 {
            return self.pool.allocated_bytes;
        }

        pub fn liveCount(self: *const Self) usize {
            return self.pool.liveCount();
        }

        pub fn extentCount(self: *const Self) usize {
            return self.pool.count;
        }

        pub fn contains(self: *const Self, base: u64, size: u64) bool {
            return self.pool.contains(base, size);
        }
    };
}

fn alignForward(value: u64, alignment: u64) ?u64 {
    const mask = alignment - 1;
    const sum = std.math.add(u64, value, mask) catch return null;
    return sum & ~mask;
}
