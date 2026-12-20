const std = @import("std");
const Alignment = std.mem.Alignment;

pub const env_var = "TINY_TEST_RECYCLER";
pub const default_block_bytes_min: usize = 1024 * 1024;
pub const default_cached_bytes_max: usize = 128 * 1024 * 1024;
pub const blocks_max: usize = 128;

pub const Limits = struct {
    block_bytes_min: usize = default_block_bytes_min,
    cached_bytes_max: usize = default_cached_bytes_max,
};

pub const Counters = struct {
    reused: u64 = 0,
    fresh: u64 = 0,
    evicted: u64 = 0,
    cached_bytes_peak: usize = 0,
};

pub fn enabledFromValue(value: ?[]const u8) bool {
    const text = value orelse return true;
    return text.len == 0 or !(std.mem.eql(u8, text, "0") or
        std.mem.eql(u8, text, "false") or
        std.mem.eql(u8, text, "off") or
        std.mem.eql(u8, text, "never") or
        std.mem.eql(u8, text, "none"));
}

pub fn enabled(environ: std.process.Environ) bool {
    return enabledFromValue(std.process.Environ.getPosix(environ, env_var));
}

const Block = struct {
    memory: []u8,
    alignment: Alignment,
};

pub fn Recycler(comptime Host: type) type {
    return struct {
        backing: std.mem.Allocator,
        large_backing: std.mem.Allocator,
        limits: Limits = .{},
        mutex: Host.Mutex = .{},
        blocks: [blocks_max]Block = undefined,
        count: usize = 0,
        cached_bytes: usize = 0,
        counters: Counters = .{},

        const Self = @This();

        const vtable: std.mem.Allocator.VTable = .{
            .alloc = alloc,
            .resize = resize,
            .remap = remap,
            .free = free,
        };

        pub fn allocator(self: *Self) std.mem.Allocator {
            return .{ .ptr = self, .vtable = &vtable };
        }

        pub fn drain(self: *Self) void {
            self.mutex.lock();
            defer self.mutex.unlock();
            for (self.blocks[0..self.count]) |block| {
                self.large_backing.rawFree(block.memory, block.alignment, @returnAddress());
            }
            self.count = 0;
            self.cached_bytes = 0;
        }

        pub fn snapshotCounters(self: *Self) Counters {
            self.mutex.lock();
            defer self.mutex.unlock();
            return self.counters;
        }

        fn checkedSpan(len: usize, page_size: usize) ?usize {
            std.debug.assert(std.math.isPowerOfTwo(page_size));
            const mask = page_size - 1;
            const bumped = std.math.add(usize, len, mask) catch return null;
            return bumped & ~mask;
        }

        fn pages(memory: []u8, bytes: usize) []align(std.heap.page_size_min) u8 {
            const aligned: [*]align(std.heap.page_size_min) u8 = @alignCast(memory.ptr);
            return aligned[0..bytes];
        }

        fn removeAt(self: *Self, index: usize) Block {
            const block = self.blocks[index];
            self.count -= 1;
            var shift = index;
            while (shift < self.count) : (shift += 1) {
                self.blocks[shift] = self.blocks[shift + 1];
            }
            return block;
        }

        fn take(
            self: *Self,
            len: usize,
            alignment: Alignment,
            bytes: usize,
            return_address: usize,
        ) ?[*]u8 {
            self.mutex.lock();
            defer self.mutex.unlock();
            var index = self.count;
            while (index > 0) {
                index -= 1;
                const candidate = self.blocks[index];
                if (candidate.memory.len != len or candidate.alignment != alignment) continue;
                const block = self.removeAt(index);
                self.cached_bytes -= bytes;
                if (Host.allow(pages(block.memory, bytes))) {
                    self.counters.reused += 1;
                    return block.memory.ptr;
                }
                self.large_backing.rawFree(block.memory, block.alignment, return_address);
            }
            return null;
        }

        fn alloc(
            context: *anyopaque,
            len: usize,
            alignment: Alignment,
            return_address: usize,
        ) ?[*]u8 {
            const self: *Self = @ptrCast(@alignCast(context));
            if (len < self.limits.block_bytes_min) {
                return self.backing.rawAlloc(len, alignment, return_address);
            }
            const page_size = Host.pageSize();
            const bytes = checkedSpan(len, page_size) orelse return null;
            if (bytes <= self.limits.cached_bytes_max) {
                if (self.take(len, alignment, bytes, return_address)) |ptr| return ptr;
            }
            const ptr = self.large_backing.rawAlloc(len, alignment, return_address) orelse return null;
            self.mutex.lock();
            self.counters.fresh += 1;
            self.mutex.unlock();
            return ptr;
        }

        fn resize(
            context: *anyopaque,
            memory: []u8,
            alignment: Alignment,
            new_len: usize,
            return_address: usize,
        ) bool {
            const self: *Self = @ptrCast(@alignCast(context));
            const old_large = memory.len >= self.limits.block_bytes_min;
            const new_large = new_len >= self.limits.block_bytes_min;
            if (old_large != new_large) return false;
            if (old_large) {
                if (checkedSpan(new_len, Host.pageSize()) == null) return false;
                return self.large_backing.rawResize(memory, alignment, new_len, return_address);
            }
            return self.backing.rawResize(memory, alignment, new_len, return_address);
        }

        fn remap(
            context: *anyopaque,
            memory: []u8,
            alignment: Alignment,
            new_len: usize,
            return_address: usize,
        ) ?[*]u8 {
            const self: *Self = @ptrCast(@alignCast(context));
            const old_large = memory.len >= self.limits.block_bytes_min;
            const new_large = new_len >= self.limits.block_bytes_min;
            if (old_large != new_large) return null;
            if (old_large) {
                if (checkedSpan(new_len, Host.pageSize()) == null) return null;
                return self.large_backing.rawRemap(memory, alignment, new_len, return_address);
            }
            return self.backing.rawRemap(memory, alignment, new_len, return_address);
        }

        fn free(
            context: *anyopaque,
            memory: []u8,
            alignment: Alignment,
            return_address: usize,
        ) void {
            const self: *Self = @ptrCast(@alignCast(context));
            if (memory.len < self.limits.block_bytes_min) {
                return self.backing.rawFree(memory, alignment, return_address);
            }
            const page_size = Host.pageSize();
            const bytes = checkedSpan(memory.len, page_size) orelse
                return self.large_backing.rawFree(memory, alignment, return_address);
            const cacheable = memory.len > 0 and
                bytes > 0 and
                bytes <= self.limits.cached_bytes_max and
                std.mem.isAligned(@intFromPtr(memory.ptr), page_size);
            if (!cacheable or !Host.deny(pages(memory, bytes))) {
                return self.large_backing.rawFree(memory, alignment, return_address);
            }
            self.mutex.lock();
            defer self.mutex.unlock();
            while (self.count == blocks_max or self.cached_bytes + bytes > self.limits.cached_bytes_max) {
                std.debug.assert(self.count > 0);
                const oldest = self.removeAt(0);
                const oldest_bytes = checkedSpan(oldest.memory.len, page_size).?;
                self.cached_bytes -= oldest_bytes;
                self.counters.evicted += 1;
                self.large_backing.rawFree(oldest.memory, oldest.alignment, return_address);
            }
            self.blocks[self.count] = .{ .memory = memory, .alignment = alignment };
            self.count += 1;
            self.cached_bytes += bytes;
            self.counters.cached_bytes_peak = @max(self.counters.cached_bytes_peak, self.cached_bytes);
        }
    };
}

const TestHost = struct {
    var denied: [blocks_max * 2]usize = undefined;
    var denied_count: usize = 0;
    var refuse_deny = false;
    var refuse_allow = false;

    const Mutex = struct {
        held: bool = false,

        fn lock(self: *Mutex) void {
            std.debug.assert(!self.held);
            self.held = true;
        }

        fn unlock(self: *Mutex) void {
            std.debug.assert(self.held);
            self.held = false;
        }
    };

    fn pageSize() usize {
        return std.heap.pageSize();
    }

    fn reset() void {
        denied_count = 0;
        refuse_deny = false;
        refuse_allow = false;
    }

    fn isDenied(address: usize) bool {
        return std.mem.indexOfScalar(usize, denied[0..denied_count], address) != null;
    }

    fn forgetDenied(address: usize) void {
        const index = std.mem.indexOfScalar(usize, denied[0..denied_count], address) orelse return;
        denied_count -= 1;
        denied[index] = denied[denied_count];
    }

    fn deny(memory: []align(std.heap.page_size_min) u8) bool {
        if (refuse_deny) return false;
        std.debug.assert(!isDenied(@intFromPtr(memory.ptr)));
        std.debug.assert(denied_count < denied.len);
        denied[denied_count] = @intFromPtr(memory.ptr);
        denied_count += 1;
        return true;
    }

    fn allow(memory: []align(std.heap.page_size_min) u8) bool {
        const index = std.mem.indexOfScalar(usize, denied[0..denied_count], @intFromPtr(memory.ptr)).?;
        if (refuse_allow) return false;
        denied_count -= 1;
        denied[index] = denied[denied_count];
        return true;
    }
};

const CountingBacking = struct {
    child: std.mem.Allocator,
    force_page_align: bool = false,
    alloc_count: u64 = 0,
    free_count: u64 = 0,
    resize_count: u64 = 0,
    remap_count: u64 = 0,
    freed_while_denied: u64 = 0,

    fn allocator(self: *CountingBacking) std.mem.Allocator {
        return .{ .ptr = self, .vtable = &.{
            .alloc = alloc,
            .resize = resize,
            .remap = remap,
            .free = free,
        } };
    }

    fn effectiveAlign(self: *const CountingBacking, alignment: Alignment) Alignment {
        if (!self.force_page_align) return alignment;
        const page_align: Alignment = .fromByteUnits(std.heap.pageSize());
        return alignment.max(page_align);
    }

    fn alloc(context: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        const self: *CountingBacking = @ptrCast(@alignCast(context));
        self.alloc_count += 1;
        return self.child.rawAlloc(len, self.effectiveAlign(alignment), ra);
    }

    fn resize(context: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) bool {
        const self: *CountingBacking = @ptrCast(@alignCast(context));
        self.resize_count += 1;
        return self.child.rawResize(memory, self.effectiveAlign(alignment), new_len, ra);
    }

    fn remap(context: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) ?[*]u8 {
        const self: *CountingBacking = @ptrCast(@alignCast(context));
        self.remap_count += 1;
        return self.child.rawRemap(memory, self.effectiveAlign(alignment), new_len, ra);
    }

    fn free(context: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        const self: *CountingBacking = @ptrCast(@alignCast(context));
        self.free_count += 1;
        if (TestHost.isDenied(@intFromPtr(memory.ptr))) {
            self.freed_while_denied += 1;
            TestHost.forgetDenied(@intFromPtr(memory.ptr));
        }
        self.child.rawFree(memory, self.effectiveAlign(alignment), ra);
    }
};

const VirtualBacking = struct {
    next_address: usize = 0x1000_0000_0000,
    alloc_count: u64 = 0,
    free_count: u64 = 0,
    last_freed: usize = 0,

    fn allocator(self: *VirtualBacking) std.mem.Allocator {
        return .{ .ptr = self, .vtable = &.{
            .alloc = alloc,
            .resize = resize,
            .remap = remap,
            .free = free,
        } };
    }

    fn alloc(context: *anyopaque, len: usize, alignment: Alignment, _: usize) ?[*]u8 {
        const self: *VirtualBacking = @ptrCast(@alignCast(context));
        const page_size = std.heap.pageSize();
        const stride = @max(alignment.toByteUnits(), page_size);
        const aligned = std.mem.alignForward(usize, self.next_address, stride);
        const span = std.mem.alignForward(usize, len, page_size);
        self.next_address = aligned + span + page_size;
        self.alloc_count += 1;
        return @ptrFromInt(aligned);
    }

    fn resize(_: *anyopaque, _: []u8, _: Alignment, _: usize, _: usize) bool {
        return false;
    }

    fn remap(_: *anyopaque, _: []u8, _: Alignment, _: usize, _: usize) ?[*]u8 {
        return null;
    }

    fn free(context: *anyopaque, memory: []u8, _: Alignment, _: usize) void {
        const self: *VirtualBacking = @ptrCast(@alignCast(context));
        self.free_count += 1;
        self.last_freed = @intFromPtr(memory.ptr);
        TestHost.forgetDenied(@intFromPtr(memory.ptr));
    }
};

const TestRecycler = Recycler(TestHost);
const one_mib: usize = 1024 * 1024;
const page_alignment: Alignment = .fromByteUnits(std.heap.page_size_min);

fn rawAllocSlice(alloc: std.mem.Allocator, len: usize, alignment: Alignment) ![]u8 {
    const ptr = alloc.rawAlloc(len, alignment, @returnAddress()) orelse return error.OutOfMemory;
    return ptr[0..len];
}

const ThreadedHost = struct {
    const Mutex = struct {
        inner: std.atomic.Mutex = .unlocked,

        fn lock(self: *Mutex) void {
            while (!self.inner.tryLock()) std.atomic.spinLoopHint();
        }

        fn unlock(self: *Mutex) void {
            self.inner.unlock();
        }
    };

    fn pageSize() usize {
        return std.heap.pageSize();
    }

    fn deny(_: []align(std.heap.page_size_min) u8) bool {
        return true;
    }

    fn allow(_: []align(std.heap.page_size_min) u8) bool {
        return true;
    }
};
