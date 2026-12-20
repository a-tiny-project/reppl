const std = @import("std");
const sys = @import("sys");
const sys_thread = sys.thread;
const bin_mod = @import("bin.zig");
const cache_policy = @import("cache/root.zig");
const config_mod = @import("config.zig");
const large_cache_policy = @import("large/root.zig");
const lock_mod = @import("lock.zig");
const page_mod = @import("page/root.zig");
const size_class = @import("class.zig");
const stats_mod = @import("stats.zig");

const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;
const assert = std.debug.assert;
const Config = config_mod.Config;
const Stats = stats_mod.Stats;
const page_size = config_mod.page_size;
const magic = page_mod.magic;
const Page = page_mod.Page;
const Bin = bin_mod.Bin;

const ThreadCache = cache_policy.ThreadCache;
const defaultThreadCacheActiveLimit = cache_policy.defaultThreadCacheActiveLimit;
const loadThreadCache = cache_policy.loadThreadCache;
const localThreadCacheBinCount = cache_policy.localThreadCacheBinCount;
const popLocalThreadCacheBin = cache_policy.popLocalThreadCacheBin;
const pushLocalThreadCacheBin = cache_policy.pushLocalThreadCacheBin;
const storeThreadCache = cache_policy.storeThreadCache;

const ThreadCacheReleaseMode = enum {
    unregister,
    destructor,
};

const PageCreateResult = struct {
    page: *Page,
    mapped: bool,
};

pub const Retention = struct {
    large_cache_bytes: usize = 0,
    large_cache_blocks: usize = 0,
    medium_cache_bytes: usize = 0,
    medium_cache_blocks: usize = 0,
    thread_cache_blocks: usize = 0,
    thread_cache_bytes: usize = 0,
    transfer_cache_blocks: usize = 0,
    transfer_cache_bytes: usize = 0,
    bin_empty_pages: usize = 0,
    cached_empty_pages: usize = 0,
    active_thread_caches: usize = 0,
    retained_thread_caches: usize = 0,
    arena_free_pages: usize = 0,
    arena_empty_extents: usize = 0,

    pub fn cachedLargeBytes(self: Retention) usize {
        return self.large_cache_bytes + self.medium_cache_bytes;
    }

    pub fn cachedSmallBytes(self: Retention) usize {
        return self.thread_cache_bytes +
            self.transfer_cache_bytes +
            (self.bin_empty_pages + self.cached_empty_pages + self.arena_free_pages) * page_size;
    }
};

pub const TrimOptions = struct {
    large_cache_target_bytes: usize = 0,
    medium_cache_target_bytes: usize = 0,
    drain_current_thread_cache: bool = true,
    drain_transfer_caches: bool = true,
    retain_empty_pages_per_bin: usize = 0,
    cached_empty_page_target: usize = 0,
    release_retained_thread_caches: bool = false,
};

pub const TrimReport = struct {
    large_cache_bytes_released: usize = 0,
    large_cache_blocks_released: usize = 0,
    medium_cache_bytes_released: usize = 0,
    medium_cache_blocks_released: usize = 0,
    thread_cache_blocks_drained: usize = 0,
    transfer_cache_blocks_drained: usize = 0,
    small_pages_released: usize = 0,
    cached_empty_pages_released: usize = 0,
    retained_thread_caches_released: usize = 0,
    arena_pages_discarded: usize = 0,
    arena_extents_released: usize = 0,

    pub fn totalBytesReleased(self: TrimReport) usize {
        return self.large_cache_bytes_released +
            self.medium_cache_bytes_released +
            (self.small_pages_released + self.cached_empty_pages_released) * page_size;
    }
};

const Lock = lock_mod.Lock;

const ThreadCacheExit = struct {
    var mutex: Lock = .{};
    var initialized: bool = false;
    var available: bool = false;
    var key: sys.thread.ThreadSpecificKey = .{};

    fn ensureKey() ?sys.thread.ThreadSpecificKey {
        if (!sys.thread.threadSpecificDestructorsSupported()) return null;

        lock();
        defer unlock();

        if (!initialized) {
            key = sys.thread.createThreadSpecificKey(threadCacheExitDestructor) catch {
                initialized = true;
                available = false;
                return null;
            };
            initialized = true;
            available = true;
        }
        return if (available) key else null;
    }

    fn currentKey() ?sys.thread.ThreadSpecificKey {
        if (!sys.thread.threadSpecificDestructorsSupported()) return null;

        lock();
        defer unlock();

        return if (initialized and available) key else null;
    }

    fn lock() void {
        mutex.acquire();
    }

    fn unlock() void {
        mutex.release();
    }
};

fn threadCacheExitDestructor(value: *anyopaque) callconv(.c) void {
    const self: *GpAllocator = @ptrCast(@alignCast(value));
    const cache = loadThreadCache() orelse return;
    if (cache.owner != threadCacheOwner(self)) return;
    self.releaseThreadCache(cache, .destructor, @returnAddress());
}

fn threadCacheOwner(self: *GpAllocator) *anyopaque {
    return @ptrCast(self);
}

fn threadCacheAllocator(owner: *anyopaque) *GpAllocator {
    return @ptrCast(@alignCast(owner));
}

fn assertSmallBlockClass(ptr: [*]u8, class_index: usize) void {
    if (comptime !std.debug.runtime_safety) return;
    const page = page_mod.fromBlock(ptr);
    assert(page.magic == magic);
    assert(page.class_index == class_index);
}

pub const GpAllocator = struct {
    backing_allocator: Allocator,
    config: Config,
    backing_mutex: Lock,
    bin_mutexes: [size_class.count]Lock,
    bins: [size_class.count]Bin,
    active_thread_cache_limit: usize,
    active_thread_cache_count: usize,
    retained_thread_caches: ?*ThreadCache,
    retained_thread_cache_count: usize,
    cached_empty_pages: ?*Page,
    cached_empty_page_count: usize,
    page_arena: page_mod.Arena,
    large_cache: large_cache_policy.Cache,
    stats_data: stats_mod.AtomicStats,
    medium_large_cache: ?*large_cache_policy.MediumCache,

    const Self = @This();

    pub fn init(backing_allocator: Allocator, config: Config) Self {
        var result: Self = undefined;
        result.initInPlace(backing_allocator, config);
        return result;
    }

    pub fn initInPlace(self: *Self, backing_allocator: Allocator, config: Config) void {
        var effective_config = config;
        if (effective_config.collect_stats) {
            effective_config.thread_cache = false;
            effective_config.large_cache = false;
        }
        if (effective_config.large_cache_limit_bytes == 0) {
            effective_config.large_cache = false;
        }

        self.backing_allocator = backing_allocator;
        self.config = effective_config;
        self.backing_mutex = .{};
        for (&self.bin_mutexes) |*mutex| mutex.* = .{};
        for (&self.bins) |*bin| bin.clear();
        self.active_thread_cache_limit = effective_config.thread_cache_active_limit;
        self.active_thread_cache_count = 0;
        self.retained_thread_caches = null;
        self.retained_thread_cache_count = 0;
        self.cached_empty_pages = null;
        self.cached_empty_page_count = 0;
        self.page_arena = .{ .release_empty = effective_config.retained_empty_page_policy == .discard_unused };
        for (&self.large_cache.bins) |*bin| bin.count = 0;
        self.large_cache.cached_bytes = 0;
        self.large_cache.eviction_cursor = 0;
        self.stats_data = .{};
        self.medium_large_cache = null;
    }

    pub fn deinit(self: *Self) void {
        self.releaseCurrentThreadCache(@returnAddress());

        self.lockAllBins();
        defer self.unlockAllBins();

        for (&self.bins) |*bin| {
            self.destroyBinPages(bin, @returnAddress());
        }
        self.lockBacking();
        defer self.unlockBacking();
        self.large_cache.destroyAll(self.backing_allocator, @returnAddress());
        self.destroyMediumLargeCache(@returnAddress());
        self.destroyCachedEmptyPages(@returnAddress());
        self.destroyRetainedThreadCaches();
        self.page_arena.deinit();
        self.stats_data.reset();
    }

    pub fn allocator(self: *Self) Allocator {
        return .{
            .ptr = self,
            .vtable = &vtable,
        };
    }

    pub fn fromAllocator(alloc_iface: Allocator) ?*Self {
        if (alloc_iface.vtable != &vtable) return null;
        return @ptrCast(@alignCast(alloc_iface.ptr));
    }

    pub fn rawAlloc(self: *Self, len: usize, alignment: Alignment, ret_addr: usize) ?[*]u8 {
        assert(len > 0);

        if (size_class.indexFor(len, alignment)) |class_index| return self.allocSmallBlock(class_index, len, ret_addr);

        return self.rawAllocLarge(len, alignment, ret_addr);
    }

    pub inline fn allocSmallBlock(self: *Self, class_index: usize, len: usize, ret_addr: usize) ?[*]u8 {
        if (loadThreadCache()) |cache| {
            if (cache.owner == threadCacheOwner(self)) {
                if (popLocalThreadCacheBin(cache, class_index)) |ptr| return ptr;
            }
        }
        return self.rawAllocSmallSlow(class_index, len, ret_addr);
    }

    noinline fn rawAllocSmallSlow(self: *Self, class_index: usize, len: usize, ret_addr: usize) ?[*]u8 {
        if (self.useThreadCache()) {
            return self.allocSmallThreadCached(class_index, ret_addr);
        }
        self.lockBin(class_index);
        defer self.unlockBin(class_index);
        return self.allocSmall(class_index, len, ret_addr);
    }

    noinline fn rawAllocLarge(self: *Self, len: usize, alignment: Alignment, ret_addr: usize) ?[*]u8 {
        const large_class = if (self.useLargeCache()) large_cache_policy.classFor(len, alignment) else null;
        self.lockBacking();
        defer self.unlockBacking();
        const ptr = if (large_class) |class| blk: {
            const entry = self.large_cache.popAtLeast(class) orelse large_cache_policy.Entry{
                .class = class,
                .ptr = self.backing_allocator.rawAlloc(large_cache_policy.backingSize(class), large_cache_policy.alignment, ret_addr) orelse return null,
            };
            break :blk large_cache_policy.initializeHeader(entry.ptr, entry.class);
        } else if (self.useMediumLargeCache(len, alignment)) blk: {
            const class = large_cache_policy.mediumClassFor(len, alignment).?;
            const entry = if (self.medium_large_cache) |cache|
                cache.popAtLeast(class) orelse large_cache_policy.Entry{
                    .class = class,
                    .ptr = self.backing_allocator.rawAlloc(large_cache_policy.mediumBackingSize(class), large_cache_policy.alignment, ret_addr) orelse return null,
                }
            else
                large_cache_policy.Entry{
                    .class = class,
                    .ptr = self.backing_allocator.rawAlloc(large_cache_policy.mediumBackingSize(class), large_cache_policy.alignment, ret_addr) orelse return null,
                };
            break :blk large_cache_policy.initializeMediumHeader(entry.ptr, entry.class);
        } else (self.backing_allocator.rawAlloc(len, alignment, ret_addr) orelse return null);
        self.addStatU64(&self.stats_data.large_allocations, 1);
        self.addStatUsize(&self.stats_data.active_large_bytes, len);
        return ptr;
    }

    pub fn rawResize(self: *Self, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) bool {
        _ = ret_addr;
        assert(memory.len > 0);
        assert(new_len > 0);

        if (size_class.indexFor(memory.len, alignment)) |class_index| {
            assertSmallBlockClass(memory.ptr, class_index);
            const new_class = size_class.indexFor(new_len, alignment) orelse return false;
            if (new_class != class_index) return false;
            if (self.useThreadCache()) {
                return true;
            }
            self.lockBin(class_index);
            defer self.unlockBin(class_index);
            self.resizeSmall(memory.len, new_len);
            return true;
        }

        return self.rawResizeLarge(memory, alignment, new_len);
    }

    noinline fn rawResizeLarge(self: *Self, memory: []u8, alignment: Alignment, new_len: usize) bool {
        const new_class = size_class.indexFor(new_len, alignment);
        if (new_class != null) return false;
        if (self.useLargeCache() and large_cache_policy.classFor(memory.len, alignment) != null) {
            const header = large_cache_policy.headerFromUserPointer(memory.ptr);
            const class = large_cache_policy.classFromHeader(header) orelse unreachable;
            if (large_cache_policy.classFor(new_len, alignment) == null) return false;
            if (new_len <= class.size) {
                self.resizeLarge(memory.len, new_len);
                return true;
            }
            return false;
        }
        if (self.useMediumLargeCache(memory.len, alignment)) {
            const header = large_cache_policy.mediumHeaderFromUserPointer(memory.ptr);
            const class = large_cache_policy.mediumClassFromHeader(header) orelse unreachable;
            if (large_cache_policy.mediumClassFor(new_len, alignment) == null) return false;
            if (new_len <= class.size) {
                self.resizeLarge(memory.len, new_len);
                return true;
            }
            return false;
        }

        if (self.usesCachedLargeRepresentation(new_len, alignment)) return false;
        self.lockBacking();
        defer self.unlockBacking();
        if (!self.backing_allocator.rawResize(memory, alignment, new_len, @returnAddress())) return false;
        self.resizeLarge(memory.len, new_len);
        return true;
    }

    pub fn rawRemap(self: *Self, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
        assert(memory.len > 0);
        assert(new_len > 0);

        if (size_class.indexFor(memory.len, alignment)) |class_index| {
            assertSmallBlockClass(memory.ptr, class_index);
            const new_class = size_class.indexFor(new_len, alignment) orelse return null;
            if (new_class != class_index) return null;
            if (self.useThreadCache()) {
                return memory.ptr;
            }
            self.lockBin(class_index);
            defer self.unlockBin(class_index);
            self.resizeSmall(memory.len, new_len);
            return memory.ptr;
        }

        return self.rawRemapLarge(memory, alignment, new_len, ret_addr);
    }

    noinline fn rawRemapLarge(self: *Self, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
        const new_class = size_class.indexFor(new_len, alignment);
        if (new_class != null) return null;
        if (self.useLargeCache() and large_cache_policy.classFor(memory.len, alignment) != null) {
            const header = large_cache_policy.headerFromUserPointer(memory.ptr);
            const class = large_cache_policy.classFromHeader(header) orelse unreachable;
            if (large_cache_policy.classFor(new_len, alignment) == null) return null;
            if (new_len <= class.size) {
                self.resizeLarge(memory.len, new_len);
                return memory.ptr;
            }
            return null;
        }
        if (self.useMediumLargeCache(memory.len, alignment)) {
            const header = large_cache_policy.mediumHeaderFromUserPointer(memory.ptr);
            const class = large_cache_policy.mediumClassFromHeader(header) orelse unreachable;
            if (large_cache_policy.mediumClassFor(new_len, alignment) == null) return null;
            if (new_len <= class.size) {
                self.resizeLarge(memory.len, new_len);
                return memory.ptr;
            }
            return null;
        }

        if (self.usesCachedLargeRepresentation(new_len, alignment)) return null;
        self.lockBacking();
        defer self.unlockBacking();
        const ptr = self.backing_allocator.rawRemap(memory, alignment, new_len, ret_addr) orelse return null;
        self.resizeLarge(memory.len, new_len);
        return ptr;
    }

    pub fn rawFree(self: *Self, memory: []u8, alignment: Alignment, ret_addr: usize) void {
        assert(memory.len > 0);

        if (size_class.indexFor(memory.len, alignment)) |class_index| {
            assertSmallBlockClass(memory.ptr, class_index);
            return self.freeSmallBlock(class_index, memory, ret_addr);
        }

        self.rawFreeLarge(memory, alignment, ret_addr);
    }

    pub inline fn tryFreeSmallBlockToThreadCache(self: *Self, class_index: usize, ptr: [*]u8) bool {
        const cache = loadThreadCache() orelse return false;
        if (cache.owner != threadCacheOwner(self)) return false;
        return pushLocalThreadCacheBin(cache, class_index, ptr);
    }

    pub inline fn freeSmallBlock(self: *Self, class_index: usize, memory: []u8, ret_addr: usize) void {
        if (loadThreadCache()) |cache| {
            if (cache.owner == threadCacheOwner(self)) {
                if (pushLocalThreadCacheBin(cache, class_index, memory.ptr)) return;
            }
        }
        self.rawFreeSmallSlow(class_index, memory, ret_addr);
    }

    noinline fn rawFreeSmallSlow(self: *Self, class_index: usize, memory: []u8, ret_addr: usize) void {
        if (self.useThreadCache()) {
            self.freeSmallThreadCached(class_index, memory.ptr, ret_addr);
            return;
        }
        self.lockBin(class_index);
        defer self.unlockBin(class_index);
        self.freeSmall(page_mod.fromBlock(memory.ptr), class_index, memory, ret_addr);
    }

    noinline fn rawFreeLarge(self: *Self, memory: []u8, alignment: Alignment, ret_addr: usize) void {
        self.addStatU64(&self.stats_data.large_frees, 1);
        self.subStatUsize(&self.stats_data.active_large_bytes, memory.len);
        const large_class = if (self.useLargeCache()) large_cache_policy.classFor(memory.len, alignment) else null;
        self.lockBacking();
        defer self.unlockBacking();
        if (large_class != null) {
            const header = large_cache_policy.headerFromUserPointer(memory.ptr);
            const class = large_cache_policy.classFromHeader(header) orelse unreachable;
            const base = large_cache_policy.baseFromUserPointer(memory.ptr);
            if (self.large_cache.push(class, base, self.config.large_cache_limit_bytes, self.backing_allocator, ret_addr)) return;
            self.backing_allocator.rawFree(base[0..large_cache_policy.backingSize(class)], large_cache_policy.alignment, ret_addr);
            return;
        }
        if (self.useMediumLargeCache(memory.len, alignment)) {
            const header = large_cache_policy.mediumHeaderFromUserPointer(memory.ptr);
            const class = large_cache_policy.mediumClassFromHeader(header) orelse unreachable;
            const base = large_cache_policy.mediumBaseFromUserPointer(memory.ptr);
            if (self.mediumLargeCacheLocked()) |cache| {
                if (cache.push(class, base, self.mediumLargeCacheLimit(), self.backing_allocator, ret_addr)) return;
            }
            self.backing_allocator.rawFree(base[0..large_cache_policy.mediumBackingSize(class)], large_cache_policy.alignment, ret_addr);
            return;
        }
        self.backing_allocator.rawFree(memory, alignment, ret_addr);
    }

    pub inline fn rawFreeThreadCachedSmallBlock(self: *Self, ptr: [*]u8, ret_addr: usize) void {
        assert(self.useThreadCache());
        const class_index: usize = page_mod.fromBlock(ptr).class_index;
        if (loadThreadCache()) |cache| {
            if (cache.owner == threadCacheOwner(self)) {
                if (pushLocalThreadCacheBin(cache, class_index, ptr)) return;
            }
        }
        self.freeSmallThreadCachedOutOfLine(class_index, ptr, ret_addr);
    }

    noinline fn freeSmallThreadCachedOutOfLine(self: *Self, class_index: usize, ptr: [*]u8, ret_addr: usize) void {
        self.freeSmallThreadCached(class_index, ptr, ret_addr);
    }

    pub fn stats(self: *Self) Stats {
        return self.stats_data.snapshot();
    }

    pub fn publishCachedClass(self: *Self, len: usize, alignment: Alignment) usize {
        if (len == 0) return 0;
        const index = size_class.indexFor(len, alignment) orelse return 0;
        const cache = self.ownedThreadCache() orelse return 0;
        const count = localThreadCacheBinCount(cache, index);
        self.drainLocalThreadCacheBin(cache, index, null, @returnAddress());
        return count;
    }

    pub fn flushThreadCacheForCurrentThread(self: *Self) void {
        self.releaseCurrentThreadCache(@returnAddress());
    }

    pub fn retention(self: *Self) Retention {
        var result: Retention = .{};
        if (loadThreadCache()) |cache| {
            if (cache.owner == threadCacheOwner(self)) {
                for (0..size_class.count) |class_index| {
                    const count = localThreadCacheBinCount(cache, class_index);
                    result.thread_cache_blocks += count;
                    result.thread_cache_bytes += count * size_class.size(class_index);
                }
            }
        }
        for (0..size_class.count) |class_index| {
            self.lockBin(class_index);
            defer self.unlockBin(class_index);
            const bin = &self.bins[class_index];
            const transfer_count: usize = bin.local_transfer.count;
            result.transfer_cache_blocks += transfer_count;
            result.transfer_cache_bytes += transfer_count * size_class.size(class_index);
            result.bin_empty_pages += bin.empty_count;
        }
        self.lockBacking();
        defer self.unlockBacking();
        result.large_cache_bytes = self.large_cache.cached_bytes;
        result.large_cache_blocks = self.large_cache.cachedBlockCount();
        if (self.medium_large_cache) |cache| {
            result.medium_cache_bytes = cache.cached_bytes;
            result.medium_cache_blocks = cache.cachedBlockCount();
        }
        result.cached_empty_pages = self.cached_empty_page_count;
        result.active_thread_caches = self.active_thread_cache_count;
        result.retained_thread_caches = self.retained_thread_cache_count;
        if (self.config.page_provider == .arena) {
            const arena_ret = self.page_arena.retention();
            result.arena_free_pages = arena_ret.free_pages;
            result.arena_empty_extents = arena_ret.empty_extents;
        }
        return result;
    }

    fn ownedThreadCache(self: *Self) ?*ThreadCache {
        const cache = loadThreadCache() orelse return null;
        return if (cache.owner == threadCacheOwner(self)) cache else null;
    }

    pub fn trim(self: *Self, options: TrimOptions) TrimReport {
        const ret_addr = @returnAddress();
        var report: TrimReport = .{};
        const local_cache = if (options.drain_current_thread_cache) self.ownedThreadCache() else null;
        const effective_empty_limit = @min(
            self.config.empty_page_retention_limit,
            options.retain_empty_pages_per_bin,
        );
        const allow_cached_empty = options.cached_empty_page_target > 0;

        for (0..size_class.count) |class_index| {
            self.lockBin(class_index);
            defer self.unlockBin(class_index);
            const bin = &self.bins[class_index];

            if (local_cache) |cache| {
                setRefillRemaining(cache, bin, class_index, 0);
                while (popLocalThreadCacheBin(cache, class_index)) |ptr| {
                    report.thread_cache_blocks_drained += 1;
                    if (self.releaseSmallBlockFromPageWithPolicy(
                        page_mod.fromBlock(ptr),
                        class_index,
                        ptr,
                        effective_empty_limit,
                        allow_cached_empty,
                        ret_addr,
                    )) {
                        report.small_pages_released += 1;
                    }
                }
            }

            if (options.drain_transfer_caches) {
                bin.transfer_high_water = 0;
                while (bin.local_transfer.pop()) |ptr| {
                    report.transfer_cache_blocks_drained += 1;
                    if (self.releaseSmallBlockFromPageWithPolicy(
                        page_mod.fromBlock(ptr),
                        class_index,
                        ptr,
                        effective_empty_limit,
                        allow_cached_empty,
                        ret_addr,
                    )) {
                        report.small_pages_released += 1;
                    }
                }
            }

            if (bin.empty_count > effective_empty_limit) {
                var link: *?*Page = &bin.partial;
                while (bin.empty_count > effective_empty_limit) {
                    const current = link.* orelse break;
                    if (current.live_count != 0) {
                        link = &current.next_partial;
                        continue;
                    }
                    link.* = current.next_partial;
                    current.next_partial = null;
                    bin.removeAll(current);
                    bin.empty_count -= 1;
                    self.subStatUsize(&self.stats_data.retained_empty_pages, 1);
                    self.restoreDiscardedPage(current);
                    const mapped_bytes = current.mappedBytes();
                    self.destroyPage(current, ret_addr);
                    self.addStatU64(&self.stats_data.pages_freed, 1);
                    self.subStatUsize(&self.stats_data.mapped_small_bytes, mapped_bytes);
                    report.small_pages_released += 1;
                }
            }

            if (bin.empty_count > 0 and self.config.page_provider != .backing_allocator) {
                var cursor = bin.partial;
                while (cursor) |current| : (cursor = current.next_partial) {
                    if (current.live_count == 0) self.discardRetainedEmptyPageForced(current);
                }
            }
        }

        self.lockBacking();
        defer self.unlockBacking();

        const large_trimmed = self.large_cache.trimTo(
            options.large_cache_target_bytes,
            self.backing_allocator,
            ret_addr,
        );
        report.large_cache_bytes_released = large_trimmed.bytes;
        report.large_cache_blocks_released = large_trimmed.blocks;

        if (self.medium_large_cache) |cache| {
            const medium_trimmed = cache.trimTo(
                options.medium_cache_target_bytes,
                self.backing_allocator,
                ret_addr,
            );
            report.medium_cache_bytes_released = medium_trimmed.bytes;
            report.medium_cache_blocks_released = medium_trimmed.blocks;
        }

        while (self.cached_empty_page_count > options.cached_empty_page_target) {
            const page = self.cached_empty_pages orelse break;
            self.cached_empty_pages = page.next_cached;
            self.cached_empty_page_count -= 1;
            self.subStatUsize(&self.stats_data.retained_empty_pages, 1);
            const mapped_bytes = page.mappedBytes();
            self.destroyPageLocked(page, ret_addr);
            self.addStatU64(&self.stats_data.pages_freed, 1);
            self.subStatUsize(&self.stats_data.mapped_small_bytes, mapped_bytes);
            report.cached_empty_pages_released += 1;
        }

        if (options.release_retained_thread_caches) {
            report.retained_thread_caches_released = self.retained_thread_cache_count;
            self.destroyRetainedThreadCaches();
        }

        if (self.config.page_provider == .arena) {
            const arena_trimmed = self.page_arena.trim();
            report.arena_pages_discarded = arena_trimmed.pages_discarded;
            report.arena_extents_released = arena_trimmed.extents_released;
        }

        return report;
    }

    fn destroyBinPages(self: *Self, bin: *Bin, ret_addr: usize) void {
        var page = bin.all;
        while (page) |current| {
            const next = current.next_all;
            self.destroyPage(current, ret_addr);
            page = next;
        }
        bin.clear();
    }

    fn lockBin(self: *Self, class_index: usize) void {
        if (!self.config.thread_safe) return;
        self.bin_mutexes[class_index].acquire();
    }

    fn unlockBin(self: *Self, class_index: usize) void {
        if (self.config.thread_safe) self.bin_mutexes[class_index].release();
    }

    fn lockBacking(self: *Self) void {
        if (!self.config.thread_safe) return;
        self.backing_mutex.acquire();
    }

    fn unlockBacking(self: *Self) void {
        if (self.config.thread_safe) self.backing_mutex.release();
    }

    fn lockAllBins(self: *Self) void {
        if (!self.config.thread_safe) return;
        for (0..self.bin_mutexes.len) |class_index| self.lockBin(class_index);
    }

    fn unlockAllBins(self: *Self) void {
        if (!self.config.thread_safe) return;
        var index = self.bins.len;
        while (index > 0) {
            index -= 1;
            self.unlockBin(index);
        }
    }

    fn useThreadCache(self: *Self) bool {
        return self.config.thread_cache;
    }

    fn allocSmall(self: *Self, class_index: usize, requested_len: usize, ret_addr: usize) ?[*]u8 {
        self.bins[class_index].preferActive();
        const ptr = self.reserveSmallBlock(class_index, ret_addr) orelse return null;
        self.recordSmallAllocation(requested_len);
        return ptr;
    }

    fn reserveSmallBlock(self: *Self, class_index: usize, ret_addr: usize) ?[*]u8 {
        var slot: [1]?[*]u8 = undefined;
        if (self.reserveSmallBlocks(class_index, &slot, 0, ret_addr) == 0) return null;
        return slot[0].?;
    }

    fn reserveSmallBlocks(
        self: *Self,
        class_index: usize,
        slots: []?[*]u8,
        peers: usize,
        ret_addr: usize,
    ) usize {
        const bin = &self.bins[class_index];
        if (bin.local_transfer.count == 0) {
            if (bin.partial == null) {
                const created = self.createPage(class_index, ret_addr) orelse self.recoverPage(class_index) orelse return 0;
                bin.addPage(created.page);
                if (created.mapped) {
                    self.addStatU64(&self.stats_data.pages_allocated, 1);
                    self.addStatUsize(&self.stats_data.mapped_small_bytes, created.page.mappedBytes());
                }
            }
            const page = bin.partial.?;
            if (page.live_count == 0) {
                self.restoreDiscardedPage(page);
                if (bin.empty_count > 0) {
                    bin.empty_count -= 1;
                    self.subStatUsize(&self.stats_data.retained_empty_pages, 1);
                }
            }
        }
        return bin.reserve(slots, peers);
    }

    fn freeSmall(self: *Self, page: *Page, class_index: usize, memory: []u8, ret_addr: usize) void {
        self.releaseSmallBlockFromPage(page, class_index, memory.ptr, ret_addr);
        self.recordSmallFree(memory.len);
    }

    fn releaseSmallBlock(self: *Self, class_index: usize, ptr: [*]u8, ret_addr: usize) void {
        self.releaseSmallBlockFromPage(page_mod.fromBlock(ptr), class_index, ptr, ret_addr);
    }

    fn releaseSmallBlockFromPage(self: *Self, page: *Page, class_index: usize, ptr: [*]u8, ret_addr: usize) void {
        _ = self.releaseSmallBlockFromPageWithPolicy(
            page,
            class_index,
            ptr,
            self.config.empty_page_retention_limit,
            true,
            ret_addr,
        );
    }

    fn releaseSmallBlockFromPageWithPolicy(
        self: *Self,
        page: *Page,
        class_index: usize,
        ptr: [*]u8,
        empty_retention_limit: usize,
        allow_cached_empty_page: bool,
        ret_addr: usize,
    ) bool {
        const bin = &self.bins[class_index];
        assert(page.magic == magic);
        assert(page.class_index == class_index);

        bin.returnBlock(page, ptr);

        if (page.live_count == 0) {
            if (bin.empty_count < empty_retention_limit) {
                bin.empty_count += 1;
                self.addStatUsize(&self.stats_data.retained_empty_pages, 1);
                self.discardRetainedEmptyPage(page);
            } else {
                bin.removePartial(page);
                bin.removeAll(page);
                if (allow_cached_empty_page and self.retainCachedEmptyPage(page)) {
                    self.addStatUsize(&self.stats_data.retained_empty_pages, 1);
                    return false;
                }

                const mapped_bytes = page.mappedBytes();
                self.destroyPage(page, ret_addr);
                self.addStatU64(&self.stats_data.pages_freed, 1);
                self.subStatUsize(&self.stats_data.mapped_small_bytes, mapped_bytes);
                return true;
            }
        }
        return false;
    }

    fn discardRetainedEmptyPage(self: *Self, page: *Page) void {
        if (self.config.page_provider == .backing_allocator) return;
        if (self.config.retained_empty_page_policy != .discard_unused) return;
        self.discardRetainedEmptyPageForced(page);
    }

    fn discardRetainedEmptyPageForced(self: *Self, page: *Page) void {
        if (self.config.page_provider == .backing_allocator) return;
        const discarded_len = page_mod.discardUnused(page) orelse return;
        self.addStatU64(&self.stats_data.empty_page_discards, 1);
        self.addStatUsize(&self.stats_data.discarded_small_bytes, discarded_len);
    }

    fn restoreDiscardedPage(self: *Self, page: *Page) void {
        const discarded_bytes = page_mod.restoreDiscarded(page) orelse return;
        self.subStatUsize(&self.stats_data.discarded_small_bytes, discarded_bytes);
    }

    fn recordSmallAllocation(self: *Self, requested_len: usize) void {
        self.addStatU64(&self.stats_data.small_allocations, 1);
        self.addStatUsize(&self.stats_data.active_small_bytes, requested_len);
    }

    fn recordSmallFree(self: *Self, released_len: usize) void {
        self.addStatU64(&self.stats_data.small_frees, 1);
        self.subStatUsize(&self.stats_data.active_small_bytes, released_len);
    }

    fn allocSmallThreadCached(self: *Self, class_index: usize, ret_addr: usize) ?[*]u8 {
        const cache = self.currentThreadCache(ret_addr) orelse {
            self.lockBin(class_index);
            defer self.unlockBin(class_index);
            return self.reserveSmallBlock(class_index, ret_addr);
        };
        if (popLocalThreadCacheBin(cache, class_index)) |ptr| return ptr;

        return self.allocSmallThreadCachedSlow(cache, class_index, ret_addr);
    }

    noinline fn allocSmallThreadCachedSlow(
        self: *Self,
        cache: *ThreadCache,
        class_index: usize,
        ret_addr: usize,
    ) ?[*]u8 {
        self.lockBin(class_index);
        defer self.unlockBin(class_index);
        const bin = &self.bins[class_index];
        const peers = bin.refill_remaining - cache.refillRemaining(class_index);
        const slots = cache.refillSlots(class_index);
        const count = self.reserveSmallBlocks(class_index, slots, peers, ret_addr);
        if (count == 0) return null;
        setRefillRemaining(cache, bin, class_index, slots.len - count);
        return cache.finishRefill(class_index, count);
    }

    fn freeSmallThreadCached(self: *Self, class_index: usize, ptr: [*]u8, ret_addr: usize) void {
        const cache = self.currentThreadCacheSmallFastPath(ret_addr) orelse {
            self.lockBin(class_index);
            defer self.unlockBin(class_index);
            const bin = &self.bins[class_index];
            if (!bin.local_transfer.push(ptr, bin.transfer_high_water)) {
                self.releaseSmallBlock(class_index, ptr, ret_addr);
            }
            return;
        };

        if (pushLocalThreadCacheBin(cache, class_index, ptr)) return;

        self.freeSmallThreadCachedSlow(cache, class_index, ptr, ret_addr);
    }

    noinline fn freeSmallThreadCachedSlow(
        self: *Self,
        cache: *ThreadCache,
        class_index: usize,
        ptr: [*]u8,
        ret_addr: usize,
    ) void {
        const cache_limit = cache_policy.threadClassLimit(class_index);
        self.drainLocalThreadCacheBin(cache, class_index, cache_policy.threadDrainCount(cache_limit), ret_addr);
        if (pushLocalThreadCacheBin(cache, class_index, ptr)) return;

        self.lockBin(class_index);
        defer self.unlockBin(class_index);
        self.releaseSmallBlock(class_index, ptr, ret_addr);
    }

    inline fn currentThreadCache(self: *Self, ret_addr: usize) ?*ThreadCache {
        if (loadThreadCache()) |cache| {
            if (cache.owner == threadCacheOwner(self)) return cache;
        }
        return self.currentThreadCacheSlow(ret_addr);
    }

    inline fn currentThreadCacheSmallFastPath(self: *Self, ret_addr: usize) ?*ThreadCache {
        if (loadThreadCache()) |cache| {
            if (cache.owner == threadCacheOwner(self)) return cache;
        }
        return self.currentThreadCacheSlow(ret_addr);
    }

    noinline fn currentThreadCacheSlow(self: *Self, ret_addr: usize) ?*ThreadCache {
        if (loadThreadCache()) |cache| {
            if (cache.owner) |owner| {
                threadCacheAllocator(owner).releaseThreadCache(cache, .unregister, ret_addr);
            } else {
                const storage_owner = cache.storage_owner orelse threadCacheOwner(self);
                threadCacheAllocator(storage_owner).retireThreadCache(cache);
                storeThreadCache(null);
            }
        }

        const cache = self.createThreadCache() orelse return null;
        cache.owner = threadCacheOwner(self);
        storeThreadCache(cache);
        self.registerThreadCacheExit();
        return cache;
    }

    fn flushCurrentThreadCache(self: *Self, ret_addr: usize) void {
        const cache = loadThreadCache() orelse return;
        if (cache.owner != threadCacheOwner(self)) return;
        self.flushThreadCache(cache, ret_addr);
    }

    fn releaseCurrentThreadCache(self: *Self, ret_addr: usize) void {
        const cache = loadThreadCache() orelse return;
        if (cache.owner == threadCacheOwner(self)) {
            self.releaseThreadCache(cache, .unregister, ret_addr);
            return;
        }
        if (cache.storage_owner != threadCacheOwner(self)) return;
        self.unregisterThreadCacheExit();
        self.retireThreadCache(cache);
        storeThreadCache(null);
    }

    fn flushThreadCache(self: *Self, cache: *ThreadCache, ret_addr: usize) void {
        for (0..size_class.count) |class_index| {
            self.drainLocalThreadCacheBin(cache, class_index, null, ret_addr);
        }
        if (cache.owner == threadCacheOwner(self)) cache.owner = null;
    }

    fn releaseThreadCache(
        self: *Self,
        cache: *ThreadCache,
        mode: ThreadCacheReleaseMode,
        ret_addr: usize,
    ) void {
        self.flushThreadCache(cache, ret_addr);
        if (mode == .unregister) self.unregisterThreadCacheExit();
        self.retireThreadCache(cache);
        if (loadThreadCache() == cache) {
            storeThreadCache(null);
        }
    }

    fn createThreadCache(self: *Self) ?*ThreadCache {
        if (self.threadCachesExhausted()) return null;

        self.lockBacking();
        defer self.unlockBacking();

        const active_limit = self.resolveThreadCacheActiveLimit();
        if (self.active_thread_cache_count >= active_limit) return null;

        if (self.retained_thread_caches) |cache| {
            self.retained_thread_caches = cache.next_retained;
            self.retained_thread_cache_count -= 1;
            self.countThreadCaches(self.active_thread_cache_count + 1);
            cache.reset(threadCacheOwner(self));
            return cache;
        }

        const cache = self.backing_allocator.create(ThreadCache) catch return null;
        self.countThreadCaches(self.active_thread_cache_count + 1);
        cache.reset(threadCacheOwner(self));
        return cache;
    }

    fn threadCachesExhausted(self: *Self) bool {
        const active_limit = @atomicLoad(usize, &self.active_thread_cache_limit, .monotonic);
        if (active_limit == 0) return false;
        return @atomicLoad(usize, &self.active_thread_cache_count, .monotonic) >= active_limit;
    }

    fn countThreadCaches(self: *Self, count: usize) void {
        @atomicStore(usize, &self.active_thread_cache_count, count, .monotonic);
    }

    fn resolveThreadCacheActiveLimit(self: *Self) usize {
        if (self.active_thread_cache_limit == 0) {
            @atomicStore(usize, &self.active_thread_cache_limit, defaultThreadCacheActiveLimit(), .monotonic);
        }
        return self.active_thread_cache_limit;
    }

    fn retireThreadCache(self: *Self, cache: *ThreadCache) void {
        assert(cache.owner == null);
        assert(cache.storage_owner == threadCacheOwner(self));
        self.lockBacking();
        defer self.unlockBacking();

        assert(self.active_thread_cache_count > 0);
        self.countThreadCaches(self.active_thread_cache_count - 1);

        if (self.retained_thread_cache_count < self.config.thread_cache_retention_limit) {
            cache.next_retained = self.retained_thread_caches;
            self.retained_thread_caches = cache;
            self.retained_thread_cache_count += 1;
            return;
        }

        cache.storage_owner = null;
        self.backing_allocator.destroy(cache);
    }

    fn destroyRetainedThreadCaches(self: *Self) void {
        var cache = self.retained_thread_caches;
        while (cache) |current| {
            const next = current.next_retained;
            current.storage_owner = null;
            self.backing_allocator.destroy(current);
            cache = next;
        }
        self.retained_thread_caches = null;
        self.retained_thread_cache_count = 0;
    }

    fn registerThreadCacheExit(self: *Self) void {
        if (!self.config.flush_thread_cache_on_thread_exit) return;
        const key = ThreadCacheExit.ensureKey() orelse return;
        _ = sys.thread.setThreadSpecificValue(key, self);
    }

    fn unregisterThreadCacheExit(self: *Self) void {
        const key = ThreadCacheExit.currentKey() orelse return;
        if (sys.thread.getThreadSpecificValue(key)) |value| {
            if (value != @as(*anyopaque, @ptrCast(self))) return;
            _ = sys.thread.setThreadSpecificValue(key, null);
        }
    }

    fn setRefillRemaining(cache: *ThreadCache, bin: *Bin, class_index: usize, count: usize) void {
        const before = cache.refillRemaining(class_index);
        if (before == count) return;
        bin.refill_remaining = bin.refill_remaining - before + count;
        cache.setRefillRemaining(class_index, count);
    }

    inline fn drainLocalThreadCacheBin(
        self: *Self,
        cache: *ThreadCache,
        class_index: usize,
        limit: ?usize,
        ret_addr: usize,
    ) void {
        const cached = localThreadCacheBinCount(cache, class_index);
        if (limit == null and cached == 0 and cache.refillRemaining(class_index) == 0) return;

        self.lockBin(class_index);
        defer self.unlockBin(class_index);

        const bin = &self.bins[class_index];
        if (limit) |drain| {
            const left = cache.refillRemaining(class_index);
            if (left >= drain) {
                setRefillRemaining(cache, bin, class_index, left - drain);
                return;
            }
        } else {
            setRefillRemaining(cache, bin, class_index, 0);
        }
        const count = limit orelse cached;
        const transfer_limit = cache_policy.transferClassLimit(class_index);
        for (0..count) |_| {
            const ptr = popLocalThreadCacheBin(cache, class_index).?;
            if (!bin.local_transfer.push(ptr, transfer_limit)) {
                self.releaseSmallBlock(class_index, ptr, ret_addr);
            }
        }
        bin.transfer_high_water = @max(bin.transfer_high_water, bin.local_transfer.count);
    }

    fn resizeSmall(self: *Self, old_len: usize, new_len: usize) void {
        if (new_len >= old_len) {
            self.addStatUsize(&self.stats_data.active_small_bytes, new_len - old_len);
        } else {
            self.subStatUsize(&self.stats_data.active_small_bytes, old_len - new_len);
        }
    }

    fn resizeLarge(self: *Self, old_len: usize, new_len: usize) void {
        if (new_len >= old_len) {
            self.addStatUsize(&self.stats_data.active_large_bytes, new_len - old_len);
        } else {
            self.subStatUsize(&self.stats_data.active_large_bytes, old_len - new_len);
        }
    }

    noinline fn recoverPage(self: *Self, target: usize) ?PageCreateResult {
        const local = self.ownedThreadCache();
        const Source = enum { local, empty, shared };
        for ([_]Source{ .local, .empty, .shared }) |source| {
            if (source == .empty and self.config.empty_page_retention_limit == 0) continue;
            if (source == .shared and !self.useThreadCache()) break;
            if (source == .local and local == null) continue;
            for (&self.bins, 0..) |*bin, index| {
                if (index == target) continue;
                if (source == .local and localThreadCacheBinCount(local.?, index) == 0) continue;
                if (self.config.thread_safe and !self.bin_mutexes[index].tryAcquire()) continue;
                defer self.unlockBin(index);

                const page = switch (source) {
                    .empty => blk: {
                        const page = bin.emptyPage() orelse continue;
                        bin.empty_count -= 1;
                        self.subStatUsize(&self.stats_data.retained_empty_pages, 1);
                        self.restoreDiscardedPage(page);
                        break :blk page;
                    },
                    .shared => bin.takeCachedPage(index, null) orelse continue,
                    .local => blk: {
                        const worker = local.?;
                        const before = localThreadCacheBinCount(worker, index);
                        const page = bin.takeCachedPage(index, worker) orelse continue;
                        const lost = before - localThreadCacheBinCount(worker, index);
                        const left = worker.refillRemaining(index) + lost;
                        setRefillRemaining(worker, bin, index, @min(left, cache_policy.threadRefillCount(index)));
                        break :blk page;
                    },
                };
                if (page.free_count != 0) bin.removePartial(page);
                bin.removeAll(page);
                return .{ .page = reclassify(page, target), .mapped = false };
            }
        }
        return null;
    }

    fn reclassify(page: *Page, class_index: usize) *Page {
        Page.init(page, class_index, page.mapping_base, page.mapping_len);
        return page;
    }

    fn createPage(self: *Self, class_index: usize, ret_addr: usize) ?PageCreateResult {
        return switch (self.config.page_provider) {
            .backing_allocator => blk: {
                self.lockBacking();
                defer self.unlockBacking();
                if (self.popCachedEmptyPage(class_index)) |page| {
                    break :blk .{ .page = page, .mapped = false };
                }
                break :blk .{
                    .page = page_mod.createFromBacking(self.backing_allocator, class_index, ret_addr) orelse return null,
                    .mapped = true,
                };
            },
            .os => .{
                .page = page_mod.createFromOsWithPolicy(
                    class_index,
                    self.config.retained_empty_page_policy == .discard_unused and
                        self.config.empty_page_retention_limit == 0,
                ) orelse return null,
                .mapped = true,
            },
            .arena => blk: {
                self.lockBacking();
                defer self.unlockBacking();
                break :blk .{ .page = self.page_arena.acquire(class_index) orelse return null, .mapped = true };
            },
        };
    }

    fn destroyPage(self: *Self, page: *Page, ret_addr: usize) void {
        switch (self.config.page_provider) {
            .backing_allocator => {
                self.lockBacking();
                defer self.unlockBacking();
                page_mod.destroyInBacking(self.backing_allocator, page, ret_addr);
            },
            .os => page_mod.destroyFromOs(page),
            .arena => {
                self.lockBacking();
                defer self.unlockBacking();
                self.page_arena.release(page);
            },
        }
    }

    fn destroyPageLocked(self: *Self, page: *Page, ret_addr: usize) void {
        switch (self.config.page_provider) {
            .backing_allocator => page_mod.destroyInBacking(self.backing_allocator, page, ret_addr),
            .os => page_mod.destroyFromOs(page),
            .arena => self.page_arena.release(page),
        }
    }

    fn popCachedEmptyPage(self: *Self, class_index: usize) ?*Page {
        const page = self.cached_empty_pages orelse return null;
        self.cached_empty_pages = page.next_cached;
        self.cached_empty_page_count -= 1;
        self.subStatUsize(&self.stats_data.retained_empty_pages, 1);
        return reclassify(page, class_index);
    }

    fn retainCachedEmptyPage(self: *Self, page: *Page) bool {
        if (self.config.page_provider != .backing_allocator) return false;
        if (self.config.empty_page_retention_limit == 0) return false;
        if (self.config.empty_page_reuse_limit == 0) return false;

        self.lockBacking();
        defer self.unlockBacking();

        if (self.cached_empty_page_count >= self.config.empty_page_reuse_limit) return false;

        page.magic = 0;
        page.next_all = null;
        page.previous_all = null;
        page.next_partial = null;
        page.next_cached = self.cached_empty_pages;
        self.cached_empty_pages = page;
        self.cached_empty_page_count += 1;
        return true;
    }

    fn destroyCachedEmptyPages(self: *Self, ret_addr: usize) void {
        var page = self.cached_empty_pages;
        while (page) |current| {
            const next = current.next_cached;
            switch (self.config.page_provider) {
                .backing_allocator => page_mod.destroyInBacking(self.backing_allocator, current, ret_addr),
                .os => page_mod.destroyFromOs(current),
                .arena => self.page_arena.release(current),
            }
            page = next;
        }
        self.cached_empty_pages = null;
        self.cached_empty_page_count = 0;
    }

    fn addStatU64(self: *Self, counter: *stats_mod.AtomicU64, amount: u64) void {
        if (!self.config.collect_stats) return;
        stats_mod.addU64(counter, amount);
    }

    fn addStatUsize(self: *Self, counter: *stats_mod.AtomicUsize, amount: usize) void {
        if (!self.config.collect_stats) return;
        stats_mod.addUsize(counter, amount);
    }

    fn subStatUsize(self: *Self, counter: *stats_mod.AtomicUsize, amount: usize) void {
        if (!self.config.collect_stats) return;
        stats_mod.subUsize(counter, amount);
    }

    fn useLargeCache(self: *Self) bool {
        return self.config.large_cache and self.config.large_cache_limit_bytes > 0;
    }

    fn useMediumLargeCache(self: *Self, len: usize, alignment: Alignment) bool {
        return self.useLargeCache() and large_cache_policy.mediumClassFor(len, alignment) != null;
    }

    fn usesCachedLargeRepresentation(self: *Self, len: usize, alignment: Alignment) bool {
        if (!self.useLargeCache()) return false;
        return large_cache_policy.classFor(len, alignment) != null or self.useMediumLargeCache(len, alignment);
    }

    fn mediumLargeCacheLimit(self: *Self) usize {
        return @min(self.config.large_cache_limit_bytes, large_cache_policy.medium_default_limit_bytes);
    }

    fn mediumLargeCacheLocked(self: *Self) ?*large_cache_policy.MediumCache {
        if (self.medium_large_cache) |cache| return cache;
        const cache = self.backing_allocator.create(large_cache_policy.MediumCache) catch return null;
        cache.* = .{};
        self.medium_large_cache = cache;
        return cache;
    }

    fn destroyMediumLargeCache(self: *Self, ret_addr: usize) void {
        const cache = self.medium_large_cache orelse return;
        cache.destroyAll(self.backing_allocator, ret_addr);
        self.backing_allocator.destroy(cache);
        self.medium_large_cache = null;
    }
};

const vtable: Allocator.VTable = .{
    .alloc = allocatorAlloc,
    .resize = allocatorResize,
    .remap = allocatorRemap,
    .free = allocatorFree,
};

fn allocatorAlloc(ctx: *anyopaque, len: usize, alignment: Alignment, ret_addr: usize) ?[*]u8 {
    const self: *GpAllocator = @ptrCast(@alignCast(ctx));
    return self.rawAlloc(len, alignment, ret_addr);
}

fn allocatorResize(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) bool {
    const self: *GpAllocator = @ptrCast(@alignCast(ctx));
    return self.rawResize(memory, alignment, new_len, ret_addr);
}

fn allocatorRemap(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
    const self: *GpAllocator = @ptrCast(@alignCast(ctx));
    return self.rawRemap(memory, alignment, new_len, ret_addr);
}

fn allocatorFree(ctx: *anyopaque, memory: []u8, alignment: Alignment, ret_addr: usize) void {
    const self: *GpAllocator = @ptrCast(@alignCast(ctx));
    self.rawFree(memory, alignment, ret_addr);
}

const threaded_test_threads = 4;
const threaded_test_batch = 128;
const threaded_test_rounds = 16;
const thread_cache_remote_test_batch = 128;
const thread_cache_flush_test_batch = 256;
const sys_thread_exit_batch = 256;
const cross_thread_free_batch = 64;

const ThreadedTestWork = struct {
    allocator: Allocator,
    len: usize,
    seed: u8,
};

const ThreadCacheRemoteWork = struct {
    heap: *GpAllocator,
    allocator: Allocator,
    handoff: *std.atomic.Value(u32),
    records: *[thread_cache_remote_test_batch][]u8,
};

const ThreadCacheFlushWork = struct {
    heap: *GpAllocator,
    allocator: Allocator,
    records: *[thread_cache_flush_test_batch][]u8,
};

const SysThreadExitWorker = struct {
    allocator: Allocator,
    records: *[sys_thread_exit_batch][]u8,

    fn allocateAndFree(work: *SysThreadExitWorker) void {
        for (work.records, 0..) |*record, index| {
            const bytes = work.allocator.alloc(u8, 48) catch @panic("allocation failed");
            bytes[0] = @truncate(index);
            record.* = bytes;
        }
        for (work.records.*) |record| {
            work.allocator.free(record);
        }
    }
};

const ActiveThreadCacheLimitWorker = struct {
    heap: *GpAllocator,
    allocator: Allocator,
    used_cache: bool = false,

    fn allocateAndFree(work: *ActiveThreadCacheLimitWorker) void {
        const bytes = work.allocator.alloc(u8, 48) catch @panic("allocation failed");
        work.allocator.free(bytes);
        work.used_cache = if (loadThreadCache()) |cache| cache.owner == @as(*anyopaque, @ptrCast(work.heap)) else false;
        work.heap.flushThreadCacheForCurrentThread();
    }
};

const CrossThreadFreeWorker = struct {
    heap: *GpAllocator,
    records: *[cross_thread_free_batch][]u8,
    allocator: Allocator,

    fn freeAll(work: *CrossThreadFreeWorker) void {
        for (work.records.*) |record| work.allocator.free(record);
        work.heap.flushThreadCacheForCurrentThread();
    }
};

fn threadedStressWorker(work: *const ThreadedTestWork) void {
    var records: [threaded_test_batch][]u8 = undefined;
    var round: usize = 0;
    while (round < threaded_test_rounds) : (round += 1) {
        for (&records, 0..) |*record, index| {
            const bytes = work.allocator.alloc(u8, work.len) catch @panic("allocation failed");
            @memset(bytes, @truncate(index + round + work.seed));
            record.* = bytes;
        }
        for (records) |record| {
            std.mem.doNotOptimizeAway(record.ptr);
            work.allocator.free(record);
        }
    }
}

fn threadCacheRemoteFreeWorker(work: *const ThreadCacheRemoteWork) void {
    while (work.handoff.load(.acquire) == 0) {
        std.atomic.spinLoopHint();
    }
    for (work.records.*) |record| {
        std.mem.doNotOptimizeAway(record.ptr);
        work.allocator.free(record);
    }
    work.handoff.store(2, .release);
    work.heap.flushThreadCacheForCurrentThread();
}

fn threadCacheFlushWorker(work: *const ThreadCacheFlushWork) void {
    for (work.records, 0..) |*record, index| {
        const bytes = work.allocator.alloc(u8, 48) catch @panic("allocation failed");
        bytes[0] = @truncate(index);
        record.* = bytes;
    }
    for (work.records.*) |record| work.allocator.free(record);
    work.heap.flushThreadCacheForCurrentThread();
}

fn containsTestPointer(comptime count: usize, records: *const [count][]u8, ptr: [*]u8) bool {
    for (records.*) |record| {
        if (record.ptr == ptr) return true;
    }
    return false;
}

fn smallPageBudget(pages: usize, caches: usize) ![]align(page_size) u8 {
    const cache_bytes = std.mem.alignForward(usize, @sizeOf(ThreadCache), page_size);
    return std.testing.allocator.alignedAlloc(u8, .fromByteUnits(page_size), caches * cache_bytes + pages * page_size);
}

fn expectWorkerCapacity(allocator: Allocator, size: usize, count: usize) !void {
    const Worker = struct {
        fn take(a: Allocator, len: usize, n: usize, taken: *usize) void {
            while (taken.* < n) : (taken.* += 1) {
                _ = a.alloc(u8, len) catch return;
            }
        }
    };
    var taken: usize = 0;
    const thread = try sys_thread.spawn(Worker.take, .{ allocator, size, count, &taken });
    thread.join();
    try std.testing.expectEqual(count, taken);
}

const ConcurrentTrimWorker = struct {
    heap: *GpAllocator,
    allocator: Allocator,

    fn run(work: *ConcurrentTrimWorker) void {
        var round: usize = 0;
        while (round < 64) : (round += 1) {
            var small: [64][]u8 = undefined;
            for (&small, 0..) |*slot, idx| {
                slot.* = work.allocator.alloc(u8, 48 + (idx % 4) * 16) catch @panic("alloc failed");
                @memset(slot.*, @truncate(round + idx));
            }
            const big = work.allocator.alloc(u8, 64 * 1024) catch @panic("large alloc failed");
            big[0] = @truncate(round);
            work.allocator.free(big);
            for (small, 0..) |slot, idx| {
                if (slot[0] != @as(u8, @truncate(round + idx))) @panic("corruption");
                work.allocator.free(slot);
            }
            if (round % 16 == 0) _ = work.heap.trim(.{});
        }
        work.heap.flushThreadCacheForCurrentThread();
    }
};
