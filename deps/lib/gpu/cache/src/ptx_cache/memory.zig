const std = @import("std");
const key_mod = @import("key.zig");

pub const Slot = struct {
    occupied: bool = false,
    key_prefix: u64 = 0,
    digest: key_mod.Digest = @splat(0),
    sm_version: u32 = 0,
    offset: usize = 0,
    len: usize = 0,
    last_use: u64 = 0,
};

pub const Stats = struct {
    entries: usize = 0,
    live_bytes: usize = 0,
    evictions: u64 = 0,
    hits: u64 = 0,
    misses: u64 = 0,
};

pub const LookupError = error{
    BufferTooSmall,
};

pub const MemoryCache = struct {
    allocator: ?std.mem.Allocator = null,
    slots: []Slot = &.{},
    storage: []u8 = &.{},
    write_cursor: usize = 0,
    tick: u64 = 0,
    live_entries: usize = 0,
    live_bytes: usize = 0,
    evictions: u64 = 0,
    hits: u64 = 0,
    misses: u64 = 0,

    pub fn init(allocator: std.mem.Allocator, max_entries: usize, max_bytes: usize) std.mem.Allocator.Error!MemoryCache {
        if (max_entries == 0 or max_bytes == 0) {
            return .{};
        }
        const slots = try allocator.alloc(Slot, max_entries);
        errdefer allocator.free(slots);
        @memset(slots, .{});

        const storage = try allocator.alloc(u8, max_bytes);
        return .{
            .allocator = allocator,
            .slots = slots,
            .storage = storage,
        };
    }

    pub fn initBorrowed(slots: []Slot, storage: []u8) MemoryCache {
        @memset(slots, .{});
        return .{
            .allocator = null,
            .slots = slots,
            .storage = storage,
        };
    }

    pub fn deinit(self: *MemoryCache) void {
        if (self.allocator) |allocator| {
            if (self.slots.len != 0) allocator.free(self.slots);
            if (self.storage.len != 0) allocator.free(self.storage);
        }
        self.* = .{};
    }

    pub fn lookupInto(
        self: *MemoryCache,
        digest: key_mod.Digest,
        sm_version: u32,
        out_buf: []u8,
    ) LookupError!?[]const u8 {
        if (self.slots.len == 0) {
            self.misses += 1;
            return null;
        }
        const tag = key_mod.prefix(digest);
        for (self.slots) |*slot| {
            if (!slot.occupied) continue;
            if (slot.key_prefix != tag or slot.sm_version != sm_version) continue;
            if (!key_mod.eql(slot.digest, digest)) continue;

            if (slot.len > out_buf.len) return error.BufferTooSmall;
            self.tick +%= 1;
            slot.last_use = self.tick;
            self.hits += 1;
            @memcpy(out_buf[0..slot.len], self.storage[slot.offset..][0..slot.len]);
            return out_buf[0..slot.len];
        }
        self.misses += 1;
        return null;
    }

    pub fn put(self: *MemoryCache, digest: key_mod.Digest, sm_version: u32, cubin: []const u8) void {
        if (self.slots.len == 0 or cubin.len == 0 or cubin.len > self.storage.len) return;

        const tag = key_mod.prefix(digest);
        for (self.slots) |*slot| {
            if (!slot.occupied) continue;
            if (slot.key_prefix == tag and slot.sm_version == sm_version and key_mod.eql(slot.digest, digest)) {
                self.tick +%= 1;
                slot.last_use = self.tick;
                return;
            }
        }

        const pos: usize = if (self.write_cursor + cubin.len <= self.storage.len)
            self.write_cursor
        else
            0;
        const end = pos + cubin.len;
        self.write_cursor = end;

        for (self.slots) |*slot| {
            if (!slot.occupied) continue;
            const slot_end = slot.offset + slot.len;
            const overlaps = slot.offset < end and pos < slot_end;
            if (overlaps) {
                self.evictSlot(slot);
            }
        }

        const target_slot = self.selectSlot();
        if (target_slot.occupied) {
            self.evictSlot(target_slot);
        }

        @memcpy(self.storage[pos..end], cubin);
        self.tick +%= 1;
        target_slot.* = .{
            .occupied = true,
            .key_prefix = tag,
            .digest = digest,
            .sm_version = sm_version,
            .offset = pos,
            .len = cubin.len,
            .last_use = self.tick,
        };
        self.live_entries += 1;
        self.live_bytes += cubin.len;
    }

    pub fn clear(self: *MemoryCache) void {
        @memset(self.slots, .{});
        self.write_cursor = 0;
        self.live_entries = 0;
        self.live_bytes = 0;
    }

    pub fn stats(self: *const MemoryCache) Stats {
        return .{
            .entries = self.live_entries,
            .live_bytes = self.live_bytes,
            .evictions = self.evictions,
            .hits = self.hits,
            .misses = self.misses,
        };
    }

    fn evictSlot(self: *MemoryCache, slot: *Slot) void {
        std.debug.assert(slot.occupied);
        self.live_entries -= 1;
        self.live_bytes -= slot.len;
        self.evictions += 1;
        slot.* = .{};
    }

    fn selectSlot(self: *MemoryCache) *Slot {
        var oldest: *Slot = &self.slots[0];
        for (self.slots) |*slot| {
            if (!slot.occupied) return slot;
            if (slot.last_use < oldest.last_use) oldest = slot;
        }
        return oldest;
    }
};
