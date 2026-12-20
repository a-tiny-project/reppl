const std = @import("std");
const cache = @import("cache/root.zig");
const page_mod = @import("page/root.zig");

const Page = page_mod.Page;
const TransferCacheBin = cache.PointerBin(cache.transfer_capacity);

pub const Bin = struct {
    all: ?*Page = null,
    partial: ?*Page = null,
    local_transfer: TransferCacheBin = .{},
    empty_count: usize = 0,
    page_free: usize = 0,
    transfer_high_water: usize = 0,
    refill_remaining: usize = 0,

    pub fn addPage(bin: *Bin, page: *Page) void {
        bin.page_free += page.free_count;
        page.next_all = bin.all;
        page.previous_all = null;
        if (bin.all) |head| head.previous_all = page;
        bin.all = page;
        bin.pushPartial(page);
    }

    fn pushPartial(bin: *Bin, page: *Page) void {
        page.next_partial = bin.partial;
        bin.partial = page;
    }

    pub fn returnBlock(bin: *Bin, page: *Page, ptr: [*]u8) void {
        const was_full = page.free_count == 0;
        page.free(ptr);
        bin.page_free += 1;
        if (was_full) bin.pushPartial(page);
    }

    fn refillLimit(bin: *const Bin, requested: usize, peers: usize) usize {
        if (requested == 1 or peers == 0) return requested;
        const available = bin.local_transfer.count + bin.page_free;
        if (peers < available) return @min(requested, available - peers);
        const page = bin.partial orelse page_mod.fromBlock(bin.local_transfer.items[bin.local_transfer.count - 1]);
        const k = page.capacity;
        return @min(requested, k - (peers - available) % k);
    }

    pub fn reserve(bin: *Bin, slots: []?[*]u8, peers: usize) usize {
        std.debug.assert(slots.len != 0);
        const limit = bin.refillLimit(slots.len, peers);
        const transfer = &bin.local_transfer;
        if (transfer.count != 0) {
            const n = @min(limit, transfer.count);
            for (slots[0..n]) |*slot| slot.* = transfer.pop().?;
            return n;
        }

        var count: usize = 0;
        while (bin.partial) |page| {
            if (count != 0 and page.live_count == 0) break;
            const n = @min(limit - count, page.free_count);
            for (slots[count..][0..n]) |*slot| slot.* = page.allocate();
            count += n;
            if (page.free_count == 0) {
                bin.partial = page.next_partial;
                page.next_partial = null;
            }
            if (count == limit) break;
        }
        std.debug.assert(count != 0);
        bin.page_free -= count;
        return count;
    }

    pub fn preferActive(bin: *Bin) void {
        if (bin.empty_count == 0) return;
        const first = bin.partial.?;
        if (first.live_count != 0 or bin.page_free == bin.empty_count * first.capacity) return;

        var previous = first;
        while (previous.next_partial) |page| : (previous = page) {
            if (page.live_count == 0) continue;
            previous.next_partial = page.next_partial;
            bin.pushPartial(page);
            return;
        }
        unreachable;
    }

    pub fn emptyPage(bin: *Bin) ?*Page {
        if (bin.empty_count == 0) return null;
        var page = bin.partial;
        while (page) |p| : (page = p.next_partial) {
            if (p.live_count == 0) return p;
        }
        unreachable;
    }

    const Stack = enum { shared, local };

    fn discount(blocks: anytype, comptime stack: Stack) ?*Page {
        var found: ?*Page = null;
        for (blocks) |block| {
            const ptr: ?[*]u8 = block;
            const page = page_mod.fromBlock(ptr.?);
            page.live_count -= 1;
            if (stack == .shared) page.free_count += 1;
            if (page.live_count == 0 and (stack == .shared or found == null or page.free_count < found.?.free_count)) {
                found = page;
            }
        }
        return found;
    }

    fn restoreExcept(blocks: anytype, removed: ?*Page, comptime stack: Stack) usize {
        var kept: usize = 0;
        for (blocks, 0..) |block, i| {
            const ptr: ?[*]u8 = block;
            const page = page_mod.fromBlock(ptr.?);
            if (stack == .shared) page.free_count -= 1;
            if (page == removed) continue;
            page.live_count += 1;
            if (i != kept) blocks[kept] = block;
            kept += 1;
        }
        return kept;
    }

    pub fn takeCachedPage(bin: *Bin, index: usize, local: ?*cache.ThreadCache) ?*Page {
        const own = if (local) |worker| worker.cachedSlots(index) else &.{};
        const published = bin.local_transfer.items[0..bin.local_transfer.count];
        const shared_page = discount(published, .shared);
        const page = if (local != null) discount(own, .local) else shared_page;
        bin.local_transfer.count = restoreExcept(published, page, .shared);
        if (local) |worker| worker.truncate(index, restoreExcept(own, page, .local));
        return page;
    }

    pub fn removePartial(bin: *Bin, page: *Page) void {
        var link: *?*Page = &bin.partial;
        while (link.*) |current| {
            if (current == page) {
                link.* = current.next_partial;
                current.next_partial = null;
                return;
            }
            link = &current.next_partial;
        }
    }

    pub fn removeAll(bin: *Bin, page: *Page) void {
        bin.page_free -= page.free_count;
        if (page.previous_all) |previous| {
            previous.next_all = page.next_all;
        } else {
            std.debug.assert(bin.all == page);
            bin.all = page.next_all;
        }
        if (page.next_all) |next| next.previous_all = page.previous_all;
        page.next_all = null;
        page.previous_all = null;
    }

    pub fn clear(bin: *Bin) void {
        bin.all = null;
        bin.partial = null;
        bin.local_transfer.count = 0;
        bin.page_free = 0;
        bin.transfer_high_water = 0;
        bin.empty_count = 0;
        bin.refill_remaining = 0;
    }
};
