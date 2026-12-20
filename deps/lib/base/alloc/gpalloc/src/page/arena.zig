const std = @import("std");
const config = @import("../root.zig").config;
const sys = @import("sys");
const model = @import("model.zig");

const Page = model.Page;
const page_size = config.page_size;

pub const extent_alignment: usize = 2 * 1024 * 1024;
pub const extent_bytes_min: usize = extent_alignment;
pub const extent_bytes_max: usize = 64 * 1024 * 1024;

const Mapping = []align(std.heap.page_size_min) u8;

const Extent = struct {
    next: ?*Extent,
    available_next: ?*Extent,
    mapping: Mapping,
    issued: usize = 0,
    live: usize = 0,
    free: ?*Page = null,

    fn capacity(extent: *const Extent) usize {
        return (@intFromPtr(extent) - @intFromPtr(extent.mapping.ptr)) / page_size;
    }
};

pub const ArenaRetention = struct {
    free_pages: usize = 0,
    empty_extents: usize = 0,
};

pub const ArenaTrimResult = struct {
    pages_discarded: usize = 0,
    extents_released: usize = 0,
};

pub const Arena = struct {
    extents: ?*Extent = null,
    available: ?*Extent = null,
    release_empty: bool = false,
    next_extent_bytes: usize = extent_bytes_min,

    pub fn acquire(arena: *Arena, class_index: usize) ?*Page {
        if (arena.available == null and !arena.grow()) return null;
        const extent = arena.available.?;
        const page: *Page = if (extent.free) |reused| blk: {
            extent.free = reused.next_cached;
            break :blk reused;
        } else blk: {
            defer extent.issued += 1;
            break :blk @ptrCast(@alignCast(extent.mapping.ptr + extent.issued * page_size));
        };
        extent.live += 1;
        if (extent.live == extent.capacity()) arena.available = extent.available_next;
        Page.init(page, class_index, @ptrCast(@alignCast(page)), page_size);
        return page;
    }

    pub fn release(arena: *Arena, page: *Page) void {
        var link = &arena.extents;
        while (link.*) |extent| : (link = &extent.next) {
            const address = @intFromPtr(page);
            if (address < @intFromPtr(extent.mapping.ptr) or address >= @intFromPtr(extent)) continue;
            if (extent.live == extent.capacity()) {
                extent.available_next = arena.available;
                arena.available = extent;
            }
            extent.live -= 1;
            if (extent.live == 0 and arena.release_empty) {
                var available = &arena.available;
                while (available.*.? != extent) available = &available.*.?.available_next;
                available.* = extent.available_next;
                link.* = extent.next;
                sys.memory.unmap(extent.mapping);
                if (arena.extents == null) arena.next_extent_bytes = extent_bytes_min;
            } else {
                var discarded = false;
                if (arena.release_empty) {
                    if (page.discardableSlice()) |span| {
                        var ok = true;
                        sys.memory.discardToZero(span) catch {
                            sys.memory.discard(span) catch {
                                ok = false;
                            };
                        };
                        discarded = ok;
                    }
                }
                page.magic = 0;
                page.discarded = discarded;
                page.next_cached = extent.free;
                extent.free = page;
            }
            return;
        }
        unreachable;
    }

    pub fn retention(arena: *const Arena) ArenaRetention {
        var result: ArenaRetention = .{};
        var extent = arena.extents;
        while (extent) |current| : (extent = current.next) {
            if (current.live == 0) result.empty_extents += 1;
            var free_page = current.free;
            while (free_page) |page| : (free_page = page.next_cached) {
                result.free_pages += 1;
            }
        }
        return result;
    }

    pub fn trim(arena: *Arena) ArenaTrimResult {
        var result: ArenaTrimResult = .{};
        var link = &arena.extents;
        while (link.*) |extent| {
            if (extent.live == 0) {
                var available = &arena.available;
                while (available.*) |candidate| {
                    if (candidate == extent) {
                        available.* = extent.available_next;
                        break;
                    }
                    available = &candidate.available_next;
                }
                link.* = extent.next;
                sys.memory.unmap(extent.mapping);
                result.extents_released += 1;
                continue;
            }
            var free_page = extent.free;
            while (free_page) |page| : (free_page = page.next_cached) {
                if (page.discarded) continue;
                const span = page.discardableSlice() orelse continue;
                var ok = true;
                sys.memory.discardToZero(span) catch {
                    sys.memory.discard(span) catch {
                        ok = false;
                    };
                };
                if (ok) {
                    page.discarded = true;
                    result.pages_discarded += 1;
                }
            }
            link = &extent.next;
        }
        if (arena.extents == null) arena.next_extent_bytes = extent_bytes_min;
        return result;
    }

    pub fn deinit(arena: *Arena) void {
        var extent = arena.extents;
        while (extent) |current| {
            extent = current.next;
            sys.memory.unmap(current.mapping);
        }
        arena.* = .{};
    }

    fn grow(arena: *Arena) bool {
        const bytes = arena.next_extent_bytes;
        const record_bytes = std.mem.alignForward(usize, @sizeOf(Extent), std.heap.pageSize());
        const wanted = bytes + record_bytes;
        const mapped = sys.memory.mapAnonymous(wanted + extent_alignment, .{ .read = true, .write = true }) catch return false;
        const mapped_address = @intFromPtr(mapped.ptr);
        const base = std.mem.alignForward(usize, mapped_address, extent_alignment);
        const lead = base - mapped_address;
        const tail = mapped.len - lead - wanted;
        if (lead > 0) sys.memory.unmap(mapped[0..lead]);
        if (tail > 0) sys.memory.unmap(@alignCast(mapped[lead + wanted ..]));
        const mapping: Mapping = @alignCast(mapped[lead..][0..wanted]);
        if (arena.release_empty) {
            sys.memory.avoidHugePages(mapping) catch {};
        }

        const extent: *Extent = @ptrFromInt(base + bytes);
        extent.* = .{ .next = arena.extents, .available_next = arena.available, .mapping = mapping };
        arena.extents = extent;
        arena.available = extent;
        arena.next_extent_bytes = @min(bytes * 2, extent_bytes_max);
        return true;
    }
};
