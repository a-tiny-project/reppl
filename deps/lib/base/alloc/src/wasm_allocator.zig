const builtin = @import("builtin");
const std = @import("std");

pub const wasm_page: usize = 64 * 1024;
pub const large: usize = wasm_page / 2 - @sizeOf(usize) + 1;

pub fn LargePool(comptime Backend: type) type {
    return struct {
        const Self = @This();

        const FreeNode = struct {
            next: ?*FreeNode,
            pages: usize,
        };

        backend: Backend = .{},
        head: ?*FreeNode = null,
        free_pages: usize = 0,
        live_pages: usize = 0,

        fn pageCount(len: usize) ?usize {
            if (len == 0) return 0;
            const pages = std.math.divCeil(usize, len, wasm_page) catch return null;
            if (pages <= 80) return pages;
            const grain: usize = if (pages <= 256) 32 else 64;
            const rounded = std.math.add(usize, pages, grain - 1) catch return null;
            return rounded & ~(grain - 1);
        }

        fn insertFree(self: *Self, ptr: [*]u8, pages: usize) void {
            if (pages == 0) return;
            const addr = @intFromPtr(ptr);
            std.debug.assert(addr % wasm_page == 0);
            const node: *FreeNode = @ptrCast(@alignCast(ptr));
            node.* = .{ .next = null, .pages = pages };

            var prev: ?*FreeNode = null;
            var curr = self.head;
            while (curr) |c| {
                if (@intFromPtr(c) >= addr) break;
                prev = c;
                curr = c.next;
            }

            node.next = curr;
            if (prev) |p| {
                p.next = node;
            } else {
                self.head = node;
            }
            self.free_pages += pages;

            if (curr) |c| {
                if (addr + node.pages * wasm_page == @intFromPtr(c)) {
                    node.pages += c.pages;
                    node.next = c.next;
                }
            }
            if (prev) |p| {
                if (@intFromPtr(p) + p.pages * wasm_page == addr) {
                    p.pages += node.pages;
                    p.next = node.next;
                }
            }
        }

        fn unlink(self: *Self, prev: ?*FreeNode, node: *FreeNode) void {
            if (prev) |p| {
                p.next = node.next;
            } else {
                self.head = node.next;
            }
            std.debug.assert(self.free_pages >= node.pages);
            self.free_pages -= node.pages;
        }

        pub fn alloc(self: *Self, len: usize, alignment: std.mem.Alignment) ?[*]u8 {
            const need_pages = pageCount(len) orelse return null;
            if (need_pages == 0) return null;
            const align_bytes = alignment.toByteUnits();
            const align_mask = align_bytes - 1;

            var best_prev: ?*FreeNode = null;
            var best: ?*FreeNode = null;
            var best_aligned_addr: usize = 0;
            var best_prefix_pages: usize = 0;

            var prev: ?*FreeNode = null;
            var curr = self.head;
            while (curr) |c| {
                const start_addr = @intFromPtr(c);
                if (std.math.add(usize, start_addr, align_mask)) |sum| {
                    const aligned_addr = sum & ~align_mask;
                    const prefix_pages = (aligned_addr - start_addr) / wasm_page;
                    const needed_total = std.math.add(usize, prefix_pages, need_pages) catch std.math.maxInt(usize);
                    if (c.pages >= needed_total) {
                        if (best == null or c.pages < best.?.pages) {
                            best_prev = prev;
                            best = c;
                            best_aligned_addr = aligned_addr;
                            best_prefix_pages = prefix_pages;
                        }
                    }
                } else |_| {}
                prev = c;
                curr = c.next;
            }

            if (best) |chosen| {
                const start_addr = @intFromPtr(chosen);
                const total_pages = chosen.pages;
                self.unlink(best_prev, chosen);
                if (best_prefix_pages > 0) {
                    self.insertFree(@ptrFromInt(start_addr), best_prefix_pages);
                }
                const suffix_pages = total_pages - best_prefix_pages - need_pages;
                if (suffix_pages > 0) {
                    const suffix_addr = best_aligned_addr + need_pages * wasm_page;
                    self.insertFree(@ptrFromInt(suffix_addr), suffix_pages);
                }
                self.live_pages += need_pages;
                return @ptrFromInt(best_aligned_addr);
            }

            if (align_bytes <= wasm_page) {
                if (self.head != null) {
                    var tail_prev: ?*FreeNode = null;
                    var tail = self.head.?;
                    while (tail.next) |next_node| {
                        tail_prev = tail;
                        tail = next_node;
                    }
                    const tail_addr = @intFromPtr(tail);
                    const tail_end = tail_addr + tail.pages * wasm_page;
                    if (tail_end == self.backend.end() and tail.pages < need_pages) {
                        const missing = need_pages - tail.pages;
                        const grown = self.backend.grow(missing) orelse return null;
                        if (@intFromPtr(grown) == tail_end) {
                            self.unlink(tail_prev, tail);
                            self.live_pages += need_pages;
                            return @ptrFromInt(tail_addr);
                        }
                        self.insertFree(grown, missing);
                    }
                }
                const grown = self.backend.grow(need_pages) orelse return null;
                self.live_pages += need_pages;
                return grown;
            }

            const extra_pages = (align_bytes / wasm_page) - 1;
            const total_pages = std.math.add(usize, need_pages, extra_pages) catch return null;
            const grown = self.backend.grow(total_pages) orelse return null;
            const start_addr = @intFromPtr(grown);
            const aligned_addr = std.mem.alignForward(usize, start_addr, align_bytes);
            const prefix_pages = (aligned_addr - start_addr) / wasm_page;
            const suffix_pages = total_pages - prefix_pages - need_pages;
            if (prefix_pages > 0) self.insertFree(grown, prefix_pages);
            if (suffix_pages > 0) self.insertFree(@ptrFromInt(aligned_addr + need_pages * wasm_page), suffix_pages);
            self.live_pages += need_pages;
            return @ptrFromInt(aligned_addr);
        }

        pub fn resize(self: *Self, memory: []u8, alignment: std.mem.Alignment, new_len: usize) bool {
            if (new_len < large) return false;
            const align_bytes = alignment.toByteUnits();
            if (@intFromPtr(memory.ptr) % align_bytes != 0) return false;
            const old_pages = pageCount(memory.len) orelse return false;
            const new_pages = pageCount(new_len) orelse return false;
            if (new_pages == old_pages) return true;
            if (new_pages < old_pages) {
                const released = old_pages - new_pages;
                std.debug.assert(self.live_pages >= released);
                self.live_pages -= released;
                self.insertFree(memory.ptr + new_pages * wasm_page, released);
                return true;
            }

            const need = new_pages - old_pages;
            const mem_end = @intFromPtr(memory.ptr) + old_pages * wasm_page;

            var prev: ?*FreeNode = null;
            var curr = self.head;
            while (curr) |c| {
                const c_addr = @intFromPtr(c);
                if (c_addr == mem_end) {
                    if (c.pages >= need) {
                        const rem = c.pages - need;
                        self.unlink(prev, c);
                        if (rem > 0) {
                            self.insertFree(@ptrFromInt(mem_end + need * wasm_page), rem);
                        }
                        self.live_pages += need;
                        return true;
                    }
                    const c_end = c_addr + c.pages * wasm_page;
                    if (c_end == self.backend.end()) {
                        const extra = need - c.pages;
                        const grown = self.backend.grow(extra) orelse return false;
                        if (@intFromPtr(grown) == c_end) {
                            self.unlink(prev, c);
                            self.live_pages += need;
                            return true;
                        }
                        self.insertFree(grown, extra);
                    }
                    return false;
                }
                if (c_addr > mem_end) break;
                prev = c;
                curr = c.next;
            }

            if (mem_end == self.backend.end()) {
                const grown = self.backend.grow(need) orelse return false;
                if (@intFromPtr(grown) == mem_end) {
                    self.live_pages += need;
                    return true;
                }
                self.insertFree(grown, need);
            }
            return false;
        }

        pub fn remap(self: *Self, memory: []u8, alignment: std.mem.Alignment, new_len: usize) ?[*]u8 {
            if (new_len < large) return null;
            if (self.resize(memory, alignment, new_len)) return memory.ptr;
            const next = self.alloc(new_len, alignment) orelse return null;
            const copy_len = @min(memory.len, new_len);
            @memcpy(next[0..copy_len], memory[0..copy_len]);
            self.free(memory);
            return next;
        }

        pub fn free(self: *Self, memory: []u8) void {
            const pages = pageCount(memory.len) orelse unreachable;
            if (pages == 0) return;
            std.debug.assert(self.live_pages >= pages);
            self.live_pages -= pages;
            self.insertFree(memory.ptr, pages);
        }

        pub fn freeBlockCount(self: *const Self) usize {
            var count: usize = 0;
            var curr = self.head;
            while (curr) |c| : (curr = c.next) count += 1;
            return count;
        }
    };
}

pub fn HybridAllocator(comptime Backend: type) type {
    return struct {
        const Self = @This();

        small: std.mem.Allocator,
        pool: LargePool(Backend) = .{},

        pub fn allocator(self: *Self) std.mem.Allocator {
            return .{ .ptr = self, .vtable = &vtable };
        }

        const vtable: std.mem.Allocator.VTable = .{
            .alloc = vAlloc,
            .resize = vResize,
            .remap = vRemap,
            .free = vFree,
        };

        fn vAlloc(ctx: *anyopaque, len: usize, alignment: std.mem.Alignment, at: usize) ?[*]u8 {
            const self: *Self = @ptrCast(@alignCast(ctx));
            if (len < large) return self.small.rawAlloc(len, alignment, at);
            return self.pool.alloc(len, alignment);
        }

        fn vResize(ctx: *anyopaque, memory: []u8, alignment: std.mem.Alignment, len: usize, at: usize) bool {
            const self: *Self = @ptrCast(@alignCast(ctx));
            if (memory.len < large) return len < large and self.small.rawResize(memory, alignment, len, at);
            return self.pool.resize(memory, alignment, len);
        }

        fn vRemap(ctx: *anyopaque, memory: []u8, alignment: std.mem.Alignment, len: usize, at: usize) ?[*]u8 {
            const self: *Self = @ptrCast(@alignCast(ctx));
            if (memory.len < large and len < large) return self.small.rawRemap(memory, alignment, len, at);
            if (memory.len >= large and len >= large) return self.pool.remap(memory, alignment, len);
            const next = vAlloc(ctx, len, alignment, at) orelse return null;
            const copy_len = @min(memory.len, len);
            @memcpy(next[0..copy_len], memory[0..copy_len]);
            vFree(ctx, memory, alignment, at);
            return next;
        }

        fn vFree(ctx: *anyopaque, memory: []u8, alignment: std.mem.Alignment, at: usize) void {
            const self: *Self = @ptrCast(@alignCast(ctx));
            if (memory.len < large) {
                self.small.rawFree(memory, alignment, at);
            } else {
                self.pool.free(memory);
            }
        }
    };
}

const is_wasm = builtin.cpu.arch == .wasm32;

pub const WasmBackend = struct {
    pub fn end(_: *const WasmBackend) usize {
        return @as(usize, @wasmMemorySize(0)) * wasm_page;
    }

    pub fn grow(_: *WasmBackend, pages: usize) ?[*]u8 {
        const grown = @wasmMemoryGrow(0, pages);
        if (grown < 0) return null;
        return @ptrFromInt(@as(usize, @intCast(grown)) * wasm_page);
    }
};

var wasm_pool: if (is_wasm) LargePool(WasmBackend) else void = if (is_wasm) .{} else {};

const tables: std.mem.Allocator.VTable = .{
    .alloc = tableAlloc,
    .resize = tableResize,
    .remap = tableRemap,
    .free = tableFree,
};

pub const allocator: std.mem.Allocator = if (is_wasm)
    .{ .ptr = undefined, .vtable = &tables }
else
    std.heap.page_allocator;

fn tableAlloc(_: *anyopaque, len: usize, alignment: std.mem.Alignment, at: usize) ?[*]u8 {
    if (comptime !is_wasm) return std.heap.page_allocator.rawAlloc(len, alignment, at);
    if (len < large) return std.heap.wasm_allocator.rawAlloc(len, alignment, at);
    return wasm_pool.alloc(len, alignment);
}

fn tableResize(_: *anyopaque, memory: []u8, alignment: std.mem.Alignment, len: usize, at: usize) bool {
    if (comptime !is_wasm) return std.heap.page_allocator.rawResize(memory, alignment, len, at);
    if (memory.len < large) return len < large and std.heap.wasm_allocator.rawResize(memory, alignment, len, at);
    return wasm_pool.resize(memory, alignment, len);
}

fn tableRemap(context: *anyopaque, memory: []u8, alignment: std.mem.Alignment, len: usize, at: usize) ?[*]u8 {
    if (comptime !is_wasm) return std.heap.page_allocator.rawRemap(memory, alignment, len, at);
    if (memory.len < large and len < large) return std.heap.wasm_allocator.rawRemap(memory, alignment, len, at);
    if (memory.len >= large and len >= large) return wasm_pool.remap(memory, alignment, len);
    const next = tableAlloc(context, len, alignment, at) orelse return null;
    const copy_len = @min(memory.len, len);
    @memcpy(next[0..copy_len], memory[0..copy_len]);
    tableFree(context, memory, alignment, at);
    return next;
}

fn tableFree(_: *anyopaque, memory: []u8, alignment: std.mem.Alignment, at: usize) void {
    if (comptime !is_wasm) {
        std.heap.page_allocator.rawFree(memory, alignment, at);
        return;
    }
    if (memory.len < large) {
        std.heap.wasm_allocator.rawFree(memory, alignment, at);
    } else {
        wasm_pool.free(memory);
    }
}

pub fn toNs(now_ms: f64) u64 {
    return @intFromFloat(@max(now_ms, 0) * std.time.ns_per_ms);
}

pub fn toMs(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / std.time.ns_per_ms;
}

const TestBackend = struct {
    arena: []align(wasm_page) u8 = &.{},
    used_pages: usize = 0,
    max_pages: usize = 0,
    grow_calls: usize = 0,

    fn init(backing: std.mem.Allocator, max_pages: usize) !TestBackend {
        const arena = try backing.alignedAlloc(u8, .fromByteUnits(wasm_page), max_pages * wasm_page);
        return .{ .arena = arena, .used_pages = 0, .max_pages = max_pages };
    }

    fn deinit(self: *TestBackend, backing: std.mem.Allocator) void {
        backing.free(self.arena);
        self.* = .{};
    }

    pub fn end(self: *const TestBackend) usize {
        return @intFromPtr(self.arena.ptr) + self.used_pages * wasm_page;
    }

    pub fn grow(self: *TestBackend, pages: usize) ?[*]u8 {
        if (self.used_pages + pages > self.max_pages) return null;
        const ptr = self.arena.ptr + self.used_pages * wasm_page;
        self.used_pages += pages;
        self.grow_calls += 1;
        return ptr;
    }
};

const mebibyte = 1024 * 1024;
