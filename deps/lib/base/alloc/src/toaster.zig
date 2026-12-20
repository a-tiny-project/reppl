const std = @import("std");
const builtin = @import("builtin");
const alloc_phase = @import("alloc_phase");
const sys = @import("sys");

const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;
const Phase = alloc_phase.capacity.Phase;

pub const ToasterBudget = enum {
    tiny_256k,
    compact_1m,
    embedded_4m,
    toaster_8m,
    toaster_16m,
    toaster_32m,

    pub fn bytes(self: ToasterBudget) usize {
        return switch (self) {
            .tiny_256k => 256 * 1024,
            .compact_1m => 1 * 1024 * 1024,
            .embedded_4m => 4 * 1024 * 1024,
            .toaster_8m => 8 * 1024 * 1024,
            .toaster_16m => 16 * 1024 * 1024,
            .toaster_32m => 32 * 1024 * 1024,
        };
    }
};

pub const ToasterConfig = struct {
    max_bytes: ?usize = null,
    discard_retracted_pages: bool = false,
};

pub const ToasterStats = struct {
    capacity_bytes: usize,
    live_bytes: usize,
    used_bytes: usize,
    frontier_bytes: usize,
    high_water_live_bytes: usize,
    high_water_used_bytes: usize,
    live_allocations: usize,
    denied_allocations: u64,
    sealed_violations: u64,
};

const block_alignment: usize = 16;
const header_size: usize = 16;
const min_block_size: usize = 32;
const flag_used: usize = 1;
const flag_prev_used: usize = 2;
const size_mask: usize = ~@as(usize, block_alignment - 1);
const exact_bin_count: usize = 30;
const exact_max_bytes: usize = min_block_size + (exact_bin_count - 1) * block_alignment;
const bin_count: usize = 54;

const FreeNode = struct {
    size_and_flags: usize,
    prev: ?*FreeNode,
    next: ?*FreeNode,
};

comptime {
    std.debug.assert(@sizeOf(FreeNode) + @sizeOf(usize) <= min_block_size);
    std.debug.assert(exact_max_bytes == 496);
    std.debug.assert(bin_count <= 64);
}

pub const ToasterSlab = struct {
    base: usize = 0,
    end: usize = 0,
    frontier: usize = 0,
    bin_mask: u64 = 0,
    bins: [bin_count]?*FreeNode = @splat(null),
    live_bytes: usize = 0,
    used_bytes: usize = 0,
    high_water_live_bytes: usize = 0,
    high_water_used_bytes: usize = 0,
    live_allocations: usize = 0,
    denied_allocations: u64 = 0,
    sealed_violations: u64 = 0,
    phase: Phase = .initialization,
    discard_retracted_pages: bool = false,

    const Self = @This();

    pub fn init(backing: []u8) Self {
        return initWithConfig(backing, .{});
    }

    pub fn initWithConfig(backing: []u8, config: ToasterConfig) Self {
        var result: Self = undefined;
        result.initInPlaceWithConfig(backing, config);
        return result;
    }

    pub fn initInPlace(self: *Self, backing: []u8) void {
        self.initInPlaceWithConfig(backing, .{});
    }

    pub fn initInPlaceWithConfig(self: *Self, backing: []u8, config: ToasterConfig) void {
        const raw_start = @intFromPtr(backing.ptr);
        const capped_len = if (config.max_bytes) |limit| @min(backing.len, limit) else backing.len;
        const raw_end = raw_start + capped_len;
        const aligned_start = alignForwardChecked(raw_start, block_alignment) orelse raw_end;
        const aligned_end = std.mem.alignBackward(usize, raw_end, block_alignment);
        const usable_start = if (aligned_start < aligned_end) aligned_start else aligned_end;

        self.base = usable_start;
        self.end = aligned_end;
        self.frontier = usable_start;
        self.bin_mask = 0;
        self.bins = @splat(null);
        self.live_bytes = 0;
        self.used_bytes = 0;
        self.high_water_live_bytes = 0;
        self.high_water_used_bytes = 0;
        self.live_allocations = 0;
        self.denied_allocations = 0;
        self.sealed_violations = 0;
        self.phase = .initialization;
        self.discard_retracted_pages = config.discard_retracted_pages;
    }

    pub fn seal(self: *Self) void {
        if (comptime @hasDecl(builtin, "choir_discipline")) {
            builtin.choir_discipline.phase(0, .steady);
        }
        std.debug.assert(self.phase == .initialization);
        self.phase = .steady;
    }

    pub fn beginTeardown(self: *Self) void {
        if (comptime @hasDecl(builtin, "choir_discipline")) {
            builtin.choir_discipline.phase(0, .teardown);
        }
        std.debug.assert(self.phase != .teardown);
        self.phase = .teardown;
    }

    pub fn reset(self: *Self) void {
        if (self.discard_retracted_pages and self.frontier > self.base) {
            discardRange(self.base, self.frontier);
        }
        self.frontier = self.base;
        self.bin_mask = 0;
        self.bins = @splat(null);
        self.live_bytes = 0;
        self.used_bytes = 0;
        self.live_allocations = 0;
        self.phase = .initialization;
    }

    pub fn capacityBytes(self: *const Self) usize {
        return self.end - self.base;
    }

    pub fn stats(self: *const Self) ToasterStats {
        return .{
            .capacity_bytes = self.end - self.base,
            .live_bytes = self.live_bytes,
            .used_bytes = self.used_bytes,
            .frontier_bytes = self.frontier - self.base,
            .high_water_live_bytes = self.high_water_live_bytes,
            .high_water_used_bytes = self.high_water_used_bytes,
            .live_allocations = self.live_allocations,
            .denied_allocations = self.denied_allocations,
            .sealed_violations = self.sealed_violations,
        };
    }

    pub fn owns(self: *const Self, memory: []const u8) bool {
        const address = @intFromPtr(memory.ptr);
        return address >= self.base and address <= self.frontier and memory.len <= self.frontier - address;
    }

    pub fn allocateRaw(self: *Self, len: usize, alignment: Alignment) ?[*]u8 {
        std.debug.assert(len > 0);
        if (self.phase != .initialization) {
            self.sealed_violations +|= 1;
            self.denied_allocations +|= 1;
            return null;
        }
        const align_bytes = alignment.toByteUnits();
        if (self.allocFromBins(len, align_bytes)) |ptr| return ptr;
        if (self.allocFromWilderness(len, align_bytes)) |ptr| return ptr;
        self.denied_allocations +|= 1;
        return null;
    }

    pub fn resizeRaw(self: *Self, memory: []u8, alignment: Alignment, new_len: usize) bool {
        _ = alignment;
        std.debug.assert(memory.len > 0);
        std.debug.assert(new_len > 0);
        if (self.phase != .initialization) {
            self.sealed_violations +|= 1;
            return false;
        }
        const payload = @intFromPtr(memory.ptr);
        const back_offset = readBackOffset(payload);
        const hdr = payload - back_offset;
        std.debug.assert(hdr >= self.base and hdr < self.frontier);
        const word = readHeaderWord(hdr);
        std.debug.assert(word & flag_used != 0);
        const block_size = word & size_mask;
        const prev_used = word & flag_prev_used;

        const payload_end = std.math.add(usize, payload, new_len) catch return false;
        const aligned_end = alignForwardChecked(payload_end, block_alignment) orelse return false;
        const needed = @max(aligned_end - hdr, min_block_size);

        if (needed <= block_size) {
            const remainder = block_size - needed;
            if (remainder >= min_block_size) {
                writeHeaderWord(hdr, needed | flag_used | prev_used);
                self.used_bytes -= remainder;
                const tail_hdr = hdr + needed;
                if (hdr + block_size == self.frontier) {
                    const previous_frontier = self.frontier;
                    self.frontier = tail_hdr;
                    if (self.discard_retracted_pages) discardRange(self.frontier, previous_frontier);
                } else {
                    self.releaseInteriorFree(tail_hdr, remainder, true);
                }
            }
            self.live_bytes = self.live_bytes - memory.len + new_len;
            self.high_water_live_bytes = @max(self.high_water_live_bytes, self.live_bytes);
            return true;
        }

        const block_end = hdr + block_size;
        if (block_end == self.frontier) {
            if (needed > self.end - hdr) return false;
            const growth = needed - block_size;
            self.frontier = hdr + needed;
            writeHeaderWord(hdr, needed | flag_used | prev_used);
            self.used_bytes += growth;
            self.high_water_used_bytes = @max(self.high_water_used_bytes, self.used_bytes);
            self.live_bytes = self.live_bytes - memory.len + new_len;
            self.high_water_live_bytes = @max(self.high_water_live_bytes, self.live_bytes);
            return true;
        }

        const next_word = readHeaderWord(block_end);
        if (next_word & flag_used != 0) return false;
        const next_size = next_word & size_mask;
        const combined = block_size + next_size;
        if (combined < needed) return false;

        self.unlinkFree(block_end, next_size);
        const remainder = combined - needed;
        if (remainder >= min_block_size) {
            writeHeaderWord(hdr, needed | flag_used | prev_used);
            self.used_bytes += needed - block_size;
            self.releaseInteriorFree(hdr + needed, remainder, true);
        } else {
            writeHeaderWord(hdr, combined | flag_used | prev_used);
            self.used_bytes += next_size;
            const after = hdr + combined;
            if (after < self.frontier) {
                writeHeaderWord(after, readHeaderWord(after) | flag_prev_used);
            }
        }
        self.high_water_used_bytes = @max(self.high_water_used_bytes, self.used_bytes);
        self.live_bytes = self.live_bytes - memory.len + new_len;
        self.high_water_live_bytes = @max(self.high_water_live_bytes, self.live_bytes);
        return true;
    }

    pub fn remapRaw(self: *Self, memory: []u8, alignment: Alignment, new_len: usize) ?[*]u8 {
        if (self.phase != .initialization) {
            self.sealed_violations +|= 1;
            self.denied_allocations +|= 1;
            return null;
        }
        if (self.resizeRaw(memory, alignment, new_len)) return memory.ptr;
        const fresh = self.allocateRaw(new_len, alignment) orelse return null;
        const copy_len = @min(memory.len, new_len);
        @memcpy(fresh[0..copy_len], memory[0..copy_len]);
        self.freeRaw(memory, alignment);
        return fresh;
    }

    pub fn freeRaw(self: *Self, memory: []u8, alignment: Alignment) void {
        _ = alignment;
        std.debug.assert(memory.len > 0);
        if (self.phase == .steady) {
            self.sealed_violations +|= 1;
            return;
        }
        const payload = @intFromPtr(memory.ptr);
        const back_offset = readBackOffset(payload);
        var hdr = payload - back_offset;
        std.debug.assert(hdr >= self.base and hdr < self.frontier);
        const word = readHeaderWord(hdr);
        std.debug.assert(word & flag_used != 0);
        var block_size = word & size_mask;
        var prev_used = (word & flag_prev_used) != 0;

        std.debug.assert(self.live_bytes >= memory.len);
        std.debug.assert(self.used_bytes >= block_size);
        std.debug.assert(self.live_allocations > 0);
        self.live_bytes -= memory.len;
        self.used_bytes -= block_size;
        self.live_allocations -= 1;

        if (!prev_used) {
            std.debug.assert(hdr > self.base);
            const prev_size = readFooter(hdr);
            const prev_hdr = hdr - prev_size;
            const prev_word = readHeaderWord(prev_hdr);
            std.debug.assert(prev_word & flag_used == 0);
            std.debug.assert((prev_word & size_mask) == prev_size);
            self.unlinkFree(prev_hdr, prev_size);
            hdr = prev_hdr;
            block_size += prev_size;
            prev_used = (prev_word & flag_prev_used) != 0;
        }

        if (hdr + block_size == self.frontier) {
            const previous_frontier = self.frontier;
            self.frontier = hdr;
            if (self.discard_retracted_pages) discardRange(self.frontier, previous_frontier);
            return;
        }

        self.releaseInteriorFree(hdr, block_size, prev_used);
    }

    fn allocFromBins(self: *Self, len: usize, align_bytes: usize) ?[*]u8 {
        if (self.bin_mask == 0) return null;
        const min_needed = @max(
            alignForwardChecked(std.math.add(usize, header_size, len) catch return null, block_alignment) orelse return null,
            min_block_size,
        );
        const start_bin: u6 = @intCast(binIndex(min_needed));
        var mask = self.bin_mask & (~@as(u64, 0) << start_bin);
        while (mask != 0) {
            const idx: usize = @ctz(mask);
            mask &= mask - 1;
            var node = self.bins[idx];
            while (node) |candidate| : (node = candidate.next) {
                const hdr = @intFromPtr(candidate);
                const word = candidate.size_and_flags;
                const block_size = word & size_mask;
                const layout = layoutAt(hdr, len, align_bytes) orelse continue;
                if (layout.total_size > block_size) continue;
                return self.takeFreeBlock(hdr, word, block_size, len, layout);
            }
        }
        return null;
    }

    fn allocFromWilderness(self: *Self, len: usize, align_bytes: usize) ?[*]u8 {
        const hdr = self.frontier;
        const layout = layoutAt(hdr, len, align_bytes) orelse return null;
        if (layout.total_size > self.end - hdr) return null;

        var used_hdr = hdr;
        var used_size = layout.total_size;
        const prefix_end = layout.payload - header_size;
        if (prefix_end >= hdr + min_block_size) {
            const prefix_size = prefix_end - hdr;
            used_hdr = prefix_end;
            used_size = layout.total_size - prefix_size;
            self.frontier = hdr + layout.total_size;
            writeHeaderWord(used_hdr, used_size | flag_used);
            writeBackOffset(layout.payload, layout.payload - used_hdr);
            self.insertFreeBlock(hdr, prefix_size, true);
        } else {
            self.frontier = hdr + layout.total_size;
            writeHeaderWord(used_hdr, used_size | flag_used | flag_prev_used);
            writeBackOffset(layout.payload, layout.payload - used_hdr);
        }

        self.live_bytes += len;
        self.used_bytes += used_size;
        self.live_allocations += 1;
        self.high_water_live_bytes = @max(self.high_water_live_bytes, self.live_bytes);
        self.high_water_used_bytes = @max(self.high_water_used_bytes, self.used_bytes);
        return @ptrFromInt(layout.payload);
    }

    fn takeFreeBlock(
        self: *Self,
        hdr: usize,
        word: usize,
        block_size: usize,
        len: usize,
        layout: BlockLayout,
    ) [*]u8 {
        self.unlinkFree(hdr, block_size);
        const orig_prev_used = (word & flag_prev_used) != 0;

        var used_hdr = hdr;
        var used_size = block_size;
        var used_prev_used = orig_prev_used;

        const prefix_end = layout.payload - header_size;
        if (prefix_end >= hdr + min_block_size) {
            const prefix_size = prefix_end - hdr;
            self.insertFreeBlock(hdr, prefix_size, orig_prev_used);
            used_hdr = prefix_end;
            used_size = block_size - prefix_size;
            used_prev_used = false;
        }

        const needed_from_used = (hdr + layout.total_size) - used_hdr;
        const tail_size = used_size - needed_from_used;
        if (tail_size >= min_block_size) {
            const tail_hdr = used_hdr + needed_from_used;
            used_size = needed_from_used;
            self.insertFreeBlock(tail_hdr, tail_size, true);
            const after_tail = tail_hdr + tail_size;
            if (after_tail < self.frontier) {
                writeHeaderWord(after_tail, readHeaderWord(after_tail) & ~flag_prev_used);
            }
        } else {
            const after_block = used_hdr + used_size;
            if (after_block < self.frontier) {
                writeHeaderWord(after_block, readHeaderWord(after_block) | flag_prev_used);
            }
        }

        const prev_flag: usize = if (used_prev_used) flag_prev_used else 0;
        writeHeaderWord(used_hdr, used_size | flag_used | prev_flag);
        writeBackOffset(layout.payload, layout.payload - used_hdr);

        self.live_bytes += len;
        self.used_bytes += used_size;
        self.live_allocations += 1;
        self.high_water_live_bytes = @max(self.high_water_live_bytes, self.live_bytes);
        self.high_water_used_bytes = @max(self.high_water_used_bytes, self.used_bytes);
        return @ptrFromInt(layout.payload);
    }

    fn releaseInteriorFree(self: *Self, hdr: usize, initial_size: usize, prev_used: bool) void {
        var block_size = initial_size;
        const next_hdr = hdr + block_size;
        std.debug.assert(next_hdr < self.frontier);
        const next_word = readHeaderWord(next_hdr);
        if (next_word & flag_used == 0) {
            const next_size = next_word & size_mask;
            self.unlinkFree(next_hdr, next_size);
            block_size += next_size;
        }
        const after = hdr + block_size;
        if (after == self.frontier) {
            const previous_frontier = self.frontier;
            self.frontier = hdr;
            if (self.discard_retracted_pages) discardRange(self.frontier, previous_frontier);
            return;
        }
        self.insertFreeBlock(hdr, block_size, prev_used);
        writeHeaderWord(after, readHeaderWord(after) & ~flag_prev_used);
    }

    fn insertFreeBlock(self: *Self, hdr: usize, block_size: usize, prev_used: bool) void {
        std.debug.assert(block_size >= min_block_size);
        std.debug.assert(block_size % block_alignment == 0);
        const prev_flag: usize = if (prev_used) flag_prev_used else 0;
        const node: *FreeNode = @ptrFromInt(hdr);
        const idx = binIndex(block_size);
        const head = self.bins[idx];
        node.* = .{
            .size_and_flags = block_size | prev_flag,
            .prev = null,
            .next = head,
        };
        if (head) |existing| existing.prev = node;
        self.bins[idx] = node;
        self.bin_mask |= @as(u64, 1) << @as(u6, @intCast(idx));
        writeFooter(hdr + block_size, block_size);
    }

    fn unlinkFree(self: *Self, hdr: usize, block_size: usize) void {
        const node: *FreeNode = @ptrFromInt(hdr);
        const idx = binIndex(block_size);
        if (node.prev) |prev| {
            prev.next = node.next;
        } else {
            std.debug.assert(self.bins[idx] == node);
            self.bins[idx] = node.next;
            if (node.next == null) {
                self.bin_mask &= ~(@as(u64, 1) << @as(u6, @intCast(idx)));
            }
        }
        if (node.next) |next| {
            next.prev = node.prev;
        }
    }
};

pub const ToasterAllocator = struct {
    slab: ToasterSlab = .{},

    const Self = @This();

    pub fn init(backing: []u8) Self {
        return .{ .slab = ToasterSlab.init(backing) };
    }

    pub fn initWithConfig(backing: []u8, config: ToasterConfig) Self {
        return .{ .slab = ToasterSlab.initWithConfig(backing, config) };
    }

    pub fn initInPlace(self: *Self, backing: []u8) void {
        self.slab.initInPlace(backing);
    }

    pub fn initInPlaceWithConfig(self: *Self, backing: []u8, config: ToasterConfig) void {
        self.slab.initInPlaceWithConfig(backing, config);
    }

    pub fn allocator(self: *Self) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    pub fn seal(self: *Self) void {
        self.slab.seal();
    }

    pub fn beginTeardown(self: *Self) void {
        self.slab.beginTeardown();
    }

    pub fn reset(self: *Self) void {
        self.slab.reset();
    }

    pub fn capacityBytes(self: *const Self) usize {
        return self.slab.capacityBytes();
    }

    pub fn stats(self: *const Self) ToasterStats {
        return self.slab.stats();
    }

    pub fn owns(self: *const Self, memory: []const u8) bool {
        return self.slab.owns(memory);
    }

    const vtable: Allocator.VTable = .{
        .alloc = rawAlloc,
        .resize = rawResize,
        .remap = rawRemap,
        .free = rawFree,
    };

    fn rawAlloc(
        context: *anyopaque,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        _ = return_address;
        const self: *Self = @ptrCast(@alignCast(context));
        return self.slab.allocateRaw(len, alignment);
    }

    fn rawResize(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        _ = return_address;
        const self: *Self = @ptrCast(@alignCast(context));
        return self.slab.resizeRaw(memory, alignment, new_len);
    }

    fn rawRemap(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        _ = return_address;
        const self: *Self = @ptrCast(@alignCast(context));
        return self.slab.remapRaw(memory, alignment, new_len);
    }

    fn rawFree(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        return_address: usize,
    ) void {
        _ = return_address;
        const self: *Self = @ptrCast(@alignCast(context));
        self.slab.freeRaw(memory, alignment);
    }
};

pub fn StaticToaster(comptime capacity_bytes: usize) type {
    comptime {
        std.debug.assert(capacity_bytes >= min_block_size);
    }
    return struct {
        storage: [capacity_bytes]u8 align(block_alignment) = undefined,
        inner: ToasterAllocator = .{},

        const Self = @This();

        pub fn initInPlace(self: *Self) void {
            self.inner.initInPlace(&self.storage);
        }

        pub fn initInPlaceWithConfig(self: *Self, config: ToasterConfig) void {
            self.inner.initInPlaceWithConfig(&self.storage, config);
        }

        pub fn allocator(self: *Self) Allocator {
            return self.inner.allocator();
        }

        pub fn seal(self: *Self) void {
            self.inner.seal();
        }

        pub fn beginTeardown(self: *Self) void {
            self.inner.beginTeardown();
        }

        pub fn reset(self: *Self) void {
            self.inner.reset();
        }

        pub fn stats(self: *const Self) ToasterStats {
            return self.inner.stats();
        }
    };
}

pub const ToasterStorageOwner = struct {
    phase: Phase,
    capacity: Capacity,
    storage: []align(block_alignment) u8,
    slab: ToasterSlab,

    pub const Limits = struct {
        bytes: usize,
    };

    pub const Capacity = struct {
        bytes: usize,

        pub const DeriveError = error{InvalidLimit};

        pub fn derive(limits: Limits) DeriveError!Capacity {
            if (limits.bytes < min_block_size) return error.InvalidLimit;
            if (limits.bytes % block_alignment != 0) return error.InvalidLimit;
            if (limits.bytes > ToasterBudget.toaster_32m.bytes()) return error.InvalidLimit;
            return .{ .bytes = limits.bytes };
        }
    };

    pub const Exhaustion = error{ToasterStorageFull};
    pub const InitError = Allocator.Error || Capacity.DeriveError;

    pub const claim: alloc_phase.capacity.Declaration = .{
        .source = .{
            .id = "alloc.toaster_storage",
            .kind = .phase_static,
            .limit_source = .caller,
            .storage = .{
                .covered = &.{.{
                    .id = "static_slab",
                    .lifetime = .steady,
                    .detail = "one bounded fixed backing slice serving coalescing blocks with zero growable heap",
                }},
                .excluded = &.{
                    "caller payload data stored inside acquired blocks",
                    "allocations rejected once the fixed backing slice is exhausted or sealed",
                },
            },
            .capacity = .{
                .inputs = &.{
                    alloc_phase.capacity.bindInput(Limits, "bytes", "bytes"),
                },
                .nodes = &.{
                    .{ .input = 0 },
                },
                .assertions = &.{.{
                    .scope = .closure_total,
                    .measure = .retained,
                    .relation = .exact,
                    .expression = 0,
                }},
            },
            .overload = .{
                .kind = .reject_before_mutation,
                .detail = "an exhausted or sealed toaster storage owner refuses allocation before mutating live blocks",
            },
            .risks = .{
                .transitive = .{
                    .status = .excluded,
                    .detail = "steady operations take no allocator and make no heap or OS calls",
                },
                .foreign = .{
                    .status = .excluded,
                    .detail = "acquired slices are exclusively owned by the caller until released",
                },
            },
            .obligations = &.{
                .{ .key = "toaster_storage_capacity", .role = .capacity_model },
                .{ .key = "toaster_storage_exhaustion", .role = .overload },
                .{ .key = "toaster_storage_seal", .role = .seal },
                .{ .key = "toaster_storage_teardown", .role = .teardown },
            },
            .stack_budget = 4096,
            .demand_budget = 64 * 1024,
        },
        .bindings = .{
            .owner = @This(),
            .seal = .{
                .family = alloc_phase.capacity.selector(@This().activate),
                .premise = .{
                    .class = .checked_semantic_fact,
                    .authority = .checker,
                },
            },
            .teardown = .{
                .family = alloc_phase.capacity.selector(@This().deinit),
                .premise = .{
                    .class = .checked_semantic_fact,
                    .authority = .checker,
                },
            },
        },
    };

    pub fn init(allocator: Allocator, limits: Limits) InitError!ToasterStorageOwner {
        const capacity = try Capacity.derive(limits);
        const storage = try allocator.alignedAlloc(u8, .fromByteUnits(block_alignment), capacity.bytes);
        var slab: ToasterSlab = undefined;
        slab.initInPlace(storage);
        return .{
            .phase = .initialization,
            .capacity = capacity,
            .storage = storage,
            .slab = slab,
        };
    }

    pub fn initSlice(self: *ToasterStorageOwner, len: usize) Exhaustion![]u8 {
        std.debug.assert(self.phase == .initialization);
        const raw = self.slab.allocateRaw(len, .@"16") orelse
            return error.ToasterStorageFull;
        return raw[0..len];
    }

    pub fn activate(self: *ToasterStorageOwner) void {
        std.debug.assert(self.phase == .initialization);
        self.phase = .steady;
        self.slab.seal();
    }

    pub fn steadyAllocate(self: *ToasterStorageOwner, len: usize) Exhaustion![]u8 {
        std.debug.assert(self.phase == .steady);
        const raw = self.slab.allocateRaw(len, .@"16") orelse
            return error.ToasterStorageFull;
        return raw[0..len];
    }

    pub fn deinit(self: *ToasterStorageOwner, allocator: Allocator) void {
        std.debug.assert(self.phase != .teardown);
        self.phase = .teardown;
        self.slab.beginTeardown();
        allocator.free(self.storage);
        self.storage = &.{};
    }
};

comptime {
    alloc_phase.capacity.requireAllocatorRejectingOwnerShape(ToasterStorageOwner);
}

const BlockLayout = struct {
    payload: usize,
    total_size: usize,
};

fn layoutAt(hdr: usize, len: usize, align_bytes: usize) ?BlockLayout {
    const eff_align = @max(align_bytes, block_alignment);
    const min_payload = std.math.add(usize, hdr, header_size) catch return null;
    const payload = alignForwardChecked(min_payload, eff_align) orelse return null;
    const payload_end = std.math.add(usize, payload, len) catch return null;
    const aligned_end = alignForwardChecked(payload_end, block_alignment) orelse return null;
    const total_size = @max(aligned_end - hdr, min_block_size);
    return .{ .payload = payload, .total_size = total_size };
}

fn binIndex(size: usize) usize {
    std.debug.assert(size >= min_block_size);
    if (size <= exact_max_bytes) return (size - min_block_size) / block_alignment;
    const msb: usize = (@bitSizeOf(usize) - 1) - @clz(size);
    std.debug.assert(msb >= 9);
    return @min(exact_bin_count + (msb - 9), bin_count - 1);
}

fn alignForwardChecked(value: usize, alignment: usize) ?usize {
    std.debug.assert(std.math.isPowerOfTwo(alignment));
    const mask = alignment - 1;
    const added = std.math.add(usize, value, mask) catch return null;
    return added & ~mask;
}

fn readHeaderWord(hdr: usize) usize {
    return @as(*const usize, @ptrFromInt(hdr)).*;
}

fn writeHeaderWord(hdr: usize, word: usize) void {
    @as(*usize, @ptrFromInt(hdr)).* = word;
}

fn readBackOffset(payload: usize) usize {
    return @as(*const usize, @ptrFromInt(payload - @sizeOf(usize))).*;
}

fn writeBackOffset(payload: usize, offset: usize) void {
    @as(*usize, @ptrFromInt(payload - @sizeOf(usize))).* = offset;
}

fn readFooter(next_hdr: usize) usize {
    return @as(*const usize, @ptrFromInt(next_hdr - @sizeOf(usize))).*;
}

fn writeFooter(next_hdr: usize, size: usize) void {
    @as(*usize, @ptrFromInt(next_hdr - @sizeOf(usize))).* = size;
}

fn discardRange(start: usize, end: usize) void {
    if (comptime builtin.cpu.arch.isWasm() or builtin.os.tag == .freestanding) return;
    const os_page = sys.memory.pageSize();
    const aligned_start = std.mem.alignForward(usize, start, os_page);
    const aligned_end = std.mem.alignBackward(usize, end, os_page);
    if (aligned_end <= aligned_start) return;
    const ptr: [*]align(std.heap.page_size_min) u8 = @ptrFromInt(aligned_start);
    sys.memory.discardToZero(ptr[0 .. aligned_end - aligned_start]) catch {};
}
