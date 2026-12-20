const std = @import("std");

const Allocator = std.mem.Allocator;

pub const min_alignment: u64 = 1;
pub const max_alignment: u64 = 2 * 1024 * 1024;
pub const min_slab_alignment: u64 = 4096;
pub const default_slab_bytes: u64 = 64 * 1024 * 1024;
pub const default_max_slabs: usize = 64;
pub const default_max_ranges: usize = 4096;
pub const default_max_allocations: usize = 4095;

pub const index_bits: u6 = 24;
pub const generation_bits: u6 = @intCast(64 - @as(comptime_int, index_bits));
pub const max_capacity: usize = @as(usize, 1) << index_bits;
pub const index_mask: u64 = (@as(u64, 1) << index_bits) - 1;
pub const max_generation: u64 = (@as(u64, 1) << generation_bits) - 1;
pub const invalid_index: u32 = std.math.maxInt(u32);

pub const PoolError = error{
    InvalidSize,
    InvalidAlignment,
    InvalidAllocation,
    InvalidSlab,
    CapacityExceeded,
    IdentityExhausted,
    Overflow,
    OutOfMemory,
};

pub const CapacityClass = enum {
    slabs,
    ranges,
    allocations,
};

pub const CapacityDetail = struct {
    class: CapacityClass,
    limit: usize,
    used: usize,
    requested: usize,
};

pub const Limits = struct {
    max_slabs: usize = default_max_slabs,
    max_ranges: usize = default_max_ranges,
    max_allocations: usize = default_max_allocations,
    default_slab_bytes: u64 = default_slab_bytes,
};

pub const Requirements = struct {
    pool_bytes: usize,
    slab_table_bytes: usize,
    range_pool_bytes: usize,
    allocation_table_bytes: usize,
    host_reserved_bytes: usize,
    driver_private_bytes: enum { unmeasured } = .unmeasured,
};

pub const Counter = struct {
    attempts: u64 = 0,
    successes: u64 = 0,
    partial_results: u64 = 0,
    failures: u64 = 0,
    releases: u64 = 0,
    rollbacks: u64 = 0,
    live: u64 = 0,
    peak: u64 = 0,
    requested_bytes: u64 = 0,
    successful_bytes: u64 = 0,
    live_bytes: u64 = 0,
    peak_bytes: u64 = 0,
};

pub const Observation = struct {
    overflow: bool = false,
    slabs: Counter = .{},
    suballocations: Counter = .{},
    requirement_bytes: u64 = 0,
    alignment_bytes: u64 = 0,
    capacity_refusals: u64 = 0,

    pub fn add(self: *Observation, value: *u64, amount: u64) void {
        const sum = @addWithOverflow(value.*, amount);
        if (sum[1] != 0) self.overflow = true;
        value.* = if (sum[1] != 0) std.math.maxInt(u64) else sum[0];
    }

    fn subtract(self: *Observation, value: *u64, amount: u64) void {
        if (amount > value.*) self.overflow = true;
        value.* -|= amount;
    }

    fn created(self: *Observation, counter: *Counter, bytes: u64) void {
        self.add(&counter.successes, 1);
        self.add(&counter.live, 1);
        self.add(&counter.successful_bytes, bytes);
        self.add(&counter.live_bytes, bytes);
        counter.peak = @max(counter.peak, counter.live);
        counter.peak_bytes = @max(counter.peak_bytes, counter.live_bytes);
    }

    fn released(self: *Observation, counter: *Counter, bytes: u64, rollback: bool) void {
        self.add(&counter.releases, 1);
        if (rollback) self.add(&counter.rollbacks, 1);
        self.subtract(&counter.live, 1);
        self.subtract(&counter.live_bytes, bytes);
    }

    pub fn suballocationAttempt(self: *Observation, size: u64, alignment: u64) void {
        self.add(&self.suballocations.attempts, 1);
        self.add(&self.suballocations.requested_bytes, size);
        self.add(&self.requirement_bytes, size);
        self.add(&self.alignment_bytes, alignment);
    }

    pub fn suballocationCreated(self: *Observation, size: u64) void {
        self.created(&self.suballocations, size);
    }

    pub fn suballocationFailure(self: *Observation, capacity_refusal: bool) void {
        self.add(&self.suballocations.failures, 1);
        if (capacity_refusal) self.add(&self.capacity_refusals, 1);
    }

    pub fn suballocationReleased(self: *Observation, size: u64) void {
        self.released(&self.suballocations, size, false);
    }

    pub fn slabAttempt(self: *Observation, size: u64) void {
        self.add(&self.slabs.attempts, 1);
        self.add(&self.slabs.requested_bytes, size);
    }

    pub fn slabCreated(self: *Observation, size: u64) void {
        self.created(&self.slabs, size);
    }

    pub fn slabFailure(self: *Observation) void {
        self.add(&self.slabs.failures, 1);
    }

    pub fn slabReleased(self: *Observation, size: u64, rollback: bool) void {
        self.released(&self.slabs, size, rollback);
    }
};

pub const RangeNode = struct {
    offset: u64 = 0,
    size: u64 = 0,
    next: u32 = invalid_index,
};

pub const Allocation = struct {
    id: u64,
    slab_index: u32,
    offset: u64,
    size: u64,
    gpu_address: u64,
};

pub const AllocationSlot = struct {
    occupied: bool = false,
    retired: bool = false,
    next_free: u32 = invalid_index,
    generation: u64 = 1,
    slab_index: u32 = 0,
    offset: u64 = 0,
    size: u64 = 0,
    gpu_address: u64 = 0,
};

pub fn SlabPool(comptime Backing: type) type {
    return struct {
        const Self = @This();

        pub const Context = Backing.Context;
        pub const BackingSlab = Backing.Slab;
        pub const Error = PoolError || Backing.Error;

        pub const SlabEntry = struct {
            occupied: bool = false,
            backing: BackingSlab = undefined,
            free_head: u32 = invalid_index,
            free_range_count: usize = 0,
            live_allocations: usize = 0,
            allocated_bytes: u64 = 0,
            next_free: u32 = invalid_index,
        };

        pub const Storage = struct {
            slabs: []SlabEntry,
            ranges: []RangeNode,
            allocations: []AllocationSlot,
        };

        allocator: ?Allocator = null,
        backing_ctx: *Context,
        limits: Limits,
        slabs: []SlabEntry = &.{},
        ranges: []RangeNode = &.{},
        allocations: []AllocationSlot = &.{},
        free_slab_head: u32 = invalid_index,
        free_range_head: u32 = invalid_index,
        free_alloc_head: u32 = invalid_index,
        live_slabs: usize = 0,
        used_ranges: usize = 0,
        live_allocations: usize = 0,
        retired_allocations: usize = 0,
        total_slab_bytes: u64 = 0,
        live_bytes: u64 = 0,
        capacity_detail: ?CapacityDetail = null,
        observation: Observation = .{},
        external_observer: ?*Observation = null,

        pub fn requirements(limits: Limits) error{ Overflow, CapacityExceeded }!Requirements {
            if (limits.max_slabs > max_capacity or
                limits.max_ranges > max_capacity or
                limits.max_allocations > max_capacity)
            {
                return error.CapacityExceeded;
            }
            const slab_table_bytes = try std.math.mul(usize, limits.max_slabs, @sizeOf(SlabEntry));
            const range_pool_bytes = try std.math.mul(usize, limits.max_ranges, @sizeOf(RangeNode));
            const allocation_table_bytes = try std.math.mul(usize, limits.max_allocations, @sizeOf(AllocationSlot));
            var host_reserved_bytes = try std.math.add(usize, @sizeOf(Self), slab_table_bytes);
            host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, range_pool_bytes);
            host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, allocation_table_bytes);
            return .{
                .pool_bytes = @sizeOf(Self),
                .slab_table_bytes = slab_table_bytes,
                .range_pool_bytes = range_pool_bytes,
                .allocation_table_bytes = allocation_table_bytes,
                .host_reserved_bytes = host_reserved_bytes,
            };
        }

        pub fn init(
            allocator: Allocator,
            backing_ctx: *Context,
            limits: Limits,
            observer: ?*Observation,
        ) PoolError!Self {
            _ = try requirements(limits);
            const slabs: []SlabEntry = if (limits.max_slabs != 0)
                allocator.alloc(SlabEntry, limits.max_slabs) catch return error.OutOfMemory
            else
                &.{};
            errdefer if (slabs.len != 0) allocator.free(slabs);

            const ranges: []RangeNode = if (limits.max_ranges != 0)
                allocator.alloc(RangeNode, limits.max_ranges) catch return error.OutOfMemory
            else
                &.{};
            errdefer if (ranges.len != 0) allocator.free(ranges);

            const allocations: []AllocationSlot = if (limits.max_allocations != 0)
                allocator.alloc(AllocationSlot, limits.max_allocations) catch return error.OutOfMemory
            else
                &.{};

            var self = Self{
                .allocator = allocator,
                .backing_ctx = backing_ctx,
                .limits = limits,
                .slabs = slabs,
                .ranges = ranges,
                .allocations = allocations,
                .external_observer = observer,
            };
            self.initTables();
            return self;
        }

        pub fn initBorrowed(
            backing_ctx: *Context,
            limits: Limits,
            storage: Storage,
            observer: ?*Observation,
        ) PoolError!Self {
            _ = try requirements(limits);
            if (storage.slabs.len < limits.max_slabs or
                storage.ranges.len < limits.max_ranges or
                storage.allocations.len < limits.max_allocations)
            {
                return error.CapacityExceeded;
            }
            var self = Self{
                .allocator = null,
                .backing_ctx = backing_ctx,
                .limits = limits,
                .slabs = storage.slabs[0..limits.max_slabs],
                .ranges = storage.ranges[0..limits.max_ranges],
                .allocations = storage.allocations[0..limits.max_allocations],
                .external_observer = observer,
            };
            self.initTables();
            return self;
        }

        pub fn deinit(self: *Self) void {
            for (self.slabs) |*slab_entry| {
                if (!slab_entry.occupied) continue;
                const slab_size = slab_entry.backing.size;
                Backing.freeSlab(self.backing_ctx, &slab_entry.backing);
                self.recordSlabReleased(slab_size, false);
                slab_entry.occupied = false;
            }
            if (self.allocator) |allocator| {
                if (self.slabs.len != 0) allocator.free(self.slabs);
                if (self.ranges.len != 0) allocator.free(self.ranges);
                if (self.allocations.len != 0) allocator.free(self.allocations);
            }
            self.* = undefined;
        }

        pub fn capacityFailure(self: *const Self) ?CapacityDetail {
            return self.capacity_detail;
        }

        pub fn stats(self: *const Self) Observation {
            return self.observation;
        }

        pub fn liveSlabs(self: *const Self) usize {
            return self.live_slabs;
        }

        pub fn liveAllocations(self: *const Self) usize {
            return self.live_allocations;
        }

        pub fn usedRanges(self: *const Self) usize {
            return self.used_ranges;
        }

        pub fn totalSlabBytes(self: *const Self) u64 {
            return self.total_slab_bytes;
        }

        pub fn liveBytes(self: *const Self) u64 {
            return self.live_bytes;
        }

        pub fn slabBacking(self: *const Self, slab_index: u32) ?*const BackingSlab {
            if (slab_index >= self.slabs.len) return null;
            const entry = &self.slabs[slab_index];
            if (!entry.occupied) return null;
            return &entry.backing;
        }

        pub fn slabBackingMut(self: *Self, slab_index: u32) ?*BackingSlab {
            if (slab_index >= self.slabs.len) return null;
            const entry = &self.slabs[slab_index];
            if (!entry.occupied) return null;
            return &entry.backing;
        }

        pub fn lookup(self: *const Self, id: u64) ?Allocation {
            const decoded = decodeId(id) orelse return null;
            if (decoded.index >= self.allocations.len) return null;
            const slot = &self.allocations[decoded.index];
            if (!slot.occupied or slot.generation != decoded.generation) return null;
            return .{
                .id = id,
                .slab_index = slot.slab_index,
                .offset = slot.offset,
                .size = slot.size,
                .gpu_address = slot.gpu_address,
            };
        }

        pub fn alloc(self: *Self, size: u64, alignment: u64) Error!Allocation {
            self.capacity_detail = null;
            self.recordSuballocAttempt(size, alignment);

            if (size == 0) {
                self.recordSuballocFailure(false);
                return error.InvalidSize;
            }
            if (alignment < min_alignment or alignment > max_alignment or !std.math.isPowerOfTwo(alignment)) {
                self.recordSuballocFailure(false);
                return error.InvalidAlignment;
            }

            try self.preflightAllocationSlot();
            if (self.live_allocations + self.live_slabs + 1 > self.limits.max_ranges) {
                self.capacity_detail = .{
                    .class = .ranges,
                    .limit = self.limits.max_ranges,
                    .used = self.live_allocations + self.live_slabs,
                    .requested = 1,
                };
                self.recordSuballocFailure(true);
                return error.CapacityExceeded;
            }

            for (self.slabs, 0..) |*slab_entry, slab_idx| {
                if (!slab_entry.occupied) continue;
                if (self.trySuballocateFromSlab(@intCast(slab_idx), size, alignment)) |allocation| {
                    return allocation;
                }
            }

            if (self.live_slabs >= self.limits.max_slabs or self.free_slab_head == invalid_index) {
                self.capacity_detail = .{
                    .class = .slabs,
                    .limit = self.limits.max_slabs,
                    .used = self.live_slabs,
                    .requested = 1,
                };
                self.recordSuballocFailure(true);
                return error.CapacityExceeded;
            }
            if (self.live_allocations + self.live_slabs + 2 > self.limits.max_ranges) {
                self.capacity_detail = .{
                    .class = .ranges,
                    .limit = self.limits.max_ranges,
                    .used = self.live_allocations + self.live_slabs,
                    .requested = 2,
                };
                self.recordSuballocFailure(true);
                return error.CapacityExceeded;
            }

            const slab_align = @max(alignment, min_slab_alignment);
            const min_size = @max(self.limits.default_slab_bytes, size);
            const slab_size = alignForward(min_size, slab_align) orelse {
                self.recordSuballocFailure(false);
                return error.Overflow;
            };

            self.recordSlabAttempt(slab_size);
            var backing_slab = Backing.allocSlab(self.backing_ctx, slab_size, slab_align) catch |err| {
                self.recordSlabFailure();
                self.recordSuballocFailure(false);
                return err;
            };

            const aligned_offset = validateBackingSlab(backing_slab, size, alignment) orelse {
                self.recordSlabCreated(backing_slab.size);
                Backing.freeSlab(self.backing_ctx, &backing_slab);
                self.recordSlabReleased(backing_slab.size, true);
                self.recordSuballocFailure(false);
                return error.InvalidSlab;
            };

            self.recordSlabCreated(backing_slab.size);
            const slab_idx = self.installNewSlab(backing_slab);
            const alloc_end = aligned_offset + size;
            const slab_entry = &self.slabs[slab_idx];

            const range_idx = self.popRangeNode();
            self.ranges[range_idx] = .{
                .offset = 0,
                .size = backing_slab.size,
                .next = invalid_index,
            };
            slab_entry.free_head = range_idx;
            slab_entry.free_range_count = 1;

            self.consumeRangeNode(slab_entry, invalid_index, range_idx, aligned_offset, alloc_end);
            const gpu_address = backing_slab.gpu_address + aligned_offset;
            return self.commitAllocation(slab_idx, aligned_offset, size, gpu_address);
        }

        pub fn free(self: *Self, allocation: Allocation) PoolError!void {
            const decoded = decodeId(allocation.id) orelse return error.InvalidAllocation;
            if (decoded.index >= self.allocations.len) return error.InvalidAllocation;
            const slot = &self.allocations[decoded.index];
            if (!slot.occupied or slot.generation != decoded.generation) return error.InvalidAllocation;
            if (slot.slab_index != allocation.slab_index or
                slot.offset != allocation.offset or
                slot.size != allocation.size or
                slot.gpu_address != allocation.gpu_address)
            {
                return error.InvalidAllocation;
            }
            if (slot.slab_index >= self.slabs.len) return error.InvalidAllocation;
            const slab_entry = &self.slabs[slot.slab_index];
            if (!slab_entry.occupied or slab_entry.live_allocations == 0) return error.InvalidAllocation;

            self.releaseRangeToSlab(slab_entry, slot.offset, slot.size);

            const released_size = slot.size;
            slot.occupied = false;
            slot.slab_index = 0;
            slot.offset = 0;
            slot.size = 0;
            slot.gpu_address = 0;
            if (slot.generation < max_generation) {
                slot.generation += 1;
                slot.next_free = self.free_alloc_head;
                self.free_alloc_head = @intCast(decoded.index);
            } else {
                slot.retired = true;
                slot.next_free = invalid_index;
                self.retired_allocations += 1;
            }

            slab_entry.live_allocations -= 1;
            slab_entry.allocated_bytes -= released_size;
            self.live_allocations -= 1;
            self.live_bytes -= released_size;
            self.recordSuballocReleased(released_size);
        }

        pub fn reclaimEmptySlabs(self: *Self) usize {
            var reclaimed: usize = 0;
            for (self.slabs, 0..) |*slab_entry, slab_idx| {
                if (!slab_entry.occupied or slab_entry.live_allocations != 0) continue;
                std.debug.assert(slab_entry.allocated_bytes == 0);
                std.debug.assert(slab_entry.free_range_count == 1);
                const head = slab_entry.free_head;
                std.debug.assert(head != invalid_index);
                std.debug.assert(self.ranges[head].offset == 0);
                std.debug.assert(self.ranges[head].size == slab_entry.backing.size);
                std.debug.assert(self.ranges[head].next == invalid_index);

                self.pushRangeNode(head);
                slab_entry.free_head = invalid_index;
                slab_entry.free_range_count = 0;

                const slab_size = slab_entry.backing.size;
                Backing.freeSlab(self.backing_ctx, &slab_entry.backing);
                self.recordSlabReleased(slab_size, false);

                slab_entry.occupied = false;
                slab_entry.backing = undefined;
                slab_entry.next_free = self.free_slab_head;
                self.free_slab_head = @intCast(slab_idx);
                self.live_slabs -= 1;
                self.total_slab_bytes -= slab_size;
                reclaimed += 1;
            }
            return reclaimed;
        }

        fn initTables(self: *Self) void {
            for (self.slabs, 0..) |*slab_entry, index| {
                slab_entry.* = .{
                    .occupied = false,
                    .backing = undefined,
                    .free_head = invalid_index,
                    .free_range_count = 0,
                    .live_allocations = 0,
                    .allocated_bytes = 0,
                    .next_free = if (index + 1 < self.slabs.len) @intCast(index + 1) else invalid_index,
                };
            }
            self.free_slab_head = if (self.slabs.len != 0) 0 else invalid_index;

            for (self.ranges, 0..) |*node, index| {
                node.* = .{
                    .offset = 0,
                    .size = 0,
                    .next = if (index + 1 < self.ranges.len) @intCast(index + 1) else invalid_index,
                };
            }
            self.free_range_head = if (self.ranges.len != 0) 0 else invalid_index;

            for (self.allocations, 0..) |*slot, index| {
                slot.* = .{
                    .occupied = false,
                    .retired = false,
                    .next_free = if (index + 1 < self.allocations.len) @intCast(index + 1) else invalid_index,
                    .generation = 1,
                };
            }
            self.free_alloc_head = if (self.allocations.len != 0) 0 else invalid_index;
        }

        fn preflightAllocationSlot(self: *Self) PoolError!void {
            if (self.free_alloc_head == invalid_index) {
                if (self.retired_allocations != 0 and self.live_allocations < self.limits.max_allocations) {
                    self.recordSuballocFailure(false);
                    return error.IdentityExhausted;
                }
                self.capacity_detail = .{
                    .class = .allocations,
                    .limit = self.limits.max_allocations,
                    .used = self.live_allocations,
                    .requested = 1,
                };
                self.recordSuballocFailure(true);
                return error.CapacityExceeded;
            }
        }

        fn trySuballocateFromSlab(self: *Self, slab_idx: u32, size: u64, alignment: u64) ?Allocation {
            const slab_entry = &self.slabs[slab_idx];
            if (slab_entry.backing.size - slab_entry.allocated_bytes < size) return null;

            var prev_idx: u32 = invalid_index;
            var curr_idx: u32 = slab_entry.free_head;
            while (curr_idx != invalid_index) {
                const node = self.ranges[curr_idx];
                const range_addr = std.math.add(u64, slab_entry.backing.gpu_address, node.offset) catch {
                    prev_idx = curr_idx;
                    curr_idx = node.next;
                    continue;
                };
                const aligned_addr = alignForward(range_addr, alignment) orelse {
                    prev_idx = curr_idx;
                    curr_idx = node.next;
                    continue;
                };
                const aligned_offset = aligned_addr - slab_entry.backing.gpu_address;
                const alloc_end = std.math.add(u64, aligned_offset, size) catch {
                    prev_idx = curr_idx;
                    curr_idx = node.next;
                    continue;
                };
                const node_end = node.offset + node.size;
                if (alloc_end <= node_end) {
                    self.consumeRangeNode(slab_entry, prev_idx, curr_idx, aligned_offset, alloc_end);
                    return self.commitAllocation(slab_idx, aligned_offset, size, aligned_addr);
                }
                prev_idx = curr_idx;
                curr_idx = node.next;
            }
            return null;
        }

        fn installNewSlab(self: *Self, backing_slab: BackingSlab) u32 {
            std.debug.assert(self.free_slab_head != invalid_index);
            const slab_idx = self.free_slab_head;
            const slab_entry = &self.slabs[slab_idx];
            self.free_slab_head = slab_entry.next_free;
            slab_entry.* = .{
                .occupied = true,
                .backing = backing_slab,
                .free_head = invalid_index,
                .free_range_count = 0,
                .live_allocations = 0,
                .allocated_bytes = 0,
                .next_free = invalid_index,
            };
            self.live_slabs += 1;
            self.total_slab_bytes += backing_slab.size;
            return slab_idx;
        }

        fn consumeRangeNode(
            self: *Self,
            slab_entry: *SlabEntry,
            prev_idx: u32,
            curr_idx: u32,
            aligned_offset: u64,
            alloc_end: u64,
        ) void {
            const node = &self.ranges[curr_idx];
            const node_end = node.offset + node.size;
            const has_prefix = aligned_offset > node.offset;
            const has_suffix = alloc_end < node_end;

            if (has_prefix and has_suffix) {
                const suffix_idx = self.popRangeNode();
                self.ranges[suffix_idx] = .{
                    .offset = alloc_end,
                    .size = node_end - alloc_end,
                    .next = node.next,
                };
                node.size = aligned_offset - node.offset;
                node.next = suffix_idx;
                slab_entry.free_range_count += 1;
            } else if (has_prefix) {
                node.size = aligned_offset - node.offset;
            } else if (has_suffix) {
                node.offset = alloc_end;
                node.size = node_end - alloc_end;
            } else {
                const next_idx = node.next;
                if (prev_idx == invalid_index) {
                    slab_entry.free_head = next_idx;
                } else {
                    self.ranges[prev_idx].next = next_idx;
                }
                self.pushRangeNode(curr_idx);
                slab_entry.free_range_count -= 1;
            }
        }

        fn releaseRangeToSlab(self: *Self, slab_entry: *SlabEntry, offset: u64, size: u64) void {
            const limit = offset + size;
            var prev_idx: u32 = invalid_index;
            var curr_idx: u32 = slab_entry.free_head;
            while (curr_idx != invalid_index and self.ranges[curr_idx].offset < offset) {
                prev_idx = curr_idx;
                curr_idx = self.ranges[curr_idx].next;
            }

            const merge_left = if (prev_idx != invalid_index) blk: {
                const left_end = self.ranges[prev_idx].offset + self.ranges[prev_idx].size;
                std.debug.assert(left_end <= offset);
                break :blk left_end == offset;
            } else false;

            const merge_right = if (curr_idx != invalid_index) blk: {
                const right_offset = self.ranges[curr_idx].offset;
                std.debug.assert(limit <= right_offset);
                break :blk limit == right_offset;
            } else false;

            if (merge_left and merge_right) {
                const right_node = self.ranges[curr_idx];
                self.ranges[prev_idx].size += size + right_node.size;
                self.ranges[prev_idx].next = right_node.next;
                self.pushRangeNode(curr_idx);
                slab_entry.free_range_count -= 1;
            } else if (merge_left) {
                self.ranges[prev_idx].size += size;
            } else if (merge_right) {
                self.ranges[curr_idx].offset = offset;
                self.ranges[curr_idx].size += size;
            } else {
                const new_idx = self.popRangeNode();
                self.ranges[new_idx] = .{
                    .offset = offset,
                    .size = size,
                    .next = curr_idx,
                };
                if (prev_idx == invalid_index) {
                    slab_entry.free_head = new_idx;
                } else {
                    self.ranges[prev_idx].next = new_idx;
                }
                slab_entry.free_range_count += 1;
            }
        }

        fn commitAllocation(
            self: *Self,
            slab_idx: u32,
            offset: u64,
            size: u64,
            gpu_address: u64,
        ) Allocation {
            std.debug.assert(self.free_alloc_head != invalid_index);
            const slot_idx: usize = self.free_alloc_head;
            const slot = &self.allocations[slot_idx];
            std.debug.assert(!slot.occupied and !slot.retired);
            self.free_alloc_head = slot.next_free;
            slot.next_free = invalid_index;
            slot.occupied = true;
            slot.slab_index = slab_idx;
            slot.offset = offset;
            slot.size = size;
            slot.gpu_address = gpu_address;

            const slab_entry = &self.slabs[slab_idx];
            slab_entry.live_allocations += 1;
            slab_entry.allocated_bytes += size;
            self.live_allocations += 1;
            self.live_bytes += size;
            std.debug.assert(self.used_ranges <= self.live_allocations + self.live_slabs);
            std.debug.assert(self.live_allocations + self.live_slabs <= self.limits.max_ranges);
            self.recordSuballocCreated(size);

            return .{
                .id = encodeId(slot.generation, slot_idx),
                .slab_index = slab_idx,
                .offset = offset,
                .size = size,
                .gpu_address = gpu_address,
            };
        }

        fn popRangeNode(self: *Self) u32 {
            std.debug.assert(self.free_range_head != invalid_index);
            const idx = self.free_range_head;
            self.free_range_head = self.ranges[idx].next;
            self.ranges[idx].next = invalid_index;
            self.used_ranges += 1;
            return idx;
        }

        fn pushRangeNode(self: *Self, idx: u32) void {
            std.debug.assert(self.used_ranges != 0);
            self.ranges[idx] = .{
                .offset = 0,
                .size = 0,
                .next = self.free_range_head,
            };
            self.free_range_head = idx;
            self.used_ranges -= 1;
        }

        fn validateBackingSlab(slab: BackingSlab, size: u64, alignment: u64) ?u64 {
            if (slab.size < size) return null;
            _ = std.math.add(u64, slab.gpu_address, slab.size) catch return null;
            const aligned_addr = alignForward(slab.gpu_address, alignment) orelse return null;
            const aligned_offset = aligned_addr - slab.gpu_address;
            const alloc_end = std.math.add(u64, aligned_offset, size) catch return null;
            if (alloc_end > slab.size) return null;
            return aligned_offset;
        }

        fn recordSuballocAttempt(self: *Self, size: u64, alignment: u64) void {
            self.observation.suballocationAttempt(size, alignment);
            if (self.external_observer) |obs| obs.suballocationAttempt(size, alignment);
        }

        fn recordSuballocCreated(self: *Self, size: u64) void {
            self.observation.suballocationCreated(size);
            if (self.external_observer) |obs| obs.suballocationCreated(size);
        }

        fn recordSuballocFailure(self: *Self, capacity_refusal: bool) void {
            self.observation.suballocationFailure(capacity_refusal);
            if (self.external_observer) |obs| obs.suballocationFailure(capacity_refusal);
        }

        fn recordSuballocReleased(self: *Self, size: u64) void {
            self.observation.suballocationReleased(size);
            if (self.external_observer) |obs| obs.suballocationReleased(size);
        }

        fn recordSlabAttempt(self: *Self, size: u64) void {
            self.observation.slabAttempt(size);
            if (self.external_observer) |obs| obs.slabAttempt(size);
        }

        fn recordSlabCreated(self: *Self, size: u64) void {
            self.observation.slabCreated(size);
            if (self.external_observer) |obs| obs.slabCreated(size);
        }

        fn recordSlabFailure(self: *Self) void {
            self.observation.slabFailure();
            if (self.external_observer) |obs| obs.slabFailure();
        }

        fn recordSlabReleased(self: *Self, size: u64, rollback: bool) void {
            self.observation.slabReleased(size, rollback);
            if (self.external_observer) |obs| obs.slabReleased(size, rollback);
        }
    };
}

fn alignForward(value: u64, alignment: u64) ?u64 {
    const mask = alignment - 1;
    const sum = std.math.add(u64, value, mask) catch return null;
    return sum & ~mask;
}

fn encodeId(generation: u64, index: usize) u64 {
    return (generation << index_bits) | @as(u64, @intCast(index));
}

const Decoded = struct {
    generation: u64,
    index: usize,
};

fn decodeId(id: u64) ?Decoded {
    const generation = id >> index_bits;
    if (generation == 0) return null;
    return .{
        .generation = generation,
        .index = @intCast(id & index_mask),
    };
}

const MockBacking = struct {
    pub const Error = error{OutOfDeviceMemory};

    pub const Slab = struct {
        gpu_address: u64,
        size: u64,
        tag: u64,
    };

    pub const Context = struct {
        next_address: u64 = 0x100_0000_0000,
        next_tag: u64 = 1,
        alloc_calls: usize = 0,
        free_calls: usize = 0,
        fail_after: usize = std.math.maxInt(usize),
        force_bad_slab: bool = false,
        misalign_offset: u64 = 0,
    };

    pub fn allocSlab(ctx: *Context, size: u64, alignment: u64) Error!Slab {
        ctx.alloc_calls += 1;
        if (ctx.alloc_calls > ctx.fail_after) return error.OutOfDeviceMemory;
        const base = alignForward(ctx.next_address, alignment) orelse return error.OutOfDeviceMemory;
        const addr = base + ctx.misalign_offset;
        const returned_size = if (ctx.force_bad_slab) size - 1 else size;
        ctx.next_address = addr + size + 0x10_0000;
        const tag = ctx.next_tag;
        ctx.next_tag += 1;
        return .{
            .gpu_address = addr,
            .size = returned_size,
            .tag = tag,
        };
    }

    pub fn freeSlab(ctx: *Context, slab: *Slab) void {
        ctx.free_calls += 1;
        slab.* = undefined;
    }
};

fn assertPoolInvariants(
    comptime Backing: type,
    pool: *const SlabPool(Backing),
    live_list: []const Allocation,
) !void {
    try std.testing.expectEqual(live_list.len, pool.liveAllocations());
    var counted_ranges: usize = 0;
    var counted_slabs: usize = 0;
    var counted_live_allocs: usize = 0;
    var counted_live_bytes: u64 = 0;
    var counted_slab_bytes: u64 = 0;

    for (pool.slabs) |slab_entry| {
        if (!slab_entry.occupied) continue;
        counted_slabs += 1;
        counted_slab_bytes += slab_entry.backing.size;
        counted_live_allocs += slab_entry.live_allocations;
        counted_live_bytes += slab_entry.allocated_bytes;

        var free_bytes: u64 = 0;
        var slab_ranges: usize = 0;
        var prev_end: u64 = 0;
        var first = true;
        var idx = slab_entry.free_head;
        while (idx != invalid_index) {
            const node = pool.ranges[idx];
            try std.testing.expect(node.size > 0);
            try std.testing.expect(node.offset + node.size <= slab_entry.backing.size);
            if (!first) {
                try std.testing.expect(node.offset > prev_end);
            }
            first = false;
            prev_end = node.offset + node.size;
            free_bytes += node.size;
            slab_ranges += 1;
            idx = node.next;
        }
        try std.testing.expectEqual(slab_entry.free_range_count, slab_ranges);
        try std.testing.expect(slab_ranges <= slab_entry.live_allocations + 1);
        try std.testing.expectEqual(slab_entry.backing.size, free_bytes + slab_entry.allocated_bytes);
        counted_ranges += slab_ranges;
    }

    try std.testing.expectEqual(pool.liveSlabs(), counted_slabs);
    try std.testing.expectEqual(pool.usedRanges(), counted_ranges);
    try std.testing.expectEqual(pool.liveAllocations(), counted_live_allocs);
    try std.testing.expectEqual(pool.liveBytes(), counted_live_bytes);
    try std.testing.expectEqual(pool.totalSlabBytes(), counted_slab_bytes);
    try std.testing.expect(pool.usedRanges() <= pool.liveAllocations() + pool.liveSlabs());
    try std.testing.expect(pool.liveAllocations() + pool.liveSlabs() <= pool.limits.max_ranges);

    const obs = pool.stats();
    try std.testing.expectEqual(@as(u64, counted_slabs), obs.slabs.live);
    try std.testing.expectEqual(counted_slab_bytes, obs.slabs.live_bytes);
    try std.testing.expectEqual(@as(u64, counted_live_allocs), obs.suballocations.live);
    try std.testing.expectEqual(counted_live_bytes, obs.suballocations.live_bytes);

    for (live_list, 0..) |a, i| {
        const looked = pool.lookup(a.id) orelse return error.TestUnexpectedResult;
        try std.testing.expectEqual(a, looked);
        const backing = pool.slabBacking(a.slab_index) orelse return error.TestUnexpectedResult;
        try std.testing.expectEqual(backing.gpu_address + a.offset, a.gpu_address);
        try std.testing.expect(a.offset + a.size <= backing.size);
        for (live_list[i + 1 ..]) |b| {
            if (a.slab_index != b.slab_index) continue;
            const disjoint = (a.offset + a.size <= b.offset) or (b.offset + b.size <= a.offset);
            try std.testing.expect(disjoint);
        }
    }
}
