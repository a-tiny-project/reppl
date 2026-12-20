const std = @import("std");

const Allocator = std.mem.Allocator;

pub const index_bits: u6 = 24;
pub const generation_bits: u6 = @intCast(64 - @as(comptime_int, index_bits));
pub const namespace_bits: u6 = 8;
pub const namespaced_generation_bits: u6 = @intCast(64 - @as(comptime_int, index_bits) - @as(comptime_int, namespace_bits));
pub const max_capacity: usize = @as(usize, 1) << index_bits;
pub const index_mask: u64 = (@as(u64, 1) << index_bits) - 1;
pub const max_generation: u64 = (@as(u64, 1) << generation_bits) - 1;
pub const max_namespaced_generation: u64 = (@as(u64, 1) << namespaced_generation_bits) - 1;
pub const invalid_index: u32 = std.math.maxInt(u32);

pub fn ObjectTable(comptime T: type) type {
    return Table(T, null);
}

pub fn NamespacedObjectTable(comptime T: type, comptime namespace: u8) type {
    return Table(T, namespace);
}

fn Table(comptime T: type, comptime namespace: ?u8) type {
    const max_gen: u64 = if (namespace != null) max_namespaced_generation else max_generation;
    const ns_shift: u6 = @intCast(64 - @as(comptime_int, namespace_bits));

    return struct {
        const Self = @This();

        pub const Slot = struct {
            occupied: bool = false,
            retired: bool = false,
            next_free: u32 = invalid_index,
            generation: u64 = 1,
            value: T = undefined,
        };

        pub const Iterator = struct {
            slots: []Slot,
            index: usize = 0,

            pub fn next(self: *Iterator) ?*T {
                while (self.index < self.slots.len) {
                    const slot = &self.slots[self.index];
                    self.index += 1;
                    if (slot.occupied) return &slot.value;
                }
                return null;
            }
        };

        slots: []Slot = &.{},
        free_head: u32 = invalid_index,
        used: usize = 0,
        retired_count: usize = 0,
        owns_slots: bool = false,

        pub fn slotBytes(max_objects: usize) error{ Overflow, CapacityExceeded }!usize {
            if (max_objects > max_capacity) return error.CapacityExceeded;
            return std.math.mul(usize, max_objects, @sizeOf(Slot));
        }

        pub fn init(allocator: Allocator, max_objects: usize) error{ OutOfMemory, CapacityExceeded }!Self {
            if (max_objects > max_capacity) return error.CapacityExceeded;
            if (max_objects == 0) return .{};
            const slots = try allocator.alloc(Slot, max_objects);
            initSlots(slots);
            return .{
                .slots = slots,
                .free_head = 0,
                .used = 0,
                .retired_count = 0,
                .owns_slots = true,
            };
        }

        pub fn initBorrowed(slots: []Slot) error{CapacityExceeded}!Self {
            if (slots.len > max_capacity) return error.CapacityExceeded;
            if (slots.len == 0) return .{};
            initSlots(slots);
            return .{
                .slots = slots,
                .free_head = 0,
                .used = 0,
                .retired_count = 0,
                .owns_slots = false,
            };
        }

        pub fn deinit(self: *Self, allocator: Allocator) void {
            if (self.owns_slots and self.slots.len != 0) {
                allocator.free(self.slots);
            }
            self.* = .{};
        }

        pub fn capacity(self: *const Self) usize {
            return self.slots.len;
        }

        pub fn count(self: *const Self) usize {
            return self.used;
        }

        pub fn available(self: *const Self) usize {
            return self.slots.len - self.used - self.retired_count;
        }

        pub fn ensureUnusedCapacity(self: *const Self, needed: usize) error{ CapacityExceeded, IdentityExhausted }!void {
            if (needed == 0) return;
            const free_slots = self.slots.len - self.used - self.retired_count;
            if (free_slots >= needed) return;
            if (self.slots.len - self.used >= needed) return error.IdentityExhausted;
            return error.CapacityExceeded;
        }

        pub fn ensureCapacity(self: *const Self) error{ CapacityExceeded, IdentityExhausted }!void {
            return self.ensureUnusedCapacity(1);
        }

        pub fn insert(self: *Self, value: T) error{ CapacityExceeded, IdentityExhausted }!u64 {
            try self.ensureCapacity();
            const index: usize = self.free_head;
            const slot = &self.slots[index];
            std.debug.assert(!slot.occupied);
            std.debug.assert(!slot.retired);
            std.debug.assert(slot.generation >= 1 and slot.generation <= max_gen);
            self.free_head = slot.next_free;
            slot.next_free = invalid_index;
            slot.occupied = true;
            slot.value = value;
            self.used += 1;
            return encodeId(slot.generation, index);
        }

        pub fn get(self: *const Self, id: u64) ?T {
            const ptr = self.getConstPtr(id) orelse return null;
            return ptr.*;
        }

        pub fn getPtr(self: *Self, id: u64) ?*T {
            const decoded = decodeId(id) orelse return null;
            if (decoded.index >= self.slots.len) return null;
            const slot = &self.slots[decoded.index];
            if (!slot.occupied or slot.generation != decoded.generation) return null;
            return &slot.value;
        }

        pub fn getConstPtr(self: *const Self, id: u64) ?*const T {
            const decoded = decodeId(id) orelse return null;
            if (decoded.index >= self.slots.len) return null;
            const slot = &self.slots[decoded.index];
            if (!slot.occupied or slot.generation != decoded.generation) return null;
            return &slot.value;
        }

        pub fn contains(self: *const Self, id: u64) bool {
            return self.getConstPtr(id) != null;
        }

        pub fn remove(self: *Self, id: u64) ?T {
            const decoded = decodeId(id) orelse return null;
            if (decoded.index >= self.slots.len) return null;
            const slot = &self.slots[decoded.index];
            if (!slot.occupied or slot.generation != decoded.generation) return null;
            const value = slot.value;
            slot.occupied = false;
            slot.value = undefined;
            self.used -= 1;
            if (slot.generation < max_gen) {
                slot.generation += 1;
                slot.next_free = self.free_head;
                self.free_head = @intCast(decoded.index);
            } else {
                slot.retired = true;
                slot.next_free = invalid_index;
                self.retired_count += 1;
            }
            return value;
        }

        pub fn iterator(self: *Self) Iterator {
            return .{ .slots = self.slots };
        }

        fn initSlots(slots: []Slot) void {
            for (slots, 0..) |*slot, index| {
                slot.* = .{
                    .occupied = false,
                    .retired = false,
                    .next_free = if (index + 1 < slots.len) @intCast(index + 1) else invalid_index,
                    .generation = 1,
                    .value = undefined,
                };
            }
        }

        fn encodeId(generation: u64, index: usize) u64 {
            const base = (generation << index_bits) | @as(u64, @intCast(index));
            if (comptime namespace) |ns| {
                return (@as(u64, ns) << ns_shift) | base;
            }
            return base;
        }

        const Decoded = struct {
            generation: u64,
            index: usize,
        };

        fn decodeId(id: u64) ?Decoded {
            if (comptime namespace) |ns| {
                if ((id >> ns_shift) != ns) return null;
                const generation = (id >> index_bits) & max_gen;
                if (generation == 0) return null;
                return .{
                    .generation = generation,
                    .index = @intCast(id & index_mask),
                };
            }
            const generation = id >> index_bits;
            if (generation == 0) return null;
            return .{
                .generation = generation,
                .index = @intCast(id & index_mask),
            };
        }
    };
}
