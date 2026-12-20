const std = @import("std");

const Allocator = std.mem.Allocator;

pub const Entry = struct {
    name_offset: u32,
    name_len: u32,
    address: usize,
};

pub const Bound = struct {
    slots: []u32,
    entries: []Entry,
    names: []u8,
    count: u32 = 0,
    name_bytes: u32 = 0,

    pub const Refused = enum { entries, name_bytes };

    pub fn slotCount(capacity: u32) error{Overflow}!u32 {
        const doubled = try std.math.mul(u32, @max(capacity, 1), 2);
        return std.math.ceilPowerOfTwo(u32, doubled);
    }

    pub fn storageBytes(capacity: u32, name_bytes: u32) error{Overflow}!u64 {
        const slots = try std.math.mul(u64, try slotCount(capacity), @sizeOf(u32));
        const entries = try std.math.mul(u64, capacity, @sizeOf(Entry));
        return try std.math.add(u64, try std.math.add(u64, slots, entries), name_bytes);
    }

    pub fn init(allocator: Allocator, capacity: u32, name_bytes: u32) (Allocator.Error || error{Overflow})!Bound {
        const slots = try allocator.alloc(u32, try slotCount(capacity));
        errdefer allocator.free(slots);
        @memset(slots, 0);
        const entries = try allocator.alloc(Entry, capacity);
        errdefer allocator.free(entries);
        const names = try allocator.alloc(u8, name_bytes);
        return .{ .slots = slots, .entries = entries, .names = names };
    }

    pub fn deinit(self: *Bound, allocator: Allocator) void {
        allocator.free(self.slots);
        allocator.free(self.entries);
        allocator.free(self.names);
        self.* = undefined;
    }

    pub fn get(self: *const Bound, name: []const u8) ?usize {
        const slot = self.find(name);
        const index = self.slots[slot];
        if (index == 0) return null;
        return self.entries[index - 1].address;
    }

    pub fn put(self: *Bound, name: []const u8, address: usize) ?Refused {
        std.debug.assert(name.len != 0);
        const slot = self.find(name);
        if (self.slots[slot] != 0) {
            self.entries[self.slots[slot] - 1].address = address;
            return null;
        }
        if (self.count == self.entries.len) return .entries;
        if (name.len > self.names.len - self.name_bytes) return .name_bytes;
        const offset = self.name_bytes;
        @memcpy(self.names[offset..][0..name.len], name);
        self.name_bytes += @intCast(name.len);
        self.entries[self.count] = .{ .name_offset = offset, .name_len = @intCast(name.len), .address = address };
        self.count += 1;
        self.slots[slot] = self.count;
        return null;
    }

    fn nameOf(self: *const Bound, entry: Entry) []const u8 {
        return self.names[entry.name_offset..][0..entry.name_len];
    }

    fn find(self: *const Bound, name: []const u8) usize {
        const mask = self.slots.len - 1;
        var slot: usize = @intCast(std.hash.Wyhash.hash(0, name) & mask);
        for (0..self.slots.len) |_| {
            const index = self.slots[slot];
            if (index == 0) return slot;
            if (std.mem.eql(u8, self.nameOf(self.entries[index - 1]), name)) return slot;
            slot = (slot + 1) & mask;
        }
        unreachable;
    }
};
