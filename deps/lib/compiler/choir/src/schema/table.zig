const std = @import("std");
const schema = @import("root.zig");

const Allocator = std.mem.Allocator;
const Identity = schema.Identity;

pub const Limits = struct {
    entries: u16,
    name_bytes: u32,
};

pub const Slot = enum(u16) {
    _,

    pub fn index(self: Slot) usize {
        return @backingInt(self);
    }
};

pub const Limit = enum { entries, name_bytes };

pub const Overload = struct {
    limit: Limit,
    bound: u64,
    in_use: u64,
    requested: u64,
};

pub const Use = struct {
    entries: u16 = 0,
    name_bytes: u32 = 0,
};

pub const Registration = union(enum) {
    ok: Slot,
    duplicate: Slot,
    malformed,
    overload: Overload,
    sealed,
};

pub const Probe = struct {
    hash_comparisons: u32 = 0,
    byte_comparisons: u32 = 0,
};

pub fn Table(comptime Entry: type, comptime hash: fn (Identity) u64) type {
    return struct {
        state: *State,

        const Self = @This();

        const State = struct {
            limits: Limits,
            hashes: []u64,
            identities: []Identity,
            entries: []Entry,
            names: []u8,
            used: Use = .{},
            sealed: bool = false,
        };

        pub fn storageBytes(bounds: Limits) error{Overflow}!usize {
            const per_entry = @sizeOf(u64) + @sizeOf(Identity) + @sizeOf(Entry);
            const entry_bytes = try std.math.mul(usize, bounds.entries, per_entry);
            const state_bytes = try std.math.add(usize, entry_bytes, @sizeOf(State));
            return try std.math.add(usize, state_bytes, bounds.name_bytes);
        }

        pub fn init(allocator: Allocator, bounds: Limits) Allocator.Error!Self {
            const state = try allocator.create(State);
            errdefer allocator.destroy(state);
            const hashes = try allocator.alloc(u64, bounds.entries);
            errdefer allocator.free(hashes);
            const identities = try allocator.alloc(Identity, bounds.entries);
            errdefer allocator.free(identities);
            const entries = try allocator.alloc(Entry, bounds.entries);
            errdefer allocator.free(entries);
            state.* = .{
                .limits = bounds,
                .hashes = hashes,
                .identities = identities,
                .entries = entries,
                .names = try allocator.alloc(u8, bounds.name_bytes),
            };
            std.debug.assert(state.names.len == bounds.name_bytes);
            return .{ .state = state };
        }

        pub fn deinit(self: Self, allocator: Allocator) void {
            const state = self.state;
            allocator.free(state.names);
            allocator.free(state.entries);
            allocator.free(state.identities);
            allocator.free(state.hashes);
            allocator.destroy(state);
        }

        pub fn register(self: Self, identity: Identity, value: Entry) Registration {
            const state = self.state;
            if (state.sealed) return .sealed;
            schema.identity.validate(identity) catch return .malformed;
            if (self.find(identity, null)) |slot| return .{ .duplicate = slot };
            if (state.used.entries == state.limits.entries) return .{ .overload = .{
                .limit = .entries,
                .bound = state.limits.entries,
                .in_use = state.used.entries,
                .requested = 1,
            } };
            const name_start: usize = state.used.name_bytes;
            if (identity.name.len > state.names.len - name_start) return .{ .overload = .{
                .limit = .name_bytes,
                .bound = state.limits.name_bytes,
                .in_use = state.used.name_bytes,
                .requested = identity.name.len,
            } };
            const name = state.names[name_start..][0..identity.name.len];
            @memcpy(name, identity.name);
            const index: usize = state.used.entries;
            state.identities[index] = .{ .name = name, .version = identity.version };
            state.hashes[index] = hash(identity);
            state.entries[index] = value;
            state.used.entries += 1;
            state.used.name_bytes += @intCast(identity.name.len);
            std.debug.assert(state.used.entries <= state.limits.entries);
            std.debug.assert(state.used.name_bytes <= state.limits.name_bytes);
            return .{ .ok = @fromBackingInt(@intCast(index)) };
        }

        pub fn seal(self: Self) void {
            self.state.sealed = true;
        }

        pub fn isSealed(self: Self) bool {
            return self.state.sealed;
        }

        pub fn resolve(self: Self, identity: Identity) ?Slot {
            std.debug.assert(self.state.sealed);
            return self.find(identity, null);
        }

        pub fn resolveCounted(self: Self, identity: Identity, probe: *Probe) ?Slot {
            std.debug.assert(self.state.sealed);
            return self.find(identity, probe);
        }

        pub fn entry(self: Self, slot: Slot) *const Entry {
            std.debug.assert(slot.index() < self.state.used.entries);
            return &self.state.entries[slot.index()];
        }

        pub fn identityAt(self: Self, slot: Slot) Identity {
            std.debug.assert(slot.index() < self.state.used.entries);
            return self.state.identities[slot.index()];
        }

        pub fn use(self: Self) Use {
            return self.state.used;
        }

        pub fn limits(self: Self) Limits {
            return self.state.limits;
        }

        fn find(self: Self, identity: Identity, probe: ?*Probe) ?Slot {
            const state = self.state;
            const wanted = hash(identity);
            const count: usize = state.used.entries;
            std.debug.assert(count <= state.hashes.len);
            for (state.hashes[0..count], state.identities[0..count], 0..) |stored_hash, stored, index| {
                if (probe) |counter| counter.hash_comparisons += 1;
                if (stored_hash != wanted) continue;
                if (probe) |counter| counter.byte_comparisons += 1;
                if (stored.eql(identity)) return @fromBackingInt(@intCast(index));
            }
            return null;
        }
    };
}

const DefaultTable = Table(u32, schema.identity.hash);

fn constantHash(_: Identity) u64 {
    return 0x5eed;
}

const CountingAllocator = struct {
    child: Allocator,
    requested: usize = 0,
    allocations: usize = 0,

    fn allocator(self: *CountingAllocator) Allocator {
        return .{ .ptr = self, .vtable = &.{
            .alloc = alloc,
            .resize = Allocator.noResize,
            .remap = Allocator.noRemap,
            .free = free,
        } };
    }

    fn alloc(ptr: *anyopaque, len: usize, alignment: std.mem.Alignment, ret_addr: usize) ?[*]u8 {
        const self: *CountingAllocator = @ptrCast(@alignCast(ptr));
        self.requested += len;
        self.allocations += 1;
        return self.child.rawAlloc(len, alignment, ret_addr);
    }

    fn free(ptr: *anyopaque, memory: []u8, alignment: std.mem.Alignment, ret_addr: usize) void {
        const self: *CountingAllocator = @ptrCast(@alignCast(ptr));
        self.child.rawFree(memory, alignment, ret_addr);
    }
};
