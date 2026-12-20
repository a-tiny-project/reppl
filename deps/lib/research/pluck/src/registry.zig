const std = @import("std");
const Allocator = std.mem.Allocator;

const bdd = @import("bdd/root.zig");
const Manager = bdd.Manager;
const VarLabel = bdd.VarLabel;

const runtime = @import("runtime.zig");
const LazyKCThunk = runtime.LazyKCThunk;

const pexpr = @import("pexpr.zig");
const PExpr = pexpr.PExpr;
const source_identity = @import("identity.zig");
const SourceThunkId = source_identity.SourceThunkId;

pub const World = runtime.GuardedWorld;

const hash_mix = 0x517cc1b727220a95;

inline fn mixHashWord(h: u64, word: u64) u64 {
    return (std.math.rotl(u64, h, 5) ^ word) *% hash_mix;
}

pub const ThunkIdMode = enum {
    session,
    structural,
};

pub const SessionThunkId = struct {
    expr_ptr: usize,
    callstack_hash: u64,

    const Self = @This();

    pub fn init(expr: *PExpr, callstack: []const i32) Self {
        var hasher = std.hash.Wyhash.init(0);
        hasher.update(std.mem.sliceAsBytes(callstack));
        return Self{
            .expr_ptr = @intFromPtr(expr),
            .callstack_hash = hasher.final(),
        };
    }

    pub fn hash(self: Self) u64 {
        var h: u64 = 0;
        h = mixHashWord(h, @as(u64, @intCast(self.expr_ptr)));
        h = mixHashWord(h, self.callstack_hash);
        return h;
    }

    pub fn eql(a: Self, b: Self) bool {
        return a.expr_ptr == b.expr_ptr and a.callstack_hash == b.callstack_hash;
    }
};

pub const ThunkId = union(enum) {
    session: SessionThunkId,
    structural: SourceThunkId,

    const Self = @This();

    pub fn init(expr: *PExpr, callstack: []const i32) Self {
        return .{ .session = SessionThunkId.init(expr, callstack) };
    }

    pub fn initSession(expr: *PExpr, callstack: []const i32) Self {
        return .{ .session = SessionThunkId.init(expr, callstack) };
    }

    pub fn initStructural(def_name: Symbol, callstack: []const i32, expr: *const PExpr) Self {
        return .{ .structural = SourceThunkId.init(def_name, callstack, expr) };
    }

    pub fn initQuery(callstack: []const i32, expr: *const PExpr) Self {
        return .{ .structural = SourceThunkId.initQuery(callstack, expr) };
    }

    pub fn hash(self: Self) u64 {
        var h = mixHashWord(0, @backingInt(std.meta.activeTag(self)));
        switch (self) {
            .session => |s| {
                h = mixHashWord(h, @as(u64, @intCast(s.expr_ptr)));
                h = mixHashWord(h, s.callstack_hash);
            },
            .structural => |s| {
                h = mixHashWord(h, s.hash());
            },
        }
        return h;
    }

    pub fn eql(a: Self, b: Self) bool {
        return switch (a) {
            .session => |sa| switch (b) {
                .session => |sb| sa.eql(sb),
                else => false,
            },
            .structural => |sa| switch (b) {
                .structural => |sb| sa.eql(sb),
                else => false,
            },
        };
    }
};

pub const ThunkIdContext = struct {
    pub fn hash(_: ThunkIdContext, key: ThunkId) u64 {
        return key.hash();
    }

    pub fn eql(_: ThunkIdContext, a: ThunkId, b: ThunkId) bool {
        return a.eql(b);
    }
};

pub const ThunkIdSet = std.HashMapUnmanaged(ThunkId, void, ThunkIdContext, 80);

const VarLabelSet = bdd.VarLabelSet;
const VarThunkMap = std.HashMapUnmanaged(VarLabel, ThunkIdSet, bdd.VarLabelHashContext, 80);

pub const Symbol = []const u8;

pub const ThunkRegistry = struct {
    thunks: std.HashMapUnmanaged(ThunkId, *LazyKCThunk, ThunkIdContext, 80),
    def_to_thunks: std.StringHashMapUnmanaged(ThunkIdSet),
    thunk_to_def: std.HashMapUnmanaged(ThunkId, Symbol, ThunkIdContext, 80),
    id_mode: ThunkIdMode,
    allocator: Allocator,

    const Self = @This();

    pub fn init(allocator: Allocator) Self {
        return initWithMode(allocator, .session);
    }

    pub fn initWithMode(allocator: Allocator, mode: ThunkIdMode) Self {
        return Self{
            .thunks = .{},
            .def_to_thunks = .{},
            .thunk_to_def = .{},
            .id_mode = mode,
            .allocator = allocator,
        };
    }

    pub fn idMode(self: *const Self) ThunkIdMode {
        return self.id_mode;
    }

    pub fn reset(self: *Self) void {
        const prev_mode = self.id_mode;
        const allocator = self.allocator;
        self.deinit();
        self.* = ThunkRegistry.initWithMode(allocator, prev_mode);
    }

    pub fn deinit(self: *Self) void {
        var iter = self.def_to_thunks.valueIterator();
        while (iter.next()) |set| {
            set.deinit(self.allocator);
        }
        self.def_to_thunks.deinit(self.allocator);
        self.thunk_to_def.deinit(self.allocator);
        self.thunks.deinit(self.allocator);
    }

    fn makeId(self: *const Self, expr: *PExpr, callstack: []const i32, def_name: ?Symbol) ThunkId {
        return switch (self.id_mode) {
            .session => ThunkId.initSession(expr, callstack),
            .structural => if (def_name) |name|
                ThunkId.initStructural(name, callstack, expr)
            else
                ThunkId.initQuery(callstack, expr),
        };
    }

    pub fn registerWithContext(self: *Self, thunk: *LazyKCThunk, expr: *PExpr, callstack: []const i32, def_name: ?Symbol) !void {
        const id = self.makeId(expr, callstack, def_name);
        try self.thunks.put(self.allocator, id, thunk);

        if (def_name) |name| {
            const entry = try self.def_to_thunks.getOrPut(self.allocator, name);
            if (!entry.found_existing) {
                entry.value_ptr.* = .{};
            }
            try entry.value_ptr.put(self.allocator, id, {});
            try self.thunk_to_def.put(self.allocator, id, name);
        }
    }

    pub fn registerWithDef(self: *Self, thunk: *LazyKCThunk, expr: *PExpr, callstack: []const i32, def_name: Symbol) !void {
        try self.registerWithContext(thunk, expr, callstack, def_name);
    }

    pub fn register(self: *Self, thunk: *LazyKCThunk, expr: *PExpr, callstack: []const i32) !void {
        try self.registerWithContext(thunk, expr, callstack, null);
    }

    pub fn get(self: *const Self, id: ThunkId) ?*LazyKCThunk {
        return self.thunks.get(id);
    }

    pub fn count(self: *const Self) usize {
        return self.thunks.count();
    }

    pub fn iterator(self: *Self) std.HashMapUnmanaged(ThunkId, *LazyKCThunk, ThunkIdContext, 80).Iterator {
        return self.thunks.iterator();
    }

    pub fn refineVariable(self: *Self, manager: *Manager, var_label: VarLabel, value: bool) Allocator.Error!void {
        var it = self.thunks.iterator();
        while (it.next()) |entry| {
            const thunk = entry.value_ptr.*;
            var cache_idx: usize = 0;
            while (cache_idx < thunk.cache.items.len) {
                const gw = &thunk.cache.items[cache_idx];
                const new_validity_guard = try manager.condition(gw.validity_guard, var_label, value);
                if (new_validity_guard.isFalse()) {
                    const removed = thunk.cache.swapRemove(cache_idx);
                    thunk.allocator.free(removed.worlds);
                } else {
                    gw.validity_guard = new_validity_guard;
                    for (gw.worlds) |*world| {
                        world.guard = try manager.condition(world.guard, var_label, value);
                    }
                    cache_idx += 1;
                }
            }
        }
    }

    pub fn unregister(self: *Self, id: ThunkId) bool {
        if (self.thunk_to_def.fetchRemove(id)) |kv| {
            const def_name = kv.value;
            if (self.def_to_thunks.getPtr(def_name)) |thunk_set| {
                _ = thunk_set.remove(id);
            }
        }
        return self.thunks.remove(id);
    }

    pub fn invalidateDefinition(self: *Self, def_name: Symbol) usize {
        var invalidated: usize = 0;
        if (self.def_to_thunks.fetchRemove(def_name)) |kv| {
            var thunk_set = kv.value;
            var iter = thunk_set.keyIterator();
            while (iter.next()) |thunk_id| {
                _ = self.thunks.remove(thunk_id.*);
                _ = self.thunk_to_def.remove(thunk_id.*);
                invalidated += 1;
            }
            thunk_set.deinit(self.allocator);
        }
        return invalidated;
    }

    pub fn invalidateDefinitions(self: *Self, def_names: anytype) usize {
        var total: usize = 0;
        var iter = def_names.keyIterator();
        while (iter.next()) |name| {
            total += self.invalidateDefinition(name.*);
        }
        return total;
    }

    pub fn thunkCountForDef(self: *const Self, def_name: Symbol) usize {
        if (self.def_to_thunks.get(def_name)) |set| {
            return set.count();
        }
        return 0;
    }
};

pub const ThunkDependencies = struct {
    thunk_to_vars: std.HashMapUnmanaged(ThunkId, VarLabelSet, ThunkIdContext, 80),
    var_to_thunks: VarThunkMap,
    dirty: ThunkIdSet,
    allocator: Allocator,

    const Self = @This();

    pub fn init(allocator: Allocator) Self {
        return Self{
            .thunk_to_vars = .{},
            .var_to_thunks = .{},
            .dirty = .{},
            .allocator = allocator,
        };
    }

    pub fn deinit(self: *Self) void {
        var thunk_iter = self.thunk_to_vars.iterator();
        while (thunk_iter.next()) |entry| {
            var var_set = entry.value_ptr.*;
            var_set.deinit(self.allocator);
        }
        self.thunk_to_vars.deinit(self.allocator);

        var var_iter = self.var_to_thunks.iterator();
        while (var_iter.next()) |entry| {
            var thunk_set = entry.value_ptr.*;
            thunk_set.deinit(self.allocator);
        }
        self.var_to_thunks.deinit(self.allocator);

        self.dirty.deinit(self.allocator);
    }

    pub fn addDependency(self: *Self, thunk_id: ThunkId, var_label: VarLabel) !void {
        const thunk_entry = try self.thunk_to_vars.getOrPut(self.allocator, thunk_id);
        if (!thunk_entry.found_existing) {
            thunk_entry.value_ptr.* = .{};
        }
        try thunk_entry.value_ptr.put(self.allocator, var_label, {});

        const var_entry = try self.var_to_thunks.getOrPut(self.allocator, var_label);
        if (!var_entry.found_existing) {
            var_entry.value_ptr.* = .{};
        }
        try var_entry.value_ptr.put(self.allocator, thunk_id, {});
    }

    pub fn getVariables(self: *const Self, thunk_id: ThunkId) ?*const VarLabelSet {
        return self.thunk_to_vars.getPtr(thunk_id);
    }

    pub fn getThunks(self: *const Self, var_label: VarLabel) ?*const ThunkIdSet {
        return self.var_to_thunks.getPtr(var_label);
    }

    pub fn markDirty(self: *Self, var_label: VarLabel) !void {
        if (self.var_to_thunks.get(var_label)) |thunk_set| {
            var it = thunk_set.iterator();
            while (it.next()) |entry| {
                try self.dirty.put(self.allocator, entry.key_ptr.*, {});
            }
        }
    }

    pub fn isDirty(self: *const Self, thunk_id: ThunkId) bool {
        return self.dirty.contains(thunk_id);
    }

    pub fn clearDirty(self: *Self, thunk_id: ThunkId) void {
        _ = self.dirty.remove(thunk_id);
    }

    pub fn clearAllDirty(self: *Self) void {
        self.dirty.clearRetainingCapacity();
    }

    pub fn dirtyCount(self: *const Self) usize {
        return self.dirty.count();
    }

    pub fn removeThunk(self: *Self, thunk_id: ThunkId) void {
        _ = self.dirty.remove(thunk_id);

        if (self.thunk_to_vars.fetchRemove(thunk_id)) |kv| {
            var var_set = kv.value;
            var it = var_set.iterator();
            while (it.next()) |entry| {
                if (self.var_to_thunks.getPtr(entry.key_ptr.*)) |thunk_set| {
                    _ = thunk_set.remove(thunk_id);
                }
            }
            var_set.deinit(self.allocator);
        }
    }

    pub fn dirtyIterator(self: *Self) ThunkIdSet.Iterator {
        return self.dirty.iterator();
    }
};
