const std = @import("std");
const ir = @import("core");
const abi = @import("gpu_abi");
const control = @import("control.zig");
const copies = @import("copies.zig");

const Owner = *const ir.Value;

pub const Kind = enum {
    bool_reg,
    u32,
    s32,
    u64,
    i64,
    f16,
    bf16,
    f32,
    f32x4,
    f64,
    ptr,

    pub fn regCount(self: Kind) u8 {
        return switch (self) {
            .bool_reg, .u32, .s32, .f16, .bf16, .f32 => 1,
            .u64, .i64, .f64, .ptr => 2,
            .f32x4 => 4,
        };
    }

    pub fn byteSize(self: Kind) u32 {
        return 4 * self.regCount();
    }

    pub fn makeValue(self: Kind, comptime Value: type, base: u8) Value {
        return switch (self) {
            inline else => |kind| if (@hasField(Value, @tagName(kind)))
                @unionInit(Value, @tagName(kind), base)
            else
                unreachable,
        };
    }
};

pub const Slot = struct {
    kind: Kind,
    frame_offset: u32,
};

pub const Span = struct {
    base: u8,
    kind: Kind,

    pub fn end(self: Span) usize {
        return @as(usize, self.base) + self.kind.regCount();
    }

    pub fn overlaps(a: Span, b: Span) bool {
        return a.base < b.end() and b.base < a.end();
    }
};

pub fn span(value: anytype) ?Span {
    return switch (value) {
        inline else => |reg, tag| if (comptime @hasField(Kind, @tagName(tag)))
            .{ .base = reg, .kind = @field(Kind, @tagName(tag)) }
        else
            null,
    };
}

pub const Layout = struct {
    first: u8,
    limit: u8,
    max_width: u8,
    initial_high_water: u8,
    protect_new: bool,
    weighted: bool,
};

pub const Lifetime = enum { normal, pinned, accumulator, borrowed };

const Uses = struct {
    left: u32 = 0,
    weight: u32 = 0,
};

pub fn File(comptime Value: type, comptime layout: Layout) type {
    return struct {
        const Self = @This();
        const Binding = struct {
            val: Value,
            def_loop_depth: u32,
            def_cf_depth: u32,
            def_seq: u32,
            lifetime: Lifetime,

            pub fn pinned(self: Binding) bool {
                return self.lifetime != .normal;
            }
        };

        const Reload = struct { ir_val: Owner, val: Value };
        const Choice = struct {
            base: u8,
            owners: [layout.max_width]Owner = undefined,
            count: u8 = 0,
            weight: u32 = 0,
            newest: u32 = 0,

            fn betterThan(a: Choice, b: Choice) bool {
                if (a.weight != b.weight) return a.weight < b.weight;
                if (a.newest != b.newest) return a.newest < b.newest;
                return a.count < b.count;
            }
        };

        allocator: std.mem.Allocator,
        used: [layout.limit]bool = @splat(false),
        protected: [layout.limit]bool = @splat(false),
        owners: [layout.limit]?Owner = @splat(null),
        high_water: u32 = layout.initial_high_water,
        values: std.AutoHashMapUnmanaged(Owner, Binding) = .empty,
        uses: std.AutoHashMapUnmanaged(Owner, Uses) = .empty,
        reloads: std.ArrayListUnmanaged(Reload) = .empty,
        deferred: std.ArrayListUnmanaged(std.ArrayListUnmanaged(Owner)) = .empty,
        loop_depth: u32 = 0,
        cf_depth: u32 = 0,
        next_def_seq: u32 = 1,

        pub fn deinit(self: *Self) void {
            for (self.deferred.items) |*list| list.deinit(self.allocator);
            self.deferred.deinit(self.allocator);
            self.reloads.deinit(self.allocator);
            self.uses.deinit(self.allocator);
            self.values.deinit(self.allocator);
        }

        fn first(width: u8) usize {
            return std.mem.alignForward(usize, layout.first, width);
        }

        fn take(self: *Self, base: usize, width: u8) u8 {
            const end = base + width;
            @memset(self.used[base..end], true);
            if (layout.protect_new) @memset(self.protected[base..end], true);
            self.high_water = @max(self.high_water, @as(u32, @intCast(end)));
            return @intCast(base);
        }

        pub fn allocForCount(self: *Self, width: u8) ?u8 {
            if (width == 0 or width > layout.max_width or !std.math.isPowerOfTwo(width)) return null;
            var base = first(width);
            outer: while (base + width <= layout.limit) : (base += width) {
                for (self.used[base..][0..width]) |used| if (used) continue :outer;
                return self.take(base, width);
            }
            return null;
        }

        pub fn freeSpan(self: *Self, base: u8, count: u8) void {
            const end = @as(usize, base) + count;
            if (base < layout.first or end > layout.limit) return;
            @memset(self.used[base..end], false);
            @memset(self.protected[base..end], false);
        }

        pub fn free1(self: *Self, base: u8) void {
            self.freeSpan(base, 1);
        }

        pub fn free2(self: *Self, base: u8) void {
            self.freeSpan(base, 2);
        }

        pub fn free4(self: *Self, base: u8) void {
            self.freeSpan(base, 4);
        }

        pub fn freeCount(self: *const Self) u32 {
            var count: u32 = 0;
            for (self.used[layout.first..]) |used| count += @intFromBool(!used);
            return count;
        }

        pub fn freeValue(self: *Self, value: Value) void {
            if (span(value)) |s| self.freeSpan(s.base, s.kind.regCount());
        }

        pub fn protectValue(self: *Self, value: Value) void {
            const s = span(value) orelse return;
            if (s.end() <= layout.limit) @memset(self.protected[s.base..s.end()], true);
        }

        pub fn clearOwnerSpan(self: *Self, owner: Owner, value: Value) void {
            const s = span(value) orelse return;
            if (s.end() > layout.limit) return;
            for (self.owners[s.base..s.end()]) |*word| {
                if (word.* == owner) word.* = null;
            }
        }

        pub fn bind(self: *Self, owner: Owner, value: Value, lifetime: Lifetime) abi.Error!void {
            const entry = try self.values.getOrPut(self.allocator, owner);
            if (entry.found_existing) self.clearOwnerSpan(owner, entry.value_ptr.val);
            entry.value_ptr.* = .{
                .val = value,
                .def_loop_depth = self.loop_depth,
                .def_cf_depth = self.cf_depth,
                .def_seq = self.next_def_seq,
                .lifetime = lifetime,
            };
            self.next_def_seq += 1;
            if (lifetime == .borrowed) return;
            const s = span(value) orelse return;
            if (s.end() <= layout.limit) @memset(self.owners[s.base..s.end()], owner);
        }

        fn choiceAt(self: *const Self, base: usize, width: u8) ?Choice {
            var choice = Choice{ .base = @intCast(base) };
            for (base..base + width) |r| {
                if (!self.used[r]) continue;
                const owner = self.owners[r] orelse return null;
                if (std.mem.indexOfScalar(Owner, choice.owners[0..choice.count], owner) != null) continue;
                const binding = self.values.get(owner) orelse return null;
                if (binding.pinned() or binding.def_cf_depth != self.cf_depth) return null;
                const s = span(binding.val) orelse return null;
                if (s.end() > layout.limit) return null;
                for (self.protected[s.base..s.end()]) |locked| if (locked) return null;
                choice.owners[choice.count] = owner;
                choice.count += 1;
                if (layout.weighted) choice.weight +|= self.weight(owner);
                choice.newest = @max(choice.newest, binding.def_seq);
            }
            return if (choice.count == 0) null else choice;
        }

        fn choose(self: *const Self, width: u8) ?Choice {
            if (width == 0 or width > layout.max_width or !std.math.isPowerOfTwo(width)) return null;
            var best: ?Choice = null;
            var base = first(width);
            while (base + width <= layout.limit) : (base += width) {
                const candidate = self.choiceAt(base, width) orelse continue;
                if (best == null or candidate.betterThan(best.?)) best = candidate;
            }
            return best;
        }

        fn spill(self: *Self, target: anytype, owner: Owner) abi.Error!void {
            const binding = self.values.getPtr(owner) orelse return error.InvalidArtifact;
            const s = span(binding.val) orelse return error.InvalidArtifact;
            const slot = Slot{ .kind = s.kind, .frame_offset = try target.allocSpillSlot(s.kind) };
            try target.emitStackStoreSlot(s.base, slot);
            self.clearOwnerSpan(owner, binding.val);
            self.freeValue(binding.val);
            binding.val = .{ .spill = slot };
        }

        pub fn acquire(self: *Self, target: anytype, width: u8) abi.Error!?u8 {
            if (self.allocForCount(width)) |base| return base;
            const choice = self.choose(width) orelse return null;
            for (choice.owners[0..choice.count]) |owner| try self.spill(target, owner);
            return self.take(choice.base, width);
        }

        pub fn reserve(self: *Self, target: anytype, count: u32) abi.Error!void {
            while (self.freeCount() < count) {
                const choice = self.choose(1) orelse break;
                try self.spill(target, choice.owners[0]);
            }
        }

        pub fn temporary(self: *Self, target: anytype, kind: Kind) abi.Error!Value {
            if (self.allocForCount(kind.regCount())) |base| return kind.makeValue(Value, base);
            return .{ .spill = .{ .kind = kind, .frame_offset = try target.allocSpillSlot(kind) } };
        }

        pub fn carried(self: *Self, target: anytype, kind: Kind, headroom: u32) abi.Error!Value {
            const needed = headroom + kind.regCount();
            try self.reserve(target, needed);
            if (self.freeCount() >= needed) return self.temporary(target, kind);
            return .{ .spill = .{ .kind = kind, .frame_offset = try target.allocSpillSlot(kind) } };
        }

        pub fn require(self: *Self, target: anytype, owner: Owner) abi.Error!Value {
            const value = (self.values.get(owner) orelse return error.InvalidArtifact).val;
            const kind = value.reloadKind() orelse {
                self.protectValue(value);
                return value;
            };
            for (self.reloads.items) |reloaded| {
                if (reloaded.ir_val == owner) return reloaded.val;
            }
            const base = try target.allocForWidth(kind.regCount());
            try target.emitReload(base, value);
            const loaded = kind.makeValue(Value, base);
            self.protectValue(loaded);
            try self.reloads.append(self.allocator, .{ .ir_val = owner, .val = loaded });
            return loaded;
        }

        pub fn endOp(self: *Self) void {
            for (self.reloads.items) |reloaded| self.freeValue(reloaded.val);
            self.reloads.clearRetainingCapacity();
            @memset(&self.protected, false);
        }

        pub fn remaining(self: *const Self, owner: Owner) ?u32 {
            return (self.uses.get(owner) orelse return null).left;
        }

        pub fn weight(self: *const Self, owner: Owner) u32 {
            return (self.uses.get(owner) orelse return 0).weight;
        }

        fn noteUse(self: *Self, owner: Owner, depth: u32) abi.Error!void {
            const entry = try self.uses.getOrPut(self.allocator, owner);
            if (!entry.found_existing) entry.value_ptr.* = .{};
            entry.value_ptr.left += 1;
            if (layout.weighted) {
                const shift: u5 = @as(u5, @intCast(@min(depth, 4))) * 4;
                entry.value_ptr.weight +|= @as(u32, 1) << shift;
            }
        }

        pub fn countUses(self: *Self, target: anytype, block: *ir.Block, depth: u32) abi.Error!void {
            var ops = block.getOperations();
            while (ops.next()) |op| {
                target.observeOp(op);
                for (op.operands.items) |operand| try self.noteUse(operand.value, depth);
                if (op.regions.items.len == 0) continue;
                const loop = layout.weighted and control.isLoop(op.name.name);
                for (op.regions.items) |*region| {
                    var blocks = region.getBlocks();
                    while (blocks.next()) |child| try self.countUses(target, child, depth + @intFromBool(loop));
                }
            }
        }

        fn releasable(self: *const Self, owner: Owner) ?Binding {
            const binding = self.values.get(owner) orelse return null;
            if (binding.pinned() or (binding.val != .spill and span(binding.val) == null)) return null;
            return binding;
        }

        pub fn discardUnused(self: *Self, target: anytype, owner: Owner) void {
            if (self.uses.contains(owner)) return;
            const binding = self.releasable(owner) orelse return;
            target.freeBoundValue(owner, binding.val);
        }

        pub fn release(self: *Self, owner: Owner) abi.Error!?Value {
            const uses = self.uses.getPtr(owner) orelse return null;
            if (uses.left == 0) return null;
            uses.left -= 1;
            if (uses.left != 0) return null;
            const binding = self.values.get(owner) orelse return null;
            if (binding.val == .local) return binding.val;
            if (binding.pinned() or (binding.val != .spill and span(binding.val) == null)) return null;
            const depth = binding.def_loop_depth;
            if (depth >= self.loop_depth) return binding.val;
            if (depth >= self.deferred.items.len) {
                try self.deferred.appendNTimes(self.allocator, .empty, depth + 1 - self.deferred.items.len);
            }
            try self.deferred.items[depth].append(self.allocator, owner);
            return null;
        }

        pub fn moves(self: *Self, target: anytype, destinations: []const Value, sources: []const *ir.Value) abi.Error!void {
            if (destinations.len != sources.len) return error.InvalidArtifact;
            if (destinations.len == 0) return;
            const values = try self.allocator.alloc(Value, sources.len);
            defer self.allocator.free(values);
            for (sources, values) |source, *value| {
                value.* = (self.values.get(source) orelse return error.InvalidArtifact).val;
                self.protectValue(value.*);
            }
            for (destinations) |value| self.protectValue(value);

            const Sink = struct {
                emitter: @TypeOf(target),

                pub fn same(_: @This(), a: Value, b: Value) bool {
                    return Value.same(a, b);
                }

                pub fn saved(sink: @This(), value: Value) abi.Error!Value {
                    const temp = try sink.emitter.allocTempNoSpill(value);
                    errdefer sink.emitter.freeTempValue(temp);
                    sink.emitter.regs.protectValue(temp);
                    try sink.emitter.emitMove(temp, value);
                    return temp;
                }

                pub fn copy(sink: @This(), to: Value, from: Value) abi.Error!void {
                    try sink.emitter.emitMove(to, from);
                }

                pub fn release(sink: @This(), temp: Value) void {
                    sink.emitter.freeTempValue(temp);
                }
            };
            try copies.assign(Value, self.allocator, Sink{ .emitter = target }, destinations, values);
        }

        pub fn emitYield(self: *Self, target: anytype, arm: *const control.Arm, destinations: []const Value) abi.Error!void {
            try target.emitParallelMoves(destinations, arm.yielded);
            for (arm.yielded) |owner| try target.releaseValueUse(owner);
            self.endOp();
        }

        pub fn emitArm(self: *Self, target: anytype, arm: *control.Arm, destinations: []const Value) abi.Error!void {
            try arm.body.emit(target);
            try self.emitYield(target, arm, destinations);
        }

        pub fn enterLoop(self: *Self) void {
            self.loop_depth += 1;
            self.cf_depth += 1;
        }

        pub fn leaveLoop(self: *Self) void {
            self.cf_depth -= 1;
            self.loop_depth -= 1;
        }

        pub fn flushDeferred(self: *Self, target: anytype) void {
            if (self.loop_depth >= self.deferred.items.len) return;
            const deferred = &self.deferred.items[self.loop_depth];
            for (deferred.items) |owner| {
                const binding = self.releasable(owner) orelse continue;
                target.freeBoundValue(owner, binding.val);
            }
            deferred.clearRetainingCapacity();
        }
    };
}

const Fixture = struct {
    const Value = union(enum) { u32: u8, u64: u8, f32x4: u8, spill: Slot, local: u32 };

    fn Pool(comptime weighted: bool) type {
        return File(Value, .{
            .first = 2,
            .limit = 8,
            .max_width = 4,
            .initial_high_water = 4,
            .protect_new = true,
            .weighted = weighted,
        });
    }

    stores: usize = 0,
    freed: ?Owner = null,

    pub fn allocSpillSlot(_: *Fixture, _: Kind) abi.Error!u32 {
        return 16;
    }

    pub fn emitStackStoreSlot(self: *Fixture, _: u8, _: Slot) abi.Error!void {
        self.stores += 1;
    }

    pub fn freeBoundValue(self: *Fixture, owner: Owner, _: Value) void {
        self.freed = owner;
    }
};
