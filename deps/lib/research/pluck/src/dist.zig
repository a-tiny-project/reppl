const std = @import("std");
const Allocator = std.mem.Allocator;

const bdd = @import("bdd/root.zig");
const Bdd = bdd.Bdd;
const Manager = bdd.Manager;

const runtime = @import("runtime.zig");
const RuntimeValue = runtime.RuntimeValue;
const IntDist = runtime.IntDist;
const World = runtime.GuardedWorld;

pub const IntDistWithGuard = struct {
    int_dist: IntDist,
    guard: Bdd,
};

pub const CombinedIntDist = struct {
    int_dist: IntDist,
    overall_guard: Bdd,
};

pub fn combineIntDists(
    allocator: Allocator,
    int_dist_results: []const IntDistWithGuard,
    manager: *Manager,
) !CombinedIntDist {
    if (int_dist_results.len == 0) {
        return .{ .int_dist = IntDist.init(&.{}), .overall_guard = Bdd.FALSE };
    }

    const width = int_dist_results[0].int_dist.bits.len;

    const result_bits = try allocator.alloc(Bdd, width);
    for (result_bits) |*bit| {
        bit.* = Bdd.FALSE;
    }

    var overall_guard = Bdd.FALSE;

    for (int_dist_results) |entry| {
        std.debug.assert(entry.int_dist.bits.len == width);

        overall_guard = try manager.bddOr(overall_guard, entry.guard);

        for (0..width) |i| {
            const new_bit = try manager.bddAnd(entry.int_dist.bits[i], entry.guard);
            result_bits[i] = try manager.bddOr(result_bits[i], new_bit);
        }
    }

    return .{
        .int_dist = IntDist.init(result_bits),
        .overall_guard = overall_guard,
    };
}

pub fn intDistAtInt(int_dist: IntDist, value: u64, manager: *Manager) Allocator.Error!Bdd {
    var result = Bdd.TRUE;

    for (0..int_dist.bits.len) |i| {
        const bit_val = (value >> @intCast(i)) & 1 == 1;
        const bit_bdd = int_dist.bits[i];

        if (bit_val) {
            result = try manager.bddAnd(result, bit_bdd);
        } else {
            result = try manager.bddAnd(result, manager.bddNot(bit_bdd));
        }

        if (result.isFalse()) {
            return Bdd.FALSE;
        }
    }

    return result;
}

pub fn enumerateIntDist(
    allocator: Allocator,
    int_dist: IntDist,
    overall_guard: Bdd,
    manager: *Manager,
) ![]World {
    const num_bits = int_dist.bits.len;
    std.debug.assert(num_bits <= 20);

    const num_values: usize = @as(usize, 1) << @intCast(num_bits);

    var results: std.ArrayList(World) = .empty;
    defer results.deinit(allocator);

    for (0..num_values) |i| {
        const value: u64 = @intCast(i);
        const value_guard = try intDistAtInt(int_dist, value, manager);
        const combined_guard = try manager.bddAnd(value_guard, overall_guard);

        if (combined_guard.isFalse()) {
            continue;
        }

        const int_val = try RuntimeValue.initNative(allocator, .{ .int = @intCast(value) });
        try results.append(allocator, World{ .value = int_val, .guard = combined_guard });
    }

    return results.toOwnedSlice(allocator);
}

pub fn processIntDistWorlds(
    allocator: Allocator,
    worlds: []World,
    manager: *Manager,
) !?[]World {
    if (worlds.len == 0) {
        return null;
    }

    const first_int_dist = worlds[0].value.maybeIntDist() orelse return null;
    const width = first_int_dist.bits.len;

    if (width > 20) {
        return null;
    }

    for (worlds) |world| {
        const int_dist = world.value.maybeIntDist() orelse return null;
        if (int_dist.bits.len != width) {
            return null;
        }
    }

    const int_dist_pairs = try allocator.alloc(IntDistWithGuard, worlds.len);
    defer allocator.free(int_dist_pairs);

    for (worlds, 0..) |world, i| {
        int_dist_pairs[i] = .{
            .int_dist = world.value.maybeIntDist().?,
            .guard = world.guard,
        };
    }

    const combined = try combineIntDists(allocator, int_dist_pairs, manager);

    errdefer allocator.free(combined.int_dist.bits);

    const result = try enumerateIntDist(allocator, combined.int_dist, combined.overall_guard, manager);

    allocator.free(combined.int_dist.bits);

    for (worlds) |world| {
        world.value.deinit(allocator);
    }

    return result;
}
