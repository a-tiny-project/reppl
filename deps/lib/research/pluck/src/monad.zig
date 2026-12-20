const std = @import("std");
const Allocator = std.mem.Allocator;

const bdd = @import("bdd/root.zig");
const Bdd = bdd.Bdd;
const Manager = bdd.Manager;

const runtime = @import("runtime.zig");
const RuntimeValue = runtime.RuntimeValue;
const GuardedWorld = runtime.GuardedWorld;
const GuardedWorlds = runtime.GuardedWorlds;
const NestedWorld = runtime.NestedWorld;
const RuntimeValueContext = runtime.RuntimeValueContext;
const LazyKCThunkUnion = runtime.LazyKCThunkUnion;

const state_module = @import("state/root.zig");
const LazyKCState = state_module.LazyKCState;

pub const World = GuardedWorld;

pub const WorldsResult = GuardedWorlds;

pub const CompileError = error{
    OutOfMemory,
    PluckError,
    InvalidExpression,
    NotImplemented,
    InvalidThunkUnion,
};

pub fn programErrorWorlds(_: *LazyKCState) WorldsResult {
    return WorldsResult{
        .worlds = &[_]World{},
        .validity_guard = Bdd.TRUE,
    };
}

pub fn inferenceErrorWorlds(_: *LazyKCState) WorldsResult {
    return WorldsResult{
        .worlds = &[_]World{},
        .validity_guard = Bdd.TRUE,
    };
}

pub fn falsePathConditionWorlds(_: *LazyKCState) WorldsResult {
    return WorldsResult{
        .worlds = &[_]World{},
        .validity_guard = Bdd.FALSE,
    };
}

pub fn freeWorldsSlice(allocator: Allocator, worlds: []World) void {
    if (worlds.len > 0) {
        allocator.free(worlds);
    }
}

pub fn pureMonad(allocator: Allocator, val: *RuntimeValue, _: *LazyKCState) !WorldsResult {
    const worlds = try allocator.alloc(World, 1);
    worlds[0] = World{ .value = val, .guard = Bdd.TRUE };
    return WorldsResult{
        .worlds = worlds,
        .validity_guard = Bdd.TRUE,
    };
}

pub fn ifThenElseMonad(
    allocator: Allocator,
    val_if_true: *RuntimeValue,
    val_if_false: *RuntimeValue,
    condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    _ = state;
    const worlds = try allocator.alloc(World, 2);
    worlds[0] = World{ .value = val_if_true, .guard = condition };
    worlds[1] = World{ .value = val_if_false, .guard = condition.neg() };
    return WorldsResult{
        .worlds = worlds,
        .validity_guard = Bdd.TRUE,
    };
}

pub fn conditionWorlds(allocator: Allocator, worlds: []World, condition: Bdd, manager: *Manager) ![]World {
    const result = try allocator.alloc(World, worlds.len);
    for (worlds, 0..) |world, i| {
        result[i] = World{
            .value = world.value,
            .guard = manager.bddAnd(world.guard, condition),
        };
    }
    return result;
}

pub fn bindMonad(
    allocator: Allocator,
    pre_worlds: WorldsResult,
    path_condition: Bdd,
    state: *LazyKCState,
    comptime ContType: type,
    ctx: anytype,
) CompileError!WorldsResult {
    defer freeWorldsSlice(allocator, pre_worlds.worlds);

    var nested_worlds: std.ArrayList(NestedWorld) = .empty;
    defer nested_worlds.deinit(allocator);

    for (pre_worlds.worlds) |pre_world| {
        if (state.stats.limit_reason != null) {
            return inferenceErrorWorlds(state);
        }

        const inner_pc = if (state.cfg.disable_path_conditions)
            Bdd.TRUE
        else
            try state.manager.bddAnd(path_condition, pre_world.guard);

        if (inner_pc.isFalse()) {
            try nested_worlds.append(allocator, NestedWorld{
                .result = falsePathConditionWorlds(state),
                .guard = pre_world.guard,
            });
            continue;
        }

        const post_result = try ContType.cont(allocator, pre_world.value, inner_pc, state, ctx);
        try nested_worlds.append(allocator, NestedWorld{
            .result = post_result,
            .guard = pre_world.guard,
        });
    }

    return joinMonad(allocator, nested_worlds.items, pre_worlds.validity_guard, state);
}

pub fn joinMonad(
    allocator: Allocator,
    nested_worlds: []const NestedWorld,
    pre_validity_guard: Bdd,
    state: *LazyKCState,
) CompileError!WorldsResult {
    var validity_guard = pre_validity_guard;
    if (!state.cfg.disable_validity_tracking) {
        for (nested_worlds) |nested| {
            const branch_validity_guard = try state.manager.bddImplies(nested.guard, nested.result.validity_guard);
            validity_guard = try state.manager.bddAnd(validity_guard, branch_validity_guard);
        }
    }

    var join_results: std.ArrayList(World) = .empty;
    defer join_results.deinit(allocator);

    var index_of_result = std.HashMap(*RuntimeValue, usize, RuntimeValueContext, 80).init(allocator);
    defer index_of_result.deinit();

    var constructor_worlds = std.StringHashMap(std.ArrayList(World)).init(allocator);
    defer {
        if (state.cfg.use_thunk_unions) {
            var it = constructor_worlds.iterator();
            while (it.next()) |entry| {
                entry.value_ptr.deinit(allocator);
            }
        }
        constructor_worlds.deinit();
    }

    for (nested_worlds) |nested| {
        defer freeWorldsSlice(allocator, nested.result.worlds);

        for (nested.result.worlds) |post_world| {
            const pre_and_post = try state.manager.bddAnd(post_world.guard, nested.guard);

            if (state.cfg.use_thunk_unions and post_world.value.data == .constructed) {
                const constructor = post_world.value.data.constructed.constructor;
                const entry = try constructor_worlds.getOrPut(constructor);
                if (!entry.found_existing) {
                    entry.value_ptr.* = std.ArrayList(World).empty;
                }
                try entry.value_ptr.append(allocator, World{
                    .value = post_world.value,
                    .guard = pre_and_post,
                });
                continue;
            }

            if (index_of_result.get(post_world.value)) |result_idx| {
                const old_guard = join_results.items[result_idx].guard;
                const new_guard = try state.manager.bddOr(old_guard, pre_and_post);
                join_results.items[result_idx].guard = new_guard;
            } else {
                const idx = join_results.items.len;
                try index_of_result.put(post_world.value, idx);
                try join_results.append(allocator, World{
                    .value = post_world.value,
                    .guard = pre_and_post,
                });
            }
        }
    }

    if (state.cfg.use_thunk_unions) {
        var ctor_iter = constructor_worlds.iterator();
        while (ctor_iter.next()) |entry| {
            const constructor = entry.key_ptr.*;
            const worlds = entry.value_ptr.items;

            if (worlds.len == 0) {
                continue;
            }

            var value_to_guard = std.HashMap(*RuntimeValue, Bdd, RuntimeValueContext, 80).init(allocator);
            defer value_to_guard.deinit();

            for (worlds) |world| {
                if (value_to_guard.get(world.value)) |old_guard| {
                    const new_guard = try state.manager.bddOr(old_guard, world.guard);
                    try value_to_guard.put(world.value, new_guard);
                } else {
                    try value_to_guard.put(world.value, world.guard);
                }
            }

            if (value_to_guard.count() <= 1) {
                var single_iter = value_to_guard.iterator();
                while (single_iter.next()) |val_entry| {
                    try join_results.append(allocator, World{
                        .value = val_entry.key_ptr.*,
                        .guard = val_entry.value_ptr.*,
                    });
                }
                continue;
            }

            var first_iter = value_to_guard.iterator();
            const first_entry = first_iter.next() orelse continue;
            const first_val = first_entry.key_ptr.*;
            if (first_val.data != .constructed) {
                var fallback_iter = value_to_guard.iterator();
                while (fallback_iter.next()) |val_entry| {
                    try join_results.append(allocator, World{
                        .value = val_entry.key_ptr.*,
                        .guard = val_entry.value_ptr.*,
                    });
                }
                continue;
            }

            const arg_count = first_val.data.constructed.args.len;
            var arg_inputs = try allocator.alloc(std.ArrayList(LazyKCThunkUnion.ThunkInput), arg_count);
            defer {
                for (arg_inputs) |*list| {
                    list.deinit(allocator);
                }
                allocator.free(arg_inputs);
            }
            for (arg_inputs) |*list| {
                list.* = .empty;
            }

            var can_union = true;
            var overall_guard = Bdd.FALSE;
            var value_iter = value_to_guard.iterator();
            while (value_iter.next()) |val_entry| {
                const val = val_entry.key_ptr.*;
                const guard = val_entry.value_ptr.*;
                overall_guard = try state.manager.bddOr(overall_guard, guard);

                if (val.data != .constructed) {
                    can_union = false;
                    break;
                }
                const c = val.data.constructed;
                if (c.args.len != arg_count) {
                    can_union = false;
                    break;
                }
                for (c.args, 0..) |arg, i| {
                    const can_union_arg = switch (arg.data) {
                        .lazy_kc_thunk, .lazy_kc_thunk_union => true,
                        else => false,
                    };
                    if (!can_union_arg) {
                        can_union = false;
                        break;
                    }
                    try arg_inputs[i].append(allocator, .{
                        .value = arg,
                        .outer_guard = guard,
                    });
                }
                if (!can_union) {
                    break;
                }
            }

            if (!can_union) {
                var fallback_iter = value_to_guard.iterator();
                while (fallback_iter.next()) |val_entry| {
                    try join_results.append(allocator, World{
                        .value = val_entry.key_ptr.*,
                        .guard = val_entry.value_ptr.*,
                    });
                }
                continue;
            }

            const union_args = try allocator.alloc(*RuntimeValue, arg_count);
            var created: usize = 0;
            errdefer {
                for (union_args[0..created]) |arg| {
                    arg.deinit(allocator);
                }
                allocator.free(union_args);
            }

            for (arg_inputs, 0..) |*list, i| {
                const thunk_union = try LazyKCThunkUnion.init(allocator, state.manager, list.items);
                const union_val = try RuntimeValue.initLazyKCThunkUnion(allocator, thunk_union);
                union_args[i] = union_val;
                created += 1;
            }

            const combined_val = try RuntimeValue.initConstructed(allocator, constructor, union_args);
            try join_results.append(allocator, World{
                .value = combined_val,
                .guard = overall_guard,
            });
        }
    }

    return WorldsResult{
        .worlds = try join_results.toOwnedSlice(allocator),
        .validity_guard = validity_guard,
    };
}
