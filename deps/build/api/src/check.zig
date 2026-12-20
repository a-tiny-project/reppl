const std = @import("std");
const module = @import("module.zig");
const steps = @import("step.zig");

const Original = struct {
    name: []const u8,
    step: *std.Build.Step,
};

pub fn registerTwins(b: *std.Build) void {
    registerTwinsInternal(b, null);
}

pub fn registerTwinsInto(b: *std.Build, index: *steps.Index) void {
    registerTwinsInternal(b, index);
}

fn registerTwinsInternal(b: *std.Build, index: ?*steps.Index) void {
    const arena = b.graph.arena;
    var originals: std.ArrayListUnmanaged(Original) = .empty;
    var iterator = b.top_level_steps.iterator();
    while (iterator.next()) |entry| {
        originals.append(arena, .{
            .name = entry.key_ptr.*,
            .step = &entry.value_ptr.*.step,
        }) catch @panic("OOM");
    }
    var projections: std.AutoHashMapUnmanaged(
        *std.Build.Step.Compile,
        *std.Build.Step.Compile,
    ) = .empty;
    var frontier: Frontier = .{ .arena = arena };
    for (originals.items) |original| {
        const name = b.fmt("{s}-check", .{original.name});
        if (b.top_level_steps.contains(name)) continue;
        const compiles = frontier.resolve(original.step);
        if (compiles.len == 0) continue;
        const twin = b.step(
            name,
            b.fmt(
                "Check {s} without emitting its products or running its effects",
                .{original.name},
            ),
        );
        for (compiles) |compile| {
            const entry = projections.getOrPut(arena, compile) catch @panic("OOM");
            if (!entry.found_existing) entry.value_ptr.* = project(compile);
            twin.dependOn(&entry.value_ptr.*.step);
        }
        if (index) |epoch| epoch.addStep(twin, .linked);
    }
}

const FrontierState = union(enum) {
    visiting,
    done: []const *std.Build.Step.Compile,
};

const Frontier = struct {
    arena: std.mem.Allocator,
    memo: std.AutoHashMapUnmanaged(*std.Build.Step, FrontierState) = .empty,
    dedup: std.AutoArrayHashMapUnmanaged(*std.Build.Step.Compile, void) = .empty,

    fn resolve(self: *Frontier, step: *std.Build.Step) []const *std.Build.Step.Compile {
        const entry = self.memo.getOrPut(self.arena, step) catch @panic("OOM");
        if (entry.found_existing) {
            return switch (entry.value_ptr.*) {
                .visiting => &.{},
                .done => |slice| slice,
            };
        }
        entry.value_ptr.* = .visiting;
        const result: []const *std.Build.Step.Compile = blk: {
            if (step.cast(std.Build.Step.Compile)) |compile| {
                const one = self.arena.alloc(*std.Build.Step.Compile, 1) catch @panic("OOM");
                one[0] = compile;
                break :blk one;
            }
            const deps = step.dependencies.items;
            if (deps.len == 0) break :blk &.{};
            if (deps.len == 1) break :blk self.resolve(deps[0]);
            for (deps) |dependency| _ = self.resolve(dependency);
            var single: ?[]const *std.Build.Step.Compile = null;
            var merged = false;
            for (deps) |dependency| {
                const child = switch (self.memo.get(dependency).?) {
                    .visiting => &.{},
                    .done => |slice| slice,
                };
                if (child.len == 0) continue;
                if (!merged) {
                    if (single == null) {
                        single = child;
                        continue;
                    }
                    self.dedup.clearRetainingCapacity();
                    for (single.?) |compile| {
                        self.dedup.put(self.arena, compile, {}) catch @panic("OOM");
                    }
                    merged = true;
                }
                for (child) |compile| {
                    self.dedup.put(self.arena, compile, {}) catch @panic("OOM");
                }
            }
            if (!merged) break :blk single orelse &.{};
            break :blk self.arena.dupe(*std.Build.Step.Compile, self.dedup.keys()) catch @panic("OOM");
        };
        self.memo.put(self.arena, step, .{ .done = result }) catch @panic("OOM");
        return result;
    }
};

pub fn project(original: *const std.Build.Step.Compile) *std.Build.Step.Compile {
    const b = original.step.owner;
    const projected = b.graph.arena.create(std.Build.Step.Compile) catch @panic("OOM");
    projected.* = original.*;
    projected.step = .init(.{
        .tag = .compile,
        .name = b.fmt("check {s}", .{original.step.name}),
        .owner = b,
        .max_rss = original.step.max_rss,
    });
    projected.step.dependencies.appendSlice(
        b.graph.arena,
        original.step.dependencies.items,
    ) catch @panic("OOM");
    inline for (@typeInfo(std.Build.Step.Compile).@"struct".field_names) |name| {
        if (@FieldType(std.Build.Step.Compile, name) ==
            std.Build.Configuration.OptionalGeneratedFileIndex)
        {
            @field(projected, name) = .none;
        }
    }
    std.debug.assert(projected != original);
    std.debug.assert(projected.root_module == original.root_module);
    return projected;
}

fn testBuild(allocator: std.mem.Allocator) !*std.Build {
    const graph = try allocator.create(std.Build.Graph);
    graph.* = .{
        .io = std.Options.debug_io,
        .arena = allocator,
        .zig_exe = "zig",
        .environ_map = .init(allocator),
        .host = .{ .query = .{}, .result = @import("builtin").target },
        .generated_files = .empty,
        .wip_configuration = .init(allocator),
    };
    return std.Build.create(graph, .cwd(), &.{});
}

fn testCompile(b: *std.Build) *std.Build.Step.Compile {
    const module_options = module.ModuleOptions{
        .target = b.graph.host,
        .optimize = .debug,
    };
    return b.addTest(.{
        .name = "sample",
        .root_module = b.createModule(module_options.createOptions(b, "sample.zig", &.{})),
        .filters = &.{"selected test"},
    });
}

fn testTwin(b: *std.Build, name: []const u8) !*std.Build.Step.Compile {
    const top = b.top_level_steps.get(name) orelse return error.CheckTwinMissing;
    try std.testing.expectEqual(@as(usize, 1), top.step.dependencies.items.len);
    return top.step.dependencies.items[0].cast(std.Build.Step.Compile) orelse
        error.CheckTwinDoesNotCompile;
}
