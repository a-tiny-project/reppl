const std = @import("std");

pub fn requireReachable(
    b: *std.Build,
    source: *std.Build.Step,
    target: *std.Build.Step,
    message: []const u8,
) void {
    if (!reaches(b, source, target)) @panic(message);
}

pub fn requireUnreachable(
    b: *std.Build,
    source: *std.Build.Step,
    target: *std.Build.Step,
    message: []const u8,
) void {
    if (reaches(b, source, target)) @panic(message);
}

fn reaches(
    b: *std.Build,
    source: *std.Build.Step,
    target: *std.Build.Step,
) bool {
    var visited: std.AutoHashMapUnmanaged(*std.Build.Step, void) = .empty;
    return reachesFrom(b, &visited, source, target);
}

fn reachesFrom(
    b: *std.Build,
    visited: *std.AutoHashMapUnmanaged(*std.Build.Step, void),
    source: *std.Build.Step,
    target: *std.Build.Step,
) bool {
    if (source == target) return true;
    const entry = visited.getOrPut(b.graph.arena, source) catch @panic("OOM");
    if (entry.found_existing) return false;
    for (source.dependencies.items) |dependency| {
        if (reachesFrom(b, visited, dependency, target)) return true;
    }
    return false;
}

pub const Edges = enum { declared, implied };

pub const Graph = struct {
    declared: []const *std.Build.Step,
    all: []const *std.Build.Step,
};

pub const Reach = enum(u8) {
    declared,
    linked,
    implied,
};

pub const ModuleReach = enum(u8) {
    linked,
    implied,
};

pub const Index = struct {
    build: *std.Build,
    visited: std.AutoArrayHashMapUnmanaged(*std.Build.Step, Reach) = .empty,
    modules: std.AutoArrayHashMapUnmanaged(*std.Build.Module, ModuleReach) = .empty,
    linked_pending: std.ArrayListUnmanaged(*std.Build.Step) = .empty,
    implied_pending: std.ArrayListUnmanaged(*std.Build.Step) = .empty,
    linked_module_queue: std.ArrayListUnmanaged(*std.Build.Module) = .empty,
    implied_module_queue: std.ArrayListUnmanaged(*std.Build.Module) = .empty,
    linked_module_cursor: usize = 0,
    implied_module_cursor: usize = 0,
    declared_count: usize = 0,
    compiles: std.ArrayListUnmanaged(*std.Build.Step.Compile) = .empty,
    owned_compiles: std.ArrayListUnmanaged(*std.Build.Step.Compile) = .empty,
    linked_compiles: std.ArrayListUnmanaged(*std.Build.Step.Compile) = .empty,

    pub fn discover(b: *std.Build) Index {
        var index: Index = .{ .build = b };
        const arena = b.graph.arena;
        for (b.top_level_steps.values()) |top_level| {
            index.linked_pending.append(arena, &top_level.step) catch @panic("OOM");
        }
        index.linked_pending.appendSlice(
            arena,
            &.{ &b.install_tls.step, &b.uninstall_tls.step },
        ) catch @panic("OOM");
        index.drainDeclared();
        index.drainLinked();
        index.drainImplied();
        return index;
    }

    pub fn declared(self: *const Index) []const *std.Build.Step {
        return self.visited.keys()[0..self.declared_count];
    }

    pub fn allSteps(self: *const Index) []const *std.Build.Step {
        return self.visited.keys();
    }

    pub fn allCompiles(self: *const Index) []const *std.Build.Step.Compile {
        return self.compiles.items;
    }

    pub fn ownedCompiles(self: *const Index) []const *std.Build.Step.Compile {
        return self.owned_compiles.items;
    }

    pub fn linkedCompiles(self: *const Index) []const *std.Build.Step.Compile {
        return self.linked_compiles.items;
    }

    pub fn addStep(self: *Index, step: *std.Build.Step, reach: Reach) void {
        const arena = self.build.graph.arena;
        if (reach != .implied) {
            self.linked_pending.append(arena, step) catch @panic("OOM");
            self.drainLinked();
        } else {
            self.implied_pending.append(arena, step) catch @panic("OOM");
        }
        self.drainImplied();
    }

    pub fn addDependencies(self: *Index, step: *std.Build.Step, reach: Reach) void {
        const arena = self.build.graph.arena;
        if (reach != .implied) {
            self.linked_pending.appendSlice(arena, step.dependencies.items) catch @panic("OOM");
            self.drainLinked();
        } else {
            self.implied_pending.appendSlice(arena, step.dependencies.items) catch @panic("OOM");
        }
        self.drainImplied();
    }

    pub fn addModule(self: *Index, root: *std.Build.Module, reach: ModuleReach) void {
        self.enqueueModule(root, reach);
        if (reach == .linked) self.drainLinked();
        self.drainImplied();
    }

    fn drainDeclared(self: *Index) void {
        while (self.linked_pending.pop()) |step| {
            self.recordStep(step, .declared);
        }
        self.declared_count = self.visited.count();
    }

    fn drainLinked(self: *Index) void {
        const arena = self.build.graph.arena;
        while (true) {
            if (self.linked_pending.pop()) |step| {
                self.recordStep(step, .linked);
            } else if (self.linked_module_cursor < self.linked_module_queue.items.len) {
                const reached = self.linked_module_queue.items[self.linked_module_cursor];
                self.linked_module_cursor += 1;
                for (reached.import_table.values()) |imported| {
                    self.enqueueModule(imported, .linked);
                }
                for (reached.link_objects.items) |object| {
                    if (object == .other_step) {
                        self.linked_pending.append(arena, &object.other_step.step) catch @panic("OOM");
                    }
                }
            } else break;
        }
    }

    fn drainImplied(self: *Index) void {
        while (true) {
            if (self.implied_pending.pop()) |step| {
                self.recordStep(step, .implied);
            } else if (self.implied_module_cursor < self.implied_module_queue.items.len) {
                const reached = self.implied_module_queue.items[self.implied_module_cursor];
                self.implied_module_cursor += 1;
                for (reached.import_table.values()) |imported| {
                    self.enqueueModule(imported, .implied);
                }
                appendImpliedModuleSteps(
                    self.build,
                    &self.implied_pending,
                    reached,
                    self.modules.get(reached).? == .linked,
                );
            } else break;
        }
    }

    fn recordStep(self: *Index, step: *std.Build.Step, reach: Reach) void {
        const arena = self.build.graph.arena;
        const entry = self.visited.getOrPut(arena, step) catch @panic("OOM");
        if (!entry.found_existing) {
            entry.value_ptr.* = reach;
            if (step.cast(std.Build.Step.Compile)) |compile| {
                self.compiles.append(arena, compile) catch @panic("OOM");
                if (step.owner == self.build) {
                    self.owned_compiles.append(arena, compile) catch @panic("OOM");
                }
                if (reach != .implied) {
                    self.linked_compiles.append(arena, compile) catch @panic("OOM");
                    self.enqueueModule(compile.root_module, .linked);
                } else {
                    self.enqueueModule(compile.root_module, .implied);
                }
            }
            const target = if (reach != .implied) &self.linked_pending else &self.implied_pending;
            target.appendSlice(arena, step.dependencies.items) catch @panic("OOM");
            return;
        }
        if (reach != .implied and entry.value_ptr.* == .implied) {
            entry.value_ptr.* = .linked;
            if (step.cast(std.Build.Step.Compile)) |compile| {
                self.linked_compiles.append(arena, compile) catch @panic("OOM");
                self.enqueueModule(compile.root_module, .linked);
            }
            self.linked_pending.appendSlice(arena, step.dependencies.items) catch @panic("OOM");
        }
    }

    fn enqueueModule(self: *Index, reached: *std.Build.Module, reach: ModuleReach) void {
        const arena = self.build.graph.arena;
        const entry = self.modules.getOrPut(arena, reached) catch @panic("OOM");
        if (!entry.found_existing) {
            entry.value_ptr.* = reach;
            if (reach == .linked) {
                self.linked_module_queue.append(arena, reached) catch @panic("OOM");
            }
            self.implied_module_queue.append(arena, reached) catch @panic("OOM");
            return;
        }
        if (reach == .linked and entry.value_ptr.* == .implied) {
            entry.value_ptr.* = .linked;
            self.linked_module_queue.append(arena, reached) catch @panic("OOM");
        }
    }
};

pub fn reachable(b: *std.Build, comptime edges: Edges) []const *std.Build.Step {
    return discover(b, edges).all;
}

pub fn discover(b: *std.Build, comptime edges: Edges) Graph {
    if (edges == .implied) {
        const index = Index.discover(b);
        return .{ .declared = index.declared(), .all = index.allSteps() };
    }
    const arena = b.graph.arena;
    var index: Index = .{ .build = b };
    for (b.top_level_steps.values()) |top_level| {
        index.linked_pending.append(arena, &top_level.step) catch @panic("OOM");
    }
    index.linked_pending.appendSlice(
        arena,
        &.{ &b.install_tls.step, &b.uninstall_tls.step },
    ) catch @panic("OOM");
    index.drainDeclared();
    const all = index.declared();
    return .{ .declared = all, .all = all };
}

fn appendImpliedModuleSteps(
    b: *std.Build,
    pending: *std.ArrayListUnmanaged(*std.Build.Step),
    reached: *std.Build.Module,
    skip_linked_other_step: bool,
) void {
    const arena = b.graph.arena;
    if (reached.root_source_file) |path| appendProducer(b, pending, path);
    for (reached.include_dirs.items) |include| switch (include) {
        .path,
        .path_system,
        .path_after,
        .framework_path,
        .framework_path_system,
        .embed_path,
        => |path| appendProducer(b, pending, path),
        .other_step => |other| pending.append(arena, &other.step) catch @panic("OOM"),
        .config_header_step => |other| pending.append(arena, &other.step) catch @panic("OOM"),
    };
    for (reached.lib_paths.items) |path| appendProducer(b, pending, path);
    for (reached.rpaths.items) |rpath| switch (rpath) {
        .lazy_path => |path| appendProducer(b, pending, path),
        .special => {},
    };
    for (reached.link_objects.items) |object| switch (object) {
        .static_path, .assembly_file => |path| appendProducer(b, pending, path),
        .other_step => |other| if (!skip_linked_other_step) {
            pending.append(arena, &other.step) catch @panic("OOM");
        },
        .system_lib => {},
        .c_source_file => |source| appendProducer(b, pending, source.file),
        .c_source_files => |sources| appendProducer(b, pending, sources.root),
        .win32_resource_file => |resource_file| {
            appendProducer(b, pending, resource_file.file);
            for (resource_file.include_paths) |path| appendProducer(b, pending, path);
        },
    };
}

fn appendProducer(
    b: *std.Build,
    pending: *std.ArrayListUnmanaged(*std.Build.Step),
    path: std.Build.LazyPath,
) void {
    switch (path) {
        .generated => |generated| {
            const producer = b.graph.generated_files.items[@backingInt(generated.index)];
            pending.append(b.graph.arena, producer) catch @panic("OOM");
        },
        .src_path, .cwd_relative, .relative, .dependency => {},
    }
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

fn containsStep(haystack: []const *std.Build.Step, needle: *std.Build.Step) bool {
    return std.mem.indexOfScalar(*std.Build.Step, haystack, needle) != null;
}

fn containsCompile(
    haystack: []const *std.Build.Step.Compile,
    needle: *std.Build.Step.Compile,
) bool {
    return std.mem.indexOfScalar(*std.Build.Step.Compile, haystack, needle) != null;
}
