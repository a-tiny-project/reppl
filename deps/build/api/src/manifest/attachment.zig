const std = @import("std");
const build = @import("../root.zig");
const manifest = @import("root.zig");
const invocation = @import("../invocation/root.zig");

const maximum_compilers = 4096;
const unavailable_source =
    "pub const qualified = false;\n" ++
    "pub const refusal = \"UnrecordedCompilerBuild\";\n" ++
    "pub const bytes: []const u8 = &.{};\n";

pub const Inputs = struct {
    manifest: manifest.Manifest,
    invocation: std.Build.LazyPath,
    compilation: std.Build.LazyPath,
};

pub fn attach(b: *std.Build, module: *std.Build.Module) void {
    std.debug.assert(!module.import_table.contains(manifest.graph.import_name));
    const marker = b.createModule(.{});
    registerMarker(b, marker);
    module.addImport(manifest.graph.import_name, marker);
}

fn registerMarker(b: *std.Build, marker: *std.Build.Module) void {
    const source = b.addWriteFiles().add("compiler.zig", unavailable_source);
    marker.root_source_file = source;
    b.modules.put(b.graph.arena, b.fmt("tiny-derived-compiler-marker/v1/{d}", .{@backingInt(source.generated.index)}), marker) catch @panic("OOM");
}

pub fn isMarker(module: *std.Build.Module) bool {
    const source = module.root_source_file orelse return false;
    if (source != .generated) return false;
    const graph = module.owner.graph;
    const owner = graph.generated_files.items[@backingInt(source.generated.index)].owner;
    const key = owner.fmt("tiny-derived-compiler-marker/v1/{d}", .{@backingInt(source.generated.index)});
    return (owner.modules.get(key) orelse return false) == module;
}

pub fn finalize(b: *std.Build) !void {
    try finalizeInternal(b, null);
}

pub fn finalizeFromIndex(b: *std.Build, index: *build.step.Index) !void {
    try finalizeInternal(b, index);
}

fn finalizeInternal(b: *std.Build, index: ?*build.step.Index) !void {
    if (!b.isRoot()) return;
    const collected = if (index) |epoch|
        collectCompilersFromLinked(b, epoch.linkedCompiles())
    else
        collectCompilers(b);
    const compilers = collected catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        const reason = @errorName(err);
        manifest.binding.registration.refuseAll(b, reason);
        const refusal_source = try refuseAttachedMarkers(b, reason);
        if (index) |epoch| if (refusal_source) |source| if (source == .generated) {
            const producer = b.graph.generated_files.items[@backingInt(source.generated.index)];
            epoch.addStep(producer, .implied);
        };
        return;
    };
    var selected_count: usize = 0;
    for (compilers) |compile| {
        if (manifest.binding.registration.find(compile) != null) selected_count += 1;
    }
    if (selected_count > manifest.binding.model.maximum_bindings) return error.CompilerBindingCountExceeded;
    const record = try invocation.configuration.observe(b) orelse {
        for (compilers) |compile| manifest.binding.registration.refuse(compile, "UnrecordedCompilerBuild");
        return;
    };
    const generator = manifest.Generator.init(b);
    const toolchain = generator.toolchain();
    const Pending = struct {
        compile: *std.Build.Step.Compile,
        markers: []const *std.Build.Module,
        inputs: ?Inputs = null,
        refusal: ?[]const u8 = null,
    };
    var workspace = try manifest.graph.Workspace.init(b.graph.arena, .{});
    var pending: std.ArrayList(Pending) = .empty;
    for (compilers) |compile| {
        const markers = isolate(b, compile, manifest.binding.registration.find(compile) != null) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            manifest.binding.registration.refuse(compile, @errorName(err));
            continue;
        };
        if (markers.len == 0) continue;
        try pending.append(b.graph.arena, .{ .compile = compile, .markers = markers });
    }
    for (pending.items) |*item| {
        item.inputs = qualify(b, generator, toolchain, record, item.compile, item.markers, &workspace) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            item.refusal = try refusal(b, &workspace, err);
            continue;
        };
    }
    for (pending.items) |item| {
        if (item.inputs) |inputs| {
            for (item.markers) |marker| marker.root_source_file = inputs.manifest.source;
            manifest.binding.registration.qualify(item.compile, inputs);
        } else {
            const reason = item.refusal.?;
            manifest.binding.registration.refuse(item.compile, reason);
            const text = try std.fmt.allocPrint(b.graph.arena, "pub const qualified = false;\npub const refusal = \"{s}\";\n" ++
                "pub const bytes: []const u8 = &.{{}};\n", .{reason});
            const source = b.addWriteFiles().add("compiler.zig", text);
            for (item.markers) |marker| marker.root_source_file = source;
        }
        if (index) |epoch| {
            epoch.addModule(item.compile.root_module, .implied);
            if (manifest.binding.registration.find(item.compile)) |selected| {
                epoch.addDependencies(&selected.step.step, .implied);
            }
        }
    }
}

fn refuseAttachedMarkers(b: *std.Build, reason: []const u8) !?std.Build.LazyPath {
    const marker_prefix = "tiny-derived-compiler-marker/v1/";
    const text = try std.fmt.allocPrint(b.graph.arena, "pub const qualified = false;\npub const refusal = \"{s}\";\n" ++
        "pub const bytes: []const u8 = &.{{}};\n", .{reason});
    var source: ?std.Build.LazyPath = null;
    var owners: std.AutoHashMapUnmanaged(*std.Build, void) = .empty;
    try owners.put(b.graph.arena, b, {});
    for (b.graph.generated_files.items) |step| {
        try owners.put(b.graph.arena, step.owner, {});
    }
    var owner_it = owners.keyIterator();
    while (owner_it.next()) |owner| {
        for (owner.*.modules.keys(), owner.*.modules.values()) |name, module| {
            if (!std.mem.startsWith(u8, name, marker_prefix)) continue;
            if (source == null) source = b.addWriteFiles().add("compiler.zig", text);
            module.root_source_file = source.?;
        }
    }
    return source;
}

fn refusal(b: *std.Build, workspace: *manifest.graph.Workspace, err: anyerror) ![]const u8 {
    const walks = &workspace.walks;
    switch (err) {
        error.CompilerInputRunCountExceeded => {
            const limit = workspace.qualify_runs.len;
            return std.fmt.allocPrint(b.graph.arena, "{s} limit={d} used={d} requested={d}", .{
                @errorName(err), limit, limit, 1,
            });
        },
        error.CompilerSourceRootCountExceeded,
        error.CompilerSourceDirectoryCountExceeded,
        error.CompilerRememberedSourceCountExceeded,
        error.CompilerSourceWalkBytesExceeded,
        => {},
        else => return @errorName(err),
    }
    const overload = walks.overload.?;
    return std.fmt.allocPrint(b.graph.arena, "{s} limit={d} used={d} requested={d}", .{
        @errorName(err), overload.capacity, overload.used, overload.requested,
    });
}

fn qualify(
    b: *std.Build,
    generator: manifest.Generator,
    toolchain: manifest.Manifest,
    record: invocation.Record,
    compile: *std.Build.Step.Compile,
    markers: []const *std.Build.Module,
    workspace: *manifest.graph.Workspace,
) !Inputs {
    var inputs = manifest.paths.Inputs{
        .build = b,
        .walks = &workspace.walks,
        .runs = .{ .storage = workspace.qualify_runs },
    };
    const invocation_bytes = try std.json.Stringify.valueAlloc(b.graph.arena, record, .{});
    const invocation_path = b.addWriteFiles().add("invocation.json", invocation_bytes);
    try inputs.file(invocation_path, "invocation.json");
    try manifest.foreign.capture(&inputs, record);
    const snapshot = try manifest.graph.capture(b, compile, markers, workspace);
    if (snapshot.native_discovery) return error.UnqualifiedCompilerNativeDiscovery;
    const prefix = "compilations/0";
    const start = try inputs.runs.begin(&inputs.files);
    for (snapshot.files) |file| {
        var scoped = file;
        scoped.identity.path = b.pathJoin(&.{ prefix, file.identity.path });
        try manifest.source.append(b, &inputs.files, scoped);
    }
    inputs.runs.end(&inputs.files, start);
    manifest.source.merge(inputs.files.items, inputs.runs.items(), workspace.merge_files, &workspace.qualified);
    const captured = generator.captureCompilation(inputs.files.items, toolchain, snapshot.bytes);
    return .{ .manifest = captured, .invocation = invocation_path, .compilation = captured.compilation.? };
}

pub fn isolate(
    b: *std.Build,
    compile: *std.Build.Step.Compile,
    require_marker: bool,
) ![]const *std.Build.Module {
    const allocator = b.graph.arena;
    var modules: std.AutoArrayHashMapUnmanaged(*std.Build.Module, *std.Build.Module) = .empty;
    try modules.put(allocator, compile.root_module, undefined);
    var has_marker = false;
    var cursor: usize = 0;
    while (cursor < modules.count()) : (cursor += 1) {
        const module = modules.keys()[cursor];
        if (module.import_table.count() > manifest.graph.maximum_imports) {
            return error.CompilerImportCountExceeded;
        }
        for (module.import_table.values()) |imported| {
            has_marker = has_marker or isMarker(imported);
            if (modules.contains(imported)) continue;
            if (modules.count() == manifest.graph.maximum_modules) {
                return error.CompilerModuleCountExceeded;
            }
            try modules.put(allocator, imported, undefined);
        }
    }
    if (!has_marker and !require_marker) return &.{};
    if (!has_marker and compile.root_module.import_table.contains(manifest.graph.import_name)) return error.CompilerBindingMarkerNameConflict;
    for (modules.keys(), modules.values()) |original, *replacement| {
        const copied = try allocator.create(std.Build.Module);
        copied.* = original.*;
        copied.import_table = .empty;
        copied.cached_graph = .{ .modules = &.{}, .names = &.{} };
        if (isMarker(original)) registerMarker(b, copied);
        replacement.* = copied;
    }
    var markers: std.ArrayList(*std.Build.Module) = .empty;
    for (modules.keys(), modules.values()) |original, copied| {
        for (original.import_table.keys(), original.import_table.values()) |name, imported| {
            const replacement = modules.get(imported).?;
            copied.addImport(name, replacement);
            if (isMarker(imported)) {
                const present = for (markers.items) |marker| {
                    if (marker == replacement) break true;
                } else false;
                if (!present) try markers.append(allocator, replacement);
            }
        }
    }
    compile.root_module = modules.get(compile.root_module).?;
    if (!has_marker) {
        attach(b, compile.root_module);
        try markers.append(allocator, compile.root_module.import_table.get(manifest.graph.import_name).?);
    }
    build.applyGeneratedInputPolicy(compile);
    return markers.items;
}

pub fn emits(compile: *const std.Build.Step.Compile) bool {
    inline for (@typeInfo(std.Build.Step.Compile).@"struct".field_names) |name| {
        if (@FieldType(std.Build.Step.Compile, name) ==
            std.Build.Configuration.OptionalGeneratedFileIndex)
        {
            if (@field(compile, name) != .none) return true;
        }
    }
    return false;
}

fn collectCompilersFromLinked(
    b: *std.Build,
    linked_compiles: []const *std.Build.Step.Compile,
) ![]*std.Build.Step.Compile {
    var result: std.ArrayList(*std.Build.Step.Compile) = .empty;
    var checked_modules: std.AutoHashMapUnmanaged(*std.Build.Module, void) = .empty;
    for (linked_compiles) |compile| {
        if (emits(compile)) {
            if (result.items.len == maximum_compilers) return error.CompilerCountExceeded;
            try result.append(b.graph.arena, compile);
        }
        const modules = compile.root_module.getGraph().modules;
        if (modules.len > manifest.graph.maximum_modules) return error.CompilerModuleCountExceeded;
        for (modules) |module| {
            const entry = try checked_modules.getOrPut(b.graph.arena, module);
            if (entry.found_existing) continue;
            if (module.link_objects.items.len > manifest.linked.maximum_references) {
                return error.CompilerReferenceCountExceeded;
            }
        }
    }
    std.mem.sort(*std.Build.Step.Compile, result.items, {}, compareCompileName);
    return result.toOwnedSlice(b.graph.arena);
}

fn compareCompileName(_: void, a: *std.Build.Step.Compile, c: *std.Build.Step.Compile) bool {
    return std.mem.lessThan(u8, a.step.name, c.step.name);
}

fn collectCompilers(b: *std.Build) ![]*std.Build.Step.Compile {
    var pending: std.ArrayList(*std.Build.Step) = .empty;
    var seen: std.AutoHashMapUnmanaged(*std.Build.Step, void) = .empty;
    var result: std.ArrayList(*std.Build.Step.Compile) = .empty;
    for (b.top_level_steps.values()) |top| try pending.append(b.graph.arena, &top.step);
    while (pending.pop()) |step| {
        const entry = try seen.getOrPut(b.graph.arena, step);
        if (entry.found_existing) continue;
        if (step.cast(std.Build.Step.Compile)) |compile| {
            if (emits(compile)) {
                if (result.items.len == maximum_compilers) return error.CompilerCountExceeded;
                try result.append(b.graph.arena, compile);
            }
            const modules = compile.root_module.getGraph().modules;
            if (modules.len > manifest.graph.maximum_modules) return error.CompilerModuleCountExceeded;
            for (modules) |module| {
                if (module.link_objects.items.len > manifest.linked.maximum_references) return error.CompilerReferenceCountExceeded;
                for (module.link_objects.items) |object| {
                    if (object == .other_step) try pending.append(b.graph.arena, &object.other_step.step);
                }
            }
        }
        try pending.appendSlice(b.graph.arena, step.dependencies.items);
    }
    std.mem.sort(*std.Build.Step.Compile, result.items, {}, compareCompileName);
    return result.toOwnedSlice(b.graph.arena);
}
