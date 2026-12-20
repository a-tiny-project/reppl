const std = @import("std");
const builtin = @import("builtin");
const backend = @import("backend.zig");
const module = @import("module.zig");
const own = @import("own.zig");
const manifest = @import("manifest/root.zig");
const invocation = @import("invocation/root.zig");

pub const Lifetime = enum {
    one_shot,
    persistent,
};

pub const WatchResponse = enum {
    rebuild,
    restart,
};

pub const StateLifetime = enum {
    process_local,
    cache_persistent,
};

pub const CompilerIncrementalPolicy = enum {
    inherit,
    one_shot,
};

pub const selected_step_option = invocation.arguments.selected_step_option;
pub const receipt_directory_option = invocation.arguments.receipt_directory_option;
pub const receipt_token_option = invocation.arguments.receipt_token_option;
pub const external_marker_option = invocation.arguments.external_marker_option;
pub const request_file_option = invocation.arguments.request_file_option;

pub const Observation = struct {
    selected_step: []const u8,
    receipt_directory: []const u8,
    receipt_token: []const u8,
    marker: std.Build.LazyPath,
    request_file: ?[]const u8,
};

pub const MarkerExecutable = union(enum) {
    artifact: *std.Build.Step.Compile,
    external: []const u8,
};

pub const Toolchain = struct {
    zig_version: []const u8,
    source_identity: []const u8,
    fork_identity: []const u8,
    host_os: std.Target.Os.Tag,
    host_arch: std.Target.Cpu.Arch,
    compiler_backend: std.builtin.CompilerBackend,

    pub fn matches(expected: Toolchain, observed: Toolchain) bool {
        return std.mem.eql(u8, expected.zig_version, observed.zig_version) and
            std.mem.eql(u8, expected.source_identity, observed.source_identity) and
            std.mem.eql(u8, expected.fork_identity, observed.fork_identity) and
            expected.host_os == observed.host_os and
            expected.host_arch == observed.host_arch and
            expected.compiler_backend == observed.compiler_backend;
    }
};

pub const Audit = struct {
    zig_version: []const u8,
    toolchain: Toolchain,
    native_elf_linker_state: StateLifetime,
    assembly_file_edit: WatchResponse,
    build_graph_edit: WatchResponse,
    k0_root_compiler_incremental: CompilerIncrementalPolicy,
    generated_native_inputs_compiler_incremental: CompilerIncrementalPolicy,
    generated_module_inputs_compiler_incremental: CompilerIncrementalPolicy,
};

const audited_toolchain = Toolchain{
    .zig_version = "0.17.0",
    .source_identity = "9f7df7deeec4a0e49f610a4c6a1380933dd36d1b64a52961f506d39bf3485b10",
    .fork_identity = "225e8b6751f71c097b270549eb74fc430d10245a71589ddd406bf241698b8b1e",
    .host_os = .linux,
    .host_arch = .x86_64,
    .compiler_backend = .stage2_x86_64,
};

pub const audit = Audit{
    .zig_version = audited_toolchain.zig_version,
    .toolchain = audited_toolchain,
    .native_elf_linker_state = .process_local,
    .assembly_file_edit = .restart,
    .build_graph_edit = .restart,
    .k0_root_compiler_incremental = .one_shot,
    .generated_native_inputs_compiler_incremental = .one_shot,
    .generated_module_inputs_compiler_incremental = .one_shot,
};

const one_shot_arguments = [_][]const u8{
    "build",
    "-fno-incremental",
};
const one_shot_compiler_arguments = [_][]const u8{
    "-fno-incremental",
};
const persistent_arguments = [_][]const u8{
    "build",
    "-fincremental",
    "--watch",
};
const live_compiler_arguments = [_][]const u8{
    "-fincremental",
};

pub fn configure(b: *std.Build) *std.Build.Step.Compile {
    const marker = addMarker(b);
    const run = b.addSystemCommand(&.{b.graph.zig_exe});
    run.addArgs(buildArguments(.persistent));
    run.addPrefixedFileArg(
        b.fmt("-D{s}=", .{external_marker_option}),
        marker.getEmittedBin(),
    );
    run.setName("watch build with incremental compilation");
    run.setCwd(b.path("."));
    run.stdio = .inherit;
    run.has_side_effects = true;
    run.addPassthruArgs();
    const step = b.step(
        "watch",
        "Watch a graph-owned step; delegated root steps expose <step>-watch",
    );
    step.dependOn(&run.step);
    return marker;
}

const marker_name = "tiny-build-iteration-marker";

pub fn addMarker(b: *std.Build) *std.Build.Step.Compile {
    const source = b.addWriteFiles().add(
        "tiny-build-iteration-marker.zig",
        own.bytes(b, "src/marker.zig"),
    );
    const module_options = module.ModuleOptions.host(b, .debug, "");
    const marker = b.addExecutable(.{
        .name = marker_name,
        .root_module = b.createModule(
            module_options.createOptionsWithRoot(source, &.{}),
        ),
        .use_llvm = backend.hostTool(b),
    });
    applyCompilerIncrementalPolicy(marker, .one_shot);
    return marker;
}

pub fn finalize(
    b: *std.Build,
    local_marker: *std.Build.Step.Compile,
    compiles: []const *std.Build.Step.Compile,
) void {
    const marker_path = scalarOption(
        b,
        external_marker_option,
        "Executable for an external iteration completion marker",
    );
    const selected_step = scalarOption(
        b,
        selected_step_option,
        "Top-level step observed by the machine iteration completion marker",
    );
    const receipt_directory = scalarOption(
        b,
        receipt_directory_option,
        "Directory for machine iteration completion markers",
    );
    const receipt_token = scalarOption(
        b,
        receipt_token_option,
        "Token shared by one machine iteration observation lane",
    );
    const request_file = scalarOption(
        b,
        request_file_option,
        "Await request file that invalidates one observed generation",
    );
    const observed = marker_path != null or selected_step != null or
        receipt_directory != null or receipt_token != null or request_file != null;
    const launch_values = [_]?[]const u8{ marker_path, receipt_directory, receipt_token, request_file };
    if (observed) requireUnforwarded(b);
    settleStableRoots(b, compiles, if (observed) .{ .marker = marker_path, .values = &launch_values } else null);
    if (b.top_level_steps.contains("iteration-observe")) return;
    if (!observed) return;
    const selected_name = selected_step orelse
        @panic("iteration observation requires a selected step");
    const directory = receipt_directory orelse
        @panic("iteration observation requires a receipt directory");
    const token = receipt_token orelse
        @panic("iteration observation requires a receipt token");
    if (request_file) |path| {
        if (!std.fs.path.isAbsolute(path)) {
            @panic("iteration request file must be absolute");
        }
    }
    if (marker_path) |path| {
        if (path.len == 0) @panic("external iteration marker path is empty");
    }
    if (std.mem.eql(u8, selected_name, "iteration-observe") or
        std.mem.eql(u8, selected_name, "watch"))
    {
        @panic("iteration observer cannot observe itself or the root watcher");
    }
    const selected = b.top_level_steps.get(selected_name) orelse
        std.debug.panic("unknown iteration step '{s}'", .{selected_name});
    const marker_step = addObservation(
        b,
        if (marker_path) |path|
            .{ .external = path }
        else
            .{ .artifact = local_marker },
        &selected.step,
        directory,
        token,
        selected_name,
        request_file,
    );
    const step = b.step(
        "iteration-observe",
        "Run one selected step and write a machine completion marker",
    );
    step.dependOn(marker_step);
}

pub fn addObservation(
    b: *std.Build,
    executable: MarkerExecutable,
    selected: *std.Build.Step,
    receipt_directory: []const u8,
    receipt_token: []const u8,
    selected_step: []const u8,
    request_file: ?[]const u8,
) *std.Build.Step {
    std.debug.assert(std.fs.path.isAbsolute(receipt_directory));
    std.debug.assert(receipt_token.len != 0);
    std.debug.assert(selected_step.len != 0);
    if (request_file) |path| std.debug.assert(std.fs.path.isAbsolute(path));

    if (request_file == null) {
        const complete = addMarkerCommand(b, executable);
        complete.setName("write machine iteration completion marker");
        complete.addArgs(&.{
            "complete",
            receipt_directory,
            receipt_token,
            selected_step,
        });
        complete.step.dependOn(selected);
        return &complete.step;
    }

    const trigger = addMarkerProcess(b, executable);
    trigger.setName("snapshot iteration await request");
    trigger.addArg("trigger");
    trigger.addFileArg2(
        b.graph.cwdRelativePath(request_file.?),
        .{ .make_absolute = true },
    );
    const request_snapshot = trigger.addOutputFileArg2(
        "iteration-request",
        .{ .make_absolute = true },
    );

    const begin = addMarkerCommand(b, executable);
    begin.setName("capture requested machine iteration generation");
    begin.addArgs(&.{
        "begin",
        receipt_directory,
        receipt_token,
        selected_step,
    });
    begin.addFileArg2(request_snapshot, .{ .make_absolute = true });
    selected.dependOn(&begin.step);

    const finish = addMarkerCommand(b, executable);
    finish.setName("write machine iteration completion marker");
    finish.addArgs(&.{
        "finish",
        receipt_directory,
        receipt_token,
        selected_step,
    });
    finish.step.dependOn(selected);
    return &finish.step;
}

fn addMarkerCommand(
    b: *std.Build,
    executable: MarkerExecutable,
) *std.Build.Step.Run {
    const run = addMarkerProcess(b, executable);
    run.has_side_effects = true;
    return run;
}

fn addMarkerProcess(
    b: *std.Build,
    executable: MarkerExecutable,
) *std.Build.Step.Run {
    const run = switch (executable) {
        .artifact => |artifact| b.addRunArtifact(artifact),
        .external => |path| b.addSystemCommand(&.{path}),
    };
    run.setCwd(b.path("."));
    return run;
}

fn scalarOption(
    b: *std.Build,
    name: []const u8,
    description: []const u8,
) ?[]const u8 {
    if (!b.available_options_map.contains(name)) {
        return b.option([]const u8, name, description);
    }
    const option = b.user_input_options.get(name) orelse return null;
    return switch (option) {
        .scalar => |value| value,
        else => std.debug.panic("iteration option '-D{s}' must be a string", .{name}),
    };
}

pub fn appendObservation(
    b: *std.Build,
    run: *std.Build.Step.Run,
    observation: Observation,
) void {
    std.debug.assert(observation.selected_step.len != 0);
    std.debug.assert(std.fs.path.isAbsolute(observation.receipt_directory));
    std.debug.assert(observation.receipt_token.len != 0);
    run.addArg(b.fmt(
        "-D{s}={s}",
        .{ selected_step_option, observation.selected_step },
    ));
    run.addArg(b.fmt(
        "-D{s}={s}",
        .{ receipt_directory_option, observation.receipt_directory },
    ));
    run.addArg(b.fmt(
        "-D{s}={s}",
        .{ receipt_token_option, observation.receipt_token },
    ));
    run.addPrefixedFileArg(
        b.fmt("-D{s}=", .{external_marker_option}),
        observation.marker,
    );
    if (observation.request_file) |path| {
        run.addArg(b.fmt("-D{s}={s}", .{ request_file_option, path }));
    }
}

pub fn buildArguments(lifetime: Lifetime) []const []const u8 {
    return switch (lifetime) {
        .one_shot => &one_shot_arguments,
        .persistent => &persistent_arguments,
    };
}

pub fn liveCompilerArguments() []const []const u8 {
    return &live_compiler_arguments;
}

pub fn compilerIncrementalArguments(
    policy: CompilerIncrementalPolicy,
) []const []const u8 {
    return switch (policy) {
        .inherit => &.{},
        .one_shot => &one_shot_compiler_arguments,
    };
}

pub fn applyCompilerIncrementalPolicy(
    compile: *std.Build.Step.Compile,
    policy: CompilerIncrementalPolicy,
) void {
    compile.incremental = compilerIncremental(policy);
}

pub fn applyGeneratedInputPolicy(compile: *std.Build.Step.Compile) void {
    if (compile.incremental == false) return;
    switch (generatedTrigger(compile)) {
        .none => {},
        .native => applyCompilerIncrementalPolicy(compile, audit.generated_native_inputs_compiler_incremental),
        .module => applyCompilerIncrementalPolicy(compile, audit.generated_module_inputs_compiler_incremental),
        .stable => {
            const owner = compile.step.owner;
            owner.addNamedLazyPath(flipKey(compile, compile.incremental), stableTrigger(compile).?);
            applyCompilerIncrementalPolicy(compile, audit.generated_module_inputs_compiler_incremental);
        },
    }
}

const Trigger = enum { none, stable, module, native };

fn generatedTrigger(compile: *std.Build.Step.Compile) Trigger {
    for ([_]?std.Build.LazyPath{
        compile.linker_script,
        compile.version_script,
        compile.libc_file,
        compile.win32_manifest,
        compile.win32_module_definition,
        compile.entitlements,
    }) |path| {
        if (path) |input| {
            if (input == .generated) return .native;
        }
    }
    var trigger: Trigger = .none;
    for (compile.root_module.getGraph().modules) |imported| {
        if (imported.root_source_file) |path| {
            if (path == .generated) {
                if (stableProducer(imported) == null) return .module;
                trigger = .stable;
            }
        }
        if (hasGeneratedNativeInput(imported)) return .native;
    }
    return trigger;
}

const Producer = union(enum) {
    options: *std.Build.Step.Options,
    write_file: *std.Build.Step.WriteFile,
    run: RunOutput,

    fn step(producer: Producer) *std.Build.Step {
        return switch (producer) {
            .run => |output| &output.run.step,
            inline else => |value| &value.step,
        };
    }
};

const RunOutput = struct {
    run: *std.Build.Step.Run,
    basename: []const u8,
};

fn stableProducer(imported: *const std.Build.Module) ?Producer {
    const path = imported.root_source_file orelse return null;
    if (path != .generated) return null;
    const generated = path.generated;
    if (generated.up != 0) return null;
    const producer = imported.owner.graph.generated_files.items[@backingInt(generated.index)];
    if (producer.cast(std.Build.Step.Run)) |run| {
        const basename = if (generated.sub_path.len == 0)
            runOutputName(run, generated.index) orelse return null
        else if (run.step.owner.named_lazy_paths.contains(runDirectoryKey(run, generated.sub_path)))
            generated.sub_path
        else
            return null;
        if (!plainRelative(basename) or std.mem.indexOfScalar(u8, basename, '/') != null) return null;
        if (!reachCacheable(imported.owner.graph.arena, &run.step)) return null;
        return .{ .run = .{ .run = run, .basename = basename } };
    }
    if (producer.cast(std.Build.Step.Options)) |options| {
        if (generated.sub_path.len != 0) return null;
        return .{ .options = options };
    }
    const write_file = producer.cast(std.Build.Step.WriteFile) orelse return null;
    if (write_file.mode != .whole_cached or write_file.directories.items.len != 0) return null;
    const wip = &imported.owner.graph.wip_configuration;
    var names_root = false;
    for (write_file.embeds.items) |embed| {
        const name = wip.stringSlice(embed.sub_path);
        if (!plainRelative(name)) return null;
        names_root = names_root or std.mem.eql(u8, name, generated.sub_path);
    }
    for (write_file.copies.items) |copy| {
        switch (copy.src_file) {
            .src_path, .dependency => {},
            .generated, .cwd_relative, .relative => return null,
        }
        const name = wip.stringSlice(copy.sub_path);
        if (!plainRelative(name)) return null;
        names_root = names_root or std.mem.eql(u8, name, generated.sub_path);
    }
    if (!names_root) return null;
    return .{ .write_file = write_file };
}

fn plainRelative(path: []const u8) bool {
    if (path.len == 0 or path[0] == '/' or std.mem.indexOfScalar(u8, path, '\\') != null) return false;
    var parts = std.mem.splitScalar(u8, path, '/');
    while (parts.next()) |part| {
        if (part.len == 0 or std.mem.eql(u8, part, ".") or std.mem.eql(u8, part, "..")) return false;
    }
    return true;
}

fn stableTrigger(compile: *std.Build.Step.Compile) ?std.Build.LazyPath {
    for (compile.root_module.getGraph().modules) |imported| {
        if (stableProducer(imported) != null) return imported.root_source_file.?;
    }
    return null;
}

fn flipKey(compile: *const std.Build.Step.Compile, prior: ?bool) []const u8 {
    const state = if (prior == true) "incremental" else "inherit";
    return compile.step.owner.fmt("tiny.stable-one-shot/v1/{s}/{x}", .{ state, @intFromPtr(compile) });
}

fn flipPrior(compile: *const std.Build.Step.Compile) ?CompilerIncrementalPrior {
    const paths = &compile.step.owner.named_lazy_paths;
    if (paths.contains(flipKey(compile, true))) return .incremental;
    if (paths.contains(flipKey(compile, null))) return .inherit;
    return null;
}

const CompilerIncrementalPrior = enum { inherit, incremental };

pub const stable_directory = ".zig-cache/tiny-stable";

pub fn settleStableRoots(
    b: *std.Build,
    compiles: []const *std.Build.Step.Compile,
    launch: ?Launch,
) void {
    std.debug.assert(b.isRoot());
    const passed = launch orelse return;
    const arena = b.graph.arena;
    var stable: std.AutoArrayHashMapUnmanaged(*std.Build.Step, Stable) = .empty;
    var registered: std.AutoHashMapUnmanaged(*std.Build.Module, CompilerIncrementalPrior) = .empty;
    for (compiles) |compile| {
        const prior = flipPrior(compile) orelse continue;
        registered.put(arena, compile.root_module, prior) catch @panic("OOM");
    }
    var placed: std.AutoHashMapUnmanaged(*std.Build.Module, *std.Build.Step) = .empty;
    var configuration: ?ConfigurationDigest = null;
    var configuration_read = false;
    for (compiles) |compile| {
        for (compile.root_module.getGraph().modules) |imported| {
            if (stableProducer(imported)) |producer| {
                if (producer == .run and !configuration_read) {
                    configuration = configurationDigest(b);
                    configuration_read = true;
                }
                if (producer == .run) {
                    if (configuration == null) continue;
                    if (launchValueStep(b, producer.step(), passed)) |step| {
                        recordLaunchValue(compile, imported.root_source_file.?, step);
                        continue;
                    }
                }
                const output = imported.root_source_file.?;
                const entry = stable.getOrPut(arena, producer.step()) catch @panic("OOM");
                if (!entry.found_existing) entry.value_ptr.* = stabilize(b, producer, output, configuration);
                const name = switch (producer) {
                    .options => "options.zig",
                    .write_file => output.generated.sub_path,
                    .run => |run_output| run_output.basename,
                };
                imported.root_source_file = b.path(b.fmt("{s}/{s}", .{ entry.value_ptr.directory, name }));
                placed.put(arena, imported, &entry.value_ptr.update.step) catch @panic("OOM");
            }
            const update = placed.get(imported) orelse continue;
            const dependencies = compile.step.dependencies.items;
            if (std.mem.indexOfScalar(*std.Build.Step, dependencies, update) == null) compile.step.dependOn(update);
        }
        if (compile.incremental != false) continue;
        const prior = flipPrior(compile) orelse if (manifest.attachment.emits(compile))
            continue
        else
            registered.get(compile.root_module) orelse continue;
        if (generatedTrigger(compile) != .none) continue;
        compile.incremental = switch (prior) {
            .inherit => null,
            .incremental => true,
        };
    }
}

const Stable = struct {
    directory: []const u8,
    update: *std.Build.Step.UpdateSourceFiles,
};

fn stabilize(
    b: *std.Build,
    producer: Producer,
    output: std.Build.LazyPath,
    configuration: ?ConfigurationDigest,
) Stable {
    const update = b.addUpdateSourceFiles();
    switch (producer) {
        .options => |options| {
            const directory = b.fmt("{s}/{s}", .{ stable_directory, &optionsKey(b, options) });
            update.step.name = "place an Options module for a resident compiler";
            update.addCopyFileToSource(output, b.fmt("{s}/options.zig", .{directory}));
            return .{ .directory = directory, .update = update };
        },
        .write_file => |write_file| {
            const directory = b.fmt("{s}/{s}", .{ stable_directory, &writeFileKey(b, write_file) });
            update.step.name = "place a WriteFile module for a resident compiler";
            const wip = &b.graph.wip_configuration;
            for (write_file.embeds.items) |embed| mirror(b, update, write_file, directory, wip.stringSlice(embed.sub_path));
            for (write_file.copies.items) |copy| mirror(b, update, write_file, directory, wip.stringSlice(copy.sub_path));
            return .{ .directory = directory, .update = update };
        },
        .run => |run_output| {
            const key = runKey(b, run_output, &configuration.?);
            const directory = b.fmt("{s}/{s}", .{ stable_directory, &key });
            update.step.name = "place a Run module for a resident compiler";
            update.addCopyFileToSource(output, b.fmt("{s}/{s}", .{ directory, run_output.basename }));
            var declared = runDirectoryFiles(run_output.run);
            while (declared.next()) |file| {
                if (std.mem.eql(u8, file.name, run_output.basename)) continue;
                update.addCopyFileToSource(file.path, b.fmt("{s}/{s}", .{ directory, file.name }));
            }
            return .{ .directory = directory, .update = update };
        },
    }
}

fn mirror(
    b: *std.Build,
    update: *std.Build.Step.UpdateSourceFiles,
    write_file: *std.Build.Step.WriteFile,
    directory: []const u8,
    name: []const u8,
) void {
    const written: std.Build.LazyPath = .{ .generated = .{ .index = write_file.generated_directory, .sub_path = name } };
    update.addCopyFileToSource(written, b.fmt("{s}/{s}", .{ directory, name }));
}

fn optionsKey(b: *std.Build, options: *std.Build.Step.Options) [32]u8 {
    const arena = b.graph.arena;
    var hash = std.crypto.hash.sha2.Sha256.init(.{});
    hash.update("tiny-stable-options/v2\n");
    hash.update(relativeRoot(b, options.step.owner));
    hash.update("\x00");
    hash.update(options.contents.items);
    const strings = b.graph.wip_configuration.string_bytes.items;
    for ([_][]const std.Build.Step.Options.NamedPath{
        options.files.items,
        options.directories.items,
        options.untracked_paths.items,
    }, 0..) |list, kind| {
        hash.update(&.{ 0, @intCast(kind) });
        for (list) |named| {
            const start = strings[@backingInt(named.name)..];
            hash.update(start[0..std.mem.indexOfScalar(u8, start, 0).?]);
            hash.update("\x00");
            hash.update(describe(arena, b, named.path));
            hash.update("\x00");
        }
    }
    var digest: [32]u8 = undefined;
    hash.final(&digest);
    return std.fmt.bytesToHex(digest[0..16].*, .lower);
}

fn writeFileKey(b: *std.Build, write_file: *std.Build.Step.WriteFile) [32]u8 {
    const arena = b.graph.arena;
    const owner_root = relativeRoot(b, write_file.step.owner);
    var hash = std.crypto.hash.sha2.Sha256.init(.{});
    hash.update("tiny-stable-write-file/v2\n");
    hash.update(owner_root);
    hash.update("\x00");
    hash.update(write_file.step.name);
    hash.update("\x00");
    var ordinal: u32 = 0;
    const index: usize = @backingInt(write_file.generated_directory);
    for (b.graph.generated_files.items[0..index], 0..) |producer, position| {
        const other = producer.cast(std.Build.Step.WriteFile) orelse continue;
        if (@backingInt(other.generated_directory) != position) continue;
        if (!std.mem.eql(u8, other.step.name, write_file.step.name)) continue;
        if (other.step.owner == write_file.step.owner or
            std.mem.eql(u8, relativeRoot(b, other.step.owner), owner_root)) ordinal += 1;
    }
    const ordinal_bytes = std.mem.toBytes(std.mem.nativeToLittle(u32, ordinal));
    hash.update(&ordinal_bytes);
    const wip = &b.graph.wip_configuration;
    for (write_file.embeds.items) |embed| {
        hash.update("\x00embed\x00");
        hash.update(wip.stringSlice(embed.sub_path));
        hash.update("\x00");
        hash.update(wip.string_bytes.items[embed.contents.index..][0..embed.contents.len]);
    }
    for (write_file.copies.items) |copy| {
        hash.update("\x00copy\x00");
        hash.update(wip.stringSlice(copy.sub_path));
        hash.update("\x00");
        hash.update(describe(arena, b, copy.src_file));
    }
    var digest: [32]u8 = undefined;
    hash.final(&digest);
    return std.fmt.bytesToHex(digest[0..16].*, .lower);
}

fn runOutputName(run: *const std.Build.Step.Run, index: std.Build.Configuration.GeneratedFileIndex) ?[]const u8 {
    for (run.argv.items) |arg| switch (arg) {
        .output_file, .output_file_dep => |output| if (output.generated_file == index) return output.basename,
        else => {},
    };
    if (run.captured_stdout) |captured| {
        if (captured.generated_file == index) return captured.basename;
    }
    return null;
}

fn runCacheable(run: *const std.Build.Step.Run) bool {
    if (run.has_side_effects) return false;
    var any_output = false;
    for (run.argv.items) |arg| switch (arg) {
        .passthru => return false,
        .output_file, .output_file_dep, .output_directory => any_output = true,
        else => {},
    };
    return switch (run.stdio) {
        .infer_from_args => any_output or run.captured_stdout != null or run.captured_stderr != null,
        .inherit => false,
        .check, .zig_test, .protocol => true,
    };
}

fn reachCacheable(arena: std.mem.Allocator, start: *std.Build.Step) bool {
    var seen: std.AutoHashMapUnmanaged(*std.Build.Step, void) = .empty;
    var pending: std.ArrayList(*std.Build.Step) = .empty;
    pending.append(arena, start) catch @panic("OOM");
    while (pending.pop()) |step| {
        if ((seen.getOrPut(arena, step) catch @panic("OOM")).found_existing) continue;
        if (step.cast(std.Build.Step.Run)) |run| {
            if (!runCacheable(run)) return false;
        }
        pending.appendSlice(arena, step.dependencies.items) catch @panic("OOM");
    }
    return true;
}

const ConfigurationDigest = [32]u8;

const per_launch_flags = [_][]const u8{
    "--watch",                "--webui",                    "--time-report",      "--skip-oom-steps",
    "-l",                     "--list-steps",               "-h",                 "--help",
    "--print-configuration",  "--print-configuration-path", "--fetch",            "--verbose",
    "--verbose-air",          "--verbose-cc",               "--verbose-link",     "--verbose-llvm-ir",
    "--debug-compile-errors", "--debug-incremental",        "--debug-pkg-config",
};
const per_launch_values = [_][]const u8{
    "--debounce",           "--summary",      "--color",            "--error-style",
    "--multiline-errors",   "--debug-target", "--debug-log",        "--test-timeout",
    "--prefix",             "-p",             "--prefix-lib-dir",   "--prefix-exe-dir",
    "--prefix-include-dir", "--cache-dir",    "--global-cache-dir", "--pkg-dir",
    "--build-file",
};
const per_launch_prefixes = [_][]const u8{ "--color=", "--webui=", "--fetch=" };
const keyed_values = [_][]const u8{
    "--system", "--search-prefix", "--sysroot", "--libc", "--libc-runtimes", "--glibc-runtimes", "--error-limit",
};

fn configurationDigest(b: *std.Build) ?ConfigurationDigest {
    const record = (invocation.configuration.observe(b) catch return null) orelse return null;
    const arena = b.graph.arena;
    var options: std.ArrayList([]const u8) = .empty;
    var hash = std.crypto.hash.sha2.Sha256.init(.{});
    hash.update("tiny-stable-configuration/v1\n");
    var index: usize = 1;
    while (index < record.arguments.len) : (index += 1) {
        const arg = record.arguments[index];
        if (std.mem.eql(u8, arg, "--")) break;
        if (std.mem.eql(u8, arg, "--fuzz") or std.mem.startsWith(u8, arg, "--fuzz=")) return null;
        if (std.mem.cutPrefix(u8, arg, "-D")) |assignment| {
            const name = assignment[0 .. std.mem.indexOfScalar(u8, assignment, '=') orelse assignment.len];
            if (std.mem.startsWith(u8, name, "iteration-") or
                std.mem.eql(u8, name, invocation.record.option) or
                std.mem.eql(u8, name, invocation.membership.option)) continue;
            options.append(arena, assignment) catch @panic("OOM");
            continue;
        }
        if (!std.mem.startsWith(u8, arg, "-")) continue;
        if (contains(&per_launch_flags, arg)) continue;
        if (contains(&per_launch_values, arg)) {
            index += 1;
            continue;
        }
        if (startsWithAny(&per_launch_prefixes, arg)) continue;
        hash.update(arg);
        hash.update("\x00");
        if (contains(&keyed_values, arg) and index + 1 < record.arguments.len) {
            index += 1;
            hash.update(record.arguments[index]);
            hash.update("\x00");
        }
    }
    std.mem.sort([]const u8, options.items, {}, struct {
        fn lessThan(_: void, lhs: []const u8, rhs: []const u8) bool {
            return std.mem.lessThan(u8, lhs, rhs);
        }
    }.lessThan);
    hash.update("\x00options\x00");
    for (options.items) |assignment| {
        hash.update(assignment);
        hash.update("\x00");
    }
    hash.update("\x00maker\x00");
    hash.update(std.json.Stringify.valueAlloc(arena, record.maker, .{}) catch @panic("OOM"));
    hash.update("\x00environment\x00");
    const environment = invocation.environment.capture(arena, &b.graph.environ_map, .unpinned) catch
        @panic("OOM");
    for (environment) |entry| {
        hash.update(entry.name);
        hash.update(if (entry.value) |value| value else "\x01unset");
        hash.update("\x00");
    }
    var digest: [32]u8 = undefined;
    hash.final(&digest);
    return std.fmt.bytesToHex(digest[0..16].*, .lower);
}

fn contains(names: []const []const u8, arg: []const u8) bool {
    for (names) |name| if (std.mem.eql(u8, name, arg)) return true;
    return false;
}

fn startsWithAny(prefixes: []const []const u8, arg: []const u8) bool {
    for (prefixes) |prefix| if (std.mem.startsWith(u8, arg, prefix)) return true;
    return false;
}

fn runKey(b: *std.Build, output: RunOutput, configuration: *const ConfigurationDigest) [32]u8 {
    const arena = b.graph.arena;
    const run = output.run;
    const owner_root = relativeRoot(b, run.step.owner);
    var hash = std.crypto.hash.sha2.Sha256.init(.{});
    hash.update("tiny-stable-run/v2\n");
    hash.update(owner_root);
    hash.update("\x00");
    hash.update(run.step.name);
    hash.update("\x00");
    var ordinal: u32 = 0;
    var seen: std.AutoHashMapUnmanaged(*std.Build.Step.Run, void) = .empty;
    for (b.graph.generated_files.items) |producer| {
        const other = producer.cast(std.Build.Step.Run) orelse continue;
        if (other == run) break;
        if ((seen.getOrPut(arena, other) catch @panic("OOM")).found_existing) continue;
        if (!std.mem.eql(u8, other.step.name, run.step.name)) continue;
        if (other.step.owner == run.step.owner or
            std.mem.eql(u8, relativeRoot(b, other.step.owner), owner_root)) ordinal += 1;
    }
    hash.update(&std.mem.toBytes(std.mem.nativeToLittle(u32, ordinal)));
    hash.update(output.basename);
    hash.update("\x00");
    var declared = runDirectoryFiles(run);
    while (declared.next()) |file| {
        hash.update(file.name);
        hash.update("\x00");
    }
    hash.update(configuration);
    for (run.argv.items) |arg| {
        hash.update("\x00arg\x00");
        hash.update(describeArg(arena, b, arg));
    }
    if (run.environ_map) |environment| {
        for (environment.keys(), environment.values()) |name, value| {
            hash.update("\x00env\x00");
            hash.update(name);
            hash.update("\x00");
            hash.update(value);
        }
    }
    if (run.cwd) |cwd| {
        hash.update("\x00cwd\x00");
        hash.update(describe(arena, b, cwd));
    }
    switch (run.stdin) {
        .none => {},
        .bytes => |bytes| {
            hash.update("\x00stdin\x00");
            hash.update(bytes);
        },
        .lazy_path => |path| {
            hash.update("\x00stdin-file\x00");
            hash.update(describe(arena, b, path));
        },
    }
    for (run.file_inputs.items) |path| {
        hash.update("\x00input\x00");
        hash.update(describe(arena, b, path));
    }
    hash.update("\x00stdio\x00");
    hash.update(@tagName(run.stdio));
    var digest: [32]u8 = undefined;
    hash.final(&digest);
    return std.fmt.bytesToHex(digest[0..16].*, .lower);
}

fn describeArg(arena: std.mem.Allocator, b: *std.Build, arg: std.Build.Step.Run.Arg) []const u8 {
    return switch (arg) {
        .artifact => |value| std.fmt.allocPrint(arena, "artifact\x00{s}\x00{s}\x00{s}\x00{s}", .{
            value.prefix, relativeRoot(b, value.artifact.step.owner), value.artifact.step.name, value.suffix,
        }),
        .lazy_path, .decorated_directory => |value| std.fmt.allocPrint(arena, "{t}\x00{s}\x00{s}\x00{s}", .{
            arg, value.prefix, describe(arena, b, value.lazy_path), value.suffix,
        }),
        .file_content => |value| std.fmt.allocPrint(arena, "file_content\x00{s}\x00{s}\x00{s}", .{
            value.prefix, describe(arena, b, value.lazy_path), value.suffix,
        }),
        .bytes => |value| std.fmt.allocPrint(arena, "bytes\x00{s}", .{value}),
        .output_file, .output_file_dep, .output_directory => |value| std.fmt.allocPrint(arena, "{t}\x00{s}\x00{s}\x00{s}", .{
            arg, value.prefix, value.basename, value.suffix,
        }),
        .passthru => "passthru",
        .enable_darling, .enable_qemu, .enable_rosetta, .enable_wasmtime, .enable_wine => |value| std.fmt.allocPrint(arena, "{t}\x00{s}\x00{s}", .{
            arg, value.enabled orelse "\x01", value.disabled orelse "\x01",
        }),
    } catch @panic("OOM");
}

fn requireUnforwarded(b: *std.Build) void {
    const builder = forwardedIteration(b) orelse return;
    std.debug.panic(
        "an iteration option was forwarded to the dependency at {s}; only observation reads it",
        .{absoluteRoot(builder)},
    );
}

fn forwardedIteration(b: *std.Build) ?*std.Build {
    for (b.graph.dependency_cache.values()) |dependency| {
        for (dependency.builder.user_input_options.keys()) |name| {
            if (std.mem.startsWith(u8, name, "iteration-")) return dependency.builder;
        }
    }
    return null;
}

pub const Launch = struct {
    marker: ?[]const u8,
    values: []const ?[]const u8,
};

fn launchValueStep(b: *std.Build, root: *std.Build.Step, launch: Launch) ?*std.Build.Step {
    const arena = b.graph.arena;
    var seen: std.AutoHashMapUnmanaged(*std.Build.Step, void) = .empty;
    var pending: std.ArrayList(*std.Build.Step) = .empty;
    pending.append(arena, root) catch @panic("OOM");
    while (pending.pop()) |step| {
        if ((seen.getOrPut(arena, step) catch @panic("OOM")).found_existing) continue;
        pending.appendSlice(arena, step.dependencies.items) catch @panic("OOM");
        if (configuredBytesHold(b, step, launch.marker, launch.values)) return step;
    }
    return null;
}

pub fn declareRunDirectory(
    run: *std.Build.Step.Run,
    directory: std.Build.LazyPath,
    names: []const []const u8,
) void {
    const owner = run.step.owner;
    for (names) |name| {
        std.debug.assert(plainRelative(name) and std.mem.indexOfScalar(u8, name, '/') == null);
        owner.addNamedLazyPath(runDirectoryKey(run, name), directory.path(owner, name));
    }
}

const run_directory_prefix = "tiny.stable-run-directory/v1";

fn runDirectoryKey(run: *const std.Build.Step.Run, name: []const u8) []const u8 {
    return run.step.owner.fmt("{s}/{x}/{s}", .{ run_directory_prefix, @intFromPtr(run), name });
}

const RunDirectoryFile = struct { name: []const u8, path: std.Build.LazyPath };

const RunDirectoryFiles = struct {
    prefix: []const u8,
    paths: *const @TypeOf(@as(std.Build, undefined).named_lazy_paths),
    index: usize = 0,

    fn next(self: *RunDirectoryFiles) ?RunDirectoryFile {
        while (self.index < self.paths.count()) {
            defer self.index += 1;
            const key = self.paths.keys()[self.index];
            const name = std.mem.cutPrefix(u8, key, self.prefix) orelse continue;
            return .{ .name = name, .path = self.paths.values()[self.index] };
        }
        return null;
    }
};

fn runDirectoryFiles(run: *const std.Build.Step.Run) RunDirectoryFiles {
    const owner = run.step.owner;
    return .{
        .prefix = owner.fmt("{s}/{x}/", .{ run_directory_prefix, @intFromPtr(run) }),
        .paths = &owner.named_lazy_paths,
    };
}

const launch_value_prefix = "tiny.stable-one-shot/v1/per-launch";

fn recordLaunchValue(compile: *std.Build.Step.Compile, root: std.Build.LazyPath, step: *std.Build.Step) void {
    const owner = compile.step.owner;
    const key = owner.fmt("{s}/{x}/{s}", .{ launch_value_prefix, @intFromPtr(compile), step.name });
    if (!owner.named_lazy_paths.contains(key)) owner.addNamedLazyPath(key, root);
}

pub fn launchValueOneShot(compile: *const std.Build.Step.Compile) ?[]const u8 {
    const owner = compile.step.owner;
    const prefix = owner.fmt("{s}/{x}/", .{ launch_value_prefix, @intFromPtr(compile) });
    for (owner.named_lazy_paths.keys()) |name| {
        if (std.mem.cutPrefix(u8, name, prefix)) |step_name| return step_name;
    }
    return null;
}

fn configuredBytesHold(
    b: *std.Build,
    step: *std.Build.Step,
    marker: ?[]const u8,
    values: []const ?[]const u8,
) bool {
    if (step.cast(std.Build.Step.Run)) |run| {
        if (markerRun(run, marker) or observedChild(b, run)) return false;
        for (run.argv.items) |arg| {
            const texts: [2][]const u8 = switch (arg) {
                .bytes => |value| .{ value, "" },
                .artifact => |value| .{ value.prefix, value.suffix },
                .lazy_path, .decorated_directory => |value| .{ value.prefix, value.suffix },
                .file_content => |value| .{ value.prefix, value.suffix },
                .output_file, .output_file_dep, .output_directory => |value| .{ value.prefix, value.suffix },
                else => .{ "", "" },
            };
            for (texts) |text| if (holdsAny(text, values)) return true;
        }
        if (run.environ_map) |environment| {
            for (environment.values()) |value| if (holdsAny(value, values)) return true;
        }
        if (run.stdin == .bytes and holdsAny(run.stdin.bytes, values)) return true;
        return false;
    }
    if (step.cast(std.Build.Step.Options)) |options| return holdsAny(options.contents.items, values);
    if (step.cast(std.Build.Step.WriteFile)) |write_file| {
        const wip = &b.graph.wip_configuration;
        for (write_file.embeds.items) |embed| {
            if (holdsAny(wip.string_bytes.items[embed.contents.index..][0..embed.contents.len], values)) return true;
        }
    }
    return false;
}

fn markerRun(run: *const std.Build.Step.Run, marker: ?[]const u8) bool {
    if (run.argv.items.len == 0) return false;
    return switch (run.argv.items[0]) {
        .artifact => |value| std.mem.eql(u8, value.artifact.name, marker_name),
        .bytes => |value| if (marker) |path| std.mem.eql(u8, value, path) else false,
        else => false,
    };
}

fn observedChild(b: *std.Build, run: *const std.Build.Step.Run) bool {
    var observe = false;
    var token = false;
    const expected = b.fmt("-D{s}=", .{receipt_token_option});
    for (run.argv.items) |arg| {
        if (arg != .bytes) continue;
        if (std.mem.eql(u8, arg.bytes, "iteration-observe")) observe = true;
        if (std.mem.startsWith(u8, arg.bytes, expected)) token = true;
    }
    return observe and token;
}

fn holdsAny(text: []const u8, values: []const ?[]const u8) bool {
    for (values) |value| {
        const needle = value orelse continue;
        if (needle.len != 0 and std.mem.indexOf(u8, text, needle) != null) return true;
    }
    return false;
}

fn describe(arena: std.mem.Allocator, b: *std.Build, path: std.Build.LazyPath) []const u8 {
    return switch (path) {
        .src_path => |value| std.fmt.allocPrint(arena, "src\x00{s}\x00{s}", .{ relativeRoot(b, value.owner), value.sub_path }),
        .dependency => |value| std.fmt.allocPrint(arena, "dependency\x00{s}\x00{s}", .{ relativeRoot(b, value.dependency.builder), value.sub_path }),
        .generated => |value| generated: {
            const producer = b.graph.generated_files.items[@backingInt(value.index)];
            break :generated std.fmt.allocPrint(arena, "generated\x00{s}\x00{s}\x00{d}\x00{s}", .{
                relativeRoot(b, producer.owner), producer.name, value.up, value.sub_path,
            });
        },
        .cwd_relative => |value| std.fmt.allocPrint(arena, "cwd\x00{s}", .{value}),
        .relative => |value| std.fmt.allocPrint(arena, "relative\x00{t}\x00{s}", .{ value.base, value.sub_path }),
    } catch @panic("OOM");
}

fn relativeRoot(root: *std.Build, owner: *std.Build) []const u8 {
    if (root == owner) return ".";
    const arena = root.graph.arena;
    const base = absoluteRoot(root);
    const target = absoluteRoot(owner);
    if (std.mem.eql(u8, base, target)) return ".";
    const relative = std.fs.path.relative(arena, base, null, base, target) catch return target;
    if (std.fs.path.isAbsolute(relative) or std.mem.eql(u8, relative, "..") or
        std.mem.startsWith(u8, relative, "../"))
    {
        return target;
    }
    return relative;
}

fn absoluteRoot(b: *std.Build) []const u8 {
    const arena = b.graph.arena;
    const root = b.root.joinString(arena, "") catch @panic("OOM");
    const directory = std.process.currentPathAlloc(b.graph.io, arena) catch |err|
        std.debug.panic("current directory: {t}", .{err});
    return std.fs.path.resolve(arena, &.{ directory, root }) catch @panic("OOM");
}

fn hasGeneratedNativeInput(imported: *const std.Build.Module) bool {
    for (imported.link_objects.items) |object| {
        const generated = switch (object) {
            .static_path, .assembly_file => |path| path == .generated,
            .other_step => true,
            .system_lib => false,
            .c_source_file => |source| source.file == .generated,
            .c_source_files => |sources| sources.root == .generated,
            .win32_resource_file => |source| generatedResource(source),
        };
        if (generated) return true;
    }
    for (imported.include_dirs.items) |include| {
        const generated = switch (include) {
            .path,
            .path_system,
            .path_after,
            .framework_path,
            .framework_path_system,
            => |path| path == .generated,
            .other_step, .config_header_step => true,
            .embed_path => false,
        };
        if (generated) return true;
    }
    for (imported.lib_paths.items) |path| {
        if (path == .generated) return true;
    }
    for (imported.rpaths.items) |rpath| {
        if (rpath == .lazy_path and rpath.lazy_path == .generated) return true;
    }
    return false;
}

fn generatedResource(source: *const std.Build.Module.RcSourceFile) bool {
    if (source.file == .generated) return true;
    for (source.include_paths) |path| {
        if (path == .generated) return true;
    }
    return false;
}

fn compilerIncremental(policy: CompilerIncrementalPolicy) ?bool {
    return switch (policy) {
        .inherit => null,
        .one_shot => false,
    };
}

const stable_test_compiler = "/nix/store/00000000000000000000000000000000-zig/bin/zig";

fn stableTestBuild(
    allocator: std.mem.Allocator,
    resident: bool,
    written_value: u32,
    option: ?[]const u8,
    record: ?[]const []const u8,
) !*std.Build {
    const graph = try allocator.create(std.Build.Graph);
    graph.* = .{
        .io = std.Options.debug_io,
        .arena = allocator,
        .zig_exe = if (record == null) "zig" else stable_test_compiler,
        .environ_map = .init(allocator),
        .host = .{ .query = .{}, .result = builtin.target },
        .generated_files = .empty,
        .wip_configuration = .init(allocator),
    };
    const b = try std.Build.create(graph, .cwd(), &.{});
    if (resident) {
        _ = try b.addUserInputOption(selected_step_option, "plain");
        _ = try b.addUserInputOption(receipt_directory_option, "/tmp/tiny-options-lane");
        _ = try b.addUserInputOption(receipt_token_option, "options-lane");
    }
    if (option) |value| _ = try b.addUserInputOption("tiny-stable-test", value);
    if (record) |arguments| {
        const directory = try std.process.currentPathAlloc(graph.io, allocator);
        try invocation.refresh(allocator, &graph.environ_map, stable_test_compiler, directory, arguments);
        const exported = graph.environ_map.get(invocation.variable) orelse return error.UnrecordedTestInvocation;
        const named = invocation.record.digest(exported);
        _ = try b.addUserInputOption(invocation.record.option, try allocator.dupe(u8, &named));
    }
    stable_test_written_value = written_value;
    @import("root.zig").package(b, stableGraph);
    return b;
}

var stable_test_written_value: u32 = 3;

fn stableGraph(b: *std.Build) void {
    const first = b.addOptions();
    first.addOption(u32, "value", 1);
    const second = b.addOptions();
    second.addOption(u32, "value", 2);
    const bytes = b.fmt("pub const value = {d};\n", .{stable_test_written_value});
    const written = b.addWriteFiles().add("written.zig", bytes);
    const twin = b.addWriteFiles().add("written.zig", bytes);
    const siblings = b.addWriteFiles();
    const sibling_source = "pub const value = @import(\"sibling.zig\").value;\n";
    const sibling_root = siblings.add("root.zig", sibling_source);
    _ = siblings.add("sibling.zig", bytes);
    _ = siblings.addCopyFile(b.path("sample.zig"), "data/sample.zig");
    const copied = b.addWriteFiles();
    const copied_root = copied.add("root.zig", "pub const value = 4;\n");
    _ = copied.addCopyDirectory(b.path("."), "tree", .{ .include_extensions = &.{".zon"} });
    const relay_root = b.addWriteFiles().addCopyFile(written, "relay.zig");
    const run_root = b.addSystemCommand(&.{"true"}).addOutputFileArg("run.zig");
    const declaring = b.addSystemCommand(&.{"true"});
    const declared = declaring.addOutputDirectoryArg("declared");
    declareRunDirectory(declaring, declared, &.{ "root.zig", "data.bin" });
    const undeclared = b.addSystemCommand(&.{"true"}).addOutputDirectoryArg("undeclared");
    const printed = b.addSystemCommand(&.{ "printf", "pub const value = 5;\n" });
    const stdout_root = printed.captureStdOut(.{ .basename = "stdout.zig" });
    const side = b.addSystemCommand(&.{"true"});
    side.has_side_effects = true;
    const side_root = side.addOutputFileArg("side.zig");
    const stamp = b.addSystemCommand(&.{"date"});
    stamp.has_side_effects = true;
    const reach = b.addSystemCommand(&.{"cat"});
    reach.addFileArg(stamp.captureStdOut(.{}));
    const reach_root = reach.addOutputFileArg("reach.zig");
    const token = if (b.user_input_options.get(receipt_token_option)) |value| value.scalar else "unobserved";
    const lane_file = b.addWriteFiles();
    lane_file.step.name = "write the lane";
    const lane = b.addSystemCommand(&.{"cat"});
    lane.addFileArg(lane_file.add("lane.txt", token));
    const lane_root = lane.addOutputFileArg("lane.zig");
    const record = b.addWriteFiles();
    _ = record.add("invocation.json", token);
    b.getInstallStep().dependOn(&record.step);
    const module_options = module.ModuleOptions{ .target = b.graph.host, .optimize = .debug };
    const Case = struct { name: []const u8, imports: []const []const u8, incremental: ?bool = null };
    for ([_]Case{
        .{ .name = "options", .imports = &.{"first"} },
        .{ .name = "options-shared", .imports = &.{"first"} },
        .{ .name = "options-second", .imports = &.{"second"} },
        .{ .name = "options-written", .imports = &.{ "first", "written" } },
        .{ .name = "options-explicit", .imports = &.{"first"}, .incremental = false },
        .{ .name = "options-requested", .imports = &.{"first"}, .incremental = true },
        .{ .name = "written", .imports = &.{"written"} },
        .{ .name = "written-shared", .imports = &.{"written"} },
        .{ .name = "written-twin", .imports = &.{"twin"} },
        .{ .name = "written-siblings", .imports = &.{"siblings"} },
        .{ .name = "written-directory", .imports = &.{"copied"} },
        .{ .name = "written-relay", .imports = &.{"relay"} },
        .{ .name = "run-root", .imports = &.{"run"} },
        .{ .name = "run-stdout", .imports = &.{"stdout"} },
        .{ .name = "run-declared", .imports = &.{"declared"} },
        .{ .name = "run-undeclared", .imports = &.{"undeclared"} },
        .{ .name = "run-side", .imports = &.{"side"} },
        .{ .name = "run-reach", .imports = &.{"reach"} },
        .{ .name = "run-lane", .imports = &.{"lane"} },
        .{ .name = "plain", .imports = &.{} },
    }) |case| {
        const root = b.createModule(module_options.createOptions(b, "sample.zig", &.{}));
        for (case.imports) |name| {
            root.addImport(name, if (std.mem.eql(u8, name, "first"))
                first.createModule()
            else if (std.mem.eql(u8, name, "second"))
                second.createModule()
            else
                b.createModule(.{ .root_source_file = if (std.mem.eql(u8, name, "written"))
                    written
                else if (std.mem.eql(u8, name, "twin"))
                    twin
                else if (std.mem.eql(u8, name, "siblings"))
                    sibling_root
                else if (std.mem.eql(u8, name, "copied"))
                    copied_root
                else if (std.mem.eql(u8, name, "relay"))
                    relay_root
                else if (std.mem.eql(u8, name, "stdout"))
                    stdout_root
                else if (std.mem.eql(u8, name, "declared"))
                    declared.path(b, "root.zig")
                else if (std.mem.eql(u8, name, "undeclared"))
                    undeclared.path(b, "root.zig")
                else if (std.mem.eql(u8, name, "side"))
                    side_root
                else if (std.mem.eql(u8, name, "reach"))
                    reach_root
                else if (std.mem.eql(u8, name, "lane"))
                    lane_root
                else
                    run_root }));
        }
        const compile = b.addTest(.{ .name = case.name, .root_module = root });
        if (case.incremental == false) {
            applyCompilerIncrementalPolicy(compile, .one_shot);
        } else compile.incremental = case.incremental;
        b.step(case.name, "Compile a stable-root fixture").dependOn(&compile.step);
    }
}

fn stableCompile(b: *std.Build, name: []const u8) *std.Build.Step.Compile {
    const step = &b.top_level_steps.get(name).?.step;
    for (step.dependencies.items) |dependency| {
        if (dependency.cast(std.Build.Step.Compile)) |compile| return compile;
    }
    unreachable;
}

fn stableUpdate(compile: *std.Build.Step.Compile) ?*std.Build.Step.UpdateSourceFiles {
    for (compile.step.dependencies.items) |dependency| {
        if (dependency.cast(std.Build.Step.UpdateSourceFiles)) |update| return update;
    }
    return null;
}

fn stablePath(compile: *std.Build.Step.Compile, import: []const u8) []const u8 {
    return compile.root_module.import_table.get(import).?.root_source_file.?.src_path.sub_path;
}

const stable_cases = [_][]const u8{
    "options",          "options-shared",    "options-second",    "options-written",
    "options-explicit", "options-requested", "written",           "written-shared",
    "written-twin",     "written-siblings",  "written-directory", "written-relay",
    "run-root",         "run-stdout",        "run-side",          "run-reach",
    "run-lane",         "run-declared",      "run-undeclared",
};
