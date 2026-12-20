const std = @import("std");
const backend = @import("backend.zig");
const BuildLayout = @import("build_layout.zig").BuildLayout;
const child = @import("child.zig");
const check = @import("check.zig");
const claims = @import("claims.zig");
const steps = @import("step.zig");
const code_layout = @import("code_layout.zig");
const catalog = @import("catalog/root.zig");
const directory = @import("directory/root.zig");
const environment = @import("environment/root.zig");
const filter = @import("filter.zig");
const format = @import("format.zig");
const incremental = @import("incremental.zig");
const invocation = @import("invocation/root.zig");
const module = @import("module.zig");
const manifest = @import("manifest/root.zig");
const resource = @import("resource.zig");
const target = @import("target.zig");
const validate = @import("validate.zig");
const test_cwd_option = "test-cwd";

pub const Scope = struct {
    build: *std.Build,
    format_step: ?*std.Build.Step,
    iteration_marker: ?*std.Build.Step.Compile,
    product_backend: ?backend.Product,
    code_layout: code_layout.Layout,
    facts_step: ?*std.Build.Step,
    resource_policy: ?claims.TestResourcePolicy,

    pub fn deinit(scope: Scope) void {
        scope.finalize(false);
    }

    fn finalize(scope: Scope, check_twins: bool) void {
        scope.finalizeWithQualification(check_twins, null);
    }

    fn finalizeWithQualification(
        scope: Scope,
        check_twins: bool,
        qualification: ?PackageGraph,
    ) void {
        var index = steps.Index.discover(scope.build);
        const guard = validate.graphWithGuards(scope.build, index.declared());
        if (guard.compile) |compile| {
            index.addStep(&compile.step, .linked);
            for (guard.runs) |run| index.addStep(&run.step, .linked);
        }
        catalog.finalize(scope.build, scope.facts_step);
        if (scope.facts_step) |facts| index.addDependencies(facts, .linked);
        for (0..index.ownedCompiles().len) |i| {
            const compile = index.ownedCompiles()[i];
            scope.finalizeCompiler(compile);
            if (scope.code_layout.controlled()) index.addDependencies(&compile.step, .linked);
        }
        if (qualification) |register_qualification| {
            register_qualification(scope.build);
            index = steps.Index.discover(scope.build);
        }
        if (check_twins) check.registerTwinsInto(scope.build, &index);
        for (index.ownedCompiles()) |compile| backend.settleLinker(compile);
        manifest.attachment.finalizeFromIndex(scope.build, &index) catch |err| {
            std.debug.panic("compiler invocation qualification: {t}", .{err});
        };
        if (scope.iteration_marker) |marker| {
            claims.applyExecutedSteps(scope.resource_policy.?, index.allSteps());
            incremental.finalize(scope.build, marker, index.allCompiles());
        }
    }

    fn finalizeCompiler(scope: Scope, compile: *std.Build.Step.Compile) void {
        backend.apply(scope.build, scope.product_backend, compile);
        code_layout.apply(scope.build, scope.code_layout, compile);
        incremental.applyGeneratedInputPolicy(compile);
    }
};

pub fn configure(b: *std.Build) Scope {
    var format_step: ?*std.Build.Step = null;
    var iteration_marker: ?*std.Build.Step.Compile = null;
    if (b.isRoot()) {
        invocation.configuration.declare(b);
        invocation.configuration.adopt(b);
        iteration_marker = incremental.configure(b);
        format_step = format.register(b);
    }
    return .{
        .build = b,
        .format_step = format_step,
        .iteration_marker = iteration_marker,
        .product_backend = backend.configured(b),
        .code_layout = code_layout.configured(b),
        .facts_step = catalog.configure(b),
        .resource_policy = if (b.isRoot()) claims.TestResourcePolicy.configured(b) else null,
    };
}

pub const PackageGraph = *const fn (*std.Build) void;
pub const RootInputs = struct {
    format_step: *std.Build.Step,
    resource_policy: claims.TestResourcePolicy,
};
pub const RootGraph = *const fn (*std.Build, RootInputs) void;

const Operation = union(enum) {
    package: PackageGraph,
    root: RootGraph,
};

pub fn package(b: *std.Build, package_graph: PackageGraph) void {
    runPackageLifecycle(b, .{ .package = package_graph });
}

pub fn packageWithQualification(
    b: *std.Build,
    package_graph: PackageGraph,
    qualification: PackageGraph,
) void {
    const scope = configure(b);
    package_graph(b);
    scope.finalizeWithQualification(true, qualification);
}

pub fn rootPackage(b: *std.Build, root_graph: RootGraph) void {
    runPackageLifecycle(b, .{ .root = root_graph });
}

fn runPackageLifecycle(b: *std.Build, operation: Operation) void {
    const scope = configure(b);
    defer scope.finalize(std.meta.activeTag(operation) == .package);
    switch (operation) {
        .package => |package_graph| {
            package_graph(b);
        },
        .root => |root_graph| {
            std.debug.assert(b.isRoot());
            root_graph(b, .{
                .format_step = scope.format_step.?,
                .resource_policy = scope.resource_policy.?,
            });
        },
    }
}

fn addModules(b: *std.Build, options: module.ModuleOptions) void {
    const modules = [_][2][]const u8{
        .{ "build_api", "build.zig" },
        .{ "capacity", "src/capacity.zig" },
        .{ "requirements", "src/requirements.zig" },
        .{ "invocation", "src/invocation/root.zig" },
        .{ "carried", "timing/carried.zig" },
        .{ "build_facts", "src/catalog/model.zig" },
    };
    for (modules) |entry| {
        _ = b.addModule(entry[0], options.createOptions(b, entry[1], &.{}));
    }
}

pub fn build(b: *std.Build) void {
    const product = target.standardTargets(b).product;
    const optimize = b.standardOptimizeOption(.{});
    const module_options = module.ModuleOptions{
        .target = product,
        .optimize = optimize,
    };
    addModules(b, module_options);
    const child_transport = child.addLocalTransport(b);
    b.installArtifact(child_transport);
    b.installArtifact(environment.addLocalLauncher(b));
    if (!b.isRoot()) return;
    const test_filters = filter.focused(b);
    const test_cwd: ?[]const u8 = b.option([]const u8, test_cwd_option, "Writable test working directory");
    const invocation_tests = b.addTest(.{
        .name = "compiler-invocation",
        .root_module = b.createModule(module_options.createOptions(
            b,
            "src/invocation/test.zig",
            &.{},
        )),
        .filters = test_filters,
    });
    const child_tests = child.addLocalTests(b, test_filters);
    const backend_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(
            b,
            "src/backend.zig",
            &.{},
        )),
        .filters = test_filters,
    });
    const check_tests = b.addTest(.{
        .name = "build-api-check",
        .root_module = b.createModule(module_options.createOptions(
            b,
            "src/suite.zig",
            &.{},
        )),
        .filters = test_filters,
    });
    const validate_tests = b.addTest(.{
        .name = "build-api-validate",
        .root_module = b.createModule(module_options.createOptions(
            b,
            "src/validate.zig",
            &.{},
        )),
        .filters = test_filters,
    });
    const filter_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "src/filter.zig", &.{})),
        .filters = test_filters,
    });
    const audit_options = b.addOptions();
    audit_options.addOptionPathUntracked("metadata_path", std.Build.LazyPath.zig_lib.path(b, "compiler-api/src/stardust_api.zig"));
    const audit_module = b.createModule(module_options.createOptions(b, "src/incremental_audit_test.zig", &.{}));
    audit_module.addOptions("audit_compiler", audit_options);
    const incremental_tests = b.addTest(.{ .root_module = audit_module, .filters = test_filters });
    const marker_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "src/marker.zig", &.{})),
        .filters = test_filters,
    });
    const parallel_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "src/parallel.zig", &.{})),
        .filters = test_filters,
    });
    const provenance_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(
            b,
            "src/provenance/model/test.zig",
            &.{},
        )),
        .filters = test_filters,
    });
    const capacity_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(
            b,
            "src/capacity.zig",
            &.{},
        )),
        .filters = test_filters,
    });
    const requirements_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(
            b,
            "src/requirements.zig",
            &.{},
        )),
        .filters = test_filters,
    });
    const testroot_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "src/testroot.zig", &.{})),
        .filters = test_filters,
    });
    const resource_policy_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(
            b,
            "src/claims.zig",
            &.{},
        )),
        .filters = test_filters,
    });
    const timing_schedule_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "timing/schedule.zig", &.{})),
        .filters = test_filters,
    });
    const timing_selection_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "timing/selection.zig", &.{})),
        .filters = test_filters,
    });
    const timing_command_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(
            b,
            "timing/command.zig",
            &.{},
        )),
        .filters = test_filters,
    });
    const timing_tree_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "timing/tree.zig", &.{})),
        .filters = test_filters,
    });
    const timing_recycler_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "timing/recycler.zig", &.{})),
        .filters = test_filters,
    });
    const step_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "src/step.zig", &.{})),
        .filters = test_filters,
    });
    const timing_balance_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "timing/balance.zig", &.{})),
        .filters = test_filters,
    });
    const timing_rows_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "timing/rows.zig", &.{})),
        .filters = test_filters,
    });
    const timing_merge_tests = b.addTest(.{
        .root_module = b.createModule(module_options.createOptions(b, "timing/merge.zig", &.{})),
        .filters = test_filters,
    });
    const run_filter_tests = runTest(b, filter_tests, test_cwd);
    const run_child_tests = runTest(b, child_tests, test_cwd);
    const run_backend_tests = runTest(b, backend_tests, test_cwd);
    const run_check_tests = runTest(b, check_tests, test_cwd);
    const run_validate_tests = runTest(b, validate_tests, test_cwd);
    const run_incremental_tests = runTest(b, incremental_tests, test_cwd);
    run_incremental_tests.has_side_effects = true;
    const incremental_step = b.step("incremental-test", "Verify incremental policies and their toolchain evidence");
    incremental_step.dependOn(&run_incremental_tests.step);
    const run_marker_tests = runTest(b, marker_tests, test_cwd);
    const run_parallel_tests = runTest(b, parallel_tests, test_cwd);
    const run_provenance_tests = runTest(b, provenance_tests, test_cwd);
    const run_capacity_tests = runTest(b, capacity_tests, test_cwd);
    const run_requirements_tests = runTest(b, requirements_tests, test_cwd);
    const run_testroot_tests = runTest(b, testroot_tests, test_cwd);
    const run_resource_policy_tests = runTest(b, resource_policy_tests, test_cwd);
    const run_timing_schedule_tests = runTest(b, timing_schedule_tests, test_cwd);
    const run_timing_selection_tests = runTest(b, timing_selection_tests, test_cwd);
    const run_timing_command_tests = runTest(b, timing_command_tests, test_cwd);
    const run_timing_tree_tests = runTest(b, timing_tree_tests, test_cwd);
    const run_timing_recycler_tests = runTest(b, timing_recycler_tests, test_cwd);
    const run_step_tests = runTest(b, step_tests, test_cwd);
    const run_timing_balance_tests = runTest(b, timing_balance_tests, test_cwd);
    const run_timing_rows_tests = runTest(b, timing_rows_tests, test_cwd);
    const run_timing_merge_tests = runTest(b, timing_merge_tests, test_cwd);
    const step = b.step("test", "Run shared build support tests");
    addChildTransportCliTests(b, step, child_transport);
    const environment_step = b.step(
        "environment-test",
        "Verify launched variables stay current on a configuration cache hit",
    );
    addEnvironmentTests(b, module_options, environment_step, test_filters, test_cwd);
    step.dependOn(environment_step);
    addDirectoryTests(b, module_options, step, test_filters, test_cwd);
    addManifestTests(b, module_options, step, test_filters, test_cwd);
    if (product.query.isNative() and product.result.os.tag == .linux) {
        addLinkTests(b, module_options, step, test_cwd);
    }
    step.dependOn(&run_filter_tests.step);
    step.dependOn(&run_child_tests.step);
    step.dependOn(&run_backend_tests.step);
    step.dependOn(&run_check_tests.step);
    step.dependOn(&run_validate_tests.step);
    step.dependOn(incremental_step);
    step.dependOn(&run_marker_tests.step);
    step.dependOn(&run_parallel_tests.step);
    step.dependOn(&run_provenance_tests.step);
    step.dependOn(&run_capacity_tests.step);
    step.dependOn(&run_requirements_tests.step);
    step.dependOn(&runTest(b, invocation_tests, test_cwd).step);
    step.dependOn(&run_testroot_tests.step);
    step.dependOn(&run_resource_policy_tests.step);
    step.dependOn(&run_timing_schedule_tests.step);
    step.dependOn(&run_timing_selection_tests.step);
    step.dependOn(&run_timing_command_tests.step);
    step.dependOn(&run_timing_tree_tests.step);
    step.dependOn(&run_timing_recycler_tests.step);
    step.dependOn(&run_step_tests.step);
    step.dependOn(&run_timing_balance_tests.step);
    step.dependOn(&run_timing_rows_tests.step);
    step.dependOn(&run_timing_merge_tests.step);
}

fn addEnvironmentTests(
    b: *std.Build,
    options: module.ModuleOptions,
    step: *std.Build.Step,
    filters: []const []const u8,
    test_cwd: ?[]const u8,
) void {
    const launch_tests = b.addTest(.{
        .name = "environment-launch",
        .root_module = b.createModule(options.createOptions(
            b,
            "src/environment/launch.zig",
            &.{},
        )),
        .filters = filters,
    });
    step.dependOn(&runTest(b, launch_tests, test_cwd).step);
    if (filters.len > 0) return;
    const host = module.ModuleOptions.host(b, .debug, "");
    const replay = b.addExecutable(.{
        .name = "environment-replay",
        .root_module = b.createModule(host.createOptionsWithRoot(
            b.path("src/environment/replay.zig"),
            &.{},
        )),
        .use_llvm = backend.hostTool(b),
    });
    const run = b.addRunArtifact(replay);
    run.addArg(b.graph.zig_exe);
    run.addFileArg2(b.path("fixture/environment/build.zig"), .{ .make_absolute = true });
    _ = run.addOutputDirectoryArg2("cache", .{ .make_absolute = true });
    run.setName("run environment replay fixture twice under one configuration");
    run.has_side_effects = true;
    step.dependOn(&run.step);
    const key = b.addExecutable(.{
        .name = "timing-key-replay",
        .root_module = b.createModule(host.createOptionsWithRoot(
            b.path("src/invocation/replay.zig"),
            &.{},
        )),
        .use_llvm = backend.hostTool(b),
    });
    const keyed = b.addRunArtifact(key);
    keyed.addArg(b.graph.zig_exe);
    keyed.addDirectoryArg2(b.path("fixture/timing-key"), .{ .make_absolute = true });
    _ = keyed.addOutputDirectoryArg2("timing-key", .{ .make_absolute = true });
    keyed.setName("launch the timing key fixture under each tree and receipt directory with one configuration cache");
    keyed.has_side_effects = true;
    step.dependOn(&keyed.step);
}

fn runTest(
    b: *std.Build,
    artifact: *std.Build.Step.Compile,
    cwd: ?[]const u8,
) *std.Build.Step.Run {
    const run = b.addRunArtifact(artifact);
    if (cwd) |path| run.setCwd(b.graph.cwdRelativePath(path));
    return run;
}

const fixture_walks = manifest.source.Limits{
    .roots = 16,
    .directories = 64,
    .remembered = 1024,
    .walk_bytes = 64 * 1024,
    .runs = 64,
};

fn addManifestTests(
    b: *std.Build,
    options: module.ModuleOptions,
    step: *std.Build.Step,
    filters: []const []const u8,
    test_cwd: ?[]const u8,
) void {
    if (b.isRoot()) addInvocationFixture(b, options, step);
    const generator = manifest.Generator.init(b);
    const generated_options = b.addOptions();
    generated_options.addOption(bool, "enabled", false);
    var inputs: std.ArrayList(manifest.File) = .empty;
    var walks = manifest.source.Walks.init(b.graph.arena, fixture_walks) catch @panic("OOM");
    manifest.source.collect(&walks, b, b.path("fixture/directory"), "fixture/source", &inputs) catch |err| {
        std.debug.panic("compiler input discovery: {t}", .{err});
    };
    manifest.source.append(b, &inputs, .{
        .identity = .{ .path = "fixture/options.zig" },
        .path = generated_options.getOutput(),
    }) catch @panic("OOM");
    manifest.source.sort(inputs.items);
    const toolchain = generator.toolchain();
    const captured = generator.capture(inputs.items, toolchain);
    const compiled_graph = addManifestGraphFixture(b, options, step, generator, toolchain);
    if (b.isRoot()) addIsolationFixture(b, options, step, filters, test_cwd);
    const tests = b.addTest(.{
        .name = "compiled-input-manifest",
        .root_module = b.createModule(options.createOptions(
            b,
            "test.zig",
            &.{
                .{
                    .name = "compiled_inputs_fixture",
                    .module = b.createModule(options.createOptionsWithRoot(captured.source, &.{})),
                },
                .{ .name = "compiled_graph_fixture", .module = compiled_graph.manifest },
                .{ .name = "compiled_graph_record", .module = compiled_graph.record },
            },
        )),
        .filters = filters,
    });
    step.dependOn(&runTest(b, tests, test_cwd).step);
}

const ManifestGraphFixture = struct {
    manifest: *std.Build.Module,
    record: *std.Build.Module,
};

fn addManifestGraphFixture(
    b: *std.Build,
    options: module.ModuleOptions,
    step: *std.Build.Step,
    generator: manifest.Generator,
    toolchain: manifest.Manifest,
) ManifestGraphFixture {
    const settings = b.addOptions();
    settings.addOption(bool, "enabled", false);
    const generated = b.addWriteFiles();
    const constants = generated.add("root.zig", "pub const value = @embedFile(\"value.txt\");\n");
    _ = generated.add("value.txt", "generated compiler input\n");
    const source = b.createModule(options.createOptions(b, "fixture/compiler/main.zig", &.{
        .{ .name = "settings", .module = settings.createModule() },
        .{ .name = "constants", .module = b.createModule(.{ .root_source_file = constants }) },
    }));
    const executable = b.addExecutable(.{
        .name = "compiler-manifest-fixture",
        .root_module = source,
        .use_llvm = false,
    });
    step.dependOn(&b.addRunArtifact(executable).step);
    var workspace = manifest.graph.Workspace.init(b.graph.arena, fixture_walks) catch @panic("OOM");
    const snapshot = manifest.graph.capture(b, executable, &.{}, &workspace) catch |err| {
        std.debug.panic("compiler graph capture: {t}", .{err});
    };
    var inputs: std.ArrayList(manifest.File) = .empty;
    inputs.appendSlice(b.graph.arena, snapshot.files) catch @panic("OOM");
    inputs.append(b.graph.arena, .{
        .identity = .{ .path = "compilation.json" },
        .path = b.addWriteFiles().add("compilation.json", snapshot.bytes),
    }) catch @panic("OOM");
    const captured = generator.capture(inputs.items, toolchain);
    const metadata = b.addOptions();
    metadata.addOption([]const u8, "graph", snapshot.bytes);
    return .{
        .manifest = b.createModule(options.createOptionsWithRoot(captured.source, &.{})),
        .record = metadata.createModule(),
    };
}

fn addDirectoryTests(
    b: *std.Build,
    options: module.ModuleOptions,
    step: *std.Build.Step,
    filters: []const []const u8,
    test_cwd: ?[]const u8,
) void {
    const generated = b.addWriteFiles().add(
        "directory \"quoted\"/value.txt",
        "generated directory\n",
    );
    const source = directory.SourceTree.init(b, b.path("fixture/directory"));
    const path_source = directory.addOptions(b, &.{
        .{ .name = "source", .directory = source.path },
        .{ .name = "generated directory", .directory = generated.dirname() },
    });
    const paths = b.createModule(options.createOptionsWithRoot(path_source, &.{}));
    const tests = b.addTest(.{
        .root_module = b.createModule(options.createOptions(
            b,
            "src/directory/test.zig",
            &.{.{ .name = "directory_options", .module = paths }},
        )),
        .filters = filters,
    });
    const run = runTest(b, tests, test_cwd);
    run.addFileInput(source.input);
    run.addFileInput(generated);
    step.dependOn(&run.step);
}

fn addChildTransportCliTests(
    b: *std.Build,
    step: *std.Build.Step,
    transport: *std.Build.Step.Compile,
) void {
    const unsupported = b.addRunArtifact(transport);
    unsupported.addArgs(&.{
        "promoted-test-filters",
        "unused-child-command",
        "--",
        "--unsupported",
    });
    unsupported.expectExitCode(2);
    unsupported.expectStdErrEqual(
        "delegated test filter: only '--test-filter VALUE' and " ++
            "'--test-filter=VALUE' are supported after '--'; " ++
            "the child build was not started\n",
    );
    const missing = b.addRunArtifact(transport);
    missing.addArgs(&.{
        "promoted-test-filters",
        "unused-child-command",
        "--",
        "--test-filter",
    });
    missing.expectExitCode(2);
    missing.expectStdErrEqual(
        "delegated test filter: --test-filter needs a non-empty value; " ++
            "the child build was not started\n",
    );
    step.dependOn(&unsupported.step);
    step.dependOn(&missing.step);
}

fn addLinkTests(
    b: *std.Build,
    module_options: module.ModuleOptions,
    step: *std.Build.Step,
    test_cwd: ?[]const u8,
) void {
    var executable_options = module_options.createOptions(
        b,
        "link/main.zig",
        &.{},
    );
    executable_options.link_libc = true;
    const executable_module = b.createModule(executable_options);
    const executable = b.addExecutable(.{
        .name = "build-api-stage2-libc",
        .root_module = executable_module,
        .use_llvm = false,
    });
    step.dependOn(&b.addRunArtifact(executable).step);
    addLinkTest(b, module_options, step, "stage2-libc", true, false, test_cwd);
    addLinkTest(b, module_options, step, "stage2-no-libc", false, false, test_cwd);
    if (backend.activeCompilerHasLlvm(b)) {
        addLinkTest(b, module_options, step, "llvm-libc", true, true, test_cwd);
    }
}

fn addLinkTest(
    b: *std.Build,
    module_options: module.ModuleOptions,
    step: *std.Build.Step,
    name: []const u8,
    link_libc: bool,
    use_llvm: bool,
    test_cwd: ?[]const u8,
) void {
    var test_options = module_options.createOptions(
        b,
        "link/test.zig",
        &.{},
    );
    test_options.link_libc = link_libc;
    const test_module = b.createModule(test_options);
    const tests = b.addTest(.{
        .name = b.fmt("build-api-{s}", .{name}),
        .root_module = test_module,
        .use_llvm = use_llvm,
    });
    step.dependOn(&runTest(b, tests, test_cwd).step);
}

fn addInvocationFixture(b: *std.Build, options: module.ModuleOptions, step: *std.Build.Step) void {
    const observed = invocation.configuration.observe(b) catch |err| {
        std.debug.panic("compiler invocation qualification: {t}", .{err});
    };
    const expected = b.addOptions();
    const required = b.option(bool, "invocation-qualified", "Assert build invocation qualification");
    expected.addOption(bool, "qualified", required orelse (observed != null));
    const source = b.createModule(options.createOptions(b, "fixture/invocation/main.zig", &.{
        .{ .name = "expected", .module = expected.createModule() },
    }));
    manifest.attachment.attach(b, source);
    const executable = b.addExecutable(.{
        .name = "compiler-invocation-fixture",
        .root_module = source,
        .use_llvm = false,
    });
    step.dependOn(&b.addRunArtifact(executable).step);
}

fn addIsolationFixture(
    b: *std.Build,
    options: module.ModuleOptions,
    step: *std.Build.Step,
    filters: []const []const u8,
    test_cwd: ?[]const u8,
) void {
    const shared = b.createModule(options.createOptions(b, "fixture/isolation/shared.zig", &.{}));
    manifest.attachment.attach(b, shared);
    const alias = b.createModule(options.createOptions(b, "fixture/isolation/alias.zig", &.{
        .{ .name = "shared", .module = shared },
    }));
    const observed = invocation.configuration.observe(b) catch |err| {
        std.debug.panic("compiler invocation qualification: {t}", .{err});
    };
    const qualified = if (observed) |record| !manifest.foreign.observing(record) else false;
    const pure = isolationRoot(b, options, shared, alias, qualified, false);
    const native = isolationRoot(b, options, shared, alias, false, true);
    _ = pure.getGraph();
    _ = native.getGraph();
    const files = b.addWriteFiles();
    const roots = [_]*std.Build.Module{ pure, pure, pure, native };
    const names = [_][]const u8{ "first", "repeat", "changed", "native" };
    for (roots, names, 0..) |root, name, index| {
        const executable = b.addExecutable(.{
            .name = "compiler-isolation-fixture",
            .root_module = root,
            .use_llvm = false,
        });
        executable.rdynamic = index == 2;
        const run = b.addRunArtifact(executable);
        _ = files.addCopyFile(run.addOutputFileArg("identity.bin"), b.fmt("{s}.bin", .{name}));
        step.dependOn(&run.step);
    }
    const results = files.add("root.zig", "pub const first = @embedFile(\"first.bin\");\n" ++
        "pub const repeated = @embedFile(\"repeat.bin\");\n" ++
        "pub const changed = @embedFile(\"changed.bin\");\n" ++
        "pub const native = @embedFile(\"native.bin\");\n");
    const tests = b.addTest(.{
        .name = "compiler-isolation",
        .root_module = b.createModule(options.createOptions(b, "fixture/isolation/test.zig", &.{.{
            .name = "isolated_compilers",
            .module = b.createModule(options.createOptionsWithRoot(results, &.{})),
        }})),
        .filters = filters,
    });
    step.dependOn(&runTest(b, tests, test_cwd).step);
}

fn isolationRoot(
    b: *std.Build,
    options: module.ModuleOptions,
    shared: *std.Build.Module,
    alias: *std.Build.Module,
    qualified: bool,
    link_libc: bool,
) *std.Build.Module {
    const expected = b.addOptions();
    expected.addOption(bool, "qualified", qualified);
    var root = options.createOptions(b, "fixture/isolation/main.zig", &.{
        .{ .name = "shared", .module = shared },
        .{ .name = "alias", .module = alias },
        .{ .name = "expected", .module = expected.createModule() },
    });
    root.link_libc = link_libc;
    return b.createModule(root);
}
