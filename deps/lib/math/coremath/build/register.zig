const std = @import("std");
const build_api = @import("build_api");
const sys_build = @import("sys");

const sources = [_][]const u8{
    "exp/exp.c", "log/log.c", "log1p/log1p.c", "expm1/expm1.c", "sin/sin.c", "cos/cos.c",
};

const LibcSupport = struct {
    include_dir: std.Build.LazyPath,
    archive: ?*std.Build.Step.Compile = null,
};

pub fn build(b: *std.Build) void {
    const options = build_api.ModuleOptions{
        .target = build_api.standardTargets(b).product,
        .optimize = b.standardOptimizeOption(.{}),
    };
    const product_libc = libcSupport(b, options.target, options.optimize);
    _ = vendored(b, b.addModule("coremath", options.createOptions(b, "src/root.zig", &.{})), product_libc);
    b.addModule("coremath_declared", options.createOptions(b, "src/root.zig", &.{}))
        .addAnonymousImport("coremath_pin", .{ .root_source_file = b.path("vendor/PIN") });
    const exp_corpus = b.addModule("exp_corpus", options.createOptions(b, "src/exp_corpus.zig", &.{}));
    exp_corpus.addAnonymousImport("exp.tsv", .{ .root_source_file = b.path("assets/corpus/exp.tsv") });

    const log_corpus = b.addModule("log_corpus", options.createOptions(b, "src/log_corpus.zig", &.{}));
    log_corpus.addAnonymousImport("log.tsv", .{ .root_source_file = b.path("assets/corpus/log.tsv") });

    const test_step = b.step("test", "Run lib/math/coremath digest, NaN and pin tests");
    const coremath_tests = b.addTest(.{
        .name = "coremath-tests",
        .root_module = vendored(b, b.createModule(options.createOptions(b, "src/test.zig", &.{})), product_libc),
        .filters = build_api.focusedTestFilters(b),
    });
    coremath_tests.root_module.addImport("exp_corpus", exp_corpus);
    coremath_tests.root_module.addImport("log_corpus", log_corpus);
    test_step.dependOn(&b.addRunArtifact(coremath_tests).step);

    const pin_tests = b.addTest(.{
        .name = "coremath-pin-tests",
        .root_module = vendored(b, b.createModule(options.createOptions(b, "vendor/pin.zig", &.{})), product_libc),
        .filters = build_api.focusedTestFilters(b),
    });
    test_step.dependOn(&b.addRunArtifact(pin_tests).step);

    const reactor: build_api.ModuleOptions = .{
        .target = b.resolveTargetQuery(.{
            .cpu_arch = .wasm32,
            .os_tag = .wasi,
            .cpu_model = .{ .explicit = &std.Target.wasm.cpu.generic },
            .cpu_features_sub = std.Target.wasm.featureSet(&.{.relaxed_simd}),
        }),
        .optimize = .ReleaseFast,
        .strip = true,
    };
    const reactor_libc = libcSupport(b, reactor.target, reactor.optimize);
    const companion = b.addExecutable(.{
        .name = "coremath",
        .root_module = vendored(b, b.createModule(reactor.createOptions(b, "src/companion.zig", &.{})), reactor_libc),
    });
    companion.entry = .disabled;
    companion.wasi_exec_model = .reactor;
    companion.root_module.export_symbol_names = &.{
        "_initialize",
        "coremath_exp",
        "coremath_log",
        "coremath_log1p",
        "coremath_expm1",
        "coremath_sin",
        "coremath_cos",
    };
    b.addNamedLazyPath("wasm", companion.getEmittedBin());
    const binding_module = b.createModule(.{
        .root_source_file = b.path("build/wasm_binding.zig"),
        .target = b.graph.host,
        .optimize = .ReleaseFast,
    });
    binding_module.addAnonymousImport("coremath_pin", .{ .root_source_file = b.path("vendor/PIN") });
    const binding_tool = b.addExecutable(.{ .name = "coremath-wasm-binding", .root_module = binding_module });
    const binding = b.addRunArtifact(binding_tool);
    binding.addFileArg(companion.getEmittedBin());
    b.addNamedLazyPath("wasm_binding", binding.addOutputFileArg("coremath.binding.json"));
    test_step.dependOn(&companion.step);

    const floor: build_api.ModuleOptions = .{
        .target = b.resolveTargetQuery(std.Target.Query.parse(.{
            .arch_os_abi = "x86_64-linux-none",
            .cpu_features = "x86_64_v3",
        }) catch unreachable),
        .optimize = .ReleaseSafe,
    };
    const floor_libc = libcSupport(b, floor.target, floor.optimize);
    const archive = b.addLibrary(.{
        .linkage = .static,
        .name = "coremath",
        .root_module = vendored(b, b.createModule(.{
            .target = floor.target,
            .optimize = floor.optimize,
        }), floor_libc),
    });
    archive.bundle_compiler_rt = true;
    const archived_module = b.createModule(floor.createOptions(b, "src/archive.zig", &.{}));
    const archived = b.addTest(.{
        .name = "coremath-archive-tests",
        .root_module = archived_module,
    });
    archived.root_module.link_libc = false;
    archived.root_module.linkLibrary(archive);
    const archived_run = b.addRunArtifact(archived);
    archived_run.skip_foreign_checks = true;
    test_step.dependOn(&archived_run.step);

    if (sys_build.addNoLibcNeededCheck(b, .{
        .target = options.target,
        .step_name = "no-libc-needed",
        .description = "Check lib/math/coremath test binaries require no host libc",
        .label = "coremath-no-libc-needed",
        .artifacts = &.{ coremath_tests, pin_tests, archived },
        .strict_undefined = .all,
    })) |step| {
        test_step.dependOn(step);
    }

    const wasm_step = b.step("wasm-test", "Run the digest and NaN tests as wasm32-wasi under Node");
    const wasi: build_api.ModuleOptions = .{
        .target = b.resolveTargetQuery(.{ .cpu_arch = .wasm32, .os_tag = .wasi }),
        .optimize = options.optimize,
    };
    const wasi_libc = libcSupport(b, wasi.target, wasi.optimize);
    const wasm_module = b.createModule(wasi.createOptions(b, "src/test.zig", &.{}));
    const wasm_corpus = b.createModule(wasi.createOptions(b, "src/exp_corpus.zig", &.{}));
    wasm_corpus.addAnonymousImport("exp.tsv", .{ .root_source_file = b.path("assets/corpus/exp.tsv") });
    wasm_module.addImport("exp_corpus", wasm_corpus);
    const wasm_log_corpus = b.createModule(wasi.createOptions(b, "src/log_corpus.zig", &.{}));
    wasm_log_corpus.addAnonymousImport("log.tsv", .{ .root_source_file = b.path("assets/corpus/log.tsv") });
    wasm_module.addImport("log_corpus", wasm_log_corpus);
    const wasm_tests = b.addTest(.{ .root_module = vendored(b, wasm_module, wasi_libc) });
    const node_path = b.option([]const u8, "wasm-node-path", "Absolute path of the pinned Node");
    const node_version = b.option([]const u8, "wasm-node-version", "Node version, with its v");
    if (node_path == null or node_version == null or !std.fs.path.isAbsolute(node_path.?)) {
        const message = "wasm-test needs -Dwasm-node-path (absolute) and -Dwasm-node-version";
        const fail = b.addFail(message);
        fail.step.dependOn(&wasm_tests.step);
        wasm_step.dependOn(&fail.step);
        return;
    }
    const run = b.addSystemCommand(&.{ node_path.?, "--disable-warning=ExperimentalWarning" });
    run.addFileArg(b.path("src/fixture/wasi.mjs"));
    run.addArg(node_version.?);
    run.addArtifactArg(wasm_tests);
    run.expectExitCode(0);
    wasm_step.dependOn(&run.step);
}

fn libcSupport(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
) LibcSupport {
    const result = target.result;
    const libc_dep = b.dependency("libc", .{
        .target = target,
        .optimize = optimize,
    });
    const include_dir = libc_dep.path("include");
    if (result.os.tag == .macos) {
        return .{ .include_dir = include_dir };
    }
    if (result.cpu.arch.isWasm()) {
        const prim_obj = b.addObject(.{
            .name = "coremath_libc_primitives",
            .root_module = libc_dep.module("libc_primitives"),
        });
        const root = b.createModule(.{
            .target = target,
            .optimize = optimize,
            .link_libc = false,
        });
        root.addObject(prim_obj);
        return .{
            .include_dir = include_dir,
            .archive = b.addLibrary(.{
                .linkage = .static,
                .name = "coremath_libc",
                .root_module = root,
            }),
        };
    }
    if (result.os.tag == .linux) {
        const libc_fenv_dep = b.dependency("libc", .{
            .target = target,
            .optimize = .ReleaseFast,
        });
        const fenv_mod = b.createModule(.{
            .root_source_file = b.path("src/libc_fenv.zig"),
            .target = target,
            .optimize = .ReleaseFast,
            .link_libc = false,
            .imports = &.{.{ .name = "libc_fenv", .module = libc_fenv_dep.module("libc_fenv") }},
        });
        const fenv_obj = b.addObject(.{
            .name = "coremath_libc_fenv",
            .root_module = fenv_mod,
        });
        const prim_obj = b.addObject(.{
            .name = "coremath_libc_primitives",
            .root_module = libc_dep.module("libc_primitives"),
        });
        const root = b.createModule(.{
            .target = target,
            .optimize = optimize,
            .link_libc = false,
        });
        root.addObject(fenv_obj);
        root.addObject(prim_obj);
        return .{
            .include_dir = include_dir,
            .archive = b.addLibrary(.{
                .linkage = .static,
                .name = "coremath_libc",
                .root_module = root,
            }),
        };
    }
    return .{ .include_dir = include_dir };
}

fn vendored(b: *std.Build, module: *std.Build.Module, support: LibcSupport) *std.Build.Module {
    const target = module.resolved_target.?.result;
    module.link_libc = target.os.tag == .macos;
    if (target.cpu.arch.isWasm()) {
        module.addIncludePath(b.path("shim/wasm32"));
        module.addIncludePath(b.path("shim/freestanding"));
        module.addIncludePath(support.include_dir);
    } else if (target.os.tag == .freestanding) {
        module.addIncludePath(b.path("shim/freestanding"));
        module.addIncludePath(support.include_dir);
    } else if (target.os.tag == .linux) {
        module.addIncludePath(b.path("shim/freestanding"));
        module.addIncludePath(support.include_dir);
    }
    if (support.archive) |archive| {
        module.linkLibrary(archive);
    }
    if (module.root_source_file != null) module.addAnonymousImport("coremath_pin", .{ .root_source_file = b.path("vendor/PIN") });
    module.addCSourceFiles(.{
        .root = b.path("vendor"),
        .files = &sources,
        .flags = &.{ "-O2", "-ffp-contract=off" },
    });
    return module;
}
