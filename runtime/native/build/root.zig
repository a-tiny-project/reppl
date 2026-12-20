const std = @import("std");
const build_api = @import("build_api");

pub fn build(b: *std.Build) void {
    const config = build_api.resolvePackageConfiguration(b);
    var policy = config.policy;
    policy.target = @import("options.zig").nativeTarget(b, policy.target);
    const with_broker = b.option(
        bool,
        "with-broker",
        "Build and stage the Linux glibc tiny-gpu-broker subprocess",
    ) orelse false;
    const options = .{ .target = policy.target, .optimize = policy.optimize };
    const coremath = b.dependency("coremath", options);
    b.addNamedLazyPath("coremath_wasm", coremath.namedLazyPath("wasm"));
    const compact_target = b.resolveTargetQuery(.{
        .cpu_arch = .wasm32,
        .os_tag = .freestanding,
        .cpu_model = .{ .explicit = &std.Target.wasm.cpu.generic },
        .cpu_features_sub = std.Target.wasm.featureSet(&.{.relaxed_simd}),
    });
    const compact_wasm = b.addExecutable(.{
        .name = "compact",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/compact_wasm.zig"),
            .target = compact_target,
            .optimize = .ReleaseFast,
            .strip = true,
        }),
    });
    compact_wasm.entry = .disabled;
    compact_wasm.import_memory = true;
    compact_wasm.initial_memory = 65536;
    compact_wasm.stack_size = 16384;
    compact_wasm.root_module.export_symbol_names = &.{ "reppl_church_compact_arena", "__stack_pointer" };
    b.addNamedLazyPath("compact_wasm", compact_wasm.getEmittedBin());
    const accy = (if (with_broker)
        b.dependency("accy", options)
    else
        b.dependency("accy", .{
            .target = policy.target,
            .optimize = policy.optimize,
            .@"with-broker" = false,
        })).module("accy");
    if (with_broker) {
        if (accy.import_table.get("gpu")) |gpu_mod| {
            if (gpu_mod.owner.named_lazy_paths.get("tiny-gpu-broker")) |broker| {
                b.addNamedLazyPath("tiny-gpu-broker", broker);
            }
        }
    }
    const capacity = @import("options.zig").capacity(b);
    const lean_include = b.option([]const u8, "lean-include", "Lean's include directory, kept for compatibility; enables pure-Zig Lean FFI exports") orelse "";
    const lean_ffi = (b.option(bool, "lean-ffi", "Include the pure-Zig Lean FFI exports") orelse false) or (lean_include.len > 0);
    const shim = b.addOptions();
    shim.addOption(bool, "lean", lean_ffi);
    const linux_no_libc = policy.target.result.os.tag == .linux;
    const coremath_module = if (linux_no_libc)
        coremath.module("coremath_declared")
    else
        coremath.module("coremath");
    const imports = [_]std.Build.Module.Import{
        .{ .name = "capacity_options", .module = capacity },
        .{ .name = "shim_options", .module = shim.createModule() },
        .{ .name = "accy", .module = accy },
        .{ .name = "choir", .module = accy.import_table.get("choir").? },
        .{ .name = "choir_load", .module = accy.import_table.get("choir_load").? },
        .{ .name = "gpu", .module = accy.import_table.get("gpu").? },
        .{ .name = "gpu_abi", .module = accy.import_table.get("gpu_abi").? },
        .{ .name = "gpu_cpu", .module = accy.import_table.get("gpu_cpu").? },
        .{ .name = "coremath", .module = coremath_module },
        .{ .name = "philox", .module = b.dependency("philox", options).module("philox") },
    };
    const church = b.addModule("church", policy.createOptions(b, "src/root.zig", &imports));
    if (linux_no_libc) attachNoLibcCoremath(b, church, coremath);
    var emitting = imports;
    for (&emitting) |*import| {
        if (std.mem.eql(u8, import.name, "coremath")) import.module = coremath.module("coremath_declared");
    }
    _ = b.addModule("church_emitter", policy.createOptions(b, "src/wasm.zig", &emitting));
    const lean_pic = b.option(bool, "lean-pic", "Build libreppl_church with PIC for shared-library precompilation") orelse false;
    if (lean_ffi) {
        church.addImport("pluck", b.dependency("pluck", options).module("pluck"));
        if (lean_pic or policy.target.result.os.tag == .macos) church.pic = true;
    }
    const tests = b.addModule("church_tests", policy.createOptions(b, "src/test.zig", &imports));
    if (linux_no_libc) attachNoLibcCoremath(b, tests, coremath);
    if (lean_ffi) tests.addImport("pluck", b.dependency("pluck", options).module("pluck"));
    tests.addAnonymousImport("lean_layout.h", .{ .root_source_file = b.path("ffi/lean_layout.h") });
    const source_fixture = b.addOptions();
    source_fixture.addOption(bool, "cuda", b.option(bool, "source-cuda", "Run the source fixture on CUDA") orelse false);
    source_fixture.addOption(i32, "device", b.option(i32, "source-device", "CUDA device ordinal") orelse 0);
    tests.addOptions("source_fixture", source_fixture);
    tests.addImport("monte_carlo", @import("options.zig").monteCarlo(b));
    const unit = b.addTest(.{
        .root_module = tests,
        .filters = config.test_filters,
    });
    unit.step.max_rss = @import("options.zig").compile_rss;
    const run_unit = b.addRunArtifact(unit);
    if (build_api.cuda_driver.directory(b, b.option(
        []const u8,
        "cuda-host-library-path",
        "Directory containing CUDA driver libraries for host qualification",
    ))) |path| {
        build_api.environment.setDirectory(run_unit, "LD_LIBRARY_PATH", path);
    }
    const wasm_step = addWasmCheck(b, policy.optimize, capacity);
    wasm_step.dependOn(&compact_wasm.step);
    const test_step = b.step("test", "Check the native Church implementation");
    test_step.dependOn(&run_unit.step);
    if (config.test_filters.len == 0) test_step.dependOn(wasm_step);
    if (build_api.addNoLibcNeededCheck(b, .{
        .target = policy.target,
        .step_name = "no-libc-needed",
        .description = "Check the native Church test binary does not require libc",
        .label = "reppl-native-no-libc-needed",
        .artifacts = &.{unit},
        .strict_undefined = .all,
    })) |check| {
        test_step.dependOn(check);
    }
}

fn addWasmCheck(
    b: *std.Build,
    optimize: std.builtin.OptimizeMode,
    capacity: *std.Build.Module,
) *std.Build.Step {
    const wasm_target = b.resolveTargetQuery(.{
        .cpu_arch = .wasm32,
        .os_tag = .freestanding,
    });
    const wasm_policy = build_api.ModuleOptions{
        .target = wasm_target,
        .optimize = optimize,
    };
    const wasm_options = .{ .target = wasm_target, .optimize = optimize };
    const wasm_accy = b.dependency("accy", .{
        .target = wasm_target,
        .optimize = optimize,
        .@"with-broker" = false,
    }).module("accy");
    const wasm_coremath = b.dependency("coremath", wasm_options).module("coremath_declared");
    const wasm_philox = b.dependency("philox", wasm_options).module("philox");
    const wasm_shim = b.addOptions();
    wasm_shim.addOption(bool, "lean", false);
    const wasm_imports = [_]std.Build.Module.Import{
        .{ .name = "capacity_options", .module = capacity },
        .{ .name = "shim_options", .module = wasm_shim.createModule() },
        .{ .name = "accy", .module = wasm_accy },
        .{ .name = "choir", .module = wasm_accy.import_table.get("choir").? },
        .{ .name = "choir_load", .module = wasm_accy.import_table.get("choir_load").? },
        .{ .name = "gpu", .module = wasm_accy.import_table.get("gpu").? },
        .{ .name = "gpu_abi", .module = wasm_accy.import_table.get("gpu_abi").? },
        .{ .name = "gpu_cpu", .module = wasm_accy.import_table.get("gpu_cpu").? },
        .{ .name = "coremath", .module = wasm_coremath },
        .{ .name = "philox", .module = wasm_philox },
    };
    const wasm_church = b.createModule(wasm_policy.createOptions(b, "src/root.zig", &wasm_imports));
    const wasm_check = b.createModule(wasm_policy.createOptions(b, "src/wasm_check.zig", &.{
        .{ .name = "church", .module = wasm_church },
    }));
    const wasm_lib = b.addLibrary(.{
        .linkage = .static,
        .name = "reppl-native-wasm32",
        .root_module = wasm_check,
    });
    const step = b.step("wasm-check", "Compile lib/research/reppl/runtime/native for wasm32-freestanding");
    step.dependOn(&wasm_lib.step);
    return step;
}

fn attachNoLibcCoremath(
    b: *std.Build,
    module: *std.Build.Module,
    coremath: *std.Build.Dependency,
) void {
    module.addIncludePath(b.path("ffi/coremath"));
    module.addIncludePath(coremath.path("shim/freestanding"));
    module.addCSourceFiles(.{
        .root = coremath.path("vendor"),
        .files = &.{
            "exp/exp.c",
            "log/log.c",
            "log1p/log1p.c",
            "expm1/expm1.c",
            "sin/sin.c",
            "cos/cos.c",
        },
        .flags = &.{ "-O2", "-ffp-contract=off", "-ffreestanding", "-D__MM_MALLOC_H" },
    });
}
