const std = @import("std");
const build_api = @import("build_api");

const sources = [_][]const u8{
    "exp/exp.c", "log/log.c", "log1p/log1p.c", "expm1/expm1.c", "sin/sin.c", "cos/cos.c",
};

pub fn build(b: *std.Build) void {
    const options = build_api.ModuleOptions{
        .target = build_api.standardTargets(b).product,
        .optimize = b.standardOptimizeOption(.{}),
    };
    _ = vendored(b, b.addModule("coremath", options.createOptions(b, "src/root.zig", &.{})));

    const test_step = b.step("test", "Run lib/math/coremath digest, NaN and pin tests");
    for ([_][]const u8{ "src/test.zig", "vendor/pin.zig" }) |path| {
        const tests = b.addTest(.{
            .root_module = vendored(b, b.createModule(options.createOptions(b, path, &.{}))),
            .filters = build_api.focusedTestFilters(b),
        });
        test_step.dependOn(&b.addRunArtifact(tests).step);
    }

    // The companion: the six routines as one wasm32-wasi reactor, the named lazy path `wasm`.
    // wasi-libc supplies musl's fma, which compiler_rt's misrounds subnormal results without.
    // The generic CPU leaves out relaxed-simd, whose fused multiply-add is nondeterministic, and
    // ReleaseFast leaves out the safety panic, whose std I/O would import WASI. Stripping drops
    // the DWARF, about a megabyte, that a host never reads.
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
    const companion = b.addExecutable(.{
        .name = "coremath",
        .root_module = vendored(b, b.createModule(reactor.createOptions(b, "src/companion.zig", &.{}))),
    });
    companion.entry = .disabled;
    companion.wasi_exec_model = .reactor;
    companion.root_module.export_symbol_names = &.{
        "coremath_exp",   "coremath_log", "coremath_log1p",
        "coremath_expm1", "coremath_sin", "coremath_cos",
    };
    b.addNamedLazyPath("wasm", companion.getEmittedBin());
    test_step.dependOn(&companion.step);

    // The routines as a host's cc links them from a static archive that bundles compiler_rt, at
    // x86-64-v3, the floor of the archives that ship them. Foreign hosts skip it.
    const floor: build_api.ModuleOptions = .{
        .target = b.resolveTargetQuery(std.Target.Query.parse(.{
            .arch_os_abi = "x86_64-linux-gnu.2.26",
            .cpu_features = "x86_64_v3",
        }) catch unreachable),
        .optimize = .ReleaseSafe,
    };
    const archive = b.addLibrary(.{
        .linkage = .static,
        .name = "coremath",
        .root_module = vendored(b, b.createModule(.{
            .target = floor.target,
            .optimize = floor.optimize,
        })),
    });
    archive.bundle_compiler_rt = true;
    const archived_module = b.createModule(floor.createOptions(b, "src/archive.zig", &.{}));
    const archived = b.addTest(.{ .root_module = archived_module });
    archived.root_module.link_libc = true;
    archived.root_module.linkLibrary(archive);
    const archived_run = b.addRunArtifact(archived);
    archived_run.skip_foreign_checks = true;
    test_step.dependOn(&archived_run.step);

    const wasm_step = b.step("wasm-test", "Run the digest and NaN tests as wasm32-wasi under Node");
    const wasi: build_api.ModuleOptions = .{
        .target = b.resolveTargetQuery(.{ .cpu_arch = .wasm32, .os_tag = .wasi }),
        .optimize = options.optimize,
    };
    const wasm_module = b.createModule(wasi.createOptions(b, "src/test.zig", &.{}));
    const wasm_tests = b.addTest(.{ .root_module = vendored(b, wasm_module) });
    const node_path = b.option([]const u8, "wasm-node-path", "Absolute path of the pinned Node");
    const node_version = b.option([]const u8, "wasm-node-version", "Node version, with its v");
    if (node_path == null or node_version == null or !std.fs.path.isAbsolute(node_path.?)) {
        // The test still compiles under the step, so its compile-only twin checks it.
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

/// Compiles the vendored C into `module` byte for byte as upstream ships it. The shim headers
/// stand in only where the target's libc lacks one: fenv.h on wasm32, stdio.h freestanding.
fn vendored(b: *std.Build, module: *std.Build.Module) *std.Build.Module {
    const target = module.resolved_target.?.result;
    module.link_libc = target.os.tag != .freestanding;
    if (target.cpu.arch.isWasm()) module.addIncludePath(b.path("shim/wasm32"));
    if (target.os.tag == .freestanding) module.addIncludePath(b.path("shim/freestanding"));
    module.addCSourceFiles(.{
        .root = b.path("vendor"),
        .files = &sources,
        .flags = &.{ "-O2", "-ffp-contract=off" },
    });
    return module;
}
