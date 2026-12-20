const std = @import("std");
const configuration = @import("configuration.zig");

pub fn register(
    b: *std.Build,
    config: configuration.Configuration,
    alloc: *std.Build.Module,
    locked: *std.Build.Module,
    alloc_limit: *std.Build.Module,
    wasm_allocator: *std.Build.Module,
    alloc_phase: *std.Build.Module,
) void {
    const alloc_tests = b.addTest(.{
        .root_module = alloc,
        .filters = config.test_filters,
    });
    const run_alloc_tests = b.addRunArtifact(alloc_tests);
    const test_step = b.step("test", "Run alloc tests");
    test_step.dependOn(&run_alloc_tests.step);

    const locked_tests = b.addTest(.{
        .root_module = locked,
        .filters = config.test_filters,
    });
    const run_locked_tests = b.addRunArtifact(locked_tests);
    test_step.dependOn(&run_locked_tests.step);

    const limit_tests = b.addTest(.{
        .root_module = alloc_limit,
        .filters = config.test_filters,
    });
    const run_limit_tests = b.addRunArtifact(limit_tests);
    test_step.dependOn(&run_limit_tests.step);

    const wasm_tests = b.addTest(.{
        .root_module = wasm_allocator,
        .filters = config.test_filters,
    });
    const run_wasm_tests = b.addRunArtifact(wasm_tests);
    test_step.dependOn(&run_wasm_tests.step);
    const limit_test_step = b.step("limit-test", "Run limit allocator tests");
    limit_test_step.dependOn(&run_limit_tests.step);

    const loop_restriction = b.addExecutable(.{
        .name = "alloc-loop-restriction",
        .root_module = b.createModule(config.policy.createOptions(
            b,
            "src/limit/loop.zig",
            &.{},
        )),
    });
    const loop_restriction_step = b.step(
        "loop-restriction",
        "Compile the bounded loop restriction exemplar",
    );
    loop_restriction_step.dependOn(&loop_restriction.step);

    const no_dependence_restriction = b.addObject(.{
        .name = "alloc-no-dependence-restriction",
        .root_module = b.createModule(config.policy.createOptions(
            b,
            "src/limit/dependence.zig",
            &.{},
        )),
    });
    const no_dependence_restriction_step = b.step(
        "no-dependence-restriction",
        "Compile the semantic dependence restriction exemplar",
    );
    no_dependence_restriction_step.dependOn(&no_dependence_restriction.step);

    const toaster_restriction = b.addExecutable(.{
        .name = "alloc-toaster-restriction",
        .root_module = b.createModule(config.policy.createOptions(
            b,
            "src/limit/toaster_budget.zig",
            &.{.{ .name = "alloc_phase", .module = alloc_phase }},
        )),
    });
    const toaster_restriction_step = b.step(
        "toaster-restriction",
        "Compile the toaster storage, stack, and demand budget restriction exemplar",
    );
    toaster_restriction_step.dependOn(&toaster_restriction.step);

    const stardust_observer_rel = "phase/src/observer/stardust.zig";
    if (b.root.access(b.graph.io, stardust_observer_rel, .{})) |_| {
        const positive_receipt = addStardustReceiptCommand(
            b,
            "src/limit/toaster_budget.zig",
            "toaster-budget-positive.receipt.json",
        );
        const negative_receipt = addStardustReceiptCommand(
            b,
            "src/limit/toaster_budget_refuted.zig",
            "toaster-budget-negative.receipt.json",
        );
        const witness_exe = b.addExecutable(.{
            .name = "alloc-toaster-budget-witness",
            .root_module = b.createModule(config.policy.createOptions(
                b,
                "src/limit/toaster_budget_witness.zig",
                &.{},
            )),
        });
        const run_witness = b.addRunArtifact(witness_exe);
        run_witness.addFileArg(positive_receipt);
        run_witness.addFileArg(negative_receipt);
        const witness_step = b.step(
            "toaster-budget-witness",
            "Verify Stardust storage_after_seal, stack_budget, and demand_budget receipts",
        );
        witness_step.dependOn(&run_witness.step);
    } else |_| {}
}

fn addStardustReceiptCommand(
    b: *std.Build,
    source_path: []const u8,
    receipt_basename: []const u8,
) std.Build.LazyPath {
    const cmd = b.addSystemCommand(&.{
        b.graph.zig_exe,
        "build-exe",
        "-fno-emit-bin",
    });
    const receipt = cmd.addPrefixedOutputFileArg("-fstardust-output=", receipt_basename);
    cmd.addArg("--dep");
    cmd.addArg("alloc_phase");
    cmd.addPrefixedFileArg("-Mroot=", b.path(source_path));
    cmd.addArg("--dep");
    cmd.addArg("capacity");
    cmd.addPrefixedFileArg("-Malloc_phase=", b.path("phase/src/root.zig"));
    cmd.addArg("--dep");
    cmd.addArg("capacity");
    cmd.addArg("--dep");
    cmd.addArg("observer");
    cmd.addPrefixedFileArg("-Mcapacity=", b.path("phase/src/capacity/root.zig"));
    cmd.addPrefixedFileArg("-Mobserver=", b.path("phase/src/observer/stardust.zig"));
    return receipt;
}
