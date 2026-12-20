const std = @import("std");
const choir = @import("choir");
const gpu = @import("gpu");
const exec = @import("../../executable/root.zig");
const artifact = @import("root.zig").artifact;
const program = @import("../program/root.zig");

const FragmentCompilerOptions = exec.FragmentCompilerOptions;
const ArtifactOptions = exec.KernelCompilerOptions;

pub fn compileFragment(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    graph: *program.Program,
    options: FragmentCompilerOptions,
) !*exec.CompiledFragment {
    const artifact_start = nowNs();
    const profile = try exec.fragment.backendTargetProfile(
        handle,
        options.artifact_format,
        .exact,
    );
    const artifact_job = try artifact.createJob(
        allocator,
        profile,
        graph,
        artifactPlanOptions(options),
    );
    defer artifact_job.deinit();
    try options.instrumentation.record(.plan_create_backend_artifacts, artifact_start);
    return try exec.compileFragmentFromArtifactJob(allocator, artifact_job);
}

pub fn createArtifact(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    graph: *program.Program,
    options: ArtifactOptions,
) !gpu.KernelArtifact {
    const compiled = try compileFragment(allocator, handle, graph, .{
        .artifact_format = options.artifact_format,
        .compile_failure = options.compile_failure,
        .body_compilation_policy = options.body_compilation_policy,
        .authored_kernel_diagnostic_id = options.authored_kernel_diagnostic_id,
        .instrumentation = options.instrumentation,
    });
    defer compiled.deinit();
    if (compiled.kernelCount() != 1) return error.InvalidArtifact;
    return try exec.candidate.copyKernelArtifactToAllocator(
        allocator,
        compiled.artifactPlan().kernels.items[0].artifact,
    );
}

fn artifactPlanOptions(options: FragmentCompilerOptions) artifact.Options {
    return .{
        .format = options.artifact_format,
        .compile_failure = options.compile_failure,
        .body_compilation_policy = options.body_compilation_policy,
        .kernel_plan = .{ .diagnostic_id = options.authored_kernel_diagnostic_id },
    };
}

fn nowNs() i128 {
    return choir.work.parallel.nowNanos(null);
}
