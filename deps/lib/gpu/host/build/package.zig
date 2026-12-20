const std = @import("std");
const build_api = @import("build_api");
const checks = @import("checks.zig");
const public = @import("public.zig");

pub fn build(b: *std.Build) void {
    const graph = public.add(b);
    if (!graph.native) return;
    const archive = checks.add(b, graph);
    build_api.registerModule(b, "gpu-host-tests", archive.test_module);

    if (graph.broker) |broker_exe| {
        const install_broker = b.addInstallArtifact(broker_exe, .{});
        const broker_step = b.step("gpu-broker", "Install the Linux glibc GPU broker executable");
        broker_step.dependOn(&install_broker.step);
    }

    if (graph.agx_compile) |agx_compile_exe| {
        const install_agx_compile = b.addInstallArtifact(agx_compile_exe, .{});
        const agx_compile_step = b.step("agx-compile", "Install the macOS out-of-process AGX archive compiler executable");
        agx_compile_step.dependOn(&install_agx_compile.step);
    }
}
