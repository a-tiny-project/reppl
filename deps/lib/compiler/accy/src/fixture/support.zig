const target = @import("../target/root.zig");
const alloc_check = @import("accy_alloc_check");

pub const checkAllAllocationFailures = alloc_check.checkAllAllocationFailures;

pub fn requireNativeCpuArtifacts() !void {
    if (comptime !target.native_cpu_artifacts_supported) return error.SkipZigTest;
}
