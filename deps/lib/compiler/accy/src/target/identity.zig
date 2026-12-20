const std = @import("std");

pub const KernelLaunchIdentity = struct {
    kernel_id: usize,
    outline_id: usize,
    work_item_id: usize,
    launch_index: usize,
    launch_count: usize,
    generated_index: ?usize,

    pub fn init(kernel_id: usize, outline_id: usize, work_item_id: usize, launch_index: usize, run_start: usize, run_len: usize) error{InvalidArtifact}!KernelLaunchIdentity {
        const count = @max(run_len, 1);
        if (launch_index >= count) return error.InvalidArtifact;
        return .{
            .kernel_id = kernel_id,
            .outline_id = outline_id,
            .work_item_id = work_item_id,
            .launch_index = launch_index,
            .launch_count = count,
            .generated_index = if (run_len == 0) null else std.math.add(usize, run_start, launch_index) catch return error.InvalidArtifact,
        };
    }

    pub fn require(self: KernelLaunchIdentity, kernel_id: usize, work_item_id: usize) error{InvalidArtifact}!void {
        if (self.kernel_id != kernel_id or self.work_item_id != work_item_id or
            self.launch_count == 0 or self.launch_index >= self.launch_count)
        {
            return error.InvalidArtifact;
        }
    }
};
