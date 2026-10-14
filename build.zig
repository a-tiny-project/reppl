const std = @import("std");
const build_api = @import("build_api");
const graph = @import("build/root.zig");

/// The Monte Carlo test option, shared with the benchmark package.
pub const options = @import("build/options.zig");

pub fn build(b: *std.Build) void {
    build_api.package(b, graph.build);
}
