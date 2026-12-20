const std = @import("std");
const build_api = @import("build_api");
const graph = @import("build/root.zig");

pub const DependencyOptions = graph.DependencyOptions;
pub const dependency = graph.dependency;
pub const dependencyOptions = graph.dependencyOptions;
pub const dependencyOptionsWithAlloc = graph.dependencyOptionsWithAlloc;
pub const cuda_shared_index_cases = @import("src/target/nvptx_bounds.zig").invalid;

pub fn build(b: *std.Build) void {
    build_api.package(b, graph.build);
}
