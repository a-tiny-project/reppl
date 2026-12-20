const std = @import("std");
const build_api = @import("build_api");

const Root = enum {
    host,
    no_libc,
};

const Check = struct {
    target: []const u8,
    query: std.Target.Query,
    root: Root,
    link_libc: bool = false,
};

const x86_64_linux_gnu: std.Target.Query = .{ .cpu_arch = .x86_64, .os_tag = .linux, .abi = .gnu };
const x86_64_linux_musl: std.Target.Query = .{ .cpu_arch = .x86_64, .os_tag = .linux, .abi = .musl };
const aarch64_linux: std.Target.Query = .{ .cpu_arch = .aarch64, .os_tag = .linux };
const x86_64_macos: std.Target.Query = .{ .cpu_arch = .x86_64, .os_tag = .macos };
const aarch64_macos: std.Target.Query = .{ .cpu_arch = .aarch64, .os_tag = .macos };

const checks = [_]Check{
    .{ .target = "x86-64-linux-gnu", .query = x86_64_linux_gnu, .root = .host, .link_libc = true },
    .{ .target = "x86-64-linux-musl", .query = x86_64_linux_musl, .root = .host },
    .{ .target = "x86-64-linux-musl", .query = x86_64_linux_musl, .root = .no_libc },
    .{ .target = "aarch64-linux", .query = aarch64_linux, .root = .host },
    .{ .target = "aarch64-linux", .query = aarch64_linux, .root = .no_libc },
    .{ .target = "x86-64-macos", .query = x86_64_macos, .root = .host },
    .{ .target = "aarch64-macos", .query = aarch64_macos, .root = .host },
};

pub fn add(b: *std.Build, optimize: std.builtin.OptimizeMode) *std.Build.Step {
    const step = b.step(
        "platform-check",
        "Compile lib/base/sys and its tests for every supported target without running them",
    );
    const fs_test_options = b.addOptions();
    fs_test_options.addOption([]const u8, "regular_open_child_path", "");
    for (checks) |entry| {
        const options = build_api.ModuleOptions{
            .target = b.resolveTargetQuery(entry.query),
            .optimize = optimize,
        };
        const dependency_options = .{ .target = options.target, .optimize = optimize };
        const channel = b.dependency("alloc_observe_channel", dependency_options).module("alloc_observe_channel");
        const sys_net_wire = b.createModule(options.createOptions(b, "src/net/wire.zig", &.{}));
        const alloc_phase = b.dependency("alloc_phase", dependency_options).module("alloc_phase");
        var root_options = switch (entry.root) {
            .host => options.createOptions(b, "src/test.zig", &.{
                .{ .name = "alloc_observe_channel", .module = channel },
                .{ .name = "alloc_phase", .module = alloc_phase },
                .{ .name = "sys_net_wire", .module = sys_net_wire },
            }),
            .no_libc => options.createOptions(b, "src/nolibc.zig", &.{
                .{ .name = "alloc_observe_channel", .module = channel },
                .{ .name = "sys_net_wire", .module = sys_net_wire },
            }),
        };
        if (entry.link_libc) root_options.link_libc = true;
        const root = b.createModule(root_options);
        root.addOptions("fs_test_options", fs_test_options);
        const compile = b.addTest(.{
            .name = b.fmt("sys-{s}-{t}{s}-check", .{
                entry.target,
                entry.root,
                if (entry.link_libc) "-libc" else "",
            }),
            .root_module = root,
        });
        step.dependOn(&compile.step);
        if (entry.root == .host) {
            var sys_host_options = options.createOptions(b, "src/root.zig", &.{
                .{ .name = "alloc_observe_channel", .module = channel },
                .{ .name = "alloc_phase", .module = alloc_phase },
                .{ .name = "sys_net_wire", .module = sys_net_wire },
            });
            if (entry.link_libc) sys_host_options.link_libc = true;
            const sys_host = b.createModule(sys_host_options);
            const domain_suites = [_]struct { name: []const u8, source: []const u8, needs_phase: bool }{
                .{ .name = "kvm", .source = "src/kvm/test.zig", .needs_phase = false },
                .{ .name = "audio", .source = "src/audio/test.zig", .needs_phase = true },
                .{ .name = "font", .source = "src/font/test.zig", .needs_phase = true },
            };
            for (domain_suites) |suite| {
                var suite_options = if (suite.needs_phase)
                    options.createOptions(b, suite.source, &.{
                        .{ .name = "alloc_phase", .module = alloc_phase },
                        .{ .name = "sys", .module = sys_host },
                    })
                else
                    options.createOptions(b, suite.source, &.{
                        .{ .name = "sys", .module = sys_host },
                    });
                if (entry.link_libc) suite_options.link_libc = true;
                const domain_compile = b.addTest(.{
                    .name = b.fmt("sys-{s}-{s}{s}-check", .{
                        entry.target,
                        suite.name,
                        if (entry.link_libc) "-libc" else "",
                    }),
                    .root_module = b.createModule(suite_options),
                });
                step.dependOn(&domain_compile.step);
            }
        }
    }
    return step;
}
