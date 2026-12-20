const std = @import("std");
const build_api = @import("build_api");
const nolibc = @import("nolibc.zig");
const platform = @import("platform.zig");

pub const StackSwitchArchitecture = platform.StackSwitchArchitecture;
pub const ThreadLocalPointer = platform.ThreadLocalPointer;
pub const NoLibcArtifactPolicy = nolibc.NoLibcArtifactPolicy;
pub const NoLibcNeededAttachment = nolibc.NoLibcNeededAttachment;
pub const NoLibcNeededCheck = nolibc.NoLibcNeededCheck;
pub const installsFreedesktopAppAssets = platform.installsFreedesktopAppAssets;
pub const supportsTinyAotSmoke = platform.supportsTinyAotSmoke;
pub const stackSwitchArchitecture = platform.stackSwitchArchitecture;
pub const supportsStackfulPrompts = platform.supportsStackfulPrompts;
pub const linkNativeWindowing = platform.linkNativeWindowing;
pub const linkAppleMetal = platform.linkAppleMetal;
pub const linkAppleAudio = platform.linkAppleAudio;
pub const linkAppleMidi = platform.linkAppleMidi;
pub const linkAppleGameController = platform.linkAppleGameController;
pub const linkAppleProcess = platform.linkAppleProcess;
pub const addThreadLocalPointer = platform.addThreadLocalPointer;
pub const addNoLibcNeededCheck = nolibc.addNoLibcNeededCheck;
pub const attachNoLibcNeededCheck = nolibc.attachNoLibcNeededCheck;
pub const linkLibc = platform.linkLibc;

pub fn module(dependency: *std.Build.Dependency, target: std.Target) *std.Build.Module {
    const no_libc = target.os.tag == .freestanding;
    return dependency.module(if (no_libc) "sys_no_libc" else "sys");
}

pub const Graph = struct {
    targets: build_api.Targets,
    options: build_api.ModuleOptions,
    alloc_phase: *std.Build.Module,
    channel: *std.Build.Module,
    sys: *std.Build.Module,
    sys_no_libc: *std.Build.Module,
    sys_net_wire: *std.Build.Module,
    sys_kvm: *std.Build.Module,
    sys_audio: *std.Build.Module,
    sys_font: *std.Build.Module,
};

pub fn add(b: *std.Build) Graph {
    const targets = build_api.standardTargets(b);
    const target = targets.product;
    const optimize = b.standardOptimizeOption(.{});
    const module_options = build_api.ModuleOptions{
        .target = target,
        .optimize = optimize,
    };
    const alloc_phase_dep = b.dependency("alloc_phase", .{
        .target = target,
        .optimize = optimize,
    });

    const alloc_phase_mod = alloc_phase_dep.module("alloc_phase");
    const channel_mod = b.dependency("alloc_observe_channel", .{
        .target = target,
        .optimize = optimize,
    }).module("alloc_observe_channel");
    const sys_net_wire_mod = b.addModule(
        "sys_net_wire",
        module_options.createOptions(b, "src/net/wire.zig", &.{}),
    );
    const sys_options = module_options.createOptions(b, "src/root.zig", &.{
        .{ .name = "alloc_observe_channel", .module = channel_mod },
        .{ .name = "alloc_phase", .module = alloc_phase_mod },
        .{ .name = "sys_net_wire", .module = sys_net_wire_mod },
    });
    const sys_mod = b.addModule("sys", sys_options);
    _ = b.addModule("sys_semantic", sys_options);
    linkAppleProcess(sys_mod, target.result);
    const sys_no_libc_mod = b.addModule(
        "sys_no_libc",
        module_options.createOptions(b, "src/nolibc.zig", &.{
            .{ .name = "alloc_observe_channel", .module = channel_mod },
            .{ .name = "sys_net_wire", .module = sys_net_wire_mod },
        }),
    );
    const sub_sys_mod = if (target.result.os.tag == .freestanding) sys_no_libc_mod else sys_mod;
    const sys_kvm_mod = b.addModule(
        "sys_kvm",
        module_options.createOptions(b, "src/kvm/root.zig", &.{
            .{ .name = "sys", .module = sub_sys_mod },
        }),
    );
    const sys_audio_mod = b.addModule(
        "sys_audio",
        module_options.createOptions(b, "src/audio/root.zig", &.{
            .{ .name = "alloc_phase", .module = alloc_phase_mod },
            .{ .name = "sys", .module = sub_sys_mod },
        }),
    );
    platform.linkAppleAudio(sys_audio_mod, target.result);
    const sys_font_mod = b.addModule(
        "sys_font",
        module_options.createOptions(b, "src/font/root.zig", &.{
            .{ .name = "alloc_phase", .module = alloc_phase_mod },
            .{ .name = "sys", .module = sub_sys_mod },
        }),
    );

    build_api.registerModule(b, "nolibc_inspect", nolibc.inspectModule(b, target, optimize));

    return .{
        .targets = targets,
        .options = module_options,
        .alloc_phase = alloc_phase_mod,
        .channel = channel_mod,
        .sys = sys_mod,
        .sys_no_libc = sys_no_libc_mod,
        .sys_net_wire = sys_net_wire_mod,
        .sys_kvm = sys_kvm_mod,
        .sys_audio = sys_audio_mod,
        .sys_font = sys_font_mod,
    };
}

pub fn build(b: *std.Build) void {
    _ = add(b);
}
