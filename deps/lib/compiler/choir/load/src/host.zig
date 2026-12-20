const std = @import("std");
const builtin = @import("builtin");
const runtime = @import("runtime.zig");
const target = @import("target.zig");

pub const Profile = struct {
    os: std.Target.Os.Tag,
    arch: std.Target.Cpu.Arch,
    abi: std.Target.Abi = .none,
    single_threaded: bool = false,

    pub const current: Profile = .{
        .os = builtin.os.tag,
        .arch = builtin.cpu.arch,
        .abi = builtin.abi,
        .single_threaded = builtin.single_threaded,
    };

    pub fn pointerWidthBits(self: Profile) u16 {
        return std.Target.ptrBitWidth_arch_abi(self.arch, self.abi);
    }
};

pub fn reason(comptime profile: Profile) ?[]const u8 {
    return comptime switch (profile.arch) {
        .x86_64 => if (profile.os == .windows)
            "x86_64 execution follows the System V convention, " ++
                "and Windows uses the Microsoft x64 convention"
        else if (profile.os != .linux and profile.os != .macos)
            "x86_64 execution is admitted on Linux and macOS only, and " ++
                @tagName(profile.os) ++ " has no witness"
        else if (profile.pointerWidthBits() != 64)
            "x86_64 execution needs 64-bit pointers, and the " ++
                @tagName(profile.abi) ++ " ABI has " ++
                std.fmt.comptimePrint("{d}", .{profile.pointerWidthBits()})
        else
            null,
        .aarch64 => if (profile.os != .linux and profile.os != .macos)
            "aarch64 execution is admitted on Linux and macOS only, and " ++
                @tagName(profile.os) ++ " has no witness"
        else if (profile.pointerWidthBits() != 64)
            "aarch64 execution needs 64-bit pointers"
        else
            null,
        .riscv64 => if (profile.os != .linux)
            "riscv64 execution is admitted on Linux only, and " ++
                @tagName(profile.os) ++ " has no witness"
        else if (profile.pointerWidthBits() != 64)
            "riscv64 execution needs 64-bit pointers"
        else
            null,
        else => "no execution target exists for " ++ @tagName(profile.arch),
    };
}

pub fn Select(comptime profile: Profile) type {
    if (reason(profile)) |why| return target.Unavailable(why);
    return switch (profile.arch) {
        .x86_64 => target.TargetFor(.x86_64, profile.os == .macos),
        .aarch64 => target.TargetFor(.aarch64, profile.os == .macos),
        .riscv64 => target.TargetFor(.riscv64, false),
        else => unreachable,
    };
}

pub const native = struct {
    pub const Target: type = Select(Profile.current);
    pub const Runtime: type = runtime.Runtime(Target);
    pub const available: bool = Runtime.available;
    pub const reason: ?[]const u8 = if (Target.unavailable) |why|
        why
    else if (!available)
        "native execution requires an explicit qualified executable product policy"
    else
        null;
};
