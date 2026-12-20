const std = @import("std");
const tldr_image = @import("tldr_image");
const artifact = @import("artifact/root.zig");
const bound_set = @import("bounds.zig");
const builtins = @import("builtins.zig");
const image = @import("image.zig");
const trampoline = @import("trampoline.zig");
const value = @import("value.zig");

const Signature = artifact.Signature;

pub const ExecutablePolicy = tldr_image.host.ExecutablePolicy;

pub const Builtin = struct {
    name: []const u8,
    address: usize,
};

pub const Bound = bound_set.Bound;
pub const Bounds = bound_set.Bounds;
pub const Line = image.Line;

pub fn assertTarget(comptime T: type) void {
    comptime {
        expect(T, "unavailable", ?[]const u8);
        expect(T, "architecture", artifact.Architecture);
        expect(T, "abi", artifact.Abi);
        expect(T, "image_architecture", ?tldr_image.Architecture);
        if (T.unavailable == null and T.image_architecture == null)
            @compileError(@typeName(T) ++ " has no native image architecture");
        expect(T, "executable_policy", ExecutablePolicy);
        expect(T, "builtin_count", usize);
        expect(T, "builtin", fn (usize) Builtin);
        expect(T, "admitsSignature", fn (*const Signature) bool);
        expect(T, "entersSignature", fn (*const Signature) bool);
        expect(T, "bounds", Bounds);
        expect(T, "enter", fn (usize, *const Signature, []const value.Value, []value.Value) void);
    }
}

fn expect(comptime T: type, comptime name: []const u8, comptime Expected: type) void {
    if (!@hasDecl(T, name)) @compileError(@typeName(T) ++ " declares no " ++ name);
    const Actual = @TypeOf(@field(T, name));
    if (Actual != Expected)
        @compileError(@typeName(T) ++ "." ++ name ++ " is " ++ @typeName(Actual) ++ ", not " ++
            @typeName(Expected));
}

pub fn Unavailable(comptime why: []const u8) type {
    return struct {
        pub const unavailable: ?[]const u8 = why;
        pub const architecture: artifact.Architecture = .unknown;
        pub const abi: artifact.Abi = .{};
        pub const image_architecture: ?tldr_image.Architecture = null;
        pub const executable_policy: ExecutablePolicy = .unverified;
        pub const builtin_count: usize = 0;
        pub const bounds: Bounds = .none;

        pub fn builtin(_: usize) Builtin {
            unreachable;
        }
        pub fn admitsSignature(_: *const Signature) bool {
            unreachable;
        }
        pub fn entersSignature(_: *const Signature) bool {
            unreachable;
        }
        pub fn enter(_: usize, _: *const Signature, _: []const value.Value, _: []value.Value) void {
            unreachable;
        }
    };
}

pub fn TargetFor(comptime arch: tldr_image.Architecture, comptime darwin: bool) type {
    return struct {
        pub const unavailable: ?[]const u8 = null;
        pub const architecture: artifact.Architecture = @field(artifact.Architecture, @tagName(arch));
        pub const abi: artifact.Abi = .{
            .name = switch (arch) {
                .x86_64 => "sysv",
                .aarch64 => if (darwin) "apple-arm64" else "aapcs",
                .riscv64 => "lp64d",
            },
            .calling_convention = "c",
            .pointer_width_bits = 64,
            .endianness = .little,
        };
        pub const image_architecture: ?tldr_image.Architecture = arch;
        pub const executable_policy: ExecutablePolicy = if (darwin)
            .macos_non_hardened
        else
            .linux;
        pub const builtin_count: usize = 2 + builtins.math_symbols.len;

        pub fn builtin(index: usize) Builtin {
            std.debug.assert(index < builtin_count);
            return switch (index) {
                0 => .{ .name = "malloc", .address = @intFromPtr(&builtins.malloc) },
                1 => .{ .name = "free", .address = @intFromPtr(&builtins.free) },
                else => .{
                    .name = builtins.math_symbols[index - 2].name(),
                    .address = builtins.math_symbols[index - 2].address(),
                },
            };
        }

        pub fn admitsSignature(signature: *const Signature) bool {
            return signature.isValid();
        }

        pub fn entersSignature(signature: *const Signature) bool {
            return trampoline.agrees(signature, "choir");
        }

        pub const enter = trampoline.enter;
        pub const bounds: Bounds = .{
            .parameters = Signature.max_parameters,
        };
    };
}
