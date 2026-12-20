const std = @import("std");
const root = @import("../../root.zig");
const macho = @import("root.zig");

pub fn linkExecutable(
    allocator: std.mem.Allocator,
    inputs: []const root.Input,
    options: root.LinkOptions,
) root.Error!root.LinkedImage {
    if (options.output_kind == .relocatable) {
        return macho.relocatable.linkRelocatable(allocator, inputs, options);
    }
    return switch (options.target.architecture) {
        .x86_64 => blk: {
            if (options.macho_dylibs.len != 0 or options.rpaths.len != 0 or options.pie or options.gc_sections or options.strip_debug or options.strip_all or options.keep_local_symbols) {
                break :blk macho.general.linkExecutable(allocator, inputs, options);
            }
            for (inputs) |input| {
                if (macho.dylib.isStubInput(input.bytes) or root.archive.isArchive(input.bytes)) {
                    break :blk macho.general.linkExecutable(allocator, inputs, options);
                }
            }
            break :blk macho.classic.linkExecutable(allocator, inputs, options);
        },
        .aarch64 => macho.executable.linkExecutable(allocator, inputs, options),
        else => error.UnsupportedArchitecture,
    };
}
