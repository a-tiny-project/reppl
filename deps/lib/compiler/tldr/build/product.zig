const std = @import("std");
const build_api = @import("build_api");
const deps = @import("deps.zig");

pub const Product = struct {
    tldr: *std.Build.Module,
    tldr_elf: *std.Build.Module,
    tests: *std.Build.Module,
};

fn imports(dependencies: deps.Requested, buffer: *[9]std.Build.Module.Import) []const std.Build.Module.Import {
    var len: usize = 8;
    buffer[0] = .{ .name = "alloc", .module = dependencies.alloc };
    buffer[1] = .{ .name = "alloc_arena", .module = dependencies.alloc_arena };
    buffer[2] = .{ .name = "alloc_phase", .module = dependencies.alloc_phase };
    buffer[3] = .{ .name = "elf", .module = dependencies.elf };
    buffer[4] = .{ .name = "macho", .module = dependencies.macho };
    buffer[5] = .{ .name = "pe", .module = dependencies.pe };
    buffer[6] = .{ .name = "pretty", .module = dependencies.pretty };
    buffer[7] = .{ .name = "tldr_image", .module = dependencies.image };
    if (dependencies.coz) |coz| {
        buffer[len] = .{ .name = "coz", .module = coz };
        len += 1;
    }
    return buffer[0..len];
}

pub fn add(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) Product {
    const tldr = createModule(b, options, dependencies);
    const tldr_elf = createElfModule(b, options, dependencies.elf);
    build_api.registerModule(b, "tldr", tldr);
    build_api.registerModule(b, "tldr_elf", tldr_elf);
    var list: [9]std.Build.Module.Import = undefined;
    const tests = b.createModule(options.createOptions(
        b,
        "src/test.zig",
        imports(dependencies, &list),
    ));
    return .{ .tldr = tldr, .tldr_elf = tldr_elf, .tests = tests };
}

pub fn createElfModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    elf: *std.Build.Module,
) *std.Build.Module {
    return b.createModule(options.createOptions(
        b,
        "src/formats/elf/public.zig",
        &.{.{ .name = "elf", .module = elf }},
    ));
}

pub fn createModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) *std.Build.Module {
    var list: [9]std.Build.Module.Import = undefined;
    return b.createModule(options.createOptions(
        b,
        "src/root.zig",
        imports(dependencies, &list),
    ));
}

pub fn createWasmCheck(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) *std.Build.Module {
    var list: [9]std.Build.Module.Import = undefined;
    return b.createModule(options.createOptions(
        b,
        "src/wasm_check.zig",
        imports(dependencies, &list),
    ));
}
