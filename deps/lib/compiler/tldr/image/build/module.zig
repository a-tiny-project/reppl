const std = @import("std");
const build_api = @import("build_api");

pub const Dependencies = struct {
    alloc_phase: *std.Build.Module,
    cursor: *std.Build.Module,
    elf: *std.Build.Module,
    isa: *std.Build.Module,
    macho: *std.Build.Module,
    pe: *std.Build.Module,
    sys: ?*std.Build.Module = null,
};

fn imports(deps: Dependencies) [6]std.Build.Module.Import {
    return .{
        .{ .name = "alloc_phase", .module = deps.alloc_phase },
        .{ .name = "cursor", .module = deps.cursor },
        .{ .name = "elf", .module = deps.elf },
        .{ .name = "isa", .module = deps.isa },
        .{ .name = "macho", .module = deps.macho },
        .{ .name = "pe", .module = deps.pe },
    };
}

fn attachOptional(mod: *std.Build.Module, deps: Dependencies) *std.Build.Module {
    if (deps.sys) |sys| mod.addImport("sys", sys);
    return mod;
}

pub fn registered(b: *std.Build, policy: build_api.ModuleOptions, deps: Dependencies) *std.Build.Module {
    const list = imports(deps);
    return attachOptional(b.addModule("tldr_image", policy.createOptions(b, "src/root.zig", &list)), deps);
}

pub fn testing(b: *std.Build, policy: build_api.ModuleOptions, deps: Dependencies) *std.Build.Module {
    const list = imports(deps);
    return attachOptional(b.createModule(policy.createOptions(b, "src/test.zig", &list)), deps);
}

pub fn wasmCheck(b: *std.Build, policy: build_api.ModuleOptions, deps: Dependencies) *std.Build.Module {
    const list = imports(deps);
    return attachOptional(b.createModule(policy.createOptions(b, "src/wasm_check.zig", &list)), deps);
}
