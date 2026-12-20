const std = @import("std");
const manifest = @import("../root.zig");
const binding = @import("root.zig");
const build = @import("../../root.zig");
const own = build.own;

const prefix = "tiny.compiled-binding/v1/";

pub const Export = struct {
    step: *std.Build.Step.Run,
    directory: std.Build.LazyPath,
};

pub fn add(b: *std.Build, compile: *std.Build.Step.Compile) Export {
    std.debug.assert(b.graph == compile.step.owner.graph);
    if (find(compile)) |existing| return existing;
    const owner = compile.step.owner;
    if (owner.named_lazy_paths.count() > binding.model.maximum_registry_paths) {
        @panic("CompilerBindingRegistryTooLarge");
    }
    var count: usize = 0;
    for (owner.named_lazy_paths.keys()) |name| {
        if (std.mem.startsWith(u8, name, prefix)) count += 1;
    }
    if (count == binding.model.maximum_bindings) @panic("CompilerBindingCountExceeded");
    const options = build.ModuleOptions.host(b, .fast, "");
    const executable = b.addExecutable(.{
        .name = "tiny-compiled-binding",
        .root_module = b.createModule(options.createOptionsWithRoot(source(b, false), &.{})),
        .use_llvm = build.hostToolBackend(b),
    });
    const run = b.addRunArtifact(executable);
    const directory = run.addOutputDirectoryArg2("compiled-binding", .{ .make_absolute = true });
    run.addFileArg2(compile.getEmittedBin(), .{ .make_absolute = true });
    owner.addNamedLazyPath(key(compile), directory);
    return .{ .step = run, .directory = directory };
}

pub fn source(b: *std.Build, tests: bool) std.Build.LazyPath {
    const files = b.addWriteFiles();
    _ = own.mirror(b, files, "src/manifest/binding/emit.zig");
    inline for (invocation_sources) |name| {
        _ = own.mirror(b, files, "src/invocation/" ++ name);
    }
    _ = own.mirror(b, files, "src/manifest/binding/model.zig");
    _ = files.add("manifest/binding/root.zig", "pub const model = @import(\"model.zig\");\n");
    _ = files.add("manifest/root.zig", "pub const model = @import(\"model.zig\");\n");
    _ = own.mirror(b, files, "src/manifest/model.zig");
    if (tests) {
        _ = own.mirror(b, files, "src/manifest/binding/test.zig");
        return files.add("test.zig", "test { _ = @import(\"manifest/binding/test.zig\"); }\n");
    }
    return files.add("main.zig", "pub const main = @import(\"manifest/binding/emit.zig\").main;\n");
}

const invocation_sources = [_][]const u8{
    "root.zig",       "record.zig",        "arguments.zig", "environment.zig",
    "membership.zig", "configuration.zig",
};

pub fn find(compile: *std.Build.Step.Compile) ?Export {
    if (compile.generated_bin == .none) return null;
    const owner = compile.step.owner;
    const directory = owner.named_lazy_paths.get(key(compile)) orelse return null;
    const step = owner.graph.generated_files.items[@backingInt(directory.generated.index)];
    return .{ .step = step.cast(std.Build.Step.Run).?, .directory = directory };
}

fn key(compile: *std.Build.Step.Compile) []const u8 {
    const binary = compile.getEmittedBin();
    return compile.step.owner.fmt(prefix ++ "{d}", .{@backingInt(binary.generated.index)});
}

pub fn qualify(compile: *std.Build.Step.Compile, inputs: manifest.attachment.Inputs) void {
    const selected = find(compile) orelse return;
    header(selected.step, compile, "qualified");
    const owner = selected.step.step.owner;
    const check = owner.addRunArtifact(selected.step.producer.?);
    check.setName(owner.fmt("verify compiler invocation for {s}", .{compile.name}));
    check.addArg(binding.model.verify_invocation_command);
    check.addFileArg2(inputs.invocation, .{ .make_absolute = true });
    check.has_side_effects = true;
    selected.step.step.dependOn(&check.step);
    selected.step.addFileArg2(inputs.manifest.bytes, .{ .make_absolute = true });
    selected.step.addFileArg2(inputs.invocation, .{ .make_absolute = true });
    selected.step.addFileArg2(inputs.compilation, .{ .make_absolute = true });
}

pub fn refuse(compile: *std.Build.Step.Compile, reason: []const u8) void {
    const selected = find(compile) orelse return;
    header(selected.step, compile, reason);
}

pub fn refuseAll(b: *std.Build, reason: []const u8) void {
    for (b.graph.generated_files.items) |step| {
        const compile = step.cast(std.Build.Step.Compile) orelse continue;
        const selected = find(compile) orelse continue;
        if (selected.step.argv.items.len != 3) continue;
        header(selected.step, compile, reason);
    }
}

fn header(run: *std.Build.Step.Run, compile: *std.Build.Step.Compile, state: []const u8) void {
    std.debug.assert(run.argv.items.len == 3);
    run.addArgs(&.{ compile.name, @tagName(compile.kind), state });
}
