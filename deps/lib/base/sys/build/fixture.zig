const std = @import("std");
const build_api = @import("build_api");
const platform = @import("platform.zig");

pub fn linuxCompiler(b: *std.Build, arch: std.Target.Cpu.Arch) std.Build.LazyPath {
    const cross = b.fmt("{s}-linux-gnu-gcc", .{@tagName(arch)});
    const nix = b.fmt("{s}-unknown-linux-gnu-gcc", .{@tagName(arch)});
    const cc = b.fmt("{s}-linux-gnu-cc", .{@tagName(arch)});
    const host = b.graph.host.result;
    if (host.os.tag == .linux and host.cpu.arch == arch)
        return b.findProgramLazy(.{ .names = &.{ cross, nix, "cc" } });
    return b.findProgramLazy(.{ .names = &.{ cross, nix, cc } });
}

pub fn dynamicProbe(
    b: *std.Build,
    options: build_api.ModuleOptions,
    sys: *std.Build.Module,
) *std.Build.Step.Run {
    const module = b.createModule(options.createOptions(
        b,
        "src/probe/dynamic/driver.zig",
        &.{.{ .name = "sys", .module = sys }},
    ));
    platform.linkLibc(module);
    const run = b.addRunArtifact(b.addExecutable(.{
        .name = "sys_dynamic_probe_driver",
        .root_module = module,
    }));
    const target = options.target.result;
    const fast = build_api.ModuleOptions{ .target = options.target, .optimize = .fast };
    const elf = Elf{
        .b = b,
        .cc = linuxCompiler(b, target.cpu.arch),
        .lld = b.findProgramLazy(.{ .names = &.{ "ld.lld", "lld" } }),
        .directory = b.addWriteFiles(),
    };
    const linux = target.os.tag == .linux;
    const x86 = linux and target.cpu.arch == .x86_64;

    run.addArtifactArg(zigLibrary(b, fast, "probe", "probe.zig", null));
    run.addArtifactArg(zigLibrary(b, fast, "relocation_probe", "relocation.zig", null));
    if (x86) run.addFileArg(elf.shared("weak_probe", "weak.c", .{}).path);
    const needed = zigLibrary(b, fast, "needed_dependency", "needed/dependency.zig", null);
    run.addArtifactArg(zigLibrary(b, fast, "needed_probe", "needed/probe.zig", needed));

    if (!linux) {
        const constructor = b.createModule(fast.createOptions(b, null, &.{}));
        constructor.addCSourceFile(.{
            .file = b.path("src/probe/dynamic/constructor/probe.c"),
            .flags = &.{ "-O2", "-fvisibility=hidden" },
        });
        run.addArtifactArg(b.addLibrary(.{
            .name = "sys_dynamic_constructor_probe",
            .root_module = constructor,
            .linkage = .dynamic,
        }));
        return run;
    }

    const leaf = elf.shared("transitive_leaf", "transitive/leaf.c", .{});
    const middle = elf.shared("transitive_middle", "transitive/middle.c", .{ .needed = &.{leaf.link} });
    run.addFileArg(elf.shared("transitive_probe", "transitive/probe.c", .{
        .needed = &.{middle.link},
        .flags = &.{"--allow-shlib-undefined"},
    }).path);

    const shared = elf.shared("shared_dependency", "shared/dependency.c", .{});
    run.addFileArg(elf.shared("shared_first", "shared/first.c", .{ .needed = &.{shared.link} }).path);
    run.addFileArg(elf.shared("shared_second", "shared/second.c", .{ .needed = &.{shared.link} }).path);
    const constructor = elf.shared("needed_constructor_dependency", "constructor/needed/dependency.c", .{});
    run.addFileArg(elf.shared("needed_constructor_probe", "constructor/needed/probe.c", .{ .needed = &.{constructor.link} }).path);
    run.addFileArg(elf.shared("constructor_probe", "constructor/probe.c", .{ .hidden = true }).path);
    run.addFileArg(elf.shared("relro_probe", "relro/probe.c", .{ .hidden = true }).path);
    run.addFileArg(elf.shared("version_probe", "version/probe.c", .{ .version = "version/probe.map" }).path);
    const version = elf.shared("needed_version_dependency", "version/needed/dependency.c", .{
        .version = "version/needed/dependency.map",
    });
    run.addFileArg(elf.shared("needed_version_probe", "version/needed/probe.c", .{ .needed = &.{version.link} }).path);
    run.addFileArg(elf.versionIdentity());

    run.addFileArg(elf.shared("tls_probe", "tls/probe.c", .{}).path);
    if (x86) run.addFileArg(elf.shared("tls_zero_module_probe", "tls/zero.s", .{}).path);
    const tls = elf.shared("needed_tls_dependency", "tls/needed/dependency.c", .{});
    run.addFileArg(elf.shared("needed_tls_probe", "tls/needed/probe.c", .{ .needed = &.{tls.link} }).path);
    run.addFileArg(elf.shared("gnu_hash_probe", "gnu/hash.c", .{ .flags = &.{"--hash-style=gnu"} }).path);
    if (x86) {
        const relr: []const []const u8 = &.{"--pack-dyn-relocs=relr"};
        run.addFileArg(elf.shared("relr_probe", "relr/probe.c", .{ .flags = relr }).path);
        run.addFileArg(elf.shared("irelative_probe", "irelative/probe.s", .{}).path);
        const ifunc = elf.shared("ifunc_dependency", "ifunc/dependency.c", .{});
        run.addFileArg(elf.shared("ifunc_probe", "ifunc/probe.c", .{ .needed = &.{ifunc.link} }).path);
        run.addFileArg(ifunc.path);
        run.addFileArg(elf.shared("relr_ifunc_probe", "relr/ifunc.s", .{ .flags = relr }).path);
        run.addFileArg(elf.shared("static_tls_probe", "tls/static.c", .{}).path);
    }
    return run;
}

fn zigLibrary(
    b: *std.Build,
    options: build_api.ModuleOptions,
    comptime name: []const u8,
    comptime file: []const u8,
    dependency: ?*std.Build.Step.Compile,
) *std.Build.Step.Compile {
    const module = b.createModule(options.createOptions(b, "src/probe/dynamic/" ++ file, &.{}));
    if (dependency) |library| {
        module.linkLibrary(library);
        module.addRPath(library.getEmittedBinDirectory());
        module.addRPathSpecial("$ORIGIN");
    }
    return b.addLibrary(.{
        .name = "sys_dynamic_" ++ name,
        .root_module = module,
        .linkage = .dynamic,
    });
}

const Elf = struct {
    b: *std.Build,
    cc: std.Build.LazyPath,
    lld: std.Build.LazyPath,
    directory: *std.Build.Step.WriteFile,

    const Library = struct {
        link: std.Build.LazyPath,
        path: std.Build.LazyPath,
    };

    const Options = struct {
        flags: []const []const u8 = &.{},
        needed: []const std.Build.LazyPath = &.{},
        version: ?[]const u8 = null,
        hidden: bool = false,
    };

    fn shared(self: Elf, name: []const u8, source: []const u8, options: Options) Library {
        const file = self.b.fmt("libsys_dynamic_{s}.so", .{name});
        const link = self.buildLibrary(file, source, options);
        return .{ .link = link, .path = self.directory.addCopyFile(link, file) };
    }

    fn buildLibrary(self: Elf, file: []const u8, source: []const u8, options: Options) std.Build.LazyPath {
        const b = self.b;
        const compile = std.Build.Step.Run.create(b, b.fmt("compile {s}", .{source}));
        compile.addFileArg(self.cc);
        compile.addArgs(&.{ "-c", "-fPIC", "-O2", "-g0", "-fno-stack-protector" });
        if (options.hidden) compile.addArg("-fvisibility=hidden");
        compile.addFileArg(b.path(b.fmt("src/probe/dynamic/{s}", .{source})));
        compile.addArg("-o");
        const object = compile.addOutputFileArg(b.fmt("{s}.o", .{std.fs.path.stem(source)}));

        const link = std.Build.Step.Run.create(b, b.fmt("link {s}", .{file}));
        link.addFileArg(self.lld);
        link.addArgs(&.{ "-flavor", "gnu", "-shared", "-soname", file });
        link.addArgs(options.flags);
        if (options.version) |script| {
            link.addPrefixedFileArg("--version-script=", b.path(b.fmt("src/probe/dynamic/{s}", .{script})));
        }
        link.addFileArg(object);
        if (options.needed.len != 0) link.addArgs(&.{ "-rpath", "$ORIGIN" });
        for (options.needed) |dependency| link.addFileArg(dependency);
        link.addArg("-o");
        return link.addOutputFileArg(file);
    }

    fn versionIdentity(self: Elf) std.Build.LazyPath {
        const version: Options = .{ .version = "version/identity/identity.map" };
        const stub = self.buildLibrary("libsys_dynamic_needed_version_identity_wrong.so", "version/identity/wrong/stub.c", .{});
        _ = self.shared("needed_version_identity_wrong", "version/identity/wrong/final.c", version);
        const right = self.shared("needed_version_identity_right", "version/identity/right.c", version);
        return self.shared("needed_version_identity_probe", "version/identity/probe.c", .{
            .flags = &.{"--no-as-needed"},
            .needed = &.{ stub, right.link },
        }).path;
    }
};
