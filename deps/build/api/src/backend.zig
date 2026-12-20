const std = @import("std");
const builtin = @import("builtin");
const target = @import("target.zig");

pub const Product = enum {
    native,
    llvm,
};

pub const ValidationError = error{
    LlvmBackendUnavailable,
};

pub const option = "product-backend";

pub fn compilerSupportsLlvm(
    compiler_backend: @TypeOf(builtin.zig_backend),
    zig_exe: []const u8,
) bool {
    if (compiler_backend == .other) return false;
    if (isZagExecutable(zig_exe)) return false;
    return true;
}

pub fn activeCompilerHasLlvm(b: *const std.Build) bool {
    return compilerSupportsLlvm(builtin.zig_backend, b.graph.zig_exe);
}

pub fn validateConfigured(
    requested: ?Product,
    compiler_backend: @TypeOf(builtin.zig_backend),
    zig_exe: []const u8,
) ValidationError!?Product {
    if (requested == .llvm and !compilerSupportsLlvm(compiler_backend, zig_exe)) {
        return error.LlvmBackendUnavailable;
    }
    return requested;
}

fn isZagExecutable(zig_exe: []const u8) bool {
    const base = std.fs.path.basename(zig_exe);
    if (std.mem.eql(u8, base, "zag")) return true;
    return std.mem.indexOf(u8, zig_exe, "-zag-") != null;
}

pub const RawCompileOptions = struct {
    owner: ?Product = null,
    target: ?std.Build.ResolvedTarget = null,
    optimize: ?std.builtin.OptimizeMode = null,
    plugin_witness: bool = false,
};

pub const RawCompileSelection = struct {
    use_llvm: ?bool = null,
    target_triple: ?[]const u8 = null,

    pub fn flag(self: RawCompileSelection) ?[]const u8 {
        if (self.use_llvm) |llvm| {
            return if (llvm) "-fllvm" else "-fno-llvm";
        }
        return null;
    }

    pub fn applyRun(self: RawCompileSelection, run: *std.Build.Step.Run) void {
        if (self.flag()) |backend_flag| {
            run.addArg(backend_flag);
        }
        if (self.target_triple) |triple| {
            std.debug.assert(triple.len > 0);
            run.addArgs(&.{ "-target", triple });
        }
    }
};

pub fn configured(b: *std.Build) ?Product {
    const requested = readOption(b);
    return validateConfigured(requested, builtin.zig_backend, b.graph.zig_exe) catch {
        std.debug.panic(
            "-D{s}=llvm requires a Zig compiler with an LLVM backend, " ++
                "but active compiler '{s}' ({s}) has no LLVM backend; " ++
                "omit -D{s}=llvm or invoke an external LLVM Zig compiler",
            .{ option, b.graph.zig_exe, @tagName(builtin.zig_backend), option },
        );
    };
}

fn readOption(b: *std.Build) ?Product {
    if (b.available_options_map.contains(option)) {
        const input = b.user_input_options.get(option) orelse return null;
        return switch (input) {
            .scalar => |value| std.meta.stringToEnum(Product, value),
            else => null,
        };
    }
    return b.option(
        Product,
        option,
        "Compiler backend for package product and test artifacts without an " ++
            "owner override (default: native for supported host Debug artifacts)",
    );
}

pub fn apply(
    b: *std.Build,
    requested: ?Product,
    compile: *std.Build.Step.Compile,
) void {
    const owner_backend: ?bool = if (compile.use_llvm) |explicit|
        explicit
    else if (compile.generated_llvm_ir != .none or
        compile.generated_llvm_bc != .none)
        true
    else
        null;
    compile.use_llvm = selectedUseLlvm(
        owner_backend,
        requested,
        ordinaryHostDebug(b, compile),
    );
}

pub fn settleLinker(compile: *std.Build.Step.Compile) void {
    const settled = settledLinkage(compile.use_llvm, compile.use_lld, links(compile));
    compile.use_llvm = settled.use_llvm;
    compile.use_lld = settled.use_lld;
    if (compile.use_lld == true) std.debug.assert(compile.use_llvm == true);
}

pub fn selectRaw(
    b: *std.Build,
    options: RawCompileOptions,
) RawCompileSelection {
    const requested = configured(b);
    const host_native = ordinaryHostTarget(b, options.target);
    const use_llvm = evaluateRaw(
        options.owner,
        requested,
        host_native,
        options.optimize,
        options.plugin_witness,
    );
    const target_triple: ?[]const u8 = if (options.target) |resolved|
        if (target.eql(resolved, b.graph.host))
            null
        else
            nonHostTargetTriple(b, resolved)
    else
        null;
    return .{
        .use_llvm = use_llvm,
        .target_triple = target_triple,
    };
}

pub fn evaluateRaw(
    owner: ?Product,
    requested: ?Product,
    host_native: bool,
    optimize: ?std.builtin.OptimizeMode,
    plugin_witness: bool,
) ?bool {
    if (owner) |explicit| {
        return explicit == .llvm;
    }
    if (requested == .llvm) return true;
    if (requested == .native) {
        return if (host_native) false else null;
    }
    if (plugin_witness) {
        return if (host_native) false else null;
    }
    if (optimize) |opt| {
        if (opt == .debug and host_native) return false;
    }
    return null;
}

pub fn ordinaryHostTarget(
    b: *std.Build,
    resolved_target: ?std.Build.ResolvedTarget,
) bool {
    const resolved = resolved_target orelse b.graph.host;
    if (!target.eql(resolved, b.graph.host)) return false;
    return supportedNativeTarget(resolved.result);
}

fn nonHostTargetTriple(
    b: *std.Build,
    resolved_target: std.Build.ResolvedTarget,
) []const u8 {
    if (!resolved_target.query.isNative()) {
        if (resolved_target.query.zigTriple(b.graph.arena)) |triple| {
            if (triple.len > 0) return triple;
        } else |_| {}
    }
    const full_query = target.query(resolved_target);
    return full_query.zigTriple(b.graph.arena) catch @panic("OOM");
}

fn ordinaryHostDebug(
    b: *std.Build,
    compile: *std.Build.Step.Compile,
) bool {
    const root = compile.root_module;
    const optimize = root.optimize orelse return false;
    if (optimize != .debug) return false;
    const resolved = root.resolved_target orelse return false;
    if (!ordinaryHostTarget(b, resolved)) return false;
    if (moduleUsesThreadSanitizer(root)) return false;
    if (compile.kind == .lib and
        compile.linkage == .dynamic and
        resolved.result.os.tag.isDarwin())
    {
        return false;
    }
    if (compile.generated_llvm_ir != .none or
        compile.generated_llvm_bc != .none)
    {
        return false;
    }
    if (compile.lto != null and compile.lto != .none) return false;
    return true;
}

pub fn hostTool(b: *std.Build) ?bool {
    return if (supportedNativeTarget(b.graph.host.result)) false else null;
}

fn supportedNativeTarget(value: std.Target) bool {
    if (value.cpu.arch != .x86_64) return false;
    if (value.ptrBitWidth() != 64) return false;
    if (value.os.tag == .illumos or value.os.tag.isBSD()) return false;
    return value.ofmt == .elf;
}

fn moduleUsesThreadSanitizer(root: *std.Build.Module) bool {
    for (root.getGraph().modules) |module| {
        if (module.sanitize_thread == true) return true;
    }
    return false;
}

fn selectedUseLlvm(
    owner: ?bool,
    requested: ?Product,
    ordinary_host_debug: bool,
) ?bool {
    if (owner) |use_llvm| return use_llvm;
    if (requested == .llvm) return true;
    if (ordinary_host_debug) return false;
    return null;
}

const Linkage = struct {
    use_llvm: ?bool,
    use_lld: ?bool,
};

fn settledLinkage(use_llvm: ?bool, use_lld: ?bool, linking: bool) Linkage {
    if (use_lld != true) return .{ .use_llvm = use_llvm, .use_lld = use_lld };
    if (linking or use_llvm == true) return .{ .use_llvm = true, .use_lld = true };
    return .{ .use_llvm = use_llvm, .use_lld = null };
}

fn links(compile: *const std.Build.Step.Compile) bool {
    return compile.generated_bin != .none or compile.generated_implib != .none;
}

fn expectSettled(selected: ?bool, use_lld: ?bool, linking: bool) !void {
    const settled = settledLinkage(selected, use_lld, linking);
    try std.testing.expect(settled.use_lld != true or settled.use_llvm == true);
    if (use_lld != true) {
        const unchanged: Linkage = .{ .use_llvm = selected, .use_lld = use_lld };
        try std.testing.expectEqual(unchanged, settled);
    } else if (linking) {
        const linked: Linkage = .{ .use_llvm = true, .use_lld = true };
        try std.testing.expectEqual(linked, settled);
    } else {
        const kept: ?bool = if (selected == true) true else null;
        try std.testing.expectEqual(selected, settled.use_llvm);
        try std.testing.expectEqual(kept, settled.use_lld);
    }
}
