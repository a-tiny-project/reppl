const std = @import("std");
const builtin = @import("builtin");
const build_options = @import("build_options");
const disk_cache = @import("../disk_cache.zig");
const pipe_run = @import("../pipe_run.zig");
const discover = @import("../ptx_compile/discover.zig");

pub const max_flags: usize = 64;
pub const max_identity_bytes: usize = 256;

pub const BackendPreference = enum {
    auto,
    nvptxcompiler,
    ptxas,
    custom,
};

pub const ResolvedBackend = enum {
    nvptxcompiler,
    ptxas,
    custom,
};

pub const CompileCall = struct {
    ptx: []const u8,
    sm_version: u32,
    compile_flags: []const []const u8 = &.{},
};

pub const CompilerError = error{
    CompilerUnavailable,
    InvalidInput,
    CompilationFailed,
    UnsupportedPtxVersion,
    BufferTooSmall,
    ProcessFailed,
};

pub const CustomCompiler = struct {
    ctx: ?*anyopaque = null,
    identity: []const u8,
    compile_fn: *const fn (
        ctx: ?*anyopaque,
        call: CompileCall,
        out_cubin: []u8,
        error_log: ?[]u8,
        error_log_len: *usize,
    ) CompilerError![]const u8,
};

pub const ResolveConfig = struct {
    preference: BackendPreference = .auto,
    ptxjit_path_override: ?[]const u8 = null,
    ptxas_path_override: ?[]const u8 = null,
    helper_path_override: ?[]const u8 = null,
    compiler_identity_override: ?[]const u8 = null,
    custom: ?CustomCompiler = null,
};

pub const ActiveCompiler = struct {
    backend: ResolvedBackend,
    identity_buf: [max_identity_bytes]u8 = undefined,
    identity_len: usize = 0,
    tool_path_buf: [disk_cache.max_path_bytes]u8 = undefined,
    tool_path_len: usize = 0,
    ptxjit_override_buf: [disk_cache.max_path_bytes]u8 = undefined,
    ptxjit_override_len: usize = 0,
    custom: ?CustomCompiler = null,

    pub fn identity(self: *const ActiveCompiler) []const u8 {
        return self.identity_buf[0..self.identity_len];
    }

    pub fn toolPath(self: *const ActiveCompiler) []const u8 {
        return self.tool_path_buf[0..self.tool_path_len];
    }

    pub fn resolve(config: ResolveConfig) error{ CompilerUnavailable, InvalidInput }!ActiveCompiler {
        const effective_pref = resolvePreference(config.preference);

        if (effective_pref == .custom) {
            const custom = config.custom orelse return error.CompilerUnavailable;
            const id_src = config.compiler_identity_override orelse custom.identity;
            if (id_src.len == 0 or id_src.len > max_identity_bytes) return error.InvalidInput;
            var active = ActiveCompiler{
                .backend = .custom,
                .custom = custom,
            };
            @memcpy(active.identity_buf[0..id_src.len], id_src);
            active.identity_len = id_src.len;
            return active;
        }

        if (comptime builtin.os.tag != .linux) {
            if (config.compiler_identity_override) |id_src| {
                if (id_src.len == 0 or id_src.len > max_identity_bytes) return error.InvalidInput;
                var active = ActiveCompiler{
                    .backend = if (effective_pref == .ptxas) .ptxas else .nvptxcompiler,
                };
                @memcpy(active.identity_buf[0..id_src.len], id_src);
                active.identity_len = id_src.len;
                return active;
            }
            return error.CompilerUnavailable;
        }

        if (effective_pref == .nvptxcompiler or effective_pref == .auto) {
            if (tryResolveNvPtxCompiler(config)) |active| {
                return active;
            }
            if (effective_pref == .nvptxcompiler) {
                return error.CompilerUnavailable;
            }
        }

        if (effective_pref == .ptxas or effective_pref == .auto) {
            if (tryResolvePtxas(config)) |active| {
                return active;
            }
        }

        return error.CompilerUnavailable;
    }

    pub fn compileIntoWithIo(
        self: *const ActiveCompiler,
        ctx: ?disk_cache.IoContext,
        call: CompileCall,
        scratch_dir: ?[]const u8,
        out_cubin: []u8,
        error_log: ?[]u8,
        error_log_len: *usize,
    ) CompilerError![]const u8 {
        error_log_len.* = 0;
        if (call.ptx.len == 0 or call.sm_version < 50 or call.sm_version > 999) {
            return error.InvalidInput;
        }
        if (call.compile_flags.len > max_flags) return error.InvalidInput;
        for (call.compile_flags) |flag| {
            if (flag.len == 0 or std.mem.indexOfScalar(u8, flag, 0) != null) return error.InvalidInput;
        }

        return switch (self.backend) {
            .custom => blk: {
                const custom = self.custom orelse return error.CompilerUnavailable;
                break :blk custom.compile_fn(custom.ctx, call, out_cubin, error_log, error_log_len);
            },
            .nvptxcompiler => self.compileWithHelper(call, out_cubin, error_log, error_log_len),
            .ptxas => if (ctx) |io_ctx|
                self.compileWithPtxasWithIo(io_ctx, call, scratch_dir, out_cubin, error_log, error_log_len)
            else
                self.compileWithPtxas(call, scratch_dir, out_cubin, error_log, error_log_len),
        };
    }

    pub fn compileInto(
        self: *const ActiveCompiler,
        call: CompileCall,
        scratch_dir: ?[]const u8,
        out_cubin: []u8,
        error_log: ?[]u8,
        error_log_len: *usize,
    ) CompilerError![]const u8 {
        return self.compileIntoWithIo(null, call, scratch_dir, out_cubin, error_log, error_log_len);
    }

    fn compileWithHelper(
        self: *const ActiveCompiler,
        call: CompileCall,
        out_cubin: []u8,
        error_log: ?[]u8,
        error_log_len: *usize,
    ) CompilerError![]const u8 {
        if (self.tool_path_len == 0) return error.CompilerUnavailable;
        var sm_buf: [16]u8 = undefined;
        const sm_str = std.fmt.bufPrint(&sm_buf, "{d}", .{call.sm_version}) catch return error.InvalidInput;

        var argv_buf: [max_flags * 2 + 8][]const u8 = undefined;
        var argc: usize = 0;
        argv_buf[argc] = self.toolPath();
        argc += 1;
        argv_buf[argc] = "--backend";
        argc += 1;
        argv_buf[argc] = "nvptxcompiler";
        argc += 1;
        argv_buf[argc] = "--sm";
        argc += 1;
        argv_buf[argc] = sm_str;
        argc += 1;
        if (self.ptxjit_override_len != 0) {
            argv_buf[argc] = "--ptxjit-path";
            argc += 1;
            argv_buf[argc] = self.ptxjit_override_buf[0..self.ptxjit_override_len];
            argc += 1;
        }
        for (call.compile_flags) |flag| {
            argv_buf[argc] = "--flag";
            argc += 1;
            argv_buf[argc] = flag;
            argc += 1;
        }

        const run = try pipe_run.runPipeProcess(argv_buf[0..argc], call.ptx, out_cubin, error_log, error_log_len);
        return switch (run.exit_code) {
            0 => out_cubin[0..run.stdout_len],
            2 => error.CompilerUnavailable,
            4 => error.UnsupportedPtxVersion,
            3 => error.CompilationFailed,
            1 => error.InvalidInput,
            else => error.ProcessFailed,
        };
    }

    fn compileWithPtxas(
        self: *const ActiveCompiler,
        call: CompileCall,
        scratch_dir: ?[]const u8,
        out_cubin: []u8,
        error_log: ?[]u8,
        error_log_len: *usize,
    ) CompilerError![]const u8 {
        const ctx = disk_cache.defaultIoContext() orelse return error.CompilerUnavailable;
        return self.compileWithPtxasWithIo(ctx, call, scratch_dir, out_cubin, error_log, error_log_len);
    }

    pub fn compileWithPtxasWithIo(
        self: *const ActiveCompiler,
        ctx: disk_cache.IoContext,
        call: CompileCall,
        scratch_dir: ?[]const u8,
        out_cubin: []u8,
        error_log: ?[]u8,
        error_log_len: *usize,
    ) CompilerError![]const u8 {
        if (self.tool_path_len == 0) return error.CompilerUnavailable;

        const io = ctx.io;
        const base_dir = ctx.dir orelse std.Io.Dir.cwd();
        var tmp_dir_buf: [disk_cache.max_path_bytes]u8 = undefined;
        const tmp_dir: []const u8 = blk: {
            if (scratch_dir) |dir| {
                if (dir.len != 0 and dir.len < tmp_dir_buf.len) {
                    base_dir.createDirPath(io, dir) catch {};
                    @memcpy(tmp_dir_buf[0..dir.len], dir);
                    break :blk tmp_dir_buf[0..dir.len];
                }
            }
            const tmp_env = if (ctx.environ) |env|
                disk_cache.getenvFromEnviron(env, "TMPDIR")
            else
                disk_cache.getenvPosix("TMPDIR");
            if (tmp_env) |dir| {
                if (dir.len != 0 and dir.len < tmp_dir_buf.len) {
                    @memcpy(tmp_dir_buf[0..dir.len], dir);
                    break :blk tmp_dir_buf[0..dir.len];
                }
            }
            break :blk "/tmp";
        };

        var rand_bytes: [8]u8 = @splat(0);
        io.random(&rand_bytes);
        const rand_val = std.mem.readInt(u64, &rand_bytes, .little);
        var out_path_buf: [disk_cache.max_path_bytes]u8 = undefined;
        const out_path = std.fmt.bufPrint(
            &out_path_buf,
            "{s}/.tiny-ptxas-{x}.cubin",
            .{ std.mem.trimEnd(u8, tmp_dir, "/"), rand_val },
        ) catch return error.ProcessFailed;
        defer base_dir.deleteFile(io, out_path) catch {};

        var arch_buf: [32]u8 = undefined;
        const arch_flag = std.fmt.bufPrint(&arch_buf, "--gpu-name=sm_{d}", .{call.sm_version}) catch return error.InvalidInput;

        var argv_buf: [max_flags + 6][]const u8 = undefined;
        var argc: usize = 0;
        argv_buf[argc] = self.toolPath();
        argc += 1;
        argv_buf[argc] = arch_flag;
        argc += 1;
        for (call.compile_flags) |flag| {
            argv_buf[argc] = flag;
            argc += 1;
        }
        argv_buf[argc] = "-o";
        argc += 1;
        argv_buf[argc] = out_path;
        argc += 1;
        argv_buf[argc] = "-";
        argc += 1;

        const run = try pipe_run.runPipeProcess(argv_buf[0..argc], call.ptx, null, error_log, error_log_len);
        if (run.exit_code != 0) {
            if (error_log) |log_buf| {
                const msg = log_buf[0..error_log_len.*];
                if (std.mem.indexOf(u8, msg, "Unsupported .version") != null) {
                    return error.UnsupportedPtxVersion;
                }
            }
            return error.CompilationFailed;
        }

        const file = base_dir.openFile(io, out_path, .{
            .mode = .read_only,
            .allow_directory = false,
        }) catch return error.ProcessFailed;
        defer file.close(io);
        const stat = file.stat(io) catch return error.ProcessFailed;
        if (stat.kind != .file or stat.size == 0) return error.CompilationFailed;
        if (stat.size > out_cubin.len) return error.BufferTooSmall;
        const target_len: usize = @intCast(stat.size);
        const got = file.readPositionalAll(io, out_cubin[0..target_len], 0) catch return error.ProcessFailed;
        if (got != target_len) return error.ProcessFailed;
        return out_cubin[0..got];
    }
};

fn resolvePreference(preference: BackendPreference) BackendPreference {
    if (preference != .auto) return preference;
    const raw = disk_cache.getenvPosix(discover.env_backend) orelse return .auto;
    if (std.mem.eql(u8, raw, "nvptxcompiler")) return .nvptxcompiler;
    if (std.mem.eql(u8, raw, "ptxas")) return .ptxas;
    return .auto;
}

fn compiledHelperPath() []const u8 {
    return if (@hasDecl(build_options, "ptx_compile_path"))
        build_options.ptx_compile_path
    else
        "";
}

fn tryResolveNvPtxCompiler(config: ResolveConfig) ?ActiveCompiler {
    var helper_buf: [disk_cache.max_path_bytes]u8 = undefined;
    const helper_path: []const u8 = blk: {
        if (config.helper_path_override) |override| {
            if (override.len != 0) {
                if (!discover.isExecutableFile(override) or override.len >= helper_buf.len) return null;
                @memcpy(helper_buf[0..override.len], override);
                break :blk helper_buf[0..override.len];
            }
        }
        break :blk discover.resolveHelperPath(compiledHelperPath(), &helper_buf) orelse return null;
    };

    var lib_buf: [disk_cache.max_path_bytes]u8 = undefined;
    const maybe_lib = discover.resolvePtxJitCompilerPath(config.ptxjit_path_override, &lib_buf);

    var active = ActiveCompiler{
        .backend = .nvptxcompiler,
    };
    @memcpy(active.tool_path_buf[0..helper_path.len], helper_path);
    active.tool_path_len = helper_path.len;

    if (config.ptxjit_path_override) |override| {
        if (override.len != 0) {
            if (override.len >= active.ptxjit_override_buf.len) return null;
            @memcpy(active.ptxjit_override_buf[0..override.len], override);
            active.ptxjit_override_len = override.len;
        }
    }

    if (config.compiler_identity_override) |id_src| {
        if (id_src.len == 0 or id_src.len > max_identity_bytes) return null;
        if (maybe_lib == null and discover.hasExplicitPtxJitOverride(config.ptxjit_path_override)) return null;
        @memcpy(active.identity_buf[0..id_src.len], id_src);
        active.identity_len = id_src.len;
        return active;
    }

    if (maybe_lib) |resolved| {
        const fp = discover.fingerprintBinaryIdentity("nvptxcompiler", resolved.path, &active.identity_buf) orelse return null;
        active.identity_len = fp.len;
        return active;
    }

    if (discover.hasExplicitPtxJitOverride(config.ptxjit_path_override)) return null;

    var version_out: [max_identity_bytes]u8 = undefined;
    var err_len: usize = 0;
    const argv = [_][]const u8{ helper_path, "--version", "--backend", "nvptxcompiler" };
    const run = pipe_run.runPipeProcess(&argv, &.{}, &version_out, null, &err_len) catch return null;
    if (run.exit_code != 0 or run.stdout_len == 0) return null;
    const trimmed = std.mem.trimEnd(u8, version_out[0..run.stdout_len], "\r\n");
    if (trimmed.len == 0 or trimmed.len > max_identity_bytes) return null;
    @memcpy(active.identity_buf[0..trimmed.len], trimmed);
    active.identity_len = trimmed.len;
    return active;
}

fn tryResolvePtxas(config: ResolveConfig) ?ActiveCompiler {
    var ptxas_buf: [disk_cache.max_path_bytes]u8 = undefined;
    const ptxas_path = discover.resolvePtxasPath(config.ptxas_path_override, &ptxas_buf) orelse return null;

    var active = ActiveCompiler{
        .backend = .ptxas,
    };
    @memcpy(active.tool_path_buf[0..ptxas_path.len], ptxas_path);
    active.tool_path_len = ptxas_path.len;

    if (config.compiler_identity_override) |id_src| {
        if (id_src.len == 0 or id_src.len > max_identity_bytes) return null;
        @memcpy(active.identity_buf[0..id_src.len], id_src);
        active.identity_len = id_src.len;
        return active;
    }

    const fp = discover.fingerprintBinaryIdentity("ptxas", ptxas_path, &active.identity_buf) orelse return null;
    active.identity_len = fp.len;
    return active;
}
