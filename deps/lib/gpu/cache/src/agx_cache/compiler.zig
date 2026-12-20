const std = @import("std");
const builtin = @import("builtin");
const build_options = @import("build_options");
const disk_cache = @import("../disk_cache.zig");
const pipe_run = @import("../pipe_run.zig");
const discover = @import("../agx_compile/discover.zig");
const key_mod = @import("key.zig");

pub const max_entries: usize = 32;
pub const max_flags: usize = 64;
pub const max_identity_bytes: usize = 256;

pub const BackendPreference = enum {
    auto,
    helper,
    custom,
};

pub const ResolvedBackend = enum {
    helper,
    custom,
};

pub const CompileCall = struct {
    source: []const u8,
    source_kind: key_mod.SourceKind = .msl,
    entry_names: []const []const u8,
    compile_flags: []const []const u8 = &.{},
};

pub const CompilerError = error{
    CompilerUnavailable,
    InvalidInput,
    CompilationFailed,
    EntryNotFound,
    BufferTooSmall,
    ProcessFailed,
};

pub const CustomCompiler = struct {
    ctx: ?*anyopaque = null,
    identity: []const u8,
    compile_fn: *const fn (
        ctx: ?*anyopaque,
        call: CompileCall,
        out_archive: []u8,
        error_log: ?[]u8,
        error_log_len: *usize,
    ) CompilerError![]const u8,
};

pub const ResolveConfig = struct {
    preference: BackendPreference = .auto,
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

        if (comptime !builtin.os.tag.isDarwin()) {
            if (config.compiler_identity_override) |id_src| {
                if (id_src.len == 0 or id_src.len > max_identity_bytes) return error.InvalidInput;
                var active = ActiveCompiler{
                    .backend = .helper,
                };
                @memcpy(active.identity_buf[0..id_src.len], id_src);
                active.identity_len = id_src.len;
                return active;
            }
            return error.CompilerUnavailable;
        }

        return tryResolveHelper(config, effective_pref) orelse error.CompilerUnavailable;
    }

    pub fn compileInto(
        self: *const ActiveCompiler,
        call: CompileCall,
        out_archive: []u8,
        error_log: ?[]u8,
        error_log_len: *usize,
    ) CompilerError![]const u8 {
        error_log_len.* = 0;
        if (call.source.len == 0 or call.entry_names.len == 0 or call.entry_names.len > max_entries) {
            return error.InvalidInput;
        }
        for (call.entry_names) |entry| {
            if (entry.len == 0 or std.mem.indexOfScalar(u8, entry, 0) != null) return error.InvalidInput;
        }
        if (call.compile_flags.len > max_flags) return error.InvalidInput;
        for (call.compile_flags) |flag| {
            if (flag.len == 0 or std.mem.indexOfScalar(u8, flag, 0) != null) return error.InvalidInput;
        }

        return switch (self.backend) {
            .custom => blk: {
                const custom = self.custom orelse return error.CompilerUnavailable;
                break :blk custom.compile_fn(custom.ctx, call, out_archive, error_log, error_log_len);
            },
            .helper => self.compileWithHelper(call, out_archive, error_log, error_log_len),
        };
    }

    fn compileWithHelper(
        self: *const ActiveCompiler,
        call: CompileCall,
        out_archive: []u8,
        error_log: ?[]u8,
        error_log_len: *usize,
    ) CompilerError![]const u8 {
        if (self.tool_path_len == 0) return error.CompilerUnavailable;

        var argv_buf: [max_entries * 2 + 4][]const u8 = undefined;
        var argc: usize = 0;
        argv_buf[argc] = self.toolPath();
        argc += 1;
        if (call.source_kind == .metallib) {
            argv_buf[argc] = "--metallib";
            argc += 1;
        }
        for (call.entry_names) |entry| {
            argv_buf[argc] = "--entry";
            argc += 1;
            argv_buf[argc] = entry;
            argc += 1;
        }

        const run = try pipe_run.runPipeProcess(argv_buf[0..argc], call.source, out_archive, error_log, error_log_len);
        return switch (run.exit_code) {
            0 => out_archive[0..run.stdout_len],
            1 => error.InvalidInput,
            2 => error.CompilerUnavailable,
            3 => error.CompilationFailed,
            4 => error.EntryNotFound,
            else => error.ProcessFailed,
        };
    }
};

fn resolvePreference(preference: BackendPreference) BackendPreference {
    if (preference != .auto) return preference;
    const raw = disk_cache.getenvPosix(discover.env_backend) orelse return .auto;
    if (std.mem.eql(u8, raw, "helper")) return .helper;
    return .auto;
}

fn compiledHelperPath() []const u8 {
    return if (@hasDecl(build_options, "agx_compile_path"))
        build_options.agx_compile_path
    else
        "";
}

fn tryResolveHelper(config: ResolveConfig, effective_pref: BackendPreference) ?ActiveCompiler {
    var active = ActiveCompiler{
        .backend = .helper,
    };

    var helper_buf: [disk_cache.max_path_bytes]u8 = undefined;
    const maybe_helper: ?[]const u8 = blk: {
        if (config.helper_path_override) |override| {
            if (override.len != 0) {
                if (!discover.isExecutableFile(override) or override.len >= helper_buf.len) break :blk null;
                @memcpy(helper_buf[0..override.len], override);
                break :blk helper_buf[0..override.len];
            }
        }
        break :blk discover.resolveHelperPath(compiledHelperPath(), &helper_buf);
    };

    if (maybe_helper) |helper_path| {
        @memcpy(active.tool_path_buf[0..helper_path.len], helper_path);
        active.tool_path_len = helper_path.len;
    } else if (effective_pref == .helper and config.compiler_identity_override == null) {
        return null;
    }

    if (config.compiler_identity_override) |id_src| {
        if (id_src.len == 0 or id_src.len > max_identity_bytes) return null;
        @memcpy(active.identity_buf[0..id_src.len], id_src);
        active.identity_len = id_src.len;
        return active;
    }

    if (active.tool_path_len != 0) {
        var version_out: [max_identity_bytes]u8 = undefined;
        var err_len: usize = 0;
        const argv = [_][]const u8{ active.toolPath(), "--version" };
        const run = pipe_run.runPipeProcess(&argv, &.{}, &version_out, null, &err_len) catch return null;
        if (run.exit_code != 0 or run.stdout_len == 0) return null;
        const trimmed = std.mem.trimEnd(u8, version_out[0..run.stdout_len], "\r\n");
        if (trimmed.len == 0 or trimmed.len > max_identity_bytes) return null;
        @memcpy(active.identity_buf[0..trimmed.len], trimmed);
        active.identity_len = trimmed.len;
        return active;
    }

    return null;
}
