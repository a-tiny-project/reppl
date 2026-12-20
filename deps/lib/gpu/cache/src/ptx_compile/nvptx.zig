const std = @import("std");
const builtin = @import("builtin");
const discover = @import("discover.zig");

pub const Handle = ?*anyopaque;

pub const Result = enum(c_int) {
    success = 0,
    invalid_compiler_handle = 1,
    invalid_input = 2,
    compilation_failure = 3,
    internal = 4,
    out_of_memory = 5,
    compiler_invocation_incomplete = 6,
    unsupported_ptx_version = 7,
    unsupported_devside_sync = 8,
    cancelled = 9,
    _,
};

pub const Error = error{
    UnsupportedPlatform,
    CompilerUnavailable,
    SymbolMissing,
    InvalidInput,
    CompilationFailed,
    UnsupportedPtxVersion,
    OutOfMemory,
    InternalError,
};

pub const Compiler = struct {
    lib: std.DynLib,
    version_major: u32,
    version_minor: u32,
    path_buf: [std.fs.max_path_bytes]u8,
    path_len: usize,

    nvPTXCompilerGetVersion: *const fn (major: *c_uint, minor: *c_uint) callconv(.c) Result,
    nvPTXCompilerCreate: *const fn (compiler: *Handle, ptx_code_len: usize, ptx_code: [*]const u8) callconv(.c) Result,
    nvPTXCompilerDestroy: *const fn (compiler: *Handle) callconv(.c) Result,
    nvPTXCompilerCompile: *const fn (
        compiler: Handle,
        num_options: c_int,
        options: ?[*]const [*:0]const u8,
    ) callconv(.c) Result,
    nvPTXCompilerGetCompiledProgramSize: *const fn (compiler: Handle, size: *usize) callconv(.c) Result,
    nvPTXCompilerGetCompiledProgram: *const fn (compiler: Handle, image: [*]u8) callconv(.c) Result,
    nvPTXCompilerGetErrorLogSize: *const fn (compiler: Handle, size: *usize) callconv(.c) Result,
    nvPTXCompilerGetErrorLog: *const fn (compiler: Handle, log: [*]u8) callconv(.c) Result,

    pub fn open(override: ?[]const u8) Error!Compiler {
        if (comptime builtin.os.tag != .linux) return error.UnsupportedPlatform;

        var path_buf: [std.fs.max_path_bytes]u8 = undefined;
        var path_len: usize = 0;

        var lib = blk: {
            if (discover.resolvePtxJitCompilerPath(override, &path_buf)) |resolved| {
                path_len = resolved.path.len;
                break :blk std.DynLib.open(resolved.path) catch return error.CompilerUnavailable;
            }
            if (discover.hasExplicitPtxJitOverride(override)) {
                return error.CompilerUnavailable;
            }
            const bare = "libnvidia-ptxjitcompiler.so.1";
            @memcpy(path_buf[0..bare.len], bare);
            path_len = bare.len;
            break :blk std.DynLib.open(bare) catch return error.CompilerUnavailable;
        };
        errdefer lib.close();

        const get_version = lib.lookup(
            *const fn (*c_uint, *c_uint) callconv(.c) Result,
            "nvPTXCompilerGetVersion",
        ) orelse return error.SymbolMissing;
        const create_fn = lib.lookup(
            *const fn (*Handle, usize, [*]const u8) callconv(.c) Result,
            "nvPTXCompilerCreate",
        ) orelse return error.SymbolMissing;
        const destroy_fn = lib.lookup(
            *const fn (*Handle) callconv(.c) Result,
            "nvPTXCompilerDestroy",
        ) orelse return error.SymbolMissing;
        const compile_fn = lib.lookup(
            *const fn (Handle, c_int, ?[*]const [*:0]const u8) callconv(.c) Result,
            "nvPTXCompilerCompile",
        ) orelse return error.SymbolMissing;
        const get_prog_size = lib.lookup(
            *const fn (Handle, *usize) callconv(.c) Result,
            "nvPTXCompilerGetCompiledProgramSize",
        ) orelse return error.SymbolMissing;
        const get_prog = lib.lookup(
            *const fn (Handle, [*]u8) callconv(.c) Result,
            "nvPTXCompilerGetCompiledProgram",
        ) orelse return error.SymbolMissing;
        const get_err_size = lib.lookup(
            *const fn (Handle, *usize) callconv(.c) Result,
            "nvPTXCompilerGetErrorLogSize",
        ) orelse return error.SymbolMissing;
        const get_err = lib.lookup(
            *const fn (Handle, [*]u8) callconv(.c) Result,
            "nvPTXCompilerGetErrorLog",
        ) orelse return error.SymbolMissing;

        var major: c_uint = 0;
        var minor: c_uint = 0;
        if (get_version(&major, &minor) != .success) return error.InternalError;

        var self = Compiler{
            .lib = lib,
            .version_major = @intCast(major),
            .version_minor = @intCast(minor),
            .path_buf = undefined,
            .path_len = path_len,
            .nvPTXCompilerGetVersion = get_version,
            .nvPTXCompilerCreate = create_fn,
            .nvPTXCompilerDestroy = destroy_fn,
            .nvPTXCompilerCompile = compile_fn,
            .nvPTXCompilerGetCompiledProgramSize = get_prog_size,
            .nvPTXCompilerGetCompiledProgram = get_prog,
            .nvPTXCompilerGetErrorLogSize = get_err_size,
            .nvPTXCompilerGetErrorLog = get_err,
        };
        @memcpy(self.path_buf[0..path_len], path_buf[0..path_len]);
        return self;
    }

    pub fn close(self: *Compiler) void {
        self.lib.close();
        self.* = undefined;
    }

    pub fn loadedPath(self: *const Compiler) []const u8 {
        return self.path_buf[0..self.path_len];
    }

    pub fn compile(
        self: *const Compiler,
        allocator: std.mem.Allocator,
        ptx: []const u8,
        sm_version: u32,
        extra_flags: []const []const u8,
        error_log_out: ?*?[]u8,
    ) Error![]u8 {
        if (error_log_out) |slot| slot.* = null;
        if (ptx.len == 0 or sm_version < 50 or sm_version > 999) return error.InvalidInput;

        const ptx_z = allocator.allocSentinel(u8, ptx.len, 0) catch return error.OutOfMemory;
        defer allocator.free(ptx_z);
        @memcpy(ptx_z[0..ptx.len], ptx);

        var handle: Handle = null;
        try mapResult(self.nvPTXCompilerCreate(&handle, ptx.len, ptx_z.ptr));
        defer _ = self.nvPTXCompilerDestroy(&handle);

        var gpu_flag_buf: [32]u8 = undefined;
        const gpu_flag = std.fmt.bufPrintSentinel(
            &gpu_flag_buf,
            "--gpu-name=sm_{d}",
            .{sm_version},
            0,
        ) catch return error.InvalidInput;

        const option_count = std.math.add(usize, 1, extra_flags.len) catch return error.InvalidInput;
        if (option_count > std.math.maxInt(c_int)) return error.InvalidInput;

        const option_ptrs = allocator.alloc([*:0]const u8, option_count) catch return error.OutOfMemory;
        defer allocator.free(option_ptrs);

        const owned_flags = allocator.alloc([:0]u8, extra_flags.len) catch return error.OutOfMemory;
        var owned_count: usize = 0;
        defer {
            for (owned_flags[0..owned_count]) |item| allocator.free(item);
            allocator.free(owned_flags);
        }

        option_ptrs[0] = gpu_flag.ptr;
        for (extra_flags, 0..) |flag, i| {
            if (flag.len == 0 or std.mem.indexOfScalar(u8, flag, 0) != null) return error.InvalidInput;
            const duped = allocator.dupeSentinel(u8, flag, 0) catch return error.OutOfMemory;
            owned_flags[i] = duped;
            owned_count = i + 1;
            option_ptrs[i + 1] = duped.ptr;
        }

        const compile_rc = self.nvPTXCompilerCompile(
            handle,
            @intCast(option_count),
            option_ptrs.ptr,
        );
        if (compile_rc != .success) {
            if (error_log_out) |slot| {
                slot.* = self.readErrorLog(allocator, handle);
            }
            return mapFailure(compile_rc);
        }

        var cubin_size: usize = 0;
        try mapResult(self.nvPTXCompilerGetCompiledProgramSize(handle, &cubin_size));
        if (cubin_size == 0) return error.InternalError;

        const cubin = allocator.alloc(u8, cubin_size) catch return error.OutOfMemory;
        errdefer allocator.free(cubin);
        try mapResult(self.nvPTXCompilerGetCompiledProgram(handle, cubin.ptr));
        return cubin;
    }

    fn readErrorLog(self: *const Compiler, allocator: std.mem.Allocator, handle: Handle) ?[]u8 {
        var log_size: usize = 0;
        if (self.nvPTXCompilerGetErrorLogSize(handle, &log_size) != .success or log_size == 0) {
            return null;
        }
        const buf = allocator.alloc(u8, log_size + 1) catch return null;
        @memset(buf, 0);
        if (self.nvPTXCompilerGetErrorLog(handle, buf.ptr) != .success) {
            allocator.free(buf);
            return null;
        }
        const trimmed_len = std.mem.indexOfScalar(u8, buf, 0) orelse log_size;
        const result = allocator.dupe(u8, buf[0..trimmed_len]) catch {
            allocator.free(buf);
            return null;
        };
        allocator.free(buf);
        return result;
    }
};

fn mapResult(rc: Result) Error!void {
    if (rc == .success) return;
    return mapFailure(rc);
}

fn mapFailure(rc: Result) Error {
    return switch (rc) {
        .success => unreachable,
        .invalid_input => error.InvalidInput,
        .compilation_failure => error.CompilationFailed,
        .out_of_memory => error.OutOfMemory,
        .unsupported_ptx_version => error.UnsupportedPtxVersion,
        else => error.InternalError,
    };
}
