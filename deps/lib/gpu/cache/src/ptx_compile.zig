const std = @import("std");
const builtin = @import("builtin");
const discover = @import("ptx_compile/discover.zig");
const nvptx = @import("ptx_compile/nvptx.zig");
const pipe_run = @import("pipe_run.zig");

const max_ptx_bytes: usize = 64 * 1024 * 1024;
const max_cubin_bytes: usize = 16 * 1024 * 1024;
const max_flags: usize = 64;

const ExitCode = enum(u8) {
    ok = 0,
    invalid_args = 1,
    compiler_unavailable = 2,
    compilation_failed = 3,
    unsupported_ptx_version = 4,
    internal_error = 5,
};

const BackendMode = enum {
    auto,
    nvptxcompiler,
    ptxas,
};

const CliConfig = struct {
    query_version: bool = false,
    sm_version: ?u32 = null,
    backend: BackendMode = .auto,
    ptxjit_path: ?[]const u8 = null,
    ptxas_path: ?[]const u8 = null,
    input_path: ?[]const u8 = null,
    output_path: ?[]const u8 = null,
    flags: [max_flags][]const u8 = undefined,
    flag_count: usize = 0,
};

fn parseSmSpec(raw: []const u8) ?u32 {
    const digits = if (std.mem.startsWith(u8, raw, "sm_"))
        raw["sm_".len..]
    else
        raw;
    const sm = std.fmt.parseUnsigned(u32, digits, 10) catch return null;
    if (sm < 50 or sm > 999) return null;
    return sm;
}

fn parseBackend(raw: []const u8) ?BackendMode {
    if (std.mem.eql(u8, raw, "auto")) return .auto;
    if (std.mem.eql(u8, raw, "nvptxcompiler")) return .nvptxcompiler;
    if (std.mem.eql(u8, raw, "ptxas")) return .ptxas;
    return null;
}

fn parseArgs(init: std.process.Init) ?CliConfig {
    var config: CliConfig = .{};
    var args = init.minimal.args.iterate();
    _ = args.next();
    while (args.next()) |arg| {
        if (std.mem.eql(u8, arg, "--version")) {
            config.query_version = true;
        } else if (std.mem.eql(u8, arg, "--sm")) {
            const val = args.next() orelse return null;
            config.sm_version = parseSmSpec(val) orelse return null;
        } else if (std.mem.startsWith(u8, arg, "--sm=")) {
            config.sm_version = parseSmSpec(arg["--sm=".len..]) orelse return null;
        } else if (std.mem.eql(u8, arg, "--gpu-name") or std.mem.eql(u8, arg, "-arch")) {
            const val = args.next() orelse return null;
            config.sm_version = parseSmSpec(val) orelse return null;
        } else if (std.mem.startsWith(u8, arg, "--gpu-name=")) {
            config.sm_version = parseSmSpec(arg["--gpu-name=".len..]) orelse return null;
        } else if (std.mem.startsWith(u8, arg, "-arch=")) {
            config.sm_version = parseSmSpec(arg["-arch=".len..]) orelse return null;
        } else if (std.mem.eql(u8, arg, "--backend")) {
            const val = args.next() orelse return null;
            config.backend = parseBackend(val) orelse return null;
        } else if (std.mem.startsWith(u8, arg, "--backend=")) {
            config.backend = parseBackend(arg["--backend=".len..]) orelse return null;
        } else if (std.mem.eql(u8, arg, "--ptxjit-path")) {
            config.ptxjit_path = args.next() orelse return null;
        } else if (std.mem.eql(u8, arg, "--ptxas-path")) {
            config.ptxas_path = args.next() orelse return null;
        } else if (std.mem.eql(u8, arg, "--input") or std.mem.eql(u8, arg, "-i")) {
            config.input_path = args.next() orelse return null;
        } else if (std.mem.eql(u8, arg, "--output") or std.mem.eql(u8, arg, "-o")) {
            config.output_path = args.next() orelse return null;
        } else if (std.mem.eql(u8, arg, "--flag")) {
            const val = args.next() orelse return null;
            if (config.flag_count >= max_flags or val.len == 0) return null;
            config.flags[config.flag_count] = val;
            config.flag_count += 1;
        } else {
            return null;
        }
    }
    return config;
}

fn writeStderr(io: std.Io, message: []const u8) void {
    std.Io.File.stderr().writeStreamingAll(io, message) catch {};
}

fn readAllFile(io: std.Io, allocator: std.mem.Allocator, file: std.Io.File, limit: usize) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);
    var chunk: [16384]u8 = undefined;
    while (true) {
        const n = file.readStreaming(io, &.{&chunk}) catch |err| switch (err) {
            error.EndOfStream => break,
            else => return err,
        };
        if (n == 0) break;
        if (out.items.len + n > limit) return error.InputTooLarge;
        try out.appendSlice(allocator, chunk[0..n]);
    }
    return out.toOwnedSlice(allocator);
}

fn readInputPtx(io: std.Io, allocator: std.mem.Allocator, input_path: ?[]const u8) ![]u8 {
    if (input_path) |path| {
        const file = try std.Io.Dir.cwd().openFile(io, path, .{ .mode = .read_only });
        defer file.close(io);
        return readAllFile(io, allocator, file, max_ptx_bytes);
    }
    return readAllFile(io, allocator, std.Io.File.stdin(), max_ptx_bytes);
}

fn writeOutputCubin(io: std.Io, output_path: ?[]const u8, bytes: []const u8) bool {
    if (output_path) |path| {
        const file = std.Io.Dir.cwd().createFile(io, path, .{ .truncate = true }) catch return false;
        defer file.close(io);
        file.writeStreamingAll(io, bytes) catch return false;
        return true;
    }
    std.Io.File.stdout().writeStreamingAll(io, bytes) catch return false;
    return true;
}

fn handleVersion(io: std.Io, config: *const CliConfig) ExitCode {
    var line_buf: [std.fs.max_path_bytes + 128]u8 = undefined;
    if (config.backend != .ptxas) {
        if (nvptx.Compiler.open(config.ptxjit_path)) |opened| {
            var compiler = opened;
            defer compiler.close();
            const line = std.fmt.bufPrint(
                &line_buf,
                "nvptxcompiler {d}.{d} {s}\n",
                .{ compiler.version_major, compiler.version_minor, compiler.loadedPath() },
            ) catch return .internal_error;
            std.Io.File.stdout().writeStreamingAll(io, line) catch return .internal_error;
            return .ok;
        } else |_| {
            if (config.backend == .nvptxcompiler) {
                writeStderr(io, "libnvidia-ptxjitcompiler.so.1 unavailable\n");
                return .compiler_unavailable;
            }
        }
    }

    var ptxas_buf: [std.fs.max_path_bytes]u8 = undefined;
    const ptxas_path = discover.resolvePtxasPath(config.ptxas_path, &ptxas_buf) orelse {
        writeStderr(io, "ptxas unavailable\n");
        return .compiler_unavailable;
    };
    const line = std.fmt.bufPrint(&line_buf, "ptxas {s}\n", .{ptxas_path}) catch return .internal_error;
    std.Io.File.stdout().writeStreamingAll(io, line) catch return .internal_error;
    return .ok;
}

fn compileViaPtxas(
    io: std.Io,
    environ: std.process.Environ,
    allocator: std.mem.Allocator,
    ptxas_path: []const u8,
    ptx: []const u8,
    sm_version: u32,
    flags: []const []const u8,
    error_log_out: *?[]u8,
) nvptx.Error![]u8 {
    error_log_out.* = null;

    var tmp_dir_buf: [std.fs.max_path_bytes]u8 = undefined;
    const tmp_dir: []const u8 = blk: {
        if (comptime @hasDecl(std.process.Environ.Block, "view")) {
            if (environ.getPosix("TMPDIR")) |dir| {
                if (dir.len != 0 and dir.len < tmp_dir_buf.len) {
                    @memcpy(tmp_dir_buf[0..dir.len], dir);
                    break :blk tmp_dir_buf[0..dir.len];
                }
            }
        }
        break :blk "/tmp";
    };

    var rand_bytes: [8]u8 = @splat(0);
    io.random(&rand_bytes);
    const rand_val = std.mem.readInt(u64, &rand_bytes, .little);
    var out_path_buf: [std.fs.max_path_bytes]u8 = undefined;
    const out_path = std.fmt.bufPrint(
        &out_path_buf,
        "{s}/tiny-ptx-compile-{x}.cubin",
        .{ std.mem.trimEnd(u8, tmp_dir, "/"), rand_val },
    ) catch return error.InternalError;
    defer std.Io.Dir.cwd().deleteFile(io, out_path) catch {};

    var arch_buf: [32]u8 = undefined;
    const arch_arg = std.fmt.bufPrint(&arch_buf, "--gpu-name=sm_{d}", .{sm_version}) catch return error.InvalidInput;

    var argv_buf: [max_flags + 6][]const u8 = undefined;
    var argc: usize = 0;
    argv_buf[argc] = ptxas_path;
    argc += 1;
    argv_buf[argc] = arch_arg;
    argc += 1;
    for (flags) |flag| {
        argv_buf[argc] = flag;
        argc += 1;
    }
    argv_buf[argc] = "-o";
    argc += 1;
    argv_buf[argc] = out_path;
    argc += 1;
    argv_buf[argc] = "-";
    argc += 1;

    const err_buf = allocator.alloc(u8, 64 * 1024) catch return error.OutOfMemory;
    defer allocator.free(err_buf);
    var err_len: usize = 0;

    const run = pipe_run.runPipeProcess(argv_buf[0..argc], ptx, null, err_buf, &err_len) catch |err| return switch (err) {
        error.CompilerUnavailable => error.CompilerUnavailable,
        error.BufferTooSmall, error.ProcessFailed => error.InternalError,
    };
    if (run.exit_code != 0) {
        if (err_len != 0) {
            error_log_out.* = allocator.dupe(u8, err_buf[0..err_len]) catch null;
        }
        if (error_log_out.*) |msg| {
            if (std.mem.indexOf(u8, msg, "Unsupported .version") != null) {
                return error.UnsupportedPtxVersion;
            }
        }
        return error.CompilationFailed;
    }

    const out_file = std.Io.Dir.cwd().openFile(io, out_path, .{ .mode = .read_only }) catch return error.InternalError;
    defer out_file.close(io);
    return readAllFile(io, allocator, out_file, max_cubin_bytes) catch return error.InternalError;
}

pub fn main(init: std.process.Init) u8 {
    if (comptime builtin.os.tag != .linux) return @backingInt(ExitCode.compiler_unavailable);
    if (std.Options.debug_threaded_io) |threaded| {
        std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
        threaded.environ = .{ .process_environ = init.minimal.environ };
        threaded.environ_initialized = init.minimal.environ.block.isEmpty();
        std.Io.Threaded.mutexUnlock(&threaded.mutex);
    }

    const io = init.io;
    const config = parseArgs(init) orelse {
        writeStderr(io, "usage: tiny-ptx-compile [--version] --sm <N> [--backend auto|nvptxcompiler|ptxas] [--flag <opt>]...\n");
        return @backingInt(ExitCode.invalid_args);
    };

    if (config.query_version) {
        return @backingInt(handleVersion(io, &config));
    }

    const sm_version = config.sm_version orelse {
        writeStderr(io, "missing required --sm / --gpu-name argument\n");
        return @backingInt(ExitCode.invalid_args);
    };

    const allocator = init.gpa;
    const ptx = readInputPtx(io, allocator, config.input_path) catch {
        writeStderr(io, "failed to read PTX input\n");
        return @backingInt(ExitCode.internal_error);
    };
    defer allocator.free(ptx);

    if (ptx.len == 0) {
        writeStderr(io, "empty PTX input\n");
        return @backingInt(ExitCode.invalid_args);
    }

    const flags = config.flags[0..config.flag_count];
    var error_log: ?[]u8 = null;
    defer if (error_log) |msg| allocator.free(msg);

    const cubin_result: nvptx.Error![]u8 = blk: {
        if (config.backend != .ptxas) {
            if (nvptx.Compiler.open(config.ptxjit_path)) |opened| {
                var compiler = opened;
                defer compiler.close();
                break :blk compiler.compile(allocator, ptx, sm_version, flags, &error_log);
            } else |open_err| {
                if (config.backend == .nvptxcompiler) {
                    break :blk open_err;
                }
            }
        }
        var ptxas_buf: [std.fs.max_path_bytes]u8 = undefined;
        const ptxas_path = discover.resolvePtxasPath(config.ptxas_path, &ptxas_buf) orelse {
            break :blk error.CompilerUnavailable;
        };
        break :blk compileViaPtxas(io, init.minimal.environ, allocator, ptxas_path, ptx, sm_version, flags, &error_log);
    };

    const cubin = cubin_result catch |err| {
        if (error_log) |msg| {
            if (msg.len != 0) {
                writeStderr(io, msg);
                if (msg[msg.len - 1] != '\n') writeStderr(io, "\n");
            }
        } else {
            writeStderr(io, @errorName(err));
            writeStderr(io, "\n");
        }
        return @backingInt(switch (err) {
            error.CompilerUnavailable, error.SymbolMissing, error.UnsupportedPlatform => ExitCode.compiler_unavailable,
            error.UnsupportedPtxVersion => ExitCode.unsupported_ptx_version,
            error.CompilationFailed, error.InvalidInput => ExitCode.compilation_failed,
            error.OutOfMemory, error.InternalError => ExitCode.internal_error,
        });
    };
    defer allocator.free(cubin);

    if (!writeOutputCubin(io, config.output_path, cubin)) {
        writeStderr(io, "failed to write CUBIN output\n");
        return @backingInt(ExitCode.internal_error);
    }
    return @backingInt(ExitCode.ok);
}
