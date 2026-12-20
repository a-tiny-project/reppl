const std = @import("std");
const builtin = @import("builtin");
const gpu_metal_runtime = @import("gpu_metal_runtime");
const validate = @import("gpu_cache").agx_cache.validate;

const max_source_bytes: usize = 64 * 1024 * 1024;
const max_archive_bytes: usize = 16 * 1024 * 1024;
const max_entries: usize = 32;

const ExitCode = enum(u8) {
    ok = 0,
    invalid_args = 1,
    compiler_unavailable = 2,
    compilation_failed = 3,
    entry_not_found = 4,
    internal_error = 5,
};

const CliConfig = struct {
    query_version: bool = false,
    is_metallib: bool = false,
    input_path: ?[]const u8 = null,
    output_path: ?[]const u8 = null,
    entries: [max_entries][]const u8 = undefined,
    entry_count: usize = 0,
};

fn parseArgs(init: std.process.Init) ?CliConfig {
    var config: CliConfig = .{};
    var args = init.minimal.args.iterate();
    _ = args.next();
    while (args.next()) |arg| {
        if (std.mem.eql(u8, arg, "--version")) {
            config.query_version = true;
        } else if (std.mem.eql(u8, arg, "--metallib")) {
            config.is_metallib = true;
        } else if (std.mem.eql(u8, arg, "--entry")) {
            const val = args.next() orelse return null;
            if (config.entry_count >= max_entries or val.len == 0) return null;
            config.entries[config.entry_count] = val;
            config.entry_count += 1;
        } else if (std.mem.startsWith(u8, arg, "--entry=")) {
            const val = arg["--entry=".len..];
            if (config.entry_count >= max_entries or val.len == 0) return null;
            config.entries[config.entry_count] = val;
            config.entry_count += 1;
        } else if (std.mem.eql(u8, arg, "--input") or std.mem.eql(u8, arg, "-i")) {
            config.input_path = args.next() orelse return null;
        } else if (std.mem.eql(u8, arg, "--output") or std.mem.eql(u8, arg, "-o")) {
            config.output_path = args.next() orelse return null;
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

fn readInput(io: std.Io, allocator: std.mem.Allocator, input_path: ?[]const u8) ![]u8 {
    if (input_path) |path| {
        const file = try std.Io.Dir.cwd().openFile(io, path, .{ .mode = .read_only });
        defer file.close(io);
        return readAllFile(io, allocator, file, max_source_bytes);
    }
    return readAllFile(io, allocator, std.Io.File.stdin(), max_source_bytes);
}

fn handleVersion(io: std.Io) ExitCode {
    if (comptime !builtin.os.tag.isDarwin()) return .compiler_unavailable;
    var id_buf: [256]u8 = undefined;
    if (gpu_metal_runtime.archive_compile.resolveDriverIdentity(&id_buf)) |id| {
        var line_buf: [320]u8 = undefined;
        const line = std.fmt.bufPrint(&line_buf, "{s}\n", .{id}) catch return .internal_error;
        std.Io.File.stdout().writeStreamingAll(io, line) catch return .internal_error;
        return .ok;
    }
    var fallback_buf: [512]u8 = undefined;
    const fallback = gpu_metal_runtime.archive_compile.queryFallbackVersion(&fallback_buf) orelse return .compiler_unavailable;
    var line_buf: [520]u8 = undefined;
    const line = std.fmt.bufPrint(&line_buf, "{s}\n", .{fallback}) catch return .internal_error;
    std.Io.File.stdout().writeStreamingAll(io, line) catch return .internal_error;
    return .ok;
}

fn compileArchive(
    io: std.Io,
    environ: std.process.Environ,
    allocator: std.mem.Allocator,
    source: []const u8,
    is_metallib: bool,
    entries: []const []const u8,
    output_path: ?[]const u8,
) ExitCode {
    if (comptime !builtin.os.tag.isDarwin()) return .compiler_unavailable;

    var tmp_path_buf: [std.fs.max_path_bytes]u8 = undefined;
    var owns_tmp = false;
    const ser_path: []const u8 = if (output_path) |out_path|
        out_path
    else blk: {
        var tmp_dir_buf: [std.fs.max_path_bytes]u8 = undefined;
        const tmp_dir: []const u8 = dir_blk: {
            if (comptime @hasDecl(std.process.Environ.Block, "view")) {
                if (environ.getPosix("TMPDIR")) |dir| {
                    if (dir.len != 0 and dir.len < tmp_dir_buf.len) {
                        @memcpy(tmp_dir_buf[0..dir.len], dir);
                        break :dir_blk tmp_dir_buf[0..dir.len];
                    }
                }
            }
            break :dir_blk "/tmp";
        };
        var rand_bytes: [8]u8 = @splat(0);
        io.random(&rand_bytes);
        const rand_val = std.mem.readInt(u64, &rand_bytes, .little);
        const p = std.fmt.bufPrint(
            &tmp_path_buf,
            "{s}/tiny-agx-compile-{x}.agx",
            .{ std.mem.trimEnd(u8, tmp_dir, "/"), rand_val },
        ) catch {
            writeStderr(io, "temp path too long\n");
            return .internal_error;
        };
        owns_tmp = true;
        break :blk p;
    };
    defer if (owns_tmp) std.Io.Dir.cwd().deleteFile(io, ser_path) catch {};

    var err_buf: [2048]u8 = undefined;
    var err_len: usize = 0;
    const status = gpu_metal_runtime.archive_compile.serializeArchiveToPath(
        source,
        is_metallib,
        entries,
        ser_path,
        &err_buf,
        &err_len,
    );
    if (status != .ok) {
        if (err_len != 0) {
            const msg = err_buf[0..err_len];
            writeStderr(io, msg);
            if (msg[msg.len - 1] != '\n') writeStderr(io, "\n");
        }
        return switch (status) {
            .ok => unreachable,
            .invalid_args => .invalid_args,
            .compiler_unavailable => .compiler_unavailable,
            .compilation_failed => .compilation_failed,
            .entry_not_found => .entry_not_found,
            .internal_error => .internal_error,
        };
    }

    const file = std.Io.Dir.cwd().openFile(io, ser_path, .{ .mode = .read_only }) catch {
        writeStderr(io, "failed to open serialized archive\n");
        return .internal_error;
    };
    defer file.close(io);

    const bytes = readAllFile(io, allocator, file, max_archive_bytes) catch {
        writeStderr(io, "failed to read serialized archive\n");
        return .internal_error;
    };
    defer allocator.free(bytes);

    _ = validate.validateArchive(bytes, entries) catch {
        writeStderr(io, "serialized archive failed validation\n");
        return .compilation_failed;
    };

    if (output_path == null) {
        std.Io.File.stdout().writeStreamingAll(io, bytes) catch {
            writeStderr(io, "failed to write archive output\n");
            return .internal_error;
        };
    }
    return .ok;
}

pub fn main(init: std.process.Init) u8 {
    if (comptime !builtin.os.tag.isDarwin()) return @backingInt(ExitCode.compiler_unavailable);
    if (std.Options.debug_threaded_io) |threaded| {
        std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
        threaded.environ = .{ .process_environ = init.minimal.environ };
        threaded.environ_initialized = init.minimal.environ.block.isEmpty();
        std.Io.Threaded.mutexUnlock(&threaded.mutex);
    }

    const io = init.io;
    const config = parseArgs(init) orelse {
        writeStderr(io, "usage: tiny-agx-compile [--version] --entry <name> [--entry <name>...] [--metallib] [-i <in>] [-o <out>]\n");
        return @backingInt(ExitCode.invalid_args);
    };

    if (config.query_version) {
        return @backingInt(handleVersion(io));
    }

    if (config.entry_count == 0) {
        writeStderr(io, "missing required --entry argument\n");
        return @backingInt(ExitCode.invalid_args);
    }

    const allocator = init.gpa;
    const source = readInput(io, allocator, config.input_path) catch {
        writeStderr(io, "failed to read shader input\n");
        return @backingInt(ExitCode.internal_error);
    };
    defer allocator.free(source);

    if (source.len == 0) {
        writeStderr(io, "empty shader input\n");
        return @backingInt(ExitCode.invalid_args);
    }

    return @backingInt(compileArchive(
        io,
        init.minimal.environ,
        allocator,
        source,
        config.is_metallib,
        config.entries[0..config.entry_count],
        config.output_path,
    ));
}
