const std = @import("std");
const gpu_driver = @import("gpu_driver");
const sys = @import("sys");

pub const Status = enum {
    ok,
    invalid_args,
    compiler_unavailable,
    compilation_failed,
    entry_not_found,
    internal_error,
};

fn recordFoundationError(err_obj: ?sys.apple.foundation.Error, fallback: []const u8, err_buf: []u8, err_len: *usize) void {
    err_len.* = 0;
    if (err_obj) |described| {
        if (sys.apple.foundation.errorDescription(described)) |desc| {
            if (sys.apple.foundation.utf8(desc)) |utf8| {
                const msg = std.mem.span(utf8);
                if (msg.len != 0) {
                    const take = @min(msg.len, err_buf.len);
                    @memcpy(err_buf[0..take], msg[0..take]);
                    err_len.* = take;
                    return;
                }
            }
        }
    }
    const take = @min(fallback.len, err_buf.len);
    @memcpy(err_buf[0..take], fallback[0..take]);
    err_len.* = take;
}

fn recordStaticError(msg: []const u8, err_buf: []u8, err_len: *usize) void {
    const take = @min(msg.len, err_buf.len);
    @memcpy(err_buf[0..take], msg[0..take]);
    err_len.* = take;
}

pub fn resolveDriverIdentity(out: []u8) ?[]const u8 {
    if (comptime !gpu_driver.agx.supported) return null;
    const id = gpu_driver.agx.probeIdentity() catch return null;
    return std.fmt.bufPrint(
        out,
        "agx-v1:{s}:{s}:{s}:{s}:safe",
        .{ id.build(), id.className(), id.sourceVersion(), id.deviceName() },
    ) catch null;
}

pub fn queryFallbackVersion(out: []u8) ?[]const u8 {
    if (comptime !sys.apple.metal.available) return null;
    var pool = sys.apple.foundation.AutoreleasePool.init() orelse return null;
    defer pool.deinit();
    const device = sys.apple.metal.systemDefaultDevice() orelse return null;
    defer sys.apple.objc.release(device);
    const name_bytes = if (sys.apple.metal.deviceName(device)) |name|
        if (sys.apple.foundation.utf8(name)) |ptr| std.mem.span(ptr) else "unknown"
    else
        "unknown";
    const os_bytes = if (sys.apple.metal.operatingSystemVersionString()) |ver|
        if (sys.apple.foundation.utf8(ver)) |ptr| std.mem.span(ptr) else "unknown"
    else
        "unknown";
    return std.fmt.bufPrint(out, "agx-v1:{s}:{s}:safe", .{ os_bytes, name_bytes }) catch null;
}

pub fn serializeArchiveToPath(
    source: []const u8,
    is_metallib: bool,
    entries: []const []const u8,
    serialize_path: []const u8,
    err_buf: []u8,
    err_len: *usize,
) Status {
    err_len.* = 0;
    if (comptime !sys.apple.metal.available) return .compiler_unavailable;
    const metal = sys.apple.metal;
    const foundation = sys.apple.foundation;
    const dispatch = sys.apple.dispatch;
    const objc = sys.apple.objc;

    var pool = foundation.AutoreleasePool.init() orelse {
        recordStaticError("autorelease pool unavailable", err_buf, err_len);
        return .compiler_unavailable;
    };
    defer pool.deinit();

    const device = metal.systemDefaultDevice() orelse {
        recordStaticError("Metal default device unavailable", err_buf, err_len);
        return .compiler_unavailable;
    };
    defer objc.release(device);

    var compile_err: ?foundation.Error = null;
    const library = if (is_metallib) blk: {
        const data = dispatch.copiedData(source) orelse {
            recordStaticError("failed to allocate metallib data", err_buf, err_len);
            return .internal_error;
        };
        defer dispatch.release(data);
        break :blk metal.newLibraryWithData(device, data, &compile_err) orelse {
            recordFoundationError(compile_err, "failed to load metallib", err_buf, err_len);
            return .compilation_failed;
        };
    } else blk: {
        const src_str = foundation.stringFromBytes(source) orelse {
            recordStaticError("invalid MSL source string", err_buf, err_len);
            return .invalid_args;
        };
        defer objc.release(src_str);
        var math_setting: metal.MathSetting = undefined;
        const opts = metal.newSafeCompileOptions(&math_setting) orelse {
            recordStaticError("failed to create Metal compile options", err_buf, err_len);
            return .compiler_unavailable;
        };
        defer objc.release(opts);
        break :blk metal.newLibraryWithSource(device, src_str, opts, &compile_err) orelse {
            recordFoundationError(compile_err, "MSL compilation failed", err_buf, err_len);
            return .compilation_failed;
        };
    };
    defer objc.release(library);

    var archive_err: ?foundation.Error = null;
    const archive = metal.newBinaryArchive(device, null, &archive_err) orelse {
        recordFoundationError(archive_err, "failed to create MTLBinaryArchive", err_buf, err_len);
        return .compilation_failed;
    };
    defer objc.release(archive);

    for (entries) |entry| {
        const entry_str = foundation.stringFromBytes(entry) orelse {
            recordStaticError("invalid entry name", err_buf, err_len);
            return .invalid_args;
        };
        defer objc.release(entry_str);
        const function = metal.newFunction(library, entry_str) orelse {
            const msg = std.fmt.bufPrint(err_buf, "entry not found: {s}", .{entry}) catch "entry not found";
            err_len.* = msg.len;
            return .entry_not_found;
        };
        defer objc.release(function);

        const desc = metal.newComputePipelineDescriptor(function, null) orelse {
            recordStaticError("failed to create compute pipeline descriptor", err_buf, err_len);
            return .internal_error;
        };
        defer objc.release(desc);

        var add_err: ?foundation.Error = null;
        if (!metal.addComputePipelineFunctions(archive, desc, &add_err)) {
            recordFoundationError(add_err, "failed to add compute pipeline function to binary archive", err_buf, err_len);
            return .compilation_failed;
        }
    }

    var ser_err: ?foundation.Error = null;
    if (!metal.serializeBinaryArchive(archive, serialize_path, &ser_err)) {
        recordFoundationError(ser_err, "failed to serialize binary archive", err_buf, err_len);
        return .compilation_failed;
    }

    return .ok;
}
