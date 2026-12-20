const std = @import("std");
const builtin = @import("builtin");
const build_options = @import("build_options");
const gpu_abi = @import("gpu_abi");
const gpu_core = @import("gpu_core");

const native = @import("native.zig");

pub const max_enumerated_devices = gpu_core.enumerate.max_enumerated_devices;
pub const DeviceEnumeration = gpu_core.enumerate.DeviceEnumeration;
pub const EnumerateOptions = gpu_core.enumerate.EnumerateOptions;

fn readLinuxCpuModel(storage: *[4096]u8) ?[]const u8 {
    if (comptime builtin.os.tag != .linux) return null;
    const io = std.Options.debug_io;
    const file = std.Io.Dir.openFileAbsolute(io, "/proc/cpuinfo", .{ .mode = .read_only }) catch return null;
    defer file.close(io);
    const total = file.readPositionalAll(io, storage, 0) catch return null;
    var lines = std.mem.splitScalar(u8, storage[0..total], '\n');
    while (lines.next()) |line| {
        const prefix = std.mem.cutPrefix(u8, line, "model name") orelse continue;
        const rest = std.mem.cutPrefix(u8, std.mem.trimStart(u8, prefix, " \t"), ":") orelse continue;
        const trimmed = std.mem.trim(u8, rest, " \t\r");
        if (trimmed.len != 0) return trimmed;
    }
    return null;
}

fn readDarwinCpuBrand(storage: *[gpu_abi.max_device_name_bytes]u8) ?[]const u8 {
    if (comptime builtin.os.tag != .macos) return null;
    var size: usize = storage.len;
    if (std.c.sysctlbyname("machdep.cpu.brand_string", storage, &size, null, 0) != 0) return null;
    if (size == 0) return null;
    const raw = storage[0..@min(size, storage.len)];
    const nul_end = std.mem.indexOfScalar(u8, raw, 0) orelse raw.len;
    const trimmed = std.mem.trim(u8, raw[0..nul_end], " \t\r\n");
    return if (trimmed.len != 0) trimmed else null;
}

fn parseMeminfoField(text: []const u8, field: []const u8) ?u64 {
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.tokenizeAny(u8, line, " \t\r:");
        const name = fields.next() orelse continue;
        if (!std.mem.eql(u8, name, field)) continue;
        const kib = std.fmt.parseUnsigned(u64, fields.next() orelse return null, 10) catch return null;
        const unit = fields.next() orelse return null;
        if (!std.mem.eql(u8, unit, "kB")) return null;
        return std.math.mul(u64, kib, 1024) catch null;
    }
    return null;
}

fn queryHostMemory() struct { total: u64, available: ?u64 } {
    if (comptime builtin.os.tag == .linux) {
        const io = std.Options.debug_io;
        var storage: [16 * 1024]u8 = undefined;
        if (std.Io.Dir.openFileAbsolute(io, "/proc/meminfo", .{ .mode = .read_only })) |file| {
            defer file.close(io);
            if (file.readPositionalAll(io, &storage, 0)) |count| {
                if (count < storage.len) {
                    const text = storage[0..count];
                    if (parseMeminfoField(text, "MemTotal")) |total_bytes| {
                        const avail = parseMeminfoField(text, "MemAvailable");
                        return .{
                            .total = total_bytes,
                            .available = if (avail) |a| @min(a, total_bytes) else null,
                        };
                    }
                }
            } else |_| {}
        } else |_| {}
        const fallback_total = std.process.totalSystemMemory() catch 0;
        return .{ .total = fallback_total, .available = null };
    }
    if (comptime builtin.os.tag == .macos) {
        const total = std.process.totalSystemMemory() catch 0;
        return .{ .total = total, .available = null };
    }
    return .{ .total = 0, .available = null };
}

fn hostCpuDeviceName() gpu_abi.DeviceName {
    if (comptime builtin.os.tag == .linux) {
        var cpuinfo_buf: [4096]u8 = undefined;
        if (readLinuxCpuModel(&cpuinfo_buf)) |model| {
            return gpu_abi.DeviceName.initSanitized(model);
        }
    } else if (comptime builtin.os.tag == .macos) {
        var brand_buf: [gpu_abi.max_device_name_bytes]u8 = undefined;
        if (readDarwinCpuBrand(&brand_buf)) |brand| {
            return gpu_abi.DeviceName.initSanitized(brand);
        }
    }
    return gpu_abi.DeviceName.init("native-cpu");
}

pub fn enumerateCpuDevices(out: []gpu_abi.DeviceDescriptor) DeviceEnumeration {
    if (out.len == 0) return .{ .written = 0, .total = 1 };
    const mem = queryHostMemory();
    const caps: gpu_core.BackendCapabilities = .{
        .identity = .{
            .backend = .cpu,
            .family = .native_cpu,
            .name = "native-cpu",
        },
        .memory = .{
            .max_storage_binding_bytes = std.math.maxInt(usize),
            .min_buffer_alignment = 1,
            .host_visible_device_memory = true,
            .unified_memory = true,
        },
        .threadgroup = .{
            .max_threads = 1024,
            .max_blocks = .{ std.math.maxInt(u32), std.math.maxInt(u32), std.math.maxInt(u32) },
            .max_threads_per_dim = .{ 1024, 1024, 1024 },
            .max_grid_per_dim = .{ std.math.maxInt(u32), std.math.maxInt(u32), std.math.maxInt(u32) },
        },
        .dtypes = gpu_abi.DTypeSet.init(
            &.{ .i1, .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64, .f32, .f64 },
        ),
        .layouts = .{
            .row_major = true,
            .compact_strides = true,
            .broadcast_strides = true,
        },
        .runtime = .{
            .driver_loaded = true,
            .device_context = false,
            .streams = false,
            .events = false,
        },
        .artifact_formats = gpu_abi.ArtifactFormatSet.init(&.{ .cpu_machine_code, .cpu_object }),
    };
    const profile = caps.targetProfile(.cpu_object, .exact) catch gpu_abi.TargetProfile.offline(.cpu, .cpu_object);
    out[0] = .{
        .backend_kind = .cpu,
        .ordinal = 0,
        .target_profile = profile,
        .memory_kind = .host_shared,
        .total_memory_bytes = mem.total,
        .available_memory_bytes = mem.available,
        .direct_submission = false,
        .device_name = hostCpuDeviceName(),
    };
    return .{ .written = 1, .total = 1 };
}

pub fn enumerateDevices(out: []gpu_abi.DeviceDescriptor) DeviceEnumeration {
    return enumerateDevicesWith(out, .{});
}

pub fn enumerateDevicesWith(
    out: []gpu_abi.DeviceDescriptor,
    options: EnumerateOptions,
) DeviceEnumeration {
    if (comptime !build_options.native_backend_modules) return .{};

    var result: DeviceEnumeration = .{};
    var broker_cuda = false;
    var broker_vulkan = false;

    if (options.include_cuda) {
        if (native.cuda.resolvedEnumerationMode(.auto)) |mode| {
            switch (mode) {
                .direct => result.append(native.cuda.enumerateDirectDevices(out[result.written..])),
                .driver => result.append(native.cuda.enumerateDriverDevices(out[result.written..])),
                .broker => broker_cuda = options.allow_broker,
                .auto => {
                    const direct_res = native.cuda.enumerateDirectDevices(out[result.written..]);
                    if (direct_res.total != 0) {
                        result.append(direct_res);
                    } else if (comptime builtin.link_libc) {
                        result.append(native.cuda.enumerateDriverDevices(out[result.written..]));
                    } else if (comptime builtin.os.tag == .linux) {
                        broker_cuda = options.allow_broker;
                    }
                },
            }
        }
    }

    if (options.include_metal) {
        result.append(native.metal.enumerateDevices(out[result.written..]));
    }

    if (options.include_vulkan) {
        if (comptime builtin.link_libc) {
            result.append(native.vulkan.enumerateNativeDevices(out[result.written..]));
        } else if (comptime builtin.os.tag == .linux) {
            broker_vulkan = options.allow_broker;
        }
    }

    if (broker_cuda or broker_vulkan) {
        result.append(native.broker.enumerateDevicesFiltered(.{
            .cuda = broker_cuda,
            .vulkan = broker_vulkan,
        }, out[result.written..]));
    }

    if (options.include_cpu) {
        result.append(enumerateCpuDevices(out[result.written..]));
    }

    return result;
}
