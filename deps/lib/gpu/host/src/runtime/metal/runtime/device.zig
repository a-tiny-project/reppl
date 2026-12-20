const std = @import("std");
const sys = @import("sys");

const runtime = @import("root.zig");
const Allocator = std.mem.Allocator;
const dispatch = sys.apple.dispatch;
const foundation = sys.apple.foundation;
const metal = sys.apple.metal;
const objc = sys.apple.objc;

const native_available = metal.available;

pub const LibrarySource = union(enum) {
    msl: []const u8,
    metallib: []const u8,
};

pub const SequenceDispatch = struct {
    kernel: runtime.LoadedKernel,
    buffers: []const runtime.DeviceBuffer,
    scalars: []const runtime.ScalarArgument,
    grid: [3]u32,
    threadgroup: [3]u32,
};

pub const CompileLog = struct {
    bytes: [2048]u8 = undefined,
    len: usize = 0,

    pub fn text(self: *const CompileLog) []const u8 {
        return self.bytes[0..self.len];
    }

    fn record(self: *CompileLog, native_error: ?foundation.Error) void {
        self.len = 0;
        const described = native_error orelse return;
        const description = foundation.errorDescription(described) orelse return;
        const bytes = std.mem.span(foundation.utf8(description) orelse return);
        self.len = @min(bytes.len, self.bytes.len);
        @memcpy(self.bytes[0..self.len], bytes[0..self.len]);
    }
};

pub const MipSamplerKey = struct {
    filter: metal.SamplerFilter,
    address: metal.SamplerAddressMode,
    mip: metal.SamplerMipFilter,
    anisotropy: u32,
};

pub const BinaryArchiveStats = struct {
    hits: u64 = 0,
    misses: u64 = 0,
    stores: u64 = 0,
    corrupt_fallbacks: u64 = 0,
};

const MipSampler = struct {
    key: MipSamplerKey,
    state: metal.SamplerState,
};

const max_mip_samplers = 16;
const min_scratch_bytes: usize = 64 * 1024;
const max_scratch_bytes: usize = 2 * 1024 * 1024;
const binary_archive_key_version = "tiny-metal-binarchive-v1";

const RectCopyArgs = extern struct {
    src_x: u32,
    src_y: u32,
    src_stride: u32,
    dst_x: u32,
    dst_y: u32,
    dst_stride: u32,
    width: u32,
    height: u32,
};

const rect_copy_msl =
    \\#include <metal_stdlib>
    \\using namespace metal;
    \\struct RectCopyArgs {
    \\    uint src_x, src_y, src_stride, dst_x, dst_y, dst_stride, width, height;
    \\};
    \\kernel void rect_copy_2d(
    \\    device uint* dst [[buffer(0)]],
    \\    const device uint* src [[buffer(1)]],
    \\    constant RectCopyArgs& args [[buffer(2)]],
    \\    uint2 gid [[thread_position_in_grid]])
    \\{
    \\    if (gid.x >= args.width || gid.y >= args.height) return;
    \\    dst[(args.dst_y + gid.y) * args.dst_stride + (args.dst_x + gid.x)] =
    \\        src[(args.src_y + gid.y) * args.src_stride + (args.src_x + gid.x)];
    \\}
    \\
;

pub const Runtime = struct {
    allocator: Allocator,
    device: metal.Device,
    max_storage_binding_bytes: ?u64 = null,
    default_stream: ?*runtime.Stream = null,
    live_streams: std.AutoHashMapUnmanaged(*runtime.Stream, void) = .{},
    live_events: std.AutoHashMapUnmanaged(*runtime.Event, void) = .{},
    compile_log: CompileLog = .{},
    math_setting: ?metal.MathSetting = null,
    samplers: [2][2]?metal.SamplerState = @splat(@splat(null)),
    mip_samplers: [max_mip_samplers]MipSampler = undefined,
    mip_sampler_count: usize = 0,
    binary_archive_cache_dir: ?[]u8 = null,
    binary_archive_stats: BinaryArchiveStats = .{},
    binary_archive_tmp_seq: std.atomic.Value(u64) = .init(0),
    scratch_buffer: ?metal.Buffer = null,
    scratch_byte_size: usize = 0,
    rect_copy_kernel: ?runtime.LoadedKernel = null,
    completed: ?*runtime.CompletedShared = null,

    pub fn init(allocator: Allocator) runtime.Error!Runtime {
        if (comptime !native_available) return error.UnsupportedPlatform;

        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const device = metal.systemDefaultDeviceDynamic() orelse return error.DeviceUnavailable;
        errdefer objc.release(device);
        const queue = metal.newCommandQueue(device) orelse return error.RuntimeUnavailable;
        objc.release(queue);
        return .{
            .allocator = allocator,
            .device = device,
            .max_storage_binding_bytes = metal.maxBufferLength(device),
        };
    }

    pub fn deinit(self: *Runtime) void {
        if (self.binary_archive_cache_dir) |dir| {
            self.allocator.free(dir);
            self.binary_archive_cache_dir = null;
        }
        if (comptime !native_available) return;
        if (self.scratch_buffer) |scratch| {
            objc.release(scratch);
            self.scratch_buffer = null;
            self.scratch_byte_size = 0;
        }
        if (self.rect_copy_kernel) |*kernel| {
            kernel.deinit();
            self.rect_copy_kernel = null;
        }
        var event_it = self.live_events.keyIterator();
        while (event_it.next()) |event| {
            event.*.deinit();
            self.allocator.destroy(event.*);
        }
        self.live_events.deinit(self.allocator);
        var stream_it = self.live_streams.keyIterator();
        while (stream_it.next()) |stream| {
            stream.*.deinit();
            self.allocator.destroy(stream.*);
        }
        self.live_streams.deinit(self.allocator);
        for (self.samplers) |row| for (row) |entry| if (entry) |owned| objc.release(owned);
        for (self.mip_samplers[0..self.mip_sampler_count]) |entry| objc.release(entry.state);
        if (self.default_stream) |stream| {
            stream.deinit();
            self.allocator.destroy(stream);
        }
        if (self.completed) |completed| {
            completed.deactivate();
            completed.drainPendingBounded(200);
            completed.release();
            self.completed = null;
        }
        objc.release(self.device);
        self.* = undefined;
    }

    pub fn observeCommandBuffer(self: *Runtime, command_buffer: metal.CommandBuffer) void {
        if (comptime !native_available) return;
        if (!sys.thread.observe.isActive()) return;
        const completed = self.completed orelse blk: {
            const created = runtime.CompletedShared.create(sys.allocator.observerControlAllocator()) catch return;
            self.completed = created;
            break :blk created;
        };
        completed.attach(command_buffer);
    }

    pub fn setBinaryArchiveCacheDir(self: *Runtime, dir: ?[]const u8) runtime.Error!void {
        if (self.binary_archive_cache_dir) |existing| {
            self.allocator.free(existing);
            self.binary_archive_cache_dir = null;
        }
        if (dir) |path| {
            if (path.len == 0) return;
            self.binary_archive_cache_dir = self.allocator.dupe(u8, path) catch return error.OutOfMemory;
        }
    }

    pub fn loadMsl(
        self: *Runtime,
        source: []const u8,
        entry_name: []const u8,
        argument_count: u32,
    ) runtime.Error!runtime.LoadedKernel {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (source.len == 0 or entry_name.len == 0) return error.InvalidArtifact;

        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const entry_string = foundation.stringFromBytes(entry_name) orelse return error.InvalidArtifact;
        defer objc.release(entry_string);
        const library = try self.newLibrary(.{ .msl = source });
        defer objc.release(library);
        return self.createCachedComputeKernel(library, "msl", source, entry_name, entry_string, argument_count);
    }

    pub fn newLibrary(self: *Runtime, source: LibrarySource) runtime.Error!metal.Library {
        if (comptime !native_available) return error.UnsupportedPlatform;
        var compile_error: ?foundation.Error = null;
        switch (source) {
            .msl => |text| {
                if (text.len == 0) return error.InvalidArtifact;
                const source_string = foundation.stringFromBytes(text) orelse return error.InvalidArtifact;
                defer objc.release(source_string);
                var setting: metal.MathSetting = undefined;
                const options = metal.newSafeCompileOptions(&setting) orelse return error.RuntimeUnavailable;
                defer objc.release(options);
                self.math_setting = setting;
                return metal.newLibraryWithSource(self.device, source_string, options, &compile_error) orelse {
                    self.compile_log.record(compile_error);
                    return error.CompilationFailed;
                };
            },
            .metallib => |bytes| {
                if (bytes.len == 0) return error.InvalidArtifact;
                const library_data = dispatch.copiedData(bytes) orelse return error.OutOfMemory;
                defer dispatch.release(library_data);
                return metal.newLibraryWithData(self.device, library_data, &compile_error) orelse {
                    self.compile_log.record(compile_error);
                    return error.CompilationFailed;
                };
            },
        }
    }

    pub fn recordCompileError(self: *Runtime, native_error: ?foundation.Error) void {
        self.compile_log.record(native_error);
    }

    pub fn mipSampler(self: *Runtime, key: MipSamplerKey) runtime.Error!metal.SamplerState {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (key.mip == .not_mipmapped and key.anisotropy == 1) return self.sampler(key.filter, key.address);
        for (self.mip_samplers[0..self.mip_sampler_count]) |entry| {
            if (std.meta.eql(entry.key, key)) return entry.state;
        }
        if (self.mip_sampler_count == max_mip_samplers) return error.OutOfMemory;
        const created = metal.newSamplerStateMipmapped(self.device, key.filter, key.address, key.mip, key.anisotropy) orelse
            return error.OutOfMemory;
        self.mip_samplers[self.mip_sampler_count] = .{ .key = key, .state = created };
        self.mip_sampler_count += 1;
        return created;
    }

    pub fn sampler(self: *Runtime, filter: metal.SamplerFilter, address: metal.SamplerAddressMode) runtime.Error!metal.SamplerState {
        if (comptime !native_available) return error.UnsupportedPlatform;
        const slot = &self.samplers[@intFromBool(filter == .linear)][@intFromBool(address == .repeat)];
        if (slot.*) |existing| return existing;
        const created = metal.newSamplerState(self.device, filter, address) orelse return error.OutOfMemory;
        slot.* = created;
        return created;
    }

    pub fn loadMetallib(
        self: *Runtime,
        bytes: []const u8,
        entry_name: []const u8,
        argument_count: u32,
    ) runtime.Error!runtime.LoadedKernel {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (bytes.len == 0 or entry_name.len == 0) return error.InvalidArtifact;

        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const entry_string = foundation.stringFromBytes(entry_name) orelse return error.InvalidArtifact;
        defer objc.release(entry_string);
        const library = try self.newLibrary(.{ .metallib = bytes });
        defer objc.release(library);
        return self.createCachedComputeKernel(library, "metallib", bytes, entry_name, entry_string, argument_count);
    }

    fn createCachedComputeKernel(
        self: *Runtime,
        library: metal.Library,
        source_kind: []const u8,
        source: []const u8,
        entry_name: []const u8,
        entry_string: foundation.String,
        argument_count: u32,
    ) runtime.Error!runtime.LoadedKernel {
        if (comptime !native_available) return error.UnsupportedPlatform;
        const function = metal.newFunction(library, entry_string) orelse return error.CompilationFailed;
        defer objc.release(function);

        const device_name_bytes = if (metal.deviceName(self.device)) |name|
            if (foundation.utf8(name)) |ptr| std.mem.span(ptr) else ""
        else
            "";
        const os_version_bytes = if (metal.operatingSystemVersionString()) |ver|
            if (foundation.utf8(ver)) |ptr| std.mem.span(ptr) else ""
        else
            "";
        const setting = self.math_setting orelse metal.detectMathSetting();
        const key_hex = computeBinaryArchiveKey(source_kind, source, entry_name, device_name_bytes, os_version_bytes, setting);

        const uid: u32 = @intCast(sys.process.currentUserId() catch 0);
        const cache_dir = resolveBinaryArchiveCacheDir(
            self.allocator,
            self.binary_archive_cache_dir,
            sys.env.get("HOME"),
            sys.env.get("XDG_CACHE_HOME"),
            sys.env.get("TMPDIR"),
            uid,
        );
        defer if (cache_dir) |dir| self.allocator.free(dir);

        const cache_path = if (cache_dir) |dir|
            std.fmt.allocPrint(self.allocator, "{s}/{s}.binarchive", .{ dir, key_hex }) catch null
        else
            null;
        defer if (cache_path) |path| self.allocator.free(path);

        if (cache_path) |path| {
            if (sys.fs.exists(path)) {
                var archive_error: ?foundation.Error = null;
                if (metal.newBinaryArchive(self.device, path, &archive_error)) |archive| {
                    defer objc.release(archive);
                    if (metal.newComputePipelineDescriptor(function, archive)) |descriptor| {
                        defer objc.release(descriptor);
                        var hit_error: ?foundation.Error = null;
                        if (metal.newComputePipelineStateWithDescriptor(
                            self.device,
                            descriptor,
                            metal.pipeline_option_fail_on_binary_archive_miss,
                            &hit_error,
                        )) |pipeline| {
                            self.binary_archive_stats.hits += 1;
                            return .{
                                .pipeline = pipeline,
                                .argument_count = argument_count,
                            };
                        }
                    }
                    self.binary_archive_stats.corrupt_fallbacks += 1;
                } else {
                    self.binary_archive_stats.corrupt_fallbacks += 1;
                    sys.fs.deleteFile(path) catch {};
                }
            }
        }

        const descriptor = metal.newComputePipelineDescriptor(function, null);
        defer if (descriptor) |desc| objc.release(desc);

        var built_archive: ?metal.BinaryArchive = null;
        defer if (built_archive) |arch| objc.release(arch);
        var built_pipeline: ?metal.ComputePipelineState = null;

        if (descriptor) |desc| {
            if (cache_dir != null and cache_path != null) {
                var archive_error: ?foundation.Error = null;
                if (metal.newBinaryArchive(self.device, null, &archive_error)) |archive| {
                    if (metal.addComputePipelineFunctions(archive, desc, &archive_error)) {
                        built_archive = archive;
                        if (metal.newComputePipelineDescriptor(function, archive)) |arch_desc| {
                            defer objc.release(arch_desc);
                            var arch_pipe_err: ?foundation.Error = null;
                            built_pipeline = metal.newComputePipelineStateWithDescriptor(
                                self.device,
                                arch_desc,
                                metal.pipeline_option_none,
                                &arch_pipe_err,
                            );
                        }
                    } else {
                        objc.release(archive);
                    }
                }
            }
        }

        var pipeline_error: ?foundation.Error = null;
        const built = built_pipeline orelse blk: {
            const fallback = if (descriptor) |desc|
                metal.newComputePipelineStateWithDescriptor(
                    self.device,
                    desc,
                    metal.pipeline_option_none,
                    &pipeline_error,
                )
            else
                metal.newComputePipelineState(self.device, function, &pipeline_error);
            break :blk fallback orelse {
                self.compile_log.record(pipeline_error);
                return error.CompilationFailed;
            };
        };
        self.binary_archive_stats.misses += 1;

        if (built_archive) |archive| {
            if (cache_dir) |dir| {
                if (cache_path) |path| {
                    self.serializeBinaryArchiveBestEffort(archive, dir, path, &key_hex);
                }
            }
        }
        return .{
            .pipeline = built,
            .argument_count = argument_count,
        };
    }

    fn serializeBinaryArchiveBestEffort(
        self: *Runtime,
        archive: metal.BinaryArchive,
        cache_dir: []const u8,
        cache_path: []const u8,
        key_hex: *const [64]u8,
    ) void {
        if (comptime !native_available) return;
        sys.fs.createDirPath(cache_dir) catch return;
        var archive_error: ?foundation.Error = null;
        const pid = sys.process.currentProcessId() catch 0;
        const seq = self.binary_archive_tmp_seq.fetchAdd(1, .monotonic);
        const tmp_path = std.fmt.allocPrint(
            self.allocator,
            "{s}/{s}.binarchive.tmp.{d}.{d}",
            .{ cache_dir, key_hex.*, pid, seq },
        ) catch return;
        defer self.allocator.free(tmp_path);
        if (!metal.serializeBinaryArchive(archive, tmp_path, &archive_error)) {
            sys.fs.deleteFile(tmp_path) catch {};
            return;
        }
        sys.fs.rename(tmp_path, cache_path) catch {
            sys.fs.deleteFile(tmp_path) catch {};
            return;
        };
        self.binary_archive_stats.stores += 1;
    }

    pub fn ensureScratchBuffer(
        self: *Runtime,
        desired_bytes: usize,
        min_unit_bytes: usize,
    ) runtime.Error!metal.Buffer {
        if (comptime !native_available) return error.UnsupportedPlatform;
        const capped = @min(@max(desired_bytes, min_scratch_bytes), max_scratch_bytes);
        const target = @max(capped, min_unit_bytes);
        if (self.scratch_buffer) |existing| {
            if (self.scratch_byte_size >= target) return existing;
        }
        const created = metal.newBuffer(self.device, target) orelse return error.OutOfMemory;
        if (self.scratch_buffer) |previous| objc.release(previous);
        self.scratch_buffer = created;
        self.scratch_byte_size = target;
        return created;
    }

    pub fn encodeBufferCopy(
        self: *Runtime,
        command_buffer: metal.CommandBuffer,
        src: metal.Buffer,
        src_offset: u64,
        dst: metal.Buffer,
        dst_offset: u64,
        byte_size: u64,
    ) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (byte_size == 0) return;
        if (src == dst and src_offset == dst_offset) return;
        const overlaps = src == dst and
            src_offset < dst_offset + byte_size and
            dst_offset < src_offset + byte_size;
        if (!overlaps) {
            const blit = metal.blitCommandEncoder(command_buffer) orelse return error.LaunchFailed;
            metal.copyBufferToBuffer(blit, src, src_offset, dst, dst_offset, byte_size);
            metal.endBlitEncoding(blit);
            return;
        }
        const desired: usize = @intCast(@min(byte_size, max_scratch_bytes));
        const scratch = try self.ensureScratchBuffer(desired, min_scratch_bytes);
        const chunk_cap: u64 = self.scratch_byte_size;
        if (dst_offset < src_offset) {
            var offset: u64 = 0;
            while (offset < byte_size) {
                const len = @min(byte_size - offset, chunk_cap);
                const to_scratch = metal.blitCommandEncoder(command_buffer) orelse return error.LaunchFailed;
                metal.copyBufferToBuffer(to_scratch, src, src_offset + offset, scratch, 0, len);
                metal.endBlitEncoding(to_scratch);
                const from_scratch = metal.blitCommandEncoder(command_buffer) orelse return error.LaunchFailed;
                metal.copyBufferToBuffer(from_scratch, scratch, 0, dst, dst_offset + offset, len);
                metal.endBlitEncoding(from_scratch);
                offset += len;
            }
        } else {
            var remaining = byte_size;
            while (remaining > 0) {
                const len = @min(remaining, chunk_cap);
                const offset = remaining - len;
                const to_scratch = metal.blitCommandEncoder(command_buffer) orelse return error.LaunchFailed;
                metal.copyBufferToBuffer(to_scratch, src, src_offset + offset, scratch, 0, len);
                metal.endBlitEncoding(to_scratch);
                const from_scratch = metal.blitCommandEncoder(command_buffer) orelse return error.LaunchFailed;
                metal.copyBufferToBuffer(from_scratch, scratch, 0, dst, dst_offset + offset, len);
                metal.endBlitEncoding(from_scratch);
                remaining -= len;
            }
        }
    }

    fn ensureRectCopyKernel(self: *Runtime) ?metal.ComputePipelineState {
        if (comptime !native_available) return null;
        if (self.rect_copy_kernel) |kernel| return kernel.pipeline;
        const loaded = self.loadMsl(rect_copy_msl, "rect_copy_2d", 3) catch return null;
        self.rect_copy_kernel = loaded;
        return loaded.pipeline;
    }

    fn dispatchRectCopy2d(
        encoder: metal.ComputeCommandEncoder,
        dst: metal.Buffer,
        src: metal.Buffer,
        args: RectCopyArgs,
    ) void {
        metal.setBuffer(encoder, dst, 0, 0);
        metal.setBuffer(encoder, src, 0, 1);
        var copy_args = args;
        metal.setBytes(encoder, @ptrCast(&copy_args), @sizeOf(RectCopyArgs), 2);
        metal.dispatchThreadgroups(
            encoder,
            .{
                .width = (args.width + 15) / 16,
                .height = (args.height + 7) / 8,
                .depth = 1,
            },
            .{ .width = 16, .height = 8, .depth = 1 },
        );
    }

    pub fn encodeBufferRectCopy(
        self: *Runtime,
        command_buffer: metal.CommandBuffer,
        buffer: metal.Buffer,
        src_x: u32,
        src_y: u32,
        dst_x: u32,
        dst_y: u32,
        width: u32,
        height: u32,
        row_stride_pixels: u32,
    ) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (width == 0 or height == 0) return;
        if (src_x == dst_x and src_y == dst_y) return;
        const row_bytes: u64 = @as(u64, row_stride_pixels) * 4;
        const span_bytes: u64 = @as(u64, width) * 4;
        if (src_x == 0 and dst_x == 0 and width == row_stride_pixels) {
            return self.encodeBufferCopy(
                command_buffer,
                buffer,
                @as(u64, src_y) * row_bytes,
                buffer,
                @as(u64, dst_y) * row_bytes,
                @as(u64, height) * row_bytes,
            );
        }
        const span_usize = std.math.cast(usize, span_bytes) orelse return error.InvalidBuffer;
        const total_bytes = std.math.mul(u64, span_bytes, height) catch return error.InvalidBuffer;
        const non_overlapping =
            @as(u64, src_x) + width <= dst_x or
            @as(u64, dst_x) + width <= src_x or
            @as(u64, src_y) + height <= dst_y or
            @as(u64, dst_y) + height <= src_y;

        if (self.ensureRectCopyKernel()) |pipeline| {
            if (non_overlapping) {
                const encoder = metal.computeCommandEncoder(command_buffer) orelse return error.LaunchFailed;
                metal.setComputePipelineState(encoder, pipeline);
                dispatchRectCopy2d(encoder, buffer, buffer, .{
                    .src_x = src_x,
                    .src_y = src_y,
                    .src_stride = row_stride_pixels,
                    .dst_x = dst_x,
                    .dst_y = dst_y,
                    .dst_stride = row_stride_pixels,
                    .width = width,
                    .height = height,
                });
                metal.endEncoding(encoder);
                return;
            }
            const desired: usize = @intCast(@min(total_bytes, max_scratch_bytes));
            const scratch = try self.ensureScratchBuffer(desired, span_usize);
            const rows_per_chunk: u32 = @intCast(@max(@as(u64, 1), @min(@as(u64, height), self.scratch_byte_size / span_bytes)));
            const encoder = metal.computeCommandEncoder(command_buffer) orelse return error.LaunchFailed;
            metal.setComputePipelineState(encoder, pipeline);
            if (dst_y > src_y) {
                var remaining: u32 = height;
                while (remaining > 0) {
                    const count = @min(remaining, rows_per_chunk);
                    const start_row = remaining - count;
                    dispatchRectCopy2d(encoder, scratch, buffer, .{
                        .src_x = src_x,
                        .src_y = src_y + start_row,
                        .src_stride = row_stride_pixels,
                        .dst_x = 0,
                        .dst_y = 0,
                        .dst_stride = width,
                        .width = width,
                        .height = count,
                    });
                    dispatchRectCopy2d(encoder, buffer, scratch, .{
                        .src_x = 0,
                        .src_y = 0,
                        .src_stride = width,
                        .dst_x = dst_x,
                        .dst_y = dst_y + start_row,
                        .dst_stride = row_stride_pixels,
                        .width = width,
                        .height = count,
                    });
                    remaining -= count;
                }
            } else {
                var start_row: u32 = 0;
                while (start_row < height) {
                    const count = @min(height - start_row, rows_per_chunk);
                    dispatchRectCopy2d(encoder, scratch, buffer, .{
                        .src_x = src_x,
                        .src_y = src_y + start_row,
                        .src_stride = row_stride_pixels,
                        .dst_x = 0,
                        .dst_y = 0,
                        .dst_stride = width,
                        .width = width,
                        .height = count,
                    });
                    dispatchRectCopy2d(encoder, buffer, scratch, .{
                        .src_x = 0,
                        .src_y = 0,
                        .src_stride = width,
                        .dst_x = dst_x,
                        .dst_y = dst_y + start_row,
                        .dst_stride = row_stride_pixels,
                        .width = width,
                        .height = count,
                    });
                    start_row += count;
                }
            }
            metal.endEncoding(encoder);
            return;
        }

        const desired: usize = @intCast(@min(total_bytes, max_scratch_bytes));
        const scratch = try self.ensureScratchBuffer(desired, span_usize);
        const rows_per_chunk: u32 = @intCast(@max(@as(u64, 1), @min(@as(u64, height), self.scratch_byte_size / span_bytes)));
        if (dst_y > src_y) {
            var remaining: u32 = height;
            while (remaining > 0) {
                const count = @min(remaining, rows_per_chunk);
                const start_row = remaining - count;
                const to_scratch = metal.blitCommandEncoder(command_buffer) orelse return error.LaunchFailed;
                for (0..count) |i| {
                    const row = start_row + @as(u32, @intCast(i));
                    const src_off = @as(u64, src_y + row) * row_bytes + @as(u64, src_x) * 4;
                    metal.copyBufferToBuffer(to_scratch, buffer, src_off, scratch, @as(u64, i) * span_bytes, span_bytes);
                }
                metal.endBlitEncoding(to_scratch);
                const from_scratch = metal.blitCommandEncoder(command_buffer) orelse return error.LaunchFailed;
                for (0..count) |i| {
                    const row = start_row + @as(u32, @intCast(i));
                    const dst_off = @as(u64, dst_y + row) * row_bytes + @as(u64, dst_x) * 4;
                    metal.copyBufferToBuffer(from_scratch, scratch, @as(u64, i) * span_bytes, buffer, dst_off, span_bytes);
                }
                metal.endBlitEncoding(from_scratch);
                remaining -= count;
            }
        } else {
            var start_row: u32 = 0;
            while (start_row < height) {
                const count = @min(height - start_row, rows_per_chunk);
                const to_scratch = metal.blitCommandEncoder(command_buffer) orelse return error.LaunchFailed;
                for (0..count) |i| {
                    const row = start_row + @as(u32, @intCast(i));
                    const src_off = @as(u64, src_y + row) * row_bytes + @as(u64, src_x) * 4;
                    metal.copyBufferToBuffer(to_scratch, buffer, src_off, scratch, @as(u64, i) * span_bytes, span_bytes);
                }
                metal.endBlitEncoding(to_scratch);
                const from_scratch = metal.blitCommandEncoder(command_buffer) orelse return error.LaunchFailed;
                for (0..count) |i| {
                    const row = start_row + @as(u32, @intCast(i));
                    const dst_off = @as(u64, dst_y + row) * row_bytes + @as(u64, dst_x) * 4;
                    metal.copyBufferToBuffer(from_scratch, scratch, @as(u64, i) * span_bytes, buffer, dst_off, span_bytes);
                }
                metal.endBlitEncoding(from_scratch);
                start_row += count;
            }
        }
    }

    pub fn fillBuffer(self: *Runtime, buffer: *const runtime.DeviceBuffer, byte_size: usize, value: u8, stream: ?*runtime.Stream) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (byte_size == 0 or byte_size > buffer.byte_size) return error.InvalidBuffer;
        const target = stream orelse try self.defaultStream();
        if (target.failed) return error.LaunchFailed;
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const command_buffer = metal.commandBuffer(target.command_queue) orelse return error.LaunchFailed;
        const blit = metal.blitCommandEncoder(command_buffer) orelse return error.LaunchFailed;
        metal.fillBuffer(blit, buffer.buffer, .{ .location = 0, .length = byte_size }, value);
        metal.endBlitEncoding(blit);
        self.observeCommandBuffer(command_buffer);
        metal.commit(command_buffer);
        target.replaceLastCommandBuffer(command_buffer);
        if (stream == null) try target.synchronize();
    }

    pub fn copyBuffer(
        self: *Runtime,
        src: *const runtime.DeviceBuffer,
        src_offset: u64,
        dst: *const runtime.DeviceBuffer,
        dst_offset: u64,
        byte_size: u64,
    ) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (src_offset > src.byte_size or byte_size > src.byte_size - src_offset) return error.InvalidBuffer;
        if (dst_offset > dst.byte_size or byte_size > dst.byte_size - dst_offset) return error.InvalidBuffer;
        if (byte_size == 0) return;
        const stream = try self.defaultStream();
        if (stream.failed) return error.LaunchFailed;
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const command_buffer = metal.commandBuffer(stream.command_queue) orelse return error.LaunchFailed;
        try self.encodeBufferCopy(command_buffer, src.buffer, src_offset, dst.buffer, dst_offset, byte_size);
        metal.commit(command_buffer);
        stream.replaceLastCommandBuffer(command_buffer);
        try stream.synchronize();
    }

    pub fn allocBuffer(self: *Runtime, byte_size: usize) runtime.Error!runtime.DeviceBuffer {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (byte_size == 0) return error.InvalidBuffer;

        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const buffer = metal.newBuffer(self.device, byte_size) orelse return error.OutOfMemory;
        return .{
            .buffer = buffer,
            .byte_size = byte_size,
        };
    }

    pub fn launch(
        self: *Runtime,
        kernel: *runtime.LoadedKernel,
        buffers: []const *runtime.DeviceBuffer,
        scalars: []const runtime.ScalarArgument,
        stream: ?*runtime.Stream,
        wait_events: []const *runtime.Event,
        signal_event: ?*runtime.Event,
        grid: [3]u32,
        threadgroup: [3]u32,
    ) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        const argument_count = buffers.len + scalars.len;
        if (argument_count != kernel.argument_count) return error.InvalidBuffer;
        if (argument_count > runtime.max_kernel_arguments) return error.InvalidBuffer;
        if (wait_events.len > runtime.max_wait_events) return error.InvalidEvent;
        for (grid) |dimension| if (dimension == 0) return error.LaunchFailed;
        for (threadgroup) |dimension| if (dimension == 0) return error.LaunchFailed;
        for (wait_events) |event| if (!event.recorded) return error.InvalidEvent;

        const actual_stream = stream orelse try self.defaultStream();
        if (actual_stream.failed) return error.LaunchFailed;
        const synchronize_after_launch = stream == null and wait_events.len == 0 and signal_event == null;

        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const command_buffer = metal.commandBuffer(actual_stream.command_queue) orelse return error.LaunchFailed;
        for (wait_events) |event| {
            metal.encodeWaitForEvent(command_buffer, event.event, event.value);
        }
        const encoder = metal.computeCommandEncoder(command_buffer) orelse return error.LaunchFailed;
        metal.setComputePipelineState(encoder, kernel.pipeline);
        for (buffers, 0..) |buffer, index| {
            metal.setBuffer(encoder, buffer.buffer, 0, @intCast(index));
        }
        for (scalars, 0..) |*scalar, index| {
            metal.setBytes(
                encoder,
                @ptrCast(&scalar.bits),
                scalar.byteSize(),
                @intCast(buffers.len + index),
            );
        }
        metal.dispatchThreadgroups(
            encoder,
            sizeFromDimensions(grid),
            sizeFromDimensions(threadgroup),
        );
        metal.endEncoding(encoder);

        const signal_value = if (signal_event) |event| try event.reserveSignal() else null;
        if (signal_event) |event| {
            metal.encodeSignalEvent(command_buffer, event.event, signal_value.?);
        }
        self.observeCommandBuffer(command_buffer);
        metal.commit(command_buffer);

        actual_stream.replaceLastCommandBuffer(command_buffer);
        if (signal_event) |event| {
            event.value = signal_value.?;
            event.recorded = true;
            event.replaceCommandBuffer(command_buffer);
        }

        if (synchronize_after_launch) try actual_stream.synchronize();
    }

    pub fn launchSequence(
        self: *Runtime,
        dispatches: []const SequenceDispatch,
        stream: ?*runtime.Stream,
        wait_events: []const *runtime.Event,
        signal_event: ?*runtime.Event,
        failed_index: *?usize,
    ) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        std.debug.assert(dispatches.len > 0);
        failed_index.* = null;
        for (dispatches, 0..) |entry, index| {
            failed_index.* = index;
            if (entry.buffers.len + entry.scalars.len != entry.kernel.argument_count) return error.InvalidBuffer;
            for (entry.grid) |dimension| if (dimension == 0) return error.LaunchFailed;
            for (entry.threadgroup) |dimension| if (dimension == 0) return error.LaunchFailed;
        }
        failed_index.* = null;
        for (wait_events) |event| if (!event.recorded) return error.InvalidEvent;
        const actual_stream = stream orelse try self.defaultStream();
        if (actual_stream.failed) return error.LaunchFailed;
        const synchronize_after = stream == null and wait_events.len == 0 and signal_event == null;
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const command_buffer = metal.commandBuffer(actual_stream.command_queue) orelse return error.LaunchFailed;
        for (wait_events) |event| metal.encodeWaitForEvent(command_buffer, event.event, event.value);
        for (dispatches, 0..) |entry, index| {
            failed_index.* = index;
            const encoder = metal.computeCommandEncoder(command_buffer) orelse return error.LaunchFailed;
            metal.setComputePipelineState(encoder, entry.kernel.pipeline);
            for (entry.buffers, 0..) |buffer, i| metal.setBuffer(encoder, buffer.buffer, 0, @intCast(i));
            for (entry.scalars, 0..) |*scalar, i| metal.setBytes(
                encoder,
                @ptrCast(&scalar.bits),
                scalar.byteSize(),
                @intCast(entry.buffers.len + i),
            );
            metal.dispatchThreadgroups(encoder, sizeFromDimensions(entry.grid), sizeFromDimensions(entry.threadgroup));
            metal.endEncoding(encoder);
        }
        failed_index.* = null;
        const signal_value = if (signal_event) |event| try event.reserveSignal() else null;
        if (signal_event) |event| metal.encodeSignalEvent(command_buffer, event.event, signal_value.?);
        self.observeCommandBuffer(command_buffer);
        metal.commit(command_buffer);
        actual_stream.replaceLastCommandBuffer(command_buffer);
        if (signal_event) |event| {
            event.value = signal_value.?;
            event.recorded = true;
            event.replaceCommandBuffer(command_buffer);
        }
        if (synchronize_after) try actual_stream.synchronize();
    }

    pub fn synchronize(self: *Runtime) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (self.default_stream) |stream| try stream.synchronize();
        var stream_it = self.live_streams.keyIterator();
        while (stream_it.next()) |stream| try stream.*.synchronize();
    }

    pub fn defaultStream(self: *Runtime) runtime.Error!*runtime.Stream {
        if (comptime !native_available) return error.UnsupportedPlatform;
        if (self.default_stream) |stream| return stream;
        const stream = self.allocator.create(runtime.Stream) catch return error.OutOfMemory;
        errdefer self.allocator.destroy(stream);
        stream.* = try runtime.Stream.init(self.device);
        self.default_stream = stream;
        return stream;
    }

    pub fn createStream(self: *Runtime) runtime.Error!*runtime.Stream {
        if (comptime !native_available) return error.UnsupportedPlatform;
        const stream = self.allocator.create(runtime.Stream) catch return error.OutOfMemory;
        errdefer self.allocator.destroy(stream);
        stream.* = try runtime.Stream.init(self.device);
        errdefer stream.deinit();
        self.live_streams.put(self.allocator, stream, {}) catch return error.OutOfMemory;
        return stream;
    }

    pub fn destroyStream(self: *Runtime, stream: *runtime.Stream) void {
        if (self.live_streams.remove(stream)) {
            stream.deinit();
            self.allocator.destroy(stream);
        } else {
            std.debug.panic("metal.Runtime.destroyStream: unknown stream {*}", .{stream});
        }
    }

    pub fn createEvent(self: *Runtime) runtime.Error!*runtime.Event {
        if (comptime !native_available) return error.UnsupportedPlatform;
        const event = self.allocator.create(runtime.Event) catch return error.OutOfMemory;
        errdefer self.allocator.destroy(event);
        event.* = try runtime.Event.init(self.device);
        errdefer event.deinit();
        self.live_events.put(self.allocator, event, {}) catch return error.OutOfMemory;
        return event;
    }

    pub fn destroyEvent(self: *Runtime, event: *runtime.Event) void {
        if (self.live_events.remove(event)) {
            event.deinit();
            self.allocator.destroy(event);
        } else {
            std.debug.panic("metal.Runtime.destroyEvent: unknown event {*}", .{event});
        }
    }
};

pub fn computeBinaryArchiveKey(
    source_kind: []const u8,
    source: []const u8,
    entry_name: []const u8,
    device_name: []const u8,
    os_version: []const u8,
    math_setting: metal.MathSetting,
) [64]u8 {
    var hasher = std.crypto.hash.sha2.Sha256.init(.{});
    hashField(&hasher, binary_archive_key_version);
    hashField(&hasher, source_kind);
    hashField(&hasher, @tagName(math_setting));
    hashField(&hasher, device_name);
    hashField(&hasher, os_version);
    hashField(&hasher, entry_name);
    hashField(&hasher, source);
    const digest = hasher.finalResult();
    return std.fmt.bytesToHex(digest, .lower);
}

fn hashField(hasher: *std.crypto.hash.sha2.Sha256, bytes: []const u8) void {
    var len_buf: [8]u8 = undefined;
    std.mem.writeInt(u64, &len_buf, bytes.len, .little);
    hasher.update(&len_buf);
    hasher.update(bytes);
}

pub fn resolveBinaryArchiveCacheDir(
    allocator: Allocator,
    override: ?[]const u8,
    home: ?[]const u8,
    xdg_cache_home: ?[]const u8,
    tmpdir: ?[]const u8,
    uid: u32,
) ?[]u8 {
    if (override) |dir| if (dir.len > 0) return allocator.dupe(u8, dir) catch null;
    if (home) |dir| if (dir.len > 0) return std.fmt.allocPrint(allocator, "{s}/Library/Caches/tiny/gpu", .{dir}) catch null;
    if (xdg_cache_home) |dir| if (dir.len > 0) return std.fmt.allocPrint(allocator, "{s}/tiny/gpu", .{dir}) catch null;
    if (tmpdir) |dir| if (dir.len > 0) return std.fmt.allocPrint(allocator, "{s}/tiny-gpu-{d}", .{ dir, uid }) catch null;
    return null;
}

fn sizeFromDimensions(dimensions: [3]u32) metal.Size {
    return .{
        .width = dimensions[0],
        .height = dimensions[1],
        .depth = dimensions[2],
    };
}
