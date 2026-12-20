const std = @import("std");
const accy = @import("accy");
const choir = @import("choir");
const gpu_abi = @import("gpu_abi");
const signature = @import("signature.zig");
const numeric_profile = @import("numeric_profile.zig");

pub const Source = enum(u32) { cpu = 0, cuda = 1, recording = 2, metal = 3 };

pub const Device = struct {
    selected_ordinal: i32,
    handle: i32,
    name: [256]u8 = @splat(0),
    name_len: u32,
    major: i32,
    minor: i32,

    pub fn capture(ordinal: i32, handle: i32, name: []const u8, major: i32, minor: i32) Device {
        std.debug.assert(name.len < 256);
        var result: Device = .{ .selected_ordinal = ordinal, .handle = handle, .name_len = @intCast(name.len), .major = major, .minor = minor };
        @memcpy(result.name[0..name.len], name);
        return result;
    }
};

pub const Info = struct {
    source: Source,
    numeric_profile: numeric_profile.Canonical,
    backend_kind: choir.passes.CauseName,
    semantic_fingerprint: u64,
    compiled_fingerprint: u64,
    kernel_count: u64,
    content_entries: [32]u8,
    loaded_objects: [32]u8,
    entry_preview: ?choir.passes.CauseText,
    draw_sites: u32,
    random_profile: u32,
    weight_mode: signature.Mode,
    math_tier: gpu_abi.MathTier,
    device: ?Device,

    pub fn capture(loaded: *const accy.executable.fragment.LoadedFragment, source: Source, semantic: u64, draw_sites: u32, random_profile: u32, weights: signature.Mode, tier: gpu_abi.MathTier, device: ?Device, numeric: numeric_profile.Canonical) !Info {
        return captureMulti(&.{loaded}, source, semantic, draw_sites, random_profile, weights, tier, device, numeric);
    }

    pub fn captureMulti(loaded_list: []const *const accy.executable.fragment.LoadedFragment, source: Source, semantic: u64, draw_sites: u32, random_profile: u32, weights: signature.Mode, tier: gpu_abi.MathTier, device: ?Device, numeric: numeric_profile.Canonical) !Info {
        std.debug.assert((source == .cuda) == (device != null));
        if (loaded_list.len == 0) return error.ArtifactBackendIdentityUnavailable;
        const kind = loaded_list[0].backendHandle().kind orelse return error.ArtifactBackendIdentityUnavailable;
        var content = std.crypto.hash.sha2.Sha256.init(.{});
        content.update("reppl-accy-artifact-content-v1");
        var objects = std.crypto.hash.sha2.Sha256.init(.{});
        objects.update("reppl-accy-loaded-objects-v1");
        var total_kernels: u64 = 0;
        var compiled_fp: u64 = 0;
        var entry_preview: ?choir.passes.CauseText = null;
        for (loaded_list, 0..) |loaded, idx| {
            total_kernels += loaded.kernelCount();
            if (idx == 0) {
                compiled_fp = loaded.compiledFingerprint();
            } else {
                var fp_hash = std.hash.Wyhash.init(compiled_fp);
                var fp_bytes: [8]u8 = undefined;
                std.mem.writeInt(u64, &fp_bytes, loaded.compiledFingerprint(), .little);
                fp_hash.update(&fp_bytes);
                compiled_fp = fp_hash.final();
            }
            for (loaded.artifactPlan().kernels.items) |kernel| {
                if (entry_preview == null) entry_preview = .of(kernel.artifact.entry_name);
                var payload = std.crypto.hash.sha2.Sha256.init(.{});
                switch (kernel.artifact.payload) {
                    .bytes, .text => |bytes| payload.update(bytes),
                    .words_u32 => |words| for (words) |word| {
                        var encoded: [4]u8 = undefined;
                        std.mem.writeInt(u32, &encoded, word, .little);
                        payload.update(&encoded);
                    },
                    .none, .external => return error.ArtifactContentUnavailable,
                }
                var payload_digest: [32]u8 = undefined;
                payload.final(&payload_digest);
                var length: [8]u8 = undefined;
                std.mem.writeInt(u64, &length, kernel.artifact.entry_name.len, .little);
                content.update(&length);
                content.update(kernel.artifact.entry_name);
                content.update(&payload_digest);
            }
            for (loaded.loadedKernels()) |kernel| {
                var id: [8]u8 = undefined;
                std.mem.writeInt(u64, &id, kernel.loaded_artifact.id, .little);
                objects.update(&id);
                const format = [_]u8{@backingInt(kernel.loaded_artifact.format)};
                objects.update(&format);
            }
        }
        var result: Info = .{
            .source = source,
            .numeric_profile = numeric,
            .backend_kind = .of(@tagName(kind)),
            .semantic_fingerprint = semantic,
            .compiled_fingerprint = compiled_fp,
            .kernel_count = total_kernels,
            .content_entries = undefined,
            .loaded_objects = undefined,
            .entry_preview = entry_preview,
            .draw_sites = draw_sites,
            .random_profile = random_profile,
            .weight_mode = weights,
            .math_tier = tier,
            .device = device,
        };
        content.final(&result.content_entries);
        objects.final(&result.loaded_objects);
        return result;
    }
};

pub const Record = extern struct {
    present: u32 = 0,
    source: u32 = 0,
    semantic_fingerprint: u64 = 0,
    compiled_fingerprint: u64 = 0,
    kernel_count: u64 = 0,
    draw_sites: u32 = 0,
    random_profile: u32 = 0,
    weight_mode: u32 = 0,
    math_tier: u32 = 0,
    content_entries: [32]u8 = @splat(0),
    loaded_objects: [32]u8 = @splat(0),
    backend_kind_len: u32 = 0,
    backend_kind_truncated: u32 = 0,
    backend_kind: [65]u8 = @splat(0),
    entry_present: u32 = 0,
    entry_len: u32 = 0,
    entry_truncated: u32 = 0,
    entry: [193]u8 = @splat(0),
    device_present: u32 = 0,
    selected_ordinal: i32 = 0,
    device_handle: i32 = 0,
    major: i32 = 0,
    minor: i32 = 0,
    device_name_len: u32 = 0,
    device_name: [256]u8 = @splat(0),
    queried_handle: u64 = 0,
    numeric_profile: numeric_profile.Canonical = @splat(0),

    pub fn of(handle: u64, value: ?Info) Record {
        const info = value orelse return .{ .queried_handle = handle };
        var result: Record = .{
            .present = 1,
            .source = @backingInt(info.source),
            .semantic_fingerprint = info.semantic_fingerprint,
            .compiled_fingerprint = info.compiled_fingerprint,
            .kernel_count = info.kernel_count,
            .draw_sites = info.draw_sites,
            .random_profile = info.random_profile,
            .weight_mode = @backingInt(info.weight_mode),
            .math_tier = @backingInt(info.math_tier),
            .content_entries = info.content_entries,
            .loaded_objects = info.loaded_objects,
            .backend_kind_len = info.backend_kind.len,
            .backend_kind_truncated = @intFromBool(info.backend_kind.truncated),
            .queried_handle = handle,
            .numeric_profile = info.numeric_profile,
        };
        @memcpy(result.backend_kind[0..info.backend_kind.len], info.backend_kind.bytes[0..info.backend_kind.len]);
        if (info.entry_preview) |entry| {
            result.entry_present = 1;
            result.entry_len = entry.len;
            result.entry_truncated = @intFromBool(entry.truncated);
            @memcpy(result.entry[0..entry.len], entry.bytes[0..entry.len]);
        }
        if (info.device) |device| {
            result.device_present = 1;
            result.selected_ordinal = device.selected_ordinal;
            result.device_handle = device.handle;
            result.major = device.major;
            result.minor = device.minor;
            result.device_name_len = device.name_len;
            result.device_name = device.name;
        }
        return result;
    }
};
