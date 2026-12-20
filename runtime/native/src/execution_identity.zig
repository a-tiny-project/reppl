const std = @import("std");
const choir = @import("choir");
const coremath = @import("coremath");
const conversion = @import("conversion.zig");
const artifact_data = @import("artifact_data.zig");

const Arithmetic = choir.ir.interfaces.effects.ArithmeticPolicy;

pub fn Bytes(comptime length: usize) type {
    return struct {
        bytes: [length]u8,

        pub fn of(value: [length]u8) @This() {
            return .{ .bytes = value };
        }

        pub fn jsonStringify(self: @This(), json: *std.json.Stringify) std.Io.Writer.Error!void {
            try json.beginArray();
            for (self.bytes) |byte| try json.write(byte);
            try json.endArray();
        }
    };
}

pub const Digest = Bytes(32);

pub const Scalar = struct {
    contract: []const u8 = "church-scalar-binary64-word64/v1",
    reduction: []const u8 = "church-source-reduction/v1",
    reduction_partials: u64 = conversion.reduction_partials,
    options: conversion.Options,
    arithmetic: Bytes(Arithmetic.canonical_len),
    math_commit: []const u8 = coremath.commit,

    pub fn capture(options: conversion.Options, arithmetic: Arithmetic) Scalar {
        return .{ .options = options, .arithmetic = Bytes(Arithmetic.canonical_len).of(arithmetic.canonicalBytes()) };
    }
};

pub const Artifact = struct {
    source: artifact_data.Source,
    numeric_profile: Bytes(@import("numeric_profile.zig").canonical_len),
    draw_sites: u32,
    semantic_fingerprint: u64,
    compiled_fingerprint: u64,
    content_entries: Digest,
    device: ?artifact_data.Device,

    pub fn of(info: artifact_data.Info) Artifact {
        return .{
            .source = info.source,
            .numeric_profile = Bytes(@import("numeric_profile.zig").canonical_len).of(info.numeric_profile),
            .draw_sites = info.draw_sites,
            .semantic_fingerprint = info.semantic_fingerprint,
            .compiled_fingerprint = info.compiled_fingerprint,
            .content_entries = Digest.of(info.content_entries),
            .device = info.device,
        };
    }
};

pub const Observation = struct {
    schema: []const u8 = "reppl-execution-observation/1",
    route: enum { scalar, accy },
    backend: []const u8,
    architecture: ?[]const u8 = null,
    draw_protocol: @import("lanes.zig").RandomProfile,
    source_sha256: Digest,
    scalar: ?Scalar = null,
    observed_profile: ?Artifact = null,
};
