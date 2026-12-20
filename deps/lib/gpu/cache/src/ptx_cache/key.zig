const std = @import("std");

pub const domain_tag: []const u8 = "tiny.gpu.ptx_cache.cubin.v1";

pub const Digest = [32]u8;
pub const HexDigest = [64]u8;

pub const Inputs = struct {
    ptx: []const u8,
    sm_version: u32,
    compile_flags: []const []const u8 = &.{},
    compiler_identity: []const u8,
    domain: []const u8 = domain_tag,
};

pub fn compute(inputs: Inputs) Digest {
    var hasher = std.crypto.hash.sha2.Sha256.init(.{});
    updateSlice(&hasher, inputs.domain);
    var sm_bytes: [4]u8 = undefined;
    std.mem.writeInt(u32, &sm_bytes, inputs.sm_version, .little);
    hasher.update(&sm_bytes);
    updateSlice(&hasher, inputs.compiler_identity);
    updateU64(&hasher, inputs.compile_flags.len);
    for (inputs.compile_flags) |flag| {
        updateSlice(&hasher, flag);
    }
    updateSlice(&hasher, inputs.ptx);
    var out: Digest = undefined;
    hasher.final(&out);
    return out;
}

pub fn toHex(digest: Digest) HexDigest {
    const alphabet = "0123456789abcdef";
    var out: HexDigest = undefined;
    for (digest, 0..) |b, i| {
        out[i * 2] = alphabet[b >> 4];
        out[i * 2 + 1] = alphabet[b & 0x0f];
    }
    return out;
}

pub fn prefix(digest: Digest) u64 {
    return std.mem.readInt(u64, digest[0..8], .little);
}

pub fn eql(a: Digest, b: Digest) bool {
    return std.mem.eql(u8, &a, &b);
}

fn updateU64(hasher: *std.crypto.hash.sha2.Sha256, value: u64) void {
    var bytes: [8]u8 = undefined;
    std.mem.writeInt(u64, &bytes, value, .little);
    hasher.update(&bytes);
}

fn updateSlice(hasher: *std.crypto.hash.sha2.Sha256, bytes: []const u8) void {
    updateU64(hasher, bytes.len);
    hasher.update(bytes);
}
