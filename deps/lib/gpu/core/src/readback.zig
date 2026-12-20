const std = @import("std");
const builtin = @import("builtin");
const contract = @import("contract.zig");

pub const group_words: u32 = 64;

pub const group_bytes: usize = group_words * @sizeOf(u32);

pub const entry_name = "gpu_readback_pattern";

pub const spirv_words = [_]u32{
    0x07230203, 0x00010300, 0x00070000, 0x0000001a, 0x00000000, 0x00020011, 0x00000001, 0x0003000e,
    0x00000000, 0x00000001, 0x000a000f, 0x00000005, 0x00000001, 0x5f757067, 0x64616572, 0x6b636162,
    0x7461705f, 0x6e726574, 0x00000000, 0x00000002, 0x00040047, 0x00000002, 0x0000000b, 0x0000001c,
    0x00040047, 0x00000003, 0x00000001, 0x00000000, 0x00040047, 0x00000004, 0x00000001, 0x00000001,
    0x00040047, 0x00000005, 0x00000001, 0x00000002, 0x00040047, 0x00000006, 0x0000000b, 0x00000019,
    0x00040047, 0x00000007, 0x00000006, 0x00000004, 0x00050048, 0x00000008, 0x00000000, 0x00000023,
    0x00000000, 0x00030047, 0x00000008, 0x00000002, 0x00040047, 0x00000009, 0x00000022, 0x00000000,
    0x00040047, 0x00000009, 0x00000021, 0x00000000, 0x00020013, 0x0000000a, 0x00030021, 0x0000000b,
    0x0000000a, 0x00040015, 0x0000000c, 0x00000020, 0x00000000, 0x00040017, 0x0000000d, 0x0000000c,
    0x00000003, 0x00040020, 0x0000000e, 0x00000001, 0x0000000d, 0x0004003b, 0x0000000e, 0x00000002,
    0x00000001, 0x00040032, 0x0000000c, 0x00000003, 0x00000001, 0x00040032, 0x0000000c, 0x00000004,
    0x00000001, 0x00040032, 0x0000000c, 0x00000005, 0x00000001, 0x00060033, 0x0000000d, 0x00000006,
    0x00000003, 0x00000004, 0x00000005, 0x0003001d, 0x00000007, 0x0000000c, 0x0003001e, 0x00000008,
    0x00000007, 0x00040020, 0x0000000f, 0x0000000c, 0x00000008, 0x0004003b, 0x0000000f, 0x00000009,
    0x0000000c, 0x00040020, 0x00000010, 0x0000000c, 0x0000000c, 0x0004002b, 0x0000000c, 0x00000011,
    0x00000000, 0x0004002b, 0x0000000c, 0x00000012, 0x9e3779b1, 0x0004002b, 0x0000000c, 0x00000013,
    0xa5a5a5a5, 0x00050036, 0x0000000a, 0x00000001, 0x00000000, 0x0000000b, 0x000200f8, 0x00000014,
    0x0004003d, 0x0000000d, 0x00000015, 0x00000002, 0x00050051, 0x0000000c, 0x00000016, 0x00000015,
    0x00000000, 0x00050084, 0x0000000c, 0x00000017, 0x00000016, 0x00000012, 0x000500c6, 0x0000000c,
    0x00000018, 0x00000017, 0x00000013, 0x00060041, 0x00000010, 0x00000019, 0x00000009, 0x00000011,
    0x00000016, 0x0003003e, 0x00000019, 0x00000018, 0x000100fd, 0x00010038,
};

pub fn patternWord(index: u32) u32 {
    return (index *% 2654435761) ^ 2779096485;
}

pub fn byteCount(groups: u32) usize {
    return @as(usize, groups) * group_bytes;
}

pub fn fillPattern(bytes: []u8) void {
    fill(bytes, 0);
}

pub fn fillComplement(bytes: []u8) void {
    fill(bytes, std.math.maxInt(u32));
}

fn fill(bytes: []u8, flip: u32) void {
    std.debug.assert(bytes.len % @sizeOf(u32) == 0);
    const words = bytes.len / @sizeOf(u32);
    for (0..words) |index| {
        const word = patternWord(@intCast(index)) ^ flip;
        std.mem.writeInt(u32, bytes[index * 4 ..][0..4], word, builtin.cpu.arch.endian());
    }
}

pub const Difference = struct {
    offset: usize,
    expected: u8,
    actual: u8,
};

pub const Comparison = struct {
    bytes: usize,
    differing: usize,
    first: ?Difference,

    pub fn matches(self: Comparison) bool {
        return self.differing == 0;
    }
};

pub fn compare(expected: []const u8, actual: []const u8) Comparison {
    std.debug.assert(expected.len == actual.len);
    var result: Comparison = .{ .bytes = expected.len, .differing = 0, .first = null };
    for (expected, actual, 0..) |want, got, offset| {
        if (want == got) continue;
        if (result.first == null) result.first = .{ .offset = offset, .expected = want, .actual = got };
        result.differing += 1;
    }
    return result;
}

pub const Storage = struct {
    expected: []u8,
    readback: []u8,
};

pub fn run(handle: contract.BackendHandle, groups: u32, storage: Storage) contract.BackendError!Comparison {
    const bytes = byteCount(groups);
    std.debug.assert(groups != 0);
    std.debug.assert(storage.expected.len == bytes);
    std.debug.assert(storage.readback.len == bytes);

    const capabilities = try handle.queryCapabilities();
    var artifact = try handle.createArtifact(.{
        .kernel_name = entry_name,
        .requested_format = .vulkan_spirv,
        .argument_count = 1,
        .diagnostic_id = entry_name,
        .payload = .{ .words_u32 = &spirv_words },
    });
    defer artifact.deinit();
    const loaded = try handle.loadArtifact(&artifact);
    defer handle.destroyObject(loaded.id);

    const buffer = try handle.allocateBuffer(.{
        .byte_size = bytes,
        .alignment = @max(@sizeOf(u32), capabilities.memory.min_buffer_alignment),
    });
    defer handle.destroyObject(buffer.id);

    fillComplement(storage.readback);
    try handle.writeBuffer(.{ .handle = buffer, .bytes = storage.readback });
    const bindings = [_]contract.BufferBinding{.{
        .handle = buffer,
        .access = .write_only,
        .ownership = .backend,
        .byte_size = bytes,
    }};
    try handle.launch(.{
        .artifact = &artifact,
        .loaded_artifact = loaded,
        .buffers = &bindings,
        .geometry = .{ .grid = .{ groups, 1, 1 }, .threadgroup = .{ group_words, 1, 1 } },
    });
    try handle.synchronize(.{ .scope = .device });
    try handle.readBuffer(.{ .handle = buffer, .bytes = storage.readback });

    fillPattern(storage.expected);
    return compare(storage.expected, storage.readback);
}
