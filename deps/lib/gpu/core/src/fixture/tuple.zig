const gpu = @import("../root.zig");
const abi = @import("gpu_abi");

pub const input: u64 = 0x0102030405060708;
pub const scalars = [_]abi.ScalarArgument{
    .{ .i32 = @bitCast(@as(u32, 0x89abcdef)) },
    .{ .u32 = 0xfedcba98 },
    .{ .i64 = @bitCast(@as(u64, 0xfedcba9876543210)) },
    .{ .u64 = 0x8877665544332211 },
    .{ .f32 = @bitCast(@as(u32, 0x80000000)) },
    .{ .f64 = @bitCast(@as(u64, 0x7ff8000000000042)) },
};
pub const order = [_]gpu.PhysicalArgument{
    .{ .argument_index = 7, .bank = .{ .scalar = 4 } },
    .{ .argument_index = 1, .bank = .{ .buffer = 0 } },
    .{ .argument_index = 5, .bank = .{ .scalar = 0 } },
    .{ .argument_index = 3, .bank = .{ .buffer = 1 } },
    .{ .argument_index = 0, .bank = .{ .scalar = 3 } },
    .{ .argument_index = 2, .bank = .{ .scalar = 5 } },
    .{ .argument_index = 6, .bank = .{ .scalar = 1 } },
    .{ .argument_index = 4, .bank = .{ .scalar = 2 } },
};
pub const expected = [_]u64{
    0x8877665544332211, 0x7ff8000000000042, 0xfedcba9876543210,
    0x89abcdef,         0xfedcba98,         0x80000000,
    input,
};

/// The native CPU boundary represents floats as integer words. This compiled
/// entry has the same physical positions as the PTX entry below.
pub fn entry(wide: i64, output: i64, double: i64, source: i64, signed: i64, word: i64, unsigned: i64, float: i64) callconv(.c) void {
    const out: *[7]u64 = @ptrFromInt(@as(u64, @bitCast(output)));
    const in: *const u64 = @ptrFromInt(@as(u64, @bitCast(source)));
    out.* = .{
        @bitCast(wide),                                @bitCast(double),                                  @bitCast(signed),
        @as(u32, @truncate(@as(u64, @bitCast(word)))), @as(u32, @truncate(@as(u64, @bitCast(unsigned)))), @as(u32, @truncate(@as(u64, @bitCast(float)))),
        in.*,
    };
}

pub const ptx =
    \\.version 6.0
    \\.target sm_52
    \\.address_size 64
    \\.visible .entry physical_tuple(
    \\ .param .u64 wide, .param .u64 output, .param .f64 double,
    \\ .param .u64 source, .param .s64 signed,
    \\ .param .s32 word, .param .u32 unsigned, .param .f32 float) {
    \\ .reg .b64 %out, %in, %v;
    \\ .reg .b32 %w;
    \\ ld.param.u64 %out, [output];
    \\ ld.param.u64 %in, [source];
    \\ ld.param.b64 %v, [wide];
    \\ st.global.u64 [%out+0], %v;
    \\ ld.param.b64 %v, [double];
    \\ st.global.u64 [%out+8], %v;
    \\ ld.param.b64 %v, [signed];
    \\ st.global.u64 [%out+16], %v;
    \\ ld.param.b32 %w, [word];
    \\ st.global.u32 [%out+24], %w;
    \\ ld.param.b32 %w, [unsigned];
    \\ st.global.u32 [%out+32], %w;
    \\ ld.param.b32 %w, [float];
    \\ st.global.u32 [%out+40], %w;
    \\ ld.global.u64 %v, [%in];
    \\ st.global.u64 [%out+48], %v;
    \\ ret;
    \\}
;

pub fn offsetEntry(output: i64, source: i64, displacement: i64) callconv(.c) void {
    const out: *u64 = @ptrFromInt(@as(u64, @bitCast(output)));
    const address = @as(u64, @bitCast(source)) + @as(u64, @bitCast(displacement));
    const in: *const u64 = @ptrFromInt(address);
    out.* = in.*;
}

pub const offset_ptx =
    \\.version 6.0
    \\.target sm_52
    \\.address_size 64
    \\.visible .entry offset_tuple(
    \\ .param .u64 output, .param .u64 source, .param .u64 displacement) {
    \\ .reg .b64 %out, %in, %offset, %value;
    \\ ld.param.u64 %out, [output];
    \\ ld.param.u64 %in, [source];
    \\ ld.param.u64 %offset, [displacement];
    \\ add.u64 %in, %in, %offset;
    \\ ld.global.u64 %value, [%in];
    \\ st.global.u64 [%out], %value;
    \\ ret;
    \\}
;

pub fn begin(service: *gpu.direct.Service, owner: gpu.direct.OwnerKey, stream: ?gpu.direct.ObjectRef, lane: u32, resources: []const gpu.direct.ObjectRef) gpu.direct.Error!gpu.direct.InvocationRef {
    return service.begin(owner, stream, lane, .{ .resources = resources, .step = .{
        .arguments = service.limits.arguments,
        .scalar_bytes = service.limits.scalar_bytes,
        .site_bytes = service.limits.site_bytes,
    } });
}
