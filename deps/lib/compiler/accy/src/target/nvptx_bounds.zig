pub const Case = struct {
    name: []const u8,
    dynamic: bool,
    subscript: u64,
    count: u64,
};

pub const invalid = [_]Case{
    .{ .name = "static-end", .dynamic = false, .subscript = 1, .count = 1 },
    .{ .name = "static-high", .dynamic = false, .subscript = 0x1_0000_0000, .count = 1 },
    .{ .name = "static-max-word", .dynamic = false, .subscript = 0xffff_ffff_ffff_ffff, .count = 1 },
    .{ .name = "dynamic-end", .dynamic = true, .subscript = 2, .count = 1 },
    .{ .name = "dynamic-high", .dynamic = true, .subscript = 0x1_0000_0000, .count = 1 },
    .{ .name = "dynamic-max-word", .dynamic = true, .subscript = 0xffff_ffff_ffff_ffff, .count = 1 },
};
