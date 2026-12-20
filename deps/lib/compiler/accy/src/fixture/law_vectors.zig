pub const Lane = struct { class: enum { zero, positive, not_a_number, infinite }, m: u64 = 0, e: i64 = 0 };
pub const Draw = struct { word: u64, target: u64, lane: u64 };
pub const Expected = struct { fine: u64, largest: i64, prefix: []const u64, draws: []const Draw };
pub const Outcome = union(enum) { failure, zero_total, drawn: Expected };
pub const Vector = struct { name: []const u8, precision: u6, lanes: []const Lane, outcome: Outcome };

pub const vectors = [_]Vector{
    .{
        .name = "equal pair",
        .precision = 52,
        .lanes = &.{
            .{ .class = .positive, .m = 4503599627370496, .e = 0 },
            .{ .class = .positive, .m = 4503599627370496, .e = 0 },
        },
        .outcome = .{ .drawn = .{
            .fine = 60,
            .largest = 0,
            .prefix = &.{ 1152921504606846976, 2305843009213693952 },
            .draws = &.{
                .{ .word = 0, .target = 0, .lane = 0 },
                .{ .word = 9223372036854775808, .target = 1152921504606846976, .lane = 1 },
                .{ .word = 9223372036854773760, .target = 1152921504606846720, .lane = 0 },
                .{ .word = 18446744073709549568, .target = 2305843009213693696, .lane = 1 },
                .{ .word = 9223372036854775808, .target = 1152921504606846976, .lane = 1 },
                .{ .word = 9223372036854775807, .target = 1152921504606846975, .lane = 0 },
            },
        } },
    },
    .{
        .name = "tiny tail",
        .precision = 52,
        .lanes = &.{
            .{ .class = .positive, .m = 4503599627370496, .e = 0 },
            .{ .class = .positive, .m = 4503599627370496, .e = -100 },
            .{ .class = .positive, .m = 4503599627370496, .e = -100 },
        },
        .outcome = .{ .drawn = .{
            .fine = 61,
            .largest = 0,
            .prefix = &.{ 2305843009213693952, 2305843009213693953, 2305843009213693954 },
            .draws = &.{
                .{ .word = 18446744073709549568, .target = 2305843009213693697, .lane = 0 },
                .{ .word = 18446744073709551615, .target = 2305843009213693953, .lane = 2 },
            },
        } },
    },
    .{
        .name = "support edge",
        .precision = 52,
        .lanes = &.{
            .{ .class = .positive, .m = 4503599627370496, .e = 0 },
            .{ .class = .positive, .m = 4512395720392704, .e = -53 },
        },
        .outcome = .{ .drawn = .{
            .fine = 61,
            .largest = 0,
            .prefix = &.{ 2305843009213693952, 2305843009213694208 },
            .draws = &.{
                .{ .word = 18446744073709549568, .target = 2305843009213693951, .lane = 0 },
                .{ .word = 18446744073709551615, .target = 2305843009213694207, .lane = 1 },
            },
        } },
    },
    .{
        .name = "opposite exponents",
        .precision = 52,
        .lanes = &.{
            .{ .class = .positive, .m = 4503599627370496, .e = 4611686018427387903 },
            .{ .class = .positive, .m = 4503599627370496, .e = 4611686018427387903 },
            .{ .class = .positive, .m = 4503599627370496, .e = 4611686018427387903 },
            .{ .class = .positive, .m = 4503599627370496, .e = -4611686018427387903 },
        },
        .outcome = .{ .drawn = .{
            .fine = 60,
            .largest = 4611686018427387903,
            .prefix = &.{ 1152921504606846976, 2305843009213693952, 3458764513820540928, 3458764513820540929 },
            .draws = &.{
                .{ .word = 18446744073709549568, .target = 3458764513820540544, .lane = 2 },
                .{ .word = 18446744073709551615, .target = 3458764513820540928, .lane = 3 },
            },
        } },
    },
    .{
        .name = "zeros interleaved",
        .precision = 52,
        .lanes = &.{
            .{ .class = .zero },
            .{ .class = .positive, .m = 4503599627370496, .e = 0 },
            .{ .class = .zero },
            .{ .class = .positive, .m = 4503599627370496, .e = 1 },
        },
        .outcome = .{ .drawn = .{
            .fine = 61,
            .largest = 1,
            .prefix = &.{ 0, 1152921504606846976, 1152921504606846976, 3458764513820540928 },
            .draws = &.{
                .{ .word = 0, .target = 0, .lane = 1 },
                .{ .word = 0, .target = 0, .lane = 1 },
                .{ .word = 18446744073709549568, .target = 3458764513820540544, .lane = 3 },
            },
        } },
    },
    .{
        .name = "single lane left shift",
        .precision = 52,
        .lanes = &.{
            .{ .class = .positive, .m = 9007199254740991, .e = 5 },
        },
        .outcome = .{ .drawn = .{
            .fine = 61,
            .largest = 5,
            .prefix = &.{4611686018427387392},
            .draws = &.{
                .{ .word = 0, .target = 0, .lane = 0 },
                .{ .word = 18446744073709549568, .target = 4611686018427386880, .lane = 0 },
            },
        } },
    },
    .{
        .name = "all zero",
        .precision = 52,
        .lanes = &.{
            .{ .class = .zero },
            .{ .class = .zero },
        },
        .outcome = .zero_total,
    },
    .{
        .name = "nan precedes zero total",
        .precision = 52,
        .lanes = &.{
            .{ .class = .zero },
            .{ .class = .not_a_number },
        },
        .outcome = .failure,
    },
    .{
        .name = "inf with positive lanes",
        .precision = 52,
        .lanes = &.{
            .{ .class = .positive, .m = 4503599627370496, .e = 0 },
            .{ .class = .infinite },
        },
        .outcome = .failure,
    },
    .{
        .name = "gpu fraction carry",
        .precision = 23,
        .lanes = &.{
            .{ .class = .positive, .m = 8388608, .e = 0 },
            .{ .class = .positive, .m = 8388608, .e = -1 },
        },
        .outcome = .{ .drawn = .{
            .fine = 61,
            .largest = 0,
            .prefix = &.{ 2305843009213693952, 3458764513820540928 },
            .draws = &.{
                .{ .word = 18446744073709549568, .target = 3458764513820540544, .lane = 1 },
                .{ .word = 18446744073709551615, .target = 3458764513820540927, .lane = 1 },
            },
        } },
    },
    .{
        .name = "gpu shape of finding 1",
        .precision = 23,
        .lanes = &.{
            .{ .class = .positive, .m = 8388608, .e = 0 },
            .{ .class = .positive, .m = 8388608, .e = -15 },
            .{ .class = .positive, .m = 8388608, .e = -15 },
            .{ .class = .positive, .m = 8388608, .e = -15 },
            .{ .class = .positive, .m = 8388608, .e = -15 },
            .{ .class = .positive, .m = 8388608, .e = -15 },
            .{ .class = .positive, .m = 8388608, .e = -15 },
            .{ .class = .positive, .m = 8388608, .e = -15 },
        },
        .outcome = .{ .drawn = .{
            .fine = 61,
            .largest = 0,
            .prefix = &.{ 2305843009213693952, 2305913377957871616, 2305983746702049280, 2306054115446226944, 2306124484190404608, 2306194852934582272, 2306265221678759936, 2306335590422937600 },
            .draws = &.{
                .{ .word = 18446744073709549568, .target = 2306335590422937343, .lane = 7 },
                .{ .word = 18446744073709551615, .target = 2306335590422937599, .lane = 7 },
            },
        } },
    },
};

pub const overflow = .{
    .lanes = 1048576,
    .fine = 56,
    .total = 2377898404228366336,
    .first = 72057594037927936,
    .rest = 2199023255552,
};
