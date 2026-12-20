// Correctly rounded exponential function for binary64 values.
//
// Copyright (c) 2022-2025 Alexei Sibidanov.
//
// This file is part of the CORE-MATH project
// (https://core-math.gitlabpages.inria.fr/).
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
// SOFTWARE.

const std = @import("std");

pub const upstream_revision = "ff2f71f635e95d395a6646b7e7b2c72e7b03a5d8";
pub const source_sha256 = "66c42937fc9b17c7102d4484c2655782aa3d6a1f37d5711606302f615c017630";
pub const source_git_blob = "cefa6e8f8717902b321d55c37f3798ca849d81ad";

pub const t0 = [_]u64{
    0x0000000000000000, 0x3ff0000000000000, 0xbc719083535b085e, 0x3ff02c9a3e778061,
    0x3c8d73e2a475b466, 0x3ff059b0d3158574, 0x3c6186be4bb28500, 0x3ff0874518759bc8,
    0x3c98a62e4adc610a, 0x3ff0b5586cf9890f, 0x3c403a1727c57b52, 0x3ff0e3ec32d3d1a2,
    0xbc96c51039449b3a, 0x3ff11301d0125b51, 0xbc932fbf9af1369e, 0x3ff1429aaea92de0,
    0xbc819041b9d78a76, 0x3ff172b83c7d517b, 0x3c8e5b4c7b4968e4, 0x3ff1a35beb6fcb75,
    0x3c9e016e00a2643c, 0x3ff1d4873168b9aa, 0x3c8dc775814a8494, 0x3ff2063b88628cd6,
    0x3c99b07eb6c70572, 0x3ff2387a6e756238, 0x3c82bd339940e9da, 0x3ff26b4565e27cdd,
    0x3c8612e8afad1256, 0x3ff29e9df51fdee1, 0x3c90024754db41d4, 0x3ff2d285a6e4030b,
    0x3c86f46ad23182e4, 0x3ff306fe0a31b715, 0x3c932721843659a6, 0x3ff33c08b26416ff,
    0xbc963aeabf42eae2, 0x3ff371a7373aa9cb, 0xbc75e436d661f5e2, 0x3ff3a7db34e59ff7,
    0x3c8ada0911f09ebc, 0x3ff3dea64c123422, 0xbc5ef3691c309278, 0x3ff4160a21f72e2a,
    0x3c489b7a04ef80d0, 0x3ff44e086061892d, 0x3c73c1a3b69062f0, 0x3ff486a2b5c13cd0,
    0x3c7d4397afec42e2, 0x3ff4bfdad5362a27, 0xbc94b309d25957e4, 0x3ff4f9b2769d2ca7,
    0xbc807abe1db13cac, 0x3ff5342b569d4f82, 0x3c99bb2c011d93ac, 0x3ff56f4736b527da,
    0x3c96324c054647ac, 0x3ff5ab07dd485429, 0x3c9ba6f93080e65e, 0x3ff5e76f15ad2148,
    0xbc9383c17e40b496, 0x3ff6247eb03a5585, 0xbc9bb60987591c34, 0x3ff6623882552225,
    0xbc9bdd3413b26456, 0x3ff6a09e667f3bcd, 0xbc6bbe3a683c88aa, 0x3ff6dfb23c651a2f,
    0xbc816e4786887a9a, 0x3ff71f75e8ec5f74, 0xbc90245957316dd4, 0x3ff75feb564267c9,
    0xbc841577ee049930, 0x3ff7a11473eb0187, 0x3c705d02ba15797e, 0x3ff7e2f336cf4e62,
    0xbc9d4c1dd41532d8, 0x3ff82589994cce13, 0xbc9fc6f89bd4f6ba, 0x3ff868d99b4492ed,
    0x3c96e9f156864b26, 0x3ff8ace5422aa0db, 0x3c85cc13a2e3976c, 0x3ff8f1ae99157736,
    0xbc675fc781b57ebc, 0x3ff93737b0cdc5e5, 0xbc9d185b7c1b85d0, 0x3ff97d829fde4e50,
    0x3c7c7c46b071f2be, 0x3ff9c49182a3f090, 0xbc9359495d1cd532, 0x3ffa0c667b5de565,
    0xbc9d2f6edb8d41e2, 0x3ffa5503b23e255d, 0x3c90fac90ef7fd32, 0x3ffa9e6b5579fdbf,
    0x3c97a1cd345dcc82, 0x3ffae89f995ad3ad, 0xbc62805e3084d708, 0x3ffb33a2b84f15fb,
    0xbc75584f7e54ac3a, 0x3ffb7f76f2fb5e47, 0x3c823dd07a2d9e84, 0x3ffbcc1e904bc1d2,
    0x3c811065895048de, 0x3ffc199bdd85529c, 0x3c92884dff483cac, 0x3ffc67f12e57d14b,
    0x3c7503cbd1e949dc, 0x3ffcb720dcef9069, 0xbc9cbc3743797a9c, 0x3ffd072d4a07897c,
    0x3c82ed02d75b3706, 0x3ffd5818dcfba487, 0x3c9c2300696db532, 0x3ffda9e603db3285,
    0xbc91a5cd4f184b5c, 0x3ffdfc97337b9b5f, 0x3c839e8980a9cc90, 0x3ffe502ee78b3ff6,
    0xbc9e9c23179c2894, 0x3ffea4afa2a490da, 0x3c9dc7f486a4b6b0, 0x3ffefa1bee615a27,
    0x3c99d3e12dd8a18a, 0x3fff50765b6e4540, 0x3c874853f3a5931e, 0x3fffa7c1819e90d8,
};

pub const t1 = [_]u64{
    0x0000000000000000, 0x3ff0000000000000, 0x3c9ae8e38c59c72a, 0x3ff000b175effdc7,
    0xbc57b5d0d58ea8f4, 0x3ff00162f3904052, 0x3c94115cb6b16a8e, 0x3ff0021478e11ce6,
    0xbc8d7c96f201bb2e, 0x3ff002c605e2e8cf, 0x3c984711d4c35ea0, 0x3ff003779a95f959,
    0xbc80484245243778, 0x3ff0042936faa3d8, 0xbc94b237da2025fa, 0x3ff004dadb113da0,
    0xbc75e00e62d6b30e, 0x3ff0058c86da1c0a, 0x3c9a1d6cedbb9480, 0x3ff0063e3a559473,
    0xbc94acf197a00142, 0x3ff006eff583fc3d, 0xbc6eaf2ea42391a6, 0x3ff007a1b865a8ca,
    0x3c7da93f90835f76, 0x3ff0085382faef83, 0xbc86a79084ab093c, 0x3ff00905554425d4,
    0x3c986364f8fbe8f8, 0x3ff009b72f41a12b, 0xbc882e8e14e3110e, 0x3ff00a6910f3b6fd,
    0xbc84f6b2a7609f72, 0x3ff00b1afa5abcbf, 0xbc7e1a258ea8f71a, 0x3ff00bcceb7707ec,
    0x3c74362ca5bc26f2, 0x3ff00c7ee448ee02, 0x3c9095a56c919d02, 0x3ff00d30e4d0c483,
    0xbc6406ac4e81a646, 0x3ff00de2ed0ee0f5, 0x3c9b5a6902767e08, 0x3ff00e94fd0398e0,
    0xbc991b2060859320, 0x3ff00f4714af41d3, 0x3c8427068ab22306, 0x3ff00ff93412315c,
    0x3c9c1d0660524e08, 0x3ff010ab5b2cbd11, 0xbc9e7bdfb3204be8, 0x3ff0115d89ff3a8b,
    0x3c8843aa8b9cbbc6, 0x3ff0120fc089ff63, 0xbc734104ee7edae8, 0x3ff012c1fecd613b,
    0xbc72b6aeb6176892, 0x3ff0137444c9b5b5, 0x3c7a8cd33b8a1bb2, 0x3ff01426927f5278,
    0x3c72edc08e5da99a, 0x3ff014d8e7ee8d2f, 0x3c857ba2dc7e0c72, 0x3ff0158b4517bb88,
    0x3c9b61299ab8cdb8, 0x3ff0163da9fb3335, 0xbc990565902c5f44, 0x3ff016f0169949ed,
    0x3c870fc41c5c2d54, 0x3ff017a28af25567, 0x3c94b9a6e145d76c, 0x3ff018550706ab62,
    0xbc7008eff5142bfa, 0x3ff019078ad6a19f, 0xbc977669f033c7de, 0x3ff019ba16628de2,
    0xbc909bb78eeead0a, 0x3ff01a6ca9aac5f3, 0x3c9371231477ece6, 0x3ff01b1f44af9f9e,
    0x3c75e7626621eb5a, 0x3ff01bd1e77170b4, 0xbc9bc72b100828a4, 0x3ff01c8491f08f08,
    0xbc6ce39cbbab8bbe, 0x3ff01d37442d5070, 0x3c816996709da2e2, 0x3ff01de9fe280ac8,
    0xbc8c11f5239bf536, 0x3ff01e9cbfe113ef, 0x3c8e1d4eb5edc6b4, 0x3ff01f4f8958c1c6,
    0xbc9afb99946ee3f0, 0x3ff020025a8f6a35, 0xbc98f06d8a148a32, 0x3ff020b533856324,
    0xbc82bf310fc54eb6, 0x3ff02168143b0281, 0xbc9c95a035eb4176, 0x3ff0221afcb09e3e,
    0xbc9491793e46834c, 0x3ff022cdece68c4f, 0xbc73e8d0d9c49090, 0x3ff02380e4dd22ad,
    0xbc9314aa16278aa4, 0x3ff02433e494b755, 0x3c848daf888e9650, 0x3ff024e6ec0da046,
    0x3c856dc8046821f4, 0x3ff02599fb483385, 0x3c945b42356b9d46, 0x3ff0264d1244c719,
    0xbc7082ef51b61d7e, 0x3ff027003103b10e, 0x3c72106ed0920a34, 0x3ff027b357854772,
    0xbc9fd4cf26ea5d0e, 0x3ff0286685c9e059, 0xbc909f8775e78084, 0x3ff02919bbd1d1d8,
    0x3c564cbba902ca28, 0x3ff029ccf99d720a, 0x3c94383ef231d206, 0x3ff02a803f2d170d,
    0x3c94a47a505b3a46, 0x3ff02b338c811703, 0x3c9e471202234680, 0x3ff02be6e199c811,
};

pub const db = [_]u64{
    0x3cafffffffffffff, 0x3f1ba07d73250de7, 0x3f76a4d1af9cc989, 0x3f95a75293a5dcda,
    0x3fa42ea46949b3c7, 0x3fa7c8bb0cf5d160, 0x3fc0948d39a41695, 0x3fca065fefae814f,
    0x3fcf6e4c3ced7c72, 0x3fd1a0408712e00a, 0x3fdbcab27d05abde, 0x3fe005ae04256bab,
    0x401273c188aa7b14, 0x40183d4bcdebb3f4, 0x40308f51434652c3, 0x4031d5c2daebe367,
    0x403c44ce0d716a1a, 0x404e07e71bfcf06f, 0x404f7216c4b435c9, 0x40654cd1fea7663a,
    0x407d6479eba7c971, 0xbf1664716b68a409, 0xbf2a2fefefd580df, 0xbf3ce3f638d0c742,
    0xbf3ceff32831e2c2, 0xbf433accae78b371, 0xbf4d792b60084f92, 0xbf77fb235d76cce7,
    0xbf81ff9b8e8b38be, 0xbf854511e930898c, 0xbf95c5ed0ec83666, 0xbf98c56ff5326197,
    0xbf9a4187f2ca71f9, 0xbfba8f783d749a8f, 0xbfbbd44fdaed819f, 0xbfbdaf693d64fada,
    0xbfc290ea09e36479, 0xbfc8aeb636f3ce35, 0xbfcd3f3799439415, 0xbfcea16274b0109b,
    0xbfe22e24fa3d5cf9, 0xbfe85068c07fbbf6, 0xbfebdc7955d1482c, 0xbff2a9cad9998262,
    0xbffcc37ef7de7501, 0xc0002393d5976769, 0xc0065061daf79a78, 0xc02e8bdbfcd9144e,
    0xc038f80e06f3a04c, 0xc0559f038076039c, 0xc06981587ad4542f,
};

pub const accurate_coefficients = [_]u64{
    0x3ff0000000000000, 0x0000000000000000, 0x3fe0000000000000, 0x39c712f72ecec2cf,
    0x3fc5555555555555, 0x3c65555555554d07, 0x3fa5555555555555, 0x3c455194d28275da,
    0x3f81111111111111, 0x3c012faa0e1c0f7b, 0x3f56c16c16da6973, 0xbbf4ba45ab25d2a3,
    0x3f2a01a019eb7f31, 0xbbc9091d845ecd36,
};

pub const fast_coefficients = [_]u64{
    0x3ff0000000000000, 0x3fe0000000000000, 0x3fc55555557e54ff, 0x3fa55555553a12f4,
};

pub const s2 = [_]u64{ 0x57f5fe2e5bde4075, 0x0000003c1f16b8ed };
pub const s: u64 = 0x00012f998d359c9b;
pub const tiny_threshold: u64 = 0x3c90000000000000;
pub const overflow_threshold: u64 = 0x40862e42fefa39f0;
pub const deep_underflow_threshold: u64 = 0x40874910d52d3052;
pub const subnormal_threshold: u64 = 0xc086232bdd7abcd2;
pub const infinity: u64 = 0x7ff0000000000000;
pub const fraction_mask: u64 = 0x000fffffffffffff;
pub const absolute_mask: u64 = 0x7fffffffffffffff;
pub const sign_mask: u64 = 0x8000000000000000;
pub const canonical_nan: u64 = 0x7ff8000000000000;
pub const reduction_scale: u64 = 0x40b71547652b82fe;
pub const ln2_high: u64 = 0x3f262e42ff000000;
pub const ln2_low: u64 = 0x3d0718432a1b0e26;
pub const ln2_low_low: u64 = 0x3999ff0342542fc3;
pub const epsilon: u64 = 0x3c0833beace2b6fe;
pub const half: u64 = 0x3fe0000000000000;
pub const one: u64 = 0x3ff0000000000000;
pub const overflow_factor: u64 = 0x7fe0000000000000;
pub const underflow_factor: u64 = 0x0010000000000000;

pub const constants = t0 ++ t1 ++ db ++ s2 ++ [_]u64{s};
pub const word_count = constants.len;
pub const byte_count = word_count * @sizeOf(u64);
pub const t0_byte_offset = 0;
pub const t1_byte_offset = t0.len * @sizeOf(u64);
pub const db_byte_offset = t1_byte_offset + t1.len * @sizeOf(u64);
pub const s2_byte_offset = db_byte_offset + db.len * @sizeOf(u64);
pub const s_byte_offset = s2_byte_offset + s2.len * @sizeOf(u64);

fn expectLiterals(words: []const u64, literals: []const u8) !void {
    var iterator = std.mem.tokenizeAny(u8, literals, " \n");
    var index: usize = 0;
    while (iterator.next()) |literal| : (index += 1) {
        try std.testing.expect(index < words.len);
        try std.testing.expectEqual(words[index], @as(u64, @bitCast(try std.fmt.parseFloat(f64, literal))));
    }
    try std.testing.expectEqual(words.len, index);
}

fn expectDigest(words: []const u64, expected: []const u8) !void {
    var hash = std.crypto.hash.sha2.Sha256.init(.{});
    for (words) |word| {
        var bytes: [8]u8 = undefined;
        std.mem.writeInt(u64, &bytes, word, .little);
        hash.update(&bytes);
    }
    var digest: [32]u8 = undefined;
    hash.final(&digest);
    try std.testing.expectEqualStrings(expected, &std.fmt.bytesToHex(digest, .lower));
}
