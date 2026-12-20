const text = @import("text.zig");
const vector_kernels = @import("vector.zig");
const warp_kernels = @import("warp.zig");

pub const admission = @import("admission.zig");

pub const stages = @import("stages.zig");

pub const tuples = @import("tuples.zig");

pub const remainder = @embedFile("remainder.txt");

pub fn qualifiedRemainder(allocator: @import("std").mem.Allocator) ![]u8 {
    const std = @import("std");
    const signed = try std.mem.replaceOwned(u8, allocator, remainder, "%9 = memref.load(%1, %7)", "%9 = arith.constant() properties(5:i64)");
    defer allocator.free(signed);
    return std.mem.replaceOwned(u8, allocator, signed, "%12 = memref.load(%4, %7)", "%12 = arith.constant() properties(5:i64)");
}
pub const shaped = @embedFile("shaped.txt");
pub const shapes = @embedFile("shapes.txt");
pub const mixed = @embedFile("mixed.txt");
pub const scalars = @embedFile("scalars.txt");
pub const subgroup = @embedFile("subgroup.txt");
pub const warp = @embedFile("warp.txt");
pub const vectors = @embedFile("vectors.txt");
pub const quads = @embedFile("quads.txt");
pub const nested = @embedFile("nested.txt");

pub const warpKernel = warp_kernels.warpKernel;
pub const reduceOp = warp_kernels.reduceOp;
pub const scanOp = warp_kernels.scanOp;
pub const binaryKernel = warp_kernels.binaryKernel;
pub const guardedKernel = warp_kernels.guardedKernel;
pub const unaryKernel = warp_kernels.unaryKernel;
pub const splatKernel = vector_kernels.splatKernel;

pub const parse = text.parse;
pub const lower = text.lower;
pub const emitText = text.emitText;
pub const emitTextUnder = text.emitTextUnder;
pub const expectContains = text.expectContains;
pub const expectAbsent = text.expectAbsent;
