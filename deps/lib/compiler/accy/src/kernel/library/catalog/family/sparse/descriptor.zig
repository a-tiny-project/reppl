const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const sparse_mod = @import("../../../root.zig").sparse;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;

pub fn spmvCooDescriptorForInstance(
    backing_allocator: std.mem.Allocator,
    instance: sparse_mod.SpmvCoo,
) !?OwnedDescriptor {
    if (!sparse_mod.spmvCooInstanceValid(instance)) return null;
    return try (Recipe{ .spmv_coo = instance }).describe(backing_allocator);
}

pub fn spmvCsrDescriptorForInstance(
    backing_allocator: std.mem.Allocator,
    instance: sparse_mod.SpmvCsr,
) !?OwnedDescriptor {
    if (!sparse_mod.spmvCsrInstanceValid(instance)) return null;
    return try (Recipe{ .spmv_csr = instance }).describe(backing_allocator);
}

pub fn spmvEllDescriptorForInstance(
    backing_allocator: std.mem.Allocator,
    instance: sparse_mod.SpmvEll,
) !?OwnedDescriptor {
    if (!sparse_mod.spmvEllInstanceValid(instance)) return null;
    return try (Recipe{ .spmv_ell = instance }).describe(backing_allocator);
}

pub fn spmvSellDescriptorForInstance(
    backing_allocator: std.mem.Allocator,
    instance: sparse_mod.SpmvSell,
) !?OwnedDescriptor {
    if (!sparse_mod.spmvSellInstanceValid(instance)) return null;
    return try (Recipe{ .spmv_sell = instance }).describe(backing_allocator);
}

pub fn spmmCsrDescriptorForInstance(
    backing_allocator: std.mem.Allocator,
    instance: sparse_mod.SpmmCsr,
) !?OwnedDescriptor {
    if (!sparse_mod.spmmCsrInstanceValid(instance)) return null;
    return try (Recipe{ .spmm_csr = instance }).describe(backing_allocator);
}
