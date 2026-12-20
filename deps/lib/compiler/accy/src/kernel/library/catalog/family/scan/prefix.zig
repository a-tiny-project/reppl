const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const scan = @import("../../../root.zig").scan;
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const ScanQuery = query_mod.ScanQuery;

pub const PrefixSumCandidateDescriptors = struct {
    count: usize = 0,
    items: [8]OwnedDescriptor = undefined,

    pub fn slice(self: *const PrefixSumCandidateDescriptors) []const OwnedDescriptor {
        return self.items[0..self.count];
    }

    pub fn deinit(self: *PrefixSumCandidateDescriptors) void {
        for (self.items[0..self.count]) |*descriptor| descriptor.deinit();
        self.* = undefined;
    }
};

pub fn selectPrefixSum(backing_allocator: std.mem.Allocator, query: ScanQuery) !?OwnedDescriptor {
    const recipe = selectedRecipe(query) orelse return null;
    return try recipe.describe(backing_allocator);
}

pub fn selectPrefixSumCandidates(
    backing_allocator: std.mem.Allocator,
    query: ScanQuery,
) !PrefixSumCandidateDescriptors {
    var result = PrefixSumCandidateDescriptors{};
    errdefer result.deinit();

    if (query.schedule != null) {
        if (try selectPrefixSum(backing_allocator, query)) |descriptor| {
            result.items[result.count] = descriptor;
            result.count += 1;
        }
        return result;
    }

    const mode = scan.PrefixSumMode.fromOperation(query.kind);
    if (canonicalPrefixSum(query)) {
        const thread_candidates = scan.prefixSumThreadCandidatesForExtent(query.extent);
        for (thread_candidates.slice()) |threads| {
            const recipe = Recipe{ .prefix_sum = .{
                .extent = query.extent,
                .dtype = query.dtype,
                .mode = mode,
                .threads = threads,
            } };
            result.items[result.count] = try recipe.describe(backing_allocator);
            result.count += 1;
        }
    } else if (canonicalDeviceScan(query)) {
        const thread_candidates = scan.deviceScanThreadCandidatesForExtent(query.extent);
        for (thread_candidates.slice()) |threads| {
            const recipe = Recipe{ .device_scan = .{
                .extent = query.extent,
                .dtype = query.dtype,
                .mode = mode,
                .threads = threads,
            } };
            result.items[result.count] = try recipe.describe(backing_allocator);
            result.count += 1;
        }
    }
    return result;
}

fn canonicalPrefixSum(query: ScanQuery) bool {
    if (!scan.prefixSumDTypeSupported(query.dtype)) return false;
    return query.extent != 0 and query.extent <= scan.prefix_sum_max_threads;
}

fn canonicalDeviceScan(query: ScanQuery) bool {
    if (!scan.deviceScanDTypeSupported(query.dtype)) return false;
    if (query.extent <= scan.prefix_sum_max_threads) return false;
    return scan.deviceScanThreadsForExtent(query.extent) != null;
}

fn selectedRecipe(query: ScanQuery) ?Recipe {
    const mode = scan.PrefixSumMode.fromOperation(query.kind);
    if (canonicalPrefixSum(query)) {
        const instance = scan.PrefixSum{
            .extent = query.extent,
            .dtype = query.dtype,
            .mode = mode,
            .threads = requestedThreads(query) orelse
                scan.prefixSumThreadsForExtent(query.extent) orelse return null,
        };
        if (!scan.prefixSumInstanceValid(instance)) return null;
        return .{ .prefix_sum = instance };
    }
    if (canonicalDeviceScan(query)) {
        const instance = scan.DeviceScan{
            .extent = query.extent,
            .dtype = query.dtype,
            .mode = mode,
            .threads = requestedThreads(query) orelse
                scan.deviceScanThreadsForExtent(query.extent) orelse return null,
        };
        if (!scan.deviceScanInstanceValid(instance)) return null;
        return .{ .device_scan = instance };
    }
    return null;
}

fn requestedThreads(query: ScanQuery) ?u32 {
    const requested = query.schedule orelse return null;
    return switch (requested) {
        .thread_blocks => |threads| threads,
    };
}
