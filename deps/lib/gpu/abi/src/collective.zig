const std = @import("std");
const dtype = @import("dtype.zig");

const DType = dtype.DType;

pub const CollectiveOp = enum(u8) {
    send = 0,
    recv = 1,
    broadcast = 2,
    all_reduce = 3,
    reduce_scatter = 4,
    all_gather = 5,
    all_to_all = 6,
    halo_exchange = 7,

    pub fn requiresReduceOp(self: CollectiveOp) bool {
        return self == .all_reduce or self == .reduce_scatter;
    }

    pub fn requiresPeerRank(self: CollectiveOp) bool {
        return self == .send or self == .recv;
    }

    pub fn allowsPeerRank(self: CollectiveOp) bool {
        return switch (self) {
            .send, .recv, .broadcast, .halo_exchange => true,
            .all_reduce, .reduce_scatter, .all_gather, .all_to_all => false,
        };
    }

    pub fn scalesByGroupSize(self: CollectiveOp) bool {
        return switch (self) {
            .all_gather, .reduce_scatter, .all_to_all => true,
            else => false,
        };
    }

    pub fn parse(text: []const u8) ?CollectiveOp {
        inline for (comptime std.enums.values(CollectiveOp)) |value| {
            if (std.mem.eql(u8, text, @tagName(value))) return value;
        }
        return null;
    }
};

pub const CollectiveReduceOp = enum(u8) {
    sum = 0,
    max = 1,
    min = 2,
    prod = 3,

    pub fn parse(text: []const u8) ?CollectiveReduceOp {
        inline for (comptime std.enums.values(CollectiveReduceOp)) |value| {
            if (std.mem.eql(u8, text, @tagName(value))) return value;
        }
        return null;
    }
};

pub const ReductionOrder = enum(u8) {
    canonical_tree = 0,
    topology_ring_or_tree = 1,

    pub fn parse(text: []const u8) ?ReductionOrder {
        inline for (comptime std.enums.values(ReductionOrder)) |value| {
            if (std.mem.eql(u8, text, @tagName(value))) return value;
        }
        return null;
    }
};

pub const CollectiveError = error{
    InvalidGroupSize,
    RankOutOfRange,
    MissingPeerRank,
    UnexpectedPeerRank,
    PeerRankOutOfRange,
    PeerRankSelf,
    MissingReduceOp,
    UnexpectedReduceOp,
    UnsupportedReductionDType,
    ByteSizeOverflow,
};

pub const CollectiveDescriptor = struct {
    op: CollectiveOp,
    reduce_op: ?CollectiveReduceOp = null,
    order: ReductionOrder = .canonical_tree,
    dtype: DType,
    element_count: u64,
    group_size: u32,
    rank: u32,
    peer_rank: ?u32 = null,
    channel_tag: u64 = 0,

    pub fn byteSize(self: CollectiveDescriptor) error{ByteSizeOverflow}!u64 {
        return std.math.mul(u64, self.element_count, self.dtype.sizeOf()) catch
            return error.ByteSizeOverflow;
    }

    pub fn totalGroupByteSize(self: CollectiveDescriptor) error{ByteSizeOverflow}!u64 {
        const local_bytes = try self.byteSize();
        if (!self.op.scalesByGroupSize()) return local_bytes;
        return std.math.mul(u64, local_bytes, self.group_size) catch
            return error.ByteSizeOverflow;
    }

    pub fn validate(self: CollectiveDescriptor) CollectiveError!void {
        if (self.group_size == 0) return error.InvalidGroupSize;
        if (self.rank >= self.group_size) return error.RankOutOfRange;

        if (self.op.requiresPeerRank()) {
            const peer = self.peer_rank orelse return error.MissingPeerRank;
            if (peer >= self.group_size) return error.PeerRankOutOfRange;
            if (peer == self.rank) return error.PeerRankSelf;
        } else if (self.op.allowsPeerRank()) {
            if (self.peer_rank) |peer| {
                if (peer >= self.group_size) return error.PeerRankOutOfRange;
            }
        } else {
            if (self.peer_rank != null) return error.UnexpectedPeerRank;
        }

        if (self.op.requiresReduceOp()) {
            if (self.reduce_op == null) return error.MissingReduceOp;
            if (!self.dtype.isNumeric()) return error.UnsupportedReductionDType;
        } else {
            if (self.reduce_op != null) return error.UnexpectedReduceOp;
        }

        _ = try self.byteSize();
        _ = try self.totalGroupByteSize();
    }

    pub fn eql(self: CollectiveDescriptor, other: CollectiveDescriptor) bool {
        return std.meta.eql(self, other);
    }
};

pub fn validateCollectiveDescriptor(descriptor: CollectiveDescriptor) CollectiveError!void {
    return descriptor.validate();
}
