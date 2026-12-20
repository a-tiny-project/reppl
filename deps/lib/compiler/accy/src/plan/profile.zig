const std = @import("std");

pub const ReductionOrder = enum(u8) {
    canonical_tree = 0,
    topology_ring_or_tree = 1,

    pub fn parse(text: []const u8) ?ReductionOrder {
        if (std.mem.eql(u8, text, "canonical_tree")) return .canonical_tree;
        if (std.mem.eql(u8, text, "topology_ring_or_tree")) return .topology_ring_or_tree;
        return null;
    }

    pub fn name(self: ReductionOrder) []const u8 {
        return @tagName(self);
    }
};

pub const NumericalProfile = enum(u8) {
    reproducible = 0,
    throughput = 1,

    pub fn parse(text: []const u8) ?NumericalProfile {
        if (std.mem.eql(u8, text, "reproducible")) return .reproducible;
        if (std.mem.eql(u8, text, "throughput")) return .throughput;
        return null;
    }

    pub fn name(self: NumericalProfile) []const u8 {
        return @tagName(self);
    }

    pub fn defaultReductionOrder(self: NumericalProfile) ReductionOrder {
        return switch (self) {
            .reproducible => .canonical_tree,
            .throughput => .topology_ring_or_tree,
        };
    }

    pub fn requiresExactMathTier(self: NumericalProfile) bool {
        return self == .reproducible;
    }

    pub fn allowsFloatAtomics(self: NumericalProfile) bool {
        return self == .throughput;
    }

    pub fn allowsTensorCores(self: NumericalProfile) bool {
        return self == .throughput;
    }

    pub fn permitsReductionOrder(self: NumericalProfile, order: ReductionOrder) bool {
        return switch (self) {
            .reproducible => order == .canonical_tree,
            .throughput => true,
        };
    }
};
