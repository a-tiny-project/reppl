const std = @import("std");
const schema = @import("schema");
const source = @import("../root.zig");
const verification = @import("root.zig");

const Facts = struct {
    id: source.BoundaryId,
    name: []const u8,
    value: source.boundary.Value,
    alias: source.Alias,
    path: []const u8,
    symbol: []const u8,

    fn ofSpec(spec: source.BoundarySpec) Facts {
        return .{
            .id = spec.id,
            .name = spec.name,
            .value = spec.value,
            .alias = spec.alias,
            .path = spec.provenance.path,
            .symbol = spec.provenance.symbol,
        };
    }

    fn ofValue(value: *const source.Boundary) Facts {
        return .{
            .id = value.id,
            .name = value.name,
            .value = value.value,
            .alias = value.alias,
            .path = value.provenance.path,
            .symbol = value.provenance.symbol,
        };
    }
};

pub fn verifySpec(spec: source.BoundarySpec) verification.Error!void {
    try verifyFacts(Facts.ofSpec(spec));
}

pub fn verifyValue(boundary_value: source.Boundary) verification.Error!void {
    try verifyFacts(Facts.ofValue(&boundary_value));
}

pub fn verifyAliasSpec(module: *const source.PartitionedModule, spec: source.BoundarySpec) verification.Error!void {
    const region = switch (spec.alias) {
        .disjoint => return,
        .region => |region| region,
    };
    const target = module.boundary(region.boundary) orelse return;
    try verifyAliasTarget(Facts.ofSpec(spec), region, target);
}

pub fn verifyAlias(module: *const source.PartitionedModule, boundary_value: source.Boundary) verification.Error!void {
    const region = switch (boundary_value.alias) {
        .disjoint => return,
        .region => |region| region,
    };
    const target = module.boundary(region.boundary) orelse return error.MissingAliasBoundary;
    try verifyAliasTarget(Facts.ofValue(&boundary_value), region, target);
}

fn verifyFacts(facts: Facts) verification.Error!void {
    if (facts.name.len == 0) return error.EmptyBoundary;
    if (facts.path.len == 0 or facts.symbol.len == 0) return error.EmptyProvenance;
    switch (facts.value) {
        .tensor => |view| {
            const bytes = try source.boundary.footprint(view);
            if (bytes != view.byte_size) return error.BoundarySizeMismatch;
        },
        .handle => |identity| {
            schema.validate(identity) catch return error.MalformedIdentity;
            if (facts.alias != .disjoint) return error.HandleAlias;
        },
    }
    switch (facts.alias) {
        .disjoint => {},
        .region => |region| {
            if (region.boundary.value == facts.id.value) return error.SelfBoundaryAlias;
            if (!facts.value.tensor.isDense()) return error.StridedAlias;
            _ = std.math.add(u64, region.byte_offset, facts.value.tensor.byte_size) catch
                return error.AliasOutOfBounds;
        },
    }
}

fn verifyAliasTarget(
    facts: Facts,
    region: source.Alias.Region,
    target: *const source.Boundary,
) verification.Error!void {
    const target_view = target.tensor() orelse return error.HandleAlias;
    switch (target.alias) {
        .disjoint => {},
        .region => return error.NonCanonicalBoundaryAlias,
    }
    if (!target_view.isDense()) return error.StridedAlias;
    const view = facts.value.tensor;
    if (view.dtype != target_view.dtype) return error.BoundaryAliasMismatch;
    if (view.byte_size != 0 and region.byte_offset % view.dtype.alignOf() != 0) return error.MisalignedAlias;
    const end = std.math.add(u64, region.byte_offset, view.byte_size) catch return error.AliasOutOfBounds;
    if (end > target_view.byte_size) return error.AliasOutOfBounds;
}

pub const Extent = struct {
    root: source.BoundaryId,
    start: u64,
    end: u64,

    pub fn overlaps(self: Extent, other: Extent) bool {
        return self.start < self.end and other.start < other.end and
            self.root.value == other.root.value and self.start < other.end and other.start < self.end;
    }
};

pub fn extent(boundary_value: *const source.Boundary) ?Extent {
    const view = boundary_value.tensor() orelse return null;
    return switch (boundary_value.alias) {
        .disjoint => .{ .root = boundary_value.id, .start = 0, .end = view.byte_size },
        .region => |region| .{
            .root = region.boundary,
            .start = region.byte_offset,
            .end = region.byte_offset + view.byte_size,
        },
    };
}
