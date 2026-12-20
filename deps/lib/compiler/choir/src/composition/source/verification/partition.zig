const schema = @import("schema");
const source = @import("../root.zig");
const verification = @import("root.zig");

pub fn verifySpec(module: *const source.PartitionedModule, spec: source.PartitionSpec) verification.Error!void {
    if (spec.name.len == 0) return error.EmptyPartition;
    if (spec.product.stage.len == 0) return error.EmptyProductRef;
    if (spec.provenance.path.len == 0 or spec.provenance.symbol.len == 0) return error.EmptyProvenance;
    schema.validate(spec.pipeline) catch return error.MalformedIdentity;
    try verifyBoundaryRoles(module, spec.inputs, spec.outputs);
    try verifyProducers(module, spec.id, spec.outputs);
    for (module.partitions.items) |partition_value| {
        if (partition_value.product.eql(spec.product)) return error.DuplicateProductRef;
    }
}

pub fn verifyValue(module: *const source.PartitionedModule, partition_value: source.Partition) verification.Error!void {
    if (partition_value.name.len == 0) return error.EmptyPartition;
    if (partition_value.product.stage.len == 0) return error.EmptyProductRef;
    if (partition_value.provenance.path.len == 0 or partition_value.provenance.symbol.len == 0) return error.EmptyProvenance;
    schema.validate(partition_value.pipeline) catch return error.MalformedIdentity;
    try verifyBoundaryRoles(module, partition_value.inputs, partition_value.outputs);
    try verifyProducers(module, partition_value.id, partition_value.outputs);
}

pub fn verifyBoundaryRoles(
    module: *const source.PartitionedModule,
    inputs: []const source.Port,
    outputs: []const source.Port,
) verification.Error!void {
    for (inputs, 0..) |port, index| {
        _ = module.boundary(port.boundary) orelse return error.MissingBoundary;
        if (port.access == .write) return error.AccessMismatch;
        if (port.ownership != .borrowed) return error.OwnershipMismatch;
        for (inputs[0..index]) |previous| if (previous.boundary.value == port.boundary.value) return error.DuplicateBoundaryUse;
    }
    for (outputs, 0..) |port, index| {
        _ = module.boundary(port.boundary) orelse return error.MissingBoundary;
        if (port.access == .read) return error.AccessMismatch;
        for (outputs[0..index]) |previous| if (previous.boundary.value == port.boundary.value) return error.DuplicateBoundaryUse;
    }
    const use_count = inputs.len + outputs.len;
    for (0..use_count) |index| {
        const use = useAt(module, inputs, outputs, index);
        const use_extent = verification.boundary.extent(use.boundary) orelse continue;
        for (0..index) |previous_index| {
            const previous = useAt(module, inputs, outputs, previous_index);
            const previous_extent = verification.boundary.extent(previous.boundary) orelse continue;
            if (!use_extent.overlaps(previous_extent)) continue;
            if (use.writes or previous.writes) return error.AliasHazard;
        }
    }
}

const Use = struct {
    boundary: *const source.Boundary,
    writes: bool,
};

fn useAt(
    module: *const source.PartitionedModule,
    inputs: []const source.Port,
    outputs: []const source.Port,
    index: usize,
) Use {
    if (index < inputs.len) {
        const boundary_value = module.boundary(inputs[index].boundary).?;
        return .{ .boundary = boundary_value, .writes = inputs[index].access != .read };
    }
    return .{ .boundary = module.boundary(outputs[index - inputs.len].boundary).?, .writes = true };
}

fn verifyProducers(module: *const source.PartitionedModule, id: source.PartitionId, outputs: []const source.Port) verification.Error!void {
    for (outputs) |port| {
        if (port.ownership != .produced) continue;
        for (module.partitions.items) |partition| {
            if (partition.id.value == id.value) continue;
            for (partition.outputs) |previous| {
                if (previous.ownership == .produced and previous.boundary.value == port.boundary.value)
                    return error.DuplicateProducer;
            }
        }
    }
}
