const builtin = @import("builtin");
const ir = @import("core");
const schema = @import("schema");
const composition = @import("../root.zig");

pub const Crossing = union(enum) {
    value: composition.View,
    reference: composition.View,
    handle: schema.Identity,
    none,
};
pub const Dimensions = [composition.source.boundary.max_rank]u64;
pub const Route = struct {
    pipeline: schema.Identity,
    product_stage: []const u8,
    kind: enum { host, array },
    selects: *const fn (*const ir.Operation) bool,
    contains: *const fn (*const ir.Operation) ?[]const u8,
    crossing: *const fn (ir.Type, *Dimensions) Crossing,
    value_law: bool = false,
    demand: ?*const fn (*ir.Operation) @import("placement.zig").Demand = null,
    callback_work: usize = 64,

    pub fn matches(self: Route, op: *const ir.Operation, work: *ir.revision.Work) !bool {
        try work.charge(self.callback_work);
        return self.selects(op);
    }

    pub fn admit(self: Route, op: *const ir.Operation, work: *ir.revision.Work) !?[]const u8 {
        try work.charge(self.callback_work);
        return self.contains(op);
    }

    pub fn view(self: Route, ty: ir.Type, work: *ir.revision.Work, dimensions: *Dimensions) !Crossing {
        try work.charge(self.callback_work);
        const result = self.crossing(ty, dimensions);
        switch (result) {
            .value, .reference => |description| {
                for (0..8) |_| {
                    try work.charge(description.dimensions.len);
                    if (description.byte_strides) |strides| try work.charge(strides.len);
                }
            },
            else => {},
        }
        return result;
    }
};
pub const Limits = struct {
    routes: usize = 8,
    operations: usize = 65536,
    depth: usize = 128,
    facts: usize = 1 << 20,
    snapshot_bytes: usize = 64 << 20,
    graph_bytes: usize = 16 << 20,
    cuts: usize = 1 << 20,
    work: usize = 1 << 30,
    revision: ir.revision.Limits = .{},
};
pub const Request = struct {
    routes: []const Route,
    limits: Limits = .{},
    concurrency_exclusive: bool = false,
    allow_external_host_calls: bool = false,
    allow_recursive_generated_calls: bool = false,
    entry_values: []const ValueKey = &.{},
    corrupt_fold: if (builtin.is_test) bool else void = if (builtin.is_test) false else {},
};
pub const ValueKey = struct { owner: u32, index: u32, kind: enum { result, argument } };
pub const Partition = struct { route: u8, block: u32, first: u32 };
pub const Direction = enum { input, output };
pub const Cut = struct {
    partition: u32,
    direction: Direction,
    value: ValueKey,
    view: composition.View,
    host_value: bool,
};
pub const Order = struct { block: u32, operation: u32, partition: ?u32 };
pub const Refusal = struct {
    code: Code,
    operation: ?u32 = null,
    route: ?u8 = null,
    reason: ?[]const u8 = null,
    location: ir.Location = .unknown,
    operation_name: ?[]const u8 = null,
    route_identity: ?schema.Identity = null,
    limit: usize = 0,
    used: usize = 0,
    requested: usize = 0,
    pub const Code = enum {
        RegistryUnsealed,
        DuplicateRoute,
        HostRouteCount,
        AmbiguousRoute,
        Unpartitionable,
        RegionNotCompilable,
        ReferenceCrossesPartition,
        HandleCrossesPartition,
        BoundaryTypeNotViewed,
        BoundaryViewMismatch,
        AliasBearingCrossing,
        ResourceBearingCrossing,
        ValueEvidenceMissing,
        RouteValueLawBroken,
        UnresolvedCallTarget,
        NoEntry,
        OpaqueValueInControl,
        OpaqueValueInCall,
        OpaqueValueUsed,
        CensusLimit,
        SnapshotLimit,
        SnapshotUnsupported,
        FactsLimit,
        GraphLimit,
        CutLimit,
        SymbolLimit,
        SymbolCaptureUnsupported,
        CallGraphLimit,
        GeneratedCallInRecursion,
        CallbackReenters,
        ProductLimit,
        InvalidDraft,
        PreservationViolated,
        WitnessLimit,
        PartitionWorkExhausted,
    };
};
