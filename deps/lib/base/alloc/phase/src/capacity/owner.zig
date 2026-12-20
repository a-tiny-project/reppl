pub const OwnerShape = struct {
    storage_source: StorageSource,
    overload_shape: OverloadShape,

    pub const StorageSource = enum {
        allocator_backed,
        caller_provisioned,
    };

    pub const OverloadShape = enum {
        exact,
        rejecting,
    };

    pub const allocator_exact: OwnerShape = .{
        .storage_source = .allocator_backed,
        .overload_shape = .exact,
    };

    pub const allocator_rejecting: OwnerShape = .{
        .storage_source = .allocator_backed,
        .overload_shape = .rejecting,
    };

    pub const provisioned_exact: OwnerShape = .{
        .storage_source = .caller_provisioned,
        .overload_shape = .exact,
    };

    pub const provisioned_rejecting: OwnerShape = .{
        .storage_source = .caller_provisioned,
        .overload_shape = .rejecting,
    };
};

pub const WorkLimits = struct {
    transition_steps_max: usize,
    cleanup_steps_per_call_max: usize,
    cleanup_calls_at_capacity_max: usize,
};
