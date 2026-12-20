pub const LimitReason = enum {
    max_depth,
    time_limit,
    ite_limit,
    factor_weight_too_complex,
    lpsmc_work_limit,
    lpsmc_depth_limit,
    lpsmc_work_and_depth_limit,

    pub fn message(self: LimitReason) []const u8 {
        return switch (self) {
            .max_depth => "max_depth limit exceeded (consider increasing --max-depth or using bounded distributions)",
            .time_limit => "time limit exceeded",
            .ite_limit => "BDD work quota exceeded (model may be too complex)",
            .lpsmc_work_limit => "LPSMC work limit reached; distribution unfinished",
            .lpsmc_depth_limit => "LPSMC suspension-depth limit reached; distribution unfinished",
            .lpsmc_work_and_depth_limit => "LPSMC work and suspension-depth limits reached; distribution unfinished",
            .factor_weight_too_complex => "factor weight too complex for exact KC (retry with --fallback-mode=lpsmc)",
        };
    }
};

pub const LazyKCStats = struct {
    pub const MaxBddSamples: usize = 32;

    time_ns: u64 = 0,

    num_forward_calls: u64 = 0,

    limit_reason: ?LimitReason = null,

    program_error: bool = false,

    num_recursive_calls: u64 = 0,

    ite_cache_hits: u64 = 0,

    ite_cache_misses: u64 = 0,

    unique_table_grows: u64 = 0,

    ite_cache_grows: u64 = 0,

    thunk_reuse_hits: u64 = 0,

    thunk_reuse_misses: u64 = 0,

    thunk_evaluations: u64 = 0,

    thunk_cache_hits: u64 = 0,

    variable_count: u64 = 0,

    node_count: u64 = 0,

    wmc_time_ns: u64 = 0,

    refinement_time_ns: u64 = 0,

    refinement_count: u64 = 0,

    bdd_samples_forward_calls: [MaxBddSamples]u64 = @as([MaxBddSamples]u64, @splat(0)),

    bdd_samples_vars: [MaxBddSamples]u64 = @as([MaxBddSamples]u64, @splat(0)),

    bdd_samples_nodes: [MaxBddSamples]u64 = @as([MaxBddSamples]u64, @splat(0)),

    bdd_samples_len: u8 = 0,

    max_factor_guard_branches: usize = 0,
};
