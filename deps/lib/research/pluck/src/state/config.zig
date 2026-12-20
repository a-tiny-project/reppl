const pluck = @import("../root.zig");

const definition_order = pluck.definition_order;
const StateVars = pluck.runtime.StateVars;
const Bdd = pluck.bdd.Bdd;

pub const LazyKCConfig = struct {
    max_depth: ?u32 = null,

    sample_after_max_depth: bool = false,

    use_strict_order: bool = true,

    use_reverse_order: bool = false,

    definition_order: ?*const definition_order.DefinitionOrder = null,

    use_thunk_unions: bool = true,

    disable_validity_tracking: bool = false,

    disable_path_conditions: bool = false,

    time_limit: ?f64 = null,

    ite_limit: ?u64 = null,

    factor_max_branches: usize = 64,

    weight_dd_max_nodes: usize = 0,

    fallback_mode: FallbackMode = .@"error",

    inference_mode: InferenceMode = .exact,

    sample_constraint: ?Bdd = null,

    full_dist: bool = false,

    dual: bool = false,

    vector_size: u32 = 0,

    state_vars: StateVars = StateVars.init(),

    stacktrace: bool = true,

    parallel_wmc: bool = false,

    parallel_wmc_threshold: usize = 16,

    parallel_wmc_threads: ?usize = null,
};

pub const FallbackMode = enum {
    @"error",
    lpsmc,
};

pub const InferenceMode = enum {
    exact,
    lpsmc,
};
