pub const default_agent_ite_limit: u64 = 10_000_000;

pub const certify_nodes_max: usize = 100_000;
pub const certify_claims_max: usize = 200_000;
pub const certify_operations_max: usize = 100_000;
pub const certify_variables_max: usize = 4_096;
pub const certify_ite_calls_max: usize = 100_000;

pub const Certify = struct {
    nodes_max: usize = certify_nodes_max,
    claims_max: usize = certify_claims_max,
    operations_max: usize = certify_operations_max,
    variables_max: usize = certify_variables_max,
    ite_calls_max: usize = certify_ite_calls_max,
};
