pub const key_excerpt_bytes: usize = 1024;

pub const Name = extern struct {
    bytes: [65]u8 = @splat(0),
    length: u32 = 0,
    truncated: u32 = 0,
};

pub const Message = extern struct {
    bytes: [193]u8 = @splat(0),
    length: u32 = 0,
    truncated: u32 = 0,
};

pub const Excess = extern struct {
    present: u32 = 0,
    bound: Name = .{},
    limit: u64 = 0,
    in_use: u64 = 0,
    request: u64 = 0,
};

pub const LocationFrame = extern struct {
    relation: u32 = 0,
    kind: u32 = 0,
    label: Name = .{},
    line: u32 = 0,
    column: u32 = 0,
    end_line: u32 = 0,
    end_column: u32 = 0,
    start_byte: u64 = 0,
    end_byte: u64 = 0,
};

pub const Location = extern struct {
    present: u32 = 0,
    count: u32 = 0,
    truncated: u32 = 0,
    frames: [4]LocationFrame = @splat(.{}),
    rendered: Message = .{},
};

pub const Cause = extern struct {
    present: u32 = 0,
    error_name: Name = .{},
    operation_present: u32 = 0,
    operation: Name = .{},
    message: Message = .{},
    location: Location = .{},
    excess: Excess = .{},
};

pub const BackendRefusal = extern struct {
    present: u32 = 0,
    clause: u32 = 0,
    operation: Name = .{},
    subject: u32 = 0,
    subject_name: Name = .{},
    helper: u32 = 0,
    figures: u32 = 0,
    limit: u64 = 0,
    in_use: u64 = 0,
    request: u64 = 0,
    required: u64 = 0,
    reported: u64 = 0,
};

pub const Preparation = extern struct {
    present: u32 = 0,
    kind: u32 = 0,
    pipeline: Name = .{},
    pass_present: u32 = 0,
    pass_name: Name = .{},
    target_operation: Name = .{},
    target_symbol_present: u32 = 0,
    target_symbol: Name = .{},
    verifier_present: u32 = 0,
    verifier_error: Name = .{},
    worker_count: u64 = 0,
    cause: Cause = .{},
};

pub const Allocation = extern struct {
    present: u32 = 0,
    term: u32 = 0,
    reason: u32 = 0,
    quota: u64 = 0,
    reservation: u64 = 0,
    actual_allocation: u64 = 0,
    request: u64 = 0,
    retained_reservation: u64 = 0,
    transient_reservation: u64 = 0,
};

pub const Measurement = extern struct {
    present: u32 = 0,
    value: u64 = 0,
};

pub const BodyRefusal = extern struct {
    present: u32 = 0,
    kind: u32 = 0,
    resource: u32 = 0,
    limit: u64 = 0,
    observed: Measurement = .{},
    in_use: u64 = 0,
    request: Measurement = .{},
};

pub const ProfileName = extern struct {
    bytes: [257]u8 = @splat(0),
    length: u32 = 0,
    truncated: u32 = 0,
};

pub const BodySnapshot = extern struct {
    present: u32 = 0,
    profile: ProfileName = .{},
    target: u32 = 0,
    cuda_sm: Measurement = .{},
    driver_version: Measurement = .{},
    registers_per_thread: Measurement = .{},
    local_bytes_per_thread: Measurement = .{},
    stack_bytes_per_thread: Measurement = .{},
    spill_load_bytes: Measurement = .{},
    spill_store_bytes: Measurement = .{},
    static_shared_bytes: Measurement = .{},
    max_dynamic_shared_bytes: Measurement = .{},
    constant_bytes: Measurement = .{},
    code_bytes: Measurement = .{},
    max_threads_per_block: Measurement = .{},
    threads_per_block: Measurement = .{},
    active_blocks_per_multiprocessor: Measurement = .{},
};

pub const BodyAdmission = extern struct {
    present: u32 = 0,
    kernel_present: u32 = 0,
    kernel: u64 = 0,
    work_present: u32 = 0,
    work: u64 = 0,
    refusal: BodyRefusal = .{},
    measured: BodySnapshot = .{},
};

pub const Kernel = extern struct {
    body_refusal: BodyRefusal = .{},
    present: u32 = 0,
    stage_present: u32 = 0,
    stage: u32 = 0,
    work_present: u32 = 0,
    work: u64 = 0,
    segment_present: u32 = 0,
    segment: Name = .{},
    requested_bytes: u64 = 0,
    refusal: BackendRefusal = .{},
    cause: Cause = .{},
    allocation: Allocation = .{},
};

pub const Failure = extern struct {
    body: BodyAdmission = .{},
    present: u32 = 0,
    stage: u32 = 0,
    error_present: u32 = 0,
    error_name: Name = .{},
    preparation: Preparation = .{},
    kernel: Kernel = .{},
    load: BackendRefusal = .{},
};

pub const InvocationRecord = extern struct {
    handle: u64 = 0,
    observation_present: u32 = 0,
    completed: u32 = 0,
    status: u64 = 0,
    lane_exhaustion: u32 = 0,
    accepted_launches: u64 = 0,
    nonempty_grid_launches: u64 = 0,
    launch_count_saturated: u32 = 0,
    draw_present: u32 = 0,
    profile: u32 = 0,
    draw_input: [3]u64 = @splat(0),
    cursor_before: [4]u64 = @splat(0),
    cursor_after: [4]u64 = @splat(0),
    accy: Failure = .{},
    excess: Excess = .{},
};

pub const Refusal = extern struct {
    stage: i32 = -1,
    error_name: Name = .{},
    operation_present: u32 = 0,
    operation: Name = .{},
    exhausted_region: i32 = -1,
    exhausted_segment: Name = .{},
    exhausted_limit: u64 = 0,
    exhausted_in_use: u64 = 0,
    exhausted_request: u64 = 0,
    exhausted_module: u64 = 0,
    uncarried_key_bytes: u64 = 0,
    uncarried_start: u64 = 0,
    uncarried_end: u64 = 0,
    uncarried_key: [key_excerpt_bytes]u8 = @splat(0),
    accy: Failure = .{},
    function_present: u32 = 0,
    function: Name = .{},
    symbol_present: u32 = 0,
    symbol: Name = .{},
    detail_present: u32 = 0,
    detail: Message = .{},
};

pub const refusal_abi_version: u32 = 2;
pub const call_record_abi_version: u32 = 2;
