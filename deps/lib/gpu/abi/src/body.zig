pub const Profile = struct {
    name: []const u8,
    target: enum { cpu, cuda },
    cuda_sm: ?u32 = null,
    driver_version: ?u32 = null,
};

pub const Resources = struct {
    profile: Profile,
    registers_per_thread: ?u32 = null,
    local_bytes_per_thread: ?u64 = null,
    stack_bytes_per_thread: ?u64 = null,
    spill_load_bytes: ?u64 = null,
    spill_store_bytes: ?u64 = null,
    static_shared_bytes: ?u64 = null,
    max_dynamic_shared_bytes: ?u64 = null,
    constant_bytes: ?u64 = null,
    code_bytes: ?u64 = null,
    max_threads_per_block: ?u32 = null,
    threads_per_block: ?u32 = null,
    active_blocks_per_multiprocessor: ?u32 = null,
};

pub const Policy = struct {
    max_code_bytes: ?u64 = null,
    max_stack_bytes_per_thread: ?u64 = null,
    max_local_bytes_per_thread: ?u64 = null,
    max_spill_load_bytes: ?u64 = null,
    max_spill_store_bytes: ?u64 = null,
    min_active_blocks_per_multiprocessor: ?u32 = null,
};

pub const Resource = enum {
    target_profile,
    loaded_images,
    mapped_image_bytes,
    image_sections,
    image_imports,
    image_relocations,
    external_symbols,
    external_name_bytes,
    graph_nodes,
    graph_edges,
    source_bytes,
    emitted_bytes,
    compile_work,
    virtual_words,
    virtual_predicates,
    parameter_bytes,
    static_shared_bytes_bound,
    dynamic_shared_bytes_minimum,
    code_bytes,
    registers_per_thread,
    local_allocation_bytes,
    shared_allocation_bytes,
    stack_bytes_per_thread,
    local_bytes_per_thread,
    spill_load_bytes,
    spill_store_bytes,
    threads_per_block,
    active_blocks_per_multiprocessor,
};

pub const Refusal = struct {
    kind: enum { missing_measurement, launch_feasibility, performance_policy, compilation_policy, loading_policy },
    resource: Resource,
    limit: u64,
    observed: ?u64,
    in_use: u64 = 0,
    request: ?u64 = null,
};

pub fn admit(resources: Resources, policy: Policy) ?Refusal {
    if (resources.profile.name.len == 0) return missing(.target_profile, 0);
    if (resources.profile.target == .cpu and resources.code_bytes == null) return missing(.code_bytes, 0);
    if (resources.profile.target == .cuda) {
        if (resources.registers_per_thread == null) return missing(.registers_per_thread, 0);
        if (resources.local_bytes_per_thread == null) return missing(.local_allocation_bytes, 0);
        if (resources.static_shared_bytes == null) return missing(.shared_allocation_bytes, 0);
        const threads = resources.threads_per_block orelse return missing(.threads_per_block, 1);
        const limit = resources.max_threads_per_block orelse return missing(.threads_per_block, threads);
        if (threads == 0 or threads > limit) return .{
            .kind = .launch_feasibility,
            .resource = .threads_per_block,
            .limit = limit,
            .observed = threads,
        };
        const active = resources.active_blocks_per_multiprocessor orelse return missing(.active_blocks_per_multiprocessor, 1);
        if (active == 0) return .{
            .kind = .launch_feasibility,
            .resource = .active_blocks_per_multiprocessor,
            .limit = 1,
            .observed = 0,
        };
    }
    const checks = .{
        .{ Resource.code_bytes, policy.max_code_bytes, resources.code_bytes },
        .{ Resource.stack_bytes_per_thread, policy.max_stack_bytes_per_thread, resources.stack_bytes_per_thread },
        .{ Resource.local_bytes_per_thread, policy.max_local_bytes_per_thread, resources.local_bytes_per_thread },
        .{ Resource.spill_load_bytes, policy.max_spill_load_bytes, resources.spill_load_bytes },
        .{ Resource.spill_store_bytes, policy.max_spill_store_bytes, resources.spill_store_bytes },
    };
    inline for (checks) |check| {
        if (check[1]) |limit| {
            const observed = check[2] orelse return missing(check[0], limit);
            if (observed > limit) return .{
                .kind = .compilation_policy,
                .resource = check[0],
                .limit = limit,
                .observed = observed,
            };
        }
    }
    if (policy.min_active_blocks_per_multiprocessor) |floor| {
        const active = resources.active_blocks_per_multiprocessor orelse return missing(.active_blocks_per_multiprocessor, floor);
        if (active < floor) return .{
            .kind = .performance_policy,
            .resource = .active_blocks_per_multiprocessor,
            .limit = floor,
            .observed = active,
        };
    }
    return null;
}

fn missing(resource: Resource, limit: u64) Refusal {
    return .{ .kind = .missing_measurement, .resource = resource, .limit = limit, .observed = null };
}

pub const EmissionResources = struct {
    target: enum { ptx },
    virtual_words: u64 = 0,
    virtual_predicates: u64 = 0,
    parameter_bytes: u64 = 0,
    parameter_alignment: u32 = 1,
    static_shared_bytes_bound: u64 = 0,
    dynamic_shared_bytes_minimum: u64 = 0,
};

pub const CompilationResources = struct {
    emission_complete: bool = false,
    emission: ?EmissionResources = null,
    graph_nodes: u64,
    graph_edges: u64,
    source_bytes: u64,
    emitted_bytes: u64 = 0,
    compile_work: u64 = 0,
    intrinsic_body_bytes: u64 = 0,
    intrinsic_table_bytes: u64 = 0,
    intrinsic_table_data_bytes: u64 = 0,
    intrinsic_scratch_words: u64 = 0,
    intrinsic_predicates: u32 = 0,
};

pub const CompilationPolicy = struct {
    max_graph_nodes: ?u64 = null,
    max_graph_edges: ?u64 = null,
    max_source_bytes: ?u64 = null,
    max_emitted_bytes: ?u64 = null,
    max_compile_work: ?u64 = null,
    max_virtual_words: ?u64 = null,
    max_virtual_predicates: ?u64 = null,
    max_parameter_bytes: ?u64 = null,
    max_static_shared_bytes: ?u64 = null,
    max_dynamic_shared_bytes: ?u64 = null,

    pub fn intersect(self: CompilationPolicy, other: CompilationPolicy) CompilationPolicy {
        var result: CompilationPolicy = .{};
        inline for (@typeInfo(CompilationPolicy).@"struct".field_names) |field| {
            const left = @field(self, field);
            const right = @field(other, field);
            @field(result, field) = if (left) |limit| if (right) |other_limit| @min(limit, other_limit) else limit else right;
        }
        return result;
    }
};

pub fn admitCompilation(resources: CompilationResources, policy: CompilationPolicy) ?Refusal {
    const checks = .{
        .{ Resource.graph_nodes, policy.max_graph_nodes, resources.graph_nodes },
        .{ Resource.graph_edges, policy.max_graph_edges, resources.graph_edges },
        .{ Resource.source_bytes, policy.max_source_bytes, resources.source_bytes },
        .{ Resource.emitted_bytes, policy.max_emitted_bytes, resources.emitted_bytes },
        .{ Resource.compile_work, policy.max_compile_work, resources.compile_work },
    };
    inline for (checks) |check| if (check[1]) |limit| {
        if (check[2] > limit) return .{ .kind = .compilation_policy, .resource = check[0], .limit = limit, .observed = check[2], .request = check[2] };
    };
    if (resources.emission_complete) {
        const emission = resources.emission;
        const emitted_checks = .{
            .{ Resource.virtual_words, policy.max_virtual_words, if (emission) |facts| facts.virtual_words else null },
            .{ Resource.virtual_predicates, policy.max_virtual_predicates, if (emission) |facts| facts.virtual_predicates else null },
            .{ Resource.parameter_bytes, policy.max_parameter_bytes, if (emission) |facts| facts.parameter_bytes else null },
            .{ Resource.static_shared_bytes_bound, policy.max_static_shared_bytes, if (emission) |facts| facts.static_shared_bytes_bound else null },
            .{ Resource.dynamic_shared_bytes_minimum, policy.max_dynamic_shared_bytes, if (emission) |facts| facts.dynamic_shared_bytes_minimum else null },
        };
        inline for (emitted_checks) |check| if (check[1]) |limit| {
            const observed = check[2] orelse return missing(check[0], limit);
            if (observed > limit) return .{ .kind = .compilation_policy, .resource = check[0], .limit = limit, .observed = observed, .request = observed };
        };
    }
    return null;
}

pub fn admitRetainedCompilation(resources: ?CompilationResources, policy: CompilationPolicy) ?Refusal {
    var current = resources orelse {
        const selected = .{
            .{ Resource.graph_nodes, policy.max_graph_nodes },
            .{ Resource.graph_edges, policy.max_graph_edges },
            .{ Resource.source_bytes, policy.max_source_bytes },
            .{ Resource.emitted_bytes, policy.max_emitted_bytes },
            .{ Resource.compile_work, policy.max_compile_work },
            .{ Resource.virtual_words, policy.max_virtual_words },
            .{ Resource.virtual_predicates, policy.max_virtual_predicates },
            .{ Resource.parameter_bytes, policy.max_parameter_bytes },
            .{ Resource.static_shared_bytes_bound, policy.max_static_shared_bytes },
            .{ Resource.dynamic_shared_bytes_minimum, policy.max_dynamic_shared_bytes },
        };
        inline for (selected) |check| if (check[1]) |limit| return missing(check[0], limit);
        return null;
    };
    current.emission_complete = true;
    return admitCompilation(current, policy);
}

pub const Snapshot = struct {
    value: Resources,
    name_storage: [256]u8 = @splat(0),
    name_length: u16,
    name_truncated: bool,

    pub fn init(value: Resources) Snapshot {
        var result = Snapshot{ .value = value, .name_length = @intCast(@min(value.profile.name.len, 256)), .name_truncated = value.profile.name.len > 256 };
        @memcpy(result.name_storage[0..result.name_length], value.profile.name[0..result.name_length]);
        result.value.profile.name = &.{};
        return result;
    }

    pub fn resources(self: *const Snapshot) Resources {
        var value = self.value;
        value.profile.name = self.name_storage[0..self.name_length];
        return value;
    }
};
