const std = @import("std");
const choir = @import("choir");
const choir_load = @import("choir_load");
const executable = @import("../../root.zig");
const cpu = @import("root.zig");

const Allocator = std.mem.Allocator;
const ChoirComposition = choir.composition;

pub fn materializeCpuObject(
    compilation: *cpu.CpuObjectCompilation,
    allocator: Allocator,
    module: *const ChoirComposition.CompositionModule,
    fragment: *const ChoirComposition.Fragment,
) !ChoirComposition.MaterializedFragment {
    return materializeWithPolicy(compilation, allocator, module, fragment, compilation.executable_policy);
}

pub fn materializeCpuObjectWithExecutablePolicy(
    compilation: *cpu.CpuObjectCompilation,
    allocator: Allocator,
    module: *const ChoirComposition.CompositionModule,
    fragment: *const ChoirComposition.Fragment,
    policy: choir_load.ExecutablePolicy,
) !ChoirComposition.MaterializedFragment {
    return materializeWithPolicy(compilation, allocator, module, fragment, policy);
}

fn materializeWithPolicy(
    compilation: *cpu.CpuObjectCompilation,
    allocator: Allocator,
    module: *const ChoirComposition.CompositionModule,
    fragment: *const ChoirComposition.Fragment,
    policy: ?choir_load.ExecutablePolicy,
) !ChoirComposition.MaterializedFragment {
    try verifyDurableFragment(compilation, module, fragment);
    const compiled_fragment = compilation.compiled_fragment orelse return error.AlreadyMaterialized;
    const state = try allocator.create(cpu.runtime.State);
    errdefer allocator.destroy(state);
    state.* = if (policy) |explicit|
        try cpu.runtime.State.initWithExecutablePolicy(allocator, fragment.id, explicit)
    else
        cpu.runtime.State.init(allocator, fragment.id);
    var state_owned = true;
    errdefer if (state_owned) {
        state.deinitUnloaded();
    };

    const runtime_input_sizes = try retainByteSizes(
        allocator,
        compilation.metadata.input_boundaries,
    );
    var input_sizes_owned = true;
    errdefer if (input_sizes_owned) allocator.free(runtime_input_sizes);
    const runtime_output_sizes = try retainByteSizes(
        allocator,
        compilation.metadata.output_boundaries,
    );
    var output_sizes_owned = true;
    errdefer if (output_sizes_owned) allocator.free(runtime_output_sizes);

    compilation.compiled_fragment = null;
    const load_options = executable.FragmentCompilerOptions{
        .artifact_format = .cpu_object,
        .tuning = .ofArtifact(.launch, compilation.launch_tuning_artifact),
    };
    const loaded_fragment = try executable.loadFragment(
        allocator,
        state.handle(),
        compiled_fragment,
        load_options,
    );
    var loaded_owned = true;
    errdefer if (loaded_owned) loaded_fragment.deinit();

    try state.install(loaded_fragment, runtime_input_sizes, runtime_output_sizes);
    state_owned = false;
    loaded_owned = false;
    input_sizes_owned = false;
    output_sizes_owned = false;

    return .{
        .state = state,
        .vtable = &cpu.runtime.vtable,
    };
}

fn verifyDurableFragment(
    compilation: *const cpu.CpuObjectCompilation,
    module: *const ChoirComposition.CompositionModule,
    fragment: *const ChoirComposition.Fragment,
) !void {
    if (fragment.id.value != compilation.fragment_id.value) return error.FragmentMismatch;
    if (!fragment.pipeline_input.eql(compilation.input_product)) return error.ProductMismatch;
    if (!artifactsEqual(fragment.artifacts, compilation.metadata.artifacts)) {
        return error.ArtifactMismatch;
    }
    const partition = module.source_module.partition(fragment.partition) orelse
        return error.FragmentMismatch;
    if (partition.inputs.len != compilation.metadata.input_boundaries.len or
        partition.outputs.len != compilation.metadata.output_boundaries.len)
    {
        return error.BoundaryMismatch;
    }
    for (partition.inputs, compilation.metadata.input_boundaries) |boundary_id, metadata| {
        const boundary = module.source_module.boundary(boundary_id.boundary) orelse
            return error.BoundaryMismatch;
        if (!boundaryMatches(boundary, metadata)) return error.BoundaryMismatch;
    }
    for (partition.outputs, compilation.metadata.output_boundaries) |boundary_id, metadata| {
        const boundary = module.source_module.boundary(boundary_id.boundary) orelse
            return error.BoundaryMismatch;
        if (!boundaryMatches(boundary, metadata)) return error.BoundaryMismatch;
    }
    const entry_symbol = compilation.metadata.entrySymbol() orelse return error.ArtifactMismatch;
    for (fragment.exports) |export_value| {
        if (std.mem.eql(u8, export_value.symbol, entry_symbol) and
            export_value.abi_version == ChoirComposition.abi.version) return;
    }
    return error.ArtifactMismatch;
}

fn boundaryMatches(boundary: *const ChoirComposition.Boundary, metadata: ChoirComposition.View) bool {
    const view = boundary.tensor() orelse return false;
    return view.eql(metadata);
}

fn retainByteSizes(
    allocator: Allocator,
    boundaries: []const ChoirComposition.View,
) error{ OutOfMemory, InvalidArtifact }![]usize {
    const byte_sizes = try allocator.alloc(usize, boundaries.len);
    errdefer allocator.free(byte_sizes);
    for (boundaries, byte_sizes) |boundary, *byte_size| {
        byte_size.* = std.math.cast(usize, boundary.byte_size) orelse return error.InvalidArtifact;
    }
    return byte_sizes;
}

fn artifactsEqual(
    actual: []const choir_load.artifact.Artifact,
    expected: []const choir_load.artifact.Artifact,
) bool {
    if (actual.len != expected.len) return false;
    for (actual, expected) |actual_artifact, expected_artifact| {
        if (!actual_artifact.eql(expected_artifact)) return false;
    }
    return true;
}
