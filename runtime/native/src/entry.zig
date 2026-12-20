const std = @import("std");

const runtime = @import("runtime.zig");
const conversion = @import("conversion.zig");
const Narrowing = @import("data/image.zig").Narrowing;
const signature = @import("signature.zig");

pub const Outcome = enum(i32) {
    ok = 0,
    module_too_large = 1,
    answer_capacity_too_small = 2,
    unreadable_module = 3,
    working_memory_exhausted = 4,
    answer_too_large = 5,
    no_program = 7,
    execution_unsupported = 9,
    code_generation_refused = 10,
    call_refused = 11,
    mnemonic_not_carried = 12,
    malformed_module = 13,
    result_type_not_carried = 14,
    argument_type_mismatch = 16,
    effectful_function = 17,
    lane_capacity_too_small = 19,
    nesting_depth_exceeded = 23,
    value_lanes_exceeded = 25,
    type_key_too_long = 26,
    type_nodes_exceeded = 27,
    program_table_full = 28,
    signature_mismatch = 29,
    context_memory_exhausted = 30,
    program_memory_exhausted = 31,
    tensor_storage_exceeded = 32,
    workspace_too_small = 33,
    shape_overflow = 34,
    rank_exceeded = 35,
    prefix_sums_exceeded = 36,
    hoisting_changed = 37,
    loop_lanes_exceeded = 38,
    frames_exceeded = 39,
    atoms_exceeded = 40,
    check_unnamed = 42,
    literal_lanes_exceeded = 53,
    literal_bytes_exceeded = 54,
    literal_nodes_exceeded = 55,
    literal_depth_exceeded = 56,
    literal_operations_exceeded = 57,
    hardened_host = 58,
    generator_unseeded = 60,
    chain_out_of_range = 61,
    chain_size_mismatch = 62,
    domain_failure = 64,
    data_policy_missing = 65,
    data_policy_malformed = 66,
    data_arena_limit_exceeded = 67,
    data_input_bound_exceeded = 68,
    data_sorts_exceeded = 69,
    data_children_exceeded = 70,
    data_image_too_small = 71,
    data_image_malformed = 76,
    data_image_refused = 73,
    data_image_not_normal = 74,
    data_row_refused = 75,
    categorical_lanes_exceeded = 77,
    unnamed_refusal = 82,
    closure_storage_exceeded = 83,
    closure_frames_exceeded = 84,
    type_syntax_bytes_exceeded = 85,
    type_syntax_nodes_exceeded = 86,
    type_syntax_depth_exceeded = 87,
    image_capacity_exceeded = 88,
    held_mismatch = 89,
    data_constructors_exceeded = 90,
    data_declarations_exceeded = 91,
    data_workspace_too_small = 92,
};

fn outcomeOf(err: anyerror) Outcome {
    return switch (err) {
        error.ModuleTooLarge => .module_too_large,
        error.LiteralOperationsExceeded => .literal_operations_exceeded,
        error.LiteralDepthExceeded => .literal_depth_exceeded,
        error.LiteralNodesExceeded => .literal_nodes_exceeded,
        error.LiteralBytesExceeded => .literal_bytes_exceeded,
        error.LiteralLanesExceeded => .literal_lanes_exceeded,
        error.AnswerTooLarge => .answer_too_large,
        error.NoProgram => .no_program,
        error.ProgramTableFull => .program_table_full,
        error.SignatureMismatch => .signature_mismatch,
        error.ExecutionUnsupportedOnThisArchitecture => .execution_unsupported,
        error.HardenedHost => .hardened_host,
        error.ImageCapacityExceeded => .image_capacity_exceeded,
        error.GeneratorUnseeded => .generator_unseeded,
        error.ChainOutOfRange => .chain_out_of_range,
        error.ChainSizeMismatch => .chain_size_mismatch,
        error.CompileFailed, error.SymbolRefused => .code_generation_refused,
        error.CallFailed => .call_refused,
        error.DomainFailure => .domain_failure,
        error.ClosureStorageExceeded => .closure_storage_exceeded,
        error.ClosureFramesExceeded => .closure_frames_exceeded,
        error.MnemonicNotCarried => .mnemonic_not_carried,
        error.MalformedModule => .malformed_module,
        error.ResultTypeNotCarried => .result_type_not_carried,
        error.ArgumentTypeMismatch => .argument_type_mismatch,
        error.HeldMismatch => .held_mismatch,
        error.EffectfulFunction => .effectful_function,
        error.LaneCapacityTooSmall => .lane_capacity_too_small,
        error.NestingDepthExceeded => .nesting_depth_exceeded,
        error.ValueLanesExceeded => .value_lanes_exceeded,
        error.TypeKeyTooLong => .type_key_too_long,
        error.DataConstructorsExceeded => .data_constructors_exceeded,
        error.DataDeclarationsExceeded => .data_declarations_exceeded,
        error.DataWorkspaceTooSmall => .data_workspace_too_small,
        error.TypeNodesExceeded => .type_nodes_exceeded,
        error.TypeSyntaxBytesExceeded => .type_syntax_bytes_exceeded,
        error.TypeSyntaxNodesExceeded => .type_syntax_nodes_exceeded,
        error.TypeSyntaxDepthExceeded => .type_syntax_depth_exceeded,
        error.ContextMemoryExhausted => .context_memory_exhausted,
        error.ProgramMemoryExhausted => .program_memory_exhausted,
        error.TensorStorageExceeded => .tensor_storage_exceeded,
        error.WorkspaceTooSmall => .workspace_too_small,
        error.ShapeOverflow => .shape_overflow,
        error.RankExceeded => .rank_exceeded,
        error.PrefixSumsExceeded => .prefix_sums_exceeded,
        error.CategoricalLanesExceeded => .categorical_lanes_exceeded,
        error.HoistingChanged => .hoisting_changed,
        error.LoopLanesExceeded => .loop_lanes_exceeded,
        error.FramesExceeded => .frames_exceeded,
        error.AtomsExceeded => .atoms_exceeded,
        error.DataPolicyMissing => .data_policy_missing,
        error.DataPolicyMalformed => .data_policy_malformed,
        error.DataArenaLimitExceeded => .data_arena_limit_exceeded,
        error.DataInputBoundExceeded => .data_input_bound_exceeded,
        error.DataSortsExceeded => .data_sorts_exceeded,
        error.DataChildrenExceeded => .data_children_exceeded,
        error.DataImageTooSmall => .data_image_too_small,
        error.DataImageMalformed => .data_image_malformed,
        error.DataImageRefused => .data_image_refused,
        error.DataImageNotNormal => .data_image_not_normal,
        error.DataRowRefused => .data_row_refused,
        error.WorkingMemoryExhausted, error.OutOfMemory => .working_memory_exhausted,
        else => .unnamed_refusal,
    };
}

const exhausting = [_]anyerror{
    error.WorkingMemoryExhausted,
    error.ContextMemoryExhausted,
    error.ProgramMemoryExhausted,
    error.TensorStorageExceeded,
    error.ImageCapacityExceeded,
    error.DataWorkspaceTooSmall,
};

const region_status_codes = blk: {
    @setEvalBranchQuota(20_000);
    var codes: [exhausting.len + runtime.count_bounds.len]i32 = undefined;
    for (exhausting, codes[0..exhausting.len]) |err, *code| code.* = @backingInt(outcomeOf(err));
    for (runtime.count_bounds, codes[exhausting.len..]) |bound, *code| code.* = @backingInt(outcomeOf(bound.err));
    std.mem.sort(i32, &codes, {}, std.sort.asc(i32));
    break :blk codes;
};

pub fn namesRegion(status: i32) bool {
    for (region_status_codes) |code| {
        if (code == status) return true;
    }
    return false;
}

fn unreadableOr(outcome: Outcome, decoding: bool) Outcome {
    return if (outcome == .unnamed_refusal and decoding) .unreadable_module else outcome;
}

fn compileOutcome(err: anyerror, record: runtime.Record) Outcome {
    const refused = record.refusal;
    return unreadableOr(outcomeOf(err), refused != null and refused.?.stage == .decode);
}

const operation_abi = @import("operation_abi.zig");
const refusal_projection = @import("refusal_projection.zig");

pub const Refusal = operation_abi.Refusal;

pub fn refusalAbiVersion() callconv(.c) u32 {
    return operation_abi.refusal_abi_version;
}

pub fn callExcess(handle: u64, workspace: [*]const u64, workspace_count: usize, out: *operation_abi.Excess) callconv(.c) i32 {
    out.* = .{};
    const value = runtime.callExcess(handle, workspace[0..workspace_count]) catch |err| return @backingInt(outcomeOf(err));
    out.* = @import("invocation_data.zig").excessOf(value);
    return @backingInt(Outcome.ok);
}

pub fn callRecordAbiVersion() callconv(.c) u32 {
    return operation_abi.call_record_abi_version;
}

pub const Capacity = extern struct {
    programs: u64,
    live: u64,
    context_bytes: u64,
    scratch_bytes: u64,
    engine_bytes: u64,
    mapped_bytes: u64,
    module_bytes: u64,
    answer_bytes: u64,
    lanes: u64,
    nesting_depth: u64,
    loop_lanes: u64,
    type_nodes: u64,
    type_bytes: u64,
    rank: u64,
    prefix_sums: u64,
    frames: u64,
    walks: u64,
    atoms: u64,
    literal_lanes: u64,
    literal_bytes: u64,
    literal_nodes: u64,
    literal_depth: u64,
    literal_operations: u64,
    context_peak: u64,
    scratch_peak: u64,
    engine_peak: u64,
    exhausted_region: i32,
    exhausted_limit: u64,
    exhausted_in_use: u64,
    exhausted_request: u64,
    exhausted_module: u64,
    exhausted_segment: [32]u8,
    data_sorts: u64,
    data_children: u64,
    data_arena_words: u64,
    uncarried_key_bytes: u64,
    uncarried_start: u64,
    uncarried_end: u64,
    uncarried_key: [signature.key_excerpt_bytes]u8,
    closure_frame_bytes: u64,
    data_constructors: u64,
    data_declarations: u64,
    closure_heap_bytes: u64,
};

fn copyName(out: []u8, name: []const u8) void {
    const length = @min(name.len, out.len - 1);
    @memcpy(out[0..length], name[0..length]);
}

pub fn capacity(out: *Capacity) callconv(.c) i32 {
    const found = runtime.capacity();
    const limits = found.limits;
    out.* = .{
        .programs = limits.programs,
        .live = found.live,
        .context_bytes = limits.context_bytes,
        .scratch_bytes = limits.scratch_bytes,
        .engine_bytes = limits.engine_bytes,
        .mapped_bytes = limits.mapped_bytes,
        .module_bytes = limits.module_bytes,
        .answer_bytes = limits.round_trip_bytes,
        .lanes = limits.lanes,
        .nesting_depth = limits.nesting_depth,
        .loop_lanes = limits.loop_lanes,
        .type_nodes = limits.type_nodes,
        .type_bytes = limits.type_bytes,
        .rank = limits.rank,
        .prefix_sums = limits.prefix_sums,
        .frames = limits.frames,
        .walks = limits.walks,
        .atoms = limits.atoms,
        .literal_lanes = limits.literal_lanes,
        .literal_bytes = limits.literal_bytes,
        .literal_nodes = limits.literal_nodes,
        .literal_depth = limits.literal_depth,
        .literal_operations = limits.literal_operations,
        .context_peak = found.context_peak,
        .scratch_peak = found.scratch_peak,
        .engine_peak = found.engine_peak,
        .exhausted_region = -1,
        .exhausted_limit = 0,
        .exhausted_in_use = 0,
        .exhausted_request = 0,
        .exhausted_module = 0,
        .exhausted_segment = @splat(0),
        .data_sorts = limits.data_sorts,
        .data_children = limits.data_children,
        .data_arena_words = limits.data_arena_words,
        .closure_frame_bytes = limits.closure_frame_bytes,
        .data_constructors = limits.data_constructors,
        .data_declarations = limits.data_declarations,
        .closure_heap_bytes = limits.closure_heap_bytes,
        .uncarried_key_bytes = 0,
        .uncarried_start = 0,
        .uncarried_end = 0,
        .uncarried_key = @splat(0),
    };
    if (found.uncarried) |term| {
        out.uncarried_key_bytes = term.key_bytes;
        out.uncarried_start = term.start;
        out.uncarried_end = term.end;
        const excerpt = @min(term.key_bytes, out.uncarried_key.len);
        @memcpy(out.uncarried_key[0..excerpt], term.key[0..excerpt]);
    }
    if (found.exhaustion) |refusal| {
        out.exhausted_region = @backingInt(refusal.region);
        out.exhausted_limit = refusal.limit;
        out.exhausted_in_use = refusal.in_use;
        out.exhausted_request = refusal.request;
        out.exhausted_module = refusal.module_bytes;
        copyName(&out.exhausted_segment, refusal.segment orelse "");
    }
    return @backingInt(Outcome.ok);
}

pub fn compile(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    handle.* = 0;
    const expected = runtime.Expected{
        .argument = argument_key[0..argument_key_length],
        .answer = answer_key[0..answer_key_length],
    };
    var record: runtime.Record = .{};
    var terminal: ?anyerror = null;
    if (refusal) |out| out.* = .{};
    defer if (refusal) |out| {
        out.* = refusal_projection.of(record, terminal);
    };
    handle.* = runtime.compileRecording(module[0..module_length], expected, budget, null, &record) catch |err| {
        terminal = err;
        return @backingInt(compileOutcome(err, record));
    };
    return @backingInt(Outcome.ok);
}

/// Compile a module whose argument is a pair. We keep the module's type keys
/// and bind the first component with `hold` before making any calls.
pub fn compileHolding(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    handle.* = 0;
    const expected = runtime.Expected{
        .argument = argument_key[0..argument_key_length],
        .answer = answer_key[0..answer_key_length],
        .held = true,
    };
    var record: runtime.Record = .{};
    var terminal: ?anyerror = null;
    if (refusal) |out| out.* = .{};
    defer if (refusal) |out| {
        out.* = refusal_projection.of(record, terminal);
    };
    handle.* = runtime.compileRecording(module[0..module_length], expected, budget, null, &record) catch |err| {
        terminal = err;
        return @backingInt(compileOutcome(err, record));
    };
    return @backingInt(Outcome.ok);
}

pub fn hold(handle: u64, words: [*]const u64, count: usize) callconv(.c) i32 {
    runtime.hold(handle, words[0..count]) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn compileState(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    handle.* = 0;
    const expected = runtime.Expected{
        .argument = argument_key[0..argument_key_length],
        .answer = answer_key[0..answer_key_length],
        .held = true,
        .stateful = true,
    };
    var record: runtime.Record = .{};
    var terminal: ?anyerror = null;
    if (refusal) |out| out.* = .{};
    defer if (refusal) |out| {
        out.* = refusal_projection.of(record, terminal);
    };
    handle.* = runtime.compileRecording(module[0..module_length], expected, budget, null, &record) catch |err| {
        terminal = err;
        return @backingInt(compileOutcome(err, record));
    };
    return @backingInt(Outcome.ok);
}

pub fn rebindState(handle: u64, words: [*]const u64, count: usize) callconv(.c) i32 {
    runtime.rebindState(handle, words[0..count]) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn readState(handle: u64, out: [*]u64, capacity_words: usize, written: *usize) callconv(.c) i32 {
    written.* = 0;
    written.* = runtime.readState(handle, out[0..capacity_words]) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn stateSlotCount(handle: u64, count: *usize) callconv(.c) i32 {
    count.* = 0;
    count.* = runtime.stateSlotCount(handle) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn stateSlotWords(handle: u64, slot_index: usize, words: *u64) callconv(.c) i32 {
    words.* = 0;
    words.* = runtime.stateSlotWords(handle, slot_index) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn rebindStateSlot(handle: u64, slot_index: usize, words: [*]const u64, count: usize) callconv(.c) i32 {
    runtime.rebindStateSlot(handle, slot_index, words[0..count]) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn readStateSlot(handle: u64, slot_index: usize, out: [*]u64, capacity_words: usize, written: *usize) callconv(.c) i32 {
    written.* = 0;
    written.* = runtime.readStateSlot(handle, slot_index, out[0..capacity_words]) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn invoke(
    handle: u64,
    arguments: []const u64,
    segment: ?[]const u64,
    answer: []u64,
    workspace: []u64,
    chain: ?[*]u64,
    chain_bytes: usize,
    written: *usize,
    observed: *runtime.CallRecord,
) i32 {
    written.* = 0;
    observed.* = .{ .handle = handle };
    const state = if (chain) |words| chainOf(words, chain_bytes) catch |err| return @backingInt(outcomeOf(err)) else null;
    const result: runtime.DataCallError!usize = if (segment) |data|
        runtime.callDataConstRecording(handle, arguments, data, answer, workspace, state, observed)
    else if (state) |cursor|
        runtime.callChainRecording(handle, arguments, answer, workspace, cursor, observed)
    else
        runtime.callRecording(handle, arguments, answer, workspace, observed);
    written.* = result catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn call(
    handle: u64,
    arguments: [*]const u64,
    argument_count: usize,
    answer: [*]u64,
    answer_capacity: usize,
    workspace: [*]u64,
    workspace_capacity: usize,
    written: *usize,
) callconv(.c) i32 {
    var observed: runtime.CallRecord = undefined;
    return invoke(handle, arguments[0..argument_count], null, answer[0..answer_capacity], workspace[0..workspace_capacity], null, 0, written, &observed);
}

pub fn callChain(
    handle: u64,
    arguments: [*]const u64,
    argument_count: usize,
    answer: [*]u64,
    answer_capacity: usize,
    workspace: [*]u64,
    workspace_capacity: usize,
    chain: [*]u64,
    chain_bytes: usize,
    written: *usize,
) callconv(.c) i32 {
    var observed: runtime.CallRecord = undefined;
    return invoke(handle, arguments[0..argument_count], null, answer[0..answer_capacity], workspace[0..workspace_capacity], chain, chain_bytes, written, &observed);
}

pub fn callData(
    handle: u64,
    arguments: [*]u64,
    argument_count: usize,
    segment: [*]const u64,
    segment_words: usize,
    answer: [*]u64,
    answer_capacity: usize,
    workspace: [*]u64,
    workspace_capacity: usize,
    chain: ?[*]u64,
    chain_bytes: usize,
    written: *usize,
) callconv(.c) i32 {
    written.* = 0;
    const state = if (chain) |words| chainOf(words, chain_bytes) catch |err|
        return @backingInt(outcomeOf(err)) else null;
    written.* = runtime.callData(
        handle,
        arguments[0..argument_count],
        segment[0..segment_words],
        answer[0..answer_capacity],
        workspace[0..workspace_capacity],
        state,
    ) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn seedChain(chain: [*]u64, chain_bytes: usize, seed: u64, index: u64) callconv(.c) i32 {
    const state = chainOf(chain, chain_bytes) catch |err| return @backingInt(outcomeOf(err));
    runtime.seedChain(state, seed, index) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn wordOn(chain: [*]u64, chain_bytes: usize, word: *u64) callconv(.c) i32 {
    word.* = 0;
    const state = chainOf(chain, chain_bytes) catch |err| return @backingInt(outcomeOf(err));
    if (std.mem.allEqual(u64, state, 0)) return @backingInt(Outcome.generator_unseeded);
    word.* = runtime.wordOn(state);
    return @backingInt(Outcome.ok);
}

pub fn nextChain(from: [*]const u64, to: [*]u64, chain_bytes: usize) callconv(.c) i32 {
    const state = chainOf(to, chain_bytes) catch |err| return @backingInt(outcomeOf(err));
    runtime.nextChain(from[0..4], state) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

fn chainOf(chain: [*]u64, chain_bytes: usize) runtime.Error!*[4]u64 {
    if (chain_bytes != @sizeOf([4]u64)) return runtime.Error.ChainSizeMismatch;
    return chain[0..4];
}

pub fn needs(
    handle: u64,
    answer_lanes: *u64,
    workspace_bytes: *u64,
    data_words_present: *u64,
    data_words: *u64,
    data_input_words_present: *u64,
    data_input_words: *u64,
) callconv(.c) i32 {
    answer_lanes.* = 0;
    workspace_bytes.* = 0;
    data_words_present.* = 0;
    data_words.* = 0;
    data_input_words_present.* = 0;
    data_input_words.* = 0;
    const found = runtime.needs(handle) catch |err| return @backingInt(outcomeOf(err));
    answer_lanes.* = found.answer_lanes;
    workspace_bytes.* = found.workspace_bytes;
    data_words_present.* = @intFromBool(found.data_words != null);
    data_words.* = found.data_words orelse 0;
    data_input_words_present.* = @intFromBool(found.data_input_words != null);
    data_input_words.* = found.data_input_words orelse 0;
    return @backingInt(Outcome.ok);
}

pub fn dataWorkspaceNeed(handle: u64, segment_words: u64, workspace_bytes: *u64) callconv(.c) i32 {
    workspace_bytes.* = 0;
    const found = runtime.dataNeeds(handle, segment_words) catch |err| return @backingInt(outcomeOf(err));
    workspace_bytes.* = found.workspace_bytes;
    return @backingInt(Outcome.ok);
}

pub fn arenaExhausted(handle: u64, workspace: [*]const u64, workspace_capacity: usize, words: *u64) callconv(.c) i32 {
    words.* = 0;
    words.* = runtime.arenaExhausted(handle, workspace[0..workspace_capacity]) catch |err|
        return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn imageNeed(
    handle: u64,
    workspace: [*]const u64,
    workspace_capacity: usize,
    words: *u64,
) callconv(.c) i32 {
    words.* = 0;
    words.* = runtime.imageNeed(handle, workspace[0..workspace_capacity]) catch |err|
        return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn arenaUsed(
    handle: u64,
    workspace: [*]const u64,
    workspace_capacity: usize,
    words: *u64,
) callconv(.c) i32 {
    words.* = 0;
    words.* = runtime.arenaUsed(handle, workspace[0..workspace_capacity]) catch |err|
        return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn capture(
    handle: u64,
    key: [*]const u8,
    key_bytes: usize,
    narrowing: u32,
    answer: [*]const u64,
    answer_words: usize,
    workspace: [*]const u64,
    workspace_capacity: usize,
    out: [*]u64,
    out_capacity: usize,
    written: *usize,
    held: *u32,
) callconv(.c) i32 {
    written.* = 0;
    held.* = 0;
    const policy = std.enums.fromInt(Narrowing, narrowing) orelse
        return @backingInt(Outcome.data_image_malformed);
    switch (runtime.capture(
        handle,
        key[0..key_bytes],
        policy,
        answer[0..answer_words],
        workspace[0..workspace_capacity],
        out[0..out_capacity],
    )) {
        .missing => {},
        .held => |words| {
            written.* = words;
            held.* = 1;
        },
        .unobserved => |err| return @backingInt(outcomeOf(err)),
    }
    return @backingInt(Outcome.ok);
}

pub fn segmentNeed(handle: u64, workspace: [*]const u64, workspace_capacity: usize, words: *u64) callconv(.c) i32 {
    words.* = runtime.segmentNeed(handle, workspace[0..workspace_capacity]) catch |err|
        return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn captureSegment(
    handle: u64,
    narrowing: u32,
    answer: [*]u64,
    answer_words: usize,
    workspace: [*]const u64,
    workspace_capacity: usize,
    out: [*]u64,
    out_capacity: usize,
    written: *usize,
) callconv(.c) i32 {
    written.* = 0;
    const policy = std.enums.fromInt(Narrowing, narrowing) orelse
        return @backingInt(Outcome.data_image_malformed);
    written.* = runtime.captureSegment(
        handle,
        policy,
        answer[0..answer_words],
        workspace[0..workspace_capacity],
        out[0..out_capacity],
    ) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn release(handle: u64) callconv(.c) i32 {
    runtime.release(handle) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn reseed(seed: u64) callconv(.c) i32 {
    runtime.reseed(seed);
    return @backingInt(Outcome.ok);
}

pub fn check(mode: u8, previous: *u8) callconv(.c) i32 {
    const chosen = std.enums.fromInt(runtime.Check, mode) orelse
        return @backingInt(Outcome.check_unnamed);
    previous.* = @backingInt(runtime.check(chosen));
    return @backingInt(Outcome.ok);
}

pub fn roundTripBytes(
    module: [*]const u8,
    module_length: usize,
    answer: [*]u8,
    answer_capacity: usize,
    written: *usize,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    written.* = 0;
    var record: runtime.Record = .{};
    var terminal: ?anyerror = null;
    if (refusal) |out| out.* = .{};
    defer if (refusal) |out| {
        out.* = refusal_projection.of(record, terminal);
    };
    written.* = runtime.roundTripRecording(module[0..module_length], answer[0..answer_capacity], &record) catch |err| {
        terminal = err;
        return @backingInt(unreadableOr(outcomeOf(err), true));
    };
    return @backingInt(Outcome.ok);
}

const testing = std.testing;
const test_budget: u64 = 1 << 20;
const fixtures = @import("fixtures.zig");

const ForeignCompile = struct {
    bytes: []const u8,
    argument: []const u8,
    status: i32 = -1,
    refusal: Refusal = undefined,

    fn run(self: *ForeignCompile, go: *const std.atomic.Value(bool)) void {
        while (!go.load(.acquire)) std.atomic.spinLoopHint();
        var handle: u64 = 0;
        self.status = compile(self.bytes.ptr, self.bytes.len, self.argument.ptr, self.argument.len, "bool", 4, test_budget, &handle, &self.refusal);
        if (self.status == @backingInt(Outcome.ok)) _ = release(handle);
    }
};

const Held = struct {
    alarm: u64,
    identity: u64,

    const key = "product(bool,real)";
    const words = [_]u64{ 1, @bitCast(@as(f64, -3.25)) };

    fn init(allocator: std.mem.Allocator) !Held {
        const alarm = try runtime.fixtureBytes(allocator, fixtures.buildSampler, .{ 19, 118 });
        defer allocator.free(alarm);
        const identity = try runtime.fixtureBytes(allocator, fixtures.buildIdentity, .{key});
        defer allocator.free(identity);
        var held: Held = undefined;
        try testing.expectEqual(
            @backingInt(Outcome.ok),
            compile(alarm.ptr, alarm.len, "unit", 4, "bool", 4, test_budget, &held.alarm, null),
        );
        errdefer _ = release(held.alarm);
        try testing.expectEqual(
            @backingInt(Outcome.ok),
            compile(
                identity.ptr,
                identity.len,
                key,
                key.len,
                key,
                key.len,
                test_budget,
                &held.identity,
                null,
            ),
        );
        return held;
    }

    fn deinit(self: Held) void {
        _ = release(self.alarm);
        _ = release(self.identity);
    }

    fn answers(self: Held) !void {
        var answer: [signature.max_components]u64 = undefined;
        var written: usize = 0;
        try testing.expectEqual(
            @backingInt(Outcome.ok),
            call(self.alarm, &answer, 0, &answer, answer.len, &answer, 0, &written),
        );
        try testing.expectEqual(@as(usize, 1), written);
        try testing.expect(answer[0] <= 1);
        try testing.expectEqual(
            @backingInt(Outcome.ok),
            call(self.identity, &words, words.len, &answer, answer.len, &answer, 0, &written),
        );
        try testing.expectEqualSlices(u64, &words, answer[0..written]);
    }
};

const Sum = union(enum) {
    accepted,
    refused: runtime.Region,
};

fn compileSum(allocator: std.mem.Allocator, terms: usize) !Sum {
    const limits = runtime.Limits.default;
    const bytes = try runtime.fixtureBytes(allocator, fixtures.buildSum, .{terms});
    defer allocator.free(bytes);
    try testing.expect(bytes.len <= limits.module_bytes);

    var handle: u64 = undefined;
    const status = compile(bytes.ptr, bytes.len, "unit", 4, "real", 4, test_budget, &handle, null);
    if (status == @backingInt(Outcome.ok)) {
        var answer: [1]u64 = undefined;
        var written: usize = 0;
        const required = try runtime.needs(handle);
        const workspace = try allocator.alloc(u64, required.workspace_bytes / @sizeOf(u64));
        defer allocator.free(workspace);
        const called = call(handle, &answer, 0, &answer, 1, workspace.ptr, workspace.len, &written);
        try testing.expectEqual(@backingInt(Outcome.ok), called);
        var sum: f64 = 0;
        for (1..terms + 1) |term| sum += @floatFromInt(fixtures.sumLiteral(term));
        try testing.expectEqual(sum, @as(f64, @bitCast(answer[0])));
        try testing.expectEqual(@backingInt(Outcome.ok), release(handle));
        return .accepted;
    }
    return refusalOf(status, handle, bytes.len);
}

fn refusalOf(status: i32, handle: u64, module_bytes: usize) !Sum {
    const limits = runtime.Limits.default;
    try testing.expectEqual(@as(u64, 0), handle);
    const scratch = @backingInt(Outcome.working_memory_exhausted);
    const engine_refusal = @backingInt(Outcome.program_memory_exhausted);
    const region: runtime.Region, const limit: usize = switch (status) {
        scratch => .{ .scratch, runtime.scratch_cap orelse limits.scratch_bytes },
        engine_refusal => .{ .engine, runtime.engine_cap orelse limits.engine_bytes },
        else => return error.TestUnexpectedResult,
    };
    var found: Capacity = undefined;
    try testing.expectEqual(@backingInt(Outcome.ok), capacity(&found));
    try testing.expectEqual(@as(i32, @backingInt(region)), found.exhausted_region);
    try testing.expectEqual(@as(u64, limit), found.exhausted_limit);
    try testing.expect(found.exhausted_in_use <= limit and found.exhausted_request > 0);
    try testing.expectEqual(@as(u64, module_bytes), found.exhausted_module);
    return .{ .refused = region };
}

pub const CompileRoute = enum { automatic, deterministicFragment, lanes };

fn compileBackend(tag: u32, device: i32) error{InvalidBackendRequest}!runtime.Backend {
    return switch (tag) {
        0 => if (device == 0) .cpu else error.InvalidBackendRequest,
        1 => if (device >= 0) .{ .cuda = device } else error.InvalidBackendRequest,
        2 => if (device == 0) .metal else error.InvalidBackendRequest,
        else => error.InvalidBackendRequest,
    };
}

fn compilePrecision(tag: u32) error{InvalidPrecisionRequest}!?conversion.Precision {
    return switch (tag) {
        0 => null,
        1 => .f64,
        2 => .f32,
        else => error.InvalidPrecisionRequest,
    };
}

fn compileRouteProfile(
    route: CompileRoute,
    held: bool,
    stateful: bool,
    precision_tag: u32,
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    backend_tag: u32,
    device_ordinal: i32,
    handle: *u64,
    refusal: ?*Refusal,
) i32 {
    handle.* = 0;
    if (refusal) |out| out.* = .{};
    const backend = compileBackend(backend_tag, device_ordinal) catch |err| {
        if (refusal) |out| {
            out.error_name = @import("refusal_data.zig").nameFromSlice(@errorName(err));
            out.accy = @import("refusal_data.zig").of(.{ .stage = .backend, .err = err });
        }
        return @backingInt(outcomeOf(err));
    };
    const precision = compilePrecision(precision_tag) catch |err| {
        if (refusal) |out| {
            out.error_name = @import("refusal_data.zig").nameFromSlice(@errorName(err));
            out.accy = @import("refusal_data.zig").of(.{ .stage = .conversion, .err = err });
        }
        return @backingInt(outcomeOf(err));
    };
    const expected: runtime.Expected = .{
        .argument = argument_key[0..argument_key_length],
        .answer = answer_key[0..answer_key_length],
        .held = held,
        .stateful = stateful,
        .precision = precision,
    };
    var record: runtime.Record = .{};
    handle.* = (switch (route) {
        .automatic => runtime.compileForBackendRecording(module[0..module_length], expected, budget, null, backend, &record),
        .deterministicFragment => runtime.compileFragmentRecording(module[0..module_length], expected, budget, null, backend, &record),
        .lanes => runtime.compileLanesRecording(module[0..module_length], expected, budget, null, backend, &record),
    }) catch |err| {
        if (refusal) |out| out.* = refusal_projection.of(record, err);
        const refused = record.refusal;
        return @backingInt(unreadableOr(outcomeOf(err), refused != null and refused.?.stage == .decode));
    };
    return @backingInt(Outcome.ok);
}

fn compileRouteExpected(
    comptime route: CompileRoute,
    comptime held: bool,
    comptime stateful: bool,
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    backend_tag: u32,
    device_ordinal: i32,
    handle: *u64,
    refusal: ?*Refusal,
) i32 {
    return compileRouteProfile(route, held, stateful, 0, module, module_length, argument_key, argument_key_length, answer_key, answer_key_length, budget, backend_tag, device_ordinal, handle, refusal);
}

pub fn compileProfile(
    route_tag: u32,
    backend_tag: u32,
    device_ordinal: i32,
    precision_tag: u32,
    held_flag: u32,
    stateful_flag: u32,
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    handle.* = 0;
    if (refusal) |out| out.* = .{};
    const route: CompileRoute = switch (route_tag) {
        0 => .automatic,
        1 => .deterministicFragment,
        3 => .lanes,
        else => {
            if (refusal) |out| {
                out.error_name = @import("refusal_data.zig").nameFromSlice("InvalidRouteRequest");
                out.accy = @import("refusal_data.zig").of(.{ .stage = .conversion, .err = error.InvalidRouteRequest });
            }
            return @backingInt(Outcome.unnamed_refusal);
        },
    };
    if (held_flag > 1 or stateful_flag > 1) {
        if (refusal) |out| {
            out.error_name = @import("refusal_data.zig").nameFromSlice("InvalidResidencyRequest");
            out.accy = @import("refusal_data.zig").of(.{ .stage = .conversion, .err = error.InvalidResidencyRequest });
        }
        return @backingInt(Outcome.unnamed_refusal);
    }
    return compileRouteProfile(
        route,
        held_flag != 0,
        stateful_flag != 0,
        precision_tag,
        module,
        module_length,
        argument_key,
        argument_key_length,
        answer_key,
        answer_key_length,
        budget,
        backend_tag,
        device_ordinal,
        handle,
        refusal,
    );
}

pub fn compileRoute(
    comptime route: CompileRoute,
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    backend_tag: u32,
    device_ordinal: i32,
    handle: *u64,
    refusal: ?*Refusal,
) i32 {
    return compileRouteExpected(route, false, false, module, module_length, argument_key, argument_key_length, answer_key, answer_key_length, budget, backend_tag, device_ordinal, handle, refusal);
}

pub fn compileHoldingForBackend(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    backend_tag: u32,
    device_ordinal: i32,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    return compileRouteExpected(.automatic, true, false, module, module_length, argument_key, argument_key_length, answer_key, answer_key_length, budget, backend_tag, device_ordinal, handle, refusal);
}

pub fn compileHoldingLanes(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    backend_tag: u32,
    device_ordinal: i32,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    return compileRouteExpected(.lanes, true, false, module, module_length, argument_key, argument_key_length, answer_key, answer_key_length, budget, backend_tag, device_ordinal, handle, refusal);
}

pub fn compileStateForBackend(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    backend_tag: u32,
    device_ordinal: i32,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    return compileRouteExpected(.automatic, true, true, module, module_length, argument_key, argument_key_length, answer_key, answer_key_length, budget, backend_tag, device_ordinal, handle, refusal);
}

pub fn compileStateLanes(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    backend_tag: u32,
    device_ordinal: i32,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    return compileRouteExpected(.lanes, true, true, module, module_length, argument_key, argument_key_length, answer_key, answer_key_length, budget, backend_tag, device_ordinal, handle, refusal);
}

pub fn compileForBackend(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    backend_tag: u32,
    device_ordinal: i32,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    return compileRoute(.automatic, module, module_length, argument_key, argument_key_length, answer_key, answer_key_length, budget, backend_tag, device_ordinal, handle, refusal);
}

pub fn compileFragment(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    backend: u32,
    device_ordinal: i32,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    return compileRoute(.deterministicFragment, module, module_length, argument_key, argument_key_length, answer_key, answer_key_length, budget, backend, device_ordinal, handle, refusal);
}

/// Compile the program for lane execution on `backend`. Choosing the CPU here
/// lets us use the same execution model as an array backend. Fail if the
/// requested backend cannot run the program this way.
pub fn compileLanes(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    backend: u32,
    device_ordinal: i32,
    handle: *u64,
    refusal: ?*Refusal,
) callconv(.c) i32 {
    return compileRoute(.lanes, module, module_length, argument_key, argument_key_length, answer_key, answer_key_length, budget, backend, device_ordinal, handle, refusal);
}

pub fn callRecording(
    handle: u64,
    arguments: [*]const u64,
    argument_count: usize,
    answer: [*]u64,
    answer_capacity: usize,
    workspace: [*]u64,
    workspace_capacity: usize,
    written: *usize,
    record: *@import("invocation_data.zig").Record,
) callconv(.c) i32 {
    var observed: runtime.CallRecord = undefined;
    defer record.* = @import("invocation_data.zig").of(observed);
    return invoke(handle, arguments[0..argument_count], null, answer[0..answer_capacity], workspace[0..workspace_capacity], null, 0, written, &observed);
}

pub fn callChainRecording(
    handle: u64,
    arguments: [*]const u64,
    argument_count: usize,
    answer: [*]u64,
    answer_capacity: usize,
    workspace: [*]u64,
    workspace_capacity: usize,
    chain: [*]u64,
    chain_bytes: usize,
    written: *usize,
    record: *@import("invocation_data.zig").Record,
) callconv(.c) i32 {
    var observed: runtime.CallRecord = undefined;
    defer record.* = @import("invocation_data.zig").of(observed);
    return invoke(handle, arguments[0..argument_count], null, answer[0..answer_capacity], workspace[0..workspace_capacity], chain, chain_bytes, written, &observed);
}

pub fn randomProfile(handle: u64, profile: *u32) callconv(.c) i32 {
    profile.* = 0;
    const observed = runtime.randomProfile(handle) catch |err| return @backingInt(outcomeOf(err));
    profile.* = switch (observed) {
        .source_reached_xoshiro => 0,
        .philox_model_key_v1 => 1,
        .accy_zero_v1 => 2,
    };
    return @backingInt(Outcome.ok);
}

pub fn callDataRecording(
    handle: u64,
    arguments: [*]u64,
    argument_count: usize,
    segment: [*]const u64,
    segment_words: usize,
    answer: [*]u64,
    answer_capacity: usize,
    workspace: [*]u64,
    workspace_capacity: usize,
    chain: ?[*]u64,
    chain_bytes: usize,
    written: *usize,
    record: *@import("invocation_data.zig").Record,
) callconv(.c) i32 {
    written.* = 0;
    var observed: runtime.CallRecord = .{ .handle = handle };
    defer record.* = @import("invocation_data.zig").of(observed);
    const state = if (chain) |words| chainOf(words, chain_bytes) catch |err| return @backingInt(outcomeOf(err)) else null;
    written.* = runtime.callDataRecording(handle, arguments[0..argument_count], segment[0..segment_words], answer[0..answer_capacity], workspace[0..workspace_capacity], state, &observed) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

pub fn artifactInfo(handle: u64, output: *@import("artifact_data.zig").Record) callconv(.c) i32 {
    output.* = .{ .queried_handle = handle };
    const info = runtime.artifactInfo(handle) catch |err| return @backingInt(outcomeOf(err));
    output.* = .of(handle, info);
    return @backingInt(Outcome.ok);
}

pub fn artifactInfoAbiVersion() callconv(.c) u32 {
    return 1;
}

pub fn callDataConstRecording(
    handle: u64,
    arguments: [*]const u64,
    argument_count: usize,
    segment: [*]const u64,
    segment_words: usize,
    answer: [*]u64,
    answer_capacity: usize,
    workspace: [*]u64,
    workspace_capacity: usize,
    chain: ?[*]u64,
    chain_bytes: usize,
    written: *usize,
    record: *@import("invocation_data.zig").Record,
) callconv(.c) i32 {
    var observed: runtime.CallRecord = undefined;
    defer record.* = @import("invocation_data.zig").of(observed);
    return invoke(handle, arguments[0..argument_count], segment[0..segment_words], answer[0..answer_capacity], workspace[0..workspace_capacity], chain, chain_bytes, written, &observed);
}
