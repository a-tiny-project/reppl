//! The C entries the Lean shim calls.
//!
//! Every entry takes and returns bytes, words, and scalars with a plain C ABI.
//! No Choir handle reaches Lean and no Lean object reaches Zig: `ffi/church.c`
//! is the only file on either side that names the other's runtime. A program
//! crosses as a `u64` handle, which the runtime checks on every use.
//!
//! Each entry is a plain Zig function with the C calling convention. The
//! symbol names the shim links against are in `exports.zig`, so the ABI
//! surface is one short list rather than a name repeated at each definition.
//!
//! Each entry returns an `Outcome` rather than a Zig error, because an error
//! set does not cross the ABI. A refusal names the capacity or the step that
//! refused, and the shim reports the code verbatim.

const std = @import("std");

const runtime = @import("runtime.zig");
const signature = @import("signature.zig");

/// Why an entry refused. Zero is success and the shim reports the rest
/// verbatim, so a refusal names the step rather than the symptom. A number is
/// never reused. Retired: 6 `entry_reentered`, when the table mutex took over
/// from a busy flag; 8 `program_already_compiled`, when one program became a
/// table of them; 15 `result_type_mismatch`, when the typed menu of entries
/// became one call; 18 `loop_not_in_tail`, when a loop converted at every
/// position outside an attempt; and 20 `loop_in_attempt`, when a loop
/// converted inside another loop's attempt.
pub const Outcome = enum(i32) {
    ok = 0,
    module_too_large = 1,
    answer_capacity_too_small = 2,
    unreadable_module = 3,
    working_memory_exhausted = 4,
    answer_too_large = 5,
    /// The handle names no live program.
    no_program = 7,
    execution_unsupported = 9,
    code_generation_refused = 10,
    call_refused = 11,
    mnemonic_not_carried = 12,
    malformed_module = 13,
    result_type_not_carried = 14,
    /// The argument words are not the program's argument lanes: another
    /// count, a Boolean or a tag word other than zero or one, or a coordinate
    /// at or past its extent.
    argument_type_mismatch = 16,
    effectful_function = 17,
    /// The answer buffer holds fewer words than the program answers.
    lane_capacity_too_small = 19,
    source_operations_exceeded = 21,
    conversion_steps_exceeded = 22,
    nesting_depth_exceeded = 23,
    bindings_exceeded = 24,
    value_lanes_exceeded = 25,
    type_key_too_long = 26,
    type_nodes_exceeded = 27,
    program_table_full = 28,
    signature_mismatch = 29,
    context_memory_exhausted = 30,
    program_memory_exhausted = 31,
    /// The program's tensors need more workspace than the caller's budget.
    /// The capacity names the budget, the bytes counted before the buffer
    /// that did not fit, and that buffer's.
    tensor_storage_exceeded = 32,
    /// The workspace holds fewer bytes than the program needs.
    workspace_too_small = 33,
    /// A count of entries, lanes, or bytes does not fit in 64 bits.
    shape_overflow = 34,
    /// A shape has more than `signature.max_rank` axes. The capacity names
    /// the `shape` region, the limit, and the axes asked for.
    rank_exceeded = 35,
    /// The maps enclosing one position draw from more weight tensors built
    /// outside their bodies than `conversion.max_prefix_sums`.
    prefix_sums_exceeded = 36,
    /// Under the hoisting check, a call answered or drew differently with
    /// hoisting off, or a compile refused differently. Only tests turn the
    /// check on.
    hoisting_changed = 37,
    /// A loop's payload holds no tensor and takes more lanes than
    /// `conversion.max_loop_lanes`. The capacity names the `loop_lanes`
    /// region, the limit, and the lanes asked for.
    loop_lanes_exceeded = 38,
    /// Conversion holds more frames open at once than `conversion.max_frames`.
    /// The capacity names the `frames` region, the limit, and one more.
    frames_exceeded = 39,
    /// The program names more distinct atoms than `signature.max_atoms`. The
    /// capacity names the `atoms` region, the limit, and one more.
    atoms_exceeded = 40,
    /// Under the allocation check, a call answered or drew differently with
    /// every value in its frame slot, or a compile refused differently. Only
    /// tests turn the check on.
    allocation_changed = 41,
    /// The check asked for is none that `runtime.Check` names. The check is
    /// left as it was.
    check_unnamed = 42,
    /// The module names no list capacity, or takes an argument and names no
    /// input bound.
    list_policy_missing = 43,
    /// The module's list capacity or input bound is not one natural number.
    list_policy_malformed = 44,
    /// The list capacity is past what one record can hold.
    list_capacity_limit_exceeded = 45,
    /// The input bound is past the list capacity.
    list_input_bound_exceeded = 46,
    /// A list's element is a type no record carries.
    list_element_not_carried = 47,
    /// A list the program builds may grow past the capacity.
    list_bound_exceeded = 48,
    /// Two values that meet at one position do not hold lists in one shape.
    list_summary_mismatch = 49,
    /// A list crosses an operation that carries none.
    list_transfer_not_supported = 50,
    /// The list check needs more bindings, layouts, paths, or summaries than
    /// the runtime's limits hold.
    list_checker_capacity_exceeded = 51,
    /// The list check took more steps than the runtime's `list_work`.
    list_work_budget_exceeded = 52,
    literal_lanes_exceeded = 53,
    literal_bytes_exceeded = 54,
    literal_nodes_exceeded = 55,
    literal_depth_exceeded = 56,
    literal_operations_exceeded = 57,
    /// The process runs with Apple's hardened runtime, which the engine's
    /// executable-memory policy does not cover.
    hardened_host = 58,
    /// Choir's target refused a function past a bound it declares, and the
    /// capacity's `target` region names the architecture, the bound, and its
    /// figures.
    target_bound_exceeded = 59,
};

/// Name what refused. Every arm is a refusal this package defines or one
/// Choir hands back, and the default is deliberately the least specific rather
/// than the most convenient.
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
        error.TargetBoundExceeded => .target_bound_exceeded,
        error.CompileFailed, error.SymbolRefused => .code_generation_refused,
        error.CallFailed => .call_refused,
        error.MnemonicNotCarried => .mnemonic_not_carried,
        error.MalformedModule => .malformed_module,
        error.ResultTypeNotCarried => .result_type_not_carried,
        error.ArgumentTypeMismatch => .argument_type_mismatch,
        error.EffectfulFunction => .effectful_function,
        error.LaneCapacityTooSmall => .lane_capacity_too_small,
        error.SourceOperationsExceeded => .source_operations_exceeded,
        error.ConversionStepsExceeded => .conversion_steps_exceeded,
        error.NestingDepthExceeded => .nesting_depth_exceeded,
        error.BindingsExceeded => .bindings_exceeded,
        error.ValueLanesExceeded => .value_lanes_exceeded,
        error.TypeKeyTooLong => .type_key_too_long,
        error.TypeNodesExceeded => .type_nodes_exceeded,
        error.ContextMemoryExhausted => .context_memory_exhausted,
        error.ProgramMemoryExhausted => .program_memory_exhausted,
        error.TensorStorageExceeded => .tensor_storage_exceeded,
        error.WorkspaceTooSmall => .workspace_too_small,
        error.ShapeOverflow => .shape_overflow,
        error.RankExceeded => .rank_exceeded,
        error.PrefixSumsExceeded => .prefix_sums_exceeded,
        error.HoistingChanged => .hoisting_changed,
        error.AllocationChanged => .allocation_changed,
        error.LoopLanesExceeded => .loop_lanes_exceeded,
        error.FramesExceeded => .frames_exceeded,
        error.AtomsExceeded => .atoms_exceeded,
        error.ListPolicyMissing => .list_policy_missing,
        error.ListPolicyMalformed => .list_policy_malformed,
        error.ListCapacityLimitExceeded => .list_capacity_limit_exceeded,
        error.ListInputBoundExceeded => .list_input_bound_exceeded,
        error.ListElementNotCarried => .list_element_not_carried,
        error.ListBoundExceeded => .list_bound_exceeded,
        error.ListSummaryMismatch => .list_summary_mismatch,
        error.ListTransferNotSupported => .list_transfer_not_supported,
        error.ListBindingCapacityExceeded,
        error.ListLayoutCapacityExceeded,
        error.ListPathCapacityExceeded,
        error.ListSummaryCapacityExceeded,
        error.ListValueCapacityExceeded,
        => .list_checker_capacity_exceeded,
        error.ListWorkBudgetExceeded,
        error.ListPathWorkBudgetExceeded,
        => .list_work_budget_exceeded,
        error.WorkingMemoryExhausted, error.OutOfMemory => .working_memory_exhausted,
        else => .unreadable_module,
    };
}

/// Every limit, what is in use, and the last request that did not fit, as the
/// shim reads them. The fields from `programs` to `list_bytes` are
/// `runtime.Limits`, by name and in its order. `exhausted_region` is -1 when
/// nothing has refused, and otherwise a `runtime.Region`. `exhausted_segment`
/// names the Choir segment when the context refused, and the architecture and
/// bound when Choir's target refused, NUL-terminated, and is empty otherwise.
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
    source_operations: u64,
    nesting_depth: u64,
    loop_lanes: u64,
    type_nodes: u64,
    type_bytes: u64,
    rank: u64,
    conversion_steps: u64,
    bindings: u64,
    prefix_sums: u64,
    frames: u64,
    atoms: u64,
    list_summaries: u64,
    list_bindings: u64,
    list_layouts: u64,
    list_paths: u64,
    list_work: u64,
    list_values: u64,
    list_bytes: u64,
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
};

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
        .answer_bytes = limits.answer_bytes,
        .lanes = limits.lanes,
        .source_operations = limits.source_operations,
        .nesting_depth = limits.nesting_depth,
        .loop_lanes = limits.loop_lanes,
        .type_nodes = limits.type_nodes,
        .type_bytes = limits.type_bytes,
        .rank = limits.rank,
        .conversion_steps = limits.conversion_steps,
        .bindings = limits.bindings,
        .prefix_sums = limits.prefix_sums,
        .frames = limits.frames,
        .atoms = limits.atoms,
        .list_summaries = limits.list_summaries,
        .list_bindings = limits.list_bindings,
        .list_layouts = limits.list_layouts,
        .list_paths = limits.list_paths,
        .list_work = limits.list_work,
        .list_values = limits.list_values,
        .list_bytes = limits.list_bytes,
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
    };
    if (found.exhaustion) |refusal| {
        out.exhausted_region = @backingInt(refusal.region);
        out.exhausted_limit = refusal.limit;
        out.exhausted_in_use = refusal.in_use;
        out.exhausted_request = refusal.request;
        out.exhausted_module = refusal.module_bytes;
        const name = refusal.segment orelse "";
        const length = @min(name.len, out.exhausted_segment.len - 1);
        @memcpy(out.exhausted_segment[0..length], name[0..length]);
    }
    return @backingInt(Outcome.ok);
}

/// Compile `module` and write its handle. The caller names the argument and
/// answer type keys it expects, and a module of another signature is refused.
/// `budget` is the most bytes of workspace the caller will give a call. A
/// program is compiled once and called many times, which is why this is a
/// separate entry from the call.
pub fn compile(
    module: [*]const u8,
    module_length: usize,
    argument_key: [*]const u8,
    argument_key_length: usize,
    answer_key: [*]const u8,
    answer_key_length: usize,
    budget: u64,
    handle: *u64,
) callconv(.c) i32 {
    handle.* = 0;
    const expected = runtime.Expected{
        .argument = argument_key[0..argument_key_length],
        .answer = answer_key[0..answer_key_length],
    };
    handle.* = runtime.compile(module[0..module_length], expected, budget, null) catch |err|
        return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

/// Call a live program once over caller-owned words, one per lane, and write
/// how many answer lanes it wrote. A program with a loop answers its accepted
/// tag first, zero or one. `workspace` is the caller's, `workspace_capacity`
/// words of it, at least the program's need.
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
    written.* = 0;
    const words = arguments[0..argument_count];
    written.* = runtime.call(
        handle,
        words,
        answer[0..answer_capacity],
        workspace[0..workspace_capacity],
    ) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

/// Write what a live program needs of each call: its answer's lanes and its
/// workspace's bytes, fixed when it compiled.
pub fn needs(
    handle: u64,
    answer_lanes: *u64,
    workspace_bytes: *u64,
    list_capacity_present: *u64,
    list_capacity: *u64,
    list_input_bound_present: *u64,
    list_input_bound: *u64,
) callconv(.c) i32 {
    answer_lanes.* = 0;
    workspace_bytes.* = 0;
    list_capacity_present.* = 0;
    list_capacity.* = 0;
    list_input_bound_present.* = 0;
    list_input_bound.* = 0;
    const found = runtime.needs(handle) catch |err| return @backingInt(outcomeOf(err));
    answer_lanes.* = found.answer_lanes;
    workspace_bytes.* = found.workspace_bytes;
    list_capacity_present.* = @intFromBool(found.list_capacity != null);
    list_capacity.* = found.list_capacity orelse 0;
    list_input_bound_present.* = @intFromBool(found.list_input_bound != null);
    list_input_bound.* = found.list_input_bound orelse 0;
    return @backingInt(Outcome.ok);
}

/// Unmap a program's code and give its slot back.
pub fn release(handle: u64) callconv(.c) i32 {
    runtime.release(handle) catch |err| return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

/// Start the generator again from `seed`. A compiled program is unaffected:
/// the draws change and the code does not.
pub fn reseed(seed: u64) callconv(.c) i32 {
    runtime.reseed(seed);
    return @backingInt(Outcome.ok);
}

/// Set what later compiles check against, as `runtime.zig` states, and write
/// what they checked against before to `previous`. Only tests call it.
pub fn check(mode: u8, previous: *u8) callconv(.c) i32 {
    const chosen = std.enums.fromInt(runtime.Check, mode) orelse
        return @backingInt(Outcome.check_unnamed);
    previous.* = @backingInt(runtime.check(chosen));
    return @backingInt(Outcome.ok);
}

/// Read `module` as a Choir container and write back the container Choir's own
/// encoder produces from what its reader built.
///
/// This is the round trip the writer is checked against. Comparing the answer
/// with the input is a byte-for-byte statement that Lean and Choir agree about
/// the container, and it is the only check that catches a permutation of the
/// string, type, or attribute tables: a transposed table decodes without error
/// into a different program of the same length.
pub fn roundTripBytes(
    module: [*]const u8,
    module_length: usize,
    answer: [*]u8,
    answer_capacity: usize,
    written: *usize,
) callconv(.c) i32 {
    written.* = 0;
    written.* = runtime.roundTrip(module[0..module_length], answer[0..answer_capacity]) catch |err|
        return @backingInt(outcomeOf(err));
    return @backingInt(Outcome.ok);
}

const testing = std.testing;
const choir = @import("choir");
/// The workspace budget the tests compile with.
const test_budget: u64 = 1 << 20;
const fixtures = @import("fixtures.zig");
const engine = @import("engine.zig");

/// The Alarm sampler and an identity, held live while other modules compile.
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
            compile(alarm.ptr, alarm.len, "unit", 4, "bool", 4, test_budget, &held.alarm),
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
            ),
        );
        return held;
    }

    fn deinit(self: Held) void {
        _ = release(self.alarm);
        _ = release(self.identity);
    }

    /// Require each held program to answer as it should.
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

/// What compiling a sum came to.
const Sum = union(enum) {
    /// Compiled, and answered its sum exactly.
    accepted,
    /// Decoded, and refused past `max_source_operations`.
    beyond_bound,
    /// Converted, and refused by Choir because one function holds more operations than the
    /// target's `engine.function_operations`.
    beyond_target,
    /// Refused by name for the region that could not hold it.
    refused: runtime.Region,
};

/// Compile a sum of `terms` through the entry, call it once, and release it,
/// or check that its refusal names the region, the limit and the module.
fn compileSum(allocator: std.mem.Allocator, terms: usize) !Sum {
    const limits = runtime.Limits.default;
    const bytes = try runtime.fixtureBytes(allocator, fixtures.buildSum, .{terms});
    defer allocator.free(bytes);
    try testing.expect(bytes.len <= limits.module_bytes);

    var handle: u64 = undefined;
    const status = compile(bytes.ptr, bytes.len, "unit", 4, "real", 4, test_budget, &handle);
    if (status == @backingInt(Outcome.ok)) {
        var answer: [1]u64 = undefined;
        var written: usize = 0;
        const called = call(handle, &answer, 0, &answer, 1, &answer, 0, &written);
        try testing.expectEqual(@backingInt(Outcome.ok), called);
        var sum: f64 = 0;
        for (1..terms + 1) |term| sum += @floatFromInt(fixtures.sumLiteral(term));
        try testing.expectEqual(sum, @as(f64, @bitCast(answer[0])));
        try testing.expectEqual(@backingInt(Outcome.ok), release(handle));
        return .accepted;
    }
    return refusalOf(status, handle, bytes.len);
}

/// Twelve maps of eight ancestors, each drawn sixteen times from its own copy
/// of the weights. They fit the 4 MiB engine region, and thirteen outgrow the
/// Choir context before it, so no count of maps reaches it. Eleven already
/// exhaust a region capped at 2 MiB, so under that cap twelve keep this
/// fixture beyond the engine region and inside the source bound. One map
/// holds at most `max_prefix_sums` draws, and one such map fits.
fn compileDraws(allocator: std.mem.Allocator) !Sum {
    const shape = .{ @as(u64, 8), @as(usize, 16), @as(usize, 12) };
    const bytes = try runtime.fixtureBytes(allocator, fixtures.buildAncestorMaps, shape);
    defer allocator.free(bytes);
    var handle: u64 = undefined;
    const argument = "tensor(8,nnreal)";
    const answer = "tensor(8,index(8))";
    const status = compile(bytes.ptr, bytes.len, argument, argument.len, answer, answer.len, test_budget, &handle);
    if (status == @backingInt(Outcome.ok)) {
        try testing.expectEqual(@backingInt(Outcome.ok), release(handle));
        return .accepted;
    }
    return refusalOf(status, handle, bytes.len);
}

/// A refused compile's outcome, checked against the exhaustion the capacity
/// names.
fn refusalOf(status: i32, handle: u64, module_bytes: usize) !Sum {
    const limits = runtime.Limits.default;
    try testing.expectEqual(@as(u64, 0), handle);
    if (status == @backingInt(Outcome.source_operations_exceeded)) {
        var found: Capacity = undefined;
        try testing.expectEqual(@backingInt(Outcome.ok), capacity(&found));
        const operations: i32 = @backingInt(runtime.Region.operations);
        try testing.expectEqual(operations, found.exhausted_region);
        try testing.expectEqual(@as(u64, limits.source_operations), found.exhausted_limit);
        try testing.expectEqual(@as(u64, limits.source_operations), found.exhausted_in_use);
        try testing.expectEqual(@as(u64, 1), found.exhausted_request);
        try testing.expectEqual(@as(u64, module_bytes), found.exhausted_module);
        return .beyond_bound;
    }
    if (status == @backingInt(Outcome.target_bound_exceeded)) {
        const bound = engine.function_operations orelse return error.TestUnexpectedResult;
        var found: Capacity = undefined;
        try testing.expectEqual(@backingInt(Outcome.ok), capacity(&found));
        try testing.expectEqual(@as(i32, @backingInt(runtime.Region.target)), found.exhausted_region);
        try testing.expectEqualStrings(
            engine.architecture ++ " operations",
            std.mem.sliceTo(&found.exhausted_segment, 0),
        );
        try testing.expectEqual(bound, found.exhausted_limit);
        try testing.expectEqual(bound, found.exhausted_in_use);
        try testing.expect(found.exhausted_request > 0);
        try testing.expectEqual(@as(u64, module_bytes), found.exhausted_module);
        return .beyond_target;
    }
    const scratch = @backingInt(Outcome.working_memory_exhausted);
    const engine_refusal = @backingInt(Outcome.program_memory_exhausted);
    const region: runtime.Region, const limit: usize = switch (status) {
        scratch => .{ .scratch, limits.scratch_bytes },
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
