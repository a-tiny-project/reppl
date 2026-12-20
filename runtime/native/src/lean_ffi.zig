const std = @import("std");
const builtin = @import("builtin");
const abi = @import("lean_abi.zig");
const entry = @import("entry.zig");
const runtime = @import("runtime.zig");
const stream = @import("stream.zig");
const operation_abi = @import("operation_abi.zig");
const artifact_data = @import("artifact_data.zig");
const invocation_data = @import("invocation_data.zig");

const Value = abi.Value;

pub const refusal_word_count: usize = 266;
pub const refusal_blob_count: usize = 37;
pub const invocation_word_count: usize = 267;
pub const invocation_blob_count: usize = 31;
pub const artifact_word_count: usize = 21;
pub const artifact_blob_count: usize = 6;
pub const artifact_abi_version: u32 = 1;

const stages = [_][]const u8{ "context", "decode", "convert", "codegen", "resolve" };

const region_infos = blk: {
    const values = std.enums.values(runtime.Region);
    var table: [values.len]struct { label: []const u8, unit: []const u8, name: []const u8 } = undefined;
    for (values, 0..) |region, index| {
        table[index] = .{
            .label = runtime.labelOf(region),
            .unit = runtime.unitOf(region),
            .name = @tagName(region),
        };
    }
    break :blk table;
};

fn regionName(region: i32) []const u8 {
    if (region < 0) return "";
    const index: usize = @intCast(region);
    if (index >= region_infos.len) return "";
    return region_infos[index].name;
}

fn cstrSlice(bytes: []const u8) []const u8 {
    return std.mem.sliceTo(bytes, 0);
}

pub fn refusalText(
    status: i32,
    step: []const u8,
    refusal: ?*const operation_abi.Refusal,
    buffer: []u8,
) []const u8 {
    const found = refusal orelse return step;
    if (entry.namesRegion(status) and found.exhausted_region >= 0 and @as(usize, @intCast(found.exhausted_region)) < region_infos.len) {
        const info = region_infos[@intCast(found.exhausted_region)];
        const segment = cstrSlice(&found.exhausted_segment.bytes);
        const seg_prefix: []const u8 = if (segment.len != 0) " segment " else "";
        if (@as(usize, @intCast(found.exhausted_region)) < runtime.first_count_region) {
            return std.fmt.bufPrint(
                buffer,
                "{s}: the {s} region{s}{s} refused {d} bytes with {d} of {d} in use, module of {d} bytes",
                .{
                    step,
                    info.label,
                    seg_prefix,
                    segment,
                    found.exhausted_request,
                    found.exhausted_in_use,
                    found.exhausted_limit,
                    found.exhausted_module,
                },
            ) catch buffer;
        }
        return std.fmt.bufPrint(
            buffer,
            "{s}: the {s} bound{s}{s} of {d} {s} refused {d} with {d} held, module of {d} bytes",
            .{
                step,
                info.label,
                seg_prefix,
                segment,
                found.exhausted_limit,
                info.unit,
                found.exhausted_request,
                found.exhausted_in_use,
                found.exhausted_module,
            },
        ) catch buffer;
    }
    if (found.stage >= 0 and @as(usize, @intCast(found.stage)) < stages.len) {
        const stage = stages[@intCast(found.stage)];
        const err_name = cstrSlice(&found.error_name.bytes);
        const fn_sep: []const u8 = if (found.function_present != 0) " in " else "";
        const fn_txt: []const u8 = if (found.function_present != 0) cstrSlice(&found.function.bytes) else "";
        const op_sep: []const u8 = if (found.operation_present != 0) " at " else "";
        const op_txt: []const u8 = if (found.operation_present != 0) cstrSlice(&found.operation.bytes) else "";
        const sym_sep: []const u8 = if (found.symbol_present != 0) " for " else "";
        const sym_txt: []const u8 = if (found.symbol_present != 0) cstrSlice(&found.symbol.bytes) else "";
        const det_sep: []const u8 = if (found.detail_present != 0) ": " else "";
        const det_txt: []const u8 = if (found.detail_present != 0) cstrSlice(&found.detail.bytes) else "";
        return std.fmt.bufPrint(
            buffer,
            "{s} at its {s} stage: {s}{s}{s}{s}{s}{s}{s}{s}{s} (outcome {d})",
            .{ step, stage, err_name, fn_sep, fn_txt, op_sep, op_txt, sym_sep, sym_txt, det_sep, det_txt, status },
        ) catch buffer;
    }
    return step;
}

fn churchRefusalOf(status: i32, step: []const u8, refusal: ?*const operation_abi.Refusal) Value {
    var buffer: [768]u8 = undefined;
    const text = refusalText(status, step, refusal, &buffer);
    return abi.ioOtherError(@bitCast(status), text);
}

fn churchRefusal(status: i32, step: []const u8) Value {
    return churchRefusalOf(status, step, null);
}

pub fn writeName(writer: anytype, value: *const operation_abi.Name) void {
    writer.blob(&value.bytes);
    writer.word(value.length);
    writer.word(value.truncated);
}

pub fn writeMessage(writer: anytype, value: *const operation_abi.Message) void {
    writer.blob(&value.bytes);
    writer.word(value.length);
    writer.word(value.truncated);
}

pub fn writeExcess(writer: anytype, value: *const operation_abi.Excess) void {
    writer.word(value.present);
    writeName(writer, &value.bound);
    writer.word(value.limit);
    writer.word(value.in_use);
    writer.word(value.request);
}

pub fn writeLocationFrame(writer: anytype, value: *const operation_abi.LocationFrame) void {
    writer.word(value.relation);
    writer.word(value.kind);
    writeName(writer, &value.label);
    writer.word(value.line);
    writer.word(value.column);
    writer.word(value.end_line);
    writer.word(value.end_column);
    writer.word(value.start_byte);
    writer.word(value.end_byte);
}

pub fn writeLocation(writer: anytype, value: *const operation_abi.Location) void {
    writer.word(value.present);
    writer.word(value.count);
    writer.word(value.truncated);
    for (&value.frames) |*frame| writeLocationFrame(writer, frame);
    writeMessage(writer, &value.rendered);
}

pub fn writeCause(writer: anytype, value: *const operation_abi.Cause) void {
    writer.word(value.present);
    writeName(writer, &value.error_name);
    writer.word(value.operation_present);
    writeName(writer, &value.operation);
    writeMessage(writer, &value.message);
    writeLocation(writer, &value.location);
    writeExcess(writer, &value.excess);
}

pub fn writeBackendRefusal(writer: anytype, value: *const operation_abi.BackendRefusal) void {
    writer.word(value.present);
    writer.word(value.clause);
    writeName(writer, &value.operation);
    writer.word(value.subject);
    writeName(writer, &value.subject_name);
    writer.word(value.helper);
    writer.word(value.figures);
    writer.word(value.limit);
    writer.word(value.in_use);
    writer.word(value.request);
    writer.word(value.required);
    writer.word(value.reported);
}

pub fn writePreparation(writer: anytype, value: *const operation_abi.Preparation) void {
    writer.word(value.present);
    writer.word(value.kind);
    writeName(writer, &value.pipeline);
    writer.word(value.pass_present);
    writeName(writer, &value.pass_name);
    writeName(writer, &value.target_operation);
    writer.word(value.target_symbol_present);
    writeName(writer, &value.target_symbol);
    writer.word(value.verifier_present);
    writeName(writer, &value.verifier_error);
    writer.word(value.worker_count);
    writeCause(writer, &value.cause);
}

pub fn writeAllocation(writer: anytype, value: *const operation_abi.Allocation) void {
    writer.word(value.present);
    writer.word(value.term);
    writer.word(value.reason);
    writer.word(value.quota);
    writer.word(value.reservation);
    writer.word(value.actual_allocation);
    writer.word(value.request);
    writer.word(value.retained_reservation);
    writer.word(value.transient_reservation);
}

pub fn writeMeasurement(writer: anytype, value: *const operation_abi.Measurement) void {
    writer.word(value.present);
    writer.word(value.value);
}

pub fn writeBodyRefusal(writer: anytype, value: *const operation_abi.BodyRefusal) void {
    writer.word(value.present);
    writer.word(value.kind);
    writer.word(value.resource);
    writer.word(value.limit);
    writeMeasurement(writer, &value.observed);
    writer.word(value.in_use);
    writeMeasurement(writer, &value.request);
}

pub fn writeProfileName(writer: anytype, value: *const operation_abi.ProfileName) void {
    writer.blob(&value.bytes);
    writer.word(value.length);
    writer.word(value.truncated);
}

pub fn writeBodySnapshot(writer: anytype, value: *const operation_abi.BodySnapshot) void {
    writer.word(value.present);
    writeProfileName(writer, &value.profile);
    writer.word(value.target);
    writeMeasurement(writer, &value.cuda_sm);
    writeMeasurement(writer, &value.driver_version);
    writeMeasurement(writer, &value.registers_per_thread);
    writeMeasurement(writer, &value.local_bytes_per_thread);
    writeMeasurement(writer, &value.stack_bytes_per_thread);
    writeMeasurement(writer, &value.spill_load_bytes);
    writeMeasurement(writer, &value.spill_store_bytes);
    writeMeasurement(writer, &value.static_shared_bytes);
    writeMeasurement(writer, &value.max_dynamic_shared_bytes);
    writeMeasurement(writer, &value.constant_bytes);
    writeMeasurement(writer, &value.code_bytes);
    writeMeasurement(writer, &value.max_threads_per_block);
    writeMeasurement(writer, &value.threads_per_block);
    writeMeasurement(writer, &value.active_blocks_per_multiprocessor);
}

pub fn writeBodyAdmission(writer: anytype, value: *const operation_abi.BodyAdmission) void {
    writer.word(value.present);
    writer.word(value.kernel_present);
    writer.word(value.kernel);
    writer.word(value.work_present);
    writer.word(value.work);
    writeBodyRefusal(writer, &value.refusal);
    writeBodySnapshot(writer, &value.measured);
}

pub fn writeKernel(writer: anytype, value: *const operation_abi.Kernel) void {
    writeBodyRefusal(writer, &value.body_refusal);
    writer.word(value.present);
    writer.word(value.stage_present);
    writer.word(value.stage);
    writer.word(value.work_present);
    writer.word(value.work);
    writer.word(value.segment_present);
    writeName(writer, &value.segment);
    writer.word(value.requested_bytes);
    writeBackendRefusal(writer, &value.refusal);
    writeCause(writer, &value.cause);
    writeAllocation(writer, &value.allocation);
}

pub fn writeFailure(writer: anytype, value: *const operation_abi.Failure) void {
    writeBodyAdmission(writer, &value.body);
    writer.word(value.present);
    writer.word(value.stage);
    writer.word(value.error_present);
    writeName(writer, &value.error_name);
    writePreparation(writer, &value.preparation);
    writeKernel(writer, &value.kernel);
    writeBackendRefusal(writer, &value.load);
}

pub fn writeInvocationRecord(writer: anytype, value: *const operation_abi.InvocationRecord) void {
    writer.word(value.handle);
    writer.word(value.observation_present);
    writer.word(value.completed);
    writer.word(value.status);
    writer.word(value.lane_exhaustion);
    writer.word(value.accepted_launches);
    writer.word(value.nonempty_grid_launches);
    writer.word(value.launch_count_saturated);
    writer.word(value.draw_present);
    writer.word(value.profile);
    for (value.draw_input) |item| writer.word(item);
    for (value.cursor_before) |item| writer.word(item);
    for (value.cursor_after) |item| writer.word(item);
    writeFailure(writer, &value.accy);
    writeExcess(writer, &value.excess);
}

pub fn writeRefusal(writer: anytype, outcome: u32, value: *const operation_abi.Refusal) void {
    writer.word(outcome);
    writer.word(@bitCast(@as(i64, value.stage)));
    writeName(writer, &value.error_name);
    writer.word(value.operation_present);
    writeName(writer, &value.operation);
    writer.word(@bitCast(@as(i64, value.exhausted_region)));
    writeName(writer, &value.exhausted_segment);
    writer.word(value.exhausted_limit);
    writer.word(value.exhausted_in_use);
    writer.word(value.exhausted_request);
    writer.word(value.exhausted_module);
    writer.word(value.uncarried_key_bytes);
    writer.word(value.uncarried_start);
    writer.word(value.uncarried_end);
    writer.blob(&value.uncarried_key);
    writeFailure(writer, &value.accy);
    writer.word(value.function_present);
    writeName(writer, &value.function);
    writer.word(value.symbol_present);
    writeName(writer, &value.symbol);
    writer.word(value.detail_present);
    writeMessage(writer, &value.detail);
}

pub fn artifactWords(info: *const artifact_data.Record) [artifact_word_count]u64 {
    return .{
        info.present,
        info.source,
        info.semantic_fingerprint,
        info.compiled_fingerprint,
        info.kernel_count,
        info.draw_sites,
        info.random_profile,
        info.weight_mode,
        info.math_tier,
        info.backend_kind_len,
        info.backend_kind_truncated,
        info.entry_present,
        info.entry_len,
        info.entry_truncated,
        info.device_present,
        @as(u32, @bitCast(info.selected_ordinal)),
        @as(u32, @bitCast(info.device_handle)),
        @as(u32, @bitCast(info.major)),
        @as(u32, @bitCast(info.minor)),
        info.device_name_len,
        info.queried_handle,
    };
}

pub fn artifactBlobs(info: *const artifact_data.Record) [artifact_blob_count][]const u8 {
    return .{
        &info.content_entries,
        &info.loaded_objects,
        &info.backend_kind,
        &info.entry,
        &info.device_name,
        &info.numeric_profile,
    };
}

const LeanFieldWriter = struct {
    words: Value,
    blobs: Value,
    word_at: usize = 0,
    blob_at: usize = 0,

    fn word(self: *LeanFieldWriter, value: u64) void {
        abi.arraySetCore(self.words, self.word_at, abi.boxU64(value));
        self.word_at += 1;
    }

    fn blob(self: *LeanFieldWriter, bytes: []const u8) void {
        const copy = abi.allocScalarArray(1, bytes.len, bytes.len);
        if (bytes.len != 0) @memcpy(abi.sarrayData(copy)[0..bytes.len], bytes);
        abi.arraySetCore(self.blobs, self.blob_at, copy);
        self.blob_at += 1;
    }
};

fn refusalValue(status: i32, refusal: *const operation_abi.Refusal) Value {
    var writer: LeanFieldWriter = .{
        .words = abi.allocArray(refusal_word_count, refusal_word_count),
        .blobs = abi.allocArray(refusal_blob_count, refusal_blob_count),
    };
    writeRefusal(&writer, @bitCast(status), refusal);
    const fields = abi.mkPair(writer.words, writer.blobs);
    const named = abi.mkPair(fields, abi.mkString(regionName(refusal.exhausted_region)));
    const refused = abi.allocCtor(0, 1, 0);
    abi.ctorSet(refused, 0, named);
    return refused;
}

fn invocationFields(record: *const operation_abi.InvocationRecord) Value {
    var writer: LeanFieldWriter = .{
        .words = abi.allocArray(invocation_word_count, invocation_word_count),
        .blobs = abi.allocArray(invocation_blob_count, invocation_blob_count),
    };
    writeInvocationRecord(&writer, record);
    return abi.mkPair(writer.words, writer.blobs);
}

var class_guard: std.atomic.Value(u32) = .init(0);
var class_slot: std.atomic.Value(usize) = .init(0);

fn lockClassGuard() void {
    while (class_guard.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) {
        std.atomic.spinLoopHint();
    }
}

fn unlockClassGuard() void {
    class_guard.store(0, .release);
}

fn programFinalize(program: ?*anyopaque) callconv(.c) void {
    _ = entry.release(@intFromPtr(program));
}

fn programForeach(_: ?*anyopaque, _: Value) callconv(.c) void {}

fn programClass() *const abi.External.Class {
    return externalClass(&class_slot, programFinalize);
}

fn externalClass(slot: *std.atomic.Value(usize), comptime finalize: @TypeOf(programFinalize)) *const abi.External.Class {
    const existing = slot.load(.acquire);
    if (existing != 0) return @ptrFromInt(existing);
    lockClassGuard();
    defer unlockClassGuard();
    const locked = slot.load(.acquire);
    if (locked != 0) return @ptrFromInt(locked);
    const registered = abi.registerExternalClass(finalize, programForeach);
    slot.store(@intFromPtr(registered), .release);
    return registered;
}

fn handleOf(program: Value) u64 {
    return @intFromPtr(abi.externalData(program));
}

fn churchZeros(bytes: usize) Value {
    const array = abi.allocScalarArray(1, bytes, bytes);
    if (bytes != 0) @memset(abi.sarrayData(array)[0..bytes], 0);
    return array;
}

fn churchOptional(present: u64, value: u64) Value {
    if (present == 0) return abi.mkOptionNone();
    return abi.mkOptionSome(abi.boxU64(value));
}

pub fn roundTrip(module: Value) callconv(.c) Value {
    if (entry.refusalAbiVersion() != operation_abi.refusal_abi_version) {
        return churchRefusal(82, "the church refusal ABI version differs from the shim");
    }
    var cap: entry.Capacity = undefined;
    var status = entry.capacity(&cap);
    if (status != 0) return churchRefusal(status, "the church runtime refused to name its capacity");
    const answer_capacity: usize = @intCast(cap.answer_bytes);
    const answer = abi.allocScalarArray(1, answer_capacity, answer_capacity);
    var written: usize = 0;
    var refusal: operation_abi.Refusal = .{};
    status = entry.roundTripBytes(
        abi.sarrayData(module),
        abi.sarraySize(module),
        abi.sarrayData(answer),
        answer_capacity,
        &written,
        &refusal,
    );
    if (status != 0) {
        abi.decRef(answer);
        return churchRefusalOf(status, "the church runtime refused the module", &refusal);
    }
    abi.sarraySetSize(answer, written);
    return abi.ioResultOk(answer);
}

fn churchCompile(
    route: u32,
    backend: u32,
    device_ordinal: i32,
    module: Value,
    argument: Value,
    answer: Value,
    budget: u64,
) Value {
    const cls = programClass();
    if (entry.refusalAbiVersion() != operation_abi.refusal_abi_version) {
        return churchRefusal(82, "the church refusal ABI version differs from the shim");
    }
    var handle: u64 = 0;
    var refusal: operation_abi.Refusal = .{};
    const arg_bytes = abi.stringBytes(argument);
    const ans_bytes = abi.stringBytes(answer);
    const status: i32 = switch (route) {
        0 => entry.compileForBackend(
            abi.sarrayData(module),
            abi.sarraySize(module),
            arg_bytes.ptr,
            arg_bytes.len,
            ans_bytes.ptr,
            ans_bytes.len,
            budget,
            backend,
            device_ordinal,
            &handle,
            &refusal,
        ),
        1 => entry.compileFragment(
            abi.sarrayData(module),
            abi.sarraySize(module),
            arg_bytes.ptr,
            arg_bytes.len,
            ans_bytes.ptr,
            ans_bytes.len,
            budget,
            backend,
            device_ordinal,
            &handle,
            &refusal,
        ),
        2 => entry.compileHolding(
            abi.sarrayData(module),
            abi.sarraySize(module),
            arg_bytes.ptr,
            arg_bytes.len,
            ans_bytes.ptr,
            ans_bytes.len,
            budget,
            &handle,
            &refusal,
        ),
        3 => entry.compileLanes(
            abi.sarrayData(module),
            abi.sarraySize(module),
            arg_bytes.ptr,
            arg_bytes.len,
            ans_bytes.ptr,
            ans_bytes.len,
            budget,
            backend,
            device_ordinal,
            &handle,
            &refusal,
        ),
        else => return churchRefusal(82, "the church compile route tag is invalid"),
    };
    if (status != 0) return abi.ioResultOk(refusalValue(status, &refusal));
    const compiled = abi.allocCtor(1, 1, 0);
    abi.ctorSet(compiled, 0, abi.allocExternal(cls, @ptrFromInt(@as(usize, @intCast(handle)))));
    return abi.ioResultOk(compiled);
}

pub fn leanCompile(module: Value, argument: Value, answer: Value, budget: u64) callconv(.c) Value {
    return churchCompile(0, 0, 0, module, argument, answer, budget);
}

pub fn leanCompileHolding(module: Value, argument: Value, answer: Value, budget: u64) callconv(.c) Value {
    return churchCompile(2, 0, 0, module, argument, answer, budget);
}

pub fn leanCompileRoute(
    route: u32,
    backend: u32,
    device_ordinal: i32,
    module: Value,
    argument: Value,
    answer: Value,
    budget: u64,
) callconv(.c) Value {
    return churchCompile(route, backend, device_ordinal, module, argument, answer, budget);
}

pub fn leanCompileProfile(
    route: u32,
    backend: u32,
    device_ordinal: i32,
    precision: u32,
    held_flag: u32,
    stateful_flag: u32,
    module: Value,
    argument: Value,
    answer: Value,
    budget: u64,
) callconv(.c) Value {
    const cls = programClass();
    if (entry.refusalAbiVersion() != operation_abi.refusal_abi_version) {
        return churchRefusal(82, "the church refusal ABI version differs from the shim");
    }
    var handle: u64 = 0;
    var refusal: operation_abi.Refusal = .{};
    const arg_bytes = abi.stringBytes(argument);
    const ans_bytes = abi.stringBytes(answer);
    const status = entry.compileProfile(
        route,
        backend,
        device_ordinal,
        precision,
        held_flag,
        stateful_flag,
        abi.sarrayData(module),
        abi.sarraySize(module),
        arg_bytes.ptr,
        arg_bytes.len,
        ans_bytes.ptr,
        ans_bytes.len,
        budget,
        &handle,
        &refusal,
    );
    if (status != 0) return abi.ioResultOk(refusalValue(status, &refusal));
    const compiled = abi.allocCtor(1, 1, 0);
    abi.ctorSet(compiled, 0, abi.allocExternal(cls, @ptrFromInt(@as(usize, @intCast(handle)))));
    return abi.ioResultOk(compiled);
}

pub fn leanHold(program: Value, words: Value) callconv(.c) Value {
    _ = programClass();
    const handle = handleOf(program);
    const bytes = abi.sarraySize(words);
    const status: i32 = if (bytes % @sizeOf(u64) != 0)
        16
    else
        entry.hold(handle, abi.sarrayWordsConst(words), bytes / @sizeOf(u64));
    if (status != 0) return churchRefusal(status, "the church runtime refused to hold the words");
    return abi.ioResultOk(Value.box(0));
}

pub fn leanRebindState(program: Value, words: Value) callconv(.c) Value {
    _ = programClass();
    const handle = handleOf(program);
    const bytes = abi.sarraySize(words);
    const status: i32 = if (bytes % @sizeOf(u64) != 0)
        16
    else
        entry.rebindState(handle, abi.sarrayWordsConst(words), bytes / @sizeOf(u64));
    if (status != 0) return churchRefusal(status, "the church runtime refused to rebind state");
    return abi.ioResultOk(Value.box(0));
}

pub fn leanReadState(program: Value, words_capacity: u64) callconv(.c) Value {
    _ = programClass();
    const handle = handleOf(program);
    const cap_words: usize = std.math.cast(usize, words_capacity) orelse return churchRefusal(34, "state capacity overflow");
    const cap_bytes = std.math.mul(usize, cap_words, @sizeOf(u64)) catch return churchRefusal(34, "state byte capacity overflow");
    const out = abi.allocScalarArray(1, cap_bytes, cap_bytes);
    var written: usize = 0;
    const status = entry.readState(handle, abi.sarrayWordsMut(out), cap_words, &written);
    if (status != 0) {
        abi.decRef(out);
        return churchRefusal(status, "the church runtime refused to read state");
    }
    abi.sarraySetSize(out, written * @sizeOf(u64));
    return abi.ioResultOk(out);
}

pub fn leanStateSlotCount(program: Value) callconv(.c) Value {
    _ = programClass();
    var count: usize = 0;
    const status = entry.stateSlotCount(handleOf(program), &count);
    if (status != 0) return churchRefusal(status, "the church runtime refused to read state slot count");
    return abi.ioResultOk(abi.boxU64(@intCast(count)));
}

pub fn leanStateSlotWords(program: Value, slot_index: u64) callconv(.c) Value {
    _ = programClass();
    const idx: usize = std.math.cast(usize, slot_index) orelse return churchRefusal(16, "state slot index overflow");
    var words: u64 = 0;
    const status = entry.stateSlotWords(handleOf(program), idx, &words);
    if (status != 0) return churchRefusal(status, "the church runtime refused to read state slot width");
    return abi.ioResultOk(abi.boxU64(words));
}

pub fn leanRebindStateSlot(program: Value, slot_index: u64, words: Value) callconv(.c) Value {
    _ = programClass();
    const handle = handleOf(program);
    const idx: usize = std.math.cast(usize, slot_index) orelse return churchRefusal(16, "state slot index overflow");
    const bytes = abi.sarraySize(words);
    const status: i32 = if (bytes % @sizeOf(u64) != 0)
        16
    else
        entry.rebindStateSlot(handle, idx, abi.sarrayWordsConst(words), bytes / @sizeOf(u64));
    if (status != 0) return churchRefusal(status, "the church runtime refused to rebind state slot");
    return abi.ioResultOk(Value.box(0));
}

pub fn leanReadStateSlot(program: Value, slot_index: u64, words_capacity: u64) callconv(.c) Value {
    _ = programClass();
    const handle = handleOf(program);
    const idx: usize = std.math.cast(usize, slot_index) orelse return churchRefusal(16, "state slot index overflow");
    const cap_words: usize = std.math.cast(usize, words_capacity) orelse return churchRefusal(34, "state slot capacity overflow");
    const cap_bytes = std.math.mul(usize, cap_words, @sizeOf(u64)) catch return churchRefusal(34, "state slot byte capacity overflow");
    const out = abi.allocScalarArray(1, cap_bytes, cap_bytes);
    var written: usize = 0;
    const status = entry.readStateSlot(handle, idx, abi.sarrayWordsMut(out), cap_words, &written);
    if (status != 0) {
        abi.decRef(out);
        return churchRefusal(status, "the church runtime refused to read state slot");
    }
    abi.sarraySetSize(out, written * @sizeOf(u64));
    return abi.ioResultOk(out);
}

pub fn leanArenaUsed(program: Value, workspace: Value) callconv(.c) Value {
    var used: u64 = 0;
    const status = entry.arenaUsed(
        handleOf(program),
        abi.sarrayWordsConst(workspace),
        abi.sarraySize(workspace) / @sizeOf(u64),
        &used,
    );
    if (status != 0) return churchRefusal(status, "the church runtime refused to read a data arena");
    return abi.ioResultOk(abi.boxU64(used));
}

pub fn leanCapture(
    program: Value,
    key: Value,
    narrowing: u8,
    answer: Value,
    workspace: Value,
) callconv(.c) Value {
    const handle = handleOf(program);
    const words = abi.sarrayWordsConst(workspace);
    const capacity = abi.sarraySize(workspace) / @sizeOf(u64);
    var need: u64 = 0;
    var status = entry.imageNeed(handle, words, capacity, &need);
    if (status == 0 and need > std.math.maxInt(usize) / @sizeOf(u64)) status = 34;
    if (status != 0) return churchRefusal(status, "the church runtime refused to read a data image");
    const need_words: usize = @intCast(need);
    const image = abi.allocScalarArray(1, 0, need_words * @sizeOf(u64));
    var written: usize = 0;
    var held: u32 = 0;
    const key_bytes = abi.stringBytes(key);
    status = entry.capture(
        handle,
        key_bytes.ptr,
        key_bytes.len,
        narrowing,
        abi.sarrayWordsConst(answer),
        abi.sarraySize(answer) / @sizeOf(u64),
        words,
        capacity,
        abi.sarrayWordsMut(image),
        need_words,
        &written,
        &held,
    );
    if (status != 0) {
        abi.decRef(image);
        return churchRefusal(status, "the church runtime refused to read a data image");
    }
    if (held == 0) {
        abi.decRef(image);
        return abi.ioResultOk(abi.mkOptionNone());
    }
    abi.sarraySetSize(image, written * @sizeOf(u64));
    return abi.ioResultOk(abi.mkOptionSome(image));
}

pub fn leanCaptureSegment(
    program: Value,
    narrowing: u8,
    answer: Value,
    workspace: Value,
) callconv(.c) Value {
    const handle = handleOf(program);
    const words = abi.sarrayWordsConst(workspace);
    const capacity = abi.sarraySize(workspace) / @sizeOf(u64);
    const answer_bytes = abi.sarraySize(answer);
    var need: u64 = 0;
    var status: i32 = if (answer_bytes % @sizeOf(u64) != 0)
        16
    else
        entry.segmentNeed(handle, words, capacity, &need);
    if (status == 0 and need > std.math.maxInt(usize) / @sizeOf(u64)) status = 34;
    if (status != 0) return churchRefusal(status, "the church runtime refused to read a data segment");
    const lanes = abi.allocScalarArray(1, answer_bytes, answer_bytes);
    if (answer_bytes != 0) @memcpy(abi.sarrayData(lanes)[0..answer_bytes], abi.sarrayData(answer)[0..answer_bytes]);
    const need_words: usize = @intCast(need);
    const segment = abi.allocScalarArray(1, 0, need_words * @sizeOf(u64));
    var written: usize = 0;
    status = entry.captureSegment(
        handle,
        narrowing,
        abi.sarrayWordsMut(lanes),
        answer_bytes / @sizeOf(u64),
        words,
        capacity,
        abi.sarrayWordsMut(segment),
        need_words,
        &written,
    );
    if (status != 0) {
        abi.decRef(lanes);
        abi.decRef(segment);
        return churchRefusal(status, "the church runtime refused to read a data segment");
    }
    abi.sarraySetSize(segment, written * @sizeOf(u64));
    return abi.ioResultOk(abi.mkPair(lanes, segment));
}

pub fn leanNeeds(program: Value) callconv(.c) Value {
    var lanes: u64 = 0;
    var bytes: u64 = 0;
    var policy = [_]u64{ 0, 0, 0, 0 };
    const status = entry.needs(
        handleOf(program),
        &lanes,
        &bytes,
        &policy[0],
        &policy[1],
        &policy[2],
        &policy[3],
    );
    if (status != 0) return churchRefusal(status, "the church runtime refused to name a program's needs");
    const needs = abi.allocCtor(abi.needs_tag, abi.needs_objects, abi.needs_scalar_bytes);
    abi.ctorSet(needs, abi.needs_data_words, churchOptional(policy[0], policy[1]));
    abi.ctorSet(needs, abi.needs_data_input_words, churchOptional(policy[2], policy[3]));
    abi.ctorSetU64(needs, abi.needs_answer_lanes, lanes);
    abi.ctorSetU64(needs, abi.needs_workspace_bytes, bytes);
    return abi.ioResultOk(needs);
}

pub fn leanWorkspace(program: Value) callconv(.c) Value {
    var lanes: u64 = 0;
    var bytes: u64 = 0;
    var policy = [_]u64{ 0, 0, 0, 0 };
    var status = entry.needs(
        handleOf(program),
        &lanes,
        &bytes,
        &policy[0],
        &policy[1],
        &policy[2],
        &policy[3],
    );
    if (status == 0 and bytes > std.math.maxInt(usize)) status = 34;
    if (status != 0) return churchRefusal(status, "the church runtime refused to name a program's needs");
    return abi.ioResultOk(churchZeros(@intCast(bytes)));
}

pub fn leanDataWorkspaceBytes(program: Value, segment_words: u64) callconv(.c) Value {
    var bytes: u64 = 0;
    const status = entry.dataWorkspaceNeed(handleOf(program), segment_words, &bytes);
    if (status != 0) return churchRefusal(status, "the church runtime refused the input workspace size");
    return abi.ioResultOk(abi.boxU64(bytes));
}

pub fn leanDataWorkspace(program: Value, segment_words: u64) callconv(.c) Value {
    var bytes: u64 = 0;
    var status = entry.dataWorkspaceNeed(handleOf(program), segment_words, &bytes);
    if (status == 0 and bytes > std.math.maxInt(usize)) status = 34;
    if (status != 0) return churchRefusal(status, "the church runtime refused the input workspace size");
    return abi.ioResultOk(churchZeros(@intCast(bytes)));
}

fn callFailure(status: i32, observed: *const runtime.CallRecord) Value {
    const excess = invocation_data.excessOf(observed.excess);
    if (excess.present != 0) {
        var buffer: [256]u8 = undefined;
        const len = @min(@as(usize, excess.bound.length), excess.bound.bytes.len);
        const message = std.fmt.bufPrint(
            &buffer,
            "the church runtime exhausted {s}: limit {d}, in use {d}, request {d}",
            .{ excess.bound.bytes[0..len], excess.limit, excess.in_use, excess.request },
        ) catch &buffer;
        return abi.otherError(@bitCast(status), message);
    }
    return abi.otherError(@bitCast(status), "the church runtime refused the call");
}

fn finishCall(
    status: i32,
    answer_in: Value,
    workspace: Value,
    chain: ?Value,
    observed: *const runtime.CallRecord,
    recording: bool,
    written: usize,
) Value {
    var answer = answer_in;
    if (status == 0 or recording or (chain != null and observed.entered)) {
        if (answer.isExclusive()) {
            abi.sarraySetSize(answer, written * @sizeOf(u64));
        } else {
            std.debug.assert(written == 0);
            abi.decRef(answer);
            answer = abi.allocScalarArray(1, 0, 0);
        }
    }
    if (recording) {
        const held_chain = if (chain) |value| abi.mkOptionSome(value) else abi.mkOptionNone();
        const fields = invocationFields(&invocation_data.of(observed.*));
        return abi.ioResultOk(
            abi.mkPair(
                abi.boxU32(@bitCast(status)),
                abi.mkPair(answer, abi.mkPair(workspace, abi.mkPair(held_chain, fields))),
            ),
        );
    }
    if (status == 0) {
        const rest = if (chain) |value| abi.mkPair(workspace, value) else workspace;
        return abi.ioResultOk(abi.mkPair(answer, rest));
    }
    const reason = callFailure(status, observed);
    if (chain) |value| {
        const failure = abi.allocCtor(@intFromBool(observed.entered), 1, 0);
        if (observed.entered) {
            const stop = abi.allocCtor(0, 4, 0);
            abi.ctorSet(stop, 0, reason);
            abi.ctorSet(stop, 1, answer);
            abi.ctorSet(stop, 2, workspace);
            abi.ctorSet(stop, 3, value);
            abi.ctorSet(failure, 0, stop);
        } else {
            abi.decRef(answer);
            abi.decRef(workspace);
            abi.decRef(value);
            abi.ctorSet(failure, 0, reason);
        }
        return abi.ioResultError(failure);
    }
    abi.decRef(answer);
    abi.decRef(workspace);
    return abi.ioResultError(reason);
}

fn churchCall(
    program: Value,
    arguments: Value,
    segment: ?Value,
    answer_in: Value,
    workspace_in: Value,
    chain_in: ?Value,
    recording: bool,
) Value {
    _ = programClass();
    var answer = answer_in;
    var workspace = workspace_in;
    var chain = chain_in;
    if (recording and entry.callRecordAbiVersion() != operation_abi.call_record_abi_version) {
        abi.decRef(answer);
        abi.decRef(workspace);
        if (chain) |value| abi.decRef(value);
        return churchRefusal(82, "the church call record ABI version differs from the shim");
    }
    const handle = handleOf(program);
    var observed: runtime.CallRecord = .{ .handle = handle };
    const bytes = abi.sarraySize(arguments);
    var lanes: u64 = 0;
    var need: u64 = 0;
    var policy = [_]u64{ 0, 0, 0, 0 };
    const bad_segment = if (segment) |seg| abi.sarraySize(seg) % @sizeOf(u64) != 0 else false;
    var status: i32 = if (bytes % @sizeOf(u64) != 0 or bad_segment)
        16
    else
        entry.needs(handle, &lanes, &need, &policy[0], &policy[1], &policy[2], &policy[3]);
    if (status == 0 and lanes > std.math.maxInt(usize) / @sizeOf(u64)) status = 34;
    if (status != 0) return finishCall(status, answer, workspace, chain, &observed, recording, 0);
    const answer_bytes: usize = @as(usize, @intCast(lanes)) * @sizeOf(u64);
    if (!answer.isExclusive() or abi.sarrayCapacity(answer) < answer_bytes) {
        abi.decRef(answer);
        answer = abi.allocScalarArray(1, 0, answer_bytes);
    }
    const workspace_bytes = abi.sarraySize(workspace);
    if (!workspace.isExclusive()) {
        abi.decRef(workspace);
        workspace = churchZeros(workspace_bytes);
    }
    if (chain) |value| chain = abi.sarrayEnsureExclusive(value);
    var written: usize = 0;
    status = entry.invoke(
        handle,
        abi.sarrayWordsConst(arguments)[0 .. bytes / @sizeOf(u64)],
        if (segment) |seg| abi.sarrayWordsConst(seg)[0 .. abi.sarraySize(seg) / @sizeOf(u64)] else null,
        abi.sarrayWordsMut(answer)[0 .. answer_bytes / @sizeOf(u64)],
        abi.sarrayWordsMut(workspace)[0 .. workspace_bytes / @sizeOf(u64)],
        if (chain) |value| abi.sarrayWordsMut(value) else null,
        if (chain) |value| abi.sarraySize(value) else 0,
        &written,
        &observed,
    );
    return finishCall(status, answer, workspace, chain, &observed, recording, written);
}

pub fn leanCall(program: Value, arguments: Value, answer: Value, workspace: Value) callconv(.c) Value {
    return churchCall(program, arguments, null, answer, workspace, null, false);
}

pub fn leanCallData(program: Value, arguments: Value, segment: Value, answer: Value, workspace: Value) callconv(.c) Value {
    return churchCall(program, arguments, segment, answer, workspace, null, false);
}

pub fn leanCallChainData(
    program: Value,
    arguments: Value,
    segment: Value,
    answer: Value,
    workspace: Value,
    chain: Value,
) callconv(.c) Value {
    return churchCall(program, arguments, segment, answer, workspace, chain, false);
}

pub fn leanCallChain(
    program: Value,
    arguments: Value,
    answer: Value,
    workspace: Value,
    chain: Value,
) callconv(.c) Value {
    return churchCall(program, arguments, null, answer, workspace, chain, false);
}

pub fn leanCallRecording(program: Value, arguments: Value, answer: Value, workspace: Value) callconv(.c) Value {
    return churchCall(program, arguments, null, answer, workspace, null, true);
}

pub fn leanCallChainRecording(
    program: Value,
    arguments: Value,
    answer: Value,
    workspace: Value,
    chain: Value,
) callconv(.c) Value {
    return churchCall(program, arguments, null, answer, workspace, chain, true);
}

pub fn leanCallDataRecording(
    program: Value,
    arguments: Value,
    segment: Value,
    answer: Value,
    workspace: Value,
) callconv(.c) Value {
    return churchCall(program, arguments, segment, answer, workspace, null, true);
}

pub fn leanCallChainDataRecording(
    program: Value,
    arguments: Value,
    segment: Value,
    answer: Value,
    workspace: Value,
    chain: Value,
) callconv(.c) Value {
    return churchCall(program, arguments, segment, answer, workspace, chain, true);
}

pub fn leanSeedChain(seed: u64, index: u64) callconv(.c) Value {
    const chain = churchZeros(4 * @sizeOf(u64));
    const status = entry.seedChain(abi.sarrayWordsMut(chain), abi.sarraySize(chain), seed, index);
    if (status != 0) {
        abi.decRef(chain);
        return churchRefusal(status, "the church runtime refused to seed a chain");
    }
    return abi.ioResultOk(chain);
}

pub fn leanWordOn(chain_in: Value) callconv(.c) Value {
    const chain = abi.sarrayEnsureExclusive(chain_in);
    var word_out: u64 = 0;
    const status = entry.wordOn(abi.sarrayWordsMut(chain), abi.sarraySize(chain), &word_out);
    if (status != 0) {
        abi.decRef(chain);
        return churchRefusal(status, "the church runtime refused to draw a word");
    }
    return abi.ioResultOk(abi.mkPair(abi.boxU64(word_out), chain));
}

pub fn leanNextChain(from: Value) callconv(.c) Value {
    const bytes = abi.sarraySize(from);
    const chain = churchZeros(bytes);
    const status = entry.nextChain(abi.sarrayWordsConst(from), abi.sarrayWordsMut(chain), bytes);
    if (status != 0) {
        abi.decRef(chain);
        return churchRefusal(status, "the church runtime refused to split a chain");
    }
    return abi.ioResultOk(chain);
}

fn currentPeakResidentBytes() u64 {
    switch (builtin.os.tag) {
        .linux => {
            var usage: std.os.linux.rusage = undefined;
            if (std.os.linux.errno(std.os.linux.getrusage(std.os.linux.rusage.SELF, &usage)) != .SUCCESS) return 0;
            return if (usage.maxrss > 0) @as(u64, @intCast(usage.maxrss)) * 1024 else 0;
        },
        else => {
            if (comptime builtin.os.tag.isDarwin()) {
                const usage = std.posix.getrusage(std.posix.rusage.SELF);
                return if (usage.maxrss > 0) @intCast(usage.maxrss) else 0;
            }
            return 0;
        },
    }
}

pub fn leanPeakResident() callconv(.c) Value {
    return abi.ioResultOk(abi.boxU64(currentPeakResidentBytes()));
}

pub fn leanReseed(seed: u64) callconv(.c) Value {
    const status = entry.reseed(seed);
    if (status != 0) return churchRefusal(status, "the church runtime refused the seed");
    return abi.ioResultOk(Value.box(0));
}

pub fn leanCheck(mode: u8) callconv(.c) Value {
    var previous: u8 = 0;
    const status = entry.check(mode, &previous);
    if (status != 0) return churchRefusal(status, "the church runtime refused the check");
    return abi.ioResultOk(Value.box(previous));
}

const capacity_word_count = blk: {
    var count: usize = 0;
    for (@typeInfo(entry.Capacity).@"struct".field_types) |field_type| {
        if (field_type == u64) count += 1;
    }
    break :blk count;
};

pub fn leanCapacity() callconv(.c) Value {
    var cap: entry.Capacity = undefined;
    const status = entry.capacity(&cap);
    if (status != 0) return churchRefusal(status, "the church runtime refused to name its capacity");
    const words = abi.allocArray(capacity_word_count, capacity_word_count);
    comptime var index: usize = 0;
    inline for (@typeInfo(entry.Capacity).@"struct".field_names, @typeInfo(entry.Capacity).@"struct".field_types) |field_name, field_type| {
        if (field_type == u64) {
            const pair = abi.mkPair(abi.mkString(field_name), abi.boxU64(@field(cap, field_name)));
            abi.arraySetCore(words, index, pair);
            index += 1;
        }
    }
    cap.exhausted_segment[cap.exhausted_segment.len - 1] = 0;
    const key_bytes: usize = @min(@as(usize, @intCast(cap.uncarried_key_bytes)), cap.uncarried_key.len);
    const strings = abi.mkPair(
        abi.mkString(cstrSlice(&cap.exhausted_segment)),
        abi.mkString(cap.uncarried_key[0..key_bytes]),
    );
    const named = abi.mkPair(abi.mkString(regionName(cap.exhausted_region)), strings);
    return abi.ioResultOk(abi.mkPair(words, named));
}

pub fn leanRandomProfile(program: Value) callconv(.c) Value {
    _ = programClass();
    var profile: u32 = 0;
    const status = entry.randomProfile(handleOf(program), &profile);
    if (status != 0) return churchRefusal(status, "the church runtime refused the profile query");
    return abi.ioResultOk(abi.boxU32(profile));
}

pub fn leanTestHandleStatus(handle: u64) callconv(.c) Value {
    var profile: u32 = 0;
    const status = entry.randomProfile(handle, &profile);
    return abi.ioResultOk(abi.boxU32(@bitCast(status)));
}

pub fn leanArtifactInfo(program: Value) callconv(.c) Value {
    if (entry.artifactInfoAbiVersion() != artifact_abi_version) {
        return abi.ioOtherError(0, "artifact metadata ABI version mismatch");
    }
    var info: artifact_data.Record = .{};
    const status = entry.artifactInfo(handleOf(program), &info);
    if (status != 0) {
        return abi.ioOtherError(@bitCast(status), "the retained program's artifact query was refused");
    }
    const raw_words = artifactWords(&info);
    const words = abi.allocArray(artifact_word_count, artifact_word_count);
    for (raw_words, 0..) |value, idx| abi.arraySetCore(words, idx, abi.boxU64(value));
    const raw_blobs = artifactBlobs(&info);
    const blobs = abi.allocArray(artifact_blob_count, artifact_blob_count);
    for (raw_blobs, 0..) |slice, idx| {
        const copy = abi.allocScalarArray(1, slice.len, slice.len);
        if (slice.len != 0) @memcpy(abi.sarrayData(copy)[0..slice.len], slice);
        abi.arraySetCore(blobs, idx, copy);
    }
    return abi.ioResultOk(abi.mkPair(words, blobs));
}

const pluck_certified: i32 = 0;
const pluck_refused: i32 = 1;
const pluck_short: i32 = 2;
const pluck_first_capacity: usize = 1 << 16;

fn pluckExcept(tag: u8, text: Value) Value {
    const result = abi.allocCtor(tag, 1, 0);
    abi.ctorSet(result, 0, text);
    return result;
}

pub fn leanPluckCertify(request: Value) callconv(.c) Value {
    const bytes = abi.stringBytes(request);
    var capacity: usize = pluck_first_capacity;
    for (0..2) |_| {
        const answer = abi.allocScalarArray(1, capacity, capacity);
        var needed: usize = 0;
        const status = @import("pluck").abi.certifyBytes(
            bytes.ptr,
            bytes.len,
            abi.sarrayData(answer),
            capacity,
            &needed,
        );
        if (status == pluck_short) {
            abi.decRef(answer);
            capacity = needed;
            continue;
        }
        if (status == pluck_certified or status == pluck_refused) {
            const text = abi.mkString(abi.sarrayData(answer)[0..needed]);
            abi.decRef(answer);
            return pluckExcept(if (status == pluck_certified) 1 else 0, text);
        }
        abi.decRef(answer);
        return pluckExcept(0, abi.mkString("pluck ran out of memory"));
    }
    return pluckExcept(0, abi.mkString("pluck changed the size of its answer between calls"));
}

var stream_class: std.atomic.Value(usize) = .init(0);

fn streamFinalize(data: ?*anyopaque) callconv(.c) void {
    const workspace: *stream.Workspace = @ptrCast(@alignCast(data.?));
    const allocator = workspace.allocator;
    workspace.deinit();
    allocator.destroy(workspace);
}

fn streamFailure(err: anyerror, workspace: ?*stream.Workspace) Value {
    var buf: [216]u8 = undefined;
    const message = if (workspace) |ws|
        std.fmt.bufPrint(&buf, "stream {s} after {d} inputs, using {d} of {d} arena words", .{
            @errorName(err), ws.processed, ws.arena.used, ws.arena.words.len,
        }) catch @errorName(err)
    else
        std.fmt.bufPrint(&buf, "stream {s}", .{@errorName(err)}) catch @errorName(err);
    return abi.ioOtherError(0, message);
}

fn streamValue(ws: *stream.Workspace) Value {
    return abi.ioResultOk(abi.allocExternal(externalClass(&stream_class, streamFinalize), ws));
}

fn streamOf(handle: Value) *stream.Workspace {
    return @ptrCast(@alignCast(abi.externalData(handle).?));
}

fn checkLease(ws: *const stream.Workspace, lease: Value) bool {
    const programs = abi.arrayValues(lease);
    var i: usize = 0;
    for (ws.ops) |op| {
        if (op.op != .call) continue;
        if (i >= programs.len or handleOf(programs[i]) != op.arg) return false;
        i += 1;
    }
    return i == programs.len;
}

pub fn leanStreamOpen(programs: Value, plan: Value, initial: Value, chain: Value, capacity: u64) callconv(.c) Value {
    const allocator = runtime.hostAllocator();
    if (abi.sarraySize(plan) % 8 != 0 or abi.sarraySize(initial) % 8 != 0 or abi.sarraySize(chain) != 32)
        return streamFailure(error.InvalidStreamPlan, null);
    const values = abi.arrayValues(programs);
    const handles = allocator.alloc(runtime.Handle, values.len) catch |err| return streamFailure(err, null);
    defer allocator.free(handles);
    for (values, handles) |value, *handle| handle.* = handleOf(value);
    const ws = allocator.create(stream.Workspace) catch |err| return streamFailure(err, null);
    ws.* = stream.Workspace.init(
        allocator,
        handles,
        abi.sarrayWordsConst(plan)[0 .. abi.sarraySize(plan) / 8],
        abi.sarrayWordsConst(initial)[0 .. abi.sarraySize(initial) / 8],
        abi.sarrayWordsConst(chain)[0..4].*,
        capacity,
    ) catch |err| {
        allocator.destroy(ws);
        return streamFailure(err, null);
    };
    return streamValue(ws);
}

pub fn leanStreamSnapshot(handle: Value) callconv(.c) Value {
    const ws = streamOf(handle);
    ws.acquire() catch |err| return streamFailure(err, null);
    defer ws.release();
    const copy = ws.allocator.create(stream.Workspace) catch |err| return streamFailure(err, ws);
    copy.* = ws.snapshot() catch |err| {
        ws.allocator.destroy(copy);
        return streamFailure(err, ws);
    };
    return streamValue(copy);
}

pub fn leanStreamRead(handle: Value) callconv(.c) Value {
    const ws = streamOf(handle);
    ws.acquire() catch |err| return streamFailure(err, null);
    defer ws.release();
    const state = abi.allocScalarArray(1, ws.state.len * 8, ws.state.len * 8);
    @memcpy(abi.sarrayWordsMut(state)[0..ws.state.len], ws.state);
    const stats = abi.allocScalarArray(1, 32, 32);
    abi.sarrayWordsMut(stats)[0..4].* = .{ ws.processed, ws.arena.used, ws.arena.words.len, ws.collections };
    return abi.ioResultOk(abi.mkPair(state, stats));
}

fn streamResult(ws: *stream.Workspace, input: ?[]const u8, skip: usize) Value {
    const count = if (input) |bytes| bytes.len - skip else 1;
    const words = std.math.mul(usize, count, ws.query_width) catch return streamFailure(error.StreamCapacityExceeded, ws);
    const size = std.math.mul(usize, words, 8) catch return streamFailure(error.StreamCapacityExceeded, ws);
    const out = abi.allocScalarArray(1, size, size);
    const output = abi.sarrayWordsMut(out)[0..words];
    const result = if (input) |bytes| ws.feed(bytes, skip, output) else ws.query(output);
    result catch |err| {
        abi.decRef(out);
        return streamFailure(err, ws);
    };
    return abi.ioResultOk(out);
}

pub fn leanStreamQuery(handle: Value, lease: Value) callconv(.c) Value {
    const ws = streamOf(handle);
    ws.acquire() catch |err| return streamFailure(err, null);
    defer ws.release();
    if (!checkLease(ws, lease)) return streamFailure(error.InvalidStreamPlan, ws);
    return streamResult(ws, null, 0);
}

pub fn leanStreamFeed(handle: Value, lease: Value, input: Value, start: u64, stop: u64, skip: u64) callconv(.c) Value {
    const ws = streamOf(handle);
    ws.acquire() catch |err| return streamFailure(err, null);
    defer ws.release();
    if (!checkLease(ws, lease)) return streamFailure(error.InvalidStreamPlan, ws);
    const bytes = abi.sarrayBytes(input);
    if (start > stop or stop > bytes.len or skip > stop - start) return streamFailure(error.InvalidStreamRange, ws);
    return streamResult(ws, bytes[start..stop], skip);
}
