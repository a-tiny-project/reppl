const std = @import("std");
const choir = @import("choir");
const gpu_abi = @import("gpu_abi");
const lane_program = @import("lanes.zig");
const abi = @import("operation_abi.zig");
const passes = choir.passes;

pub const Name = abi.Name;
pub const Message = abi.Message;
pub const Excess = abi.Excess;
pub const LocationFrame = abi.LocationFrame;
pub const Location = abi.Location;
pub const Cause = abi.Cause;
pub const BackendRefusal = abi.BackendRefusal;
pub const Preparation = abi.Preparation;
pub const Allocation = abi.Allocation;
pub const Measurement = abi.Measurement;
pub const BodyRefusal = abi.BodyRefusal;
pub const ProfileName = abi.ProfileName;
pub const BodySnapshot = abi.BodySnapshot;
pub const BodyAdmission = abi.BodyAdmission;
pub const Kernel = abi.Kernel;
pub const Failure = abi.Failure;

pub fn nameOf(value: passes.CauseName) Name {
    return textOf(Name, value);
}

pub fn nameFromSlice(value: []const u8) Name {
    return nameOf(passes.CauseName.of(value));
}

pub fn messageOf(value: passes.CauseText) Message {
    return textOf(Message, value);
}

pub fn messageFromSlice(value: []const u8) Message {
    return messageOf(passes.CauseText.of(value));
}

fn textOf(comptime T: type, value: anytype) T {
    var result: T = .{ .length = value.len, .truncated = @intFromBool(value.truncated) };
    @memcpy(result.bytes[0..value.len], value.bytes[0..value.len]);
    return result;
}

fn excessOf(value: ?passes.CauseExcess) Excess {
    const held = value orelse return .{};
    return .{ .present = 1, .bound = nameOf(held.bound), .limit = held.limit, .in_use = held.in_use, .request = held.request };
}

fn locationFrameOf(frame: passes.CauseLocation.Frame) LocationFrame {
    return .{
        .relation = switch (frame.relation) {
            .first => 0,
            .fused_with => 1,
            .called_from => 2,
            .within => 3,
        },
        .kind = switch (frame.kind) {
            .file => 0,
            .range => 1,
            .name => 2,
        },
        .label = nameOf(frame.label),
        .line = frame.line,
        .column = frame.column,
        .end_line = frame.end_line,
        .end_column = frame.end_column,
        .start_byte = frame.start_byte,
        .end_byte = frame.end_byte,
    };
}

fn locationOf(value: ?passes.CauseLocation) Location {
    var held = value orelse return .{};
    var out: Location = .{ .present = 1, .count = held.count, .truncated = @intFromBool(held.truncated), .rendered = messageOf(held.render()) };
    for (held.frames[0..held.count], out.frames[0..held.count]) |frame, *target| target.* = locationFrameOf(frame);
    return out;
}

fn causeOf(value: ?passes.PassCause) Cause {
    const held = value orelse return .{};
    return .{
        .present = 1,
        .error_name = nameFromSlice(@errorName(held.err)),
        .operation_present = @intFromBool(held.operation_name != null),
        .operation = if (held.operation_name) |name| nameOf(name) else .{},
        .message = messageOf(held.message),
        .location = locationOf(held.location),
        .excess = excessOf(held.excess),
    };
}

fn backendRefusalOf(value: gpu_abi.Refusal) BackendRefusal {
    if (value.clause == .none) return .{};
    var out: BackendRefusal = .{
        .present = 1,
        .clause = switch (value.clause) {
            .none => unreachable,
            .operation => 1,
            .mask => 2,
            .warp_kind => 3,
            .element_type => 4,
            .address_space => 5,
            .shape => 6,
            .control_flow => 7,
            .signature => 8,
            .stage_memory => 9,
            .subgroup_operation => 10,
            .feature => 11,
            .dtype => 12,
            .float_control => 13,
            .texture => 14,
            .runtime => 15,
            .call_depth => 16,
            .binding_slot => 17,
            .binding_bytes => 18,
            .buffer_limit => 19,
            .subgroup_size => 20,
        },
        .operation = nameFromSlice(value.operation.slice()),
    };
    switch (value.subject) {
        .none => {},
        .name => |name| {
            out.subject = 1;
            out.subject_name = nameFromSlice(name.slice());
        },
        .helper => |helper| {
            out.subject = 2;
            out.helper = helper;
        },
    }
    switch (value.figures) {
        .plain => {},
        .bound => |bound| {
            out.figures = 1;
            out.limit = bound.limit;
            out.in_use = bound.in_use;
            out.request = bound.request;
        },
        .capability => |capability| {
            out.figures = 2;
            out.required = capability.required;
            out.reported = capability.reported;
        },
    }
    return out;
}

fn preparationOf(value: @import("accy").preparation.BackendPreparationFailure) Preparation {
    const held = value.failure orelse return .{};
    return .{
        .present = 1,
        .kind = switch (held.kind) {
            .pass => 0,
            .verifier => 1,
            .target => 2,
            .exhausted => 3,
            .manager => 4,
        },
        .pipeline = nameFromSlice(value.pipeline_name orelse ""),
        .pass_present = @intFromBool(held.pass_name != null),
        .pass_name = if (held.pass_name) |name| nameFromSlice(name.slice()) else .{},
        .target_operation = nameOf(held.target_op_name),
        .target_symbol_present = @intFromBool(held.target_symbol_name != null),
        .target_symbol = if (held.target_symbol_name) |name| nameOf(name) else .{},
        .verifier_present = @intFromBool(held.verifier_error != null),
        .verifier_error = if (held.verifier_error) |err| nameFromSlice(@errorName(err)) else .{},
        .worker_count = held.worker_count,
        .cause = causeOf(held.cause),
    };
}

fn allocationOf(value: anytype) Allocation {
    const held = value orelse return .{};
    return .{
        .present = 1,
        .term = switch (held.term) {
            .retained => 0,
            .transient => 1,
        },
        .reason = switch (held.reason) {
            .quota => 0,
            .contiguous => 1,
        },
        .quota = held.quota,
        .reservation = held.reservation,
        .actual_allocation = held.actual_allocation,
        .request = held.request,
        .retained_reservation = held.retained_reservation,
        .transient_reservation = held.transient_reservation,
    };
}

fn measurementOf(value: anytype) Measurement {
    return if (value) |held| .{ .present = 1, .value = held } else .{};
}

fn bodyRefusalOf(value: ?gpu_abi.body.Refusal) BodyRefusal {
    const held = value orelse return .{};
    return .{
        .present = 1,
        .kind = switch (held.kind) {
            .missing_measurement => 0,
            .launch_feasibility => 1,
            .performance_policy => 2,
            .compilation_policy => 3,
            .loading_policy => 4,
        },
        .resource = switch (held.resource) {
            .target_profile => 0,
            .loaded_images => 16,
            .mapped_image_bytes => 17,
            .image_sections => 18,
            .image_imports => 19,
            .image_relocations => 20,
            .external_symbols => 21,
            .external_name_bytes => 22,
            .virtual_words => 23,
            .virtual_predicates => 24,
            .parameter_bytes => 25,
            .static_shared_bytes_bound => 26,
            .dynamic_shared_bytes_minimum => 27,
            .graph_nodes => 1,
            .graph_edges => 2,
            .source_bytes => 3,
            .emitted_bytes => 4,
            .compile_work => 5,
            .code_bytes => 6,
            .registers_per_thread => 7,
            .local_allocation_bytes => 8,
            .shared_allocation_bytes => 9,
            .stack_bytes_per_thread => 10,
            .local_bytes_per_thread => 11,
            .spill_load_bytes => 12,
            .spill_store_bytes => 13,
            .threads_per_block => 14,
            .active_blocks_per_multiprocessor => 15,
        },
        .limit = held.limit,
        .observed = measurementOf(held.observed),
        .in_use = held.in_use,
        .request = measurementOf(held.request),
    };
}

fn bodySnapshotOf(value: ?gpu_abi.body.Snapshot) BodySnapshot {
    const held = value orelse return .{};
    const resources = held.resources();
    var out: BodySnapshot = .{
        .present = 1,
        .profile = .{ .length = held.name_length, .truncated = @intFromBool(held.name_truncated) },
        .target = switch (resources.profile.target) {
            .cpu => 0,
            .cuda => 1,
        },
        .cuda_sm = measurementOf(resources.profile.cuda_sm),
        .driver_version = measurementOf(resources.profile.driver_version),
    };
    @memcpy(out.profile.bytes[0..held.name_length], held.name_storage[0..held.name_length]);
    inline for (@typeInfo(gpu_abi.body.Resources).@"struct".field_names) |field_name| {
        if (comptime !std.mem.eql(u8, field_name, "profile")) @field(out, field_name) = measurementOf(@field(resources, field_name));
    }
    return out;
}

fn bodyAdmissionOf(value: ?@import("accy").executable.fragment.BodyAdmissionFailure) BodyAdmission {
    const held = value orelse return .{};
    return .{
        .present = 1,
        .kernel_present = @intFromBool(held.kernel_id != null),
        .kernel = held.kernel_id orelse 0,
        .work_present = @intFromBool(held.work_item_id != null),
        .work = held.work_item_id orelse 0,
        .refusal = bodyRefusalOf(held.refusal),
        .measured = bodySnapshotOf(held.measured),
    };
}

fn kernelOf(value: @import("accy").artifact.KernelCompileFailure, present: bool) Kernel {
    if (!present) return .{};
    return .{
        .present = 1,
        .body_refusal = bodyRefusalOf(value.body_refusal),
        .stage_present = @intFromBool(value.stage_present),
        .stage = if (value.stage_present) switch (value.stage) {
            .kernelize => 0,
            .register => 1,
            .decode => 2,
            .lower => 3,
            .emit => 4,
        } else 0,
        .work_present = @intFromBool(value.work_item_id != null),
        .work = value.work_item_id orelse 0,
        .segment_present = @intFromBool(value.segment != null),
        .segment = if (value.segment) |segment| nameFromSlice(@tagName(segment)) else .{},
        .requested_bytes = value.requested_bytes,
        .refusal = backendRefusalOf(value.refusal),
        .cause = causeOf(value.cause),
        .allocation = allocationOf(value.allocation),
    };
}

pub fn of(value: ?lane_program.Failure) Failure {
    const held = value orelse return .{};
    return .{
        .present = 1,
        .body = bodyAdmissionOf(held.body),
        .stage = switch (held.stage) {
            .conversion => 0,
            .lift => 1,
            .backend => 2,
            .preparation => 3,
            .compile => 4,
            .load => 5,
            .workspace => 6,
            .invoke => 7,
        },
        .error_present = @intFromBool(held.err != null),
        .error_name = if (held.err) |err| nameFromSlice(@errorName(err)) else .{},
        .preparation = preparationOf(held.preparation),
        .kernel = kernelOf(held.kernel, held.kernel.body_refusal != null or held.kernel.stage_present or held.kernel.work_item_id != null or held.kernel.cause != null or held.kernel.allocation != null or held.kernel.segment != null or held.kernel.refusal.clause != .none),
        .load = backendRefusalOf(held.load),
    };
}
