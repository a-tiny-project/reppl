const std = @import("std");
const composition = @import("../root.zig");
const loaded = @import("root.zig");

const abi = composition.abi;
const model = composition.module;
const source = composition.source;

pub fn invoke(context_optional: ?*abi.Context, call_site_id: u64, frame_optional: ?*abi.Frame) callconv(.c) i64 {
    const context = context_optional orelse {
        if (frame_optional) |frame| frame.setStatusIfCompatible(.incompatible_context);
        return statusCode(.incompatible_context);
    };
    const frame = frame_optional orelse return statusCode(.incompatible_frame);
    const context_status = context.validate();
    if (context_status != .ok) {
        frame.setStatusIfCompatible(context_status);
        return statusCode(context_status);
    }
    const owner: *loaded.LoadedComposition = @ptrFromInt(context.owner_address);
    if (owner.context.owner_cookie != context.owner_cookie or owner.context.owner_address != context.owner_address) {
        frame.setStatusIfCompatible(.incompatible_context);
        return statusCode(.incompatible_context);
    }
    const status = dispatch(owner, call_site_id, frame);
    frame.setStatusIfCompatible(status);
    return statusCode(status);
}

pub fn bindSlot(
    slots_optional: ?[*]u64,
    slot_index: u64,
    base_optional: ?*anyopaque,
    byte_offset: u64,
) callconv(.c) void {
    const slots = slots_optional orelse return;
    const base_addr: u64 = if (base_optional) |ptr| @intFromPtr(ptr) else 0;
    const idx = std.math.cast(usize, slot_index) orelse return;
    slots[idx] = base_addr +% byte_offset;
}

pub fn invokeSlots(
    context_address: u64,
    call_site_id: u64,
    slots_optional: ?[*]const u64,
    slot_count: u64,
) callconv(.c) i64 {
    if (context_address == 0) return statusCode(.incompatible_context);
    const context: *abi.Context = @ptrFromInt(context_address);
    const context_status = context.validate();
    if (context_status != .ok) return statusCode(context_status);
    const owner: *loaded.LoadedComposition = @ptrFromInt(context.owner_address);
    if (owner.context.owner_cookie != context.owner_cookie or owner.context.owner_address != context.owner_address) {
        return statusCode(.incompatible_context);
    }
    const prior = owner.slotStatus();
    if (prior != .ok) return statusCode(prior);
    const invocation_id = owner.reserveInvocation() orelse {
        _ = owner.slot_status.cmpxchgStrong(@backingInt(abi.Status.ok), @backingInt(abi.Status.composition_closing), .acq_rel, .acquire);
        return statusCode(.composition_closing);
    };
    defer owner.releaseInvocation(invocation_id);

    const status = dispatchSlots(owner, invocation_id, call_site_id, slots_optional, slot_count);
    if (status != .ok) {
        _ = owner.slot_status.cmpxchgStrong(@backingInt(abi.Status.ok), @backingInt(status), .acq_rel, .acquire);
    }
    return statusCode(status);
}

fn dispatchSlots(
    owner: *loaded.LoadedComposition,
    invocation_id: u64,
    call_site_id: u64,
    slots_optional: ?[*]const u64,
    slot_count: u64,
) abi.Status {
    const selected_variant = owner.module.variant(owner.selected_variant) orelse return .unknown_call_site;
    const call_site = selected_variant.callSite(.{ .value = call_site_id }) orelse return .unknown_call_site;
    const expected = std.math.add(usize, call_site.inputs.len, call_site.outputs.len) catch return .invalid_resource;
    const count = std.math.cast(usize, slot_count) orelse return .invalid_resource;
    if (count != expected or count > abi.max_resources) return .invalid_resource;
    if (count > 0 and slots_optional == null) return .invalid_resource;
    var resources_buf: [abi.max_resources]abi.Resource = undefined;
    const slots = if (count > 0) slots_optional.?[0..count] else &[_]u64{};
    for (call_site.inputs, 0..) |port, index| {
        const boundary = owner.module.source_module.boundary(port.boundary) orelse return .invalid_resource;
        const view = boundary.tensor() orelse return .invalid_resource;
        if (slots[index] == 0 or view.byte_size == 0) return .invalid_resource;
        resources_buf[index] = .{
            .context_cookie = owner.context.owner_cookie,
            .invocation_id = invocation_id,
            .handle = slots[index],
            .byte_size = view.byte_size,
            .access = @backingInt(port.access),
        };
    }
    for (call_site.outputs, 0..) |port, index| {
        const boundary = owner.module.source_module.boundary(port.boundary) orelse return .invalid_resource;
        const view = boundary.tensor() orelse return .invalid_resource;
        const slot_idx = call_site.inputs.len + index;
        if (slots[slot_idx] == 0 or view.byte_size == 0) return .invalid_resource;
        resources_buf[slot_idx] = .{
            .context_cookie = owner.context.owner_cookie,
            .invocation_id = invocation_id,
            .handle = slots[slot_idx],
            .byte_size = view.byte_size,
            .access = @backingInt(port.access),
        };
    }
    var frame = abi.Frame.init(owner.context.owner_cookie, invocation_id, resources_buf[0..count]);
    return dispatch(owner, call_site_id, &frame);
}

pub fn dispatch(owner: *loaded.LoadedComposition, call_site_id: u64, frame: *abi.Frame) abi.Status {
    if (owner.invocations.isClosing()) return .composition_closing;
    const frame_status = frame.validate(&owner.context);
    if (frame_status != .ok) return frame_status;
    const selected_variant = owner.module.variant(owner.selected_variant) orelse return .unknown_call_site;
    const call_site = selected_variant.callSite(.{ .value = call_site_id }) orelse return .unknown_call_site;
    const resources_status = validateResources(owner, call_site, frame);
    if (resources_status != .ok) return resources_status;
    const fragment_value = owner.loadedFragment(call_site.callee) orelse return .missing_fragment;
    const invoke_fn = fragment_value.vtable.invoke orelse return .missing_fragment;
    return invoke_fn(fragment_value.state, call_site, &owner.context, frame);
}

fn validateResources(owner: *const loaded.LoadedComposition, call_site: *const model.CallSite, frame: *const abi.Frame) abi.Status {
    const resolved = frame.resources(&owner.context);
    const resources = switch (resolved) {
        .status => |status| return status,
        .value => |values| values,
    };
    const expected_count = std.math.add(usize, call_site.inputs.len, call_site.outputs.len) catch return .invalid_resource;
    if (resources.len != expected_count or expected_count > abi.max_resources) return .invalid_resource;
    for (call_site.inputs, 0..) |port, index| {
        const boundary = owner.module.source_module.boundary(port.boundary) orelse return .invalid_resource;
        if (!resourceMatches(resources[index], boundary, port.access)) return .invalid_resource;
    }
    for (call_site.outputs, 0..) |port, index| {
        const boundary = owner.module.source_module.boundary(port.boundary) orelse return .invalid_resource;
        const resource = resources[call_site.inputs.len + index];
        if (!resourceMatches(resource, boundary, port.access)) return .invalid_resource;
    }
    return .ok;
}

fn statusCode(status: abi.Status) i64 {
    return @intCast(@backingInt(status));
}

fn resourceMatches(
    resource: abi.Resource,
    boundary: *const source.Boundary,
    expected_access: source.Access,
) bool {
    const access = resource.accessValue() orelse return false;
    const view = boundary.tensor() orelse return false;
    return resource.byte_size == view.byte_size and access == expected_access;
}
