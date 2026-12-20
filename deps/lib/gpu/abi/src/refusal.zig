const std = @import("std");
const errors = @import("errors.zig");

pub const Refusal = struct {
    clause: Clause = .none,
    operation: StaticName = .{},
    subject: Subject = .none,
    figures: Figures = .plain,

    pub fn init(clause: Clause, operation: []const u8, subject: Subject, figures: Figures) Refusal {
        std.debug.assert(clause != .none);
        std.debug.assert(std.meta.activeTag(figures) == clause.class());
        return .{
            .clause = clause,
            .operation = .init(operation),
            .subject = subject,
            .figures = figures,
        };
    }

    pub fn refuse(slot: ?*Refusal, refusal: Refusal) errors.Error {
        std.debug.assert(refusal.clause != .none);
        if (slot) |record| {
            if (record.clause == .none) record.* = refusal;
        }
        return refusal.clause.err();
    }

    pub fn nameOperation(slot: ?*Refusal, operation: []const u8) void {
        const record = slot orelse return;
        if (record.clause == .none) return;
        if (record.operation.len == 0) record.operation = .init(operation);
    }

    pub fn format(self: Refusal, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        if (self.clause == .none) return writer.writeAll("no refusal");
        if (self.operation.len != 0) try writer.print("{s}: ", .{self.operation.slice()});
        try writer.writeAll(self.clause.sentence());
        switch (self.subject) {
            .none => {},
            .name => |name| try writer.print(" ({s})", .{name.slice()}),
            .helper => |index| try writer.print(" (helper {d})", .{index}),
        }
        switch (self.figures) {
            .plain => {},
            .bound => |bound| try writer.print(
                ": limit {d}, in use {d}, requested {d}",
                .{ bound.limit, bound.in_use, bound.request },
            ),
            .capability => |capability| try writer.print(
                ": {d} required, device reports {d}",
                .{ capability.required, capability.reported },
            ),
        }
    }
};

pub const Clause = enum {
    none,
    operation,
    mask,
    warp_kind,
    element_type,
    address_space,
    shape,
    control_flow,
    signature,
    stage_memory,
    subgroup_operation,
    feature,
    dtype,
    float_control,
    texture,
    runtime,
    call_depth,
    binding_slot,
    binding_bytes,
    buffer_limit,
    subgroup_size,

    pub fn class(self: Clause) Class {
        return switch (self) {
            .none,
            .operation,
            .mask,
            .warp_kind,
            .element_type,
            .address_space,
            .shape,
            .control_flow,
            .signature,
            .stage_memory,
            .subgroup_operation,
            .feature,
            .dtype,
            .float_control,
            .texture,
            .runtime,
            => .plain,
            .call_depth, .binding_slot, .binding_bytes, .buffer_limit => .bound,
            .subgroup_size => .capability,
        };
    }

    pub fn err(self: Clause) errors.Error {
        std.debug.assert(self != .none);
        return switch (self) {
            .none => unreachable,
            .operation,
            .mask,
            .warp_kind,
            .element_type,
            .address_space,
            .shape,
            .control_flow,
            .signature,
            .stage_memory,
            .call_depth,
            => error.UnsupportedOperation,
            .binding_slot,
            .binding_bytes,
            .buffer_limit,
            .subgroup_size,
            .subgroup_operation,
            .feature,
            .dtype,
            .float_control,
            .texture,
            .runtime,
            => error.CapabilityMismatch,
        };
    }

    fn sentence(self: Clause) []const u8 {
        return switch (self) {
            .none => "no refusal",
            .operation => "the target has no lowering for this operation",
            .mask => "the mask must be the constant full mask",
            .warp_kind => "the warp kind has no network for this operand",
            .element_type => "the element type is not lowered for this operation",
            .address_space => "the address space is not lowered for this access",
            .shape => "the shape is not lowered",
            .control_flow => "the control flow is not lowered",
            .signature => "the signature is not lowered",
            .stage_memory => "the stage memory is not lowered",
            .call_depth => "the call chain is too deep",
            .binding_slot => "the binding slots are exhausted",
            .binding_bytes => "the binding bytes are exhausted",
            .buffer_limit => "the buffer exceeds the device limit",
            .subgroup_size => "the subgroup size is not admitted",
            .subgroup_operation => "the device lacks a subgroup operation",
            .feature => "the device lacks a feature",
            .dtype => "the device lacks an element type",
            .float_control => "the device lacks a float control",
            .texture => "the device lacks a texture capability",
            .runtime => "the runtime is not admitted",
        };
    }
};

pub const Class = enum { plain, bound, capability };

pub const Figures = union(Class) {
    plain,
    bound: struct { limit: u64, in_use: u64, request: u64 },
    capability: struct { required: u64, reported: u64 },
};

pub const Subject = union(enum) {
    none,
    name: StaticName,
    helper: u32,
};

pub const StaticName = struct {
    pub const capacity = 64;

    bytes: [capacity]u8 = undefined,
    len: u8 = 0,

    pub fn init(text: []const u8) StaticName {
        std.debug.assert(text.len <= capacity);
        var name: StaticName = .{ .len = @intCast(text.len) };
        @memcpy(name.bytes[0..text.len], text);
        return name;
    }

    pub fn slice(self: *const StaticName) []const u8 {
        return self.bytes[0..self.len];
    }
};

fn expectPrints(expected: []const u8, refusal: Refusal) !void {
    var buffer: [256]u8 = undefined;
    var writer: std.Io.Writer = .fixed(&buffer);
    try writer.print("{f}", .{refusal});
    try std.testing.expectEqualStrings(expected, writer.buffered());
}
