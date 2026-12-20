const std = @import("std");
const ir = @import("../root.zig");
const effects = @import("effects.zig");

pub const attribute_name = "host_contract";
pub const schema_version: u32 = 1;
pub const Limits = struct {
    bytes: usize,
    resources: usize,
    terms: usize,

    pub const standard: Limits = .{ .bytes = 65536, .resources = 64, .terms = 256 };
};
pub const Resource = struct { name: []const u8, capacity: u64 };
pub const Access = struct { read: bool = false, write: bool = false, retain: bool = false };
pub const ResourceAccess = struct { resource: usize, access: Access, ordered: bool = false };
pub const Size = union(enum) {
    resource: usize,
    argument_extent: struct { argument: usize, axis: usize },
};
pub const Term = struct { size: Size, coefficient: u64 };
pub const Affine = struct {
    constant: u64 = 0,
    terms: []const Term = &.{},

    pub fn evaluate(self: Affine, sizes: []const u64) !u64 {
        if (sizes.len != self.terms.len) return error.HostBoundArityMismatch;
        var total = self.constant;
        for (self.terms, sizes) |term, size| {
            const part = std.math.mul(u64, term.coefficient, size) catch return error.HostBoundOverflow;
            total = std.math.add(u64, total, part) catch return error.HostBoundOverflow;
        }
        return total;
    }
};
pub const Lifetime = union(enum) { call, resource: usize, static };
pub const Result = struct {
    ownership: union(enum) { none, owned, borrowed: usize } = .none,
    lifetime: Lifetime = .call,
    alias: ?usize = null,
};
pub const Failure = struct { name: []const u8, result: usize, value: u64 };
pub const Summary = struct {
    version: u32 = schema_version,
    resources: []const Resource = &.{},
    allocation: union(enum) { none, resource: usize, unbounded } = .none,
    failures: []const Failure = &.{},
    allocation_failure: ?usize = null,
    divergence: enum { never, may } = .never,
    arguments: []const Access,
    results: []const Result,
    resource_access: []const ResourceAccess = &.{},
    steps: ?Affine = null,
    scratch_bytes: ?Affine = null,

    pub fn validate(self: Summary, ranks: ?[]const usize, limits: Limits) !void {
        if (self.version != schema_version) return error.UnknownHostContractSchema;
        if (self.resources.len > limits.resources) return error.HostContractCapacity;
        if (ranks) |known| if (known.len != self.arguments.len) return error.HostContractArityMismatch;
        for (self.resources, 0..) |resource, index| {
            if (resource.name.len == 0) return error.InvalidHostContract;
            for (self.resources[0..index]) |previous| {
                if (std.mem.eql(u8, resource.name, previous.name)) return error.InvalidHostContract;
            }
        }
        if (self.allocation_failure) |failure| {
            if (failure >= self.failures.len or self.allocation == .none) {
                return error.InvalidHostContract;
            }
        }
        switch (self.allocation) {
            .resource => |index| {
                try self.checkResource(index);
                if (self.allocation_failure == null) return error.InvalidHostContract;
            },
            else => {},
        }
        for (self.resource_access) |access| try self.checkResource(access.resource);
        for (self.failures) |failure| {
            if (failure.name.len == 0 or failure.result >= self.results.len) return error.InvalidHostContract;
        }
        for (self.results) |result| {
            switch (result.lifetime) {
                .resource => |index| try self.checkResource(index),
                else => {},
            }
            if (result.alias) |argument| {
                if (argument >= self.arguments.len) return error.InvalidHostContract;
                if (result.ownership != .borrowed or result.ownership.borrowed != argument) {
                    return error.InvalidHostContract;
                }
            }
            switch (result.ownership) {
                .borrowed => |argument| {
                    if (argument >= self.arguments.len or result.alias != argument) return error.InvalidHostContract;
                },
                .owned => {
                    if (result.lifetime == .call) return error.InvalidHostContract;
                },
                .none => if (result.alias != null) return error.InvalidHostContract,
            }
        }
        var terms: usize = 0;
        for ([_]?Affine{ self.steps, self.scratch_bytes }) |bound| {
            const affine = bound orelse continue;
            terms = std.math.add(usize, terms, affine.terms.len) catch return error.HostContractCapacity;
            if (terms > limits.terms) return error.HostContractCapacity;
            for (affine.terms) |term| switch (term.size) {
                .resource => |index| try self.checkResource(index),
                .argument_extent => |extent| {
                    if (extent.argument >= self.arguments.len) return error.InvalidHostContract;
                    if (ranks) |known| if (extent.axis >= known[extent.argument]) return error.InvalidHostContract;
                },
            };
        }
    }

    fn checkResource(self: Summary, index: usize) !void {
        if (index >= self.resources.len) return error.InvalidHostContract;
    }

    pub fn bounded(self: Summary) bool {
        return self.allocation != .unbounded and self.divergence == .never and
            self.steps != null and self.scratch_bytes != null;
    }
};

pub const Decoded = std.json.Parsed(Summary);

pub fn decode(allocator: std.mem.Allocator, op: *const ir.Operation, limits: Limits) !?Decoded {
    const attribute = op.getAttr(attribute_name) orelse return null;
    const string = attribute.cast(ir.Attribute.StringAttr) orelse return error.InvalidHostContract;
    const bytes = string.getValue();
    if (bytes.len > limits.bytes) return error.HostContractCapacity;
    var parsed = std.json.parseFromSlice(Summary, allocator, bytes, .{}) catch |err| {
        if (err == error.OutOfMemory) return err;
        return error.InvalidHostContract;
    };
    errdefer parsed.deinit();
    try parsed.value.validate(null, limits);
    return parsed;
}

pub fn attach(allocator: std.mem.Allocator, op: *ir.Operation, summary: Summary, limits: Limits) !void {
    try summary.validate(null, limits);
    const bytes = try std.json.Stringify.valueAlloc(allocator, summary, .{});
    defer allocator.free(bytes);
    if (bytes.len > limits.bytes) return error.HostContractCapacity;
    try op.setAttr(attribute_name, try op.context.getStringAttr(bytes));
}

pub fn callDeclaration(
    allocator: std.mem.Allocator,
    call: *ir.Operation,
    callee: *ir.Operation,
    limits: Limits,
) !?effects.Declaration {
    var parsed = try decode(allocator, callee, limits) orelse return null;
    defer parsed.deinit();
    const function = callee.getInterface(ir.interfaces.FunctionOpInterface) orelse return error.InvalidHostContract;
    if (function.hasBody(callee)) return error.HostContractOnDefinedFunction;
    const summary = parsed.value;
    const binding = call.interface(ir.interfaces.CallOpInterface) orelse return null;
    const arguments = binding.call(.getArgumentValues, .{});
    if (binding.call(.getArgumentKeywords, .{}).len != 0 or
        arguments.len != call.getNumOperands()) return null;
    for (arguments, call.getOperandValues()) |actual, operand| {
        if (actual != operand) return null;
    }
    const input_types = callee.getAttrAs(ir.Attribute.TypeListAttr, "input_types") orelse return error.InvalidHostContract;
    const parameters = input_types.getValues();
    if (parameters.len != call.getNumOperands() or summary.arguments.len != parameters.len or
        summary.results.len != call.getNumResults() or callee.getNumResults() != call.getNumResults())
    {
        return error.HostContractArityMismatch;
    }
    for (parameters, call.getOperandValues()) |expected, actual| {
        if (!expected.eql(actual.type)) return error.HostContractTypeMismatch;
    }
    for (callee.getResultTypes(), call.getResultTypes()) |expected, actual| {
        if (!expected.eql(actual)) return error.HostContractTypeMismatch;
    }
    var records: std.ArrayListUnmanaged(effects.Fact) = .empty;
    errdefer records.deinit(allocator);
    for (summary.arguments, 0..) |access, index| try appendAccess(allocator, &records, access, .{ .operand = index }, false);
    for (summary.resource_access) |access| {
        const name = try callee.context.getStringAttr(summary.resources[access.resource].name);
        try appendAccess(allocator, &records, access.access, .{ .global = name.cast(ir.Attribute.StringAttr).?.getValue() }, access.ordered);
    }
    for (summary.results, 0..) |result, index| {
        const lifetime: effects.Scope = switch (result.lifetime) {
            .call => .operation,
            .static => .{ .named = "static" },
            .resource => |resource| .{ .named = (try callee.context.getStringAttr(summary.resources[resource].name)).cast(ir.Attribute.StringAttr).?.getValue() },
        };
        try records.append(allocator, .{ .result = .{
            .index = index,
            .ownership = switch (result.ownership) {
                .none => .none,
                .owned => .owned,
                .borrowed => .borrowed,
            },
            .fresh_identity = false,
            .alias = if (result.alias) |argument| .{ .operand = argument } else null,
            .lifetime = lifetime,
        } });
    }
    switch (summary.allocation) {
        .none => {},
        .resource => |index| {
            const name = (try callee.context.getStringAttr(summary.resources[index].name)).cast(ir.Attribute.StringAttr).?.getValue();
            try records.append(allocator, .{ .event = .{
                .kind = .allocate,
                .resource = .{ .subject = .{ .global = name }, .allocator_domain = name },
            } });
        },
        .unbounded => try records.append(allocator, .{ .event = .{ .kind = .allocate } }),
    }
    if (summary.divergence == .may) try records.append(allocator, .{ .event = .{ .kind = .diverge } });
    var checked_bounds = true;
    for ([_]?Affine{ summary.steps, summary.scratch_bytes }) |bound| {
        if (bound) |affine| for (affine.terms) |term| {
            if (term.size == .argument_extent) checked_bounds = false;
        };
    }
    const storage = try records.toOwnedSlice(allocator);
    return .{ .storage = storage, .facts = .{ .records = storage, .complete = summary.bounded() and checked_bounds } };
}

fn appendAccess(
    allocator: std.mem.Allocator,
    records: *std.ArrayListUnmanaged(effects.Fact),
    access: Access,
    subject: effects.Subject,
    ordered: bool,
) !void {
    for ([_]bool{ access.read, access.write, access.retain }, [_]effects.EventKind{ .read, .write, .retain }) |present, kind| {
        if (present) try records.append(allocator, .{ .event = .{
            .kind = kind,
            .resource = .{ .subject = subject },
            .ordered = ordered,
        } });
    }
}
