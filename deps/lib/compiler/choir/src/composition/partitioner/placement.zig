const std = @import("std");
const gpu_abi = @import("gpu_abi");
const ir = @import("core");
const composition = @import("../root.zig");
const api = @import("root.zig");

pub const Demand = struct {
    storage: gpu_abi.DTypeSet = .{},
    arithmetic: gpu_abi.DTypeSet = .{},
    bytes: u64 = 0,
    feature: ?[]const u8 = null,
};

pub const Capabilities = struct {
    name: []const u8,
    storage: gpu_abi.DTypeSet,
    arithmetic: gpu_abi.DTypeSet,
    features: []const []const u8 = &.{},
    workspace_limit: u64,

    fn has(self: Capabilities, feature: []const u8) bool {
        for (self.features) |candidate| {
            if (std.mem.eql(u8, candidate, feature)) return true;
        }
        return false;
    }
};

pub const Request = union(enum) {
    first_of: []const Capabilities,
    strict: Capabilities,

    fn targets(self: *const Request) []const Capabilities {
        return switch (self.*) {
            .first_of => |list| list,
            .strict => |*target| target[0..1],
        };
    }
};

pub const max_targets = 8;

pub const Missing = union(enum) {
    storage: gpu_abi.DType,
    arithmetic: gpu_abi.DType,
    feature: []const u8,
    workspace: struct { limit: u64, required: u64 },
};

pub const Miss = struct {
    target: []const u8,
    missing: Missing,
    operation: []const u8,
    location: ir.Location,
};

pub const Refused = struct {
    code: enum { NoTargetQualifies, PlacementRefused, RouteDeclaresNoDemand, TooManyTargets },
    partition: composition.PartitionId = .{ .value = 0 },
    misses: [max_targets]Miss = undefined,
    count: usize = 0,

    pub fn slice(self: *const Refused) []const Miss {
        return self.misses[0..self.count];
    }
};

pub const Placement = struct {
    partition: composition.PartitionId,
    target: u32,
};

const Digest = [std.crypto.hash.sha2.Sha256.digest_length]u8;

pub const Plan = struct {
    allocator: std.mem.Allocator,
    rows: []const Placement,
    snapshot: []const u8,
    products: []const Digest,

    pub fn deinit(self: *Plan) void {
        self.allocator.free(self.rows);
        self.allocator.free(self.snapshot);
        self.allocator.free(self.products);
        self.* = undefined;
    }

    pub fn verify(self: *const Plan, checked: *const api.CheckedProducts, request: Request) !void {
        const snapshot = try encode(self.allocator, request.targets());
        defer self.allocator.free(snapshot);
        if (!std.mem.eql(u8, snapshot, self.snapshot)) return error.PlacementStale;
        const rows = checked.productRows();
        if (rows.len != self.products.len) return error.PlacementStale;
        for (rows, self.products) |row, expected| {
            if (!std.mem.eql(u8, &digest(row), &expected)) return error.PlacementStale;
        }
    }
};

fn digest(row: api.draft.Product) Digest {
    var out: Digest = undefined;
    std.crypto.hash.sha2.Sha256.hash(row.key.record.bytes(), &out, .{});
    return out;
}

fn encode(allocator: std.mem.Allocator, targets: []const Capabilities) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(allocator);
    const number = struct {
        fn put(list: *std.ArrayList(u8), a: std.mem.Allocator, value: u64) !void {
            var bytes: [8]u8 = undefined;
            std.mem.writeInt(u64, &bytes, value, .little);
            try list.appendSlice(a, &bytes);
        }
    }.put;
    try number(&out, allocator, targets.len);
    for (targets) |target| {
        try number(&out, allocator, target.name.len);
        try out.appendSlice(allocator, target.name);
        try number(&out, allocator, target.storage.bits);
        try number(&out, allocator, target.arithmetic.bits);
        try number(&out, allocator, target.workspace_limit);
        try number(&out, allocator, target.features.len);
        for (target.features) |feature| {
            try number(&out, allocator, feature.len);
            try out.appendSlice(allocator, feature);
        }
    }
    return out.toOwnedSlice(allocator);
}

const Walk = struct {
    target: *const Capabilities,
    demand: *const fn (*ir.Operation) Demand,
    bytes: u64 = 0,
    miss: ?Miss = null,

    fn visit(self: *Walk, op: *ir.Operation) ir.WalkResult {
        const need = self.demand(op);
        self.bytes +|= need.bytes;
        const missing: ?Missing = missing: {
            var storage = need.storage;
            storage.bits &= ~self.target.storage.bits;
            if (first(storage)) |dtype| break :missing .{ .storage = dtype };
            var arithmetic = need.arithmetic;
            arithmetic.bits &= ~self.target.arithmetic.bits;
            if (first(arithmetic)) |dtype| break :missing .{ .arithmetic = dtype };
            if (need.feature) |feature| {
                if (!self.target.has(feature)) break :missing .{ .feature = feature };
            }
            if (self.bytes > self.target.workspace_limit) break :missing .{ .workspace = .{
                .limit = self.target.workspace_limit,
                .required = self.bytes,
            } };
            break :missing null;
        };
        const found = missing orelse return .advance;
        self.miss = .{
            .target = self.target.name,
            .missing = found,
            .operation = op.name.name,
            .location = op.location,
        };
        return .interrupt;
    }

    fn first(set: gpu_abi.DTypeSet) ?gpu_abi.DType {
        for (std.enums.values(gpu_abi.DType)) |dtype| {
            if (set.contains(dtype)) return dtype;
        }
        return null;
    }
};

fn qualify(
    module: *ir.Operation,
    demand: *const fn (*ir.Operation) Demand,
    target: *const Capabilities,
) !?Miss {
    var walk = Walk{ .target = target, .demand = demand };
    _ = try module.walk(.{ .order = .pre_order }, &walk, Walk.visit);
    return walk.miss;
}

pub fn place(
    allocator: std.mem.Allocator,
    checked: *const api.CheckedProducts,
    request: Request,
    refused: *?Refused,
) !Plan {
    refused.* = null;
    const targets = request.targets();
    if (targets.len > max_targets) {
        refused.* = .{ .code = .TooManyTargets, .count = 0 };
        return error.PlacementRefused;
    }
    const routes = checked.request().routes;
    var rows: std.ArrayList(Placement) = .empty;
    errdefer rows.deinit(allocator);
    for (checked.productRows()) |row| {
        const partition = checked.sourceModule().partition(row.partition).?;
        const route = for (routes) |candidate| {
            if (candidate.pipeline.eql(partition.pipeline)) break candidate;
        } else return error.PlacementStale;
        if (route.kind != .array) continue;
        const demand = route.demand orelse {
            refused.* = .{ .code = .RouteDeclaresNoDemand, .partition = row.partition };
            return error.PlacementRefused;
        };
        var failure = Refused{
            .code = if (request == .strict) .PlacementRefused else .NoTargetQualifies,
            .partition = row.partition,
        };
        var chosen: ?u32 = null;
        for (targets, 0..) |*target, index| {
            if (try qualify(@constCast(row.module), demand, target)) |miss| {
                failure.misses[failure.count] = miss;
                failure.count += 1;
            } else {
                chosen = @intCast(index);
                break;
            }
        }
        const target = chosen orelse {
            refused.* = failure;
            return error.PlacementRefused;
        };
        try rows.append(allocator, .{ .partition = row.partition, .target = target });
    }
    const snapshot = try encode(allocator, targets);
    errdefer allocator.free(snapshot);
    const products = try allocator.alloc(Digest, checked.productRows().len);
    errdefer allocator.free(products);
    for (checked.productRows(), products) |row, *out| out.* = digest(row);
    const owned = try rows.toOwnedSlice(allocator);
    return .{ .allocator = allocator, .rows = owned, .snapshot = snapshot, .products = products };
}
