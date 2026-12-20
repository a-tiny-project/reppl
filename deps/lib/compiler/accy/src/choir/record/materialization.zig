const std = @import("std");
const choir = @import("choir");
const ir = choir.ir;

pub const attribute_name = "accy.dispatch.materialized";
pub const namespace_version: u32 = 1;

pub const Control = struct {
    namespace_version: u32 = 1,
    operations: []const u32 = &.{},

    pub fn validate(self: Control, operation_count: u64) error{InvalidMaterializationControl}!void {
        if (self.namespace_version != 1) return error.InvalidMaterializationControl;
        var previous: ?u32 = null;
        for (self.operations) |ordinal| {
            if (ordinal >= operation_count) return error.InvalidMaterializationControl;
            if (previous) |prior| if (ordinal <= prior) return error.InvalidMaterializationControl;
            previous = ordinal;
        }
    }

    pub fn eql(self: Control, other: Control) bool {
        return self.namespace_version == other.namespace_version and std.mem.eql(u32, self.operations, other.operations);
    }
};

pub const Owned = struct {
    control: Control,
    storage: []u32,

    pub fn deinit(self: *Owned, allocator: std.mem.Allocator) void {
        allocator.free(self.storage);
        self.* = undefined;
    }
};

pub fn normalize(allocator: std.mem.Allocator, operations: []const u32) !Owned {
    const storage = try allocator.dupe(u32, operations);
    errdefer allocator.free(storage);
    std.mem.sort(u32, storage, {}, std.sort.asc(u32));
    var count: usize = 0;
    for (storage) |ordinal| {
        if (count != 0 and storage[count - 1] == ordinal) continue;
        storage[count] = ordinal;
        count += 1;
    }
    return .{ .control = .{ .operations = storage[0..count] }, .storage = storage };
}

pub fn encode(allocator: std.mem.Allocator, control: Control) ![]u8 {
    try control.validate(@as(u64, std.math.maxInt(u32)) + 1);
    var text: std.ArrayListUnmanaged(u8) = .empty;
    errdefer text.deinit(allocator);
    try text.appendSlice(allocator, "1:");
    for (control.operations, 0..) |ordinal, index| {
        if (index != 0) try text.append(allocator, ',');
        var buffer: [10]u8 = undefined;
        try text.appendSlice(allocator, try std.fmt.bufPrint(&buffer, "{d}", .{ordinal}));
    }
    return text.toOwnedSlice(allocator);
}

pub fn decode(allocator: std.mem.Allocator, text: []const u8) !Owned {
    if (!std.mem.startsWith(u8, text, "1:")) return error.InvalidMaterializationControl;
    var operations: std.ArrayListUnmanaged(u32) = .empty;
    errdefer operations.deinit(allocator);
    if (text.len != 2) {
        var entries = std.mem.splitScalar(u8, text[2..], ',');
        while (entries.next()) |entry| {
            if (entry.len == 0 or (entry.len > 1 and entry[0] == '0')) return error.InvalidMaterializationControl;
            for (entry) |character| if (character < '0' or character > '9') return error.InvalidMaterializationControl;
            try operations.append(allocator, std.fmt.parseInt(u32, entry, 10) catch return error.InvalidMaterializationControl);
        }
    }
    const control = Control{ .operations = operations.items };
    try control.validate(@as(u64, std.math.maxInt(u32)) + 1);
    const storage = try operations.toOwnedSlice(allocator);
    return .{ .control = .{ .operations = storage }, .storage = storage };
}

pub fn read(allocator: std.mem.Allocator, root: *ir.Operation) !Owned {
    const attribute = root.getAttr(attribute_name) orelse return normalize(allocator, &.{});
    const string = attribute.cast(ir.Attribute.StringAttr) orelse return error.InvalidMaterializationControl;
    return decode(allocator, string.getValue());
}

pub fn apply(allocator: std.mem.Allocator, root: *ir.Operation, operations: []const u32) !void {
    var owned = try normalize(allocator, operations);
    defer owned.deinit(allocator);
    if (owned.control.operations.len == 0) {
        _ = root.removeAttr(attribute_name);
        return;
    }
    const text = try encode(allocator, owned.control);
    defer allocator.free(text);
    try root.setAttr(attribute_name, try root.context.getStringAttr(text));
}

pub fn resolve(allocator: std.mem.Allocator, root: *ir.Operation, control: Control) ![]*ir.Operation {
    try control.validate(@as(u64, std.math.maxInt(u32)) + 1);
    const result = try allocator.alloc(*ir.Operation, control.operations.len);
    errdefer allocator.free(result);
    const Walk = struct {
        control: Control,
        result: []*ir.Operation,
        ordinal: u64 = 0,
        next: usize = 0,

        fn visit(self: *@This(), operation: *ir.Operation) !ir.WalkResult {
            if (self.ordinal > std.math.maxInt(u32)) return error.InvalidMaterializationControl;
            if (self.next < self.result.len and self.ordinal == self.control.operations[self.next]) {
                self.result[self.next] = operation;
                self.next += 1;
            }
            self.ordinal += 1;
            return .advance;
        }
    };
    var walk = Walk{ .control = control, .result = result };
    _ = try root.walk(.{ .order = .pre_order }, &walk, Walk.visit);
    try control.validate(walk.ordinal);
    if (walk.next != result.len) return error.InvalidMaterializationControl;
    return result;
}
