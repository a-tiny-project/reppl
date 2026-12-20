const std = @import("std");
const ir = @import("root.zig");
const facts = ir.interfaces.effects;

pub const Limits = struct {
    location_depth: usize = 64,
    location_nodes: usize = 65536,
};

pub const Exhaustion = struct { limit: usize, used: usize, requested: usize };

pub const Work = struct {
    limit: usize = std.math.maxInt(usize),
    used: usize = 0,
    rejected: usize = 0,

    pub fn charge(self: *Work, units: usize) !void {
        if (units > self.limit - self.used) {
            self.rejected = units;
            return error.PartitionWorkExhausted;
        }
        self.used += units;
    }
};

const Revision = struct {
    limits: Limits,
    work: ?*Work = null,
    exhaustion: ?*?Exhaustion = null,
    location_nodes: usize = 0,
    target: union(enum) { record: []usize, compare: []const usize },
    used: usize = 0,
    same: bool = true,

    fn word(self: *Revision, value: usize) !void {
        if (self.work) |work| try work.charge(1);
        switch (self.target) {
            .record => |room| if (self.used < room.len) {
                room[self.used] = value;
            },
            .compare => |expected| self.same = self.same and
                self.used < expected.len and expected[self.used] == value,
        }
        self.used += 1;
    }

    fn wide(self: *Revision, value: u64) !void {
        if (@sizeOf(usize) >= @sizeOf(u64)) {
            try self.word(@intCast(value));
        } else {
            try self.word(@truncate(value));
            try self.word(@intCast(value >> 32));
        }
    }

    fn text(self: *Revision, bytes: []const u8) !void {
        if (self.work) |work| try work.charge(bytes.len);
        const width = @sizeOf(usize);
        try self.word(bytes.len);
        var rest = bytes;
        while (rest.len >= width) : (rest = rest[width..]) {
            try self.word(std.mem.readInt(usize, rest[0..width], .little));
        }
        if (rest.len == 0) return;
        var tail: [width]u8 = @splat(0);
        @memcpy(tail[0..rest.len], rest);
        try self.word(std.mem.readInt(usize, &tail, .little));
    }

    fn typed(self: *Revision, operand: *ir.Value) !void {
        try self.word(@intFromPtr(operand));
        try self.word(@intFromPtr(operand.type.impl));
        try self.word(@backingInt(operand.type.type_id));
        try self.word(@backingInt(std.meta.activeTag(operand.kind)));
        switch (operand.kind) {
            .op_result => |info| {
                try self.word(@intFromPtr(info.owner));
                try self.word(info.result_number);
            },
            .block_argument => |info| {
                try self.word(@intFromPtr(info.owner));
                try self.word(info.arg_number);
            },
        }
    }

    fn location(self: *Revision, loc: ir.Location, depth: usize) !void {
        if (depth >= self.limits.location_depth or
            self.location_nodes >= self.limits.location_nodes)
        {
            if (self.exhaustion) |output| output.* = if (depth >= self.limits.location_depth)
                .{ .limit = self.limits.location_depth, .used = depth, .requested = 1 }
            else
                .{
                    .limit = self.limits.location_nodes,
                    .used = self.location_nodes,
                    .requested = 1,
                };
            return error.LocationLimit;
        }
        self.location_nodes += 1;
        try self.word(@backingInt(std.meta.activeTag(loc)));
        switch (loc) {
            .unknown => {},
            .file => |file| {
                try self.text(file.filename);
                try self.word(file.line);
                try self.word(file.column);
            },
            .file_range => |range| {
                try self.text(range.filename);
                for ([_]ir.Location.FilePosition{ range.start, range.end }) |position| {
                    try self.wide(position.byte);
                    try self.word(position.line);
                    try self.word(position.column);
                }
            },
            .name => |name| {
                try self.text(name.name);
                try self.word(@intFromBool(name.child != null));
                if (name.child) |child| try self.location(child.*, depth + 1);
            },
            .fused => |fused| {
                try self.word(pointer(fused.metadata));
                try self.word(fused.locations.len);
                for (fused.locations) |child| try self.location(child, depth + 1);
            },
            .call_site => |site| {
                try self.location(site.callee.*, depth + 1);
                try self.location(site.caller.*, depth + 1);
            },
        }
    }
};

pub fn matches(op: *ir.Operation, expected: []const usize, limits: Limits) bool {
    var revision = Revision{ .target = .{ .compare = expected }, .limits = limits };
    revisionInto(&revision, op) catch return false;
    return revision.same and revision.used == expected.len;
}

pub fn count(op: *ir.Operation, limits: Limits) !usize {
    var revision = Revision{ .target = .{ .record = &.{} }, .limits = limits };
    try revisionInto(&revision, op);
    return revision.used;
}

pub fn write(op: *ir.Operation, storage: []usize, limits: Limits) !void {
    var revision = Revision{ .target = .{ .record = storage }, .limits = limits };
    try revisionInto(&revision, op);
    if (revision.used != storage.len) return error.RevisionCapacity;
}

pub fn countBounded(op: *ir.Operation, limits: Limits, work: *Work, failure: *?Exhaustion) !usize {
    var revision = Revision{
        .target = .{ .record = &.{} },
        .limits = limits,
        .work = work,
        .exhaustion = failure,
    };
    try revisionInto(&revision, op);
    return revision.used;
}

pub fn writeBounded(op: *ir.Operation, storage: []usize, limits: Limits, work: *Work) !void {
    var revision = Revision{ .target = .{ .record = storage }, .limits = limits, .work = work };
    try revisionInto(&revision, op);
    if (revision.used != storage.len) return error.RevisionCapacity;
}

pub fn matchesBounded(
    op: *ir.Operation,
    expected: []const usize,
    limits: Limits,
    work: *Work,
    failure: *?Exhaustion,
) !bool {
    var revision = Revision{
        .target = .{ .compare = expected },
        .limits = limits,
        .work = work,
        .exhaustion = failure,
    };
    try revisionInto(&revision, op);
    return revision.same and revision.used == expected.len;
}

pub fn record(allocator: std.mem.Allocator, op: *ir.Operation, limits: Limits) ![]usize {
    var small: [64]usize = undefined;
    var first = Revision{ .target = .{ .record = &small }, .limits = limits };
    try revisionInto(&first, op);
    const words = try allocator.alloc(usize, first.used);
    errdefer allocator.free(words);
    if (first.used <= small.len) {
        @memcpy(words, small[0..first.used]);
        return words;
    }
    var second = Revision{ .target = .{ .record = words }, .limits = limits };
    try revisionInto(&second, op);
    std.debug.assert(second.used == words.len);
    return words;
}

fn revisionInto(revision: *Revision, op: *ir.Operation) !void {
    try revision.text(op.name.name);
    try revision.word(pointer(op.getBlock()));
    try revision.word(pointer(op.prev_op));
    try revision.word(pointer(op.next_op));
    try revision.word(pointer(op.getInterface(facts.EffectOpInterface)));
    try revision.word(pointer(op.getInterface(ir.interfaces.CallOpInterface)));
    try revision.word(pointer(try resolveCallee(op, revision.work)));
    try revision.location(op.getLoc(), 0);
    const arithmetic = op.getContext().arithmetic_policy;
    try revision.text(&arithmetic.canonicalBytes());
    if (op.properties.model) |model| {
        if (model.serialization != .single_attribute) return error.SnapshotUnsupported;
    }
    try revision.word(pointer(op.properties.model));
    if (revision.work) |work| try work.charge(1);
    const properties = try op.getPropertiesAsAttr();
    try revision.word(if (properties) |attr| @intFromPtr(attr.impl) else 0);
    var attrs = op.getAttrs();
    while (attrs.next()) |attr| {
        try revision.word(1);
        try revision.word(@intFromPtr(attr.value.impl));
        try revision.text(attr.name);
    }
    try revision.word(0);
    try revision.word(op.operands.items.len);
    for (op.operands.items) |operand| try revision.typed(operand.value);
    try revision.word(op.operand_values.len);
    for (op.operand_values) |value| try revision.typed(value);
    try revision.word(op.result_types.len);
    for (op.result_types) |ty| {
        try revision.word(@intFromPtr(ty.impl));
        try revision.word(@backingInt(ty.type_id));
    }
    const literal = if (op.getInterface(facts.EffectOpInterface)) |vtable| vtable.literal else null;
    try revision.word(@intFromBool(literal != null));
    if (literal) |source| {
        for (0..op.operands.items.len) |index| {
            const attr = try facts.literalAttribute(op, index, source, revision.work);
            try revision.word(if (attr) |found| @intFromPtr(found.impl) else 0);
        }
    }
    try revision.word(op.results.items.len);
    for (op.results.items) |*result| try revision.typed(result);
    try revision.word(op.successors.items.len);
    for (op.successors.items) |successor| try revision.word(@intFromPtr(successor));
    try revision.word(op.regions.items.len);
    for (op.regions.items) |*region| {
        try revision.word(@intFromPtr(region));
        try revision.word(pointer(region.parent));
        try revision.word(region.blocks.size);
        var blocks = region.getBlocks();
        while (blocks.next()) |block| {
            try revision.word(@intFromPtr(block));
            try revision.word(pointer(block.parent));
            try revision.word(pointer(block.prev));
            try revision.word(pointer(block.next));
            try revision.word(block.arguments.items.len);
            for (block.arguments.items, 0..) |argument, index| {
                try revision.typed(argument);
                try revision.location(block.getArgumentLocation(index) orelse .unknown, 0);
            }
            var children = block.getOperations();
            while (children.next()) |child| try revision.word(@intFromPtr(child));
            try revision.word(0);
        }
        try revision.word(0);
    }
}

fn pointer(value: anytype) usize {
    return if (value) |ptr| @intFromPtr(ptr) else 0;
}

fn resolveCallee(op: *ir.Operation, work: ?*Work) !?*ir.Operation {
    if (work) |budget| try budget.charge(1);
    const call = op.interface(ir.interfaces.CallOpInterface) orelse return null;
    const name = call.call(.getCalleeSymbol, .{}) orelse return null;
    return ir.SymbolTable.lookupNearestSymbolFromBounded(op, name, work);
}
