const std = @import("std");
const ir = @import("core");
const effects = ir.interfaces.effects;
const Effect = @import("../root.zig").source.partition.Effect;

pub fn effectOf(declared: effects.Facts) Effect {
    if (!declared.complete) return .unknown;
    var result: Effect = .none;
    for (declared.records) |record| switch (record) {
        .event => |event| {
            if (event.ordered) return .unknown;
            result = joinEffect(result, switch (event.kind) {
                .read => .read,
                .write => .write,
                else => return .unknown,
            });
        },
        .result => |fact| if (fact.fresh_identity or fact.ownership != .none) return .unknown,
        .region => |fact| if (fact.execution != .latent) return .unknown,
        .requirement => return .unknown,
        .binding, .premise => {},
    };
    return result;
}

pub fn publishesEffect(op: *ir.Operation) bool {
    return !op.hasInterface(ir.interfaces.FunctionOpInterface) and
        !op.hasInterface(ir.interfaces.YieldOpInterface);
}

pub fn joinEffect(a: Effect, b: Effect) Effect {
    if (a == .unknown or b == .unknown) return .unknown;
    if (a == .none or a == b) return b;
    if (b == .none) return a;
    return .read_write;
}

pub fn owned(comptime T: type, allocator: std.mem.Allocator, value: T) !T {
    return switch (@typeInfo(T)) {
        .pointer => |pointer| if (pointer.size == .slice and pointer.child == u8)
            try allocator.dupe(u8, value)
        else
            @compileError("unsupported fact pointer"),
        .optional => |optional| if (value) |item| try owned(
            optional.child,
            allocator,
            item,
        ) else null,
        .@"struct" => |structure| result: {
            var result = value;
            inline for (structure.field_names) |field| @field(result, field) = try owned(
                @FieldType(T, field),
                allocator,
                @field(value, field),
            );
            break :result result;
        },
        .@"union" => |variant| result: {
            inline for (variant.field_names) |field| if (std.meta.activeTag(value) ==
                @field(std.meta.Tag(T), field))
            {
                break :result @unionInit(
                    T,
                    field,
                    try owned(@FieldType(T, field), allocator, @field(value, field)),
                );
            };
            unreachable;
        },
        else => value,
    };
}

pub fn textBytes(comptime T: type, value: T) !usize {
    var total: usize = 0;
    switch (@typeInfo(T)) {
        .pointer => |pointer| if (pointer.size == .slice and pointer.child == u8) {
            return value.len;
        },
        .optional => |optional| if (value) |item| {
            return textBytes(optional.child, item);
        },
        .@"struct" => |structure| inline for (structure.field_names) |field| {
            total = try std.math.add(
                usize,
                total,
                try textBytes(@FieldType(T, field), @field(value, field)),
            );
        },
        .@"union" => |variant| inline for (variant.field_names) |field| {
            if (std.meta.activeTag(value) == @field(std.meta.Tag(T), field)) {
                return textBytes(@FieldType(T, field), @field(value, field));
            }
        },
        else => {},
    }
    return total;
}

pub fn equal(comptime T: type, a: T, b: T) bool {
    return switch (@typeInfo(T)) {
        .pointer => |pointer| if (pointer.size == .slice and
            pointer.child == u8) std.mem.eql(u8, a, b) else a == b,
        .optional => |optional| if (a) |left| if (b) |right| equal(
            optional.child,
            left,
            right,
        ) else false else b == null,
        .@"struct" => |structure| result: {
            inline for (structure.field_names) |field| if (!equal(
                @FieldType(T, field),
                @field(a, field),
                @field(b, field),
            )) break :result false;
            break :result true;
        },
        .@"union" => |variant| result: {
            if (std.meta.activeTag(a) != std.meta.activeTag(b)) break :result false;
            inline for (variant.field_names) |field| if (std.meta.activeTag(a) ==
                @field(std.meta.Tag(T), field))
                break :result equal(@FieldType(T, field), @field(a, field), @field(b, field));
            unreachable;
        },
        .void => true,
        else => a == b,
    };
}

pub fn current(op: *ir.Operation, recorded: effects.Facts, work: *ir.revision.Work) !bool {
    const vtable = op.getInterface(effects.EffectOpInterface) orelse return !recorded.complete and
        recorded.records.len == 0;
    const limit = vtable.capacity.count(
        op.getNumOperands(),
        op.getNumResults(),
        op.getNumRegions(),
    ) orelse return false;
    const Replay = struct {
        recorded: []const effects.Fact,
        seen: usize = 0,
        same: bool = true,
        work: *ir.revision.Work,
        exhausted: bool = false,
        fn visit(raw: *anyopaque, fact: effects.Fact) void {
            const self: *@This() = @ptrCast(@alignCast(raw));
            if (self.exhausted) return;
            const payload = textBytes(effects.Fact, fact) catch std.math.maxInt(usize);
            self.work.charge(payload) catch {
                self.exhausted = true;
                return;
            };
            if (self.seen >= self.recorded.len or !equal(
                effects.Fact,
                self.recorded[self.seen],
                fact,
            )) self.same = false;
            self.seen += 1;
        }
    };
    var replay = Replay{ .recorded = recorded.records, .work = work };
    var collector = effects.Collector{
        .storage = &.{},
        .observer = .{ .context = &replay, .limit = limit, .visit = Replay.visit },
        .work = work,
    };
    vtable.collect(op, &collector);
    if (collector.work_exhausted or replay.exhausted) return error.PartitionWorkExhausted;
    return !collector.exhausted and replay.same and replay.seen == recorded.records.len and
        collector.complete == recorded.complete;
}

pub fn recordsBytes(records: []const effects.Fact) !usize {
    var bytes: usize = 0;
    for (records) |record| {
        bytes = try std.math.add(usize, bytes, try textBytes(effects.Fact, record));
    }
    return bytes;
}

pub fn collectBounded(
    op: *ir.Operation,
    storage: []effects.Fact,
    work: *ir.revision.Work,
) !effects.Facts {
    const vtable = op.getInterface(effects.EffectOpInterface) orelse return .{};
    try work.charge(try std.math.mul(usize, storage.len + 1, 8));
    var collector = effects.Collector{ .storage = storage, .work = work };
    vtable.collect(op, &collector);
    if (collector.work_exhausted) return error.PartitionWorkExhausted;
    if (collector.exhausted) return error.FactsExhausted;
    const result = collector.view();
    const payload = try recordsBytes(result.records);
    try work.charge(
        try std.math.mul(usize, result.records.len + 1, payload + result.records.len + 1),
    );
    try effects.validate(op, result);
    return result;
}
