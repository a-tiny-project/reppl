const std = @import("std");
const op = @import("op.zig");
const module = @import("module.zig");

const Allocator = std.mem.Allocator;
const Type = op.Type;
const Field = module.Field;

pub const Scalar = struct {
    size: u8,
    align_log2: u8,
};

pub const DataLayout = struct {
    name: []const u8,
    endian: std.builtin.Endian,
    i1: Scalar,
    i8: Scalar,
    i16: Scalar,
    i32: Scalar,
    i64: Scalar,
    f32: Scalar,
    f64: Scalar,
    ptr: Scalar,
    stack_align_log2: u8,

    pub fn scalar(dl: *const DataLayout, t: Type) Scalar {
        return switch (t) {
            .i1 => dl.i1,
            .i8 => dl.i8,
            .i16 => dl.i16,
            .i32 => dl.i32,
            .i64 => dl.i64,
            .f32 => dl.f32,
            .f64 => dl.f64,
            .ptr => dl.ptr,
            else => unreachable,
        };
    }

    pub fn size(dl: *const DataLayout, t: Type) u32 {
        if (t.isVector()) return t.bytes();
        return dl.scalar(t).size;
    }

    pub fn alignLog2(dl: *const DataLayout, t: Type) u8 {
        if (t.isVector()) {
            const b = t.bytes();
            return std.math.log2_int(u8, std.math.ceilPowerOfTwo(u8, b) catch 128);
        }
        return dl.scalar(t).align_log2;
    }
};

fn natural(bytes: u8) Scalar {
    return .{ .size = bytes, .align_log2 = std.math.log2_int(u8, bytes) };
}

pub const lp64: DataLayout = .{
    .name = "lp64",
    .endian = .little,
    .i1 = natural(1),
    .i8 = natural(1),
    .i16 = natural(2),
    .i32 = natural(4),
    .i64 = natural(8),
    .f32 = natural(4),
    .f64 = natural(8),
    .ptr = natural(8),
    .stack_align_log2 = 4,
};

pub const ilp32: DataLayout = .{
    .name = "ilp32",
    .endian = .little,
    .i1 = natural(1),
    .i8 = natural(1),
    .i16 = natural(2),
    .i32 = natural(4),
    .i64 = natural(8),
    .f32 = natural(4),
    .f64 = natural(8),
    .ptr = natural(4),
    .stack_align_log2 = 4,
};

pub const Shape = struct {
    size: u32,
    align_log2: u8,
    fields: []const Field,

    pub fn of(l: module.Layout) Shape {
        return .{ .size = l.size, .align_log2 = l.align_log2, .fields = l.fields };
    }

    pub fn alignment(s: Shape) u32 {
        return @as(u32, 1) << @intCast(s.align_log2);
    }
};

pub const Error = error{ OutOfMemory, LayoutTooLarge };

pub const Record = struct {
    dl: *const DataLayout,
    kind: Kind,
    fields: std.ArrayList(Field) = .empty,
    end: u32 = 0,
    align_log2: u8 = 0,

    pub const Kind = enum { @"struct", @"union" };

    pub fn init(dl: *const DataLayout, kind: Kind) Record {
        return .{ .dl = dl, .kind = kind };
    }

    pub fn deinit(r: *Record, gpa: Allocator) void {
        r.fields.deinit(gpa);
        r.* = undefined;
    }

    fn place(r: *Record, bytes: u32, align_log2: u8) Error!u32 {
        r.align_log2 = @max(r.align_log2, align_log2);
        if (r.kind == .@"union") {
            r.end = @max(r.end, bytes);
            return 0;
        }
        const at = std.mem.alignForward(u64, r.end, @as(u64, 1) << @intCast(align_log2));
        const end = at + bytes;
        if (end > std.math.maxInt(u32)) return error.LayoutTooLarge;
        r.end = @intCast(end);
        return @intCast(at);
    }

    pub fn scalar(r: *Record, gpa: Allocator, t: Type) Error!u32 {
        return r.scalarAligned(gpa, t, 0);
    }

    pub fn scalarAligned(r: *Record, gpa: Allocator, t: Type, align_log2: u8) Error!u32 {
        const s = r.dl.scalar(t);
        const at = try r.place(s.size, @max(s.align_log2, align_log2));
        try r.fields.append(gpa, .{ .offset = at, .ty = t });
        return at;
    }

    pub fn array(r: *Record, gpa: Allocator, t: Type, count: u32) Error!u32 {
        const s = r.dl.scalar(t);
        const bytes = std.math.mul(u32, s.size, count) catch return error.LayoutTooLarge;
        const at = try r.place(bytes, s.align_log2);
        try r.fields.ensureUnusedCapacity(gpa, count);
        for (0..count) |k| r.fields.appendAssumeCapacity(.{ .offset = at + @as(u32, @intCast(k)) * s.size, .ty = t });
        return at;
    }

    pub fn nested(r: *Record, gpa: Allocator, inner: Shape, count: u32) Error!u32 {
        const bytes = std.math.mul(u32, inner.size, count) catch return error.LayoutTooLarge;
        const at = try r.place(bytes, inner.align_log2);
        try r.fields.ensureUnusedCapacity(gpa, inner.fields.len * count);
        for (0..count) |k| {
            const base = at + @as(u32, @intCast(k)) * inner.size;
            for (inner.fields) |f| r.fields.appendAssumeCapacity(.{ .offset = base + f.offset, .ty = f.ty });
        }
        return at;
    }

    pub fn alignAtLeast(r: *Record, align_log2: u8) void {
        r.align_log2 = @max(r.align_log2, align_log2);
    }

    pub fn finish(r: *Record) Shape {
        const a = @as(u32, 1) << @intCast(r.align_log2);
        const size: u32 = @intCast(std.mem.alignForward(u64, r.end, a));
        return .{ .size = size, .align_log2 = r.align_log2, .fields = r.fields.items };
    }
};
