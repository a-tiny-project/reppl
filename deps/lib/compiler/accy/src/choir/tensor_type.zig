const std = @import("std");
const gpu_abi = @import("gpu_abi");
const ir = @import("choir").ir;
const semantics = @import("semantics.zig");

pub const tensor_type_name: []const u8 = "accy.tensor";

pub const DecodeError = error{
    ExpectedAccyTensorType,
    MalformedAccyTensorType,
    UnknownAccyDType,
};

pub fn accyTensorType(
    ctx: *ir.Context,
    dt: gpu_abi.DType,
    dims: []const i64,
) !ir.Type {
    _ = try semantics.storageBytes(.{ .dtype = dt, .dims = dims });
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    const allocator = ir.context.transientAllocator(ctx);
    defer buf.deinit(allocator);
    try buf.appendSlice(allocator, dt.name());
    try buf.append(allocator, ',');
    var num_buf: [24]u8 = undefined;
    for (dims, 0..) |d, i| {
        if (i > 0) try buf.append(allocator, 'x');
        const num_str = try std.fmt.bufPrint(num_buf[0..], "{d}", .{d});
        try buf.appendSlice(allocator, num_str);
    }
    return ctx.getDialectTypeFromNameWithKey(tensor_type_name, buf.items);
}

const TensorHeader = struct { dtype: gpu_abi.DType, dims: []const u8 };

fn tensorHeader(typ: ir.Type) !TensorHeader {
    const type_name = typ.getDialectTypeName() orelse
        return DecodeError.ExpectedAccyTensorType;
    if (!std.mem.eql(u8, type_name, tensor_type_name)) {
        return DecodeError.ExpectedAccyTensorType;
    }
    const key = typ.getDialectParamKey() orelse return DecodeError.MalformedAccyTensorType;
    const comma = std.mem.indexOfScalar(u8, key, ',') orelse
        return DecodeError.MalformedAccyTensorType;
    const dtype_name = key[0..comma];
    const dtype = gpu_abi.DType.fromName(dtype_name) orelse
        return DecodeError.UnknownAccyDType;
    return .{ .dtype = dtype, .dims = key[comma + 1 ..] };
}

pub fn tensorDType(typ: ir.Type) !gpu_abi.DType {
    return (try tensorHeader(typ)).dtype;
}

pub const TensorTypeView = struct {
    dtype: gpu_abi.DType,
    dimensions: []const u8,

    pub fn rank(self: TensorTypeView) usize {
        if (self.dimensions.len == 0) return 0;
        return 1 + std.mem.count(u8, self.dimensions, "x");
    }

    pub fn scalar(self: TensorTypeView) bool {
        return self.dimensions.len == 0;
    }

    pub fn leading(self: TensorTypeView) ?semantics.Leading(TensorTypeView) {
        if (self.scalar()) return null;
        var axes = std.mem.splitScalar(u8, self.dimensions, 'x');
        const extent = dimension(axes.next().?) catch return null;
        return .{ .extent = extent, .row = .{ .dtype = self.dtype, .dimensions = axes.rest() } };
    }

    pub fn take(self: *TensorTypeView) ?i64 {
        const head = self.leading() orelse return null;
        self.* = head.row;
        return head.extent;
    }

    pub fn eql(a: TensorTypeView, b: TensorTypeView) bool {
        return a.dtype == b.dtype and a.sameShape(b);
    }

    pub fn prefixOf(a: TensorTypeView, b: TensorTypeView) bool {
        if (a.scalar()) return true;
        return a.matches(b, true);
    }

    pub fn sameShape(a: TensorTypeView, b: TensorTypeView) bool {
        return a.matches(b, false);
    }

    fn matches(a: TensorTypeView, b: TensorTypeView, comptime prefix: bool) bool {
        if (std.mem.eql(u8, a.dimensions, b.dimensions)) return true;
        if (a.scalar() or b.scalar()) return false;
        var left = std.mem.splitScalar(u8, a.dimensions, 'x');
        var right = std.mem.splitScalar(u8, b.dimensions, 'x');
        while (left.next()) |part| {
            const x = dimension(part) catch return false;
            const y = dimension(right.next() orelse return false) catch return false;
            if (x != y) return false;
        }
        return prefix or right.next() == null;
    }

    pub fn elementCount(self: TensorTypeView) !u64 {
        if (self.scalar()) return 1;
        var cells: semantics.ElementCount = .{};
        var iter = std.mem.splitScalar(u8, self.dimensions, 'x');
        while (iter.next()) |part| try cells.include(try dimension(part));
        const count = try cells.finish();
        _ = try semantics.bytesForElements(self.dtype, count);
        return count;
    }

    pub fn decode(self: TensorTypeView, allocator: std.mem.Allocator) !semantics.Type {
        const dims = try allocator.alloc(i64, self.rank());
        errdefer allocator.free(dims);
        return self.decodeInto(dims);
    }

    pub fn decodeBounded(self: TensorTypeView, buffer: []i64) !?semantics.Type {
        const len = self.rank();
        if (len > buffer.len) {
            _ = try self.elementCount();
            return null;
        }
        return try self.decodeInto(buffer[0..len]);
    }

    fn decodeInto(self: TensorTypeView, dims: []i64) !semantics.Type {
        if (dims.len != 0) {
            var iter = std.mem.splitScalar(u8, self.dimensions, 'x');
            for (dims) |*dim| dim.* = try dimension(iter.next().?);
        }
        const result: semantics.Type = .{ .dtype = self.dtype, .dims = dims };
        _ = try semantics.storageBytes(result);
        return result;
    }

    fn dimension(part: []const u8) !i64 {
        if (part.len == 0) return DecodeError.MalformedAccyTensorType;
        if (part.len == 1 and std.ascii.isDigit(part[0])) return part[0] - '0';
        const dim = std.fmt.parseInt(i64, part, 10) catch
            return DecodeError.MalformedAccyTensorType;
        if (dim < 0) return DecodeError.MalformedAccyTensorType;
        return dim;
    }
};

pub fn tensorTypeView(typ: ir.Type) !TensorTypeView {
    const header = try tensorHeader(typ);
    return .{ .dtype = header.dtype, .dimensions = header.dims };
}

pub fn decodeTensorType(arena: std.mem.Allocator, typ: ir.Type) !semantics.Type {
    return (try tensorTypeView(typ)).decode(arena);
}

pub const ShapeIndex = struct {
    dtype: gpu_abi.DType,
    dimensions: []const u8,
    count: usize,
    stride: usize,
    offsets: [128]usize = undefined,

    pub fn init(view: TensorTypeView) ShapeIndex {
        const count = view.rank();
        var index: ShapeIndex = .{
            .dtype = view.dtype,
            .dimensions = view.dimensions,
            .count = count,
            .stride = 1,
        };
        index.stride = 1 + (count -| 1) / index.offsets.len;
        var cursor: usize = 0;
        var offset: usize = 0;
        var block: usize = 0;
        while (cursor < count) {
            index.offsets[block] = offset;
            block += 1;
            if (count - cursor <= index.stride) break;
            for (0..index.stride) |_| {
                offset = std.mem.indexOfScalarPos(u8, view.dimensions, offset, 'x').? + 1;
            }
            cursor += index.stride;
        }
        return index;
    }

    pub fn rank(self: *const ShapeIndex) usize {
        return self.count;
    }

    pub fn extent(self: *const ShapeIndex, position: usize) i64 {
        std.debug.assert(position < self.count);
        const block = if (self.stride == 1) position else position / self.stride;
        var offset = self.offsets[block];
        for (block * self.stride..position) |_| {
            offset = std.mem.indexOfScalarPos(u8, self.dimensions, offset, 'x').? + 1;
        }
        const end = std.mem.indexOfScalarPos(u8, self.dimensions, offset, 'x') orelse self.dimensions.len;
        return TensorTypeView.dimension(self.dimensions[offset..end]) catch unreachable;
    }
};
