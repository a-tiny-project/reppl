const std = @import("std");
const builder = @import("../builder.zig");
const Value = @import("../function.zig").Value;

const Layout = struct {
    bytes: u32 = 0,
    align_log2: u8 = 2,

    fn append(self: *Layout, b: *const builder.Builder, arg: Value) builder.Error!u32 {
        const ty = b.typeOf(arg) orelse return error.UnresolvedType;
        const size: u32 = switch (ty) {
            .ptr => b.module.address_bytes,
            .i1, .i8, .i16, .i32, .i64, .f32, .f64 => @max(4, ty.bytes()),
            else => return error.UnresolvedType,
        };
        const start = std.mem.alignForward(u32, self.bytes, size);
        self.bytes = start + size;
        self.align_log2 = @max(self.align_log2, std.math.log2_int(u32, size));
        return start;
    }
};

pub fn packVarArgs(b: *builder.Builder, args: []const Value) builder.Error!Value {
    if (args.len == 0) return b.convert(.int_to_ptr, .ptr, try b.iconst(.i64, 0));
    var layout: Layout = .{};
    for (args) |arg| _ = try layout.append(b, arg);
    const base = try b.slotAddr(try b.slot(layout.bytes, layout.align_log2));
    var cursor: Layout = .{};
    for (args) |arg| {
        const offset = try cursor.append(b, arg);
        const addr = if (offset == 0) base else try b.ptrAdd(base, try b.iconst(.i64, offset));
        try b.store(arg, addr, .{ .align_log2 = 2 });
    }
    return base;
}
