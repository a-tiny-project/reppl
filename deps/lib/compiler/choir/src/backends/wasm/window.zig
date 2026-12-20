const std = @import("std");
const low = @import("low");
const binary = @import("binary/root.zig");

const Allocator = std.mem.Allocator;

pub const Config = struct {
    module_name: []const u8 = "lean",
    shift: u6 = 12,
    import_table: bool = true,
    table64: bool = true,
};

pub const Globals = struct {
    base: u32,
    span: u32,
    present: u32,
    touch: u32,
    range: u32,
};

pub const global_names = [5][]const u8{
    "window.base",
    "window.span",
    "window.present",
    "window.touch",
    "window.range",
};

pub fn isAccessProved(
    m: *const low.Module,
    f: *const low.Function,
    known: []const ?low.Fact,
    addr: low.Value,
    access_size: u64,
) bool {
    const k = known[addr] orelse return false;
    if (k.kind != .mem) return false;
    return @as(u128, k.hi) + access_size <= low.fact.extent(m, f, k);
}

const Out = struct {
    gpa: Allocator,
    bytes: *std.ArrayList(u8),

    pub fn writeByte(self: *Out, byte: u8) Allocator.Error!void {
        try self.bytes.append(self.gpa, byte);
    }

    pub fn writeAll(self: *Out, given: []const u8) Allocator.Error!void {
        try self.bytes.appendSlice(self.gpa, given);
    }

    fn get(self: *Out, local: u32) Allocator.Error!void {
        try self.writeByte(0x20);
        try binary.writeUleb(self, local);
    }

    fn global(self: *Out, idx: u32) Allocator.Error!void {
        try self.writeByte(0x23);
        try binary.writeUleb(self, idx);
    }

    fn i64Const(self: *Out, value: u64) Allocator.Error!void {
        try self.writeByte(0x42);
        try binary.writeSleb(self, @bitCast(value));
    }

    fn mark(self: *Out, shift: u6, present: u32, within: u32, last: ?u32, is_wasm64: bool) Allocator.Error!void {
        try self.get(within);
        if (last) |width| {
            try self.get(width);
            try self.writeAll(&.{ 0x7c, 0x42, 0x01, 0x7d });
        }
        try self.i64Const(shift);
        try self.writeByte(0x88);
        try self.global(present);
        try self.writeByte(0x7c);
        if (!is_wasm64) try self.writeByte(0xa7);
        try self.writeAll(&.{ 0x2d, 0x00, 0x00 });
    }
};

pub const BranchHint = struct {
    offset: u32,
    likely: bool,
};

pub fn emitHelper(
    gpa: Allocator,
    bytes: *std.ArrayList(u8),
    shift: u6,
    globals: Globals,
    type_idx: u32,
    aligned: bool,
    is_wasm64: bool,
    table64: bool,
) Allocator.Error!void {
    return emitHelperWithHints(gpa, bytes, null, shift, globals, type_idx, aligned, is_wasm64, table64);
}

pub fn emitHelperWithHints(
    gpa: Allocator,
    bytes: *std.ArrayList(u8),
    hints: ?*std.ArrayList(BranchHint),
    shift: u6,
    globals: Globals,
    type_idx: u32,
    aligned: bool,
    is_wasm64: bool,
    table64: bool,
) Allocator.Error!void {
    var out: Out = .{ .gpa = gpa, .bytes = bytes };
    const within: u32 = if (aligned) 1 else 2;
    try out.get(0);
    try out.global(globals.base);
    try out.writeAll(&.{ 0x7d, 0x22 });
    try binary.writeUleb(&out, within);
    try out.global(globals.span);
    try out.writeByte(0x54);
    if (hints) |list| try list.append(gpa, .{ .offset = @intCast(bytes.items.len), .likely = false });
    try out.writeAll(&.{ 0x04, 0x40 });
    try out.mark(shift, globals.present, within, null, is_wasm64);
    if (!aligned) {
        try out.mark(shift, globals.present, within, 1, is_wasm64);
        try out.writeByte(0x71);
    }
    try out.writeByte(0x45);
    if (hints) |list| try list.append(gpa, .{ .offset = @intCast(bytes.items.len), .likely = false });
    try out.writeAll(&.{ 0x04, 0x40 });
    try out.get(0);
    if (!aligned) try out.get(1);
    try out.global(if (aligned) globals.touch else globals.range);
    if (!table64) try out.writeByte(0xa7);
    try out.writeByte(0x11);
    try binary.writeUleb(&out, type_idx);
    try out.writeAll(&.{ 0x00, 0x0b, 0x0b });
    try out.get(0);
}
