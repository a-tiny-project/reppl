const std = @import("std");
const binary = @import("binary/root.zig");
const emit = @import("emit.zig");
const window_mod = @import("window.zig");

const Allocator = std.mem.Allocator;

pub const ValueType = binary.ValueType;
pub const Signature = emit.FuncType;
pub const Locals = emit.LocalRun;
pub const BranchHint = emit.BranchHint;
pub const Function = emit.CompiledFunction;

pub const branch_hint_section = "metadata.code.branch_hint";

pub const Custom = struct {
    name: []const u8,
    bytes: []const u8,
};

pub const Module = struct {
    host: []const u8 = "env",
    signatures: []const Signature,
    functions: []const Function,
    window: bool = false,
    references: bool = false,
    custom: []const Custom = &.{},
};

pub const stack: u32 = 0;

pub const Constant = enum(u32) { base, span, present, touch, range };
pub const constants: u32 = @typeInfo(Constant).@"enum".field_names.len;

pub fn constant(which: Constant) u32 {
    return 1 + @backingInt(which);
}

pub fn windowGlobals() window_mod.Globals {
    return .{
        .base = constant(.base),
        .span = constant(.span),
        .present = constant(.present),
        .touch = constant(.touch),
        .range = constant(.range),
    };
}

pub fn referencesGlobal(windowed: bool) u32 {
    return 1 + (if (windowed) constants else 0);
}

const Bytes = struct {
    list: std.ArrayList(u8) = .empty,
    gpa: Allocator,

    pub fn writeByte(bytes: *Bytes, byte: u8) Allocator.Error!void {
        try bytes.list.append(bytes.gpa, byte);
    }

    pub fn writeAll(bytes: *Bytes, given: []const u8) Allocator.Error!void {
        try bytes.list.appendSlice(bytes.gpa, given);
    }

    fn section(bytes: *Bytes, into: *Bytes, id: binary.Section) Allocator.Error!void {
        try binary.writeSectionHeader(into, id, bytes.list.items.len);
        try into.writeAll(bytes.list.items);
        bytes.list.clearRetainingCapacity();
    }
};

const limits_wide = 0x04;
const mutable = 0x01;
const funcref = 0x70;
const function_form = 0x60;
const end = 0x0b;

pub fn write(gpa: Allocator, module: Module) Allocator.Error![]u8 {
    var out: Bytes = .{ .gpa = gpa };
    errdefer out.list.deinit(gpa);
    var part: Bytes = .{ .gpa = gpa };
    defer part.list.deinit(gpa);
    try binary.writeHeader(&out);

    try binary.writeUleb(&part, module.signatures.len);
    for (module.signatures) |signature| {
        try part.writeByte(function_form);
        try binary.writeUleb(&part, signature.params.len);
        for (signature.params) |param| try binary.writeValueType(&part, param);
        try binary.writeUleb(&part, signature.results.len);
        for (signature.results) |result| try binary.writeValueType(&part, result);
    }
    try part.section(&out, .type);

    try binary.writeUleb(&part, 3 + (if (module.window) constants else 0) + @as(u32, @intFromBool(module.references)));
    try binary.writeName(&part, module.host);
    try binary.writeName(&part, "stack");
    try part.writeAll(&.{ @backingInt(binary.ExternalKind.global), @backingInt(ValueType.i64), mutable });
    try binary.writeName(&part, module.host);
    try binary.writeName(&part, "memory");
    try part.writeAll(&.{ @backingInt(binary.ExternalKind.memory), limits_wide, 0 });
    try binary.writeName(&part, module.host);
    try binary.writeName(&part, "table");
    try part.writeAll(&.{ @backingInt(binary.ExternalKind.table), funcref, limits_wide, 0 });
    if (module.window) inline for (@typeInfo(Constant).@"enum".field_names) |name| {
        try binary.writeName(&part, module.host);
        try binary.writeName(&part, "window." ++ name);
        try part.writeAll(&.{ @backingInt(binary.ExternalKind.global), @backingInt(ValueType.i64), 0 });
    };
    if (module.references) {
        try binary.writeName(&part, module.host);
        try binary.writeName(&part, "references");
        try part.writeAll(&.{ @backingInt(binary.ExternalKind.global), @backingInt(ValueType.i64), 0 });
    }
    try part.section(&out, .import);

    try binary.writeUleb(&part, module.functions.len);
    for (module.functions) |function| try binary.writeUleb(&part, function.signature);
    try part.section(&out, .function);

    try binary.writeUleb(&part, module.functions.len);
    for (0..module.functions.len) |index| {
        var name: [16]u8 = undefined;
        try binary.writeName(&part, std.fmt.bufPrint(&name, "{d}", .{index}) catch unreachable);
        try part.writeByte(@backingInt(binary.ExternalKind.function));
        try binary.writeUleb(&part, index);
    }
    try part.section(&out, .export_);

    var hints: Bytes = .{ .gpa = gpa };
    defer hints.list.deinit(gpa);
    var hinted_funcs: u32 = 0;
    var code_bodies: Bytes = .{ .gpa = gpa };
    defer code_bodies.list.deinit(gpa);
    var body: Bytes = .{ .gpa = gpa };
    defer body.list.deinit(gpa);
    try binary.writeUleb(&code_bodies, module.functions.len);
    for (module.functions, 0..) |function, func_index| {
        body.list.clearRetainingCapacity();
        try binary.writeUleb(&body, function.locals.len);
        for (function.locals) |group| {
            try binary.writeUleb(&body, group.count);
            try binary.writeValueType(&body, group.ty);
        }
        const body_start: u32 = @intCast(body.list.items.len);
        if (function.branch_hints.len != 0) {
            hinted_funcs += 1;
            try binary.writeUleb(&hints, func_index);
            try binary.writeUleb(&hints, function.branch_hints.len);
            for (function.branch_hints) |hint| {
                try binary.writeUleb(&hints, body_start + hint.offset);
                try hints.writeAll(&.{ 0x01, @intFromBool(hint.likely) });
            }
        }
        try body.writeAll(function.body);
        try body.writeByte(end);
        try binary.writeUleb(&code_bodies, body.list.items.len);
        try code_bodies.writeAll(body.list.items);
    }
    if (hinted_funcs != 0) {
        try binary.writeName(&part, branch_hint_section);
        try binary.writeUleb(&part, hinted_funcs);
        try part.writeAll(hints.list.items);
        try part.section(&out, .custom);
    }
    try binary.writeSectionHeader(&out, .code, code_bodies.list.items.len);
    try out.writeAll(code_bodies.list.items);

    for (module.custom) |custom| {
        try binary.writeName(&part, custom.name);
        try part.writeAll(custom.bytes);
        try part.section(&out, .custom);
    }

    return out.list.toOwnedSlice(gpa);
}

const expected_host_module = [_]u8{
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    0x01, 0x0e, 0x02, 0x60, 0x02, 0x7e, 0x7e, 0x01,
    0x7e, 0x60, 0x03, 0x7e, 0x7e, 0x7e, 0x01, 0x7e,
    0x02, 0x2d, 0x03, 0x04, 0x6c, 0x65, 0x61, 0x6e,
    0x05, 0x73, 0x74, 0x61, 0x63, 0x6b, 0x03, 0x7e,
    0x01, 0x04, 0x6c, 0x65, 0x61, 0x6e, 0x06, 0x6d,
    0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x04, 0x00,
    0x04, 0x6c, 0x65, 0x61, 0x6e, 0x05, 0x74, 0x61,
    0x62, 0x6c, 0x65, 0x01, 0x70, 0x04, 0x00, 0x03,
    0x03, 0x02, 0x00, 0x01, 0x07, 0x09, 0x02, 0x01,
    0x30, 0x00, 0x00, 0x01, 0x31, 0x00, 0x01, 0x0a,
    0x1b, 0x02, 0x0d, 0x00, 0x20, 0x01, 0x20, 0x00,
    0x29, 0x03, 0x00, 0x23, 0x00, 0x10, 0x01, 0x0b,
    0x0b, 0x01, 0x01, 0x7e, 0x20, 0x01, 0x20, 0x02,
    0x7c, 0x22, 0x03, 0x0b,
};
