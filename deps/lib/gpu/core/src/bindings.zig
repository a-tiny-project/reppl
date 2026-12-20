const std = @import("std");
const contract = @import("contract.zig");

pub const Error = error{
    MissingBindings,
    MalformedBindings,
    BindingsCapacityExceeded,
};

pub const LaunchError = error{
    LaunchBindingMismatch,
    LentBindingAliased,
};

pub const version = 2;
pub const max_entries = 16;
pub const max_bindings = 64;
pub const max_push_bytes = 128;
pub const max_members = max_push_bytes / 4;
pub const max_grid = 65535;
pub const max_name_bytes = 63;
pub const max_line_bytes = 96;
pub const max_lines = 2 + std.enums.values(Control).len +
    max_entries * (6 + 2 * max_members + 2 * max_bindings);
pub const max_text_bytes = max_lines * max_line_bytes;

comptime {
    std.debug.assert(std.fmt.count("binding {d} parameters {d}\n", .{
        max_bindings - 1,
        std.math.maxInt(u64),
    }) <= max_line_bytes);
    std.debug.assert(std.fmt.count("entry fragment \n", .{}) + max_name_bytes <= max_line_bytes);
    var float_bytes = std.fmt.count("float bounded\n", .{});
    for (std.enums.values(Control)) |control| float_bytes += 1 + @tagName(control).len;
    std.debug.assert(float_bytes <= max_line_bytes);
    std.debug.assert(std.fmt.count("range {d} {d} {d}\n", .{
        max_push_bytes - 4,
        std.math.minInt(i32),
        @as(u64, std.math.maxInt(u32)) + 1,
    }) <= max_line_bytes);
}

pub const Stage = enum { vertex, fragment, kernel };

pub const Control = enum {
    denorm_preserve_f32,
    signed_zero_inf_nan_preserve_f32,
    rounding_mode_rte_f32,
};

pub const Scalar = enum { f32, i32, u32 };

pub const Member = struct {
    offset: u32,
    scalar: Scalar,
    width: u32,

    fn alignment(self: Member) u32 {
        return switch (self.width) {
            1 => 4,
            2 => 8,
            else => 16,
        };
    }

    pub fn end(self: Member) u32 {
        return self.offset + 4 * self.width;
    }
};

pub const Class = enum {
    lent,
    shared,
    parameters,
};

pub const Binding = struct {
    number: u32,
    class: Class,
    bytes: u64,
};

pub const Mark = enum { exact, bounded };

pub const Float = struct {
    mark: Mark,
    controls: std.EnumSet(Control),
};

pub const Range = struct {
    offset: u32,
    low: i64,
    high: i64,

    pub fn contains(self: Range, value: i64) bool {
        return self.low <= value and value < self.high;
    }
};

pub const Answer = enum {
    exact,
    any,
};

pub const Output = struct {
    number: u32,
    answer: Answer,
};

pub const Descriptors = struct {
    storage: u32,
    sampled: u32,
    resources: u32,
};

pub const Entry = struct {
    name: []const u8,
    stage: Stage,
    workgroup: ?[3]u32,
    grid: ?[3]u32,
    float: ?Float,
    push: u32,
    member_count: u32,
    held_members: [max_members]Member,
    range_count: u32,
    held_ranges: [max_members]Range,
    binding_count: u32,
    held_bindings: [max_bindings]Binding,
    output_count: u32,
    held_outputs: [max_bindings]Output,
    descriptors: Descriptors,

    pub fn members(self: *const Entry) []const Member {
        return self.held_members[0..self.member_count];
    }

    pub fn ranges(self: *const Entry) []const Range {
        return self.held_ranges[0..self.range_count];
    }

    pub fn bindings(self: *const Entry) []const Binding {
        return self.held_bindings[0..self.binding_count];
    }

    pub fn outputs(self: *const Entry) []const Output {
        return self.held_outputs[0..self.output_count];
    }

    pub fn admitLaunch(
        self: *const Entry,
        buffers: []const contract.BufferBinding,
    ) LaunchError!void {
        if (buffers.len != self.binding_count) return error.LaunchBindingMismatch;
        for (self.bindings(), buffers, 0..) |declared, lent, index| {
            if (declared.class != .lent) continue;
            for (buffers, 0..) |other, other_index| {
                if (other_index == index) continue;
                if (other.handle.backend != lent.handle.backend) continue;
                if (other.handle.id == lent.handle.id) return error.LentBindingAliased;
            }
        }
    }
};

pub const Report = struct {
    version: u32,
    target: []const u8,
    requires: std.EnumSet(Control),
    entry_count: u32,
    held_entries: [max_entries]Entry,

    pub fn entries(self: *const Report) []const Entry {
        return self.held_entries[0..self.entry_count];
    }

    pub fn find(self: *const Report, name: []const u8) ?*const Entry {
        for (self.entries()) |*listed| {
            if (std.mem.eql(u8, listed.name, name)) return listed;
        }
        return null;
    }
};

pub fn readBindings(
    io: std.Io,
    dir: std.Io.Dir,
    name: []const u8,
    text: []u8,
    report: *Report,
) !void {
    std.debug.assert(name.len != 0);
    std.debug.assert(text.len > max_text_bytes);
    var name_buffer: [max_name_bytes + ".bindings".len + 1]u8 = undefined;
    const path = try std.fmt.bufPrint(&name_buffer, "{s}.bindings", .{name});
    const read = dir.readFile(io, path, text) catch |err| switch (err) {
        error.FileNotFound => return error.MissingBindings,
        else => |other| return other,
    };
    if (read.len == text.len) return error.BindingsCapacityExceeded;
    return parseBindings(read, report);
}

pub fn parseBindings(text: []const u8, report: *Report) Error!void {
    if (text.len > max_text_bytes) return error.BindingsCapacityExceeded;
    var lines: Lines = .{ .text = text };
    report.* = .{
        .version = version,
        .target = "",
        .requires = .init(.{}),
        .entry_count = 0,
        .held_entries = undefined,
    };

    var header = try lines.expect("bindings");
    if (try header.number(u32) != version) return error.MalformedBindings;
    try header.finish();
    var target = try lines.expect("target");
    report.target = try target.name();
    try target.finish();

    while (lines.peekKind()) |kind| {
        if (!std.mem.eql(u8, kind, "requires")) break;
        var line = try lines.expect("requires");
        const control = try line.value(Control);
        if (report.requires.contains(control)) return error.MalformedBindings;
        report.requires.insert(control);
        try line.finish();
    }

    while (!lines.done()) {
        if (report.entry_count == max_entries) return error.BindingsCapacityExceeded;
        const entry = &report.held_entries[report.entry_count];
        try parseEntry(&lines, entry, report.requires);
        if (report.find(entry.name) != null) return error.MalformedBindings;
        report.entry_count += 1;
    }
    if (report.entry_count == 0) return error.MalformedBindings;
}

fn parseEntry(lines: *Lines, entry: *Entry, requires: std.EnumSet(Control)) Error!void {
    var opened = try lines.expect("entry");
    const stage = try opened.value(Stage);
    entry.* = .{
        .name = try opened.name(),
        .stage = stage,
        .workgroup = null,
        .grid = null,
        .float = null,
        .push = 0,
        .member_count = 0,
        .held_members = undefined,
        .range_count = 0,
        .held_ranges = undefined,
        .binding_count = 0,
        .held_bindings = undefined,
        .output_count = 0,
        .held_outputs = undefined,
        .descriptors = undefined,
    };
    try opened.finish();

    if (stage == .kernel) {
        var shape = try lines.expect("workgroup");
        entry.workgroup = try shape.extents(std.math.maxInt(u32));
        try shape.finish();
        var bound = try lines.expect("grid");
        entry.grid = try bound.extents(max_grid);
        try bound.finish();
        entry.float = try parseFloat(lines, requires);
    }

    var push = try lines.expect("push");
    entry.push = try push.number(u32);
    if (entry.push % 4 != 0 or entry.push > max_push_bytes) return error.MalformedBindings;
    try push.finish();

    try parseMembers(lines, entry);
    try parseRanges(lines, entry);
    try parseStorage(lines, entry);
    try parseOutputs(lines, entry);

    var counted = try lines.expect("descriptors");
    entry.descriptors = .{
        .storage = try counted.number(u32),
        .sampled = try counted.number(u32),
        .resources = try counted.number(u32),
    };
    try counted.finish();
    if (entry.descriptors.storage != entry.binding_count) return error.MalformedBindings;
    if (entry.descriptors.sampled != 0) return error.MalformedBindings;
    if (entry.descriptors.resources != entry.descriptors.storage) return error.MalformedBindings;
}

fn parseFloat(lines: *Lines, requires: std.EnumSet(Control)) Error!Float {
    var line = try lines.expect("float");
    var float: Float = .{ .mark = try line.value(Mark), .controls = .init(.{}) };
    var next: usize = 0;
    while (!line.ended()) {
        const control = try line.value(Control);
        if (@backingInt(control) < next) return error.MalformedBindings;
        if (!requires.contains(control)) return error.MalformedBindings;
        next = @backingInt(control) + 1;
        float.controls.insert(control);
    }
    try line.finish();
    return float;
}

fn parseMembers(lines: *Lines, entry: *Entry) Error!void {
    var cursor: u32 = 0;
    while (lines.peekIs("member")) {
        if (entry.member_count == max_members) return error.BindingsCapacityExceeded;
        var line = try lines.expect("member");
        const member: Member = .{
            .offset = try line.number(u32),
            .scalar = try line.value(Scalar),
            .width = try line.number(u32),
        };
        try line.finish();
        if (member.width < 1 or member.width > 4) return error.MalformedBindings;
        if (member.offset % member.alignment() != 0 or member.offset < cursor) {
            return error.MalformedBindings;
        }
        if (member.end() > entry.push) return error.MalformedBindings;
        cursor = member.end();
        entry.held_members[entry.member_count] = member;
        entry.member_count += 1;
    }
}

fn parseRanges(lines: *Lines, entry: *Entry) Error!void {
    var ranged: usize = 0;
    while (lines.peekIs("range")) {
        if (entry.stage != .kernel) return error.MalformedBindings;
        var line = try lines.expect("range");
        const offset = try line.number(u32);
        const members = entry.members();
        while (ranged < members.len and members[ranged].offset < offset) ranged += 1;
        if (ranged == members.len) return error.MalformedBindings;
        const member = members[ranged];
        if (member.offset != offset or member.width != 1) return error.MalformedBindings;
        const lowest: i64, const highest: i64 = switch (member.scalar) {
            .f32 => return error.MalformedBindings,
            .i32 => .{ std.math.minInt(i32), @as(i64, std.math.maxInt(i32)) + 1 },
            .u32 => .{ 0, @as(i64, std.math.maxInt(u32)) + 1 },
        };
        const range: Range = .{
            .offset = offset,
            .low = try line.signed(member.scalar == .i32),
            .high = try line.signed(member.scalar == .i32),
        };
        try line.finish();
        if (range.low < lowest or range.low >= range.high or range.high > highest) {
            return error.MalformedBindings;
        }
        ranged += 1;
        entry.held_ranges[entry.range_count] = range;
        entry.range_count += 1;
    }
}

fn parseStorage(lines: *Lines, entry: *Entry) Error!void {
    while (lines.peekIs("binding")) {
        if (entry.binding_count == max_bindings) return error.BindingsCapacityExceeded;
        var line = try lines.expect("binding");
        const binding: Binding = .{
            .number = try line.number(u32),
            .class = try line.value(Class),
            .bytes = try line.number(u64),
        };
        try line.finish();
        if (binding.number != entry.binding_count) return error.MalformedBindings;
        if (binding.bytes == 0) return error.MalformedBindings;
        if (entry.binding_count != 0) {
            const last = entry.held_bindings[entry.binding_count - 1];
            if (last.class == .parameters) return error.MalformedBindings;
        }
        entry.held_bindings[entry.binding_count] = binding;
        entry.binding_count += 1;
    }
}

fn parseOutputs(lines: *Lines, entry: *Entry) Error!void {
    const float = entry.float orelse return;
    if (float.mark != .bounded) return;
    for (entry.bindings()) |binding| {
        if (binding.class != .lent) continue;
        var line = try lines.expect("output");
        const output: Output = .{
            .number = try line.number(u32),
            .answer = try line.value(Answer),
        };
        try line.finish();
        if (output.number != binding.number) return error.MalformedBindings;
        entry.held_outputs[entry.output_count] = output;
        entry.output_count += 1;
    }
}

const Lines = struct {
    text: []const u8,
    at: usize = 0,

    fn done(self: *const Lines) bool {
        return self.at == self.text.len;
    }

    fn peekKind(self: *const Lines) ?[]const u8 {
        if (self.done()) return null;
        const rest = self.text[self.at..];
        const end = std.mem.indexOfAny(u8, rest, " \n") orelse rest.len;
        return rest[0..end];
    }

    fn peekIs(self: *const Lines, kind: []const u8) bool {
        const next = self.peekKind() orelse return false;
        return std.mem.eql(u8, next, kind);
    }

    fn expect(self: *Lines, kind: []const u8) Error!Line {
        const rest = self.text[self.at..];
        const end = std.mem.indexOfScalar(u8, rest, '\n') orelse return error.MalformedBindings;
        if (end > max_line_bytes) return error.MalformedBindings;
        self.at += end + 1;
        var line: Line = .{ .text = rest[0..end] };
        if (!std.mem.eql(u8, try line.field(), kind)) return error.MalformedBindings;
        return line;
    }
};

const Line = struct {
    text: []const u8,
    at: usize = 0,

    fn field(self: *Line) Error![]const u8 {
        if (self.at > self.text.len) return error.MalformedBindings;
        const rest = self.text[self.at..];
        const end = std.mem.indexOfScalar(u8, rest, ' ') orelse rest.len;
        if (end == 0) return error.MalformedBindings;
        self.at += end + 1;
        return rest[0..end];
    }

    fn finish(self: *const Line) Error!void {
        if (self.at != self.text.len + 1) return error.MalformedBindings;
    }

    fn ended(self: *const Line) bool {
        return self.at > self.text.len;
    }

    fn extents(self: *Line, most: u32) Error![3]u32 {
        var read: [3]u32 = undefined;
        for (&read) |*extent| {
            extent.* = try self.number(u32);
            if (extent.* == 0 or extent.* > most) return error.MalformedBindings;
        }
        return read;
    }

    fn signed(self: *Line, negative: bool) Error!i64 {
        if (!negative or self.at >= self.text.len or self.text[self.at] != '-') {
            return try self.number(u33);
        }
        self.at += 1;
        const magnitude = try self.number(u32);
        if (magnitude == 0) return error.MalformedBindings;
        return -@as(i64, magnitude);
    }

    fn number(self: *Line, comptime T: type) Error!T {
        const digits = try self.field();
        for (digits) |byte| {
            if (!std.ascii.isDigit(byte)) return error.MalformedBindings;
        }
        if (digits.len > 1 and digits[0] == '0') return error.MalformedBindings;
        return std.fmt.parseInt(T, digits, 10) catch error.MalformedBindings;
    }

    fn value(self: *Line, comptime E: type) Error!E {
        return std.meta.stringToEnum(E, try self.field()) orelse error.MalformedBindings;
    }

    fn name(self: *Line) Error![]const u8 {
        const spelled = try self.field();
        if (spelled.len > max_name_bytes) return error.MalformedBindings;
        for (spelled) |byte| {
            if (!std.ascii.isAlphanumeric(byte) and byte != '_' and byte != '-') {
                return error.MalformedBindings;
            }
        }
        return spelled;
    }
};

const scene_text =
    \\bindings 2
    \\target spirv-vulkan
    \\requires denorm_preserve_f32
    \\requires signed_zero_inf_nan_preserve_f32
    \\entry vertex lift
    \\push 0
    \\descriptors 0 0 0
    \\entry fragment paint
    \\push 0
    \\descriptors 0 0 0
    \\
;

const fill_text =
    \\bindings 2
    \\target spirv-vulkan
    \\requires denorm_preserve_f32
    \\requires signed_zero_inf_nan_preserve_f32
    \\requires rounding_mode_rte_f32
    \\entry kernel fill
    \\workgroup 8 8 1
    \\grid 32 16 1
    \\float exact
    \\push 24
    \\member 0 u32 1
    \\member 4 u32 1
    \\member 8 u32 1
    \\member 12 u32 1
    \\member 16 u32 1
    \\member 20 u32 1
    \\range 0 1 513
    \\range 4 1 257
    \\range 8 0 513
    \\range 12 0 4194305
    \\range 20 1 2
    \\binding 0 lent 524288
    \\binding 1 shared 526336
    \\binding 2 shared 65536
    \\binding 3 shared 4194304
    \\descriptors 4 0 4
    \\entry kernel swap
    \\workgroup 64 1 1
    \\grid 65535 1 1
    \\float exact
    \\push 0
    \\binding 0 lent 8
    \\binding 1 shared 8
    \\descriptors 2 0 2
    \\entry kernel blend
    \\workgroup 64 1 1
    \\grid 65535 1 1
    \\float exact
    \\push 0
    \\binding 0 shared 64
    \\binding 1 shared 64
    \\binding 2 lent 64
    \\descriptors 3 0 3
    \\entry kernel divide
    \\workgroup 64 1 1
    \\grid 4 1 1
    \\float bounded denorm_preserve_f32 signed_zero_inf_nan_preserve_f32 rounding_mode_rte_f32
    \\push 8
    \\member 0 f32 1
    \\member 4 i32 1
    \\range 4 -8 -1
    \\binding 0 lent 1024
    \\binding 1 shared 1024
    \\binding 2 lent 1024
    \\output 0 any
    \\output 2 exact
    \\descriptors 3 0 3
    \\
;

fn bufferOf(id: contract.BackendObjectId) contract.BufferBinding {
    const handle: contract.BufferHandle = .{
        .id = id,
        .backend = .vulkan,
        .byte_size = 4194304,
        .ownership = .backend,
    };
    return .{
        .handle = handle,
        .access = .read_write,
        .ownership = .backend,
        .byte_size = handle.byte_size,
    };
}

fn expectMalformed(text: []const u8) !void {
    var report: Report = undefined;
    try std.testing.expectError(error.MalformedBindings, parseBindings(text, &report));
}
