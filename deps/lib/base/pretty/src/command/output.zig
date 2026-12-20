const std = @import("std");
const sys = @import("sys");
const pretty = @import("pretty");
const usage_root = @import("../root.zig");

pub const Mode = enum {
    human,
    json,
    json_pretty,
    quiet,
    summary,
};

pub const Output = struct {
    file: std.Io.File,
    mode: Mode,
    allocator: std.mem.Allocator,

    pub fn initWithAllocator(allocator: std.mem.Allocator) Output {
        return .{
            .file = std.Io.File.stdout(),
            .mode = .human,
            .allocator = allocator,
        };
    }

    pub fn initWithFile(file: std.Io.File, allocator: std.mem.Allocator) Output {
        return .{
            .file = file,
            .mode = .human,
            .allocator = allocator,
        };
    }

    pub fn setMode(self: *Output, mode: Mode) void {
        self.mode = mode;
    }

    pub fn setModeFromFlags(self: *Output, json: bool, quiet: bool, summary: bool, pretty_json: bool) void {
        if (quiet) {
            self.mode = .quiet;
        } else if (json) {
            self.mode = if (pretty_json) .json_pretty else .json;
        } else if (summary) {
            self.mode = .summary;
        } else {
            self.mode = .human;
        }
    }

    pub fn record(self: *Output, value: anytype) !void {
        switch (self.mode) {
            .json, .json_pretty => try self.writeJson(value),
            .quiet => try self.writeQuiet(value),
            .human, .summary => try self.writeHuman(value),
        }
    }

    pub fn list(self: *Output, comptime T: type, values: []const T) !void {
        switch (self.mode) {
            .json, .json_pretty => try self.writeJson(values),
            .quiet => for (values) |value| try self.writeQuiet(value),
            .human, .summary => for (values) |value| try self.writeHuman(value),
        }
    }

    pub fn info(self: *Output, comptime fmt: []const u8, args: anytype) !void {
        switch (self.mode) {
            .json, .json_pretty, .quiet => return,
            .human, .summary => try self.print(fmt ++ "\n", args),
        }
    }

    pub fn success(self: *Output, comptime fmt: []const u8, args: anytype) !void {
        try self.info(fmt, args);
    }

    pub fn write(self: *Output, bytes: []const u8) !void {
        try sys.fs.writeHandleAll(self.file, bytes);
    }

    pub fn layout(self: *const Output) pretty.LayoutOptions {
        return usage_root.layoutOptions(self.file, .{});
    }

    pub fn tableLayout(self: *const Output) pretty.LayoutOptions {
        return usage_root.tableLayoutOptions(self.file);
    }

    pub fn terminal(self: *const Output) usage_root.Terminal {
        return usage_root.Terminal.init(self.allocator, self.file, .{});
    }

    pub fn writeDoc(self: *Output, doc: pretty.Doc) !void {
        const rendered = try pretty.renderAlloc(self.allocator, doc, self.layout());
        defer self.allocator.free(rendered);
        try self.write(rendered);
    }

    pub fn writeDocWith(self: *Output, doc: pretty.Doc, options: pretty.LayoutOptions) !void {
        const rendered = try pretty.renderAlloc(self.allocator, doc, options);
        defer self.allocator.free(rendered);
        try self.write(rendered);
    }

    pub fn writeViewTable(
        self: *Output,
        columns: []const pretty.view.Column,
        rows: []const []const pretty.view.Cell,
        footer: ?[]const u8,
    ) !void {
        var arena = std.heap.ArenaAllocator.init(self.allocator);
        defer arena.deinit();
        const builder = pretty.Builder.init(arena.allocator());
        const table_layout = self.tableLayout();
        const doc = try pretty.view.tableDocAlloc(builder, columns, rows, .{
            .width = table_layout.width,
            .footer = footer,
        });
        try self.writeDocWith(doc, table_layout);
    }

    pub fn writeTable(self: *Output, bytes: []const u8) !void {
        const rendered = try renderTableAlloc(self.allocator, bytes, usage_root.terminalColorMode(self.file));
        defer self.allocator.free(rendered);
        try self.write(rendered);
    }

    pub fn print(self: *Output, comptime fmt: []const u8, args: anytype) !void {
        const text = try std.fmt.allocPrint(self.allocator, fmt, args);
        defer self.allocator.free(text);
        try self.write(text);
    }

    fn writeJson(self: *Output, value: anytype) !void {
        const options: std.json.Stringify.Options = if (self.mode == .json_pretty)
            .{ .whitespace = .indent_2 }
        else
            .{};
        const text = try std.json.Stringify.valueAlloc(self.allocator, value, options);
        defer self.allocator.free(text);
        try self.write(text);
        try self.write("\n");
    }

    fn writeQuiet(self: *Output, value: anytype) !void {
        const T = @TypeOf(value);
        if (@typeInfo(T) == .@"struct") {
            inline for (@typeInfo(T).@"struct".field_names) |field_name| {
                if (comptime std.mem.eql(u8, field_name, "id")) {
                    return try self.printValueLine(@field(value, field_name));
                }
            }
        }
        try self.writeJson(value);
    }

    fn writeHuman(self: *Output, value: anytype) !void {
        const T = @TypeOf(value);
        if (@typeInfo(T) == .@"struct") {
            var arena = std.heap.ArenaAllocator.init(self.allocator);
            defer arena.deinit();
            const builder = pretty.Builder.init(arena.allocator());
            var parts: std.ArrayListUnmanaged(pretty.Doc) = .empty;
            inline for (@typeInfo(T).@"struct".field_names, 0..) |field_name, index| {
                if (index > 0) try parts.append(arena.allocator(), builder.text("  "));
                try appendFieldPairDoc(builder, &parts, field_name, @field(value, field_name));
            }
            try parts.append(arena.allocator(), pretty.hardline);
            const doc = try builder.concat(parts.items);
            try self.writeDoc(doc);
            return;
        }
        try self.printValueLine(value);
    }

    fn appendFieldPairDoc(
        builder: pretty.Builder,
        parts: *std.ArrayListUnmanaged(pretty.Doc),
        comptime name: []const u8,
        value: anytype,
    ) !void {
        const T = @TypeOf(value);
        try parts.append(builder.allocator, try builder.styledText(.label, name));
        try parts.append(builder.allocator, try builder.punct(":"));
        try parts.append(builder.allocator, builder.text(" "));
        if (comptime T == []const u8 or T == []u8) {
            const style: pretty.Style = fieldValueStyle(name, value);
            var val_doc = try builder.styledText(style, value);
            if (comptime std.mem.eql(u8, name, "path")) {
                val_doc = try builder.fileLink(value, val_doc);
            }
            try parts.append(builder.allocator, val_doc);
        } else if (comptime @typeInfo(T) == .int) {
            const style: pretty.Style = if (comptime std.mem.eql(u8, name, "priority"))
                (if (value == 1) .warning else .number)
            else
                .number;
            try parts.append(builder.allocator, try builder.styledFmt(style, "{d}", .{value}));
        } else {
            try parts.append(builder.allocator, try builder.textFmt("{any}", .{value}));
        }
    }

    fn fieldValueStyle(comptime name: []const u8, value: []const u8) pretty.Style {
        if (comptime std.mem.eql(u8, name, "status") or std.mem.eql(u8, name, "state")) {
            return pretty.view.semanticStatusStyle(value);
        }
        if (comptime std.mem.eql(u8, name, "id") or
            std.mem.eql(u8, name, "issue_id") or
            std.mem.eql(u8, name, "src_id") or
            std.mem.eql(u8, name, "dst_id"))
        {
            return .name;
        }
        if (comptime std.mem.eql(u8, name, "agent") or
            std.mem.eql(u8, name, "tag") or
            std.mem.eql(u8, name, "path"))
        {
            return .info;
        }
        if (comptime std.mem.eql(u8, name, "action") or std.mem.eql(u8, name, "kind")) {
            return .keyword;
        }
        return .plain;
    }

    fn printValueLine(self: *Output, value: anytype) !void {
        const T = @TypeOf(value);
        if (comptime T == []const u8 or T == []u8) {
            try self.print("{s}\n", .{value});
        } else if (comptime @typeInfo(T) == .int) {
            try self.print("{d}\n", .{value});
        } else {
            try self.print("{any}\n", .{value});
        }
    }
};

pub fn die(comptime fmt: []const u8, args: anytype) noreturn {
    var stderr_writer = std.Io.File.stderr().writerStreaming(std.Options.debug_io, &.{});
    stderr_writer.interface.print("error: " ++ fmt ++ "\n", args) catch {};
    std.process.exit(1);
}

pub fn renderTableAlloc(
    allocator: std.mem.Allocator,
    bytes: []const u8,
    color: pretty.ColorMode,
) std.mem.Allocator.Error![]u8 {
    const frame_len = tableFrameLength(bytes);
    if (color == .none or frame_len == 0) return allocator.dupe(u8, bytes);
    var document: TableDocument = undefined;
    document.init(bytes, frame_len);
    return pretty.renderAlloc(allocator, document.doc(), .{ .width = bytes.len + 1, .color = color }) catch error.OutOfMemory;
}

const TableDocument = struct {
    frame: pretty.Doc,
    parts: [2]pretty.Doc,

    fn init(self: *TableDocument, bytes: []const u8, frame_len: usize) void {
        std.debug.assert(frame_len <= bytes.len);
        self.frame = .{ .text = bytes[0..frame_len] };
        self.parts = .{
            .{ .styled = .{ .style = .muted, .doc = &self.frame } },
            .{ .text = bytes[frame_len..] },
        };
    }

    fn doc(self: *const TableDocument) pretty.Doc {
        return .{ .concat = &self.parts };
    }
};

pub fn tableFrameLength(bytes: []const u8) usize {
    const header_end = std.mem.indexOfScalar(u8, bytes, '\n') orelse return 0;
    const separator_end = std.mem.indexOfScalarPos(u8, bytes, header_end + 1, '\n') orelse bytes.len;
    const separator = bytes[header_end + 1 .. separator_end];
    if (separator.len == 0) return 0;
    if (std.mem.indexOfNone(u8, separator, "- ") != null) return 0;
    return @min(separator_end + 1, bytes.len);
}
