const std = @import("std");
const pretty = @import("pretty");
const sys = @import("sys");
const render = @import("render.zig");
const theme = @import("theme.zig");
const types = @import("types.zig");

const Help = types.Help;
const TerminalOptions = types.TerminalOptions;

pub fn layoutOptions(file: std.Io.File, options: TerminalOptions) pretty.LayoutOptions {
    const profile = theme.detectProfile(file);
    return .{
        .width = terminalWidth(file, options),
        .color = profile.mode,
        .palette = profile.palette,
        .hyperlinks = profile.hyperlinks,
    };
}

pub fn tableLayoutOptions(file: std.Io.File) pretty.LayoutOptions {
    const profile = theme.detectProfile(file);
    return .{
        .width = terminalWidth(file, .{
            .default_width = 112,
            .min_width = 60,
            .max_width = 240,
        }),
        .color = profile.mode,
        .palette = profile.palette,
        .hyperlinks = profile.hyperlinks,
    };
}

pub fn terminalWidth(file: std.Io.File, options: TerminalOptions) usize {
    if (sys.terminal.columnsFromEnvironment()) |width| return clampTerminalWidth(width, options);
    if (!sys.terminal.isTty(file)) return clampTerminalWidth(options.default_width, options);
    if (sys.terminal.querySize(file)) |size| {
        if (size.cols > 0) return clampTerminalWidth(size.cols, options);
    }
    return clampTerminalWidth(options.default_width, options);
}

pub fn terminalColorMode(file: std.Io.File) pretty.ColorMode {
    return theme.detectProfile(file).mode;
}

pub fn terminalColorProfile(file: std.Io.File) theme.ColorProfile {
    return theme.detectProfile(file);
}

fn terminalColorModeFromEnvironment(
    is_tty: bool,
    no_color: ?[]const u8,
    clicolor_force: ?[]const u8,
    clicolor: ?[]const u8,
    term: ?[]const u8,
) pretty.ColorMode {
    return theme.detectProfileFromEnvironment(
        is_tty,
        no_color,
        clicolor_force,
        clicolor,
        term,
        null,
        null,
        null,
    ).mode;
}

pub const Terminal = struct {
    allocator: std.mem.Allocator,
    file: std.Io.File,
    options: TerminalOptions = .{},

    pub fn init(allocator: std.mem.Allocator, file: std.Io.File, options: TerminalOptions) Terminal {
        return .{
            .allocator = allocator,
            .file = file,
            .options = options,
        };
    }

    pub fn stdout(allocator: std.mem.Allocator, options: TerminalOptions) Terminal {
        return init(allocator, sys.stdio.stdout().file, options);
    }

    pub fn stderr(allocator: std.mem.Allocator, options: TerminalOptions) Terminal {
        return init(allocator, sys.stdio.stderr().file, options);
    }

    pub fn layout(self: Terminal) pretty.LayoutOptions {
        return layoutOptions(self.file, self.options);
    }

    pub fn tableLayout(self: Terminal) pretty.LayoutOptions {
        return tableLayoutOptions(self.file);
    }

    pub fn writeDoc(self: Terminal, doc: pretty.Doc) !void {
        var buffer: [8192]u8 = undefined;
        var file_writer = self.file.writerStreaming(std.Options.debug_io, &buffer);
        defer file_writer.interface.flush() catch {};
        try pretty.write(&file_writer.interface, doc, self.layout());
    }

    pub fn writeDocWith(self: Terminal, doc: pretty.Doc, options: pretty.LayoutOptions) !void {
        var buffer: [8192]u8 = undefined;
        var file_writer = self.file.writerStreaming(std.Options.debug_io, &buffer);
        defer file_writer.interface.flush() catch {};
        try pretty.write(&file_writer.interface, doc, options);
    }

    pub fn writeTable(
        self: Terminal,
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

    pub fn writeRecord(
        self: Terminal,
        fields: []const pretty.view.Field,
        options: pretty.view.RecordOptions,
    ) !void {
        var arena = std.heap.ArenaAllocator.init(self.allocator);
        defer arena.deinit();
        const builder = pretty.Builder.init(arena.allocator());
        const doc = try pretty.view.recordDocAlloc(builder, fields, options);
        try self.writeDoc(doc);
    }

    pub fn fileUrlAlloc(allocator: std.mem.Allocator, path: []const u8) !?[]u8 {
        if (path.len == 0) return null;
        if (path[0] == '/') return try pretty.Builder.fileUrlAlloc(allocator, path);
        const cwd = sys.fs.cwdAlloc(allocator) catch return null;
        defer allocator.free(cwd);
        const joined = try std.fs.path.join(allocator, &.{ cwd, path });
        defer allocator.free(joined);
        return try pretty.Builder.fileUrlAlloc(allocator, joined);
    }

    pub fn writeText(self: Terminal, text: []const u8) !void {
        try self.writeDoc(.{ .text = text });
    }

    pub fn writeTextFmt(
        self: Terminal,
        comptime fmt: []const u8,
        args: anytype,
    ) !void {
        const text = try std.fmt.allocPrint(self.allocator, fmt, args);
        defer self.allocator.free(text);
        try self.writeText(text);
    }

    pub fn writeUsageText(self: Terminal, usage_text: []const u8) !void {
        try writeFileUsageText(self.allocator, self.file, usage_text, self.options);
    }

    pub fn writeUsageTextFmt(
        self: Terminal,
        comptime fmt: []const u8,
        args: anytype,
    ) !void {
        try writeFileUsageTextFmt(self.allocator, self.file, fmt, args, self.options);
    }

    pub fn writeHelp(self: Terminal, help: Help) !void {
        try writeFileHelp(self.allocator, self.file, help, self.options);
    }

    pub fn writeErrorText(self: Terminal, prefix: []const u8, text: []const u8) !void {
        try writeFileErrorText(self.allocator, self.file, prefix, text, self.options);
    }

    pub fn writeErrorTextFmt(
        self: Terminal,
        prefix: []const u8,
        comptime fmt: []const u8,
        args: anytype,
    ) !void {
        try writeFileErrorTextFmt(self.allocator, self.file, prefix, fmt, args, self.options);
    }

    pub fn writeWarningText(self: Terminal, text: []const u8) !void {
        try writeFileWarningText(self.allocator, self.file, text, self.options);
    }

    pub fn writeWarningTextFmt(
        self: Terminal,
        comptime fmt: []const u8,
        args: anytype,
    ) !void {
        try writeFileWarningTextFmt(self.allocator, self.file, fmt, args, self.options);
    }
};

pub fn writeStdoutUsageText(allocator: std.mem.Allocator, usage_text: []const u8) !void {
    try Terminal.stdout(allocator, .{}).writeUsageText(usage_text);
}

pub fn writeStderrUsageText(allocator: std.mem.Allocator, usage_text: []const u8) !void {
    try Terminal.stderr(allocator, .{}).writeUsageText(usage_text);
}

pub fn writeStdoutHelp(allocator: std.mem.Allocator, help: Help) !void {
    try Terminal.stdout(allocator, .{}).writeHelp(help);
}

pub fn writeStderrHelp(allocator: std.mem.Allocator, help: Help) !void {
    try Terminal.stderr(allocator, .{}).writeHelp(help);
}

pub fn writeFileUsageText(
    allocator: std.mem.Allocator,
    file: std.Io.File,
    usage_text: []const u8,
    terminal_options: TerminalOptions,
) !void {
    var buffer: [8192]u8 = undefined;
    var file_writer = file.writerStreaming(std.Options.debug_io, &buffer);
    defer file_writer.interface.flush() catch {};
    try render.writeUsageText(
        allocator,
        &file_writer.interface,
        usage_text,
        .{ .layout = layoutOptions(file, terminal_options) },
    );
}

pub fn writeFileUsageTextFmt(
    allocator: std.mem.Allocator,
    file: std.Io.File,
    comptime fmt: []const u8,
    args: anytype,
    terminal_options: TerminalOptions,
) !void {
    const usage_text = try std.fmt.allocPrint(allocator, fmt, args);
    defer allocator.free(usage_text);
    try writeFileUsageText(allocator, file, usage_text, terminal_options);
}

pub fn writeFileHelp(
    allocator: std.mem.Allocator,
    file: std.Io.File,
    help: Help,
    terminal_options: TerminalOptions,
) !void {
    var buffer: [8192]u8 = undefined;
    var file_writer = file.writerStreaming(std.Options.debug_io, &buffer);
    defer file_writer.interface.flush() catch {};
    try render.writeHelp(
        allocator,
        &file_writer.interface,
        help,
        .{ .layout = layoutOptions(file, terminal_options) },
    );
}

pub fn writeFileErrorText(
    allocator: std.mem.Allocator,
    file: std.Io.File,
    prefix: []const u8,
    text: []const u8,
    terminal_options: TerminalOptions,
) !void {
    var buffer: [4096]u8 = undefined;
    var file_writer = file.writerStreaming(std.Options.debug_io, &buffer);
    defer file_writer.interface.flush() catch {};
    try render.writeErrorText(
        allocator,
        &file_writer.interface,
        prefix,
        text,
        .{ .layout = layoutOptions(file, terminal_options) },
    );
}

pub fn writeFileErrorTextFmt(
    allocator: std.mem.Allocator,
    file: std.Io.File,
    prefix: []const u8,
    comptime fmt: []const u8,
    args: anytype,
    terminal_options: TerminalOptions,
) !void {
    const text = try std.fmt.allocPrint(allocator, fmt, args);
    defer allocator.free(text);
    try writeFileErrorText(allocator, file, prefix, text, terminal_options);
}

pub fn writeFileWarningText(
    allocator: std.mem.Allocator,
    file: std.Io.File,
    text: []const u8,
    terminal_options: TerminalOptions,
) !void {
    var buffer: [4096]u8 = undefined;
    var file_writer = file.writerStreaming(std.Options.debug_io, &buffer);
    defer file_writer.interface.flush() catch {};
    try render.writeErrorText(
        allocator,
        &file_writer.interface,
        "warning",
        text,
        .{
            .layout = layoutOptions(file, terminal_options),
            .prefix_style = .warning,
        },
    );
}

pub fn writeFileWarningTextFmt(
    allocator: std.mem.Allocator,
    file: std.Io.File,
    comptime fmt: []const u8,
    args: anytype,
    terminal_options: TerminalOptions,
) !void {
    const text = try std.fmt.allocPrint(allocator, fmt, args);
    defer allocator.free(text);
    try writeFileWarningText(allocator, file, text, terminal_options);
}

fn clampTerminalWidth(width: usize, options: TerminalOptions) usize {
    return @min(options.max_width, @max(options.min_width, width));
}
