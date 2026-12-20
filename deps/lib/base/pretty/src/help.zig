const std = @import("std");
const pretty = @import("pretty");
const types = @import("types.zig");
const textdoc = @import("usage.zig");

const HelpStyles = types.HelpStyles;
const HelpOptions = types.HelpOptions;
const Help = types.Help;
const Usage = types.Usage;
const CommandGroup = types.CommandGroup;
const Command = types.Command;
const Argument = types.Argument;
const Option = types.Option;
const OptionGroup = types.OptionGroup;
const Section = types.Section;
const SectionRow = types.SectionRow;
const Example = types.Example;

pub fn docAlloc(builder: pretty.Builder, help: Help, options: HelpOptions) !pretty.Doc {
    var parts: std.ArrayListUnmanaged(pretty.Doc) = .empty;
    var has_section = false;
    const styles = options.styles;

    try appendHelpUsages(builder, &parts, &has_section, help, styles);
    try appendHelpSummary(builder, &parts, &has_section, help.summary);
    const inline_columns = options.inline_columns;
    try appendHelpGroups(builder, &parts, &has_section, help.groups, styles, inline_columns);
    try appendHelpArguments(builder, &parts, &has_section, help.arguments, styles, inline_columns);
    try appendHelpOptions(builder, &parts, &has_section, help.options, styles, inline_columns);
    try appendHelpOptionGroups(builder, &parts, &has_section, help.option_groups, styles, inline_columns);
    try appendHelpSections(builder, &parts, &has_section, help.sections, styles, inline_columns);
    try appendHelpExamples(builder, &parts, &has_section, help.examples, styles, inline_columns);
    try appendHelpNotes(builder, &parts, &has_section, help.notes, styles);

    return try builder.concat(parts.items);
}

fn appendHelpGap(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    has_section: *bool,
) !void {
    if (has_section.*) try parts.append(builder.allocator, pretty.hardline);
    has_section.* = true;
}

fn appendHelpUsages(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    has_section: *bool,
    help: Help,
    styles: HelpStyles,
) !void {
    try appendHelpGap(builder, parts, has_section);
    if (help.usages.len == 0) {
        try parts.append(builder.allocator, try helpUsageDocAlloc(builder, .{ .command = .{ .name = help.name } }, styles));
        try parts.append(builder.allocator, pretty.hardline);
        return;
    }
    for (help.usages) |usage| {
        try parts.append(builder.allocator, try helpUsageDocAlloc(builder, usage, styles));
        try parts.append(builder.allocator, pretty.hardline);
    }
}

fn appendHelpSummary(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    has_section: *bool,
    summary: []const u8,
) !void {
    if (summary.len == 0) return;
    try appendHelpGap(builder, parts, has_section);
    try parts.append(builder.allocator, try textdoc.wordLineDocAlloc(builder, 0, null, summary));
    try parts.append(builder.allocator, pretty.hardline);
}

fn appendHelpGroups(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    has_section: *bool,
    groups: []const CommandGroup,
    styles: HelpStyles,
    inline_columns: usize,
) !void {
    for (groups) |group| {
        if (group.commands.len == 0) continue;
        try appendHelpGap(builder, parts, has_section);
        try parts.append(builder.allocator, try helpSectionDocAlloc(builder, group.title, styles));
        try parts.append(builder.allocator, pretty.hardline);

        const column_width = commandColumnWidth(group.commands, inline_columns);
        for (group.commands) |command| {
            const left = try commandLabelAlloc(builder.allocator, command);
            const right = try commandSummaryAlloc(builder.allocator, command);
            try appendHelpRow(builder, parts, column_width, inline_columns, left, right, styles.command);
        }
    }
}

fn appendHelpArguments(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    has_section: *bool,
    arguments: []const Argument,
    styles: HelpStyles,
    inline_columns: usize,
) !void {
    if (arguments.len == 0) return;
    try appendHelpGap(builder, parts, has_section);
    try parts.append(builder.allocator, try helpSectionDocAlloc(builder, "Arguments", styles));
    try parts.append(builder.allocator, pretty.hardline);

    const column_width = argumentColumnWidth(arguments, inline_columns);
    for (arguments) |argument| {
        try appendHelpRow(builder, parts, column_width, inline_columns, argument.name, argument.summary, styles.argument);
    }
}

fn appendHelpOptions(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    has_section: *bool,
    options: []const Option,
    styles: HelpStyles,
    inline_columns: usize,
) !void {
    if (options.len == 0) return;
    try appendHelpGap(builder, parts, has_section);
    try parts.append(builder.allocator, try helpSectionDocAlloc(builder, "Options", styles));
    try parts.append(builder.allocator, pretty.hardline);

    const column_width = optionColumnWidth(options, inline_columns);
    for (options) |option_item| {
        try appendHelpRow(builder, parts, column_width, inline_columns, option_item.flags, option_item.summary, styles.option);
    }
}

fn appendHelpOptionGroups(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    has_section: *bool,
    option_groups: []const OptionGroup,
    styles: HelpStyles,
    inline_columns: usize,
) !void {
    for (option_groups) |group| {
        if (group.options.len == 0) continue;
        try appendHelpGap(builder, parts, has_section);
        try parts.append(builder.allocator, try helpSectionDocAlloc(builder, group.title, styles));
        try parts.append(builder.allocator, pretty.hardline);

        const column_width = optionColumnWidth(group.options, inline_columns);
        for (group.options) |option_item| {
            try appendHelpRow(builder, parts, column_width, inline_columns, option_item.flags, option_item.summary, styles.option);
        }
    }
}

fn appendHelpSections(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    has_section: *bool,
    sections: []const Section,
    styles: HelpStyles,
    inline_columns: usize,
) !void {
    for (sections) |section| {
        if (section.rows.len == 0) continue;
        try appendHelpGap(builder, parts, has_section);
        try parts.append(builder.allocator, try helpSectionDocAlloc(builder, section.title, styles));
        try parts.append(builder.allocator, pretty.hardline);

        const column_width = sectionRowColumnWidth(section.rows, inline_columns);
        for (section.rows) |row| {
            try appendHelpRow(builder, parts, column_width, inline_columns, row.label, row.summary, styles.section_row);
        }
    }
}

fn appendHelpExamples(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    has_section: *bool,
    examples: []const Example,
    styles: HelpStyles,
    inline_columns: usize,
) !void {
    if (examples.len == 0) return;
    try appendHelpGap(builder, parts, has_section);
    try parts.append(builder.allocator, try helpSectionDocAlloc(builder, "Examples", styles));
    try parts.append(builder.allocator, pretty.hardline);

    const column_width = exampleColumnWidth(examples, inline_columns);
    for (examples) |example| {
        try appendHelpRow(builder, parts, column_width, inline_columns, example.command, example.summary, styles.example);
    }
}

fn appendHelpNotes(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    has_section: *bool,
    notes: []const []const u8,
    styles: HelpStyles,
) !void {
    if (notes.len == 0) return;
    try appendHelpGap(builder, parts, has_section);
    try parts.append(builder.allocator, try helpSectionDocAlloc(builder, "Notes", styles));
    try parts.append(builder.allocator, pretty.hardline);
    for (notes) |note| {
        try parts.append(builder.allocator, try textdoc.wordLineDocAlloc(builder, 2, null, note));
        try parts.append(builder.allocator, pretty.hardline);
    }
}

fn helpUsageDocAlloc(builder: pretty.Builder, usage: Usage, styles: HelpStyles) !pretty.Doc {
    const body = try usageBodyAlloc(builder.allocator, usage);
    return try builder.group(try builder.concat(&.{
        try builder.styledText(styles.usage_label, "usage"),
        try builder.punct(":"),
        builder.text(" "),
        try builder.nest(7, try builder.styledWords(styles.command, body)),
    }));
}

fn usageBodyAlloc(allocator: std.mem.Allocator, usage: Usage) ![]const u8 {
    return switch (usage) {
        .text => |text| text,
        .command => |command| if (command.args.len == 0)
            command.name
        else
            try std.fmt.allocPrint(allocator, "{s} {s}", .{ command.name, command.args }),
        .build => |build| if (build.args.len == 0)
            try std.fmt.allocPrint(allocator, "{s} {s}", .{ build.runner, build.step })
        else if (build.separator) |separator|
            try std.fmt.allocPrint(allocator, "{s} {s} {s} {s}", .{ build.runner, build.step, separator, build.args })
        else
            try std.fmt.allocPrint(allocator, "{s} {s} {s}", .{ build.runner, build.step, build.args }),
    };
}

fn helpSectionDocAlloc(builder: pretty.Builder, title: []const u8, styles: HelpStyles) !pretty.Doc {
    return try builder.group(try builder.concat(&.{
        try builder.styledText(styles.section, title),
        try builder.punct(":"),
    }));
}

fn helpRowDocAlloc(
    builder: pretty.Builder,
    indent: usize,
    column_width: usize,
    left: []const u8,
    right: []const u8,
    left_style: pretty.Style,
) !pretty.Doc {
    var parts: std.ArrayListUnmanaged(pretty.Doc) = .empty;
    if (indent > 0) try parts.append(builder.allocator, try builder.spaces(indent));
    try parts.append(builder.allocator, try builder.styledText(left_style, left));
    if (right.len > 0) {
        const padding = if (column_width > left.len) column_width - left.len else 0;
        try parts.append(builder.allocator, try builder.spaces(padding + 2));
        try parts.append(builder.allocator, try builder.nest(indent + column_width + 2, try builder.words(right)));
    }
    return try builder.group(try builder.concat(parts.items));
}

fn appendHelpRow(
    builder: pretty.Builder,
    parts: *std.ArrayListUnmanaged(pretty.Doc),
    column_width: usize,
    inline_columns: usize,
    left: []const u8,
    right: []const u8,
    left_style: pretty.Style,
) !void {
    const row = if (left.len > inline_columns)
        try helpBlockDocAlloc(builder, left, right, left_style)
    else
        try helpRowDocAlloc(builder, 2, column_width, left, right, left_style);
    try parts.append(builder.allocator, row);
    try parts.append(builder.allocator, pretty.hardline);
}

fn helpBlockDocAlloc(
    builder: pretty.Builder,
    left: []const u8,
    right: []const u8,
    left_style: pretty.Style,
) !pretty.Doc {
    var parts: std.ArrayListUnmanaged(pretty.Doc) = .empty;
    try parts.append(builder.allocator, try builder.spaces(2));
    try parts.append(builder.allocator, try builder.nest(2, try builder.styledWords(left_style, left)));
    if (right.len > 0) {
        try parts.append(builder.allocator, pretty.hardline);
        try parts.append(builder.allocator, try textdoc.wordLineDocAlloc(builder, 4, null, right));
    }
    return try builder.concat(parts.items);
}

fn commandColumnWidth(commands: []const Command, inline_columns: usize) usize {
    var width: usize = 0;
    for (commands) |command| width = inlineWidth(width, commandLabelWidth(command), inline_columns);
    return width;
}

fn inlineWidth(width: usize, label: usize, inline_columns: usize) usize {
    return if (label <= inline_columns) @max(width, label) else width;
}

fn commandLabelWidth(command: Command) usize {
    return command.name.len + if (command.args.len == 0) @as(usize, 0) else command.args.len + 1;
}

fn commandLabelAlloc(allocator: std.mem.Allocator, command: Command) ![]const u8 {
    if (command.args.len == 0) return command.name;
    return try std.fmt.allocPrint(allocator, "{s} {s}", .{ command.name, command.args });
}

fn commandSummaryAlloc(allocator: std.mem.Allocator, command: Command) ![]const u8 {
    if (command.aliases.len == 0) return command.summary;
    const aliases = try aliasesTextAlloc(allocator, command.aliases);
    const label = if (command.aliases.len == 1) "Alias" else "Aliases";
    if (command.summary.len == 0) return try std.fmt.allocPrint(allocator, "{s}: {s}.", .{ label, aliases });
    return try std.fmt.allocPrint(allocator, "{s} {s}: {s}.", .{ command.summary, label, aliases });
}

fn aliasesTextAlloc(allocator: std.mem.Allocator, aliases: []const []const u8) ![]const u8 {
    var text: std.ArrayListUnmanaged(u8) = .empty;
    for (aliases, 0..) |alias, index| {
        if (index != 0) try text.appendSlice(allocator, ", ");
        try text.appendSlice(allocator, alias);
    }
    return try text.toOwnedSlice(allocator);
}

fn optionColumnWidth(options: []const Option, inline_columns: usize) usize {
    var width: usize = 0;
    for (options) |option_item| width = inlineWidth(width, option_item.flags.len, inline_columns);
    return width;
}

fn argumentColumnWidth(arguments: []const Argument, inline_columns: usize) usize {
    var width: usize = 0;
    for (arguments) |argument| width = inlineWidth(width, argument.name.len, inline_columns);
    return width;
}

fn sectionRowColumnWidth(rows: []const SectionRow, inline_columns: usize) usize {
    var width: usize = 0;
    for (rows) |row| width = inlineWidth(width, row.label.len, inline_columns);
    return width;
}

fn exampleColumnWidth(examples: []const Example, inline_columns: usize) usize {
    var width: usize = 0;
    for (examples) |example| width = inlineWidth(width, example.command.len, inline_columns);
    return width;
}

fn renderHelpAlloc(allocator: std.mem.Allocator, help: Help, options: HelpOptions) ![]u8 {
    var arena_state = std.heap.ArenaAllocator.init(allocator);
    defer arena_state.deinit();

    const builder = pretty.Builder.init(arena_state.allocator());
    const doc = try docAlloc(builder, help, options);
    return try pretty.renderAlloc(allocator, doc, options.layout);
}
