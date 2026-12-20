const std = @import("std");
const builder_mod = @import("builder.zig");
const display = @import("display.zig");
const types = @import("types.zig");

const Builder = builder_mod.Builder;
const Doc = types.Doc;
const Style = types.Style;
const hardline = types.hardline;

pub const Align = enum {
    left,
    right,
};

pub const Truncate = enum {
    end,
    start,
};

pub const Column = struct {
    header: []const u8,
    alignment: Align = .left,
    min_width: usize = 4,
    max_width: ?usize = null,
    flex: u8 = 0,
    style: Style = .plain,
    truncate: Truncate = .end,
};

pub const Cell = struct {
    text: []const u8,
    style: ?Style = null,
    link: ?[]const u8 = null,

    pub fn plain(text: []const u8) Cell {
        return .{ .text = text };
    }

    pub fn styled(text: []const u8, style: Style) Cell {
        return .{ .text = text, .style = style };
    }

    pub fn linked(text: []const u8, style: ?Style, url: ?[]const u8) Cell {
        return .{ .text = text, .style = style, .link = url };
    }
};

pub const TableOptions = struct {
    width: usize = 100,
    indent: usize = 0,
    gutter: usize = 2,
    footer: ?[]const u8 = null,
    show_header: bool = true,
    rule_glyph: []const u8 = "\xE2\x94\x80",
};

pub fn tableDocAlloc(
    builder: Builder,
    columns: []const Column,
    rows: []const []const Cell,
    options: TableOptions,
) std.mem.Allocator.Error!Doc {
    if (columns.len == 0) return .empty;
    const widths = try computeColumnWidths(builder.allocator, columns, rows, options);
    var parts: std.ArrayListUnmanaged(Doc) = .empty;
    const indent_doc = try builder.spaces(options.indent);
    const gutter_doc = try builder.spaces(options.gutter);

    if (options.show_header) {
        if (options.indent > 0) try parts.append(builder.allocator, indent_doc);
        for (columns, widths, 0..) |column, col_width, col_index| {
            if (col_index != 0) try parts.append(builder.allocator, gutter_doc);
            const label = try display.truncateAlloc(builder.allocator, column.header, col_width);
            const cell_w = display.width(label);
            const pad = col_width -| cell_w;
            if (column.alignment == .right and pad > 0) {
                try parts.append(builder.allocator, try builder.spaces(pad));
            }
            try parts.append(builder.allocator, try builder.styledText(.label, label));
            if (column.alignment == .left and col_index + 1 != columns.len and pad > 0) {
                try parts.append(builder.allocator, try builder.spaces(pad));
            }
        }
        try parts.append(builder.allocator, hardline);

        if (options.indent > 0) try parts.append(builder.allocator, indent_doc);
        for (widths, 0..) |col_width, col_index| {
            if (col_index != 0) try parts.append(builder.allocator, gutter_doc);
            const rule = try repeatBytesAlloc(builder.allocator, options.rule_glyph, col_width);
            try parts.append(builder.allocator, try builder.styledText(.faint, rule));
        }
        try parts.append(builder.allocator, hardline);
    }

    for (rows) |row| {
        if (options.indent > 0) try parts.append(builder.allocator, indent_doc);
        for (columns, widths, 0..) |column, col_width, col_index| {
            if (col_index != 0) try parts.append(builder.allocator, gutter_doc);
            const cell = if (col_index < row.len) row[col_index] else Cell.plain("");
            const text = switch (column.truncate) {
                .end => try display.truncateAlloc(builder.allocator, cell.text, col_width),
                .start => try display.truncateStartAlloc(builder.allocator, cell.text, col_width),
            };
            const cell_w = display.width(text);
            const pad = col_width -| cell_w;
            if (column.alignment == .right and pad > 0) {
                try parts.append(builder.allocator, try builder.spaces(pad));
            }
            const style = cell.style orelse column.style;
            var content = try builder.styledText(style, text);
            if (cell.link) |url| content = try builder.link(url, content);
            try parts.append(builder.allocator, content);
            if (column.alignment == .left and col_index + 1 != columns.len and pad > 0) {
                try parts.append(builder.allocator, try builder.spaces(pad));
            }
        }
        try parts.append(builder.allocator, hardline);
    }

    if (options.footer) |footer| {
        if (footer.len > 0) {
            if (options.indent > 0) try parts.append(builder.allocator, indent_doc);
            try parts.append(builder.allocator, try builder.styledText(.muted, footer));
            try parts.append(builder.allocator, hardline);
        }
    }

    return try builder.concat(parts.items);
}

fn computeColumnWidths(
    allocator: std.mem.Allocator,
    columns: []const Column,
    rows: []const []const Cell,
    options: TableOptions,
) std.mem.Allocator.Error![]usize {
    const widths = try allocator.alloc(usize, columns.len);
    const floors = try allocator.alloc(usize, columns.len);

    var total: usize = 0;
    for (columns, 0..) |column, col_index| {
        var natural = if (options.show_header) display.normalizedWidth(column.header) else 0;
        for (rows) |row| {
            if (col_index >= row.len) continue;
            natural = @max(natural, display.normalizedWidth(row[col_index].text));
        }
        if (column.max_width) |cap| natural = @min(natural, cap);
        natural = @max(natural, 1);
        widths[col_index] = natural;
        floors[col_index] = @max(1, @min(natural, column.min_width));
        total += natural;
    }

    const gutters = if (columns.len > 1) (columns.len - 1) * options.gutter else 0;
    const budget = options.width -| options.indent -| gutters;
    if (total <= budget) return widths;

    var excess = total - budget;
    excess = shrinkPass(columns, widths, floors, excess, true);
    if (excess > 0) excess = shrinkPass(columns, widths, floors, excess, false);
    if (excess > 0) {
        const unit_floors = try allocator.alloc(usize, columns.len);
        @memset(unit_floors, 1);
        _ = shrinkPass(columns, widths, unit_floors, excess, false);
    }
    return widths;
}

fn shrinkPass(
    columns: []const Column,
    widths: []usize,
    floors: []const usize,
    initial_excess: usize,
    flex_only: bool,
) usize {
    var excess = initial_excess;
    while (excess > 0) {
        var weighted_slack: usize = 0;
        for (columns, widths, floors) |column, w, floor| {
            if (flex_only and column.flex == 0) continue;
            if (w <= floor) continue;
            const weight: usize = if (flex_only) column.flex else 1;
            weighted_slack += (w - floor) * weight;
        }
        if (weighted_slack == 0) break;

        var shrunk: usize = 0;
        for (columns, widths, floors) |column, *w, floor| {
            if (excess == 0) break;
            if (flex_only and column.flex == 0) continue;
            if (w.* <= floor) continue;
            const slack = w.* - floor;
            const weight: usize = if (flex_only) column.flex else 1;
            const share = @max(@as(usize, 1), (excess * slack * weight) / weighted_slack);
            const cut = @min(slack, @min(share, excess));
            w.* -= cut;
            excess -= cut;
            shrunk += cut;
        }
        if (shrunk == 0) break;
    }
    return excess;
}

fn repeatBytesAlloc(
    allocator: std.mem.Allocator,
    pattern: []const u8,
    count: usize,
) std.mem.Allocator.Error![]u8 {
    const out = try allocator.alloc(u8, pattern.len * count);
    for (0..count) |index| {
        @memcpy(out[index * pattern.len ..][0..pattern.len], pattern);
    }
    return out;
}

pub const Field = struct {
    label: []const u8,
    value: Doc,
    label_style: Style = .label,
};

pub const RecordOptions = struct {
    indent: usize = 0,
    gap: usize = 2,
    max_label_width: usize = 24,
};

pub fn recordDocAlloc(
    builder: Builder,
    fields: []const Field,
    options: RecordOptions,
) std.mem.Allocator.Error!Doc {
    if (fields.len == 0) return .empty;
    var label_col: usize = 0;
    for (fields) |field| {
        const w = display.width(field.label);
        if (w <= options.max_label_width) label_col = @max(label_col, w);
    }
    var parts: std.ArrayListUnmanaged(Doc) = .empty;
    const indent_doc = try builder.spaces(options.indent);
    for (fields) |field| {
        if (options.indent > 0) try parts.append(builder.allocator, indent_doc);
        const w = display.width(field.label);
        const pad = if (label_col > w) label_col - w + options.gap else options.gap;
        const value_indent = options.indent + @max(label_col, w) + options.gap;
        try parts.append(builder.allocator, try builder.styledText(field.label_style, field.label));
        try parts.append(builder.allocator, try builder.spaces(pad));
        try parts.append(builder.allocator, try builder.nest(value_indent, field.value));
        try parts.append(builder.allocator, hardline);
    }
    return try builder.concat(parts.items);
}

pub fn headingDocAlloc(builder: Builder, title: []const u8) std.mem.Allocator.Error!Doc {
    return try builder.concat(&.{
        try builder.styledText(.title, title),
        hardline,
    });
}

pub fn statusLineDocAlloc(
    builder: Builder,
    prefix: []const u8,
    badge_style: Style,
    badge: []const u8,
    summary: []const u8,
) std.mem.Allocator.Error!Doc {
    var parts: std.ArrayListUnmanaged(Doc) = .empty;
    if (prefix.len > 0) {
        try parts.append(builder.allocator, try builder.styledText(.muted, prefix));
        try parts.append(builder.allocator, try builder.styledText(.faint, " \xC2\xB7 "));
    }
    if (badge.len > 0) {
        try parts.append(builder.allocator, try builder.styledText(badge_style, badge));
        if (summary.len > 0) try parts.append(builder.allocator, builder.text(" "));
    }
    if (summary.len > 0) {
        try parts.append(builder.allocator, builder.text(summary));
    }
    try parts.append(builder.allocator, hardline);
    return try builder.concat(parts.items);
}

pub fn semanticStatusStyle(status: []const u8) Style {
    const ok_names = [_][]const u8{
        "active",   "pass",      "passed",    "ok",     "ready",
        "fresh",    "clean",     "current",   "closed", "completed",
        "complete", "resolved",  "pushed",    "yes",    "admitted",
        "released", "published", "reclaimed",
    };
    for (ok_names) |name| {
        if (std.ascii.eqlIgnoreCase(status, name)) return .success;
    }
    const warn_names = [_][]const u8{
        "in_progress", "stale",    "waiting",  "warn",      "warning",
        "modified",    "unpushed", "ahead",    "paused",    "unknown",
        "held",        "dirty",    "deferred", "timed_out",
    };
    for (warn_names) |name| {
        if (std.ascii.eqlIgnoreCase(status, name)) return .warning;
    }
    const danger_names = [_][]const u8{
        "failed",    "fail",    "error",    "refused", "blocked",
        "divergent", "missing", "conflict", "denied",  "corrupt",
        "abandoned", "removed", "no",       "ended",   "quarantined",
    };
    for (danger_names) |name| {
        if (std.ascii.eqlIgnoreCase(status, name)) return .danger;
    }
    const info_names = [_][]const u8{
        "open", "running", "prepared", "default",
    };
    for (info_names) |name| {
        if (std.ascii.eqlIgnoreCase(status, name)) return .info;
    }
    return .muted;
}
