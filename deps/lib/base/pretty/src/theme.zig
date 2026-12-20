const std = @import("std");
const pretty = @import("pretty");
const sys = @import("sys");

pub const LookPolarity = enum {
    paper,
    ink,
};

pub const ColorProfile = struct {
    mode: pretty.ColorMode = .none,
    polarity: ?LookPolarity = null,
    palette: ?*const pretty.Palette = null,
    hyperlinks: bool = false,

    pub fn isColored(self: ColorProfile) bool {
        return self.mode != .none;
    }
};

pub const LookRoles = struct {
    dim: u32,
    muted: u32,
    faint: u32,
    attention: u32,
    added: u32,
    warning: u32,
    note: u32,
    keyword: u32,
    type: u32,
    function: u32,
    property: u32,
    string: u32,
    number: u32,
    punctuation: u32,
};

pub const paper_roles: LookRoles = .{
    .dim = 0x5a554bff,
    .muted = 0x6f6a5fff,
    .faint = 0xbdb7aaff,
    .attention = 0xcc241dff,
    .added = 0x79740eff,
    .warning = 0x8d5e14ff,
    .note = 0x076678ff,
    .keyword = 0x8f3f71ff,
    .type = 0x076678ff,
    .function = 0x3e7354ff,
    .property = 0x5a4a8aff,
    .string = 0x6f6a0eff,
    .number = 0xaf3a03ff,
    .punctuation = 0x5a554bff,
};

pub const ink_roles: LookRoles = .{
    .dim = 0xa8a294ff,
    .muted = 0x958f83ff,
    .faint = 0x565148ff,
    .attention = 0xfb5a40ff,
    .added = 0xb8bb26ff,
    .warning = 0xfabd2fff,
    .note = 0x83a598ff,
    .keyword = 0xd3869bff,
    .type = 0x83a598ff,
    .function = 0x8ec07cff,
    .property = 0xb3a6dcff,
    .string = 0xb8bb26ff,
    .number = 0xfe8019ff,
    .punctuation = 0xa8a294ff,
};

pub fn paletteFromRoles(roles: LookRoles) pretty.Palette {
    var styles: [pretty.style_count]pretty.StyleSpec = @splat(.{});
    styles[@backingInt(pretty.Style.plain)] = .{};
    styles[@backingInt(pretty.Style.title)] = .{ .bold = true };
    styles[@backingInt(pretty.Style.keyword)] = .{ .fg = pretty.Rgb.fromRgba(roles.keyword), .bold = true };
    styles[@backingInt(pretty.Style.name)] = .{ .fg = pretty.Rgb.fromRgba(roles.note) };
    styles[@backingInt(pretty.Style.value)] = .{ .fg = pretty.Rgb.fromRgba(roles.function) };
    styles[@backingInt(pretty.Style.string)] = .{ .fg = pretty.Rgb.fromRgba(roles.string) };
    styles[@backingInt(pretty.Style.number)] = .{ .fg = pretty.Rgb.fromRgba(roles.number) };
    styles[@backingInt(pretty.Style.type_name)] = .{ .fg = pretty.Rgb.fromRgba(roles.type) };
    styles[@backingInt(pretty.Style.attribute)] = .{ .fg = pretty.Rgb.fromRgba(roles.dim) };
    styles[@backingInt(pretty.Style.block_label)] = .{ .fg = pretty.Rgb.fromRgba(roles.property), .bold = true };
    styles[@backingInt(pretty.Style.source)] = .{ .fg = pretty.Rgb.fromRgba(roles.dim) };
    styles[@backingInt(pretty.Style.punctuation)] = .{ .fg = pretty.Rgb.fromRgba(roles.punctuation) };
    styles[@backingInt(pretty.Style.muted)] = .{ .fg = pretty.Rgb.fromRgba(roles.muted) };
    styles[@backingInt(pretty.Style.accent)] = .{ .bold = true };
    styles[@backingInt(pretty.Style.warning)] = .{ .fg = pretty.Rgb.fromRgba(roles.warning), .bold = true };
    styles[@backingInt(pretty.Style.danger)] = .{ .fg = pretty.Rgb.fromRgba(roles.attention), .bold = true };
    styles[@backingInt(pretty.Style.success)] = .{ .fg = pretty.Rgb.fromRgba(roles.added) };
    styles[@backingInt(pretty.Style.info)] = .{ .fg = pretty.Rgb.fromRgba(roles.note) };
    styles[@backingInt(pretty.Style.label)] = .{ .fg = pretty.Rgb.fromRgba(roles.dim) };
    styles[@backingInt(pretty.Style.faint)] = .{ .fg = pretty.Rgb.fromRgba(roles.faint) };
    return .{ .styles = styles };
}

pub const paper_palette: pretty.Palette = paletteFromRoles(paper_roles);
pub const ink_palette: pretty.Palette = paletteFromRoles(ink_roles);

pub fn paletteFor(polarity: LookPolarity) *const pretty.Palette {
    return switch (polarity) {
        .paper => &paper_palette,
        .ink => &ink_palette,
    };
}

pub fn detectProfile(file: std.Io.File) ColorProfile {
    return detectProfileFromEnvironment(
        sys.terminal.isTty(file),
        sys.env.getConstant("NO_COLOR"),
        sys.env.getConstant("CLICOLOR_FORCE"),
        sys.env.getConstant("CLICOLOR"),
        sys.env.getConstant("TERM"),
        sys.env.getConstant("COLORTERM"),
        sys.env.getConstant("TINY_LOOK"),
        sys.env.getConstant("COLORFGBG"),
    );
}

pub fn detectProfileFromEnvironment(
    is_tty: bool,
    no_color: ?[]const u8,
    clicolor_force: ?[]const u8,
    clicolor: ?[]const u8,
    term: ?[]const u8,
    colorterm: ?[]const u8,
    tiny_look: ?[]const u8,
    colorfgbg: ?[]const u8,
) ColorProfile {
    if (no_color != null) return .{};
    const forced = if (clicolor_force) |value|
        value.len > 0 and !std.mem.eql(u8, value, "0")
    else
        false;
    if (!forced) {
        if (clicolor) |value| {
            if (std.mem.eql(u8, value, "0")) return .{};
        }
        if (term) |value| {
            if (std.mem.eql(u8, value, "dumb")) return .{};
        }
        if (!is_tty) return .{};
    }

    const hyperlinks = is_tty and !(if (term) |value| std.mem.eql(u8, value, "dumb") else false);
    const polarity = parseLook(tiny_look) orelse parseColorFgBg(colorfgbg);
    if (isTruecolor(colorterm)) {
        if (polarity) |which| {
            return .{
                .mode = .truecolor,
                .polarity = which,
                .palette = paletteFor(which),
                .hyperlinks = hyperlinks,
            };
        }
    }
    return .{
        .mode = .ansi,
        .polarity = polarity,
        .palette = null,
        .hyperlinks = hyperlinks,
    };
}

pub fn parseLook(value: ?[]const u8) ?LookPolarity {
    const raw = value orelse return null;
    const trimmed = std.mem.trim(u8, raw, " \t\r\n");
    if (std.ascii.eqlIgnoreCase(trimmed, "paper") or std.ascii.eqlIgnoreCase(trimmed, "light")) {
        return .paper;
    }
    if (std.ascii.eqlIgnoreCase(trimmed, "ink") or std.ascii.eqlIgnoreCase(trimmed, "dark")) {
        return .ink;
    }
    return null;
}

pub fn parseColorFgBg(value: ?[]const u8) ?LookPolarity {
    const raw = value orelse return null;
    const sep = std.mem.lastIndexOfScalar(u8, raw, ';') orelse return null;
    const bg_text = std.mem.trim(u8, raw[sep + 1 ..], " \t\r\n");
    const bg = std.fmt.parseUnsigned(u8, bg_text, 10) catch return null;
    return switch (bg) {
        7, 15 => .paper,
        0...6, 8 => .ink,
        else => null,
    };
}

pub fn isTruecolor(colorterm: ?[]const u8) bool {
    const raw = colorterm orelse return false;
    return std.ascii.eqlIgnoreCase(raw, "truecolor") or std.ascii.eqlIgnoreCase(raw, "24bit");
}
