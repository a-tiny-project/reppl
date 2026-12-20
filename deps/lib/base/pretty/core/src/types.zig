pub const default_width: usize = 80;

pub const Rgb = struct {
    r: u8,
    g: u8,
    b: u8,

    pub fn fromRgba(rgba: u32) Rgb {
        return .{
            .r = @truncate(rgba >> 24),
            .g = @truncate(rgba >> 16),
            .b = @truncate(rgba >> 8),
        };
    }
};

pub const StyleSpec = struct {
    fg: ?Rgb = null,
    bold: bool = false,
    dim: bool = false,

    pub fn isEmpty(self: StyleSpec) bool {
        return self.fg == null and !self.bold and !self.dim;
    }
};

pub const style_count = @typeInfo(Style).@"enum".field_names.len;

pub const Palette = struct {
    styles: [style_count]StyleSpec = @splat(.{}),

    pub fn spec(self: *const Palette, style: Style) StyleSpec {
        return self.styles[@backingInt(style)];
    }
};

pub const LayoutOptions = struct {
    width: usize = default_width,
    indent_step: usize = 2,
    color: ColorMode = .none,
    palette: ?*const Palette = null,
    hyperlinks: bool = false,
};

pub const ColorMode = enum {
    none,
    ansi,
    truecolor,
};

pub const Style = enum {
    plain,
    title,
    keyword,
    name,
    value,
    string,
    number,
    type_name,
    attribute,
    block_label,
    source,
    punctuation,
    muted,
    accent,
    warning,
    danger,
    success,
    info,
    label,
    faint,
};

pub const Doc = union(enum) {
    empty,
    text: []const u8,
    concat: []const Doc,
    line: []const u8,
    hardline,
    nest: Nested,
    group: *const Doc,
    styled: Styled,
    link: Link,
};

pub const Nested = struct {
    amount: usize,
    doc: *const Doc,
};

pub const Styled = struct {
    style: Style,
    doc: *const Doc,
};

pub const Link = struct {
    url: []const u8,
    doc: *const Doc,
};

pub const WriteState = struct {
    column: usize = 0,
    indent: usize = 0,
};

pub const softline: Doc = .{ .line = " " };
pub const softbreak: Doc = .{ .line = "" };
pub const hardline: Doc = .hardline;

pub const Workspace = struct {
    bytes: []u8,
    max_depth: u32,
    in_use: bool = false,
    last_failure: ?RenderFailure = null,
};

pub const RenderLimit = enum {
    render_depth,
    workspace_depth,
    workspace_bytes,
    workspace_alignment,
    workspace_use,
};

pub const DocContext = enum { offending_child, root, reconstructed_root };

pub const RenderFailure = struct {
    limit: RenderLimit,
    value: u64,
    use: u64,
    request: u64,
    reached_depth: ?u64 = null,
    storage: ?struct { capacity: u64, required: u64, deficit: u64 } = null,
    doc: Doc,
    context: DocContext = .root,
    supplied_workspace: bool,
};
