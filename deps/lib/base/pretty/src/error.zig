const std = @import("std");
const pretty = @import("pretty");
const types = @import("types.zig");

const ErrorTextOptions = types.ErrorTextOptions;

pub fn docAlloc(
    builder: pretty.Builder,
    prefix: []const u8,
    text: []const u8,
    prefix_style: pretty.Style,
) !pretty.Doc {
    var parts: std.ArrayListUnmanaged(pretty.Doc) = .empty;
    try parts.append(builder.allocator, try builder.styledText(prefix_style, prefix));
    try parts.append(builder.allocator, try builder.punct(":"));
    if (text.len > 0) {
        try parts.append(builder.allocator, builder.text(" "));
        try parts.append(builder.allocator, try builder.nest(prefix.len + 2, try builder.words(text)));
    }
    try parts.append(builder.allocator, pretty.hardline);
    return try builder.concat(parts.items);
}

fn renderErrorTextAlloc(allocator: std.mem.Allocator, prefix: []const u8, text: []const u8, options: ErrorTextOptions) ![]u8 {
    var arena_state = std.heap.ArenaAllocator.init(allocator);
    defer arena_state.deinit();

    const builder = pretty.Builder.init(arena_state.allocator());
    const doc = try docAlloc(builder, prefix, text, options.prefix_style);
    return try pretty.renderAlloc(allocator, doc, options.layout);
}
