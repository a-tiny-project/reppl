const std = @import("std");
const types = @import("types.zig");

const Doc = types.Doc;
const Style = types.Style;
const hardline = types.hardline;
const softline = types.softline;

pub const Builder = struct {
    allocator: std.mem.Allocator,

    pub fn init(allocator: std.mem.Allocator) Builder {
        return .{ .allocator = allocator };
    }

    pub fn empty(_: Builder) Doc {
        return .empty;
    }

    pub fn text(_: Builder, bytes: []const u8) Doc {
        if (bytes.len == 0) return .empty;
        return .{ .text = bytes };
    }

    pub fn textFmt(
        self: Builder,
        comptime fmt: []const u8,
        args: anytype,
    ) std.mem.Allocator.Error!Doc {
        return .{ .text = try std.fmt.allocPrint(self.allocator, fmt, args) };
    }

    pub fn spaces(
        self: Builder,
        amount: usize,
    ) std.mem.Allocator.Error!Doc {
        if (amount == 0) return self.empty();
        const bytes = try self.allocator.alloc(u8, amount);
        @memset(bytes, ' ');
        return self.text(bytes);
    }

    pub fn concat(
        self: Builder,
        parts: []const Doc,
    ) std.mem.Allocator.Error!Doc {
        if (parts.len == 0) return .empty;
        if (parts.len == 1) return parts[0];
        return .{ .concat = try self.allocator.dupe(Doc, parts) };
    }

    pub fn nest(
        self: Builder,
        amount: usize,
        doc: Doc,
    ) std.mem.Allocator.Error!Doc {
        if (amount == 0) return doc;
        const owned = try self.allocator.create(Doc);
        owned.* = doc;
        return .{ .nest = .{ .amount = amount, .doc = owned } };
    }

    pub fn group(
        self: Builder,
        doc: Doc,
    ) std.mem.Allocator.Error!Doc {
        const owned = try self.allocator.create(Doc);
        owned.* = doc;
        return .{ .group = owned };
    }

    pub fn style(
        self: Builder,
        style_kind: Style,
        doc: Doc,
    ) std.mem.Allocator.Error!Doc {
        if (style_kind == .plain) return doc;
        const owned = try self.allocator.create(Doc);
        owned.* = doc;
        return .{ .styled = .{ .style = style_kind, .doc = owned } };
    }

    pub fn styledText(
        self: Builder,
        style_kind: Style,
        bytes: []const u8,
    ) std.mem.Allocator.Error!Doc {
        return try self.style(style_kind, self.text(bytes));
    }

    pub fn styledFmt(
        self: Builder,
        style_kind: Style,
        comptime fmt: []const u8,
        args: anytype,
    ) std.mem.Allocator.Error!Doc {
        return try self.style(style_kind, try self.textFmt(fmt, args));
    }

    pub fn link(
        self: Builder,
        url: []const u8,
        doc: Doc,
    ) std.mem.Allocator.Error!Doc {
        if (url.len == 0) return doc;
        const owned = try self.allocator.create(Doc);
        owned.* = doc;
        return .{ .link = .{ .url = url, .doc = owned } };
    }

    pub fn styledLink(
        self: Builder,
        style_kind: Style,
        url: []const u8,
        bytes: []const u8,
    ) std.mem.Allocator.Error!Doc {
        return try self.link(url, try self.styledText(style_kind, bytes));
    }

    pub fn fileLink(
        self: Builder,
        abs_path: []const u8,
        doc: Doc,
    ) std.mem.Allocator.Error!Doc {
        if (abs_path.len == 0 or abs_path[0] != '/') return doc;
        const url = try fileUrlAlloc(self.allocator, abs_path);
        return try self.link(url, doc);
    }

    pub fn fileUrlAlloc(allocator: std.mem.Allocator, abs_path: []const u8) std.mem.Allocator.Error![]u8 {
        var extra: usize = 0;
        for (abs_path) |byte| {
            if (!isUnreservedPathByte(byte)) extra += 2;
        }
        const prefix = "file://";
        const out = try allocator.alloc(u8, prefix.len + abs_path.len + extra);
        @memcpy(out[0..prefix.len], prefix);
        var pos: usize = prefix.len;
        const hex = "0123456789ABCDEF";
        for (abs_path) |byte| {
            if (isUnreservedPathByte(byte)) {
                out[pos] = byte;
                pos += 1;
            } else {
                out[pos] = '%';
                out[pos + 1] = hex[byte >> 4];
                out[pos + 2] = hex[byte & 0x0f];
                pos += 3;
            }
        }
        std.debug.assert(pos == out.len);
        return out;
    }

    fn isUnreservedPathByte(byte: u8) bool {
        return switch (byte) {
            'A'...'Z', 'a'...'z', '0'...'9', '-', '.', '_', '~', '/' => true,
            else => false,
        };
    }

    pub fn words(
        self: Builder,
        bytes: []const u8,
    ) std.mem.Allocator.Error!Doc {
        var parts: std.ArrayListUnmanaged(Doc) = .empty;
        defer parts.deinit(self.allocator);

        var line_start = true;
        var index: usize = 0;
        while (index < bytes.len) {
            while (index < bytes.len) : (index += 1) {
                switch (bytes[index]) {
                    ' ', '\t', '\r' => {},
                    '\n' => {
                        try parts.append(self.allocator, hardline);
                        line_start = true;
                    },
                    else => break,
                }
            }

            if (index >= bytes.len) break;

            const word_start = index;
            while (index < bytes.len and bytes[index] != ' ' and bytes[index] != '\t' and bytes[index] != '\r' and bytes[index] != '\n') : (index += 1) {}
            const word = self.text(bytes[word_start..index]);

            if (line_start) {
                try parts.append(self.allocator, word);
                line_start = false;
            } else {
                try parts.append(self.allocator, try self.group(try self.concat(&.{
                    softline,
                    word,
                })));
            }
        }

        return try self.concat(parts.items);
    }

    pub fn styledWords(
        self: Builder,
        style_kind: Style,
        bytes: []const u8,
    ) std.mem.Allocator.Error!Doc {
        return try self.style(style_kind, try self.words(bytes));
    }

    pub fn punct(
        self: Builder,
        bytes: []const u8,
    ) std.mem.Allocator.Error!Doc {
        return try self.styledText(.punctuation, bytes);
    }

    pub fn join(
        self: Builder,
        items: []const Doc,
        separator: Doc,
    ) std.mem.Allocator.Error!Doc {
        if (items.len == 0) return self.empty();
        if (items.len == 1) return items[0];

        const parts = try self.allocator.alloc(Doc, items.len * 2 - 1);
        var index: usize = 0;
        for (items, 0..) |item, item_index| {
            if (item_index != 0) {
                parts[index] = separator;
                index += 1;
            }
            parts[index] = item;
            index += 1;
        }
        return .{ .concat = parts };
    }
};
