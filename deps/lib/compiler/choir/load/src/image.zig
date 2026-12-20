const std = @import("std");
const artifact = @import("artifact/root.zig");
const tldr_image = @import("tldr_image");

pub const Handle = tldr_image.Handle;

pub const Line = struct {
    function: u32,
    offset: u32,
    file: []const u8,
    line: u32,
    column: u32,
};

pub const Lines = struct {
    rows: []Row = &.{},
    text: []u8 = &.{},

    pub const Row = struct {
        function: u32,
        offset: u32,
        line: u32,
        column: u32,
        file: u32,
        file_len: u32,
    };

    pub fn init(allocator: std.mem.Allocator, lines: []const Line) std.mem.Allocator.Error!Lines {
        if (lines.len == 0) return .{};
        var bytes: usize = 0;
        for (lines, 0..) |line, index| {
            if (index == 0 or lines[index - 1].file.ptr != line.file.ptr) bytes += line.file.len;
        }
        const rows = try allocator.alloc(Row, lines.len);
        errdefer allocator.free(rows);
        const text = try allocator.alloc(u8, bytes);
        var used: u32 = 0;
        for (lines, rows, 0..) |line, *row, index| {
            const shared = index != 0 and lines[index - 1].file.ptr == line.file.ptr;
            if (!shared) {
                @memcpy(text[used..][0..line.file.len], line.file);
                used += @intCast(line.file.len);
            }
            row.* = .{
                .function = line.function,
                .offset = line.offset,
                .line = line.line,
                .column = line.column,
                .file = if (shared) rows[index - 1].file else used - @as(u32, @intCast(line.file.len)),
                .file_len = @intCast(line.file.len),
            };
        }
        return .{ .rows = rows, .text = text };
    }

    pub fn file(self: *const Lines, row: Row) []const u8 {
        return self.text[row.file..][0..row.file_len];
    }

    pub fn deinit(self: *Lines, allocator: std.mem.Allocator) void {
        allocator.free(self.rows);
        allocator.free(self.text);
        self.* = undefined;
    }
};

pub const Metadata = struct {
    handle: Handle,
    signatures: []?artifact.Signature,
    lines: Lines = .{},

    pub fn deinit(self: *Metadata, allocator: std.mem.Allocator) void {
        allocator.free(self.signatures);
        self.lines.deinit(allocator);
        self.* = undefined;
    }
};
