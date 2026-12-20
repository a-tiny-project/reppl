const std = @import("std");
const signature = @import("../root.zig").signature;
const layout = @import("layout.zig");
const image = @import("image.zig");

pub const RowsError = error{
    DataRowRefused,
};
pub const Error = image.Error || RowsError;

const header_words: u64 = 2;

pub fn rootWord(value_key: []const u8, key: []const u8) Error!u64 {
    if (std.mem.eql(u8, value_key, key)) return 1;
    if (std.mem.eql(u8, try dataOf(value_key), key)) return 1 + header_words;
    return Error.DataRowRefused;
}

pub fn dataOf(value_key: []const u8) Error![]const u8 {
    const root = signature.Root.of(value_key) catch return Error.DataRowRefused;
    if (!root.is(.product) or !scalarsAre(root.children[0])) return Error.DataRowRefused;
    const held = signature.Root.of(root.children[1]) catch return Error.DataRowRefused;
    if (!held.is(.data)) return Error.DataRowRefused;
    return root.children[1];
}

fn scalarsAre(key: []const u8) bool {
    const pair = signature.Root.of(key) catch return false;
    if (!pair.is(.product)) return false;
    const weight = signature.Numeric.of(pair.children[0]) orelse return false;
    const value = signature.Numeric.of(pair.children[1]) orelse return false;
    return weight == .nnreal and value == .real;
}

pub const Row = struct {
    nil: u64,
    cons: u64,
    width: u64,
    path: u64,
    weight: u64,
    child: u64,

    pub fn of(allocator: std.mem.Allocator, key: []const u8) Error!Row {
        const declaration = try layout.Declaration.parse(allocator, key);
        defer declaration.deinit(allocator);
        const selected = declaration.tagsOf(declaration.root);
        const tags = .{ .root = declaration.root, .first = selected.first, .end = selected.end };
        if (tags.root == layout.empty_sort) return Error.DataRowRefused;
        if (tags.end - tags.first != 2) return Error.DataRowRefused;
        const first = declaration.constructors[tags.first];
        const nil_first = first.child_count == 0;
        const nil: u8 = if (nil_first) tags.first else tags.first + 1;
        const cons: u8 = if (nil_first) tags.first + 1 else tags.first;
        const empty = declaration.constructors[nil];
        const held = declaration.constructors[cons];
        if (empty.child_count != 0 or empty.field_lanes != 0) return Error.DataRowRefused;
        if (held.child_count != 1 or held.kids()[0] != tags.root) {
            return Error.DataRowRefused;
        }
        const lanes = try lanesOf(allocator, held.field, held.field_lanes);
        return .{
            .nil = nil,
            .cons = cons,
            .width = held.width,
            .path = 1 + lanes.path,
            .weight = 1 + lanes.weight,
            .child = held.childAt(0),
        };
    }
};

fn lanesOf(allocator: std.mem.Allocator, field: []const u8, expected: u64) Error!struct { path: u64, weight: u64 } {
    const term = try signature.Term.parse(allocator, field);
    defer term.deinit(allocator);
    var path: ?u64 = null;
    var weight: ?u64 = null;
    var lane: u64 = 0;
    var index: usize = 0;
    while (index < term.len) {
        if (term.head(index)) |named| switch (named) {
            .product => {
                index += 1;
                continue;
            },
            .index => {},
            else => return Error.DataRowRefused,
        } else if (term.leaf(index)) |found| switch (found) {
            .nat => {
                if (path != null) return Error.DataRowRefused;
                path = lane;
            },
            .unit => {},
            .bool, .atom => return Error.DataRowRefused,
        } else if (term.real(index)) |domain| switch (domain) {
            .nnreal, .positive => {
                if (weight != null) return Error.DataRowRefused;
                weight = lane;
            },
            else => return Error.DataRowRefused,
        } else return Error.DataRowRefused;
        lane += try signature.lanesOf(allocator, term.text(field, index));
        index += term.nodes[index].span;
    }
    if (lane != expected) return Error.DataRowRefused;
    return .{
        .path = path orelse return Error.DataRowRefused,
        .weight = weight orelse return Error.DataRowRefused,
    };
}

fn nodesOf(words: []const u64) Error![]const u64 {
    if (words.len < 2 or words[0] > words.len - 2) return Error.DataImageMalformed;
    return words[2..][0..@intCast(words[0])];
}

pub fn need(row: *const Row, words: []const u64) Error!u64 {
    const nodes = try nodesOf(words);
    return header_words + 2 * (nodes.len / row.width);
}

pub fn write(row: *const Row, z: u64, m: u64, words: []const u64, out: []u64) Error!u64 {
    const nodes = try nodesOf(words);
    const required = try need(row, words);
    if (out.len < required) {
        return signature.refuse(Error.DataImageTooSmall, out.len, required - out.len);
    }
    out[0] = z;
    out[1] = m;
    var written: u64 = header_words;
    var at = words[1];
    while (true) {
        if (at >= nodes.len) return Error.DataImageMalformed;
        const tag = nodes[@intCast(at)];
        if (tag == row.nil) return written;
        if (tag != row.cons or row.width > nodes.len - at) return Error.DataImageMalformed;
        const record = nodes[@intCast(at)..][0..@intCast(row.width)];
        const child = record[@intCast(row.child)];
        if (child >= at or written + 2 > required) return Error.DataImageMalformed;
        out[@intCast(written)] = record[@intCast(row.path)];
        out[@intCast(written + 1)] = record[@intCast(row.weight)];
        written += 2;
        at = child;
    }
}
