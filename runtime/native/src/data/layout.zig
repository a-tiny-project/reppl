const std = @import("std");
const signature = @import("../root.zig").signature;

pub const LayoutError = error{ DataSortsExceeded, DataChildrenExceeded };
pub const Error = signature.Error || LayoutError;
pub const max_sorts: usize = std.math.maxInt(u8);
pub const max_constructors: usize = std.math.maxInt(u8);
pub const max_children: usize = std.math.maxInt(u8);
pub const empty_sort: u8 = max_sorts;

pub const Constructor = struct {
    field: []const u8,
    field_lanes: u64,
    sort: u8,
    children: []const u8,
    child_count: u8,
    width: u64,

    pub fn kids(self: *const Constructor) []const u8 {
        return self.children;
    }
    pub fn childAt(self: *const Constructor, index: usize) u64 {
        std.debug.assert(index < self.child_count);
        return 1 + self.field_lanes + index;
    }
};

pub const Counts = struct {
    sorts: usize = 0,
    constructors: usize = 0,
    children: usize = 0,
    pub fn bytes(self: Counts) usize {
        return self.constructors * @sizeOf(Constructor) + std.mem.alignForward(usize, self.sorts + 1, @alignOf(Constructor)) + std.mem.alignForward(usize, self.children, @alignOf(Constructor)) + @alignOf(Constructor);
    }
};

pub fn measure(key: []const u8) Error!Counts {
    try signature.externalKey(key);
    const root = try signature.Root.of(key);
    if (!root.is(.data)) return Error.MalformedModule;
    _ = try sortOf(root.children[0]);
    var sorts = try signature.KeyParts.of(root.children[1], "sorts");
    var result: Counts = .{};
    while (try sorts.next()) |sort| {
        if (result.sorts == max_sorts) return signature.refuse(Error.DataSortsExceeded, result.sorts, 1);
        result.sorts += 1;
        var ctors = try signature.KeyParts.of(sort, "sort");
        while (try ctors.next()) |ctor| {
            if (result.constructors == max_constructors) return signature.refuse(Error.DataConstructorsExceeded, result.constructors, 1);
            result.constructors += 1;
            const cell = try signature.Root.of(ctor);
            if (!cell.is(.ctor)) return Error.MalformedModule;
            var kids = try signature.KeyParts.of(cell.children[1], "children");
            var count: usize = 0;
            while (try kids.next()) |kid| {
                if (count == max_children) return signature.refuse(Error.DataChildrenExceeded, count, 1);
                _ = try sortOf(kid);
                count += 1;
            }
            result.children += count;
        }
    }
    return result;
}

pub const Declaration = struct {
    root: u8,
    sorts_key: []const u8,
    sort_count: u8,
    first: []u8,
    constructors: []Constructor,
    children: []u8,
    constructor_count: u8,
    branching: bool,

    pub fn parse(allocator: std.mem.Allocator, key: []const u8) Error!Declaration {
        return parseIn(allocator, key, .linear);
    }
    pub fn parseIn(allocator: std.mem.Allocator, key: []const u8, mode: signature.Mode) Error!Declaration {
        const counts = try measure(key);
        const constructors = try allocator.alloc(Constructor, counts.constructors);
        errdefer allocator.free(constructors);
        const first = try allocator.alloc(u8, std.mem.alignForward(usize, counts.sorts + 1, @alignOf(Constructor)));
        errdefer allocator.free(first);
        const children = try allocator.alloc(u8, std.mem.alignForward(usize, counts.children, @alignOf(Constructor)));
        errdefer allocator.free(children);
        const root = try signature.Root.of(key);
        const selected = try sortOf(root.children[0]);
        var result: Declaration = .{ .root = if (selected < counts.sorts) selected else empty_sort, .sorts_key = root.children[1], .sort_count = @intCast(counts.sorts), .first = first, .constructors = constructors, .children = children, .constructor_count = @intCast(counts.constructors), .branching = false };
        var sorts = try signature.KeyParts.of(result.sorts_key, "sorts");
        var sort: usize = 0;
        var tag: usize = 0;
        var child: usize = 0;
        while (try sorts.next()) |spelled| : (sort += 1) {
            first[sort] = @intCast(tag);
            var ctors = try signature.KeyParts.of(spelled, "sort");
            while (try ctors.next()) |ctor| : (tag += 1) {
                const cell = try signature.Root.of(ctor);
                var kids = try signature.KeyParts.of(cell.children[1], "children");
                const begin = child;
                while (try kids.next()) |kid| : (child += 1) {
                    const index = try sortOf(kid);
                    children[child] = if (index < counts.sorts) index else empty_sort;
                }
                const field = signature.layoutIn(allocator, cell.children[0], mode) catch |err| {
                    signature.widenUncarried(key);
                    return err;
                };
                defer field.deinit(allocator);
                const width = try signature.total(1, try signature.total(field.lanes, child - begin));
                _ = try signature.bytesOf(width);
                constructors[tag] = .{ .field = cell.children[0], .field_lanes = field.lanes, .sort = @intCast(sort), .children = children[begin..child], .child_count = @intCast(child - begin), .width = width };
                result.branching = result.branching or child - begin >= 2;
            }
        }
        first[counts.sorts] = @intCast(tag);
        return result;
    }

    pub fn validate(allocator: std.mem.Allocator, key: []const u8, mode: signature.Mode) Error!void {
        const parsed = try parseIn(allocator, key, mode);
        defer parsed.deinit(allocator);
    }
    pub fn deinit(self: *const Declaration, allocator: std.mem.Allocator) void {
        allocator.free(self.children);
        allocator.free(self.first);
        allocator.free(self.constructors);
    }
    pub fn slice(self: *const Declaration) []const Constructor {
        return self.constructors;
    }
    pub fn tagsOf(self: *const Declaration, sort: u8) struct { first: u8, end: u8 } {
        if (sort >= self.sort_count) return .{ .first = 0, .end = 0 };
        return .{ .first = self.first[sort], .end = self.first[sort + 1] };
    }
    pub fn layerOf(self: *const Declaration, allocator: std.mem.Allocator, sort: u8, child_lanes: []const u64) Error!Layer {
        const tags = self.tagsOf(sort);
        const tag_at = try allocator.alloc(u64, tags.end - tags.first);
        errdefer allocator.free(tag_at);
        const part_at = try allocator.alloc(u64, tags.end - tags.first);
        errdefer allocator.free(part_at);
        var result: Layer = .{ .count = tags.end - tags.first, .tag_at = tag_at, .part_at = part_at, .lanes = 0 };
        for (self.constructors[tags.first..tags.end], 0..) |*constructor, index| {
            if (index + 1 < result.count) {
                result.tag_at[index] = result.lanes;
                result.lanes = try signature.total(result.lanes, 1);
            }
            result.part_at[index] = result.lanes;
            result.lanes = try signature.total(result.lanes, constructor.field_lanes);
            for (constructor.kids()) |kid| {
                if (kid < self.sort_count) result.lanes = try signature.total(result.lanes, child_lanes[kid]);
            }
        }
        return result;
    }
    pub fn widest(self: *const Declaration) u64 {
        var width: u64 = 0;
        for (self.slice()) |constructor| width = @max(width, constructor.width);
        return width;
    }
};

pub const Layer = struct {
    count: u8,
    tag_at: []u64,
    part_at: []u64,
    lanes: u64,
    pub fn deinit(self: *const Layer, allocator: std.mem.Allocator) void {
        allocator.free(self.part_at);
        allocator.free(self.tag_at);
    }
};

fn sortOf(digits: []const u8) Error!u8 {
    if (digits.len == 0 or (digits.len > 1 and digits[0] == '0')) return Error.MalformedModule;
    for (digits) |char| if (!std.ascii.isDigit(char)) return Error.MalformedModule;
    const value = std.fmt.parseUnsigned(u64, digits, 10) catch return empty_sort;
    return if (value >= max_sorts) empty_sort else @intCast(value);
}

fn repeat(comptime text: []const u8, comptime count: usize) []const u8 {
    @setEvalBranchQuota(20_000);
    comptime var result: []const u8 = "";
    inline for (0..count) |_| result = result ++ text;
    return result;
}

const list_real = "data(0,sorts(sort(ctor(unit,children()),ctor(real,children(0)))))";
const tree = "data(0,sorts(sort(ctor(nat,children()),ctor(unit,children(0,0)))))";
