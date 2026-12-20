const std = @import("std");
const testing = std.testing;

pub const IndexSet = @import("accy_axis").IndexSet;

pub const Input = struct {
    indices: []const u8,
    index_set: IndexSet,
    dims: []const u64,
};

pub const Equation = struct {
    allocator: std.mem.Allocator,
    inputs: []Input,
    output: []const u8,
    output_set: IndexSet,
    index_set: IndexSet,
    dimensions: [256]u64,

    pub fn deinit(self: *Equation) void {
        self.allocator.free(self.output);
        freeInputs(self.allocator, self.inputs);
        self.allocator.free(self.inputs);
        self.* = undefined;
    }

    pub fn dimension(self: *const Equation, index: u8) u64 {
        std.debug.assert(self.index_set.contains(index));
        return self.dimensions[index];
    }

    pub fn elementCount(self: *const Equation, indices: IndexSet) u128 {
        var product: u128 = 1;
        for (indices.words, 0..) |initial_word, word_index| {
            var word = initial_word;
            while (word != 0) {
                const bit: usize = @intCast(@ctz(word));
                const index: u8 = @intCast(word_index * 64 + bit);
                product = saturatingMul(product, self.dimension(index));
                word &= word - 1;
            }
        }
        return product;
    }

    pub fn inputSet(self: *const Equation, input_mask: u64) IndexSet {
        var set: IndexSet = .{};
        for (self.inputs, 0..) |input, index| {
            if ((input_mask & (@as(u64, 1) << @intCast(index))) == 0) continue;
            set = set.unioned(input.index_set);
        }
        return set;
    }
};

const ReadError = error{
    MissingArrow,
    MultipleArrows,
    EmptyInputList,
    InvalidIndex,
    RepeatedInputIndex,
    RepeatedOutputIndex,
    OutputIndexMissing,
    ArityMismatch,
    RankMismatch,
    DimensionMismatch,
    TooManyInputs,
};

pub const ParseError = ReadError || std.mem.Allocator.Error;

pub const ParseBounds = struct {
    allocation_capacity: u64 = 0,
    structural_visits: u64 = 0,

    const Error = error{WorkOverflow};

    fn add(a: u64, b: u64) Error!u64 {
        return std.math.add(u64, a, b) catch return error.WorkOverflow;
    }

    fn multiply(a: u64, b: u64) Error!u64 {
        return std.math.mul(u64, a, b) catch return error.WorkOverflow;
    }

    fn slice(comptime T: type, count: usize) Error!u64 {
        if (count == 0) return 0;
        return add(try multiply(@sizeOf(T), count), @alignOf(T) - 1);
    }
};

pub fn parseBounds(equation_bytes: usize, input_count: usize) ParseBounds.Error!ParseBounds {
    var bounds: ParseBounds = .{
        .structural_visits = try ParseBounds.add(1, try ParseBounds.multiply(16, equation_bytes)),
    };
    if (input_count > 63) return bounds;
    const labels = @min(equation_bytes, max_labels);
    const label_storage = try ParseBounds.slice(u8, labels);
    const input_storage = try ParseBounds.add(label_storage, try ParseBounds.slice(u64, labels));
    bounds.allocation_capacity = try ParseBounds.add(
        try ParseBounds.slice(Input, input_count),
        try ParseBounds.add(try ParseBounds.multiply(input_count, input_storage), label_storage),
    );
    bounds.structural_visits = try ParseBounds.add(bounds.structural_visits, try ParseBounds.add(
        try ParseBounds.multiply(4, bounds.allocation_capacity),
        16 * (input_count + 1),
    ));
    return bounds;
}

pub const max_labels = blk: {
    @setEvalBranchQuota(4096);
    var count: usize = 0;
    for (0..256) |i| {
        if (validIndex(@intCast(i))) count += 1;
    }
    break :blk count;
};

const Labels = struct {
    set: IndexSet = .{},
    buffer: [max_labels]u8 = undefined,
    len: usize = 0,

    fn read(labels: *Labels, term: []const u8, inputs: ?*const IndexSet) ReadError!void {
        labels.set = .{};
        labels.len = 0;
        for (term) |index| {
            if (isSpace(index)) continue;
            if (!validIndex(index)) return error.InvalidIndex;
            if (!labels.set.insert(index)) {
                return if (inputs == null) error.RepeatedInputIndex else error.RepeatedOutputIndex;
            }
            if (inputs) |known| {
                if (!known.contains(index)) return error.OutputIndexMissing;
            }
            labels.buffer[labels.len] = index;
            labels.len += 1;
        }
    }

    fn indices(self: *const Labels) []const u8 {
        return self.buffer[0..self.len];
    }
};

pub const Reader = struct {
    terms: std.mem.SplitIterator(u8, .scalar),
    result: []const u8,
    labels: Labels,
    remaining: usize,
    index_set: IndexSet = .{},
    dimensions: [256]u64 = undefined,

    pub fn begin(self: *Reader, equation: []const u8, input_count: usize) ReadError!void {
        const arrow = findArrow(equation) orelse return error.MissingArrow;
        const rhs = equation[arrow + 2 ..];
        if (findArrow(rhs) != null) return error.MultipleArrows;
        if (input_count > 63) return error.TooManyInputs;
        self.terms = std.mem.splitScalar(u8, equation[0..arrow], ',');
        self.result = rhs;
        self.remaining = input_count;
        self.index_set = .{};
    }

    pub fn input(self: *Reader, shape: anytype) ReadError!void {
        if (self.remaining == 0) return error.ArityMismatch;
        const term = self.terms.next() orelse return error.ArityMismatch;
        const labels = &self.labels;
        try labels.read(term, null);
        if (labels.len != shape.len) return error.RankMismatch;
        for (labels.indices(), shape) |index, extent| {
            const dim = std.math.cast(u64, extent) orelse return error.DimensionMismatch;
            if (self.index_set.insert(index)) {
                self.dimensions[index] = dim;
            } else if (self.dimensions[index] != dim) return error.DimensionMismatch;
        }
        self.remaining -= 1;
    }

    pub fn output(self: *Reader) ReadError![]const u8 {
        if (self.remaining != 0 or self.terms.next() != null) return error.ArityMismatch;
        try self.labels.read(self.result, &self.index_set);
        return self.labels.indices();
    }
};

pub fn parse(
    allocator: std.mem.Allocator,
    equation: []const u8,
    input_shapes: []const []const u64,
) ParseError!Equation {
    var reader: Reader = undefined;
    try reader.begin(equation, input_shapes.len);
    var inputs: []Input = &.{};
    errdefer allocator.free(inputs);
    var written: usize = 0;
    errdefer freeInputs(allocator, inputs[0..written]);
    for (input_shapes) |shape| {
        try reader.input(shape);
        if (written == 0) inputs = try allocator.alloc(Input, input_shapes.len);
        const indices = try allocator.dupe(u8, reader.labels.indices());
        errdefer allocator.free(indices);
        inputs[written] = .{
            .indices = indices,
            .index_set = reader.labels.set,
            .dims = try allocator.dupe(u64, shape),
        };
        written += 1;
    }
    const output = try reader.output();
    return .{
        .allocator = allocator,
        .inputs = inputs,
        .output = try allocator.dupe(u8, output),
        .output_set = reader.labels.set,
        .index_set = reader.index_set,
        .dimensions = reader.dimensions,
    };
}

fn freeInputs(allocator: std.mem.Allocator, inputs: []const Input) void {
    var i = inputs.len;
    while (i > 0) {
        i -= 1;
        allocator.free(inputs[i].dims);
        allocator.free(inputs[i].indices);
    }
}

fn findArrow(equation: []const u8) ?usize {
    return std.mem.indexOf(u8, equation, "->");
}

fn validIndex(index: u8) bool {
    return std.ascii.isAlphanumeric(index);
}

fn isSpace(index: u8) bool {
    return switch (index) {
        ' ', '\n', '\r', '\t' => true,
        else => false,
    };
}

fn saturatingMul(lhs: u128, rhs: u64) u128 {
    if (lhs == 0 or rhs == 0) return 0;
    const rhs_wide: u128 = rhs;
    const max = std.math.maxInt(u128);
    if (lhs > max / rhs_wide) return max;
    return lhs * rhs_wide;
}

fn expectSetContains(set: IndexSet, indices: []const u8) !void {
    for (indices) |index| try testing.expect(set.contains(index));
    try testing.expectEqual(@as(u32, @intCast(indices.len)), set.count());
}

fn parseStorageWitness(text: []const u8, shapes: []const []const u64) !void {
    const bound = try parseBounds(text.len, shapes.len);
    const bytes = try testing.allocator.alloc(u8, @intCast(bound.allocation_capacity));
    defer testing.allocator.free(bytes);
    var buffer = std.heap.FixedBufferAllocator.init(bytes);
    const base = buffer.allocator();
    const vtable: std.mem.Allocator.VTable = .{
        .alloc = base.vtable.alloc,
        .resize = std.mem.Allocator.noResize,
        .remap = std.mem.Allocator.noRemap,
        .free = std.mem.Allocator.noFree,
    };
    const allocator: std.mem.Allocator = .{ .ptr = base.ptr, .vtable = &vtable };
    var expected = parse(testing.allocator, text, shapes) catch |err| {
        try testing.expectError(err, parse(allocator, text, shapes));
        try testing.expect(buffer.end_index <= bound.allocation_capacity);
        return;
    };
    defer expected.deinit();
    var actual = try parse(allocator, text, shapes);
    defer actual.deinit();
    try testing.expectEqualDeep(expected.inputs, actual.inputs);
    try testing.expectEqualSlices(u8, expected.output, actual.output);
    try testing.expectEqual(expected.index_set, actual.index_set);
    try testing.expectEqual(expected.output_set, actual.output_set);
    for (0..256) |label| {
        if (actual.index_set.contains(@intCast(label))) {
            try testing.expectEqual(expected.dimensions[label], actual.dimensions[label]);
        }
    }
    try testing.expect(buffer.end_index <= bound.allocation_capacity);
}

fn parseAllocationWitness(allocator: std.mem.Allocator) !void {
    const labels = "abcdefghi";
    const dims: [labels.len]u64 = @splat(2);
    const shapes: [9][]const u64 = @splat(&dims);
    const text = "abcdefghi,abcdefghi,abcdefghi,abcdefghi,abcdefghi," ++
        "abcdefghi,abcdefghi,abcdefghi,abcdefghi->abcdefghi";
    var equation = try parse(allocator, text, &shapes);
    defer equation.deinit();
    try testing.expectEqualSlices(u8, labels, equation.output);
}
