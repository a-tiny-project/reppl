const std = @import("std");
const choir = @import("choir");
const gpu = @import("gpu");
const philox = @import("philox");
const choir_root = @import("accy_choir");
const population_fixture = @import("population.zig");
const executable = @import("../executable/root.zig");

const semantic = choir_root.semantic;
const population = choir_root.population;
const draw = choir_root.draw;
const address = philox.address;
const testing = std.testing;

const site_ancestor: u32 = 0;
const site_seat: u32 = 1;
const max_items: u64 = 1 << 16;
const max_lanes: u64 = 1 << 32;

fn addressLayout() !address.Layout {
    const occurrence = [_]u64{max_items};
    return switch (address.plan(.{
        .invocations = 1,
        .sites = 2,
        .occurrence = &occurrence,
        .particles = max_lanes,
        .words = 2,
    })) {
        .layout => |value| value,
        .exceeded => error.TestUnexpectedResult,
    };
}

pub const Model = struct {
    strength: f32 = 1.0,
    discount: f32 = 0.25,
    prior_variance: f64 = 4.0,
    likelihood_variance: f64 = 1.0,

    fn predictive(self: Model, count: usize) [3]f64 {
        const precision = 1.0 / self.prior_variance +
            @as(f64, @floatFromInt(count)) / self.likelihood_variance;
        const variance = 1.0 / precision + self.likelihood_variance;
        return .{
            1.0 / (self.likelihood_variance * precision),
            1.0 / (2.0 * variance * std.math.ln2),
            -0.5 * std.math.log2(std.math.tau * variance),
        };
    }
};

const Value = *choir_root.ir.Value;

const ItemInputs = struct {
    counts: Value,
    sums: Value,
    tables: Value,
    prior: Value,
    key0: Value,
    key1: Value,
    item: Value,
    value: Value,
    alpha: Value,
    beta: Value,
    gamma: Value,
};

const ItemResults = struct {
    counts: Value,
    sums: Value,
    tables: Value,
    log2_weights: Value,
    seats: Value,
    seated_counts: Value,
    seated_sums: Value,
    refused: Value,
    failed: Value,
    ancestors: Value,
    prefix: Value,
    extinct: Value,
    largest: Value,
    total: Value,
};

const SeatWeight = struct {
    tables: Value,
    fresh: Value,
    discount: Value,

    fn at(context: *const anyopaque, body: *const population.Rows, count: Value, step: Value) !Value {
        const self: *const SeatWeight = @ptrCast(@alignCast(context));
        const f = body.function;
        return f.select(
            try body.compareLanes(step, self.tables, .eq),
            self.fresh,
            try f.sub(try f.convert(count, try body.laneType(.f32), .f32), self.discount),
        );
    }
};

fn buildItem(
    builder: *semantic.Builder,
    lanes: i64,
    capacity: i64,
    items: i64,
    model: Model,
) !void {
    const rows_u32 = try builder.tensor(.u32, &.{ lanes, capacity });
    const rows_f32 = try builder.tensor(.f32, &.{ lanes, capacity });
    const lane_u64 = try builder.tensor(.u64, &.{lanes});
    const lane_u32 = try builder.tensor(.u32, &.{lanes});
    const lane_f32 = try builder.tensor(.f32, &.{lanes});
    const scalar_u32 = try builder.tensor(.u32, &.{});
    const scalar_f32 = try builder.tensor(.f32, &.{});
    const scalar_f64 = try builder.tensor(.f64, &.{});
    if (items > max_items) return error.ItemExtent;
    const table_f64 = try builder.tensor(.f64, &.{items + 1});
    var function = try builder.beginFunction(
        "filter_item",
        &.{
            rows_u32,   rows_f32,  lane_u64,  lane_f32,  scalar_u32, scalar_u32, scalar_u32,
            scalar_f32, table_f64, table_f64, table_f64,
        },
        &.{
            rows_u32,   rows_f32, lane_u64, lane_f32,   lane_u64,   lane_u32,   lane_f32, scalar_u32,
            scalar_u32, lane_u64, lane_u64, scalar_u32, scalar_f32, scalar_f64,
        },
    );
    const results = try emitItem(builder, &function, lanes, capacity, model, .{
        .counts = function.parameter(0),
        .sums = function.parameter(1),
        .tables = function.parameter(2),
        .prior = function.parameter(3),
        .key0 = function.parameter(4),
        .key1 = function.parameter(5),
        .item = function.parameter(6),
        .value = function.parameter(7),
        .alpha = function.parameter(8),
        .beta = function.parameter(9),
        .gamma = function.parameter(10),
    });
    try function.return_(&.{
        results.counts,  results.sums,          results.tables,      results.log2_weights,
        results.seats,   results.seated_counts, results.seated_sums, results.refused,
        results.failed,  results.ancestors,     results.prefix,      results.extinct,
        results.largest, results.total,
    });
    try function.finish();
}

fn buildRun(
    builder: *semantic.Builder,
    lanes: i64,
    capacity: i64,
    items: i64,
    model: Model,
) !void {
    const rows_u32 = try builder.tensor(.u32, &.{ lanes, capacity });
    const rows_f32 = try builder.tensor(.f32, &.{ lanes, capacity });
    const lane_u64 = try builder.tensor(.u64, &.{lanes});
    const lane_f32 = try builder.tensor(.f32, &.{lanes});
    const scalar_u32 = try builder.tensor(.u32, &.{});
    const per_item_u32 = try builder.tensor(.u32, &.{items});
    const per_item_f32 = try builder.tensor(.f32, &.{items});
    const per_item_f64 = try builder.tensor(.f64, &.{items});
    if (items > max_items) return error.ItemExtent;
    const table_f64 = try builder.tensor(.f64, &.{items + 1});
    var function = try builder.beginFunction(
        "filter_run",
        &.{
            rows_u32,     rows_f32,     lane_u64,  lane_f32,  scalar_u32, scalar_u32,
            per_item_u32, per_item_f32, table_f64, table_f64, table_f64,
        },
        &.{
            rows_u32,     rows_f32,     lane_u64,     lane_f32,     per_item_f32,
            per_item_f64, per_item_u32, per_item_u32, per_item_u32,
        },
    );
    var outer = try function.beginIterate(&.{
        function.parameter(0),
        function.parameter(1),
        function.parameter(2),
        function.parameter(3),
    }, .{
        .xs = &.{
            function.parameter(6),
            function.parameter(7),
        },
        .ys = &.{ per_item_f32, per_item_f64, per_item_u32, per_item_u32, per_item_u32 },
        .reverse = false,
    }, items);
    const results = try emitItem(builder, outer.inner(), lanes, capacity, model, .{
        .counts = outer.carry(0),
        .sums = outer.carry(1),
        .tables = outer.carry(2),
        .prior = outer.carry(3),
        .key0 = function.parameter(4),
        .key1 = function.parameter(5),
        .item = outer.row(0),
        .value = outer.row(1),
        .alpha = function.parameter(8),
        .beta = function.parameter(9),
        .gamma = function.parameter(10),
    });
    const active = try outer.inner().constant(try builder.tensor(.i1, &.{}), &.{1});
    try outer.yield_(
        active,
        &.{ results.counts, results.sums, results.tables, results.log2_weights },
        &.{ results.largest, results.total, results.refused, results.failed, results.extinct },
    );
    try function.return_(&.{
        outer.result(0), outer.result(1), outer.result(2), outer.result(3), outer.result(4),
        outer.result(5), outer.result(6), outer.result(7), outer.result(8),
    });
    try function.finish();
}

fn emitItem(
    builder: *semantic.Builder,
    f: *semantic.FunctionBuilder,
    lanes: i64,
    capacity: i64,
    model: Model,
    in: ItemInputs,
) !ItemResults {
    const rows_u32 = try builder.tensor(.u32, &.{ lanes, capacity });
    const rows_f32 = try builder.tensor(.f32, &.{ lanes, capacity });
    const lane_u64 = try builder.tensor(.u64, &.{lanes});
    const lane_u32 = try builder.tensor(.u32, &.{lanes});
    const lane_f32 = try builder.tensor(.f32, &.{lanes});
    const scalar_u32 = try builder.tensor(.u32, &.{});
    const scalar_f32 = try builder.tensor(.f32, &.{});
    const scalar_f64 = try builder.tensor(.f64, &.{});
    const lane_dims = [_]i64{lanes};
    const lane_of = struct {
        fn at(fb: *semantic.FunctionBuilder, value: *choir_root.ir.Value, ty: choir_root.ir.Type, dims: []const i64) !*choir_root.ir.Value {
            return fb.broadcast(value, ty, dims);
        }
    }.at;

    const layout = try addressLayout();
    const draws: draw.Draws = .{ .builder = builder, .function = f, .dims = &lane_dims };
    const key: [2]*choir_root.ir.Value = .{
        try lane_of(f, in.key0, lane_u32, &lane_dims),
        try lane_of(f, in.key1, lane_u32, &lane_dims),
    };
    const occurrence = [_]*choir_root.ir.Value{try lane_of(f, in.item, lane_u32, &lane_dims)};
    const particles = try f.iota(lane_u32, 0);

    const shared = try population.quantizeLog2(builder, f, in.prior, lanes);
    const parent_words = try draws.words(&layout, key, .{
        .invocation = try draws.constant(0),
        .site = try draws.constant(site_ancestor),
        .occurrence = &occurrence,
        .particle = particles,
        .block = try draws.constant(0),
    });
    const flag_lanes = try builder.tensor(.i1, &.{lanes});
    const ancestors = try f.select(
        try f.broadcast(shared.zero, flag_lanes, &lane_dims),
        try f.iota(lane_u64, 0),
        try shared.draw(builder, f, try draws.word64(parent_words[0], parent_words[1]), &lane_dims),
    );
    const counts = try population.gatherRows(f, in.counts, ancestors, rows_u32);
    const sums = try population.gatherRows(f, in.sums, ancestors, rows_f32);
    const tables = try f.gather(in.tables, ancestors, lane_u64, .{ .axis = 0 });

    const seat_rows: population.Rows = .{
        .builder = builder,
        .function = f,
        .batch = &lane_dims,
        .width = capacity + 1,
    };
    const value_rows: population.Rows = .{
        .builder = builder,
        .function = f,
        .batch = &lane_dims,
        .width = capacity,
    };
    const value = in.value;
    const strength = try seat_rows.laneConstant(f32, .f32, model.strength);
    const discount = try seat_rows.laneConstant(f32, .f32, model.discount);
    const stepped_counts = try f.transpose(
        counts,
        try builder.tensor(.u32, &.{ capacity, lanes }),
        &.{ 1, 0 },
    );
    const padded = try f.pad(
        stepped_counts,
        try f.constant(scalar_u32, &@as([4]u8, @bitCast(@as(u32, 0)))),
        try builder.tensor(.u32, &.{ capacity + 1, lanes }),
        &.{ 0, 0 },
        &.{ 1, 0 },
        &.{ 0, 0 },
    );
    const fresh = try f.add(
        try f.mul(discount, try f.convert(tables, lane_f32, .f32)),
        strength,
    );
    const seat_weight: SeatWeight = .{ .tables = tables, .fresh = fresh, .discount = discount };
    const one = try seat_rows.laneConstant(u64, .u64, 1);
    const live = try f.add(tables, one);

    const words = try draws.words(&layout, key, .{
        .invocation = try draws.constant(0),
        .site = try draws.constant(site_seat),
        .occurrence = &occurrence,
        .particle = particles,
        .block = try draws.constant(0),
    });
    const quantized = try seat_rows.quantize(
        .{ .computed = .{
            .rows = padded,
            .dtype = .u32,
            .stepped = true,
            .context = &seat_weight,
            .weight = SeatWeight.at,
        } },
        live,
    );
    const chosen = try quantized.draw(try draws.word64(words[0], words[1]), live);

    const opens = try seat_rows.compareLanes(chosen, tables, .eq);
    const full = try seat_rows.compareLanes(
        tables,
        try seat_rows.laneConstant(u64, .u64, @intCast(capacity)),
        .eq,
    );
    const refused = try f.and_(opens, full);
    const seats = try f.select(
        refused,
        try seat_rows.laneConstant(u64, .u64, @intCast(capacity - 1)),
        chosen,
    );
    const next_tables = try f.select(
        try f.and_(opens, try f.not(full)),
        try f.add(tables, one),
        tables,
    );

    const indexing: choir_root.semantics.Indexing = .{ .axis = 1, .batch_dims = 1 };
    const seated_counts = try f.gather(counts, seats, lane_u32, indexing);
    const seated_sums = try f.gather(sums, seats, lane_f32, indexing);
    const axis_zero: choir_root.semantics.Indexing = .{ .axis = 0 };
    const lane_f64 = try builder.tensor(.f64, &.{lanes});
    const mean_scale = try f.gather(in.alpha, seated_counts, lane_f64, axis_zero);
    const spread_term = try f.gather(in.beta, seated_counts, lane_f64, axis_zero);
    const norm = try f.gather(in.gamma, seated_counts, lane_f64, axis_zero);
    const residual = try f.sub(
        try f.convert(try lane_of(f, value, lane_f32, &lane_dims), lane_f64, .f64),
        try f.mul(mean_scale, try f.convert(seated_sums, lane_f64, .f64)),
    );
    const log2_weights = try f.convert(
        try f.sub(norm, try f.mul(spread_term, try f.mul(residual, residual))),
        lane_f32,
        .f32,
    );

    const next_counts = try population.addOnePerLane(
        &value_rows,
        counts,
        seats,
        try value_rows.laneConstant(u32, .u32, 1),
        .u32,
    );
    const next_sums = try population.addOnePerLane(
        &value_rows,
        sums,
        seats,
        try lane_of(f, value, lane_f32, &lane_dims),
        .f32,
    );

    const none = try f.constant(scalar_u32, &@as([4]u8, @bitCast(@as(u32, 0))));
    const any_refused = try f.reduce(
        try f.select(
            refused,
            try seat_rows.laneConstant(u32, .u32, 1),
            try seat_rows.laneConstant(u32, .u32, 0),
        ),
        none,
        scalar_u32,
        "max",
        &.{0},
    );
    const any_failed = try f.reduce(
        try quantized.failedLane(),
        none,
        scalar_u32,
        "max",
        &.{0},
    );
    const one_flag = try f.constant(scalar_u32, &@as([4]u8, @bitCast(@as(u32, 1))));
    const largest = try f.reduce(
        log2_weights,
        try f.constant(scalar_f32, &@as([4]u8, @bitCast(-std.math.inf(f32)))),
        scalar_f32,
        "max",
        &.{0},
    );
    const running = try f.cumsum(
        try f.convert(
            try f.exp2(try f.sub(log2_weights, try lane_of(f, largest, lane_f32, &lane_dims))),
            lane_f64,
            .f64,
        ),
        lane_f64,
        0,
    );
    const total = try f.reshape(
        try f.slice(running, try builder.tensor(.f64, &.{1}), &.{lanes - 1}, &.{lanes}, &.{1}),
        scalar_f64,
        &.{},
    );
    const lane_limit = try seat_rows.laneConstant(f32, .f32, 0x1p62);
    const fresh_bad = try f.reduce(
        try f.select(
            try f.or_(
                try seat_rows.compareLanes(log2_weights, log2_weights, .ne),
                try seat_rows.compareLanes(log2_weights, lane_limit, .ge),
            ),
            try seat_rows.laneConstant(u32, .u32, 1),
            try seat_rows.laneConstant(u32, .u32, 0),
        ),
        none,
        scalar_u32,
        "max",
        &.{0},
    );
    const bit = try builder.tensor(.i1, &.{});
    const past_extent = try f.compare(
        in.item,
        try f.constant(scalar_u32, &@as([4]u8, @bitCast(@as(u32, @intCast(max_items))))),
        bit,
        .ge,
    );
    const fresh_extinct = try f.compare(
        largest,
        try f.constant(scalar_f32, &@as([4]u8, @bitCast(@as(f32, -0x1p62)))),
        bit,
        .le,
    );
    const any_failed_all = try f.select(
        try f.or_(shared.failed, past_extent),
        one_flag,
        try f.max(any_failed, fresh_bad),
    );
    return .{
        .counts = next_counts,
        .sums = next_sums,
        .tables = next_tables,
        .log2_weights = log2_weights,
        .seats = chosen,
        .seated_counts = seated_counts,
        .seated_sums = seated_sums,
        .refused = any_refused,
        .failed = any_failed_all,
        .ancestors = ancestors,
        .prefix = shared.prefix,
        .extinct = try f.select(try f.or_(shared.zero, fresh_extinct), one_flag, none),
        .largest = largest,
        .total = total,
    };
}

const State = struct {
    lanes: usize,
    capacity: usize,
    counts: []u32,
    sums: []f32,
    tables: []u64,
    log2_weights: []f32,
    seats: []u64,
    seated_counts: []u32,
    seated_sums: []f32,
    ancestors: []u64,

    fn init(allocator: std.mem.Allocator, lanes: usize, capacity: usize) !State {
        const state: State = .{
            .lanes = lanes,
            .capacity = capacity,
            .counts = try allocator.alloc(u32, lanes * capacity),
            .sums = try allocator.alloc(f32, lanes * capacity),
            .tables = try allocator.alloc(u64, lanes),
            .log2_weights = try allocator.alloc(f32, lanes),
            .seats = try allocator.alloc(u64, lanes),
            .seated_counts = try allocator.alloc(u32, lanes),
            .seated_sums = try allocator.alloc(f32, lanes),
            .ancestors = try allocator.alloc(u64, lanes),
        };
        @memset(state.counts, 0);
        @memset(state.sums, 0);
        @memset(state.tables, 0);
        @memset(state.log2_weights, 0);
        return state;
    }

    fn deinit(self: State, allocator: std.mem.Allocator) void {
        allocator.free(self.counts);
        allocator.free(self.sums);
        allocator.free(self.tables);
        allocator.free(self.log2_weights);
        allocator.free(self.seats);
        allocator.free(self.seated_counts);
        allocator.free(self.seated_sums);
        allocator.free(self.ancestors);
    }
};

fn scalarSeat(
    layout: *const address.Layout,
    seed: u64,
    model: Model,
    counts: []const u32,
    tables: u64,
    item: u32,
    lane: u32,
    weights: []f64,
    prefix: []u64,
) u64 {
    @memset(weights, 0);
    for (0..@intCast(tables)) |table| {
        const count: f32 = @floatFromInt(counts[table]);
        weights[table] = count - model.discount;
    }
    const open: f32 = @floatFromInt(tables);
    weights[@intCast(tables)] = open * model.discount + model.strength;
    const live = tables + 1;
    const total = population_fixture.scalarQuantize(weights, live, prefix);
    const occurrence = [_]u32{item};
    const low = address.scalarWord(layout, seed, .{
        .site = site_seat,
        .occurrence = &occurrence,
        .particle = lane,
        .word = 0,
    });
    const high = address.scalarWord(layout, seed, .{
        .site = site_seat,
        .occurrence = &occurrence,
        .particle = lane,
        .word = 1,
    });
    return population_fixture.scalarDraw(prefix, total, (@as(u64, high) << 32) | low, live);
}

fn scalarItem(
    layout: *const address.Layout,
    seed: u64,
    model: Model,
    state: *const State,
    next: *State,
    table: []const [3]f64,
    value: f32,
    item: u32,
    weights: []f64,
    prefix: []u64,
) bool {
    const row = state.capacity;
    var any_refused = false;
    for (0..state.lanes) |lane| {
        const parent: usize = @intCast(state.ancestors[lane]);
        const from_counts = state.counts[parent * row ..][0..row];
        const from_sums = state.sums[parent * row ..][0..row];
        const to_counts = next.counts[lane * row ..][0..row];
        const to_sums = next.sums[lane * row ..][0..row];
        @memcpy(to_counts, from_counts);
        @memcpy(to_sums, from_sums);
        const tables = state.tables[parent];
        const chosen = scalarSeat(layout, seed, model, from_counts, tables, item, @intCast(lane), weights, prefix);
        const opens = chosen == tables;
        const full = tables == row;
        const seat: usize = if (opens and full) row - 1 else @intCast(chosen);
        any_refused = any_refused or (opens and full);
        next.tables[lane] = if (opens and !full) tables + 1 else tables;
        const count = from_counts[seat];
        const sum = from_sums[seat];
        const at = table[count];
        next.seats[lane] = chosen;
        next.seated_counts[lane] = count;
        next.seated_sums[lane] = sum;
        const residual = @as(f64, value) - at[0] * @as(f64, sum);
        next.log2_weights[lane] = @floatCast(at[2] - at[1] * (residual * residual));
        to_counts[seat] = count + 1;
        to_sums[seat] = sum + value;
    }
    return any_refused;
}

fn checkAncestors(prior: []const f32, words_low: []const u32, words_high: []const u32, prefix: []const u64, ancestors: []const u64) !void {
    const total = prefix[prefix.len - 1];
    var previous: u64 = 0;
    var top: f32 = -std.math.inf(f32);
    for (prior) |log2_weight| top = @max(top, log2_weight);
    var mass: f64 = 0;
    for (prior) |log2_weight| mass += std.math.pow(f64, 2.0, @as(f64, log2_weight) - top);
    for (prior, prefix) |log2_weight, bound| {
        try testing.expect(bound >= previous);
        const q = bound - previous;
        previous = bound;
        if (q >= 1 << 30) {
            const share = @as(f64, @floatFromInt(q)) / @as(f64, @floatFromInt(total));
            const exact = std.math.pow(f64, 2.0, @as(f64, log2_weight) - top) / mass;
            try testing.expectApproxEqRel(exact, share, 0x1p-18);
        }
    }
    for (words_low, words_high, ancestors) |low, high, ancestor| {
        const word = (@as(u64, high) << 32) | low;
        const target: u64 = @intCast((@as(u128, word) * total) >> 64);
        const at = std.sort.upperBound(u64, prefix, target, struct {
            fn order(context: u64, item: u64) std.math.Order {
                return std.math.order(context, item);
            }
        }.order);
        try testing.expectEqual(@as(u64, at), ancestor);
    }
}

const Outcome = struct { refused: bool, tables_seen: u64, digest: u64, log_evidence: f64 };

fn runAgainstScalar(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    lanes: i64,
    capacity: i64,
    model: Model,
    seed: u64,
    values: []const f32,
) !Outcome {
    const lane_count: usize = @intCast(lanes);
    const row: usize = @intCast(capacity);
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildItem(&builder, lanes, capacity, @intCast(values.len), model);
    const fragment = try population_fixture.load(allocator, handle, &builder);
    defer fragment.deinit();

    var state = try State.init(allocator, lane_count, row);
    defer state.deinit(allocator);
    var device = try State.init(allocator, lane_count, row);
    defer device.deinit(allocator);
    var scalar = try State.init(allocator, lane_count, row);
    defer scalar.deinit(allocator);
    const alpha = try allocator.alloc(f64, values.len + 1);
    defer allocator.free(alpha);
    const beta = try allocator.alloc(f64, values.len + 1);
    defer allocator.free(beta);
    const gamma = try allocator.alloc(f64, values.len + 1);
    defer allocator.free(gamma);
    const table = try allocator.alloc([3]f64, values.len + 1);
    defer allocator.free(table);
    const weights = try allocator.alloc(f64, row + 1);
    defer allocator.free(weights);
    const prefix = try allocator.alloc(u64, row + 1);
    defer allocator.free(prefix);
    const layout = try addressLayout();
    const key = address.key(seed);

    var outcome: Outcome = .{ .refused = false, .tables_seen = 0, .digest = 0, .log_evidence = 0 };
    var digest = std.hash.Wyhash.init(seed);
    const prefix_out = try allocator.alloc(u64, lane_count);
    defer allocator.free(prefix_out);
    const low_words = try allocator.alloc(u32, lane_count);
    defer allocator.free(low_words);
    const high_words = try allocator.alloc(u32, lane_count);
    defer allocator.free(high_words);
    var device_ns: i128 = 0;
    defer std.debug.print("u11 item {d}x{d}: {d} kernels, {d} ms per item with host copies\n", .{
        lanes,
        capacity,
        fragment.kernelCount(),
        @divTrunc(device_ns, @as(i128, @intCast(values.len)) * 1_000_000),
    });
    for (values, 0..) |value, item| {
        for (table, alpha, beta, gamma, 0..) |*entry, *a, *b, *g, count| {
            entry.* = model.predictive(count);
            a.* = entry[0];
            b.* = entry[1];
            g.* = entry[2];
        }
        var refused: u32 = 0;
        var failed: u32 = 0;
        var extinct: u32 = 0;
        var largest: f32 = 0;
        var total: f64 = 0;
        var outputs = [_][]u8{
            std.mem.sliceAsBytes(device.counts),
            std.mem.sliceAsBytes(device.sums),
            std.mem.sliceAsBytes(device.tables),
            std.mem.sliceAsBytes(device.log2_weights),
            std.mem.sliceAsBytes(device.seats),
            std.mem.sliceAsBytes(device.seated_counts),
            std.mem.sliceAsBytes(device.seated_sums),
            std.mem.asBytes(&refused),
            std.mem.asBytes(&failed),
            std.mem.sliceAsBytes(device.ancestors),
            std.mem.sliceAsBytes(prefix_out),
            std.mem.asBytes(&extinct),
            std.mem.asBytes(&largest),
            std.mem.asBytes(&total),
        };
        const step: u32 = @intCast(item);
        const started = choir.work.parallel.nowNanos(null);
        try population_fixture.run(
            allocator,
            fragment,
            &.{
                std.mem.sliceAsBytes(state.counts),
                std.mem.sliceAsBytes(state.sums),
                std.mem.sliceAsBytes(state.tables),
                std.mem.sliceAsBytes(state.log2_weights),
                std.mem.asBytes(&key[0]),
                std.mem.asBytes(&key[1]),
                std.mem.asBytes(&step),
                std.mem.asBytes(&value),
                std.mem.sliceAsBytes(alpha),
                std.mem.sliceAsBytes(beta),
                std.mem.sliceAsBytes(gamma),
            },
            &outputs,
        );
        device_ns += choir.work.parallel.nowNanos(null) - started;
        @memcpy(state.ancestors, device.ancestors);
        try testing.expectEqual(@as(u32, 0), extinct);
        const item_step: u32 = @intCast(item);
        for (low_words, high_words, 0..) |*low, *high, lane| {
            const occurrence = [_]u32{item_step};
            low.* = address.scalarWord(&layout, seed, .{
                .site = site_ancestor,
                .occurrence = &occurrence,
                .particle = @intCast(lane),
                .word = 0,
            });
            high.* = address.scalarWord(&layout, seed, .{
                .site = site_ancestor,
                .occurrence = &occurrence,
                .particle = @intCast(lane),
                .word = 1,
            });
        }
        try checkAncestors(state.log2_weights, low_words, high_words, prefix_out, device.ancestors);
        const scalar_refused = scalarItem(
            &layout,
            seed,
            model,
            &state,
            &scalar,
            table,
            value,
            step,
            weights,
            prefix,
        );
        try testing.expectEqual(@as(u32, 0), failed);
        try testing.expectEqual(@intFromBool(scalar_refused), refused);
        try testing.expectEqualSlices(u64, scalar.seats, device.seats);
        try testing.expectEqualSlices(u64, scalar.tables, device.tables);
        try testing.expectEqualSlices(u32, scalar.seated_counts, device.seated_counts);
        try testing.expectEqualSlices(u32, scalar.counts, device.counts);
        for (scalar.sums, device.sums) |expected, actual| {
            try testing.expectEqual(@as(u32, @bitCast(expected)), @as(u32, @bitCast(actual)));
        }
        for (scalar.seated_sums, device.seated_sums) |expected, actual| {
            try testing.expectEqual(@as(u32, @bitCast(expected)), @as(u32, @bitCast(actual)));
        }
        for (scalar.log2_weights, device.log2_weights) |expected, actual| {
            try testing.expectEqual(@as(u32, @bitCast(expected)), @as(u32, @bitCast(actual)));
        }
        digest.update(std.mem.sliceAsBytes(device.ancestors));
        digest.update(std.mem.sliceAsBytes(device.seats));
        digest.update(std.mem.sliceAsBytes(device.log2_weights));
        digest.update(std.mem.asBytes(&total));
        outcome.digest = digest.final();
        outcome.log_evidence += @as(f64, largest) * std.math.ln2 +
            @log(total / @as(f64, @floatFromInt(lane_count)));
        outcome.refused = outcome.refused or refused != 0;
        for (device.tables) |tables| outcome.tables_seen = @max(outcome.tables_seen, tables);
        std.mem.swap(State, &state, &device);
    }
    return outcome;
}

fn itemValues(allocator: std.mem.Allocator, items: usize) ![]f32 {
    const values = try allocator.alloc(f32, items);
    var prng = std.Random.DefaultPrng.init(0xd47a);
    const random = prng.random();
    for (values, 0..) |*value, item| {
        const center: f32 = if (item % 2 == 0) -3 else 3;
        value.* = center + random.floatNorm(f32);
    }
    return values;
}

pub fn replayedRun(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    lanes: i64,
    capacity: i64,
    items: usize,
) !void {
    const values = try itemValues(allocator, items);
    defer allocator.free(values);
    const first = try runAgainstScalar(allocator, handle, lanes, capacity, .{}, 0x1234, values);
    try testing.expect(first.tables_seen > 1);
    try testing.expect(!first.refused);
    const other = try runAgainstScalar(allocator, handle, lanes, capacity, .{}, 0x1235, values);
    try testing.expect(first.digest != other.digest);
    const again = try runAgainstScalar(allocator, handle, lanes, capacity, .{}, 0x1234, values);
    try testing.expectEqual(first.digest, again.digest);
}

pub fn capacityRun(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const values = try itemValues(allocator, 24);
    defer allocator.free(values);
    const outcome = try runAgainstScalar(
        allocator,
        handle,
        64,
        2,
        .{ .strength = 8, .discount = 0.5 },
        0x77,
        values,
    );
    try testing.expect(outcome.refused);
    try testing.expectEqual(@as(u64, 2), outcome.tables_seen);
}

fn logPredictive(model: Model, count: usize, sum: f64, value: f64) f64 {
    const precision = 1.0 / model.prior_variance +
        @as(f64, @floatFromInt(count)) / model.likelihood_variance;
    const mean = sum / (model.likelihood_variance * precision);
    const variance = 1.0 / precision + model.likelihood_variance;
    const gap = value - mean;
    return -0.5 * @log(std.math.tau * variance) - gap * gap / (2.0 * variance);
}

fn exactEvidence(
    model: Model,
    values: []const f32,
    item: usize,
    counts: []usize,
    sums: []f64,
    tables: usize,
) f64 {
    if (item == values.len) return 1;
    const mass = @as(f64, @floatFromInt(item)) + model.strength;
    const value: f64 = values[item];
    var total: f64 = 0;
    for (0..tables) |table| {
        const seat = (@as(f64, @floatFromInt(counts[table])) - model.discount) / mass;
        const density = @exp(logPredictive(model, counts[table], sums[table], value));
        counts[table] += 1;
        sums[table] += value;
        total += seat * density * exactEvidence(model, values, item + 1, counts, sums, tables);
        counts[table] -= 1;
        sums[table] -= value;
    }
    const opened = (model.strength + model.discount * @as(f64, @floatFromInt(tables))) / mass;
    const density = @exp(logPredictive(model, 0, 0, value));
    counts[tables] = 1;
    sums[tables] = value;
    total += opened * density * exactEvidence(model, values, item + 1, counts, sums, tables + 1);
    counts[tables] = 0;
    sums[tables] = 0;
    return total;
}

pub fn exactEvidenceRun(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    lanes: i64,
) !void {
    const values = [_]f32{ -2.5, -1.75, 2.25, -3, 1.5, 3.25 };
    const model: Model = .{};
    var counts: [values.len + 1]usize = @splat(0);
    var sums: [values.len + 1]f64 = @splat(0);
    const exact = @log(exactEvidence(model, &values, 0, &counts, &sums, 0));
    const replicates = 16;
    var ratios: [replicates]f64 = undefined;
    for (&ratios, 0..) |*ratio, replicate| {
        const outcome = try runAgainstScalar(
            allocator,
            handle,
            lanes,
            values.len,
            model,
            0xe100 + replicate,
            &values,
        );
        ratio.* = @exp(outcome.log_evidence - exact);
    }
    var mean: f64 = 0;
    for (ratios) |ratio| mean += ratio;
    mean /= replicates;
    var spread: f64 = 0;
    for (ratios) |ratio| spread += (ratio - mean) * (ratio - mean);
    const standard_error = @sqrt(spread / (replicates - 1) / replicates);
    std.debug.print("u11 evidence N={d} over {d} seeds: ratio {d:.5} se {d:.5}\n", .{
        lanes,
        replicates,
        mean,
        standard_error,
    });
    try testing.expect(@abs(mean - 1) <= 4 * standard_error);
    try testing.expect(@abs(mean - 1) <= 0.01);
}

pub fn outcomeRun(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const lanes = 8;
    const capacity = 4;
    const model: Model = .{};
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildItem(&builder, lanes, capacity, 1, model);
    const fragment = try population_fixture.load(allocator, handle, &builder);
    defer fragment.deinit();
    var state = try State.init(allocator, lanes, capacity);
    defer state.deinit(allocator);
    var device = try State.init(allocator, lanes, capacity);
    defer device.deinit(allocator);
    for (state.tables, 0..) |*tables, lane| {
        tables.* = 1;
        state.counts[lane * capacity] = 1;
    }
    const value: f32 = 0.5;
    const key = address.key(0x0c);
    const step: u32 = 0;
    var alpha: [2]f64 = undefined;
    var beta: [2]f64 = undefined;
    var gamma: [2]f64 = undefined;
    for (0..2) |count| {
        const entry = model.predictive(count);
        alpha[count] = entry[0];
        beta[count] = entry[1];
        gamma[count] = entry[2];
    }
    for ([_]struct { weight: f32, extinct: u32, failed: u32 }{
        .{ .weight = -std.math.inf(f32), .extinct = 1, .failed = 0 },
        .{ .weight = std.math.nan(f32), .extinct = 0, .failed = 1 },
    }) |case| {
        @memset(state.log2_weights, case.weight);
        if (std.math.isNan(case.weight)) state.log2_weights[0] = 0;
        var refused: u32 = 9;
        var failed: u32 = 9;
        var extinct: u32 = 9;
        var largest: f32 = 0;
        var total: f64 = 0;
        var prefix: [lanes]u64 = undefined;
        var outputs = [_][]u8{
            std.mem.sliceAsBytes(device.counts),
            std.mem.sliceAsBytes(device.sums),
            std.mem.sliceAsBytes(device.tables),
            std.mem.sliceAsBytes(device.log2_weights),
            std.mem.sliceAsBytes(device.seats),
            std.mem.sliceAsBytes(device.seated_counts),
            std.mem.sliceAsBytes(device.seated_sums),
            std.mem.asBytes(&refused),
            std.mem.asBytes(&failed),
            std.mem.sliceAsBytes(device.ancestors),
            std.mem.sliceAsBytes(&prefix),
            std.mem.asBytes(&extinct),
            std.mem.asBytes(&largest),
            std.mem.asBytes(&total),
        };
        try population_fixture.run(
            allocator,
            fragment,
            &.{
                std.mem.sliceAsBytes(state.counts),
                std.mem.sliceAsBytes(state.sums),
                std.mem.sliceAsBytes(state.tables),
                std.mem.sliceAsBytes(state.log2_weights),
                std.mem.asBytes(&key[0]),
                std.mem.asBytes(&key[1]),
                std.mem.asBytes(&step),
                std.mem.asBytes(&value),
                std.mem.sliceAsBytes(&alpha),
                std.mem.sliceAsBytes(&beta),
                std.mem.sliceAsBytes(&gamma),
            },
            &outputs,
        );
        try testing.expectEqual(case.extinct, extinct);
        try testing.expectEqual(case.failed, failed);
        if (case.extinct == 1) {
            for (device.ancestors, 0..) |ancestor, lane| {
                try testing.expectEqual(@as(u64, lane), ancestor);
            }
        }
    }
}

pub fn census(allocator: std.mem.Allocator, handle: gpu.BackendHandle, lanes: i64, capacity: i64, items: i64) !void {
    const artifact = @import("../artifact/root.zig");
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildItem(&builder, lanes, capacity, items, .{});
    const fragment = try population_fixture.load(allocator, handle, &builder);
    defer fragment.deinit();
    const plan = fragment.artifactPlan();
    var memory = try artifact.createBackendMemoryPlan(allocator, plan);
    defer memory.deinit();
    std.debug.print("u11 census {d}x{d}: {d} kernels, {d} slots, total {d} MB, allocated {d} MB, peak live {d} MB\n", .{
        lanes,
        capacity,
        fragment.kernelCount(),
        plan.slots.len,
        memory.total_static_slot_bytes / 1_000_000,
        memory.allocated_static_bytes / 1_000_000,
        memory.peak_static_live_bytes / 1_000_000,
    });
    for (memory.lifetimes) |lifetime| {
        const bytes = lifetime.byte_size orelse 0;
        if (bytes < 100_000_000) continue;
        const slot = plan.slots[lifetime.slot_id];
        const buffer: i64 = if (memory.assignmentForSlot(lifetime.slot_id)) |assigned|
            @intCast(assigned.allocation_id)
        else
            -1;
        std.debug.print("  slot {d} {s} {any} {any}: {d} MB, buffer {d}, kernels {d}..{d}\n", .{
            lifetime.slot_id,
            @tagName(lifetime.dtype),
            slot.dims,
            lifetime.role,
            bytes / 1_000_000,
            buffer,
            if (lifetime.hasKernelUse()) lifetime.first_kernel_index else 0,
            lifetime.last_kernel_index,
        });
    }
    for (0..fragment.kernelCount()) |index| {
        const summary = try fragment.kernelSummary(index);
        std.debug.print("  kernel {d}: {s}\n", .{ index, summary.entry_name });
    }
}

pub fn panelRun(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    lanes: i64,
    capacity: i64,
    items: usize,
) !void {
    const lane_count: usize = @intCast(lanes);
    const row: usize = @intCast(capacity);
    const model: Model = .{};
    const seed: u64 = 0x90a;
    const values = try itemValues(allocator, items);
    defer allocator.free(values);
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildItem(&builder, lanes, capacity, @intCast(items), model);
    const fragment = try population_fixture.load(allocator, handle, &builder);
    defer fragment.deinit();
    var state = try State.init(allocator, lane_count, row);
    defer state.deinit(allocator);
    var device = try State.init(allocator, lane_count, row);
    defer device.deinit(allocator);
    const prefix_out = try allocator.alloc(u64, lane_count);
    defer allocator.free(prefix_out);
    const alpha = try allocator.alloc(f64, items + 1);
    defer allocator.free(alpha);
    const beta = try allocator.alloc(f64, items + 1);
    defer allocator.free(beta);
    const gamma = try allocator.alloc(f64, items + 1);
    defer allocator.free(gamma);
    const key = address.key(seed);
    for (values, 0..) |value, item| {
        for (alpha, beta, gamma, 0..) |*a, *b, *g, count| {
            const entry = model.predictive(count);
            a.* = entry[0];
            b.* = entry[1];
            g.* = entry[2];
        }
        var refused: u32 = 0;
        var failed: u32 = 0;
        var extinct: u32 = 0;
        var largest: f32 = 0;
        var total: f64 = 0;
        var outputs = [_][]u8{
            std.mem.sliceAsBytes(device.counts),
            std.mem.sliceAsBytes(device.sums),
            std.mem.sliceAsBytes(device.tables),
            std.mem.sliceAsBytes(device.log2_weights),
            std.mem.sliceAsBytes(device.seats),
            std.mem.sliceAsBytes(device.seated_counts),
            std.mem.sliceAsBytes(device.seated_sums),
            std.mem.asBytes(&refused),
            std.mem.asBytes(&failed),
            std.mem.sliceAsBytes(device.ancestors),
            std.mem.sliceAsBytes(prefix_out),
            std.mem.asBytes(&extinct),
            std.mem.asBytes(&largest),
            std.mem.asBytes(&total),
        };
        const step: u32 = @intCast(item);
        const started = choir.work.parallel.nowNanos(null);
        try population_fixture.run(
            allocator,
            fragment,
            &.{
                std.mem.sliceAsBytes(state.counts),
                std.mem.sliceAsBytes(state.sums),
                std.mem.sliceAsBytes(state.tables),
                std.mem.sliceAsBytes(state.log2_weights),
                std.mem.asBytes(&key[0]),
                std.mem.asBytes(&key[1]),
                std.mem.asBytes(&step),
                std.mem.asBytes(&value),
                std.mem.sliceAsBytes(alpha),
                std.mem.sliceAsBytes(beta),
                std.mem.sliceAsBytes(gamma),
            },
            &outputs,
        );
        const ended = choir.work.parallel.nowNanos(null);
        var widest: u64 = 0;
        for (0..lane_count) |lane| {
            var seated: u64 = 0;
            for (device.counts[lane * row ..][0..row]) |count| seated += count;
            try testing.expectEqual(@as(u64, item + 1), seated);
            try testing.expect(device.seats[lane] < device.tables[lane]);
            try testing.expect(device.ancestors[lane] < lane_count);
            widest = @max(widest, device.tables[lane]);
        }
        try testing.expectEqual(@as(u32, 0), failed);
        try testing.expectEqual(@as(u32, 0), extinct);
        try testing.expectEqual(@as(u32, 0), refused);
        std.debug.print("u11 run {d}x{d} item {d}: {d} ms with host copies, tables to {d}, total {d:.1}\n", .{
            lanes,
            capacity,
            item,
            @divTrunc(ended - started, 1_000_000),
            widest,
            total,
        });
        std.mem.swap(State, &state, &device);
    }
}

pub const TraceRequest = struct {
    lanes: i64,
    capacity: i64,
    model: Model,
    seeds: []const u64,
    values: []const f32,
};

pub const TraceRefusal = struct { run: usize, item: usize, lane: usize, ancestor: u64, seat: u64 };

pub const Trace = struct {
    bytes: std.ArrayList(u8) = .empty,
    log_evidence: std.ArrayList(f64) = .empty,
    final_records: std.crypto.hash.sha2.Sha256 = .init(.{}),
    refusal: ?TraceRefusal = null,

    pub fn deinit(self: *Trace, allocator: std.mem.Allocator) void {
        self.bytes.deinit(allocator);
        self.log_evidence.deinit(allocator);
    }

    fn column(self: *Trace, allocator: std.mem.Allocator, comptime Word: type, values: anytype) !void {
        const start = self.bytes.items.len;
        try self.bytes.resize(allocator, start + values.len * @sizeOf(Word));
        const out = self.bytes.items[start..];
        for (values, 0..) |value, at| {
            const word: Word = switch (@typeInfo(Word)) {
                .float => @floatCast(value),
                else => @intCast(value),
            };
            @memcpy(out[at * @sizeOf(Word) ..][0..@sizeOf(Word)], std.mem.asBytes(&word));
        }
    }
};

pub fn traceRun(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    request: TraceRequest,
) !Trace {
    const lane_count: usize = @intCast(request.lanes);
    const row: usize = @intCast(request.capacity);
    const steps = request.values.len;
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildItem(&builder, request.lanes, request.capacity, @intCast(steps), request.model);
    const fragment = try population_fixture.load(allocator, handle, &builder);
    defer fragment.deinit();
    var state = try State.init(allocator, lane_count, row);
    defer state.deinit(allocator);
    var device = try State.init(allocator, lane_count, row);
    defer device.deinit(allocator);
    const prefix_out = try allocator.alloc(u64, lane_count);
    defer allocator.free(prefix_out);
    const alpha = try allocator.alloc(f64, steps + 1);
    defer allocator.free(alpha);
    const beta = try allocator.alloc(f64, steps + 1);
    defer allocator.free(beta);
    const gamma = try allocator.alloc(f64, steps + 1);
    defer allocator.free(gamma);
    var trace: Trace = .{};
    errdefer trace.deinit(allocator);
    runs: for (request.seeds, 0..) |seed, run| {
        @memset(state.counts, 0);
        @memset(state.sums, 0);
        @memset(state.tables, 0);
        @memset(state.log2_weights, 0);
        const key = address.key(seed);
        var log_evidence: f64 = 0;
        for (request.values, 0..) |value, item| {
            for (alpha, beta, gamma, 0..) |*a, *b, *g, count| {
                const entry = request.model.predictive(count);
                a.* = entry[0];
                b.* = entry[1];
                g.* = entry[2];
            }
            var refused: u32 = 0;
            var failed: u32 = 0;
            var extinct: u32 = 0;
            var largest: f32 = 0;
            var total: f64 = 0;
            var outputs = [_][]u8{
                std.mem.sliceAsBytes(device.counts),
                std.mem.sliceAsBytes(device.sums),
                std.mem.sliceAsBytes(device.tables),
                std.mem.sliceAsBytes(device.log2_weights),
                std.mem.sliceAsBytes(device.seats),
                std.mem.sliceAsBytes(device.seated_counts),
                std.mem.sliceAsBytes(device.seated_sums),
                std.mem.asBytes(&refused),
                std.mem.asBytes(&failed),
                std.mem.sliceAsBytes(device.ancestors),
                std.mem.sliceAsBytes(prefix_out),
                std.mem.asBytes(&extinct),
                std.mem.asBytes(&largest),
                std.mem.asBytes(&total),
            };
            const step: u32 = @intCast(item);
            try population_fixture.run(allocator, fragment, &.{
                std.mem.sliceAsBytes(state.counts),
                std.mem.sliceAsBytes(state.sums),
                std.mem.sliceAsBytes(state.tables),
                std.mem.sliceAsBytes(state.log2_weights),
                std.mem.asBytes(&key[0]),
                std.mem.asBytes(&key[1]),
                std.mem.asBytes(&step),
                std.mem.asBytes(&value),
                std.mem.sliceAsBytes(alpha),
                std.mem.sliceAsBytes(beta),
                std.mem.sliceAsBytes(gamma),
            }, &outputs);
            try testing.expectEqual(@as(u32, 0), failed);
            if (refused != 0) {
                const lane = for (device.seats, device.ancestors, 0..) |seat, parent, at| {
                    if (seat == row and state.tables[@intCast(parent)] == row) break at;
                } else return error.TestUnexpectedResult;
                try trace.column(allocator, u32, device.ancestors[0 .. lane + 1]);
                try trace.column(allocator, u32, device.seats[0 .. lane + 1]);
                trace.refusal = .{
                    .run = run,
                    .item = item,
                    .lane = lane,
                    .ancestor = device.ancestors[lane],
                    .seat = device.seats[lane],
                };
                break :runs;
            }
            try trace.column(allocator, u32, device.ancestors);
            try trace.column(allocator, u32, device.seats);
            try trace.column(allocator, u32, device.seated_counts);
            try trace.column(allocator, f64, device.seated_sums);
            try trace.column(allocator, f64, device.log2_weights);
            log_evidence += @as(f64, largest) * std.math.ln2 +
                @log(total / @as(f64, @floatFromInt(lane_count)));
            std.mem.swap(State, &state, &device);
        }
        var digest: std.crypto.hash.sha2.Sha256 = .init(.{});
        for (0..lane_count) |lane| {
            const tables: u32 = @intCast(state.tables[lane]);
            digest.update(std.mem.asBytes(&tables));
            for (0..tables) |table| {
                const sum: f64 = state.sums[lane * row + table];
                digest.update(std.mem.asBytes(&state.counts[lane * row + table]));
                digest.update(std.mem.asBytes(&sum));
            }
        }
        var final: [32]u8 = undefined;
        digest.final(&final);
        try trace.bytes.appendSlice(allocator, &final);
        trace.final_records.update(&final);
        try trace.log_evidence.append(allocator, log_evidence);
    }
    return trace;
}

pub fn traceReplays(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const values = try itemValues(allocator, 6);
    defer allocator.free(values);
    const request = TraceRequest{ .lanes = 64, .capacity = 8, .model = .{}, .seeds = &.{ 11, 12 }, .values = values };
    var first = try traceRun(allocator, handle, request);
    defer first.deinit(allocator);
    var again = try traceRun(allocator, handle, request);
    defer again.deinit(allocator);
    try testing.expectEqual(@as(?TraceRefusal, null), first.refusal);
    try testing.expectEqual(@as(usize, 2 * (6 * 64 * 28 + 32)), first.bytes.items.len);
    try testing.expectEqualSlices(u8, first.bytes.items, again.bytes.items);
    try testing.expectEqualSlices(f64, first.log_evidence.items, again.log_evidence.items);
    const refused = TraceRequest{ .lanes = 64, .capacity = 1, .model = .{ .strength = 8, .discount = 0.5 }, .seeds = &.{11}, .values = values };
    var short = try traceRun(allocator, handle, refused);
    defer short.deinit(allocator);
    const at = short.refusal orelse return error.TestUnexpectedResult;
    try testing.expectEqual(@as(u64, 1), at.seat);
    try testing.expectEqual(at.item * 64 * 28 + 8 * (at.lane + 1), short.bytes.items.len);
}

pub fn traceToFiles(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const io = std.Options.debug_io;
    const directory = population_fixture.getenvPosix("U11_TRACE_DIR") orelse return error.SkipZigTest;
    const path = struct {
        fn in(gpa: std.mem.Allocator, dir: []const u8, name: []const u8) ![]u8 {
            return std.fs.path.join(gpa, &.{ dir, name });
        }
    }.in;
    const input_path = try path(allocator, directory, "input.bin");
    defer allocator.free(input_path);
    const input = try std.Io.Dir.cwd().readFileAlloc(io, input_path, allocator, .limited(1 << 24));
    defer allocator.free(input);
    const head = std.mem.bytesAsSlice(u64, input[0..32]);
    const floats = std.mem.bytesAsSlice(f64, input[32..64]);
    const rows: usize = @intCast(head[3]);
    const items: usize = @intCast(head[2]);
    const seeds = try allocator.alloc(u64, rows);
    defer allocator.free(seeds);
    @memcpy(std.mem.sliceAsBytes(seeds), input[64..][0 .. rows * 8]);
    const values = try allocator.alloc(f32, items);
    defer allocator.free(values);
    for (values, 0..) |*value, item| {
        var wide: f64 = undefined;
        @memcpy(std.mem.asBytes(&wide), input[64 + rows * 8 + item * 8 ..][0..8]);
        value.* = @floatCast(wide);
    }
    var trace = try traceRun(allocator, handle, .{
        .lanes = @intCast(head[0]),
        .capacity = @intCast(head[1]),
        .model = .{
            .strength = @floatCast(floats[0]),
            .discount = @floatCast(floats[1]),
            .prior_variance = floats[2],
            .likelihood_variance = floats[3],
        },
        .seeds = seeds,
        .values = values,
    });
    defer trace.deinit(allocator);
    const outputs = [_]struct { name: []const u8, bytes: []const u8 }{
        .{ .name = "trace.bin", .bytes = trace.bytes.items },
        .{ .name = "log_evidence.bin", .bytes = std.mem.sliceAsBytes(trace.log_evidence.items) },
    };
    for (outputs) |output| {
        const at = try path(allocator, directory, output.name);
        defer allocator.free(at);
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = at, .data = output.bytes });
    }
    var final: [32]u8 = undefined;
    trace.final_records.final(&final);
    const final_path = try path(allocator, directory, "final_state.bin");
    defer allocator.free(final_path);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = final_path, .data = &final });
    const refusal_path = try path(allocator, directory, "refusal.bin");
    defer allocator.free(refusal_path);
    if (trace.refusal) |at| {
        const words = [_]u64{ at.run, at.item, at.lane, at.ancestor, at.seat };
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = refusal_path, .data = std.mem.sliceAsBytes(&words) });
    } else {
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = refusal_path, .data = "" });
    }
}

pub fn compilesAt(allocator: std.mem.Allocator, handle: gpu.BackendHandle, lanes: i64, capacity: i64) !void {
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildItem(&builder, lanes, capacity, 12, .{});
    const fragment = try population_fixture.load(allocator, handle, &builder);
    fragment.deinit();
}

pub const RunOutcome = struct {
    elapsed_ns: u64,
    log_evidence: f64,
    refused_at: ?usize,
    failed_at: ?usize,
    extinct_at: ?usize,
    tables_seen: u64,
};

const RunBuffers = struct {
    lanes: usize,
    model: Model,
    values: []const f32,
    state: State,
    device: State,
    alpha: []f64,
    beta: []f64,
    gamma: []f64,
    indices: []u32,
    largest: []f32,
    total: []f64,
    refused: []u32,
    failed: []u32,
    extinct: []u32,

    fn init(allocator: std.mem.Allocator, lanes: usize, row: usize, model: Model, values: []const f32) !RunBuffers {
        const items = values.len;
        const state = try State.init(allocator, lanes, row);
        @memset(state.counts, 0);
        @memset(state.sums, 0);
        @memset(state.tables, 0);
        @memset(state.log2_weights, 0);
        const held: RunBuffers = .{
            .lanes = lanes,
            .model = model,
            .values = values,
            .state = state,
            .device = try State.init(allocator, lanes, row),
            .alpha = try allocator.alloc(f64, items + 1),
            .beta = try allocator.alloc(f64, items + 1),
            .gamma = try allocator.alloc(f64, items + 1),
            .indices = try allocator.alloc(u32, items),
            .largest = try allocator.alloc(f32, items),
            .total = try allocator.alloc(f64, items),
            .refused = try allocator.alloc(u32, items),
            .failed = try allocator.alloc(u32, items),
            .extinct = try allocator.alloc(u32, items),
        };
        for (values, held.indices, 0..) |_, *index, item| index.* = @intCast(item);
        for (held.alpha, held.beta, held.gamma, 0..) |*a, *b, *g, count| {
            const entry = model.predictive(count);
            a.* = entry[0];
            b.* = entry[1];
            g.* = entry[2];
        }
        return held;
    }

    fn deinit(self: *RunBuffers, allocator: std.mem.Allocator) void {
        self.state.deinit(allocator);
        self.device.deinit(allocator);
        allocator.free(self.alpha);
        allocator.free(self.beta);
        allocator.free(self.gamma);
        allocator.free(self.indices);
        allocator.free(self.largest);
        allocator.free(self.total);
        allocator.free(self.refused);
        allocator.free(self.failed);
        allocator.free(self.extinct);
    }

    fn invoke(self: *RunBuffers, workspace: *executable.Workspace, seed: u64) !RunOutcome {
        const key = address.key(seed);
        var outputs = [_][]u8{
            std.mem.sliceAsBytes(self.device.counts),
            std.mem.sliceAsBytes(self.device.sums),
            std.mem.sliceAsBytes(self.device.tables),
            std.mem.sliceAsBytes(self.device.log2_weights),
            std.mem.sliceAsBytes(self.largest),
            std.mem.sliceAsBytes(self.total),
            std.mem.sliceAsBytes(self.refused),
            std.mem.sliceAsBytes(self.failed),
            std.mem.sliceAsBytes(self.extinct),
        };
        const started = choir.work.parallel.nowNanos(null);
        switch (try executable.invoke(workspace, &.{
            std.mem.sliceAsBytes(self.state.counts),
            std.mem.sliceAsBytes(self.state.sums),
            std.mem.sliceAsBytes(self.state.tables),
            std.mem.sliceAsBytes(self.state.log2_weights),
            std.mem.asBytes(&key[0]),
            std.mem.asBytes(&key[1]),
            std.mem.sliceAsBytes(self.indices),
            std.mem.sliceAsBytes(self.values),
            std.mem.sliceAsBytes(self.alpha),
            std.mem.sliceAsBytes(self.beta),
            std.mem.sliceAsBytes(self.gamma),
        }, &outputs)) {
            .completed => {},
            .overload => return error.ExecutionOverloaded,
        }
        const ended = choir.work.parallel.nowNanos(null);
        var outcome: RunOutcome = .{
            .elapsed_ns = @intCast(ended - started),
            .log_evidence = 0,
            .refused_at = null,
            .failed_at = null,
            .extinct_at = null,
            .tables_seen = 0,
        };
        for (0..self.values.len) |item| {
            if (self.refused[item] != 0 and outcome.refused_at == null) outcome.refused_at = item;
            if (self.failed[item] != 0 and outcome.failed_at == null) outcome.failed_at = item;
            if (self.extinct[item] != 0 and outcome.extinct_at == null) outcome.extinct_at = item;
            if (outcome.failed_at != null or outcome.extinct_at != null) continue;
            const step = @as(f64, self.largest[item]) * std.math.ln2 +
                @log(self.total[item] / @as(f64, @floatFromInt(self.lanes)));
            if (!std.math.isFinite(step)) return error.InconsistentOutcome;
            outcome.log_evidence += step;
        }
        if (outcome.failed_at != null) outcome.log_evidence = std.math.nan(f64);
        if (outcome.failed_at == null and outcome.extinct_at != null) {
            outcome.log_evidence = -std.math.inf(f64);
        }
        for (self.device.tables) |tables| outcome.tables_seen = @max(outcome.tables_seen, tables);
        return outcome;
    }
};

pub fn deviceRun(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    lanes: i64,
    capacity: i64,
    model: Model,
    seed: u64,
    values: []const f32,
    final: ?*State,
) !RunOutcome {
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildRun(&builder, lanes, capacity, @intCast(values.len), model);
    const fragment = try population_fixture.load(allocator, handle, &builder);
    defer fragment.deinit();
    var workspace = try executable.Workspace.init(fragment, allocator, .single, .copied);
    defer workspace.deinit();
    var buffers = try RunBuffers.init(allocator, @intCast(lanes), @intCast(capacity), model, values);
    defer buffers.deinit(allocator);
    const outcome = try buffers.invoke(&workspace, seed);
    if (final) |held| {
        @memcpy(held.counts, buffers.device.counts);
        @memcpy(held.sums, buffers.device.sums);
        @memcpy(held.tables, buffers.device.tables);
        @memcpy(held.log2_weights, buffers.device.log2_weights);
    }
    return outcome;
}

pub fn schedule(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const directory = population_fixture.getenvPosix("U11_SCHEDULE_DIR") orelse return error.SkipZigTest;
    const input_path = try std.fs.path.join(allocator, &.{ directory, "input.bin" });
    defer allocator.free(input_path);
    const input = try std.Io.Dir.cwd().readFileAlloc(std.Options.debug_io, input_path, allocator, .limited(1 << 24));
    defer allocator.free(input);
    const head = std.mem.bytesAsSlice(u64, input[0..32]);
    const floats = std.mem.bytesAsSlice(f64, input[32..64]);
    const rows: usize = @intCast(head[3]);
    const items: usize = @intCast(head[2]);
    const seeds = try allocator.alloc(u64, rows);
    defer allocator.free(seeds);
    @memcpy(std.mem.sliceAsBytes(seeds), input[64..][0 .. rows * 8]);
    const values = try allocator.alloc(f32, items);
    defer allocator.free(values);
    for (values, 0..) |*value, item| {
        var wide: f64 = undefined;
        @memcpy(std.mem.asBytes(&wide), input[64 + rows * 8 + item * 8 ..][0..8]);
        value.* = @floatCast(wide);
    }
    const lanes: i64 = @intCast(head[0]);
    const capacity: i64 = @intCast(head[1]);
    const model: Model = .{
        .strength = @floatCast(floats[0]),
        .discount = @floatCast(floats[1]),
        .prior_variance = floats[2],
        .likelihood_variance = floats[3],
    };
    const begun = choir.work.parallel.nowNanos(null);
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildRun(&builder, lanes, capacity, @intCast(items), model);
    const fragment = try population_fixture.load(allocator, handle, &builder);
    defer fragment.deinit();
    const loaded = choir.work.parallel.nowNanos(null);
    var workspace = try executable.Workspace.init(fragment, allocator, .single, .copied);
    defer workspace.deinit();
    const ready = choir.work.parallel.nowNanos(null);
    var buffers = try RunBuffers.init(allocator, @intCast(lanes), @intCast(capacity), model, values);
    defer buffers.deinit(allocator);
    std.debug.print("u11 schedule {d}x{d} n={d}: compile+load {d} ms, workspace {d} ms, {d} kernels\n", .{
        lanes,
        capacity,
        items,
        @divTrunc(loaded - begun, 1_000_000),
        @divTrunc(ready - loaded, 1_000_000),
        fragment.kernelCount(),
    });
    for (seeds, 0..) |seed, run| {
        const outcome = try buffers.invoke(&workspace, seed);
        std.debug.print("u11 schedule run {d} seed {d}: {d} ms, tables to {d}, refused {any}, failed {any}, extinct {any}, log evidence {d:.6}\n", .{
            run,
            seed,
            outcome.elapsed_ns / 1_000_000,
            outcome.tables_seen,
            outcome.refused_at,
            outcome.failed_at,
            outcome.extinct_at,
            outcome.log_evidence,
        });
    }
}

pub fn runMatchesItems(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    lanes: i64,
    capacity: i64,
    items: usize,
) !void {
    const values = try itemValues(allocator, items);
    defer allocator.free(values);
    const model: Model = .{};
    const seeds = [_]u64{0x4242};
    var trace = try traceRun(allocator, handle, .{
        .lanes = lanes,
        .capacity = capacity,
        .model = model,
        .seeds = &seeds,
        .values = values,
    });
    defer trace.deinit(allocator);
    var final = try State.init(allocator, @intCast(lanes), @intCast(capacity));
    defer final.deinit(allocator);
    const outcome = try deviceRun(allocator, handle, lanes, capacity, model, seeds[0], values, &final);
    try testing.expectEqual(@as(?usize, null), outcome.refused_at);
    try testing.expectEqual(@as(?usize, null), outcome.failed_at);
    try testing.expectEqual(@as(?usize, null), outcome.extinct_at);
    try testing.expectEqual(trace.log_evidence.items[0], outcome.log_evidence);
    var digest: std.crypto.hash.sha2.Sha256 = .init(.{});
    const row: usize = @intCast(capacity);
    for (0..@as(usize, @intCast(lanes))) |lane| {
        const tables: u32 = @intCast(final.tables[lane]);
        digest.update(std.mem.asBytes(&tables));
        for (0..tables) |table| {
            const sum: f64 = final.sums[lane * row + table];
            digest.update(std.mem.asBytes(&final.counts[lane * row + table]));
            digest.update(std.mem.asBytes(&sum));
        }
    }
    var computed: [32]u8 = undefined;
    digest.final(&computed);
    try testing.expectEqualSlices(u8, trace.bytes.items[trace.bytes.items.len - 32 ..], &computed);
    std.debug.print("u11 loop {d}x{d} n={d}: {d} ms, {d} tables, log evidence {d:.6}\n", .{
        lanes,
        capacity,
        items,
        outcome.elapsed_ns / 1_000_000,
        outcome.tables_seen,
        outcome.log_evidence,
    });
}

pub fn runCompilesAt(allocator: std.mem.Allocator, handle: gpu.BackendHandle, lanes: i64, capacity: i64) !void {
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildRun(&builder, lanes, capacity, 1000, .{});
    const fragment = try population_fixture.load(allocator, handle, &builder);
    fragment.deinit();
}

pub fn centeredPredictive(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const lanes = 64;
    const capacity = 2;
    const model: Model = .{};
    const value: f32 = 1000;
    const count = 99;
    const sum: f32 = 99000;
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildItem(&builder, lanes, capacity, count, model);
    const fragment = try population_fixture.load(allocator, handle, &builder);
    defer fragment.deinit();
    var state = try State.init(allocator, lanes, capacity);
    defer state.deinit(allocator);
    var device = try State.init(allocator, lanes, capacity);
    defer device.deinit(allocator);
    @memset(state.counts, 0);
    @memset(state.sums, 0);
    @memset(state.tables, 1);
    @memset(state.log2_weights, 0);
    for (0..lanes) |lane| {
        state.counts[lane * capacity] = count;
        state.sums[lane * capacity] = sum;
    }
    var alpha: [count + 1]f64 = undefined;
    var beta: [count + 1]f64 = undefined;
    var gamma: [count + 1]f64 = undefined;
    for (&alpha, &beta, &gamma, 0..) |*a, *b, *g, entry| {
        const held = model.predictive(entry);
        a.* = held[0];
        b.* = held[1];
        g.* = held[2];
    }
    const key = address.key(0x2a);
    var refused: u32 = 0;
    var failed: u32 = 0;
    var extinct: u32 = 0;
    var largest: f32 = 0;
    var total: f64 = 0;
    var prefix: [lanes]u64 = undefined;
    var outputs = [_][]u8{
        std.mem.sliceAsBytes(device.counts),
        std.mem.sliceAsBytes(device.sums),
        std.mem.sliceAsBytes(device.tables),
        std.mem.sliceAsBytes(device.log2_weights),
        std.mem.sliceAsBytes(device.seats),
        std.mem.sliceAsBytes(device.seated_counts),
        std.mem.sliceAsBytes(device.seated_sums),
        std.mem.asBytes(&refused),
        std.mem.asBytes(&failed),
        std.mem.sliceAsBytes(device.ancestors),
        std.mem.sliceAsBytes(&prefix),
        std.mem.asBytes(&extinct),
        std.mem.asBytes(&largest),
        std.mem.asBytes(&total),
    };
    const item: u32 = 99;
    try population_fixture.run(allocator, fragment, &.{
        std.mem.sliceAsBytes(state.counts),
        std.mem.sliceAsBytes(state.sums),
        std.mem.sliceAsBytes(state.tables),
        std.mem.sliceAsBytes(state.log2_weights),
        std.mem.asBytes(&key[0]),
        std.mem.asBytes(&key[1]),
        std.mem.asBytes(&item),
        std.mem.asBytes(&value),
        std.mem.asBytes(&alpha),
        std.mem.asBytes(&beta),
        std.mem.asBytes(&gamma),
    }, &outputs);
    const centered = logPredictive(model, count, sum, value) / std.math.ln2;
    var seated: usize = 0;
    for (device.seats, device.log2_weights) |seat, log2_weight| {
        if (seat != 0) continue;
        seated += 1;
        const relative = std.math.pow(f64, 2.0, @as(f64, log2_weight) - centered) - 1;
        try testing.expect(@abs(relative) < 0x1p-20);
    }
    try testing.expect(seated > 0);
}

pub fn failureBornOnLastItem(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const huge = std.math.floatMax(f32);
    for ([_][]const f32{ &.{huge}, &.{ huge, 1.0 }, &.{0x1p70} }) |values| {
        const outcome = try deviceRun(allocator, handle, 8, 4, .{}, 7, values, null);
        try testing.expectEqual(@as(?usize, 0), outcome.extinct_at);
        try testing.expect(std.math.isNegativeInf(outcome.log_evidence));
    }
    const not_a_number = try deviceRun(allocator, handle, 8, 4, .{}, 7, &.{std.math.nan(f32)}, null);
    try testing.expectEqual(@as(?usize, 0), not_a_number.failed_at);
    try testing.expect(std.math.isNan(not_a_number.log_evidence));
}

pub fn itemExtentEnforced(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    var refused_builder = try semantic.Builder.init(allocator, .standard);
    defer refused_builder.deinit();
    try testing.expectError(
        error.ItemExtent,
        buildRun(&refused_builder, 8, 4, @intCast(max_items + 1), .{}),
    );
    const lanes = 8;
    const capacity = 4;
    const model: Model = .{};
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    try buildItem(&builder, lanes, capacity, 1, model);
    const fragment = try population_fixture.load(allocator, handle, &builder);
    defer fragment.deinit();
    var state = try State.init(allocator, lanes, capacity);
    defer state.deinit(allocator);
    var device = try State.init(allocator, lanes, capacity);
    defer device.deinit(allocator);
    @memset(state.counts, 0);
    @memset(state.sums, 0);
    @memset(state.tables, 0);
    @memset(state.log2_weights, 0);
    var alpha: [2]f64 = undefined;
    var beta: [2]f64 = undefined;
    var gamma: [2]f64 = undefined;
    for (&alpha, &beta, &gamma, 0..) |*a, *b, *g, entry| {
        const held = model.predictive(entry);
        a.* = held[0];
        b.* = held[1];
        g.* = held[2];
    }
    const key = address.key(1);
    const value: f32 = 1;
    for ([_]struct { item: u32, failed: u32 }{
        .{ .item = max_items - 1, .failed = 0 },
        .{ .item = max_items, .failed = 1 },
    }) |case| {
        var refused: u32 = 0;
        var failed: u32 = 9;
        var extinct: u32 = 0;
        var largest: f32 = 0;
        var total: f64 = 0;
        var prefix: [lanes]u64 = undefined;
        var outputs = [_][]u8{
            std.mem.sliceAsBytes(device.counts),
            std.mem.sliceAsBytes(device.sums),
            std.mem.sliceAsBytes(device.tables),
            std.mem.sliceAsBytes(device.log2_weights),
            std.mem.sliceAsBytes(device.seats),
            std.mem.sliceAsBytes(device.seated_counts),
            std.mem.sliceAsBytes(device.seated_sums),
            std.mem.asBytes(&refused),
            std.mem.asBytes(&failed),
            std.mem.sliceAsBytes(device.ancestors),
            std.mem.sliceAsBytes(&prefix),
            std.mem.asBytes(&extinct),
            std.mem.asBytes(&largest),
            std.mem.asBytes(&total),
        };
        try population_fixture.run(allocator, fragment, &.{
            std.mem.sliceAsBytes(state.counts),
            std.mem.sliceAsBytes(state.sums),
            std.mem.sliceAsBytes(state.tables),
            std.mem.sliceAsBytes(state.log2_weights),
            std.mem.asBytes(&key[0]),
            std.mem.asBytes(&key[1]),
            std.mem.asBytes(&case.item),
            std.mem.asBytes(&value),
            std.mem.asBytes(&alpha),
            std.mem.asBytes(&beta),
            std.mem.asBytes(&gamma),
        }, &outputs);
        try testing.expectEqual(case.failed, failed);
    }
}
