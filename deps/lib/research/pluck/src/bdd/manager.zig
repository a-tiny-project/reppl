const std = @import("std");
const pretty = @import("pretty");
const time = @import("../time.zig");
const Allocator = std.mem.Allocator;
const pretty_json = pretty.json;

pub const VarLabel = u32;

pub const NO_VAR: VarLabel = std.math.maxInt(VarLabel);

pub const VarLabelHashContext = struct {
    const K: u64 = 0x517cc1b727220a95;

    pub fn hash(_: VarLabelHashContext, key: VarLabel) u64 {
        var x = @as(u64, key) *% K;
        x ^= x >> 33;
        x *%= K;
        x ^= x >> 29;
        return x;
    }

    pub fn eql(_: VarLabelHashContext, a: VarLabel, b: VarLabel) bool {
        return a == b;
    }
};

pub const VarLabelSet = std.HashMapUnmanaged(VarLabel, void, VarLabelHashContext, 80);

pub const NodeIndex = u32;

pub const Bdd = packed struct {
    index: u31,
    complement: bool,

    pub const TRUE = Bdd{ .index = 0, .complement = false };
    pub const FALSE = Bdd{ .index = 0, .complement = true };

    pub fn fromRaw(raw: u32) Bdd {
        return @bitCast(raw);
    }

    pub fn toRaw(self: Bdd) u32 {
        return @bitCast(self);
    }

    pub fn neg(self: Bdd) Bdd {
        return Bdd{
            .index = self.index,
            .complement = !self.complement,
        };
    }

    pub fn isTrue(self: Bdd) bool {
        return self.index == 0 and !self.complement;
    }

    pub fn isFalse(self: Bdd) bool {
        return self.index == 0 and self.complement;
    }

    pub fn isConst(self: Bdd) bool {
        return self.index == 0;
    }

    pub fn toReg(self: Bdd) Bdd {
        return Bdd{ .index = self.index, .complement = false };
    }

    pub fn format(
        self: Bdd,
        comptime fmt: []const u8,
        options: std.fmt.Options,
        writer: anytype,
    ) !void {
        _ = fmt;
        _ = options;
        if (self.isTrue()) {
            try writer.writeAll("T");
        } else if (self.isFalse()) {
            try writer.writeAll("F");
        } else {
            if (self.complement) {
                try writer.print("!{d}", .{self.index});
            } else {
                try writer.print("{d}", .{self.index});
            }
        }
    }
};

pub const Node = struct {
    var_label: VarLabel,
    low: Bdd,
    high: Bdd,

    pub fn init(var_label: VarLabel, low: Bdd, high: Bdd) Node {
        return Node{
            .var_label = var_label,
            .low = low,
            .high = high,
        };
    }
};

const NodeHashContext = struct {
    const K: u64 = 0x517cc1b727220a95;

    inline fn fxHashWord(h: u64, word: u64) u64 {
        return (std.math.rotl(u64, h, 5) ^ word) *% K;
    }

    pub fn hash(self: @This(), node: Node) u64 {
        _ = self;
        var h: u64 = 0;
        h = fxHashWord(h, @as(u64, node.var_label));
        h = fxHashWord(h, @as(u64, node.low.toRaw()));
        h = fxHashWord(h, @as(u64, node.high.toRaw()));
        return h;
    }

    pub fn eql(self: @This(), a: Node, b: Node) bool {
        _ = self;
        return a.var_label == b.var_label and
            a.low.toRaw() == b.low.toRaw() and
            a.high.toRaw() == b.high.toRaw();
    }
};

pub const IteKey = struct {
    f: u32,
    g: u32,
    h: u32,

    pub fn init(f: Bdd, g: Bdd, h: Bdd) IteKey {
        return IteKey{
            .f = f.toRaw(),
            .g = g.toRaw(),
            .h = h.toRaw(),
        };
    }
};

const IteKeyHashContext = struct {
    const K: u64 = 0x517cc1b727220a95;

    inline fn fxHashWord(h: u64, word: u64) u64 {
        return (std.math.rotl(u64, h, 5) ^ word) *% K;
    }

    pub fn hash(self: @This(), key: IteKey) u64 {
        _ = self;
        var h: u64 = 0;
        h = fxHashWord(h, @as(u64, key.f));
        h = fxHashWord(h, @as(u64, key.g));
        h = fxHashWord(h, @as(u64, key.h));
        return h;
    }

    pub fn eql(self: @This(), a: IteKey, b: IteKey) bool {
        _ = self;
        return a.f == b.f and a.g == b.g and a.h == b.h;
    }
};

const NormalizedIte = struct {
    key: IteKey,
    complement_result: bool,
    is_const: bool,
    const_result: Bdd,

    pub fn normalize(f: Bdd, g: Bdd, h: Bdd, lessThan: anytype) NormalizedIte {
        var nf = f;
        var ng = g;
        var nh = h;

        if (nf.toRaw() == ng.toRaw()) {
            ng = Bdd.TRUE;
        }
        if (nf.toRaw() == nh.toRaw()) {
            nh = Bdd.FALSE;
        }
        if (nf.neg().toRaw() == nh.toRaw()) {
            nh = Bdd.TRUE;
        }
        if (nf.neg().toRaw() == ng.toRaw()) {
            ng = Bdd.FALSE;
        }

        if (nf.isTrue()) {
            return NormalizedIte{ .key = undefined, .complement_result = false, .is_const = true, .const_result = ng };
        }
        if (nf.isFalse()) {
            return NormalizedIte{ .key = undefined, .complement_result = false, .is_const = true, .const_result = nh };
        }
        if (ng.isTrue() and nh.isFalse()) {
            return NormalizedIte{ .key = undefined, .complement_result = false, .is_const = true, .const_result = nf };
        }
        if (ng.isFalse() and nh.isTrue()) {
            return NormalizedIte{ .key = undefined, .complement_result = false, .is_const = true, .const_result = nf.neg() };
        }
        if (ng.toRaw() == nh.toRaw()) {
            return NormalizedIte{ .key = undefined, .complement_result = false, .is_const = true, .const_result = ng };
        }

        if (ng.isTrue() and !nh.isConst() and lessThan.call(nh, nf)) {
            const tmp = nf;
            nf = nh;
            nh = tmp;
        } else if (nh.isFalse() and !ng.isConst() and lessThan.call(ng, nf)) {
            const tmp = nf;
            nf = ng;
            ng = tmp;
        } else if (nh.isTrue() and !ng.isConst() and lessThan.call(ng, nf)) {
            const old_f = nf;
            nf = ng.neg();
            ng = old_f.neg();
        } else if (ng.isFalse() and !nh.isConst() and lessThan.call(nh, nf)) {
            const old_f = nf;
            nf = nh.neg();
            nh = old_f.neg();
        } else if (ng.toRaw() == nh.neg().toRaw() and !ng.isConst() and lessThan.call(ng, nf)) {
            const tmp = nf;
            nf = ng;
            ng = tmp;
            nh = tmp.neg();
        }

        var complement = false;
        if (nf.complement and !nh.complement) {
            nf = nf.neg();
            const tmp = ng;
            ng = nh;
            nh = tmp;
        } else if (!nf.complement and ng.complement) {
            ng = ng.neg();
            nh = nh.neg();
            complement = true;
        } else if (nf.complement and nh.complement) {
            nf = nf.neg();
            const tmp = ng;
            ng = nh.neg();
            nh = tmp.neg();
            complement = true;
        }

        return NormalizedIte{
            .key = IteKey.init(nf, ng, nh),
            .complement_result = complement,
            .is_const = false,
            .const_result = Bdd.FALSE,
        };
    }
};

const LessThanHelper = struct {
    manager: *const Manager,

    pub inline fn call(self: LessThanHelper, a: Bdd, b: Bdd) bool {
        const va = self.manager.topVar(a);
        const vb = self.manager.topVar(b);
        return self.manager.lessThan(va, vb);
    }
};

pub const ConditionKey = struct {
    f: u32,
    variable: VarLabel,
    value: bool,

    pub fn init(f: Bdd, variable: VarLabel, value: bool) ConditionKey {
        return ConditionKey{
            .f = f.toRaw(),
            .variable = variable,
            .value = value,
        };
    }
};

pub const LimitConfig = struct {
    time_limit: ?f64,
    ite_limit: ?u64,
    start_time: ?i64,
    start_ite_count: u64,
    start_node_count: usize,
    start_ite_cache_count: usize,
    ite_cache_reservations: usize,
    time_limit_exceeded: bool,
    ite_limit_exceeded: bool,

    pub fn init() LimitConfig {
        return LimitConfig{
            .time_limit = null,
            .ite_limit = null,
            .start_time = null,
            .start_ite_count = 0,
            .start_node_count = 0,
            .start_ite_cache_count = 0,
            .ite_cache_reservations = 0,
            .time_limit_exceeded = false,
            .ite_limit_exceeded = false,
        };
    }

    pub fn startTimeLimit(self: *LimitConfig, limit: f64) void {
        self.time_limit = limit;
        self.start_time = time.milliTimestamp();
        self.time_limit_exceeded = false;
    }

    pub fn stopTimeLimit(self: *LimitConfig) void {
        self.time_limit = null;
        self.start_time = null;
    }

    pub fn startIteLimit(
        self: *LimitConfig,
        limit: u64,
        current_count: u64,
        node_count: usize,
        ite_cache_count: usize,
    ) void {
        std.debug.assert(self.ite_cache_reservations == 0);
        self.ite_limit = limit;
        self.start_ite_count = current_count;
        self.start_node_count = node_count;
        self.start_ite_cache_count = ite_cache_count;
        self.ite_cache_reservations = 0;
        self.ite_limit_exceeded = false;
    }

    pub fn stopIteLimit(self: *LimitConfig) void {
        std.debug.assert(self.ite_cache_reservations == 0);
        self.ite_limit = null;
    }

    pub fn checkTimeLimit(self: *LimitConfig) bool {
        if (self.time_limit) |limit| {
            if (self.start_time) |start| {
                const now = time.milliTimestamp();
                const elapsed_seconds = @as(f64, @floatFromInt(now - start)) / 1000.0;
                if (elapsed_seconds >= limit) {
                    self.time_limit_exceeded = true;
                    return true;
                }
            }
        }
        return false;
    }

    pub fn checkIteLimit(self: *LimitConfig, current_count: u64) bool {
        if (self.ite_limit) |limit| {
            if (current_count -| self.start_ite_count >= limit) {
                self.ite_limit_exceeded = true;
                return true;
            }
        }
        return false;
    }

    pub fn checkNodeGrowth(self: *LimitConfig, current_count: usize) bool {
        if (self.ite_limit) |limit| {
            const growth: u64 = @intCast(current_count -| self.start_node_count);
            if (growth >= limit) {
                self.ite_limit_exceeded = true;
                return true;
            }
        }
        return false;
    }

    pub fn reserveIteCacheGrowth(self: *LimitConfig, current_count: usize) bool {
        if (self.ite_limit) |limit| {
            const growth: u64 = @intCast(current_count -| self.start_ite_cache_count);
            const reserved: u64 = @intCast(self.ite_cache_reservations);
            if (growth +| reserved >= limit) {
                self.ite_limit_exceeded = true;
                return true;
            }
            if (self.ite_cache_reservations == std.math.maxInt(usize)) {
                self.ite_limit_exceeded = true;
                return true;
            }
            self.ite_cache_reservations += 1;
        }
        return false;
    }

    pub fn releaseIteCacheGrowth(self: *LimitConfig) void {
        if (self.ite_limit == null) return;
        std.debug.assert(self.ite_cache_reservations > 0);
        self.ite_cache_reservations -= 1;
    }

    pub fn boundedAllocationFailed(self: *LimitConfig) bool {
        if (self.ite_limit == null) return false;
        self.ite_limit_exceeded = true;
        return true;
    }
};

pub const SiftConfig = struct {
    max_distance: u32 = 5,
    max_blowup: f64 = 2.0,
    time_limit_ms: u64 = 10,
};

pub const SiftResult = struct {
    original_pos: u32,
    final_pos: u32,
    size_delta: i64,
    aborted: bool,
};

pub const GlobalSiftResult = struct {
    total_size_delta: i64,
    vars_sifted: u32,
    vars_improved: u32,
    original_size: usize,
    final_size: usize,
};

pub const Manager = struct {
    const TABLE_MAX_LOAD_PERCENTAGE = 80;

    allocator: Allocator,

    nodes: std.ArrayListUnmanaged(Node),

    unique_table: std.HashMapUnmanaged(Node, NodeIndex, NodeHashContext, TABLE_MAX_LOAD_PERCENTAGE),

    unique_table_grow_at: usize,

    ite_cache: std.HashMapUnmanaged(IteKey, Bdd, IteKeyHashContext, TABLE_MAX_LOAD_PERCENTAGE),

    ite_cache_grow_at: usize,

    condition_cache: std.AutoHashMapUnmanaged(ConditionKey, Bdd),

    var_order: std.ArrayListUnmanaged(u32),

    min_vars: std.ArrayListUnmanaged(VarLabel),

    max_vars: std.ArrayListUnmanaged(VarLabel),

    num_recursive_calls: u64,

    ite_cache_hits: u64,

    ite_cache_misses: u64,

    unique_table_grows: u64,

    ite_cache_grows: u64,

    limits: LimitConfig,

    const INITIAL_MANAGER_CAPACITY = 4096;
    const INITIAL_CONDITION_CACHE_CAPACITY = 256;

    fn tableLoadThreshold(capacity: usize) usize {
        return (capacity * TABLE_MAX_LOAD_PERCENTAGE) / 100;
    }

    pub fn init(allocator: Allocator) !Manager {
        var nodes = std.ArrayListUnmanaged(Node).empty;
        errdefer nodes.deinit(allocator);

        var min_vars = std.ArrayListUnmanaged(VarLabel).empty;
        errdefer min_vars.deinit(allocator);

        var max_vars = std.ArrayListUnmanaged(VarLabel).empty;
        errdefer max_vars.deinit(allocator);

        try nodes.ensureTotalCapacity(allocator, INITIAL_MANAGER_CAPACITY);
        try min_vars.ensureTotalCapacity(allocator, INITIAL_MANAGER_CAPACITY);
        try max_vars.ensureTotalCapacity(allocator, INITIAL_MANAGER_CAPACITY);

        try nodes.append(allocator, Node.init(NO_VAR, Bdd.TRUE, Bdd.TRUE));
        try min_vars.append(allocator, NO_VAR);
        try max_vars.append(allocator, NO_VAR);

        var unique_table = std.HashMapUnmanaged(Node, NodeIndex, NodeHashContext, TABLE_MAX_LOAD_PERCENTAGE){};
        errdefer unique_table.deinit(allocator);
        try unique_table.ensureTotalCapacity(allocator, INITIAL_MANAGER_CAPACITY);

        var ite_cache = std.HashMapUnmanaged(IteKey, Bdd, IteKeyHashContext, TABLE_MAX_LOAD_PERCENTAGE){};
        errdefer ite_cache.deinit(allocator);
        try ite_cache.ensureTotalCapacity(allocator, INITIAL_MANAGER_CAPACITY);

        var condition_cache = std.AutoHashMapUnmanaged(ConditionKey, Bdd){};
        errdefer condition_cache.deinit(allocator);
        try condition_cache.ensureTotalCapacity(allocator, INITIAL_CONDITION_CACHE_CAPACITY);

        return Manager{
            .allocator = allocator,
            .nodes = nodes,
            .unique_table = unique_table,
            .unique_table_grow_at = tableLoadThreshold(unique_table.capacity()),
            .ite_cache = ite_cache,
            .ite_cache_grow_at = tableLoadThreshold(ite_cache.capacity()),
            .condition_cache = condition_cache,
            .var_order = std.ArrayListUnmanaged(u32).empty,
            .min_vars = min_vars,
            .max_vars = max_vars,
            .num_recursive_calls = 0,
            .ite_cache_hits = 0,
            .ite_cache_misses = 0,
            .unique_table_grows = 0,
            .ite_cache_grows = 0,
            .limits = LimitConfig.init(),
        };
    }

    pub fn deinit(self: *Manager) void {
        self.nodes.deinit(self.allocator);
        self.unique_table.deinit(self.allocator);
        self.ite_cache.deinit(self.allocator);
        self.condition_cache.deinit(self.allocator);
        self.var_order.deinit(self.allocator);
        self.min_vars.deinit(self.allocator);
        self.max_vars.deinit(self.allocator);
    }

    pub fn numVars(self: *const Manager) usize {
        return self.var_order.items.len;
    }

    pub fn newVar(self: *Manager, polarity: bool) Allocator.Error!Bdd {
        const label: VarLabel = @intCast(self.var_order.items.len);
        const node = Node.init(label, Bdd.FALSE, Bdd.TRUE);

        if (!try self.prepareVariableInsert(node)) return Bdd.FALSE;

        self.var_order.appendAssumeCapacity(label);
        const bdd = self.insertCanonicalAssumeCapacity(node);

        return if (polarity) bdd else bdd.neg();
    }

    pub fn newVarAtPosition(self: *Manager, position: u32, polarity: bool) Allocator.Error!Bdd {
        const label: VarLabel = @intCast(self.var_order.items.len);
        const node = Node.init(label, Bdd.FALSE, Bdd.TRUE);

        if (!try self.prepareVariableInsert(node)) return Bdd.FALSE;

        for (self.var_order.items) |*pos| {
            if (pos.* >= position) {
                pos.* += 1;
            }
        }
        self.var_order.appendAssumeCapacity(position);

        const bdd = self.insertCanonicalAssumeCapacity(node);

        return if (polarity) bdd else bdd.neg();
    }

    fn prepareVariableInsert(self: *Manager, node: Node) Allocator.Error!bool {
        std.debug.assert(self.unique_table.getContext(node, NodeHashContext{}) == null);
        if (self.limits.checkNodeGrowth(self.nodes.items.len)) return false;
        self.ensureCanonicalInsertCapacity() catch |err| {
            if (self.limits.boundedAllocationFailed()) return false;
            return err;
        };
        self.var_order.ensureUnusedCapacity(self.allocator, 1) catch |err| {
            if (self.limits.boundedAllocationFailed()) return false;
            return err;
        };
        return true;
    }

    fn getOrInsert(self: *Manager, node: Node) Allocator.Error!Bdd {
        if (node.low.toRaw() == node.high.toRaw()) {
            return node.low;
        }

        if (node.high.complement) {
            const canonical = Node.init(
                node.var_label,
                node.low.neg(),
                node.high.neg(),
            );
            return (try self.insertCanonical(canonical)).neg();
        } else {
            return self.insertCanonical(node);
        }
    }

    fn insertCanonical(self: *Manager, node: Node) Allocator.Error!Bdd {
        if (self.unique_table.getContext(node, NodeHashContext{})) |index| {
            return Bdd{ .index = @intCast(index), .complement = false };
        }
        if (self.limits.checkNodeGrowth(self.nodes.items.len)) return Bdd.FALSE;
        self.ensureCanonicalInsertCapacity() catch |err| {
            if (self.limits.boundedAllocationFailed()) return Bdd.FALSE;
            return err;
        };

        return self.insertCanonicalAssumeCapacity(node);
    }

    fn insertCanonicalAssumeCapacity(self: *Manager, node: Node) Bdd {
        const entry = self.unique_table.getOrPutAssumeCapacityContext(node, NodeHashContext{});
        std.debug.assert(!entry.found_existing);

        const idx: u31 = @intCast(self.nodes.items.len);
        self.nodes.appendAssumeCapacity(node);

        const low_min = self.min_vars.items[node.low.index];
        const low_max = self.max_vars.items[node.low.index];
        const high_min = self.min_vars.items[node.high.index];
        const high_max = self.max_vars.items[node.high.index];

        var min_var = node.var_label;
        if (low_min != NO_VAR and low_min < min_var) min_var = low_min;
        if (high_min != NO_VAR and high_min < min_var) min_var = high_min;

        var max_var = node.var_label;
        if (low_max != NO_VAR and low_max > max_var) max_var = low_max;
        if (high_max != NO_VAR and high_max > max_var) max_var = high_max;

        self.min_vars.appendAssumeCapacity(min_var);
        self.max_vars.appendAssumeCapacity(max_var);
        entry.value_ptr.* = idx;

        return Bdd{ .index = idx, .complement = false };
    }

    fn ensureCanonicalInsertCapacity(self: *Manager) Allocator.Error!void {
        if (self.nodes.items.len >= self.nodes.capacity) {
            const reserve = @max(self.nodes.capacity, INITIAL_MANAGER_CAPACITY);
            const target = self.nodes.items.len + reserve;
            try self.nodes.ensureTotalCapacity(self.allocator, target);
            try self.min_vars.ensureTotalCapacity(self.allocator, target);
            try self.max_vars.ensureTotalCapacity(self.allocator, target);
        }

        const count = self.unique_table.count();
        if (count < self.unique_table_grow_at) return;

        const capacity = self.unique_table.capacity();
        const reserve = @max(capacity, INITIAL_MANAGER_CAPACITY);
        try self.unique_table.ensureTotalCapacity(self.allocator, count + reserve);
        self.unique_table_grows += 1;
        self.unique_table_grow_at = tableLoadThreshold(self.unique_table.capacity());
    }

    pub inline fn getNode(self: *const Manager, bdd: Bdd) Node {
        return self.nodes.items[bdd.index];
    }

    pub inline fn topVar(self: *const Manager, bdd: Bdd) VarLabel {
        if (bdd.isConst()) return NO_VAR;
        return self.getNode(bdd).var_label;
    }

    pub fn getMinVar(self: *const Manager, bdd: Bdd) VarLabel {
        return self.min_vars.items[bdd.index];
    }

    pub fn getMaxVar(self: *const Manager, bdd: Bdd) VarLabel {
        return self.max_vars.items[bdd.index];
    }

    pub fn low(self: *const Manager, bdd: Bdd) Bdd {
        if (bdd.isConst()) return Bdd.FALSE;
        const node = self.getNode(bdd);
        return if (bdd.complement) node.low.neg() else node.low;
    }

    pub fn high(self: *const Manager, bdd: Bdd) Bdd {
        if (bdd.isConst()) return Bdd.FALSE;
        const node = self.getNode(bdd);
        return if (bdd.complement) node.high.neg() else node.high;
    }

    inline fn lessThan(self: *const Manager, a: VarLabel, b: VarLabel) bool {
        if (a == NO_VAR) return false;
        if (b == NO_VAR) return true;
        return self.var_order.items[a] < self.var_order.items[b];
    }

    inline fn firstEssential(self: *const Manager, f: Bdd, g: Bdd, h: Bdd) VarLabel {
        const vf = self.topVar(f);
        const vg = self.topVar(g);
        const vh = self.topVar(h);

        var result = vf;
        if (self.lessThan(vg, result)) result = vg;
        if (self.lessThan(vh, result)) result = vh;
        return result;
    }

    inline fn conditionEssential(self: *const Manager, f: Bdd, lbl: VarLabel, value: bool) Bdd {
        if (f.isConst()) return f;
        const node = self.getNode(f);
        if (node.var_label != lbl) return f;

        const result = if (value) node.high else node.low;
        return if (f.complement) result.neg() else result;
    }

    pub fn checkLimits(self: *Manager) bool {
        if (self.limits.ite_limit_exceeded or self.limits.time_limit_exceeded) return true;
        if (self.limits.checkIteLimit(self.num_recursive_calls)) {
            return true;
        }
        if (self.num_recursive_calls % 1000 == 0) {
            if (self.limits.checkTimeLimit()) {
                return true;
            }
        }
        return false;
    }

    pub fn iteLimitExceeded(self: *const Manager) bool {
        return self.limits.ite_limit_exceeded;
    }

    pub fn timeLimitExceeded(self: *const Manager) bool {
        return self.limits.time_limit_exceeded;
    }

    pub fn setTimeLimit(self: *Manager, limit_seconds: f64) void {
        self.limits.time_limit = limit_seconds;
        self.limits.time_limit_exceeded = false;
    }

    pub fn startTimeLimit(self: *Manager, limit_seconds: f64) void {
        self.limits.startTimeLimit(limit_seconds);
    }

    pub fn stopTimeLimit(self: *Manager) void {
        self.limits.stopTimeLimit();
    }

    pub fn resetLimitFlags(self: *Manager) void {
        self.limits.time_limit_exceeded = false;
        self.limits.ite_limit_exceeded = false;
    }

    pub fn startIteLimit(self: *Manager, limit: u64) void {
        self.limits.startIteLimit(
            limit,
            self.num_recursive_calls,
            self.nodes.items.len,
            self.ite_cache.count(),
        );
    }

    pub fn stopIteLimit(self: *Manager) void {
        self.limits.stopIteLimit();
    }

    pub fn ite(self: *Manager, f: Bdd, g: Bdd, h: Bdd) Allocator.Error!Bdd {
        self.num_recursive_calls += 1;

        if (self.limits.ite_limit_exceeded or self.limits.time_limit_exceeded) {
            return Bdd.FALSE;
        }

        if (self.num_recursive_calls % 1000 == 0) {
            if (self.checkLimits()) return Bdd.FALSE;
        }

        const helper = LessThanHelper{ .manager = self };
        const normalized = NormalizedIte.normalize(f, g, h, helper);

        if (normalized.is_const) {
            return normalized.const_result;
        }

        if (self.ite_cache.get(normalized.key)) |cached| {
            self.ite_cache_hits += 1;
            return if (normalized.complement_result) cached.neg() else cached;
        }
        self.ite_cache_misses += 1;

        if (self.limits.reserveIteCacheGrowth(self.ite_cache.count())) return Bdd.FALSE;
        defer self.limits.releaseIteCacheGrowth();

        const top_var = self.firstEssential(f, g, h);

        const fx_t = self.conditionEssential(f, top_var, true);
        const gx_t = self.conditionEssential(g, top_var, true);
        const hx_t = self.conditionEssential(h, top_var, true);
        const fx_f = self.conditionEssential(f, top_var, false);
        const gx_f = self.conditionEssential(g, top_var, false);
        const hx_f = self.conditionEssential(h, top_var, false);

        const t = try self.ite(fx_t, gx_t, hx_t);
        if (self.limits.ite_limit_exceeded or self.limits.time_limit_exceeded) {
            return Bdd.FALSE;
        }
        const e = try self.ite(fx_f, gx_f, hx_f);

        if (self.limits.ite_limit_exceeded or self.limits.time_limit_exceeded) {
            return Bdd.FALSE;
        }

        if (t.toRaw() == e.toRaw()) {
            const cache_result = if (normalized.complement_result) t.neg() else t;
            if (!try self.putIteCacheNoClobber(normalized.key, cache_result)) return Bdd.FALSE;
            return t;
        }

        const result = try self.getOrInsert(Node.init(top_var, e, t));
        if (self.limits.ite_limit_exceeded) return Bdd.FALSE;

        const cache_result = if (normalized.complement_result) result.neg() else result;
        if (!try self.putIteCacheNoClobber(normalized.key, cache_result)) return Bdd.FALSE;

        return result;
    }

    fn putIteCacheNoClobber(self: *Manager, key: IteKey, value: Bdd) Allocator.Error!bool {
        if (!try self.ensureReservedIteCacheCapacity()) return false;
        self.ite_cache.putAssumeCapacityNoClobber(key, value);
        return true;
    }

    fn ensureReservedIteCacheCapacity(self: *Manager) Allocator.Error!bool {
        const reservations = @max(self.limits.ite_cache_reservations, 1);
        std.debug.assert(reservations <= std.math.maxInt(u32));
        const projected = self.ite_cache.count() +| reservations;
        if (projected <= self.ite_cache_grow_at) return true;

        const capacity = self.ite_cache.capacity();
        const reserve = @max(capacity, INITIAL_MANAGER_CAPACITY);
        const target = @max(projected, self.ite_cache.count() +| reserve);
        const target_size = std.math.cast(u32, target) orelse {
            if (self.limits.boundedAllocationFailed()) return false;
            return error.OutOfMemory;
        };
        self.ite_cache.ensureTotalCapacity(self.allocator, target_size) catch |err| {
            if (self.limits.boundedAllocationFailed()) return false;
            return err;
        };
        self.ite_cache_grows += 1;
        self.ite_cache_grow_at = tableLoadThreshold(self.ite_cache.capacity());
        return true;
    }

    pub fn bddAnd(self: *Manager, a: Bdd, b: Bdd) Allocator.Error!Bdd {
        if (a.isFalse() or b.isFalse()) return Bdd.FALSE;
        if (a.isTrue()) return b;
        if (b.isTrue()) return a;
        if (a.toRaw() == b.toRaw()) return a;
        if (a.neg().toRaw() == b.toRaw()) return Bdd.FALSE;

        var left = a;
        var right = b;
        if (right.toRaw() < left.toRaw()) {
            const tmp = left;
            left = right;
            right = tmp;
        }
        return self.ite(left, right, Bdd.FALSE);
    }

    pub fn bddOr(self: *Manager, a: Bdd, b: Bdd) Allocator.Error!Bdd {
        if (a.isTrue() or b.isTrue()) return Bdd.TRUE;
        if (a.isFalse()) return b;
        if (b.isFalse()) return a;
        if (a.toRaw() == b.toRaw()) return a;
        if (a.neg().toRaw() == b.toRaw()) return Bdd.TRUE;

        var left = a;
        var right = b;
        if (right.toRaw() < left.toRaw()) {
            const tmp = left;
            left = right;
            right = tmp;
        }
        return self.ite(left, Bdd.TRUE, right);
    }

    pub fn bddNot(_: *Manager, a: Bdd) Bdd {
        return a.neg();
    }

    pub fn bddXor(self: *Manager, a: Bdd, b: Bdd) Allocator.Error!Bdd {
        if (a.isFalse()) return b;
        if (b.isFalse()) return a;
        if (a.isTrue()) return b.neg();
        if (b.isTrue()) return a.neg();
        if (a.toRaw() == b.toRaw()) return Bdd.FALSE;
        if (a.neg().toRaw() == b.toRaw()) return Bdd.TRUE;

        var left = a;
        var right = b;
        if (right.toRaw() < left.toRaw()) {
            const tmp = left;
            left = right;
            right = tmp;
        }
        return self.ite(left, right.neg(), right);
    }

    pub fn bddIff(self: *Manager, a: Bdd, b: Bdd) Allocator.Error!Bdd {
        if (a.isFalse()) return b.neg();
        if (b.isFalse()) return a.neg();
        if (a.isTrue()) return b;
        if (b.isTrue()) return a;
        if (a.toRaw() == b.toRaw()) return Bdd.TRUE;
        if (a.neg().toRaw() == b.toRaw()) return Bdd.FALSE;

        var left = a;
        var right = b;
        if (right.toRaw() < left.toRaw()) {
            const tmp = left;
            left = right;
            right = tmp;
        }
        return self.ite(left, right, right.neg());
    }

    pub fn bddImplies(self: *Manager, a: Bdd, b: Bdd) Allocator.Error!Bdd {
        if (a.isFalse() or b.isTrue()) return Bdd.TRUE;
        if (a.isTrue()) return b;
        if (b.isFalse()) return a.neg();
        if (a.toRaw() == b.toRaw()) return Bdd.TRUE;
        if (a.neg().toRaw() == b.toRaw()) return b;
        return self.bddOr(a.neg(), b);
    }

    pub fn eq(self: *const Manager, a: Bdd, b: Bdd) bool {
        _ = self;
        return a.toRaw() == b.toRaw();
    }

    pub fn exists(self: *Manager, f: Bdd, variable: VarLabel) Allocator.Error!Bdd {
        const f_true = try self.condition(f, variable, true);
        const f_false = try self.condition(f, variable, false);
        return self.bddOr(f_true, f_false);
    }

    pub fn condition(self: *Manager, f: Bdd, variable: VarLabel, value: bool) Allocator.Error!Bdd {
        return self.conditionHelper(f, variable, value);
    }

    fn conditionHelper(self: *Manager, f: Bdd, variable: VarLabel, value: bool) Allocator.Error!Bdd {
        if (f.isConst()) return f;

        const node = self.getNode(f);

        if (self.lessThan(variable, node.var_label)) {
            return f;
        }

        if (node.var_label == variable) {
            const result = if (value) node.high else node.low;
            return if (f.complement) result.neg() else result;
        }

        const key = ConditionKey.init(f, variable, value);
        if (self.condition_cache.get(key)) |cached| {
            return cached;
        }

        const low_result = try self.conditionHelper(
            if (f.complement) node.low.neg() else node.low,
            variable,
            value,
        );
        const high_result = try self.conditionHelper(
            if (f.complement) node.high.neg() else node.high,
            variable,
            value,
        );

        if (low_result.toRaw() == high_result.toRaw()) {
            if (!try self.putConditionCache(key, low_result)) return Bdd.FALSE;
            return low_result;
        }

        const result = try self.getOrInsert(Node.init(node.var_label, low_result, high_result));
        if (self.limits.ite_limit_exceeded) return Bdd.FALSE;

        if (!try self.putConditionCache(key, result)) return Bdd.FALSE;

        return result;
    }

    fn putConditionCache(self: *Manager, key: ConditionKey, value: Bdd) Allocator.Error!bool {
        self.condition_cache.put(self.allocator, key, value) catch |err| {
            if (self.limits.boundedAllocationFailed()) return false;
            return err;
        };
        return true;
    }

    pub fn compose(self: *Manager, f: Bdd, variable: VarLabel, g: Bdd) Allocator.Error!Bdd {
        if (f.isConst()) return f;

        const node = self.getNode(f);

        if (self.lessThan(variable, node.var_label)) {
            return f;
        }

        const f_low = if (f.complement) node.low.neg() else node.low;
        const f_high = if (f.complement) node.high.neg() else node.high;

        if (node.var_label == variable) {
            return self.ite(g, f_high, f_low);
        }

        const low_result = try self.compose(f_low, variable, g);
        const high_result = try self.compose(f_high, variable, g);

        if (low_result.toRaw() == high_result.toRaw()) {
            return low_result;
        }

        return self.getOrInsert(Node.init(node.var_label, low_result, high_result));
    }

    pub fn sequentialCompose(
        self: *Manager,
        f: Bdd,
        variables: []const VarLabel,
        replacements: []const Bdd,
    ) Allocator.Error!Bdd {
        var result = f;
        for (variables, replacements) |variable, replacement| {
            result = try self.compose(result, variable, replacement);
        }
        return result;
    }

    pub fn isVar(self: *const Manager, bdd: Bdd) bool {
        if (bdd.isConst()) return false;
        const node = self.getNode(bdd);
        const low_raw = if (bdd.complement) node.low.neg() else node.low;
        const high_raw = if (bdd.complement) node.high.neg() else node.high;
        return low_raw.isFalse() and high_raw.isTrue();
    }

    pub fn hasVariable(self: *const Manager, bdd: Bdd, variable: VarLabel) bool {
        if (bdd.isConst()) return false;

        const node = self.getNode(bdd);
        if (node.var_label == variable) return true;

        return self.hasVariable(node.low.toReg(), variable) or
            self.hasVariable(node.high.toReg(), variable);
    }

    pub fn size(self: *const Manager, bdd: Bdd) usize {
        if (bdd.isConst()) return 0;

        var visited = std.AutoHashMap(u31, void).init(self.allocator);
        defer visited.deinit();

        return self.sizeHelper(bdd, &visited);
    }

    fn sizeHelper(self: *const Manager, bdd: Bdd, visited: *std.AutoHashMap(u31, void)) usize {
        if (bdd.isConst()) return 0;
        if (visited.contains(bdd.index)) return 0;

        visited.put(bdd.index, {}) catch return 0;

        const node = self.getNode(bdd);
        return 1 + self.sizeHelper(node.low.toReg(), visited) +
            self.sizeHelper(node.high.toReg(), visited);
    }

    pub fn numRecursiveCalls(self: *const Manager) u64 {
        return self.num_recursive_calls;
    }

    pub fn resetStats(self: *Manager) void {
        self.num_recursive_calls = 0;
    }

    pub fn clearCache(self: *Manager) void {
        self.ite_cache.clearRetainingCapacity();
        self.ite_cache_grow_at = tableLoadThreshold(self.ite_cache.capacity());
        self.condition_cache.clearRetainingCapacity();
    }

    pub fn getVarPosition(self: *const Manager, var_label: VarLabel) u32 {
        if (var_label >= self.var_order.items.len) return @intCast(self.var_order.items.len);
        return self.var_order.items[var_label];
    }

    pub fn totalNodeCount(self: *const Manager) usize {
        return if (self.nodes.items.len > 0) self.nodes.items.len - 1 else 0;
    }

    pub fn getVarAtPosition(self: *const Manager, position: u32) ?VarLabel {
        for (self.var_order.items, 0..) |pos, label| {
            if (pos == position) return @intCast(label);
        }
        return null;
    }

    pub fn nodesAtLevel(self: *const Manager, var_label: VarLabel) usize {
        var count: usize = 0;
        for (self.nodes.items[1..]) |node| {
            if (node.var_label == var_label) count += 1;
        }
        return count;
    }

    pub fn swapAdjacentVars(self: *Manager, upper_pos: u32, allocator: Allocator) !i64 {
        const lower_pos = upper_pos + 1;

        const var_upper = self.getVarAtPosition(upper_pos) orelse return 0;
        const var_lower = self.getVarAtPosition(lower_pos) orelse return 0;

        const size_before = self.totalNodeCount();

        var nodes_to_process: std.ArrayList(u31) = .empty;
        defer nodes_to_process.deinit(allocator);

        for (self.nodes.items[1..], 1..) |node, idx| {
            if (node.var_label == var_upper) {
                try nodes_to_process.append(allocator, @intCast(idx));
            }
        }

        for (nodes_to_process.items) |idx| {
            const node = self.nodes.items[idx];
            const high_child = node.high;
            const low_child = node.low;

            var f11: Bdd = undefined;
            var f10: Bdd = undefined;
            var f01: Bdd = undefined;
            var f00: Bdd = undefined;

            if (!high_child.isConst() and self.getNode(high_child).var_label == var_lower) {
                const high_node = self.getNode(high_child);
                f11 = if (high_child.complement) high_node.high.neg() else high_node.high;
                f10 = if (high_child.complement) high_node.low.neg() else high_node.low;
            } else {
                f11 = high_child;
                f10 = high_child;
            }

            if (!low_child.isConst() and self.getNode(low_child).var_label == var_lower) {
                const low_node = self.getNode(low_child);
                f01 = if (low_child.complement) low_node.high.neg() else low_node.high;
                f00 = if (low_child.complement) low_node.low.neg() else low_node.low;
            } else {
                f01 = low_child;
                f00 = low_child;
            }

            const new_high = try self.getOrInsert(Node.init(var_upper, f01, f11));
            const new_low = try self.getOrInsert(Node.init(var_upper, f00, f10));

            _ = try self.getOrInsert(Node.init(var_lower, new_low, new_high));
        }

        self.var_order.items[var_upper] = lower_pos;
        self.var_order.items[var_lower] = upper_pos;

        self.clearCache();

        const size_after = self.totalNodeCount();
        return @as(i64, @intCast(size_after)) - @as(i64, @intCast(size_before));
    }

    pub fn localSift(self: *Manager, var_label: VarLabel, config: SiftConfig, allocator: Allocator) !SiftResult {
        const original_pos = self.getVarPosition(var_label);
        const num_vars = self.numVars();

        if (num_vars <= 1) {
            return SiftResult{
                .original_pos = original_pos,
                .final_pos = original_pos,
                .size_delta = 0,
                .aborted = false,
            };
        }

        const original_size = self.totalNodeCount();
        var best_pos = original_pos;
        var best_size = original_size;
        var current_pos = original_pos;
        var aborted = false;

        var moves_down: u32 = 0;
        while (moves_down < config.max_distance and current_pos + 1 < num_vars) {
            const delta = try self.swapAdjacentVars(current_pos, allocator);
            current_pos += 1;
            moves_down += 1;

            const current_size = self.totalNodeCount();
            if (current_size < best_size) {
                best_size = current_size;
                best_pos = current_pos;
            }

            if (original_size > 0) {
                const blowup = @as(f64, @floatFromInt(current_size)) / @as(f64, @floatFromInt(original_size));
                if (blowup > config.max_blowup) {
                    aborted = true;
                    break;
                }
            }
            _ = delta;
        }

        while (current_pos > original_pos) {
            _ = try self.swapAdjacentVars(current_pos - 1, allocator);
            current_pos -= 1;
        }

        if (!aborted) {
            var moves_up: u32 = 0;
            while (moves_up < config.max_distance and current_pos > 0) {
                _ = try self.swapAdjacentVars(current_pos - 1, allocator);
                current_pos -= 1;
                moves_up += 1;

                const current_size = self.totalNodeCount();
                if (current_size < best_size) {
                    best_size = current_size;
                    best_pos = current_pos;
                }

                if (original_size > 0) {
                    const blowup = @as(f64, @floatFromInt(current_size)) / @as(f64, @floatFromInt(original_size));
                    if (blowup > config.max_blowup) {
                        aborted = true;
                        break;
                    }
                }
            }
        }

        while (current_pos < best_pos) {
            _ = try self.swapAdjacentVars(current_pos, allocator);
            current_pos += 1;
        }
        while (current_pos > best_pos) {
            _ = try self.swapAdjacentVars(current_pos - 1, allocator);
            current_pos -= 1;
        }

        const final_size = self.totalNodeCount();
        return SiftResult{
            .original_pos = original_pos,
            .final_pos = best_pos,
            .size_delta = @as(i64, @intCast(final_size)) - @as(i64, @intCast(original_size)),
            .aborted = aborted,
        };
    }

    pub fn globalSift(self: *Manager, config: SiftConfig, allocator: Allocator, max_passes: u32) !GlobalSiftResult {
        const num_vars = self.numVars();
        if (num_vars <= 1) {
            const node_count = self.totalNodeCount();
            return GlobalSiftResult{
                .total_size_delta = 0,
                .vars_sifted = 0,
                .vars_improved = 0,
                .original_size = node_count,
                .final_size = node_count,
            };
        }

        const original_size = self.totalNodeCount();
        var total_delta: i64 = 0;
        var vars_sifted: u32 = 0;
        var vars_improved: u32 = 0;

        var pass: u32 = 0;
        while (pass < max_passes) : (pass += 1) {
            var improved_this_pass = false;

            var var_idx: VarLabel = 0;
            while (var_idx < num_vars) : (var_idx += 1) {
                const result = try self.localSift(var_idx, config, allocator);
                vars_sifted += 1;

                if (result.size_delta < 0) {
                    vars_improved += 1;
                    improved_this_pass = true;
                }
                total_delta += result.size_delta;
            }

            if (!improved_this_pass) break;
        }

        const final_size = self.totalNodeCount();
        return GlobalSiftResult{
            .total_size_delta = total_delta,
            .vars_sifted = vars_sifted,
            .vars_improved = vars_improved,
            .original_size = original_size,
            .final_size = final_size,
        };
    }

    pub fn toString(self: *const Manager, bdd: Bdd, allocator: Allocator) ![]u8 {
        var buffer = std.Io.Writer.Allocating.init(allocator);
        errdefer buffer.deinit();

        try self.toStringHelper(bdd, &buffer.writer);
        return try buffer.toOwnedSlice();
    }

    fn toStringHelper(self: *const Manager, bdd: Bdd, writer: anytype) !void {
        if (bdd.isTrue()) {
            try writer.writeAll("T");
        } else if (bdd.isFalse()) {
            try writer.writeAll("F");
        } else {
            const node = self.getNode(bdd);
            if (bdd.complement) {
                try writer.writeAll("!");
            }
            try writer.print("({d}, ", .{node.var_label});
            try self.toStringHelper(node.high, writer);
            try writer.writeAll(", ");
            try self.toStringHelper(node.low, writer);
            try writer.writeAll(")");
        }
    }

    pub fn toJson(self: *const Manager, bdd: Bdd, allocator: Allocator) ![]u8 {
        return writeBddJson(allocator, bdd, self.nodes.items);
    }

    pub fn printStats(self: *const Manager, allocator: Allocator) ![]u8 {
        var buffer = std.Io.Writer.Allocating.init(allocator);
        errdefer buffer.deinit();
        const writer = &buffer.writer;

        try writer.print("BDD Manager Stats:\n", .{});
        try writer.print("  Variables: {d}\n", .{self.var_order.items.len});
        try writer.print("  Nodes: {d}\n", .{self.nodes.items.len});
        try writer.print("  Unique table entries: {d}\n", .{self.unique_table.count()});
        try writer.print("  ITE cache entries: {d}\n", .{self.ite_cache.count()});
        try writer.print("  Condition cache entries: {d}\n", .{self.condition_cache.count()});
        try writer.print("  Recursive calls: {d}\n", .{self.num_recursive_calls});
        try writer.print("  ITE cache hits: {d}\n", .{self.ite_cache_hits});
        try writer.print("  ITE cache misses: {d}\n", .{self.ite_cache_misses});
        try writer.print("  Unique table grows: {d}\n", .{self.unique_table_grows});
        try writer.print("  ITE cache grows: {d}\n", .{self.ite_cache_grows});
        const total = self.ite_cache_hits + self.ite_cache_misses;
        if (total > 0) {
            const hit_ratio = @as(f64, @floatFromInt(self.ite_cache_hits)) / @as(f64, @floatFromInt(total)) * 100.0;
            try writer.print("  ITE cache hit ratio: {d:.1}%\n", .{hit_ratio});
        }

        return try buffer.toOwnedSlice();
    }
};

pub const BddCopy = struct {
    root: Bdd,
    nodes: []Node,
    var_order: []u32,
    allocator: Allocator,

    pub fn deinit(self: *BddCopy) void {
        self.allocator.free(self.nodes);
        self.allocator.free(self.var_order);
    }

    pub fn isConst(self: *const BddCopy) bool {
        return self.root.isConst();
    }

    pub fn isTrue(self: *const BddCopy) bool {
        return self.root.isTrue();
    }

    pub fn isFalse(self: *const BddCopy) bool {
        return self.root.isFalse();
    }

    pub fn getNode(self: *const BddCopy, bdd: Bdd) Node {
        return self.nodes[bdd.index];
    }

    pub fn toJson(self: *const BddCopy, allocator: Allocator) ![]u8 {
        return writeBddJson(allocator, self.root, self.nodes);
    }
};

fn writeBddJson(allocator: Allocator, root: Bdd, nodes: []const Node) ![]u8 {
    var visited = std.AutoHashMap(u32, void).init(allocator);
    defer visited.deinit();
    try collectJsonNodes(root, nodes, &visited);

    const indices = try allocator.alloc(u32, visited.count());
    defer allocator.free(indices);
    var index_count: usize = 0;
    var iterator = visited.keyIterator();
    while (iterator.next()) |index| {
        indices[index_count] = index.*;
        index_count += 1;
    }
    std.debug.assert(index_count == indices.len);
    std.mem.sort(u32, indices, {}, std.sort.asc(u32));

    var output = std.Io.Writer.Allocating.init(allocator);
    errdefer output.deinit();
    var stream = pretty_json.Writer.init(&output.writer, .minified);
    const object = try stream.object();
    try writeNodeRef(object, "root", root);
    const node_objects = try object.object("nodes");
    for (indices) |index| {
        const node_object = try node_objects.formattedObject(16, "n{d}", .{index});
        const node = nodes[index];
        try node_object.field("var", node.var_label);
        try writeNodeRef(node_object, "high", node.high);
        try writeNodeRef(node_object, "low", node.low);
        try node_object.end();
    }
    try node_objects.end();
    try object.end();
    return try output.toOwnedSlice();
}

fn collectJsonNodes(
    bdd: Bdd,
    nodes: []const Node,
    visited: *std.AutoHashMap(u32, void),
) !void {
    if (bdd.isConst()) return;
    const index = bdd.index;
    if (visited.contains(index)) return;
    try visited.put(index, {});
    const node = nodes[index];
    try collectJsonNodes(node.high, nodes, visited);
    try collectJsonNodes(node.low, nodes, visited);
}

fn writeNodeRef(object: pretty_json.Object, name: []const u8, bdd: Bdd) !void {
    if (bdd.isTrue()) {
        try object.field(name, "true");
    } else if (bdd.isFalse()) {
        try object.field(name, "false");
    } else if (bdd.complement) {
        try object.formattedString(name, 16, "!n{d}", .{bdd.index});
    } else {
        try object.formattedString(name, 16, "n{d}", .{bdd.index});
    }
}

pub fn deepCopy(manager: *const Manager, bdd: Bdd, allocator: Allocator) !BddCopy {
    const nodes = try allocator.dupe(Node, manager.nodes.items);
    errdefer allocator.free(nodes);

    const var_order = try allocator.dupe(u32, manager.var_order.items);

    return BddCopy{
        .root = bdd,
        .nodes = nodes,
        .var_order = var_order,
        .allocator = allocator,
    };
}
