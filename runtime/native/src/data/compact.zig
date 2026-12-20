const std = @import("std");
const relocation = @import("relocation.zig");
const signature = @import("../signature.zig");
const layout = @import("layout.zig");

pub const Error = layout.Error;

pub const runtime_header_words: usize = 6;
const static_header_words: usize = 4;
const entry_words: usize = 2;
const ctor_words: usize = 5;
const typed_node_words: usize = 3;

const NodeKind = enum(u8) {
    scalar = 0,
    data = 1,
    product = 2,
    sum = 3,
    tensor = 4,
};

const Owner = struct {
    entry: u8 = 0,
    sort: u8 = 0,
};

const TypedBuild = struct {
    layout: signature.Layout = .{},
    owners: []Owner = &.{},
    holds: []bool = &.{},

    fn deinit(self: *TypedBuild, allocator: std.mem.Allocator) void {
        if (self.owners.len != 0) allocator.free(self.owners);
        if (self.holds.len != 0) allocator.free(self.holds);
        self.layout.deinit(allocator);
        self.* = .{};
    }

    fn holdsData(self: *const TypedBuild) bool {
        return self.layout.len > 0 and self.holds[0];
    }
};

const CtorBuild = struct {
    held: layout.Constructor,
    field: TypedBuild = .{},
    typed_offset: usize = 0,
};

const EntryBuild = struct {
    sorts_key: []const u8,
    decl: layout.Declaration,
    first_ctor: usize,
    ctor_count: usize,
};

pub const Plan = struct {
    words: []u64,
    entries: usize,
    max_frames: usize,
    holds_data: bool,

    pub fn deinit(self: *const Plan, allocator: std.mem.Allocator) void {
        if (self.words.len != 0) allocator.free(self.words);
    }
};

pub fn holdsData(allocator: std.mem.Allocator, key: []const u8, mode: signature.Mode) Error!bool {
    if (std.mem.indexOf(u8, key, "data(") == null) return false;
    const parsed = try signature.layoutIn(allocator, key, mode);
    defer parsed.deinit(allocator);
    for (parsed.nodes[0..parsed.len]) |node| {
        if (node.tag == .data) return true;
    }
    return false;
}

pub fn scratchWords(capacity: u64, entries: usize, max_frames: usize) Error!u64 {
    if (capacity == 0 or entries == 0) return 0;
    const blocks = std.math.divCeil(u64, capacity, 64) catch return Error.ShapeOverflow;
    const three_blocks = try signature.product(3, blocks);
    const base = try signature.total(three_blocks, 1);
    const owners: u64 = if (entries > 1)
        (std.math.divCeil(u64, capacity, 8) catch return Error.ShapeOverflow)
    else
        0;
    const frames = try signature.product(3, @max(max_frames, 1));
    return signature.total(try signature.total(base, owners), frames);
}

const Builder = struct {
    allocator: std.mem.Allocator,
    mode: signature.Mode,
    entries: std.ArrayListUnmanaged(EntryBuild) = .empty,
    ctors: std.ArrayListUnmanaged(CtorBuild) = .empty,

    fn deinit(self: *Builder) void {
        for (self.ctors.items) |*ctor| ctor.field.deinit(self.allocator);
        self.ctors.deinit(self.allocator);
        for (self.entries.items) |*entry| entry.decl.deinit(self.allocator);
        self.entries.deinit(self.allocator);
    }

    fn findEntry(self: *const Builder, sorts_key: []const u8) ?usize {
        for (self.entries.items, 0..) |entry, idx| {
            if (std.mem.eql(u8, entry.sorts_key, sorts_key)) return idx;
        }
        return null;
    }

    fn collectDeclarations(self: *Builder, key: []const u8) Error!void {
        var terms: signature.KeyTerms = .{ .key = key };
        while (try terms.next()) |spelled| {
            if (!std.mem.startsWith(u8, spelled, "data(")) continue;
            const root = try signature.Root.of(spelled);
            if (self.findEntry(root.children[1]) != null) continue;
            if (self.entries.items.len == @as(usize, std.math.maxInt(u8)) + 1) {
                return signature.refuse(Error.DataDeclarationsExceeded, self.entries.items.len, 1);
            }
            const decl = try layout.Declaration.parseIn(self.allocator, spelled, self.mode);
            errdefer decl.deinit(self.allocator);
            const first_ctor = self.ctors.items.len;
            try self.ctors.ensureUnusedCapacity(self.allocator, decl.constructor_count);
            for (decl.slice()) |ctor| {
                self.ctors.appendAssumeCapacity(.{ .held = ctor });
            }
            try self.entries.append(self.allocator, .{
                .sorts_key = decl.sorts_key,
                .decl = decl,
                .first_ctor = first_ctor,
                .ctor_count = decl.constructor_count,
            });
        }
    }

    fn buildTyped(self: *const Builder, key: []const u8) Error!TypedBuild {
        var result: TypedBuild = .{};
        errdefer result.deinit(self.allocator);
        result.layout = try signature.layoutIn(self.allocator, key, self.mode);
        result.owners = try self.allocator.alloc(Owner, result.layout.len);
        result.holds = try self.allocator.alloc(bool, result.layout.len);
        @memset(result.owners, .{});
        const term = try signature.Term.parse(self.allocator, key);
        defer term.deinit(self.allocator);
        const nodes = result.layout.nodes[0..result.layout.len];
        var at = nodes.len;
        while (at > 0) {
            at -= 1;
            result.holds[at] = false;
            for (nodes[at..][0..nodes[at].span]) |node| {
                if (node.tag == .data) result.holds[at] = true;
            }
            if (nodes[at].tag == .data) {
                const found = term.starting(nodes[at].start) orelse return Error.MalformedModule;
                const digits = term.text(key, term.child(found, 0) orelse return Error.MalformedModule);
                const sorts = term.text(key, term.child(found, 1) orelse return Error.MalformedModule);
                const entry_idx = self.findEntry(sorts) orelse return Error.MalformedModule;
                const sort_val = std.fmt.parseUnsigned(u64, digits, 10) catch layout.max_sorts;
                const sort: u8 = if (sort_val >= self.entries.items[entry_idx].decl.sort_count)
                    layout.empty_sort
                else
                    @intCast(sort_val);
                result.owners[at] = .{ .entry = @intCast(entry_idx), .sort = sort };
            }
        }
        return result;
    }
};

fn encodeKind(tag: @FieldType(signature.Node, "tag")) NodeKind {
    return switch (tag) {
        .data => .data,
        .product => .product,
        .sum => .sum,
        .tensor => .tensor,
        .unit, .boolean, .natural, .real, .coordinate => .scalar,
    };
}

fn appendTyped(out: []u64, cursor: *usize, typed: *const TypedBuild) void {
    const nodes = typed.layout.nodes[0..typed.layout.len];
    for (nodes, 0..) |node, idx| {
        const kind: u64 = @backingInt(encodeKind(node.tag));
        const holds_bit: u64 = @intFromBool(typed.holds[idx]);
        const owner_entry: u64 = typed.owners[idx].entry;
        const span: u64 = @intCast(node.span);
        out[cursor.*] = kind | (holds_bit << 8) | (owner_entry << 16) | (span << 32);
        out[cursor.* + 1] = node.lanes;
        out[cursor.* + 2] = node.count;
        cursor.* += typed_node_words;
    }
}

pub fn compilePlan(allocator: std.mem.Allocator, key: []const u8, mode: signature.Mode) Error!Plan {
    if (!(try holdsData(allocator, key, mode))) {
        const words = try allocator.alloc(u64, static_header_words);
        @memset(words, 0);
        return .{
            .words = words,
            .entries = 0,
            .max_frames = 0,
            .holds_data = false,
        };
    }
    var builder: Builder = .{ .allocator = allocator, .mode = mode };
    defer builder.deinit();
    try signature.tensorsCross(allocator, key);
    try builder.collectDeclarations(key);
    var outer = try builder.buildTyped(key);
    defer outer.deinit(allocator);
    if (!outer.holdsData()) {
        const words = try allocator.alloc(u64, static_header_words);
        @memset(words, 0);
        return .{
            .words = words,
            .entries = 0,
            .max_frames = 0,
            .holds_data = false,
        };
    }
    var max_frames: usize = outer.layout.len;
    var typed_total: usize = outer.layout.len;
    for (builder.ctors.items) |*ctor| {
        ctor.field = try builder.buildTyped(ctor.held.field);
        if (ctor.field.holdsData()) {
            ctor.typed_offset = typed_total;
            typed_total += ctor.field.layout.len;
            max_frames = @max(max_frames, ctor.field.layout.len);
        } else {
            ctor.typed_offset = 0;
        }
    }
    const entries_len = builder.entries.items.len;
    const ctors_len = builder.ctors.items.len;
    const word_count = static_header_words +
        entries_len * entry_words +
        ctors_len * ctor_words +
        typed_total * typed_node_words;
    const words = try allocator.alloc(u64, word_count);
    words[0] = entries_len;
    words[1] = ctors_len;
    words[2] = outer.layout.len;
    words[3] = typed_total;
    var cursor: usize = static_header_words;
    for (builder.entries.items) |entry| {
        words[cursor] = entry.first_ctor;
        words[cursor + 1] = entry.ctor_count;
        cursor += entry_words;
    }
    for (builder.ctors.items) |ctor| {
        words[cursor] = ctor.held.field_lanes;
        words[cursor + 1] = ctor.held.child_count;
        words[cursor + 2] = ctor.held.width;
        words[cursor + 3] = ctor.typed_offset;
        words[cursor + 4] = if (ctor.field.holdsData()) ctor.field.layout.len else 0;
        cursor += ctor_words;
    }
    appendTyped(words, &cursor, &outer);
    for (builder.ctors.items) |*ctor| {
        if (ctor.field.holdsData()) appendTyped(words, &cursor, &ctor.field);
    }
    std.debug.assert(cursor == word_count);
    return .{
        .words = words,
        .entries = entries_len,
        .max_frames = max_frames,
        .holds_data = true,
    };
}

fn walkTyped(
    typed_raw: []const u64,
    start_node: usize,
    node_count: usize,
    values: [*]u64,
    frame_words: []u64,
    visitor: anytype,
) void {
    if (node_count == 0) return;
    const root_meta = typed_raw[start_node * typed_node_words];
    if (((root_meta >> 8) & 1) == 0) return;
    frame_words[0] = start_node;
    frame_words[1] = 0;
    frame_words[2] = 0;
    var depth: usize = 1;
    while (depth > 0) {
        const f_base = (depth - 1) * 3;
        const at: usize = @intCast(frame_words[f_base]);
        const base: u64 = frame_words[f_base + 1];
        const next_idx: u64 = frame_words[f_base + 2];
        const n_base = at * typed_node_words;
        const word0 = typed_raw[n_base];
        const holds_flag = ((word0 >> 8) & 1) != 0;
        if (!holds_flag) {
            depth -= 1;
            continue;
        }
        const kind: NodeKind = @fromBackingInt(@intCast(@as(u8, @truncate(word0))));
        switch (kind) {
            .scalar => depth -= 1,
            .data => {
                const owner_entry: u8 = @truncate(word0 >> 16);
                visitor.visit(&values[@intCast(base)], owner_entry);
                depth -= 1;
            },
            .product => {
                const left_base = (at + 1) * typed_node_words;
                const left_span: usize = @intCast(typed_raw[left_base] >> 32);
                const left_lanes: u64 = typed_raw[left_base + 1];
                if (next_idx == 0) {
                    frame_words[f_base + 2] = 1;
                    const child_f = depth * 3;
                    frame_words[child_f] = at + 1;
                    frame_words[child_f + 1] = base;
                    frame_words[child_f + 2] = 0;
                    depth += 1;
                } else if (next_idx == 1) {
                    frame_words[f_base + 2] = 2;
                    const child_f = depth * 3;
                    frame_words[child_f] = at + 1 + left_span;
                    frame_words[child_f + 1] = base + left_lanes;
                    frame_words[child_f + 2] = 0;
                    depth += 1;
                } else {
                    depth -= 1;
                }
            },
            .sum => {
                const left_base = (at + 1) * typed_node_words;
                const left_span: usize = @intCast(typed_raw[left_base] >> 32);
                const left_lanes: u64 = typed_raw[left_base + 1];
                const tag = values[@intCast(base)];
                if (tag == 0) {
                    frame_words[f_base] = at + 1;
                    frame_words[f_base + 1] = base + 1;
                    frame_words[f_base + 2] = 0;
                } else if (tag == 1) {
                    frame_words[f_base] = at + 1 + left_span;
                    frame_words[f_base + 1] = base + 1 + left_lanes;
                    frame_words[f_base + 2] = 0;
                } else {
                    depth -= 1;
                }
            },
            .tensor => {
                const count = typed_raw[n_base + 2];
                if (next_idx == count) {
                    depth -= 1;
                    continue;
                }
                const elem_lanes = typed_raw[(at + 1) * typed_node_words + 1];
                frame_words[f_base + 2] = next_idx + 1;
                const child_f = depth * 3;
                frame_words[child_f] = at + 1;
                frame_words[child_f + 1] = base + next_idx * elem_lanes;
                frame_words[child_f + 2] = 0;
                depth += 1;
            },
        }
    }
}

const SeedVisitor = struct {
    pin: u64,
    upper: u64,
    record_bits: []u64,
    owner_bytes: []u8,

    fn visit(self: @This(), slot: *u64, owner_entry: u8) void {
        const off = slot.*;
        if (off < self.pin or off >= self.upper) return;
        const idx: usize = @intCast(off - self.pin);
        self.record_bits[idx >> 6] |= (@as(u64, 1) << @intCast(idx & 63));
        if (self.owner_bytes.len != 0) self.owner_bytes[idx] = owner_entry;
    }
};

const RebaseVisitor = struct {
    pin: u64,
    top: u64,
    word_bits: []const u64,
    rank_prefix: []const u64,

    fn visit(self: @This(), slot: *u64, _: u8) void {
        const off = slot.*;
        if (off < self.pin or off >= self.top) return;
        const idx: usize = @intCast(off - self.pin);
        slot.* = self.pin + relocation.rankAt(self.word_bits, self.rank_prefix, idx);
    }
};

pub fn compactArena(workspace: [*]u64, meta_at: u64) callconv(.c) void {
    const meta = workspace + @as(usize, @intCast(meta_at));
    const arena_word: usize = @intCast(meta[0]);
    const pin: u64 = meta[1];
    const top: u64 = workspace[arena_word];
    if (top <= pin) {
        meta[2] = top;
        return;
    }
    const state_word: usize = @intCast(meta[3]);
    const scratch_word: usize = @intCast(meta[4]);
    const scratch_cap: usize = @intCast(meta[5]);
    const plan = meta + runtime_header_words;
    const entries_len: usize = @intCast(plan[0]);
    const ctors_len: usize = @intCast(plan[1]);
    const outer_len: usize = @intCast(plan[2]);
    const typed_len: usize = @intCast(plan[3]);
    if (entries_len == 0 or outer_len == 0) {
        workspace[arena_word] = pin;
        meta[2] = pin;
        return;
    }
    const span: usize = @intCast(top - pin);
    const blocks: usize = (span + 63) / 64;
    const entries_at = static_header_words;
    const ctors_at = entries_at + entries_len * entry_words;
    const typed_at = ctors_at + ctors_len * ctor_words;
    const entries_raw = plan[entries_at..ctors_at];
    const ctors_raw = plan[ctors_at..typed_at];
    const typed_raw = plan[typed_at .. typed_at + typed_len * typed_node_words];

    const scratch = workspace[scratch_word .. scratch_word + scratch_cap];
    const record_bits = scratch[0..blocks];
    const word_bits = scratch[blocks .. 2 * blocks];
    const rank_prefix = scratch[2 * blocks .. 3 * blocks + 1];
    const owner_words_len: usize = if (entries_len > 1) (span + 7) / 8 else 0;
    const owner_start = 3 * blocks + 1;
    const owner_bytes: []u8 = if (entries_len > 1)
        std.mem.sliceAsBytes(scratch[owner_start .. owner_start + owner_words_len])[0..span]
    else
        &.{};
    const frame_words = scratch[owner_start + owner_words_len ..];

    @memset(record_bits, 0);
    @memset(word_bits, 0);

    walkTyped(
        typed_raw,
        0,
        outer_len,
        workspace + state_word,
        frame_words,
        SeedVisitor{
            .pin = pin,
            .upper = top,
            .record_bits = record_bits,
            .owner_bytes = owner_bytes,
        },
    );

    const arena_nodes = workspace + arena_word + 1;
    var blk = blocks;
    while (blk > 0) {
        blk -= 1;
        var cursor_mask: u64 = std.math.maxInt(u64);
        while (true) {
            const masked = record_bits[blk] & cursor_mask;
            if (masked == 0) break;
            const bit: u6 = @intCast(63 - @clz(masked));
            cursor_mask = if (bit == 0) 0 else (@as(u64, 1) << bit) - 1;
            const idx: usize = (blk << 6) | bit;
            const off: u64 = pin + idx;
            const entry_idx: usize = if (entries_len > 1) owner_bytes[idx] else 0;
            const first_ctor: usize = @intCast(entries_raw[entry_idx * entry_words]);
            const ctor_count: usize = @intCast(entries_raw[entry_idx * entry_words + 1]);
            const off_usize: usize = @intCast(off);
            const local_tag = arena_nodes[off_usize];
            std.debug.assert(local_tag < ctor_count);
            const c_base = (first_ctor + @as(usize, @intCast(local_tag))) * ctor_words;
            const field_lanes: usize = @intCast(ctors_raw[c_base]);
            const child_count: usize = @intCast(ctors_raw[c_base + 1]);
            const width: usize = @intCast(ctors_raw[c_base + 2]);
            const f_typed_off: usize = @intCast(ctors_raw[c_base + 3]);
            const f_typed_len: usize = @intCast(ctors_raw[c_base + 4]);
            relocation.setRange(word_bits, idx, width);
            if (f_typed_len != 0) {
                walkTyped(
                    typed_raw,
                    f_typed_off,
                    f_typed_len,
                    arena_nodes + off_usize + 1,
                    frame_words,
                    SeedVisitor{
                        .pin = pin,
                        .upper = off,
                        .record_bits = record_bits,
                        .owner_bytes = owner_bytes,
                    },
                );
            }
            for (0..child_count) |child_i| {
                const c_off = arena_nodes[off_usize + 1 + field_lanes + child_i];
                if (c_off >= pin and c_off < off) {
                    const c_idx: usize = @intCast(c_off - pin);
                    record_bits[c_idx >> 6] |= (@as(u64, 1) << @intCast(c_idx & 63));
                    if (owner_bytes.len != 0) owner_bytes[c_idx] = @intCast(entry_idx);
                }
            }
        }
    }

    const running = relocation.ranks(word_bits, rank_prefix);
    if (running == 0) {
        workspace[arena_word] = pin;
        meta[2] = pin;
        return;
    }

    const rebaser: RebaseVisitor = .{
        .pin = pin,
        .top = top,
        .word_bits = word_bits,
        .rank_prefix = rank_prefix,
    };

    for (0..blocks) |b_i| {
        var starts = record_bits[b_i];
        while (starts != 0) {
            const bit: u6 = @intCast(@ctz(starts));
            starts &= starts - 1;
            const idx: usize = (b_i << 6) | bit;
            const src: usize = @intCast(pin + idx);
            const dst: usize = @intCast(pin + relocation.rankAt(word_bits, rank_prefix, idx));
            const entry_idx: usize = if (entries_len > 1) owner_bytes[idx] else 0;
            const first_ctor: usize = @intCast(entries_raw[entry_idx * entry_words]);
            const local_tag = arena_nodes[src];
            const c_base = (first_ctor + @as(usize, @intCast(local_tag))) * ctor_words;
            const field_lanes: usize = @intCast(ctors_raw[c_base]);
            const child_count: usize = @intCast(ctors_raw[c_base + 1]);
            const width: usize = @intCast(ctors_raw[c_base + 2]);
            const f_typed_off: usize = @intCast(ctors_raw[c_base + 3]);
            const f_typed_len: usize = @intCast(ctors_raw[c_base + 4]);
            if (dst != src) {
                std.mem.copyForwards(u64, arena_nodes[dst .. dst + width], arena_nodes[src .. src + width]);
            }
            if (f_typed_len != 0) {
                walkTyped(
                    typed_raw,
                    f_typed_off,
                    f_typed_len,
                    arena_nodes + dst + 1,
                    frame_words,
                    rebaser,
                );
            }
            for (0..child_count) |child_i| {
                rebaser.visit(&arena_nodes[dst + 1 + field_lanes + child_i], 0);
            }
        }
    }

    walkTyped(typed_raw, 0, outer_len, workspace + state_word, frame_words, rebaser);
    workspace[arena_word] = pin + running;
    meta[2] = pin + running;
}
