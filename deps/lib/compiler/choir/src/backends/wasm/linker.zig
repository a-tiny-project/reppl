const std = @import("std");
const alloc_arena = @import("alloc_arena");
const emit = @import("emit.zig");
const host_module = @import("host_module.zig");

const Allocator = std.mem.Allocator;

pub const Error = Allocator.Error || error{Unlinkable};

pub const Patch = struct {
    function: u32,
    at: u32,
    table_global: u32,
    index: u32,
};

pub const OwnedRange = struct {
    start: u32,
    count: u32,
};

pub const Batch = struct {
    gpa: Allocator,
    arena: alloc_arena.Arena,
    signatures: std.ArrayList(emit.FuncType) = .empty,
    functions: std.ArrayList(emit.CompiledFunction) = .empty,
    shared: std.AutoHashMapUnmanaged(u64, u32) = .empty,

    pub fn init(gpa: Allocator) Batch {
        return .{ .gpa = gpa, .arena = alloc_arena.Arena.init(gpa) };
    }

    pub fn deinit(batch: *Batch) void {
        batch.arena.deinit();
    }

    pub fn signature(batch: *Batch, wanted: emit.FuncType) Allocator.Error!u32 {
        for (batch.signatures.items, 0..) |known, index| {
            if (std.mem.eql(host_module.ValueType, known.params, wanted.params) and
                std.mem.eql(host_module.ValueType, known.results, wanted.results))
            {
                return @intCast(index);
            }
        }
        const a = batch.arena.allocator();
        try batch.signatures.append(a, .{
            .params = try a.dupe(host_module.ValueType, wanted.params),
            .results = try a.dupe(host_module.ValueType, wanted.results),
        });
        return @intCast(batch.signatures.items.len - 1);
    }

    pub fn addUnit(
        batch: *Batch,
        signatures: []const emit.FuncType,
        functions: []const emit.CompiledFunction,
        own: u32,
        patches: []const Patch,
    ) Error!u32 {
        if (own > functions.len) return error.Unlinkable;
        const a = batch.arena.allocator();
        const bodies = try a.alloc([]u8, functions.len);
        for (functions, bodies) |function, *body| body.* = try a.dupe(u8, function.body);
        for (patches) |patch| {
            if (patch.function >= bodies.len) return error.Unlinkable;
            rebind(bodies[patch.function], patch.at, patch.table_global, patch.index);
        }
        const map = try a.alloc(u32, signatures.len);
        for (signatures, map) |wanted, *to| to.* = try batch.signature(wanted);
        const calls = try a.alloc(u32, bodies.len);
        const base: u32 = @intCast(batch.functions.items.len);
        for (calls[0..own], 0..) |*to, index| to.* = base + @as(u32, @intCast(index));
        for (functions[0..own], bodies[0..own]) |function, body| {
            try batch.functions.append(a, .{
                .signature = map[function.signature],
                .locals = try a.dupe(emit.LocalRun, function.locals),
                .body = body,
                .branch_hints = try a.dupe(emit.BranchHint, function.branch_hints),
            });
        }
        for (functions[own..], bodies[own..], calls[own..]) |function, body, *to| {
            const moved = try renumberWithHints(a, body, function.branch_hints, map, &.{});
            to.* = try batch.share(.{
                .signature = map[function.signature],
                .locals = function.locals,
                .body = moved.body,
                .branch_hints = moved.hints,
            });
        }
        for (batch.functions.items[base..][0..own]) |*function| {
            const moved = try renumberWithHints(a, function.body, function.branch_hints, map, calls);
            function.body = moved.body;
            function.branch_hints = moved.hints;
        }
        return base;
    }

    pub fn seed(batch: *Batch, bytes: []const u8, owned_ranges: []const OwnedRange) Error!void {
        if (batch.functions.items.len != 0 or batch.signatures.items.len != 0) return error.Unlinkable;
        errdefer {
            const gpa = batch.gpa;
            batch.deinit();
            batch.* = .init(gpa);
        }
        const a = batch.arena.allocator();
        if (bytes.len < 8) return error.Unlinkable;
        var r: Reader = .{ .bytes = bytes, .at = 8 };
        var types: []u32 = &.{};
        var hint_section: ?[]const u8 = null;
        var locals_sizes: []u32 = &.{};
        while (r.at < bytes.len) {
            const id = try r.byte();
            const size = try r.uleb();
            const end = r.at + size;
            if (end > bytes.len) return error.Unlinkable;
            switch (id) {
                0 => {
                    var sec: Reader = .{ .bytes = bytes[r.at..end] };
                    const name_len = try sec.uleb();
                    if (sec.at + name_len <= sec.bytes.len and std.mem.eql(u8, sec.bytes[sec.at..][0..name_len], host_module.branch_hint_section)) {
                        hint_section = sec.bytes[sec.at + name_len ..];
                    }
                },
                1 => for (0..try r.uleb()) |_| {
                    if (try r.byte() != 0x60) return error.Unlinkable;
                    const params = try a.alloc(host_module.ValueType, try r.uleb());
                    for (params) |*param| param.* = @fromBackingInt(try r.byte());
                    const results = try a.alloc(host_module.ValueType, try r.uleb());
                    for (results) |*result| result.* = @fromBackingInt(try r.byte());
                    try batch.signatures.append(a, .{ .params = params, .results = results });
                },
                3 => {
                    types = try a.alloc(u32, try r.uleb());
                    for (types) |*t| t.* = @intCast(try r.uleb());
                },
                10 => {
                    const bodies = try r.uleb();
                    if (bodies != types.len) return error.Unlinkable;
                    locals_sizes = try a.alloc(u32, types.len);
                    for (types, locals_sizes) |t, *locals_len| {
                        const length = try r.uleb();
                        const body_start = r.at;
                        const stop = r.at + length;
                        const locals = try a.alloc(emit.LocalRun, try r.uleb());
                        for (locals) |*group| {
                            group.* = .{
                                .count = @intCast(try r.uleb()),
                                .ty = @fromBackingInt(try r.byte()),
                            };
                        }
                        if (stop > bytes.len or stop <= r.at or bytes[stop - 1] != 0x0b) return error.Unlinkable;
                        locals_len.* = @intCast(r.at - body_start);
                        try batch.functions.append(a, .{
                            .signature = t,
                            .locals = locals,
                            .body = try a.dupe(u8, bytes[r.at .. stop - 1]),
                        });
                        r.at = stop;
                    }
                },
                else => {},
            }
            r.at = end;
        }
        if (hint_section) |sec_bytes| {
            var hr: Reader = .{ .bytes = sec_bytes };
            const hinted_count = try hr.uleb();
            for (0..@intCast(hinted_count)) |_| {
                const func_idx: usize = @intCast(try hr.uleb());
                const count: usize = @intCast(try hr.uleb());
                if (func_idx >= batch.functions.items.len) return error.Unlinkable;
                const hints = try a.alloc(emit.BranchHint, count);
                const header_len = locals_sizes[func_idx];
                for (hints) |*hint| {
                    const raw_offset: u32 = @intCast(try hr.uleb());
                    const payload_len = try hr.uleb();
                    if (payload_len != 1 or raw_offset < header_len) return error.Unlinkable;
                    const value = try hr.byte();
                    hint.* = .{ .offset = raw_offset - header_len, .likely = value != 0 };
                }
                batch.functions.items[func_idx].branch_hints = hints;
            }
        }
        const owned = try a.alloc(bool, batch.functions.items.len);
        @memset(owned, false);
        for (owned_ranges) |range| {
            if (range.start + range.count > batch.functions.items.len) return error.Unlinkable;
            @memset(owned[range.start..][0..range.count], true);
        }
        for (batch.functions.items, owned, 0..) |function, mine, index| {
            if (!mine) try batch.shared.put(a, fingerprint(function), @intCast(index));
        }
    }

    pub fn write(
        batch: *const Batch,
        gpa: Allocator,
        host: []const u8,
        windowed: bool,
        references: u32,
        custom: []const host_module.Custom,
    ) Allocator.Error![]u8 {
        return host_module.write(gpa, .{
            .host = host,
            .signatures = batch.signatures.items,
            .functions = batch.functions.items,
            .window = windowed,
            .references = references != 0,
            .custom = custom,
        });
    }

    fn share(batch: *Batch, function: emit.CompiledFunction) Allocator.Error!u32 {
        const a = batch.arena.allocator();
        const index: u32 = @intCast(batch.functions.items.len);
        const slot = try batch.shared.getOrPut(a, fingerprint(function));
        if (slot.found_existing) {
            const held = batch.functions.items[slot.value_ptr.*];
            if (held.signature == function.signature and
                sameLocals(held.locals, function.locals) and
                sameHints(held.branch_hints, function.branch_hints) and
                std.mem.eql(u8, held.body, function.body))
            {
                return slot.value_ptr.*;
            }
        } else {
            slot.value_ptr.* = index;
        }
        try batch.functions.append(a, .{
            .signature = function.signature,
            .locals = try a.dupe(emit.LocalRun, function.locals),
            .body = function.body,
            .branch_hints = try a.dupe(emit.BranchHint, function.branch_hints),
        });
        return index;
    }
};

fn fingerprint(function: emit.CompiledFunction) u64 {
    var h = std.hash.Wyhash.init(function.signature);
    for (function.locals) |group| {
        h.update(std.mem.asBytes(&group.count));
        h.update(&.{@backingInt(group.ty)});
    }
    for (function.branch_hints) |hint| {
        h.update(std.mem.asBytes(&hint.offset));
        h.update(&.{@intFromBool(hint.likely)});
    }
    h.update(function.body);
    return h.final();
}

fn sameLocals(left: []const emit.LocalRun, right: []const emit.LocalRun) bool {
    if (left.len != right.len) return false;
    for (left, right) |l, r| if (l.count != r.count or l.ty != r.ty) return false;
    return true;
}

fn sameHints(left: []const emit.BranchHint, right: []const emit.BranchHint) bool {
    if (left.len != right.len) return false;
    for (left, right) |l, r| if (l.offset != r.offset or l.likely != r.likely) return false;
    return true;
}

fn writeMinimalUleb(dst: []u8, given: u64) usize {
    var value = given;
    var pos: usize = 0;
    while (true) {
        const low: u8 = @truncate(value & 0x7f);
        value >>= 7;
        if (value == 0) {
            dst[pos] = low;
            return pos + 1;
        }
        dst[pos] = low | 0x80;
        pos += 1;
    }
}

pub fn rebind(body: []u8, at: u32, table_global: u32, index: u32) void {
    std.debug.assert(body[at - 1] == 0x42);
    const start = at - 1;
    const stop = at + 10;
    var pos: usize = start;
    body[pos] = 0x23;
    pos += 1;
    pos += writeMinimalUleb(body[pos..stop], table_global);
    body[pos] = 0x29;
    body[pos + 1] = 0x03;
    pos += 2;
    pos += writeMinimalUleb(body[pos..stop], @as(u64, index) * 8);
    std.debug.assert(pos <= stop);
    @memset(body[pos..stop], 0x01);
}

const Reader = struct {
    bytes: []const u8,
    at: usize = 0,

    fn byte(r: *Reader) error{Unlinkable}!u8 {
        if (r.at >= r.bytes.len) return error.Unlinkable;
        r.at += 1;
        return r.bytes[r.at - 1];
    }

    fn uleb(r: *Reader) error{Unlinkable}!u64 {
        var value: u64 = 0;
        var shift: u7 = 0;
        while (true) {
            const b = try r.byte();
            if (shift < 64) value |= @as(u64, b & 0x7f) << @intCast(shift);
            if (b & 0x80 == 0) return value;
            shift += 7;
            if (shift > 70) return error.Unlinkable;
        }
    }

    fn skip(r: *Reader, n: usize) error{Unlinkable}!void {
        if (r.at + n > r.bytes.len) return error.Unlinkable;
        r.at += n;
    }
};

fn putUleb(a: Allocator, out: *std.ArrayList(u8), given: u64) Allocator.Error!void {
    var value = given;
    while (true) {
        const low: u8 = @truncate(value & 0x7f);
        value >>= 7;
        if (value == 0) return out.append(a, low);
        try out.append(a, low | 0x80);
    }
}

const Renumbered = struct {
    body: []u8,
    hints: []const emit.BranchHint,
};

pub fn renumber(a: Allocator, body: []const u8, signatures: []const u32, calls: []const u32) Error![]u8 {
    return (try renumberWithHints(a, body, &.{}, signatures, calls)).body;
}

fn renumberWithHints(a: Allocator, body: []const u8, hints: []const emit.BranchHint, signatures: []const u32, calls: []const u32) Error!Renumbered {
    var out: std.ArrayList(u8) = .empty;
    try out.ensureTotalCapacity(a, body.len + 8);
    var moved_hints: []emit.BranchHint = &.{};
    if (hints.len != 0) moved_hints = try a.alloc(emit.BranchHint, hints.len);
    var next_hint: usize = 0;
    var r: Reader = .{ .bytes = body };
    var copied: usize = 0;
    while (r.at < body.len) {
        const inst_pos = r.at;
        while (next_hint < hints.len and hints[next_hint].offset <= inst_pos) : (next_hint += 1) {
            moved_hints[next_hint] = .{
                .offset = @intCast(out.items.len + (hints[next_hint].offset - copied)),
                .likely = hints[next_hint].likely,
            };
        }
        const op = try r.byte();
        switch (op) {
            0x00, 0x01, 0x05, 0x0b, 0x0f, 0x1a, 0x1b, 0x45...0xc4 => {},
            0x02, 0x03, 0x04 => switch (try r.byte()) {
                0x40, 0x7f, 0x7e, 0x7d, 0x7c => {},
                else => return error.Unlinkable,
            },
            0x0c, 0x0d, 0x20, 0x21, 0x22, 0x23, 0x24 => _ = try r.uleb(),
            0x0e => {
                const targets = try r.uleb();
                for (0..targets + 1) |_| _ = try r.uleb();
            },
            0x10, 0x11, 0x12, 0x13 => {
                const start = r.at;
                const index = try r.uleb();
                try out.appendSlice(a, body[copied..start]);
                const indirect = op == 0x11 or op == 0x13;
                const table = if (indirect) signatures else calls;
                const mapped: u64 = if (index < table.len) table[index] else return error.Unlinkable;
                try putUleb(a, &out, mapped);
                copied = r.at;
                if (indirect) _ = try r.uleb();
            },
            0x28...0x3e => {
                _ = try r.uleb();
                _ = try r.uleb();
            },
            0x3f, 0x40 => try r.skip(1),
            0x41, 0x42 => _ = try r.uleb(),
            0x43 => try r.skip(4),
            0x44 => try r.skip(8),
            0xfc => switch (try r.uleb()) {
                0...7 => {},
                10 => try r.skip(2),
                11 => try r.skip(1),
                else => return error.Unlinkable,
            },
            else => return error.Unlinkable,
        }
    }
    while (next_hint < hints.len) : (next_hint += 1) {
        moved_hints[next_hint] = .{
            .offset = @intCast(out.items.len + (hints[next_hint].offset - copied)),
            .likely = hints[next_hint].likely,
        };
    }
    try out.appendSlice(a, body[copied..]);
    return .{ .body = out.items, .hints = moved_hints };
}

pub fn customSection(bytes: []const u8, wanted: []const u8) ?[]const u8 {
    if (bytes.len < 8) return null;
    var r: Reader = .{ .bytes = bytes, .at = 8 };
    while (r.at < bytes.len) {
        const id = r.byte() catch return null;
        const size = r.uleb() catch return null;
        const end = r.at + size;
        if (end > bytes.len) return null;
        if (id == 0) {
            var sec: Reader = .{ .bytes = bytes[r.at..end] };
            const name_len = sec.uleb() catch return null;
            if (sec.at + name_len <= sec.bytes.len) {
                const name = sec.bytes[sec.at..][0..name_len];
                if (std.mem.eql(u8, name, wanted)) return sec.bytes[sec.at + name_len ..];
            }
        }
        r.at = end;
    }
    return null;
}
