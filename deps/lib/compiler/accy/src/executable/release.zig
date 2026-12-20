const std = @import("std");
const control = @import("control.zig");
const canonical = @import("../preparation/root.zig").control;

pub const CertificateError = control.Error || error{ CertificateCapacity, CertificateWork };
pub const Error = CertificateError || error{ShadowMismatch};

pub const Limits = struct {
    words: usize = 1024 * 1024,
    work: usize = 64 * 1024 * 1024,
};

pub const Preparation = union(enum) {
    conservative,
    refused: enum { capacity, work },
    prepared: Certificate,

    pub fn init(allocator: std.mem.Allocator, program: *const control.Program, outputs: []const canonical.Value, limits: Limits) control.Error!Preparation {
        var certificate = Certificate.init(allocator, program, outputs, limits) catch |err| switch (err) {
            error.CertificateCapacity => return .{ .refused = .capacity },
            error.CertificateWork => return .{ .refused = .work },
            else => return @errorCast(err),
        };
        if (certificate.candidates.len == 0) {
            certificate.deinit();
            return .conservative;
        }
        return .{ .prepared = certificate };
    }

    pub fn deinit(self: *Preparation) void {
        switch (self.*) {
            .prepared => |*certificate| certificate.deinit(),
            .conservative, .refused => {},
        }
        self.* = undefined;
    }

    pub fn metadataBytes(self: *const Preparation) control.Error!usize {
        return switch (self.*) {
            .prepared => |*certificate| certificate.metadataBytes(),
            .conservative, .refused => 0,
        };
    }
};

pub const Certificate = struct {
    allocator: std.mem.Allocator,
    tape: canonical.Tape,
    indices: []usize,
    candidates: []canonical.Value,
    live: []usize,
    words: usize,
    spent: usize,

    pub fn init(allocator: std.mem.Allocator, program: *const control.Program, outputs: []const canonical.Value, limits: Limits) CertificateError!Certificate {
        const value_count = program.value_count;
        for (outputs) |value| if (value >= value_count) return error.InvalidControl;
        const indices = try allocator.alloc(usize, value_count);
        errdefer allocator.free(indices);
        @memset(indices, std.math.maxInt(usize));
        var candidates: std.ArrayListUnmanaged(canonical.Value) = .empty;
        errdefer candidates.deinit(allocator);
        for (program.frames) |frame| {
            const loop = program.tape.instructions[frame.begin].begin;
            for (loop.carries) |carry| {
                for (control.carryDefinitions(loop, carry)) |defined| {
                    const value = defined orelse continue;
                    if (indices[value] != std.math.maxInt(usize)) continue;
                    indices[value] = candidates.items.len;
                    try candidates.append(allocator, value);
                }
            }
        }
        const words = control.Versions.words(candidates.items.len);
        const rows = std.math.mul(usize, program.tape.instructions.len, 2) catch return error.CertificateCapacity;
        const row_count = std.math.add(usize, rows, 1) catch return error.CertificateCapacity;
        const count = std.math.mul(usize, row_count, words) catch return error.CertificateCapacity;
        if (count > limits.words) return error.CertificateCapacity;
        const live = try allocator.alloc(usize, count);
        errdefer allocator.free(live);
        @memset(live, 0);
        const scratch = try allocator.alloc(usize, words);
        defer allocator.free(scratch);
        var result: Certificate = .{ .allocator = allocator, .tape = program.tape, .indices = indices, .candidates = try candidates.toOwnedSlice(allocator), .live = live, .words = words, .spent = 0 };
        errdefer allocator.free(result.candidates);
        for (outputs) |value| {
            result.mark(result.row(rows), value, true);
        }
        var changed = true;
        while (changed) {
            changed = false;
            var pc = program.tape.instructions.len;
            while (pc != 0) {
                pc -= 1;
                const instruction = program.tape.instructions[pc];
                const phases: usize = if (instruction == .end) 2 else 1;
                for (0..phases) |phase| {
                    const cost = words + switch (instruction) {
                        .launch => |launch| launch.buffers.len,
                        .begin => |loop| loop.carries.len * 4,
                        .end => program.tape.instructions[program.frames[program.instruction_frame[pc]].begin].begin.carries.len * 4,
                    } + 1;
                    if (cost > limits.work -| result.spent) return error.CertificateWork;
                    result.spent += cost;
                    var successor = pc + 1;
                    switch (instruction) {
                        .begin => |loop| if (loop.trips == 0) {
                            successor = program.frames[program.instruction_frame[pc]].end + 1;
                        },
                        .end => if (phase == 1) {
                            const frame = program.frames[program.instruction_frame[pc]];
                            if (program.tape.instructions[frame.begin].begin.trips <= 1) continue;
                            successor = frame.begin + 1;
                        },
                        .launch => {},
                    }
                    result.entry(program, scratch, successor);
                    switch (instruction) {
                        .launch => |launch| for (launch.buffers) |binding| result.use(scratch, binding.view.source),
                        .begin => |loop| {
                            var index = loop.carries.len;
                            while (index != 0) {
                                index -= 1;
                                const carry = loop.carries[index];
                                result.mark(scratch, carry.input_value, false);
                                if (loop.trips == 0) result.mark(scratch, carry.result_value, false) else if (carry.takesVersions()) result.mark(scratch, carry.output_value, false);
                                result.use(scratch, carry.initial.source);
                            }
                        },
                        .end => {
                            const loop = program.tape.instructions[program.frames[program.instruction_frame[pc]].begin].begin;
                            for (loop.carries) |carry| {
                                result.mark(scratch, carry.input_value, false);
                                if (phase == 0) result.mark(scratch, carry.result_value, false) else if (carry.takesVersions()) result.mark(scratch, carry.output_value, false);
                            }
                            for (loop.carries) |carry| result.use(scratch, carry.outputSource());
                            if (loop.proceed) |value| result.mark(scratch, value, true);
                        },
                    }
                    const destination = result.row(pc * 2 + phase);
                    for (destination, scratch) |*prior, next| {
                        changed = changed or prior.* != next;
                        prior.* = next;
                    }
                }
            }
        }
        return result;
    }

    pub fn deinit(self: *Certificate) void {
        self.allocator.free(self.indices);
        self.allocator.free(self.candidates);
        self.allocator.free(self.live);
        self.* = undefined;
    }

    pub fn metadataBytes(self: *const Certificate) control.Error!usize {
        const indices = std.math.mul(usize, self.indices.len, @sizeOf(usize)) catch return error.ControlOverflow;
        const candidates = std.math.mul(usize, self.candidates.len, @sizeOf(canonical.Value)) catch return error.ControlOverflow;
        const live = std.math.mul(usize, self.live.len, @sizeOf(usize)) catch return error.ControlOverflow;
        const cells = std.math.add(usize, indices, candidates) catch return error.ControlOverflow;
        return std.math.add(usize, cells, live) catch return error.ControlOverflow;
    }

    fn row(self: *const Certificate, index: usize) []usize {
        return self.live[index * self.words ..][0..self.words];
    }

    fn entry(self: *const Certificate, program: *const control.Program, destination: []usize, pc: usize) void {
        @memcpy(destination, self.row(pc * 2));
        if (pc == program.tape.instructions.len or program.tape.instructions[pc] != .end) return;
        const frame = program.frames[program.instruction_frame[pc]];
        if (program.tape.instructions[frame.begin].begin.trips <= 1) return;
        for (destination, self.row(pc * 2 + 1)) |*word, other| word.* |= other;
    }

    fn mark(self: *const Certificate, bits: []usize, value: canonical.Value, present: bool) void {
        const index = self.indices[value];
        if (index == std.math.maxInt(usize)) return;
        const mask = @as(usize, 1) << @intCast(index % @bitSizeOf(usize));
        if (present) bits[index / @bitSizeOf(usize)] |= mask else bits[index / @bitSizeOf(usize)] &= ~mask;
    }

    fn use(self: *const Certificate, bits: []usize, source: canonical.Reference) void {
        switch (source) {
            .value => |value| self.mark(bits, value, true),
            .carry => {},
        }
    }

    pub fn liveBefore(self: *const Certificate, cursor: *const control.Cursor, candidate: usize) bool {
        return holds(self.liveRow(cursor), candidate);
    }

    pub fn liveRow(self: *const Certificate, cursor: *const control.Cursor) []const usize {
        const program = cursor.program;
        std.debug.assert(program.tape.instructions.ptr == self.tape.instructions.ptr and program.tape.instructions.len == self.tape.instructions.len);
        std.debug.assert(program.value_count == self.indices.len);
        var final = true;
        if (self.tape.instructions[cursor.pc] == .end) {
            final = cursor.finalTrip(program.instruction_frame[cursor.pc]);
        }
        return self.rowAt(cursor.pc, final);
    }

    pub fn liveAt(self: *const Certificate, pc: usize, final: bool, candidate: usize) bool {
        return holds(self.rowAt(pc, final), candidate);
    }

    fn rowAt(self: *const Certificate, pc: usize, final: bool) []const usize {
        const phase = @intFromBool(self.tape.instructions[pc] == .end and !final);
        return self.row(pc * 2 + phase);
    }

    pub fn holds(live: []const usize, candidate: usize) bool {
        return live[candidate / @bitSizeOf(usize)] & (@as(usize, 1) << @intCast(candidate % @bitSizeOf(usize))) != 0;
    }
};

pub const Shadow = struct {
    const Allocation = struct { visit: u64, pc: usize, carry: usize, serial: u64 };
    const Logical = struct {
        origin: union(enum) { static: usize, event: Allocation },
        physical: ?usize = null,
        shape: control.View,
    };
    const Carry = struct { initial: ?Logical = null, current: ?Logical = null, next: ?Logical = null };

    allocator: std.mem.Allocator,
    certificate: *const Certificate,
    base: []const ?control.View,
    values: []?Logical,
    carries: []Carry,
    oracle: control.Bindings,
    references: []u32,
    events: []?Allocation,
    pool: []const control.View,
    maxima: []usize,
    released: []bool,
    event: u64 = 0,
    releases: usize = 0,
    observations: usize = 0,
    allocations: usize = 0,
    reuses: usize = 0,
    maximum: usize = 0,

    pub fn init(allocator: std.mem.Allocator, certificate: *const Certificate, production: *const control.Bindings) Error!Shadow {
        const values = try allocator.alloc(?Logical, production.values.len);
        errdefer allocator.free(values);
        @memset(values, null);
        const carries = try allocator.alloc(Carry, production.carries.len);
        errdefer allocator.free(carries);
        @memset(carries, .{});
        const oracle_values = try allocator.alloc(?control.View, values.len);
        errdefer allocator.free(oracle_values);
        const oracle_carries = try allocator.alloc(control.CarryState, carries.len);
        errdefer allocator.free(oracle_carries);
        const oracle_released = try allocator.alloc(usize, production.released.len);
        errdefer allocator.free(oracle_released);
        const references = try allocator.alloc(u32, production.versions.references.len);
        errdefer allocator.free(references);
        @memset(references, 0);
        const events = try allocator.alloc(?Allocation, references.len);
        errdefer allocator.free(events);
        @memset(events, null);
        const maxima = try allocator.alloc(usize, references.len);
        errdefer allocator.free(maxima);
        @memset(maxima, 0);
        const released = try allocator.alloc(bool, values.len);
        @memset(released, false);
        var oracle = production.*;
        oracle.values = oracle_values;
        oracle.carries = oracle_carries;
        oracle.released = oracle_released;
        return .{ .allocator = allocator, .certificate = certificate, .base = production.base, .values = values, .carries = carries, .oracle = oracle, .references = references, .events = events, .pool = production.versions.views, .maxima = maxima, .released = released };
    }

    pub fn deinit(self: *Shadow) void {
        self.allocator.free(self.values);
        self.allocator.free(self.carries);
        self.allocator.free(self.oracle.values);
        self.allocator.free(self.oracle.carries);
        self.allocator.free(self.oracle.released);
        self.allocator.free(self.references);
        self.allocator.free(self.events);
        self.allocator.free(self.maxima);
        self.allocator.free(self.released);
        self.* = undefined;
    }

    fn value(self: *const Shadow, id: canonical.Value) Error!Logical {
        if (self.released[id]) return error.ReleasedControlValue;
        if (self.values[id]) |view| return view;
        const base = self.base[id] orelse return error.UnboundControlValue;
        return .{ .origin = .{ .static = base.allocation }, .shape = base };
    }

    fn resolve(self: *const Shadow, cursor: *const control.Cursor, expression: canonical.View) Error!Logical {
        var result = switch (expression.source) {
            .value => |id| try self.value(id),
            .carry => |reference| blk: {
                for (cursor.program.frames, cursor.frames) |frame, activation| {
                    if (frame.id != reference.frame or !activation.active) continue;
                    const carry = self.carries[frame.carry_offset + reference.index];
                    break :blk switch (reference.role) {
                        .initial => carry.initial,
                        .current => carry.current,
                        .next => carry.next,
                    } orelse return error.InvalidControl;
                }
                return error.InvalidControl;
            },
        };
        result.shape = try result.shape.resolve(cursor, expression);
        return result;
    }

    fn compare(self: *Shadow, expected: Logical, actual: control.View) Error!void {
        switch (expected.origin) {
            .static => |allocation| if (actual.version != null or actual.allocation != allocation) return error.ShadowMismatch,
            .event => |event| {
                const index = actual.version orelse return error.ShadowMismatch;
                if (index >= self.events.len or expected.physical != index or !std.meta.eql(self.events[index], @as(?Allocation, event)) or actual.allocation != expected.shape.allocation) return error.ShadowMismatch;
            },
        }
        if (actual.allocation_bytes != expected.shape.allocation_bytes or actual.byte_offset != expected.shape.byte_offset or actual.logical_elements != expected.shape.logical_elements or actual.footprint_bytes != expected.shape.footprint_bytes) return error.ShadowMismatch;
        self.observations += 1;
    }

    fn replace(self: *Shadow, destination: *?Logical, source: ?Logical) Error!void {
        if (source) |view| if (view.physical) |index| {
            if (view.origin != .event or !std.meta.eql(self.events[index], @as(?Allocation, view.origin.event))) return error.ShadowMismatch;
            self.references[index] += 1;
        };
        if (destination.*) |view| if (view.physical) |index| {
            if (self.references[index] == 0 or !std.meta.eql(self.events[index], @as(?Allocation, view.origin.event))) return error.ShadowMismatch;
            self.references[index] -= 1;
        };
        destination.* = source;
    }

    fn define(self: *Shadow, id: canonical.Value, view: Logical) Error!void {
        try self.replace(&self.values[id], view);
        self.released[id] = false;
    }

    fn fresh(self: *Shadow, cursor: *const control.Cursor, carry: usize, shape: Logical, actual: control.View, production: *const control.Bindings) Error!Logical {
        const index = actual.version orelse return error.ShadowMismatch;
        if (index >= self.references.len or self.references[index] != 0) return error.ShadowMismatch;
        const declared = production.versions.views[index];
        if (actual.allocation != declared.allocation or declared.byte_offset != 0 or declared.footprint_bytes != shape.shape.footprint_bytes or declared.allocation_bytes < shape.shape.footprint_bytes) return error.ShadowMismatch;
        self.reuses += @intFromBool(self.events[index] != null);
        self.event += 1;
        const event: Allocation = .{ .visit = cursor.visits, .pc = cursor.pc, .carry = carry, .serial = self.event };
        self.events[index] = event;
        self.allocations += 1;
        var live: usize = 1;
        var class_live: usize = 1;
        var last = index;
        for (self.references, self.pool, 0..) |count, view, physical| {
            live += @intFromBool(count != 0);
            if (view.footprint_bytes == declared.footprint_bytes) {
                class_live += @intFromBool(count != 0);
                last = physical;
            }
        }
        self.maximum = @max(self.maximum, live);
        self.maxima[last] = @max(self.maxima[last], class_live);
        var expected = shape.shape;
        expected.allocation = declared.allocation;
        expected.allocation_bytes = declared.allocation_bytes;
        expected.byte_offset = 0;
        const result: Logical = .{ .origin = .{ .event = event }, .physical = index, .shape = expected };
        try self.compare(result, actual);
        return result;
    }

    fn audit(self: *Shadow, production: *const control.Bindings) Error!void {
        var live: usize = 0;
        var class_live: usize = 0;
        for (self.references, production.versions.references, 0..) |expected, actual, index| {
            const occupied = production.versions.occupied[index / @bitSizeOf(usize)] & (@as(usize, 1) << @intCast(index % @bitSizeOf(usize))) != 0;
            if (actual != expected or occupied != (expected != 0)) return error.ShadowMismatch;
            live += @intFromBool(expected != 0);
            class_live += @intFromBool(expected != 0);
            if (index + 1 == self.pool.len or self.pool[index].footprint_bytes != self.pool[index + 1].footprint_bytes) {
                self.maxima[index] = @max(self.maxima[index], class_live);
                class_live = 0;
            }
        }
        self.maximum = @max(self.maximum, live);
    }

    fn owners(self: *Shadow, production: *const control.Bindings) Error!void {
        for (self.certificate.candidates) |id| {
            const poison = production.released[id / @bitSizeOf(usize)] & (@as(usize, 1) << @intCast(id % @bitSizeOf(usize))) != 0;
            if (poison != self.released[id]) return error.ShadowMismatch;
            if (self.values[id]) |view| {
                try self.compare(view, production.values[id] orelse return error.ShadowMismatch);
            } else if (production.values[id] != null) return error.ShadowMismatch;
        }
        for (self.carries, production.carries) |expected, actual| {
            inline for (.{ "initial", "current", "next" }) |name| {
                if (@field(expected, name)) |view| {
                    try self.compare(view, @field(actual, name) orelse return error.ShadowMismatch);
                } else if (@field(actual, name) != null) return error.ShadowMismatch;
            }
        }
    }

    pub fn maximumFor(self: *const Shadow, bytes: u64) usize {
        var result: usize = 0;
        for (self.pool, self.maxima) |view, maximum| if (view.footprint_bytes == bytes) {
            result = @max(result, maximum);
        };
        return result;
    }

    pub fn step(self: *Shadow, cursor: *const control.Cursor, production: *control.Bindings) Error!void {
        for (self.certificate.candidates, 0..) |id, index| {
            if (self.released[id] or self.certificate.liveBefore(cursor, index)) continue;
            try self.replace(&self.values[id], null);
            self.released[id] = true;
            self.releases += 1;
        }
        production.before(cursor);
        try self.audit(production);
        const instruction = cursor.program.tape.instructions[cursor.pc];
        switch (instruction) {
            .launch => |launch| for (launch.buffers) |binding| try self.compare(try self.resolve(cursor, binding.view), try production.resolve(cursor, binding.view)),
            .begin => |loop| {
                @memcpy(self.oracle.values, production.values);
                @memcpy(self.oracle.carries, production.carries);
                @memcpy(self.oracle.released, production.released);
                try production.begin(cursor);
                const frame = cursor.program.frames[cursor.program.instruction_frame[cursor.pc]];
                for (loop.carries, 0..) |declaration, index| {
                    const initial = try self.resolve(cursor, declaration.initial);
                    try self.compare(initial, try self.oracle.resolve(cursor, declaration.initial));
                    const carry = &self.carries[frame.carry_offset + index];
                    try self.replace(&carry.initial, initial);
                    try self.replace(&carry.current, initial);
                    try self.define(declaration.input_value, initial);
                    self.oracle.values[declaration.input_value] = try self.oracle.resolve(cursor, declaration.initial);
                    if (self.oracle.released.len != 0) self.oracle.released[declaration.input_value / @bitSizeOf(usize)] &= ~(@as(usize, 1) << @intCast(declaration.input_value % @bitSizeOf(usize)));
                    if (loop.trips == 0) {
                        try self.define(declaration.result_value, initial);
                        self.oracle.values[declaration.result_value] = self.oracle.values[declaration.input_value];
                        if (self.oracle.released.len != 0) self.oracle.released[declaration.result_value / @bitSizeOf(usize)] &= ~(@as(usize, 1) << @intCast(declaration.result_value % @bitSizeOf(usize)));
                        try self.replace(&carry.initial, null);
                        try self.replace(&carry.current, null);
                    } else if (declaration.takesVersions()) {
                        const actual = production.carries[frame.carry_offset + index].next.?;
                        const next = try self.fresh(cursor, index, initial, actual, production);
                        try self.replace(&carry.next, next);
                        try self.define(declaration.output_value, next);
                        self.oracle.values[declaration.output_value] = actual;
                        if (self.oracle.released.len != 0) self.oracle.released[declaration.output_value / @bitSizeOf(usize)] &= ~(@as(usize, 1) << @intCast(declaration.output_value % @bitSizeOf(usize)));
                    }
                    self.oracle.carries[frame.carry_offset + index] = production.carries[frame.carry_offset + index];
                }
            },
            .end => {
                const frame_index = cursor.program.instruction_frame[cursor.pc];
                const frame = cursor.program.frames[frame_index];
                const loop = cursor.program.tape.instructions[frame.begin].begin;
                for (loop.carries, 0..) |declaration, index| {
                    const output = if (declaration.forwarded) |view|
                        try self.resolve(cursor, view)
                    else
                        try self.value(declaration.output_value);
                    const actual = if (declaration.forwarded) |view|
                        try production.resolve(cursor, view)
                    else
                        try production.value(declaration.output_value);
                    try self.compare(output, actual);
                    try self.replace(&self.carries[frame.carry_offset + index].next, output);
                }
                try production.end(cursor);
                const final = cursor.finalTrip(frame_index);
                for (loop.carries, 0..) |declaration, index| {
                    const carry = &self.carries[frame.carry_offset + index];
                    const output = carry.next.?;
                    try self.replace(&carry.current, output);
                    try self.define(declaration.input_value, output);
                    if (final) {
                        try self.define(declaration.result_value, output);
                        try self.replace(&carry.initial, null);
                        try self.replace(&carry.current, null);
                        try self.replace(&carry.next, null);
                    } else {
                        try self.replace(&carry.next, null);
                        if (declaration.takesVersions()) {
                            const actual = production.carries[frame.carry_offset + index].next.?;
                            const next = try self.fresh(cursor, index, output, actual, production);
                            try self.replace(&carry.next, next);
                            try self.define(declaration.output_value, next);
                        }
                    }
                }
            },
        }
        if (instruction != .launch) try self.audit(production);
        try self.owners(production);
    }

    pub fn outputs(self: *Shadow, production: *const control.Bindings, roots: []const canonical.Value) Error!void {
        for (roots) |root| try self.compare(try self.value(root), try production.value(root));
        const counts = try self.allocator.alloc(u32, self.references.len);
        defer self.allocator.free(counts);
        @memset(counts, 0);
        for (self.values, production.values) |expected, actual| {
            if (expected) |view| {
                try self.compare(view, actual orelse return error.ShadowMismatch);
                if (view.physical) |index| counts[index] += 1;
            } else if (actual != null) return error.ShadowMismatch;
        }
        for (self.carries, production.carries) |expected, actual| {
            inline for (.{ "initial", "current", "next" }) |name| {
                if (@field(expected, name)) |view| {
                    try self.compare(view, @field(actual, name) orelse return error.ShadowMismatch);
                    if (view.physical) |index| counts[index] += 1;
                } else if (@field(actual, name) != null) return error.ShadowMismatch;
            }
        }
        if (!std.mem.eql(u32, counts, self.references)) return error.ShadowMismatch;
        try self.audit(production);
    }

    pub fn reset(self: *Shadow) void {
        @memset(self.values, null);
        @memset(self.carries, .{});
        @memset(self.released, false);
        @memset(self.references, 0);
        @memset(self.events, null);
    }
};

fn rejectCorruption(shadow: *Shadow, cursor: *const control.Cursor, production: *control.Bindings) !void {
    for (shadow.values, production.values) |expected, actual| {
        const logical = expected orelse continue;
        const index = logical.physical orelse continue;
        const bound = actual.?;
        production.versions.references[index] += 1;
        try std.testing.expectError(error.ShadowMismatch, shadow.audit(production));
        production.versions.references[index] -= 1;
        const mask = @as(usize, 1) << @intCast(index % @bitSizeOf(usize));
        production.versions.occupied[index / @bitSizeOf(usize)] ^= mask;
        try std.testing.expectError(error.ShadowMismatch, shadow.audit(production));
        production.versions.occupied[index / @bitSizeOf(usize)] ^= mask;
        try std.testing.expectError(error.ShadowMismatch, shadow.fresh(cursor, 0, logical, bound, production));
        inline for (.{ "allocation", "allocation_bytes", "byte_offset", "logical_elements", "footprint_bytes" }) |name| {
            var changed = bound;
            @field(changed, name) += 1;
            try std.testing.expectError(error.ShadowMismatch, shadow.compare(logical, changed));
        }
        var changed = bound;
        changed.version = null;
        try std.testing.expectError(error.ShadowMismatch, shadow.compare(logical, changed));
        const event = shadow.events[index];
        shadow.events[index].?.visit += 1;
        try std.testing.expectError(error.ShadowMismatch, shadow.compare(logical, bound));
        shadow.events[index] = event;
        try shadow.audit(production);
        return;
    }
}

fn replay(instructions: []const canonical.Instruction, value_count: usize, roots: []const canonical.Value) !void {
    const allocator = std.testing.allocator;
    var program = try control.Program.initRooted(allocator, .{ .instructions = instructions }, value_count, 2, roots, .{ .depth = 8, .carries = 16, .work = 10000, .arguments = 16 });
    defer program.deinit();
    const certificate = &program.release.prepared;
    try std.testing.expectError(error.CertificateCapacity, Certificate.init(allocator, &program, roots, .{ .words = 0 }));
    try std.testing.expectError(error.CertificateWork, Certificate.init(allocator, &program, roots, .{ .work = 0 }));
    const needed = try control.BindingRequirements.derive(&program, value_count);
    const base = try allocator.alloc(?control.View, value_count);
    defer allocator.free(base);
    for (base, 0..) |*view, index| view.* = .{ .allocation = index, .allocation_bytes = 128, .byte_offset = 16, .logical_elements = 16, .footprint_bytes = 64 };
    const values = try allocator.alloc(?control.View, value_count);
    defer allocator.free(values);
    const carries = try allocator.alloc(control.CarryState, needed.carries);
    defer allocator.free(carries);
    const pool = try allocator.alloc(control.View, needed.versions);
    defer allocator.free(pool);
    var next: usize = 0;
    for (program.version_classes) |class| for (0..class.count) |_| {
        pool[next] = .{ .allocation = value_count + next, .allocation_bytes = class.byte_size, .logical_elements = 1, .footprint_bytes = class.byte_size };
        next += 1;
    };
    const references = try allocator.alloc(u32, needed.versions);
    defer allocator.free(references);
    const occupied = try allocator.alloc(usize, needed.occupancy_words);
    defer allocator.free(occupied);
    const released = try allocator.alloc(usize, needed.released_words);
    defer allocator.free(released);
    const frames = try allocator.alloc(control.Activation, program.frames.len);
    defer allocator.free(frames);
    var production = try control.Bindings.init(&program, base, values, carries, try control.Versions.init(pool, references, occupied), released);
    defer production.reset();
    var shadow = try Shadow.init(allocator, certificate, &production);
    defer shadow.deinit();
    var declared_events: usize = 0;
    for (0..2) |_| {
        var cursor = try control.Cursor.init(&program, frames);
        while (cursor.peek()) |instruction| {
            switch (instruction) {
                .begin => |loop| if (loop.trips != 0) {
                    for (loop.carries) |carry| declared_events += @intFromBool(carry.takesVersions());
                },
                .end => {
                    const index = program.instruction_frame[cursor.pc];
                    const loop = program.tape.instructions[program.frames[index].begin].begin;
                    if (cursor.frames[index].ordinal + 1 != loop.trips) {
                        for (loop.carries) |carry| declared_events += @intFromBool(carry.takesVersions());
                    }
                },
                .launch => {},
            }
            try shadow.step(&cursor, &production);
            try std.testing.expectEqual(declared_events, shadow.allocations);
            if (instruction != .launch) try rejectCorruption(&shadow, &cursor, &production);
            for (certificate.candidates) |id| if (shadow.released[id]) {
                try std.testing.expectError(error.ReleasedControlValue, production.value(id));
            };
            try cursor.commit();
        }
        try shadow.outputs(&production, roots);
        try std.testing.expect(shadow.observations != 0);
        try std.testing.expect(shadow.releases != 0);
        production.reset();
        shadow.reset();
        try shadow.audit(&production);
        for (references) |count| try std.testing.expectEqual(@as(u32, 0), count);
    }
    shadow.released[roots[0]] = true;
    try std.testing.expectError(error.ReleasedControlValue, shadow.outputs(&production, roots));
}

fn preparedOwner(allocator: std.mem.Allocator) !void {
    const carries = [_]canonical.Carry{.{ .initial = .{ .source = .{ .value = 0 }, .logical_elements = 1, .footprint_bytes = 4 }, .input_value = 1, .output_value = 2, .result_value = 3 }};
    const instructions = [_]canonical.Instruction{
        .{ .begin = .{ .frame = 0, .trips = 2, .carries = &carries } },
        .{ .launch = .{ .node = 0 } },
        .{ .end = 0 },
    };
    const limits: control.Limits = .{ .depth = 1, .carries = 1, .work = 8, .arguments = 1 };
    var original = try control.Program.initRooted(allocator, .{ .instructions = &instructions }, 4, 1, &.{3}, limits);
    var program = original;
    original = undefined;
    defer program.deinit();
    try std.testing.expectEqual(@as(usize, 4), program.value_count);
    var conservative = try control.Program.init(allocator, .{ .instructions = &instructions }, 4, 1, limits);
    defer conservative.deinit();
    try std.testing.expectEqualDeep(conservative.version_classes, program.version_classes);
    const certificate = &program.release.prepared;
    const terminal = certificate.row(instructions.len * 2);
    const root = certificate.indices[3];
    try std.testing.expect(terminal[root / @bitSizeOf(usize)] & (@as(usize, 1) << @intCast(root % @bitSizeOf(usize))) != 0);
    var activations: [1]control.Activation = undefined;
    var cursor = try control.Cursor.init(&program, &activations);
    while (cursor.peek() != null) {
        for (certificate.candidates, 0..) |_, index| _ = certificate.liveBefore(&cursor, index);
        try cursor.commit();
    }
    const expected = program.frames.len * @sizeOf(control.Frame) + program.instruction_frame.len * @sizeOf(usize) + program.version_classes.len * @sizeOf(control.VersionClass) + certificate.indices.len * @sizeOf(usize) + certificate.candidates.len * @sizeOf(canonical.Value) + certificate.live.len * @sizeOf(usize);
    try std.testing.expectEqual(expected, try program.metadataBytes());
}
