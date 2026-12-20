const std = @import("std");
const canonical = @import("../preparation/root.zig").control;
const release_mod = @import("release.zig");
const gpu_abi = @import("gpu_abi");
const PhysicalArgument = @import("gpu").PhysicalArgument;

pub const Error = error{
    OutOfMemory,
    InvalidControl,
    ControlDepth,
    ControlCarries,
    ControlWork,
    ControlArguments,
    ControlOverflow,
    InvalidControlStep,
    InvalidControlView,
    ControlScalarOverflow,
    ControlVersions,
    UnboundControlArgument,
    UnboundControlValue,
    ReleasedControlValue,
    LastIterationInPredicatedLoop,
};

pub const Refusal = struct {
    name: enum { depth, carries, work, arguments },
    limit: u64,
    used: u64,
    requested: u64,
};

pub const Limits = struct {
    refusal: ?*Refusal = null,
    depth: usize,
    carries: usize,
    work: u64,
    arguments: usize,
    release: release_mod.Limits = .{},
};

pub const Requirements = struct {
    depth: usize = 0,
    carries: usize = 0,
    work: u64 = 0,
    dispatches: u64 = 0,
    max_buffers: usize = 0,
    max_scalars: usize = 0,
    max_arguments: usize = 0,
    max_scalar_bytes: u64 = 0,
    max_empty_buffers: usize = 0,
};

const none = std.math.maxInt(usize);

pub const Frame = struct {
    id: canonical.Frame,
    begin: usize,
    end: usize = none,
    parent: usize,
    carry_offset: usize,
    body_multiplicity: u64,
};

pub fn carryDefinitions(loop: canonical.Loop, carry: canonical.Carry) [3]?canonical.Value {
    const output: ?canonical.Value = if (loop.trips == 0 or !carry.takesVersions()) null else carry.output_value;
    return .{ carry.input_value, carry.result_value, output };
}

pub const Program = struct {
    allocator: std.mem.Allocator,
    tape: canonical.Tape,
    frames: []Frame,
    instruction_frame: []usize,
    needed: Requirements,
    version_classes: []VersionClass,
    value_count: usize,
    release: release_mod.Preparation,

    pub fn init(
        allocator: std.mem.Allocator,
        tape: canonical.Tape,
        value_count: usize,
        node_count: usize,
        limits: Limits,
    ) Error!Program {
        return initInternal(allocator, tape, value_count, node_count, null, limits);
    }

    pub fn initRooted(
        allocator: std.mem.Allocator,
        tape: canonical.Tape,
        value_count: usize,
        node_count: usize,
        outputs: []const canonical.Value,
        limits: Limits,
    ) Error!Program {
        return initInternal(allocator, tape, value_count, node_count, outputs, limits);
    }

    fn initInternal(
        allocator: std.mem.Allocator,
        tape: canonical.Tape,
        value_count: usize,
        node_count: usize,
        outputs: ?[]const canonical.Value,
        limits: Limits,
    ) Error!Program {
        if (outputs) |roots| for (roots) |value| {
            if (value >= value_count) return error.InvalidControl;
        };
        var count: usize = 0;
        for (tape.instructions) |instruction| if (instruction == .begin) {
            count += 1;
        };
        const frames = try allocator.alloc(Frame, count);
        errdefer allocator.free(frames);
        const index = try allocator.alloc(usize, tape.instructions.len);
        errdefer allocator.free(index);
        @memset(index, none);
        var needed: Requirements = .{};
        var active: usize = none;
        var depth: usize = 0;
        var next: usize = 0;
        var multiplicity: u64 = 1;
        for (tape.instructions, 0..) |instruction, pc| {
            const work_before = needed.work;
            switch (instruction) {
                .begin => |loop| {
                    for (frames[0..next]) |frame| {
                        if (frame.id == loop.frame) return error.InvalidControl;
                    }
                    if (depth == limits.depth) {
                        return refuse(limits, .depth, limits.depth, depth, 1);
                    }
                    depth += 1;
                    needed.depth = @max(needed.depth, depth);
                    if (loop.carries.len > limits.carries -| needed.carries) {
                        return refuse(
                            limits,
                            .carries,
                            limits.carries,
                            needed.carries,
                            loop.carries.len,
                        );
                    }
                    frames[next] = .{
                        .id = loop.frame,
                        .begin = pc,
                        .parent = active,
                        .carry_offset = needed.carries,
                        .body_multiplicity = try mul(multiplicity, loop.trips),
                    };
                    index[pc] = next;
                    for (loop.carries, 0..) |carry, carry_index| {
                        try validateView(carry.initial, frames[0..next], active, value_count, tape);
                        if (carry.forwarded) |view| {
                            try validateView(view, frames[0 .. next + 1], next, value_count, tape);
                            if (view.logical_elements != carry.initial.logical_elements or
                                view.footprint_bytes != carry.initial.footprint_bytes) return error.InvalidControlView;
                        }
                        if (carry.input_value >= value_count or carry.output_value >= value_count or
                            carry.result_value >= value_count) return error.InvalidControl;
                        if (loop.trips != 0 and (carry.result_value == carry.input_value or
                            carry.result_value == carry.output_value)) return error.InvalidControl;
                        for (loop.carries[0..carry_index]) |prior| {
                            if (prior.input_value == carry.input_value or
                                prior.output_value == carry.output_value or
                                prior.result_value ==
                                    carry.result_value) return error.InvalidControl;
                        }
                    }
                    if (loop.proceed) |value| if (value >= value_count) return error.InvalidControl;
                    needed.carries += loop.carries.len;
                    try add(&needed.work, multiplicity);
                    multiplicity = try mul(multiplicity, loop.trips);
                    active = next;
                    next += 1;
                },
                .end => |id| {
                    if (active == none or frames[active].id != id) return error.InvalidControl;
                    frames[active].end = pc;
                    index[pc] = active;
                    try add(&needed.work, multiplicity);
                    active = frames[active].parent;
                    depth -= 1;
                    multiplicity = if (active == none) 1 else frames[active].body_multiplicity;
                },
                .launch => |launch| {
                    if (launch.node >= node_count) return error.InvalidControl;
                    const argument_count = std.math.add(
                        usize,
                        launch.buffers.len,
                        launch.scalars.len,
                    ) catch return error.ControlOverflow;
                    if (argument_count > limits.arguments) {
                        return refuse(
                            limits,
                            .arguments,
                            limits.arguments,
                            0,
                            argument_count,
                        );
                    }
                    var empty_buffers: usize = 0;
                    for (launch.buffers, 0..) |binding, i| {
                        if (binding.index >= limits.arguments) {
                            return refuse(
                                limits,
                                .arguments,
                                limits.arguments,
                                0,
                                @as(u64, binding.index) + 1,
                            );
                        }
                        for (launch.buffers[0..i]) |prior| {
                            if (prior.index == binding.index) return error.InvalidControl;
                        }
                        try validateView(binding.view, frames[0..next], active, value_count, tape);
                        if (binding.view.footprint_bytes == 0 and binding.view.logical_elements == 0) empty_buffers += 1;
                    }
                    var scalar_bytes: u64 = 0;
                    for (launch.scalars, 0..) |binding, i| {
                        if (binding.index >= limits.arguments) {
                            return refuse(
                                limits,
                                .arguments,
                                limits.arguments,
                                0,
                                @as(u64, binding.index) + 1,
                            );
                        }
                        for (launch.scalars[0..i]) |prior| {
                            if (prior.index == binding.index) return error.InvalidControl;
                        }
                        switch (binding.expression) {
                            .literal, .runtime_argument => if (binding.encoding !=
                                .native) return error.InvalidControl,
                            .ordinal, .coordinate => |id| _ =
                                try activeFrame(id, frames[0..next], active),
                            .last_iteration => |id| {
                                const frame = try activeFrame(id, frames[0..next], active);
                                if (tape.instructions[frames[frame].begin].begin.proceed != null) {
                                    return error.LastIterationInPredicatedLoop;
                                }
                            },
                            .byte_offset => |offset| try validateOffset(
                                offset,
                                frames[0..next],
                                active,
                            ),
                            .bound_buffer_byte_offset => |bank| {
                                var found = false;
                                for (launch.buffers) |buffer| if (buffer.index == bank) {
                                    found = true;
                                    break;
                                };
                                if (!found) return error.InvalidControl;
                            },
                        }
                        try add(&scalar_bytes, scalarBytes(binding));
                    }
                    try add(&needed.work, multiplicity);
                    try add(&needed.dispatches, multiplicity);
                    if (multiplicity != 0) {
                        needed.max_buffers = @max(needed.max_buffers, launch.buffers.len);
                        needed.max_empty_buffers = @max(needed.max_empty_buffers, empty_buffers);
                        needed.max_scalars = @max(needed.max_scalars, launch.scalars.len);
                        needed.max_arguments = @max(needed.max_arguments, argument_count);
                        needed.max_scalar_bytes = @max(needed.max_scalar_bytes, scalar_bytes);
                    }
                },
            }
            if (needed.work > limits.work) {
                return refuse(limits, .work, limits.work, work_before, needed.work - work_before);
            }
        }
        if (active != none) return error.InvalidControl;
        var result = Program{
            .allocator = allocator,
            .tape = tape,
            .frames = frames,
            .instruction_frame = index,
            .needed = needed,
            .version_classes = &.{},
            .value_count = value_count,
            .release = .conservative,
        };
        if (outputs) |roots| result.release = try release_mod.Preparation.init(allocator, &result, roots, limits.release);
        errdefer result.release.deinit();
        result.version_classes = try versionClasses(&result, value_count);
        return result;
    }

    pub fn staticLaunch(self: *const Program, launch: canonical.Launch) bool {
        for (launch.buffers) |binding| {
            if (binding.view.offset.terms.len != 0) return false;
            switch (binding.view.source) {
                .value => |id| if (self.carried(id)) return false,
                .carry => return false,
            }
        }
        for (launch.scalars) |binding| switch (binding.expression) {
            .literal, .bound_buffer_byte_offset => {},
            .byte_offset => |offset| if (offset.terms.len != 0) return false,
            .ordinal, .coordinate, .last_iteration, .runtime_argument => return false,
        };
        return true;
    }

    fn carried(self: *const Program, value: canonical.Value) bool {
        for (self.frames) |frame| {
            const loop = self.tape.instructions[frame.begin].begin;
            for (loop.carries) |carry| {
                for (carryDefinitions(loop, carry)) |defined| {
                    if (defined) |id| if (id == value) return true;
                }
            }
        }
        return false;
    }

    pub fn deinit(self: *Program) void {
        self.release.deinit();
        self.allocator.free(self.version_classes);
        self.allocator.free(self.instruction_frame);
        self.allocator.free(self.frames);
        self.* = undefined;
    }

    pub fn metadataBytes(self: *const Program) Error!usize {
        var total = try self.release.metadataBytes();
        for ([_]usize{
            std.math.mul(usize, self.frames.len, @sizeOf(Frame)) catch return error.ControlOverflow,
            std.math.mul(usize, self.instruction_frame.len, @sizeOf(usize)) catch return error.ControlOverflow,
            std.math.mul(usize, self.version_classes.len, @sizeOf(VersionClass)) catch return error.ControlOverflow,
        }) |bytes| total = std.math.add(usize, total, bytes) catch return error.ControlOverflow;
        return total;
    }
};

pub const VersionClass = struct {
    byte_size: u64,
    count: usize = 0,
};

fn versionClasses(program: *const Program, value_count: usize) Error![]VersionClass {
    const allocator = program.allocator;
    var classes: std.ArrayListUnmanaged(VersionClass) = .empty;
    errdefer classes.deinit(allocator);
    for (program.frames) |frame| {
        if (frame.body_multiplicity == 0) continue;
        for (program.tape.instructions[frame.begin].begin.carries) |carry| {
            if (!carry.takesVersions()) continue;
            const bytes = carry.initial.footprint_bytes;
            for (classes.items) |class| {
                if (class.byte_size == bytes) break;
            } else try classes.append(allocator, .{ .byte_size = bytes });
        }
    }
    if (classes.items.len == 0) return classes.toOwnedSlice(allocator);
    const state_count = std.math.mul(usize, program.needed.carries, 3) catch return error.ControlOverflow;
    const reference_count = std.math.add(usize, value_count, state_count) catch return error.ControlOverflow;
    const origins = try allocator.alloc(bool, reference_count);
    defer allocator.free(origins);
    const writers = try allocator.alloc(u8, value_count);
    defer allocator.free(writers);
    @memset(writers, 0);
    for (program.frames) |frame| {
        if (!frameReachable(program, frame)) continue;
        const loop = program.tape.instructions[frame.begin].begin;
        for (loop.carries) |carry| {
            writers[carry.input_value] +|= 1;
            writers[carry.result_value] +|= 1;
            if (loop.trips != 0 and carry.takesVersions()) writers[carry.output_value] +|= 1;
        }
    }
    for (classes.items) |*class| {
        @memset(origins, false);
        for (program.frames) |frame| {
            if (frame.body_multiplicity == 0) continue;
            for (program.tape.instructions[frame.begin].begin.carries) |carry| {
                if (carry.takesVersions() and carry.initial.footprint_bytes == class.byte_size) {
                    origins[carry.output_value] = true;
                }
            }
        }
        var changed = true;
        while (changed) {
            changed = false;
            for (program.frames) |frame| {
                if (!frameReachable(program, frame)) continue;
                const loop = program.tape.instructions[frame.begin].begin;
                for (loop.carries, 0..) |carry, index| {
                    const initial = try originIndex(program, value_count, carry.initial.source);
                    const state = value_count + (frame.carry_offset + index) * 3;
                    if (loop.trips == 0) {
                        mergeOrigin(origins, initial, carry.input_value, &changed);
                        mergeOrigin(origins, initial, carry.result_value, &changed);
                        continue;
                    }
                    for ([_]usize{ state, state + 1, carry.input_value, carry.result_value }) |destination| {
                        mergeOrigin(origins, initial, destination, &changed);
                    }
                    const output = try originIndex(program, value_count, carry.outputSource());
                    for ([_]usize{ state + 1, state + 2, carry.input_value, carry.result_value }) |destination| {
                        mergeOrigin(origins, output, destination, &changed);
                    }
                }
            }
        }
        class.count = 1;
        for (origins[0..value_count]) |possible| class.count += @intFromBool(possible);
        for (program.frames) |frame| {
            for (program.tape.instructions[frame.begin].begin.carries, 0..) |carry, index| {
                const state = value_count + (frame.carry_offset + index) * 3;
                class.count += @intFromBool(origins[state]);
                if (writers[carry.input_value] != 1) class.count += @intFromBool(origins[state + 1]);
                if (!carry.takesVersions() or writers[carry.output_value] != 1) {
                    class.count += @intFromBool(origins[state + 2]);
                }
            }
        }
        if (try scheduledVersionCount(program, value_count, class.byte_size)) |count| {
            class.count = @min(class.count, count);
        }
    }
    std.mem.sort(VersionClass, classes.items, {}, struct {
        fn less(_: void, left: VersionClass, right: VersionClass) bool {
            return left.byte_size > right.byte_size;
        }
    }.less);
    return classes.toOwnedSlice(allocator);
}

const OriginSchedule = struct {
    const ScheduleError = Error || error{ScheduleLimit};
    const Pair = struct { left: usize, right: usize };

    program: *const Program,
    value_count: usize,
    byte_size: u64,
    references: usize,
    work: usize = 16 * 1024 * 1024,
    maximum: usize = 0,
    remap: []usize,
    pairs: std.AutoHashMapUnmanaged(Pair, usize) = .empty,

    fn spend(self: *OriginSchedule, amount: usize) ScheduleError!void {
        if (amount > self.work) return error.ScheduleLimit;
        self.work -= amount;
    }

    fn normalize(self: *OriginSchedule, state: []usize) ScheduleError!usize {
        try self.spend(state.len);
        @memset(self.remap, 0);
        var count: usize = 0;
        for (state, 0..) |*label, index| {
            if (label.* == 0) continue;
            if (self.remap[label.*] == 0) {
                self.remap[label.*] = index + 1;
                count += 1;
            }
            label.* = self.remap[label.*];
        }
        return count;
    }

    fn allocate(self: *OriginSchedule, state: []usize, destination: usize, bytes: u64) ScheduleError!void {
        if (bytes == self.byte_size) {
            self.maximum = @max(self.maximum, try self.normalize(state) + 1);
            state[destination] = state.len + 1;
        } else state[destination] = 0;
    }

    fn join(self: *OriginSchedule, destination: []usize, source: []const usize) ScheduleError!bool {
        try self.spend(destination.len);
        self.pairs.clearRetainingCapacity();
        var changed = false;
        for (destination, source, 0..) |*left, right, index| {
            const prior = left.*;
            if (prior == 0 and right == 0) continue;
            const entry = try self.pairs.getOrPut(self.program.allocator, .{ .left = prior, .right = right });
            if (!entry.found_existing) entry.value_ptr.* = index + 1;
            left.* = entry.value_ptr.*;
            changed = changed or left.* != prior;
        }
        return changed;
    }

    fn before(self: *OriginSchedule, state: []usize, pc: usize, final: bool) ScheduleError!void {
        switch (self.program.release) {
            .prepared => |*certificate| for (certificate.candidates, 0..) |value, index| {
                try self.spend(1);
                if (!certificate.liveAt(pc, final, index)) state[value] = 0;
            },
            .conservative, .refused => {},
        }
    }

    fn begin(self: *OriginSchedule, state: []usize, frame: Frame) ScheduleError!void {
        try self.before(state, frame.begin, true);
        const loop = self.program.tape.instructions[frame.begin].begin;
        for (loop.carries, 0..) |carry, index| {
            try self.spend(1);
            const initial = state[try originIndex(self.program, self.value_count, carry.initial.source)];
            const offset = self.value_count + (frame.carry_offset + index) * 3;
            state[offset] = initial;
            state[offset + 1] = initial;
            state[carry.input_value] = initial;
            if (loop.trips == 0) {
                state[carry.result_value] = initial;
                state[offset] = 0;
                state[offset + 1] = 0;
            } else if (carry.takesVersions()) {
                try self.allocate(state, offset + 2, carry.initial.footprint_bytes);
                state[carry.output_value] = state[offset + 2];
            }
        }
    }

    fn end(self: *OriginSchedule, state: []usize, frame: Frame, final: bool) ScheduleError!void {
        try self.before(state, frame.end, final);
        const loop = self.program.tape.instructions[frame.begin].begin;
        for (loop.carries, 0..) |carry, index| {
            try self.spend(1);
            const output = try originIndex(self.program, self.value_count, carry.outputSource());
            state[self.value_count + (frame.carry_offset + index) * 3 + 2] = state[output];
        }
        for (loop.carries, 0..) |carry, index| {
            const offset = self.value_count + (frame.carry_offset + index) * 3;
            const output = state[offset + 2];
            state[offset + 1] = output;
            state[carry.input_value] = output;
            if (final) {
                state[carry.result_value] = output;
                @memset(state[offset..][0..3], 0);
            } else {
                state[offset + 2] = 0;
                if (carry.takesVersions()) {
                    try self.allocate(state, offset + 2, carry.initial.footprint_bytes);
                    state[carry.output_value] = state[offset + 2];
                }
            }
        }
    }

    fn body(self: *OriginSchedule, state: []usize, first: usize, end_pc: usize) ScheduleError!void {
        var pc = first;
        while (pc < end_pc) {
            try self.spend(1);
            switch (self.program.tape.instructions[pc]) {
                .launch => {
                    try self.before(state, pc, true);
                    pc += 1;
                },
                .end => return error.InvalidControl,
                .begin => {
                    const frame = self.program.frames[self.program.instruction_frame[pc]];
                    const loop = self.program.tape.instructions[pc].begin;
                    try self.begin(state, frame);
                    if (loop.trips != 0) {
                        if (loop.trips > 1) {
                            _ = try self.normalize(state);
                            const next = try self.program.allocator.alloc(usize, self.references);
                            defer self.program.allocator.free(next);
                            while (true) {
                                try self.spend(state.len);
                                @memcpy(next, state);
                                try self.body(next, pc + 1, frame.end);
                                try self.end(next, frame, false);
                                if (!try self.join(state, next)) break;
                            }
                        }
                        try self.body(state, pc + 1, frame.end);
                        try self.end(state, frame, true);
                    }
                    pc = frame.end + 1;
                },
            }
        }
    }
};

fn scheduledVersionCount(program: *const Program, value_count: usize, bytes: u64) Error!?usize {
    const carry_count = std.math.mul(usize, program.needed.carries, 3) catch return error.ControlOverflow;
    const reference_count = std.math.add(usize, value_count, carry_count) catch return error.ControlOverflow;
    const vectors = std.math.add(usize, program.needed.depth, 2) catch return null;
    const retained = std.math.mul(usize, reference_count, vectors) catch return null;
    if (retained > 1024 * 1024) return null;
    const state = try program.allocator.alloc(usize, reference_count);
    defer program.allocator.free(state);
    @memset(state, 0);
    const remap = try program.allocator.alloc(usize, reference_count + 2);
    defer program.allocator.free(remap);
    var schedule = OriginSchedule{
        .program = program,
        .value_count = value_count,
        .byte_size = bytes,
        .references = reference_count,
        .remap = remap,
    };
    defer schedule.pairs.deinit(program.allocator);
    schedule.body(state, 0, program.tape.instructions.len) catch |err| switch (err) {
        error.ScheduleLimit => return null,
        else => return @errorCast(err),
    };
    return schedule.maximum;
}

fn frameReachable(program: *const Program, frame: Frame) bool {
    return frame.parent == none or program.frames[frame.parent].body_multiplicity != 0;
}

fn originIndex(program: *const Program, value_count: usize, source: canonical.Reference) Error!usize {
    return switch (source) {
        .value => |value| value,
        .carry => |reference| blk: {
            for (program.frames) |frame| {
                if (frame.id != reference.frame) continue;
                break :blk value_count + (frame.carry_offset + reference.index) * 3 + switch (reference.role) {
                    .initial => @as(usize, 0),
                    .current => @as(usize, 1),
                    .next => @as(usize, 2),
                };
            }
            return error.InvalidControl;
        },
    };
}

fn mergeOrigin(origins: []bool, source: usize, destination: usize, changed: *bool) void {
    if (origins[source] and !origins[destination]) {
        origins[destination] = true;
        changed.* = true;
    }
}

fn refuse(
    limits: Limits,
    name: @FieldType(Refusal, "name"),
    limit: u64,
    used: u64,
    requested: u64,
) Error {
    if (limits.refusal) |detail| {
        detail.* = .{ .name = name, .limit = limit, .used = used, .requested = requested };
    }
    return switch (name) {
        .depth => error.ControlDepth,
        .carries => error.ControlCarries,
        .work => error.ControlWork,
        .arguments => error.ControlArguments,
    };
}

fn add(value: *u64, increment: u64) Error!void {
    value.* = std.math.add(u64, value.*, increment) catch return error.ControlOverflow;
}

fn mul(a: u64, b: u64) Error!u64 {
    return std.math.mul(u64, a, b) catch return error.ControlOverflow;
}

fn activeFrame(id: canonical.Frame, frames: []const Frame, active: usize) Error!usize {
    var cursor = active;
    while (cursor != none) : (cursor = frames[cursor].parent) {
        if (frames[cursor].id == id) return cursor;
    }
    return error.InvalidControl;
}

fn validateOffset(offset: canonical.Offset, frames: []const Frame, active: usize) Error!void {
    for (offset.terms) |term| _ = try activeFrame(term.frame, frames, active);
}

fn validateView(
    view: canonical.View,
    frames: []const Frame,
    active: usize,
    value_count: usize,
    tape: canonical.Tape,
) Error!void {
    switch (view.source) {
        .value => |value| if (value >= value_count) return error.InvalidControl,
        .carry => |reference| {
            const frame = frames[try activeFrame(reference.frame, frames, active)];
            if (reference.index >= tape.instructions[frame.begin].begin.carries.len) {
                return error.InvalidControl;
            }
        },
    }
    try validateOffset(view.offset, frames, active);
}

fn scalarBytes(binding: canonical.ScalarBinding) u64 {
    if (binding.encoding != .native) return 4;
    return switch (binding.expression) {
        .last_iteration => 4,
        .literal => |literal| switch (literal) {
            .i32, .u32, .f32 => 4,
            .i64, .u64, .f64 => 8,
        },
        else => 8,
    };
}

pub const Activation = struct {
    ordinal: u64 = 0,
    generation: u64 = 0,
    active: bool = false,
    decision: enum { none, proceed, stop } = .none,
};

pub const Cursor = struct {
    program: *const Program,
    frames: []Activation,
    pc: usize = 0,
    visits: u64 = 0,
    pending: bool = false,

    pub fn init(program: *const Program, frames: []Activation) Error!Cursor {
        if (frames.len != program.frames.len) return error.InvalidControl;
        @memset(frames, .{});
        return .{ .program = program, .frames = frames };
    }

    pub fn peek(self: *Cursor) ?canonical.Instruction {
        if (self.pc == self.program.tape.instructions.len) return null;
        self.pending = true;
        return self.program.tape.instructions[self.pc];
    }

    pub fn commit(self: *Cursor) Error!void {
        if (!self.pending) return error.InvalidControlStep;
        const instruction = self.program.tape.instructions[self.pc];
        switch (instruction) {
            .begin => |loop| {
                const index = self.program.instruction_frame[self.pc];
                const frame = &self.frames[index];
                frame.generation =
                    std.math.add(u64, frame.generation, 1) catch return error.ControlOverflow;
                frame.ordinal = 0;
                frame.decision = .none;
                frame.active = loop.trips != 0;
                self.pc = if (loop.trips == 0) self.program.frames[index].end + 1 else self.pc + 1;
            },
            .launch => self.pc += 1,
            .end => {
                const index = self.program.instruction_frame[self.pc];
                const declaration = self.program.frames[index];
                const frame = &self.frames[index];
                const loop = self.program.tape.instructions[declaration.begin].begin;
                std.debug.assert(frame.active);
                std.debug.assert(frame.ordinal < loop.trips);
                if (loop.proceed != null and frame.decision == .none) return error.InvalidControlStep;
                const final = self.finalTrip(index);
                frame.decision = .none;
                frame.ordinal += 1;
                if (!final) {
                    self.pc = declaration.begin + 1;
                } else {
                    frame.active = false;
                    self.pc += 1;
                }
            },
        }
        self.visits += 1;
        std.debug.assert(self.visits <= self.program.needed.work);
        self.pending = false;
    }

    pub fn predicate(self: *const Cursor) ?canonical.Value {
        if (self.pc == self.program.tape.instructions.len) return null;
        if (self.program.tape.instructions[self.pc] != .end) return null;
        const declaration = self.program.frames[self.program.instruction_frame[self.pc]];
        return self.program.tape.instructions[declaration.begin].begin.proceed;
    }

    pub fn decide(self: *Cursor, proceed: bool) Error!void {
        if (self.predicate() == null) return error.InvalidControlStep;
        const frame = &self.frames[self.program.instruction_frame[self.pc]];
        if (!frame.active or frame.decision != .none) return error.InvalidControlStep;
        frame.decision = if (proceed) .proceed else .stop;
    }

    pub fn finalTrip(self: *const Cursor, index: usize) bool {
        const declaration = self.program.frames[index];
        const loop = self.program.tape.instructions[declaration.begin].begin;
        const activation = self.frames[index];
        return activation.decision == .stop or activation.ordinal + 1 == loop.trips;
    }

    pub fn ordinal(self: *const Cursor, id: canonical.Frame) Error!u64 {
        for (self.program.frames, self.frames) |declaration, activation| {
            if (declaration.id == id and activation.active) return activation.ordinal;
        }
        return error.InvalidControl;
    }

    pub fn coordinate(self: *const Cursor, id: canonical.Frame) Error!u64 {
        for (self.program.frames, self.frames) |declaration, activation| {
            if (declaration.id != id or !activation.active) continue;
            const loop = self.program.tape.instructions[declaration.begin].begin;
            return if (loop.reverse) loop.trips - 1 - activation.ordinal else activation.ordinal;
        }
        return error.InvalidControl;
    }

    pub fn lastIteration(self: *const Cursor, id: canonical.Frame) Error!bool {
        for (self.program.frames, self.frames) |declaration, activation| {
            if (declaration.id != id or !activation.active) continue;
            const loop = self.program.tape.instructions[declaration.begin].begin;
            if (loop.proceed != null) return error.LastIterationInPredicatedLoop;
            return activation.ordinal == loop.trips - 1;
        }
        return error.InvalidControl;
    }

    pub fn offset(self: *const Cursor, expression: canonical.Offset) Error!u64 {
        var bytes = expression.base_bytes;
        for (expression.terms) |term| {
            try add(&bytes, try mul(try self.coordinate(term.frame), term.stride_bytes));
        }
        return bytes;
    }
};

pub const View = struct {
    version: ?usize = null,
    allocation: usize,
    allocation_bytes: u64,
    byte_offset: u64 = 0,
    logical_elements: u64,
    footprint_bytes: u64,

    pub fn resolve(self: View, cursor: *const Cursor, expression: canonical.View) Error!View {
        const displacement = try cursor.offset(expression.offset);
        if (displacement > self.footprint_bytes or
            expression.footprint_bytes > self.footprint_bytes - displacement)
        {
            return error.InvalidControlView;
        }
        var result = self;
        try add(&result.byte_offset, displacement);
        result.logical_elements = expression.logical_elements;
        result.footprint_bytes = expression.footprint_bytes;
        const end = std.math.add(
            u64,
            result.byte_offset,
            result.footprint_bytes,
        ) catch return error.InvalidControlView;
        if (end > self.allocation_bytes) return error.InvalidControlView;
        return result;
    }
};

pub const BoundView = struct { bank: u32, view: View };

pub fn evaluateScalar(
    cursor: *const Cursor,
    binding: canonical.ScalarBinding,
    buffers: []const BoundView,
    runtime_arguments: []const gpu_abi.ScalarArgument,
) Error!gpu_abi.ScalarArgument {
    if (binding.expression == .runtime_argument) {
        if (binding.encoding != .native) return error.InvalidControl;
        const argument = binding.expression.runtime_argument;
        if (argument.index < runtime_arguments.len) return runtime_arguments[argument.index];
        return argument.default_value orelse error.UnboundControlArgument;
    }
    if (binding.expression == .literal) {
        if (binding.encoding != .native) return error.InvalidControl;
        return binding.expression.literal;
    }
    const value: u64 = switch (binding.expression) {
        .literal, .runtime_argument => unreachable,
        .ordinal => |id| try cursor.ordinal(id),
        .coordinate => |id| try cursor.coordinate(id),
        .last_iteration => |id| @intFromBool(try cursor.lastIteration(id)),
        .byte_offset => |expression| try cursor.offset(expression),
        .bound_buffer_byte_offset => |bank| blk: {
            var found: ?u64 = null;
            for (buffers) |buffer| {
                if (buffer.bank != bank) continue;
                if (found != null) return error.InvalidControl;
                found = buffer.view.byte_offset;
            }
            break :blk found orelse return error.InvalidControl;
        },
    };
    return switch (binding.encoding) {
        .native => if (binding.expression == .last_iteration)
            .{ .u32 = @intCast(value) }
        else
            .{ .u64 = value },
        .checked_u32 => .{
            .u32 = std.math.cast(u32, value) orelse return error.ControlScalarOverflow,
        },
        .low_u32 => .{ .u32 = @truncate(value) },
        .high_u32 => .{ .u32 = @intCast(value >> 32) },
    };
}

const test_limits: Limits = .{ .depth = 8, .carries = 16, .work = 1000, .arguments = 16 };

fn drivePredicated(cursor: *Cursor, stops: []const struct { frame: usize, trip: u64 }, launches: []u64) !void {
    while (cursor.peek()) |instruction| {
        if (cursor.predicate() != null) {
            const index = cursor.program.instruction_frame[cursor.pc];
            const trip = cursor.frames[index].ordinal + 1;
            var proceed = true;
            for (stops) |stop| {
                if (stop.frame == index and trip >= stop.trip) proceed = false;
            }
            try cursor.decide(proceed);
            try std.testing.expectError(error.InvalidControlStep, cursor.decide(proceed));
        }
        if (instruction == .launch) launches[instruction.launch.node] += 1;
        try cursor.commit();
    }
}

pub const Versions = struct {
    views: []const View,
    references: []u32,
    occupied: []usize,

    pub fn words(count: usize) usize {
        return count / @bitSizeOf(usize) + @intFromBool(count % @bitSizeOf(usize) != 0);
    }

    pub fn init(views: []const View, references: []u32, occupied: []usize) Error!Versions {
        if (references.len != views.len or occupied.len != words(views.len)) {
            return error.InvalidControl;
        }
        for (views, 0..) |view, i| {
            if (view.byte_offset != 0 or view.footprint_bytes > view.allocation_bytes) return error.InvalidControlView;
            if (i != 0 and views[i - 1].footprint_bytes < view.footprint_bytes) return error.InvalidControlView;
            for (views[0..i]) |prior| {
                if (prior.allocation == view.allocation) return error.InvalidControlView;
            }
        }
        @memset(references, 0);
        @memset(occupied, 0);
        return .{
            .views = views,
            .references = references,
            .occupied = occupied,
        };
    }

    fn retain(self: *Versions, view: ?View) void {
        const index = if (view) |bound| bound.version orelse return else return;
        std.debug.assert(index < self.references.len);
        std.debug.assert(self.references[index] != std.math.maxInt(u32));
        self.references[index] += 1;
        self.occupied[index / @bitSizeOf(usize)] |=
            @as(usize, 1) << @intCast(index % @bitSizeOf(usize));
    }

    fn release(self: *Versions, view: ?View) void {
        const index = if (view) |bound| bound.version orelse return else return;
        std.debug.assert(index < self.references.len);
        std.debug.assert(self.references[index] != 0);
        self.references[index] -= 1;
        if (self.references[index] == 0) {
            self.occupied[index / @bitSizeOf(usize)] &=
                ~(@as(usize, 1) << @intCast(index % @bitSizeOf(usize)));
        }
    }

    fn replace(self: *Versions, destination: *?View, source: ?View) void {
        self.retain(source);
        self.release(destination.*);
        destination.* = source;
    }

    fn classBoundary(self: *const Versions, bytes: u64, inclusive: bool) usize {
        var first: usize = 0;
        var end = self.views.len;
        while (first < end) {
            const middle = first + (end - first) / 2;
            const size = self.views[middle].footprint_bytes;
            if (size > bytes or (inclusive and size == bytes)) first = middle + 1 else end = middle;
        }
        return first;
    }

    fn unused(self: *const Versions, shape: View) Error!View {
        const first = self.classBoundary(shape.footprint_bytes, false);
        const end = self.classBoundary(shape.footprint_bytes, true);
        if (first == end) return error.InvalidControlView;
        const bits = @bitSizeOf(usize);
        var selected: ?usize = null;
        for (first / bits..Versions.words(end)) |word_index| {
            var candidates = ~self.occupied[word_index];
            if (word_index == first / bits) candidates &= @as(usize, std.math.maxInt(usize)) << @intCast(first % bits);
            if (word_index == end / bits and end % bits != 0) {
                candidates &= (@as(usize, 1) << @intCast(end % bits)) - 1;
            }
            if (candidates != 0) {
                selected = word_index * bits + @ctz(candidates);
                break;
            }
        }
        const index = selected orelse return error.ControlVersions;
        var result = self.views[index];
        result.version = index;
        result.logical_elements = shape.logical_elements;
        result.footprint_bytes = shape.footprint_bytes;
        return result;
    }
};

pub const CarryState = struct {
    initial: ?View = null,
    current: ?View = null,
    next: ?View = null,
};

pub const BindingRequirements = struct {
    values: usize,
    carries: usize,
    versions: usize,
    version_bytes: u64,
    occupancy_words: usize,
    released_words: usize,

    pub fn derive(program: *const Program, value_count: usize) Error!BindingRequirements {
        var bytes: u64 = 0;
        var count: usize = 0;
        for (program.version_classes) |class| {
            bytes = @max(bytes, class.byte_size);
            count = std.math.add(usize, count, class.count) catch return error.ControlOverflow;
        }
        if (count > std.math.maxInt(u32)) return error.ControlOverflow;
        return .{
            .values = value_count,
            .carries = program.needed.carries,
            .versions = count,
            .version_bytes = bytes,
            .occupancy_words = Versions.words(count),
            .released_words = if (program.release == .prepared) Versions.words(value_count) else 0,
        };
    }
};

pub const Bindings = struct {
    base: []const ?View,
    values: []?View,
    carries: []CarryState,
    versions: Versions,
    released: []usize,

    pub fn init(
        program: *const Program,
        base: []const ?View,
        values: []?View,
        carries: []CarryState,
        versions: Versions,
        released: []usize,
    ) Error!Bindings {
        const needed = try BindingRequirements.derive(program, base.len);
        if (base.len != values.len or carries.len != needed.carries) return error.InvalidControl;
        if (versions.views.len < needed.versions) return error.ControlVersions;
        for (versions.views) |version| {
            for (base) |seed| {
                if (seed) |view| {
                    if (version.allocation == view.allocation) return error.InvalidControlView;
                }
            }
        }
        for (program.version_classes) |class| {
            var available: usize = 0;
            for (versions.views) |version| {
                if (version.footprint_bytes == class.byte_size and version.allocation_bytes >= class.byte_size) available += 1;
            }
            if (available < class.count) return error.ControlVersions;
        }
        if (released.len != needed.released_words) return error.InvalidControl;
        @memset(values, null);
        @memset(carries, .{});
        for (base) |seed| {
            if (seed) |view| if (view.version != null) return error.InvalidControlView;
        }
        @memset(released, 0);
        return .{ .base = base, .values = values, .carries = carries, .versions = versions, .released = released };
    }

    fn poisoned(self: *const Bindings, id: canonical.Value) bool {
        return self.released.len != 0 and self.released[id / @bitSizeOf(usize)] & (@as(usize, 1) << @intCast(id % @bitSizeOf(usize))) != 0;
    }

    fn define(self: *Bindings, id: canonical.Value, view: View) void {
        self.versions.replace(&self.values[id], view);
        if (self.released.len != 0) self.released[id / @bitSizeOf(usize)] &= ~(@as(usize, 1) << @intCast(id % @bitSizeOf(usize)));
    }

    pub fn before(self: *Bindings, cursor: *const Cursor) void {
        switch (cursor.program.release) {
            .prepared => |*certificate| {
                const live = certificate.liveRow(cursor);
                for (certificate.candidates, 0..) |id, index| {
                    if (release_mod.Certificate.holds(live, index)) continue;
                    self.versions.replace(&self.values[id], null);
                    self.released[id / @bitSizeOf(usize)] |= @as(usize, 1) << @intCast(id % @bitSizeOf(usize));
                }
            },
            .conservative, .refused => {},
        }
    }

    pub fn reset(self: *Bindings) void {
        @memset(self.released, 0);
        for (self.values) |*entry| self.versions.replace(entry, null);
        for (self.carries) |*carry| {
            self.versions.replace(&carry.initial, null);
            self.versions.replace(&carry.current, null);
            self.versions.replace(&carry.next, null);
        }
    }

    pub fn value(self: *const Bindings, id: canonical.Value) Error!View {
        if (id >= self.values.len) return error.InvalidControl;
        if (self.poisoned(id)) return error.ReleasedControlValue;
        if (self.values[id]) |view| return view;
        return self.base[id] orelse error.UnboundControlValue;
    }

    pub fn resolve(
        self: *const Bindings,
        cursor: *const Cursor,
        expression: canonical.View,
    ) Error!View {
        const source = switch (expression.source) {
            .value => |id| try self.value(id),
            .carry => |reference| blk: {
                var found: ?View = null;
                for (cursor.program.frames, cursor.frames) |frame, activation| {
                    if (frame.id != reference.frame or !activation.active) continue;
                    const loop = cursor.program.tape.instructions[frame.begin].begin;
                    if (reference.index >= loop.carries.len) return error.InvalidControl;
                    const carry = self.carries[frame.carry_offset + reference.index];
                    found = switch (reference.role) {
                        .initial => carry.initial,
                        .current => carry.current,
                        .next => carry.next,
                    };
                }
                break :blk found orelse return error.InvalidControl;
            },
        };
        return source.resolve(cursor, expression);
    }

    pub fn begin(self: *Bindings, cursor: *const Cursor) Error!void {
        self.before(cursor);
        const loop = cursor.program.tape.instructions[cursor.pc].begin;
        const frame = cursor.program.frames[cursor.program.instruction_frame[cursor.pc]];
        const active_carries = self.carries[frame.carry_offset..][0..loop.carries.len];
        for (loop.carries, active_carries) |declaration, *carry| {
            const initial = try self.resolve(cursor, declaration.initial);
            self.versions.replace(&carry.initial, initial);
            self.versions.replace(&carry.current, initial);
            self.define(declaration.input_value, initial);
            if (loop.trips == 0) {
                self.define(declaration.result_value, initial);
                self.versions.replace(&carry.initial, null);
                self.versions.replace(&carry.current, null);
            } else if (declaration.takesVersions()) {
                const next = try self.versions.unused(initial);
                self.versions.replace(&carry.next, next);
                self.define(declaration.output_value, next);
            }
        }
    }

    pub fn end(self: *Bindings, cursor: *const Cursor) Error!void {
        self.before(cursor);
        const index = cursor.program.instruction_frame[cursor.pc];
        const frame = cursor.program.frames[index];
        const loop = cursor.program.tape.instructions[frame.begin].begin;
        const final = cursor.finalTrip(index);
        const active_carries = self.carries[frame.carry_offset..][0..loop.carries.len];
        for (loop.carries, active_carries) |declaration, *carry| {
            const output = if (declaration.forwarded) |view|
                try self.resolve(cursor, view)
            else
                try self.value(declaration.output_value);
            self.versions.replace(&carry.next, output);
        }
        for (loop.carries, active_carries) |declaration, *carry| {
            const output = carry.next.?;
            if (declaration.takesVersions() and output.footprint_bytes != declaration.initial.footprint_bytes) {
                return error.InvalidControlView;
            }
            self.versions.replace(&carry.current, output);
            self.define(declaration.input_value, output);
            if (final) {
                self.define(declaration.result_value, output);
                self.versions.replace(&carry.initial, null);
                self.versions.replace(&carry.current, null);
                self.versions.replace(&carry.next, null);
            } else {
                self.versions.replace(&carry.next, null);
                if (declaration.takesVersions()) {
                    const next = try self.versions.unused(output);
                    self.versions.replace(&carry.next, next);
                    self.define(declaration.output_value, next);
                }
            }
        }
    }
};

pub const ScalarIdentity = struct {
    kind: gpu_abi.DType,
    bits: u64,

    pub fn init(argument: gpu_abi.ScalarArgument) ScalarIdentity {
        return switch (argument) {
            .u32 => |value| .{ .kind = .u32, .bits = value },
            .i32 => |value| .{ .kind = .i32, .bits = @as(u32, @bitCast(value)) },
            .u64 => |value| .{ .kind = .u64, .bits = value },
            .i64 => |value| .{ .kind = .i64, .bits = @bitCast(value) },
            .f32 => |value| .{ .kind = .f32, .bits = @as(u32, @bitCast(value)) },
            .f64 => |value| .{ .kind = .f64, .bits = @bitCast(value) },
        };
    }
};

pub const ArgumentIdentity = union(enum) {
    buffer: struct { bank: u32, kind: gpu_abi.DType, view: View },
    scalar: struct { bank: u32, value: ScalarIdentity },
};

pub const LaunchScratch = struct {
    views: []View,
    scalars: []gpu_abi.ScalarArgument,
    identity: []ArgumentIdentity,
    bound: []BoundView,
};

pub const ResolvedArgumentIdentity = struct {
    program: *const Program,
    binding_owner: *const Bindings,
    node: u32,
    arguments: []const ArgumentIdentity,

    pub fn storageBytes(count: usize) error{ControlOverflow}!usize {
        return std.math.mul(usize, count, @sizeOf(ArgumentIdentity)) catch
            return error.ControlOverflow;
    }

    pub fn eql(self: ResolvedArgumentIdentity, other: ResolvedArgumentIdentity) bool {
        if (self.program != other.program or self.binding_owner != other.binding_owner or
            self.node != other.node or self.arguments.len != other.arguments.len)
        {
            return false;
        }
        for (self.arguments, other.arguments) |lhs, rhs| {
            if (!std.meta.eql(lhs, rhs)) return false;
        }
        return true;
    }
};

pub const OwnedAbi = struct {
    allocator: std.mem.Allocator,
    abi: Abi,
    order: ?[]const PhysicalArgument,

    pub fn init(allocator: std.mem.Allocator, arguments: []const canonical.Argument) Error!OwnedAbi {
        if (arguments.len > @import("gpu").contract.max_launch_arguments) {
            return error.ControlArguments;
        }
        var buffer_count: usize = 0;
        for (arguments) |argument| {
            if (argument.bank == .buffer) buffer_count += 1;
        }
        const buffers = try allocator.alloc(gpu_abi.DType, buffer_count);
        errdefer allocator.free(buffers);
        const scalars = try allocator.alloc(?gpu_abi.DType, arguments.len - buffer_count);
        errdefer allocator.free(scalars);
        @memset(scalars, null);
        for (arguments) |argument| {
            switch (argument.bank) {
                .buffer => |bank| {
                    if (bank >= buffers.len) return error.InvalidControl;
                    buffers[bank] = argument.dtype orelse return error.InvalidControl;
                },
                .scalar => |bank| {
                    if (bank >= scalars.len) return error.InvalidControl;
                    scalars[bank] = argument.dtype;
                },
            }
        }
        const abi = try Abi.init(arguments, buffers, scalars);
        var raw = true;
        for (arguments) |argument| {
            const position = switch (argument.bank) {
                .buffer => |bank| bank,
                .scalar => |bank| @as(u32, @intCast(buffer_count)) + bank,
            };
            raw = raw and argument.argument_index == position;
        }
        if (raw) return .{ .allocator = allocator, .abi = abi, .order = null };
        const order = try allocator.alloc(PhysicalArgument, arguments.len);
        for (arguments, order) |argument, *entry| {
            entry.* = .{ .argument_index = argument.argument_index, .bank = switch (argument.bank) {
                .buffer => |bank| .{ .buffer = bank },
                .scalar => |bank| .{ .scalar = bank },
            } };
        }
        return .{ .allocator = allocator, .abi = abi, .order = order };
    }

    pub fn metadataBytes(self: *const OwnedAbi) Error!usize {
        const buffers = std.math.mul(usize, self.abi.buffer_types.len, @sizeOf(gpu_abi.DType)) catch
            return error.ControlOverflow;
        const scalars = std.math.mul(usize, self.abi.scalar_types.len, @sizeOf(?gpu_abi.DType)) catch
            return error.ControlOverflow;
        const order = std.math.mul(usize, if (self.order) |entries| entries.len else 0, @sizeOf(PhysicalArgument)) catch
            return error.ControlOverflow;
        const banks = std.math.add(usize, buffers, scalars) catch return error.ControlOverflow;
        return std.math.add(usize, banks, order) catch return error.ControlOverflow;
    }

    pub fn deinit(self: *OwnedAbi) void {
        if (self.order) |order| self.allocator.free(order);
        self.allocator.free(self.abi.scalar_types);
        self.allocator.free(self.abi.buffer_types);
        self.* = undefined;
    }
};

pub const Abi = struct {
    arguments: []const canonical.Argument,
    buffer_types: []const gpu_abi.DType,
    scalar_types: []const ?gpu_abi.DType,

    pub fn init(
        arguments: []const canonical.Argument,
        buffer_types: []const gpu_abi.DType,
        scalar_types: []const ?gpu_abi.DType,
    ) Error!Abi {
        const capacity = @import("gpu").contract.max_launch_arguments;
        if (arguments.len > capacity or buffer_types.len > capacity or
            scalar_types.len > capacity) return error.ControlArguments;
        if (arguments.len != buffer_types.len + scalar_types.len) return error.InvalidControl;
        var physical: [capacity]bool = @splat(false);
        var buffers: [capacity]bool = @splat(false);
        var scalars: [capacity]bool = @splat(false);
        for (arguments) |argument| {
            if (argument.argument_index >= arguments.len or physical[argument.argument_index]) {
                return error.InvalidControl;
            }
            physical[argument.argument_index] = true;
            switch (argument.bank) {
                .buffer => |bank| {
                    if (bank >= buffer_types.len or buffers[bank]) return error.InvalidControl;
                    const declared: ?gpu_abi.DType = argument.dtype;
                    if (declared != buffer_types[bank]) return error.InvalidControl;
                    buffers[bank] = true;
                },
                .scalar => |bank| {
                    if (bank >= scalar_types.len or scalars[bank]) return error.InvalidControl;
                    const declared: ?gpu_abi.DType = argument.dtype;
                    if (declared != scalar_types[bank]) return error.InvalidControl;
                    scalars[bank] = true;
                },
            }
        }
        return .{
            .arguments = arguments,
            .buffer_types = buffer_types,
            .scalar_types = scalar_types,
        };
    }

    pub fn prepareLaunch(
        self: Abi,
        cursor: *const Cursor,
        bindings: *const Bindings,
        launch: canonical.Launch,
        runtime_arguments: []const gpu_abi.ScalarArgument,
        envelopes: []const canonical.BufferOffset,
        scratch: LaunchScratch,
    ) Error!ResolvedArgumentIdentity {
        const views = scratch.views;
        const scalars = scratch.scalars;
        const identity_storage = scratch.identity;
        const resolved = scratch.bound;
        if (views.len != self.buffer_types.len or scalars.len != self.scalar_types.len or
            launch.buffers.len != views.len or launch.scalars.len != scalars.len or
            identity_storage.len < self.arguments.len or resolved.len < launch.buffers.len)
        {
            return error.InvalidControl;
        }
        const capacity = @import("gpu").contract.max_launch_arguments;
        var buffers_seen: [capacity]bool = @splat(false);
        var scalars_seen: [capacity]bool = @splat(false);
        for (launch.buffers, 0..) |binding, index| {
            if (binding.index >= views.len or buffers_seen[binding.index]) {
                return error.InvalidControl;
            }
            buffers_seen[binding.index] = true;
            const view = try bindings.resolve(cursor, binding.view);
            views[binding.index] = view;
            resolved[index] = .{ .bank = binding.index, .view = view };
        }
        for (launch.scalars) |binding| {
            if (binding.index >= scalars.len or scalars_seen[binding.index]) {
                return error.InvalidControl;
            }
            scalars_seen[binding.index] = true;
            if (self.scalar_types[binding.index] == null and
                (binding.expression != .runtime_argument or binding.encoding != .native))
            {
                return error.InvalidControl;
            }
            scalars[binding.index] = try evaluateScalar(
                cursor,
                binding,
                resolved[0..launch.buffers.len],
                runtime_arguments,
            );
        }
        try self.validateTuple(views, scalars, envelopes);
        for (self.arguments) |argument| {
            identity_storage[argument.argument_index] = switch (argument.bank) {
                .buffer => |bank| .{ .buffer = .{
                    .bank = bank,
                    .kind = self.buffer_types[bank],
                    .view = views[bank],
                } },
                .scalar => |bank| .{ .scalar = .{
                    .bank = bank,
                    .value = ScalarIdentity.init(scalars[bank]),
                } },
            };
        }
        return .{
            .program = cursor.program,
            .binding_owner = bindings,
            .node = launch.node,
            .arguments = identity_storage[0..self.arguments.len],
        };
    }

    pub fn validateTuple(
        self: Abi,
        views: []const View,
        scalars: []const gpu_abi.ScalarArgument,
        envelopes: []const canonical.BufferOffset,
    ) Error!void {
        if (views.len != self.buffer_types.len) return error.InvalidControl;
        try self.validateScalars(scalars);
        for (envelopes) |envelope| {
            if (envelope.buffer_bank >= self.buffer_types.len) return error.InvalidControl;
            if (envelope.element_bytes != self.buffer_types[envelope.buffer_bank].sizeOf()) {
                return error.InvalidControl;
            }
        }
        try checkOffsets(envelopes, views, scalars);
        for (views, 0..) |view, bank| {
            if (view.byte_offset == 0) continue;
            for (envelopes) |envelope| {
                if (envelope.buffer_bank == bank) break;
            } else return error.InvalidControlView;
        }
    }

    pub fn validateScalars(self: Abi, scalars: []const gpu_abi.ScalarArgument) Error!void {
        if (scalars.len != self.scalar_types.len) return error.InvalidControl;
        for (scalars, self.scalar_types) |scalar, dtype| {
            const actual = ScalarIdentity.init(scalar).kind;
            if (dtype) |declared| if (actual != declared) return error.InvalidControl;
        }
    }
};

fn checkOffsets(
    envelopes: []const canonical.BufferOffset,
    views: []const View,
    scalars: []const gpu_abi.ScalarArgument,
) Error!void {
    for (envelopes) |envelope| {
        if (envelope.buffer_bank >= views.len or envelope.scalar_bank >= scalars.len or
            envelope.element_bytes == 0) return error.InvalidControl;
        const view = views[envelope.buffer_bank];
        if (view.byte_offset % envelope.element_bytes != 0 or
            view.footprint_bytes % envelope.element_bytes != 0) return error.InvalidControlView;
        const logical_bytes = std.math.mul(
            u64,
            view.logical_elements,
            envelope.element_bytes,
        ) catch return error.InvalidControlView;
        if (logical_bytes > view.footprint_bytes) return error.InvalidControlView;
        const end = std.math.add(
            u64,
            view.byte_offset,
            view.footprint_bytes,
        ) catch return error.InvalidControlView;
        if (end > view.allocation_bytes or view.byte_offset > envelope.maximum_byte_offset or
            end / envelope.element_bytes >
                envelope.maximum_element_end) return error.InvalidControlView;
        const offset =
            std.math.cast(u32, view.byte_offset) orelse return error.ControlScalarOverflow;
        const scalar = scalars[envelope.scalar_bank];
        if (scalar != .u32 or scalar.u32 != offset) return error.InvalidControlView;
    }
}
