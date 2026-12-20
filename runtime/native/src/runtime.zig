const std = @import("std");
const builtin = @import("builtin");
const accy = @import("accy");
const choir = @import("choir");

pub fn hostAllocator() std.mem.Allocator {
    if (comptime builtin.cpu.arch.isWasm()) return std.heap.wasm_allocator;
    if (comptime builtin.os.tag == .freestanding) return std.heap.page_allocator;
    if (comptime builtin.single_threaded) return if (builtin.link_libc) std.heap.c_allocator else std.heap.page_allocator;
    return std.heap.smp_allocator;
}

const conversion = @import("conversion.zig");
const data = @import("data/root.zig");
const dialect = @import("dialect.zig");
const engine = @import("engine.zig");
const gpu = @import("gpu");
const hybrid_program = @import("hybrid.zig");
const lane_program = @import("lanes.zig");
const hoist = @import("hoist.zig");
const signature = @import("signature.zig");
const word_trace = @import("word_trace.zig");
pub const execution_identity = @import("execution_identity.zig");

const ir = choir.ir;

pub const context_schemas = ir.Context.Limits.testing.resource_schemas;
pub const context_pool_bytes = 64 * 1024 * 1024;
const context_capacity = ir.Context.Capacity.pooled(context_schemas, context_pool_bytes) catch unreachable;

pub const Limits = struct {
    programs: usize,
    context_bytes: usize,
    scratch_bytes: usize,
    engine_bytes: usize,
    mapped_bytes: u64,
    image_sections: u32,
    closure_frame_bytes: u64,
    closure_heap_bytes: u64,
    module_bytes: usize,
    round_trip_bytes: usize,
    lanes: usize,
    nesting_depth: usize,
    loop_lanes: usize,
    type_nodes: usize,
    type_bytes: usize,
    rank: usize,
    prefix_sums: usize,
    frames: usize,
    walks: usize,
    atoms: usize,
    data_sorts: usize,
    data_children: usize,
    data_constructors: usize,
    data_declarations: usize,
    data_arena_words: u64,
    literal_lanes: usize,
    literal_bytes: usize,
    literal_nodes: usize,
    literal_depth: usize,
    literal_operations: usize,

    pub const Marks = struct { scratch: usize, engine: usize };

    pub const measured = Marks{ .scratch = 9_382_500, .engine = 116_264 };

    pub const default = Limits{
        .programs = 16,
        .context_bytes = context_capacity.storage_bytes,
        .scratch_bytes = 128 << 20,
        .engine_bytes = 1 << 20,
        .mapped_bytes = engine.mapped_bytes,
        .image_sections = engine.image_sections,
        .closure_frame_bytes = conversion.closure_frame_words * @sizeOf(u64),
        .closure_heap_bytes = conversion.default_closure_heap_bytes,
        .module_bytes = 1 << 22,
        .round_trip_bytes = 1 << 16,
        .lanes = signature.max_components,
        .nesting_depth = 0,
        .loop_lanes = conversion.max_loop_lanes,
        .type_nodes = 0,
        .type_bytes = signature.max_type_bytes,
        .rank = 0,
        .prefix_sums = 0,
        .frames = 0,
        .walks = 0,
        .atoms = 0,
        .data_sorts = data.layout.max_sorts,
        .data_children = data.layout.max_children,
        .data_constructors = data.layout.max_constructors,
        .data_declarations = data.closure.max_entries,
        .data_arena_words = data.arena.max_words,
        .literal_lanes = signature.max_literal_lanes,
        .literal_bytes = signature.max_literal_bytes,
        .literal_nodes = signature.max_literal_nodes,
        .literal_depth = signature.max_literal_depth,
        .literal_operations = signature.max_literal_operations,
    };
};

const limits = Limits.default;
const Occupancy = @Int(.unsigned, limits.programs);

comptime {
    std.debug.assert(limits.programs <= 32);
}

pub const Handle = u64;

pub const Error = error{
    ResourceRoundTripUnsupported,
    CallFailed,
    DomainFailure,
    ClosureStorageExceeded,
    ClosureFramesExceeded,
    NoProgram,
    ProgramTableFull,
    SignatureMismatch,
    ModuleTooLarge,
    AnswerTooLarge,
    ArgumentTypeMismatch,
    HeldMismatch,
    LaneCapacityTooSmall,
    WorkspaceTooSmall,
    GeneratorUnseeded,
    ChainOutOfRange,
    ChainSizeMismatch,
    ContextMemoryExhausted,
    ProgramMemoryExhausted,
    WorkingMemoryExhausted,
    HoistingChanged,
    EmittedFunctionUnavailable,
};

pub const Region = enum {
    context,
    scratch,
    engine,
    workspace,
    shape,
    nesting,
    lanes,
    loop_lanes,
    type_nodes,
    type_key,
    prefix_sums,
    frames,
    atoms,
    literal_lanes,
    literal_bytes,
    literal_nodes,
    literal_depth,
    literal_operations,
    target,
    type_syntax_bytes,
    type_syntax_nodes,
    type_syntax_depth,
    image_bytes,
    image_entries,
    data_constructors,
    data_declarations,
    data_workspace,
};

pub const Bound = struct { region: Region, unit: []const u8, limit: usize, err: anyerror };

pub const count_bounds = [_]Bound{
    .{ .region = .shape, .unit = "axes", .limit = limits.rank, .err = error.RankExceeded },
    .{ .region = .nesting, .unit = "levels", .limit = limits.nesting_depth, .err = error.NestingDepthExceeded },
    .{ .region = .lanes, .unit = "lanes", .limit = limits.lanes, .err = error.ValueLanesExceeded },
    .{ .region = .loop_lanes, .unit = "lanes", .limit = limits.loop_lanes, .err = error.LoopLanesExceeded },
    .{ .region = .type_nodes, .unit = "nodes", .limit = limits.type_nodes, .err = error.TypeNodesExceeded },
    .{ .region = .type_key, .unit = "bytes", .limit = limits.type_bytes, .err = error.TypeKeyTooLong },
    .{ .region = .prefix_sums, .unit = "prefix sums", .limit = limits.prefix_sums, .err = error.PrefixSumsExceeded },
    .{ .region = .frames, .unit = "frames", .limit = limits.frames, .err = error.FramesExceeded },
    .{ .region = .atoms, .unit = "atoms", .limit = limits.atoms, .err = error.AtomsExceeded },
    .{ .region = .literal_lanes, .unit = "lanes", .limit = limits.literal_lanes, .err = error.LiteralLanesExceeded },
    .{ .region = .literal_bytes, .unit = "bytes", .limit = limits.literal_bytes, .err = error.LiteralBytesExceeded },
    .{ .region = .literal_nodes, .unit = "nodes", .limit = limits.literal_nodes, .err = error.LiteralNodesExceeded },
    .{ .region = .literal_depth, .unit = "levels", .limit = limits.literal_depth, .err = error.LiteralDepthExceeded },
    .{ .region = .literal_operations, .unit = "operations", .limit = limits.literal_operations, .err = error.LiteralOperationsExceeded },
    .{ .region = .type_syntax_bytes, .unit = "bytes", .limit = signature.max_type_syntax_bytes, .err = error.TypeSyntaxBytesExceeded },
    .{ .region = .type_syntax_nodes, .unit = "nodes", .limit = 0, .err = error.TypeSyntaxNodesExceeded },
    .{ .region = .type_syntax_depth, .unit = "levels", .limit = 0, .err = error.TypeSyntaxDepthExceeded },
    .{ .region = .data_constructors, .unit = "constructors", .limit = limits.data_constructors, .err = error.DataConstructorsExceeded },
    .{ .region = .data_declarations, .unit = "declarations", .limit = limits.data_declarations, .err = error.DataDeclarationsExceeded },
};

pub const first_count_region: usize = @backingInt(count_bounds[0].region);

comptime {
    for (count_bounds, 0..) |bound, index| {
        std.debug.assert(bound.region != .target);
        std.debug.assert(@backingInt(bound.region) >= first_count_region);
        for (count_bounds[0..index]) |prior| std.debug.assert(prior.region != bound.region);
    }
    std.debug.assert(first_count_region + count_bounds.len + 4 == std.enums.values(Region).len);
}

pub fn labelOf(comptime region: Region) []const u8 {
    comptime var label: [@tagName(region).len]u8 = @tagName(region)[0..].*;
    inline for (&label) |*char| {
        if (char.* == '_') char.* = ' ';
    }
    const fixed = label;
    return &fixed;
}

pub fn unitOf(comptime region: Region) []const u8 {
    if (region == .target) return "";
    if (region == .image_bytes or region == .data_workspace) return "bytes";
    if (region == .image_entries) return "entries";
    if (@backingInt(region) < first_count_region) return "bytes";
    for (count_bounds) |bound| if (bound.region == region) return bound.unit;
    unreachable;
}

pub const Exhaustion = struct {
    region: Region,
    segment: ?[]const u8 = null,
    limit: usize,
    in_use: usize,
    request: usize,
    module_bytes: usize,
};

pub var engine_cap: if (builtin.is_test) ?usize else void = if (builtin.is_test) null else {};
pub var scratch_cap: if (builtin.is_test) ?usize else void = if (builtin.is_test) null else {};

const Arena = struct {
    region: Region,
    fixed: std.heap.FixedBufferAllocator,
    whole: if (builtin.is_test) usize else void,
    peak: usize = 0,
    refused: ?Exhaustion = null,

    pub fn init(region: Region, buffer: []u8) Arena {
        const whole = if (builtin.is_test) buffer.len else {};
        return .{ .region = region, .fixed = .init(buffer), .whole = whole };
    }

    pub fn allocator(self: *Arena) std.mem.Allocator {
        return .{ .ptr = self, .vtable = &.{
            .alloc = alloc,
            .resize = resize,
            .remap = remap,
            .free = free,
        } };
    }

    pub fn reset(self: *Arena) void {
        if (builtin.is_test) {
            const cap = switch (self.region) {
                .engine => engine_cap,
                .scratch => scratch_cap,
                else => null,
            } orelse self.whole;
            std.debug.assert(cap <= self.whole);
            self.fixed.buffer = self.fixed.buffer.ptr[0..cap];
        }
        self.fixed.reset();
        self.refused = null;
    }

    fn note(self: *Arena) void {
        self.peak = @max(self.peak, self.fixed.end_index);
    }

    fn alloc(pointer: *anyopaque, len: usize, alignment: std.mem.Alignment, ret: usize) ?[*]u8 {
        const self: *Arena = @ptrCast(@alignCast(pointer));
        const memory = self.fixed.allocator().rawAlloc(len, alignment, ret) orelse {
            self.refused = .{
                .region = self.region,
                .limit = self.fixed.buffer.len,
                .in_use = self.fixed.end_index,
                .request = len,
                .module_bytes = 0,
            };
            return null;
        };
        self.note();
        return memory;
    }

    fn resize(
        pointer: *anyopaque,
        memory: []u8,
        alignment: std.mem.Alignment,
        len: usize,
        ret: usize,
    ) bool {
        const self: *Arena = @ptrCast(@alignCast(pointer));
        const resized = self.fixed.allocator().rawResize(memory, alignment, len, ret);
        if (resized) self.note();
        return resized;
    }

    fn remap(
        pointer: *anyopaque,
        memory: []u8,
        alignment: std.mem.Alignment,
        len: usize,
        ret: usize,
    ) ?[*]u8 {
        const self: *Arena = @ptrCast(@alignCast(pointer));
        const fixed = self.fixed.allocator();
        const remapped = fixed.rawRemap(memory, alignment, len, ret) orelse return null;
        self.note();
        return remapped;
    }

    fn free(pointer: *anyopaque, memory: []u8, alignment: std.mem.Alignment, ret: usize) void {
        const self: *Arena = @ptrCast(@alignCast(pointer));
        self.fixed.allocator().rawFree(memory, alignment, ret);
    }
};

const Recycler = struct {
    backing: std.mem.Allocator,
    region: *std.heap.FixedBufferAllocator,
    freed: [classes]?*Link = @splat(null),

    const Link = struct { next: ?*Link };
    const least_log2 = 4;
    const steps_log2 = 2;
    const steps = 1 << steps_log2;
    const classes = (@bitSizeOf(usize) - least_log2) * steps;
    const least: std.mem.Alignment = .fromByteUnits(1 << least_log2);

    pub fn allocator(self: *Recycler) std.mem.Allocator {
        return .{ .ptr = self, .vtable = &.{
            .alloc = alloc,
            .resize = resize,
            .remap = remap,
            .free = free,
        } };
    }

    fn reset(self: *Recycler) void {
        self.freed = @splat(null);
    }

    fn classOf(len: usize) ?usize {
        const wanted = @max(len, 1 << least_log2);
        const log2 = std.math.log2_int(usize, wanted);
        const step = @as(usize, 1) << (log2 - steps_log2);
        const above = (wanted - (@as(usize, 1) << log2) + step - 1) / step;
        const class = (@as(usize, log2) - least_log2) * steps + above;
        return if (class < classes) class else null;
    }

    fn sizeOf(class: usize) usize {
        const log2: std.math.Log2Int(usize) = @intCast(class / steps + least_log2);
        return (@as(usize, 1) << log2) + (class % steps) * (@as(usize, 1) << (log2 - steps_log2));
    }

    fn alloc(pointer: *anyopaque, len: usize, alignment: std.mem.Alignment, ret: usize) ?[*]u8 {
        const self: *Recycler = @ptrCast(@alignCast(pointer));
        const class = classOf(len) orelse return null;
        if (self.freed[class]) |link| {
            if (alignment.check(@intFromPtr(link))) {
                self.freed[class] = link.next;
                return @ptrCast(link);
            }
        }
        return self.backing.rawAlloc(sizeOf(class), alignment.max(least), ret);
    }

    fn resize(_: *anyopaque, memory: []u8, _: std.mem.Alignment, len: usize, _: usize) bool {
        const class = classOf(memory.len) orelse return false;
        return len <= sizeOf(class);
    }

    fn remap(pointer: *anyopaque, memory: []u8, alignment: std.mem.Alignment, len: usize, ret: usize) ?[*]u8 {
        return if (resize(pointer, memory, alignment, len, ret)) memory.ptr else null;
    }

    fn free(pointer: *anyopaque, memory: []u8, _: std.mem.Alignment, _: usize) void {
        const self: *Recycler = @ptrCast(@alignCast(pointer));
        const class = classOf(memory.len) orelse return;
        const whole = memory.ptr[0..sizeOf(class)];
        if (self.region.isLastAllocation(whole)) {
            self.region.end_index -= whole.len;
            return;
        }
        const link: *Link = @ptrCast(@alignCast(memory.ptr));
        link.* = .{ .next = self.freed[class] };
        self.freed[class] = link;
    }
};

const Slot = struct {
    source_sha256: [32]u8 = @splat(0),
    scalar_identity: ?execution_identity.Scalar = null,
    lane_run: ?*lane_program.Run = null,
    lane_data: ?data.Policy = null,
    hybrid_run: ?*hybrid_program.Run = null,
    hybrid_exhausted: ?usize = null,
    generation: u32 = 1,
    arena: Arena,
    shadow_arena: Arena,
    machine: engine.Engine = undefined,
    handle: engine.Handle = undefined,
    native: engine.Native = undefined,
    arguments: signature.Layout = .{},
    answers: u64 = 0,
    workspace_bytes: u64 = 0,
    workspace_budget: u64 = 0,
    status: ?usize = null,
    data_exhausted: ?usize = null,
    data_arena: ?conversion.ArenaPlace = null,
    data_input: ?usize = null,
    closure_exhausted: ?usize = null,
    closure_frame_bytes: u64 = 0,
    closure_heap_bytes: u64 = 0,
    closure_heap_exhausted: ?usize = null,
    answer_key: []const u8 = &.{},
    answer_looped: bool = false,
    argument_key: []const u8 = &.{},
    data_workspace_at: u64 = 0,
    data_workspace_bytes: u64 = 0,
    image_admissions: []const ImageAdmission = &.{},
    row_admission: data.rows.Error!data.rows.Row = error.DataRowRefused,
    shadow: ?*Shadow = null,
    shadow_storage: Shadow = undefined,
    own_workspace_bytes: u64 = 0,
    held: ?Held = null,
    state_busy: std.atomic.Value(u32) = .init(0),
    addressed_draws: bool = false,
    draw_sites: u32 = 0,
};

const Held = struct {
    layout: signature.Layout,
    words: ?[]u64 = null,
    boundary_words: ?[]u64 = null,
    next_answer: ?[]u64 = null,
    bound: bool = false,
    staged: ?u64 = null,
    stage: engine.Staging = undefined,
    stateful: bool = false,
    full_answer_lanes: u64 = 0,
    slot_count: usize = 0,
    slot_layouts: [lane_program.max_state_slots]signature.Layout = undefined,
    slot_offsets: [lane_program.max_state_slots]usize = @splat(0),
    slot_words: [lane_program.max_state_slots]u64 = @splat(0),
};

const Shadow = struct {
    machine: engine.Engine,
    handle: engine.Handle,
    native: engine.Native,
    check: Check,
    workspace_bytes: u64,
    status: ?usize = null,
    data_exhausted: ?usize = null,
    data_arena: ?conversion.ArenaPlace = null,
    data_input: ?usize = null,
    closure_exhausted: ?usize = null,
    closure_frame_bytes: u64 = 0,
    closure_heap_bytes: u64 = 0,
    closure_heap_exhausted: ?usize = null,
    moved: usize = 0,
    calls: u64 = 0,

    fn destroy(self: *Shadow) void {
        self.machine.release(self.handle) catch {};
        self.machine.deinit();
    }
};

fn changed(mode: Check) Error {
    return switch (mode) {
        .off => unreachable,
        .hoisting => Error.HoistingChanged,
    };
}

const TwinWords = struct {
    workspace: []u64,
    answer: []u64,
    arguments: []u64,
    held: ?[]const u64 = null,
};

const Way = enum { program, twin };

pub const Change = struct { program: ?Refusal, twin: ?Refusal };

pub const Refusal = struct {
    accy: ?lane_program.Failure = null,
    err: anyerror,
    stage: Stage,
    exhaustion: ?Exhaustion = null,
    cause: ?engine.Cause = null,

    fn matches(self: Refusal, other: Refusal) bool {
        if (self.err != other.err or self.stage != other.stage) return false;
        if (self.exhaustion) |found| {
            const other_found = other.exhaustion orelse return false;
            if (found.region != other_found.region) return false;
        } else if (other.exhaustion != null) return false;
        const cause = self.cause orelse return other.cause == null;
        return cause.matches(other.cause orelse return false);
    }
};

const Build = struct {
    arena: *Arena,
    machine: *engine.Engine,
    handle: *engine.Handle,
    native: *engine.Native,
    scalar_identity: ?*?execution_identity.Scalar = null,
    cleans: bool = true,
    hoisted: bool = false,
    held: bool = false,
    addressed_draws: bool = false,
    staging: ?*engine.Staging = null,

    fn program(slot: *Slot) Build {
        return .{
            .arena = &slot.arena,
            .machine = &slot.machine,
            .handle = &slot.handle,
            .native = &slot.native,
            .scalar_identity = &slot.scalar_identity,
            .held = slot.held != null,
            .addressed_draws = slot.addressed_draws,
            .staging = if (slot.held) |*held| (if (held.staged != null) &held.stage else null) else null,
        };
    }

    fn twin(slot: *Slot, mode: Check) Build {
        return .{
            .arena = &slot.shadow_arena,
            .machine = &slot.shadow_storage.machine,
            .handle = &slot.shadow_storage.handle,
            .native = &slot.shadow_storage.native,
            .cleans = mode != .hoisting,
            .held = slot.held != null,
            .addressed_draws = slot.addressed_draws,
        };
    }

    fn destroy(self: Build) void {
        self.machine.release(self.handle.*) catch {};
        self.machine.deinit();
    }
};

const Fault = struct {
    stage: Stage,
    err: anyerror,
    cause: ?engine.Cause = null,
};

var faults = std.EnumArray(Way, ?Fault).initFill(null);

fn injected(way: Way, stage: Stage, cause: *?engine.Cause) !void {
    if (!builtin.is_test) return;
    const fault = faults.get(way) orelse return;
    if (fault.stage != stage) return;
    cause.* = fault.cause;
    return fault.err;
}

pub const Check = enum(u8) {
    off,
    hoisting,
};

var check_mode: Check = .off;

pub fn check(mode: Check) Check {
    lock();
    defer unlock();
    const previous = check_mode;
    check_mode = mode;
    return previous;
}

const context_alignment = context_capacity.storage_alignment.toByteUnits();
var context_storage: [limits.context_bytes]u8 align(context_alignment) = undefined;
var scratch_storage: [limits.scratch_bytes]u8 = undefined;
var engine_storage: [limits.programs][limits.engine_bytes]u8 = undefined;
var shadow_engine_storage: [limits.programs][limits.engine_bytes]u8 = undefined;

var context_arena = std.heap.FixedBufferAllocator.init(&context_storage);
var compile_context: ir.Context = undefined;
var scratch = Arena.init(.scratch, &scratch_storage);
var recycled: Recycler = .{ .backing = scratch.allocator(), .region = &scratch.fixed };
var slots: [limits.programs]Slot = initial: {
    var initial: [limits.programs]Slot = undefined;
    for (&initial, &engine_storage, &shadow_engine_storage) |*slot, *storage, *shadow| {
        slot.* = .{ .arena = .init(.engine, storage), .shadow_arena = .init(.engine, shadow) };
    }
    break :initial initial;
};

var occupied: Occupancy = 0;

var context_peak: usize = 0;

var last_exhaustion: ?Exhaustion = null;

var last_change: ?Change = null;

var last_refusal: ?Refusal = null;

const table_locking = builtin.os.tag != .freestanding and builtin.os.tag != .wasi and !builtin.single_threaded;

var table_mutex: if (table_locking) std.Io.Mutex else void = if (table_locking) .init else {};
var table_holder = if (table_locking) std.atomic.Value(std.Thread.Id).init(0) else {};

fn lock() void {
    if (comptime !table_locking) return;
    std.debug.assert(table_holder.load(.monotonic) != std.Thread.getCurrentId());
    std.Io.Threaded.mutexLockUncancelable(&table_mutex);
    table_holder.store(std.Thread.getCurrentId(), .monotonic);
}

fn unlock() void {
    if (comptime !table_locking) return;
    std.debug.assert(table_holder.load(.monotonic) == std.Thread.getCurrentId());
    table_holder.store(0, .monotonic);
    std.Io.Threaded.mutexUnlock(&table_mutex);
}

pub const default_seed: u64 = 0x9e3779b97f4a7c15;

var generator = std.Random.Xoshiro256.init(default_seed);

threadlocal var test_word_entries: usize = 0;
threadlocal var test_uniform_mappings: usize = 0;

pub fn uniformOn(chain: *[4]u64) callconv(.c) f64 {
    return uniformFromWord(wordOn(chain));
}

pub fn uniformFromWord(word: u64) f64 {
    if (builtin.is_test) test_uniform_mappings +%= 1;
    return @as(f64, @floatFromInt(word >> 11)) * 0x1p-53;
}

pub fn bindWordSymbols(machine: *engine.Engine) !void {
    try machine.bindExternal(conversion.uniform_symbol, @intFromPtr(&uniformOn));
    comptime std.debug.assert(@TypeOf(&uniformOn) == *const fn (*[4]u64) callconv(.c) f64);
    try machine.bindExternal(conversion.word_symbol, @intFromPtr(&wordOn));
    try word_trace.bind(machine);
}

pub fn wordOn(chain: *[4]u64) callconv(.c) u64 {
    if (builtin.is_test) test_word_entries +%= 1;
    var state = std.Random.Xoshiro256{ .s = chain.* };
    const drawn = state.next();
    chain.* = state.s;
    return drawn;
}

pub fn uniform() f64 {
    return uniformOn(&generator.s);
}

pub const max_chains: u64 = 1 << 16;

pub fn seedChain(chain: *[4]u64, seed: u64, index: u64) Error!void {
    if (index >= max_chains) return Error.ChainOutOfRange;
    var state = std.Random.Xoshiro256.init(seed);
    for (0..index) |_| state.jump();
    std.debug.assert(!unseeded(&state.s));
    chain.* = state.s;
}

pub fn nextChain(from: *const [4]u64, to: *[4]u64) Error!void {
    if (unseeded(from)) return Error.GeneratorUnseeded;
    var state = std.Random.Xoshiro256{ .s = from.* };
    state.jump();
    std.debug.assert(!unseeded(&state.s));
    to.* = state.s;
}

fn unseeded(chain: *const [4]u64) bool {
    return std.mem.allEqual(u64, chain, 0);
}

pub fn reseed(seed: u64) void {
    generator = std.Random.Xoshiro256.init(seed);
}

pub const default_workspace_budget: u64 = 1 << 30;

pub const Expected = struct {
    argument: []const u8,
    answer: []const u8,
    held: bool = false,
    stateful: bool = false,
    precision: ?conversion.Precision = null,
};

pub const Stage = enum { context, decode, convert, codegen, resolve };

pub const Phase = enum { context, decode, convert, cleanup, codegen, resolve };

pub const Observer = struct {
    context: *anyopaque,
    reached: *const fn (context: *anyopaque, stage: Phase) void,
};

fn reached(observer: ?Observer, stage: Phase) void {
    if (observer) |watching| watching.reached(watching.context, stage);
}

fn handleOf(index: usize, generation: u32) Handle {
    std.debug.assert(index < limits.programs);
    std.debug.assert(generation != 0);
    return @as(u64, generation) << 32 | index;
}

fn bit(index: usize) Occupancy {
    return @as(Occupancy, 1) << @intCast(index);
}

fn live(handle: Handle) Error!*Slot {
    const index = handle & 0xffff_ffff;
    if (index >= limits.programs) return Error.NoProgram;
    if (@atomicLoad(Occupancy, &occupied, .acquire) & bit(index) == 0) return Error.NoProgram;
    const slot = &slots[index];
    if (@atomicLoad(u32, &slot.generation, .monotonic) != handle >> 32) return Error.NoProgram;
    return slot;
}

fn begin() !void {
    scratch.reset();
    context_arena.reset();
    compile_context = try ir.Context.initPooled(context_arena.allocator(), context_schemas, context_pool_bytes);
    errdefer compile_context.deinit(context_arena.allocator());
    try choir.dialects.registerAllDialects(&compile_context);
    try dialect.register(&compile_context);
    try lane_program.register(&compile_context);
}

fn end(module_bytes: usize) void {
    context_peak = @max(context_peak, compile_context.poolUsage().?.peak_bytes);
    if (last_exhaustion == null) last_exhaustion = contextExhaustion(module_bytes);
    compile_context.deinit(context_arena.allocator());
}

fn contextExhaustion(module_bytes: usize) ?Exhaustion {
    const refused = compile_context.exhaustion() orelse return null;
    return .{
        .region = .context,
        .segment = @tagName(refused.segment),
        .limit = compile_context.poolUsage().?.reserved_bytes,
        .in_use = refused.frontier_bytes,
        .request = refused.requested_bytes,
        .module_bytes = module_bytes,
    };
}

fn imageExhaustion(found: engine.ImageRefusal, module_bytes: usize) Exhaustion {
    return .{
        .region = switch (found.limit) {
            .mapped_bytes, .external_name_bytes => .image_bytes,
            else => .image_entries,
        },
        .segment = @tagName(found.limit),
        .limit = @intCast(found.bound),
        .in_use = @intCast(found.in_use),
        .request = @intCast(found.requested),
        .module_bytes = module_bytes,
    };
}

fn refusalOf(err: anyerror, arena: ?*const Arena, module_bytes: usize) anyerror {
    if (err != error.OutOfMemory) return err;
    const refusal: ?Exhaustion = if (arena) |owner| owner.refused else null;
    if (refusal orelse scratch.refused) |found| {
        var named = found;
        named.module_bytes = module_bytes;
        last_exhaustion = named;
        if (found.region == .engine) return Error.ProgramMemoryExhausted;
        return Error.WorkingMemoryExhausted;
    }
    if (last_exhaustion) |found| {
        if (found.region == .context) return Error.ContextMemoryExhausted;
    }
    return Error.WorkingMemoryExhausted;
}

pub const Backend = lane_program.Backend;

pub const Record = struct {
    exhaustion: ?Exhaustion = null,
    change: ?Change = null,
    uncarried: ?Uncarried = null,
    refusal: ?Refusal = null,
};

pub const RandomProfile = lane_program.RandomProfile;
pub const DrawObservation = struct {
    profile: RandomProfile,
    input: lane_program.DrawInput,
    before: [4]u64,
    after: [4]u64,
};

pub const CallExcess = struct {
    bound: enum { closure_frames, closure_heap, data_workspace } = .closure_frames,
    limit: u64,
    in_use: u64,
    request: u64,
};

pub const CallRecord = struct {
    handle: Handle = 0,
    entered: bool = false,
    observation: ?lane_program.Observation = null,
    draw: ?DrawObservation = null,
    accy: ?lane_program.Failure = null,
    excess: ?CallExcess = null,
};

fn lastRecord() Record {
    return .{ .exhaustion = last_exhaustion, .change = last_change, .uncarried = last_uncarried, .refusal = last_refusal };
}

pub fn compile(module: []const u8, expected: Expected, budget: u64, observer: ?Observer) !Handle {
    var record: Record = .{};
    return compileRecording(module, expected, budget, observer, &record);
}

pub fn compileRecording(module: []const u8, expected: Expected, budget: u64, observer: ?Observer, record: *Record) !Handle {
    return compileForBackendRecording(module, expected, budget, observer, .cpu, record);
}

pub fn compileForBackend(module: []const u8, expected: Expected, budget: u64, observer: ?Observer, backend: Backend) !Handle {
    var record: Record = .{};
    return compileForBackendRecording(module, expected, budget, observer, backend, &record);
}

pub fn compileForBackendRecording(module: []const u8, expected: Expected, budget: u64, observer: ?Observer, backend: Backend, record: *Record) !Handle {
    return compileRouteRecording(module, expected, budget, observer, backend, .automatic, record);
}

pub fn compileFragmentRecording(module: []const u8, expected: Expected, budget: u64, observer: ?Observer, backend: Backend, record: *Record) !Handle {
    return compileRouteRecording(module, expected, budget, observer, backend, .deterministic_fragment, record);
}

pub fn compileLanesRecording(module: []const u8, expected: Expected, budget: u64, observer: ?Observer, backend: Backend, record: *Record) !Handle {
    return compileRouteRecording(module, expected, budget, observer, backend, .lanes, record);
}

pub fn compileXoshiro(module: []const u8, expected: Expected, budget: u64, observer: ?Observer) !Handle {
    var record: Record = .{};
    return compileRouteRecording(module, expected, budget, observer, .cpu, .xoshiro, &record);
}

pub fn compileAddressedWordsRecording(module: []const u8, expected: Expected, budget: u64, observer: ?Observer, record: *Record) !Handle {
    return compileRouteRecording(module, expected, budget, observer, .cpu, .addressed_words, record);
}

const CompileRoute = enum { automatic, deterministic_fragment, lanes, xoshiro, addressed_words };

fn compileRouteRecording(module: []const u8, expected: Expected, budget: u64, observer: ?Observer, backend: Backend, route: CompileRoute, record: *Record) !Handle {
    record.* = .{};
    if (module.len > limits.module_bytes) return Error.ModuleTooLarge;
    lock();
    defer unlock();
    defer record.* = lastRecord();
    last_exhaustion = null;
    last_change = null;
    last_uncarried = null;
    last_refusal = null;
    signature.refused = null;
    signature.uncarried = null;
    const longest = @max(expected.argument.len, expected.answer.len);
    if (longest > limits.type_bytes) {
        last_refusal = .{ .err = error.TypeKeyTooLong, .stage = .decode };
        return refuseCount(signature.refuse(error.TypeKeyTooLong, 0, longest), module.len);
    }
    if (!engine.supports_execution and !gpu.native_backend_modules) {
        last_refusal = .{ .err = error.ExecutionUnsupportedOnThisArchitecture, .stage = .codegen };
        return error.ExecutionUnsupportedOnThisArchitecture;
    }
    const free_slots = ~@atomicLoad(Occupancy, &occupied, .monotonic);
    if (free_slots == 0) {
        last_refusal = .{ .err = Error.ProgramTableFull, .stage = .context };
        return Error.ProgramTableFull;
    }
    const index: usize = @ctz(free_slots);
    std.debug.assert(index < limits.programs);
    const slot = &slots[index];
    slot.arena.reset();
    var stage: Stage = .context;
    compileInto(slot, module, expected, budget, observer, &stage, backend, route) catch |err| {
        if (err != error.ResultTypeNotCarried) last_uncarried = null;
        const named = refusalOf(err, &slot.arena, module.len);
        if (last_change == null) {
            if (last_refusal) |*kept| kept.err = named else last_refusal = .{ .err = named, .stage = stage };
        }
        return named;
    };
    @atomicStore(Occupancy, &occupied, occupied | bit(index), .release);
    return handleOf(index, slot.generation);
}

fn fragmentEffects(module: *ir.Operation) !void {
    var walk = signature.Walk.init(try signature.programBlock(try signature.programOf(module)));
    while (try walk.next()) |step| switch (step) {
        .visit => |op| {
            if (std.mem.eql(u8, op.name.name, "church.uniform") or std.mem.eql(u8, op.name.name, "church.categorical"))
                return error.FragmentEffectsUnsupported;
        },
        .leave => {},
    };
}

fn collectStateSlots(
    allocator: std.mem.Allocator,
    key: []const u8,
    layouts: *[lane_program.max_state_slots]signature.Layout,
    offsets: *[lane_program.max_state_slots]usize,
    words: *[lane_program.max_state_slots]u64,
    count: *usize,
    cursor: *usize,
    limit: usize,
) !void {
    const layout = try signature.boundary(allocator, key);
    if (layout.lanes == 0) return;
    std.debug.assert(count.* < limit);
    if (count.* + 1 < limit) {
        if (signature.split(key, .product)) |parts| {
            const left_layout = try signature.boundary(allocator, parts[0]);
            const right_layout = try signature.boundary(allocator, parts[1]);
            if (left_layout.lanes > 0 and right_layout.lanes > 0) {
                try collectStateSlots(allocator, parts[0], layouts, offsets, words, count, cursor, limit - 1);
                try collectStateSlots(allocator, parts[1], layouts, offsets, words, count, cursor, limit);
                return;
            }
        } else |_| {}
    }
    const idx = count.*;
    layouts[idx] = layout;
    offsets[idx] = cursor.*;
    words[idx] = layout.lanes;
    cursor.* += @intCast(layout.lanes);
    count.* = idx + 1;
}

fn compileInto(
    slot: *Slot,
    module: []const u8,
    expected: Expected,
    budget: u64,
    observer: ?Observer,
    stage: *Stage,
    backend: Backend,
    route: CompileRoute,
) !void {
    stage.* = .context;
    try begin();
    defer end(module.len);
    reached(observer, .context);
    stage.* = .decode;

    var decoded = try choir.bytecode.decodeModule(scratch.allocator(), &compile_context, module);
    defer decoded.deinit();
    errdefer keepUncarried();
    reached(observer, .decode);

    const shape = signature.of(scratch.allocator(), decoded.module) catch |err| return refuseCount(err, module.len);
    if (!shape.matches(expected.argument, expected.answer)) return Error.SignatureMismatch;
    const has_held = expected.held or expected.stateful;
    slot.held = null;
    slot.arguments = shape.arguments;
    var argument_key = shape.argument_key;
    var step_answer_lanes = shape.value.lanes;
    var answer_lanes = shape.answer_lanes;
    var residency: lane_program.ResidencySpec = .{};
    var residency_slot_words: [lane_program.max_state_slots]u64 = @splat(0);
    if (has_held) {
        const parts = signature.split(shape.argument_key, .product) catch return Error.SignatureMismatch;
        const held_layout = try signature.boundary(scratch.allocator(), parts[0]);
        var held_info: Held = .{
            .layout = held_layout,
            .staged = try conversion.stagedLanes(scratch.allocator(), parts[0], as_it_is.weights),
            .stateful = expected.stateful,
            .full_answer_lanes = shape.answer_lanes,
        };
        if (expected.stateful) {
            const val_parts = signature.split(shape.value_key, .product) catch return Error.SignatureMismatch;
            if (!std.mem.eql(u8, parts[0], val_parts[0])) return Error.SignatureMismatch;
            const step_layout = try signature.boundary(scratch.allocator(), val_parts[1]);
            step_answer_lanes = step_layout.lanes;
            answer_lanes = step_layout.lanes + @intFromBool(shape.looped);
            var cursor: usize = 0;
            try collectStateSlots(
                scratch.allocator(),
                parts[0],
                &held_info.slot_layouts,
                &held_info.slot_offsets,
                &held_info.slot_words,
                &held_info.slot_count,
                &cursor,
                lane_program.max_state_slots,
            );
            residency_slot_words = held_info.slot_words;
            residency = .{
                .slot_words = residency_slot_words[0..held_info.slot_count],
                .stateful = true,
                .step_answer_words = step_answer_lanes,
            };
        } else {
            if (held_layout.lanes > 0) {
                held_info.slot_count = 1;
                held_info.slot_layouts[0] = held_layout;
                held_info.slot_offsets[0] = 0;
                held_info.slot_words[0] = held_layout.lanes;
                residency_slot_words[0] = held_layout.lanes;
                residency = .{
                    .slot_words = residency_slot_words[0..1],
                    .stateful = false,
                    .step_answer_words = shape.value.lanes,
                };
            }
        }
        slot.held = held_info;
        slot.arguments = try signature.boundary(scratch.allocator(), parts[1]);
        argument_key = parts[1];
    }
    var admitted = shape;
    admitted.arguments = slot.arguments;
    try admitValues(admitted, budget, module.len);
    slot.answers = answer_lanes;
    slot.workspace_budget = budget;
    slot.shadow = null;
    slot.answer_key = &.{};
    slot.argument_key = &.{};
    slot.data_workspace_at = 0;
    slot.data_workspace_bytes = 0;
    slot.answer_looped = shape.looped;
    slot.lane_run = null;
    slot.lane_data = null;
    slot.hybrid_run = null;
    slot.hybrid_exhausted = null;
    slot.scalar_identity = null;
    slot.addressed_draws = false;
    slot.draw_sites = 0;
    slot.state_busy.store(0, .monotonic);
    std.crypto.hash.sha2.Sha256.hash(module, &slot.source_sha256, .{});
    stage.* = .convert;
    const tensor = try lane_program.holdsTensor(decoded.module);
    var obstacle = try lane_program.laneObstacle(decoded.module);
    const effective_precision: conversion.Precision = expected.precision orelse if (backend == .metal) .f32 else .f64;
    if (backend == .metal and effective_precision == .f64) {
        last_refusal = .{ .err = error.UnsupportedOperation, .stage = .convert, .accy = .{ .stage = .conversion, .err = error.UnsupportedOperation } };
        return error.UnsupportedOperation;
    }
    const wanted = switch (route) {
        .automatic => (tensor and backend != .cpu) or expected.precision == .f32,
        .deterministic_fragment, .lanes => true,
        .xoshiro, .addressed_words => false,
    };
    if (wanted and obstacle != null and obstacle.?.err == error.TensorBesideShapeChain and
        try conversion.removeEmptyShapeChains(scratch.allocator(), decoded.module))
    {
        obstacle = try lane_program.laneObstacle(decoded.module);
    }
    const compatible = wanted and obstacle == null;
    if (route == .deterministic_fragment) {
        const refusal: ?anyerror = if (!compatible)
            error.FragmentHeapUnsupported
        else if (signature.holdsLeaf(expected.argument, .atom) or signature.holdsLeaf(expected.answer, .atom))
            error.FragmentPortUnsupported
        else capture: {
            fragmentEffects(decoded.module) catch |err| break :capture err;
            break :capture null;
        };
        if (refusal) |err| {
            last_refusal = .{ .err = err, .stage = .convert, .accy = .{ .stage = .conversion, .err = err } };
            return err;
        }
    }
    const hybrid_candidate = wanted and !compatible and tensor and route != .deterministic_fragment;
    if ((compatible or hybrid_candidate or expected.stateful) and check_mode != .off) {
        const err = error.AccyChecksUnsupported;
        last_refusal = .{ .err = err, .stage = .convert, .accy = .{ .stage = .conversion, .err = err } };
        return err;
    }
    if (hybrid_candidate) {
        var workspace = conversion.Workspace{ .budget = budget };
        var buffer_budget: lane_program.Budget = .{ .limit = budget };
        var failure: lane_program.Failure = .{};
        const opts: conversion.Options = .{
            .precision = effective_precision,
            .held = has_held,
        };
        const has_staging = if (slot.held) |held| held.staged != null else false;
        const attempt_run = hybrid_program.Run.compileForBackend(
            hostAllocator(),
            &compile_context,
            decoded.module,
            &workspace,
            opts,
            &buffer_budget,
            backend,
            &failure,
            has_staging,
        );
        if (attempt_run) |run| {
            errdefer run.destroy() catch {};
            stage.* = .resolve;
            slot.status = workspace.status;
            slot.data_exhausted = workspace.data_exhausted;
            slot.data_arena = workspace.data_arena;
            slot.data_input = workspace.data_input;
            slot.hybrid_exhausted = workspace.hybrid_exhausted;
            slot.draw_sites = workspace.draw_sites;
            slot.addressed_draws = true;
            slot.closure_exhausted = workspace.closure_exhausted;
            slot.closure_frame_bytes = workspace.closure_frame_bytes;
            slot.closure_heap_bytes = workspace.closure_heap_bytes;
            slot.closure_heap_exhausted = workspace.closure_heap_exhausted;
            slot.own_workspace_bytes = workspace.need;
            slot.workspace_bytes = workspace.need;
            if (slot.held) |*held| {
                if (run.stage_fn) |st| held.stage = st;
            }
            try keepKeys(slot, shape, argument_key);
            try reserveDataWorkspace(slot, budget, module.len);
            slot.hybrid_run = run;
            reached(observer, .convert);
            reached(observer, .cleanup);
            reached(observer, .codegen);
            reached(observer, .resolve);
            return;
        } else |err| {
            const no_policy_obstacle = err == error.DataPolicyMissing and obstacle != null and obstacle.?.err == error.TensorBesideDeclaredData;
            if (err != hybrid_program.Error.NoHybridPartition and !no_policy_obstacle) {
                const failed_stage: Stage = switch (failure.stage) {
                    .conversion, .lift => .convert,
                    .backend, .preparation, .compile => .codegen,
                    .load, .workspace, .invoke => .resolve,
                };
                if (err == error.TensorStorageExceeded) {
                    const req = if (workspace.refused) |r| r.request else buffer_budget.required;
                    last_exhaustion = .{
                        .region = .workspace,
                        .limit = budget,
                        .in_use = 0,
                        .request = @intCast(req),
                        .module_bytes = module.len,
                    };
                } else if (countExhaustion(err, module.len)) |found| last_exhaustion = found;
                last_refusal = .{ .err = err, .stage = failed_stage, .accy = failure, .exhaustion = last_exhaustion };
                if (failure.partitionOp()) |op_name| {
                    last_refusal.?.cause = .{ .err = err, .operation = .of(op_name) };
                } else if (failure.partition_code) |code| {
                    last_refusal.?.cause = .{ .err = err, .operation = .of(code) };
                }
                return err;
            }
        }
    }
    if ((backend != .cpu or route == .lanes) and !compatible) {
        const err = if (!tensor) error.CudaRequiresTensorProgram else if (obstacle) |found| found.err else error.TensorBesideMemory;
        last_refusal = .{ .err = err, .stage = .convert, .accy = .{ .stage = .conversion, .err = err } };
        if (tensor) if (obstacle) |found| if (found.operation) |op| {
            last_refusal.?.cause = .{ .err = err, .operation = .of(op.name.name) };
        };
        return err;
    }
    if (compatible) {
        slot.status = null;
        slot.data_exhausted = null;
        slot.data_arena = null;
        slot.data_input = null;
        slot.closure_exhausted = null;
        slot.closure_frame_bytes = 0;
        slot.closure_heap_bytes = 0;
        slot.closure_heap_exhausted = null;
        slot.own_workspace_bytes = 0;
        slot.workspace_bytes = 0;
        slot.lane_data = try data.Policy.parse(try signature.programOf(decoded.module));
        var buffer_budget: lane_program.Budget = .{ .limit = budget };
        var failure: lane_program.Failure = .{};
        const run = lane_program.Run.compileForBackendWithResidency(
            hostAllocator(),
            &compile_context,
            decoded.module,
            .{ .precision = effective_precision },
            residency,
            &buffer_budget,
            backend,
            &failure,
        ) catch |err| {
            const failed_stage: Stage = switch (failure.stage) {
                .conversion, .lift => .convert,
                .backend, .preparation, .compile => .codegen,
                .load, .workspace, .invoke => .resolve,
            };
            if (err == error.TensorStorageExceeded) {
                last_exhaustion = .{
                    .region = .workspace,
                    .limit = budget,
                    .in_use = 0,
                    .request = @intCast(buffer_budget.required),
                    .module_bytes = module.len,
                };
            } else if (countExhaustion(err, module.len)) |found| last_exhaustion = found;
            last_refusal = .{ .err = err, .stage = failed_stage, .accy = failure, .exhaustion = last_exhaustion };
            return err;
        };
        errdefer run.destroy() catch {};
        stage.* = .resolve;
        try keepKeys(slot, shape, argument_key);
        if (run.image_words != 0) {
            slot.data_arena = .{ .word = 0, .lanes = run.image_words, .weights = (conversion.Options{}).weights, .input_words = run.image_words - 1 };
            slot.data_input = 0;
            slot.workspace_bytes = try signature.bytesOf(run.image_words);
            slot.own_workspace_bytes = slot.workspace_bytes;
            try reserveDataWorkspace(slot, budget, module.len);
        }
        slot.lane_run = run;
        reached(observer, .convert);
        reached(observer, .cleanup);
        reached(observer, .codegen);
        reached(observer, .resolve);
        return;
    }
    slot.addressed_draws = switch (route) {
        .automatic => tensor and !has_held and obstacle == null,
        .addressed_words => !has_held,
        .xoshiro => false,
        else => unreachable,
    };
    if (check_mode != .off) {
        const mode = check_mode;
        const source = decoded.module;
        stage.* = .convert;
        try compileChecked(slot, source, shape, budget, module.len, observer, mode);
        stage.* = .resolve;
        errdefer Build.program(slot).destroy();
        errdefer if (slot.shadow) |twin| twin.destroy();
        try keepKeys(slot, shape, argument_key);
        try reserveDataWorkspace(slot, budget, module.len);
        reached(observer, .resolve);
        return;
    }

    var workspace = conversion.Workspace{ .budget = budget };
    var cause: ?engine.Cause = null;
    buildWay(
        .program,
        Build.program(slot),
        decoded.module,
        &workspace,
        .{},
        stage,
        &cause,
        observer,
    ) catch |err| {
        const recorded = countExhaustion(err, module.len) orelse
            workspaceExhaustion(&workspace, module.len) orelse
            imageCauseExhaustion(cause, module.len);
        if (recorded) |record| last_exhaustion = record;
        last_refusal = .{ .err = err, .stage = stage.*, .exhaustion = recorded, .cause = cause };
        return err;
    };
    errdefer Build.program(slot).destroy();
    try keepKeys(slot, shape, argument_key);
    slot.status = workspace.status;
    slot.data_exhausted = workspace.data_exhausted;
    slot.data_arena = workspace.data_arena;
    slot.data_input = workspace.data_input;
    slot.draw_sites = workspace.draw_sites;
    slot.closure_exhausted = workspace.closure_exhausted;
    slot.closure_frame_bytes = workspace.closure_frame_bytes;
    slot.closure_heap_bytes = workspace.closure_heap_bytes;
    slot.closure_heap_exhausted = workspace.closure_heap_exhausted;
    slot.own_workspace_bytes = workspace.need;
    slot.workspace_bytes = workspace.need;
    try reserveDataWorkspace(slot, budget, module.len);
    std.debug.assert(workspace.need <= budget);
    std.debug.assert(workspace.need % @sizeOf(u64) == 0);
    reached(observer, .resolve);
}

fn reserveDataWorkspace(slot: *Slot, budget: u64, module_bytes: usize) !void {
    const bytes = if (slot.argument_key.len == 0) 0 else try signature.bytesOf(try data.image.workspaceWords(slot.argument_key));
    const used = slot.workspace_bytes;
    if (used > budget or bytes > budget - used) {
        last_exhaustion = .{ .region = if (bytes == 0) .workspace else .data_workspace, .limit = budget, .in_use = 0, .request = used + bytes, .module_bytes = module_bytes };
        return if (bytes == 0) error.TensorStorageExceeded else error.DataWorkspaceTooSmall;
    }
    slot.data_workspace_at = used;
    slot.data_workspace_bytes = bytes;
    slot.workspace_bytes = used + bytes;
}

const ImageAdmission = struct {
    key: []const u8,
    rounded: ?data.image.Error,
    normal: ?data.image.Error,
};

fn imageAdmission(key: []const u8, mode: signature.Mode, narrowing: data.image.Narrowing) error{OutOfMemory}!?data.image.Error {
    const previous_count = signature.refused;
    const previous_key = signature.uncarried;
    defer signature.refused = previous_count;
    defer signature.uncarried = previous_key;
    data.image.admit(scratch.allocator(), key, mode, narrowing) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return @as(?data.image.Error, err),
    };
    return null;
}

fn keepKeys(slot: *Slot, shape: signature.Signature, argument_key: []const u8) !void {
    const allocator = slot.arena.allocator();
    slot.answer_key = if (shape.value.holdsData()) try allocator.dupe(u8, shape.value_key) else &.{};
    slot.argument_key = if (slot.arguments.holdsData()) try allocator.dupe(u8, argument_key) else &.{};
    slot.arguments = try slot.arguments.clone(allocator);
    if (slot.held) |*held| {
        held.layout = try held.layout.clone(allocator);
        for (0..held.slot_count) |idx| {
            held.slot_layouts[idx] = try held.slot_layouts[idx].clone(allocator);
        }
    }
    slot.image_admissions = &.{};
    slot.row_admission = error.DataRowRefused;
    if (slot.answer_key.len == 0) return;
    const mode = if (slot.data_arena) |place| place.weights else signature.Mode.linear;
    var admissions: std.ArrayList(ImageAdmission) = .empty;
    var terms: signature.KeyTerms = .{ .key = slot.answer_key };
    while (try terms.next()) |key| {
        if (for (admissions.items) |old| {
            if (std.mem.eql(u8, old.key, key)) break true;
        } else false) continue;
        try admissions.append(scratch.allocator(), .{
            .key = key,
            .rounded = imageAdmission(key, mode, .rounded) catch |err| return err,
            .normal = imageAdmission(key, mode, .normal) catch |err| return err,
        });
    }
    slot.image_admissions = try allocator.dupe(ImageAdmission, admissions.items);
    const row_key = data.rows.dataOf(slot.answer_key) catch return;
    slot.row_admission = data.rows.Row.of(scratch.allocator(), row_key) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => err,
    };
}

fn buildWay(
    way: Way,
    build: Build,
    module: *ir.Operation,
    workspace: *conversion.Workspace,
    options: conversion.Options,
    stage: *Stage,
    cause: *?engine.Cause,
    observer: ?Observer,
) !void {
    const working = scratch.fixed.end_index;
    defer scratch.fixed.end_index = working;
    recycled.reset();
    defer recycled.reset();
    stage.* = .convert;
    try injected(way, .convert, cause);
    var chosen = options;
    chosen.held = build.held;
    const core = if (build.addressed_draws)
        try conversion.convertAddressed(&compile_context, module, workspace, chosen)
    else
        try conversion.convertWith(&compile_context, module, workspace, chosen);
    defer core.erase();
    reached(observer, .convert);

    stage.* = .codegen;
    build.arena.reset();
    if (build.cleans) try engine.clean(scratch.allocator(), core);
    reached(observer, .cleanup);
    build.machine.* = try engine.Engine.initSharing(
        build.arena.allocator(),
        recycled.allocator(),
    );
    errdefer build.machine.deinit();
    try bindWordSymbols(build.machine);
    try injected(way, .codegen, cause);
    build.handle.* = build.machine.compile(core) catch |err| {
        cause.* = build.machine.refused;
        return err;
    };
    build.machine.releaseWorking();
    errdefer build.machine.release(build.handle.*) catch {};
    reached(observer, .codegen);

    stage.* = .resolve;
    try injected(way, .resolve, cause);
    build.native.* = if (build.held)
        @ptrCast(try build.machine.resolveAs(build.handle.*, conversion.entry_symbol, engine.Holding))
    else
        try build.machine.resolve(build.handle.*, conversion.entry_symbol);
    if (build.staging) |staging| {
        staging.* = try build.machine.resolveAs(build.handle.*, conversion.hold_symbol, engine.Staging);
    }
    var applied = options;
    applied.hoist = options.hoist or build.hoisted;
    if (build.scalar_identity) |identity| identity.* = execution_identity.Scalar.capture(applied, compile_context.arithmetic_policy);
}

fn attempt(
    way: Way,
    build: Build,
    module: *ir.Operation,
    workspace: *conversion.Workspace,
    options: conversion.Options,
    observer: ?Observer,
    module_bytes: usize,
) ?Refusal {
    var stage: Stage = .convert;
    var cause: ?engine.Cause = null;
    signature.refused = null;
    buildWay(way, build, module, workspace, options, &stage, &cause, observer) catch |err|
        return refusalIn(err, stage, build.arena, workspace, module_bytes, cause);
    return null;
}

fn refusalIn(
    err: anyerror,
    stage: Stage,
    arena: *const Arena,
    workspace: *const conversion.Workspace,
    module_bytes: usize,
    cause: ?engine.Cause,
) Refusal {
    const found = countExhaustion(err, module_bytes) orelse
        workspaceExhaustion(workspace, module_bytes) orelse
        imageCauseExhaustion(cause, module_bytes);
    if (found != null or err != error.OutOfMemory) {
        return .{ .err = err, .stage = stage, .exhaustion = found, .cause = cause };
    }
    const named, const record = memoryRefusal(arena, module_bytes);
    return .{ .err = named, .stage = stage, .exhaustion = record, .cause = cause };
}

fn memoryRefusal(arena: *const Arena, module_bytes: usize) struct { anyerror, ?Exhaustion } {
    if (arena.refused orelse scratch.refused) |found| {
        var named = found;
        named.module_bytes = module_bytes;
        if (found.region == .engine) return .{ Error.ProgramMemoryExhausted, named };
        return .{ Error.WorkingMemoryExhausted, named };
    }
    if (contextExhaustion(module_bytes)) |found| return .{ Error.ContextMemoryExhausted, found };
    return .{ Error.WorkingMemoryExhausted, null };
}

fn workspaceExhaustion(workspace: *const conversion.Workspace, module_bytes: usize) ?Exhaustion {
    const refused = workspace.refused orelse return null;
    return .{
        .region = .workspace,
        .limit = workspace.budget,
        .in_use = refused.in_use,
        .request = refused.request,
        .module_bytes = module_bytes,
    };
}

fn compileChecked(
    slot: *Slot,
    module: *ir.Operation,
    shape: signature.Signature,
    budget: u64,
    module_bytes: usize,
    observer: ?Observer,
    mode: Check,
) !void {
    std.debug.assert(mode != .off);
    const twin = &slot.shadow_storage;
    twin.* = .{
        .machine = undefined,
        .handle = undefined,
        .native = undefined,
        .check = mode,
        .workspace_bytes = 0,
    };
    var workspace = conversion.Workspace{ .budget = budget };
    var twin_workspace = conversion.Workspace{ .budget = budget };
    const twin_build = Build.twin(slot, mode);
    const twin_refused = attempt(
        .twin,
        twin_build,
        module,
        &twin_workspace,
        as_it_is,
        null,
        module_bytes,
    );
    errdefer if (twin_refused == null) twin_build.destroy();
    if (twin_refused) |other| {
        if (other.err == error.ExecutionUnsupportedOnThisArchitecture or
            other.err == error.HardenedHost)
        {
            last_refusal = other;
            return other.err;
        }
    }
    const refused = attemptProgram(slot, module, &workspace, observer, module_bytes);
    errdefer if (refused == null) Build.program(slot).destroy();
    try judgeWays(mode, refused, twin_refused);
    slot.status = workspace.status;
    slot.data_exhausted = workspace.data_exhausted;
    slot.data_arena = workspace.data_arena;
    slot.data_input = workspace.data_input;
    slot.draw_sites = workspace.draw_sites;
    slot.closure_exhausted = workspace.closure_exhausted;
    slot.closure_frame_bytes = workspace.closure_frame_bytes;
    slot.closure_heap_bytes = workspace.closure_heap_bytes;
    slot.closure_heap_exhausted = workspace.closure_heap_exhausted;
    twin.status = twin_workspace.status;
    twin.data_exhausted = twin_workspace.data_exhausted;
    twin.data_arena = twin_workspace.data_arena;
    twin.data_input = twin_workspace.data_input;
    twin.closure_exhausted = twin_workspace.closure_exhausted;
    twin.closure_frame_bytes = twin_workspace.closure_frame_bytes;
    twin.closure_heap_bytes = twin_workspace.closure_heap_bytes;
    twin.closure_heap_exhausted = twin_workspace.closure_heap_exhausted;
    try keepTwin(slot, shape, budget, workspace.need, twin_workspace.need);
}

const as_it_is: conversion.Options = .{ .hoist = false };

fn attemptProgram(
    slot: *Slot,
    module: *ir.Operation,
    workspace: *conversion.Workspace,
    observer: ?Observer,
    module_bytes: usize,
) ?Refusal {
    const twin = &slot.shadow_storage;
    if (twin.check == .hoisting) {
        signature.refused = null;
        twin.moved = hoistInPlace(module) catch |err|
            return refusalIn(err, .convert, &slot.arena, workspace, module_bytes, null);
    }
    var build = Build.program(slot);
    build.hoisted = true;
    return attempt(.program, build, module, workspace, as_it_is, observer, module_bytes);
}

fn judgeWays(mode: Check, refused: ?Refusal, twin_refused: ?Refusal) !void {
    if (refused == null and twin_refused == null) return;
    if (refused) |own| if (twin_refused) |other| if (own.matches(other)) {
        last_exhaustion = own.exhaustion;
        last_refusal = own;
        return own.err;
    };
    last_change = .{ .program = refused, .twin = twin_refused };
    return changed(mode);
}

fn keepTwin(
    slot: *Slot,
    shape: signature.Signature,
    budget: u64,
    own_need: u64,
    twin_need: u64,
) !void {
    std.debug.assert(own_need <= budget);
    std.debug.assert(own_need % @sizeOf(u64) == 0);
    const twin = &slot.shadow_storage;
    twin.workspace_bytes = twin_need;
    const answer_bytes = try signature.bytesOf(shape.answer_lanes);
    const argument_bytes = try signature.bytesOf(shape.arguments.lanes);
    const words_bytes = try signature.total(answer_bytes, argument_bytes);
    const twin_bytes = try signature.total(twin_need, words_bytes);
    slot.own_workspace_bytes = own_need;
    slot.workspace_bytes = try signature.total(own_need, twin_bytes);
    slot.shadow = twin;
}

pub fn hoistInPlace(module: *ir.Operation) !usize {
    return hoist.run(module.allocator, try signature.programBlock(try signature.programOf(module)));
}

fn admitValues(shape: signature.Signature, budget: u64, module_bytes: usize) !void {
    const value_bytes = @max(
        try signature.bytesOf(shape.arguments.lanes),
        try signature.bytesOf(shape.answer_lanes),
    );
    if (value_bytes <= budget) return;
    last_exhaustion = .{
        .region = .workspace,
        .limit = @intCast(budget),
        .in_use = 0,
        .request = @intCast(value_bytes),
        .module_bytes = module_bytes,
    };
    return error.ValueLanesExceeded;
}

fn boundOf(err: anyerror) ?struct { Region, usize } {
    inline for (count_bounds) |bound| {
        if (err == bound.err) return .{ bound.region, bound.limit };
    }
    return null;
}

fn refuseCount(err: anyerror, module_bytes: usize) anyerror {
    if (countExhaustion(err, module_bytes)) |found| last_exhaustion = found;
    return err;
}

fn countExhaustion(err: anyerror, module_bytes: usize) ?Exhaustion {
    const region, const limit = boundOf(err) orelse return null;
    const count = signature.refused orelse
        @panic("a count bound refused a module without recording its count");
    return .{
        .region = region,
        .limit = limit,
        .in_use = @intCast(count.in_use),
        .request = @intCast(count.request),
        .module_bytes = module_bytes,
    };
}

fn imageCauseExhaustion(cause: ?engine.Cause, module_bytes: usize) ?Exhaustion {
    const found = cause orelse return null;
    const image_refusal = found.image orelse return null;
    return imageExhaustion(image_refusal, module_bytes);
}

pub const Needs = struct {
    answer_lanes: u64,
    workspace_bytes: u64,
    data_words: ?u64 = null,
    data_input_words: ?u64 = null,
};

pub fn needs(handle: Handle) Error!Needs {
    const slot = try live(handle);
    return .{
        .answer_lanes = slot.answers,
        .workspace_bytes = slot.workspace_bytes,
        .data_words = if (slot.lane_run != null) if (slot.lane_data) |policy| policy.words else null else if (slot.data_arena) |place| place.lanes - 1 else null,
        .data_input_words = if (slot.lane_run != null) if (slot.lane_data) |policy| policy.input_words else null else if (slot.data_arena) |place| place.input_words else null,
    };
}

pub fn streamInput(handle: Handle) Error!u64 {
    const slot = try live(handle);
    if (slot.arguments.holdsData()) return Error.ArgumentTypeMismatch;
    if (slot.held) |held| if (held.stateful) return Error.ArgumentTypeMismatch;
    return slot.arguments.lanes;
}

pub fn dataNeeds(handle: Handle, segment_words: u64) DataCallError!Needs {
    const slot = try live(handle);
    const required = try dataWorkspaceBytes(slot, segment_words);
    if (required > slot.workspace_budget) return signature.refuse(error.DataWorkspaceTooSmall, slot.workspace_budget, required - slot.workspace_budget);
    var found = try needs(handle);
    found.workspace_bytes = required;
    return found;
}

fn dataWorkspaceBytes(slot: *const Slot, segment_words: u64) DataCallError!u64 {
    if (slot.argument_key.len == 0) return Error.ArgumentTypeMismatch;
    return signature.total(slot.workspace_bytes, try signature.bytesOf(try data.ingress.Scratch.words(segment_words, slot.arguments.lanes)));
}

pub fn artifactInfo(handle: Handle) Error!?@import("artifact_data.zig").Info {
    lock();
    defer unlock();
    const slot = try live(handle);
    if (slot.lane_run) |run| return run.artifact;
    if (slot.hybrid_run) |run| return run.artifact;
    return null;
}

pub fn executionIdentity(handle: Handle) Error!execution_identity.Observation {
    lock();
    defer unlock();
    const slot = try live(handle);
    if (slot.lane_run) |run| {
        const artifact = run.artifact;
        return .{
            .route = .accy,
            .backend = @tagName(run.loaded.backendHandle().kind.?),
            .architecture = if (artifact.source == .cpu) engine.architecture else null,
            .draw_protocol = run.randomProfile(),
            .source_sha256 = execution_identity.Digest.of(slot.source_sha256),
            .observed_profile = execution_identity.Artifact.of(artifact),
        };
    }
    if (slot.hybrid_run) |run| {
        const artifact = run.artifact;
        return .{
            .route = .accy,
            .backend = @tagName(run.state.handle().kind.?),
            .architecture = engine.architecture,
            .draw_protocol = run.randomProfile(),
            .source_sha256 = execution_identity.Digest.of(slot.source_sha256),
            .observed_profile = execution_identity.Artifact.of(artifact),
        };
    }
    return .{
        .route = .scalar,
        .backend = "native",
        .architecture = engine.architecture,
        .draw_protocol = if (slot.addressed_draws) lane_program.profileOf(slot.draw_sites) else .source_reached_xoshiro,
        .source_sha256 = execution_identity.Digest.of(slot.source_sha256),
        .scalar = slot.scalar_identity,
    };
}

pub fn emittedFunction(handle: Handle, name: []const u8) !struct { code: []const u8 } {
    const slot = try live(handle);
    if (slot.lane_run != null or slot.hybrid_run != null) return Error.EmittedFunctionUnavailable;
    const inner = slot.handle.inner;
    return .{
        .code = try slot.machine.runtime.functionCode(inner, name),
    };
}

pub fn call(handle: Handle, arguments: []const u64, answer: []u64, workspace: []u64) Error!usize {
    return callOn(handle, arguments, answer, workspace, &generator.s);
}

pub fn callChain(
    handle: Handle,
    arguments: []const u64,
    answer: []u64,
    workspace: []u64,
    chain: *[4]u64,
) Error!usize {
    if (unseeded(chain)) return Error.GeneratorUnseeded;
    return callOn(handle, arguments, answer, workspace, chain);
}

fn callOn(
    handle: Handle,
    arguments: []const u64,
    answer: []u64,
    workspace: []u64,
    chain: *[4]u64,
) Error!usize {
    var record: CallRecord = .{};
    return callOnRecording(handle, arguments, answer, workspace, chain, &record);
}

fn callOnRecording(
    handle: Handle,
    arguments: []const u64,
    answer: []u64,
    workspace: []u64,
    chain: *[4]u64,
    record: *CallRecord,
) Error!usize {
    record.* = .{ .handle = handle };
    const slot = try live(handle);
    if (!slot.arguments.admits(arguments)) return Error.ArgumentTypeMismatch;
    if (slot.lane_run != null and slot.data_arena != null) return Error.ArgumentTypeMismatch;
    if (answer.len < slot.answers) return Error.LaneCapacityTooSmall;
    if (workspace.len < slot.workspace_bytes / @sizeOf(u64)) return Error.WorkspaceTooSmall;
    if (slot.data_input) |index| workspace[index] = 0;
    if (slot.shadow) |twin| {
        if (twin.data_input) |index| workspace[@as(usize, @intCast(slot.own_workspace_bytes / @sizeOf(u64))) + index] = 0;
    }
    return callPlacedRecording(slot, arguments, answer, workspace, chain, record);
}

fn heldWords(slot: *const Slot) Error!?[]const u64 {
    const held = slot.held orelse return null;
    return held.words orelse Error.HeldMismatch;
}

fn enter(
    native: engine.Native,
    held: ?[]const u64,
    arguments: [*]const u64,
    answer: [*]u64,
    workspace: [*]u64,
    chain: *[4]u64,
) void {
    const words = held orelse return native(arguments, answer, workspace, chain);
    const holding: engine.Holding = @ptrCast(native);
    holding(arguments, answer, workspace, chain, words.ptr);
}

fn commitHostStatefulOutput(slot: *Slot, full_buf: []const u64, answer: []u64) Error!void {
    const held = if (slot.held) |*found| found else return;
    const state_lanes: usize = @intCast(held.layout.lanes);
    const out_lanes: usize = @intCast(slot.answers);
    if (slot.answer_looped) {
        answer[0] = full_buf[0];
        if (out_lanes > 1) {
            @memcpy(answer[1..out_lanes], full_buf[1 + state_lanes ..][0 .. out_lanes - 1]);
        }
        if (full_buf[0] != 1) return;
        const next_state = full_buf[1..][0..state_lanes];
        try applyHostStateUpdate(slot, held, next_state);
    } else {
        @memcpy(answer[0..out_lanes], full_buf[state_lanes..][0..out_lanes]);
        const next_state = full_buf[0..state_lanes];
        try applyHostStateUpdate(slot, held, next_state);
    }
}

fn applyHostStateUpdate(slot: *Slot, held: *Held, next_state: []const u64) Error!void {
    if (held.boundary_words) |boundary| {
        @memcpy(boundary, next_state);
    }
    if (held.staged != null) {
        const owned = held.words orelse return Error.HeldMismatch;
        if (slot.hybrid_run) |run| {
            run.stage(next_state.ptr, owned.ptr) catch return Error.CallFailed;
        } else {
            held.stage(next_state.ptr, owned.ptr);
        }
    } else if (held.words) |owned| {
        @memcpy(owned, next_state);
    }
    if (slot.hybrid_run) |run| {
        run.invalidateHeldResidency() catch return Error.CallFailed;
    }
}

fn callPlacedRecording(
    slot: *Slot,
    arguments: []const u64,
    answer: []u64,
    workspace: []u64,
    chain: *[4]u64,
    record: *CallRecord,
) Error!usize {
    if (slot.lane_run) |run| {
        if (slot.held) |held| {
            if (!held.bound) return Error.HeldMismatch;
        }
        const given: []const u64 = if (slot.data_arena) |place| given: {
            if (workspace.len < place.word + place.lanes) return Error.WorkspaceTooSmall;
            break :given workspace[@intCast(place.word)..][0..@intCast(place.lanes)];
        } else &.{};
        record.entered = true;
        var draw_input: lane_program.DrawInput = @splat(0);
        const before = chain.*;
        const profile = run.randomProfile();
        if (run.draw_sites != 0) {
            const key = wordOn(chain);
            draw_input = .{ @as(u32, @truncate(key)), key >> 32, 0 };
        }
        record.draw = .{ .profile = profile, .input = draw_input, .before = before, .after = chain.* };
        const observed = run.callGiven(arguments, given, draw_input, answer[0..@intCast(slot.answers)]) catch |err| {
            record.accy = .{ .stage = .invoke, .err = err };
            return Error.CallFailed;
        };
        record.observation = observed;
        if (observed.lane_exhaustion > 1 or observed.status > @backingInt(conversion.Reason.closure_frames)) {
            record.accy = .{ .stage = .invoke, .err = error.InvalidArtifact };
            return Error.CallFailed;
        }
        if (observed.lane_exhaustion != 0) {
            record.accy = .{ .stage = .invoke, .err = error.LaneIterationExhausted };
            return Error.CallFailed;
        }
        refuseBy(@fromBackingInt(observed.status)) catch |err| {
            record.accy = .{ .stage = .invoke, .err = err };
            return err;
        };
        return @intCast(slot.answers);
    }
    const is_stateful = if (slot.held) |held| held.stateful else false;
    if (is_stateful) {
        while (slot.state_busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
    }
    defer if (is_stateful) slot.state_busy.store(0, .release);
    const held = try heldWords(slot);
    const target_answer: [*]u64 = if (is_stateful) (slot.held.?.next_answer orelse return Error.HeldMismatch).ptr else answer.ptr;
    record.entered = true;
    defer record.excess = closureExcess(slot, workspace);
    if (slot.hybrid_run) |run| {
        var draw_input: [4]u64 = @splat(0);
        const before = chain.*;
        const profile = run.randomProfile();
        if (run.draw_sites != 0) {
            const key = wordOn(chain);
            draw_input = .{ @as(u32, @truncate(key)), key >> 32, 0, 0 };
        }
        record.draw = .{ .profile = profile, .input = draw_input[0..3].*, .before = before, .after = chain.* };
        if (slot.status) |index| workspace[index] = 0;
        if (slot.hybrid_exhausted) |index| workspace[index] = 0;
        const launches = run.call(held, arguments.ptr, target_answer, workspace.ptr, &draw_input) catch |err| {
            record.accy = .{ .stage = .invoke, .err = err };
            return Error.CallFailed;
        };
        const exh: u8 = if (slot.hybrid_exhausted) |index| (if (workspace[index] != 0) 1 else 0) else 0;
        const latched = reason(workspace, slot.status);
        record.observation = .{
            .completed = true,
            .status = @backingInt(latched),
            .lane_exhaustion = exh,
            .launches = launches,
        };
        if (exh != 0) {
            record.accy = .{ .stage = .invoke, .err = error.LaneIterationExhausted };
            return Error.CallFailed;
        }
        refuseBy(latched) catch |err| {
            record.accy = .{ .stage = .invoke, .err = err };
            return err;
        };
        if (is_stateful) try commitHostStatefulOutput(slot, slot.held.?.next_answer.?, answer);
        return @intCast(slot.answers);
    }
    if (slot.addressed_draws) {
        var draw_input: [4]u64 = @splat(0);
        const before = chain.*;
        const profile = lane_program.profileOf(slot.draw_sites);
        if (slot.draw_sites != 0) {
            const key = wordOn(chain);
            draw_input = .{ @as(u32, @truncate(key)), key >> 32, 0, 0 };
        }
        record.draw = .{ .profile = profile, .input = draw_input[0..3].*, .before = before, .after = chain.* };
        if (slot.shadow) |twin| return callChecked(slot, twin, held, arguments, answer, workspace, &draw_input);
        if (slot.status) |index| workspace[index] = 0;
        enter(slot.native, held, arguments.ptr, target_answer, workspace.ptr, &draw_input);
        try refuseBy(reason(workspace, slot.status));
        if (is_stateful) try commitHostStatefulOutput(slot, slot.held.?.next_answer.?, answer);
        return @intCast(slot.answers);
    }
    if (slot.shadow) |twin| return callChecked(slot, twin, held, arguments, answer, workspace, chain);
    if (slot.status) |index| workspace[index] = 0;
    enter(slot.native, held, arguments.ptr, target_answer, workspace.ptr, chain);
    try refuseBy(reason(workspace, slot.status));
    if (is_stateful) try commitHostStatefulOutput(slot, slot.held.?.next_answer.?, answer);
    return @intCast(slot.answers);
}

fn closureExcess(slot: *const Slot, workspace: []const u64) ?CallExcess {
    if (reason(workspace, slot.status) == .closure_storage) {
        const at = slot.closure_heap_exhausted orelse return null;
        if (workspace[at + 1] == 0) return null;
        return .{ .bound = .closure_heap, .limit = slot.closure_heap_bytes, .in_use = workspace[at], .request = workspace[at + 1] };
    }
    const at = slot.closure_exhausted orelse return null;
    if (reason(workspace, slot.status) != .closure_frames) return null;
    return .{ .limit = slot.closure_frame_bytes, .in_use = workspace[at], .request = workspace[at + 1] };
}

pub fn callExcess(handle: Handle, workspace: []const u64) Error!?CallExcess {
    const slot = try live(handle);
    if (workspace.len < slot.workspace_bytes / @sizeOf(u64)) return Error.WorkspaceTooSmall;
    if (slot.status) |at| {
        if (workspace[at] > @backingInt(conversion.Reason.closure_frames)) return Error.CallFailed;
    }
    return closureExcess(slot, workspace);
}

pub const DataCallError = Error || data.ingress.Error;

pub fn callData(
    handle: Handle,
    arguments: []u64,
    segment: []const u64,
    answer: []u64,
    workspace: []u64,
    chain: ?*[4]u64,
) DataCallError!usize {
    var record: CallRecord = .{};
    return callDataRecording(handle, arguments, segment, answer, workspace, chain, &record);
}

pub fn callDataRecording(
    handle: Handle,
    arguments: []u64,
    segment: []const u64,
    answer: []u64,
    workspace: []u64,
    chain: ?*[4]u64,
    record: *CallRecord,
) DataCallError!usize {
    return callDataOn(handle, arguments, arguments, segment, answer, workspace, chain, record);
}

pub fn callDataConstRecording(
    handle: Handle,
    arguments: []const u64,
    segment: []const u64,
    answer: []u64,
    workspace: []u64,
    chain: ?*[4]u64,
    record: *CallRecord,
) DataCallError!usize {
    return callDataOn(handle, arguments, null, segment, answer, workspace, chain, record);
}

fn callDataOn(
    handle: Handle,
    arguments: []const u64,
    mutable_arguments: ?[]u64,
    segment: []const u64,
    answer: []u64,
    workspace: []u64,
    chain: ?*[4]u64,
    record: *CallRecord,
) DataCallError!usize {
    record.* = .{ .handle = handle };
    const slot = try live(handle);
    const generated = chain orelse &generator.s;
    if (chain) |held| if (unseeded(held)) return Error.GeneratorUnseeded;
    const key = slot.argument_key;
    if (key.len == 0) return Error.ArgumentTypeMismatch;
    if (!slot.arguments.admits(arguments)) return Error.ArgumentTypeMismatch;
    if (answer.len < slot.answers) return Error.LaneCapacityTooSmall;
    const required = try dataWorkspaceBytes(slot, segment.len);
    const limit = @min(slot.workspace_budget, try signature.bytesOf(workspace.len));
    if (required > limit) {
        record.excess = .{ .bound = .data_workspace, .limit = limit, .in_use = slot.data_workspace_at, .request = required - slot.data_workspace_at };
        return signature.refuse(error.DataWorkspaceTooSmall, limit, required - limit);
    }
    const place = slot.data_arena orelse return error.DataPolicyMissing;
    const index = slot.data_input orelse return error.DataPolicyMissing;
    var table: data.closure.Closure = .{};
    const table_at: usize = @intCast(slot.data_workspace_at / @sizeOf(u64));
    const table_words: usize = @intCast(slot.data_workspace_bytes / @sizeOf(u64));
    try table.init(key, place.weights, false, std.mem.sliceAsBytes(workspace[table_at..][0..table_words]));
    const scratch_at: usize = @intCast(slot.workspace_bytes / @sizeOf(u64));
    const ingress = data.ingress.Scratch.placeIn(workspace[scratch_at..], segment.len, arguments.len);
    const marks = ingress.marks;
    _ = try placeInput(&table, arguments, segment, place, index, 0, workspace, marks);
    const rebased = ingress.rebased;
    @memcpy(rebased, arguments);
    data.ingress.rebase(&table, rebased, marks.held_at);
    if (slot.shadow) |twin| {
        const twin_place = twin.data_arena orelse return error.DataPolicyMissing;
        const twin_index = twin.data_input orelse return error.DataPolicyMissing;
        const base: usize = @intCast(slot.own_workspace_bytes / @sizeOf(u64));
        _ = try placeInput(&table, arguments, segment, twin_place, twin_index, base, workspace, marks);
    }
    if (mutable_arguments) |into| @memcpy(into, rebased);
    return callPlacedRecording(slot, rebased, answer, workspace, generated, record);
}

fn placeInput(
    table: *const data.closure.Closure,
    lanes: []const u64,
    segment: []const u64,
    place: conversion.ArenaPlace,
    index: usize,
    base: usize,
    workspace: []u64,
    marks: data.ingress.Scratch,
) DataCallError!u64 {
    const start: usize = base + @as(usize, @intCast(place.word));
    if (workspace.len < start + place.lanes or workspace.len <= base + index) {
        return data.image.Error.DataImageMalformed;
    }
    const region = workspace[start..][0..@intCast(place.lanes)];
    const top = try data.ingress.place(table, lanes, segment, place.input_words, region, marks);
    workspace[base + index] = top;
    return top;
}

fn arenaOf(slot: *const Slot, workspace: []const u64) data.image.Error![]const u64 {
    const place = slot.data_arena orelse return data.image.Error.DataImageMalformed;
    if (workspace.len < place.word + place.lanes) return data.image.Error.DataImageMalformed;
    return workspace[@intCast(place.word)..][0..@intCast(place.lanes)];
}

pub fn arenaPlace(handle: Handle) Error!?conversion.ArenaPlace {
    return (try live(handle)).data_arena;
}

pub fn imageNeed(handle: Handle, workspace: []const u64) (Error || data.image.Error)!u64 {
    const slot = try live(handle);
    return data.image.need(slot.answer_key, try arenaOf(slot, workspace));
}

pub fn arenaUsed(handle: Handle, workspace: []const u64) (Error || data.image.Error)!u64 {
    return data.image.usedWords(try arenaOf(try live(handle), workspace));
}

fn imagePlace(slot: *const Slot, key: []const u8) data.image.Error!conversion.ArenaPlace {
    const place = slot.data_arena orelse return data.image.Error.DataImageMalformed;
    if (std.mem.indexOf(u8, slot.answer_key, key) == null) {
        return data.image.Error.DataImageMalformed;
    }
    return place;
}

pub fn imageAdmit(
    handle: Handle,
    key: []const u8,
    narrowing: data.image.Narrowing,
) (Error || data.image.Error)!void {
    const slot = try live(handle);
    _ = try imagePlace(slot, key);
    for (slot.image_admissions) |admission| {
        if (!std.mem.eql(u8, admission.key, key)) continue;
        const refused = if (narrowing == .normal) admission.normal else admission.rounded;
        if (refused) |err| return err;
        return;
    }
    return error.DataImageMalformed;
}

pub fn image(
    handle: Handle,
    key: []const u8,
    narrowing: data.image.Narrowing,
    root: u64,
    workspace: []const u64,
    out: []u64,
) (Error || data.image.Error)!usize {
    const slot = try live(handle);
    const region = try arenaOf(slot, workspace);
    const place = try imagePlace(slot, key);
    return @intCast(try data.image.write(key, place.weights, narrowing, region, root, out));
}

pub const CaptureError = Error || data.rows.Error;

pub const SegmentError = Error || data.ingress.Error;

pub fn segmentNeed(handle: Handle, workspace: []const u64) SegmentError!u64 {
    const slot = try live(handle);
    return data.image.segmentNeed(slot.answer_key, try arenaOf(slot, workspace));
}

pub fn captureSegment(
    handle: Handle,
    narrowing: data.image.Narrowing,
    answer: []u64,
    workspace: []const u64,
    out: []u64,
) SegmentError!usize {
    const slot = try live(handle);
    const key = slot.answer_key;
    if (key.len == 0 or answer.len != slot.answers) return data.image.Error.DataImageMalformed;
    const place = slot.data_arena orelse return error.DataPolicyMissing;
    const region = try arenaOf(slot, workspace);
    const start: usize = @intFromBool(slot.answer_looped);
    if (slot.answer_looped and answer[0] > 1) return data.image.Error.DataImageMalformed;
    const roots = if (!slot.answer_looped or answer[0] == 1) answer[start..] else null;
    const words = try data.image.writeSegment(key, place.weights, narrowing, region, roots, out);
    return @intCast(words);
}

pub const Captured = union(enum) {
    missing,
    held: usize,
    unobserved: CaptureError,
};

pub fn capture(
    handle: Handle,
    key: []const u8,
    narrowing: data.image.Narrowing,
    answer_words: []const u64,
    workspace: []const u64,
    out: []u64,
) Captured {
    return captureOf(handle, key, narrowing, answer_words, workspace, out) catch |err|
        .{ .unobserved = err };
}

fn captureOf(
    handle: Handle,
    key: []const u8,
    narrowing: data.image.Narrowing,
    answer_words: []const u64,
    workspace: []const u64,
    out: []u64,
) CaptureError!Captured {
    const slot = try live(handle);
    const lane = try data.rows.rootWord(slot.answer_key, key);
    if (answer_words.len != lane + 1 or slot.answers != lane + 1) {
        return data.image.Error.DataImageMalformed;
    }
    switch (answer_words[0]) {
        0 => {
            for (answer_words[1..]) |word| if (word != 0) return data.image.Error.DataImageMalformed;
            return .missing;
        },
        1 => return .{ .held = try image(handle, key, narrowing, answer_words[@intCast(lane)], workspace, out) },
        else => return data.image.Error.DataImageMalformed,
    }
}

fn rowOf(slot: *const Slot) data.rows.Error!data.rows.Row {
    return slot.row_admission;
}

pub fn rowsKey(handle: Handle) CaptureError![]const u8 {
    const slot = try live(handle);
    return data.rows.dataOf(slot.answer_key);
}

pub fn rowsAdmit(handle: Handle) CaptureError!void {
    _ = try rowOf(try live(handle));
}

pub fn rowsNeed(handle: Handle, words: []const u64) CaptureError!usize {
    const row = try rowOf(try live(handle));
    return @intCast(try data.rows.need(&row, words));
}

pub fn rows(
    handle: Handle,
    answer_words: []const u64,
    words: []const u64,
    out: []u64,
) CaptureError!usize {
    const row = try rowOf(try live(handle));
    if (answer_words.len != 4 or answer_words[0] != 1) return data.image.Error.DataImageMalformed;
    return @intCast(try data.rows.write(&row, answer_words[1], answer_words[2], words, out));
}

fn callChecked(
    slot: *Slot,
    twin: *Shadow,
    held: ?[]const u64,
    arguments: []const u64,
    answer: []u64,
    workspace: []u64,
    chain: *[4]u64,
) Error!usize {
    const lanes: usize = @intCast(slot.answers);
    const own: usize = @intCast(slot.own_workspace_bytes / @sizeOf(u64));
    const twin_words: usize = @intCast(twin.workspace_bytes / @sizeOf(u64));
    const words: TwinWords = .{
        .workspace = workspace[own..][0..twin_words],
        .answer = workspace[own + twin_words ..][0..lanes],
        .arguments = workspace[own + twin_words + lanes ..][0..arguments.len],
        .held = held,
    };
    try compareCall(
        changed(twin.check),
        slot.native,
        twin.native,
        arguments,
        answer[0..lanes],
        workspace,
        words,
        &twin.calls,
        .{ slot.status, twin.status },
        .{ slot.data_exhausted, twin.data_exhausted },
        chain,
    );
    return lanes;
}

fn compareCall(
    differs: Error,
    program: engine.Native,
    twin: engine.Native,
    arguments: []const u64,
    answer: []u64,
    workspace: []u64,
    words: TwinWords,
    calls: *u64,
    statuses: [2]?usize,
    causes: [2]?usize,
    chain: *[4]u64,
) Error!void {
    std.debug.assert(words.arguments.len == arguments.len);
    std.debug.assert(words.answer.len == answer.len);
    @memcpy(words.arguments, arguments);
    var twin_chain: [4]u64 = chain.*;
    if (statuses[0]) |index| workspace[index] = 0;
    enter(program, words.held, arguments.ptr, answer.ptr, workspace.ptr, chain);
    if (statuses[1]) |index| words.workspace[index] = 0;
    enter(twin, words.held, words.arguments.ptr, words.answer.ptr, words.workspace.ptr, &twin_chain);
    calls.* += 1;
    const latched = reason(workspace, statuses[0]);
    if (latched != reason(words.workspace, statuses[1])) return differs;
    if (causeOf(workspace, causes[0]) != causeOf(words.workspace, causes[1])) return differs;
    if (latched == .none and !std.mem.eql(u64, answer, words.answer)) return differs;
    if (!std.mem.eql(u64, chain, &twin_chain)) return differs;
    try refuseBy(latched);
}

pub fn arenaExhausted(handle: Handle, workspace: []const u64) Error!u64 {
    const index = (try live(handle)).data_exhausted orelse return 0;
    if (workspace.len <= index) return Error.WorkspaceTooSmall;
    return workspace[index];
}

fn causeOf(workspace: []const u64, index: ?usize) u64 {
    return if (index) |at| workspace[at] else 0;
}

fn reason(workspace: []const u64, status: ?usize) conversion.Reason {
    const word = if (status) |index| workspace[index] else @backingInt(conversion.Reason.none);
    std.debug.assert(word <= @backingInt(conversion.Reason.closure_frames));
    return @fromBackingInt(@intCast(word));
}

fn refuseBy(latched: conversion.Reason) Error!void {
    return switch (latched) {
        .none => {},
        .numerical => Error.CallFailed,
        .domain => Error.DomainFailure,
        .closure_storage => Error.ClosureStorageExceeded,
        .closure_frames => Error.ClosureFramesExceeded,
    };
}

fn bindHostHeldWords(slot: *Slot, held: *Held, words: []const u64) (Error || std.mem.Allocator.Error)!void {
    const allocator = hostAllocator();
    const target_len: usize = @intCast(held.staged orelse words.len);
    const owned = if (held.words) |existing| existing else try allocator.alloc(u64, target_len);
    const owned_new = held.words == null;
    errdefer if (owned_new) allocator.free(owned);
    var boundary_new = false;
    const boundary: ?[]u64 = if (held.staged != null)
        if (held.boundary_words) |existing| existing else blk: {
            boundary_new = true;
            break :blk try allocator.alloc(u64, words.len);
        }
    else
        null;
    errdefer if (boundary_new) allocator.free(boundary.?);
    var next_ans_new = false;
    const next_ans: ?[]u64 = if (held.stateful)
        if (held.next_answer) |existing| existing else blk: {
            next_ans_new = true;
            break :blk try allocator.alloc(u64, @intCast(held.full_answer_lanes));
        }
    else
        null;
    errdefer if (next_ans_new) allocator.free(next_ans.?);

    if (boundary) |buf| @memcpy(buf, words);
    if (held.staged != null) {
        if (slot.hybrid_run) |run| {
            run.stage(words.ptr, owned.ptr) catch return Error.CallFailed;
        } else {
            held.stage(words.ptr, owned.ptr);
        }
    } else @memcpy(owned, words);
    held.words = owned;
    held.boundary_words = boundary;
    held.next_answer = next_ans;
    held.bound = true;
    if (slot.hybrid_run) |run| {
        run.invalidateHeldResidency() catch return Error.CallFailed;
    }
}

pub fn hold(handle: Handle, words: []const u64) (Error || std.mem.Allocator.Error)!void {
    lock();
    defer unlock();
    const slot = try live(handle);
    const held = if (slot.held) |*found| found else return Error.HeldMismatch;
    if (held.bound) return Error.HeldMismatch;
    if (!held.layout.admits(words)) return Error.ArgumentTypeMismatch;
    if (slot.lane_run) |run| {
        run.bindHeld(words) catch return Error.CallFailed;
        held.bound = true;
        return;
    }
    try bindHostHeldWords(slot, held, words);
}

pub fn rebindState(handle: Handle, words: []const u64) (Error || std.mem.Allocator.Error)!void {
    lock();
    defer unlock();
    const slot = try live(handle);
    const held = if (slot.held) |*found| found else return Error.HeldMismatch;
    if (!held.stateful) return Error.HeldMismatch;
    if (!held.layout.admits(words)) return Error.ArgumentTypeMismatch;
    if (slot.lane_run) |run| {
        run.rebindHeld(words) catch return Error.CallFailed;
        held.bound = true;
        return;
    }
    while (slot.state_busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
    defer slot.state_busy.store(0, .release);
    try bindHostHeldWords(slot, held, words);
}

pub fn readState(handle: Handle, out: []u64) Error!usize {
    lock();
    defer unlock();
    const slot = try live(handle);
    const held = if (slot.held) |*found| found else return Error.HeldMismatch;
    if (!held.bound) return Error.HeldMismatch;
    const count: usize = @intCast(held.layout.lanes);
    if (out.len < count) return Error.LaneCapacityTooSmall;
    if (slot.lane_run) |run| {
        run.readHeld(out[0..count]) catch return Error.CallFailed;
        return count;
    }
    if (held.stateful) {
        while (slot.state_busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
    }
    defer if (held.stateful) slot.state_busy.store(0, .release);
    const src = held.boundary_words orelse held.words orelse return Error.HeldMismatch;
    @memcpy(out[0..count], src[0..count]);
    return count;
}

pub fn stateSlotCount(handle: Handle) Error!usize {
    lock();
    defer unlock();
    const slot = try live(handle);
    const held = if (slot.held) |found| found else return Error.HeldMismatch;
    return held.slot_count;
}

pub fn stateSlotWords(handle: Handle, slot_index: usize) Error!u64 {
    lock();
    defer unlock();
    const slot = try live(handle);
    const held = if (slot.held) |found| found else return Error.HeldMismatch;
    if (slot_index >= held.slot_count) return Error.HeldMismatch;
    return held.slot_words[slot_index];
}

pub fn rebindStateSlot(handle: Handle, slot_index: usize, words: []const u64) (Error || std.mem.Allocator.Error)!void {
    lock();
    defer unlock();
    const slot = try live(handle);
    const held = if (slot.held) |*found| found else return Error.HeldMismatch;
    if (!held.stateful or !held.bound or slot_index >= held.slot_count) return Error.HeldMismatch;
    if (!held.slot_layouts[slot_index].admits(words)) return Error.ArgumentTypeMismatch;
    if (slot.lane_run) |run| {
        run.rebindStateSlot(slot_index, words) catch return Error.CallFailed;
        return;
    }
    while (slot.state_busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
    defer slot.state_busy.store(0, .release);
    const offset = held.slot_offsets[slot_index];
    const count: usize = @intCast(held.slot_words[slot_index]);
    if (held.boundary_words) |boundary| {
        @memcpy(boundary[offset..][0..count], words);
        if (held.staged != null) {
            const owned = held.words orelse return Error.HeldMismatch;
            if (slot.hybrid_run) |run| {
                run.stage(boundary.ptr, owned.ptr) catch return Error.CallFailed;
            } else {
                held.stage(boundary.ptr, owned.ptr);
            }
        }
    } else if (held.words) |owned| {
        @memcpy(owned[offset..][0..count], words);
    } else return Error.HeldMismatch;
    if (slot.hybrid_run) |run| {
        run.invalidateHeldResidency() catch return Error.CallFailed;
    }
}

pub fn readStateSlot(handle: Handle, slot_index: usize, out: []u64) Error!usize {
    lock();
    defer unlock();
    const slot = try live(handle);
    const held = if (slot.held) |*found| found else return Error.HeldMismatch;
    if (!held.bound or slot_index >= held.slot_count) return Error.HeldMismatch;
    const count: usize = @intCast(held.slot_words[slot_index]);
    if (out.len < count) return Error.LaneCapacityTooSmall;
    if (slot.lane_run) |run| {
        run.readStateSlot(slot_index, out[0..count]) catch return Error.CallFailed;
        return count;
    }
    if (held.stateful) {
        while (slot.state_busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
    }
    defer if (held.stateful) slot.state_busy.store(0, .release);
    const offset = held.slot_offsets[slot_index];
    const src = held.boundary_words orelse held.words orelse return Error.HeldMismatch;
    @memcpy(out[0..count], src[offset..][0..count]);
    return count;
}

pub fn lastTransferStatistics(handle: Handle) Error!?accy.executable.TransferStatistics {
    lock();
    defer unlock();
    const slot = try live(handle);
    if (slot.lane_run) |run| return run.lastTransferStatistics();
    return null;
}

pub fn hybridTransferSummary(handle: Handle) Error!?hybrid_program.TransferSummary {
    lock();
    defer unlock();
    const slot = try live(handle);
    if (slot.hybrid_run) |run| return run.transferSummary();
    return null;
}

pub fn release(handle: Handle) Error!void {
    lock();
    defer unlock();
    const slot = try live(handle);
    const index = handle & 0xffff_ffff;
    if (slot.held) |held| {
        const allocator = hostAllocator();
        if (held.words) |words| allocator.free(words);
        if (held.boundary_words) |boundary| allocator.free(boundary);
        if (held.next_answer) |next_ans| allocator.free(next_ans);
        slot.held = null;
    }
    if (slot.lane_run) |run| {
        run.destroy() catch return Error.CallFailed;
        slot.lane_run = null;
        slot.lane_data = null;
    } else if (slot.hybrid_run) |run| {
        run.destroy() catch return Error.CallFailed;
        slot.hybrid_run = null;
        slot.hybrid_exhausted = null;
    } else {
        slot.machine.release(slot.handle) catch {};
        slot.machine.deinit();
    }
    if (slot.shadow) |twin| {
        twin.destroy();
        slot.shadow = null;
    }
    @atomicStore(Occupancy, &occupied, occupied & ~bit(index), .release);
    std.debug.assert(occupied & bit(index) == 0);
    slot.arena.reset();
    const next = slot.generation +% 1;
    @atomicStore(u32, &slot.generation, if (next == 0) 1 else next, .monotonic);
}

pub fn roundTrip(module: []const u8, answer: []u8) !usize {
    var record: Record = .{};
    return roundTripRecording(module, answer, &record);
}

pub fn roundTripRecording(module: []const u8, answer: []u8, record: *Record) !usize {
    record.* = .{};
    if (module.len > limits.module_bytes) return Error.ModuleTooLarge;
    lock();
    defer unlock();
    last_exhaustion = null;
    defer record.* = .{ .exhaustion = last_exhaustion };
    return roundTripOnce(module, answer) catch |err| refusalOf(err, null, module.len);
}

fn roundTripOnce(module: []const u8, answer: []u8) !usize {
    try begin();
    defer end(module.len);
    var decoded = try choir.bytecode.decodeModule(scratch.allocator(), &compile_context, module);
    defer decoded.deinit();
    if (decoded.resources.len != 0) return Error.ResourceRoundTripUnsupported;
    const again = try choir.bytecode.encodeModule(scratch.allocator(), decoded.module);
    if (again.len > answer.len) return Error.AnswerTooLarge;
    @memcpy(answer[0..again.len], again);
    return again.len;
}

pub const Uncarried = struct {
    key: [signature.key_excerpt_bytes]u8,
    key_bytes: u16,
    start: u16,
    end: u16,
};

var last_uncarried: ?Uncarried = null;

fn keepUncarried() void {
    const found = signature.uncarried orelse return;
    const key = if (found.key.len <= signature.key_excerpt_bytes) found.key else found.term;
    if (key.len > signature.key_excerpt_bytes) return;
    const start = @intFromPtr(found.term.ptr) - @intFromPtr(key.ptr);
    var kept: Uncarried = .{
        .key = undefined,
        .key_bytes = @intCast(key.len),
        .start = @intCast(start),
        .end = @intCast(start + found.term.len),
    };
    @memcpy(kept.key[0..key.len], key);
    last_uncarried = kept;
}

pub const Capacity = struct {
    limits: Limits,
    live: usize,
    context_peak: usize,
    scratch_peak: usize,
    engine_peak: usize,
    exhaustion: ?Exhaustion,
    change: ?Change,
    uncarried: ?Uncarried,
    refusal: ?Refusal,
};

pub fn capacity() Capacity {
    lock();
    defer unlock();
    var engine_peak: usize = 0;
    for (&slots) |*slot| engine_peak = @max(engine_peak, slot.arena.peak, slot.shadow_arena.peak);
    return .{
        .limits = limits,
        .live = @popCount(occupied),
        .context_peak = context_peak,
        .scratch_peak = scratch.peak,
        .engine_peak = engine_peak,
        .exhaustion = last_exhaustion,
        .change = last_change,
        .uncarried = last_uncarried,
        .refusal = last_refusal,
    };
}

pub fn fixtureBytes(
    allocator: std.mem.Allocator,
    comptime build: anytype,
    arguments: anytype,
) ![]u8 {
    var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
    defer ctx.deinit(allocator);
    try choir.dialects.registerAllDialects(&ctx);
    try dialect.register(&ctx);

    const module = try @call(.auto, build, .{&ctx} ++ arguments);
    defer module.erase();
    return choir.bytecode.encodeModule(allocator, module);
}

pub fn laneRouted(handle: Handle) bool {
    const slot = live(handle) catch return false;
    return slot.lane_run != null or slot.hybrid_run != null;
}

pub fn callRecording(handle: Handle, arguments: []const u64, answer: []u64, workspace: []u64, record: *CallRecord) Error!usize {
    return callOnRecording(handle, arguments, answer, workspace, &generator.s, record);
}

pub fn callChainRecording(handle: Handle, arguments: []const u64, answer: []u64, workspace: []u64, chain: *[4]u64, record: *CallRecord) Error!usize {
    record.* = .{ .handle = handle };
    if (unseeded(chain)) return Error.GeneratorUnseeded;
    return callOnRecording(handle, arguments, answer, workspace, chain, record);
}

pub fn randomProfile(handle: Handle) Error!RandomProfile {
    const slot = try live(handle);
    if (slot.lane_run) |run| return run.randomProfile();
    if (slot.hybrid_run) |run| return run.randomProfile();
    return if (slot.addressed_draws) lane_program.profileOf(slot.draw_sites) else .source_reached_xoshiro;
}

pub const testing = if (builtin.is_test) struct {
    pub const limits_value = limits;
    pub const OccupancyType = Occupancy;
    pub const ArenaType = Arena;
    pub const RecyclerType = Recycler;
    pub const resetRecycler = Recycler.reset;
    pub const refusalsMatch = Refusal.matches;
    pub const TwinWordsType = TwinWords;
    pub const WayType = Way;
    pub const FaultType = Fault;
    pub const SlotType = Slot;
    pub const CompileRouteType = CompileRoute;
    pub const ImageAdmissionType = ImageAdmission;
    pub const changedFn = changed;
    pub const lockFn = lock;
    pub const unlockFn = unlock;
    pub const handleOfFn = handleOf;
    pub const bitFn = bit;
    pub const liveFn = live;
    pub const compileRouteRecordingFn = compileRouteRecording;
    pub const refusalInFn = refusalIn;
    pub const countExhaustionFn = countExhaustion;
    pub const compareCallFn = compareCall;
    pub const reasonFn = reason;
    pub const refuseByFn = refuseBy;
    pub const keepUncarriedFn = keepUncarried;

    pub fn faultsPtr() *@TypeOf(faults) {
        return &faults;
    }

    pub fn scratchPtr() *Arena {
        return &scratch;
    }

    pub fn slotsPtr() *[limits.programs]Slot {
        return &slots;
    }

    pub fn occupiedPtr() *Occupancy {
        return &occupied;
    }

    pub fn generatorPtr() *std.Random.Xoshiro256 {
        return &generator;
    }

    pub fn lastUncarriedPtr() *?Uncarried {
        return &last_uncarried;
    }

    pub fn wordEntries() usize {
        return test_word_entries;
    }

    pub fn uniformMappings() usize {
        return test_uniform_mappings;
    }
} else struct {};
