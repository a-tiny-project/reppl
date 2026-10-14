//! The programs a process holds, and the calls into them.
//!
//! A program is compiled once and called many times. `compile` reads a
//! written module, checks its signature against the one the caller expects,
//! converts it, generates machine code, and resolves one `engine.Native`
//! pointer. `call` checks the caller's words against the program's lanes and
//! makes one direct call. Nothing is looked up by name and nothing is
//! marshalled: the program reads the caller's words and writes the caller's
//! answer buffer.
//!
//! A program's tensors live in a workspace the caller owns and passes to each
//! call. `compile` takes the caller's budget for it, in bytes, and refuses a
//! program whose tensors need more, naming the budget, the bytes counted
//! before the buffer that did not fit, and that buffer's. The need is exact
//! and fixed at compile time, `needs` reports it, and a call with a smaller
//! workspace is refused. A program without tensors needs none.
//!
//! Up to `Limits.default.programs` programs live at once, one per slot. A
//! handle is `generation << 32 | slot`. A slot's generation starts at one and
//! moves on at release, skipping zero, so handle zero is never live, and a
//! released program's handle is refused by name even after its slot holds
//! another. Generations alias after 2^32 releases of one slot; that is a
//! bound, not a defended state.
//!
//! Memory is claimed at compile time and never grown.
//! - One Choir context, initialized for each compile and each round trip and
//!   given back at its end, so whether a module fits depends only on that
//!   module. Nothing a program keeps points into it: the engine's backend
//!   stores the context and reads it only while it compiles.
//! - One scratch region for a compile's decode and a round trip's encode.
//! - One engine region per slot, holding that program's code generator and its
//!   runtime's bookkeeping, given back whole at release. The machine code is
//!   mapped by the runtime and bounded by `engine.mapped_bytes`.
//! Each region names its own exhaustion: the region, its limit, the bytes in
//! use, and the request that did not fit. The context names the Choir segment.
//!
//! Compile, release, and the round trip share the context and the scratch, so
//! they take one table mutex. A call takes no lock: it reads only its own
//! slot, and a slot is released only by its owner, never during that owner's
//! call. The mutex records its holder, so a thread that enters it twice fails
//! an assertion rather than deadlocking.
//!
//! The generator is this package's and not Choir's. Compiled code reaches it
//! by an external symbol each engine binds, which is why the conversion turns
//! a Uniform draw into a call rather than into arithmetic. There is one per
//! process, and calls from two threads at once race it: calls come from one
//! thread.
//!
//! Tests may turn on a check, `check`, for the compiles after it. Under one,
//! each compile also builds a twin of its program into an engine of its own,
//! in a second engine region beside the slot's whose peak counts like the
//! slot's.
//! - `hoisting`: the twin converts with `conversion.Options.hoist` off, and
//!   the program converts after it is hoisted in place.
//! - `allocation`: the program is hoisted in place first and both ways
//!   convert it as it is, but the twin's engine keeps every value in its
//!   frame slot, so placement is all that tells the two apart.
//! Each call runs both from one generator state and refuses as
//! `HoistingChanged` or `AllocationChanged` unless their answers and their
//! draws agree bit for bit, and either way the generator ends where the
//! program left it. A refusal is an answer too. Each way is built whole, or
//! refused and named before the other runs, and a compile refuses the same
//! way when one way refuses and the other does not, or the two refuse
//! differently: another outcome, at another stage, for another region or
//! bound, or for another of Choir's causes. Two ways that refused alike are
//! the program's refusal, with its record. A program keeps the check it was
//! compiled under, whatever is turned on later. Under a check a program's
//! workspace need counts, after its own, the twin's workspace, its answer,
//! and a copy of the arguments taken before the program runs, so the twin
//! reads the caller's words even where the program answers over them. Each
//! release reports what each way cost and where Choir placed the program's
//! values to standard error. A check is a test's switch, and nothing but a
//! test turns one on. The second regions are static like the first, and
//! untouched without a check.
//!
//! The default tests draw at most 64 calls each, and each draw is checked
//! exactly: a replay, a support, or a tag. The two frequency tests draw 20,000
//! each and compare a rate within five standard errors. They are Monte Carlo
//! runs, so they run only with `zig build church-test -Dmonte-carlo=true`.

const std = @import("std");
const builtin = @import("builtin");
const choir = @import("choir");

const conversion = @import("conversion.zig");
const fixture_programs = @import("fixtures.zig");
const dialect = @import("dialect.zig");
const engine = @import("engine.zig");
const hoist = @import("hoist.zig");
const signature = @import("signature.zig");
const list_checker = @import("list/checker.zig");
const list_policy = @import("list/policy.zig");

const ir = choir.ir;

/// The Choir context one compile or round trip builds in.
const context_limits = ir.Context.Limits.testing;
const context_capacity = ir.Context.Capacity.derive(context_limits) catch unreachable;

/// Every capacity the runtime spends and every bound a module must fit, named
/// so a caller can print them and check a module against them before it
/// writes one, and so that changing one is changing a public interface rather
/// than a constant. The bounds are fixed when this package is built: each
/// sizes static storage, or is the execution target's.
pub const Limits = struct {
    /// Programs live at once.
    programs: usize,
    /// One compile's Choir context: its interned types, attributes, and names,
    /// and its operations. Choir derives it from `Context.Limits.testing`, and
    /// `Context.init` refuses below it.
    context_bytes: usize,
    /// One compile's decode, or one round trip's decode and encode. The next
    /// power of two at or above twice `measured.scratch`.
    scratch_bytes: usize,
    /// One program's code generator: the backend, its runtime's bookkeeping
    /// and bound names, and the lowering passes' working memory. The next
    /// power of two at or above twice `measured.engine`.
    engine_bytes: usize,
    /// One program's mapped machine code and read-only data.
    mapped_bytes: u64,
    /// The largest module `compile` and the round trip accept, in bytes.
    module_bytes: usize,
    /// The largest answer the round trip writes, in bytes.
    answer_bytes: usize,
    /// The most lanes in one value that holds no tensor, which conversion
    /// keeps as scalars. A value that holds a tensor is bounded by the
    /// caller's workspace budget instead.
    lanes: usize,
    /// The most operations in one program, counted as `signature.of` walks
    /// it: every operation in its region tree, each region's `church.yield`
    /// included.
    source_operations: usize,
    /// The most regions open inside one another in the source, the
    /// program's own first.
    nesting_depth: usize,
    /// The most lanes in a loop's payload that holds no tensor: the values the
    /// target's `scf.while` carries, less the attempt count and the tag.
    loop_lanes: usize,
    /// The most nodes in one type.
    type_nodes: usize,
    /// The longest type key, in bytes.
    type_bytes: usize,
    /// The most axes in one shape.
    rank: usize,
    /// The most conversion steps: one per operation visited, again for each
    /// application that inlines a closure body.
    conversion_steps: usize,
    /// The most values conversion binds.
    bindings: usize,
    /// The most prefix sums the maps enclosing one position keep at once.
    prefix_sums: usize,
    /// The most frames conversion holds open at once: the regions it has
    /// entered and not finished, both arms of a case among them, and a
    /// closure's body at each application.
    frames: usize,
    /// The most distinct atoms one program names. An atom crosses as its
    /// index in the program's table of them.
    atoms: usize,
    /// The list check's storage, held once for the compile in progress:
    /// summary nodes, two for each value conversion binds and two more.
    list_summaries: usize,
    /// Values the list check binds.
    list_bindings: usize,
    /// Distinct list-bearing types the list check lays out.
    list_layouts: usize,
    /// Selections in one path the list check reports.
    list_paths: usize,
    /// Steps the list check takes, whatever list capacity a module declares.
    list_work: u64,
    /// Values a program binds, each given a coordinate by the list check.
    list_values: usize,
    /// The bytes the list check declares for those six: its graph, layouts,
    /// path and coordinates, with the checker and its plan.
    list_bytes: u64,
    literal_lanes: usize,
    literal_bytes: usize,
    literal_nodes: usize,
    literal_depth: usize,
    literal_operations: usize,

    /// The list check's own limits, from the six fields that are its only
    /// source.
    pub fn lists(self: Limits) list_checker.Limits {
        return .{
            .summaries = self.list_summaries,
            .bindings = self.list_bindings,
            .layouts = self.list_layouts,
            .path_capacity = self.list_paths,
            .work = self.list_work,
            .values = self.list_values,
        };
    }

    /// The most one module has used of a region sized by measurement.
    pub const Marks = struct { scratch: usize, engine: usize };

    /// Historical marks that set `scratch_bytes` and `engine_bytes`, measured
    /// over the native suite with its 256-entry literal guard and the loop
    /// programs, one process each. Extensions keep these static capacities
    /// and must pass the same half-capacity margin gate. The scratch mark
    /// is the bounds checks (`ChurchTests.Bounds`), which compile a module at
    /// each bound and need 68,360 bytes. The capstone's particle filter at
    /// four particles (`ChurchTests.Population`) decodes in 49,728 of scratch,
    /// and the coverage witness's round trip, which decodes and then encodes
    /// it, needs 33,177. The engine mark is Appendix D's Pitman–Yor filter at
    /// five observations and 64 lanes (`ChurchTests.PitmanYorFilter`), its
    /// weights held wide, compiled once: its code generator needs 1,558,264
    /// bytes, and 1,104,304 with weights held linear. The suite's largest tensor
    /// literal, 256 distinct reals (`ChurchTests.Tensor`), set the 2 MiB
    /// region at 914,334, and the HMC step on `ℝ^[2]` (`latency/HMCVector.lean`),
    /// which Choir still keeps in frame slots for its `scf.while`, needs 135,712
    /// in a 4 MiB region. The largest module the source bound admits that has
    /// been measured, a sum of 1,023 terms, needs 2,422,454 there, which the
    /// region holds 1.73 times over. Twice the scratch mark rounds to 256 KiB. Twice the engine
    /// mark rounds to 4 MiB. So each of the 16 programs gets 4 MiB, and with
    /// the shadow engine that is 128 MiB of static storage. Choir sizes its
    /// slot maps from a count of the function's values and its code from its
    /// operations, hands the code to the module image without a copy, and
    /// this runtime declines line tables. So the need is close to what the
    /// code generator holds at once: the code, one slot per value, the
    /// allocator's books for the values it places, and the working lists it
    /// frees as it goes, which this region's bump allocator does not reuse. A
    /// module that needs more than half of either is a new mark, and the tests
    /// say so.
    pub const measured = Marks{ .scratch = 68_360, .engine = 1_558_264 };

    pub const default = Limits{
        .programs = 16,
        .context_bytes = context_capacity.storage_bytes,
        .scratch_bytes = 256 << 10,
        .engine_bytes = 4 << 20,
        .mapped_bytes = engine.mapped_bytes,
        .module_bytes = 1 << 22,
        .answer_bytes = 1 << 16,
        .lanes = signature.max_components,
        .source_operations = signature.max_source_operations,
        .nesting_depth = signature.max_nesting_depth,
        .loop_lanes = conversion.max_loop_lanes,
        .type_nodes = signature.max_type_nodes,
        .type_bytes = signature.max_type_bytes,
        .rank = signature.max_rank,
        .conversion_steps = conversion.max_conversion_steps,
        .bindings = conversion.max_bindings,
        .prefix_sums = conversion.max_prefix_sums,
        .frames = conversion.max_frames,
        .atoms = signature.max_atoms,
        .list_summaries = checked.summaries,
        .list_bindings = checked.bindings,
        .list_layouts = checked.layouts,
        .list_paths = checked.path_capacity,
        .list_work = checked.work,
        .list_values = checked.values,
        .list_bytes = checked.bytes() catch unreachable,
        .literal_lanes = signature.max_literal_lanes,
        .literal_bytes = signature.max_literal_bytes,
        .literal_nodes = signature.max_literal_nodes,
        .literal_depth = signature.max_literal_depth,
        .literal_operations = signature.max_literal_operations,
    };

    const checked: list_checker.Limits = .{
        .summaries = 2 * conversion.max_bindings + 2,
        .bindings = conversion.max_bindings,
        .layouts = signature.max_type_nodes,
        .path_capacity = signature.max_type_nodes,
        .work = conversion.max_conversion_steps * signature.max_type_nodes,
        // A result for each operation, an argument for each region one
        // holds, and the entry block's argument.
        .values = (1 + signature.Walk.max_regions) * signature.max_source_operations + 1,
    };
};

const limits = Limits.default;
// Capacity claim: the limits' list fields own all graph storage, held once
// under the compile mutex, and `Checker.init` refuses slices below them.
var list_nodes: [limits.list_summaries]list_checker.Summary = undefined;
var list_bindings: [limits.list_bindings]list_checker.Binding = undefined;
var list_layouts: [limits.list_layouts]list_checker.TypeLayout = undefined;
var list_values: [limits.list_values]list_checker.Coordinate = undefined;

const Qualified = struct {
    plan: list_checker.Plan,
    shape: signature.Signature,

    fn options(self: *const Qualified) conversion.Options {
        return .{ .hoist = false, .lists = &self.plan, .signature = &self.shape };
    }
};

/// IR and bounded graph slices stay unchanged through conversion. Each
/// actual transform invalidates them; a slot copies only the call contract.
fn qualify(module: *ir.Operation) !Qualified {
    var checker = try list_checker.Checker.init(
        try list_policy.Policy.parse(try signature.programOf(module)),
        limits.lists(),
        &list_nodes,
        &list_bindings,
        &list_layouts,
        &list_values,
    );
    const plan = try checker.module(module);
    return .{ .plan = plan, .shape = try signature.qualified(&plan) };
}
const Occupancy = @Int(.unsigned, limits.programs);

comptime {
    std.debug.assert(limits.programs <= 32);
    // The reported byte demand is the one the list check derives from the
    // limits it is given.
    std.debug.assert(limits.list_bytes == (limits.lists().bytes() catch unreachable));
}

/// A handle to a live program: `generation << 32 | slot`.
pub const Handle = u64;

pub const Error = error{
    /// A live positive-required categorical encountered invalid floating weights.
    CallFailed,
    /// The handle names no live program: a free slot, an old generation, or a
    /// slot out of range.
    NoProgram,
    /// Every slot holds a live program.
    ProgramTableFull,
    /// The module's signature is not the one the caller expects.
    SignatureMismatch,
    /// The module is longer than `Limits.module_bytes`.
    ModuleTooLarge,
    /// A round trip's answer is longer than the caller's buffer.
    AnswerTooLarge,
    /// The argument words are not the program's argument lanes: another count,
    /// a Boolean or a tag word other than zero or one, or a coordinate at or
    /// past its extent.
    ArgumentTypeMismatch,
    /// The answer buffer holds fewer words than the program answers.
    LaneCapacityTooSmall,
    /// The workspace holds fewer bytes than the program's tensors need.
    WorkspaceTooSmall,
    /// The context's own segments could not hold the module.
    ContextMemoryExhausted,
    /// A slot's engine region could not hold the program's code generator.
    ProgramMemoryExhausted,
    /// The scratch region could not hold the decode or the encode.
    WorkingMemoryExhausted,
    /// Under the hoisting check, the program answered, drew, or refused
    /// differently with hoisting off.
    HoistingChanged,
    /// Under the allocation check, the program answered, drew, or refused
    /// differently with every value in its frame slot.
    AllocationChanged,
};

/// The regions this file owns, the caller's workspace budget, and the counts a
/// module is bounded by: the axes of one shape, then one per count bound of
/// `Limits`. A region's number is its position, which the shim and the Lean
/// side read, so a region is only ever appended.
pub const Region = enum {
    context,
    scratch,
    engine,
    workspace,
    shape,
    operations,
    nesting,
    lanes,
    loop_lanes,
    type_nodes,
    type_key,
    steps,
    bindings,
    prefix_sums,
    frames,
    atoms,
    literal_lanes,
    literal_bytes,
    literal_nodes,
    literal_depth,
    literal_operations,
    /// A bound Choir's target declares for one function, which `Exhaustion.segment` names
    /// with the target's architecture.
    target,
};

/// What refused the last request that did not fit. A memory region counts
/// bytes. A count region counts what it is named for, and its `in_use` and
/// `request` are what `signature.refuse` recorded: the count held when the
/// bound refused, and the count that did not fit.
pub const Exhaustion = struct {
    region: Region,
    /// The Choir segment, for the context, and the architecture and bound, for the target.
    segment: ?[]const u8 = null,
    limit: usize,
    in_use: usize,
    request: usize,
    /// The length of the module being compiled or round tripped.
    module_bytes: usize,
};

/// Under test, the bytes of its region an engine arena takes at its next
/// `reset`, or all of them. A test of a refusal that the default region no
/// longer reaches inside the source and context bounds sets it, and resets it
/// to null. Outside tests it is nothing.
pub var engine_cap: if (builtin.is_test) ?usize else void = if (builtin.is_test) null else {};

/// A fixed buffer that records its own high-water mark and names the request
/// that did not fit.
const Arena = struct {
    region: Region,
    fixed: std.heap.FixedBufferAllocator,
    /// Under test, the whole buffer, which `engine_cap` may cut short.
    whole: if (builtin.is_test) usize else void,
    /// The most bytes in use at once since the process started.
    peak: usize = 0,
    /// The request that did not fit since the last `reset`.
    refused: ?Exhaustion = null,

    fn init(region: Region, buffer: []u8) Arena {
        const whole = if (builtin.is_test) buffer.len else {};
        return .{ .region = region, .fixed = .init(buffer), .whole = whole };
    }

    fn allocator(self: *Arena) std.mem.Allocator {
        return .{ .ptr = self, .vtable = &.{
            .alloc = alloc,
            .resize = resize,
            .remap = remap,
            .free = free,
        } };
    }

    fn reset(self: *Arena) void {
        if (builtin.is_test) {
            const cap = if (self.region == .engine) engine_cap orelse self.whole else self.whole;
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

/// One program: its engine, the pointer it is called through, the lanes it
/// reads and writes, and the workspace it needs.
const Slot = struct {
    generation: u32 = 1,
    arena: Arena,
    /// Under a check, the twin's engine region.
    shadow_arena: Arena,
    machine: engine.Engine = undefined,
    handle: engine.Handle = undefined,
    native: engine.Native = undefined,
    arguments: signature.Layout = .{},
    list_policy: ?@import("list/policy.zig").Policy = null,
    answers: u64 = 0,
    workspace_bytes: u64 = 0,
    status: ?usize = null,
    /// Under a check, the program's twin, in `shadow_storage`.
    shadow: ?*Shadow = null,
    shadow_storage: Shadow = undefined,
    /// Under a check, the workspace bytes the program itself needs, ahead of
    /// the twin's workspace, its answer, and the arguments' copy.
    own_workspace_bytes: u64 = 0,
};

/// A program's twin under a check: the check it answers to, which the program
/// keeps whatever is turned on later, the workspace bytes the twin needs, where
/// Choir placed the program's values, and what each way cost: index 0 the
/// program, 1 the twin.
const Shadow = struct {
    machine: engine.Engine,
    handle: engine.Handle,
    native: engine.Native,
    check: Check,
    workspace_bytes: u64,
    status: ?usize = null,
    module_bytes: usize,
    /// How Choir placed the program's values, for the release's report.
    placement: ?engine.Placement = null,
    moved: usize = 0,
    hoist_ns: u64 = 0,
    convert_ns: [2]u64 = .{ 0, 0 },
    codegen_ns: [2]u64 = .{ 0, 0 },
    timing: Timing = .{},

    fn destroy(self: *Shadow) void {
        self.machine.release(self.handle) catch {};
        self.machine.deinit();
    }

    /// Report what each way cost, and where Choir placed the program's values, while the
    /// program's engine still holds what its placement names.
    fn report(self: *const Shadow) void {
        const program, const twin = ways(self.check);
        std.debug.print(
            "church {s}: module {d} bytes, {d} moved, hoist {d} ns, convert {d}/{d} ns, " ++
                "codegen {d}/{d} ns, {d} calls {d}/{d} ns ({s}/{s}), {f}\n",
            .{
                @tagName(self.check),   self.module_bytes,
                self.moved,             self.hoist_ns,
                self.convert_ns[0],     self.convert_ns[1],
                self.codegen_ns[0],     self.codegen_ns[1],
                self.timing.calls,      self.timing.call_ns[0],
                self.timing.call_ns[1], program,
                twin,                   Placed{ .placement = self.placement },
            },
        );
    }
};

/// Where Choir placed a program's values, for a message.
const Placed = struct {
    placement: ?engine.Placement,

    pub fn format(self: Placed, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        const recorded = self.placement orelse return writer.writeAll("placement unknown");
        switch (recorded) {
            .placed => |homes| try writer.print(
                "{d} general and {d} floating values in registers",
                .{ homes.general, homes.floating },
            ),
            .framed => |operation| try writer.print("every value framed for {s}", .{operation}),
            .forced => try writer.writeAll("every value framed, as asked"),
            .unrecorded => try writer.writeAll("placement unrecorded"),
        }
    }
};

/// The names of a check's two ways, for a message: the program's, then its twin's.
fn ways(mode: Check) struct { []const u8, []const u8 } {
    return switch (mode) {
        .off => unreachable,
        .hoisting => .{ "hoisted", "unhoisted" },
        .allocation => .{ "allocated", "frame-only" },
    };
}

/// The refusal of a check whose two ways differ.
fn changed(mode: Check) Error {
    return switch (mode) {
        .off => unreachable,
        .hoisting => Error.HoistingChanged,
        .allocation => Error.AllocationChanged,
    };
}

/// What a checked program's calls cost each way: index 0 the program, 1 its twin.
const Timing = struct {
    calls: u64 = 0,
    call_ns: [2]u64 = .{ 0, 0 },
};

/// The twin's words in a checked call's workspace, after the program's own: its workspace, its
/// answer, and the copy of the arguments it reads.
const TwinWords = struct {
    workspace: []u64,
    answer: []u64,
    arguments: []u64,
};

/// The two ways of a checked compile: the program as it runs, and its twin.
const Way = enum { program, twin };

/// What one way of a checked compile cost: its conversion and its code generation.
const Costs = struct {
    convert_ns: u64 = 0,
    codegen_ns: u64 = 0,
};

/// One way of a checked compile, refused and named before the other way ran: the outcome a
/// compile returns, the stage that refused, the record of the region or bound that refused,
/// and Choir's cause for a refused code generation.
const Refusal = struct {
    err: anyerror,
    stage: Stage,
    exhaustion: ?Exhaustion = null,
    cause: ?engine.Cause = null,

    /// Whether two ways refused alike: the same outcome at the same stage, for the same region
    /// or bound, and for the same cause. Their counts are not compared, since the two ways
    /// share one context and each needs its own amount of its engine region.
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

/// One way's result, for a message: built, or how it refused.
const Told = struct {
    refusal: ?Refusal,

    pub fn format(self: Told, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        const refusal = self.refusal orelse return writer.writeAll("built");
        try writer.print("{s} at {s}", .{ @errorName(refusal.err), @tagName(refusal.stage) });
        if (refusal.exhaustion) |found| {
            const line = " ({s} held {d} of {d}, asked {d} more, {d} in all)";
            const total = found.in_use +| found.request;
            try writer.print(line, .{ @tagName(found.region), found.in_use, found.limit, found.request, total });
        }
        if (refusal.cause) |cause| {
            try writer.print(", Choir {s}", .{@errorName(cause.err)});
            if (cause.operation) |operation| try writer.print(" at {s}", .{operation});
        }
    }
};

/// What one way of a compile fills: its engine region, and the engine, the handle, and the
/// pointer it builds there, and whether Choir places its values.
const Build = struct {
    arena: *Arena,
    machine: *engine.Engine,
    handle: *engine.Handle,
    native: *engine.Native,
    /// Off for the allocation check's twin, whose every value lives in its frame slot.
    places: bool = true,

    fn program(slot: *Slot) Build {
        return .{
            .arena = &slot.arena,
            .machine = &slot.machine,
            .handle = &slot.handle,
            .native = &slot.native,
        };
    }

    fn twin(slot: *Slot, mode: Check) Build {
        return .{
            .arena = &slot.shadow_arena,
            .machine = &slot.shadow_storage.machine,
            .handle = &slot.shadow_storage.handle,
            .native = &slot.shadow_storage.native,
            .places = mode != .allocation,
        };
    }

    fn destroy(self: Build) void {
        self.machine.release(self.handle.*) catch {};
        self.machine.deinit();
    }
};

/// A test's fault: one way of a compile fails at `stage` with `err`, and with `cause` as
/// Choir's at code generation, as if that stage had raised it. Only tests set one.
const Fault = struct {
    stage: Stage,
    err: anyerror,
    cause: ?engine.Cause = null,
};

/// The faults tests set, by way. Read under the table mutex.
var faults = std.EnumArray(Way, ?Fault).initFill(null);

/// Fail as a test's fault for this way and stage says, if one does.
fn injected(way: Way, stage: Stage, cause: *?engine.Cause) !void {
    if (!builtin.is_test) return;
    const fault = faults.get(way) orelse return;
    if (fault.stage != stage) return;
    cause.* = fault.cause;
    return fault.err;
}

/// What a compile checks its program against, as this file's opening states.
/// Only tests turn a check on. A number is its position, which the shim and
/// the Lean side read.
pub const Check = enum(u8) {
    /// Nothing: a program compiles once.
    off,
    /// The program converted with hoisting off.
    hoisting,
    /// The program compiled with every value in its frame slot.
    allocation,
};

/// What later compiles check against. Written under the table mutex.
var check_mode: Check = .off;

/// Set what later compiles check against, and answer what they checked against
/// before. A program already compiled keeps its own check. Only tests call it.
pub fn check(mode: Check) Check {
    lock();
    defer unlock();
    const previous = check_mode;
    check_mode = mode;
    return previous;
}

fn now() u64 {
    const stamp = std.Io.Timestamp.now(std.Options.debug_io, .awake).toNanoseconds();
    return @intCast(@max(stamp, 0));
}

const context_alignment = context_capacity.storage_alignment.toByteUnits();
var context_storage: [limits.context_bytes]u8 align(context_alignment) = undefined;
var scratch_storage: [limits.scratch_bytes]u8 = undefined;
var engine_storage: [limits.programs][limits.engine_bytes]u8 = undefined;
var shadow_engine_storage: [limits.programs][limits.engine_bytes]u8 = undefined;

/// The context's storage is one allocation of exactly `context_bytes`, so a
/// fixed buffer of that size always holds it. Its segments report their own
/// exhaustion.
var context_arena = std.heap.FixedBufferAllocator.init(&context_storage);
var compile_context: ir.Context = undefined;
var scratch = Arena.init(.scratch, &scratch_storage);
/// What Choir works in as it compiles, which every engine borrows: compiles
/// take the table mutex, so no two use it at once.
var compile_scratch: engine.Scratch = .{};
var slots: [limits.programs]Slot = initial: {
    var initial: [limits.programs]Slot = undefined;
    for (&initial, &engine_storage, &shadow_engine_storage) |*slot, *storage, *shadow| {
        slot.* = .{ .arena = .init(.engine, storage), .shadow_arena = .init(.engine, shadow) };
    }
    break :initial initial;
};

/// Which slots hold a live program. Written under the table mutex and read by
/// `call` without it.
var occupied: Occupancy = 0;

/// The most context bytes one compile or round trip has used, summed over the
/// context's segments.
var context_peak: usize = 0;

/// The last request that did not fit, in any region. It is the process's,
/// not a compile's: a caller reads it after a refused compile through
/// `capacity`, outside the table mutex, so a caller that compiles from more
/// than one thread serializes each compile with that read, or reads another
/// compile's refusal.
var last_exhaustion: ?Exhaustion = null;

var table_mutex: std.Io.Mutex = .init;
var table_holder = std.atomic.Value(std.Thread.Id).init(0);

fn lock() void {
    std.debug.assert(table_holder.load(.monotonic) != std.Thread.getCurrentId());
    std.Io.Threaded.mutexLockUncancelable(&table_mutex);
    table_holder.store(std.Thread.getCurrentId(), .monotonic);
}

fn unlock() void {
    std.debug.assert(table_holder.load(.monotonic) == std.Thread.getCurrentId());
    table_holder.store(0, .monotonic);
    std.Io.Threaded.mutexUnlock(&table_mutex);
}

/// The seed a fresh process draws from, so a run that never reseeds is still
/// reproducible.
pub const default_seed: u64 = 0x9e3779b97f4a7c15;

var generator = std.Random.DefaultPrng.init(default_seed);

/// The Uniform draw compiled code calls. Each engine binds
/// `conversion.uniform_symbol` to this address, so the name in the converted
/// module and the name bound here are the same constant.
pub fn uniform() callconv(.c) f64 {
    return generator.random().float(f64);
}

/// Start the generator again from `seed`. A compiled program is unaffected:
/// the draws change and the code does not.
pub fn reseed(seed: u64) void {
    generator = std.Random.DefaultPrng.init(seed);
}

/// The workspace budget a caller that names none compiles with, 1 GiB. The
/// Lean side's `defaultWorkspaceBudget` is the same number.
pub const default_workspace_budget: u64 = 1 << 30;

/// The type keys a caller expects a module's signature to have.
pub const Expected = struct { argument: []const u8, answer: []const u8 };

/// The stages of a compile, in the order they run.
pub const Stage = enum { context, decode, convert, codegen, resolve };

/// Told as each stage of a compile ends, under the table mutex. It must not
/// enter the runtime.
pub const Observer = struct {
    context: *anyopaque,
    reached: *const fn (context: *anyopaque, stage: Stage) void,
};

fn reached(observer: ?Observer, stage: Stage) void {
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

/// The live slot `handle` names.
fn live(handle: Handle) Error!*Slot {
    const index = handle & 0xffff_ffff;
    if (index >= limits.programs) return Error.NoProgram;
    if (@atomicLoad(Occupancy, &occupied, .acquire) & bit(index) == 0) return Error.NoProgram;
    const slot = &slots[index];
    if (@atomicLoad(u32, &slot.generation, .monotonic) != handle >> 32) return Error.NoProgram;
    return slot;
}

/// Start a compile or a round trip: a fresh context and an empty scratch.
fn begin() !void {
    scratch.reset();
    context_arena.reset();
    compile_context = try ir.Context.init(context_arena.allocator(), context_limits);
    errdefer compile_context.deinit(context_arena.allocator());
    try choir.dialects.registerAllDialects(&compile_context);
    try dialect.register(&compile_context);
}

/// End a compile or a round trip: record what the context used and what, if
/// anything, it refused, then give it back. A refusal already recorded, such
/// as the one a checked compile refuses with, stands.
fn end(module_bytes: usize) void {
    const usage = compile_context.capacityUsage();
    var used: usize = 0;
    inline for (@typeInfo(@TypeOf(usage)).@"struct".field_names) |name| {
        used += @field(usage, name).frontier_bytes;
    }
    context_peak = @max(context_peak, used);
    if (last_exhaustion == null) last_exhaustion = contextExhaustion(module_bytes);
    compile_context.deinit(context_arena.allocator());
}

/// The context's record of a request it refused, naming its segment, or null when it
/// refused none.
fn contextExhaustion(module_bytes: usize) ?Exhaustion {
    const refused = compile_context.exhaustion() orelse return null;
    const usage = compile_context.capacityUsage();
    const segment = switch (refused.segment) {
        inline else => |tag| @field(usage, @tagName(tag)),
    };
    return .{
        .region = .context,
        .segment = @tagName(refused.segment),
        .limit = segment.reserved_bytes,
        .in_use = segment.frontier_bytes,
        .request = refused.requested_bytes,
        .module_bytes = module_bytes,
    };
}

/// Name the region that refused an allocation, or pass another error on.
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

/// Read `module`, check its signature against `expected`, carry it to the core
/// dialects, generate machine code for it, and hold it until `release`. Its
/// tensors, its argument, and its answer may each take at most `budget` bytes.
pub fn compile(module: []const u8, expected: Expected, budget: u64, observer: ?Observer) !Handle {
    if (module.len > limits.module_bytes) return Error.ModuleTooLarge;
    lock();
    defer unlock();
    last_exhaustion = null;
    signature.refused = null;
    const longest = @max(expected.argument.len, expected.answer.len);
    if (longest > limits.type_bytes) {
        return refuseCount(signature.refuse(error.TypeKeyTooLong, 0, longest), module.len);
    }
    const free_slots = ~@atomicLoad(Occupancy, &occupied, .monotonic);
    if (free_slots == 0) return Error.ProgramTableFull;
    const index: usize = @ctz(free_slots);
    std.debug.assert(index < limits.programs);
    const slot = &slots[index];
    slot.arena.reset();
    compileInto(slot, module, expected, budget, observer) catch |err|
        return refusalOf(err, &slot.arena, module.len);
    @atomicStore(Occupancy, &occupied, occupied | bit(index), .release);
    return handleOf(index, slot.generation);
}

fn compileInto(
    slot: *Slot,
    module: []const u8,
    expected: Expected,
    budget: u64,
    observer: ?Observer,
) !void {
    try begin();
    defer end(module.len);
    reached(observer, .context);

    var decoded = try choir.bytecode.decodeModule(scratch.allocator(), &compile_context, module);
    defer decoded.deinit();
    reached(observer, .decode);

    const program = try signature.programOf(decoded.module);
    const governed = program.getAttr("list_capacity") != null or
        program.getAttr("list_input_bound") != null;
    var qualified: ?Qualified = null;
    if (governed) {
        if (check_mode != .hoisting) _ = try hoistInPlace(decoded.module);
        qualified = try qualify(decoded.module);
    }
    const admitted: ?*const Qualified = if (qualified) |*value| value else null;
    const shape = if (admitted) |value| value.shape else signature.of(decoded.module) catch |err|
        return refuseCount(err, module.len);
    if (!shape.matches(expected.argument, expected.answer)) return Error.SignatureMismatch;
    try admitValues(shape, budget, module.len);
    slot.list_policy = if (admitted) |value| value.plan.policy else null;
    slot.arguments = shape.arguments;
    slot.answers = shape.answer_lanes;
    slot.shadow = null;
    if (check_mode != .off) {
        const mode = check_mode;
        const source = decoded.module;
        return compileChecked(slot, source, shape, budget, module.len, observer, mode, admitted);
    }

    var workspace = conversion.Workspace{ .budget = budget };
    var stage: Stage = .convert;
    var cause: ?engine.Cause = null;
    var costs: Costs = .{};
    buildWay(
        .program,
        Build.program(slot),
        decoded.module,
        &workspace,
        if (admitted) |value| value.options() else .{},
        &stage,
        &cause,
        &costs,
        observer,
    ) catch |err| {
        const recorded = countExhaustion(err, module.len) orelse
            workspaceExhaustion(&workspace, module.len) orelse
            targetExhaustion(cause, module.len);
        if (recorded) |record| last_exhaustion = record;
        return err;
    };
    slot.status = workspace.status;
    slot.own_workspace_bytes = workspace.need;
    slot.workspace_bytes = workspace.need;
    std.debug.assert(workspace.need <= budget);
    std.debug.assert(workspace.need % @sizeOf(u64) == 0);
    reached(observer, .resolve);
}

/// Build one way of a compile into `build`: convert `module` with `options`, counting its
/// tensors in `workspace`, generate its code, and resolve its pointer. `stage` holds the stage
/// reached, and `cause` Choir's cause if code generation is refused. The program's way tells
/// `observer` each stage it ends.
fn buildWay(
    way: Way,
    build: Build,
    module: *ir.Operation,
    workspace: *conversion.Workspace,
    options: conversion.Options,
    stage: *Stage,
    cause: *?engine.Cause,
    costs: *Costs,
    observer: ?Observer,
) !void {
    stage.* = .convert;
    const converting = now();
    try injected(way, .convert, cause);
    const core = try conversion.convertWith(&compile_context, module, workspace, options);
    defer core.erase();
    reached(observer, .convert);
    const generating = now();
    costs.convert_ns = generating - converting;

    stage.* = .codegen;
    build.arena.reset();
    build.machine.* = try engine.Engine.initSharing(build.arena.allocator(), &compile_scratch);
    errdefer build.machine.deinit();
    if (!build.places) try build.machine.placeValues(false);
    try build.machine.bindExternal(conversion.uniform_symbol, @intFromPtr(&uniform));
    try injected(way, .codegen, cause);
    build.handle.* = build.machine.compile(core) catch |err| {
        cause.* = build.machine.refused;
        return err;
    };
    noteFallbacks(build.machine);
    errdefer build.machine.release(build.handle.*) catch {};
    reached(observer, .codegen);
    costs.codegen_ns = now() - generating;

    stage.* = .resolve;
    try injected(way, .resolve, cause);
    build.native.* = try build.machine.resolve(build.handle.*, conversion.entry_symbol);
}

/// Build one way of a checked compile whole, or name its refusal before the other way runs.
fn attempt(
    way: Way,
    build: Build,
    module: *ir.Operation,
    workspace: *conversion.Workspace,
    options: conversion.Options,
    costs: *Costs,
    observer: ?Observer,
    module_bytes: usize,
) ?Refusal {
    var stage: Stage = .convert;
    var cause: ?engine.Cause = null;
    signature.refused = null;
    buildWay(way, build, module, workspace, options, &stage, &cause, costs, observer) catch |err|
        return refusalIn(err, stage, build.arena, workspace, module_bytes, cause);
    return null;
}

/// Name a way's refusal as `compile` names its own: a count bound with the count it
/// recorded, a tensor past the budget with the workspace's record, and an allocation that
/// failed by the region that refused it.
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
        targetExhaustion(cause, module_bytes);
    if (found != null or err != error.OutOfMemory) {
        return .{ .err = err, .stage = stage, .exhaustion = found, .cause = cause };
    }
    const named, const record = memoryRefusal(arena, module_bytes);
    return .{ .err = named, .stage = stage, .exhaustion = record, .cause = cause };
}

/// Name an allocation a way could not make by the region that refused it: the way's engine
/// region, the scratch, then the context.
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

/// The workspace's record of a tensor past the budget, or null when it refused none.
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

/// Under a check: build the program's twin and the program, each whole, or refused and named
/// before the other runs. Under the hoisting check the twin converts `module` unhoisted, and
/// the program converts it after it is hoisted in place. Under the allocation check `module`
/// is hoisted in place first, both ways convert it as it is, and the twin keeps every value in
/// its frame slot. Both built, the program keeps its twin. Both refused alike, the compile
/// refuses as the program did, with its record. Otherwise it refuses as the check's change,
/// naming both ways, and gives back whichever was built. A twin this target cannot build at
/// all, as one that keeps every value in its frame slot where Choir emits no such code,
/// refuses the compile as it is.
fn compileChecked(
    slot: *Slot,
    module: *ir.Operation,
    shape: signature.Signature,
    budget: u64,
    module_bytes: usize,
    observer: ?Observer,
    mode: Check,
    qualified: ?*const Qualified,
) !void {
    std.debug.assert(mode != .off);
    const twin = &slot.shadow_storage;
    twin.* = .{
        .machine = undefined,
        .handle = undefined,
        .native = undefined,
        .check = mode,
        .workspace_bytes = 0,
        .module_bytes = module_bytes,
    };
    var workspace = conversion.Workspace{ .budget = budget };
    if (mode == .allocation and qualified == null) {
        // One program for both ways: a refusal to hoist it is the program's own.
        signature.refused = null;
        const hoisting = now();
        twin.moved = hoistInPlace(module) catch |err| {
            const refusal = refusalIn(err, .convert, &slot.arena, &workspace, module_bytes, null);
            last_exhaustion = refusal.exhaustion;
            return refusal.err;
        };
        twin.hoist_ns = now() - hoisting;
    }
    var twin_workspace = conversion.Workspace{ .budget = budget };
    var twin_costs: Costs = .{};
    const twin_build = Build.twin(slot, mode);
    const twin_refused = attempt(
        .twin,
        twin_build,
        module,
        &twin_workspace,
        if (qualified) |admitted| admitted.options() else as_it_is,
        &twin_costs,
        null,
        module_bytes,
    );
    errdefer if (twin_refused == null) twin_build.destroy();
    if (twin_refused) |other| {
        if (other.err == error.ExecutionUnsupportedOnThisArchitecture or
            other.err == error.HardenedHost) return other.err;
    }
    var costs: Costs = .{};
    const lists = qualified;
    const refused = attemptProgram(slot, module, &workspace, &costs, observer, module_bytes, lists);
    errdefer if (refused == null) Build.program(slot).destroy();
    try judgeWays(mode, module_bytes, refused, twin_refused);
    slot.status = workspace.status;
    twin.status = twin_workspace.status;
    try keepTwin(slot, shape, budget, workspace.need, twin_workspace.need, costs, twin_costs);
    reached(observer, .resolve);
}

/// Both ways of a checked compile convert their program as it is: hoisted before, or not at
/// all.
const as_it_is: conversion.Options = .{ .hoist = false };

/// Build the program's way of a checked compile. Under the hoisting check, which its twin
/// records, the program is hoisted in place first, and a refusal to hoist it is this way's.
fn attemptProgram(
    slot: *Slot,
    module: *ir.Operation,
    workspace: *conversion.Workspace,
    costs: *Costs,
    observer: ?Observer,
    module_bytes: usize,
    qualified: ?*const Qualified,
) ?Refusal {
    const twin = &slot.shadow_storage;
    var renewed: ?Qualified = null;
    if (twin.check == .hoisting) {
        signature.refused = null;
        const hoisting = now();
        twin.moved = hoistInPlace(module) catch |err|
            return refusalIn(err, .convert, &slot.arena, workspace, module_bytes, null);
        twin.hoist_ns = now() - hoisting;
        if (qualified != null) {
            renewed = qualify(module) catch |err|
                return refusalIn(err, .convert, &slot.arena, workspace, module_bytes, null);
            const before = qualified.?;
            const after = &renewed.?;
            if (!std.mem.eql(u8, before.shape.argument_key, after.shape.argument_key) or
                !std.mem.eql(u8, before.shape.value_key, after.shape.value_key) or
                before.shape.answer_lanes != after.shape.answer_lanes or
                !std.meta.eql(before.plan.policy, after.plan.policy))
            {
                return .{ .err = Error.SignatureMismatch, .stage = .convert };
            }
        }
    }
    const admitted = if (renewed) |*value| value else qualified;
    const build = Build.program(slot);
    const options = if (admitted) |value| value.options() else as_it_is;
    return attempt(.program, build, module, workspace, options, costs, observer, module_bytes);
}

/// Refuse a checked compile unless both ways were built: as the program did, with its record,
/// when both refused alike, and otherwise as the check's change, naming both ways.
fn judgeWays(mode: Check, module_bytes: usize, refused: ?Refusal, twin_refused: ?Refusal) !void {
    if (refused == null and twin_refused == null) return;
    if (refused) |own| if (twin_refused) |other| if (own.matches(other)) {
        last_exhaustion = own.exhaustion;
        return own.err;
    };
    const program, const twin = ways(mode);
    std.debug.print("church {s}: module {d} bytes, {s} {f}, {s} {f}\n", .{
        @tagName(mode),
        module_bytes,
        program,
        Told{ .refusal = refused },
        twin,
        Told{ .refusal = twin_refused },
    });
    return changed(mode);
}

/// Keep a checked program's twin, with what each way cost and where Choir placed the
/// program's values, and size the program's workspace: its own need, then the twin's
/// workspace, its answer, and the arguments' copy.
fn keepTwin(
    slot: *Slot,
    shape: signature.Signature,
    budget: u64,
    own_need: u64,
    twin_need: u64,
    costs: Costs,
    twin_costs: Costs,
) !void {
    std.debug.assert(own_need <= budget);
    std.debug.assert(own_need % @sizeOf(u64) == 0);
    const twin = &slot.shadow_storage;
    twin.workspace_bytes = twin_need;
    // The hoisting check's program pays for its hoist, where the allocation check's two ways
    // convert one hoisted program.
    const program_hoist_ns = if (twin.check == .hoisting) twin.hoist_ns else 0;
    twin.convert_ns = .{ program_hoist_ns + costs.convert_ns, twin_costs.convert_ns };
    twin.codegen_ns = .{ costs.codegen_ns, twin_costs.codegen_ns };
    twin.placement = slot.machine.placement(slot.handle, conversion.entry_symbol) catch null;
    const answer_bytes = try signature.bytesOf(shape.answer_lanes);
    const argument_bytes = try signature.bytesOf(shape.arguments.lanes);
    const words_bytes = try signature.total(answer_bytes, argument_bytes);
    const twin_bytes = try signature.total(twin_need, words_bytes);
    slot.own_workspace_bytes = own_need;
    slot.workspace_bytes = try signature.total(own_need, twin_bytes);
    slot.shadow = twin;
}

/// Hoist the program of `module` in place, answering how many operations moved.
fn hoistInPlace(module: *ir.Operation) !usize {
    return hoist.run(try signature.programBlock(try signature.programOf(module)));
}

/// Refuse a program whose argument or answer alone needs more bytes than `budget`, recording
/// the request as the workspace's exhaustion.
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

/// The region and the limit of the count bound an error names, or null for an
/// error that names none.
fn boundOf(err: anyerror) ?struct { Region, usize } {
    return switch (err) {
        error.RankExceeded => .{ .shape, limits.rank },
        error.SourceOperationsExceeded => .{ .operations, limits.source_operations },
        error.NestingDepthExceeded => .{ .nesting, limits.nesting_depth },
        error.ValueLanesExceeded => .{ .lanes, limits.lanes },
        error.LoopLanesExceeded => .{ .loop_lanes, limits.loop_lanes },
        error.TypeNodesExceeded => .{ .type_nodes, limits.type_nodes },
        error.TypeKeyTooLong => .{ .type_key, limits.type_bytes },
        error.ConversionStepsExceeded => .{ .steps, limits.conversion_steps },
        error.BindingsExceeded => .{ .bindings, limits.bindings },
        error.PrefixSumsExceeded => .{ .prefix_sums, limits.prefix_sums },
        error.FramesExceeded => .{ .frames, limits.frames },
        error.AtomsExceeded => .{ .atoms, limits.atoms },
        error.LiteralLanesExceeded => .{ .literal_lanes, limits.literal_lanes },
        error.LiteralBytesExceeded => .{ .literal_bytes, limits.literal_bytes },
        error.LiteralNodesExceeded => .{ .literal_nodes, limits.literal_nodes },
        error.LiteralDepthExceeded => .{ .literal_depth, limits.literal_depth },
        error.LiteralOperationsExceeded => .{ .literal_operations, limits.literal_operations },
        else => null,
    };
}

/// Name a module past a count bound as an exhaustion of that bound's region,
/// and pass any error on.
fn refuseCount(err: anyerror, module_bytes: usize) anyerror {
    if (countExhaustion(err, module_bytes)) |found| last_exhaustion = found;
    return err;
}

/// The record of the count bound an error names, with the count
/// `signature.refuse` recorded, or null for an error that names none. Every
/// count bound is refused through `signature.refuse`, so a bound's error with
/// no count recorded is a refusal site that skipped it, and naming a count it
/// did not record would be a guess: that is a crash, not a message.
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

/// Each target bound's name as a refusal's segment reads it: the architecture, then the bound.
const target_segments = names: {
    const bounds = std.enums.values(choir.backends.execution.Bound);
    var named: [bounds.len][]const u8 = undefined;
    for (bounds, &named) |bound, *name| name.* = engine.architecture ++ " " ++ @tagName(bound);
    break :names named;
};

/// The record of the target bound Choir refused a function past, with the figures it counted:
/// what the function held on that axis when the bound refused, and what it asked for beyond.
fn targetExhaustion(cause: ?engine.Cause, module_bytes: usize) ?Exhaustion {
    const excess = (cause orelse return null).excess orelse return null;
    return .{
        .region = .target,
        .segment = target_segments[@backingInt(excess.bound)],
        .limit = @intCast(excess.limit),
        .in_use = @intCast(excess.held),
        .request = @intCast(excess.requested),
        .module_bytes = module_bytes,
    };
}

/// What a live program needs of each call: the answer's lanes and the
/// workspace's bytes.
pub const Needs = struct {
    answer_lanes: u64,
    workspace_bytes: u64,
    list_capacity: ?u64 = null,
    list_input_bound: ?u64 = null,
};

pub fn needs(handle: Handle) Error!Needs {
    const slot = try live(handle);
    return .{
        .answer_lanes = slot.answers,
        .workspace_bytes = slot.workspace_bytes,
        .list_capacity = if (slot.list_policy) |policy| policy.capacity else null,
        .list_input_bound = if (slot.list_policy) |policy| policy.input_bound else null,
    };
}

/// How Choir placed a live program's values. A framed program names the
/// operation that kept them in memory, and the name lives until the program is
/// released.
pub fn placement(handle: Handle) Error!engine.Placement {
    const slot = try live(handle);
    // A live slot holds its program's one function.
    return slot.machine.placement(slot.handle, conversion.entry_symbol) catch unreachable;
}

/// Call a live program once. `arguments` holds one word per argument lane, a
/// real as its f64 bits, a natural as itself, and a Boolean as zero or one.
/// The answer's lanes are written to the front of `answer` the same way, and
/// their count is returned. A live positive-required draw with invalid
/// floating weights returns CallFailed before exposing a successful answer.
/// `workspace` is the caller's, at least the
/// program's need, and its words are the program's while the call runs, so
/// it holds neither the arguments nor the answer; two calls at once each pass
/// their own.
pub fn call(handle: Handle, arguments: []const u64, answer: []u64, workspace: []u64) Error!usize {
    const slot = try live(handle);
    const bound = if (slot.list_policy) |policy| policy.input_bound else null;
    if (!slot.arguments.admits(arguments, bound)) return Error.ArgumentTypeMismatch;
    if (answer.len < slot.answers) return Error.LaneCapacityTooSmall;
    if (workspace.len < slot.workspace_bytes / @sizeOf(u64)) return Error.WorkspaceTooSmall;
    if (slot.shadow) |twin| return callChecked(slot, twin, arguments, answer, workspace);
    if (slot.status) |index| workspace[index] = 0;
    slot.native(arguments.ptr, answer.ptr, workspace.ptr);
    if (failed(workspace, slot.status)) return Error.CallFailed;
    return @intCast(slot.answers);
}

/// Call a program and its shadow, with the shadow's words laid out after the
/// program's own in the caller's workspace.
fn callChecked(
    slot: *Slot,
    twin: *Shadow,
    arguments: []const u64,
    answer: []u64,
    workspace: []u64,
) Error!usize {
    const lanes: usize = @intCast(slot.answers);
    const own: usize = @intCast(slot.own_workspace_bytes / @sizeOf(u64));
    const twin_words: usize = @intCast(twin.workspace_bytes / @sizeOf(u64));
    const words: TwinWords = .{
        .workspace = workspace[own..][0..twin_words],
        .answer = workspace[own + twin_words ..][0..lanes],
        .arguments = workspace[own + twin_words + lanes ..][0..arguments.len],
    };
    try compareCall(
        changed(twin.check),
        slot.native,
        twin.native,
        arguments,
        answer[0..lanes],
        workspace,
        words,
        &twin.timing,
        .{ slot.status, twin.status },
    );
    return lanes;
}

/// Run `program`, then `twin` from the generator state `program` started
/// from, and refuse as `differs` unless both answer the same words and leave
/// the generator in the same state. Matching numerical refusals discard both
/// answers and return CallFailed; differing refusal outcomes return differs.
/// The twin reads a copy of the arguments taken before
/// `program` runs, so it reads the caller's words even where `program`
/// answers over them. The generator ends where `program` left it, whatever
/// the twin drew, so a refused call moves it as an unchecked call would.
fn compareCall(
    differs: Error,
    program: engine.Native,
    twin: engine.Native,
    arguments: []const u64,
    answer: []u64,
    workspace: []u64,
    words: TwinWords,
    timing: *Timing,
    statuses: [2]?usize,
) Error!void {
    std.debug.assert(words.arguments.len == arguments.len);
    std.debug.assert(words.answer.len == answer.len);
    @memcpy(words.arguments, arguments);
    const before = generator;
    const start = now();
    if (statuses[0]) |index| workspace[index] = 0;
    program(arguments.ptr, answer.ptr, workspace.ptr);
    const middle = now();
    const after = generator;
    generator = before;
    if (statuses[1]) |index| words.workspace[index] = 0;
    twin(words.arguments.ptr, words.answer.ptr, words.workspace.ptr);
    const finish = now();
    const twin_after = generator;
    generator = after;
    timing.calls += 1;
    timing.call_ns[0] += middle - start;
    timing.call_ns[1] += finish - middle;
    const refused = failed(workspace, statuses[0]);
    if (refused != failed(words.workspace, statuses[1])) return differs;
    if (!refused and !std.mem.eql(u64, answer, words.answer)) return differs;
    if (!std.mem.eql(u64, &after.s, &twin_after.s)) return differs;
    if (refused) return Error.CallFailed;
}

fn failed(workspace: []const u64, status: ?usize) bool {
    return if (status) |index| workspace[index] != 0 else false;
}

/// Unmap a program's code and give its slot back. The generator keeps its
/// position: releasing a program is not reseeding.
pub fn release(handle: Handle) Error!void {
    lock();
    defer unlock();
    const slot = try live(handle);
    const index = handle & 0xffff_ffff;
    @atomicStore(Occupancy, &occupied, occupied & ~bit(index), .release);
    std.debug.assert(occupied & bit(index) == 0);
    // The report names what the program's engine holds, so it comes first.
    if (slot.shadow) |twin| twin.report();
    slot.machine.release(slot.handle) catch {};
    slot.machine.deinit();
    if (slot.shadow) |twin| {
        twin.destroy();
        slot.shadow = null;
    }
    slot.arena.reset();
    const next = slot.generation +% 1;
    @atomicStore(u32, &slot.generation, if (next == 0) 1 else next, .monotonic);
}

/// Read `module` as a Choir container and write the container Choir's own
/// encoder produces from what its reader built into `answer`. Returns the
/// bytes written.
pub fn roundTrip(module: []const u8, answer: []u8) !usize {
    if (module.len > limits.module_bytes) return Error.ModuleTooLarge;
    lock();
    defer unlock();
    last_exhaustion = null;
    return roundTripOnce(module, answer) catch |err| refusalOf(err, null, module.len);
}

fn roundTripOnce(module: []const u8, answer: []u8) !usize {
    try begin();
    defer end(module.len);
    var decoded = try choir.bytecode.decodeModule(scratch.allocator(), &compile_context, module);
    defer decoded.deinit();
    const again = try choir.bytecode.encodeModule(scratch.allocator(), decoded.module);
    if (again.len > answer.len) return Error.AnswerTooLarge;
    @memcpy(answer[0..again.len], again);
    return again.len;
}

/// Functions whose code outgrew Choir's reservation, over every compile since
/// the process started.
var code_fallbacks: u64 = 0;

/// Count the functions `machine`'s one compile emitted past Choir's code
/// reservation. The reservation rests on a measured ratio, so under test a
/// fallback fails the suite, and every program church-test compiles witnesses
/// the ratio.
fn noteFallbacks(machine: *const engine.Engine) void {
    code_fallbacks += machine.codeFallbacks();
    if (builtin.is_test and code_fallbacks != 0) {
        std.debug.panic("church: {d} functions outgrew Choir's code reservation", .{code_fallbacks});
    }
}

/// Every limit, what is in use, and the last request that did not fit.
pub const Capacity = struct {
    limits: Limits,
    live: usize,
    context_peak: usize,
    scratch_peak: usize,
    engine_peak: usize,
    code_fallbacks: u64,
    exhaustion: ?Exhaustion,
};

pub fn capacity() Capacity {
    lock();
    defer unlock();
    // A shadow's region is a slot's region too, the same size, so its peak counts the same.
    var engine_peak: usize = 0;
    for (&slots) |*slot| engine_peak = @max(engine_peak, slot.arena.peak, slot.shadow_arena.peak);
    return .{
        .limits = limits,
        .live = @popCount(occupied),
        .context_peak = context_peak,
        .scratch_peak = scratch.peak,
        .engine_peak = engine_peak,
        .code_fallbacks = code_fallbacks,
        .exhaustion = last_exhaustion,
    };
}

const testing = std.testing;

/// Encode a fixture as a container, the way the Lean writer would. For tests.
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

const alarm: Expected = .{ .argument = "unit", .answer = "bool" };
/// The budget the tests compile with: far above any fixture's need.
const test_budget: u64 = 1 << 20;
const coin_loop: Expected = .{ .argument = "unit", .answer = "sum(unit,unit)" };

/// One call of `fixture_programs.buildNestedLoop`, replayed from the generator in
/// Zig: the draws the native call takes, in its order, and its tag. Each outer
/// attempt runs the inner loop afresh, at most `bound` coin flips, then flips
/// its own coin, even after the inner loop exhausted, since the operations
/// after an exhausted loop run once on zero lanes. An exhausted inner loop
/// loses the attempt and ends the outer loop.
fn nestedReference(bound: u64, starved: bool) u64 {
    for (0..bound) |_| {
        var inner_accepted = false;
        for (0..bound) |_| {
            if (starved) break;
            if (uniform() < 0.5) {
                inner_accepted = true;
                break;
            }
        }
        const outer_accepted = uniform() < 0.5;
        if (!inner_accepted) return 0;
        if (outer_accepted) return 1;
    }
    return 0;
}

/// The stages a compile told its observer, in order.
const Seen = struct {
    stages: [5]Stage = undefined,
    count: usize = 0,

    fn reached(pointer: *anyopaque, stage: Stage) void {
        const self: *@This() = @ptrCast(@alignCast(pointer));
        self.stages[self.count] = stage;
        self.count += 1;
    }
};

/// Whether the target is x86_64, which homes reals in floating-point registers and frames a
/// function at an operation its allocator does not model. Apple arm64 places every function it
/// emits, and keeps each value, reals included, in a general register or a frame slot.
const on_x86_64 = builtin.cpu.arch == .x86_64;

/// A fixture of the census, and `framed_by`, the first operation the x86_64 allocator does not
/// model, which keeps every value of the fixture's function in its frame slot, or null where the
/// allocator places them.
const CensusFixture = struct {
    name: []const u8,
    bytes: []u8,
    expected: Expected,
    framed_by: ?[]const u8,
    /// Whether its lowered code computes with reals, so that placing it holds one at least in
    /// a floating-point register.
    reals: bool,
};

/// A program of one natural lane that answers its successor, as a checked
/// call's program or twin, drawing as many times as its name says.
fn successor(arguments: [*]const u64, answer: [*]u64, _: [*]u64) callconv(.c) void {
    answer[0] = arguments[0] + 1;
}

fn successorDrawing(arguments: [*]const u64, answer: [*]u64, _: [*]u64) callconv(.c) void {
    _ = uniform();
    answer[0] = arguments[0] + 1;
}

fn successorDrawingTwice(arguments: [*]const u64, answer: [*]u64, _: [*]u64) callconv(.c) void {
    _ = uniform();
    _ = uniform();
    answer[0] = arguments[0] + 1;
}

/// Answers two, which no Boolean is, and draws nothing.
fn answerTwo(_: [*]const u64, answer: [*]u64, _: [*]u64) callconv(.c) void {
    answer[0] = 2;
}

/// Draws once, as `successorDrawing` does, and answers one more.
fn overshootDrawing(arguments: [*]const u64, answer: [*]u64, _: [*]u64) callconv(.c) void {
    _ = uniform();
    answer[0] = arguments[0] + 2;
}

const BoundaryHead = struct {
    const Empty = struct {
        pub fn fill(_: Empty, w: fixture_programs.Writer, _: ?*ir.Value) !*ir.Value {
            return w.rational(dialect.ChurchDialect.RealOp, "real", 0, 1);
        }
    };
    const Held = struct {
        pub fn fill(_: Held, w: fixture_programs.Writer, argument: ?*ir.Value) !*ir.Value {
            return w.leaf(dialect.ChurchDialect.FirstOp, &.{argument.?}, "real");
        }
    };
    pub fn fill(_: BoundaryHead, w: fixture_programs.Writer, argument: ?*ir.Value) !*ir.Value {
        const Church = dialect.ChurchDialect;
        const held = "product(real,list(real))";
        const viewed = try w.leaf(Church.ListViewOp, &.{argument.?}, "sum(unit," ++ held ++ ")");
        const arms = .{ Empty{}, Held{} };
        return w.nested(Church.ValueCaseOp, &.{viewed}, "real", &.{ "unit", held }, arms);
    }
};

const Echo = struct {
    pub fn fill(_: Echo, _: fixture_programs.Writer, argument: ?*ir.Value) !*ir.Value {
        return argument.?;
    }
};

const many = "tensor(3,list(real))";
const paired = "product(list(real),sum(unit,list(real)))";
const Body = enum { head, echo, torn, heads, held, none };

/// The argument's list paired with a sum that holds it again, or nothing.
const Paired = struct {
    held: bool,

    pub fn fill(self: Paired, w: fixture_programs.Writer, given: ?*ir.Value) !*ir.Value {
        const Church = dialect.ChurchDialect;
        const maybe = "sum(unit,list(real))";
        const side = if (self.held)
            try w.leaf(Church.InrOp, &.{given.?}, maybe)
        else
            try w.leaf(Church.InlOp, &.{try w.leaf(Church.UnitOp, &.{}, "unit")}, maybe);
        return w.leaf(Church.PairOp, &.{ given.?, side }, paired);
    }
};

/// The head of each of three lists held in a tensor.
const Heads = struct {
    pub fn fill(_: Heads, w: fixture_programs.Writer, argument: ?*ir.Value) !*ir.Value {
        const map = dialect.ChurchDialect.VmapOp;
        const each = .{BoundaryHead{}};
        return w.nested(map, &.{argument.?}, "tensor(3,real)", &.{"list(real)"}, each);
    }
};

/// A program over list(real) under a policy: its head, the list itself, or,
/// torn, the list yielded where the program declares a real. `heads` is over
/// a tensor of three such lists.
fn boundaryHead(ctx: *ir.Context, capacity_of: ?i64, bound: ?i64, body: Body) !*ir.Operation {
    const source = switch (body) {
        .head => try fixture_programs.buildProgram(ctx, "list(real)", "real", BoundaryHead{}),
        .echo => try fixture_programs.buildProgram(ctx, "list(real)", "list(real)", Echo{}),
        .torn => try fixture_programs.buildProgram(ctx, "list(real)", "real", Echo{}),
        .heads => try fixture_programs.buildProgram(ctx, many, "tensor(3,real)", Heads{}),
        .held, .none => try fixture_programs.buildProgram(ctx, "list(real)", paired, Paired{
            .held = body == .held,
        }),
    };
    errdefer source.erase();
    const program = try signature.programOf(source);
    if (capacity_of) |count| try program.setAttr("list_capacity", try ctx.getI64Attr(count));
    if (bound) |count| try program.setAttr("list_input_bound", try ctx.getI64Attr(count));
    return source;
}

/// The ancestors fixture under a list policy, so its compile is governed.
fn governedAncestors(ctx: *ir.Context, count: u64) !*ir.Operation {
    const source = try fixture_programs.buildAncestors(ctx, count, 2);
    errdefer source.erase();
    const program = try signature.programOf(source);
    try program.setAttr("list_capacity", try ctx.getI64Attr(0));
    try program.setAttr("list_input_bound", try ctx.getI64Attr(0));
    return source;
}

/// Nine reals: profiling one puts eight summaries, against a turn's three
/// bindings, so the summaries run out first.
const wide = "product(real,product(real,product(real,product(real," ++
    "product(real,product(real,product(real,product(real,real))))))))";

/// A fold's step that keeps its accumulator: the outer lambda over an
/// element, then the inner one over a real.
const Keep = struct {
    outer: bool = false,

    pub fn fill(self: Keep, w: fixture_programs.Writer, argument: ?*ir.Value) anyerror!*ir.Value {
        if (!self.outer) return argument.?;
        const inner = dialect.ChurchDialect.LamOp;
        return w.nested(inner, &.{}, "arrow(real,real)", &.{"real"}, .{Keep{}});
    }
};

/// The argument negated ten times.
const Negated = struct {
    pub fn fill(_: Negated, w: fixture_programs.Writer, argument: ?*ir.Value) !*ir.Value {
        var value = argument.?;
        for (0..10) |_| value = try w.leaf(dialect.ChurchDialect.RealNegOp, &.{value}, "real");
        return value;
    }
};

/// A program that exhausts one of the list check's limits. `work` folds a
/// list of 10,000 reals at 33 steps a turn. `bindings` calls a function of
/// ten values 1,000 times, and no frame of a call outside a fold turn is
/// given back: 13 words a call. `summaries` folds a list of 5,000 nine-real
/// records, profiling one a turn. `layouts` pairs three values into more
/// distinct types than there are layouts.
const Exhausting = enum {
    work,
    bindings,
    summaries,
    layouts,

    fn argument(comptime self: Exhausting) []const u8 {
        return switch (self) {
            .bindings, .layouts => "real",
            .work => "list(real)",
            .summaries => "list(" ++ wide ++ ")",
        };
    }

    fn write(comptime self: Exhausting, w: fixture_programs.Writer, given: ?*ir.Value) !*ir.Value {
        const Church = dialect.ChurchDialect;
        switch (self) {
            .bindings => {
                const body: Negated = .{};
                const called = try w.nested(Church.LamOp, &.{}, "arrow(real,real)", &.{"real"}, .{
                    body,
                });
                for (0..1000) |_| _ = try w.leaf(Church.AppOp, &.{ called, given.? }, "real");
                return given.?;
            },
            .work, .summaries => {
                const element = if (self == .work) "real" else wide;
                const arrow = "arrow(" ++ element ++ ",arrow(real,real))";
                const keep: Keep = .{ .outer = true };
                const step = try w.nested(Church.LamOp, &.{}, arrow, &.{element}, .{keep});
                const start = try w.rational(Church.RealOp, "real", 1, 3);
                return w.leaf(Church.ListFoldOp, &.{ step, start, given.? }, "real");
            },
            .layouts => {
                const base = [_][]const u8{ "real", "nat", "unit" };
                const unit = try w.leaf(Church.UnitOp, &.{}, "unit");
                const values = [_]*ir.Value{ given.?, try w.natural(1), unit };
                var pairs: [9]*ir.Value = undefined;
                inline for (base, 0..) |a, i| inline for (base, 0..) |b, j| {
                    const key = "product(" ++ a ++ "," ++ b ++ ")";
                    pairs[3 * i + j] = try w.leaf(Church.PairOp, &.{ values[i], values[j] }, key);
                };
                // Eighty-one pairs of those nine pairs, each of its own type.
                inline for (base, 0..) |a, i| inline for (base, 0..) |b, j| {
                    const left = "product(" ++ a ++ "," ++ b ++ ")";
                    inline for (base, 0..) |c, k| inline for (base, 0..) |d, l| {
                        const key = "product(" ++ left ++ ",product(" ++ c ++ "," ++ d ++ "))";
                        const both = [_]*ir.Value{ pairs[3 * i + j], pairs[3 * k + l] };
                        _ = try w.leaf(Church.PairOp, &both, key);
                    };
                };
                return given.?;
            },
        }
    }
};

fn exhausting(ctx: *ir.Context, comptime kind: Exhausting, bound: i64) !*ir.Operation {
    const Filled = struct {
        pub fn fill(_: @This(), w: fixture_programs.Writer, given: ?*ir.Value) !*ir.Value {
            return kind.write(w, given);
        }
    };
    const source = try fixture_programs.buildProgram(ctx, kind.argument(), "real", Filled{});
    errdefer source.erase();
    const program = try signature.programOf(source);
    try program.setAttr("list_capacity", try ctx.getI64Attr(bound));
    try program.setAttr("list_input_bound", try ctx.getI64Attr(bound));
    return source;
}

const WeightTransform = enum { plain, square, power, nan };
const PositiveWeights = struct {
    source: *ir.Value,
    transform: WeightTransform,

    pub fn fill(self: PositiveWeights, w: fixture_programs.Writer, index: ?*ir.Value) !*ir.Value {
        const Church = dialect.ChurchDialect;
        const base = try w.leaf(Church.TensorIndexOp, &.{ self.source, index.? }, "nnreal");
        var weight = base;
        const factors: usize = if (self.transform == .power) 15 else 2;
        if (self.transform != .plain) {
            for (1..factors) |_| {
                weight = try w.leaf(Church.NnrealMulOp, &.{ weight, base }, "nnreal");
            }
        }
        if (self.transform == .nan) {
            // Finite dynamic inputs overflow; infinity times exact zero makes
            // NaN using only nnreal operations. Adding base admits finite1.
            const zero = try w.rational(Church.NnrealOp, "nnreal", 0, 1);
            weight = try w.leaf(Church.NnrealMulOp, &.{ weight, zero }, "nnreal");
            weight = try w.leaf(Church.NnrealAddOp, &.{ weight, base }, "nnreal");
        }
        return weight;
    }
};

const FixedWeight = struct {
    value: *ir.Value,

    pub fn fill(self: FixedWeight, _: fixture_programs.Writer, _: ?*ir.Value) !*ir.Value {
        return self.value;
    }
};

const PositiveDraw = struct {
    weights: *ir.Value,
    flag: ?bool,
    shared: bool,
    dead_inside: bool,
    recover: bool,

    pub fn fill(self: PositiveDraw, w: fixture_programs.Writer, _: ?*ir.Value) !*ir.Value {
        const Op = dialect.ChurchDialect.CategoricalOp;
        if (self.shared) _ = try w.leaf(Op, &.{self.weights}, "index(2)");
        if (self.dead_inside) {
            const loop = try w.nestedOperation(
                dialect.ChurchDialect.LoopOp,
                &.{},
                "unit",
                &.{null},
                .{PositiveReject{}},
            );
            try dialect.ChurchDialect.LoopOp.leaf.setI64Attr(loop, "bound", 0);
        }
        const op = try Op.leaf.createLeaf(
            w.ctx,
            ir.Location.getUnknown(),
            &.{self.weights},
            &.{try w.typ("index(2)")},
        );
        if (self.flag) |flag| try Op.leaf.setBoolAttr(op, "positive", flag);
        try w.block.addOperation(op.op);
        if (self.recover) {
            // A valid marked draw after the failed one must preserve failure.
            const one = try w.rational(dialect.ChurchDialect.NnrealOp, "nnreal", 1, 1);
            const weights = try (fixture_programs.Tabulate(FixedWeight){
                .key = "tensor(2,nnreal)",
                .index = "index(2)",
                .body = .{ .value = one },
            }).fill(w, null);
            const next = try Op.leaf.createLeaf(
                w.ctx,
                ir.Location.getUnknown(),
                &.{weights},
                &.{try w.typ("index(2)")},
            );
            try Op.leaf.setBoolAttr(next, "positive", true);
            try w.block.addOperation(next.op);
            return next.op.getResult(0).?;
        }
        return op.op.getResult(0).?;
    }
};

const PositiveReject = struct {
    pub fn fill(_: PositiveReject, w: fixture_programs.Writer, _: ?*ir.Value) !*ir.Value {
        const unit = try w.leaf(dialect.ChurchDialect.UnitOp, &.{}, "unit");
        return w.leaf(dialect.ChurchDialect.InlOp, &.{unit}, "sum(unit,unit)");
    }
};

const PositiveProgram = struct {
    transform: WeightTransform = .plain,
    flag: ?bool = true,
    dead: bool = false,
    dead_inside: bool = false,
    empty: bool = false,
    shared: bool = false,
    recover: bool = false,

    pub fn fill(
        self: PositiveProgram,
        w: fixture_programs.Writer,
        argument: ?*ir.Value,
    ) !*ir.Value {
        const weights = try (fixture_programs.Tabulate(PositiveWeights){
            .key = "tensor(2,nnreal)",
            .index = "index(2)",
            .body = .{ .source = argument.?, .transform = self.transform },
        }).fill(w, null);
        if (self.dead) {
            const loop = try w.nestedOperation(
                dialect.ChurchDialect.LoopOp,
                &.{},
                "unit",
                &.{null},
                .{PositiveReject{}},
            );
            try dialect.ChurchDialect.LoopOp.leaf.setI64Attr(loop, "bound", 0);
        }
        return (fixture_programs.Tabulate(PositiveDraw){
            .key = if (self.empty) "tensor(0,index(2))" else "tensor(2,index(2))",
            .index = if (self.empty) "index(0)" else "index(2)",
            .body = .{
                .weights = weights,
                .flag = self.flag,
                .shared = self.shared,
                .dead_inside = self.dead_inside,
                .recover = self.recover,
            },
        }).fill(w, null);
    }
};

fn positiveProgram(ctx: *ir.Context, body: PositiveProgram) !*ir.Operation {
    const answer = if (body.empty) "tensor(0,index(2))" else "tensor(2,index(2))";
    return fixture_programs.buildProgram(ctx, "tensor(2,nnreal)", answer, body);
}

const positive_expected: Expected = .{
    .argument = "tensor(2,nnreal)",
    .answer = "tensor(2,index(2))",
};

fn weightWords(weight: f64) [2]u64 {
    return .{ @bitCast(weight), @bitCast(weight) };
}

const BadPositiveAttribute = enum { none, wrong_type, unknown, extra };

fn positiveAttributeFixture(
    ctx: *ir.Context,
    flag: ?bool,
    bad: BadPositiveAttribute,
) !*ir.Operation {
    const module = try positiveProgram(ctx, .{ .flag = flag });
    errdefer module.erase();
    var walk = signature.Walk.init(try signature.programBlock(try signature.programOf(module)));
    for (0..signature.Walk.max_steps) |_| {
        const event = try walk.next() orelse break;
        switch (event) {
            .visit => |op| if (std.mem.eql(u8, op.name.name, "church.categorical")) {
                switch (bad) {
                    .none => try ir.verifyOperation(op, .{}),
                    .wrong_type => try op.setAttr("positive", try ctx.getI64Attr(1)),
                    .unknown, .extra => try op.setAttr("unknown", try ctx.getBoolAttr(true)),
                }
            },
            .leave => {},
        }
    } else return error.MalformedModule;
    return module;
}

fn numericalRefusal(arguments: [*]const u64, answer: [*]u64, workspace: [*]u64) callconv(.c) void {
    answer[0] = arguments[0] + 2;
    workspace[0] = 1;
}
