//! Carrying `church` operations to the core dialects the code generator reads.
//!
//! The target is `func`, `arith`, `scf`, and `memref`. Every program becomes
//! one function over three buffers of 64-bit words, `sample(in, out, work)`.
//! It loads its argument's lanes from `in`, stores its answer's lanes into
//! `out`, laid out as `signature.zig` states, keeps its tensors in `work`, and
//! returns nothing. A Uniform draw calls a host symbol the engine binds, a
//! categorical draw calls it once and searches its weights' prefix sums, an
//! exact rational literal becomes a floating point constant, and an atom
//! becomes the natural constant of its index in the program's
//! `signature.Atoms`, so two atoms are equal exactly when their words are.
//!
//! A value that holds no tensor is scalars, at most `max_components` of them,
//! and crosses branches and loops as their results. A value that holds a
//! tensor is a view: words of `in` or `work` laid out by its type. Every
//! operation that builds one takes its words at a static offset of `work`,
//! counted up as the walk meets it, and the program's need is the count. One
//! built inside a loop region takes one offset that every iteration reuses,
//! since a value leaves an iteration only by being copied. A branch, a loop,
//! or a `tabulate` or `vmap` body writes such a result to its destination's
//! words and yields none of them, so the only values any region carries are
//! scalars. Nothing is allocated on the stack. The caller owns `work`, so a
//! call stays reentrant.
//!
//! A real literal arrives as a double already: the Lean writer rounds each
//! exact rational once, to the nearest double, and `realValue` reads those
//! bits into the constant unchanged.
//!
//! Statically known lambdas inline at applications. Explicit frames bound the
//! walk; immutable environment chains preserve lexical captures when the same
//! body is applied more than once. The operation budget counts expanded work,
//! including aliases, rather than just the size of the source module.
//!
//! The rewrite is a direct walk rather than a pattern set. There is one producer
//! of `church` modules, the Lean writer, and one consumer, this package, so a
//! pattern set would be machinery with no second user. What is legal after
//! conversion is still declared to Choir, as the `ConversionRegistration` at the
//! foot of this file, so the target is stated rather than implied.

const std = @import("std");
const choir = @import("choir");

const dialect = @import("dialect.zig");
const engine = @import("engine.zig");
const fixtures = @import("fixtures.zig");
const Writer = fixtures.Writer;
const buildProgram = fixtures.buildProgram;
const buildSampler = fixtures.buildSampler;
const buildSum = fixtures.buildSum;
const buildLoop = fixtures.buildLoop;
const buildNestedLoop = fixtures.buildNestedLoop;
const buildWideLoop = fixtures.buildWideLoop;
const buildIdentity = fixtures.buildIdentity;
const buildAncestors = fixtures.buildAncestors;
const Tabulate = fixtures.Tabulate;
const Echo = fixtures.Echo;
const hoist = @import("hoist.zig");
const list_owner = @import("list/root.zig");
const signature = @import("signature.zig");
const weight_owner = @import("weight.zig");
const words_owner = @import("words.zig");
const Words = words_owner.Words;

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const BuiltinDialect = choir.dialects.BuiltinDialect;
const FuncDialect = choir.dialects.FuncDialect;
const MemrefDialect = choir.dialects.MemrefDialect;
const ScfDialect = choir.dialects.ScfDialect;

const Kind = signature.Kind;
const Lane = weight_owner.Lane;

/// Weight pairs in linear form the conversion remembers. A copy from one word
/// to another reads a pair noted a few operations before.
const linear_notes = 64;

const max_components = signature.max_components;
const max_nesting_depth = signature.max_nesting_depth;
const max_source_operations = signature.max_source_operations;

/// The symbol a converted Uniform draw calls. The engine binds it to the
/// package's own generator.
pub const uniform_symbol: []const u8 = "reppl_church_uniform";

/// The function a converted program becomes.
pub const entry_symbol: []const u8 = "sample";

/// The most conversion steps, one per operation visited, counting again every
/// operation of a closure body each time an application inlines it. It is
/// twice the source bound, so a program at that bound may still inline each
/// of its operations once more. The capstone, the largest program the
/// campaign lowers, has 1,565 operations and converts within it.
pub const max_conversion_steps: usize = 2 * max_source_operations;

/// The most lanes a loop's payload holds when it holds no tensor. A loop
/// crosses its attempts as one `scf.while` that carries the attempt count, the
/// tag, and the payload's lanes, so this is the values the target's while
/// carries less those two, and at most `max_components`. It reads the target's
/// bound from Choir's execution contract rather than copying a backend's.
pub const max_loop_lanes: usize = @min(max_components, engine.while_values -| 2);

/// The most frames conversion holds open at once. A frame is a region it has
/// entered and not finished: the program's, a loop's attempt, a map's body, a
/// case's arm, or a closure's body at each application. A case opens both its
/// arms at once, so a program within `max_nesting_depth` that applies no
/// closure needs at most twice that less one, and this is twice it: only the
/// depth of applications can meet it.
pub const max_frames: usize = 2 * max_nesting_depth;

/// Every refusal of `signature.of`, and the conversion's own.
pub const Error = signature.Error || error{
    /// The lowering emits this mnemonic and the conversion does not carry it to
    /// the core dialects yet. Such a module still reads, verifies, and round
    /// trips; it does not execute.
    MnemonicNotCarried,
    /// Conversion takes more than `max_conversion_steps` steps.
    ConversionStepsExceeded,
    /// Conversion binds more than `max_bindings` values.
    BindingsExceeded,
    EffectfulFunction,
    /// The program's tensors need more workspace than the caller's budget.
    /// `Workspace.refused` names the bytes in use and the request.
    TensorStorageExceeded,
    /// The maps that enclose one position draw from more than
    /// `max_prefix_sums` weight tensors built outside their bodies.
    PrefixSumsExceeded,
    /// A loop's payload holds no tensor and takes more than `max_loop_lanes`
    /// lanes, so its `scf.while` would carry more values than the target
    /// emits.
    LoopLanesExceeded,
    /// Conversion holds more than `max_frames` frames open at once.
    FramesExceeded,
    /// An operation reads or answers a weight at types `weight.rule` does
    /// not cover.
    WeightRuleMissing,
    OutOfMemory,
};

/// The mnemonics this conversion carries. Every other mnemonic of the dialect
/// reads and round trips; it does not execute.
///
/// Every carried operation is total on every input of its lane types. After a
/// loop exhausts, the operations that follow it still run once, on zero lanes
/// the source would never produce, and the answer they compute is discarded;
/// it must still be computed without a trap. So `log` and `sqrt` select their
/// argument into their domain first, a division selects zero at a zero
/// divisor, the clamp selects zero below zero, and a case takes the branch
/// its tag names. A tensor index reads coordinate zero on an axis whose
/// coordinate is out of range, and reads nothing from a tensor with no
/// entries, whose entry is zero lanes. A mnemonic joins this list only with
/// that property. The list is read from `weight.Mnemonic`, whose `rule`
/// classifies each one by its operand and result types.
pub const carried_mnemonics = names: {
    const fields = @typeInfo(weight_owner.Mnemonic).@"enum".field_names;
    var names: [fields.len][]const u8 = undefined;
    for (fields, &names) |field, *name| name.* = weight_owner.Mnemonic.prefix ++ field;
    const read = names;
    break :names read;
};

/// The partial results a reduction of at least this many entries keeps. Entry
/// `i` goes to partial `i mod 8`, each partial combines its entries in order,
/// and the partials combine in the fixed tree
/// `((p0 + p1) + (p2 + p3)) + ((p4 + p5) + (p6 + p7))`. So the longest chain
/// of roundings in a sum or a product of `n` entries is `ceil(n / 8) - 1 + 3`.
/// A reduction of fewer entries is one serial chain of `n - 1`. The partials
/// are independent chains a core runs at once, and the tree is fixed by the
/// shape alone, so every call and every compile gives the same bits.
///
/// With `B` that chain, `u = 2^-53`, and `γ_k = k·u / (1 - k·u)`, a sum is
/// within `γ_B · Σ|t_i|` of the exact sum. A product is within
/// `γ_(n-1) · |p|` of the exact product: roundings in both branches of the
/// tree contribute, so its error count is the total number of multiplies,
/// not the longest chain. The bounds assume no intermediate overflow or
/// underflow:
/// an overflow ends as an infinity or a NaN, never a finite answer, and an
/// underflow inside a product can end as a finite wrong answer, for which the
/// remedy is working in log space. A maximum or minimum is the exact one, a
/// NaN entry makes it NaN, and a zero may come back as either zero.
pub const reduction_partials: u64 = 8;

/// The most prefix sums the maps enclosing one position keep at once. A map
/// builds the prefix sums of the draws in its body that read weights from
/// outside it, one per distinct weight tensor, when the walk enters it, and
/// drops them when its body ends. So this bounds, over the maps enclosing any
/// one position, the distinct outside weight tensors their bodies draw from;
/// a resampling step has one. Past it the conversion refuses with
/// `PrefixSumsExceeded`: it never falls back to summing per draw.
pub const max_prefix_sums: usize = 16;

/// How a conversion runs. Only tests change it.
pub const Options = struct {
    /// Move invariant pure work out of map bodies first, as `hoist.zig`
    /// states. Off, the program answers the same bits and may cost more.
    hoist: bool = true,
    /// How a draw finds its lane in prefix sums built in front of its map.
    categorical: Search = .guide,
    /// The checker's plan for this exact module, which a list operation
    /// needs. The plan, its policy, its descriptors and their keys, and the
    /// module are borrowed and unchanged for the whole conversion. A plan is
    /// of the IR as emitted, so it is refused together with `hoist`: hoist
    /// first, check, then convert. Without one a list operation is refused.
    lists: ?*const list_owner.Plan = null,
    /// The signature the caller qualified from `lists`' plan, given with it
    /// or not at all, borrowed and unchanged for the whole conversion. The
    /// conversion reads it in place of deriving one.
    signature: ?*const signature.Signature = null,
    /// Hold `nnreal` and `positive` lanes wide, as `weight.zig` states, or
    /// linear as before. Linear is the wide↔linear twin's other way.
    weights: weight_owner.Mode = .wide,
};

/// How a categorical draw finds its lane in prefix sums a map built once:
/// the binary search, or a scan from the guide table's entry. Both answer the
/// same lane, as `emitGuided` states. The guide table is the default: one
/// resampling step, `N` draws over `N` lanes, took 43 µs against 74 µs at
/// `N = 1,000` and 5.2 ms against 13.8 ms at `N = 100,000`, on a Ryzen 7
/// 7800X3D (the ABBA measurement among the tests). A draw whose prefix sums
/// are its own, built per entry, searches them: a table would cost more to
/// build than it saves.
pub const Search = enum { binary, guide };

/// One caller-workspace word per converted variant with positive choices or a
/// natural sum, shared by every draw, sum and iteration. Other variants
/// reserve none.
pub const max_status_words: u64 = 1;

/// The caller's workspace budget, and what the converted program needs of it.
pub const Workspace = struct {
    /// The most bytes of workspace the caller gives a call.
    budget: u64,
    /// The bytes of tensors and numerical status: every buffer's words,
    /// counted once, at eight bytes a word.
    need: u64 = 0,
    /// The buffer that did not fit: the bytes counted before it, and its own.
    refused: ?Refusal = null,
    /// One u64 status word per conversion with a positive-required draw, a
    /// `nat_add` or a `nat_floor`, not per lane or iteration, inside
    /// budget/need; the caller owns it. Its offset is in words. Other conversions reserve none.
    status: ?usize = null,

    pub const Refusal = struct { in_use: u64, request: u64 };
};

/// At most one result binding and two branch argument bindings per step, plus
/// the host argument, so the step bound refuses first and this one refuses
/// only if that invariant breaks. Captured environments retain these
/// immutable slots. So it is six per source operation, 12,289 at the bound.
/// L5 binds 421; how many the capstone binds is not measured yet.
pub const max_bindings = 3 * max_conversion_steps + 1;

const Environment = ?usize;
const Closure = struct { body: *ir.Block, environment: Environment };
/// Scalar lanes in one structured value. Products concatenate their lanes;
/// sums retain a Boolean tag followed by both payload layouts. Inactive lanes
/// are initialized, never interpreted as the active payload.
const Pack = struct { items: [max_components]*ir.Value = undefined, len: usize = 0 };
/// A value that holds a tensor, in memory: the words of `buffer` from word
/// `offset` on, laid out by its type. Building a view reads nothing.
const View = words_owner.View;
/// Prefix sums built in front of a map's loops: the weights they sum, the
/// sums, and the total.
const PrefixSum = struct {
    weights: View,
    sums: View,
    total: *ir.Value,
    guide: ?View = null,
    /// Pure validity may be hoisted; only the executing draw latches status.
    valid: ?*ir.Value = null,
};

fn categoricalPositive(op: *ir.Operation) Error!bool {
    var attrs = op.getAttrs();
    const attr = attrs.next() orelse return false;
    if (!std.mem.eql(u8, attr.name, "positive") or attrs.next() != null)
        return Error.MalformedModule;
    const value = attr.value.cast(ir.Attribute.BoolAttr) orelse return Error.MalformedModule;
    return value.getValue();
}

/// Validate every categorical dictionary, including nested unused regions.
fn positiveRequired(body: *ir.Block) Error!bool {
    var walk = signature.Walk.init(body);
    var positive = false;
    for (0..signature.Walk.max_steps) |_| {
        const reached = try walk.next() orelse break;
        switch (reached) {
            .visit => |op| if (std.mem.eql(u8, op.name.name, "church.categorical")) {
                positive = try categoricalPositive(op) or positive;
            } else if (std.mem.eql(u8, op.name.name, "church.nat_add") or
                std.mem.eql(u8, op.name.name, "church.nat_floor"))
            {
                positive = true;
            },
            .leave => {},
        }
    } else return signature.pastOperations();
    return positive;
}

/// Where a frame's result goes when it holds a tensor: its yield writes the
/// value's lanes to `to` and yields none of them.
const Store = struct { to: View, key: []const u8 };
const Value = union(enum) {
    scalar: *ir.Value,
    closure: Closure,
    pack: Pack,
    view: View,
    /// A bounded list: its live payload and length, never flattened to lanes.
    list: @import("list/emit.zig").Span,

    fn flatten(self: Value, output: *[max_components]*ir.Value) Error![]*ir.Value {
        return switch (self) {
            .scalar => |value| result: {
                output[0] = value;
                break :result output[0..1];
            },
            .pack => |pack| result: {
                std.debug.assert(pack.len <= output.len);
                @memcpy(output[0..pack.len], pack.items[0..pack.len]);
                break :result output[0..pack.len];
            },
            else => Error.ResultTypeNotCarried,
        };
    }

    fn fromLanes(values: []const *ir.Value) Error!Value {
        if (values.len > max_components) {
            return signature.refuse(Error.ValueLanesExceeded, 0, values.len);
        }
        if (values.len == 1) return .{ .scalar = values[0] };
        var pack = Pack{ .len = values.len };
        @memcpy(pack.items[0..values.len], values);
        return .{ .pack = pack };
    }
};
const Binding = struct { source: *ir.Value, value: Value, previous: Environment };
/// A loop attempt's own state: the attempt count carried into this iteration,
/// which its yield increments, the loop's bound, and whether a loop runs
/// inside the attempt.
const Attempt = struct { counter: *ir.Value, bound: i64, nested: bool = false };
/// Which of a fold step's two lambdas a frame runs: the outer one, taking
/// the element, or the one it answers, taking the accumulator. An iterate's
/// region is one frame, taking both.
const Stage = enum { none, element, accumulator, iterate };
/// Which walk over a list one `scf.while` carries.
const Walk = enum { fold, iterate };
/// The one `list_fold` or `list_iterate` whose step is being converted.
/// `remaining` is what its iteration carries on: the elements left for a
/// fold, the next element's place for an iterate. `accumulator` is what the
/// iteration started with. A list accumulator alternates between two
/// records: `to` is the one this iteration writes, and `held` says which
/// that is.
const Fold = struct {
    remaining: *ir.Value,
    accumulator: Value,
    list: ?struct { record: list_owner.Layout, to: View, held: *ir.Value } = null,
};
const Frame = struct {
    operations: ir.Block.OperationIterator,
    environment: Environment,
    destination: ?*ir.Value,
    target: *ir.Block,
    branch: bool = false,
    /// Set on a loop attempt's frame.
    attempt: ?Attempt = null,
    /// In a program with a loop, whether every loop this path has passed
    /// accepted. Null in a loop-free program, whose answer has no tag.
    live: ?*ir.Value = null,
    /// Set when the frame's result holds a tensor: where its yield writes it.
    store: ?Store = null,
    /// Set on a map body's frame: how many prefix sums were kept before the
    /// map built its own, which its yield drops.
    prefix_base: ?usize = null,
    /// Set on the frames of a fold step's two lambdas, and an iterate's region.
    fold: Stage = .none,
};

/// Compile-time closure state. A closure captures a chain head, so another
/// application cannot overwrite bindings an earlier closure retained.
const Inlining = struct {
    bindings: [max_bindings]Binding = undefined,
    count: usize = 0,
    frames: [max_frames]Frame = undefined,
    depth: usize = 0,

    fn bind(self: *Inlining, environment: *Environment, source: *ir.Value, value: Value) Error!void {
        if (self.count == self.bindings.len) {
            return signature.refuse(Error.BindingsExceeded, max_bindings, 1);
        }
        if (environment.*) |previous| std.debug.assert(previous < self.count);
        self.bindings[self.count] = .{ .source = source, .value = value, .previous = environment.* };
        environment.* = self.count;
        self.count += 1;
    }

    fn lookup(self: *const Inlining, environment: Environment, source: *ir.Value) Error!Value {
        var cursor = environment;
        for (0..self.count) |_| {
            const index = cursor orelse return Error.MalformedModule;
            const binding = self.bindings[index];
            if (binding.source == source) return binding.value;
            cursor = binding.previous;
        }
        return Error.MalformedModule;
    }

    fn operand(self: *const Inlining, environment: Environment, op: *ir.Operation, index: usize) Error!Value {
        return self.lookup(environment, op.getOperand(index) orelse return Error.MalformedModule);
    }

    fn scalar(self: *const Inlining, environment: Environment, op: *ir.Operation, index: usize) Error!*ir.Value {
        return switch (try self.operand(environment, op, index)) {
            .scalar => |value| value,
            else => Error.ResultTypeNotCarried,
        };
    }

    fn push(
        self: *Inlining,
        closure: Closure,
        argument: Value,
        destination: ?*ir.Value,
        target: *ir.Block,
        branch: bool,
        live: ?*ir.Value,
    ) Error!void {
        if (self.depth == max_frames) return pastFrames();
        if (closure.body.arguments.items.len != 1) return Error.MalformedModule;
        var environment = closure.environment;
        try self.bind(&environment, closure.body.arguments.items[0], argument);
        self.frames[self.depth] = .{
            .operations = closure.body.getOperations(),
            .environment = environment,
            .destination = destination,
            .target = target,
            .branch = branch,
            .live = live,
        };
        self.depth += 1;
    }

    /// Enter a loop's attempt region, which takes no block argument and reads
    /// the environment the loop sits in.
    fn pushAttempt(
        self: *Inlining,
        body: *ir.Block,
        environment: Environment,
        target: *ir.Block,
        counter: *ir.Value,
        bound: i64,
    ) Error!void {
        if (self.depth == max_frames) return pastFrames();
        std.debug.assert(self.depth > 0);
        if (body.arguments.items.len != 0) return Error.MalformedModule;
        self.frames[self.depth] = .{
            .operations = body.getOperations(),
            .environment = environment,
            .destination = null,
            .target = target,
            .attempt = .{ .counter = counter, .bound = bound },
            .live = self.frames[self.depth - 1].live,
        };
        self.depth += 1;
    }

    /// Enter an iterate's region at one element. The region opens with the
    /// two projections of its argument, which bind here to `element` and
    /// `state`, so the pair is never built. This is where the element's
    /// place, the walk's carried counter, would key the region's draws.
    fn pushIterate(
        self: *Inlining,
        body: *ir.Block,
        environment: Environment,
        target: *ir.Block,
        element: Value,
        state: Value,
        live: ?*ir.Value,
    ) Error!void {
        if (self.depth == max_frames) return pastFrames();
        if (body.arguments.items.len != 1) return Error.MalformedModule;
        var operations = body.getOperations();
        var bound = environment;
        for ([_][]const u8{ "church.first", "church.second" }, [_]Value{ element, state }) |name, value| {
            const op = operations.next() orelse return Error.MalformedModule;
            const pair = op.getOperand(0) orelse return Error.MalformedModule;
            if (!std.mem.eql(u8, op.name.name, name) or pair != body.arguments.items[0]) {
                return Error.MalformedModule;
            }
            try self.bind(&bound, op.getResult(0) orelse return Error.MalformedModule, value);
        }
        self.frames[self.depth] = .{
            .operations = operations,
            .environment = bound,
            .destination = null,
            .target = target,
            .live = live,
            .fold = .iterate,
        };
        self.depth += 1;
    }
};

/// Whether the type `key` holds a list.
fn listed(key: []const u8) bool {
    return std.mem.indexOf(u8, key, "list(") != null;
}

/// Whether a value of type `key` lives in memory: it holds a tensor or a list.
fn resident(key: []const u8) Error!bool {
    return listed(key) or try signature.bearing(key);
}

/// Refuse a frame opened past `max_frames`.
fn pastFrames() Error {
    return signature.refuse(Error.FramesExceeded, max_frames, 1);
}

/// The bindings and frames of the one conversion running, sized at compile
/// time. A binding is 168 bytes: its source, 8; its value, 144, whose widest
/// arm is a pack of `max_components` lane pointers and their count; and its
/// chain link, 16. So the 12,289 bindings take 2,064,552 bytes, and the 128
/// frames, which the source bound does not scale, under 32 KiB more: just
/// under 2 MiB, which does not fit in `convert`'s stack frame. The test below checks
/// this arithmetic against the constants. The source bound is 1.31 times the
/// capstone's 1,565 operations. The engine mark separately gives a 4 MiB
/// region by the doubling rule: 128 MiB for 16 programs and their shadows
/// (`runtime.Limits`). One conversion runs at a time: the
/// runtime compiles under its table mutex, and `convert` resets the counts on
/// the way in.
var inlining_storage: Inlining = undefined;

/// Fixed bindings and continuation frames owned by one conversion. Temporary
/// lane arrays and the caller's IR storage are separate from this byte count.
pub fn scratchBytes() usize {
    return @sizeOf(Inlining);
}

/// Read an operation's integer attribute. The writer always writes the ones an
/// operation's kind names, so a missing one means the module is not ours.
fn integerAttribute(op: *ir.Operation, name: []const u8) Error!i64 {
    const attr = op.getAttrAs(ir.Attribute.IntegerAttr, name) orelse
        return Error.MalformedModule;
    return attr.getValue();
}

/// The value of a real literal, the double the writer rounded it to.
fn realValue(op: *ir.Operation) Error!f64 {
    const attr = op.getAttrAs(ir.Attribute.FloatAttr, "value") orelse
        return Error.MalformedModule;
    if (attr.width != 64) return Error.MalformedModule;
    return attr.getValue();
}

fn zeroLane(ctx: *ir.Context, target: *ir.Block, kind: Lane, bit: bool) Error!*ir.Value {
    const typ = try nativeType(ctx, kind);
    const op = switch (kind) {
        .boolean => (ArithDialect.ConstantOp.createBool(ctx, .unknown, bit) catch return Error.OutOfMemory).op,
        .natural, .exponent => (ArithDialect.ConstantOp.createInt(ctx, .unknown, typ, 0) catch return Error.OutOfMemory).op,
        .real => (ArithDialect.ConstantOp.createFloat(ctx, .unknown, typ, 0) catch return Error.OutOfMemory).op,
    };
    target.addOperation(op) catch return Error.OutOfMemory;
    return op.getResult(0).?;
}

/// The operations `block` holds. A weight helper's block nests no region.
fn operationsIn(block: *ir.Block) usize {
    var count: usize = 0;
    var operations = block.getOperations();
    while (operations.next()) |_| count += 1;
    return count;
}

fn nativeType(ctx: *ir.Context, result: Lane) Error!ir.Type {
    return ArithDialect.getScalarType(ctx, switch (result) {
        .boolean => .bool,
        .natural => .u64,
        .real => .f64,
        .exponent => .i64,
    }) catch Error.OutOfMemory;
}

const Binary = enum { add, mul, sub, div };

fn binary(name: []const u8) ?Binary {
    const names = .{
        .{ "church.real_add", Binary.add }, .{ "church.nnreal_add", Binary.add },
        .{ "church.real_mul", Binary.mul }, .{ "church.nnreal_mul", Binary.mul },
        .{ "church.real_sub", Binary.sub }, .{ "church.real_div", Binary.div },
    };
    inline for (names) |item| {
        if (std.mem.eql(u8, name, item[0])) return item[1];
    }
    return null;
}

const Analytic = enum { exp, log, log1p, sin, cos, sqrt, pi };

fn analytic(name: []const u8) ?Analytic {
    const names = .{
        .{ "church.real_exp", Analytic.exp },
        .{ "church.real_log", Analytic.log },
        .{ "church.real_log1p", Analytic.log1p },
        .{ "church.real_sin", Analytic.sin },
        .{ "church.real_cos", Analytic.cos },
        .{ "church.real_sqrt", Analytic.sqrt },
        .{ "church.real_pi", Analytic.pi },
    };
    inline for (names) |item| {
        if (std.mem.eql(u8, name, item[0])) return item[1];
    }
    return null;
}

/// Guard the domain before applying log, log1p or sqrt, then use the source's
/// zero extension outside that domain: `x > 0`, or `x > -1` for log1p, whose
/// operand is replaced by zero outside it. Each source call emits at most six
/// core ops.
/// exp, sin and cos are total, so each is its one core op, unguarded.
/// π is the constant function, so it ignores its operand and is one constant.
fn analyticOp(ctx: *ir.Context, entry: *ir.Block, kind: Analytic, value: *ir.Value) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    const real = ArithDialect.getScalarType(ctx, .f64) catch return Error.OutOfMemory;
    if (!value.type.eql(real)) return Error.MalformedModule;
    switch (kind) {
        .exp => return (ArithDialect.ExpOp.create(ctx, loc, value) catch return Error.OutOfMemory).op,
        .sin => return (ArithDialect.SinOp.create(ctx, loc, value) catch return Error.OutOfMemory).op,
        .cos => return (ArithDialect.CosOp.create(ctx, loc, value) catch return Error.OutOfMemory).op,
        .log, .log1p, .sqrt, .pi => {},
    }
    if (kind == .pi) {
        return (ArithDialect.ConstantOp.createFloat(ctx, loc, real, std.math.pi) catch
            return Error.OutOfMemory).op;
    }
    const zero = ArithDialect.ConstantOp.createFloat(ctx, loc, real, 0) catch return Error.OutOfMemory;
    entry.addOperation(zero.op) catch return Error.OutOfMemory;
    const shifted = kind == .log1p;
    const edge = ArithDialect.ConstantOp.createFloat(ctx, loc, real, if (shifted) -1 else 1) catch
        return Error.OutOfMemory;
    entry.addOperation(edge.op) catch return Error.OutOfMemory;
    const bound = if (shifted) edge.getResult() else zero.getResult();
    const inside = if (shifted) zero.getResult() else edge.getResult();
    const positive = ArithDialect.CmpOp.create(ctx, loc, .lt, bound, value) catch
        return Error.OutOfMemory;
    entry.addOperation(positive.op) catch return Error.OutOfMemory;
    const safe = ArithDialect.SelectOp.create(ctx, loc, positive.getResult(), value, inside) catch
        return Error.OutOfMemory;
    entry.addOperation(safe.op) catch return Error.OutOfMemory;
    const computed = switch (kind) {
        .exp, .sin, .cos, .pi => unreachable,
        .log => (ArithDialect.LogOp.create(ctx, loc, safe.getResult()) catch return Error.OutOfMemory).op,
        .log1p => (ArithDialect.Log1pOp.create(ctx, loc, safe.getResult()) catch return Error.OutOfMemory).op,
        .sqrt => (ArithDialect.SqrtOp.create(ctx, loc, safe.getResult()) catch return Error.OutOfMemory).op,
    };
    entry.addOperation(computed) catch return Error.OutOfMemory;
    const selected = ArithDialect.SelectOp.create(
        ctx,
        loc,
        positive.getResult(),
        computed.getResult(0).?,
        zero.getResult(),
    ) catch return Error.OutOfMemory;
    return selected.op;
}

/// The count a loop starts from: zero on a live path, `bound` on a dead one.
fn firstAttempt(ctx: *ir.Context, target: *ir.Block, live: *ir.Value, bound: i64) Error!*ir.Value {
    const loc = ir.Location.getUnknown();
    const natural = try nativeType(ctx, .natural);
    const zero = ArithDialect.ConstantOp.createInt(ctx, loc, natural, 0) catch
        return Error.OutOfMemory;
    target.addOperation(zero.op) catch return Error.OutOfMemory;
    const spent = ArithDialect.ConstantOp.createInt(ctx, loc, natural, bound) catch
        return Error.OutOfMemory;
    target.addOperation(spent.op) catch return Error.OutOfMemory;
    const first = ArithDialect.SelectOp.create(
        ctx,
        loc,
        live,
        zero.getResult(),
        spent.getResult(),
    ) catch return Error.OutOfMemory;
    target.addOperation(first.op) catch return Error.OutOfMemory;
    return first.getResult();
}

/// The loop's before region: continue while nothing is accepted and fewer
/// than `bound` attempts have run, carrying every value on.
fn emitLoopCondition(ctx: *ir.Context, before: *ir.Block, bound: i64, count: usize) Error!void {
    const loc = ir.Location.getUnknown();
    const carried = before.arguments.items;
    if (carried.len != count) return Error.MalformedModule;
    const natural = try nativeType(ctx, .natural);
    const limit = ArithDialect.ConstantOp.createInt(ctx, loc, natural, bound) catch
        return Error.OutOfMemory;
    before.addOperation(limit.op) catch return Error.OutOfMemory;
    const below = ArithDialect.CmpOp.create(ctx, loc, .lt, carried[0], limit.getResult()) catch
        return Error.OutOfMemory;
    before.addOperation(below.op) catch return Error.OutOfMemory;
    const stop = ArithDialect.ConstantOp.createBool(ctx, loc, false) catch return Error.OutOfMemory;
    before.addOperation(stop.op) catch return Error.OutOfMemory;
    const running = ArithDialect.SelectOp.create(
        ctx,
        loc,
        carried[1],
        stop.getResult(),
        below.getResult(),
    ) catch
        return Error.OutOfMemory;
    before.addOperation(running.op) catch return Error.OutOfMemory;
    const condition = ScfDialect.ConditionOp.create(ctx, loc, running.getResult(), carried) catch
        return Error.OutOfMemory;
    before.addOperation(condition.op) catch return Error.OutOfMemory;
}

/// End one loop attempt: count it and carry its tag and payload to the next
/// check. The attempt yields `sum(unit, payload)`, whose lanes are the tag and
/// the payload, because the unit side has none.
fn emitAttemptYield(
    ctx: *ir.Context,
    target: *ir.Block,
    attempt: Attempt,
    live: *ir.Value,
    value: Value,
) Error!void {
    const loc = ir.Location.getUnknown();
    var lanes: [max_components + 1]*ir.Value = undefined;
    const outcome = try value.flatten(lanes[1..][0..max_components]);
    const tag = try nativeType(ctx, .boolean);
    if (outcome.len == 0 or !outcome[0].type.eql(tag)) return Error.MalformedModule;
    const natural = try nativeType(ctx, .natural);
    const one = ArithDialect.ConstantOp.createInt(ctx, loc, natural, 1) catch
        return Error.OutOfMemory;
    target.addOperation(one.op) catch return Error.OutOfMemory;
    const next = ArithDialect.AddOp.create(ctx, loc, attempt.counter, one.getResult()) catch
        return Error.OutOfMemory;
    target.addOperation(next.op) catch return Error.OutOfMemory;
    lanes[0], lanes[1] = try loseExhausted(ctx, target, attempt, live, next.getResult(), lanes[1]);
    const yielded = ScfDialect.YieldOp.create(ctx, loc, lanes[0 .. 1 + outcome.len]) catch
        return Error.OutOfMemory;
    target.addOperation(yielded.op) catch return Error.OutOfMemory;
}

/// The count and tag an attempt ends with, from the count past this attempt
/// and the attempt's own tag. In an attempt that holds a loop, `live` is false
/// where that loop exhausted. Such an attempt is lost, not rejected: its tag is
/// false and the count is `bound`, so the outer loop runs no further attempt
/// and the program answers exhausted. Retrying it would condition the attempt
/// on its inner loop finishing, which is another law.
fn loseExhausted(
    ctx: *ir.Context,
    target: *ir.Block,
    attempt: Attempt,
    live: *ir.Value,
    next: *ir.Value,
    tag: *ir.Value,
) Error!struct { *ir.Value, *ir.Value } {
    if (!attempt.nested) return .{ next, tag };
    const loc = ir.Location.getUnknown();
    const natural = try nativeType(ctx, .natural);
    const spent = ArithDialect.ConstantOp.createInt(ctx, loc, natural, attempt.bound) catch
        return Error.OutOfMemory;
    target.addOperation(spent.op) catch return Error.OutOfMemory;
    const count = ArithDialect.SelectOp.create(ctx, loc, live, next, spent.getResult()) catch
        return Error.OutOfMemory;
    target.addOperation(count.op) catch return Error.OutOfMemory;
    const lost = ArithDialect.ConstantOp.createBool(ctx, loc, false) catch return Error.OutOfMemory;
    target.addOperation(lost.op) catch return Error.OutOfMemory;
    const accepted = ArithDialect.SelectOp.create(ctx, loc, live, tag, lost.getResult()) catch
        return Error.OutOfMemory;
    target.addOperation(accepted.op) catch return Error.OutOfMemory;
    return .{ count.getResult(), accepted.getResult() };
}

/// End a case branch: yield its lanes, then its `live` in a program with a loop.
fn emitBranchYield(ctx: *ir.Context, target: *ir.Block, value: Value, live: ?*ir.Value) Error!void {
    var lanes: [max_components + 1]*ir.Value = undefined;
    const payload = try value.flatten(lanes[0..max_components]);
    var count = payload.len;
    if (live) |tag| {
        lanes[count] = tag;
        count += 1;
    }
    const yielded = ScfDialect.YieldOp.create(ctx, ir.Location.getUnknown(), lanes[0..count]) catch
        return Error.OutOfMemory;
    target.addOperation(yielded.op) catch return Error.OutOfMemory;
}

/// Replace each lane with itself where `live` holds and zero elsewhere.
fn guardLanes(ctx: *ir.Context, target: *ir.Block, live: *ir.Value, lanes: []*ir.Value) Error!void {
    const loc = ir.Location.getUnknown();
    for (lanes) |*lane| {
        const kind: Lane = for ([_]Lane{ .boolean, .natural, .real, .exponent }) |candidate| {
            if (lane.*.type.eql(try nativeType(ctx, candidate))) break candidate;
        } else return Error.MalformedModule;
        const zero = try zeroLane(ctx, target, kind, false);
        const guarded = ArithDialect.SelectOp.create(ctx, loc, live, lane.*, zero) catch
            return Error.OutOfMemory;
        target.addOperation(guarded.op) catch return Error.OutOfMemory;
        lane.* = guarded.getResult();
    }
}

/// A lambda binds a closure over the environment it is built in.
fn emitLam(inlining: *Inlining, frame: *Frame, op: *ir.Operation) Error!void {
    const region = op.getRegion(0) orelse return Error.MalformedModule;
    if (!region.hasOneBlock() or op.getRegion(1) != null) return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try inlining.bind(&frame.environment, result, .{ .closure = .{
        .body = region.getEntryBlock() orelse return Error.MalformedModule,
        .environment = frame.environment,
    } });
}

/// An application inlines its closure's body into the caller's block, and the
/// body's yield binds the application's result in the caller's frame.
fn emitApp(inlining: *Inlining, frame: *Frame, op: *ir.Operation) Error!void {
    const closure = switch (try inlining.operand(frame.environment, op, 0)) {
        .closure => |value| value,
        else => return Error.MalformedModule,
    };
    const argument = try inlining.operand(frame.environment, op, 1);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try inlining.push(closure, argument, result, frame.target, false, frame.live);
}

/// The clamp at zero: the value where it is above positive zero, and positive
/// zero otherwise. The comparison is the ordered `lt`, false on NaN, so a NaN
/// and a negative zero both clamp to positive zero. The clamp is written as a
/// comparison and a selection rather than `arith.max`, whose result on a NaN
/// or on zeros of two signs arith leaves to each target.
fn emitClamp(
    ctx: *ir.Context,
    target: *ir.Block,
    real: ir.Type,
    value: *ir.Value,
) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    const zero = ArithDialect.ConstantOp.createFloat(ctx, loc, real, 0) catch
        return Error.OutOfMemory;
    const positive = ArithDialect.CmpOp.create(ctx, loc, .lt, try place(target, zero.op), value) catch
        return Error.OutOfMemory;
    const clamped = ArithDialect.SelectOp.create(
        ctx,
        loc,
        try place(target, positive.op),
        value,
        zero.op.getResult(0).?,
    ) catch return Error.OutOfMemory;
    return clamped.op;
}

/// Whether `name` is either of two mnemonics that share a conversion.
fn either(name: []const u8, first: []const u8, second: []const u8) bool {
    return std.mem.eql(u8, name, first) or std.mem.eql(u8, name, second);
}

/// The arithmetic operation for a binary mnemonic, before any guard.
fn binaryOp(ctx: *ir.Context, kind: Binary, left: *ir.Value, right: *ir.Value) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    return switch (kind) {
        .add => (ArithDialect.AddOp.create(ctx, loc, left, right) catch
            return Error.OutOfMemory).op,
        .mul => (ArithDialect.MulOp.create(ctx, loc, left, right) catch
            return Error.OutOfMemory).op,
        .sub => (ArithDialect.SubOp.create(ctx, loc, left, right) catch
            return Error.OutOfMemory).op,
        .div => (ArithDialect.DivOp.create(ctx, loc, left, right) catch
            return Error.OutOfMemory).op,
    };
}

const place = Words.place;

/// End a loop body, carrying `values` to the next iteration.
fn endLoop(ctx: *ir.Context, body: *ir.Block, values: []const *ir.Value) Error!void {
    const yielded = ScfDialect.YieldOp.create(ctx, ir.Location.getUnknown(), values) catch
        return Error.OutOfMemory;
    body.addOperation(yielded.op) catch return Error.OutOfMemory;
}

/// The operations a tensor reduction combines entries with.
const Reduction = enum { sum, prod, max, min };

fn reduction(name: []const u8) ?Reduction {
    const names = .{
        .{ "church.reduce_sum", Reduction.sum }, .{ "church.reduce_prod", Reduction.prod },
        .{ "church.reduce_max", Reduction.max }, .{ "church.reduce_min", Reduction.min },
    };
    inline for (names) |item| {
        if (std.mem.eql(u8, name, item[0])) return item[1];
    }
    return null;
}

/// The loops of a `tabulate` or a `vmap`, as far as its innermost body: the
/// entry's row-major position, its coordinates as naturals, and the `live` the
/// body starts from.
const Nest = struct {
    body: *ir.Block,
    position: *ir.Value,
    coordinates: [signature.max_rank]*ir.Value = undefined,
    live: ?*ir.Value,
};

/// One conversion's walk: the function being built, the signature it is built
/// to, and the frames and flags the walk reads between source operations.
const Conversion = struct {
    ctx: *ir.Context,
    /// The converted module's block, where the uniform's declaration goes.
    module: *ir.Block,
    entry: *ir.Block,
    signature: signature.Signature,
    /// The function's three buffers: the argument's words in, the answer's
    /// out, and the workspace its tensors live in.
    input: *ir.Value,
    output: *ir.Value,
    work: *ir.Value,
    /// The caller's budget, and the need counted so far.
    workspace: *Workspace,
    /// The argument's lanes, loaded from `input` where the function starts,
    /// or a view of `input` when the argument holds a tensor.
    argument: Value = undefined,
    real: ir.Type,
    natural: ir.Type,
    index: ir.Type,
    inlining: *Inlining,
    literals: signature.LiteralUse = .{},
    declared_uniform: bool = false,
    applied_entry: bool = false,
    /// The prefix sums the maps on the stack built, innermost last.
    prefix_sums: [max_prefix_sums]PrefixSum = undefined,
    prefix_count: usize = 0,
    /// How draws search the prefix sums a map built.
    search: Search = .binary,
    lists: ?*const list_owner.Plan = null,
    weights: weight_owner.Mode = .wide,
    /// The exponent lanes of the newest pairs in linear form. A pair not
    /// found is joined by `materialize`, which is right for either form, so
    /// the ring only saves calls. The walk erases no operation, so a noted
    /// lane names one value for the whole conversion.
    linear_exponents: [linear_notes]*ir.Value = undefined,
    linear_written: usize = 0,
    /// The weight helpers the module defines, and the workspace word where
    /// a helper that answers a pair writes its exponent.
    helpers: std.EnumSet(weight_owner.Helper) = .empty,
    weight_slot: ?struct { word: u64, index: *ir.Value } = null,
    /// The fold whose step is open. A fold or an iterate reached before it
    /// closes is one inside a fold's step, which is refused.
    fold: ?Fold = null,
    /// The iterate whose region is open. A fold reached in it is converted,
    /// and an iterate is refused.
    iterate: ?Fold = null,

    /// Start the walk at the program's block. The argument's lanes are loaded
    /// first, and an entry region's argument is bound to them.
    fn enter(self: *Conversion, body: *ir.Block) Error!void {
        const inlining = self.inlining;
        std.debug.assert(inlining.depth == 0);
        inlining.frames[0] = .{
            .operations = body.getOperations(),
            .environment = null,
            .destination = null,
            .target = self.entry,
        };
        inlining.depth = 1;
        if (self.signature.looped) {
            inlining.frames[0].live = try zeroLane(self.ctx, self.entry, .boolean, true);
        }
        const key = self.signature.argument_key;
        if (listed(key) or self.signature.arguments.bearing()) {
            const start = try self.indexConstant(self.entry, 0);
            const whole: View = .{ .buffer = self.input, .offset = start };
            // An argument that holds a list is read where it lies: the
            // caller admitted every active length before the call.
            self.argument = .{ .view = whole };
            if (listed(key)) self.argument = try self.read(self.entry, whole, key);
        } else {
            const flat = try self.signature.arguments.flat();
            var lanes: [max_components]*ir.Value = undefined;
            for (flat.slice(), lanes[0..flat.len], 0..) |kind, *lane, position| {
                lane.* = try self.loadLane(position, kind);
            }
            self.argument = try self.widen(self.entry, key, lanes[0..flat.len]);
        }
        if (body.arguments.items.len != 1) return;
        try inlining.bind(&inlining.frames[0].environment, body.arguments.items[0], self.argument);
    }

    fn words(self: *const Conversion) Words {
        return .{ .ctx = self.ctx, .natural = self.natural, .index = self.index };
    }

    /// A constant of the index type, a word position in a buffer.
    fn indexConstant(self: *Conversion, target: *ir.Block, position: u64) Error!*ir.Value {
        return self.words().constant(target, self.index, position);
    }

    /// A natural constant.
    fn naturalConstant(self: *Conversion, target: *ir.Block, value: u64) Error!*ir.Value {
        return self.words().constant(target, self.natural, value);
    }

    /// A real constant.
    fn realConstant(self: *Conversion, target: *ir.Block, value: f64) Error!*ir.Value {
        const constant = ArithDialect.ConstantOp.createFloat(
            self.ctx,
            ir.Location.getUnknown(),
            self.real,
            value,
        ) catch
            return Error.OutOfMemory;
        return place(target, constant.op);
    }

    /// The sum of two indexes.
    fn indexSum(
        self: *Conversion,
        target: *ir.Block,
        left: *ir.Value,
        right: *ir.Value,
    ) Error!*ir.Value {
        return self.words().sum(target, left, right);
    }

    /// An index `lanes` words on from `base`.
    fn shifted(self: *Conversion, target: *ir.Block, base: *ir.Value, lanes: u64) Error!*ir.Value {
        if (lanes == 0) return base;
        return self.indexSum(target, base, try self.indexConstant(target, lanes));
    }

    /// An index times a constant factor.
    fn scaled(self: *Conversion, target: *ir.Block, value: *ir.Value, factor: u64) Error!*ir.Value {
        if (factor == 1) return value;
        const constant = try self.indexConstant(target, factor);
        const product = ArithDialect.MulOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            value,
            constant,
        ) catch
            return Error.OutOfMemory;
        return place(target, product.op);
    }

    /// The view `lanes` words on from `view`.
    fn at(self: *Conversion, target: *ir.Block, view: View, lanes: u64) Error!View {
        return .{ .buffer = view.buffer, .offset = try self.shifted(target, view.offset, lanes) };
    }

    fn loadWord(
        self: *Conversion,
        target: *ir.Block,
        buffer: *ir.Value,
        index: *ir.Value,
    ) Error!*ir.Value {
        return self.words().load(target, .{ .buffer = buffer, .offset = index });
    }

    fn storeWord(
        self: *Conversion,
        target: *ir.Block,
        word: *ir.Value,
        buffer: *ir.Value,
        index: *ir.Value,
    ) Error!void {
        return self.words().store(target, word, .{ .buffer = buffer, .offset = index });
    }

    /// A word as a lane of `kind`: a natural as the word, a real as its bits,
    /// and a Boolean as whether it is nonzero. The caller refuses a Boolean
    /// argument word other than zero or one before the call.
    fn laneOf(self: *Conversion, target: *ir.Block, word: *ir.Value, kind: Kind) Error!*ir.Value {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const op = switch (kind) {
            .natural => return word,
            .real => (ArithDialect.BitcastOp.create(ctx, loc, word, self.real) catch
                return Error.OutOfMemory).op,
            .boolean => compare: {
                const zero = try zeroLane(ctx, target, .natural, false);
                break :compare (ArithDialect.CmpOp.create(ctx, loc, .ne, word, zero) catch
                    return Error.OutOfMemory).op;
            },
        };
        return place(target, op);
    }

    /// Load word `position` of `input` as a lane of `kind`.
    fn loadLane(self: *Conversion, position: u64, kind: Kind) Error!*ir.Value {
        const target = self.entry;
        const index = try self.indexConstant(target, position);
        return self.laneOf(target, try self.loadWord(target, self.input, index), kind);
    }

    /// A lane of `kind` as the word memory holds: a natural as itself, a real
    /// as its bits, and a Boolean as zero or one.
    fn wordOf(self: *Conversion, target: *ir.Block, lane: *ir.Value, kind: Kind) Error!*ir.Value {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const op = switch (kind) {
            .natural => return lane,
            .real => (ArithDialect.BitcastOp.create(ctx, loc, lane, self.natural) catch
                return Error.OutOfMemory).op,
            .boolean => widen: {
                const one = ArithDialect.ConstantOp.createInt(ctx, loc, self.natural, 1) catch
                    return Error.OutOfMemory;
                target.addOperation(one.op) catch return Error.OutOfMemory;
                const zero = try zeroLane(ctx, target, .natural, false);
                break :widen (ArithDialect.SelectOp.create(ctx, loc, lane, one.getResult(), zero) catch
                    return Error.OutOfMemory).op;
            },
        };
        return place(target, op);
    }

    /// Words for one value of type `key` at the next static offset of the
    /// workspace. Refused past the caller's budget, naming the bytes counted
    /// before this buffer and its own.
    fn allocate(self: *Conversion, target: *ir.Block, key: []const u8) Error!View {
        return self.allocateLanes(target, try self.widthOf(key));
    }

    /// The words a value of type `key` takes. A list takes the record the
    /// plan retained for it, a product or a sum that holds one is its parts
    /// in the wire order, and a tensor of them is its entries in row-major
    /// order.
    fn widthOf(self: *const Conversion, key: []const u8) Error!u64 {
        if (!listed(key)) return signature.lanesOf(key);
        if (std.mem.startsWith(u8, key, "list(")) return (try self.recordOf(key)).lanes;
        if (try signature.tensorOf(key)) |tensor| {
            return signature.product(tensor.shape.entries(), try self.widthOf(tensor.element));
        }
        const sum = std.mem.startsWith(u8, key, "sum(");
        if (!sum and !std.mem.startsWith(u8, key, "product(")) return Error.ResultTypeNotCarried;
        const parts = try signature.splitType(key, if (sum) "sum(" else "product(");
        return signature.total(@intFromBool(sum), try signature.total(
            try self.widthOf(parts[0]),
            try self.widthOf(parts[1]),
        ));
    }

    /// Write a value whose type holds a list to its words at `to`, which
    /// overlap none of its own. A list moves its header and live payload. A
    /// sum moves its tag and the side the tag selects, inside a branch, so
    /// the other side's words are neither read nor written.
    fn writeListed(
        self: *Conversion,
        target: *ir.Block,
        value: Value,
        key: []const u8,
        to: View,
    ) Error!void {
        if (std.mem.startsWith(u8, key, "list(")) {
            if (value != .list) return Error.MalformedModule;
            const emit: list_owner.Emit = .{ .words = self.words() };
            return emit.materialize(target, try self.recordOf(key), value.list, to);
        }
        const from = try viewOf(value);
        const sum = std.mem.startsWith(u8, key, "sum(");
        if (!sum and !std.mem.startsWith(u8, key, "product(")) return Error.ResultTypeNotCarried;
        const parts = try signature.splitType(key, if (sum) "sum(" else "product(");
        const left = try self.widthOf(parts[0]);
        if (!sum) {
            try self.write(target, try self.read(target, from, parts[0]), parts[0], to);
            const second = try self.read(target, try self.at(target, from, left), parts[1]);
            return self.write(target, second, parts[1], try self.at(target, to, left));
        }
        const tag = try self.loadWord(target, from.buffer, from.offset);
        try self.storeWord(target, tag, to.buffer, to.offset);
        const branch = ScfDialect.IfOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            try self.laneOf(target, tag, .boolean),
            &.{},
        ) catch return Error.OutOfMemory;
        target.addOperation(branch.op) catch return Error.OutOfMemory;
        for (parts, 0..) |part, side| {
            const arm = if (side == 0) branch.getElseBlock().? else branch.getThenBlock();
            const offset = if (side == 0) 1 else 1 + left;
            const held = try self.read(arm, try self.at(arm, from, offset), part);
            try self.write(arm, held, part, try self.at(arm, to, offset));
            try endLoop(self.ctx, arm, &.{});
        }
    }

    /// `lanes` words at the next static offset of the workspace, refused as
    /// `allocate` refuses.
    fn allocateLanes(self: *Conversion, target: *ir.Block, lanes: u64) Error!View {
        const request = try signature.bytesOf(lanes);
        const in_use = self.workspace.need;
        const after = try signature.total(in_use, request);
        if (after > self.workspace.budget) {
            self.workspace.refused = .{ .in_use = in_use, .request = request };
            return Error.TensorStorageExceeded;
        }
        self.workspace.need = after;
        return .{ .buffer = self.work, .offset = try self.indexConstant(
            target,
            in_use / @sizeOf(u64),
        ) };
    }

    /// One `scf.for` of `count` iterations over an index, carrying `carried`.
    fn forLoop(
        self: *Conversion,
        target: *ir.Block,
        count: u64,
        carried: []const *ir.Value,
    ) Error!ScfDialect.ForOp {
        var types: [reduction_partials]ir.Type = undefined;
        std.debug.assert(carried.len <= types.len);
        for (carried, types[0..carried.len]) |value, *typ| typ.* = value.type;
        const lower = try self.indexConstant(target, 0);
        const upper = try self.indexConstant(target, count);
        const one = try self.indexConstant(target, 1);
        const loop = ScfDialect.ForOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            lower,
            upper,
            one,
            carried,
            types[0..carried.len],
        ) catch return Error.OutOfMemory;
        target.addOperation(loop.op) catch return Error.OutOfMemory;
        return loop;
    }

    /// Copy `count` words from `from` to `to` in one loop, so the code does not
    /// grow with the count. Given `live`, a word is copied where it holds and
    /// is zero elsewhere.
    fn copy(
        self: *Conversion,
        target: *ir.Block,
        from: View,
        to: View,
        count: u64,
        live: ?*ir.Value,
    ) Error!void {
        if (count == 0) return;
        const loop = try self.forLoop(target, count, &.{});
        const body = loop.getBodyBlock();
        const iteration = loop.getInductionVar();
        var word = try self.loadWord(
            body,
            from.buffer,
            try self.indexSum(body, from.offset, iteration),
        );
        if (live) |holds| {
            const zero = try zeroLane(self.ctx, body, .natural, false);
            const guarded = ArithDialect.SelectOp.create(
                self.ctx,
                ir.Location.getUnknown(),
                holds,
                word,
                zero,
            ) catch
                return Error.OutOfMemory;
            word = try place(body, guarded.op);
        }
        try self.storeWord(body, word, to.buffer, try self.indexSum(body, to.offset, iteration));
        try endLoop(self.ctx, body, &.{});
    }

    /// Zero `count` words at `to` in one loop.
    fn clear(self: *Conversion, target: *ir.Block, to: View, count: u64) Error!void {
        if (count == 0) return;
        const loop = try self.forLoop(target, count, &.{});
        const body = loop.getBodyBlock();
        const zero = try zeroLane(self.ctx, body, .natural, false);
        try self.storeWord(
            body,
            zero,
            to.buffer,
            try self.indexSum(body, to.offset, loop.getInductionVar()),
        );
        try endLoop(self.ctx, body, &.{});
    }

    /// The value of type `key` whose lanes are at `from`: a view when it holds
    /// a tensor, and its lanes loaded otherwise.
    fn read(self: *Conversion, target: *ir.Block, from: View, key: []const u8) Error!Value {
        if (std.mem.startsWith(u8, key, "list(")) {
            const emit: list_owner.Emit = .{ .words = self.words() };
            return .{ .list = try emit.span(target, from) };
        }
        if (listed(key)) return .{ .view = from };
        const layout = try signature.layoutOf(key);
        if (layout.bearing()) return .{ .view = from };
        const flat = try layout.flat();
        var lanes: [max_components]*ir.Value = undefined;
        for (flat.slice(), lanes[0..flat.len], 0..) |kind, *lane, position| {
            const index = try self.shifted(target, from.offset, position);
            lane.* = try self.laneOf(target, try self.loadWord(target, from.buffer, index), kind);
        }
        return self.widen(target, key, lanes[0..flat.len]);
    }

    /// Write a value of type `key` to its words at `to`.
    fn write(
        self: *Conversion,
        target: *ir.Block,
        value: Value,
        key: []const u8,
        to: View,
    ) Error!void {
        if (listed(key)) return self.writeListed(target, value, key, to);
        const layout = try signature.layoutOf(key);
        switch (value) {
            .view => |from| return self.copy(target, from, to, layout.lanes, null),
            else => if (layout.bearing()) return Error.MalformedModule,
        }
        const flat = try layout.flat();
        var storage: [max_components]*ir.Value = undefined;
        var joined: [max_components]*ir.Value = undefined;
        const lanes = try self.narrow(target, key, try value.flatten(&storage), &joined);
        if (lanes.len != flat.len) return Error.MalformedModule;
        for (lanes, flat.slice(), 0..) |lane, kind, position| {
            if (!lane.type.eql(try nativeType(self.ctx, Lane.of(kind)))) return Error.MalformedModule;
            const word = try self.wordOf(target, lane, kind);
            try self.storeWord(
                target,
                word,
                to.buffer,
                try self.shifted(target, to.offset, position),
            );
        }
    }

    /// The zero value of type `key`: zero lanes, or zeroed words when it holds
    /// a tensor.
    fn zeroValue(self: *Conversion, target: *ir.Block, key: []const u8) Error!Value {
        const layout = try signature.layoutOf(key);
        if (layout.bearing()) {
            const to = try self.allocate(target, key);
            try self.clear(target, to, layout.lanes);
            return .{ .view = to };
        }
        const flat = try weight_owner.Flat.of(key, self.weights);
        var lanes: [max_components]*ir.Value = undefined;
        for (
            flat.slice(),
            lanes[0..flat.len],
        ) |kind, *lane| lane.* = try zeroLane(self.ctx, target, kind, false);
        return Value.fromLanes(lanes[0..flat.len]);
    }

    fn viewOf(value: Value) Error!View {
        return switch (value) {
            .view => |found| found,
            else => Error.MalformedModule,
        };
    }

    /// A pair holding a tensor is its left lanes, then its right lanes, in
    /// its own buffer.
    fn emitPair(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const inlining = self.inlining;
        const target = frame.target;
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(result);
        const first = try inlining.operand(frame.environment, op, 0);
        const second = try inlining.operand(frame.environment, op, 1);
        if (try resident(key)) {
            const parts = try signature.splitType(key, "product(");
            const to = try self.allocate(target, key);
            try self.write(target, first, parts[0], to);
            try self.write(
                target,
                second,
                parts[1],
                try self.at(target, to, try self.widthOf(parts[0])),
            );
            return inlining.bind(&frame.environment, result, .{ .view = to });
        }
        var lanes: [max_components]*ir.Value = undefined;
        var right_lanes: [max_components]*ir.Value = undefined;
        const left = try first.flatten(&lanes);
        const right = try second.flatten(&right_lanes);
        const count = left.len + right.len;
        if (count > max_components) return signature.refuse(Error.ValueLanesExceeded, 0, count);
        @memcpy(lanes[left.len..][0..right.len], right);
        try inlining.bind(
            &frame.environment,
            result,
            try Value.fromLanes(lanes[0 .. left.len + right.len]),
        );
    }

    /// A projection of a pair in memory is a view of its part, or the part's
    /// lanes loaded when the part holds no tensor.
    fn emitProjection(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const operand = op.getOperand(0) orelse return Error.MalformedModule;
        const parts = try signature.splitType(try signature.keyOf(operand), "product(");
        const first = std.mem.eql(u8, op.name.name, "church.first");
        const value = try self.inlining.operand(frame.environment, op, 0);
        const projected = switch (value) {
            .view => |whole| part: {
                const offset: u64 = if (first) 0 else try self.widthOf(parts[0]);
                const from = try self.at(frame.target, whole, offset);
                break :part try self.read(frame.target, from, parts[if (first) 0 else 1]);
            },
            else => part: {
                const left = try weight_owner.Flat.of(parts[0], self.weights);
                const right = try weight_owner.Flat.of(parts[1], self.weights);
                var storage: [max_components]*ir.Value = undefined;
                const lanes = try value.flatten(&storage);
                if (lanes.len != left.len + right.len) return Error.MalformedModule;
                const held = if (first) lanes[0..left.len] else lanes[left.len..];
                break :part try Value.fromLanes(held);
            },
        };
        const result = op.getResult(0) orelse return Error.MalformedModule;
        try self.inlining.bind(&frame.environment, result, projected);
    }

    /// An injection is a tag, the held side's lanes, and zeros for the other
    /// side's, as scalars or in its own buffer.
    fn emitInjection(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const ctx = self.ctx;
        const target = frame.target;
        const is_right = std.mem.eql(u8, op.name.name, "church.inr");
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(result);
        const parts = try signature.splitType(key, "sum(");
        const payload = try self.inlining.operand(frame.environment, op, 0);
        if (try resident(key)) {
            const to = try self.allocate(target, key);
            const left = try self.widthOf(parts[0]);
            const right = try self.widthOf(parts[1]);
            try self.storeWord(
                target,
                try self.naturalConstant(target, @intFromBool(is_right)),
                to.buffer,
                to.offset,
            );
            const held = try self.at(target, to, if (is_right) 1 + left else 1);
            try self.write(target, payload, parts[if (is_right) 1 else 0], held);
            // A sum that holds a list leaves the other side's words untouched.
            const unheld = try self.at(target, to, if (is_right) 1 else 1 + left);
            if (!listed(key)) try self.clear(target, unheld, if (is_right) left else right);
            return self.inlining.bind(&frame.environment, result, .{ .view = to });
        }
        const layout = try weight_owner.Flat.of(key, self.weights);
        const left = try weight_owner.Flat.of(parts[0], self.weights);
        const offset: usize = if (is_right) 1 + left.len else 1;
        const length = if (is_right) layout.len - 1 - left.len else left.len;
        var storage: [max_components]*ir.Value = undefined;
        const held = try payload.flatten(&storage);
        if (held.len != length) return Error.MalformedModule;
        var lanes: [max_components]*ir.Value = undefined;
        for (layout.slice(), 0..) |kind, index| {
            if (index >= offset and index < offset + length) {
                lanes[index] = held[index - offset];
                if (!lanes[index].type.eql(try nativeType(ctx, kind))) return Error.MalformedModule;
            } else lanes[index] = try zeroLane(ctx, target, kind, index == 0 and is_right);
        }
        try self.inlining.bind(
            &frame.environment,
            result,
            try Value.fromLanes(lanes[0..layout.len]),
        );
    }

    /// A select chooses each lane, or each word into its own buffer when the
    /// value holds a tensor.
    fn emitSelect(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const ctx = self.ctx;
        const inlining = self.inlining;
        const target = frame.target;
        const loc = ir.Location.getUnknown();
        const condition = try inlining.scalar(frame.environment, op, 0);
        const first = try inlining.operand(frame.environment, op, 1);
        const second = try inlining.operand(frame.environment, op, 2);
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(result);
        // A select reads both values, and nothing guards a list by one.
        if (listed(key)) return Error.ResultTypeNotCarried;
        if (try signature.bearing(key)) {
            const on_true = try viewOf(first);
            const on_false = try viewOf(second);
            const to = try self.allocate(target, key);
            const count = try signature.lanesOf(key);
            if (count > 0) {
                const loop = try self.forLoop(target, count, &.{});
                const body = loop.getBodyBlock();
                const iteration = loop.getInductionVar();
                const left = try self.loadWord(
                    body,
                    on_true.buffer,
                    try self.indexSum(body, on_true.offset, iteration),
                );
                const right = try self.loadWord(
                    body,
                    on_false.buffer,
                    try self.indexSum(body, on_false.offset, iteration),
                );
                const chosen = ArithDialect.SelectOp.create(ctx, loc, condition, left, right) catch
                    return Error.OutOfMemory;
                const word = try place(body, chosen.op);
                try self.storeWord(
                    body,
                    word,
                    to.buffer,
                    try self.indexSum(body, to.offset, iteration),
                );
                try endLoop(ctx, body, &.{});
            }
            return inlining.bind(&frame.environment, result, .{ .view = to });
        }
        var lanes: [max_components]*ir.Value = undefined;
        var other_lanes: [max_components]*ir.Value = undefined;
        const left = try first.flatten(&lanes);
        const right = try second.flatten(&other_lanes);
        if (left.len != right.len) return Error.MalformedModule;
        for (left, right) |*lane, other| {
            if (!lane.*.type.eql(other.type)) return Error.MalformedModule;
            const select = ArithDialect.SelectOp.create(ctx, loc, condition, lane.*, other) catch
                return Error.OutOfMemory;
            target.addOperation(select.op) catch return Error.OutOfMemory;
            lane.* = select.getResult();
        }
        try inlining.bind(&frame.environment, result, try Value.fromLanes(left));
    }

    /// A case becomes one `scf.if` whose branches convert lazily, so only the
    /// taken branch draws. In a program with a loop each branch yields one
    /// more result, its `live`, which becomes the caller's. A result that
    /// holds a tensor is written by the taken branch to one buffer, and the
    /// `scf.if` yields at most `live`.
    fn emitCase(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const ctx = self.ctx;
        const target = frame.target;
        const loc = ir.Location.getUnknown();
        const operand = op.getOperand(0) orelse return Error.MalformedModule;
        const scrutinee_key = try signature.keyOf(operand);
        const parts = try signature.splitType(scrutinee_key, "sum(");
        const scrutinee = try self.inlining.operand(frame.environment, op, 0);
        var payloads: [2]Value = undefined;
        // A side that holds a list is read in its own arm, so the header of
        // the side not taken is never loaded.
        const late = listed(scrutinee_key);
        const tag = switch (scrutinee) {
            .view => |whole| tag: {
                const left = try self.widthOf(parts[0]);
                if (!late) {
                    payloads[0] = try self.read(target, try self.at(target, whole, 1), parts[0]);
                    payloads[1] = try self.read(target, try self.at(target, whole, 1 + left), parts[1]);
                }
                break :tag try self.laneOf(
                    target,
                    try self.loadWord(target, whole.buffer, whole.offset),
                    .boolean,
                );
            },
            else => tag: {
                const left = try weight_owner.Flat.of(parts[0], self.weights);
                const right = try weight_owner.Flat.of(parts[1], self.weights);
                var storage: [max_components]*ir.Value = undefined;
                const lanes = try scrutinee.flatten(&storage);
                if (lanes.len != 1 + left.len + right.len) return Error.MalformedModule;
                payloads[0] = try Value.fromLanes(lanes[1..][0..left.len]);
                payloads[1] = try Value.fromLanes(lanes[1 + left.len ..]);
                break :tag lanes[0];
            },
        };
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(result);
        const live = frame.live;
        var store: ?Store = null;
        var types: [max_components + 1]ir.Type = undefined;
        var values: usize = 0;
        if (try resident(key)) {
            store = .{ .to = try self.allocate(target, key), .key = key };
        } else {
            const flat = try weight_owner.Flat.of(key, self.weights);
            for (flat.slice(), types[0..flat.len]) |kind, *typ| typ.* = try nativeType(ctx, kind);
            values = flat.len;
        }
        if (live != null) types[values] = try nativeType(ctx, .boolean);
        const branch = ScfDialect.IfOp.create(
            ctx,
            loc,
            tag,
            types[0 .. values + @intFromBool(live != null)],
        ) catch
            return Error.OutOfMemory;
        target.addOperation(branch.op) catch return Error.OutOfMemory;
        const environment = frame.environment;
        if (store) |written| {
            const joined = try self.read(target, written.to, key);
            try self.inlining.bind(&frame.environment, result, joined);
        } else {
            var results: [max_components]*ir.Value = undefined;
            for (results[0..values], 0..) |*lane, index| lane.* = branch.getResult(index).?;
            try self.inlining.bind(
                &frame.environment,
                result,
                try Value.fromLanes(results[0..values]),
            );
        }
        if (live != null) frame.live = branch.getResult(values).?;
        if (op.getRegion(2) != null) return Error.MalformedModule;
        for (0..2) |side| {
            const region = op.getRegion(side) orelse return Error.MalformedModule;
            if (!region.hasOneBlock()) return Error.MalformedModule;
            const arm = region.getEntryBlock() orelse return Error.MalformedModule;
            const block = if (side == 0) branch.getElseBlock().? else branch.getThenBlock();
            if (late) {
                const whole = try viewOf(scrutinee);
                const offset = if (side == 0) 1 else 1 + try self.widthOf(parts[0]);
                payloads[side] = try self.read(block, try self.at(block, whole, offset), parts[side]);
            }
            try self.inlining.push(
                .{ .body = arm, .environment = environment },
                payloads[side],
                null,
                block,
                true,
                live,
            );
            self.inlining.frames[self.inlining.depth - 1].store = store;
        }
    }

    /// Carry a `church.loop` to one `scf.while` over the attempt count, the
    /// accepted tag, and the payload lanes. It runs while nothing is accepted
    /// and fewer than `bound` attempts have run, and each iteration runs the
    /// attempt region once, so every attempt takes its own draws. The payload
    /// starts at zero lanes, and an exhausted loop leaves them with the tag
    /// false. A payload that holds a tensor is instead one buffer, zeroed
    /// before the loop, that each attempt writes, and the loop carries the
    /// count and the tag.
    ///
    /// On a path where an earlier loop exhausted, the count starts at `bound`,
    /// so the loop runs no attempt and takes no draw. A loop that runs no
    /// attempt never accepts, so after any loop the path is live exactly when
    /// this loop accepted, and its tag becomes the frame's `live`.
    ///
    /// A loop inside another loop's attempt runs afresh in each of the outer
    /// loop's iterations, at the same `bound`. The innermost attempt that
    /// holds it is marked nested, so its yield loses the attempt when this
    /// loop exhausts (`loseExhausted`).
    fn emitLoop(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const ctx = self.ctx;
        const inlining = self.inlining;
        const loc = ir.Location.getUnknown();
        const target = frame.target;
        if (op.getRegion(1) != null) return Error.MalformedModule;
        const region = op.getRegion(0) orelse return Error.MalformedModule;
        if (!region.hasOneBlock()) return Error.MalformedModule;
        const body = region.getEntryBlock() orelse return Error.MalformedModule;
        const bound = try integerAttribute(op, "bound");
        if (bound < 0) return Error.MalformedModule;
        const live = frame.live orelse return Error.MalformedModule;
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(result);
        const layout = try signature.layoutOf(key);
        var holder = inlining.depth;
        while (holder > 0) : (holder -= 1) {
            if (inlining.frames[holder - 1].attempt) |*holding| {
                holding.nested = true;
                break;
            }
        }
        var store: ?Store = null;
        var flat = weight_owner.Flat{};
        if (layout.bearing()) {
            store = .{ .to = try self.allocate(target, key), .key = key };
            try self.clear(target, store.?.to, layout.lanes);
        } else {
            flat = try weight_owner.Flat.of(key, self.weights);
            if (flat.len > max_loop_lanes) {
                return signature.refuse(Error.LoopLanesExceeded, 0, flat.len);
            }
        }
        var initial: [max_components + 2]*ir.Value = undefined;
        var types: [max_components + 2]ir.Type = undefined;
        initial[0] = try firstAttempt(ctx, target, live, bound);
        types[0] = try nativeType(ctx, .natural);
        initial[1] = try zeroLane(ctx, target, .boolean, false);
        types[1] = try nativeType(ctx, .boolean);
        for (flat.slice(), 2..) |kind, index| {
            initial[index] = try zeroLane(ctx, target, kind, false);
            types[index] = try nativeType(ctx, kind);
        }
        const count = 2 + flat.len;
        const loop = ScfDialect.WhileOp.create(ctx, loc, initial[0..count], types[0..count]) catch
            return Error.OutOfMemory;
        target.addOperation(loop.op) catch return Error.OutOfMemory;
        try emitLoopCondition(ctx, loop.getBeforeBlock(), bound, count);
        const after = loop.getAfterBlock();
        if (after.arguments.items.len != count) return Error.MalformedModule;
        const depth = inlining.depth;
        try inlining.pushAttempt(body, frame.environment, after, after.arguments.items[0], bound);
        std.debug.assert(inlining.depth == depth + 1);
        inlining.frames[depth].store = store;
        if (store) |written| {
            try inlining.bind(&frame.environment, result, .{ .view = written.to });
        } else {
            var payload: [max_components]*ir.Value = undefined;
            for (payload[0..flat.len], 2..) |*lane, index| lane.* = loop.op.getResult(index).?;
            try inlining.bind(
                &frame.environment,
                result,
                try Value.fromLanes(payload[0..flat.len]),
            );
        }
        frame.live = loop.op.getResult(1).?;
    }

    /// End one loop attempt whose payload holds a tensor: write the payload to
    /// the loop's buffer, then count the attempt and carry its tag. The
    /// attempt's value is `sum(unit, payload)`, so the payload follows the tag.
    fn emitAttemptStore(
        self: *Conversion,
        target: *ir.Block,
        attempt: Attempt,
        live: *ir.Value,
        value: Value,
        store: Store,
    ) Error!void {
        const whole = try viewOf(value);
        const tag = try self.laneOf(
            target,
            try self.loadWord(target, whole.buffer, whole.offset),
            .boolean,
        );
        try self.copy(
            target,
            try self.at(target, whole, 1),
            store.to,
            try signature.lanesOf(store.key),
            null,
        );
        const one = try self.naturalConstant(target, 1);
        const next = ArithDialect.AddOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            attempt.counter,
            one,
        ) catch
            return Error.OutOfMemory;
        const count, const accepted = try loseExhausted(
            self.ctx,
            target,
            attempt,
            live,
            try place(target, next.op),
            tag,
        );
        try endLoop(self.ctx, target, &.{ count, accepted });
    }

    /// Open one `scf.for` per axis of `shape`, or one of a single iteration
    /// at no axes, outermost first. In a program with a loop each carries
    /// `live`, and the outermost's result becomes the frame's. Each outer
    /// body is closed here; the innermost is the entry's, where its row-major
    /// position and its coordinates are known.
    fn openNest(self: *Conversion, frame: *Frame, shape: signature.Shape) Error!Nest {
        const axes = shape.axes();
        var block = frame.target;
        var live = frame.live;
        var nest = Nest{ .body = undefined, .position = undefined, .live = null };
        for (0..@max(axes.len, 1)) |level| {
            const extent: u64 = if (axes.len == 0) 1 else axes[level];
            var carry: [1]*ir.Value = undefined;
            if (live) |tag| carry[0] = tag;
            const loop = try self.forLoop(block, extent, carry[0..@intFromBool(live != null)]);
            if (level > 0) {
                var result: [1]*ir.Value = undefined;
                if (live != null) result[0] = loop.getResult(0).?;
                try endLoop(self.ctx, block, result[0..@intFromBool(live != null)]);
            } else if (live != null) frame.live = loop.getResult(0).?;
            block = loop.getBodyBlock();
            if (live != null) live = loop.getIterArgs()[0];
            const iteration = loop.getInductionVar();
            nest.position = if (level == 0) iteration else try self.indexSum(
                block,
                try self.scaled(block, nest.position, extent),
                iteration,
            );
            if (axes.len > 0) {
                const coordinate = ArithDialect.CastOp.create(
                    self.ctx,
                    ir.Location.getUnknown(),
                    iteration,
                    self.natural,
                ) catch
                    return Error.OutOfMemory;
                nest.coordinates[level] = try place(block, coordinate.op);
            }
        }
        nest.body = block;
        nest.live = live;
        return nest;
    }

    /// A `tabulate` or a `vmap` fills one buffer, entry by entry, in one loop
    /// per axis whose innermost body is the region's. The region's yield
    /// writes its entry, so the loops carry at most `live`, and the code does
    /// not grow with the shape. A body may draw and the generator is one
    /// sequential stream, so the entries run in row-major order.
    fn emitMap(self: *Conversion, frame: *Frame, op: *ir.Operation, mapped: bool) Error!void {
        const region = op.getRegion(0) orelse return Error.MalformedModule;
        if (!region.hasOneBlock() or op.getRegion(1) != null) return Error.MalformedModule;
        const body = region.getEntryBlock() orelse return Error.MalformedModule;
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(result);
        const tensor = try signature.tensorOf(key) orelse return Error.MalformedModule;
        const lanes = try self.widthOf(tensor.element);
        const environment = frame.environment;
        var source: ?View = null;
        var source_key: []const u8 = "";
        if (mapped) {
            const operand = op.getOperand(0) orelse return Error.MalformedModule;
            const input = try signature.tensorOf(try signature.keyOf(operand)) orelse
                return Error.MalformedModule;
            if (!std.mem.eql(
                u64,
                input.shape.axes(),
                tensor.shape.axes(),
            )) return Error.MalformedModule;
            source = try viewOf(try self.inlining.operand(environment, op, 0));
            source_key = input.element;
        }
        const to = try self.allocate(frame.target, key);
        const prefix_base = self.prefix_count;
        try self.prepareDraws(frame, body);
        const nest = try self.openNest(frame, tensor.shape);
        try self.inlining.bind(&frame.environment, result, .{ .view = to });
        const entry = nest.body;
        const argument = if (source) |from| argument: {
            const offset = try self.scaled(entry, nest.position, try self.widthOf(source_key));
            const element = View{ .buffer = from.buffer, .offset = try self.indexSum(
                entry,
                from.offset,
                offset,
            ) };
            break :argument try self.read(entry, element, source_key);
        } else try Value.fromLanes(nest.coordinates[0..tensor.shape.rank]);
        const slot = View{
            .buffer = to.buffer,
            .offset = try self.indexSum(
                entry,
                to.offset,
                try self.scaled(entry, nest.position, lanes),
            ),
        };
        try self.inlining.push(
            .{ .body = body, .environment = environment },
            argument,
            null,
            entry,
            true,
            nest.live,
        );
        const pushed = &self.inlining.frames[self.inlining.depth - 1];
        pushed.store = .{ .to = slot, .key = tensor.element };
        pushed.prefix_base = prefix_base;
    }

    /// Build, in front of a map's loops, the prefix sums of every categorical
    /// draw in its body whose weights are defined outside the body, once per
    /// weight tensor and only where no enclosing map built them already.
    fn prepareDraws(self: *Conversion, frame: *Frame, body: *ir.Block) Error!void {
        var walk = signature.Walk.init(body);
        for (0..signature.Walk.max_steps) |_| {
            const reached = try walk.next() orelse return;
            const op = switch (reached) {
                .visit => |op| op,
                .leave => continue,
            };
            if (!std.mem.eql(u8, op.name.name, "church.categorical")) continue;
            const operand = op.getOperand(0) orelse return Error.MalformedModule;
            if (!try hoist.outside(operand, null, body)) continue;
            const weights = try viewOf(try self.inlining.operand(frame.environment, op, 0));
            if (self.prefixOf(weights) != null) continue;
            if (self.prefix_count == max_prefix_sums)
                return signature.refuse(Error.PrefixSumsExceeded, max_prefix_sums, 1);
            const count = try categoricalLanes(operand);
            var prefix = try self.emitPrefixSum(frame.target, weights, count);
            if (self.search == .guide and count > 1) {
                prefix.guide = try self.emitGuide(frame.target, &prefix, count);
            }
            self.prefix_sums[self.prefix_count] = prefix;
            self.prefix_count += 1;
        }
        return signature.pastOperations();
    }

    /// The prefix sums an enclosing map built for `weights`, if any.
    fn prefixOf(self: *const Conversion, weights: View) ?PrefixSum {
        for (self.prefix_sums[0..self.prefix_count]) |built| {
            if (built.weights.buffer == weights.buffer and built.weights.offset == weights.offset) {
                return built;
            }
        }
        return null;
    }

    /// The lanes of a categorical draw's weights, `tensor(n, nnreal)`. A draw
    /// over no lanes has no answer to carry, since `index(0)` has no value.
    fn categoricalLanes(weights: *ir.Value) Error!u64 {
        const tensor = try signature.tensorOf(try signature.keyOf(weights)) orelse
            return Error.MalformedModule;
        if (tensor.shape.rank != 1) return Error.MalformedModule;
        const element = try signature.flatOf(tensor.element);
        if (element.len != 1 or element.kinds[0] != .real) return Error.MalformedModule;
        const count = tensor.shape.entries();
        if (count == 0) return Error.ResultTypeNotCarried;
        return count;
    }

    /// The prefix sums of `count` weights, one serial chain in lane order into
    /// `count` words of workspace, and their total.
    fn emitPrefixSum(self: *Conversion, target: *ir.Block, weights: View, count: u64) Error!PrefixSum {
        const sums = try self.allocateLanes(target, count);
        const zero = try self.realConstant(target, 0);
        const checked = self.workspace.status != null;
        const initial = [_]*ir.Value{ zero, if (checked) try zeroLane(self.ctx, target, .boolean, true) else zero };
        const loop = try self.forLoop(target, count, initial[0..if (checked) 2 else 1]);
        const body = loop.getBodyBlock();
        const iteration = loop.getInductionVar();
        const weight = try self.laneOf(body, try self.loadWord(
            body,
            weights.buffer,
            try self.indexSum(body, weights.offset, iteration),
        ), .real);
        const sum = ArithDialect.AddOp.create(self.ctx, ir.Location.getUnknown(), loop.getIterArgs()[0], weight) catch
            return Error.OutOfMemory;
        const running = try place(body, sum.op);
        try self.storeWord(
            body,
            try self.wordOf(body, running, .real),
            sums.buffer,
            try self.indexSum(body, sums.offset, iteration),
        );
        var carried = [_]*ir.Value{ running, initial[1] };
        if (checked) carried[1] = try self.both(body, loop.getIterArgs()[1], try self.validReal(body, weight, false));
        try endLoop(self.ctx, body, carried[0..if (checked) 2 else 1]);
        const total = loop.getResult(0).?;
        return .{
            .weights = weights,
            .sums = sums,
            .total = total,
            .valid = if (checked) try self.both(target, loop.getResult(1).?, try self.validReal(target, total, true)) else null,
        };
    }

    /// Ordered bounds reject NaN, infinity and negative weights. Identity
    /// rescaling uses this same predicate before and after; no sum is rescued.
    fn validReal(self: *Conversion, target: *ir.Block, value: *ir.Value, positive: bool) Error!*ir.Value {
        const loc = ir.Location.getUnknown();
        const lower = try place(target, (ArithDialect.CmpOp.create(
            self.ctx,
            loc,
            if (positive) .gt else .ge,
            value,
            try self.realConstant(target, 0),
        ) catch return Error.OutOfMemory).op);
        const upper = try place(target, (ArithDialect.CmpOp.create(
            self.ctx,
            loc,
            .le,
            value,
            try self.realConstant(target, std.math.floatMax(f64)),
        ) catch return Error.OutOfMemory).op);
        return self.both(target, lower, upper);
    }

    fn both(self: *Conversion, target: *ir.Block, left: *ir.Value, right: *ir.Value) Error!*ir.Value {
        return place(target, (ArithDialect.AndOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            left,
            right,
        ) catch return Error.OutOfMemory).op);
    }

    /// A status store stays at the source draw or sum, never at hoisted
    /// preparation.
    fn latchStatus(self: *Conversion, frame: *Frame, valid: *ir.Value) Error!void {
        const target = frame.target;
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const good = try zeroLane(ctx, target, .boolean, true);
        const accepted = if (frame.live) |live| try place(target, (ArithDialect.SelectOp.create(
            ctx,
            loc,
            live,
            valid,
            good,
        ) catch return Error.OutOfMemory).op) else valid;
        const index = try self.indexConstant(target, self.workspace.status orelse return Error.MalformedModule);
        const held = try self.loadWord(target, self.work, index);
        const next = try place(target, (ArithDialect.SelectOp.create(
            ctx,
            loc,
            accepted,
            held,
            try self.naturalConstant(target, 1),
        ) catch return Error.OutOfMemory).op);
        try self.storeWord(target, next, self.work, index);
    }

    /// A categorical draw over `n` lanes of weights `w` reads one uniform `r`
    /// and the prefix sums `P_k = w_0 + ... + w_k`, with `W = P_(n-1)`. It
    /// answers the least `k` with `r·W < P_k`, or `n - 1` when rounding leaves
    /// no prefix sum above `r·W`: this is Problib's `pickLane`, leftover rule
    /// included. At `W = 0` it answers `min(⌊r·n⌋, n - 1)`, every lane alike. A
    /// NaN or infinite weight makes `r·W` compare below no prefix sum, so the
    /// answer is `n - 1`, and every answer is a lane.
    ///
    /// The prefix sums are one serial chain in lane order, fixed by the shape,
    /// and the search is a binary search of `ceil(log2 n)` steps that never
    /// branches on the data, so every call and every compile gives the same
    /// bits. With `u` and `γ_k` as `reduction_partials` states and nonnegative
    /// weights, each computed prefix sum is within `γ_(n-1)·W` of the exact
    /// one, and the computed `r·W` within `γ_n·W` of `r` times the exact total.
    /// So the drawn lane's exact interval `[P_(k-1), P_k)` meets
    /// `[r·W - b, r·W + b]` with `b = 2·γ_n·W`: a draw lands in a neighbor of its exact lane
    /// only when `r·W` is within `b` of the boundary between them. A zero
    /// weight adds exactly, and `r` is below one, so at a total in the normal
    /// range the computed `r·W` stays below `W`: a lane of zero weight is never
    /// drawn, and the leftover rule decides only at a NaN or infinite total or
    /// a subnormal one. At `W = 0` the lane is the computed `r·n` truncated,
    /// which differs from `⌊r·n⌋` only when `r·n` rounds across an integer.
    ///
    /// The prefix sums take `n` words of workspace, counted into the need like
    /// a tensor's, and prefix sums a map built take `n` more for their guide
    /// table (`emitGuide`), which the draws scan instead of searching. A draw
    /// in a `tabulate` or `vmap` body whose weights are built outside that
    /// body reads prefix sums built once, in front of the map's loops, so `N`
    /// draws over `n` lanes cost `n` additions and `N` searches rather than
    /// `N·n` additions. `hoist.zig` moves the weights of such a draw out of
    /// the body when the body built them from outside values alone. A draw
    /// whose weights vary with the entry sums them per entry, which costs no
    /// more than building them.
    ///
    /// The specification this carries (`lane-c.md`, the categorical draft):
    /// `categorical w`, for `w : tensor [n] nnreal` with `n > 0`, is a
    /// probability computation over `index [n]`. At positive total
    /// `W = Σ_i w_i` it draws lane `i` with probability `w_i / W`. At `W = 0` it draws
    /// each lane with probability `1 / n`. Its density against counting measure
    /// on the lanes is that probability. It lowers to one uniform and an
    /// inverse-CDF scan of the prefix sums. The zero-total rule is a stated
    /// choice: uniform matches the law `ancestorDraw` had before this primitive
    /// existed, a normalized superposition that fell back to uniform, so SMC's
    /// resampling laws did not change when resampling moved onto the primitive.
    fn emitCategorical(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const positive = try categoricalPositive(op);
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const target = frame.target;
        if (self.signature.applied) return Error.EffectfulFunction;
        const operand = op.getOperand(0) orelse return Error.MalformedModule;
        const count = try categoricalLanes(operand);
        const weights = try viewOf(try self.inlining.operand(frame.environment, op, 0));
        const prefix = self.prefixOf(weights) orelse try self.emitPrefixSum(target, weights, count);
        if (positive) try self.latchStatus(frame, prefix.valid orelse return Error.MalformedModule);
        const draw = try place(target, try self.emitUniform());
        const scaled_total = try place(target, (ArithDialect.MulOp.create(ctx, loc, draw, prefix.total) catch
            return Error.OutOfMemory).op);
        const spread = try place(target, (ArithDialect.MulOp.create(
            ctx,
            loc,
            draw,
            try self.realConstant(target, @floatFromInt(count)),
        ) catch return Error.OutOfMemory).op);
        const truncated = try place(target, (ArithDialect.CastOp.create(ctx, loc, spread, self.natural) catch
            return Error.OutOfMemory).op);
        const last = try self.naturalConstant(target, count - 1);
        const below = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .ult, truncated, last) catch
            return Error.OutOfMemory).op);
        const even = try place(target, (ArithDialect.SelectOp.create(ctx, loc, below, truncated, last) catch
            return Error.OutOfMemory).op);
        const searched = if (prefix.guide) |guide|
            try self.emitGuided(target, prefix, guide, scaled_total, even, count)
        else
            try self.emitSearch(target, prefix.sums, scaled_total, count);
        const found = try place(target, (ArithDialect.CastOp.create(ctx, loc, searched, self.natural) catch
            return Error.OutOfMemory).op);
        const empty = try place(target, (ArithDialect.CmpOp.create(
            ctx,
            loc,
            .eq,
            prefix.total,
            try self.realConstant(target, 0),
        ) catch return Error.OutOfMemory).op);
        const chosen = try place(target, (ArithDialect.SelectOp.create(ctx, loc, empty, even, found) catch
            return Error.OutOfMemory).op);
        const result = op.getResult(0) orelse return Error.MalformedModule;
        try self.inlining.bind(&frame.environment, result, .{ .scalar = chosen });
    }

    /// The guide table of prefix sums a map built: `n` words, entry `j` the
    /// count of lanes whose bucket `⌊(P_k/W)·n⌋`, capped at `n - 1`, is below
    /// `j`. A draw in bucket `j`, `⌊r·n⌋`, starts its scan there, since the
    /// lanes before it hold prefix sums below `j·W/n ≤ r·W` but for rounding.
    /// It costs three passes of `n` steps: clear, count, and an exclusive sum.
    /// The bucket divides by `W` before it scales by `n`, because `n/W`
    /// overflows at a subnormal total and would put every lane in the last
    /// bucket, leaving each draw a scan of the whole table. A NaN, infinite
    /// or negative bucket is capped into `[0, n - 1]` before it is converted,
    /// so every write is in the table, on any weights.
    fn emitGuide(self: *Conversion, target: *ir.Block, prefix: *PrefixSum, count: u64) Error!View {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const guide = try self.allocateLanes(target, count);
        try self.clear(target, guide, count);
        const lanes = try self.realConstant(target, @floatFromInt(count));
        const top = try self.realConstant(target, @floatFromInt(count - 1));
        const zero = try self.realConstant(target, 0);
        const initial = [_]*ir.Value{prefix.valid orelse zero};
        const counting = try self.forLoop(target, count, initial[0..@intFromBool(prefix.valid != null)]);
        const body = counting.getBodyBlock();
        const sum = try self.laneOf(body, try self.loadWord(
            body,
            prefix.sums.buffer,
            try self.indexSum(body, prefix.sums.offset, counting.getInductionVar()),
        ), .real);
        const share = try place(body, (ArithDialect.DivOp.create(ctx, loc, sum, prefix.total) catch
            return Error.OutOfMemory).op);
        const bucket = try place(body, (ArithDialect.MulOp.create(ctx, loc, share, lanes) catch
            return Error.OutOfMemory).op);
        const inside = try place(body, (ArithDialect.CmpOp.create(ctx, loc, .lt, bucket, lanes) catch
            return Error.OutOfMemory).op);
        const capped = try place(body, (ArithDialect.SelectOp.create(ctx, loc, inside, bucket, top) catch
            return Error.OutOfMemory).op);
        const negative = try place(body, (ArithDialect.CmpOp.create(ctx, loc, .lt, capped, zero) catch
            return Error.OutOfMemory).op);
        const bounded = try place(body, (ArithDialect.SelectOp.create(ctx, loc, negative, zero, capped) catch
            return Error.OutOfMemory).op);
        const truncated = try place(body, (ArithDialect.CastOp.create(ctx, loc, bounded, self.natural) catch
            return Error.OutOfMemory).op);
        const slot = try self.indexSum(body, guide.offset, try place(body, (ArithDialect.CastOp.create(
            ctx,
            loc,
            truncated,
            self.index,
        ) catch return Error.OutOfMemory).op));
        const held = try self.loadWord(body, guide.buffer, slot);
        const counted = try place(body, (ArithDialect.AddOp.create(
            ctx,
            loc,
            held,
            try self.naturalConstant(body, 1),
        ) catch return Error.OutOfMemory).op);
        try self.storeWord(body, counted, guide.buffer, slot);
        var carried = initial;
        if (prefix.valid != null) {
            const scaled_valid = try self.both(body, try self.validReal(body, share, false), try self.validReal(body, bucket, false));
            carried[0] = try self.both(body, counting.getIterArgs()[0], scaled_valid);
        }
        try endLoop(ctx, body, carried[0..@intFromBool(prefix.valid != null)]);
        if (prefix.valid != null) prefix.valid = counting.getResult(0).?;
        const scan = try self.forLoop(target, count, &.{try self.naturalConstant(target, 0)});
        const scanned = scan.getBodyBlock();
        const entry = try self.indexSum(scanned, guide.offset, scan.getInductionVar());
        const bucketed = try self.loadWord(scanned, guide.buffer, entry);
        const below = scan.getIterArgs()[0];
        try self.storeWord(scanned, below, guide.buffer, entry);
        const next = try place(scanned, (ArithDialect.AddOp.create(ctx, loc, below, bucketed) catch
            return Error.OutOfMemory).op);
        try endLoop(ctx, scanned, &.{next});
        return guide;
    }

    /// The lane `emitSearch` answers, found from the guide table instead. The
    /// scan starts at the table's entry for the draw's bucket
    /// `j = min(⌊r·n⌋, n - 1)`, capped at `n - 1`, or at `n - 1` when
    /// `t = r·W` is not below `W`, and steps up while `k < n - 1` and not
    /// `t < P_k`. It only moves up inside `[0, n - 1]`, so it runs at most
    /// `n - 1` steps, and an expected constant number: the `n` buckets hold
    /// the `n` prefix sums between them.
    ///
    /// It answers the binary search's lane on nonnegative weights, whose prefix
    /// sums never decrease, since adding a nonnegative number rounds to no
    /// less. Then `t < P_k` holds from some lane on, and it is enough that no
    /// lane before the start has `t < P_k`. Take such a lane, `P_k > t`, with
    /// `W` positive and `t < W`. Rounding to nearest gives `P_k > r·W`
    /// exactly, since a float strictly between `t` and `r·W` would be nearer.
    /// So `P_k/W > r`, the rounded quotient is at least the float `r`, and
    /// scaling by `n` and truncating, each monotone, gives the lane a bucket
    /// of at least `j`: it is counted at or after the start. With a NaN
    /// weight, `W` and `t` are NaN, no comparison holds, and both answer
    /// `n - 1`. So the two agree bit for bit on every weight a sound program
    /// passes; on a negative weight, which none does, the scan still answers
    /// a lane.
    ///
    /// A start at `n - 1` when `t` is not below `W` keeps the scan constant
    /// where the table says nothing: at `W = 0`, and at a NaN or infinite
    /// total, where the answer is `n - 1` or the zero-total rule's.
    fn emitGuided(
        self: *Conversion,
        target: *ir.Block,
        prefix: PrefixSum,
        guide: View,
        bound: *ir.Value,
        bucket: *ir.Value,
        count: u64,
    ) Error!*ir.Value {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const sums = prefix.sums;
        const entry = try self.loadWord(target, guide.buffer, try self.indexSum(
            target,
            guide.offset,
            try place(target, (ArithDialect.CastOp.create(ctx, loc, bucket, self.index) catch
                return Error.OutOfMemory).op),
        ));
        const last = try self.naturalConstant(target, count - 1);
        const inside = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .ult, entry, last) catch
            return Error.OutOfMemory).op);
        const capped = try place(target, (ArithDialect.SelectOp.create(ctx, loc, inside, entry, last) catch
            return Error.OutOfMemory).op);
        const within = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .lt, bound, prefix.total) catch
            return Error.OutOfMemory).op);
        const chosen = try place(target, (ArithDialect.SelectOp.create(ctx, loc, within, capped, last) catch
            return Error.OutOfMemory).op);
        const start = try place(target, (ArithDialect.CastOp.create(ctx, loc, chosen, self.index) catch
            return Error.OutOfMemory).op);

        const up = ScfDialect.WhileOp.create(ctx, loc, &.{start}, &.{self.index}) catch
            return Error.OutOfMemory;
        target.addOperation(up.op) catch return Error.OutOfMemory;
        const upper = up.getBeforeBlock();
        if (upper.arguments.items.len != 1) return Error.MalformedModule;
        const current = upper.arguments.items[0];
        const short = try place(upper, (ArithDialect.CmpOp.create(
            ctx,
            loc,
            .ult,
            current,
            try self.indexConstant(upper, count - 1),
        ) catch return Error.OutOfMemory).op);
        const current_sum = try self.laneOf(upper, try self.loadWord(
            upper,
            sums.buffer,
            try self.indexSum(upper, sums.offset, current),
        ), .real);
        const found = try place(upper, (ArithDialect.CmpOp.create(ctx, loc, .lt, bound, current_sum) catch
            return Error.OutOfMemory).op);
        const climbing = try place(upper, (ArithDialect.SelectOp.create(
            ctx,
            loc,
            found,
            try zeroLane(ctx, upper, .boolean, false),
            short,
        ) catch return Error.OutOfMemory).op);
        const raised = ScfDialect.ConditionOp.create(ctx, loc, climbing, &.{current}) catch
            return Error.OutOfMemory;
        upper.addOperation(raised.op) catch return Error.OutOfMemory;
        const ascend = up.getAfterBlock();
        if (ascend.arguments.items.len != 1) return Error.MalformedModule;
        try endLoop(ctx, ascend, &.{try self.shifted(ascend, ascend.arguments.items[0], 1)});
        return up.op.getResult(0).?;
    }

    /// The least lane `k` below `count - 1` whose prefix sum exceeds `bound`,
    /// or `count - 1`, as an index. It keeps `lo ≤ k ≤ hi` and halves
    /// `[lo, hi]` each step, so `ceil(log2 count)` steps leave one lane, and a
    /// step once `lo = hi` changes nothing. Prefix sum `count - 1` is read
    /// only then, so it never decides.
    fn emitSearch(
        self: *Conversion,
        target: *ir.Block,
        sums: View,
        bound: *ir.Value,
        count: u64,
    ) Error!*ir.Value {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const first = try self.indexConstant(target, 0);
        if (count == 1) return first;
        const steps: u64 = 64 - @clz(count - 1);
        const loop = try self.forLoop(target, steps, &.{ first, try self.indexConstant(target, count - 1) });
        const body = loop.getBodyBlock();
        const low = loop.getIterArgs()[0];
        const high = loop.getIterArgs()[1];
        const middle = try place(body, (ArithDialect.UshrOp.create(
            ctx,
            loc,
            try self.indexSum(body, low, high),
            try self.indexConstant(body, 1),
        ) catch return Error.OutOfMemory).op);
        const sum = try self.laneOf(body, try self.loadWord(
            body,
            sums.buffer,
            try self.indexSum(body, sums.offset, middle),
        ), .real);
        const less = try place(body, (ArithDialect.CmpOp.create(ctx, loc, .lt, bound, sum) catch
            return Error.OutOfMemory).op);
        const next = try self.shifted(body, middle, 1);
        const within = try place(body, (ArithDialect.CmpOp.create(ctx, loc, .ult, next, high) catch
            return Error.OutOfMemory).op);
        const raised = try place(body, (ArithDialect.SelectOp.create(ctx, loc, within, next, high) catch
            return Error.OutOfMemory).op);
        const new_low = try place(body, (ArithDialect.SelectOp.create(ctx, loc, less, low, raised) catch
            return Error.OutOfMemory).op);
        const new_high = try place(body, (ArithDialect.SelectOp.create(ctx, loc, less, middle, high) catch
            return Error.OutOfMemory).op);
        try endLoop(ctx, body, &.{ new_low, new_high });
        return loop.getResult(0).?;
    }

    /// Whether two indexes are equal: every coordinate, joined with `and`.
    fn emitIndexEq(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const target = frame.target;
        var left_storage: [max_components]*ir.Value = undefined;
        var right_storage: [max_components]*ir.Value = undefined;
        const left = try (try self.inlining.operand(frame.environment, op, 0)).flatten(&left_storage);
        const right = try (try self.inlining.operand(frame.environment, op, 1)).flatten(&right_storage);
        if (left.len != right.len) return Error.MalformedModule;
        var equal = try zeroLane(ctx, target, .boolean, true);
        for (left, right, 0..) |first, second, axis| {
            if (!first.type.eql(self.natural) or !second.type.eql(self.natural)) return Error.MalformedModule;
            const same = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .eq, first, second) catch
                return Error.OutOfMemory).op);
            equal = if (axis == 0) same else try place(target, (ArithDialect.AndOp.create(ctx, loc, equal, same) catch
                return Error.OutOfMemory).op);
        }
        const result = op.getResult(0) orelse return Error.MalformedModule;
        try self.inlining.bind(&frame.environment, result, .{ .scalar = equal });
    }

    /// Two rank-one inputs become five lanes: outer tag, inner tag, below,
    /// above, inside. Each invocation emits at most 24 scalar operations;
    /// max_conversion_steps bounds 4096 visits, hence 98304 operations.
    /// No workspace is allocated. Remainders use u64 operands and results.
    /// The divisor is max(n, 1), so even a dead index(0) lane is total.
    fn emitIndexArith(self: *Conversion, frame: *Frame, op: *ir.Operation, add: bool) Error!void {
        if (op.getNumOperands() != 2) return Error.MalformedModule;
        const first = op.getOperand(0) orelse return Error.MalformedModule;
        const second = op.getOperand(1) orelse return Error.MalformedModule;
        const first_key = try signature.keyOf(first);
        const n = try signature.indexOf(first_key) orelse return Error.MalformedModule;
        const m = try signature.indexOf(try signature.keyOf(second)) orelse return Error.MalformedModule;
        if (n.rank != 1 or m.rank != 1) return Error.MalformedModule;
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const outer = try signature.splitType(try signature.keyOf(result), "sum(");
        const inner = try signature.splitType(outer[0], "sum(");
        if (!std.mem.eql(u8, outer[1], first_key) or
            !std.mem.eql(u8, inner[0], first_key) or !std.mem.eql(u8, inner[1], first_key))
            return Error.MalformedModule;
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const target = frame.target;
        const raw_a = try self.inlining.scalar(frame.environment, op, 0);
        const raw_b = try self.inlining.scalar(frame.environment, op, 1);
        if (!raw_a.type.eql(self.natural) or !raw_b.type.eql(self.natural)) return Error.MalformedModule;
        // A u64 extent is a lane value, not a signed address. Preserve its
        // bits in the signed integer attribute, including extents >= 2^63.
        const d = try place(target, (ArithDialect.ConstantOp.createInt(
            ctx,
            loc,
            self.natural,
            @bitCast(@max(n.axes()[0], 1)),
        ) catch return Error.OutOfMemory).op);
        const zero = try self.naturalConstant(target, 0);
        const no = try zeroLane(ctx, target, .boolean, false);
        const yes = try zeroLane(ctx, target, .boolean, true);
        const a = try place(target, (ArithDialect.RemOp.create(ctx, loc, raw_a, d) catch
            return Error.OutOfMemory).op);
        const b = try place(target, (ArithDialect.RemOp.create(ctx, loc, raw_b, d) catch
            return Error.OutOfMemory).op);
        if (!a.type.eql(self.natural) or !b.type.eql(self.natural)) return Error.MalformedModule;
        const gap = try place(target, (ArithDialect.SubOp.create(ctx, loc, d, a) catch
            return Error.OutOfMemory).op);
        const outside = try place(target, (ArithDialect.CmpOp.create(
            ctx,
            loc,
            if (add) .uge else .ugt,
            raw_b,
            if (add) gap else a,
        ) catch return Error.OutOfMemory).op);
        // Unselected additions/subtractions may wrap; every instruction is
        // total. The selected result is below d, without overflowing a sum.
        const wraps = try place(target, (ArithDialect.CmpOp.create(
            ctx,
            loc,
            if (add) .uge else .ugt,
            b,
            if (add) gap else a,
        ) catch return Error.OutOfMemory).op);
        const direct = if (add)
            try place(target, (ArithDialect.AddOp.create(ctx, loc, a, b) catch
                return Error.OutOfMemory).op)
        else
            try place(target, (ArithDialect.SubOp.create(ctx, loc, a, b) catch
                return Error.OutOfMemory).op);
        const crossed = if (add)
            try place(target, (ArithDialect.SubOp.create(ctx, loc, b, gap) catch
                return Error.OutOfMemory).op)
        else subtract: {
            const distance = try place(target, (ArithDialect.SubOp.create(ctx, loc, b, a) catch
                return Error.OutOfMemory).op);
            break :subtract try place(target, (ArithDialect.SubOp.create(ctx, loc, d, distance) catch
                return Error.OutOfMemory).op);
        };
        const wrapped = try self.choose(target, wraps, crossed, direct);
        const inside = try self.choose(target, outside, no, yes);
        // Checked n has exactly two tags and three rank-one payload lanes:
        // five pointers (40 bytes on native targets), below max_components.
        const lanes = [_]*ir.Value{
            inside,
            if (add) outside else no,
            if (add) zero else try self.choose(target, outside, wrapped, zero),
            if (add) try self.choose(target, outside, wrapped, zero) else zero,
            try self.choose(target, outside, zero, wrapped),
        };
        try self.inlining.bind(&frame.environment, result, try Value.fromLanes(&lanes));
    }

    /// An index from one natural per axis: its lanes are its operands, in
    /// order. A coordinate is not checked against its extent here. The Lean
    /// semantics refuses one at or past it, and the lowering writes only the
    /// coordinates of an index it holds, so no lowered program reaches that
    /// case. Every reader of index lanes is total on such a coordinate all the
    /// same: `index_eq` only compares, and `tensor_index` reads coordinate zero.
    fn emitIndex(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const shape = try signature.indexOf(try signature.keyOf(result)) orelse
            return Error.MalformedModule;
        if (op.getNumOperands() != shape.rank) return Error.MalformedModule;
        var lanes: [signature.max_rank]*ir.Value = undefined;
        for (lanes[0..shape.rank], 0..) |*lane, axis| {
            const coordinate = try self.inlining.scalar(frame.environment, op, axis);
            if (!coordinate.type.eql(self.natural)) return Error.MalformedModule;
            lane.* = coordinate;
        }
        try self.inlining.bind(&frame.environment, result, try Value.fromLanes(lanes[0..shape.rank]));
    }

    /// Validate and flatten all recursive entries before allocating the
    /// literal's buffer or creating target operations. Every stored word uses
    /// the existing recursive lane order; an empty tensor creates no stores.
    fn emitTensorLiteral(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        if (op.getNumOperands() != 0) return Error.MalformedModule;
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(result);
        _ = try signature.tensorOf(key) orelse return Error.MalformedModule;
        const count = try signature.lanesOf(key);
        const root = op.getAttr("entries") orelse return Error.MalformedModule;
        try self.literals.add(count, root);
        // Admitted literals have at most 512 lanes: 4 KiB of caller-owned
        // staging, released before the next operation, with no allocation.
        var storage: [signature.max_literal_lanes]i64 = undefined;
        const payload = try signature.literalWords(key, root, &storage);
        if (payload.len != count) return Error.MalformedModule;
        const target = frame.target;
        const to = try self.allocateLanes(target, count);
        if (count != 0) {
            // Capacity claim: aggregate lanes <=512 bound all table payloads
            // to 4096 bytes, independently of attribute bytes (bool costs 2).
            // This byte array and storage are both live: 8192 stack bytes,
            // plus the fixed symbol-name buffer. Each nonempty literal spends
            // >=11 ops, so <=372 symbols retain <=372*19 name bytes in ctx,
            // plus <=4096 payload bytes and bounded attribute/type metadata.
            // Engine metadata adds <=372 DataSymbol/DataRelocation records;
            // arena/hash growth stays under the existing region/margin gate.
            // The image owns one read-only data mapping, rounding <=4096 bytes
            // to one native page: 4 KiB on Linux x64, 16 KiB on Apple arm64.
            // The context copies staging; the mapped image outlives it.
            var table_bytes: [signature.max_literal_lanes * @sizeOf(u64)]u8 = undefined;
            for (payload, 0..) |encoded_word, position| {
                std.mem.writeInt(i64, table_bytes[position * 8 ..][0..8], encoded_word, .little);
            }
            // Capacity claim: the prefix and at most 20 decimal digits of a
            // 64-bit count fit this stack name; admitted operations are <=4096.
            var name_bytes: ["church_literal_".len + 20]u8 = undefined;
            const name = std.fmt.bufPrint(&name_bytes, "church_literal_{d}", .{self.literals.operations}) catch
                return Error.MalformedModule;
            const table_type = MemrefDialect.getMemrefType1D(self.ctx, count, self.natural, .host) catch
                return Error.OutOfMemory;
            const table = MemrefDialect.GlobalOp.create(self.ctx, ir.Location.getUnknown(), .{
                .sym_name = name,
                .memref_type = table_type,
                .alignment = @alignOf(u64),
                .constant = true,
                .initial = table_bytes[0 .. payload.len * @sizeOf(u64)],
            }) catch return Error.OutOfMemory;
            self.module.addOperation(table.op) catch return Error.OutOfMemory;
            const source = try place(target, (MemrefDialect.GetGlobalOp.create(
                self.ctx,
                ir.Location.getUnknown(),
                name,
                table_type,
            ) catch return Error.OutOfMemory).op);
            const loop = try self.forLoop(target, count, &.{});
            const body = loop.getBodyBlock();
            const index = loop.getInductionVar();
            const word = try self.loadWord(body, source, index);
            try self.storeWord(body, word, to.buffer, try self.indexSum(body, to.offset, index));
            try endLoop(self.ctx, body, &.{});
        }
        try self.inlining.bind(&frame.environment, result, .{ .view = to });
    }

    /// An entry of a tensor at an index. A coordinate at or past its extent
    /// reads coordinate zero instead, which only a dead path computes, and an
    /// index into a tensor with no entries reads nothing and is zero lanes.
    fn emitTensorIndex(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const target = frame.target;
        const operand = op.getOperand(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(operand);
        const tensor = try signature.tensorOf(key) orelse return Error.MalformedModule;
        const whole = try viewOf(try self.inlining.operand(frame.environment, op, 0));
        var storage: [max_components]*ir.Value = undefined;
        const coordinates = try (try self.inlining.operand(
            frame.environment,
            op,
            1,
        )).flatten(&storage);
        if (coordinates.len != tensor.shape.rank) return Error.MalformedModule;
        const result = op.getResult(0) orelse return Error.MalformedModule;
        if (tensor.shape.entries() == 0) {
            return self.inlining.bind(
                &frame.environment,
                result,
                try self.zeroValue(target, tensor.element),
            );
        }
        var position = try self.indexConstant(target, 0);
        for (tensor.shape.axes(), coordinates, 0..) |extent, coordinate, axis| {
            if (!coordinate.type.eql(self.natural)) return Error.MalformedModule;
            const below = ArithDialect.CmpOp.create(
                ctx,
                loc,
                .ult,
                coordinate,
                try self.naturalConstant(target, extent),
            ) catch
                return Error.OutOfMemory;
            const zero = try zeroLane(ctx, target, .natural, false);
            const kept = ArithDialect.SelectOp.create(
                ctx,
                loc,
                try place(target, below.op),
                coordinate,
                zero,
            ) catch
                return Error.OutOfMemory;
            const iteration = ArithDialect.CastOp.create(
                ctx,
                loc,
                try place(target, kept.op),
                self.index,
            ) catch
                return Error.OutOfMemory;
            const outer = if (axis == 0) position else try self.scaled(target, position, extent);
            position = try self.indexSum(target, outer, try place(target, iteration.op));
        }
        const offset = try self.scaled(target, position, try self.widthOf(tensor.element));
        const from = View{ .buffer = whole.buffer, .offset = try self.indexSum(
            target,
            whole.offset,
            offset,
        ) };
        try self.inlining.bind(
            &frame.environment,
            result,
            try self.read(target, from, tensor.element),
        );
    }

    /// Combine an entry into a running value. A maximum keeps the running
    /// value when the entry is below it or the running value is NaN, and takes
    /// the entry otherwise, so a NaN anywhere reaches the answer; a minimum is
    /// the mirror. The comparison is the ordered `lt`, false on NaN.
    fn combine(
        self: *Conversion,
        target: *ir.Block,
        kind: Reduction,
        running: *ir.Value,
        entry: *ir.Value,
    ) Error!*ir.Value {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        switch (kind) {
            .sum => return place(target, (ArithDialect.AddOp.create(ctx, loc, running, entry) catch
                return Error.OutOfMemory).op),
            .prod => return place(target, (ArithDialect.MulOp.create(ctx, loc, running, entry) catch
                return Error.OutOfMemory).op),
            .max, .min => {
                const smaller, const larger =
                    if (kind == .max) .{ entry, running } else .{ running, entry };
                const ordered = ArithDialect.CmpOp.create(ctx, loc, .lt, smaller, larger) catch
                    return Error.OutOfMemory;
                const unordered = ArithDialect.CmpOp.create(ctx, loc, .ne, running, running) catch
                    return Error.OutOfMemory;
                const yes = ArithDialect.ConstantOp.createBool(
                    ctx,
                    loc,
                    true,
                ) catch return Error.OutOfMemory;
                const keep = ArithDialect.SelectOp.create(
                    ctx,
                    loc,
                    try place(target, unordered.op),
                    try place(target, yes.op),
                    try place(target, ordered.op),
                ) catch return Error.OutOfMemory;
                const kept = ArithDialect.SelectOp.create(
                    ctx,
                    loc,
                    try place(target, keep.op),
                    running,
                    entry,
                ) catch
                    return Error.OutOfMemory;
                return place(target, kept.op);
            },
        }
    }

    fn loadReal(self: *Conversion, target: *ir.Block, from: View, position: u64) Error!*ir.Value {
        const word = try self.loadWord(
            target,
            from.buffer,
            try self.shifted(target, from.offset, position),
        );
        return self.laneOf(target, word, .real);
    }

    /// A reduction of a real tensor, by the order `reduction_partials` states.
    /// A tensor with no entries reads nothing: its sum, maximum, and minimum
    /// are zero and its product one.
    fn emitReduce(self: *Conversion, frame: *Frame, op: *ir.Operation, kind: Reduction) Error!void {
        const target = frame.target;
        const operand = op.getOperand(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(operand);
        const tensor = try signature.tensorOf(key) orelse return Error.MalformedModule;
        const element = try signature.flatOf(tensor.element);
        if (element.len != 1 or element.kinds[0] != .real) return Error.MalformedModule;
        const whole = try viewOf(try self.inlining.operand(frame.environment, op, 0));
        const entries = tensor.shape.entries();
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const value = if (entries == 0)
            try self.realConstant(target, if (kind == .prod) 1 else 0)
        else if (entries < reduction_partials) serial: {
            var running = try self.loadReal(target, whole, 0);
            for (1..entries) |position| {
                running = try self.combine(
                    target,
                    kind,
                    running,
                    try self.loadReal(target, whole, position),
                );
            }
            break :serial running;
        } else try self.emitPartials(target, kind, whole, entries);
        const answer = try self.widen(target, try signature.keyOf(result), &.{value});
        try self.inlining.bind(&frame.environment, result, answer);
    }

    /// Eight partials: the first eight entries, then one loop over each later
    /// full group of eight, then the entries past the last full group into the
    /// first partials, then the fixed tree.
    fn emitPartials(
        self: *Conversion,
        target: *ir.Block,
        kind: Reduction,
        whole: View,
        entries: u64,
    ) Error!*ir.Value {
        var partials: [reduction_partials]*ir.Value = undefined;
        for (&partials, 0..) |*partial, position| partial.* = try self.loadReal(
            target,
            whole,
            position,
        );
        const groups = entries / reduction_partials;
        if (groups > 1) {
            const start = try self.at(target, whole, reduction_partials);
            const loop = try self.forLoop(target, groups - 1, &partials);
            const body = loop.getBodyBlock();
            const offset = try self.scaled(body, loop.getInductionVar(), reduction_partials);
            const group = View{ .buffer = whole.buffer, .offset = try self.indexSum(
                body,
                start.offset,
                offset,
            ) };
            var next: [reduction_partials]*ir.Value = undefined;
            for (&next, loop.getIterArgs(), 0..) |*partial, running, position| {
                partial.* = try self.combine(
                    body,
                    kind,
                    running,
                    try self.loadReal(body, group, position),
                );
            }
            try endLoop(self.ctx, body, &next);
            for (&partials, 0..) |*partial, index| partial.* = loop.getResult(index).?;
        }
        const full = groups * reduction_partials;
        for (partials[0 .. entries - full], 0..) |*partial, position| {
            partial.* = try self.combine(
                target,
                kind,
                partial.*,
                try self.loadReal(target, whole, full + position),
            );
        }
        var width: usize = reduction_partials;
        while (width > 1) : (width /= 2) {
            for (0..width / 2) |index| {
                partials[index] = try self.combine(
                    target,
                    kind,
                    partials[2 * index],
                    partials[2 * index + 1],
                );
            }
        }
        return partials[0];
    }

    /// Store an answer that holds a list into `output` for a reader outside
    /// the program: every word of the reserved answer is zeroed, then the
    /// answer is written as any record is, so a list keeps its length and
    /// live payload, a sum its tag and the side the tag selects, and no other
    /// word keeps what the buffer or the workspace held. The work is the
    /// reserved width, which only an export pays. An answer under a loop's
    /// live flag, and a tensor of lists, are refused.
    fn exportAnswer(self: *Conversion, target: *ir.Block, value: Value) Error!void {
        const to: View = .{ .buffer = self.output, .offset = try self.indexConstant(target, 0) };
        try self.clear(target, to, self.signature.value.lanes);
        try self.write(target, value, self.signature.value_key, to);
    }

    /// Store the program's answer into `output` and return nothing. A program
    /// with a loop stores `live` first, and each payload lane only where
    /// `live` holds, zero elsewhere: a dead path's lanes were computed from
    /// zeros and need not be zero themselves. Each lane is checked against the
    /// answer's layout. An answer that holds a tensor is copied from its view.
    fn emitAnswer(self: *Conversion, target: *ir.Block, value: Value, live: ?*ir.Value) Error!void {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const offset: usize = @intFromBool(live != null);
        if (listed(self.signature.value_key)) {
            if (live != null) return Error.ResultTypeNotCarried;
            try self.exportAnswer(target, value);
        } else switch (value) {
            .view => |from| {
                if (!self.signature.value.bearing()) return Error.MalformedModule;
                if (live) |tag| {
                    const word = try self.wordOf(target, tag, .boolean);
                    try self.storeWord(
                        target,
                        word,
                        self.output,
                        try self.indexConstant(target, 0),
                    );
                }
                const to = View{ .buffer = self.output, .offset = try self.indexConstant(
                    target,
                    offset,
                ) };
                try self.copy(target, from, to, self.signature.value.lanes, live);
            },
            else => {
                var storage: [max_components]*ir.Value = undefined;
                var lanes: [max_components + 1]*ir.Value = undefined;
                const payload = try self.narrow(
                    target,
                    self.signature.value_key,
                    try value.flatten(&storage),
                    lanes[offset..][0..max_components],
                );
                if (live) |tag| {
                    lanes[0] = tag;
                    try guardLanes(ctx, target, tag, payload);
                }
                const flat = try self.signature.value.flat();
                var kinds: [max_components + 1]Kind = undefined;
                kinds[0] = .boolean;
                @memcpy(kinds[offset..][0..flat.len], flat.slice());
                const stored = lanes[0 .. offset + payload.len];
                if (stored.len != offset + flat.len) return Error.MalformedModule;
                for (stored, kinds[0..stored.len], 0..) |lane, kind, position| {
                    if (!lane.type.eql(try nativeType(ctx, Lane.of(kind)))) return Error.MalformedModule;
                    const word = try self.wordOf(target, lane, kind);
                    try self.storeWord(
                        target,
                        word,
                        self.output,
                        try self.indexConstant(target, position),
                    );
                }
            },
        }
        const returned = FuncDialect.ReturnOp.create(ctx, loc, &.{}) catch return Error.OutOfMemory;
        target.addOperation(returned.op) catch return Error.OutOfMemory;
    }

    /// Convert the innermost frame's next source operation.
    fn step(self: *Conversion) Error!void {
        const inlining = self.inlining;
        std.debug.assert(inlining.depth > 0);
        const frame = &inlining.frames[inlining.depth - 1];
        const op = frame.operations.next() orelse return Error.MalformedModule;
        const name = op.name.name;
        if (weight_owner.Mnemonic.parse(name)) |carried| switch (try weight_owner.rule(carried, op, self.weights)) {
            .linear, .structural, .reduce => {},
            else => |wide| return self.stepWeight(frame, op, wide),
        };
        if (std.mem.eql(u8, name, "church.loop")) return self.stepLoop(frame, op);
        if (std.mem.eql(u8, name, "church.yield")) return self.stepYield(frame, op);
        if (std.mem.eql(u8, name, "church.nat_add")) return self.emitNatAdd(frame, op);
        if (std.mem.eql(u8, name, "church.nat_floor")) return self.emitNatFloor(frame, op);
        if (std.mem.eql(u8, name, "church.to_positive")) return self.emitToPositive(frame, op);
        if (try self.stepStructural(frame, op)) return;
        if (try self.stepList(frame, op)) return;
        if (try self.stepTensor(frame, op)) return;
        const built = try self.stepScalar(frame, op) orelse return Error.MnemonicNotCarried;
        frame.target.addOperation(built) catch return Error.OutOfMemory;
        const source = op.getResult(0) orelse return Error.MalformedModule;
        try inlining.bind(&frame.environment, source, .{ .scalar = built.getResult(0).? });
    }

    /// An operation whose rule reads or answers a wide weight, as the table
    /// in `weight.zig` states. A rule with arithmetic is a call to its
    /// helper, so the function that applies it grows by one call.
    fn stepWeight(self: *Conversion, frame: *Frame, op: *ir.Operation, rule: weight_owner.Rule) Error!void {
        const target = frame.target;
        const emit = try weight_owner.Emit.init(self.ctx, target);
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const value: Value = switch (rule) {
            .literal => try pair(try emit.constant(.split(try realValue(op)))),
            .pi => try pair(try emit.constant(.split(std.math.pi))),
            .widen => try pair(try self.linearPair(emit, try self.linearOperand(frame, op, 0))),
            .clamp => clamp: {
                const clamped = try emitClamp(self.ctx, target, self.real, try self.linearOperand(frame, op, 0));
                break :clamp try pair(try self.linearPair(emit, try place(target, clamped)));
            },
            .narrow => .{ .scalar = try self.join(target, try self.wideOperand(frame, op, 0)) },
            .identity => try pair(try self.wideOperand(frame, op, 0)),
            .guard => guard: {
                const lanes = try self.positiveGuard(frame, op);
                const held = try self.linearPair(emit, lanes[1]);
                break :guard try Value.fromLanes(&.{ lanes[0], held.s, held.e });
            },
            .add, .mul, .div => binary: {
                const left = try self.wideOperand(frame, op, 0);
                const right = try self.wideOperand(frame, op, 1);
                const helper: weight_owner.Helper = switch (rule) {
                    .add => .sum,
                    .mul => .product,
                    else => .quotient,
                };
                const lanes = [_]*ir.Value{ left.s, left.e, right.s, right.e };
                break :binary try pair(try self.callPair(target, helper, &lanes));
            },
            .divide_linear => divide: {
                const divisor = try self.wideOperand(frame, op, 1);
                const dividend = try self.linearOperand(frame, op, 0);
                const lanes = [_]*ir.Value{ dividend, divisor.s, divisor.e };
                break :divide .{ .scalar = try self.callReal(target, .divide_linear, &lanes) };
            },
            .sqrt => root: {
                const held = try self.wideOperand(frame, op, 0);
                break :root try pair(try self.callPair(target, .root, &.{ held.s, held.e }));
            },
            .log => log: {
                const held = try self.wideOperand(frame, op, 0);
                const logged = try self.callReal(target, .logarithm, &.{ held.s, held.e });
                break :log .{ .scalar = logged };
            },
            .exp => exp: {
                const exponent = try self.linearOperand(frame, op, 0);
                break :exp try pair(try self.callPair(target, .exponential, &.{exponent}));
            },
            .linear, .structural, .reduce => unreachable,
        };
        try self.inlining.bind(&frame.environment, result, value);
    }

    fn pair(wide: weight_owner.Wide) Error!Value {
        return Value.fromLanes(&.{ wide.s, wide.e });
    }

    /// `x` in linear form, (x, 0), noted so a join answers `x` itself.
    fn linearPair(
        self: *Conversion,
        emit: weight_owner.Emit,
        x: *ir.Value,
    ) Error!weight_owner.Wide {
        const held = try emit.linear(x);
        self.linear_exponents[self.linear_written % linear_notes] = held.e;
        self.linear_written += 1;
        return held;
    }

    /// Whether `e` is the exponent lane of a pair noted in linear form. A
    /// pair not found may be in either form, which `materialize` reads alike.
    fn heldLinear(self: *const Conversion, e: *ir.Value) bool {
        const count = @min(self.linear_written, linear_notes);
        for (self.linear_exponents[0..count]) |noted| {
            if (noted == e) return true;
        }
        return false;
    }

    /// A pair as one f64: the word itself in linear form.
    fn join(self: *Conversion, target: *ir.Block, wide: weight_owner.Wide) Error!*ir.Value {
        if (self.heldLinear(wide.e)) return wide.s;
        return self.callReal(target, .materialize, &.{ wide.s, wide.e });
    }

    /// Call `helper`, which returns one f64.
    fn callReal(
        self: *Conversion,
        target: *ir.Block,
        helper: weight_owner.Helper,
        lanes: []const *ir.Value,
    ) Error!*ir.Value {
        std.debug.assert(!helper.answersPair());
        try self.define(helper);
        const loc = ir.Location.getUnknown();
        const name = helper.symbol();
        const call = FuncDialect.CallOp.create(self.ctx, loc, name, lanes, &.{self.real}) catch
            return Error.OutOfMemory;
        return place(target, call.op);
    }

    /// Call `helper`, which returns the significand and writes the exponent
    /// to the weight slot, and read the exponent back.
    fn callPair(
        self: *Conversion,
        target: *ir.Block,
        helper: weight_owner.Helper,
        lanes: []const *ir.Value,
    ) Error!weight_owner.Wide {
        std.debug.assert(helper.answersPair());
        try self.define(helper);
        var operands: [5]*ir.Value = undefined;
        operands[0] = self.work;
        @memcpy(operands[1..][0..lanes.len], lanes);
        const loc = ir.Location.getUnknown();
        const passed = operands[0 .. 1 + lanes.len];
        const name = helper.symbol();
        const call = FuncDialect.CallOp.create(self.ctx, loc, name, passed, &.{self.real}) catch
            return Error.OutOfMemory;
        const s = try place(target, call.op);
        const emit = try weight_owner.Emit.init(self.ctx, target);
        const slot = self.weight_slot.?;
        const e = try self.loadWord(target, self.work, slot.index);
        return .{ .s = s, .e = try emit.exponentOf(e) };
    }

    /// Define `helper` in the module on its first use, after the entry. A
    /// helper that answers a pair first claims the weight slot, one word of
    /// the workspace where every such helper writes its exponent and its
    /// caller reads it at once. The slot's index is defined first in the
    /// entry, so it dominates every call.
    fn define(self: *Conversion, helper: weight_owner.Helper) Error!void {
        if (self.helpers.contains(helper)) return;
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const answers_pair = helper.answersPair();
        if (answers_pair and self.weight_slot == null) {
            const word = self.workspace.need / @sizeOf(u64);
            _ = try self.allocateLanes(self.entry, 1);
            const position = std.math.cast(i64, word) orelse return Error.ShapeOverflow;
            const index = ArithDialect.ConstantOp.createInt(ctx, loc, self.index, position) catch
                return Error.OutOfMemory;
            var operations = self.entry.getOperations();
            const head = operations.next() orelse return Error.MalformedModule;
            self.entry.insertBefore(index.op, head) catch return Error.OutOfMemory;
            self.weight_slot = .{ .word = word, .index = index.getResult() };
        }
        var inputs: [5]ir.Type = undefined;
        const first: usize = @intFromBool(answers_pair);
        if (answers_pair) inputs[0] = self.work.type;
        const lanes = helper.operands();
        for (lanes, inputs[first..][0..lanes.len]) |lane, *typ| typ.* = try nativeType(ctx, lane);
        const types = inputs[0 .. first + lanes.len];
        const name = helper.symbol();
        const function = FuncDialect.FuncOp.create(ctx, loc, name, types, &.{self.real}) catch
            return Error.OutOfMemory;
        ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
        self.module.addOperation(function.op) catch return Error.OutOfMemory;
        const block = function.getEntryBlock();
        const arguments = block.arguments.items;
        const emit = try weight_owner.Emit.init(ctx, block);
        const returned = switch (try emit.helper(helper, arguments[first..])) {
            .pair => |wide| pair: {
                const slot = try self.indexConstant(block, self.weight_slot.?.word);
                try self.storeWord(block, try emit.wordOf(wide.e), arguments[0], slot);
                break :pair wide.s;
            },
            .real => |x| x,
        };
        const ret = FuncDialect.ReturnOp.create(ctx, loc, &.{returned}) catch
            return Error.OutOfMemory;
        block.addOperation(ret.op) catch return Error.OutOfMemory;
        // A helper stays inside the target's operation bound, so only the
        // function that calls it can meet that bound.
        if (engine.function_operations) |bound| std.debug.assert(operationsIn(block) <= bound);
        self.helpers.insert(helper);
    }

    /// Operand `index` of `op` as one f64 lane.
    fn linearOperand(
        self: *Conversion,
        frame: *Frame,
        op: *ir.Operation,
        index: usize,
    ) Error!*ir.Value {
        const value = try self.inlining.scalar(frame.environment, op, index);
        if (!value.type.eql(self.real)) return Error.MalformedModule;
        return value;
    }

    /// Operand `index` of `op` as a weight's two lanes, in either form.
    fn wideOperand(
        self: *Conversion,
        frame: *Frame,
        op: *ir.Operation,
        index: usize,
    ) Error!weight_owner.Wide {
        const pack = switch (try self.inlining.operand(frame.environment, op, index)) {
            .pack => |pack| pack,
            else => return Error.MalformedModule,
        };
        if (pack.len != 2 or !pack.items[0].type.eql(self.real)) return Error.MalformedModule;
        const exponent = try nativeType(self.ctx, .exponent);
        if (!pack.items[1].type.eql(exponent)) return Error.MalformedModule;
        return .{ .s = pack.items[0], .e = pack.items[1] };
    }

    /// The lanes the walk holds for a value of type `key` whose words, as
    /// memory and the caller hold them, are `linear`: each weight's word
    /// split exactly into its significand and exponent.
    fn widen(
        self: *Conversion,
        target: *ir.Block,
        key: []const u8,
        linear: []const *ir.Value,
    ) Error!Value {
        const flat = try weight_owner.Flat.of(key, self.weights);
        if (flat.len == linear.len) return Value.fromLanes(linear);
        const emit = try weight_owner.Emit.init(self.ctx, target);
        var lanes: [max_components]*ir.Value = undefined;
        var cursor: usize = 0;
        for (linear) |lane| {
            if (cursor == flat.len) return Error.MalformedModule;
            if (flat.wide(cursor)) {
                const held = try self.linearPair(emit, lane);
                lanes[cursor], lanes[cursor + 1] = .{ held.s, held.e };
                cursor += 2;
            } else {
                lanes[cursor] = lane;
                cursor += 1;
            }
        }
        if (cursor != flat.len) return Error.MalformedModule;
        return Value.fromLanes(lanes[0..cursor]);
    }

    /// The words of a value of type `key` whose lanes are `wide`, written to
    /// `output`: each weight joined into one f64, rounded once.
    fn narrow(
        self: *Conversion,
        target: *ir.Block,
        key: []const u8,
        wide: []const *ir.Value,
        output: *[max_components]*ir.Value,
    ) Error![]*ir.Value {
        const flat = try weight_owner.Flat.of(key, self.weights);
        if (wide.len != flat.len) return Error.MalformedModule;
        var cursor: usize = 0;
        var count: usize = 0;
        for (0..flat.len) |_| {
            if (cursor == flat.len) break;
            if (flat.wide(cursor)) {
                output[count] = try self.join(target, .{ .s = wide[cursor], .e = wide[cursor + 1] });
                cursor += 2;
            } else {
                output[count] = wide[cursor];
                cursor += 1;
            }
            count += 1;
        }
        return output[0..count];
    }

    /// A loop converts at every position, another loop's attempt included,
    /// and an attempt reached through an applied closure.
    fn stepLoop(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        if (!self.signature.looped) return Error.MalformedModule;
        try self.emitLoop(frame, op);
    }

    /// Operations that bind lanes or push frames rather than build one scalar.
    /// Answers whether `op` was one of them.
    fn stepStructural(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!bool {
        const name = op.name.name;
        const inlining = self.inlining;
        if (std.mem.eql(u8, name, "church.lam")) {
            try emitLam(inlining, frame, op);
        } else if (std.mem.eql(u8, name, "church.app")) {
            try emitApp(inlining, frame, op);
        } else if (std.mem.eql(u8, name, "church.unit")) {
            const result = op.getResult(0) orelse return Error.MalformedModule;
            try inlining.bind(&frame.environment, result, try Value.fromLanes(&.{}));
        } else if (std.mem.eql(u8, name, "church.pair")) {
            try self.emitPair(frame, op);
        } else if (either(name, "church.first", "church.second")) {
            try self.emitProjection(frame, op);
        } else if (either(name, "church.inl", "church.inr")) {
            try self.emitInjection(frame, op);
        } else if (std.mem.eql(u8, name, "church.select")) {
            try self.emitSelect(frame, op);
        } else if (either(name, "church.case", "church.value_case")) {
            try self.emitCase(frame, op);
        } else if (either(name, "church.interval_to_real", "church.interval_to_nnreal") or
            either(name, "church.nnreal_to_real", "church.positive_to_real") or
            std.mem.eql(u8, name, "church.positive_to_nnreal"))
        {
            const value = try inlining.scalar(frame.environment, op, 0);
            if (!value.type.eql(self.real)) return Error.MalformedModule;
            const result = op.getResult(0) orelse return Error.MalformedModule;
            try inlining.bind(&frame.environment, result, .{ .scalar = value });
        } else if (std.mem.eql(u8, name, "church.ret")) {
            const value = try inlining.operand(frame.environment, op, 0);
            const result = op.getResult(0) orelse return Error.MalformedModule;
            try inlining.bind(&frame.environment, result, value);
        } else return false;
        return true;
    }

    /// The record the plan retained for the list type `key`, whose element
    /// width must be the one the element's lanes take. A type the plan
    /// retained no record for is not carried: the checker visited no
    /// operation that produces it.
    fn recordOf(self: *const Conversion, key: []const u8) Error!list_owner.Layout {
        const plan = self.lists orelse return Error.MalformedModule;
        if (!std.mem.startsWith(u8, key, "list(")) return Error.MalformedModule;
        const retained = for (plan.layouts) |layout| {
            if (std.mem.eql(u8, layout.key, key)) break layout;
        } else return Error.ResultTypeNotCarried;
        const found = retained.record orelse return Error.MalformedModule;
        const element = key["list(".len .. key.len - 1];
        if (found.element_lanes != try signature.lanesOf(element)) return Error.MalformedModule;
        return found;
    }

    /// `list_view` as its own record: a tag, zero for the empty list, then
    /// the head and the tail's record. The head and the tail's live payload
    /// are read and copied inside the nonempty branch, so an empty list has
    /// nothing read, and the tail no longer borrows the list it came from.
    fn emitView(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const target = frame.target;
        const source = try self.inlining.operand(frame.environment, op, 0);
        if (source != .list) return Error.MalformedModule;
        const operand = op.getOperand(0) orelse return Error.MalformedModule;
        const record = try self.recordOf(try signature.keyOf(operand));
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const to = try self.allocate(target, try signature.keyOf(result));
        const emit: list_owner.Emit = .{ .words = self.words() };
        const viewed = try emit.view(target, record, source.list);
        const tag = try self.wordOf(target, viewed.nonempty, .boolean);
        try self.storeWord(target, tag, to.buffer, to.offset);
        const branch = ScfDialect.IfOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            viewed.nonempty,
            &.{},
        ) catch return Error.OutOfMemory;
        target.addOperation(branch.op) catch return Error.OutOfMemory;
        const held = branch.getThenBlock();
        const head = try self.at(held, to, 1);
        try self.copy(held, viewed.head, head, record.element_lanes, null);
        const tail = try self.at(held, to, 1 + record.element_lanes);
        try emit.materialize(held, record, viewed.tail, tail);
        try endLoop(self.ctx, held, &.{});
        try endLoop(self.ctx, branch.getElseBlock().?, &.{});
        try self.inlining.bind(&frame.environment, result, .{ .view = to });
    }

    /// `list_nil`, `list_cons`, `list_fold` and `list_iterate` under a checked plan. Each
    /// emitted nil or cons reserves its own record in the workspace, sized by
    /// the descriptor the plan retained for its result, so the destination
    /// overlaps neither the head nor the tail. A cons writes the tail's
    /// payload and its head before the list is bound. Answers whether `op`
    /// was one of them.
    fn stepList(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!bool {
        const name = op.name.name;
        const cons = std.mem.eql(u8, name, "church.list_cons");
        const fold = std.mem.eql(u8, name, "church.list_fold");
        const view = std.mem.eql(u8, name, "church.list_view");
        const iterate = std.mem.eql(u8, name, "church.list_iterate");
        if (!cons and !fold and !view and !iterate and !std.mem.eql(u8, name, "church.list_nil")) {
            return false;
        }
        if (self.lists == null) return false;
        if (fold or iterate) {
            try self.emitWalk(frame, op, if (fold) .fold else .iterate);
            return true;
        }
        if (view) {
            try self.emitView(frame, op);
            return true;
        }
        const target = frame.target;
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(result);
        const record = try self.recordOf(key);
        const emit: list_owner.Emit = .{ .words = self.words() };
        const to = try self.allocateLanes(target, record.lanes);
        if (!cons) {
            const empty = try emit.empty(target, to);
            try self.inlining.bind(&frame.environment, result, .{ .list = empty });
            return true;
        }
        const tail = try self.inlining.operand(frame.environment, op, 1);
        if (tail != .list) return Error.MalformedModule;
        // No list of a zero-capacity type is one longer than another.
        if (record.capacity == 0) return Error.ResultTypeNotCarried;
        const placed = try emit.prepend(target, record, tail.list, to);
        const head = try self.inlining.operand(frame.environment, op, 0);
        try self.write(target, head, key["list(".len .. key.len - 1], placed.head);
        try self.inlining.bind(&frame.environment, result, .{ .list = placed.list });
        return true;
    }

    /// One of two values by a Boolean.
    fn choose(
        self: *Conversion,
        target: *ir.Block,
        condition: *ir.Value,
        on_true: *ir.Value,
        on_false: *ir.Value,
    ) Error!*ir.Value {
        return place(target, (ArithDialect.SelectOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            condition,
            on_true,
            on_false,
        ) catch return Error.OutOfMemory).op);
    }

    /// Carry a `list_fold` or a `list_iterate` to one `scf.while` over the
    /// list, the accumulator, and `live` in a program with a loop. It tests
    /// before it reads, so an empty list loads nothing.
    ///
    /// A fold carries the elements left and takes the last element first,
    /// which is the source's right fold. Each iteration applies the step's
    /// outer lambda to the element and the lambda that answers to the
    /// accumulator, through the frames an application uses. An iterate
    /// carries the next element's place from zero and takes the first element
    /// first, so the draws in its region run in the list's order, and each
    /// iteration runs the region once on the element and the state.
    ///
    /// An accumulator that holds no tensor and no list is carried as its
    /// lanes. A list accumulator is not carried: it lives in two records the
    /// iterations write in turn, each disjoint from the source and from what
    /// the step builds, and the loop carries which one holds it. The start is
    /// copied into the first, and after the loop the held record is copied to
    /// a third, the walk's own, so the two are scratch once the walk ends.
    /// Any other accumulator is refused, and so is a walk reached while a
    /// fold's step is open, or an iterate reached in an iterate's region.
    fn emitWalk(self: *Conversion, frame: *Frame, op: *ir.Operation, walk: Walk) Error!void {
        const ctx = self.ctx;
        const inlining = self.inlining;
        const target = frame.target;
        if (self.fold != null) return Error.MnemonicNotCarried;
        if (walk == .iterate and self.iterate != null) return Error.MnemonicNotCarried;
        const first: usize = @intFromBool(walk == .fold);
        var stepped: Closure = undefined;
        var body: *ir.Block = undefined;
        if (walk == .fold) {
            stepped = switch (try inlining.operand(frame.environment, op, 0)) {
                .closure => |closure| closure,
                else => return Error.MalformedModule,
            };
        } else {
            const region = op.getRegion(0) orelse return Error.MalformedModule;
            if (!region.hasOneBlock()) return Error.MalformedModule;
            body = region.getEntryBlock() orelse return Error.MalformedModule;
        }
        const start = try inlining.operand(frame.environment, op, first);
        const source = switch (try inlining.operand(frame.environment, op, first + 1)) {
            .list => |list| list,
            else => return Error.MalformedModule,
        };
        const source_key = try signature.keyOf(op.getOperand(first + 1) orelse return Error.MalformedModule);
        const elements = try self.recordOf(source_key);
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const key = try signature.keyOf(result);
        const emit: list_owner.Emit = .{ .words = self.words() };
        var carried: [max_components + 2]*ir.Value = undefined;
        var types: [max_components + 2]ir.Type = undefined;
        carried[0] = if (walk == .fold) source.length else try zeroLane(ctx, target, .natural, false);
        var count: usize = 1;
        var records: ?struct { layout: list_owner.Layout, turn: [2]View, kept: View } = null;
        if (std.mem.startsWith(u8, key, "list(")) {
            const layout = try self.recordOf(key);
            records = .{ .layout = layout, .turn = .{
                try self.allocateLanes(target, layout.lanes),
                try self.allocateLanes(target, layout.lanes),
            }, .kept = try self.allocateLanes(target, layout.lanes) };
            if (start != .list) return Error.MalformedModule;
            try emit.materialize(target, layout, start.list, records.?.turn[0]);
            carried[1] = try zeroLane(ctx, target, .boolean, false);
            count = 2;
        } else {
            if (try resident(key)) return Error.ResultTypeNotCarried;
            const lanes = try start.flatten(carried[1..][0..max_components]);
            if (lanes.len > max_loop_lanes) {
                return signature.refuse(Error.LoopLanesExceeded, 0, lanes.len);
            }
            count = 1 + lanes.len;
        }
        if (frame.live) |live| {
            carried[count] = live;
            count += 1;
        }
        for (carried[0..count], types[0..count]) |value, *typ| typ.* = value.type;
        const loop = ScfDialect.WhileOp.create(
            ctx,
            ir.Location.getUnknown(),
            carried[0..count],
            types[0..count],
        ) catch return Error.OutOfMemory;
        target.addOperation(loop.op) catch return Error.OutOfMemory;
        const before = loop.getBeforeBlock();
        const after = loop.getAfterBlock();
        if (before.arguments.items.len != count or after.arguments.items.len != count) {
            return Error.MalformedModule;
        }
        const left = try place(before, (ArithDialect.CmpOp.create(
            ctx,
            ir.Location.getUnknown(),
            .ne,
            before.arguments.items[0],
            if (walk == .fold) try zeroLane(ctx, before, .natural, false) else source.length,
        ) catch return Error.OutOfMemory).op);
        before.addOperation((ScfDialect.ConditionOp.create(
            ctx,
            ir.Location.getUnknown(),
            left,
            before.arguments.items,
        ) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;
        const held = after.arguments.items;
        const one = try self.naturalConstant(after, 1);
        const remaining = try place(after, if (walk == .fold)
            (ArithDialect.SubOp.create(ctx, ir.Location.getUnknown(), held[0], one) catch
                return Error.OutOfMemory).op
        else
            (ArithDialect.AddOp.create(ctx, ir.Location.getUnknown(), held[0], one) catch
                return Error.OutOfMemory).op);
        const element = try self.read(
            after,
            try emit.element(after, elements, source, if (walk == .fold) remaining else held[0]),
            source_key["list(".len .. source_key.len - 1],
        );
        const payload = count - 1 - @intFromBool(frame.live != null);
        var fold: Fold = .{ .remaining = remaining, .accumulator = undefined };
        if (records) |owned| {
            const second = held[1];
            const from: View = .{ .buffer = self.work, .offset = try self.choose(
                after,
                second,
                owned.turn[1].offset,
                owned.turn[0].offset,
            ) };
            fold.accumulator = .{ .list = try emit.span(after, from) };
            fold.list = .{
                .record = owned.layout,
                .to = .{ .buffer = self.work, .offset = try self.choose(
                    after,
                    second,
                    owned.turn[0].offset,
                    owned.turn[1].offset,
                ) },
                .held = try self.choose(
                    after,
                    second,
                    try zeroLane(ctx, after, .boolean, false),
                    try zeroLane(ctx, after, .boolean, true),
                ),
            };
        } else fold.accumulator = try Value.fromLanes(held[1..][0..payload]);
        const live = if (frame.live != null) held[count - 1] else null;
        if (walk == .fold) {
            self.fold = fold;
            try inlining.push(stepped, element, null, after, false, live);
            inlining.frames[inlining.depth - 1].fold = .element;
        } else {
            self.iterate = fold;
            try inlining.pushIterate(body, frame.environment, after, element, fold.accumulator, live);
        }
        if (frame.live != null) frame.live = loop.op.getResult(count - 1).?;
        if (records) |owned| {
            const last: View = .{ .buffer = self.work, .offset = try self.choose(
                target,
                loop.op.getResult(1).?,
                owned.turn[1].offset,
                owned.turn[0].offset,
            ) };
            try emit.materialize(target, owned.layout, try emit.span(target, last), owned.kept);
            const kept = try emit.span(target, owned.kept);
            return inlining.bind(&frame.environment, result, .{ .list = kept });
        }
        var lanes: [max_components]*ir.Value = undefined;
        for (lanes[0..payload], 1..) |*lane, index| lane.* = loop.op.getResult(index).?;
        try inlining.bind(&frame.environment, result, try Value.fromLanes(lanes[0..payload]));
    }

    /// End a frame of a fold's step or an iterate's region. A fold's outer
    /// lambda answers the lambda the accumulator is applied to, in the same
    /// block. That one's yield, or the region's, ends the iteration: a list
    /// result is copied to the record this iteration writes, and the loop
    /// carries on with what is left.
    fn foldYield(
        self: *Conversion,
        stage: Stage,
        target: *ir.Block,
        value: Value,
        live: ?*ir.Value,
    ) Error!void {
        const open = if (stage == .iterate) &self.iterate else &self.fold;
        const fold = open.* orelse return Error.MalformedModule;
        if (stage == .element) {
            if (value != .closure) return Error.MalformedModule;
            try self.inlining.push(value.closure, fold.accumulator, null, target, false, live);
            self.inlining.frames[self.inlining.depth - 1].fold = .accumulator;
            return;
        }
        open.* = null;
        var carried: [max_components + 2]*ir.Value = undefined;
        carried[0] = fold.remaining;
        var count: usize = 2;
        if (fold.list) |list| {
            if (value != .list) return Error.MalformedModule;
            const emit: list_owner.Emit = .{ .words = self.words() };
            try emit.materialize(target, list.record, value.list, list.to);
            carried[1] = list.held;
        } else count = 1 + (try value.flatten(carried[1..][0..max_components])).len;
        if (live) |tag| {
            carried[count] = tag;
            count += 1;
        }
        try endLoop(self.ctx, target, carried[0..count]);
    }

    /// Operations on tensors and indexes, and the categorical draw. Answers
    /// whether `op` was one of them.
    fn stepTensor(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!bool {
        const name = op.name.name;
        if (std.mem.eql(u8, name, "church.tabulate")) {
            try self.emitMap(frame, op, false);
        } else if (std.mem.eql(u8, name, "church.vmap")) {
            try self.emitMap(frame, op, true);
        } else if (std.mem.eql(u8, name, "church.tensor_index")) {
            try self.emitTensorIndex(frame, op);
        } else if (either(name, "church.index_add", "church.index_sub")) {
            try self.emitIndexArith(frame, op, std.mem.eql(u8, name, "church.index_add"));
        } else if (std.mem.eql(u8, name, "church.index_eq")) {
            try self.emitIndexEq(frame, op);
        } else if (std.mem.eql(u8, name, "church.index")) {
            try self.emitIndex(frame, op);
        } else if (std.mem.eql(u8, name, "church.tensor")) {
            try self.emitTensorLiteral(frame, op);
        } else if (std.mem.eql(u8, name, "church.categorical")) {
            try self.emitCategorical(frame, op);
        } else if (reduction(name)) |kind| {
            try self.emitReduce(frame, op, kind);
        } else return false;
        return true;
    }

    /// Operations that build one scalar, which `step` adds and binds. Answers
    /// null for a mnemonic that is not carried.
    fn stepScalar(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!?*ir.Operation {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const name = op.name.name;
        const inlining = self.inlining;
        const environment = frame.environment;
        if (std.mem.eql(u8, name, "church.uniform")) return try self.emitUniform();
        if (analytic(name)) |kind| {
            return try analyticOp(ctx, frame.target, kind, try inlining.scalar(environment, op, 0));
        }
        if (binary(name)) |kind| return try self.emitBinary(frame, op, kind);
        const rational = either(name, "church.interval", "church.real");
        if (rational or either(name, "church.nnreal", "church.positive")) {
            const value = try realValue(op);
            return (ArithDialect.ConstantOp.createFloat(ctx, loc, self.real, value) catch
                return Error.OutOfMemory).op;
        }
        if (std.mem.eql(u8, name, "church.bool")) {
            const attr = op.getAttrAs(ir.Attribute.BoolAttr, "value") orelse
                return Error.MalformedModule;
            return (ArithDialect.ConstantOp.createBool(ctx, loc, attr.getValue()) catch
                return Error.OutOfMemory).op;
        }
        if (std.mem.eql(u8, name, "church.nat")) {
            const value = try integerAttribute(op, "value");
            if (value < 0) return Error.MalformedModule;
            return (ArithDialect.ConstantOp.createInt(ctx, loc, self.natural, value) catch
                return Error.OutOfMemory).op;
        }
        if (std.mem.eql(u8, name, "church.nat_to_real")) {
            const value = try inlining.scalar(environment, op, 0);
            if (!value.type.eql(self.natural)) return Error.MalformedModule;
            // The u64 source type selects unsigned conversion. Every input,
            // including an exhausted loop's zero lane, has a finite f64 image.
            return (ArithDialect.CastOp.create(ctx, loc, value, self.real) catch
                return Error.OutOfMemory).op;
        }
        if (std.mem.eql(u8, name, "church.atom")) {
            const value = op.getAttrAs(ir.Attribute.StringAttr, "value") orelse
                return Error.MalformedModule;
            const index = self.signature.atoms.index(value.getValue()) orelse
                return Error.MalformedModule;
            return (ArithDialect.ConstantOp.createInt(ctx, loc, self.natural, @intCast(index)) catch
                return Error.OutOfMemory).op;
        }
        if (std.mem.eql(u8, name, "church.nat_sub")) return try self.emitNatSub(frame, op);
        if (std.mem.eql(u8, name, "church.nat_lt")) return try self.emitNatLt(frame, op);
        if (std.mem.eql(u8, name, "church.atom_eq")) {
            const left = try inlining.scalar(environment, op, 0);
            const right = try inlining.scalar(environment, op, 1);
            if (!left.type.eql(self.natural) or !right.type.eql(self.natural)) return Error.MalformedModule;
            return (ArithDialect.CmpOp.create(ctx, loc, .eq, left, right) catch
                return Error.OutOfMemory).op;
        }
        if (either(name, "church.interval_lt", "church.real_lt")) {
            const left = try inlining.scalar(environment, op, 0);
            const right = try inlining.scalar(environment, op, 1);
            return (ArithDialect.CmpOp.create(ctx, loc, .lt, left, right) catch
                return Error.OutOfMemory).op;
        }
        if (std.mem.eql(u8, name, "church.real_neg")) {
            const value = try inlining.scalar(environment, op, 0);
            return (ArithDialect.NegOp.create(ctx, loc, value) catch return Error.OutOfMemory).op;
        }
        if (std.mem.eql(u8, name, "church.to_nnreal")) {
            const value = try inlining.scalar(environment, op, 0);
            return try emitClamp(ctx, frame.target, self.real, value);
        }
        return null;
    }

    /// The two natural operands of `op`, as u64 lanes.
    fn naturalOperands(self: *Conversion, frame: *Frame, op: *ir.Operation) Error![2]*ir.Value {
        const left = try self.inlining.scalar(frame.environment, op, 0);
        const right = try self.inlining.scalar(frame.environment, op, 1);
        if (!left.type.eql(self.natural) or !right.type.eql(self.natural)) return Error.MalformedModule;
        return .{ left, right };
    }

    /// `a + b` wraps at `2^64`. A wrapped sum is below `a`, and a live lane
    /// whose sum wrapped latches the status word, so the call refuses rather
    /// than answer a natural that disagrees with ℕ.
    fn emitNatAdd(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const target = frame.target;
        const operands = try self.naturalOperands(frame, op);
        const sum = ArithDialect.AddOp.create(ctx, loc, operands[0], operands[1]) catch
            return Error.OutOfMemory;
        const total = try place(target, sum.op);
        const fits = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .uge, total, operands[0]) catch
            return Error.OutOfMemory).op);
        try self.latchStatus(frame, fits);
        const result = op.getResult(0) orelse return Error.MalformedModule;
        try self.inlining.bind(&frame.environment, result, .{ .scalar = total });
    }

    /// `⌊x⌋` at `x ≥ 0` and zero below, as `natFloor`. A live lane whose `x` is
    /// NaN, `±∞` or at least `2^64` has no natural in the lane, so it latches
    /// the status word and the call refuses. The cast reads `x` only where
    /// `0 ≤ x < 2^64` and zero elsewhere, so it never leaves its range, and it
    /// truncates, which is the floor at `x ≥ 0`. Each comparison is ordered,
    /// so NaN fails both bounds.
    fn emitNatFloor(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const target = frame.target;
        const value = try self.inlining.scalar(frame.environment, op, 0);
        if (!value.type.eql(self.real)) return Error.MalformedModule;
        const zero = try self.realConstant(target, 0);
        const top = try self.realConstant(target, 0x1p64);
        const bottom = try self.realConstant(target, -std.math.inf(f64));
        const above = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .gt, value, bottom) catch
            return Error.OutOfMemory).op);
        const below = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .lt, value, top) catch
            return Error.OutOfMemory).op);
        try self.latchStatus(frame, try place(target, (ArithDialect.AndOp.create(ctx, loc, above, below) catch
            return Error.OutOfMemory).op));
        const nonnegative = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .ge, value, zero) catch
            return Error.OutOfMemory).op);
        const inside = try place(target, (ArithDialect.AndOp.create(ctx, loc, nonnegative, below) catch
            return Error.OutOfMemory).op);
        const kept = try place(target, (ArithDialect.SelectOp.create(ctx, loc, inside, value, zero) catch
            return Error.OutOfMemory).op);
        const floor = try place(target, (ArithDialect.CastOp.create(ctx, loc, kept, self.natural) catch
            return Error.OutOfMemory).op);
        const result = op.getResult(0) orelse return Error.MalformedModule;
        try self.inlining.bind(&frame.environment, result, .{ .scalar = floor });
    }

    /// The positive guard: `inr x` where `x > 0` and `inl ()` elsewhere. The
    /// comparison is ordered, so NaN answers `inl`, and so does `-0`. An `inl`
    /// keeps its payload lane at zero, as an injection does.
    fn emitToPositive(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const lanes = try self.positiveGuard(frame, op);
        try self.inlining.bind(&frame.environment, result, try Value.fromLanes(&lanes));
    }

    /// The guard's tag and payload lanes, in that order.
    fn positiveGuard(self: *Conversion, frame: *Frame, op: *ir.Operation) Error![2]*ir.Value {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const target = frame.target;
        const value = try self.inlining.scalar(frame.environment, op, 0);
        if (!value.type.eql(self.real)) return Error.MalformedModule;
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const layout = try signature.flatOf(try signature.keyOf(result));
        if (layout.len != 2 or layout.kinds[0] != .boolean or layout.kinds[1] != .real)
            return Error.MalformedModule;
        const zero = try self.realConstant(target, 0);
        const positive = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .gt, value, zero) catch
            return Error.OutOfMemory).op);
        const payload = try place(target, (ArithDialect.SelectOp.create(ctx, loc, positive, value, zero) catch
            return Error.OutOfMemory).op);
        return .{ positive, payload };
    }

    /// `a - b` truncated at zero, as `Nat.sub`: `select(a < b, 0, a - b)`.
    fn emitNatSub(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const target = frame.target;
        const operands = try self.naturalOperands(frame, op);
        const below = try place(target, (ArithDialect.CmpOp.create(ctx, loc, .ult, operands[0], operands[1]) catch
            return Error.OutOfMemory).op);
        const difference = try place(target, (ArithDialect.SubOp.create(ctx, loc, operands[0], operands[1]) catch
            return Error.OutOfMemory).op);
        return (ArithDialect.SelectOp.create(ctx, loc, below, try self.naturalConstant(target, 0), difference) catch
            return Error.OutOfMemory).op;
    }

    /// `a < b` on naturals, an unsigned comparison.
    fn emitNatLt(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!*ir.Operation {
        const operands = try self.naturalOperands(frame, op);
        return (ArithDialect.CmpOp.create(self.ctx, ir.Location.getUnknown(), .ult, operands[0], operands[1]) catch
            return Error.OutOfMemory).op;
    }

    /// A draw calls the runtime's uniform, declared once per module. A function
    /// entry may not draw: each call would draw its captures again.
    fn emitUniform(self: *Conversion) Error!*ir.Operation {
        if (self.signature.applied) return Error.EffectfulFunction;
        const loc = ir.Location.getUnknown();
        const real = self.real;
        if (!self.declared_uniform) {
            const declaration = FuncDialect.FuncOp.createDeclaration(
                self.ctx,
                loc,
                uniform_symbol,
                &.{},
                &.{real},
            ) catch return Error.OutOfMemory;
            self.module.addOperation(declaration.op) catch return Error.OutOfMemory;
            self.declared_uniform = true;
        }
        const call = FuncDialect.CallOp.create(self.ctx, loc, uniform_symbol, &.{}, &.{real}) catch
            return Error.OutOfMemory;
        return call.op;
    }

    /// Binary arithmetic. A division selects zero at a zero divisor, which is
    /// the source's convention.
    fn emitBinary(
        self: *Conversion,
        frame: *Frame,
        op: *ir.Operation,
        kind: Binary,
    ) Error!*ir.Operation {
        const ctx = self.ctx;
        const loc = ir.Location.getUnknown();
        const left = try self.inlining.scalar(frame.environment, op, 0);
        const right = try self.inlining.scalar(frame.environment, op, 1);
        const built = try binaryOp(ctx, kind, left, right);
        if (kind != .div) return built;
        const target = frame.target;
        target.addOperation(built) catch return Error.OutOfMemory;
        const zero = ArithDialect.ConstantOp.createFloat(ctx, loc, self.real, 0) catch
            return Error.OutOfMemory;
        target.addOperation(zero.op) catch return Error.OutOfMemory;
        const floor = zero.op.getResult(0).?;
        const is_zero = ArithDialect.CmpOp.create(ctx, loc, .eq, right, floor) catch
            return Error.OutOfMemory;
        target.addOperation(is_zero.op) catch return Error.OutOfMemory;
        const quotient = built.getResult(0).?;
        const zero_divisor = is_zero.op.getResult(0).?;
        const guarded = ArithDialect.SelectOp.create(ctx, loc, zero_divisor, floor, quotient) catch
            return Error.OutOfMemory;
        return guarded.op;
    }

    /// End a frame: an attempt's yield, a store of a result that holds a
    /// tensor, a branch's yield with its `live`, a closure's result with its
    /// `live`, the entry's application, or the return. The entry's
    /// application reuses the ending frame's slot, so its fields are read
    /// before the frame is popped.
    fn stepYield(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
        const ctx = self.ctx;
        const inlining = self.inlining;
        if (frame.operations.next() != null) return Error.MalformedModule;
        const target = frame.target;
        const value = try inlining.operand(frame.environment, op, 0);
        const destination = frame.destination;
        const branch = frame.branch;
        const attempt = frame.attempt;
        const live = frame.live;
        const store = frame.store;
        const stage = frame.fold;
        if (frame.prefix_base) |base| self.prefix_count = base;
        inlining.depth -= 1;
        if (stage != .none) return self.foldYield(stage, target, value, live);
        if (attempt) |entered| {
            const tag = live orelse return Error.MalformedModule;
            if (store) |written| {
                return self.emitAttemptStore(target, entered, tag, value, written);
            }
            return emitAttemptYield(ctx, target, entered, tag, value);
        }
        if (store) |written| {
            try self.write(target, value, written.key, written.to);
            return emitBranchYield(ctx, target, try Value.fromLanes(&.{}), live);
        }
        if (branch) return emitBranchYield(ctx, target, value, live);
        if (destination) |source| {
            if (inlining.depth == 0) return Error.MalformedModule;
            const caller = &inlining.frames[inlining.depth - 1];
            caller.live = live;
            return inlining.bind(&caller.environment, source, value);
        }
        if (self.signature.applied and !self.applied_entry) {
            const closure = switch (value) {
                .closure => |closure| closure,
                else => return Error.MalformedModule,
            };
            self.applied_entry = true;
            return inlining.push(closure, self.argument, null, self.entry, false, live);
        }
        try self.emitAnswer(target, value, live);
    }
};

/// Convert a program to `sample(in, out, work)`, counting the workspace its
/// tensors need into `workspace.need` and refusing past `workspace.budget`.
/// Exact literals first round here; the resulting arithmetic uses f64, with
/// Ch's explicit zero-divisor convention. Products and tagged sums that hold
/// no tensor flatten to bounded scalar lanes inside the function, and values
/// that hold one live in the workspace. Case regions emit lazy scf branches; only selected branches
/// consume draws. Statically known closures inline through bounded frames. A
/// function entry may capture pure values; effectful construction is refused
/// because drawing its captures again on each call would change the source
/// meaning.
pub fn convert(ctx: *ir.Context, module: *ir.Operation, workspace: *Workspace) Error!*ir.Operation {
    return convertWith(ctx, module, workspace, .{});
}

/// Refuse a plan and a signature that do not describe one program: the
/// argument's and the value's keys and lanes as both retain them, and the
/// answer's lanes as the value's and the loop's tag. Nothing is derived here.
fn agree(plan: *const list_owner.Plan, shape: *const signature.Signature) Error!void {
    const tag: u64 = @intFromBool(shape.looped);
    const answer = std.math.add(u64, shape.value.lanes, tag) catch return Error.MalformedModule;
    if (!std.mem.eql(u8, shape.argument_key, plan.input.key) or
        !std.mem.eql(u8, shape.value_key, plan.output.key) or
        shape.arguments.lanes != plan.input.lanes or
        shape.value.lanes != plan.output.lanes or
        shape.answer_lanes != answer) return Error.MalformedModule;
}

/// `convert`, with the `Options` a test may change. Hoisting moves operations
/// of `module` in place, so a module converts unhoisted before it converts
/// hoisted, if at all.
pub fn convertWith(
    ctx: *ir.Context,
    module: *ir.Operation,
    workspace: *Workspace,
    options: Options,
) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    const body = try signature.programBlock(try signature.programOf(module));
    if ((options.lists == null) != (options.signature == null)) return Error.MalformedModule;
    const shape = if (options.signature) |qualified| qualified.* else try signature.of(module);
    if (options.lists) |plan| {
        if (options.hoist or plan.module != module) return Error.MalformedModule;
        try agree(plan, &shape);
    }
    if (options.hoist) _ = try hoist.run(body);
    const real = ArithDialect.getScalarType(ctx, .f64) catch return Error.OutOfMemory;
    const natural = ArithDialect.getScalarType(ctx, .u64) catch return Error.OutOfMemory;
    const index = ArithDialect.getIndexType(ctx) catch return Error.OutOfMemory;
    const words = MemrefDialect.getMemrefTypeDynamic(ctx, natural, .host) catch
        return Error.OutOfMemory;
    const converted = BuiltinDialect.ModuleOp.create(ctx, loc) catch return Error.OutOfMemory;
    errdefer converted.op.erase();
    const function = FuncDialect.FuncOp.create(
        ctx,
        loc,
        entry_symbol,
        &.{ words, words, words },
        &.{},
    ) catch
        return Error.OutOfMemory;
    converted.getBodyBlock().addOperation(function.op) catch return Error.OutOfMemory;
    const entry = function.getEntryBlock();
    const buffers = entry.arguments.items;
    if (buffers.len != 3) return Error.MalformedModule;
    workspace.need = 0;
    workspace.refused = null;
    workspace.status = null;
    const positive = try positiveRequired(body);
    var conversion = Conversion{
        .ctx = ctx,
        .module = converted.getBodyBlock(),
        .entry = entry,
        .signature = shape,
        .input = buffers[0],
        .output = buffers[1],
        .work = buffers[2],
        .workspace = workspace,
        .real = real,
        .natural = natural,
        .index = index,
        .inlining = &inlining_storage,
        .search = options.categorical,
        .lists = options.lists,
        .weights = options.weights,
    };
    if (positive) {
        _ = try conversion.allocateLanes(entry, max_status_words);
        workspace.status = 0;
    }
    inlining_storage.count = 0;
    inlining_storage.depth = 0;
    try conversion.enter(body);
    for (0..max_conversion_steps) |_| {
        if (conversion.inlining.depth == 0) return converted.op;
        try conversion.step();
    }
    if (conversion.inlining.depth == 0) return converted.op;
    return signature.refuse(Error.ConversionStepsExceeded, max_conversion_steps, 1);
}

/// State the target to Choir: after conversion no `church` operation survives,
/// and `arith`, `func`, `scf`, `memref`, and `builtin` are what remain.
fn configureTarget(target: *choir.passes.ConversionTarget) anyerror!void {
    try target.addIllegalDialect(dialect.ChurchDialect.name);
    try target.addLegalDialect("arith");
    try target.addLegalDialect("func");
    try target.addLegalDialect("scf");
    try target.addLegalDialect("memref");
    try target.addLegalDialect("builtin");
}

/// The registration this package publishes, so the target contract is declared
/// to Choir rather than implied by the walk above.
pub const registration = choir.extensions.ConversionRegistration{
    .name = "church-to-core",
    .configure_target = configureTarget,
};

/// The workspace the tests convert with: a budget far above any fixture's
/// need.
var test_workspace = Workspace{ .budget = 1 << 20 };

/// The mnemonics of a converted function's operations, in order.
fn expectOperations(function: *ir.Operation, expected: []const []const u8) !void {
    var built = function.getRegion(0).?.getEntryBlock().?.getOperations();
    for (expected) |name| try std.testing.expectEqualStrings(name, built.next().?.name.name);
    try std.testing.expect(built.next() == null);
}

/// Build `church.program` returning `positive_to_real x`. When `open`, `x` is
/// the entry's positive argument, the module `Tests.Positive` lowers
/// `p ⊢ return toReal p` to. Otherwise `x` is the positive constant 3/2.
fn buildPositive(ctx: *ir.Context, open: bool) !*ir.Operation {
    const loc = ir.Location.getUnknown();
    const real = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "real");
    const positive = try ctx.getDialectTypeFromNameWithKey(dialect.type_name, "positive");

    var body = ir.context.initRegion(ctx);
    defer body.deinit();
    var builder = ir.OperationBuilder.init(ctx);
    const arguments: []const ir.Type = if (open) &.{positive} else &.{};
    const block = try builder.createBlockWithLoc(&body, arguments, loc);

    const argument = if (open) block.arguments.items[0] else constant: {
        const literal = try dialect.ChurchDialect.PositiveOp.leaf.createLeaf(
            ctx,
            loc,
            &.{},
            &.{positive},
        );
        try dialect.setReal(literal.op, 1.5);
        try block.addOperation(literal.op);
        break :constant literal.op.getResult(0).?;
    };

    const included = try dialect.ChurchDialect.PositiveToRealOp.leaf.createLeaf(
        ctx,
        loc,
        &.{argument},
        &.{real},
    );
    try block.addOperation(included.op);

    const returned = try dialect.ChurchDialect.RetOp.leaf.createLeaf(
        ctx,
        loc,
        &.{included.op.getResult(0).?},
        &.{real},
    );
    try block.addOperation(returned.op);

    const yielded = try dialect.ChurchDialect.YieldOp.leaf.createTerminator(
        ctx,
        loc,
        &.{returned.op.getResult(0).?},
        &.{},
    );
    try block.addOperation(yielded.op);

    var regions = [_]*ir.Region{&body};
    const program = try dialect.ChurchDialect.ProgramOp.leaf.createOperation(
        ctx,
        loc,
        &.{},
        &.{real},
        &regions,
        &.{},
    );

    const module = try BuiltinDialect.ModuleOp.create(ctx, loc);
    errdefer module.op.erase();
    try module.getBodyBlock().addOperation(program.op);
    return module.op;
}

/// The real a wide loop's payload repeats in every lane, `3/8`.
pub const wide_lane: f64 = 3.0 / 8.0;

/// A body of `cases` value cases of `sum`, each in the second arm of the last
/// and each first arm answering a unit, around a unit.
const Spine = struct {
    sum: *ir.Value,
    cases: usize,

    pub fn fill(self: Spine, writer: Writer, _: ?*ir.Value) anyerror!*ir.Value {
        const church = dialect.ChurchDialect;
        if (self.cases == 0) return writer.leaf(church.UnitOp, &.{}, "unit");
        const sides = [_]?[]const u8{ "unit", "unit" };
        const inner: Spine = .{ .sum = self.sum, .cases = self.cases - 1 };
        return writer.nested(church.ValueCaseOp, &.{self.sum}, "unit", &sides, .{ Unit{}, inner });
    }
};

/// A body that answers a unit.
const Unit = struct {
    pub fn fill(_: Unit, writer: Writer, _: ?*ir.Value) !*ir.Value {
        return writer.leaf(dialect.ChurchDialect.UnitOp, &.{}, "unit");
    }
};

/// A program of `cases` value cases of `inl ()` in a spine through their
/// second arms. Its regions nest `cases + 1` deep with the program's own.
const Spined = struct {
    cases: usize,

    pub fn fill(self: Spined, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const sum = try writer.leaf(dialect.ChurchDialect.InlOp, &.{argument.?}, "sum(unit,unit)");
        return (Spine{ .sum = sum, .cases = self.cases }).fill(writer, null);
    }
};

/// A Uniform draw that answers the same number every time, so a converted
/// sampler's answer is exact.
var fixed_draw: f64 = 0;

fn fixedUniform() callconv(.c) f64 {
    return fixed_draw;
}

/// Convert `module`, compile it, and call it once over `input`, writing
/// `output`. Draws answer `draw`.
fn callOnce(
    ctx: *ir.Context,
    module: *ir.Operation,
    draw: f64,
    input: []const u64,
    output: []u64,
) !void {
    const allocator = std.testing.allocator;
    const core = try convert(ctx, module, &test_workspace);
    defer core.erase();
    var machine = try engine.Engine.init(allocator);
    defer machine.deinit();
    try machine.bindExternal(uniform_symbol, @intFromPtr(&fixedUniform));
    const handle = try machine.compile(core);
    defer machine.release(handle) catch {};
    const function = try machine.resolve(handle, entry_symbol);
    fixed_draw = draw;
    var work: [64]u64 = undefined;
    std.debug.assert(test_workspace.need <= @sizeOf(@TypeOf(work)));
    function(input.ptr, output.ptr, &work);
}

/// A body that answers the natural seven.
const Seven = struct {
    pub fn fill(_: Seven, writer: Writer, _: ?*ir.Value) !*ir.Value {
        return writer.natural(7);
    }
};

/// A body that doubles its real argument.
const Double = struct {
    pub fn fill(_: Double, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        return writer.leaf(dialect.ChurchDialect.RealAddOp, &.{ argument.?, argument.? }, "real");
    }
};

/// A body that negates its real argument.
const Negate = struct {
    pub fn fill(_: Negate, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        return writer.leaf(dialect.ChurchDialect.RealNegOp, &.{argument.?}, "real");
    }
};

/// A body that maps `body` over its tensor argument, answering `key`.
fn Vmap(comptime Body: type) type {
    return struct {
        key: []const u8,
        element: []const u8,
        body: Body,

        pub fn fill(self: @This(), writer: Writer, argument: ?*ir.Value) !*ir.Value {
            const element = [_]?[]const u8{self.element};
            return writer.nested(
                dialect.ChurchDialect.VmapOp,
                &.{argument.?},
                self.key,
                &element,
                .{self.body},
            );
        }
    };
}

/// Convert, compile, and call `module` once over `input`, with a workspace of
/// exactly its need, and answer the need in bytes.
fn callWithWorkspace(
    ctx: *ir.Context,
    module: *ir.Operation,
    draw: f64,
    input: []const u64,
    output: []u64,
) !u64 {
    const allocator = std.testing.allocator;
    const core = try convert(ctx, module, &test_workspace);
    defer core.erase();
    const need = test_workspace.need;
    var machine = try engine.Engine.init(allocator);
    defer machine.deinit();
    try machine.bindExternal(uniform_symbol, @intFromPtr(&fixedUniform));
    const handle = try machine.compile(core);
    defer machine.release(handle) catch {};
    const function = try machine.resolve(handle, entry_symbol);
    const work = try allocator.alloc(u64, need / @sizeOf(u64) + 1);
    defer allocator.free(work);
    @memset(work, 0xdddd_dddd_dddd_dddd);
    fixed_draw = draw;
    function(input.ptr, output.ptr, work.ptr);
    try std.testing.expectEqual(@as(u64, 0xdddd_dddd_dddd_dddd), work[need / @sizeOf(u64)]);
    return need;
}

fn testContext(allocator: std.mem.Allocator) !ir.Context {
    var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
    errdefer ctx.deinit(allocator);
    try choir.dialects.registerAllDialects(&ctx);
    try dialect.register(&ctx);
    return ctx;
}

fn bits(value: f64) u64 {
    return @bitCast(value);
}

/// `tensor_index (first p) (second p)` over `p : product(tensor(S,real),index(S))`.
const Lookup = struct {
    tensor: []const u8,
    index: []const u8,

    pub fn fill(self: Lookup, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const values = try writer.leaf(church.FirstOp, &.{argument.?}, self.tensor);
        const at = try writer.leaf(church.SecondOp, &.{argument.?}, self.index);
        return writer.leaf(church.TensorIndexOp, &.{ values, at }, "real");
    }
};

/// A reduction of the program's tensor argument.
fn Reduce(comptime Op: type) type {
    return struct {
        pub fn fill(_: @This(), writer: Writer, argument: ?*ir.Value) !*ir.Value {
            return writer.leaf(Op, &.{argument.?}, "real");
        }
    };
}

/// Reduce `entries` with each operation and compare with `expected`, in the
/// order sum, product, maximum, minimum. A NaN expected is matched by any NaN.
fn expectReductions(
    ctx: *ir.Context,
    comptime count: usize,
    entries: [count]f64,
    expected: [4]f64,
) !void {
    const church = dialect.ChurchDialect;
    const key = std.fmt.comptimePrint("tensor({d},real)", .{count});
    const operations = .{
        church.ReduceSumOp,
        church.ReduceProdOp,
        church.ReduceMaxOp,
        church.ReduceMinOp,
    };
    var row: [count]u64 = undefined;
    for (&row, entries) |*word, entry| word.* = bits(entry);
    inline for (operations, 0..) |Op, index| {
        const want = expected[index];
        const module = try buildProgram(ctx, key, "real", Reduce(Op){});
        defer module.erase();
        var answer: [1]u64 = undefined;
        _ = try callWithWorkspace(ctx, module, 0, &row, &answer);
        const found: f64 = @bitCast(answer[0]);
        if (std.math.isNan(want)) {
            try std.testing.expect(std.math.isNan(found));
        } else try std.testing.expectEqual(want, found);
    }
}

/// Entries whose every sum and product is exact in any order: halves of small
/// integers, and products of powers of two and at most fifteen threes, so the
/// partials' order is compared exactly.
fn integers(comptime count: usize) [count]f64 {
    const pattern = [_]f64{ 2, -1, 1, 0.5, -2, 3, -0.5 };
    var entries: [count]f64 = undefined;
    for (&entries, 0..) |*entry, position| entry.* = pattern[position * 5 % pattern.len];
    return entries;
}

fn exact(comptime count: usize, entries: [count]f64) [4]f64 {
    var sum: f64 = 0;
    var product: f64 = 1;
    var maximum: f64 = if (count == 0) 0 else entries[0];
    var minimum: f64 = maximum;
    for (entries) |entry| {
        sum += entry;
        product *= entry;
        maximum = @max(maximum, entry);
        minimum = @min(minimum, entry);
    }
    return .{ sum, product, maximum, minimum };
}

/// `inr (pair t t)` or `inl (pair t t)` of the program's tensor argument.
const Paired = struct {
    right: bool,

    pub fn fill(self: Paired, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const both = try writer.leaf(
            church.PairOp,
            &.{ argument.?, argument.? },
            "product(tensor(2,real),tensor(2,real))",
        );
        if (self.right) return writer.leaf(
            church.InrOp,
            &.{both},
            "sum(unit,product(tensor(2,real),tensor(2,real)))",
        );
        return writer.leaf(
            church.InlOp,
            &.{both},
            "sum(product(tensor(2,real),tensor(2,real)),real)",
        );
    }
};

/// `select b t u` over `product(bool,product(tensor(2,real),tensor(2,real)))`.
const Chosen = struct {
    pub fn fill(_: Chosen, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const pair = "product(tensor(2,real),tensor(2,real))";
        const condition = try writer.leaf(church.FirstOp, &.{argument.?}, "bool");
        const both = try writer.leaf(church.SecondOp, &.{argument.?}, pair);
        const first = try writer.leaf(church.FirstOp, &.{both}, "tensor(2,real)");
        const second = try writer.leaf(church.SecondOp, &.{both}, "tensor(2,real)");
        return writer.leaf(church.SelectOp, &.{ condition, first, second }, "tensor(2,real)");
    }
};

/// A case over `sum(tensor(2,real),tensor(2,real))`: the left side as it is,
/// the right side negated.
const Cased = struct {
    pub fn fill(_: Cased, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const negated = Vmap(Negate){ .key = "tensor(2,real)", .element = "real", .body = .{} };
        const sides = [_]?[]const u8{ "tensor(2,real)", "tensor(2,real)" };
        return writer.nested(
            dialect.ChurchDialect.ValueCaseOp,
            &.{argument.?},
            "tensor(2,real)",
            &sides,
            .{ Echo{}, negated },
        );
    }
};

/// The draw, as a real.
const Drawn = struct {
    draw: *ir.Value,

    pub fn fill(self: Drawn, writer: Writer, _: ?*ir.Value) !*ir.Value {
        return writer.leaf(dialect.ChurchDialect.IntervalToRealOp, &.{self.draw}, "real");
    }
};

/// An attempt that draws once, tabulates the draw twice, and accepts below
/// one half.
const TensorAttempt = struct {
    pub fn fill(_: TensorAttempt, writer: Writer, _: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const outcome = "sum(unit,tensor(2,real))";
        const draw = try writer.leaf(church.UniformOp, &.{}, "interval");
        const half = try writer.rational(church.IntervalOp, "interval", 1, 2);
        const below = try writer.leaf(church.IntervalLtOp, &.{ draw, half }, "bool");
        const copies = try (Tabulate(Drawn){
            .key = "tensor(2,real)",
            .index = "index(2)",
            .body = .{ .draw = draw },
        }).fill(writer, null);
        const accepted = try writer.leaf(church.InrOp, &.{copies}, outcome);
        const nothing = try writer.leaf(church.UnitOp, &.{}, "unit");
        const rejected = try writer.leaf(church.InlOp, &.{nothing}, outcome);
        const chosen = try writer.leaf(church.SelectOp, &.{ below, accepted, rejected }, outcome);
        return writer.leaf(church.RetOp, &.{chosen}, outcome);
    }
};

/// A guarded loop of `TensorAttempt`s.
const TensorLoop = struct {
    pub fn fill(_: TensorLoop, writer: Writer, _: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const none = [_]?[]const u8{null};
        const loop = try writer.nestedOperation(
            church.LoopOp,
            &.{},
            "tensor(2,real)",
            &none,
            .{TensorAttempt{}},
        );
        try church.LoopOp.leaf.setI64Attr(loop, "bound", 3);
        return loop.op.getResult(0).?;
    }
};

/// A body that draws a lane from its weights argument.
const Categorical = struct {
    index: []const u8,

    pub fn fill(self: Categorical, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        return writer.leaf(dialect.ChurchDialect.CategoricalOp, &.{argument.?}, self.index);
    }
};

/// A body that compares the two indexes of its argument pair.
const IndexEquality = struct {
    index: []const u8,

    pub fn fill(self: IndexEquality, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const left = try writer.leaf(church.FirstOp, &.{argument.?}, self.index);
        const right = try writer.leaf(church.SecondOp, &.{argument.?}, self.index);
        return writer.leaf(church.IndexEqOp, &.{ left, right }, "bool");
    }
};

/// A body that answers the atom "Smyth", whether "Smith" equals another
/// "Smith", and whether "Smyth" equals its argument.
const AtomEquality = struct {
    pub fn fill(_: AtomEquality, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const smyth = try writer.atom("Smyth");
        const smith = try writer.atom("Smith");
        const again = try writer.atom("Smith");
        const same = try writer.leaf(church.AtomEqOp, &.{ smith, again }, "bool");
        const named = try writer.leaf(church.AtomEqOp, &.{ smyth, argument.? }, "bool");
        const both = try writer.leaf(church.PairOp, &.{ same, named }, "product(bool,bool)");
        return writer.leaf(church.PairOp, &.{ smyth, both }, "product(atom,product(bool,bool))");
    }
};

/// How many operations `root` holds, itself included, at any depth.
fn countOperations(root: *ir.Operation) !usize {
    var pending: [max_nesting_depth]ir.Block.OperationIterator = undefined;
    var depth: usize = 0;
    var count: usize = 0;
    var next: ?*ir.Operation = root;
    for (0..1 << 24) |_| {
        const op = next orelse op: {
            if (depth == 0) return count;
            break :op pending[depth - 1].next() orelse {
                depth -= 1;
                continue;
            };
        };
        next = null;
        count += 1;
        for (0..op.getNumRegions()) |index| {
            const region = op.getRegion(index) orelse continue;
            const block = region.getEntryBlock() orelse continue;
            if (depth == pending.len) return error.NestingDepthExceeded;
            pending[depth] = block.getOperations();
            depth += 1;
        }
    }
    return error.SourceOperationsExceeded;
}

var test_generator = std.Random.DefaultPrng.init(0);

fn generatedUniform() callconv(.c) f64 {
    return test_generator.random().float(f64);
}

/// A converted and compiled test program, called as often as a test likes,
/// with a workspace of exactly its need and one guard word past it.
const Compiled = struct {
    core: *ir.Operation,
    machine: engine.Engine,
    handle: engine.Handle,
    function: engine.Native,
    work: []u64,
    need: u64,
    status: ?usize,
    operations: usize,

    fn init(
        self: *Compiled,
        ctx: *ir.Context,
        module: *ir.Operation,
        options: Options,
        uniform: *const fn () callconv(.c) f64,
    ) !void {
        const allocator = std.testing.allocator;
        var workspace = Workspace{ .budget = 1 << 30 };
        self.core = try convertWith(ctx, module, &workspace, options);
        errdefer self.core.erase();
        self.need = workspace.need;
        self.status = workspace.status;
        self.operations = try countOperations(self.core);
        self.machine = try engine.Engine.init(allocator);
        errdefer self.machine.deinit();
        try self.machine.bindExternal(uniform_symbol, @intFromPtr(uniform));
        self.handle = try self.machine.compile(self.core);
        errdefer self.machine.release(self.handle) catch {};
        self.function = try self.machine.resolve(self.handle, entry_symbol);
        self.work = try allocator.alloc(u64, self.need / @sizeOf(u64) + 1);
    }

    fn deinit(self: *Compiled) void {
        std.testing.allocator.free(self.work);
        self.machine.release(self.handle) catch {};
        self.machine.deinit();
        self.core.erase();
    }

    fn call(self: *Compiled, input: []const u64, output: []u64) !void {
        const guard = self.need / @sizeOf(u64);
        self.work[guard] = 0xdddd_dddd_dddd_dddd;
        self.function(input.ptr, output.ptr, self.work.ptr);
        try std.testing.expectEqual(@as(u64, 0xdddd_dddd_dddd_dddd), self.work[guard]);
    }
};

const reference_lanes = 1 << 17;
var reference_sums: [reference_lanes]f64 = undefined;

/// The lane `categorical_draw` specifies, computed in f64 by the same chain
/// and the same comparisons: the reference the native draw must equal.
fn referenceLane(weights: []const f64, draw: f64) u64 {
    const count = weights.len;
    std.debug.assert(count > 0 and count <= reference_lanes);
    var running: f64 = 0;
    for (weights, reference_sums[0..count]) |weight, *sum| {
        running += weight;
        sum.* = running;
    }
    if (running == 0) {
        const spread: u64 = @intFromFloat(draw * @as(f64, @floatFromInt(count)));
        return @min(spread, count - 1);
    }
    const bound = draw * running;
    for (reference_sums[0 .. count - 1], 0..) |sum, lane| {
        if (bound < sum) return lane;
    }
    return count - 1;
}

/// The words of `count` weights.
fn weightWords(weights: []const f64, words: []u64) []u64 {
    for (weights, words[0..weights.len]) |weight, *word| word.* = @bitCast(weight);
    return words[0..weights.len];
}

/// A body that answers whether `outer` equals its index argument.
const EqualsOuter = struct {
    outer: *ir.Value,

    pub fn fill(self: EqualsOuter, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        return writer.leaf(dialect.ChurchDialect.IndexEqOp, &.{ self.outer, argument.? }, "bool");
    }
};

/// A body that answers the identity matrix's row at its index argument: over the same indexes,
/// whether each equals it.
const IdentityRow = struct {
    key: []const u8,
    index: []const u8,

    pub fn fill(self: IdentityRow, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        return (Tabulate(EqualsOuter){
            .key = self.key,
            .index = self.index,
            .body = .{ .outer = argument.? },
        }).fill(writer, null);
    }
};

/// Weights spread over `2^-40` to `2^40`, a quarter of them zero.
fn spreadWeights(random: std.Random, weights: []f64) void {
    for (weights) |*weight| {
        const scale = std.math.ldexp(@as(f64, 1), random.intRangeAtMost(i32, -40, 40));
        weight.* = if (random.uintLessThan(u8, 4) == 0) 0 else random.float(f64) * scale;
    }
}

/// Draws that sit on the guide table's bucket edges: for each `j`, `j/n`
/// and the floats either side of it, then zero and the largest draw below
/// one, over and over.
var edge_lanes: u64 = 1;
var edge_next: u64 = 0;

fn edgeUniform() callconv(.c) f64 {
    const position = edge_next % (3 * edge_lanes + 2);
    edge_next += 1;
    if (position == 3 * edge_lanes) return 0;
    if (position == 3 * edge_lanes + 1) return 1 - std.math.floatEps(f64) / 2;
    const edge = @as(f64, @floatFromInt(position / 3)) / @as(f64, @floatFromInt(edge_lanes));
    return switch (position % 3) {
        0 => edge,
        1 => @max(0, std.math.nextAfter(f64, edge, 0)),
        else => @min(1 - std.math.floatEps(f64) / 2, std.math.nextAfter(f64, edge, 1)),
    };
}

/// Weights that stress one rule of the draw each: `spreadWeights`, equal
/// weights whose prefix sums sit on bucket edges, one lane, all zero, a NaN,
/// an infinity, a subnormal total, one lane that outweighs the rest by 600
/// binades, and a geometric tail.
fn stressWeights(case: usize, random: std.Random, weights: []f64) void {
    const count = weights.len;
    const lane = random.uintLessThan(usize, count);
    switch (case) {
        0 => spreadWeights(random, weights),
        1 => @memset(weights, 1),
        2 => {
            @memset(weights, 0);
            weights[lane] = 2.5;
        },
        3 => @memset(weights, 0),
        4 => {
            spreadWeights(random, weights);
            weights[lane] = std.math.nan(f64);
        },
        5 => {
            spreadWeights(random, weights);
            weights[lane] = std.math.inf(f64);
        },
        6 => @memset(weights, std.math.floatTrueMin(f64)),
        7 => {
            @memset(weights, 1e-300);
            weights[lane] = 1e300;
        },
        else => for (weights, 0..) |*weight, position| {
            weight.* = std.math.ldexp(@as(f64, 1), -@as(i32, @intCast(position % 1100)));
        },
    }
}

const stress_cases = 9;

/// Draws per weight tensor in the guide table's comparison with the search.
const compared_draws = 1_000_000;

/// A body that draws one uniform and answers it as a real.
const OneUniform = struct {
    pub fn fill(_: OneUniform, writer: Writer, _: ?*ir.Value) !*ir.Value {
        const church = dialect.ChurchDialect;
        const draw = try writer.leaf(church.UniformOp, &.{}, "interval");
        return writer.leaf(church.IntervalToRealOp, &.{draw}, "real");
    }
};

/// `Ancestors` with each child's draw replaced by one uniform: the same maps
/// and the same draws from the generator, and no search.
const UniformChildren = struct {
    index: []const u8,
    parents: []const u8,
    reals: []const u8,

    pub fn fill(self: UniformChildren, writer: Writer, _: ?*ir.Value) !*ir.Value {
        const identity = try (Tabulate(Echo){
            .key = self.parents,
            .index = self.index,
            .body = .{},
        }).fill(writer, null);
        const element = [_]?[]const u8{self.index};
        return writer.nested(dialect.ChurchDialect.VmapOp, &.{identity}, self.reals, &element, .{OneUniform{}});
    }
};

fn monotonic() u64 {
    const stamp = std.Io.Timestamp.now(std.Options.debug_io, .awake).toNanoseconds();
    return @intCast(@max(stamp, 0));
}

fn ratio(numerator: u64, denominator: u64) f64 {
    return @as(f64, @floatFromInt(numerator)) / @as(f64, @floatFromInt(denominator));
}

/// The median of `values`, sorted in place.
fn median(values: []u64) u64 {
    std.mem.sort(u64, values, {}, std.sort.asc(u64));
    return values[values.len / 2];
}

const LiteralOperationCounter = struct {
    fn visit(total: *usize, _: *ir.Operation) ir.Operation.WalkResult {
        total.* += 1;
        return .advance;
    }
};

/// An exact reference for the wide rules. A value is `m · 2^e`, as every
/// wide weight is, with `m` below 2⁵³ once rounded. Each operation forms its
/// exact result in big integers and rounds it once: to 53 bits with no
/// exponent bound, as a wide rule rounds, or to binary64, subnormals and
/// overflow included, as `materialize` rounds.
const Exact = struct {
    m: u64,
    e: i64,
    negative: bool = false,

    const Big = std.math.big.int.Managed;

    fn of(x: f64) Exact {
        if (x == 0) return .{ .m = 0, .e = 0 };
        const parts = std.math.frexp(@abs(x));
        const m: u64 = @intFromFloat(std.math.ldexp(parts.significand, 53));
        return .{ .m = m, .e = parts.exponent - 53, .negative = x < 0 };
    }

    fn big(value: anytype) !Big {
        return Big.initSet(std.testing.allocator, value);
    }

    /// `n / d · 2^k`, rounded to nearest with ties to even.
    fn round(n: *Big, d: *Big, k: i64, bounded: bool) !Exact {
        if (n.eqlZero()) return .{ .m = 0, .e = 0 };
        const width = @as(i64, @intCast(n.bitCountAbs())) - @as(i64, @intCast(d.bitCountAbs()));
        const shift = 56 - width;
        if (shift >= 0) try n.shiftLeft(n, @intCast(shift)) else try d.shiftLeft(d, @intCast(-shift));
        var q = try Big.init(std.testing.allocator);
        defer q.deinit();
        var r = try Big.init(std.testing.allocator);
        defer r.deinit();
        try q.divFloor(&r, n, d);
        return rounded(try q.toInt(u64), !r.eqlZero(), k - shift, bounded);
    }

    /// `(q + δ) · 2^k` for some 0 ≤ δ < 1, nonzero exactly when `inexact`.
    fn rounded(q: u64, inexact: bool, k: i64, bounded: bool) Exact {
        const width: i64 = 64 - @as(i64, @clz(q));
        const top = width - 1 + k;
        const precision: i64 = if (bounded and top < -1022) 53 - (-1022 - top) else 53;
        if (precision < 0) return .{ .m = 0, .e = 0 };
        const drop: u6 = @intCast(width - precision);
        var kept = q >> drop;
        const half = (q >> (drop - 1)) & 1 == 1;
        const rest = q & ((@as(u64, 1) << (drop - 1)) - 1) != 0 or inexact;
        if (half and (rest or kept & 1 == 1)) kept += 1;
        return .{ .m = kept, .e = k + drop };
    }

    fn float(self: Exact) f64 {
        const magnitude = if (self.m == 0) 0 else std.math.ldexp(
            @as(f64, @floatFromInt(self.m)),
            @intCast(std.math.clamp(self.e, -1200, 1100)),
        );
        return if (self.negative) -magnitude else magnitude;
    }

    fn product(a: Exact, b: Exact) !Exact {
        var n = try big(@as(u128, a.m) * b.m);
        defer n.deinit();
        var d = try big(1);
        defer d.deinit();
        return round(&n, &d, a.e + b.e, false);
    }

    fn quotient(a: Exact, b: Exact, bounded: bool) !Exact {
        var n = try big(a.m);
        defer n.deinit();
        var d = try big(b.m);
        defer d.deinit();
        var answer = try round(&n, &d, a.e - b.e, bounded);
        answer.negative = a.negative != b.negative;
        return answer;
    }

    fn sum(a: Exact, b: Exact) !Exact {
        if (a.m == 0 or b.m == 0) return if (a.m == 0) b else a;
        const low = @min(a.e, b.e);
        var n = try big(a.m);
        defer n.deinit();
        try n.shiftLeft(&n, @intCast(a.e - low));
        var other = try big(b.m);
        defer other.deinit();
        try other.shiftLeft(&other, @intCast(b.e - low));
        try n.add(&n, &other);
        var d = try big(1);
        defer d.deinit();
        return round(&n, &d, low, false);
    }

    fn root(a: Exact) !Exact {
        if (a.m == 0) return a;
        var shift: i64 = 114 - @as(i64, 64 - @clz(a.m));
        if (@mod(a.e - shift, 2) != 0) shift += 1;
        var n = try big(a.m);
        defer n.deinit();
        try n.shiftLeft(&n, @intCast(shift));
        var r = try Big.init(std.testing.allocator);
        defer r.deinit();
        try r.sqrt(&n);
        var square = try Big.init(std.testing.allocator);
        defer square.deinit();
        try square.mul(&r, &r);
        return rounded(try r.toInt(u64), !square.eql(n), @divExact(a.e - shift, 2), false);
    }

    /// The f64 a wide value materializes to.
    fn materialized(a: Exact) !f64 {
        var n = try big(a.m);
        defer n.deinit();
        var d = try big(1);
        defer d.deinit();
        var answer = try round(&n, &d, a.e, true);
        answer.negative = a.negative;
        return answer.float();
    }
};

/// A body applying `Op` to its argument, or to the two parts of its pair
/// argument when `left` is given.
fn Apply(comptime Op: type) type {
    return struct {
        left: ?[]const u8 = null,
        right: []const u8 = "",
        result: []const u8,

        pub fn fill(self: @This(), writer: Writer, argument: ?*ir.Value) !*ir.Value {
            const church = dialect.ChurchDialect;
            const left = self.left orelse return writer.leaf(Op, &.{argument.?}, self.result);
            const a = try writer.leaf(church.FirstOp, &.{argument.?}, left);
            const b = try writer.leaf(church.SecondOp, &.{argument.?}, self.right);
            return writer.leaf(Op, &.{ a, b }, self.result);
        }
    };
}

/// `outer(a, inner(b, c))` over the argument `product(A, product(W, W))`.
fn Chain(comptime Outer: type, comptime Inner: type) type {
    return struct {
        left: []const u8,
        weight: []const u8,
        result: []const u8,

        pub fn fill(self: @This(), writer: Writer, argument: ?*ir.Value) !*ir.Value {
            const church = dialect.ChurchDialect;
            const pair = try std.fmt.allocPrint(std.testing.allocator, "product({s},{s})", .{ self.weight, self.weight });
            defer std.testing.allocator.free(pair);
            const a = try writer.leaf(church.FirstOp, &.{argument.?}, self.left);
            const rest = try writer.leaf(church.SecondOp, &.{argument.?}, pair);
            const b = try writer.leaf(church.FirstOp, &.{rest}, self.weight);
            const c = try writer.leaf(church.SecondOp, &.{rest}, self.weight);
            const inner = try writer.leaf(Inner, &.{ b, c }, self.weight);
            return writer.leaf(Outer, &.{ a, inner }, self.result);
        }
    };
}

/// A program converted wide and linear, called on the same words.
const Twin = struct {
    wide: Compiled,
    linear: Compiled,

    fn init(self: *Twin, ctx: *ir.Context, module: *ir.Operation) !void {
        try self.wide.init(ctx, module, .{ .hoist = false }, generatedUniform);
        errdefer self.wide.deinit();
        try self.linear.init(ctx, module, .{ .hoist = false, .weights = .linear }, generatedUniform);
    }

    fn deinit(self: *Twin) void {
        self.linear.deinit();
        self.wide.deinit();
    }

    fn call(self: *Twin, input: []const f64) ![2]f64 {
        var words: [3]u64 = undefined;
        for (input, words[0..input.len]) |value, *word| word.* = @bitCast(value);
        var answers: [2][1]u64 = undefined;
        try self.wide.call(words[0..input.len], &answers[0]);
        try self.linear.call(words[0..input.len], &answers[1]);
        return .{ @bitCast(answers[0][0]), @bitCast(answers[1][0]) };
    }
};

/// A double with a uniform exponent across every binade, subnormals
/// included, and a uniform significand.
fn anyDouble(random: std.Random) f64 {
    const word = random.int(u64) & ((@as(u64, 1) << 52) - 1);
    const field = random.uintAtMost(u64, 2046);
    return @bitCast(word | field << 52);
}

const edge_doubles = [_]f64{
    0,                      1,                          std.math.inf(f64),
    std.math.nan(f64),      std.math.floatMin(f64),     std.math.floatMin(f64) * (1 - 0x1p-52),
    std.math.floatMax(f64), std.math.floatTrueMin(f64), 1.5,
};

fn normal(x: f64) bool {
    return std.math.isNormal(x);
}

fn defined(x: f64) bool {
    return x == 0 or std.math.isInf(x) or std.math.isNan(x);
}

/// Whether two answers agree: the same bits, or both NaN.
fn sameAnswer(wide: f64, linear: f64) bool {
    return @as(u64, @bitCast(wide)) == @as(u64, @bitCast(linear)) or
        (std.math.isNan(wide) and std.math.isNan(linear));
}

/// `sqrt (a · b)` over the argument `product(positive, positive)`.
const RootOfProduct = struct {
    pub fn fill(_: RootOfProduct, writer: Writer, argument: ?*ir.Value) !*ir.Value {
        const product = try (Apply(dialect.ChurchDialect.RealMulOp){
            .left = "positive",
            .right = "positive",
            .result = "positive",
        }).fill(writer, argument);
        return writer.leaf(dialect.ChurchDialect.RealSqrtOp, &.{product}, "positive");
    }
};
