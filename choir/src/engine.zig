//! The one place this package asks Choir to generate and run machine code.
//!
//! Every call into Choir's execution goes through `Engine`. That is deliberate
//! and not incidental: this package needs an execution target that passes three
//! word-buffer pointers. The canonical `choir.backends.execution` target is
//! chosen at compile time, and this file declares the executable-memory policy
//! of the processes that run it, which Choir requires of a product on Apple
//! hosts.
//!
//! Every program this package compiles is one function of three word buffers,
//! so the engine resolves one pointer type, `Native`, and a call through it is
//! a direct call.
//!
//! The interpreter is not the engine. A module reaching this file is compiled
//! to machine code and called.
//!
//! Every engine binds CORE-MATH's correctly rounded exp, log, log1p, expm1,
//! sin and cos for the f64 math its programs call, so each host answers the
//! same bits. The f32 forms stay with Choir's defaults, because this package's
//! conversion makes no f32 value.

const std = @import("std");
const builtin = @import("builtin");
const choir = @import("choir");
const coremath = @import("coremath");

const ir = choir.ir;
const backends = choir.backends;

const execution = backends.execution;
const Runtime = execution.native.Runtime;
/// What Choir works in while it compiles one module, and nothing reads after.
pub const Scratch = execution.native.Target.Scratch;
pub const Placement = execution.Placement;
const ExecutablePolicy = @TypeOf(Runtime.default_executable_policy);

/// The executable-memory policy this package declares for every process that
/// runs its engine: Linux's own on Linux, and on macOS a startup-linked or
/// late-loaded process without the hardened runtime. That is a fact about the
/// hosts, inspected with `codesign -dvvv` on Apple silicon:
/// elan's `lean`, which loads the engine as a shared object to run `#run`,
/// the executables Lake links, and the ones Zig links are all ad hoc,
/// linker-signed (code-signing flags 0x20002) and carry no entitlements. A
/// process with the hardened runtime is outside the declaration, and `init`
/// refuses it as `HardenedHost` before it maps anything.
pub const executable_policy: ExecutablePolicy = switch (builtin.os.tag) {
    .linux => .linux,
    .macos => .macos_non_hardened,
    else => .unverified,
};

/// Why this package cannot run its three-buffer programs on the selected target.
/// The unavailable target has unreachable hooks, so check it before asking
/// whether the actual `Native` signature is admitted.
pub const execution_reason: ?[]const u8 = blk: {
    if (execution.native.Target.unavailable) |why| break :blk why;
    const signature = backends.signature.ofZigFunction(Native);
    if (!execution.native.Target.admitsSignature(&signature)) {
        break :blk "this execution target does not pass RePPL's three word-buffer parameters";
    }
    if (executable_policy == .unverified or executable_policy != execution.native.Target.executable_policy)
        break :blk "this package declares no executable-memory policy for this operating system";
    break :blk null;
};

pub const supports_execution = execution_reason == null;

/// The values one `scf.while` carries on the selected target, from Choir's execution
/// contract: its operands, each region's block arguments, and its results. It is zero where
/// this package executes nothing, whatever the target's emitter would carry.
pub const while_values: usize =
    if (supports_execution) @intCast(execution.native.Target.bounds.while_values.?) else 0;

/// The operations one function may hold on the selected target, or null where it may hold any
/// number. Past it Choir refuses the program by name before it emits any code.
pub const function_operations: ?u64 =
    if (supports_execution) execution.native.Target.bounds.operations else null;

/// The architecture this engine generates code for, for a caller that wants to
/// print it rather than infer it.
pub const architecture: []const u8 = @tagName(builtin.cpu.arch);

/// How many compiled programs one engine holds at once. The runtime gives each
/// program its own engine, so that releasing one gives back all of its memory.
pub const live_modules: u32 = 1;

/// How many bytes of machine code and read-only data one engine's program may
/// hold mapped. Choir measures its code mappings between 4 KiB and 152 KiB, so
/// this holds six of the largest shape it has measured.
pub const mapped_bytes: u64 = 1024 * 1024;

/// A compiled module, opaque to everything above this file.
pub const Handle = struct {
    inner: execution.Handle,
};

/// What Choir said when it refused a compile: its own error, before this file names it
/// `CompileFailed`, and the operation it located the failure at, which the module's context
/// owns. An emission or link failure carries the error the emitter or linker raised, and a
/// lowering refusal its own error and no operation.
pub const Cause = struct {
    err: anyerror,
    operation: ?[]const u8 = null,
    /// The target bound the function went past, with the figures Choir counted, when the
    /// refusal is one.
    excess: ?execution.Excess = null,

    /// Whether two compiles were refused for one cause: the same error, and past the same
    /// target bound when both name one, wherever each crossed it; otherwise at operations of
    /// the same name or at none. A bound is crossed at whichever operation the count reaches
    /// it, so two ways of one function may cross it at different operations.
    pub fn matches(self: Cause, other: Cause) bool {
        if (self.err != other.err) return false;
        if (self.excess) |excess| if (other.excess) |beyond| return excess.bound == beyond.bound;
        const operation = self.operation orelse return other.operation == null;
        return std.mem.eql(u8, operation, other.operation orelse return false);
    }
};

pub const Error = error{
    ExecutionUnsupportedOnThisArchitecture,
    /// The process runs with Apple's hardened runtime, which `executable_policy`
    /// does not cover.
    HardenedHost,
    /// Choir's target refused a function past one of the bounds it declares, and mapped none
    /// of the module's code. `Engine.refused` holds the bound and its figures.
    TargetBoundExceeded,
    CompileFailed,
    CallFailed,
    SymbolRefused,
    OutOfMemory,
};

/// A compiled program: it reads its argument's words from the first buffer,
/// writes its answer's words to the second, and keeps its tensors in the
/// third, which the caller owns. A program without tensors never reads it.
///
/// A caller resolves one of these once and then calls it directly. Choir also
/// offers `Runtime.call`, which takes the function's name and a slice of
/// tagged values; that path looks the name up in a hash map and classifies and
/// packs every value on each call, which is the right trade for a caller that
/// runs a module once and the wrong one for a sampler in a loop. The signature
/// is checked once, where the pointer is resolved, so calling it is an
/// indirect call and nothing else.
pub const Native = *const fn ([*]const u64, [*]u64, [*]u64) callconv(.c) void;

pub const Engine = struct {
    runtime: Runtime,
    /// Why Choir refused the last compile, or null after one it compiled.
    refused: ?Cause = null,

    /// Bring up a code generator. A module compiled later carries its own
    /// context, which must already hold every dialect the module names.
    pub fn init(allocator: std.mem.Allocator) Error!Engine {
        return initWith(allocator, null);
    }

    /// As `init`, with Choir working in `scratch` as it compiles rather than
    /// in storage of the engine's own. Engines may share one scratch when no
    /// two of them compile at once.
    pub fn initSharing(allocator: std.mem.Allocator, scratch: *Scratch) Error!Engine {
        return initWith(allocator, scratch);
    }

    fn initWith(allocator: std.mem.Allocator, scratch: ?*Scratch) Error!Engine {
        if (!supports_execution) return Error.ExecutionUnsupportedOnThisArchitecture;
        if (hardenedHost()) return Error.HardenedHost;
        var engine: Engine = .{
            .runtime = Runtime.initWithScratch(allocator, .{
                .live_modules = live_modules,
                .mapped_bytes = mapped_bytes,
                // Nothing here reads the debug map or registers code with a
                // debugger, and a line table would hold 64 bytes of the engine
                // region per operation.
                .line_tables = false,
            }, executable_policy, scratch) catch |err| return switch (err) {
                error.ExecutionUnavailable => Error.ExecutionUnsupportedOnThisArchitecture,
                error.UnsupportedPublicationPolicy => Error.ExecutionUnsupportedOnThisArchitecture,
                error.OutOfMemory => Error.OutOfMemory,
                error.JitRuntimeFull => Error.SymbolRefused,
            },
        };
        // A new runtime holds no module, so binding cannot be refused.
        engine.runtime.bindMath(.{
            .exp = &coremath.exp,
            .log = &coremath.log,
            .log1p = &coremath.log1p,
            .expm1 = &coremath.expm1,
            .sin = &coremath.sin,
            .cos = &coremath.cos,
        }) catch unreachable;
        return engine;
    }

    pub fn deinit(self: *Engine) void {
        self.runtime.deinit();
    }

    /// Bind `name` to a host function that compiled code may call. This is how
    /// a Uniform draw reaches the package's generator.
    pub fn bindExternal(self: *Engine, name: []const u8, address: usize) Error!void {
        self.runtime.registerExternalSymbol(name, address) catch return Error.SymbolRefused;
    }

    /// Lower `module` the rest of the way and compile it to machine code. A refusal keeps
    /// Choir's cause in `refused`.
    pub fn compile(self: *Engine, module: *ir.Operation) Error!Handle {
        self.refused = null;
        const inner = self.runtime.compile(module) catch |err| {
            const reported = self.runtime.reported;
            self.refused = .{
                .err = if (reported) |found| found.err else err,
                .operation = if (reported) |found| found.operation else null,
                .excess = if (reported) |found| found.excess else null,
            };
            if (self.refused.?.excess != null) return Error.TargetBoundExceeded;
            return switch (err) {
                error.OutOfMemory => Error.OutOfMemory,
                else => Error.CompileFailed,
            };
        };
        return .{ .inner = inner };
    }

    /// Whether Choir places the values of the modules compiled from here on. Off, every value
    /// lives in its frame slot, as the allocation check's twin needs, and a target that emits
    /// no such code refuses.
    pub fn placeValues(self: *Engine, on: bool) Error!void {
        self.runtime.placeValues(on) catch return Error.ExecutionUnsupportedOnThisArchitecture;
    }

    /// Resolve `name` as a `Native` program. The signature is checked here,
    /// once, against the one the module recorded, so a mismatch is a refusal
    /// rather than a wrong call.
    pub fn resolve(self: *Engine, handle: Handle, name: []const u8) Error!Native {
        return self.runtime.getFunction(handle.inner, name, Native) catch return Error.CallFailed;
    }

    /// The bytes of machine code `name` occupies in a compiled module, as
    /// Choir recorded when it mapped them.
    pub fn codeBytes(self: *const Engine, handle: Handle, name: []const u8) Error!u64 {
        const modules = self.runtime.modules.items;
        if (handle.inner.index >= modules.len) return Error.CallFailed;
        const module = &modules[handle.inner.index];
        if (!module.live or module.generation != handle.inner.generation) return Error.CallFailed;
        const function = module.functions.getPtr(name) orelse return Error.CallFailed;
        return function.size;
    }

    /// How Choir placed the values of `name` when it emitted the function.
    /// Choir's x86_64 allocator takes a function whole or not at all, and this
    /// package compiles each program to one function, so one operation it does
    /// not model frames the whole program: the same answers, more slowly.
    pub fn placement(self: *const Engine, handle: Handle, name: []const u8) Error!Placement {
        return self.runtime.functionPlacement(handle.inner, name) catch return Error.CallFailed;
    }

    /// How many functions outgrew the bytes of code Choir reserved for them
    /// before emitting, which it sizes by a measured ratio.
    pub fn codeFallbacks(self: *const Engine) u64 {
        return self.runtime.code_fallbacks;
    }

    /// Unmap a compiled module's code.
    pub fn release(self: *Engine, handle: Handle) Error!void {
        self.runtime.release(handle.inner) catch return Error.CallFailed;
    }
};

/// Whether the kernel runs this process with Apple's hardened runtime
/// (`CS_RUNTIME` in its code-signing status). Off macOS no process has it.
pub fn hardenedHost() bool {
    if (comptime builtin.os.tag != .macos) return false;
    const status_operation: c_uint = 0; // CS_OPS_STATUS
    const runtime_flag: u32 = 0x10000; // CS_RUNTIME
    var flags: u32 = 0;
    if (csops(std.c.getpid(), status_operation, &flags, @sizeOf(u32)) != 0) return true;
    return flags & runtime_flag != 0;
}

extern "c" fn csops(pid: c_int, operation: c_uint, status: *u32, size: usize) c_int;

/// coremath's digest order: doubles as integers, negative below positive.
fn digestKey(x: f64) i64 {
    const bits: i64 = @bitCast(x);
    return if (bits < 0) -(bits & std.math.maxInt(i64)) - 1 else bits;
}

fn fromDigestKey(k: i64) u64 {
    return @bitCast(if (k < 0) (-(k + 1)) | std.math.minInt(i64) else k);
}

/// The math routines the engine binds, by name.
const math_names = .{ "exp", "log", "log1p", "expm1", "sin", "cos" };

/// A module of one program `of_<f>` per math routine: it reads a double's bits from `in[0]`
/// and writes the bits of f at it to `out[0]`. A program named `exp` would answer its own call
/// to `exp`, which links to it first.
fn mathProgram(ctx: *ir.Context) !*ir.Operation {
    const words = @import("words.zig");
    const place = words.Words.place;
    const Arith = choir.dialects.ArithDialect;
    const Func = choir.dialects.FuncDialect;
    const natural = try Arith.getScalarType(ctx, .u64);
    const real = try Arith.getScalarType(ctx, .f64);
    const index = try Arith.getIndexType(ctx);
    const buffer = try choir.dialects.MemrefDialect.getMemrefTypeDynamic(ctx, natural, .host);
    const buffers = [_]ir.Type{ buffer, buffer, buffer };
    const module = try choir.dialects.BuiltinDialect.ModuleOp.create(ctx, .unknown);
    errdefer module.op.erase();
    const w = words.Words{ .ctx = ctx, .natural = natural, .index = index };
    const ops = .{
        Arith.ExpOp,   Arith.LogOp, Arith.Log1pOp,
        Arith.Expm1Op, Arith.SinOp, Arith.CosOp,
    };
    inline for (ops, math_names) |Op, name| {
        const function = try Func.FuncOp.create(ctx, .unknown, "of_" ++ name, &buffers, &.{});
        try module.getBodyBlock().addOperation(function.op);
        const entry = function.getEntryBlock();
        const zero = try w.constant(entry, index, 0);
        const in = try w.load(entry, .{ .buffer = entry.arguments.items[0], .offset = zero });
        const x = try place(entry, (try Arith.BitcastOp.create(ctx, .unknown, in, real)).op);
        const y = try place(entry, (try Op.create(ctx, .unknown, x)).op);
        const bits = try place(entry, (try Arith.BitcastOp.create(ctx, .unknown, y, natural)).op);
        try w.store(entry, bits, .{ .buffer = entry.arguments.items[1], .offset = zero });
        try entry.addOperation((try Func.ReturnOp.create(ctx, .unknown, &.{})).op);
    }
    return module.op;
}
