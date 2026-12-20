const std = @import("std");
const builtin = @import("builtin");
const choir = @import("choir");
const choir_load = @import("choir_load");
const coremath = @import("coremath");

const ir = choir.ir;
const backends = choir.backends;

const execution = backends.execution;
pub const Target = choir_load.native.Target;
const Runtime = choir_load.native.Runtime;
const Compiler = execution.native.Compiler;
const ExecutablePolicy = @TypeOf(Runtime.default_executable_policy);

pub const executable_policy: ExecutablePolicy = switch (builtin.os.tag) {
    .linux => .linux,
    .macos => .macos_non_hardened,
    else => .unverified,
};

pub const execution_reason: ?[]const u8 = blk: {
    if (Target.unavailable) |why| break :blk why;
    const signature = choir_load.signature.ofZigFunction(Native);
    if (!Target.admitsSignature(&signature)) {
        break :blk "this execution target does not pass RePPL's four word-buffer parameters";
    }
    if (executable_policy == .unverified or executable_policy != Target.executable_policy)
        break :blk "this package declares no executable-memory policy for this operating system";
    break :blk null;
};

pub const supports_execution = execution_reason == null;

pub const architecture: []const u8 = @tagName(builtin.cpu.arch);

pub const live_modules: u32 = 1;

pub const mapped_bytes: u64 = 1024 * 1024;

pub const image_sections: u32 = @import("capacity_options").image_sections;

pub const image_limits = blk: {
    var image = choir_load.Limits.standard.image;
    image.images = live_modules;
    image.mapped_bytes = mapped_bytes;
    image.relocations = 0;
    image.sections = image_sections;
    image.external_symbols += scalar_bindings.len + 3;
    for (scalar_bindings) |binding| image.external_name_bytes += @intCast(binding.name.len);
    image.external_name_bytes += compact_arena_symbol.len;
    image.external_name_bytes += choir.composition.abi.bind_slot_symbol.len;
    image.external_name_bytes += choir.composition.abi.invoke_slots_symbol.len;
    break :blk image;
};

pub const ImageRefusal = @typeInfo(@FieldType(Runtime, "refusal")).optional.child;

pub const Handle = struct {
    inner: choir_load.Handle,
};

fn sameText(comptime T: type, lhs: ?T, rhs: ?T) bool {
    const a = lhs orelse return rhs == null;
    const b = rhs orelse return false;
    return a.truncated == b.truncated and std.mem.eql(u8, a.slice(), b.slice());
}

pub const Cause = struct {
    err: anyerror,
    operation: ?choir.passes.CauseName = null,
    function: ?choir.passes.CauseName = null,
    symbol: ?choir.passes.CauseName = null,
    detail: ?choir.passes.CauseText = null,
    image: ?ImageRefusal = null,

    pub fn matches(self: Cause, other: Cause) bool {
        if (self.err != other.err) return false;
        if (self.image) |image| {
            const found = other.image orelse return false;
            if (image.limit != found.limit or image.bound != found.bound) return false;
        } else if (other.image != null) return false;
        return sameText(choir.passes.CauseName, self.operation, other.operation) and
            sameText(choir.passes.CauseName, self.function, other.function) and
            sameText(choir.passes.CauseName, self.symbol, other.symbol) and
            sameText(choir.passes.CauseText, self.detail, other.detail);
    }
};

pub const Error = error{
    ExecutionUnsupportedOnThisArchitecture,
    HardenedHost,
    ImageCapacityExceeded,
    CompileFailed,
    CallFailed,
    SymbolRefused,
    OutOfMemory,
};

pub const lgamma_symbol = "reppl_church_lgamma";
pub const compact_arena_symbol = "reppl_church_compact_arena";

const ScalarBinding = struct {
    name: []const u8,
    function: *const fn (f64) callconv(.c) f64,
};

const scalar_bindings = [_]ScalarBinding{
    .{ .name = lgamma_symbol, .function = &lgamma },
};

fn lgamma(value: f64) callconv(.c) f64 {
    if (!(value > 0)) return std.math.nan(f64);
    return std.math.lgamma(f64, value);
}

pub const Native = *const fn ([*]const u64, [*]u64, [*]u64, *[4]u64) callconv(.c) void;
pub const HybridNative = *const fn ([*]const u64, [*]u64, [*]u64, *[4]u64, u64) callconv(.c) void;
/// An entry point with the same arguments as `Native` followed by a pointer to
/// the words of the bound argument.
pub const Holding = *const fn ([*]const u64, [*]u64, [*]u64, *[4]u64, [*]const u64) callconv(.c) void;
pub const HybridHolding = *const fn ([*]const u64, [*]u64, [*]u64, *[4]u64, [*]const u64, u64) callconv(.c) void;
/// Run once when binding an argument. The first pointer gives the input words
/// and the second points to the storage for the bound value.
pub const Staging = *const fn ([*]const u64, [*]u64) callconv(.c) void;
pub const HybridStaging = *const fn ([*]const u64, [*]u64, u64) callconv(.c) void;

const cleanup = [_]*const fn () choir.passes.Pass{
    choir.passes.createCanonicalizationPass,
    choir.passes.createConstantFoldingPass,
    choir.passes.createCommonSubexpressionEliminationPass,
    choir.passes.createDeadCodeEliminationPass,
};

pub fn clean(allocator: std.mem.Allocator, module: *ir.Operation) Error!void {
    var manager = choir.passes.PassManager.init(allocator);
    defer manager.deinit();
    for (cleanup) |create| manager.addPass(create()) catch return Error.OutOfMemory;
    if (manager.run(module, module.getContext()) != .success) return Error.CompileFailed;
}

pub const Engine = struct {
    runtime: Runtime,
    compiler: Compiler,
    refused: ?Cause = null,

    pub fn init(allocator: std.mem.Allocator) Error!Engine {
        return initWith(allocator, null);
    }

    pub fn initSharing(
        allocator: std.mem.Allocator,
        working: std.mem.Allocator,
    ) Error!Engine {
        return initWith(allocator, working);
    }

    fn initWith(
        allocator: std.mem.Allocator,
        working: ?std.mem.Allocator,
    ) Error!Engine {
        if (!supports_execution) return Error.ExecutionUnsupportedOnThisArchitecture;
        if (hardenedHost()) return Error.HardenedHost;
        const runtime_limits: choir_load.Limits = .{
            .image = image_limits,
            .relocations = .program,
        };
        var engine: Engine = .{
            .runtime = Runtime.initWithExecutablePolicy(allocator, runtime_limits, executable_policy) catch |err| return switch (err) {
                error.ExecutionUnavailable,
                error.UnsupportedArchitecture,
                => Error.ExecutionUnsupportedOnThisArchitecture,
                error.UnsupportedPublicationPolicy => Error.ExecutionUnsupportedOnThisArchitecture,
                error.OutOfMemory => Error.OutOfMemory,
                error.ImageTableFull, error.Overflow => Error.SymbolRefused,
            },
            .compiler = Compiler.init(working orelse allocator),
        };
        errdefer engine.deinit();
        engine.runtime.bindMath(.{
            .exp = &coremath.exp,
            .log = &coremath.log,
            .log1p = &coremath.log1p,
            .expm1 = &coremath.expm1,
            .sin = &coremath.sin,
            .cos = &coremath.cos,
        }) catch return Error.SymbolRefused;
        for (scalar_bindings) |binding| try engine.bindExternal(binding.name, @intFromPtr(binding.function));
        try engine.bindExternal(compact_arena_symbol, @intFromPtr(&@import("data/compact.zig").compactArena));
        return engine;
    }

    pub fn deinit(self: *Engine) void {
        self.compiler.deinit();
        self.runtime.deinit();
    }

    pub fn bindExternal(self: *Engine, name: []const u8, address: usize) Error!void {
        self.runtime.registerExternalSymbol(name, address) catch return Error.SymbolRefused;
    }

    pub fn compile(self: *Engine, module: *ir.Operation) Error!Handle {
        self.refused = null;
        module.getContext().arithmetic_policy.library = .correctly_rounded;
        const inner = self.compiler.compile(&self.runtime, module) catch |err| {
            const reported = self.compiler.reported;
            self.refused = .{
                .err = if (reported) |found| found.err else err,
                .operation = if (reported) |found| .of(found.operation) else null,
                .function = if (reported) |found| if (found.function) |name| .of(name) else null else null,
                .symbol = if (reported) |found| if (found.symbol) |name| .of(name) else null else null,
                .detail = if (reported) |found| if (found.detail.len > 0) .of(found.detail) else null else null,
                .image = if (err == error.ImageTableFull) self.runtime.refusal else null,
            };
            if (self.refused.?.image != null) return Error.ImageCapacityExceeded;
            return switch (err) {
                error.OutOfMemory => Error.OutOfMemory,
                else => Error.CompileFailed,
            };
        };
        return .{ .inner = inner };
    }

    pub fn releaseWorking(self: *Engine) void {
        self.compiler.releaseWorking();
    }

    pub fn resolve(self: *Engine, handle: Handle, name: []const u8) Error!Native {
        return self.runtime.getFunction(handle.inner, name, Native) catch return Error.CallFailed;
    }

    pub fn resolveAs(self: *Engine, handle: Handle, name: []const u8, comptime Function: type) Error!Function {
        return self.runtime.getFunction(handle.inner, name, Function) catch return Error.CallFailed;
    }

    pub fn codeBytes(self: *const Engine, handle: Handle, name: []const u8) Error!u64 {
        return self.runtime.functionSize(handle.inner, name) catch return Error.CallFailed;
    }

    pub fn release(self: *Engine, handle: Handle) Error!void {
        self.runtime.release(handle.inner) catch return Error.CallFailed;
    }
};

pub fn hardenedHost() bool {
    if (comptime !builtin.os.tag.isDarwin()) return false;
    const Darwin = struct {
        extern "c" fn csops(pid: c_int, operation: c_uint, status: *u32, size: usize) c_int;
    };
    const status_operation: c_uint = 0;
    const runtime_flag: u32 = 0x10000;
    var flags: u32 = 0;
    if (Darwin.csops(std.c.getpid(), status_operation, &flags, @sizeOf(u32)) != 0) return true;
    return flags & runtime_flag != 0;
}

fn digestKey(x: f64) i64 {
    const bits: i64 = @bitCast(x);
    return if (bits < 0) -(bits & std.math.maxInt(i64)) - 1 else bits;
}

fn fromDigestKey(k: i64) u64 {
    return @bitCast(if (k < 0) (-(k + 1)) | std.math.minInt(i64) else k);
}

const math_names = .{ "exp", "log", "log1p", "expm1", "sin", "cos" };

const low_image_sections: u32 = 3;

const relocations_per_import: u32 = 2;

fn mathProgram(ctx: *ir.Context) !*ir.Operation {
    const words = @import("words.zig");
    const place = words.Words.place;
    const Arith = choir.dialects.ArithDialect;
    const Func = choir.dialects.FuncDialect;
    const natural = try Arith.getScalarType(ctx, .u64);
    const real = try Arith.getScalarType(ctx, .f64);
    const index = try Arith.getIndexType(ctx);
    const buffer = try choir.dialects.MemrefDialect.getMemrefTypeDynamic(ctx, natural, .host);
    const buffers = [_]ir.Type{ buffer, buffer, buffer, buffer };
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

var probe_seen: usize = 0;

fn probeDraw(chain: *[4]u64) callconv(.c) f64 {
    probe_seen = @intFromPtr(chain);
    return @import("runtime.zig").uniformOn(chain);
}
