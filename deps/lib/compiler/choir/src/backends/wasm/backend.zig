const std = @import("std");
const choir_load = @import("choir_load");
const ir = @import("core");
const dialects = @import("dialects");
const low = @import("low");
const lower_mod = @import("lower");
const backends = @import("../root.zig");
const library = @import("lower").library;
const wasm = @import("root.zig");

const Allocator = std.mem.Allocator;
const BackendError = backends.interface.BackendError;
const BuiltinDialect = dialects.BuiltinDialect;
const FuncDialect = dialects.FuncDialect;
const MemrefDialect = dialects.MemrefDialect;

pub const Backend = struct {
    allocator: Allocator,
    ctx: *ir.Context,
    arch: wasm.Arch = .wasm32,
    simd: bool = false,
    math_imports: bool = false,
    refused: ?*ir.Operation = null,
    memory_import: ?wasm.emission.memory.Import = null,
    memory_refusal: wasm.emission.memory.Refusal = .{},
    window: ?wasm.window.Config = null,
    last_stats: wasm.Stats = .{},

    pub fn init(allocator: Allocator, ctx: *ir.Context) Allocator.Error!Backend {
        return .{
            .allocator = allocator,
            .ctx = ctx,
        };
    }

    pub fn deinit(_: *Backend) void {}

    pub fn importMath(self: *Backend) void {
        self.math_imports = true;
    }

    pub fn importMemory(self: *Backend, memory: wasm.emission.memory.Import) void {
        self.memory_import = memory;
    }

    pub fn verify(_: *Backend, module: *ir.Operation) BackendError!void {
        return backends.contract.verifyModule("backend/wasm/verify", module);
    }

    pub fn lower(self: *Backend, module: *ir.Operation) BackendError!*ir.Operation {
        try self.verify(module);
        return module;
    }

    pub fn emit(
        self: *Backend,
        module: *ir.Operation,
        options: backends.interface.EmitOptions,
        writer: *std.Io.Writer,
    ) BackendError!void {
        self.memory_refusal = .{};
        self.refused = null;
        self.last_stats = .{};
        const lowered = try self.lower(module);
        var low_mod = low.Module.init(self.allocator) catch |err| return mapModuleError(err);
        defer low_mod.deinit();
        try self.lowerStructuredToLow(lowered, options, &low_mod);
        const encoded = self.compileLowModule(&low_mod, options) catch |err| return mapEmitError(err);
        defer self.allocator.free(encoded);
        writer.writeAll(encoded) catch return BackendError.CodeGenFailed;
    }

    pub fn compileModuleToArtifact(
        self: *Backend,
        module: *ir.Operation,
        options: backends.interface.EmitOptions,
    ) BackendError!choir_load.artifact.Artifact {
        self.memory_refusal = .{};
        self.refused = null;
        self.last_stats = .{};
        const lowered = try self.lower(module);
        var low_mod = low.Module.init(self.allocator) catch |err| return mapModuleError(err);
        defer low_mod.deinit();
        try self.lowerStructuredToLow(lowered, options, &low_mod);
        const encoded = self.compileLowModule(&low_mod, options) catch |err| return mapEmitError(err);
        defer self.allocator.free(encoded);

        const name = options.entry orelse "module";
        var artifact = choir_load.artifact.webassemblyModuleArtifact(
            self.allocator,
            name,
            encoded,
        ) catch return error.OutOfMemory;
        errdefer artifact.deinit();

        for (low_mod.symbols.items) |sym| {
            if (sym.kind != .function) continue;
            if (sym.linkage == .import) {
                if (coreMathSymbol(sym.name)) |mf| {
                    artifact.linkage.addRequired(.{
                        .name = @tagName(mf),
                        .kind = .function,
                        .binding = .external,
                    }) catch return error.OutOfMemory;
                } else {
                    artifact.linkage.addRequired(.{
                        .name = sym.name,
                        .kind = .function,
                        .binding = .external,
                    }) catch return error.OutOfMemory;
                }
            } else if (sym.def != low.none) {
                const exported = if (options.entry) |wanted|
                    std.mem.eql(u8, sym.name, wanted)
                else
                    sym.linkage == .@"export";
                if (exported) {
                    artifact.linkage.addProvided(.{
                        .name = sym.name,
                        .kind = .function,
                        .binding = .external,
                    }) catch return error.OutOfMemory;
                }
            }
        }
        return artifact;
    }

    fn compileLowModule(
        self: *Backend,
        low_mod: *const low.Module,
        options: backends.interface.EmitOptions,
    ) wasm.emit.Error![]u8 {
        return wasm.compileLow(self.allocator, low_mod, .{
            .arch = self.arch,
            .simd = self.simd,
            .entry = options.entry,
            .memory_import = self.memory_import,
            .memory_refusal = &self.memory_refusal,
            .math_imports = self.math_imports,
            .wasm32_address_guard = self.arch == .wasm32,
            .window = self.window,
            .stats = &self.last_stats,
        });
    }

    fn checkMemoryLayout(self: *Backend, module_op: *ir.Operation) BackendError!void {
        if (self.memory_import) |mi| {
            mi.check(&self.memory_refusal) catch return BackendError.CodeGenFailed;
        }
        if (self.arch != .wasm32) return;
        const base: u64 = if (self.memory_import) |mi| mi.constant_offset else 0;
        const body = (BuiltinDialect.ModuleOp{ .op = module_op }).getBodyBlock();
        var cursor: u64 = base;
        var count: u32 = 0;
        for ([_]bool{ true, false }) |want_initial| {
            var ops = body.getOperations();
            while (ops.next()) |op| {
                if (!std.mem.eql(u8, op.name.name, MemrefDialect.GlobalOp.operation_name)) continue;
                const g = MemrefDialect.GlobalOp{ .op = op };
                if ((g.getInitial() != null) != want_initial) continue;
                const mt = g.getType() orelse return BackendError.CodeGenFailed;
                const size = dialects.memref.staticByteSize(mt) orelse return BackendError.CodeGenFailed;
                const alignment = g.getAlignment() orelse return BackendError.CodeGenFailed;
                if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) return BackendError.CodeGenFailed;
                const start = std.mem.alignForward(u64, cursor, alignment);
                const end = std.math.add(u64, start, size) catch {
                    _ = self.memory_refusal.reject(.address_space, wasm.emission.memory.offset_max, start, size) catch {};
                    return BackendError.CodeGenFailed;
                };
                if (end > wasm.emission.memory.offset_max) {
                    _ = self.memory_refusal.reject(.address_space, wasm.emission.memory.offset_max, start, size) catch {};
                    return BackendError.CodeGenFailed;
                }
                cursor = end;
                count += 1;
            }
        }
        if (count != 0) {
            const aligned_end = std.mem.alignForward(u64, cursor, 16);
            if (aligned_end > wasm.emission.memory.offset_max) {
                _ = self.memory_refusal.reject(.address_space, wasm.emission.memory.offset_max, base, aligned_end - base) catch {};
                return BackendError.CodeGenFailed;
            }
            if (self.memory_import) |mi| {
                mi.checkExtent(@intCast(aligned_end), &self.memory_refusal) catch return BackendError.CodeGenFailed;
            }
        }
    }

    fn checkMathPolicy(self: *Backend, op: *ir.Operation) BackendError!void {
        const name = op.name.name;
        if (library.classify(name) != null or std.mem.eql(u8, name, "arith.round")) {
            if (!self.math_imports or wasm.emission.math.classify(op) == null) {
                self.refused = op;
                return BackendError.UnsupportedOperation;
            }
        }
        for (op.regions.items) |*region| {
            var block_iter = region.getBlocks();
            while (block_iter.next()) |block| {
                var ops = block.getOperations();
                while (ops.next()) |child| try self.checkMathPolicy(child);
            }
        }
    }

    fn lowerStructuredToLow(
        self: *Backend,
        module_op: *ir.Operation,
        options: backends.interface.EmitOptions,
        low_mod: *low.Module,
    ) BackendError!void {
        if (!std.mem.eql(u8, module_op.name.name, BuiltinDialect.ModuleOp.operation_name)) {
            return BackendError.CodeGenFailed;
        }
        try self.checkMemoryLayout(module_op);

        const body = (BuiltinDialect.ModuleOp{ .op = module_op }).getBodyBlock();
        var refusal: ?lower_mod.Refusal = null;

        var ops = body.getOperations();
        while (ops.next()) |op| {
            if (std.mem.eql(u8, op.name.name, MemrefDialect.GlobalOp.operation_name)) {
                _ = lower_mod.global(low_mod, op, .local, &refusal) catch |err| {
                    if (err == error.Unsupported) self.refused = op;
                    return mapLowerError(err);
                };
            }
        }

        var found_entry = options.entry == null;
        ops = body.getOperations();
        while (ops.next()) |op| {
            if (!std.mem.eql(u8, op.name.name, FuncDialect.FuncOp.operation_name)) continue;
            const f = FuncDialect.FuncOp{ .op = op };
            const fn_name = f.getName() orelse return BackendError.CodeGenFailed;
            if (!f.isDeclaration()) {
                try self.checkMathPolicy(op);
            }
            const linkage: low.module.Linkage = if (f.isDeclaration())
                .import
            else if (options.entry) |wanted| blk: {
                if (std.mem.eql(u8, fn_name, wanted)) {
                    found_entry = true;
                    break :blk .@"export";
                }
                break :blk .local;
            } else if (ir.SymbolTable.getSymbolVisibility(op) == .public)
                .@"export"
            else
                .local;
            const sym = lower_mod.declare(self.allocator, low_mod, op, linkage, &refusal) catch |err| {
                if (err == error.Unsupported) self.refused = op;
                return mapLowerError(err);
            };
            try applySignednessExt(self.allocator, low_mod, sym, op);
        }
        if (!found_entry) return BackendError.FunctionNotFound;

        var builder = low.Builder.init(self.allocator);
        defer builder.deinit();

        ops = body.getOperations();
        while (ops.next()) |op| {
            if (!std.mem.eql(u8, op.name.name, FuncDialect.FuncOp.operation_name)) continue;
            const f = FuncDialect.FuncOp{ .op = op };
            if (f.isDeclaration()) continue;
            const fn_name = f.getName() orelse return BackendError.CodeGenFailed;
            const sym = low_mod.find(fn_name) orelse return BackendError.CodeGenFailed;
            var lowered_fn = lower_mod.functionWith(self.allocator, low_mod, &builder, op, .{}, &refusal) catch |err| {
                if (err == error.Unsupported) {
                    self.refused = if (refusal) |r| findOperationByName(op, r.operation) orelse op else op;
                }
                return mapLowerError(err);
            };
            lowered_fn.sig = low_mod.symbols.items[sym].sig;
            low_mod.define(sym, lowered_fn) catch |err| {
                lowered_fn.deinit(self.allocator);
                return mapLowerError(err);
            };
        }
    }
};

fn extForType(t: ir.Type) low.module.Extension {
    const scalar = wasm.emission.types.scalarKindForType(t) orelse return .none;
    return switch (scalar) {
        .i8, .i16 => .sign,
        .u8, .u16 => .zero,
        else => .none,
    };
}

fn applySignednessExt(allocator: Allocator, low_mod: *low.Module, sym: low.SymbolId, func_op: *ir.Operation) BackendError!void {
    const f = FuncDialect.FuncOp{ .op = func_op };
    const old_sig = low_mod.sig(low_mod.symbols.items[sym].sig);
    const inputs: ?[]const ir.Type = if (f.hasBody()) null else f.getInputTypes();
    const results = f.getResultTypes();

    var changed = false;
    const params = allocator.alloc(low.Param, old_sig.params.len) catch return error.OutOfMemory;
    defer allocator.free(params);
    for (old_sig.params, params, 0..) |p, *dst, k| {
        dst.* = p;
        const ir_ty: ?ir.Type = if (f.hasBody()) f.getArgument(k).type else if (inputs) |ts| ts[k] else null;
        if (ir_ty) |t| {
            const e = extForType(t);
            if (e != dst.ext) {
                dst.ext = e;
                changed = true;
            }
        }
    }
    const res_params = allocator.alloc(low.Param, old_sig.results.len) catch return error.OutOfMemory;
    defer allocator.free(res_params);
    for (old_sig.results, res_params, 0..) |r, *dst, k| {
        dst.* = r;
        if (k < results.len) {
            const e = extForType(results[k]);
            if (e != dst.ext) {
                dst.ext = e;
                changed = true;
            }
        }
    }
    if (!changed) return;
    const new_sig = low_mod.signature(.{
        .params = params,
        .results = res_params,
        .conv = old_sig.conv,
        .fixed = old_sig.fixed,
    }) catch return error.OutOfMemory;
    low_mod.symbols.items[sym].sig = new_sig;
}

fn findOperationByName(root: *ir.Operation, name: []const u8) ?*ir.Operation {
    if (std.mem.eql(u8, root.name.name, name)) return root;
    for (root.regions.items) |*region| {
        var blocks = region.getBlocks();
        while (blocks.next()) |block| {
            var ops = block.getOperations();
            while (ops.next()) |child| {
                if (findOperationByName(child, name)) |found| return found;
            }
        }
    }
    return null;
}

fn coreMathSymbol(name: []const u8) ?wasm.emission.math.Function {
    if (!std.mem.startsWith(u8, name, "coremath_")) return null;
    return std.meta.stringToEnum(wasm.emission.math.Function, name["coremath_".len..]);
}

fn mapModuleError(err: low.module.Error) BackendError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => error.CodeGenFailed,
    };
}

fn mapLowerError(err: lower_mod.Error) BackendError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.Unsupported => error.UnsupportedOperation,
        else => error.CodeGenFailed,
    };
}

fn mapEmitError(err: wasm.emit.Error) BackendError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.FunctionNotFound => error.FunctionNotFound,
        error.UnsupportedOperation => error.UnsupportedOperation,
        else => error.CodeGenFailed,
    };
}

pub fn initHandle(
    allocator: Allocator,
    ctx: *ir.Context,
) BackendError!backends.interface.BackendHandle {
    return backends.interface.initHandle(
        Backend,
        allocator,
        ctx,
        backends.interface.BackendTarget.wasm,
        "wasm",
        .{
            .artifact = .{ .webassembly_module = true },
        },
    );
}
