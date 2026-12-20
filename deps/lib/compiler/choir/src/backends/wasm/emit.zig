const std = @import("std");
const alloc_arena = @import("alloc_arena");
const low = @import("low");
const binary = @import("binary/root.zig");
const structurize = @import("structurize.zig");
const window_mod = @import("window.zig");
const memory_mod = @import("emission/memory.zig");
const math_mod = @import("emission/math.zig");

const Allocator = std.mem.Allocator;
const Type = low.Type;
const Op = low.Op;
const Value = low.Value;
const BlockId = low.BlockId;
const SymbolId = low.SymbolId;
const SigId = low.SigId;
const Function = low.Function;
const Module = low.Module;
const ValueType = binary.ValueType;
const none = low.none;

pub const Arch = enum {
    wasm32,
    wasm64,
};

pub const ImportModule = struct {
    symbol: []const u8,
    module: []const u8,
    field: []const u8,
};

pub const MemoryImportName = struct {
    module: []const u8 = "env",
    name: []const u8 = "memory",
};

pub const Options = struct {
    arch: Arch = .wasm32,
    simd: bool = false,
    optimize: bool = false,
    entry: ?[]const u8 = null,
    memory_import: ?memory_mod.Import = null,
    import_memory: ?MemoryImportName = null,
    memory_refusal: ?*memory_mod.Refusal = null,
    math_imports: bool = false,
    export_memory: bool = true,
    export_data_end: bool = true,
    table64: bool = false,
    tail_calls: bool = false,
    export_table: bool = false,
    growable_table: bool = false,
    export_stack_pointer: bool = false,
    export_data_symbols: bool = false,
    synthesize_builtins: bool = true,
    wasm32_address_guard: bool = false,
    window: ?window_mod.Config = null,
    stack_size: u32 = 65536,
    stack_top: ?u64 = null,
    stack_first: bool = false,
    function_names: bool = false,
    data_base: u64 = 0,
    initial_memory: ?u64 = null,
    max_memory: ?u64 = null,
    import_modules: []const ImportModule = &.{},
    stats: ?*Stats = null,
};

pub const Stats = struct {
    functions: u32 = 0,
    imports: u32 = 0,
    exports: u32 = 0,
    table_entries: u32 = 0,
    data_objects: u32 = 0,
    data_end: u64 = 0,
    window_checks_emitted: u32 = 0,
    window_checks_elided: u32 = 0,
    locals_allocated: u32 = 0,
    max_function_locals: u32 = 0,
    structurize: structurize.Stats = .{},
    reducible: low.reducible.Report = .{},
};

pub const Error = Allocator.Error || low.legalize.Error || low.aegraph.Error || low.reducible.Error || structurize.Error || error{
    UnsupportedOperation,
    FunctionNotFound,
    InvalidMemory,
    CapacityOverflow,
    CodeGenFailed,
};

pub fn legalTarget(arch: Arch, simd: bool) *const low.legal.Target {
    return switch (arch) {
        .wasm32 => if (simd) &low.legal.wasm32_simd else &low.legal.wasm32,
        .wasm64 => if (simd) &low.legal.wasm64_simd else &low.legal.wasm64,
    };
}

pub fn compileLow(gpa: Allocator, m: *const Module, options: Options) Error![]u8 {
    const target = legalTarget(options.arch, options.simd);
    var legal_mod = try Module.init(gpa);
    defer legal_mod.deinit();
    switch (try low.legalize.module(gpa, target, m, &legal_mod)) {
        .legalized => {},
        .refused => return error.CodeGenFailed,
    }
    if (options.optimize) {
        try low.aegraph.module(gpa, &legal_mod, .{ .target = target }, null);
    }
    var red_report: low.reducible.Report = .{};
    try low.reducible.module(gpa, &legal_mod, .{}, &red_report);
    if (options.stats) |st| st.reducible = red_report;
    return emitLegalized(gpa, &legal_mod, options);
}

pub const FuncType = struct {
    params: []const ValueType,
    results: []const ValueType,

    fn eql(a: FuncType, b: FuncType) bool {
        return std.mem.eql(ValueType, a.params, b.params) and std.mem.eql(ValueType, a.results, b.results);
    }
};

pub const LocalRun = struct {
    count: u32,
    ty: ValueType,
};

pub const ExternalHost = struct {
    tail_calls: bool = false,
    arch: Arch = .wasm64,
    stack_global: u32 = 0,
    window: ?window_mod.Config = null,
    window_globals: ?window_mod.Globals = null,
    symbol_addresses: []const u64 = &.{},
    relocatable_symbols: []const bool = &.{},
};

pub const Relocation = struct {
    function: u32,
    at: u32,
    symbol: SymbolId,
};

pub const BranchHint = window_mod.BranchHint;

pub const CompiledFunction = struct {
    signature: u32,
    locals: []const LocalRun,
    body: []const u8,
    branch_hints: []const BranchHint = &.{},
};

pub const CompiledFunctions = struct {
    arena: alloc_arena.Arena,
    signatures: []const FuncType,
    functions: []const CompiledFunction,
    relocations: []const Relocation,
    checks: [2]?u32 = .{ null, null },

    pub fn deinit(self: *CompiledFunctions) void {
        self.arena.deinit();
    }
};

const ExternalEmit = struct {
    host: ExternalHost,
    func_index: u32 = 0,
    relocations: *std.ArrayList(Relocation),
    first_check: u32,
    checks: *[2]?u32,
    used_checks: *u32,
};

const Bytes = struct {
    gpa: Allocator,
    list: std.ArrayList(u8) = .empty,

    fn deinit(self: *Bytes) void {
        self.list.deinit(self.gpa);
    }

    pub fn writeByte(self: *Bytes, byte: u8) Allocator.Error!void {
        try self.list.append(self.gpa, byte);
    }

    pub fn writeAll(self: *Bytes, data: []const u8) Allocator.Error!void {
        try self.list.appendSlice(self.gpa, data);
    }

    fn emitSection(self: *Bytes, into: *Bytes, id: binary.Section) Allocator.Error!void {
        try binary.writeSectionHeader(into, id, self.list.items.len);
        try into.writeAll(self.list.items);
        self.list.clearRetainingCapacity();
    }
};

const ImportEntry = struct {
    module_name: []const u8,
    field_name: []const u8,
    kind: binary.ExternalKind,
    type_idx: u32 = 0,
    val_type: ValueType = .i64,
    mutable: bool = false,
    mem_min: u64 = 0,
    mem_max: ?u64 = null,
    wide: bool = false,
};

const SynthBuiltin = enum {
    memmove,
    memset,
};

const FunctionRole = enum(u8) {
    none,
    imported,
    defined,
    synth_memmove,
    synth_memset,
};

fn wasmValueType(t: Type, arch: Arch) ?ValueType {
    if (t.isVector()) return .v128;
    return switch (t) {
        .i1, .i8, .i16, .i32 => .i32,
        .i64 => .i64,
        .f32 => .f32,
        .f64 => .f64,
        .ptr => if (arch == .wasm64) .i64 else .i32,
        else => null,
    };
}

fn coreMathName(name: []const u8) ?math_mod.Function {
    if (!std.mem.startsWith(u8, name, "coremath_")) return null;
    return std.meta.stringToEnum(math_mod.Function, name["coremath_".len..]);
}

fn isBuiltinMemory(m: *const Module, sig_id: SigId, arch: Arch, source: Type) bool {
    const s = m.sig(sig_id);
    if (s.params.len != 3 or s.results.len != 1) return false;
    const size = s.params[2].ty;
    return s.params[0].ty == .ptr and s.params[1].ty == source and
        (size == .i64 or (arch == .wasm32 and size == .i32)) and s.results[0].ty == .ptr;
}

const ModulePlan = struct {
    gpa: Allocator,
    arena_state: alloc_arena.Arena,
    m: *const Module,
    options: Options,
    ptr_type: ValueType,
    is_wasm64: bool,
    table64: bool,

    types: std.ArrayList(FuncType) = .empty,
    sig_type: []u32,
    sym_role: []FunctionRole,
    sym_func_idx: []u32,
    sym_data_addr: []u64,
    sym_data_canon: []SymbolId,
    sym_table_slot: []u32,

    imports: std.ArrayList(ImportEntry) = .empty,
    num_func_imports: u32 = 0,
    defined_syms: std.ArrayList(SymbolId) = .empty,
    synth_list: std.ArrayList(struct { kind: SynthBuiltin, type_idx: u32, func_idx: u32 }) = .empty,
    table_funcs: std.ArrayList(u32) = .empty,

    live: []bool = &.{},
    needs_memory: bool = false,
    needs_table: bool = false,
    needs_stack: bool = false,
    has_data: bool = false,
    data_base: u64 = 0,
    initialized_end: u64 = 0,
    data_end: u64 = 0,
    stack_top: u64 = 0,
    memory_pages: u64 = 1,

    data_end_global: u32 = none,
    stack_global: u32 = none,
    data_exports: std.ArrayList(struct { sym: SymbolId, global_idx: u32 }) = .empty,
    window_globals: ?window_mod.Globals = null,
    window_aligned_func: u32 = none,
    window_range_func: u32 = none,
    window_aligned_type: u32 = none,
    window_range_type: u32 = none,
    window_one_type: u32 = none,
    window_two_type: u32 = none,

    fn init(gpa: Allocator, m: *const Module, options: Options) Error!ModulePlan {
        const is_wasm64 = options.arch == .wasm64;
        const table64 = if (options.window) |w| w.table64 else options.table64;
        const n_syms = m.symbols.items.len;
        const n_sigs = m.signatures.items.len;
        var plan: ModulePlan = .{
            .gpa = gpa,
            .arena_state = alloc_arena.Arena.init(gpa),
            .m = m,
            .options = options,
            .ptr_type = if (is_wasm64) .i64 else .i32,
            .is_wasm64 = is_wasm64,
            .table64 = table64,
            .sig_type = try gpa.alloc(u32, n_sigs),
            .sym_role = try gpa.alloc(FunctionRole, n_syms),
            .sym_func_idx = try gpa.alloc(u32, n_syms),
            .sym_data_addr = try gpa.alloc(u64, n_syms),
            .sym_data_canon = try gpa.alloc(SymbolId, n_syms),
            .sym_table_slot = try gpa.alloc(u32, n_syms),
            .live = try gpa.alloc(bool, n_syms),
        };
        errdefer plan.deinit();
        @memset(plan.sig_type, none);
        @memset(plan.sym_role, .none);
        @memset(plan.sym_func_idx, none);
        @memset(plan.sym_data_addr, 0);
        for (plan.sym_data_canon, 0..) |*c, idx| c.* = @intCast(idx);
        @memset(plan.sym_table_slot, 0);
        @memset(plan.live, false);
        try plan.build();
        return plan;
    }

    fn deinit(self: *ModulePlan) void {
        self.types.deinit(self.gpa);
        self.gpa.free(self.sig_type);
        self.gpa.free(self.sym_role);
        self.gpa.free(self.sym_func_idx);
        self.gpa.free(self.sym_data_addr);
        if (self.sym_data_canon.len != 0) self.gpa.free(self.sym_data_canon);
        self.gpa.free(self.sym_table_slot);
        if (self.live.len != 0) self.gpa.free(self.live);
        self.imports.deinit(self.gpa);
        self.defined_syms.deinit(self.gpa);
        self.synth_list.deinit(self.gpa);
        self.table_funcs.deinit(self.gpa);
        self.data_exports.deinit(self.gpa);
        self.arena_state.deinit();
    }

    fn windowType(self: *ModulePlan, aligned: bool) Allocator.Error!u32 {
        return self.internType(if (aligned) &.{.i64} else &.{ .i64, .i64 }, &.{.i64});
    }

    fn internType(self: *ModulePlan, params: []const ValueType, results: []const ValueType) Allocator.Error!u32 {
        const cand: FuncType = .{ .params = params, .results = results };
        for (self.types.items, 0..) |existing, k| {
            if (existing.eql(cand)) return @intCast(k);
        }
        const a = self.arena_state.allocator();
        const idx: u32 = @intCast(self.types.items.len);
        try self.types.append(self.gpa, .{
            .params = try a.dupe(ValueType, params),
            .results = try a.dupe(ValueType, results),
        });
        return idx;
    }

    fn internSig(self: *ModulePlan, sig_id: SigId) Error!u32 {
        if (self.sig_type[sig_id] != none) return self.sig_type[sig_id];
        const sig = self.m.sig(sig_id);
        const a = self.arena_state.allocator();
        const params = try a.alloc(ValueType, sig.params.len);
        for (sig.params, params) |p, *out| {
            out.* = wasmValueType(p.ty, self.options.arch) orelse return error.UnsupportedOperation;
        }
        const results = try a.alloc(ValueType, sig.results.len);
        for (sig.results, results) |r, *out| {
            out.* = wasmValueType(r.ty, self.options.arch) orelse return error.UnsupportedOperation;
        }
        const idx = try self.internType(params, results);
        self.sig_type[sig_id] = idx;
        return idx;
    }

    fn computeLive(self: *ModulePlan) Allocator.Error!void {
        const m = self.m;
        var queue: std.ArrayList(SymbolId) = .empty;
        defer queue.deinit(self.gpa);
        for (m.symbols.items, 0..) |s, k| {
            const sym: SymbolId = @intCast(k);
            const is_root = (s.kind == .function and s.def != none and self.shouldExport(sym)) or
                ((s.kind == .data or s.kind == .tls) and s.def != none and s.linkage == .@"export");
            if (!is_root) continue;
            self.live[k] = true;
            try queue.append(self.gpa, sym);
        }
        if (queue.items.len == 0) {
            @memset(self.live, true);
            return;
        }
        var head: usize = 0;
        while (head < queue.items.len) : (head += 1) {
            const sym = queue.items[head];
            const s = m.symbols.items[sym];
            if (s.def == none) continue;
            if (s.kind == .function) {
                const f = &m.bodies.items[s.def];
                for (0..f.instCount()) |ii| {
                    const inst_id: Value = @intCast(ii);
                    switch (f.op(inst_id)) {
                        .call, .tail_call => {
                            const target = f.callee(inst_id);
                            if (target < self.live.len and !self.live[target]) {
                                self.live[target] = true;
                                try queue.append(self.gpa, target);
                            }
                        },
                        .symbol_addr, .tls_addr => {
                            const target = f.a(inst_id);
                            if (target < self.live.len and !self.live[target]) {
                                self.live[target] = true;
                                try queue.append(self.gpa, target);
                            }
                        },
                        else => {},
                    }
                }
            } else if (s.kind == .data or s.kind == .tls) {
                for (m.data.items[s.def].relocs) |rel| {
                    if (rel.symbol < self.live.len and !self.live[rel.symbol]) {
                        self.live[rel.symbol] = true;
                        try queue.append(self.gpa, rel.symbol);
                    }
                }
            }
        }
    }

    fn build(self: *ModulePlan) Error!void {
        const m = self.m;
        self.data_base = self.options.data_base;
        try self.computeLive();

        if (self.options.memory_import) |mi| {
            var local_refusal: memory_mod.Refusal = .{};
            const target_refusal = self.options.memory_refusal orelse &local_refusal;
            mi.check(target_refusal) catch return error.InvalidMemory;
            self.needs_memory = true;
            self.data_base = mi.constant_offset;
        }

        if (self.options.window != null) {
            self.needs_memory = true;
            self.needs_table = true;
        }
        if (self.options.export_table) {
            self.needs_table = true;
        }
        if (self.options.export_stack_pointer) {
            self.needs_stack = true;
            self.needs_memory = true;
        }

        for (m.symbols.items, 0..) |s, k| {
            if (!self.live[k]) continue;
            if (s.kind != .function) continue;
            const sig = m.sig(s.sig);
            for (sig.params) |p| if (p.ty == .ptr) {
                self.needs_memory = true;
            };
            for (sig.results) |r| if (r.ty == .ptr) {
                self.needs_memory = true;
            };
            if (s.linkage == .import) {
                if (self.options.synthesize_builtins and (std.mem.eql(u8, s.name, "memmove") or std.mem.eql(u8, s.name, "memcpy")) and isBuiltinMemory(m, s.sig, self.options.arch, .ptr)) {
                    self.sym_role[k] = .synth_memmove;
                    self.needs_memory = true;
                } else if (self.options.synthesize_builtins and std.mem.eql(u8, s.name, "memset") and isBuiltinMemory(m, s.sig, self.options.arch, .i32)) {
                    self.sym_role[k] = .synth_memset;
                    self.needs_memory = true;
                } else {
                    self.sym_role[k] = .imported;
                }
            } else if (s.def != none) {
                self.sym_role[k] = .defined;
                const f = &m.bodies.items[s.def];
                if (f.slots.len != 0) {
                    self.needs_memory = true;
                    self.needs_stack = true;
                }
                for (0..f.instCount()) |ii| {
                    const inst_id: Value = @intCast(ii);
                    const o = f.op(inst_id);
                    if (!o.isCore()) {
                        const desc = m.intrinsicInfo(o) orelse return error.UnsupportedOperation;
                        if (std.mem.eql(u8, desc.name, "wasm.memory.size") or std.mem.eql(u8, desc.name, "wasm.memory.grow")) {
                            self.needs_memory = true;
                            continue;
                        }
                        return error.UnsupportedOperation;
                    }
                    switch (o) {
                        .load, .store, .atomic_rmw, .cmpxchg, .mem_copy, .mem_set, .slot_addr => self.needs_memory = true,
                        .frame_addr => {
                            self.needs_memory = true;
                            self.needs_stack = true;
                        },
                        .call_indirect, .tail_call_indirect => {
                            self.needs_table = true;
                            _ = try self.internSig(f.callSig(m, inst_id));
                        },
                        .symbol_addr => {
                            const target_sym = f.a(inst_id);
                            if (m.symbols.items[target_sym].kind == .function) self.needs_table = true;
                        },
                        else => {},
                    }
                }
            }
        }

        const stack_first = self.needs_stack and self.options.stack_first and self.options.memory_import == null and self.options.stack_top == null;
        if (stack_first) {
            self.stack_top = std.mem.alignForward(u64, self.options.stack_size, 16);
            self.data_base = @max(self.data_base, self.stack_top);
        }
        try self.layoutData();

        var next_func_idx: u32 = 0;
        for (m.symbols.items, 0..) |s, k| {
            if (self.sym_role[k] != .imported) continue;
            const type_idx = try self.internSig(s.sig);
            var mod_name: []const u8 = "env";
            var field_name: []const u8 = s.name;
            if (coreMathName(s.name)) |mf| {
                if (!self.options.math_imports) return error.UnsupportedOperation;
                mod_name = math_mod.module_name;
                field_name = @tagName(mf);
            } else {
                for (self.options.import_modules) |im| {
                    if (std.mem.eql(u8, im.symbol, s.name)) {
                        mod_name = im.module;
                        field_name = im.field;
                        break;
                    }
                }
            }
            try self.imports.append(self.gpa, .{
                .module_name = mod_name,
                .field_name = field_name,
                .kind = .function,
                .type_idx = type_idx,
            });
            self.sym_func_idx[k] = next_func_idx;
            next_func_idx += 1;
        }
        self.num_func_imports = next_func_idx;

        if (self.options.memory_import) |mi| {
            try self.imports.append(self.gpa, .{
                .module_name = mi.module,
                .field_name = mi.name,
                .kind = .memory,
                .mem_min = mi.minimum,
                .mem_max = mi.maximum,
                .wide = self.is_wasm64,
            });
        }

        var next_global_idx: u32 = 0;
        if (self.options.window) |w| {
            if (w.import_table) {
                try self.imports.append(self.gpa, .{
                    .module_name = w.module_name,
                    .field_name = "table",
                    .kind = .table,
                    .wide = self.table64,
                });
            }
            const base_g = next_global_idx;
            for (window_mod.global_names) |gname| {
                try self.imports.append(self.gpa, .{
                    .module_name = w.module_name,
                    .field_name = gname,
                    .kind = .global,
                    .val_type = .i64,
                    .mutable = false,
                });
                next_global_idx += 1;
            }
            self.window_globals = .{
                .base = base_g,
                .span = base_g + 1,
                .present = base_g + 2,
                .touch = base_g + 3,
                .range = base_g + 4,
            };
        }

        for (m.symbols.items, 0..) |s, k| {
            if (self.sym_role[k] != .defined) continue;
            _ = try self.internSig(s.sig);
            self.sym_func_idx[k] = next_func_idx;
            try self.defined_syms.append(self.gpa, @intCast(k));
            next_func_idx += 1;
        }

        for (m.symbols.items, 0..) |s, k| {
            const synth_kind: SynthBuiltin = switch (self.sym_role[k]) {
                .synth_memmove => .memmove,
                .synth_memset => .memset,
                else => continue,
            };
            const type_idx = try self.internSig(s.sig);
            self.sym_func_idx[k] = next_func_idx;
            try self.synth_list.append(self.gpa, .{ .kind = synth_kind, .type_idx = type_idx, .func_idx = next_func_idx });
            next_func_idx += 1;
        }

        if (self.options.window != null) {
            self.window_one_type = try self.internType(&.{.i64}, &.{});
            self.window_two_type = try self.internType(&.{ .i64, .i64 }, &.{});
            self.window_aligned_type = try self.windowType(true);
            self.window_range_type = try self.windowType(false);
            self.window_aligned_func = next_func_idx;
            next_func_idx += 1;
            self.window_range_func = next_func_idx;
            next_func_idx += 1;
        }

        for (m.symbols.items, 0..) |s, k| {
            if (!self.live[k]) continue;
            if (s.kind == .function and s.def != none) {
                const f = &m.bodies.items[s.def];
                for (0..f.instCount()) |ii| {
                    const inst_id: Value = @intCast(ii);
                    if (f.op(inst_id) == .symbol_addr) {
                        const target_sym = f.a(inst_id);
                        if (m.symbols.items[target_sym].kind == .function) try self.addTableFunc(target_sym);
                    }
                }
            }
            if ((s.kind == .data or s.kind == .tls) and s.def != none) {
                for (m.data.items[s.def].relocs) |rel| {
                    if (m.symbols.items[rel.symbol].kind == .function) try self.addTableFunc(rel.symbol);
                }
            }
        }

        if (self.has_data and self.options.export_data_end) {
            self.data_end_global = next_global_idx;
            next_global_idx += 1;
        }
        if (self.needs_stack) {
            self.stack_global = next_global_idx;
            next_global_idx += 1;
            if (self.options.stack_top) |explicit_top| {
                self.stack_top = explicit_top;
            } else if (!stack_first) {
                self.stack_top = std.mem.alignForward(u64, self.data_end + self.options.stack_size, 16);
            }
        }
        if (self.options.export_data_symbols) {
            for (m.symbols.items, 0..) |s, k| {
                if (!self.live[k]) continue;
                if ((s.kind != .data and s.kind != .tls) or s.def == none or s.linkage != .@"export") continue;
                try self.data_exports.append(self.gpa, .{ .sym = @intCast(k), .global_idx = next_global_idx });
                next_global_idx += 1;
            }
        }
        const heap_base = std.mem.alignForward(u64, @max(self.data_end, self.stack_top), 16);
        for (m.symbols.items, 0..) |s, k| {
            if (!self.live[k]) continue;
            if (s.kind != .data or s.def != none) continue;
            if (std.mem.eql(u8, s.name, "__heap_base")) {
                self.sym_data_addr[k] = heap_base;
                self.needs_memory = true;
            } else if (std.mem.eql(u8, s.name, "__data_end")) {
                self.sym_data_addr[k] = self.data_end;
                self.needs_memory = true;
            } else if (std.mem.eql(u8, s.name, "__global_base")) {
                self.sym_data_addr[k] = self.data_base;
                self.needs_memory = true;
            }
        }
        const required_bytes = @max(if (self.needs_stack) @max(self.stack_top, self.data_end) else self.data_end, self.options.initial_memory orelse 0);
        self.memory_pages = @max(@as(u64, 1), std.math.divCeil(u64, required_bytes, 65536) catch return error.CapacityOverflow);
        if (self.options.memory_import == null) if (self.options.import_memory) |im| {
            if (self.needs_memory or self.options.initial_memory != null or self.options.max_memory != null) {
                self.needs_memory = true;
                const max_pages: ?u64 = if (self.options.max_memory) |mm|
                    @max(self.memory_pages, std.math.divCeil(u64, mm, 65536) catch return error.CapacityOverflow)
                else
                    null;
                try self.imports.append(self.gpa, .{
                    .module_name = im.module,
                    .field_name = im.name,
                    .kind = .memory,
                    .mem_min = self.memory_pages,
                    .mem_max = max_pages,
                    .wide = self.is_wasm64,
                });
            }
        };

        if (self.options.entry) |entry_name| {
            var found = false;
            for (self.defined_syms.items) |sym| {
                if (std.mem.eql(u8, m.symbols.items[sym].name, entry_name)) {
                    found = true;
                    break;
                }
            }
            if (!found) return error.FunctionNotFound;
        }
    }

    fn addTableFunc(self: *ModulePlan, sym: SymbolId) Allocator.Error!void {
        if (self.sym_table_slot[sym] != 0) return;
        const func_idx = self.sym_func_idx[sym];
        if (func_idx == none) return;
        self.needs_table = true;
        try self.table_funcs.append(self.gpa, func_idx);
        self.sym_table_slot[sym] = @intCast(self.table_funcs.items.len);
    }

    fn isZeroData(d: low.module.Data) bool {
        if (d.relocs.len != 0) return false;
        for (d.bytes) |b| if (b != 0) return false;
        return true;
    }

    fn layoutData(self: *ModulePlan) Error!void {
        const m = self.m;
        const n_syms = m.symbols.items.len;
        const eff_align = try self.gpa.alloc(u8, n_syms);
        defer self.gpa.free(eff_align);
        @memset(eff_align, 0);
        for (m.symbols.items, 0..) |s, k| {
            if (!self.live[k]) continue;
            if ((s.kind != .data and s.kind != .tls) or s.def == none) continue;
            eff_align[k] = m.data.items[s.def].align_log2;
        }

        if (self.options.optimize) {
            var ro_dedup: std.AutoHashMapUnmanaged(u64, SymbolId) = .empty;
            defer ro_dedup.deinit(self.gpa);
            for (m.symbols.items, 0..) |s, k| {
                if (!self.live[k]) continue;
                if (s.kind != .data or s.def == none or s.linkage == .@"export") continue;
                const d = m.data.items[s.def];
                if (d.writable or d.relocs.len != 0 or isZeroData(d)) continue;
                var h = std.hash.Wyhash.init(d.size);
                h.update(d.bytes);
                const gop = try ro_dedup.getOrPut(self.gpa, h.final());
                if (gop.found_existing) {
                    const canon = gop.value_ptr.*;
                    const cd = m.data.items[m.symbols.items[canon].def];
                    if (cd.size == d.size and std.mem.eql(u8, cd.bytes, d.bytes)) {
                        self.sym_data_canon[k] = canon;
                        if (d.align_log2 > eff_align[canon]) eff_align[canon] = d.align_log2;
                    }
                } else {
                    gop.value_ptr.* = @intCast(k);
                }
            }
        }

        var cursor: u64 = self.data_base;
        var count: u32 = 0;

        for (m.symbols.items, 0..) |s, k| {
            if (!self.live[k]) continue;
            if ((s.kind != .data and s.kind != .tls) or s.def == none) continue;
            const d = m.data.items[s.def];
            if (isZeroData(d)) continue;
            if (self.sym_data_canon[k] != k) {
                count += 1;
                continue;
            }
            const alignment: u64 = @as(u64, 1) << @intCast(eff_align[k]);
            const start = std.mem.alignForward(u64, cursor, alignment);
            cursor = std.math.add(u64, start, d.size) catch {
                if (self.options.memory_refusal) |refusal| {
                    return refusal.reject(.address_space, memory_mod.offset_max, start, d.size);
                }
                return error.CapacityOverflow;
            };
            try self.checkAddressSpace(cursor, start, d.size);
            self.sym_data_addr[k] = start;
            count += 1;
        }
        for (m.symbols.items, 0..) |s, k| {
            if (!self.live[k]) continue;
            if (s.kind != .data or s.def == none) continue;
            if (self.sym_data_canon[k] != k) {
                self.sym_data_addr[k] = self.sym_data_addr[self.sym_data_canon[k]];
            }
        }
        self.initialized_end = cursor;

        for (m.symbols.items, 0..) |s, k| {
            if (!self.live[k]) continue;
            if ((s.kind != .data and s.kind != .tls) or s.def == none) continue;
            const d = m.data.items[s.def];
            if (!isZeroData(d)) continue;
            const alignment: u64 = @as(u64, 1) << @intCast(d.align_log2);
            const start = std.mem.alignForward(u64, cursor, alignment);
            cursor = std.math.add(u64, start, d.size) catch {
                if (self.options.memory_refusal) |refusal| {
                    return refusal.reject(.address_space, memory_mod.offset_max, start, d.size);
                }
                return error.CapacityOverflow;
            };
            try self.checkAddressSpace(cursor, start, d.size);
            self.sym_data_addr[k] = start;
            count += 1;
        }

        if (count != 0) {
            self.has_data = true;
            self.needs_memory = true;
            const aligned_end = std.mem.alignForward(u64, cursor, 16);
            try self.checkAddressSpace(aligned_end, self.data_base, aligned_end - self.data_base);
            self.data_end = aligned_end;
            if (self.options.memory_import) |mi| {
                var local_refusal: memory_mod.Refusal = .{};
                const target_refusal = self.options.memory_refusal orelse &local_refusal;
                mi.checkExtent(@intCast(self.data_end), target_refusal) catch return error.InvalidMemory;
            }
        } else {
            self.data_end = self.data_base;
        }
        if (self.options.stats) |st| {
            st.data_objects = count;
            st.data_end = self.data_end;
        }
    }

    fn checkAddressSpace(self: *ModulePlan, end: u64, used: u64, request: u64) Error!void {
        if (!self.is_wasm64 and end > memory_mod.offset_max) {
            if (self.options.memory_refusal) |refusal| {
                return refusal.reject(.address_space, memory_mod.offset_max, used, request);
            }
            return error.CapacityOverflow;
        }
    }

    fn shouldExport(self: *const ModulePlan, sym: SymbolId) bool {
        const s = self.m.symbols.items[sym];
        if (self.options.entry) |wanted| return std.mem.eql(u8, s.name, wanted);
        return s.linkage == .@"export";
    }
};

const FuncEmitter = struct {
    gpa: Allocator,
    plan: *const ModulePlan,
    f: *const Function,
    splan: structurize.Plan,
    fact_known: []const ?low.Fact,
    local_of: []u32,
    stacked: []bool,
    single_use_ssa: []bool,
    slot_offsets: []u64,
    frame_size: u64,
    sp_local: u32 = none,
    tmp_i32: u32 = none,
    tmp_i64_a: u32 = none,
    tmp_i64_b: u32 = none,
    last_set_pos: usize = 0,
    last_set_end: usize = 0,
    last_set_local: u32 = none,
    last_set_single_use: bool = false,
    elided_local_sets: u32 = 0,
    use_epilogue: bool = false,
    ended_unconditionally: bool = false,
    trailing_ret_pos: usize = std.math.maxInt(usize),
    ctx_ptr: ?*structurize.Context = null,
    block_open_stack: std.ArrayList(usize) = .empty,
    local_runs: std.ArrayList(LocalRun) = .empty,
    code: Bytes,
    stats: *Stats,
    external: ?*ExternalEmit = null,

    fn init(
        gpa: Allocator,
        plan: *const ModulePlan,
        f: *const Function,
        fact_known: []const ?low.Fact,
        stats: *Stats,
    ) Error!FuncEmitter {
        var splan = try structurize.Plan.init(gpa, f);
        errdefer splan.deinit(gpa);

        const n_insts = f.instCount();
        const local_of = try gpa.alloc(u32, n_insts);
        errdefer gpa.free(local_of);
        @memset(local_of, none);

        const stacked = try gpa.alloc(bool, n_insts);
        errdefer gpa.free(stacked);
        @memset(stacked, false);

        const single_use_ssa = try gpa.alloc(bool, n_insts);
        errdefer gpa.free(single_use_ssa);
        @memset(single_use_ssa, false);

        const slot_offsets = try gpa.alloc(u64, f.slots.len);
        errdefer gpa.free(slot_offsets);
        @memset(slot_offsets, 0);
        const slot_used = try gpa.alloc(bool, f.slots.len);
        defer gpa.free(slot_used);
        @memset(slot_used, false);
        for (0..n_insts) |ki| {
            const iv: Value = @intCast(ki);
            if (f.op(iv) == .slot_addr) slot_used[f.a(iv)] = true;
        }
        var frame: u64 = 0;
        const frame_align_log2 = legalTarget(plan.options.arch, plan.options.simd).stack_align_log2;
        for (f.slots, slot_offsets, slot_used) |s, *off, used| {
            if (s.align_log2 > frame_align_log2) return error.UnsupportedOperation;
            if (!used) continue;
            const alignment: u64 = @as(u64, 1) << @intCast(s.align_log2);
            const start = std.mem.alignForward(u64, frame, alignment);
            off.* = start;
            frame = start + s.size;
        }
        if (frame != 0) frame = std.mem.alignForward(u64, frame, @as(u64, 1) << @intCast(frame_align_log2));

        var fe: FuncEmitter = .{
            .gpa = gpa,
            .plan = plan,
            .f = f,
            .splan = splan,
            .fact_known = fact_known,
            .local_of = local_of,
            .stacked = stacked,
            .single_use_ssa = single_use_ssa,
            .slot_offsets = slot_offsets,
            .frame_size = frame,
            .code = .{ .gpa = gpa },
            .stats = stats,
        };
        errdefer fe.deinit();

        try fe.assignLocals();
        return fe;
    }

    fn deinit(self: *FuncEmitter) void {
        self.splan.deinit(self.gpa);
        self.gpa.free(self.local_of);
        self.gpa.free(self.stacked);
        self.gpa.free(self.single_use_ssa);
        self.gpa.free(self.slot_offsets);
        self.block_open_stack.deinit(self.gpa);
        self.local_runs.deinit(self.gpa);
        self.code.deinit();
    }

    fn addLocal(self: *FuncEmitter, next_idx: *u32, ty: ValueType) Allocator.Error!u32 {
        const idx = next_idx.*;
        next_idx.* += 1;
        if (self.local_runs.items.len != 0 and self.local_runs.items[self.local_runs.items.len - 1].ty == ty) {
            self.local_runs.items[self.local_runs.items.len - 1].count += 1;
        } else {
            try self.local_runs.append(self.gpa, .{ .count = 1, .ty = ty });
        }
        return idx;
    }

    fn canEliminateIfUnused(self: *const FuncEmitter, i: Value) bool {
        const f = self.f;
        return switch (f.op(i)) {
            .iconst,
            .fconst,
            .add,
            .sub,
            .mul,
            .@"and",
            .@"or",
            .xor,
            .shl,
            .lshr,
            .ashr,
            .rotl,
            .rotr,
            .umulh,
            .smulh,
            .clz,
            .ctz,
            .popcnt,
            .bswap,
            .uaddo,
            .saddo,
            .usubo,
            .ssubo,
            .icmp,
            .fcmp,
            .select,
            .zext,
            .sext,
            .trunc,
            .fpromote,
            .fdemote,
            .sitofp,
            .uitofp,
            .fptosi_sat,
            .fptoui_sat,
            .bitcast,
            .ptr_to_int,
            .int_to_ptr,
            .fadd,
            .fsub,
            .fmul,
            .fdiv,
            .fmin,
            .fmax,
            .fcopysign,
            .fneg,
            .fabs,
            .fsqrt,
            .ffloor,
            .fceil,
            .ftrunc,
            .fnearest,
            .slot_addr,
            .frame_addr,
            .symbol_addr,
            .tls_addr,
            .splat,
            .extract,
            .insert,
            .shuffle,
            => true,
            .ptr_add => self.plan.is_wasm64 or !self.plan.options.wasm32_address_guard,
            else => false,
        };
    }

    fn canFoldIntoPush(self: *const FuncEmitter, i: Value) bool {
        const f = self.f;
        return switch (f.op(i)) {
            .iconst,
            .fconst,
            .add,
            .sub,
            .mul,
            .@"and",
            .@"or",
            .xor,
            .shl,
            .lshr,
            .ashr,
            .rotl,
            .rotr,
            .clz,
            .ctz,
            .popcnt,
            .icmp,
            .fcmp,
            .select,
            .zext,
            .sext,
            .trunc,
            .fpromote,
            .fdemote,
            .sitofp,
            .uitofp,
            .fptosi_sat,
            .fptoui_sat,
            .bitcast,
            .ptr_to_int,
            .int_to_ptr,
            .fadd,
            .fsub,
            .fmul,
            .fdiv,
            .fmin,
            .fmax,
            .fcopysign,
            .fneg,
            .fabs,
            .fsqrt,
            .ffloor,
            .fceil,
            .ftrunc,
            .fnearest,
            .slot_addr,
            .splat,
            .extract,
            .insert,
            .shuffle,
            => true,
            .frame_addr => self.frame_size != 0,
            .symbol_addr, .tls_addr => blk: {
                const sym = f.a(i);
                const s = self.plan.m.symbols.items[sym];
                break :blk !(self.external != null and (s.kind == .absolute or s.def == none));
            },
            .ptr_add => self.plan.is_wasm64 or !self.plan.options.wasm32_address_guard,
            else => false,
        };
    }

    fn isEffectOrTrap(self: *const FuncEmitter, i: Value) bool {
        const f = self.f;
        const o = f.op(i);
        return switch (o) {
            .store,
            .atomic_rmw,
            .cmpxchg,
            .fence,
            .call,
            .call_indirect,
            .tail_call,
            .tail_call_indirect,
            .udiv,
            .sdiv,
            .urem,
            .srem,
            .fptosi,
            .fptoui,
            .trap,
            .@"unreachable",
            => true,
            .ptr_add => !self.plan.is_wasm64 and self.plan.options.wasm32_address_guard,
            .load => f.memFlags(i).@"volatile" or f.memFlags(i).ordering != .plain,
            else => self.plan.m.intrinsicInfo(o) != null,
        };
    }

    fn isSmallIconst(self: *const FuncEmitter, i: Value) bool {
        const f = self.f;
        if (f.op(i) != .iconst) return false;
        const bits = f.iconstValue(i);
        const wt = wasmValueType(f.ty(i), self.plan.options.arch) orelse return false;
        return switch (wt) {
            .i32 => blk: {
                const s: i32 = @bitCast(@as(u32, @truncate(bits)));
                break :blk s >= -64 and s <= 63;
            },
            .i64 => blk: {
                const s: i64 = @bitCast(bits);
                break :blk s >= -64 and s <= 63;
            },
            else => false,
        };
    }

    fn isMediumIconst(self: *const FuncEmitter, i: Value) bool {
        const f = self.f;
        if (f.op(i) != .iconst) return false;
        const bits = f.iconstValue(i);
        const wt = wasmValueType(f.ty(i), self.plan.options.arch) orelse return false;
        return switch (wt) {
            .i32 => blk: {
                const s: i32 = @bitCast(@as(u32, @truncate(bits)));
                break :blk s >= -8192 and s <= 8191;
            },
            .i64 => blk: {
                const s: i64 = @bitCast(bits);
                break :blk s >= -8192 and s <= 8191;
            },
            else => false,
        };
    }

    fn isPureCrossBlockConst(self: *const FuncEmitter, i: Value) bool {
        const f = self.f;
        return switch (f.op(i)) {
            .iconst, .fconst, .slot_addr => true,
            .frame_addr => self.frame_size != 0,
            .symbol_addr, .tls_addr => self.canFoldIntoPush(i),
            else => false,
        };
    }

    fn isSmallOffsetPtrAdd(f: *const Function, i: Value) bool {
        if (f.op(i) != .ptr_add) return false;
        const rhs = f.b(i);
        return f.op(rhs) == .iconst and f.iconstValue(rhs) <= 0x0100_0000;
    }

    fn constSplatShiftCount(f: *const Function, v: Value) ?u32 {
        if (f.op(v) != .splat) return null;
        const mask: u64 = f.ty(v).element().bits() - 1;
        const scalar = f.a(v);
        if (f.op(scalar) == .iconst) return @intCast(f.iconstValue(scalar) & mask);
        if (f.op(scalar) == .trunc and f.op(f.a(scalar)) == .iconst) {
            return @intCast(f.iconstValue(f.a(scalar)) & mask);
        }
        return null;
    }

    fn isConstVectorShiftRhs(f: *const Function, i: Value) bool {
        const o = f.op(i);
        return (o == .shl or o == .lshr or o == .ashr) and f.ty(i).isVector() and constSplatShiftCount(f, f.b(i)) != null;
    }

    fn assignLocals(self: *FuncEmitter) Error!void {
        const f = self.f;
        const sig = self.plan.m.sig(f.sig);
        const entry = f.blocks[0];
        for (0..entry.params) |k| {
            self.local_of[entry.first + @as(u32, @intCast(k))] = @intCast(k);
        }
        var next_idx: u32 = @intCast(sig.params.len);

        const n_blocks = f.blockCount();
        const n_insts = f.instCount();
        const target = legalTarget(self.plan.options.arch, self.plan.options.simd);

        var emit_order: std.ArrayList(BlockId) = .empty;
        defer emit_order.deinit(self.gpa);
        try emit_order.ensureTotalCapacity(self.gpa, self.splan.dom.order.len);
        {
            const OrderCollector = struct {
                plan: *const structurize.Plan,
                f: *const Function,
                gpa: Allocator,
                order: *std.ArrayList(BlockId),

                pub fn openLoop(_: *@This(), _: BlockId) Allocator.Error!void {}
                pub fn closeLoop(_: *@This(), _: BlockId) Allocator.Error!void {}
                pub fn openBlock(_: *@This(), _: BlockId) Allocator.Error!void {}
                pub fn closeBlock(_: *@This(), _: BlockId) Allocator.Error!void {}
                pub fn emitBlock(c: *@This(), blk: BlockId, ctx: *structurize.Context) Allocator.Error!void {
                    try c.order.append(c.gpa, blk);
                    const term = c.f.terminator(blk);
                    var it = c.f.successors(term);
                    while (it.next()) |e| {
                        switch (c.plan.classifyBranch(ctx, blk, e.block)) {
                            .jump => {},
                            .inline_tree => |t| try structurize.doTree(c.plan, c.gpa, ctx, t, c),
                        }
                    }
                }
            };
            var ctx: structurize.Context = .{};
            defer ctx.deinit(self.gpa);
            var collector: OrderCollector = .{
                .plan = &self.splan,
                .f = f,
                .gpa = self.gpa,
                .order = &emit_order,
            };
            try structurize.doTree(&self.splan, self.gpa, &ctx, 0, &collector);
        }

        const block_start = try self.gpa.alloc(u32, n_blocks);
        defer self.gpa.free(block_start);
        const block_end = try self.gpa.alloc(u32, n_blocks);
        defer self.gpa.free(block_end);
        @memset(block_start, none);
        @memset(block_end, none);

        const def_blk = try self.gpa.alloc(BlockId, n_insts);
        defer self.gpa.free(def_blk);
        const def_pos = try self.gpa.alloc(u32, n_insts);
        defer self.gpa.free(def_pos);
        const val_type = try self.gpa.alloc(?ValueType, n_insts);
        defer self.gpa.free(val_type);
        const is_block_param = try self.gpa.alloc(bool, n_insts);
        defer self.gpa.free(is_block_param);
        const is_makes_mask = try self.gpa.alloc(bool, n_insts);
        defer self.gpa.free(is_makes_mask);
        @memset(def_blk, none);
        @memset(def_pos, none);
        @memset(val_type, null);
        @memset(is_block_param, false);
        @memset(is_makes_mask, false);

        var pos: u32 = 0;
        for (emit_order.items) |blk| {
            const b = f.blocks[blk];
            block_start[blk] = pos;
            for (b.first..b.first + b.params) |k| {
                const i: Value = @intCast(k);
                def_blk[i] = blk;
                def_pos[i] = pos;
                is_block_param[i] = true;
                if (blk != 0) {
                    val_type[i] = wasmValueType(f.ty(i), self.plan.options.arch);
                }
            }
            pos += 1;
            var k: u32 = b.first + b.params;
            while (k < b.end()) : (k += 1) {
                def_blk[k] = blk;
                if (f.op(k) == .proj) {
                    def_pos[k] = def_pos[f.a(k)];
                    val_type[k] = wasmValueType(f.ty(k), self.plan.options.arch);
                    continue;
                }
                if (low.legal.makesMask(target, f, k)) {
                    def_pos[k] = pos;
                    is_makes_mask[k] = true;
                    if (k + 1 < b.end()) {
                        def_blk[k + 1] = blk;
                        def_pos[k + 1] = pos;
                        is_makes_mask[k + 1] = true;
                        val_type[k + 1] = wasmValueType(f.ty(k + 1), self.plan.options.arch);
                        k += 1;
                    }
                    pos += 1;
                    continue;
                }
                def_pos[k] = pos;
                val_type[k] = wasmValueType(f.ty(k), self.plan.options.arch);
                pos += 1;
            }
            block_end[blk] = pos - 1;
        }

        const use_count = try self.gpa.alloc(u32, n_insts);
        defer self.gpa.free(use_count);
        @memset(use_count, 0);
        const dead = try self.gpa.alloc(bool, n_insts);
        defer self.gpa.free(dead);
        @memset(dead, false);

        for (emit_order.items) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |ki| {
                const i: Value = @intCast(ki);
                if (f.op(i) == .proj) continue;
                if (isConstVectorShiftRhs(f, i)) {
                    use_count[f.a(i)] += 1;
                } else {
                    var it = f.uses(i);
                    while (it.next()) |u| use_count[u] += 1;
                }
            }
        }

        var dead_wl: std.ArrayList(Value) = .empty;
        defer dead_wl.deinit(self.gpa);
        for (emit_order.items) |blk| {
            const b = f.blocks[blk];
            const term = b.terminator();
            for (b.first + b.params..term) |ki| {
                const k: Value = @intCast(ki);
                if (use_count[k] == 0 and !is_makes_mask[k] and self.canEliminateIfUnused(k)) {
                    dead[k] = true;
                    try dead_wl.append(self.gpa, k);
                }
            }
        }
        while (dead_wl.pop()) |d| {
            if (isConstVectorShiftRhs(f, d)) {
                const u = f.a(d);
                if (use_count[u] > 0) use_count[u] -= 1;
                if (use_count[u] == 0 and !dead[u] and def_blk[u] != none and !is_block_param[u] and !is_makes_mask[u]) {
                    if (u < f.blocks[def_blk[u]].terminator() and self.canEliminateIfUnused(u)) {
                        dead[u] = true;
                        try dead_wl.append(self.gpa, u);
                    }
                }
            } else {
                var it = f.uses(d);
                while (it.next()) |u| {
                    if (use_count[u] > 0) use_count[u] -= 1;
                    if (use_count[u] == 0 and !dead[u] and def_blk[u] != none and !is_block_param[u] and !is_makes_mask[u]) {
                        if (u < f.blocks[def_blk[u]].terminator() and self.canEliminateIfUnused(u)) {
                            dead[u] = true;
                            try dead_wl.append(self.gpa, u);
                        }
                    }
                }
            }
        }

        const needs_local = try self.gpa.alloc(bool, n_insts);
        defer self.gpa.free(needs_local);
        @memset(needs_local, false);
        const single_user = try self.gpa.alloc(Value, n_insts);
        defer self.gpa.free(single_user);
        @memset(single_user, none);
        const cond_edge_use = try self.gpa.alloc(bool, n_insts);
        defer self.gpa.free(cond_edge_use);
        @memset(cond_edge_use, false);
        const non_mem_use = try self.gpa.alloc(bool, n_insts);
        defer self.gpa.free(non_mem_use);
        @memset(non_mem_use, false);

        const can_fold_mem = self.canFoldMemory();
        var need_tmp_i32 = false;
        var need_tmp_i64_a = false;
        var need_tmp_i64_b = false;

        for (emit_order.items) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |ki| {
                const i: Value = @intCast(ki);
                if (dead[i] or f.op(i) == .proj) continue;
                const o = f.op(i);
                switch (o) {
                    .umulh => {
                        needs_local[f.a(i)] = true;
                        needs_local[f.b(i)] = true;
                    },
                    .smulh => {
                        needs_local[f.a(i)] = true;
                        needs_local[f.b(i)] = true;
                        need_tmp_i64_a = true;
                    },
                    .bswap => {
                        needs_local[f.a(i)] = true;
                        if (f.ty(i) == .i64) need_tmp_i64_a = true;
                    },
                    .uaddo, .usubo => {
                        needs_local[f.a(i)] = true;
                        needs_local[f.b(i)] = true;
                    },
                    .saddo, .ssubo => {
                        needs_local[f.a(i)] = true;
                        needs_local[f.b(i)] = true;
                        if (f.ty(f.a(i)) == .i64) need_tmp_i64_a = true else need_tmp_i32 = true;
                    },
                    .fcmp => switch (f.floatCond(i)) {
                        .ord, .uno, .one, .ueq => {
                            needs_local[f.a(i)] = true;
                            needs_local[f.b(i)] = true;
                        },
                        else => {},
                    },
                    .atomic_rmw => {
                        needs_local[f.a(i)] = true;
                        needs_local[f.b(i)] = true;
                    },
                    .cmpxchg => {
                        for (f.operandList(i)) |op_v| needs_local[op_v] = true;
                    },
                    .load => {
                        if (!can_fold_mem) needs_local[f.a(i)] = true;
                    },
                    .store => {
                        if (!can_fold_mem) needs_local[f.b(i)] = true;
                    },
                    .ptr_add => {
                        if (!self.plan.is_wasm64 and self.plan.options.wasm32_address_guard) {
                            needs_local[f.a(i)] = true;
                            needs_local[f.b(i)] = true;
                            need_tmp_i64_a = true;
                            need_tmp_i64_b = true;
                        }
                    },
                    .@"switch" => {
                        needs_local[f.a(i)] = true;
                        if (f.ty(f.a(i)) == .i64) need_tmp_i64_a = true;
                    },
                    else => {},
                }

                if (isConstVectorShiftRhs(f, i)) {
                    const u = f.a(i);
                    if (use_count[u] == 1) single_user[u] = i;
                } else {
                    var it = f.uses(i);
                    while (it.next()) |u| {
                        if (use_count[u] == 1) single_user[u] = i;
                    }
                }

                if (o == .cond_br or o == .@"switch") {
                    var sit = f.successors(i);
                    while (sit.next()) |e| {
                        for (e.args) |arg| cond_edge_use[arg] = true;
                    }
                } else if ((o == .tail_call or o == .tail_call_indirect) and self.frame_size != 0) {
                    var uit = f.uses(i);
                    while (uit.next()) |u| cond_edge_use[u] = true;
                }

                if (can_fold_mem and o == .load) {} else if (can_fold_mem and o == .store) {
                    non_mem_use[f.a(i)] = true;
                } else if (isConstVectorShiftRhs(f, i)) {
                    non_mem_use[f.a(i)] = true;
                } else {
                    var uit = f.uses(i);
                    while (uit.next()) |u| non_mem_use[u] = true;
                }
            }
        }

        const folded = try self.gpa.alloc(bool, n_insts);
        defer self.gpa.free(folded);
        @memset(folded, false);
        const root_inst = try self.gpa.alloc(Value, n_insts);
        defer self.gpa.free(root_inst);
        @memset(root_inst, none);
        const has_cond_root = try self.gpa.alloc(bool, n_insts);
        defer self.gpa.free(has_cond_root);
        @memset(has_cond_root, false);

        for (emit_order.items) |blk| {
            const b = f.blocks[blk];
            const term = b.terminator();
            for (b.first + b.params..term) |ki| {
                const k: Value = @intCast(ki);
                if (dead[k] or is_makes_mask[k] or needs_local[k]) continue;
                if (self.isSmallIconst(k)) {
                    folded[k] = true;
                } else if (use_count[k] == 1 and self.isPureCrossBlockConst(k)) {
                    folded[k] = true;
                } else if (use_count[k] == 2 and self.isMediumIconst(k)) {
                    folded[k] = true;
                } else if (f.op(k) == .slot_addr) {
                    if (self.slot_offsets[f.a(k)] == 0 or (can_fold_mem and !non_mem_use[k])) {
                        folded[k] = true;
                    }
                }
            }
        }

        var effect_prefix: std.ArrayList(u32) = .empty;
        defer effect_prefix.deinit(self.gpa);
        for (emit_order.items) |blk| {
            const b = f.blocks[blk];
            const start = b.first + b.params;
            const term = b.terminator();
            const body_len = term - start + 1;
            effect_prefix.clearRetainingCapacity();
            try effect_prefix.ensureTotalCapacity(self.gpa, body_len + 1);
            var eff_count: u32 = 0;
            effect_prefix.appendAssumeCapacity(0);
            for (start..term + 1) |ki| {
                const k: Value = @intCast(ki);
                if (!dead[k] and self.isEffectOrTrap(k)) eff_count += 1;
                effect_prefix.appendAssumeCapacity(eff_count);
            }
            root_inst[term] = term;
            var idx: u32 = term;
            while (idx > start) {
                idx -= 1;
                const k = idx;
                root_inst[k] = k;
                if (dead[k] or folded[k] or is_makes_mask[k] or needs_local[k]) continue;
                if (use_count[k] != 1) continue;
                const u = single_user[k];
                if (u == none or def_blk[u] != blk) continue;
                const r = root_inst[u];
                if (r == none) continue;
                const cond_root = cond_edge_use[k] or has_cond_root[u];
                if (self.canFoldIntoPush(k)) {
                    folded[k] = true;
                    root_inst[k] = r;
                    has_cond_root[k] = cond_root;
                } else if (f.op(k) == .load and can_fold_mem and !f.memFlags(k).@"volatile" and f.memFlags(k).ordering == .plain) {
                    if (!cond_root and effect_prefix.items[r - start] == effect_prefix.items[k + 1 - start]) {
                        folded[k] = true;
                        root_inst[k] = r;
                    }
                }
            }
        }

        const multi_mem_ptr = try self.gpa.alloc(bool, n_insts);
        defer self.gpa.free(multi_mem_ptr);
        @memset(multi_mem_ptr, false);

        if (can_fold_mem) {
            for (emit_order.items) |blk| {
                const b = f.blocks[blk];
                const term = b.terminator();
                for (b.first + b.params..term) |ki| {
                    const k: Value = @intCast(ki);
                    if (dead[k] or folded[k] or is_makes_mask[k] or needs_local[k] or non_mem_use[k]) continue;
                    if (!isSmallOffsetPtrAdd(f, k)) continue;
                    const base = f.a(k);
                    if (folded[base] and f.op(base) != .slot_addr) continue;
                    folded[k] = true;
                    root_inst[k] = none;
                    multi_mem_ptr[k] = true;
                }
            }

            const slot_non_mem = try self.gpa.alloc(bool, n_insts);
            defer self.gpa.free(slot_non_mem);
            @memset(slot_non_mem, false);
            for (emit_order.items) |blk| {
                const b = f.blocks[blk];
                for (b.first + b.params..b.end()) |ki| {
                    const i: Value = @intCast(ki);
                    if (dead[i] or f.op(i) == .proj) continue;
                    const o = f.op(i);
                    if (o == .load) continue;
                    if (o == .store) {
                        slot_non_mem[f.a(i)] = true;
                        continue;
                    }
                    if (folded[i] and !non_mem_use[i] and isSmallOffsetPtrAdd(f, i)) {
                        slot_non_mem[f.b(i)] = true;
                        continue;
                    }
                    if (isConstVectorShiftRhs(f, i)) {
                        slot_non_mem[f.a(i)] = true;
                        continue;
                    }
                    var uit = f.uses(i);
                    while (uit.next()) |u| slot_non_mem[u] = true;
                }
            }
            for (emit_order.items) |blk| {
                const b = f.blocks[blk];
                const term = b.terminator();
                for (b.first + b.params..term) |ki| {
                    const k: Value = @intCast(ki);
                    if (!dead[k] and !folded[k] and !needs_local[k] and f.op(k) == .slot_addr and !slot_non_mem[k]) {
                        folded[k] = true;
                        root_inst[k] = none;
                    }
                }
            }
        }

        for (0..n_insts) |vi| {
            if (dead[vi] or folded[vi]) {
                val_type[vi] = null;
                self.stacked[vi] = true;
            }
        }

        const pred_starts = try self.gpa.alloc(u32, n_blocks + 1);
        defer self.gpa.free(pred_starts);
        @memset(pred_starts, 0);
        for (emit_order.items) |blk| {
            var it = f.successors(f.terminator(blk));
            while (it.next()) |e| pred_starts[e.block + 1] += 1;
        }
        for (1..n_blocks + 1) |k| pred_starts[k] += pred_starts[k - 1];
        const preds = try self.gpa.alloc(BlockId, pred_starts[n_blocks]);
        defer self.gpa.free(preds);
        const pred_fill = try self.gpa.dupe(u32, pred_starts[0..n_blocks]);
        defer self.gpa.free(pred_fill);
        for (emit_order.items) |blk| {
            var it = f.successors(f.terminator(blk));
            while (it.next()) |e| {
                preds[pred_fill[e.block]] = blk;
                pred_fill[e.block] += 1;
            }
        }

        const use_starts = try self.gpa.alloc(u32, n_insts + 1);
        defer self.gpa.free(use_starts);
        @memset(use_starts, 0);
        for (emit_order.items) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |k| {
                const i: Value = @intCast(k);
                if (dead[i]) continue;
                if (folded[i] and root_inst[i] == none) continue;
                if (isConstVectorShiftRhs(f, i)) {
                    var u = f.a(i);
                    while (multi_mem_ptr[u]) u = f.a(u);
                    if (val_type[u] != null) use_starts[u + 1] += 1;
                } else {
                    var it = f.uses(i);
                    while (it.next()) |raw_u| {
                        var u = raw_u;
                        while (multi_mem_ptr[u]) u = f.a(u);
                        if (val_type[u] != null) use_starts[u + 1] += 1;
                    }
                }
            }
        }
        for (1..n_insts + 1) |k| use_starts[k] += use_starts[k - 1];
        for (0..n_insts) |vi| {
            if (!dead[vi] and !folded[vi] and !needs_local[vi] and !is_block_param[vi] and !cond_edge_use[vi] and use_count[vi] == 1 and (use_starts[vi + 1] - use_starts[vi]) == 1 and f.op(@intCast(vi)) != .proj) {
                self.single_use_ssa[vi] = true;
            }
        }
        const use_blk = try self.gpa.alloc(BlockId, use_starts[n_insts]);
        defer self.gpa.free(use_blk);
        const use_pos = try self.gpa.alloc(u32, use_starts[n_insts]);
        defer self.gpa.free(use_pos);
        const use_fill = try self.gpa.dupe(u32, use_starts[0..n_insts]);
        defer self.gpa.free(use_fill);
        for (emit_order.items) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |k| {
                const i: Value = @intCast(k);
                if (dead[i]) continue;
                const up = if (folded[i]) (if (root_inst[i] != none) def_pos[root_inst[i]] else continue) else def_pos[i];
                if (isConstVectorShiftRhs(f, i)) {
                    var u = f.a(i);
                    while (multi_mem_ptr[u]) u = f.a(u);
                    if (val_type[u] != null) {
                        const slot = use_fill[u];
                        use_blk[slot] = blk;
                        use_pos[slot] = up;
                        use_fill[u] = slot + 1;
                    }
                } else {
                    var it = f.uses(i);
                    while (it.next()) |raw_u| {
                        var u = raw_u;
                        while (multi_mem_ptr[u]) u = f.a(u);
                        if (val_type[u] != null) {
                            const slot = use_fill[u];
                            use_blk[slot] = blk;
                            use_pos[slot] = up;
                            use_fill[u] = slot + 1;
                        }
                    }
                }
            }
        }

        const iv_start = try self.gpa.alloc(u32, n_insts);
        defer self.gpa.free(iv_start);
        const iv_end = try self.gpa.alloc(u32, n_insts);
        defer self.gpa.free(iv_end);
        const visited = try self.gpa.alloc(u32, n_blocks);
        defer self.gpa.free(visited);
        @memset(visited, none);
        var worklist: std.ArrayList(BlockId) = .empty;
        defer worklist.deinit(self.gpa);

        for (0..n_insts) |vi| {
            const v: Value = @intCast(vi);
            if (val_type[v] == null) continue;
            const d_blk = def_blk[v];
            var s = def_pos[v];
            var e = def_pos[v];
            worklist.clearRetainingCapacity();
            for (use_starts[v]..use_starts[v + 1]) |ui| {
                const ub = use_blk[ui];
                const up = use_pos[ui];
                if (up < s) s = up;
                if (up > e) e = up;
                if (ub != d_blk and visited[ub] != v) {
                    visited[ub] = v;
                    const bs = block_start[ub];
                    if (bs < s) s = bs;
                    if (bs > e) e = bs;
                    try worklist.append(self.gpa, ub);
                }
            }
            while (worklist.pop()) |cur| {
                for (preds[pred_starts[cur]..pred_starts[cur + 1]]) |p| {
                    const pe = block_end[p];
                    if (pe < s) s = pe;
                    if (pe > e) e = pe;
                    if (p != d_blk and visited[p] != v) {
                        visited[p] = v;
                        const ps = block_start[p];
                        if (ps < s) s = ps;
                        if (ps > e) e = ps;
                        try worklist.append(self.gpa, p);
                    }
                }
            }
            iv_start[v] = s;
            iv_end[v] = e;
        }

        const Interval = struct {
            val: Value,
            start: u32,
            end: u32,

            fn lessThan(_: void, a: @This(), b: @This()) bool {
                if (a.start != b.start) return a.start < b.start;
                if (a.end != b.end) return a.end < b.end;
                return a.val < b.val;
            }
        };
        const Active = struct {
            end: u32,
            local: u32,

            fn compare(_: void, a: @This(), b: @This()) std.math.Order {
                const ord = std.math.order(a.end, b.end);
                if (ord != .eq) return ord;
                return std.math.order(a.local, b.local);
            }
        };

        var intervals: std.ArrayList(Interval) = .empty;
        defer intervals.deinit(self.gpa);
        var free_locals: std.ArrayList(u32) = .empty;
        defer free_locals.deinit(self.gpa);
        var active: std.PriorityQueue(Active, void, Active.compare) = .empty;
        defer active.deinit(self.gpa);

        for ([_]ValueType{ .i32, .i64, .f32, .f64, .v128 }) |wt| {
            intervals.clearRetainingCapacity();
            free_locals.clearRetainingCapacity();
            active.items.len = 0;

            for (0..n_insts) |vi| {
                const v: Value = @intCast(vi);
                if (val_type[v] != wt) continue;
                try intervals.append(self.gpa, .{ .val = v, .start = iv_start[v], .end = iv_end[v] });
            }
            std.mem.sort(Interval, intervals.items, {}, Interval.lessThan);

            for (intervals.items) |iv| {
                while (active.peek()) |top| {
                    if (top.end >= iv.start) break;
                    _ = active.pop();
                    try free_locals.append(self.gpa, top.local);
                }
                const local = free_locals.pop() orelse try self.addLocal(&next_idx, wt);
                self.local_of[iv.val] = local;
                try active.push(self.gpa, .{ .end = iv.end, .local = local });
            }
        }

        if (self.frame_size != 0) self.sp_local = try self.addLocal(&next_idx, self.plan.ptr_type);
        if (need_tmp_i32) self.tmp_i32 = try self.addLocal(&next_idx, .i32);
        if (need_tmp_i64_a) self.tmp_i64_a = try self.addLocal(&next_idx, .i64);
        if (need_tmp_i64_b) self.tmp_i64_b = try self.addLocal(&next_idx, .i64);
    }

    fn emit(self: *FuncEmitter) Error!void {
        const sig = self.plan.m.sig(self.f.sig);
        for (sig.params, 0..) |p, k| {
            if (p.ty == .i1) {
                try self.localGet(@intCast(k));
                try self.i32Const(1);
                try self.code.writeByte(0x71);
                try self.localSet(@intCast(k));
            }
        }
        if (self.frame_size != 0) {
            try self.globalGet(self.plan.stack_global);
            try self.ptrConst(self.frame_size);
            try self.code.writeByte(if (self.plan.is_wasm64) 0x7d else 0x6b);
            try self.localTee(self.sp_local);
            try self.globalSet(self.plan.stack_global);
        }

        var ret_count: u32 = 0;
        for (self.splan.dom.order) |blk| {
            if (self.f.op(self.f.terminator(blk)) == .ret) ret_count += 1;
        }
        const can_epilogue_type = sig.results.len == 0 or (sig.results.len == 1 and (self.external == null or wasmValueType(sig.results[0].ty, self.plan.options.arch).? != .v128));
        self.use_epilogue = self.frame_size != 0 and ret_count >= 2 and can_epilogue_type;

        var ctx: structurize.Context = .{};
        defer ctx.deinit(self.gpa);
        self.ctx_ptr = &ctx;
        defer self.ctx_ptr = null;
        if (self.use_epilogue) {
            try self.code.writeByte(0x02);
            if (sig.results.len == 0) {
                try self.code.writeByte(binary.empty_block_type);
            } else {
                try binary.writeValueType(&self.code, wasmValueType(sig.results[0].ty, self.plan.options.arch).?);
            }
            try ctx.push(self.gpa, .{ .kind = .epilogue });
        }
        try structurize.doTree(&self.splan, self.gpa, &ctx, 0, self);

        if (self.use_epilogue) {
            ctx.pop();
            const ends_with_epilogue_br = self.trailing_ret_pos != std.math.maxInt(usize) and self.trailing_ret_pos + 2 == self.code.list.items.len;
            if (ends_with_epilogue_br) {
                self.code.list.items.len -= 2;
            } else if (!self.ended_unconditionally and sig.results.len != 0) {
                try self.code.writeByte(0x00);
            }
            try self.code.writeByte(0x0b);
            self.resetLastSet();
            try self.emitFrameRestore();
        } else {
            const ends_with_ret = self.trailing_ret_pos != std.math.maxInt(usize) and self.trailing_ret_pos + 1 == self.code.list.items.len;
            if (ends_with_ret) {
                self.code.list.items.len -= 1;
            } else if (!self.ended_unconditionally) {
                if (sig.results.len != 0) try self.code.writeByte(0x00);
            }
        }

        if (self.elided_local_sets != 0 and self.external == null and self.local_runs.items.len != 0) {
            try self.compactUnusedLocals(@intCast(sig.params.len));
        }

        var func_locals: u32 = 0;
        for (self.local_runs.items) |run| func_locals += run.count;
        self.stats.locals_allocated += func_locals;
        if (func_locals > self.stats.max_function_locals) self.stats.max_function_locals = func_locals;
    }

    fn resetLastSet(self: *FuncEmitter) void {
        self.last_set_local = none;
        self.last_set_single_use = false;
    }

    pub fn openLoop(self: *FuncEmitter, _: BlockId) Error!void {
        self.resetLastSet();
        self.ended_unconditionally = false;
        try self.code.writeAll(&.{ 0x03, binary.empty_block_type });
        self.stats.structurize.loops_opened += 1;
    }

    pub fn closeLoop(self: *FuncEmitter, _: BlockId) Error!void {
        self.resetLastSet();
        self.ended_unconditionally = false;
        try self.code.writeByte(0x0b);
    }

    pub fn openBlock(self: *FuncEmitter, _: BlockId) Error!void {
        self.resetLastSet();
        self.ended_unconditionally = false;
        try self.block_open_stack.append(self.gpa, self.code.list.items.len);
        try self.code.writeAll(&.{ 0x02, binary.empty_block_type });
        self.stats.structurize.blocks_opened += 1;
    }

    pub fn closeBlock(self: *FuncEmitter, _: BlockId) Error!void {
        self.resetLastSet();
        const open_pos = self.block_open_stack.pop().?;
        const frame = self.ctx_ptr.?.last_popped;
        if (!frame.used and !frame.has_outer_br) {
            const body_start = open_pos + 2;
            const body_len = self.code.list.items.len - body_start;
            if (body_len != 0) {
                std.mem.copyForwards(u8, self.code.list.items[open_pos..][0..body_len], self.code.list.items[body_start..]);
            }
            self.code.list.items.len -= 2;
            if (self.trailing_ret_pos != std.math.maxInt(usize) and self.trailing_ret_pos >= body_start) {
                self.trailing_ret_pos -= 2;
            }
            if (self.external) |ext| {
                for (ext.relocations.items) |*rel| {
                    if (rel.function == ext.func_index and rel.at >= body_start) rel.at -= 2;
                }
            }
            self.stats.structurize.blocks_opened -= 1;
            return;
        }
        self.ended_unconditionally = false;
        try self.code.writeByte(0x0b);
    }

    pub fn emitBlock(self: *FuncEmitter, blk: BlockId, ctx: *structurize.Context) Error!void {
        self.resetLastSet();
        const f = self.f;
        const b = f.blocks[blk];
        const target = legalTarget(self.plan.options.arch, self.plan.options.simd);
        var k: u32 = b.first + b.params;
        const term = b.terminator();
        while (k < term) : (k += 1) {
            if (f.op(k) == .proj or self.stacked[k]) continue;
            if (low.legal.makesMask(target, f, k)) {
                try self.emitSimdCompareMask(k, k + 1);
                k += 1;
                continue;
            }
            try self.emitInst(k);
        }
        try self.emitTerminator(blk, term, ctx);
    }

    fn emitEdgeMoves(self: *FuncEmitter, target_blk: BlockId, args: []const Value) Error!void {
        if (args.len == 0) return;
        const dst_first = self.f.blocks[target_blk].first;
        var count: usize = 0;
        for (args, 0..) |arg, j| {
            const dst = self.local_of[dst_first + @as(u32, @intCast(j))];
            if (!self.stacked[arg] and self.local_of[arg] == dst) continue;
            try self.pushValue(arg);
            count += 1;
        }
        if (count == 0) return;
        var j = args.len;
        while (j > 0) {
            j -= 1;
            const dst = self.local_of[dst_first + @as(u32, @intCast(j))];
            const arg = args[j];
            if (!self.stacked[arg] and self.local_of[arg] == dst) continue;
            try self.localSet(dst);
        }
    }

    fn emitBranch(self: *FuncEmitter, from: BlockId, edge: low.function.Edge, ctx: *structurize.Context) Error!void {
        try self.emitEdgeMoves(edge.block, edge.args);
        switch (self.splan.classifyBranch(ctx, from, edge.block)) {
            .jump => |depth| {
                if (!self.splan.isBackEdge(from, edge.block)) {
                    if (ctx.fallthroughTarget()) |ft| {
                        if (ft == edge.block) {
                            self.ended_unconditionally = false;
                            return;
                        }
                    }
                }
                ctx.markBranch(depth);
                try self.code.writeByte(0x0c);
                try binary.writeUleb(&self.code, depth);
                self.resetLastSet();
                self.ended_unconditionally = true;
                self.stats.structurize.br_count += 1;
            },
            .inline_tree => |t| {
                self.stats.structurize.inlined_blocks += 1;
                try structurize.doTree(&self.splan, self.gpa, ctx, t, self);
            },
        }
    }

    fn shouldInvertIfCond(self: *const FuncEmitter, cond: Value) bool {
        const f = self.f;
        if (!self.stacked[cond] or f.op(cond) != .icmp) return false;
        const a = f.a(cond);
        const b = f.b(cond);
        const wide = wasmValueType(f.ty(a), self.plan.options.arch).? == .i64;
        const c = f.intCond(cond);
        const a_zero = f.op(a) == .iconst and (if (wide) f.iconstValue(a) == 0 else @as(u32, @truncate(f.iconstValue(a))) == 0);
        const b_zero = f.op(b) == .iconst and (if (wide) f.iconstValue(b) == 0 else @as(u32, @truncate(f.iconstValue(b))) == 0);
        if (!a_zero and !b_zero) return false;
        return if (wide) c == .ne else c == .eq;
    }

    fn emitBranchCond(self: *FuncEmitter, cond: Value, invert: bool) Error!void {
        const f = self.f;
        if (self.stacked[cond] and f.op(cond) == .icmp) {
            const a = f.a(cond);
            const b = f.b(cond);
            const wide = wasmValueType(f.ty(a), self.plan.options.arch).? == .i64;
            const c = if (invert) invertIntCond(f.intCond(cond)) else f.intCond(cond);
            if (!wide and c == .ne) {
                if (f.op(b) == .iconst and @as(u32, @truncate(f.iconstValue(b))) == 0) {
                    try self.pushValue(a);
                    return;
                }
                if (f.op(a) == .iconst and @as(u32, @truncate(f.iconstValue(a))) == 0) {
                    try self.pushValue(b);
                    return;
                }
            }
            try self.emitIcmpValue(cond, invert);
            return;
        }
        try self.pushValue(cond);
        if (invert) try self.code.writeByte(0x45);
    }

    fn emitTerminator(self: *FuncEmitter, blk: BlockId, i: Value, ctx: *structurize.Context) Error!void {
        const f = self.f;
        switch (f.op(i)) {
            .br => try self.emitBranch(blk, f.succ(i, 0), ctx),
            .cond_br => {
                const cond = f.a(i);
                const e_then = f.succ(i, 0);
                const e_else = f.succ(i, 1);
                const then_branch = self.splan.classifyBranch(ctx, blk, e_then.block);
                const else_branch = self.splan.classifyBranch(ctx, blk, e_else.block);
                const ft = ctx.fallthroughTarget();

                if (e_then.block != e_else.block) {
                    if (e_then.args.len == 0 and then_branch == .jump and !self.splan.isBackEdge(blk, e_then.block) and ft == e_then.block) {
                        try self.emitBranchCond(cond, true);
                        try self.code.writeAll(&.{ 0x04, binary.empty_block_type });
                        self.resetLastSet();
                        self.ended_unconditionally = false;
                        try ctx.push(self.gpa, .{ .kind = .if_ });
                        try self.emitBranch(blk, e_else, ctx);
                        ctx.pop();
                        self.resetLastSet();
                        self.ended_unconditionally = false;
                        try self.code.writeByte(0x0b);
                        return;
                    }
                    if (e_else.args.len == 0 and else_branch == .jump and !self.splan.isBackEdge(blk, e_else.block) and ft == e_else.block) {
                        try self.emitBranchCond(cond, false);
                        try self.code.writeAll(&.{ 0x04, binary.empty_block_type });
                        self.resetLastSet();
                        self.ended_unconditionally = false;
                        try ctx.push(self.gpa, .{ .kind = .if_ });
                        try self.emitBranch(blk, e_then, ctx);
                        ctx.pop();
                        self.resetLastSet();
                        self.ended_unconditionally = false;
                        try self.code.writeByte(0x0b);
                        return;
                    }
                }

                if (e_then.args.len == 0 and then_branch == .jump) {
                    try self.emitBranchCond(cond, false);
                    ctx.markBranch(then_branch.jump);
                    try self.code.writeByte(0x0d);
                    try binary.writeUleb(&self.code, then_branch.jump);
                    self.resetLastSet();
                    self.ended_unconditionally = false;
                    self.stats.structurize.br_if_count += 1;
                    try self.emitBranch(blk, e_else, ctx);
                    return;
                }
                if (e_else.args.len == 0 and else_branch == .jump) {
                    try self.emitBranchCond(cond, true);
                    ctx.markBranch(else_branch.jump);
                    try self.code.writeByte(0x0d);
                    try binary.writeUleb(&self.code, else_branch.jump);
                    self.resetLastSet();
                    self.ended_unconditionally = false;
                    self.stats.structurize.br_if_count += 1;
                    try self.emitBranch(blk, e_then, ctx);
                    return;
                }
                const swap_arms = self.shouldInvertIfCond(cond);
                try self.emitBranchCond(cond, swap_arms);
                try self.code.writeAll(&.{ 0x04, binary.empty_block_type });
                self.resetLastSet();
                self.ended_unconditionally = false;
                try ctx.push(self.gpa, .{ .kind = .if_ });
                try self.emitBranch(blk, if (swap_arms) e_else else e_then, ctx);
                try self.code.writeByte(0x05);
                self.resetLastSet();
                self.ended_unconditionally = false;
                try self.emitBranch(blk, if (swap_arms) e_then else e_else, ctx);
                ctx.pop();
                self.resetLastSet();
                self.ended_unconditionally = false;
                try self.code.writeByte(0x0b);
            },
            .@"switch" => try self.emitSwitch(blk, i, ctx),
            .ret => {
                const sig = self.plan.m.sig(f.sig);
                for (f.operandList(i), 0..) |v, k| {
                    try self.pushValue(v);
                    if (k < sig.results.len) {
                        if (sig.results[k].ty == .i1 and !isCanonicalBool(f, v)) {
                            try self.i32Const(1);
                            try self.code.writeByte(0x71);
                        }
                        try self.emitExtResult(sig.results[k]);
                    }
                }
                if (self.use_epilogue) {
                    const epilogue_depth: u32 = @intCast(ctx.frames.items.len - 1);
                    ctx.markBranch(epilogue_depth);
                    if (epilogue_depth == 0) {
                        self.trailing_ret_pos = self.code.list.items.len;
                    }
                    try self.code.writeByte(0x0c);
                    try binary.writeUleb(&self.code, epilogue_depth);
                } else {
                    try self.emitFrameRestore();
                    self.trailing_ret_pos = self.code.list.items.len;
                    try self.code.writeByte(0x0f);
                }
                self.resetLastSet();
                self.ended_unconditionally = true;
            },
            .tail_call, .tail_call_indirect => {
                try self.emitFrameRestore();
                try self.emitCall(i);
                self.resetLastSet();
                self.ended_unconditionally = true;
            },
            .trap => {
                try self.emitTrap(f.a(i));
                self.resetLastSet();
                self.ended_unconditionally = true;
            },
            .@"unreachable" => {
                try self.code.writeByte(0x00);
                self.resetLastSet();
                self.ended_unconditionally = true;
            },
            else => return error.UnsupportedOperation,
        }
    }

    fn emitSwitch(self: *FuncEmitter, blk: BlockId, i: Value, ctx: *structurize.Context) Error!void {
        const f = self.f;
        const sel = f.a(i);
        const sel_ty = f.ty(sel);
        const count = f.succCount(i);
        const num_cases = count - 1;
        const default_edge = f.succ(i, 0);

        if (num_cases == 0) {
            try self.emitBranch(blk, default_edge, ctx);
            return;
        }

        var min_val: u64 = std.math.maxInt(u64);
        var max_val: u64 = 0;
        for (0..num_cases) |k| {
            const v = f.caseValue(i, @intCast(k));
            if (v < min_val) min_val = v;
            if (v > max_val) max_val = v;
        }
        const span = max_val - min_val;
        const use_table = num_cases >= 2 and span <= 256 and span <= num_cases * 4 + 16;

        if (!use_table) {
            for (0..num_cases) |k| {
                const cv = f.caseValue(i, @intCast(k));
                const edge = f.succ(i, @intCast(k + 1));
                try self.localGet(self.local_of[sel]);
                if (sel_ty == .i64) {
                    try self.i64Const(cv);
                    try self.code.writeByte(0x51);
                } else {
                    try self.i32Const(@truncate(cv));
                    try self.code.writeByte(0x46);
                }
                const branch = self.splan.classifyBranch(ctx, blk, edge.block);
                if (edge.args.len == 0 and branch == .jump) {
                    ctx.markBranch(branch.jump);
                    try self.code.writeByte(0x0d);
                    try binary.writeUleb(&self.code, branch.jump);
                    self.resetLastSet();
                    self.ended_unconditionally = false;
                    self.stats.structurize.br_if_count += 1;
                } else {
                    try self.code.writeAll(&.{ 0x04, binary.empty_block_type });
                    self.resetLastSet();
                    self.ended_unconditionally = false;
                    try ctx.push(self.gpa, .{ .kind = .if_, .fallthrough_barrier = true });
                    try self.emitBranch(blk, edge, ctx);
                    ctx.pop();
                    self.resetLastSet();
                    self.ended_unconditionally = false;
                    try self.code.writeByte(0x0b);
                }
            }
            try self.emitBranch(blk, default_edge, ctx);
            return;
        }

        const Arm = struct {
            edge: low.function.Edge,
            direct_outer: ?u32 = null,
            local_id: u32 = none,
        };
        var arms: std.ArrayList(Arm) = .empty;
        defer arms.deinit(self.gpa);

        const findOrAddArm = struct {
            fn call(gpa: Allocator, list: *std.ArrayList(Arm), splan: *const structurize.Plan, c: *const structurize.Context, from: BlockId, e: low.function.Edge) Allocator.Error!u32 {
                for (list.items, 0..) |existing, idx| {
                    if (existing.edge.block == e.block and std.mem.eql(Value, existing.edge.args, e.args)) {
                        return @intCast(idx);
                    }
                }
                const idx: u32 = @intCast(list.items.len);
                const br = splan.classifyBranch(c, from, e.block);
                const direct: ?u32 = if (e.args.len == 0 and br == .jump) br.jump else null;
                try list.append(gpa, .{ .edge = e, .direct_outer = direct });
                return idx;
            }
        }.call;

        const default_arm = try findOrAddArm(self.gpa, &arms, &self.splan, ctx, blk, default_edge);
        const table_len: usize = @intCast(span + 1);
        const table_arms = try self.gpa.alloc(u32, table_len);
        defer self.gpa.free(table_arms);
        @memset(table_arms, default_arm);

        for (0..num_cases) |k| {
            const cv = f.caseValue(i, @intCast(k));
            const edge = f.succ(i, @intCast(k + 1));
            const arm_idx = try findOrAddArm(self.gpa, &arms, &self.splan, ctx, blk, edge);
            table_arms[@intCast(cv - min_val)] = arm_idx;
        }

        var local_arms: std.ArrayList(u32) = .empty;
        defer local_arms.deinit(self.gpa);
        for (arms.items, 0..) |*arm, idx| {
            if (arm.direct_outer == null) {
                arm.local_id = @intCast(local_arms.items.len);
                try local_arms.append(self.gpa, @intCast(idx));
            }
        }

        const n_local = local_arms.items.len;
        var k_open = n_local;
        while (k_open > 0) {
            k_open -= 1;
            try self.code.writeAll(&.{ 0x02, binary.empty_block_type });
            try ctx.push(self.gpa, .{ .kind = .switch_arm, .target = @intCast(k_open) });
            self.stats.structurize.blocks_opened += 1;
        }

        const armDepth = struct {
            fn get(list: []const Arm, arm_idx: u32, extra_depth: u32) u32 {
                const a = list[arm_idx];
                if (a.direct_outer) |d| return d + extra_depth;
                return a.local_id;
            }
        }.get;

        const default_depth = armDepth(arms.items, default_arm, @intCast(n_local));
        if (sel_ty == .i64) {
            try self.localGet(self.local_of[sel]);
            if (min_val != 0) {
                try self.i64Const(min_val);
                try self.code.writeByte(0x7d);
            }
            try self.localTee(self.tmp_i64_a);
            try self.i64Const(span);
            try self.code.writeByte(0x56);
            ctx.markBranch(default_depth);
            try self.code.writeByte(0x0d);
            try binary.writeUleb(&self.code, default_depth);
            self.resetLastSet();
            self.stats.structurize.br_if_count += 1;
            try self.localGet(self.tmp_i64_a);
            try self.code.writeByte(0xa7);
        } else {
            try self.localGet(self.local_of[sel]);
            if (min_val != 0) {
                try self.i32Const(@truncate(min_val));
                try self.code.writeByte(0x6b);
            }
        }

        try self.code.writeByte(0x0e);
        try binary.writeUleb(&self.code, table_len);
        for (table_arms) |arm_idx| {
            const d = armDepth(arms.items, arm_idx, @intCast(n_local));
            ctx.markBranch(d);
            try binary.writeUleb(&self.code, d);
        }
        ctx.markBranch(default_depth);
        try binary.writeUleb(&self.code, default_depth);
        self.resetLastSet();
        self.ended_unconditionally = true;
        self.stats.structurize.br_table_count += 1;

        for (local_arms.items, 0..) |arm_idx, pos| {
            ctx.pop();
            try self.code.writeByte(0x0b);
            self.resetLastSet();
            self.ended_unconditionally = false;
            try self.emitBranch(blk, arms.items[arm_idx].edge, ctx);
            if (pos + 1 < n_local and !self.ended_unconditionally) {
                try self.code.writeByte(0x00);
                self.resetLastSet();
                self.ended_unconditionally = true;
            }
        }
    }

    fn emitTrap(self: *FuncEmitter, code: u32) Allocator.Error!void {
        switch (code) {
            @backingInt(low.op.TrapCode.divide_by_zero) => {
                try self.i32Const(1);
                try self.i32Const(0);
                try self.code.writeAll(&.{ 0x6e, 0x1a, 0x00 });
            },
            @backingInt(low.op.TrapCode.signed_overflow) => {
                try self.i32Const(@bitCast(@as(i32, std.math.minInt(i32))));
                try self.i32Const(@bitCast(@as(i32, -1)));
                try self.code.writeAll(&.{ 0x6d, 0x1a, 0x00 });
            },
            @backingInt(low.op.TrapCode.float_to_int) => {
                try self.code.writeByte(0x44);
                try binary.writeLittleU64(&self.code, 0x7ff8_0000_0000_0000);
                try self.code.writeAll(&.{ 0xaa, 0x1a, 0x00 });
            },
            else => try self.code.writeByte(0x00),
        }
    }

    fn emitExtResult(self: *FuncEmitter, param: low.Param) Allocator.Error!void {
        switch (param.ty) {
            .i8 => switch (param.ext) {
                .sign => try self.code.writeByte(0xc0),
                .zero => {
                    try self.i32Const(0xff);
                    try self.code.writeByte(0x71);
                },
                .none => {},
            },
            .i16 => switch (param.ext) {
                .sign => try self.code.writeByte(0xc1),
                .zero => {
                    try self.i32Const(0xffff);
                    try self.code.writeByte(0x71);
                },
                .none => {},
            },
            else => {},
        }
    }

    fn emitFrameRestore(self: *FuncEmitter) Allocator.Error!void {
        if (self.frame_size == 0) return;
        try self.localGet(self.sp_local);
        try self.ptrConst(self.frame_size);
        try self.code.writeByte(if (self.plan.is_wasm64) 0x7c else 0x6a);
        try self.globalSet(self.plan.stack_global);
    }

    fn emitWasm32BoundsGuard(self: *FuncEmitter, addr: Value, access_bytes: u32) Allocator.Error!void {
        if (!self.plan.options.wasm32_address_guard or self.plan.is_wasm64 or access_bytes <= 1) return;
        if (self.fact_known.len != 0 and window_mod.isAccessProved(self.plan.m, self.f, self.fact_known, addr, access_bytes)) return;
        const limit: u32 = 0xffff_ffff - (access_bytes - 1);
        try self.localGet(self.local_of[addr]);
        try self.i32Const(limit);
        try self.code.writeByte(0x4b);
        try self.code.writeAll(&.{ 0x04, binary.empty_block_type, 0x00, 0x0b });
    }

    fn canFoldMemory(self: *const FuncEmitter) bool {
        return self.plan.is_wasm64 or !self.plan.options.wasm32_address_guard;
    }

    fn emitMemoryAddress(self: *FuncEmitter, addr: Value, access_size: u32, flags: low.MemFlags) Error!u64 {
        const offset = if (self.canFoldMemory()) try self.emitAddrAndOffset(addr) else blk: {
            try self.emitWasm32BoundsGuard(addr, access_size);
            try self.localGet(self.local_of[addr]);
            break :blk 0;
        };
        return self.emitWindowCheck(addr, access_size, flags, offset);
    }

    fn emitWindowCheck(self: *FuncEmitter, addr: Value, access_size: u64, flags: low.MemFlags, offset: u64) Error!u64 {
        const w = self.plan.options.window orelse return offset;
        if (window_mod.isAccessProved(self.plan.m, self.f, self.fact_known, addr, access_size)) {
            self.stats.window_checks_elided += 1;
            return offset;
        }
        self.stats.window_checks_emitted += 1;
        const granule_size: u64 = @as(u64, 1) << w.shift;
        const aligned = access_size <= flags.alignment() and access_size <= granule_size;
        if (offset != 0) {
            try self.ptrConst(offset);
            try self.code.writeByte(if (self.plan.is_wasm64) 0x7c else 0x6a);
        }
        if (!self.plan.is_wasm64) try self.code.writeByte(0xad);
        if (!aligned) try self.i64Const(access_size);
        try self.code.writeByte(0x10);
        const check_func = if (self.external) |ext| blk: {
            const kind: usize = @intFromBool(!aligned);
            break :blk ext.checks[kind] orelse made: {
                const idx = ext.first_check + ext.used_checks.*;
                ext.used_checks.* += 1;
                ext.checks[kind] = idx;
                break :made idx;
            };
        } else if (aligned) self.plan.window_aligned_func else self.plan.window_range_func;
        try binary.writeUleb(&self.code, check_func);
        if (!self.plan.is_wasm64) try self.code.writeByte(0xa7);
        return 0;
    }

    fn emitPaddedI64(self: *FuncEmitter, value: u64) Allocator.Error!u32 {
        try self.code.writeByte(0x42);
        const at: u32 = @intCast(self.code.list.items.len);
        var v = value;
        for (0..9) |_| {
            try self.code.writeByte(@as(u8, @intCast(v & 0x7f)) | 0x80);
            v >>= 7;
        }
        try self.code.writeByte(if (value >> 63 != 0) 0x7f else 0x00);
        return at;
    }

    fn emitExternalSymbol(self: *FuncEmitter, sym: SymbolId) Error!void {
        const ext = self.external orelse return error.UnsupportedOperation;
        if (sym >= ext.host.symbol_addresses.len) return error.UnsupportedOperation;
        const addr = ext.host.symbol_addresses[sym];
        const reloc = sym < ext.host.relocatable_symbols.len and ext.host.relocatable_symbols[sym];
        if (reloc) {
            const at = try self.emitPaddedI64(addr);
            try ext.relocations.append(self.gpa, .{ .function = ext.func_index, .at = at, .symbol = sym });
        } else {
            try self.i64Const(addr);
        }
    }

    fn emitSimdCompareMask(self: *FuncEmitter, cmp_i: Value, sext_i: Value) Error!void {
        const f = self.f;
        const vt = f.ty(f.a(cmp_i));
        try self.pushValue(f.a(cmp_i));
        try self.pushValue(f.b(cmp_i));
        const sub: u32 = if (f.op(cmp_i) == .icmp)
            try simdIcmpOpcode(vt, f.intCond(cmp_i))
        else
            try simdFcmpOpcode(vt, f.floatCond(cmp_i));
        try self.code.writeByte(0xfd);
        try binary.writeUleb(&self.code, sub);
        try self.localSetValue(sext_i);
    }

    fn pushValue(self: *FuncEmitter, v: Value) Error!void {
        if (self.stacked[v]) {
            try self.emitValue(v);
        } else {
            try self.localGet(self.local_of[v]);
        }
    }

    fn emitValue(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const o = f.op(i);
        const t = f.ty(i);

        switch (o) {
            .iconst => {
                const bits = f.iconstValue(i);
                switch (wasmValueType(t, self.plan.options.arch).?) {
                    .i32 => try self.i32Const(@truncate(bits)),
                    .i64 => try self.i64Const(bits),
                    else => return error.UnsupportedOperation,
                }
            },
            .fconst => {
                const bits = f.fconstBits(i);
                if (t == .f32) {
                    try self.code.writeByte(0x43);
                    try binary.writeLittleU32(&self.code, @truncate(bits));
                } else {
                    try self.code.writeByte(0x44);
                    try binary.writeLittleU64(&self.code, bits);
                }
            },
            .add, .sub, .mul, .udiv, .sdiv, .urem, .srem, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .rotl, .rotr => {
                try self.emitIntBinaryValue(i, o, t);
            },
            .clz, .ctz, .popcnt => {
                try self.pushValue(f.a(i));
                const opcode: u8 = switch (o) {
                    .clz => if (t == .i64) 0x79 else 0x67,
                    .ctz => if (t == .i64) 0x7a else 0x68,
                    .popcnt => if (t == .i64) 0x7b else 0x69,
                    else => unreachable,
                };
                try self.code.writeByte(opcode);
            },
            .icmp => try self.emitIcmpValue(i, false),
            .fcmp => try self.emitFcmpValue(i),
            .select => {
                const vs = f.operandList(i);
                try self.pushValue(vs[1]);
                try self.pushValue(vs[2]);
                try self.pushValue(vs[0]);
                try self.code.writeByte(0x1b);
            },
            .zext => try self.emitZextValue(i),
            .sext => try self.emitSextValue(i),
            .trunc => try self.emitTruncValue(i),
            .fpromote => {
                try self.pushValue(f.a(i));
                try self.code.writeByte(0xbb);
            },
            .fdemote => {
                try self.pushValue(f.a(i));
                try self.code.writeByte(0xb6);
            },
            .sitofp, .uitofp => {
                const from = f.ty(f.a(i));
                try self.pushValue(f.a(i));
                const opcode: u8 = switch (t) {
                    .f32 => switch (from) {
                        .i32 => if (o == .sitofp) 0xb2 else 0xb3,
                        .i64 => if (o == .sitofp) 0xb4 else 0xb5,
                        else => return error.UnsupportedOperation,
                    },
                    .f64 => switch (from) {
                        .i32 => if (o == .sitofp) 0xb7 else 0xb8,
                        .i64 => if (o == .sitofp) 0xb9 else 0xba,
                        else => return error.UnsupportedOperation,
                    },
                    else => return error.UnsupportedOperation,
                };
                try self.code.writeByte(opcode);
            },
            .fptosi, .fptoui => {
                const from = f.ty(f.a(i));
                try self.pushValue(f.a(i));
                const opcode: u8 = switch (t) {
                    .i32 => switch (from) {
                        .f32 => if (o == .fptosi) 0xa8 else 0xa9,
                        .f64 => if (o == .fptosi) 0xaa else 0xab,
                        else => return error.UnsupportedOperation,
                    },
                    .i64 => switch (from) {
                        .f32 => if (o == .fptosi) 0xae else 0xaf,
                        .f64 => if (o == .fptosi) 0xb0 else 0xb1,
                        else => return error.UnsupportedOperation,
                    },
                    else => return error.UnsupportedOperation,
                };
                try self.code.writeByte(opcode);
            },
            .fptosi_sat, .fptoui_sat => {
                const from = f.ty(f.a(i));
                try self.pushValue(f.a(i));
                const sub: u8 = switch (t) {
                    .i32 => switch (from) {
                        .f32 => if (o == .fptosi_sat) 0x00 else 0x01,
                        .f64 => if (o == .fptosi_sat) 0x02 else 0x03,
                        else => return error.UnsupportedOperation,
                    },
                    .i64 => switch (from) {
                        .f32 => if (o == .fptosi_sat) 0x04 else 0x05,
                        .f64 => if (o == .fptosi_sat) 0x06 else 0x07,
                        else => return error.UnsupportedOperation,
                    },
                    else => return error.UnsupportedOperation,
                };
                try self.code.writeAll(&.{ 0xfc, sub });
            },
            .bitcast => {
                const from = f.ty(f.a(i));
                try self.pushValue(f.a(i));
                if (!t.isVector()) {
                    const opcode: ?u8 = if (from == .f32 and t == .i32)
                        0xbc
                    else if (from == .f64 and t == .i64)
                        0xbd
                    else if (from == .i32 and t == .f32)
                        0xbe
                    else if (from == .i64 and t == .f64)
                        0xbf
                    else
                        null;
                    if (opcode) |op_byte| try self.code.writeByte(op_byte);
                }
            },
            .ptr_to_int => {
                try self.pushValue(f.a(i));
                if (!self.plan.is_wasm64) try self.code.writeByte(0xad);
            },
            .int_to_ptr => {
                const src = f.a(i);
                if (self.plan.is_wasm64) {
                    try self.pushValue(src);
                } else if (f.op(src) == .iconst) {
                    try self.i32Const(@truncate(f.iconstValue(src)));
                } else if (self.stacked[src] and f.op(src) == .ptr_to_int) {
                    try self.pushValue(f.a(src));
                } else if (self.stacked[src] and (f.op(src) == .zext or f.op(src) == .sext) and f.ty(f.a(src)) == .i32) {
                    try self.pushValue(f.a(src));
                } else {
                    try self.pushValue(src);
                    try self.code.writeByte(0xa7);
                }
            },
            .fadd, .fsub, .fmul, .fdiv, .fmin, .fmax, .fcopysign => try self.emitFloatBinaryValue(i, o, t),
            .fneg, .fabs, .fsqrt, .ffloor, .fceil, .ftrunc, .fnearest => try self.emitFloatUnaryValue(i, o, t),
            .slot_addr => {
                const off = self.slot_offsets[f.a(i)];
                try self.localGet(self.sp_local);
                if (off != 0) {
                    try self.ptrConst(off);
                    try self.code.writeByte(if (self.plan.is_wasm64) 0x7c else 0x6a);
                }
            },
            .frame_addr => {
                if (self.frame_size != 0) try self.localGet(self.sp_local) else try self.globalGet(self.plan.stack_global);
            },
            .symbol_addr, .tls_addr => {
                const sym = f.a(i);
                const s = self.plan.m.symbols.items[sym];
                if (self.external != null and (s.kind == .absolute or s.def == none)) {
                    try self.emitExternalSymbol(sym);
                } else {
                    const addr: u64 = switch (s.kind) {
                        .function => self.plan.sym_table_slot[sym],
                        .data, .tls => self.plan.sym_data_addr[sym],
                        .absolute => return error.UnsupportedOperation,
                    };
                    try self.ptrConst(addr);
                }
            },
            .ptr_add => {
                const base = f.a(i);
                const off_v = f.b(i);
                if (self.plan.is_wasm64) {
                    try self.pushValue(base);
                    if (!(f.op(off_v) == .iconst and f.iconstValue(off_v) == 0)) {
                        try self.pushValue(off_v);
                        try self.code.writeByte(0x7c);
                    }
                } else if (self.plan.options.wasm32_address_guard) {
                    try self.localGet(self.local_of[base]);
                    try self.code.writeByte(0xad);
                    try self.localTee(self.tmp_i64_b);
                    try self.localGet(self.local_of[off_v]);
                    try self.code.writeByte(0x7c);
                    try self.localTee(self.tmp_i64_a);
                    try self.i64Const(0xffff_ffff);
                    try self.code.writeByte(0x56);
                    try self.localGet(self.tmp_i64_a);
                    try self.localGet(self.tmp_i64_b);
                    try self.code.writeByte(0x54);
                    try self.code.writeByte(0x72);
                    try self.code.writeAll(&.{ 0x04, binary.empty_block_type, 0x00, 0x0b });
                    try self.localGet(self.tmp_i64_a);
                    try self.code.writeByte(0xa7);
                } else {
                    try self.pushValue(base);
                    if (f.op(off_v) == .iconst) {
                        const k: u32 = @truncate(f.iconstValue(off_v));
                        if (k != 0) {
                            try self.i32Const(k);
                            try self.code.writeByte(0x6a);
                        }
                    } else if (self.stacked[off_v] and (f.op(off_v) == .zext or f.op(off_v) == .sext) and f.ty(f.a(off_v)) == .i32) {
                        try self.pushValue(f.a(off_v));
                        try self.code.writeByte(0x6a);
                    } else if (self.stacked[off_v] and f.op(off_v) == .ptr_to_int) {
                        try self.pushValue(f.a(off_v));
                        try self.code.writeByte(0x6a);
                    } else {
                        try self.pushValue(off_v);
                        try self.code.writeByte(0xa7);
                        try self.code.writeByte(0x6a);
                    }
                }
            },
            .load => try self.emitLoadValue(i),
            .splat => try self.emitSplatValue(i),
            .extract => try self.emitExtractValue(i),
            .insert => try self.emitInsertValue(i),
            .shuffle => try self.emitShuffleValue(i),
            else => return error.UnsupportedOperation,
        }
    }

    fn emitInst(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const o = f.op(i);
        const t = f.ty(i);

        switch (o) {
            .iconst,
            .fconst,
            .add,
            .sub,
            .mul,
            .udiv,
            .sdiv,
            .urem,
            .srem,
            .@"and",
            .@"or",
            .xor,
            .shl,
            .lshr,
            .ashr,
            .rotl,
            .rotr,
            .clz,
            .ctz,
            .popcnt,
            .icmp,
            .fcmp,
            .select,
            .zext,
            .sext,
            .trunc,
            .fpromote,
            .fdemote,
            .sitofp,
            .uitofp,
            .fptosi,
            .fptoui,
            .fptosi_sat,
            .fptoui_sat,
            .bitcast,
            .ptr_to_int,
            .int_to_ptr,
            .fadd,
            .fsub,
            .fmul,
            .fdiv,
            .fmin,
            .fmax,
            .fcopysign,
            .fneg,
            .fabs,
            .fsqrt,
            .ffloor,
            .fceil,
            .ftrunc,
            .fnearest,
            .slot_addr,
            .frame_addr,
            .symbol_addr,
            .tls_addr,
            .ptr_add,
            .load,
            .splat,
            .extract,
            .insert,
            .shuffle,
            => {
                try self.emitValue(i);
                try self.localSetValue(i);
            },
            .umulh => try self.emitUmulh(i, f.a(i), f.b(i)),
            .smulh => try self.emitSmulh(i, f.a(i), f.b(i)),
            .bswap => try self.emitBswap(i, t, f.a(i)),
            .uaddo, .saddo, .usubo, .ssubo => try self.emitOverflow(i, o),
            .store => try self.emitStore(i),
            .atomic_rmw => try self.emitAtomicRmw(i),
            .cmpxchg => try self.emitCmpxchg(i),
            .fence => {},
            .call, .call_indirect => try self.emitCall(i),
            else => {
                const desc = self.plan.m.intrinsicInfo(o) orelse return error.UnsupportedOperation;
                if (std.mem.eql(u8, desc.name, "wasm.memory.size")) {
                    try self.code.writeAll(&.{ 0x3f, 0x00 });
                    try self.localSetValue(i);
                } else if (std.mem.eql(u8, desc.name, "wasm.memory.grow")) {
                    const ops_list = f.operandList(i);
                    if (ops_list.len != 1) return error.UnsupportedOperation;
                    try self.pushValue(ops_list[0]);
                    try self.code.writeAll(&.{ 0x40, 0x00 });
                    try self.localSetValue(i);
                } else return error.UnsupportedOperation;
            },
        }
    }

    fn emitIntBinaryValue(self: *FuncEmitter, i: Value, o: Op, t: Type) Error!void {
        const f = self.f;
        if (t.isVector()) {
            try self.pushValue(f.a(i));
            if (o == .shl or o == .lshr or o == .ashr) {
                const rhs = f.b(i);
                const e = t.element();
                if (constSplatShiftCount(f, rhs)) |count| {
                    try self.i32Const(count);
                } else if (self.stacked[rhs] and f.op(rhs) == .splat) {
                    try self.pushValue(f.a(rhs));
                    if (e == .i64) try self.code.writeByte(0xa7);
                } else {
                    try self.pushValue(rhs);
                    const extract_sub: u32 = switch (e) {
                        .i8 => 0x16,
                        .i16 => 0x19,
                        .i32 => 0x1b,
                        .i64 => 0x1d,
                        else => return error.UnsupportedOperation,
                    };
                    try self.code.writeByte(0xfd);
                    try binary.writeUleb(&self.code, extract_sub);
                    try self.code.writeByte(0);
                    if (e == .i64) try self.code.writeByte(0xa7);
                }
                const sub: u32 = switch (e) {
                    .i8 => switch (o) {
                        .shl => 0x6b,
                        .ashr => 0x6c,
                        .lshr => 0x6d,
                        else => unreachable,
                    },
                    .i16 => switch (o) {
                        .shl => 0x8b,
                        .ashr => 0x8c,
                        .lshr => 0x8d,
                        else => unreachable,
                    },
                    .i32 => switch (o) {
                        .shl => 0xab,
                        .ashr => 0xac,
                        .lshr => 0xad,
                        else => unreachable,
                    },
                    .i64 => switch (o) {
                        .shl => 0xcb,
                        .ashr => 0xcc,
                        .lshr => 0xcd,
                        else => unreachable,
                    },
                    else => return error.UnsupportedOperation,
                };
                try self.code.writeByte(0xfd);
                try binary.writeUleb(&self.code, sub);
                return;
            }
            try self.pushValue(f.b(i));
            const sub: u32 = switch (o) {
                .@"and" => 0x4e,
                .@"or" => 0x50,
                .xor => 0x51,
                .add => switch (t.element()) {
                    .i8 => 0x6e,
                    .i16 => 0x8e,
                    .i32 => 0xae,
                    .i64 => 0xce,
                    else => return error.UnsupportedOperation,
                },
                .sub => switch (t.element()) {
                    .i8 => 0x71,
                    .i16 => 0x91,
                    .i32 => 0xb1,
                    .i64 => 0xd1,
                    else => return error.UnsupportedOperation,
                },
                .mul => switch (t.element()) {
                    .i16 => 0x95,
                    .i32 => 0xb5,
                    .i64 => 0xd5,
                    else => return error.UnsupportedOperation,
                },
                else => return error.UnsupportedOperation,
            };
            try self.code.writeByte(0xfd);
            try binary.writeUleb(&self.code, sub);
            return;
        }
        try self.pushValue(f.a(i));
        try self.pushValue(f.b(i));
        const wide = t == .i64;
        const opcode: u8 = switch (o) {
            .add => if (wide) 0x7c else 0x6a,
            .sub => if (wide) 0x7d else 0x6b,
            .mul => if (wide) 0x7e else 0x6c,
            .sdiv => if (wide) 0x7f else 0x6d,
            .udiv => if (wide) 0x80 else 0x6e,
            .srem => if (wide) 0x81 else 0x6f,
            .urem => if (wide) 0x82 else 0x70,
            .@"and" => if (wide) 0x83 else 0x71,
            .@"or" => if (wide) 0x84 else 0x72,
            .xor => if (wide) 0x85 else 0x73,
            .shl => if (wide) 0x86 else 0x74,
            .ashr => if (wide) 0x87 else 0x75,
            .lshr => if (wide) 0x88 else 0x76,
            .rotl => if (wide) 0x89 else 0x77,
            .rotr => if (wide) 0x8a else 0x78,
            else => unreachable,
        };
        try self.code.writeByte(opcode);
    }

    fn emitUmulhCore(self: *FuncEmitter, lhs_local: u32, rhs_local: u32, dst_local: u32) Allocator.Error!void {
        try self.localGet(lhs_local);
        try self.i64Const(0xffff_ffff);
        try self.code.writeByte(0x83);
        try self.localGet(rhs_local);
        try self.i64Const(0xffff_ffff);
        try self.code.writeByte(0x83);
        try self.code.writeByte(0x7e);
        try self.i64Const(32);
        try self.code.writeByte(0x88);

        try self.localGet(lhs_local);
        try self.i64Const(32);
        try self.code.writeByte(0x88);
        try self.localGet(rhs_local);
        try self.i64Const(0xffff_ffff);
        try self.code.writeByte(0x83);
        try self.code.writeByte(0x7e);
        try self.i64Const(0xffff_ffff);
        try self.code.writeByte(0x83);
        try self.code.writeByte(0x7c);

        try self.localGet(lhs_local);
        try self.i64Const(0xffff_ffff);
        try self.code.writeByte(0x83);
        try self.localGet(rhs_local);
        try self.i64Const(32);
        try self.code.writeByte(0x88);
        try self.code.writeByte(0x7e);
        try self.i64Const(0xffff_ffff);
        try self.code.writeByte(0x83);
        try self.code.writeByte(0x7c);

        try self.i64Const(32);
        try self.code.writeByte(0x88);
        try self.localSet(dst_local);

        try self.localGet(lhs_local);
        try self.i64Const(32);
        try self.code.writeByte(0x88);
        try self.localGet(rhs_local);
        try self.i64Const(32);
        try self.code.writeByte(0x88);
        try self.code.writeByte(0x7e);
        try self.localGet(dst_local);
        try self.code.writeByte(0x7c);

        try self.localGet(lhs_local);
        try self.i64Const(32);
        try self.code.writeByte(0x88);
        try self.localGet(rhs_local);
        try self.i64Const(0xffff_ffff);
        try self.code.writeByte(0x83);
        try self.code.writeByte(0x7e);
        try self.i64Const(32);
        try self.code.writeByte(0x88);
        try self.code.writeByte(0x7c);

        try self.localGet(lhs_local);
        try self.i64Const(0xffff_ffff);
        try self.code.writeByte(0x83);
        try self.localGet(rhs_local);
        try self.i64Const(32);
        try self.code.writeByte(0x88);
        try self.code.writeByte(0x7e);
        try self.i64Const(32);
        try self.code.writeByte(0x88);
        try self.code.writeByte(0x7c);
        try self.localSet(dst_local);
    }

    fn emitUmulh(self: *FuncEmitter, i: Value, a: Value, b: Value) Allocator.Error!void {
        try self.emitUmulhCore(self.local_of[a], self.local_of[b], self.local_of[i]);
    }

    fn emitSmulh(self: *FuncEmitter, i: Value, a: Value, b: Value) Allocator.Error!void {
        const la = self.local_of[a];
        const lb = self.local_of[b];
        try self.emitUmulhCore(la, lb, self.tmp_i64_a);
        try self.localGet(self.tmp_i64_a);
        try self.localGet(la);
        try self.i64Const(63);
        try self.code.writeByte(0x87);
        try self.localGet(lb);
        try self.code.writeByte(0x83);
        try self.code.writeByte(0x7d);
        try self.localGet(lb);
        try self.i64Const(63);
        try self.code.writeByte(0x87);
        try self.localGet(la);
        try self.code.writeByte(0x83);
        try self.code.writeByte(0x7d);
        try self.localSetValue(i);
    }

    fn emitBswap(self: *FuncEmitter, i: Value, t: Type, x: Value) Error!void {
        const lx = self.local_of[x];
        if (t == .i32) {
            try self.localGet(lx);
            try self.i32Const(0x00ff_00ff);
            try self.code.writeByte(0x71);
            try self.i32Const(8);
            try self.code.writeByte(0x78);
            try self.localGet(lx);
            try self.i32Const(0xff00_ff00);
            try self.code.writeByte(0x71);
            try self.i32Const(8);
            try self.code.writeByte(0x77);
            try self.code.writeByte(0x72);
            try self.localSetValue(i);
            return;
        }
        if (t == .i64) {
            try self.localGet(lx);
            try self.i64Const(0x00ff_00ff_00ff_00ff);
            try self.code.writeByte(0x83);
            try self.i64Const(8);
            try self.code.writeByte(0x86);
            try self.localGet(lx);
            try self.i64Const(8);
            try self.code.writeByte(0x88);
            try self.i64Const(0x00ff_00ff_00ff_00ff);
            try self.code.writeByte(0x83);
            try self.code.writeByte(0x84);
            try self.localSet(self.tmp_i64_a);

            try self.localGet(self.tmp_i64_a);
            try self.i64Const(0x0000_ffff_0000_ffff);
            try self.code.writeByte(0x83);
            try self.i64Const(16);
            try self.code.writeByte(0x86);
            try self.localGet(self.tmp_i64_a);
            try self.i64Const(16);
            try self.code.writeByte(0x88);
            try self.i64Const(0x0000_ffff_0000_ffff);
            try self.code.writeByte(0x83);
            try self.code.writeByte(0x84);
            try self.i64Const(32);
            try self.code.writeByte(0x8a);
            try self.localSetValue(i);
            return;
        }
        return error.UnsupportedOperation;
    }

    fn emitOverflow(self: *FuncEmitter, i: Value, o: Op) Error!void {
        const f = self.f;
        const a = f.a(i);
        const b = f.b(i);
        const wide = f.ty(a) == .i64;
        const la = self.local_of[a];
        const lb = self.local_of[b];
        switch (o) {
            .uaddo => {
                try self.localGet(la);
                try self.localGet(lb);
                try self.code.writeByte(if (wide) 0x7c else 0x6a);
                try self.localGet(la);
                try self.code.writeByte(if (wide) 0x54 else 0x49);
            },
            .usubo => {
                try self.localGet(la);
                try self.localGet(lb);
                try self.code.writeByte(if (wide) 0x54 else 0x49);
            },
            .saddo => {
                const tmp = if (wide) self.tmp_i64_a else self.tmp_i32;
                try self.localGet(la);
                try self.localGet(lb);
                try self.code.writeByte(if (wide) 0x7c else 0x6a);
                try self.localTee(tmp);
                try self.localGet(la);
                try self.code.writeByte(if (wide) 0x85 else 0x73);
                try self.localGet(tmp);
                try self.localGet(lb);
                try self.code.writeByte(if (wide) 0x85 else 0x73);
                try self.code.writeByte(if (wide) 0x83 else 0x71);
                if (wide) {
                    try self.i64Const(0);
                    try self.code.writeByte(0x53);
                } else {
                    try self.i32Const(0);
                    try self.code.writeByte(0x48);
                }
            },
            .ssubo => {
                const tmp = if (wide) self.tmp_i64_a else self.tmp_i32;
                try self.localGet(la);
                try self.localGet(lb);
                try self.code.writeByte(if (wide) 0x7d else 0x6b);
                try self.localSet(tmp);
                try self.localGet(la);
                try self.localGet(lb);
                try self.code.writeByte(if (wide) 0x85 else 0x73);
                try self.localGet(la);
                try self.localGet(tmp);
                try self.code.writeByte(if (wide) 0x85 else 0x73);
                try self.code.writeByte(if (wide) 0x83 else 0x71);
                if (wide) {
                    try self.i64Const(0);
                    try self.code.writeByte(0x53);
                } else {
                    try self.i32Const(0);
                    try self.code.writeByte(0x48);
                }
            },
            else => return error.UnsupportedOperation,
        }
        try self.localSetValue(i);
    }

    fn emitIcmpValue(self: *FuncEmitter, i: Value, invert: bool) Error!void {
        const f = self.f;
        const a = f.a(i);
        const b = f.b(i);
        const t = f.ty(a);
        const wide = wasmValueType(t, self.plan.options.arch).? == .i64;
        const cond = if (invert) invertIntCond(f.intCond(i)) else f.intCond(i);
        if (cond == .eq or cond == .ne) {
            const b_zero = f.op(b) == .iconst and (if (wide) f.iconstValue(b) == 0 else @as(u32, @truncate(f.iconstValue(b))) == 0);
            if (b_zero) {
                try self.pushValue(a);
                try self.code.writeByte(if (wide) 0x50 else 0x45);
                if (cond == .ne) try self.code.writeByte(0x45);
                return;
            }
            const a_zero = f.op(a) == .iconst and (if (wide) f.iconstValue(a) == 0 else @as(u32, @truncate(f.iconstValue(a))) == 0);
            if (a_zero) {
                try self.pushValue(b);
                try self.code.writeByte(if (wide) 0x50 else 0x45);
                if (cond == .ne) try self.code.writeByte(0x45);
                return;
            }
        }
        try self.pushValue(a);
        try self.pushValue(b);
        const base: u8 = if (wide) 0x51 else 0x46;
        const delta: u8 = switch (cond) {
            .eq => 0,
            .ne => 1,
            .slt => 2,
            .ult => 3,
            .sgt => 4,
            .ugt => 5,
            .sle => 6,
            .ule => 7,
            .sge => 8,
            .uge => 9,
        };
        try self.code.writeByte(base + delta);
    }

    fn emitFcmpValue(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const a = f.a(i);
        const b = f.b(i);
        const wide = f.ty(a) == .f64;
        const base: u8 = if (wide) 0x61 else 0x5b;
        const cond = f.floatCond(i);
        switch (cond) {
            .oeq, .une, .olt, .ogt, .ole, .oge => {
                try self.pushValue(a);
                try self.pushValue(b);
                const delta: u8 = switch (cond) {
                    .oeq => 0,
                    .une => 1,
                    .olt => 2,
                    .ogt => 3,
                    .ole => 4,
                    .oge => 5,
                    else => unreachable,
                };
                try self.code.writeByte(base + delta);
            },
            .ord => {
                const la = self.local_of[a];
                const lb = self.local_of[b];
                try self.localGet(la);
                try self.localGet(la);
                try self.code.writeByte(base);
                try self.localGet(lb);
                try self.localGet(lb);
                try self.code.writeByte(base);
                try self.code.writeByte(0x71);
            },
            .uno => {
                const la = self.local_of[a];
                const lb = self.local_of[b];
                try self.localGet(la);
                try self.localGet(la);
                try self.code.writeByte(base + 1);
                try self.localGet(lb);
                try self.localGet(lb);
                try self.code.writeByte(base + 1);
                try self.code.writeByte(0x72);
            },
            .one => {
                const la = self.local_of[a];
                const lb = self.local_of[b];
                try self.localGet(la);
                try self.localGet(lb);
                try self.code.writeByte(base + 2);
                try self.localGet(la);
                try self.localGet(lb);
                try self.code.writeByte(base + 3);
                try self.code.writeByte(0x72);
            },
            .ueq => {
                const la = self.local_of[a];
                const lb = self.local_of[b];
                try self.localGet(la);
                try self.localGet(lb);
                try self.code.writeByte(base + 2);
                try self.localGet(la);
                try self.localGet(lb);
                try self.code.writeByte(base + 3);
                try self.code.writeByte(0x72);
                try self.code.writeByte(0x45);
            },
            .ult, .ule, .ugt, .uge => {
                try self.pushValue(a);
                try self.pushValue(b);
                const inv: u8 = switch (cond) {
                    .ult => 5,
                    .ule => 3,
                    .ugt => 4,
                    .uge => 2,
                    else => unreachable,
                };
                try self.code.writeByte(base + inv);
                try self.code.writeByte(0x45);
            },
        }
    }

    fn emitZextValue(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const src = f.a(i);
        const from = f.ty(src);
        const to = f.ty(i);
        try self.pushValue(src);
        switch (from) {
            .i1 => {
                if (!isCanonicalBool(f, src)) {
                    try self.i32Const(1);
                    try self.code.writeByte(0x71);
                }
                if (to == .i64) try self.code.writeByte(0xad);
            },
            .i8 => {
                try self.i32Const(0xff);
                try self.code.writeByte(0x71);
                if (to == .i64) try self.code.writeByte(0xad);
            },
            .i16 => {
                try self.i32Const(0xffff);
                try self.code.writeByte(0x71);
                if (to == .i64) try self.code.writeByte(0xad);
            },
            .i32 => if (to == .i64) try self.code.writeByte(0xad),
            else => return error.UnsupportedOperation,
        }
    }

    fn emitSextValue(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const src = f.a(i);
        const from = f.ty(src);
        const to = f.ty(i);
        switch (from) {
            .i1 => {
                if (to == .i64) {
                    try self.i64Const(0);
                    try self.pushValue(src);
                    if (!isCanonicalBool(f, src)) {
                        try self.i32Const(1);
                        try self.code.writeByte(0x71);
                    }
                    try self.code.writeByte(0xad);
                    try self.code.writeByte(0x7d);
                } else {
                    try self.i32Const(0);
                    try self.pushValue(src);
                    if (!isCanonicalBool(f, src)) {
                        try self.i32Const(1);
                        try self.code.writeByte(0x71);
                    }
                    try self.code.writeByte(0x6b);
                }
            },
            .i8 => {
                try self.pushValue(src);
                try self.code.writeByte(0xc0);
                if (to == .i64) try self.code.writeByte(0xac);
            },
            .i16 => {
                try self.pushValue(src);
                try self.code.writeByte(0xc1);
                if (to == .i64) try self.code.writeByte(0xac);
            },
            .i32 => {
                try self.pushValue(src);
                if (to == .i64) try self.code.writeByte(0xac);
            },
            else => return error.UnsupportedOperation,
        }
    }

    fn emitTruncValue(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const src = f.a(i);
        const from = f.ty(src);
        const to = f.ty(i);
        if (from == .i64) {
            if (f.op(src) == .iconst) {
                var bits: u32 = @truncate(f.iconstValue(src));
                if (to == .i1) bits &= 1;
                try self.i32Const(bits);
                return;
            }
            if (self.stacked[src]) {
                if (!self.plan.is_wasm64 and f.op(src) == .ptr_to_int) {
                    try self.pushValue(f.a(src));
                    if (to == .i1) {
                        try self.i32Const(1);
                        try self.code.writeByte(0x71);
                    }
                    return;
                }
                if ((f.op(src) == .zext or f.op(src) == .sext) and f.ty(f.a(src)) == .i32) {
                    try self.pushValue(f.a(src));
                    if (to == .i1) {
                        try self.i32Const(1);
                        try self.code.writeByte(0x71);
                    }
                    return;
                }
                if (f.op(src) == .zext and f.ty(f.a(src)) == .i1) {
                    try self.pushValue(f.a(src));
                    if (!isCanonicalBool(f, f.a(src))) {
                        try self.i32Const(1);
                        try self.code.writeByte(0x71);
                    }
                    return;
                }
            }
            try self.pushValue(src);
            try self.code.writeByte(0xa7);
        } else {
            try self.pushValue(src);
        }
        if (to == .i1 and !isCanonicalBool(f, src)) {
            try self.i32Const(1);
            try self.code.writeByte(0x71);
        }
    }

    fn emitFloatBinaryValue(self: *FuncEmitter, i: Value, o: Op, t: Type) Error!void {
        const f = self.f;
        try self.pushValue(f.a(i));
        try self.pushValue(f.b(i));
        if (t.isVector()) {
            const wide = t.element() == .f64;
            const sub: u32 = switch (o) {
                .fadd => if (wide) 0xf0 else 0xe4,
                .fsub => if (wide) 0xf1 else 0xe5,
                .fmul => if (wide) 0xf2 else 0xe6,
                .fdiv => if (wide) 0xf3 else 0xe7,
                .fmin => if (wide) 0xf4 else 0xe8,
                .fmax => if (wide) 0xf5 else 0xe9,
                else => return error.UnsupportedOperation,
            };
            try self.code.writeByte(0xfd);
            try binary.writeUleb(&self.code, sub);
            return;
        }
        const wide = t == .f64;
        const opcode: u8 = switch (o) {
            .fadd => if (wide) 0xa0 else 0x92,
            .fsub => if (wide) 0xa1 else 0x93,
            .fmul => if (wide) 0xa2 else 0x94,
            .fdiv => if (wide) 0xa3 else 0x95,
            .fmin => if (wide) 0xa4 else 0x96,
            .fmax => if (wide) 0xa5 else 0x97,
            .fcopysign => if (wide) 0xa6 else 0x98,
            else => unreachable,
        };
        try self.code.writeByte(opcode);
    }

    fn emitFloatUnaryValue(self: *FuncEmitter, i: Value, o: Op, t: Type) Error!void {
        const f = self.f;
        try self.pushValue(f.a(i));
        if (t.isVector()) {
            const wide = t.element() == .f64;
            const sub: u32 = switch (o) {
                .fabs => if (wide) 0xec else 0xe0,
                .fneg => if (wide) 0xed else 0xe1,
                .fsqrt => if (wide) 0xef else 0xe3,
                .fceil => if (wide) 0x74 else 0x67,
                .ffloor => if (wide) 0x75 else 0x68,
                .ftrunc => if (wide) 0x7a else 0x69,
                .fnearest => if (wide) 0x94 else 0x6a,
                else => return error.UnsupportedOperation,
            };
            try self.code.writeByte(0xfd);
            try binary.writeUleb(&self.code, sub);
            return;
        }
        const wide = t == .f64;
        const opcode: u8 = switch (o) {
            .fabs => if (wide) 0x99 else 0x8b,
            .fneg => if (wide) 0x9a else 0x8c,
            .fceil => if (wide) 0x9b else 0x8d,
            .ffloor => if (wide) 0x9c else 0x8e,
            .ftrunc => if (wide) 0x9d else 0x8f,
            .fnearest => if (wide) 0x9e else 0x90,
            .fsqrt => if (wide) 0x9f else 0x91,
            else => unreachable,
        };
        try self.code.writeByte(opcode);
    }

    fn emitAddrAndOffset(self: *FuncEmitter, addr: Value) Error!u64 {
        const f = self.f;
        var cur = addr;
        var off: u64 = 0;
        while (true) {
            if (f.op(cur) == .slot_addr) {
                const total = off + self.slot_offsets[f.a(cur)];
                if (self.plan.is_wasm64 or total <= 0xffff_ffff) {
                    try self.localGet(self.sp_local);
                    return total;
                }
                break;
            }
            if (f.op(cur) == .ptr_add and self.stacked[cur]) {
                const rhs = f.b(cur);
                if (f.op(rhs) == .iconst) {
                    const k = f.iconstValue(rhs);
                    if (k <= 0x0100_0000 and (self.plan.is_wasm64 or off + k <= 0xffff_ffff)) {
                        off += k;
                        cur = f.a(cur);
                        continue;
                    }
                }
            }
            if (self.stacked[cur] and (f.op(cur) == .symbol_addr or f.op(cur) == .tls_addr)) {
                const sym = f.a(cur);
                const s = self.plan.m.symbols.items[sym];
                if (!(self.external != null and (s.kind == .absolute or s.def == none)) and (s.kind == .data or s.kind == .tls)) {
                    const base_addr = self.plan.sym_data_addr[sym];
                    if (self.plan.is_wasm64 or base_addr + off <= 0xffff_ffff) {
                        try self.ptrConst(base_addr + off);
                        return 0;
                    }
                }
            }
            break;
        }
        try self.pushValue(cur);
        return off;
    }

    fn emitLoadValue(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const addr = f.a(i);
        const t = f.ty(i);
        const mem_t = f.memoryType(i);
        const flags = f.memFlags(i);
        const access_bytes: u32 = if (mem_t == .ptr) (if (self.plan.is_wasm64) 8 else 4) else mem_t.bytes();
        const mem_off = try self.emitMemoryAddress(addr, access_bytes, flags);
        const align_log2: u32 = @min(flags.align_log2, std.math.log2_int(u32, access_bytes));
        if (t.isVector()) {
            try self.code.writeAll(&.{ 0xfd, 0x00 });
            try binary.writeUleb(&self.code, align_log2);
            try binary.writeUleb(&self.code, mem_off);
            return;
        }
        const opcode: u8 = switch (t) {
            .i32 => switch (mem_t) {
                .i8 => if (flags.sign) 0x2c else 0x2d,
                .i16 => if (flags.sign) 0x2e else 0x2f,
                .i32 => 0x28,
                else => return error.UnsupportedOperation,
            },
            .i64 => switch (mem_t) {
                .i8 => if (flags.sign) 0x30 else 0x31,
                .i16 => if (flags.sign) 0x32 else 0x33,
                .i32 => if (flags.sign) 0x34 else 0x35,
                .i64 => 0x29,
                else => return error.UnsupportedOperation,
            },
            .f32 => 0x2a,
            .f64 => 0x2b,
            .ptr => if (self.plan.is_wasm64) 0x29 else 0x28,
            else => return error.UnsupportedOperation,
        };
        try self.code.writeByte(opcode);
        try binary.writeUleb(&self.code, align_log2);
        try binary.writeUleb(&self.code, mem_off);
    }

    fn emitStore(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const val = f.a(i);
        const addr = f.b(i);
        const vt = f.ty(val);
        const mem_t = f.memoryType(i);
        const flags = f.memFlags(i);
        const access_bytes: u32 = if (mem_t == .ptr) (if (self.plan.is_wasm64) 8 else 4) else mem_t.bytes();
        const mem_off = try self.emitMemoryAddress(addr, access_bytes, flags);
        try self.pushValue(val);
        const align_log2: u32 = @min(flags.align_log2, std.math.log2_int(u32, access_bytes));
        if (vt.isVector()) {
            try self.code.writeAll(&.{ 0xfd, 0x0b });
            try binary.writeUleb(&self.code, align_log2);
            try binary.writeUleb(&self.code, mem_off);
            return;
        }
        const opcode: u8 = switch (vt) {
            .i1, .i32 => switch (mem_t) {
                .i1, .i8 => 0x3a,
                .i16 => 0x3b,
                .i32 => 0x36,
                else => return error.UnsupportedOperation,
            },
            .i64 => switch (mem_t) {
                .i8 => 0x3c,
                .i16 => 0x3d,
                .i32 => 0x3e,
                .i64 => 0x37,
                else => return error.UnsupportedOperation,
            },
            .f32 => 0x38,
            .f64 => 0x39,
            .ptr => if (self.plan.is_wasm64) 0x37 else 0x36,
            else => return error.UnsupportedOperation,
        };
        try self.code.writeByte(opcode);
        try binary.writeUleb(&self.code, align_log2);
        try binary.writeUleb(&self.code, mem_off);
    }

    fn emitAtomicRmw(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const addr = f.a(i);
        const rhs = f.b(i);
        const t = f.ty(i);
        const flags: low.op.RmwFlags = @bitCast(f.aux(i));
        const access_bytes: u32 = t.bytes();
        const align_log2: u32 = std.math.log2_int(u32, access_bytes);

        const load_op: u8, const store_op: u8, const wide: bool = switch (t) {
            .i8 => .{ 0x2d, 0x3a, false },
            .i16 => .{ 0x2f, 0x3b, false },
            .i32 => .{ 0x28, 0x36, false },
            .i64 => .{ 0x29, 0x37, true },
            else => return error.UnsupportedOperation,
        };
        const old_local = self.local_of[i];
        try self.localGet(self.local_of[addr]);
        _ = try self.emitWindowCheck(addr, access_bytes, .{ .align_log2 = @intCast(align_log2) }, 0);
        try self.code.writeByte(load_op);
        try binary.writeUleb(&self.code, align_log2);
        try binary.writeUleb(&self.code, @as(u32, 0));
        try self.localSet(old_local);

        try self.localGet(self.local_of[addr]);
        switch (flags.rmw) {
            .xchg => try self.localGet(self.local_of[rhs]),
            .add, .sub, .@"and", .@"or", .xor => {
                try self.localGet(old_local);
                try self.localGet(self.local_of[rhs]);
                const op_byte: u8 = switch (flags.rmw) {
                    .add => if (wide) 0x7c else 0x6a,
                    .sub => if (wide) 0x7d else 0x6b,
                    .@"and" => if (wide) 0x83 else 0x71,
                    .@"or" => if (wide) 0x84 else 0x72,
                    .xor => if (wide) 0x85 else 0x73,
                    else => unreachable,
                };
                try self.code.writeByte(op_byte);
            },
            else => return error.UnsupportedOperation,
        }
        try self.code.writeByte(store_op);
        try binary.writeUleb(&self.code, align_log2);
        try binary.writeUleb(&self.code, @as(u32, 0));
    }

    fn emitCmpxchg(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const vs = f.operandList(i);
        const addr = vs[0];
        const expected = vs[1];
        const replacement = vs[2];
        const t = f.ty(i);
        const access_bytes: u32 = if (t == .ptr) (if (self.plan.is_wasm64) 8 else 4) else t.bytes();
        const align_log2: u32 = std.math.log2_int(u32, access_bytes);

        const load_op: u8, const store_op: u8, const eq_op: u8, const mask: u32 = switch (t) {
            .i8 => .{ 0x2d, 0x3a, 0x46, 0xff },
            .i16 => .{ 0x2f, 0x3b, 0x46, 0xffff },
            .i32 => .{ 0x28, 0x36, 0x46, 0 },
            .i64 => .{ 0x29, 0x37, 0x51, 0 },
            .ptr => if (self.plan.is_wasm64) .{ 0x29, 0x37, 0x51, 0 } else .{ 0x28, 0x36, 0x46, 0 },
            else => return error.UnsupportedOperation,
        };
        const old_local = self.local_of[i];
        try self.localGet(self.local_of[addr]);
        _ = try self.emitWindowCheck(addr, access_bytes, .{ .align_log2 = @intCast(align_log2) }, 0);
        try self.code.writeByte(load_op);
        try binary.writeUleb(&self.code, align_log2);
        try binary.writeUleb(&self.code, @as(u32, 0));
        try self.localTee(old_local);

        try self.localGet(self.local_of[expected]);
        if (mask != 0) {
            try self.i32Const(mask);
            try self.code.writeByte(0x71);
        }
        try self.code.writeByte(eq_op);
        try self.code.writeAll(&.{ 0x04, binary.empty_block_type });
        try self.localGet(self.local_of[addr]);
        try self.localGet(self.local_of[replacement]);
        try self.code.writeByte(store_op);
        try binary.writeUleb(&self.code, align_log2);
        try binary.writeUleb(&self.code, @as(u32, 0));
        try self.code.writeByte(0x0b);
    }

    fn emitCall(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const op = f.op(i);
        const indirect = op == .call_indirect or op == .tail_call_indirect;
        const tail = op == .tail_call or op == .tail_call_indirect;
        const list = f.operandList(i);
        const args = if (indirect) list[1..] else list;
        const sig_id = f.callSig(self.plan.m, i);
        const results = self.plan.m.sig(sig_id).results;
        const foreign = indirect or self.plan.sym_role[f.callee(i)] != .defined;
        const mask = results.len == 1 and results[0].ty == .i1 and foreign;
        const transfer = tail and self.plan.options.tail_calls and !mask;
        for (args) |arg| try self.pushValue(arg);
        if (indirect or (self.external != null and foreign)) {
            if (indirect) try self.pushValue(list[0]) else try self.emitExternalSymbol(f.callee(i));
            if (self.plan.is_wasm64 and !self.plan.table64) try self.code.writeByte(0xa7);
            try self.code.writeByte(if (transfer) 0x13 else 0x11);
            try binary.writeUleb(&self.code, self.plan.sig_type[sig_id]);
            try self.code.writeByte(0x00);
        } else {
            try self.code.writeByte(if (transfer) 0x12 else 0x10);
            try binary.writeUleb(&self.code, self.plan.sym_func_idx[f.callee(i)]);
        }
        if (transfer) return;
        if (mask) {
            try self.i32Const(1);
            try self.code.writeByte(0x71);
        }
        if (tail) {
            if (!self.use_epilogue) self.trailing_ret_pos = self.code.list.items.len;
            return self.code.writeByte(0x0f);
        }
        if (results.len == 0) return;
        if (results.len == 1) return self.localSetValue(i);
        var k = results.len;
        while (k > 0) {
            k -= 1;
            if (results[k].ty == .i1) {
                try self.i32Const(1);
                try self.code.writeByte(0x71);
            }
            try self.localSet(self.local_of[i + 1 + @as(u32, @intCast(k))]);
        }
    }

    fn emitSplatValue(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const t = f.ty(i);
        try self.pushValue(f.a(i));
        const sub: u32 = switch (t.element()) {
            .i8 => 0x0f,
            .i16 => 0x10,
            .i32 => 0x11,
            .i64 => 0x12,
            .f32 => 0x13,
            .f64 => 0x14,
            else => return error.UnsupportedOperation,
        };
        try self.code.writeByte(0xfd);
        try binary.writeUleb(&self.code, sub);
    }

    fn emitExtractValue(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const vt = f.ty(f.a(i));
        try self.pushValue(f.a(i));
        const sub: u32 = switch (vt.element()) {
            .i8 => 0x16,
            .i16 => 0x19,
            .i32 => 0x1b,
            .i64 => 0x1d,
            .f32 => 0x1f,
            .f64 => 0x21,
            else => return error.UnsupportedOperation,
        };
        try self.code.writeByte(0xfd);
        try binary.writeUleb(&self.code, sub);
        try self.code.writeByte(f.aux(i));
    }

    fn emitInsertValue(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const t = f.ty(i);
        try self.pushValue(f.a(i));
        try self.pushValue(f.b(i));
        const sub: u32 = switch (t.element()) {
            .i8 => 0x17,
            .i16 => 0x1a,
            .i32 => 0x1c,
            .i64 => 0x1e,
            .f32 => 0x20,
            .f64 => 0x22,
            else => return error.UnsupportedOperation,
        };
        try self.code.writeByte(0xfd);
        try binary.writeUleb(&self.code, sub);
        try self.code.writeByte(f.aux(i));
    }

    fn emitShuffleValue(self: *FuncEmitter, i: Value) Error!void {
        const f = self.f;
        const vs = f.operandList(i);
        const t = f.ty(i);
        const elem_bytes = t.element().bytes();
        try self.pushValue(vs[0]);
        try self.pushValue(vs[1]);
        try self.code.writeByte(0xfd);
        try binary.writeUleb(&self.code, 0x0d);
        for (0..t.lanes()) |k| {
            const lane_idx = f.shuffleLane(i, @intCast(k));
            const base_byte = lane_idx * elem_bytes;
            for (0..elem_bytes) |b| try self.code.writeByte(base_byte + @as(u8, @intCast(b)));
        }
    }

    fn localGet(self: *FuncEmitter, idx: u32) Allocator.Error!void {
        if (self.last_set_local == idx and self.last_set_end == self.code.list.items.len) {
            if (self.last_set_single_use) {
                self.code.list.items.len = self.last_set_pos;
                self.elided_local_sets += 1;
            } else {
                self.code.list.items[self.last_set_pos] = 0x22;
            }
            self.resetLastSet();
            return;
        }
        self.resetLastSet();
        try self.code.writeByte(0x20);
        try binary.writeUleb(&self.code, idx);
    }

    fn localSet(self: *FuncEmitter, idx: u32) Allocator.Error!void {
        const pos = self.code.list.items.len;
        try self.code.writeByte(0x21);
        try binary.writeUleb(&self.code, idx);
        self.last_set_pos = pos;
        self.last_set_end = self.code.list.items.len;
        self.last_set_local = idx;
        self.last_set_single_use = false;
    }

    fn localSetValue(self: *FuncEmitter, i: Value) Allocator.Error!void {
        try self.localSet(self.local_of[i]);
        self.last_set_single_use = self.single_use_ssa[i];
    }

    fn localTee(self: *FuncEmitter, idx: u32) Allocator.Error!void {
        self.resetLastSet();
        try self.code.writeByte(0x22);
        try binary.writeUleb(&self.code, idx);
    }

    fn compactUnusedLocals(self: *FuncEmitter, n_params: u32) Error!void {
        var total_locals: u32 = n_params;
        for (self.local_runs.items) |run| total_locals += run.count;
        if (total_locals <= n_params) return;

        const used = try self.gpa.alloc(bool, total_locals);
        defer self.gpa.free(used);
        @memset(used, false);
        @memset(used[0..n_params], true);

        const bytes = self.code.list.items;
        var pos: usize = 0;
        while (pos < bytes.len) {
            const op = bytes[pos];
            pos += 1;
            switch (op) {
                0x20, 0x21, 0x22 => {
                    const idx = readUlebSlice(bytes, &pos) orelse return;
                    if (idx < used.len) used[@intCast(idx)] = true;
                },
                else => if (!skipWasmImmediates(bytes, op, &pos)) return,
            }
        }

        var any_unused = false;
        for (used[n_params..]) |u| {
            if (!u) {
                any_unused = true;
                break;
            }
        }
        if (!any_unused) return;

        const local_types = try self.gpa.alloc(ValueType, total_locals - n_params);
        defer self.gpa.free(local_types);
        var cursor: usize = 0;
        for (self.local_runs.items) |run| {
            for (0..run.count) |_| {
                local_types[cursor] = run.ty;
                cursor += 1;
            }
        }

        const remap = try self.gpa.alloc(u32, total_locals);
        defer self.gpa.free(remap);
        for (0..n_params) |k| remap[k] = @intCast(k);

        self.local_runs.clearRetainingCapacity();
        var next_idx: u32 = n_params;
        for (0..local_types.len) |k| {
            const old_idx = n_params + @as(u32, @intCast(k));
            if (!used[old_idx]) {
                remap[old_idx] = none;
                continue;
            }
            const ty = local_types[k];
            remap[old_idx] = next_idx;
            next_idx += 1;
            if (self.local_runs.items.len != 0 and self.local_runs.items[self.local_runs.items.len - 1].ty == ty) {
                self.local_runs.items[self.local_runs.items.len - 1].count += 1;
            } else {
                try self.local_runs.append(self.gpa, .{ .count = 1, .ty = ty });
            }
        }

        var out: Bytes = .{ .gpa = self.gpa };
        errdefer out.deinit();
        try out.list.ensureTotalCapacity(self.gpa, bytes.len);
        pos = 0;
        var copied: usize = 0;
        while (pos < bytes.len) {
            const op = bytes[pos];
            pos += 1;
            switch (op) {
                0x20, 0x21, 0x22 => {
                    const imm_start = pos;
                    const idx = readUlebSlice(bytes, &pos) orelse return;
                    try out.writeAll(bytes[copied..imm_start]);
                    try binary.writeUleb(&out, remap[@intCast(idx)]);
                    copied = pos;
                },
                else => if (!skipWasmImmediates(bytes, op, &pos)) return,
            }
        }
        try out.writeAll(bytes[copied..]);
        self.code.deinit();
        self.code = out;
    }

    fn globalGet(self: *FuncEmitter, idx: u32) Allocator.Error!void {
        try self.code.writeByte(0x23);
        try binary.writeUleb(&self.code, idx);
    }

    fn globalSet(self: *FuncEmitter, idx: u32) Allocator.Error!void {
        try self.code.writeByte(0x24);
        try binary.writeUleb(&self.code, idx);
    }

    fn i32Const(self: *FuncEmitter, bits: u32) Allocator.Error!void {
        try self.code.writeByte(0x41);
        try binary.writeSleb(&self.code, @as(i32, @bitCast(bits)));
    }

    fn i64Const(self: *FuncEmitter, bits: u64) Allocator.Error!void {
        try self.code.writeByte(0x42);
        try binary.writeSleb(&self.code, @bitCast(bits));
    }

    fn ptrConst(self: *FuncEmitter, value: u64) Allocator.Error!void {
        if (self.plan.is_wasm64) {
            try self.i64Const(value);
        } else {
            try self.i32Const(@truncate(value));
        }
    }
};

fn invertIntCond(c: low.op.IntCond) low.op.IntCond {
    return switch (c) {
        .eq => .ne,
        .ne => .eq,
        .slt => .sge,
        .sge => .slt,
        .sgt => .sle,
        .sle => .sgt,
        .ult => .uge,
        .uge => .ult,
        .ugt => .ule,
        .ule => .ugt,
    };
}

fn isCanonicalBool(f: *const Function, v: Value) bool {
    const entry = f.blocks[0];
    if (v >= entry.first and v < entry.first + entry.params) return f.ty(v) == .i1;
    return switch (f.op(v)) {
        .icmp, .fcmp, .uaddo, .saddo, .usubo, .ssubo => true,
        .call, .call_indirect, .trunc => f.ty(v) == .i1,
        .iconst => f.ty(v) == .i1 and f.iconstValue(v) <= 1,
        else => false,
    };
}

fn simdIcmpOpcode(vt: Type, c: low.op.IntCond) Error!u32 {
    return switch (vt.element()) {
        .i8 => switch (c) {
            .eq => 0x23,
            .ne => 0x24,
            .slt => 0x25,
            .sgt => 0x27,
            .sle => 0x29,
            .sge => 0x2b,
            else => error.UnsupportedOperation,
        },
        .i16 => switch (c) {
            .eq => 0x2d,
            .ne => 0x2e,
            .slt => 0x2f,
            .sgt => 0x31,
            .sle => 0x33,
            .sge => 0x35,
            else => error.UnsupportedOperation,
        },
        .i32 => switch (c) {
            .eq => 0x37,
            .ne => 0x38,
            .slt => 0x39,
            .sgt => 0x3b,
            .sle => 0x3d,
            .sge => 0x3f,
            else => error.UnsupportedOperation,
        },
        .i64 => switch (c) {
            .eq => 0xd6,
            .ne => 0xd7,
            .slt => 0xd8,
            .sgt => 0xd9,
            .sle => 0xda,
            .sge => 0xdb,
            else => error.UnsupportedOperation,
        },
        else => error.UnsupportedOperation,
    };
}

fn simdFcmpOpcode(vt: Type, c: low.op.FloatCond) Error!u32 {
    return switch (vt.element()) {
        .f32 => switch (c) {
            .oeq => 0x41,
            .une => 0x42,
            .olt => 0x43,
            .ogt => 0x44,
            .ole => 0x45,
            .oge => 0x46,
            else => error.UnsupportedOperation,
        },
        .f64 => switch (c) {
            .oeq => 0x47,
            .une => 0x48,
            .olt => 0x49,
            .ogt => 0x4a,
            .ole => 0x4b,
            .oge => 0x4c,
            else => error.UnsupportedOperation,
        },
        else => error.UnsupportedOperation,
    };
}

fn readUlebSlice(bytes: []const u8, pos: *usize) ?u32 {
    var result: u32 = 0;
    var shift: u6 = 0;
    while (pos.* < bytes.len) {
        const b = bytes[pos.*];
        pos.* += 1;
        if (shift < 32) {
            result |= @as(u32, b & 0x7f) << @intCast(shift);
        }
        if ((b & 0x80) == 0) return result;
        shift += 7;
        if (shift >= 35) return null;
    }
    return null;
}

fn skipLebSlice(bytes: []const u8, pos: *usize) bool {
    var n: usize = 0;
    while (pos.* < bytes.len and n < 10) : (n += 1) {
        const b = bytes[pos.*];
        pos.* += 1;
        if ((b & 0x80) == 0) return true;
    }
    return false;
}

fn skipWasmImmediates(bytes: []const u8, op: u8, pos: *usize) bool {
    switch (op) {
        0x00, 0x01, 0x05, 0x0b, 0x0f, 0x1a, 0x1b, 0x45...0xc4 => return true,
        0x02, 0x03, 0x04, 0x0c, 0x0d, 0x10, 0x12, 0x20...0x24, 0x41, 0x42 => return skipLebSlice(bytes, pos),
        0x0e => {
            const count = readUlebSlice(bytes, pos) orelse return false;
            var k: u32 = 0;
            while (k <= count) : (k += 1) {
                if (!skipLebSlice(bytes, pos)) return false;
            }
            return true;
        },
        0x11, 0x13, 0x28...0x3e => {
            if (!skipLebSlice(bytes, pos)) return false;
            return skipLebSlice(bytes, pos);
        },
        0x3f, 0x40 => {
            if (pos.* + 1 > bytes.len) return false;
            pos.* += 1;
            return true;
        },
        0x43 => {
            if (pos.* + 4 > bytes.len) return false;
            pos.* += 4;
            return true;
        },
        0x44 => {
            if (pos.* + 8 > bytes.len) return false;
            pos.* += 8;
            return true;
        },
        0xfc => {
            const sub = readUlebSlice(bytes, pos) orelse return false;
            return switch (sub) {
                0...7 => true,
                8, 10 => skipLebSlice(bytes, pos) and skipLebSlice(bytes, pos),
                9, 11 => skipLebSlice(bytes, pos),
                else => false,
            };
        },
        0xfd => {
            const sub = readUlebSlice(bytes, pos) orelse return false;
            return switch (sub) {
                0...11, 92...93 => skipLebSlice(bytes, pos) and skipLebSlice(bytes, pos),
                12, 13 => blk: {
                    if (pos.* + 16 > bytes.len) break :blk false;
                    pos.* += 16;
                    break :blk true;
                },
                21...34 => blk: {
                    if (pos.* + 1 > bytes.len) break :blk false;
                    pos.* += 1;
                    break :blk true;
                },
                84...91 => blk: {
                    if (!skipLebSlice(bytes, pos) or !skipLebSlice(bytes, pos)) break :blk false;
                    if (pos.* + 1 > bytes.len) break :blk false;
                    pos.* += 1;
                    break :blk true;
                },
                else => true,
            };
        },
        0xfe => {
            const sub = readUlebSlice(bytes, pos) orelse return false;
            if (sub == 3) {
                if (pos.* + 1 > bytes.len) return false;
                pos.* += 1;
                return true;
            }
            return skipLebSlice(bytes, pos) and skipLebSlice(bytes, pos);
        },
        else => return false,
    }
}

fn rewriteCallIndices(gpa: Allocator, bytes: []const u8, func_map: []const u32) Error![]u8 {
    var out: Bytes = .{ .gpa = gpa };
    errdefer out.deinit();
    try out.list.ensureTotalCapacity(gpa, bytes.len);
    var pos: usize = 0;
    var copied: usize = 0;
    while (pos < bytes.len) {
        const op = bytes[pos];
        pos += 1;
        if (op == 0x10 or op == 0x12) {
            const imm_start = pos;
            const old_idx = readUlebSlice(bytes, &pos) orelse return error.CodeGenFailed;
            if (old_idx >= func_map.len) return error.CodeGenFailed;
            const new_idx = func_map[old_idx];
            if (new_idx != old_idx) {
                try out.writeAll(bytes[copied..imm_start]);
                try binary.writeUleb(&out, new_idx);
                copied = pos;
            }
        } else if (!skipWasmImmediates(bytes, op, &pos)) {
            return error.CodeGenFailed;
        }
    }
    try out.writeAll(bytes[copied..]);
    return out.list.toOwnedSlice(gpa);
}

pub fn emitLegalized(gpa: Allocator, m: *const Module, options: Options) Error![]u8 {
    var local_stats: Stats = .{};
    const stats = options.stats orelse &local_stats;
    const saved_red = stats.reducible;
    stats.* = .{ .reducible = saved_red };

    var plan = try ModulePlan.init(gpa, m, options);
    defer plan.deinit();

    const CompiledBody = struct {
        type_idx: u32 = 0,
        locals: []LocalRun = &.{},
        code: []u8 = &.{},
    };
    const compiled = try gpa.alloc(CompiledBody, plan.defined_syms.items.len);
    for (compiled) |*cb| cb.* = .{};
    defer {
        for (compiled) |cb| {
            if (cb.locals.len != 0) gpa.free(cb.locals);
            if (cb.code.len != 0) gpa.free(cb.code);
        }
        gpa.free(compiled);
    }

    if (plan.defined_syms.items.len != 0) {
        var fact_checker = low.fact.Checker.init(gpa);
        defer fact_checker.deinit();
        const need_facts = options.window != null or options.wasm32_address_guard;
        for (plan.defined_syms.items, 0..) |sym, idx| {
            const f = &m.bodies.items[m.symbols.items[sym].def];
            if (need_facts) {
                _ = try fact_checker.function(m, f);
            }
            const known: []const ?low.Fact = if (need_facts) fact_checker.known.items else &.{};
            var fe = try FuncEmitter.init(gpa, &plan, f, known, stats);
            defer fe.deinit();
            try fe.emit();
            compiled[idx] = .{
                .type_idx = plan.sig_type[m.symbols.items[sym].sig],
                .locals = try fe.local_runs.toOwnedSlice(gpa),
                .code = try fe.code.list.toOwnedSlice(gpa),
            };
        }
    }

    var kept_defined: usize = plan.defined_syms.items.len;
    if (options.optimize and kept_defined > 1) {
        const BodyContext = struct {
            bodies: []const CompiledBody,

            pub fn hash(ctx: @This(), idx: u32) u64 {
                const cb = ctx.bodies[idx];
                var h = std.hash.Wyhash.init(cb.type_idx);
                var len_buf: [8]u8 = undefined;
                std.mem.writeInt(u64, &len_buf, cb.locals.len, .little);
                h.update(&len_buf);
                for (cb.locals) |run| {
                    var rbuf: [5]u8 = undefined;
                    std.mem.writeInt(u32, rbuf[0..4], run.count, .little);
                    rbuf[4] = @backingInt(run.ty);
                    h.update(&rbuf);
                }
                h.update(cb.code);
                return h.final();
            }

            pub fn eql(ctx: @This(), a: u32, b: u32) bool {
                const ca = ctx.bodies[a];
                const cb = ctx.bodies[b];
                if (ca.type_idx != cb.type_idx or ca.locals.len != cb.locals.len or ca.code.len != cb.code.len) return false;
                for (ca.locals, cb.locals) |la, lb| {
                    if (la.count != lb.count or la.ty != lb.ty) return false;
                }
                return std.mem.eql(u8, ca.code, cb.code);
            }
        };

        const n_imp: usize = plan.num_func_imports;
        const n_tail: usize = plan.synth_list.items.len + (if (options.window != null) @as(usize, 2) else 0);
        const canon_def = try gpa.alloc(u32, kept_defined);
        defer gpa.free(canon_def);
        const new_def_idx = try gpa.alloc(u32, kept_defined);
        defer gpa.free(new_def_idx);
        const old_to_new = try gpa.alloc(u32, n_imp + kept_defined + n_tail);
        defer gpa.free(old_to_new);
        var seen: std.HashMapUnmanaged(u32, void, BodyContext, std.hash_map.default_max_load_percentage) = .empty;
        defer seen.deinit(gpa);

        var pass: u32 = 0;
        while (pass < 4) : (pass += 1) {
            seen.clearRetainingCapacity();
            const ctx: BodyContext = .{ .bodies = compiled[0..kept_defined] };
            var merged: usize = 0;
            for (0..kept_defined) |i| {
                const gop = try seen.getOrPutContext(gpa, @intCast(i), ctx);
                if (gop.found_existing) {
                    canon_def[i] = gop.key_ptr.*;
                    merged += 1;
                } else {
                    gop.key_ptr.* = @intCast(i);
                    canon_def[i] = @intCast(i);
                }
            }
            if (merged == 0) break;

            const total_before = n_imp + kept_defined + n_tail;
            for (0..n_imp) |k| old_to_new[k] = @intCast(k);
            var next_def: u32 = 0;
            for (0..kept_defined) |i| {
                if (canon_def[i] == i) {
                    new_def_idx[i] = next_def;
                    next_def += 1;
                }
                old_to_new[n_imp + i] = @intCast(n_imp + new_def_idx[canon_def[i]]);
            }
            for (0..n_tail) |t| {
                old_to_new[n_imp + kept_defined + t] = @intCast(n_imp + next_def + t);
            }

            const map_slice = old_to_new[0..total_before];
            for (plan.sym_func_idx) |*fidx| {
                if (fidx.* != none) fidx.* = map_slice[fidx.*];
            }
            for (plan.table_funcs.items) |*fidx| fidx.* = map_slice[fidx.*];
            for (plan.synth_list.items) |*sb| sb.func_idx = map_slice[sb.func_idx];
            if (plan.window_aligned_func != none) plan.window_aligned_func = map_slice[plan.window_aligned_func];
            if (plan.window_range_func != none) plan.window_range_func = map_slice[plan.window_range_func];

            var write_idx: usize = 0;
            for (0..kept_defined) |i| {
                if (canon_def[i] == i) {
                    const rewritten = try rewriteCallIndices(gpa, compiled[i].code, map_slice);
                    gpa.free(compiled[i].code);
                    compiled[i].code = rewritten;
                    if (write_idx != i) {
                        compiled[write_idx] = compiled[i];
                        compiled[i] = .{};
                    }
                    write_idx += 1;
                } else {
                    if (compiled[i].locals.len != 0) gpa.free(compiled[i].locals);
                    if (compiled[i].code.len != 0) gpa.free(compiled[i].code);
                    compiled[i] = .{};
                }
            }
            kept_defined = write_idx;
        }
    }

    var out: Bytes = .{ .gpa = gpa };
    errdefer out.deinit();
    var sec: Bytes = .{ .gpa = gpa };
    defer sec.deinit();

    try binary.writeHeader(&out);

    if (plan.types.items.len != 0) {
        try binary.writeUleb(&sec, plan.types.items.len);
        for (plan.types.items) |ft| {
            try sec.writeByte(0x60);
            try binary.writeUleb(&sec, ft.params.len);
            for (ft.params) |p| try binary.writeValueType(&sec, p);
            try binary.writeUleb(&sec, ft.results.len);
            for (ft.results) |r| try binary.writeValueType(&sec, r);
        }
        try sec.emitSection(&out, .type);
    }

    if (plan.imports.items.len != 0) {
        try binary.writeUleb(&sec, plan.imports.items.len);
        for (plan.imports.items) |imp| {
            try binary.writeName(&sec, imp.module_name);
            try binary.writeName(&sec, imp.field_name);
            try sec.writeByte(@backingInt(imp.kind));
            switch (imp.kind) {
                .function => try binary.writeUleb(&sec, imp.type_idx),
                .table => {
                    try sec.writeByte(0x70);
                    try sec.writeByte(if (imp.wide) 0x04 else 0x00);
                    try binary.writeUleb(&sec, @as(u32, 0));
                },
                .memory => {
                    const flags: u8 = (@as(u8, @intFromBool(imp.wide)) << 2) | @intFromBool(imp.mem_max != null);
                    try sec.writeByte(flags);
                    try binary.writeUleb(&sec, imp.mem_min);
                    if (imp.mem_max) |max| try binary.writeUleb(&sec, max);
                },
                .global => {
                    try binary.writeValueType(&sec, imp.val_type);
                    try sec.writeByte(@intFromBool(imp.mutable));
                },
            }
        }
        try sec.emitSection(&out, .import);
    }

    const total_defined = kept_defined + plan.synth_list.items.len + (if (options.window != null) @as(usize, 2) else 0);
    if (total_defined != 0) {
        try binary.writeUleb(&sec, total_defined);
        for (compiled[0..kept_defined]) |cb| {
            try binary.writeUleb(&sec, cb.type_idx);
        }
        for (plan.synth_list.items) |sb| {
            try binary.writeUleb(&sec, sb.type_idx);
        }
        if (options.window != null) {
            try binary.writeUleb(&sec, plan.window_aligned_type);
            try binary.writeUleb(&sec, plan.window_range_type);
        }
        try sec.emitSection(&out, .function);
    }

    const define_table = plan.needs_table and !(options.window != null and options.window.?.import_table);
    if (define_table) {
        try binary.writeUleb(&sec, @as(u32, 1));
        try sec.writeByte(0x70);
        const min_len: u64 = 1 + plan.table_funcs.items.len;
        const has_max = options.export_table and !options.growable_table;
        const table_flags: u8 = (@as(u8, @intFromBool(plan.table64)) << 2) | @intFromBool(has_max);
        try sec.writeByte(table_flags);
        try binary.writeUleb(&sec, min_len);
        if (has_max) try binary.writeUleb(&sec, min_len);
        try sec.emitSection(&out, .table);
    }

    if (plan.needs_memory and options.memory_import == null and options.import_memory == null) {
        try binary.writeUleb(&sec, @as(u32, 1));
        const max_pages: ?u64 = if (options.max_memory) |mm|
            @max(plan.memory_pages, std.math.divCeil(u64, mm, 65536) catch return error.CapacityOverflow)
        else
            null;
        const mem_flags: u8 = (@as(u8, @intFromBool(plan.is_wasm64)) << 2) | @intFromBool(max_pages != null);
        try sec.writeByte(mem_flags);
        try binary.writeUleb(&sec, plan.memory_pages);
        if (max_pages) |mp| try binary.writeUleb(&sec, mp);
        try sec.emitSection(&out, .memory);
    }

    const num_defined_globals: u32 = @as(u32, @intFromBool(plan.data_end_global != none)) + @as(u32, @intFromBool(plan.stack_global != none)) + @as(u32, @intCast(plan.data_exports.items.len));
    if (num_defined_globals != 0) {
        try binary.writeUleb(&sec, num_defined_globals);
        if (plan.data_end_global != none) {
            try binary.writeValueType(&sec, plan.ptr_type);
            try sec.writeByte(0x00);
            try writePtrConstExpr(&sec, plan.is_wasm64, plan.data_end);
        }
        if (plan.stack_global != none) {
            try binary.writeValueType(&sec, plan.ptr_type);
            try sec.writeByte(0x01);
            try writePtrConstExpr(&sec, plan.is_wasm64, plan.stack_top);
        }
        for (plan.data_exports.items) |de| {
            try binary.writeValueType(&sec, plan.ptr_type);
            try sec.writeByte(0x00);
            try writePtrConstExpr(&sec, plan.is_wasm64, plan.sym_data_addr[de.sym]);
        }
        try sec.emitSection(&out, .global);
    }

    try emitExportSection(&sec, &out, &plan, stats);

    if (plan.table_funcs.items.len != 0) {
        try binary.writeUleb(&sec, @as(u32, 1));
        try sec.writeByte(0x00);
        try writePtrConstExpr(&sec, plan.table64, 1);
        try binary.writeUleb(&sec, plan.table_funcs.items.len);
        for (plan.table_funcs.items) |fidx| try binary.writeUleb(&sec, fidx);
        try sec.emitSection(&out, .element);
    }

    if (total_defined != 0) {
        var body: Bytes = .{ .gpa = gpa };
        defer body.deinit();
        try binary.writeUleb(&sec, total_defined);

        for (compiled[0..kept_defined]) |cb| {
            body.list.clearRetainingCapacity();
            try binary.writeUleb(&body, cb.locals.len);
            for (cb.locals) |run| {
                try binary.writeUleb(&body, run.count);
                try binary.writeValueType(&body, run.ty);
            }
            try body.writeAll(cb.code);
            try body.writeByte(0x0b);

            try binary.writeUleb(&sec, body.list.items.len);
            try sec.writeAll(body.list.items);
        }

        for (plan.synth_list.items) |sb| {
            body.list.clearRetainingCapacity();
            try binary.writeUleb(&body, @as(u32, 0));
            const wide = plan.types.items[sb.type_idx].params[2] == .i64;
            try body.writeAll(&.{ 0x20, 0x02 });
            if (wide) try body.writeAll(&.{ 0x42, 0x00, 0x52 });
            try body.writeAll(&.{ 0x04, binary.empty_block_type, 0x20, 0x00, 0x20, 0x01, 0x20, 0x02 });
            if (wide and !plan.is_wasm64) try body.writeByte(0xa7);
            switch (sb.kind) {
                .memmove => try body.writeAll(&.{ 0xfc, 0x0a, 0x00, 0x00 }),
                .memset => try body.writeAll(&.{ 0xfc, 0x0b, 0x00 }),
            }
            try body.writeAll(&.{ 0x0b, 0x20, 0x00, 0x0b });
            try binary.writeUleb(&sec, body.list.items.len);
            try sec.writeAll(body.list.items);
        }

        if (options.window) |w| {
            const wg = plan.window_globals.?;
            var hint_sec: Bytes = .{ .gpa = gpa };
            defer hint_sec.deinit();
            try binary.writeName(&hint_sec, "metadata.code.branch_hint");
            try binary.writeUleb(&hint_sec, @as(u32, 2));
            for ([_]bool{ true, false }) |aligned| {
                body.list.clearRetainingCapacity();
                try binary.writeUleb(&body, @as(u32, 1));
                try binary.writeUleb(&body, @as(u32, 1));
                try binary.writeValueType(&body, .i64);
                const code_start: u32 = @intCast(body.list.items.len);
                var hints: std.ArrayList(BranchHint) = .empty;
                defer hints.deinit(gpa);
                var helper_code: std.ArrayList(u8) = .empty;
                defer helper_code.deinit(gpa);
                try window_mod.emitHelperWithHints(
                    gpa,
                    &helper_code,
                    &hints,
                    w.shift,
                    wg,
                    if (aligned) plan.window_one_type else plan.window_two_type,
                    aligned,
                    plan.is_wasm64,
                    plan.table64,
                );
                try body.writeAll(helper_code.items);
                try body.writeByte(0x0b);
                try binary.writeUleb(&sec, body.list.items.len);
                try sec.writeAll(body.list.items);
                try binary.writeUleb(&hint_sec, if (aligned) plan.window_aligned_func else plan.window_range_func);
                try binary.writeUleb(&hint_sec, hints.items.len);
                for (hints.items) |hint| {
                    try binary.writeUleb(&hint_sec, code_start + hint.offset);
                    try hint_sec.writeAll(&.{ 0x01, @intFromBool(hint.likely) });
                }
            }
            try hint_sec.emitSection(&out, .custom);
        }
        try sec.emitSection(&out, .code);
    }

    if (plan.initialized_end > plan.data_base) {
        const seg_len: usize = @intCast(plan.initialized_end - plan.data_base);
        const seg_bytes = try gpa.alloc(u8, seg_len);
        defer gpa.free(seg_bytes);
        @memset(seg_bytes, 0);

        for (m.symbols.items, 0..) |s, k| {
            if (!plan.live[k]) continue;
            if ((s.kind != .data and s.kind != .tls) or s.def == none) continue;
            if (plan.sym_data_canon[k] != k) continue;
            const d = m.data.items[s.def];
            if (ModulePlan.isZeroData(d)) continue;
            const rel_start: usize = @intCast(plan.sym_data_addr[k] - plan.data_base);
            @memcpy(seg_bytes[rel_start..][0..d.bytes.len], d.bytes);
            for (d.relocs) |rel| {
                const target_s = m.symbols.items[rel.symbol];
                const base_addr: u64 = switch (target_s.kind) {
                    .function => plan.sym_table_slot[rel.symbol],
                    .data, .tls => plan.sym_data_addr[rel.symbol],
                    .absolute => return error.UnsupportedOperation,
                };
                const patched: u64 = @bitCast(@as(i64, @bitCast(base_addr)) +% rel.addend);
                const off = rel_start + rel.offset;
                if (plan.is_wasm64) {
                    std.mem.writeInt(u64, seg_bytes[off..][0..8], patched, .little);
                } else {
                    std.mem.writeInt(u32, seg_bytes[off..][0..4], @truncate(patched), .little);
                }
            }
        }

        const DataSpan = struct { start: usize, end: usize };
        var spans: std.ArrayList(DataSpan) = .empty;
        defer spans.deinit(gpa);
        if (options.memory_import == null) {
            var min_zero_run: usize = 16;
            while (true) {
                spans.clearRetainingCapacity();
                var pos: usize = 0;
                while (pos < seg_len) {
                    while (pos < seg_len and seg_bytes[pos] == 0) : (pos += 1) {}
                    if (pos >= seg_len) break;
                    const span_start = pos;
                    var span_end = pos;
                    while (pos < seg_len) {
                        if (seg_bytes[pos] != 0) {
                            pos += 1;
                            span_end = pos;
                            continue;
                        }
                        const zero_start = pos;
                        while (pos < seg_len and seg_bytes[pos] == 0) : (pos += 1) {}
                        if (pos == seg_len or pos - zero_start >= min_zero_run) break;
                    }
                    try spans.append(gpa, .{ .start = span_start, .end = span_end });
                }
                if (spans.items.len <= 2048 or min_zero_run >= seg_len) break;
                min_zero_run *= 2;
            }
        } else {
            try spans.append(gpa, .{ .start = 0, .end = seg_len });
        }

        if (spans.items.len != 0) {
            try binary.writeUleb(&sec, spans.items.len);
            for (spans.items) |sp| {
                try sec.writeByte(0x00);
                try writePtrConstExpr(&sec, plan.is_wasm64, plan.data_base + sp.start);
                try binary.writeUleb(&sec, sp.end - sp.start);
                try sec.writeAll(seg_bytes[sp.start..sp.end]);
            }
            try sec.emitSection(&out, .data);
        }
    }

    if (options.function_names) try emitNameSection(&sec, &out, &plan);

    stats.functions = @intCast(kept_defined);
    stats.imports = @intCast(plan.imports.items.len);
    stats.table_entries = @intCast(plan.table_funcs.items.len);
    return out.list.toOwnedSlice(gpa);
}

fn emitNameSection(sec: *Bytes, out: *Bytes, plan: *const ModulePlan) Allocator.Error!void {
    const m = plan.m;
    const Named = struct {
        index: u32,
        name: []const u8,

        fn before(_: void, a: @This(), b: @This()) bool {
            return a.index < b.index;
        }
    };
    var named: std.ArrayList(Named) = .empty;
    defer named.deinit(plan.gpa);
    for (m.symbols.items, 0..) |s, k| {
        if (s.kind != .function) continue;
        switch (plan.sym_role[k]) {
            .none => continue,
            else => {},
        }
        if (plan.sym_func_idx[k] == none) continue;
        try named.append(plan.gpa, .{ .index = plan.sym_func_idx[k], .name = s.name });
    }
    std.mem.sort(Named, named.items, {}, Named.before);
    var functions: Bytes = .{ .gpa = plan.gpa };
    defer functions.deinit();
    var count: usize = 0;
    var last: ?u32 = null;
    for (named.items) |entry| {
        if (last == entry.index) continue;
        last = entry.index;
        count += 1;
    }
    try binary.writeUleb(&functions, count);
    last = null;
    for (named.items) |entry| {
        if (last == entry.index) continue;
        last = entry.index;
        try binary.writeUleb(&functions, entry.index);
        try binary.writeName(&functions, entry.name);
    }
    try binary.writeName(sec, "name");
    try sec.writeByte(1);
    try binary.writeUleb(sec, functions.list.items.len);
    try sec.writeAll(functions.list.items);
    try sec.emitSection(out, .custom);
}

fn writePtrConstExpr(out: *Bytes, wide: bool, value: u64) Allocator.Error!void {
    if (wide) {
        try out.writeByte(0x42);
        try binary.writeSleb(out, @bitCast(value));
    } else {
        try out.writeByte(0x41);
        try binary.writeSleb(out, @as(i32, @bitCast(@as(u32, @truncate(value)))));
    }
    try out.writeByte(0x0b);
}

fn emitExportSection(sec: *Bytes, out: *Bytes, plan: *const ModulePlan, stats: *Stats) Error!void {
    const m = plan.m;
    const export_mem = plan.needs_memory and plan.options.export_memory;
    const export_data_end = plan.data_end_global != none;
    const define_table = plan.needs_table and !(plan.options.window != null and plan.options.window.?.import_table);
    const export_table = define_table and plan.options.export_table;
    const export_sp = plan.stack_global != none and plan.options.export_stack_pointer;
    var count: u32 = @as(u32, @intFromBool(export_mem)) + @as(u32, @intFromBool(export_data_end)) + @as(u32, @intFromBool(export_table)) + @as(u32, @intFromBool(export_sp)) + @as(u32, @intCast(plan.data_exports.items.len));
    for (plan.defined_syms.items) |sym| {
        if (!plan.shouldExport(sym)) continue;
        const name = m.symbols.items[sym].name;
        if (export_mem and std.mem.eql(u8, name, "memory")) return error.CodeGenFailed;
        if (export_data_end and std.mem.eql(u8, name, "__data_end")) return error.CodeGenFailed;
        if (export_table and std.mem.eql(u8, name, "__indirect_function_table")) return error.CodeGenFailed;
        if (export_sp and std.mem.eql(u8, name, "__stack_pointer")) return error.CodeGenFailed;
        count += 1;
    }
    stats.exports = count;
    if (count == 0) return;

    try binary.writeUleb(sec, count);
    for (plan.defined_syms.items) |sym| {
        if (!plan.shouldExport(sym)) continue;
        try binary.writeName(sec, m.symbols.items[sym].name);
        try sec.writeByte(@backingInt(binary.ExternalKind.function));
        try binary.writeUleb(sec, plan.sym_func_idx[sym]);
    }
    if (export_mem) {
        try binary.writeName(sec, "memory");
        try sec.writeByte(@backingInt(binary.ExternalKind.memory));
        try binary.writeUleb(sec, @as(u32, 0));
    }
    if (export_table) {
        try binary.writeName(sec, "__indirect_function_table");
        try sec.writeByte(@backingInt(binary.ExternalKind.table));
        try binary.writeUleb(sec, @as(u32, 0));
    }
    if (export_data_end) {
        try binary.writeName(sec, "__data_end");
        try sec.writeByte(@backingInt(binary.ExternalKind.global));
        try binary.writeUleb(sec, plan.data_end_global);
    }
    if (export_sp) {
        try binary.writeName(sec, "__stack_pointer");
        try sec.writeByte(@backingInt(binary.ExternalKind.global));
        try binary.writeUleb(sec, plan.stack_global);
    }
    for (plan.data_exports.items) |de| {
        try binary.writeName(sec, m.symbols.items[de.sym].name);
        try sec.writeByte(@backingInt(binary.ExternalKind.global));
        try binary.writeUleb(sec, de.global_idx);
    }
    try sec.emitSection(out, .export_);
}

pub fn compileFunctions(gpa: Allocator, m: *const Module, host: ExternalHost, stats_opt: ?*Stats) Error!CompiledFunctions {
    const target = legalTarget(host.arch, false);
    var legal_mod = try Module.init(gpa);
    defer legal_mod.deinit();
    switch (try low.legalize.module(gpa, target, m, &legal_mod)) {
        .legalized => {},
        .refused => return error.CodeGenFailed,
    }
    var red_report: low.reducible.Report = .{};
    try low.reducible.module(gpa, &legal_mod, .{}, &red_report);
    var local_stats: Stats = .{};
    const stats = stats_opt orelse &local_stats;
    stats.* = .{ .reducible = red_report };

    const is_wasm64 = host.arch == .wasm64;
    const table64 = if (host.window) |w| w.table64 else true;
    const n_syms = legal_mod.symbols.items.len;
    const n_sigs = legal_mod.signatures.items.len;
    var plan: ModulePlan = .{
        .gpa = gpa,
        .arena_state = alloc_arena.Arena.init(gpa),
        .m = &legal_mod,
        .options = .{ .arch = host.arch, .window = host.window, .tail_calls = host.tail_calls },
        .ptr_type = if (is_wasm64) .i64 else .i32,
        .is_wasm64 = is_wasm64,
        .table64 = table64,
        .sig_type = try gpa.alloc(u32, n_sigs),
        .sym_role = try gpa.alloc(FunctionRole, n_syms),
        .sym_func_idx = try gpa.alloc(u32, n_syms),
        .sym_data_addr = try gpa.alloc(u64, n_syms),
        .sym_data_canon = &.{},
        .sym_table_slot = try gpa.alloc(u32, n_syms),
        .stack_global = host.stack_global,
        .window_globals = host.window_globals,
    };
    defer plan.deinit();
    @memset(plan.sig_type, none);
    @memset(plan.sym_role, .none);
    @memset(plan.sym_func_idx, none);
    @memset(plan.sym_data_addr, 0);
    @memset(plan.sym_table_slot, 0);

    var next_func_idx: u32 = 0;
    for (legal_mod.symbols.items, 0..) |s, k| {
        if (s.kind != .function or s.def == none) continue;
        plan.sym_role[k] = .defined;
        _ = try plan.internSig(s.sig);
        plan.sym_func_idx[k] = next_func_idx;
        try plan.defined_syms.append(gpa, @intCast(k));
        next_func_idx += 1;
        const f = &legal_mod.bodies.items[s.def];
        for (0..f.instCount()) |ii| {
            const inst_id: Value = @intCast(ii);
            const o = f.op(inst_id);
            if (!o.isCore()) return error.UnsupportedOperation;
            switch (o) {
                .call, .call_indirect, .tail_call, .tail_call_indirect => {
                    _ = try plan.internSig(f.callSig(&legal_mod, inst_id));
                },
                else => {},
            }
        }
    }

    var out: CompiledFunctions = .{
        .arena = alloc_arena.Arena.init(gpa),
        .signatures = &.{},
        .functions = &.{},
        .relocations = &.{},
    };
    errdefer out.deinit();
    const out_a = out.arena.allocator();

    var fact_checker = low.fact.Checker.init(gpa);
    defer fact_checker.deinit();

    var relocations: std.ArrayList(Relocation) = .empty;
    defer relocations.deinit(gpa);
    var checks: [2]?u32 = .{ null, null };
    var used_checks: u32 = 0;
    const first_check: u32 = @intCast(plan.defined_syms.items.len);

    var funcs: std.ArrayList(CompiledFunction) = .empty;
    defer funcs.deinit(gpa);

    for (plan.defined_syms.items, 0..) |sym, fidx| {
        const f = &legal_mod.bodies.items[legal_mod.symbols.items[sym].def];
        if (host.window != null) {
            _ = try fact_checker.function(&legal_mod, f);
        }
        const known: []const ?low.Fact = if (host.window != null) fact_checker.known.items else &.{};
        var fe = try FuncEmitter.init(gpa, &plan, f, known, stats);
        defer fe.deinit();
        var ext: ExternalEmit = .{
            .host = host,
            .func_index = @intCast(fidx),
            .relocations = &relocations,
            .first_check = first_check,
            .checks = &checks,
            .used_checks = &used_checks,
        };
        fe.external = &ext;
        try fe.emit();
        try funcs.append(gpa, .{
            .signature = plan.sig_type[legal_mod.symbols.items[sym].sig],
            .locals = try out_a.dupe(LocalRun, fe.local_runs.items),
            .body = try out_a.dupe(u8, fe.code.list.items),
        });
    }

    if (host.window) |w| if (used_checks != 0) {
        const wg = host.window_globals orelse return error.UnsupportedOperation;
        var slot_idx: u32 = first_check;
        while (slot_idx < first_check + used_checks) : (slot_idx += 1) {
            const aligned = checks[0] != null and checks[0].? == slot_idx;
            const call_type = if (aligned) try plan.internType(&.{.i64}, &.{}) else try plan.internType(&.{ .i64, .i64 }, &.{});
            const fn_type = try plan.windowType(aligned);
            var helper_bytes: std.ArrayList(u8) = .empty;
            defer helper_bytes.deinit(gpa);
            var helper_hints: std.ArrayList(BranchHint) = .empty;
            defer helper_hints.deinit(gpa);
            try window_mod.emitHelperWithHints(gpa, &helper_bytes, &helper_hints, w.shift, wg, call_type, aligned, is_wasm64, table64);
            const locals = try out_a.dupe(LocalRun, &.{.{ .count = 1, .ty = .i64 }});
            try funcs.append(gpa, .{
                .signature = fn_type,
                .locals = locals,
                .body = try out_a.dupe(u8, helper_bytes.items),
                .branch_hints = try out_a.dupe(BranchHint, helper_hints.items),
            });
        }
    };

    const sigs = try out_a.alloc(FuncType, plan.types.items.len);
    for (plan.types.items, sigs) |ft, *dst| {
        dst.* = .{
            .params = try out_a.dupe(ValueType, ft.params),
            .results = try out_a.dupe(ValueType, ft.results),
        };
    }
    out.signatures = sigs;
    out.functions = try out_a.dupe(CompiledFunction, funcs.items);
    out.relocations = try out_a.dupe(Relocation, relocations.items);
    out.checks = checks;
    stats.functions = @intCast(plan.defined_syms.items.len);
    return out;
}
