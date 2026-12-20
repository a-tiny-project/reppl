const std = @import("std");
const alloc_arena = @import("alloc_arena");
const work_parallel = @import("work").parallel;
const image = @import("image.zig");
const parallel = @import("parallel.zig");
const cache_mod = @import("cache.zig");
const verify_bytes = @import("verify_bytes.zig");
const select = @import("select");
const lower = @import("lower");

const ir = @import("core");
const low = @import("low");
const mcfg = @import("mcfg");
const dialects = @import("dialects");
const func = dialects.FuncDialect;
const memref = dialects.MemrefDialect;
const builtin_dialect = dialects.BuiltinDialect;
const passes = @import("passes");
const contract = @import("../contract.zig");
const Allocator = std.mem.Allocator;

pub const Phase = enum { lower, verify, promote, simplify, @"inline", legalize, select, allocate, check, encode };
pub const phase_count = @typeInfo(Phase).@"enum".field_names.len;
pub const Times = [phase_count]u64;

pub const Stage = enum { prepare, lower, verify, promote, simplify, @"inline", legalize, select, allocate, check, encode, verify_bytes };

pub const Refusal = struct {
    stage: Stage,
    detail: []const u8,
    selected: ?select.Refusal = null,
    operation: ?[]const u8 = null,

    pub fn format(self: Refusal, w: *std.Io.Writer) std.Io.Writer.Error!void {
        try w.print("{t}: {s}", .{ self.stage, self.detail });
    }
};

pub const Compiled = struct {
    code: image.Code,
    stats: mcfg.alloc.Stats,
    cost: mcfg.checker.Cost,
    instructions: u32,
    frame_bytes: u32 = 0,
    verify_bytes_ns: u64 = 0,
    verified: verify_bytes.Report = .{},
};

pub const Outcome = union(enum) {
    compiled: Compiled,
    refused: Refusal,
};

fn verified(arena: Allocator, refusal: low.verify.Refusal) Allocator.Error![]const u8 {
    const none = low.function.none;
    if (refusal.inst != none) return std.fmt.allocPrint(arena, "{t} at instruction {d}", .{ refusal.reason, refusal.inst });
    if (refusal.block != none) return std.fmt.allocPrint(arena, "{t} in block {d}", .{ refusal.reason, refusal.block });
    return @tagName(refusal.reason);
}

pub fn prepare(gpa: Allocator, arena: Allocator, module: *ir.Operation) Allocator.Error!?Refusal {
    module.getContext().seal();
    passes.memref_views.legalizeMemrefViews(module, gpa) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return .{ .stage = .prepare, .detail = try std.fmt.allocPrint(arena, "memref views ({s})", .{@errorName(err)}) };
    };
    _ = passes.promotion.promote(module, gpa) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return .{ .stage = .prepare, .detail = try std.fmt.allocPrint(arena, "promotion ({s})", .{@errorName(err)}) };
    };
    var diagnostic: contract.VerificationDiagnostic = .{};
    contract.verifyModuleWithDiagnostic("cpu/route/prepare", module, &diagnostic) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return .{ .stage = .prepare, .detail = try arena.dupe(u8, if (diagnostic.hasText()) diagnostic.text() else @errorName(err)) };
    };
    return null;
}

fn lap(times: ?*Times, phase: Phase, since: *i128) void {
    const at = work_parallel.nowNanos(null);
    if (times) |all| all[@backingInt(phase)] += @intCast(at - since.*);
    since.* = at;
}

fn sortBySize(source: *const low.Module, defs: []const u32, order: []usize) void {
    for (order, 0..) |*slot, k| slot.* = k;
    const Ctx = struct {
        source: *const low.Module,
        defs: []const u32,
        fn less(ctx: @This(), a: usize, b: usize) bool {
            const ca = ctx.source.bodies.items[ctx.defs[a]].instCount();
            const cb = ctx.source.bodies.items[ctx.defs[b]].instCount();
            if (ca != cb) return ca > cb;
            return a < b;
        }
    };
    std.mem.sort(usize, order, Ctx{ .source = source, .defs = defs }, Ctx.less);
}

const bump_retain_cap: usize = 1 << 20;

const ThreadedBumpBank = struct {
    var mutex: parallel.Mutex = .{};
    var slots: [parallel.max_workers]alloc_arena.Bump = @splat(
        alloc_arena.Bump.init(std.heap.smp_allocator),
    );
    var count: usize = 0;

    fn pop() alloc_arena.Bump {
        mutex.lock();
        defer mutex.unlock();
        if (count != 0) {
            count -= 1;
            const b = slots[count];
            slots[count] = alloc_arena.Bump.init(std.heap.smp_allocator);
            return b;
        }
        return alloc_arena.Bump.init(std.heap.smp_allocator);
    }

    fn push(b: *alloc_arena.Bump, limit: usize) void {
        _ = b.clearRetainingCapacityLimit(limit);
        mutex.lock();
        if (count < parallel.max_workers) {
            slots[count] = b.*;
            count += 1;
            mutex.unlock();
            b.* = undefined;
            return;
        }
        mutex.unlock();
        b.deinit();
    }

    fn drain() void {
        mutex.lock();
        var local: [parallel.max_workers]alloc_arena.Bump = undefined;
        const n = count;
        for (0..n) |i| {
            local[i] = slots[i];
            slots[i] = alloc_arena.Bump.init(std.heap.smp_allocator);
        }
        count = 0;
        mutex.unlock();
        for (local[0..n]) |*b| b.deinit();
    }
};

const BumpBank = if (work_parallel.threads_supported) ThreadedBumpBank else struct {
    fn drain() void {}
};

fn trimBuilder(b: *low.Builder, alloc: Allocator) void {
    if (b.insts.capacity > 8192 or b.extra.capacity > 32768) {
        b.deinit();
        b.* = low.Builder.init(alloc);
    }
}

const PooledBump = struct {
    bump: alloc_arena.Bump,
    pooled: bool,
    released: bool = false,

    fn acquire(gpa: Allocator, la: Allocator) PooledBump {
        if (comptime work_parallel.threads_supported) {
            if (parallel.isThreadSafe(gpa)) {
                return .{ .bump = BumpBank.pop(), .pooled = true };
            }
        }
        return .{ .bump = alloc_arena.Bump.init(la), .pooled = false };
    }

    fn release(self: *PooledBump, limit: usize) void {
        if (self.released) return;
        self.released = true;
        if (comptime work_parallel.threads_supported) {
            if (self.pooled) {
                BumpBank.push(&self.bump, @min(limit, bump_retain_cap));
                self.pooled = false;
                return;
            }
        }
        self.bump.deinit();
    }
};

pub fn promoteDefs(gpa: Allocator, source: *low.Module, defs: []const u32, jobs: usize) low.promote.Error!void {
    const actual = parallel.effectiveWorkers(jobs, defs.len);
    if (actual <= 1) {
        var b = low.Builder.init(gpa);
        defer b.deinit();
        var bump = alloc_arena.Bump.init(gpa);
        defer bump.deinit();
        for (defs) |def| {
            const body = &source.bodies.items[def];
            _ = try low.promote.functionInPlace(gpa, &bump, source, &b, body, null);
        }
        return;
    }
    const order = try gpa.alloc(usize, defs.len);
    defer gpa.free(order);
    sortBySize(source, defs, order);
    var locked = parallel.WorkerAllocator.init(gpa);
    const la = locked.allocator();
    const Worker = struct {
        b: low.Builder,
        bump_slot: PooledBump,
        err: ?low.promote.Error = null,
    };
    const workers = try gpa.alloc(Worker, actual);
    defer {
        for (workers) |*w| {
            w.b.deinit();
            w.bump_slot.release(scratch_retain_cap);
        }
        gpa.free(workers);
    }
    for (workers) |*w| w.* = .{
        .b = low.Builder.init(la),
        .bump_slot = PooledBump.acquire(gpa, la),
    };
    const Ctx = struct {
        la: Allocator,
        source: *low.Module,
        defs: []const u32,
        order: []const usize,
        workers: []Worker,

        pub fn work(self: @This(), worker_id: usize, pos: usize) void {
            const w = &self.workers[worker_id];
            if (w.err != null) return;
            const idx = self.order[pos];
            const body = &self.source.bodies.items[self.defs[idx]];
            _ = low.promote.functionInPlace(self.la, &w.bump_slot.bump, self.source, &w.b, body, null) catch |err| {
                w.err = err;
                return;
            };
            trimBuilder(&w.b, self.la);
        }
    };
    parallel.run(actual, defs.len, Ctx{
        .la = la,
        .source = source,
        .defs = defs,
        .order = order,
        .workers = workers,
    });
    for (workers) |w| {
        if (w.err) |err| return err;
    }
}

pub fn sinkDefs(gpa: Allocator, source: *low.Module, defs: []const u32, jobs: usize) low.sink.Error!void {
    const actual = parallel.effectiveWorkers(jobs, defs.len);
    if (actual <= 1) {
        var b = low.Builder.init(gpa);
        defer b.deinit();
        var bump = alloc_arena.Bump.init(gpa);
        defer bump.deinit();
        for (defs) |def| {
            const body = &source.bodies.items[def];
            _ = try low.sink.functionInPlace(gpa, &bump, source, &b, body, null);
        }
        return;
    }
    const order = try gpa.alloc(usize, defs.len);
    defer gpa.free(order);
    sortBySize(source, defs, order);
    var locked = parallel.WorkerAllocator.init(gpa);
    const la = locked.allocator();
    const Worker = struct {
        b: low.Builder,
        bump_slot: PooledBump,
        err: ?low.sink.Error = null,
    };
    const workers = try gpa.alloc(Worker, actual);
    defer {
        for (workers) |*w| {
            w.b.deinit();
            w.bump_slot.release(scratch_retain_cap);
        }
        gpa.free(workers);
    }
    for (workers) |*w| w.* = .{
        .b = low.Builder.init(la),
        .bump_slot = PooledBump.acquire(gpa, la),
    };
    const Ctx = struct {
        la: Allocator,
        source: *low.Module,
        defs: []const u32,
        order: []const usize,
        workers: []Worker,

        pub fn work(self: @This(), worker_id: usize, pos: usize) void {
            const w = &self.workers[worker_id];
            if (w.err != null) return;
            const idx = self.order[pos];
            const body = &self.source.bodies.items[self.defs[idx]];
            _ = low.sink.functionInPlace(self.la, &w.bump_slot.bump, self.source, &w.b, body, null) catch |err| {
                w.err = err;
                return;
            };
            trimBuilder(&w.b, self.la);
        }
    };
    parallel.run(actual, defs.len, Ctx{
        .la = la,
        .source = source,
        .defs = defs,
        .order = order,
        .workers = workers,
    });
    for (workers) |w| {
        if (w.err) |err| return err;
    }
}

pub const CachedSummary = cache_mod.CalleeSummary;

pub fn summarizeModuleWithExternal(
    gpa: Allocator,
    m: *const low.Module,
    external: ?*const std.StringHashMapUnmanaged(CachedSummary),
) Allocator.Error!low.dse.FnSummary {
    return summarizeModuleWithExternalJobs(gpa, m, external, 1);
}

pub fn summarizeModuleWithExternalJobs(
    gpa: Allocator,
    m: *const low.Module,
    external: ?*const std.StringHashMapUnmanaged(CachedSummary),
    jobs: usize,
) Allocator.Error!low.dse.FnSummary {
    var wa = parallel.WorkerAllocator.init(gpa);
    return low.dse.summarizeModuleOn(gpa, m, external, LegalizePool{ .jobs = jobs, .wa = &wa });
}

pub fn captureSummaries(gpa: Allocator, source: *const low.Module, summary: *const low.dse.FnSummary, out: *std.StringHashMapUnmanaged(CachedSummary)) Allocator.Error!void {
    for (source.symbols.items, 0..) |s, idx| {
        if (s.kind != .function or s.def == low.none) continue;
        try out.put(gpa, s.name, CachedSummary.fromFnSummary(summary, @intCast(idx)));
    }
}

fn dseDefsConfigured(
    gpa: Allocator,
    source: *low.Module,
    defs: []const u32,
    producer: low.Producer,
    jobs: usize,
    external_summaries: ?*const std.StringHashMapUnmanaged(CachedSummary),
    captured_summaries: ?*std.StringHashMapUnmanaged(CachedSummary),
) low.dse.Error!void {
    if (defs.len == 0) return;
    var summary = try summarizeModuleWithExternalJobs(gpa, source, external_summaries, jobs);
    defer summary.deinit(gpa);
    if (captured_summaries) |cap| try captureSummaries(gpa, source, &summary, cap);
    var opt_query: ?low.discipline.OptimizeQuery = null;
    defer if (opt_query) |*oq| oq.deinit(gpa);
    if (hasDisciplineOps(source)) {
        opt_query = try low.discipline.analyzeForOptimize(gpa, source, defs, .{
            .want_phase = false,
            .want_loops = false,
        });
    }
    const dq: low.discipline.Query = if (opt_query) |*oq| oq.asQuery() else .empty;
    return dseDefsWithDiscipline(gpa, source, defs, producer, &summary, dq, jobs);
}

pub fn dseDefsWithSummary(gpa: Allocator, source: *low.Module, defs: []const u32, producer: low.Producer, summary: *const low.dse.FnSummary, jobs: usize) low.dse.Error!void {
    return dseDefsWithDiscipline(gpa, source, defs, producer, summary, .empty, jobs);
}

pub fn dseDefsWithDiscipline(
    gpa: Allocator,
    source: *low.Module,
    defs: []const u32,
    producer: low.Producer,
    summary: *const low.dse.FnSummary,
    dq: low.discipline.Query,
    jobs: usize,
) low.dse.Error!void {
    if (defs.len == 0) return;
    const sym_of_def = try gpa.alloc(low.SymbolId, source.bodies.items.len);
    defer gpa.free(sym_of_def);
    @memset(sym_of_def, low.none);
    for (source.symbols.items, 0..) |s, idx| {
        if (s.kind == .function and s.def != low.none) sym_of_def[s.def] = @intCast(idx);
    }
    const dse_opts: low.dse.Options = .{ .producer = producer, .summary = summary, .discipline = dq };
    var re_promote: std.ArrayList(u32) = .empty;
    defer re_promote.deinit(gpa);
    const actual = parallel.effectiveWorkers(jobs, defs.len);
    if (actual <= 1) {
        var b = low.Builder.init(gpa);
        defer b.deinit();
        var bump = alloc_arena.Bump.init(gpa);
        defer bump.deinit();
        for (defs) |def| {
            const body = &source.bodies.items[def];
            var one: low.dse.Report = .{};
            if (try low.dse.functionInPlace(gpa, &bump, source, &b, body, sym_of_def[def], dse_opts, &one)) {
                if (one.dead_copies != 0 or one.dead_stores != 0 or one.dead_calls != 0) try re_promote.append(gpa, def);
            }
        }
        if (re_promote.items.len != 0) try promoteDefs(gpa, source, re_promote.items, 1);
        return;
    }
    const order = try gpa.alloc(usize, defs.len);
    defer gpa.free(order);
    sortBySize(source, defs, order);
    const freed_slot = try gpa.alloc(bool, defs.len);
    defer gpa.free(freed_slot);
    @memset(freed_slot, false);
    var locked = parallel.WorkerAllocator.init(gpa);
    const la = locked.allocator();
    const Worker = struct {
        b: low.Builder,
        bump_slot: PooledBump,
        err: ?low.dse.Error = null,
    };
    const workers = try gpa.alloc(Worker, actual);
    defer {
        for (workers) |*w| {
            w.b.deinit();
            w.bump_slot.release(scratch_retain_cap);
        }
        gpa.free(workers);
    }
    for (workers) |*w| w.* = .{
        .b = low.Builder.init(la),
        .bump_slot = PooledBump.acquire(gpa, la),
    };
    const Ctx = struct {
        la: Allocator,
        source: *low.Module,
        defs: []const u32,
        sym_of_def: []const low.SymbolId,
        order: []const usize,
        freed_slot: []bool,
        workers: []Worker,
        opts: low.dse.Options,

        pub fn work(self: @This(), worker_id: usize, pos: usize) void {
            const w = &self.workers[worker_id];
            if (w.err != null) return;
            const idx = self.order[pos];
            const def = self.defs[idx];
            const body = &self.source.bodies.items[def];
            var one: low.dse.Report = .{};
            const changed = low.dse.functionInPlace(self.la, &w.bump_slot.bump, self.source, &w.b, body, self.sym_of_def[def], self.opts, &one) catch |err| {
                w.err = err;
                return;
            };
            if (changed) {
                self.freed_slot[idx] = one.dead_copies != 0 or one.dead_stores != 0 or one.dead_calls != 0;
            }
            trimBuilder(&w.b, self.la);
        }
    };
    parallel.run(actual, defs.len, Ctx{
        .la = la,
        .source = source,
        .defs = defs,
        .sym_of_def = sym_of_def,
        .order = order,
        .freed_slot = freed_slot,
        .workers = workers,
        .opts = dse_opts,
    });
    for (workers) |w| {
        if (w.err) |err| return err;
    }
    for (defs, freed_slot) |def, freed| {
        if (freed) try re_promote.append(gpa, def);
    }
    if (re_promote.items.len != 0) try promoteDefs(gpa, source, re_promote.items, jobs);
}

const scratch_retain_cap: usize = 4 << 20;

fn scratchEnter(ctx: *anyopaque) Allocator {
    const s: *mcfg.Scratch = @ptrCast(@alignCast(ctx));
    s.enter();
    return s.working();
}

fn scratchLeave(ctx: *anyopaque) void {
    const s: *mcfg.Scratch = @ptrCast(@alignCast(ctx));
    s.leave();
}

fn scratchScope(s: *mcfg.Scratch) low.simplify.Scope {
    return .{ .ctx = s, .enter = scratchEnter, .leave = scratchLeave };
}

pub fn hasDisciplineOps(m: *const low.Module) bool {
    const p = low.discipline.primitives;
    return m.findIntrinsic(p.acquire_name) != null or
        m.findIntrinsic(p.release_name) != null or
        m.findIntrinsic(p.transfer_name) != null or
        m.findIntrinsic(p.phase_name) != null or
        m.findIntrinsic(p.foreign_name) != null;
}

pub fn hasPhaseOps(m: *const low.Module) bool {
    return m.findIntrinsic(low.discipline.primitives.phase_name) != null;
}

pub fn simplifyDefs(gpa: Allocator, scratch: *mcfg.Scratch, source: *low.Module, defs: []const u32, reached: ?[]usize, jobs: usize) low.simplify.Error!void {
    return simplifyDefsWith(gpa, scratch, source, defs, .empty, reached, jobs);
}

fn simplifyOne(gpa: Allocator, scratch: *mcfg.Scratch, source: *low.Module, sym: low.SymbolId, def: u32, dq: low.discipline.Query, reached: ?[]usize) low.simplify.Error!void {
    const need = low.simplify.room(&source.bodies.items[def]);
    if (scratch.capacity() < need) try scratch.reserve(need);
    defer scratch.resetWithin(scratch_retain_cap);
    _ = try low.simplify.functionScopedWith(gpa, scratch.allocator(), scratchScope(scratch), source, sym, &source.bodies.items[def], dq, .{ .pointer_bits = low.Type.ptr.bits() }, null);
    if (reached) |r| r[def] = scratch.reached();
}

fn simplifyDefsWith(gpa: Allocator, scratch: *mcfg.Scratch, source: *low.Module, defs: []const u32, dq: low.discipline.Query, reached: ?[]usize, jobs: usize) low.simplify.Error!void {
    var sym_of_def: ?[]low.SymbolId = null;
    defer if (sym_of_def) |map| gpa.free(map);
    if (dq.m != null) {
        const map = try gpa.alloc(low.SymbolId, source.bodies.items.len);
        @memset(map, low.none);
        for (source.symbols.items, 0..) |s, idx| {
            if (s.kind == .function and s.def != low.none) map[s.def] = @intCast(idx);
        }
        sym_of_def = map;
    }
    const actual = parallel.effectiveWorkers(jobs, defs.len);
    if (actual <= 1) {
        defer scratch.release();
        for (defs) |def| {
            const sym = if (sym_of_def) |map| map[def] else low.none;
            try simplifyOne(gpa, scratch, source, sym, def, dq, reached);
        }
        return;
    }
    const order = try gpa.alloc(usize, defs.len);
    defer gpa.free(order);
    sortBySize(source, defs, order);
    var locked = parallel.WorkerAllocator.init(gpa);
    const la = locked.allocator();
    const Worker = struct {
        scratch_slot: parallel.PooledScratch,
        err: ?low.simplify.Error = null,
    };
    const workers = try gpa.alloc(Worker, actual);
    defer {
        for (workers) |*w| w.scratch_slot.release(scratch_retain_cap);
        gpa.free(workers);
    }
    for (workers) |*w| w.* = .{ .scratch_slot = parallel.PooledScratch.acquire(gpa, la) };
    const Ctx = struct {
        la: Allocator,
        source: *low.Module,
        defs: []const u32,
        order: []const usize,
        sym_of_def: ?[]const low.SymbolId,
        dq: low.discipline.Query,
        reached: ?[]usize,
        workers: []Worker,

        pub fn work(self: @This(), worker_id: usize, pos: usize) void {
            const w = &self.workers[worker_id];
            if (w.err != null) return;
            const def = self.defs[self.order[pos]];
            const sym = if (self.sym_of_def) |map| map[def] else low.none;
            simplifyOne(self.la, &w.scratch_slot.scratch, self.source, sym, def, self.dq, self.reached) catch |err| {
                w.err = err;
            };
        }
    };
    parallel.run(actual, defs.len, Ctx{
        .la = la,
        .source = source,
        .defs = defs,
        .order = order,
        .sym_of_def = sym_of_def,
        .dq = dq,
        .reached = reached,
        .workers = workers,
    });
    for (workers) |w| {
        if (w.err) |err| return err;
    }
}

pub fn simplify(gpa: Allocator, scratch: *mcfg.Scratch, source: *low.Module, reached: ?[]usize) low.simplify.Error!void {
    return simplifyJobs(gpa, scratch, source, reached, 1);
}

pub fn simplifyJobs(gpa: Allocator, scratch: *mcfg.Scratch, source: *low.Module, reached: ?[]usize, jobs: usize) low.simplify.Error!void {
    return simplifyJobsWith(gpa, scratch, source, .empty, reached, jobs);
}

pub fn simplifyJobsWith(gpa: Allocator, scratch: *mcfg.Scratch, source: *low.Module, dq: low.discipline.Query, reached: ?[]usize, jobs: usize) low.simplify.Error!void {
    if (parallel.effectiveWorkers(jobs, source.bodies.items.len) <= 1) {
        defer scratch.release();
        for (source.symbols.items, 0..) |s, idx| {
            if (s.kind != .function or s.def == low.none) continue;
            const sym: low.SymbolId = if (dq.m != null) @intCast(idx) else low.none;
            try simplifyOne(gpa, scratch, source, sym, s.def, dq, reached);
        }
        return;
    }
    var defs: std.ArrayList(u32) = .empty;
    defer defs.deinit(gpa);
    for (source.symbols.items) |s| {
        if (s.kind != .function or s.def == low.none) continue;
        try defs.append(gpa, s.def);
    }
    return simplifyDefsWith(gpa, scratch, source, defs.items, dq, reached, jobs);
}

pub fn cleanupDefs(gpa: Allocator, scratch: *mcfg.Scratch, target: *const low.legal.Target, legal: *low.Module, defs: []const u32, jobs: usize) low.aegraph.Error!void {
    const opts: low.aegraph.Options = .{ .target = target };
    const actual = parallel.effectiveWorkers(jobs, defs.len);
    if (actual <= 1) {
        defer scratch.release();
        for (defs) |def| {
            const need = low.aegraph.room(&legal.bodies.items[def]);
            if (scratch.capacity() < need) try scratch.reserve(need);
            defer scratch.resetWithin(scratch_retain_cap);
            var working = mcfg.scratch.Working.init(scratch.allocator());
            defer working.deinit();
            _ = try low.aegraph.function(gpa, working.allocator(), legal, &legal.bodies.items[def], opts, null);
        }
        return;
    }
    const order = try gpa.alloc(usize, defs.len);
    defer gpa.free(order);
    sortBySize(legal, defs, order);
    var locked = parallel.WorkerAllocator.init(gpa);
    const la = locked.allocator();
    const Worker = struct {
        scratch_slot: parallel.PooledScratch,
        err: ?low.aegraph.Error = null,
    };
    const workers = try gpa.alloc(Worker, actual);
    defer {
        for (workers) |*w| w.scratch_slot.release(scratch_retain_cap);
        gpa.free(workers);
    }
    for (workers) |*w| w.* = .{ .scratch_slot = parallel.PooledScratch.acquire(gpa, la) };
    const Ctx = struct {
        la: Allocator,
        legal: *low.Module,
        opts: low.aegraph.Options,
        defs: []const u32,
        order: []const usize,
        workers: []Worker,

        pub fn work(self: @This(), worker_id: usize, pos: usize) void {
            const w = &self.workers[worker_id];
            if (w.err != null) return;
            const scratch_ptr = &w.scratch_slot.scratch;
            const def = self.defs[self.order[pos]];
            const need = low.aegraph.room(&self.legal.bodies.items[def]);
            if (scratch_ptr.capacity() < need) {
                scratch_ptr.reserve(need) catch |err| {
                    w.err = err;
                    return;
                };
            }
            defer scratch_ptr.resetWithin(scratch_retain_cap);
            var working = mcfg.scratch.Working.init(scratch_ptr.allocator());
            defer working.deinit();
            _ = low.aegraph.function(self.la, working.allocator(), self.legal, &self.legal.bodies.items[def], self.opts, null) catch |err| {
                w.err = err;
                return;
            };
        }
    };
    parallel.run(actual, defs.len, Ctx{
        .la = la,
        .legal = legal,
        .opts = opts,
        .defs = defs,
        .order = order,
        .workers = workers,
    });
    for (workers) |w| {
        if (w.err) |err| return err;
    }
}

pub fn cleanup(gpa: Allocator, scratch: *mcfg.Scratch, target: *const low.legal.Target, legal: *low.Module) low.aegraph.Error!void {
    return cleanupJobs(gpa, scratch, target, null, legal, 1);
}

const LegalizePool = struct {
    jobs: usize,
    wa: *parallel.WorkerAllocator,

    pub fn workers(self: LegalizePool, count: usize) usize {
        return parallel.effectiveWorkers(self.jobs, count);
    }

    pub fn allocator(self: LegalizePool) Allocator {
        return self.wa.allocator();
    }

    pub fn run(self: LegalizePool, count: usize, ctx: anytype) void {
        parallel.run(self.jobs, count, ctx);
    }
};

pub fn coalesceDefs(gpa: Allocator, source: *low.Module, defs: []const u32, jobs: usize) Allocator.Error!void {
    return coalesceDefsWithSummary(gpa, source, defs, null, jobs);
}

pub fn coalesceDefsWithSummary(gpa: Allocator, source: *low.Module, defs: []const u32, summary: ?*const low.slot_coalesce.CallSummary, jobs: usize) Allocator.Error!void {
    if (defs.len == 0) return;
    const actual = parallel.effectiveWorkers(jobs, defs.len);
    if (actual <= 1) {
        var bump = alloc_arena.Bump.init(gpa);
        defer bump.deinit();
        for (defs) |def| {
            _ = bump.clearRetainingCapacityLimit(scratch_retain_cap);
            _ = try low.slot_coalesce.coalesceFunctionWithSummary(gpa, bump.allocator(), source, &source.bodies.items[def], summary, null);
        }
        return;
    }
    const order = try gpa.alloc(usize, defs.len);
    defer gpa.free(order);
    sortBySize(source, defs, order);
    var wa = parallel.WorkerAllocator.init(gpa);
    const la = wa.allocator();
    const Worker = struct {
        bump_slot: PooledBump,
        err: ?Allocator.Error = null,
    };
    const workers = try gpa.alloc(Worker, actual);
    defer {
        for (workers) |*w| w.bump_slot.release(scratch_retain_cap);
        gpa.free(workers);
    }
    for (workers) |*w| w.* = .{ .bump_slot = PooledBump.acquire(gpa, la) };
    const Ctx = struct {
        la: Allocator,
        source: *low.Module,
        defs: []const u32,
        order: []const usize,
        summary: ?*const low.slot_coalesce.CallSummary,
        workers: []Worker,

        pub fn work(self: @This(), worker_id: usize, pos: usize) void {
            const w = &self.workers[worker_id];
            if (w.err != null) return;
            const def = self.defs[self.order[pos]];
            _ = w.bump_slot.bump.clearRetainingCapacityLimit(bump_retain_cap);
            _ = low.slot_coalesce.coalesceFunctionWithSummary(self.la, w.bump_slot.bump.allocator(), self.source, &self.source.bodies.items[def], self.summary, null) catch |err| {
                w.err = err;
                return;
            };
        }
    };
    parallel.run(actual, defs.len, Ctx{
        .la = la,
        .source = source,
        .defs = defs,
        .order = order,
        .summary = summary,
        .workers = workers,
    });
    for (workers) |w| {
        if (w.err) |err| return err;
    }
}

pub fn coalesceModuleJobs(gpa: Allocator, source: *low.Module, jobs: usize) Allocator.Error!void {
    return coalesceModuleJobsWithSummary(gpa, source, null, jobs);
}

pub fn coalesceModuleJobsWithSummary(gpa: Allocator, source: *low.Module, summary: ?*const low.slot_coalesce.CallSummary, jobs: usize) Allocator.Error!void {
    var defs: std.ArrayList(u32) = .empty;
    defer defs.deinit(gpa);
    for (source.symbols.items) |s| {
        if (s.kind != .function or s.def == low.none) continue;
        if (source.bodies.items[s.def].slots.len == 0) continue;
        try defs.append(gpa, s.def);
    }
    if (defs.items.len == 0) return;
    return coalesceDefsWithSummary(gpa, source, defs.items, summary, jobs);
}

pub fn coalesceModuleJobsWithExternal(
    gpa: Allocator,
    source: *low.Module,
    external_summaries: ?*const std.StringHashMapUnmanaged(CachedSummary),
    jobs: usize,
) Allocator.Error!void {
    var defs: std.ArrayList(u32) = .empty;
    defer defs.deinit(gpa);
    for (source.symbols.items) |s| {
        if (s.kind != .function or s.def == low.none) continue;
        if (source.bodies.items[s.def].slots.len == 0) continue;
        try defs.append(gpa, s.def);
    }
    if (defs.items.len == 0) return;
    var summary = try low.slot_coalesce.summarizeModuleWithExternal(gpa, source, external_summaries);
    defer summary.deinit(gpa);
    return coalesceDefsWithSummary(gpa, source, defs.items, &summary, jobs);
}

pub fn legalizeJobs(gpa: Allocator, target: *const low.legal.Target, source: *const low.Module, out: *low.Module, jobs: usize) low.legalize.Error!low.legalize.Outcome {
    var wa = parallel.WorkerAllocator.init(gpa);
    return low.legalize.moduleOn(gpa, target, source, out, LegalizePool{ .jobs = jobs, .wa = &wa });
}

pub fn legalizeJobsTrackedRaw(gpa: Allocator, target: *const low.legal.Target, source: *const low.Module, out: *low.Module, changed_defs: *std.ArrayList(u32), jobs: usize) low.legalize.Error!low.legalize.Outcome {
    var wa = parallel.WorkerAllocator.init(gpa);
    return low.legalize.moduleOnTracked(gpa, target, source, out, changed_defs, LegalizePool{ .jobs = jobs, .wa = &wa });
}

fn legalizeJobsTrackedReleasingRaw(gpa: Allocator, target: *const low.legal.Target, source: *low.Module, out: *low.Module, changed_defs: *std.ArrayList(u32), jobs: usize) low.legalize.Error!low.legalize.Outcome {
    var wa = parallel.WorkerAllocator.init(gpa);
    return low.legalize.moduleOnTrackedReleasing(gpa, target, source, out, changed_defs, LegalizePool{ .jobs = jobs, .wa = &wa });
}

pub fn legalizeJobsTracked(gpa: Allocator, target: *const low.legal.Target, source: *const low.Module, out: *low.Module, changed_defs: *std.ArrayList(u32), jobs: usize) low.legalize.Error!low.legalize.Outcome {
    const outcome = try legalizeJobsTrackedRaw(gpa, target, source, out, changed_defs, jobs);
    if (outcome == .legalized) try coalesceModuleJobs(gpa, out, jobs);
    return outcome;
}

pub fn cleanupJobs(gpa: Allocator, scratch: *mcfg.Scratch, target: *const low.legal.Target, source: ?*const low.Module, legal: *low.Module, jobs: usize) low.aegraph.Error!void {
    var defs: std.ArrayList(u32) = .empty;
    defer defs.deinit(gpa);
    for (legal.symbols.items, 0..) |s, sym_idx| {
        if (s.kind != .function or s.def == low.none) continue;
        if (source) |src| {
            if (sym_idx < src.symbols.items.len) {
                const ss = src.symbols.items[sym_idx];
                if (ss.kind == .function and ss.def != low.none) {
                    if (legal.bodies.items[s.def].eql(legal, &src.bodies.items[ss.def], src)) continue;
                }
            }
        }
        try defs.append(gpa, s.def);
    }
    if (defs.items.len == 0) return;
    return cleanupDefs(gpa, scratch, target, legal, defs.items, jobs);
}

pub const Options = struct {
    producer: low.Producer = .{},
    @"inline": ?low.@"inline".Options = null,
    vectorize: bool = false,
    elide: bool = false,
    elide_report: ?*low.fact.ElideReport = null,
    jobs: usize = 1,
    external_summaries: ?*const std.StringHashMapUnmanaged(CachedSummary) = null,
    captured_summaries: ?*std.StringHashMapUnmanaged(CachedSummary) = null,
    external_post_summaries: ?*const std.StringHashMapUnmanaged(CachedSummary) = null,
    captured_post_summaries: ?*std.StringHashMapUnmanaged(CachedSummary) = null,
    release_source_bodies: bool = false,
    verify: bool = true,
    frame_pointers: bool = true,
    async_unwind: bool = false,
    optimize_for_size: bool = false,
};

fn elideDefs(
    gpa: Allocator,
    source: *low.Module,
    defs: []const u32,
    changed_out: *std.ArrayList(u32),
    elide_report: ?*low.fact.ElideReport,
    jobs: usize,
) low.simplify.Error!void {
    const actual = parallel.effectiveWorkers(jobs, defs.len);
    if (actual <= 1) {
        var bump = alloc_arena.Bump.init(gpa);
        defer bump.deinit();
        for (defs) |def| {
            _ = bump.clearRetainingCapacityLimit(scratch_retain_cap);
            var one: low.fact.ElideReport = .{};
            if (try low.fact.elideFunction(gpa, bump.allocator(), source, &source.bodies.items[def], &one)) {
                if (elide_report) |r| r.add(one);
                try changed_out.append(gpa, def);
            }
        }
        return;
    }
    const order = try gpa.alloc(usize, defs.len);
    defer gpa.free(order);
    sortBySize(source, defs, order);
    const reports = try gpa.alloc(low.fact.ElideReport, defs.len);
    defer gpa.free(reports);
    @memset(reports, .{});
    const elided = try gpa.alloc(bool, defs.len);
    defer gpa.free(elided);
    @memset(elided, false);
    var wa = parallel.WorkerAllocator.init(gpa);
    const la = wa.allocator();
    const Worker = struct {
        bump_slot: PooledBump,
        err: ?low.simplify.Error = null,
    };
    const workers = try gpa.alloc(Worker, actual);
    defer {
        for (workers) |*w| w.bump_slot.release(scratch_retain_cap);
        gpa.free(workers);
    }
    for (workers) |*w| w.* = .{ .bump_slot = PooledBump.acquire(gpa, la) };
    const Ctx = struct {
        la: Allocator,
        source: *low.Module,
        defs: []const u32,
        order: []const usize,
        reports: []low.fact.ElideReport,
        elided: []bool,
        workers: []Worker,

        pub fn work(self: @This(), worker_id: usize, pos: usize) void {
            const w = &self.workers[worker_id];
            if (w.err != null) return;
            const idx = self.order[pos];
            const def = self.defs[idx];
            _ = w.bump_slot.bump.clearRetainingCapacityLimit(bump_retain_cap);
            var one: low.fact.ElideReport = .{};
            const hit = low.fact.elideFunction(self.la, w.bump_slot.bump.allocator(), self.source, &self.source.bodies.items[def], &one) catch |err| {
                w.err = err;
                return;
            };
            self.reports[idx] = one;
            self.elided[idx] = hit;
        }
    };
    parallel.run(actual, defs.len, Ctx{
        .la = la,
        .source = source,
        .defs = defs,
        .order = order,
        .reports = reports,
        .elided = elided,
        .workers = workers,
    });
    for (workers) |w| {
        if (w.err) |err| return err;
    }
    for (defs, reports, elided) |def, one, hit| {
        if (hit) {
            if (elide_report) |r| r.add(one);
            try changed_out.append(gpa, def);
        }
    }
}

pub fn absorb(gpa: Allocator, scratch: *mcfg.Scratch, source: *low.Module, options: low.@"inline".Options, elide_report: ?*low.fact.ElideReport) low.simplify.Error!void {
    return absorbJobs(gpa, scratch, source, .{}, options, elide_report, 1);
}

pub fn absorbJobs(gpa: Allocator, scratch: *mcfg.Scratch, source: *low.Module, producer: low.Producer, options: low.@"inline".Options, elide_report: ?*low.fact.ElideReport, jobs: usize) low.simplify.Error!void {
    return absorbJobsConfigured(gpa, scratch, source, producer, options, elide_report, null, null, jobs);
}

pub fn absorbJobsConfigured(
    gpa: Allocator,
    scratch: *mcfg.Scratch,
    source: *low.Module,
    producer: low.Producer,
    options: low.@"inline".Options,
    elide_report: ?*low.fact.ElideReport,
    external_summaries: ?*const std.StringHashMapUnmanaged(CachedSummary),
    captured_summaries: ?*std.StringHashMapUnmanaged(CachedSummary),
    jobs: usize,
) low.simplify.Error!void {
    const touched = try gpa.alloc(bool, source.bodies.items.len);
    defer gpa.free(touched);
    try low.@"inline".moduleJobs(gpa, source, options, touched, null, jobs);
    if (options.sweep) _ = try low.@"inline".sweepWith(gpa, source, touched, options.observed);
    const live_touched = touched[0..source.bodies.items.len];
    var defs: std.ArrayList(u32) = .empty;
    defer defs.deinit(gpa);
    for (live_touched, 0..) |changed, def| {
        if (changed) try defs.append(gpa, @intCast(def));
    }
    try promoteDefs(gpa, source, defs.items, jobs);
    try dseDefsConfigured(gpa, source, defs.items, producer, jobs, external_summaries, null);
    {
        var opt_query: ?low.discipline.OptimizeQuery = null;
        defer if (opt_query) |*oq| oq.deinit(gpa);
        if (hasDisciplineOps(source)) {
            opt_query = try low.discipline.analyzeForOptimize(gpa, source, defs.items, .{
                .want_phase = false,
                .want_loops = false,
            });
        }
        const dq: low.discipline.Query = if (opt_query) |*oq| oq.asQuery() else .empty;
        try simplifyDefsWith(gpa, scratch, source, defs.items, dq, null, jobs);
    }
    try dseDefsConfigured(gpa, source, defs.items, producer, jobs, external_summaries, null);
    var elided: std.ArrayList(u32) = .empty;
    defer elided.deinit(gpa);
    try elideDefs(gpa, source, defs.items, &elided, elide_report, jobs);
    if (elided.items.len != 0) {
        var opt_query: ?low.discipline.OptimizeQuery = null;
        defer if (opt_query) |*oq| oq.deinit(gpa);
        if (hasDisciplineOps(source)) {
            opt_query = try low.discipline.analyzeForOptimize(gpa, source, elided.items, .{
                .want_phase = false,
                .want_loops = false,
            });
        }
        const dq: low.discipline.Query = if (opt_query) |*oq| oq.asQuery() else .empty;
        try simplifyDefsWith(gpa, scratch, source, elided.items, dq, null, jobs);
    }
    if (captured_summaries) |cap| {
        var summary = try summarizeModuleWithExternalJobs(gpa, source, external_summaries, jobs);
        defer summary.deinit(gpa);
        try captureSummaries(gpa, source, &summary, cap);
    }
}

pub fn Route(comptime machine: image.Machine) type {
    return struct {
        const Self = @This();

        legal: low.Module,
        scratch: *mcfg.Scratch,
        working_cap: usize = 0,
        verify: bool = true,
        frame_pointers: bool = true,
        async_unwind: bool = false,
        optimize_for_size: bool = false,
        refused: std.StringHashMapUnmanaged(Refusal) = .empty,
        whole: ?Refusal = null,

        pub fn ofModule(gpa: Allocator, arena: Allocator, module: *ir.Operation, times: ?*Times) !Self {
            var source = try low.Module.init(gpa);
            defer source.deinit();
            return ofModuleOver(gpa, arena, module, &source, times);
        }

        pub fn ofModuleOver(gpa: Allocator, arena: Allocator, module: *ir.Operation, source: *low.Module, times: ?*Times) !Self {
            var globals: std.ArrayList(*ir.Operation) = .empty;
            defer globals.deinit(gpa);
            var functions: std.ArrayList(*ir.Operation) = .empty;
            defer functions.deinit(gpa);
            var operations = (builtin_dialect.ModuleOp{ .op = module }).getBodyBlock().getOperations();
            while (operations.next()) |op| {
                if (op.name.isNamed(func.FuncOp.operation_name)) try functions.append(gpa, op);
                if (op.name.isNamed(memref.GlobalOp.operation_name)) try globals.append(gpa, op);
            }
            return build(gpa, arena, source, globals.items, functions.items, times);
        }

        pub fn init(gpa: Allocator, arena: Allocator, functions: []const *ir.Operation, times: ?*Times) !Self {
            var source = try low.Module.init(gpa);
            defer source.deinit();
            return build(gpa, arena, &source, &.{}, functions, times);
        }

        fn build(gpa: Allocator, arena: Allocator, source: *low.Module, globals: []const *ir.Operation, functions: []const *ir.Operation, times: ?*Times) !Self {
            var b = low.Builder.init(gpa);
            defer b.deinit();
            var refused: std.StringHashMapUnmanaged(Refusal) = .empty;
            var whole: ?Refusal = null;
            for (globals) |op| {
                var refusal: ?lower.Refusal = null;
                _ = lower.global(source, op, .@"export", &refusal) catch |err| {
                    if (err == error.OutOfMemory) return err;
                    const name = (memref.GlobalOp{ .op = op }).getSymName() orelse "?";
                    if (whole == null) whole = .{ .stage = .lower, .detail = try std.fmt.allocPrint(arena, "memref.global {s} ({s})", .{ name, @errorName(err) }) };
                };
            }
            for (functions) |op| {
                var declared: ?lower.Refusal = null;
                _ = lower.declare(gpa, source, op, .@"export", &declared) catch |err| if (err == error.OutOfMemory) return err;
            }
            for (functions) |op| {
                if (!(func.FuncOp{ .op = op }).hasBody()) continue;
                const name = try arena.dupe(u8, (func.FuncOp{ .op = op }).getName() orelse continue);
                var since = work_parallel.nowNanos(null);
                var refusal: ?lower.Refusal = null;
                var lowered = lower.function(gpa, source, &b, op, &refusal) catch |err| {
                    if (err == error.OutOfMemory) return err;
                    const detail = if (refusal) |r| try std.fmt.allocPrint(arena, "{s} ({t})", .{ r.operation, r.reason }) else @errorName(err);
                    try refused.put(arena, name, .{ .stage = .lower, .detail = detail, .operation = if (refusal) |r| r.operation else null });
                    continue;
                };
                var defined = false;
                defer if (!defined) lowered.deinit(gpa);
                lap(times, .lower, &since);
                const verdict = try low.verify.function(gpa, source, &lowered);
                lap(times, .verify, &since);
                if (verdict != .accepted) {
                    try refused.put(arena, name, .{ .stage = .verify, .detail = try verified(arena, verdict.refused) });
                    continue;
                }
                const symbol = source.find(name) orelse {
                    try refused.put(arena, name, .{ .stage = .lower, .detail = "not declared" });
                    continue;
                };
                source.define(symbol, lowered) catch |err| {
                    if (err == error.OutOfMemory) return err;
                    try refused.put(arena, name, .{ .stage = .lower, .detail = @errorName(err) });
                    continue;
                };
                defined = true;
            }
            var self = try fromLow(gpa, arena, source, times);
            self.refused = refused;
            if (whole) |refusal| self.whole = refusal;
            return self;
        }

        pub fn fromLow(gpa: Allocator, arena: Allocator, source: *low.Module, times: ?*Times) !Self {
            return fromLowWith(gpa, arena, source, times, .{});
        }

        pub fn fromLowWith(gpa: Allocator, arena: Allocator, source: *low.Module, times: ?*Times, options: Options) !Self {
            defer BumpBank.drain();
            const scratch = try gpa.create(mcfg.Scratch);
            errdefer gpa.destroy(scratch);
            scratch.* = .init(gpa);
            errdefer scratch.deinit();
            var self: Self = .{
                .legal = try low.Module.init(gpa),
                .scratch = scratch,
                .verify = options.verify,
                .frame_pointers = options.frame_pointers,
                .async_unwind = options.async_unwind,
                .optimize_for_size = options.optimize_for_size,
            };
            errdefer self.legal.deinit();
            var since = work_parallel.nowNanos(null);
            var defs: std.ArrayList(u32) = .empty;
            defer defs.deinit(gpa);
            for (source.symbols.items) |s| {
                if (s.kind != .function or s.def == low.none) continue;
                try defs.append(gpa, s.def);
            }
            promoteDefs(gpa, source, defs.items, options.jobs) catch |err| {
                if (err == error.OutOfMemory) return err;
                self.whole = .{ .stage = .promote, .detail = @errorName(err) };
                return self;
            };
            dseDefsConfigured(gpa, source, defs.items, options.producer, options.jobs, options.external_summaries, options.captured_summaries) catch |err| {
                if (err == error.OutOfMemory) return err;
                self.whole = .{ .stage = .promote, .detail = @errorName(err) };
                return self;
            };
            lap(times, .promote, &since);
            {
                var opt_query: ?low.discipline.OptimizeQuery = null;
                defer if (opt_query) |*oq| oq.deinit(gpa);
                if (hasDisciplineOps(source)) {
                    opt_query = low.discipline.analyzeForOptimize(gpa, source, null, .{
                        .want_phase = false,
                        .want_loops = false,
                    }) catch |err| blk_d: {
                        if (err == error.OutOfMemory) return err;
                        break :blk_d null;
                    };
                }
                const dq: low.discipline.Query = if (opt_query) |*oq| oq.asQuery() else .empty;
                simplifyJobsWith(gpa, scratch, source, dq, null, options.jobs) catch |err| {
                    if (err == error.OutOfMemory) return err;
                    self.whole = .{ .stage = .simplify, .detail = @errorName(err) };
                    return self;
                };
            }
            if (options.elide or options.@"inline" != null) {
                var all_defs: std.ArrayList(u32) = .empty;
                defer all_defs.deinit(gpa);
                for (source.symbols.items) |s| {
                    if (s.kind != .function or s.def == low.none) continue;
                    try all_defs.append(gpa, s.def);
                }
                var elided_defs: std.ArrayList(u32) = .empty;
                defer elided_defs.deinit(gpa);
                elideDefs(gpa, source, all_defs.items, &elided_defs, options.elide_report, options.jobs) catch |err| {
                    if (err == error.OutOfMemory) return err;
                    self.whole = .{ .stage = .simplify, .detail = @errorName(err) };
                    return self;
                };
                if (elided_defs.items.len != 0) {
                    var opt_query: ?low.discipline.OptimizeQuery = null;
                    defer if (opt_query) |*oq| oq.deinit(gpa);
                    if (hasDisciplineOps(source)) {
                        opt_query = low.discipline.analyzeForOptimize(gpa, source, elided_defs.items, .{
                            .want_phase = false,
                            .want_loops = false,
                        }) catch |err| blk_d: {
                            if (err == error.OutOfMemory) return err;
                            break :blk_d null;
                        };
                    }
                    const dq: low.discipline.Query = if (opt_query) |*oq| oq.asQuery() else .empty;
                    simplifyDefsWith(gpa, scratch, source, elided_defs.items, dq, null, options.jobs) catch |err| {
                        if (err == error.OutOfMemory) return err;
                        self.whole = .{ .stage = .simplify, .detail = @errorName(err) };
                        return self;
                    };
                }
            }
            lap(times, .simplify, &since);
            if (options.@"inline") |chosen| {
                absorbJobsConfigured(
                    gpa,
                    scratch,
                    source,
                    options.producer,
                    chosen,
                    options.elide_report,
                    options.external_post_summaries orelse options.external_summaries,
                    options.captured_post_summaries,
                    options.jobs,
                ) catch |err| {
                    if (err == error.OutOfMemory) return err;
                    self.whole = .{ .stage = .@"inline", .detail = @errorName(err) };
                    return self;
                };
                lap(times, .@"inline", &since);
            }
            {
                var sink_defs: std.ArrayList(u32) = .empty;
                defer sink_defs.deinit(gpa);
                for (source.symbols.items) |s| {
                    if (s.kind != .function or s.def == low.none) continue;
                    try sink_defs.append(gpa, s.def);
                }
                sinkDefs(gpa, source, sink_defs.items, options.jobs) catch |err| {
                    if (err == error.OutOfMemory) return err;
                    self.whole = .{ .stage = .@"inline", .detail = @errorName(err) };
                    return self;
                };
            }
            const vec_row: low.legal.Target = comptime blk: {
                var r = machine.select.row;
                if (machine.vector_bytes == 0) {
                    var vec_mask: low.legal.Types = 0;
                    for (0..256) |b| {
                        const ty: low.Type = @fromBackingInt(b);
                        if (ty.isVector()) vec_mask |= @as(low.legal.Types, 1) << @intCast(b);
                    }
                    r.values &= ~vec_mask;
                    r.lane_icmp = 0;
                    r.lane_fcmp = 0;
                    r.lane_reduce = 0;
                    r.shuffle_two_source = false;
                    r.blends = 0;
                    r.uniform_shifts = 0;
                    r.widening_loads = false;
                    r.truncating_stores = false;
                    for (0..low.Op.core_count) |k| r.native[k] &= ~vec_mask;
                }
                break :blk r;
            };
            if (options.vectorize) low.vectorize.moduleWithProducer(gpa, source, &vec_row, options.producer, null) catch |err| {
                if (err == error.OutOfMemory) return err;
                self.whole = .{ .stage = .@"inline", .detail = @errorName(err) };
                return self;
            };
            try coalesceModuleJobsWithExternal(gpa, source, options.external_post_summaries orelse options.external_summaries, options.jobs);
            var changed_defs: std.ArrayList(u32) = .empty;
            defer changed_defs.deinit(gpa);
            const outcome = if (options.release_source_bodies)
                try legalizeJobsTrackedReleasingRaw(gpa, &machine.select.row, source, &self.legal, &changed_defs, options.jobs)
            else
                try legalizeJobsTrackedRaw(gpa, &machine.select.row, source, &self.legal, &changed_defs, options.jobs);
            switch (outcome) {
                .legalized => {
                    try coalesceModuleJobs(gpa, &self.legal, options.jobs);
                    if (changed_defs.items.len != 0) cleanupDefs(gpa, scratch, &machine.select.row, &self.legal, changed_defs.items, options.jobs) catch |err| {
                        if (err == error.OutOfMemory) return err;
                        self.whole = .{ .stage = .legalize, .detail = @errorName(err) };
                    };
                    if (options.vectorize) try low.unroll.rebaseModule(gpa, &self.legal, null);
                    if (options.optimize_for_size) low.outline_cold.module(gpa, &self.legal, null) catch |err| {
                        if (err == error.OutOfMemory) return err;
                        self.whole = .{ .stage = .legalize, .detail = @errorName(err) };
                    };
                    self.working_cap = @min(image.working(&self.legal), scratch_retain_cap);
                },
                .refused => |r| self.whole = .{ .stage = .legalize, .detail = try std.fmt.allocPrint(arena, "{t} {s} for {s}", .{ r.reason, r.name, machine.select.row.name }) },
            }
            lap(times, .legalize, &since);
            return self;
        }

        pub fn deinit(self: *Self) void {
            const gpa = self.legal.gpa;
            self.scratch.deinit();
            gpa.destroy(self.scratch);
            self.legal.deinit();
        }

        pub fn body(self: *const Self, name: []const u8) ?*const low.Function {
            if (self.whole != null) return null;
            return self.legal.body(self.legal.find(name) orelse return null);
        }

        pub fn compile(self: *const Self, gpa: Allocator, arena: Allocator, name: []const u8, times: ?*Times) Allocator.Error!Outcome {
            return self.compileWithScratch(gpa, arena, self.scratch, name, times);
        }

        pub fn compileWithScratch(self: *const Self, gpa: Allocator, arena: Allocator, scratch: *mcfg.Scratch, name: []const u8, times: ?*Times) Allocator.Error!Outcome {
            if (self.refused.get(name)) |refusal| return .{ .refused = refusal };
            if (self.whole) |refusal| return .{ .refused = refusal };
            const symbol = self.legal.find(name) orelse return .{ .refused = .{ .stage = .lower, .detail = "not declared" } };
            const f_body = self.legal.body(symbol) orelse return .{ .refused = .{ .stage = .lower, .detail = "no body" } };
            var refusal: ?image.Refusal = null;
            var observed: image.Observed = .{ .timed = times != null };
            const need = @max(image.room(f_body), self.working_cap);
            if (scratch.capacity() < need) try scratch.reserve(need);
            defer scratch.resetWithin(scratch_retain_cap);
            const compiled = image.compileObservedWith(machine, gpa, scratch, &self.legal, symbol, &refusal, &observed, .{
                .verify = self.verify,
                .frame_pointers = self.frame_pointers,
                .async_unwind = self.async_unwind,
                .optimize_for_size = self.optimize_for_size,
            }) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.Undefined => unreachable,
            };
            const code = compiled orelse return .{ .refused = switch (refusal.?) {
                .select => |selected| .{
                    .stage = .select,
                    .detail = if (selected) |r| try std.fmt.allocPrint(arena, "{s} ({t})", .{ r.name, r.reason }) else "refused",
                    .selected = selected,
                    .operation = if (selected) |r| r.name else null,
                },
                .allocate => |err| .{ .stage = .allocate, .detail = @errorName(err) },
                .check => |kind| .{ .stage = .check, .detail = @tagName(kind) },
                .encode => |err| .{ .stage = .encode, .detail = @errorName(err) },
                .verify_bytes => |why| .{ .stage = .verify_bytes, .detail = try std.fmt.allocPrint(arena, "{f}", .{why}) },
            } };
            if (times) |all| {
                for (observed.ns, all[@backingInt(Phase.select)..][0..observed.ns.len]) |ns, *total| total.* += ns;
                all[@backingInt(Phase.check)] += observed.verify_bytes_ns;
            }
            return .{ .compiled = .{
                .code = code,
                .stats = observed.stats,
                .cost = observed.cost,
                .instructions = observed.instructions,
                .frame_bytes = observed.verified.frame_bytes,
                .verify_bytes_ns = observed.verify_bytes_ns,
                .verified = observed.verified,
            } };
        }
    };
}
