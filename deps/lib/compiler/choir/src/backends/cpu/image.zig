const std = @import("std");
const alloc_arena = @import("alloc_arena");
const isa = @import("isa");
const work_parallel = @import("work").parallel;
const select = @import("select");

pub const select_x64 = @import("select_x64.zig");
pub const select_a64 = @import("select_a64.zig");
pub const select_rv64 = @import("select_rv64.zig");

const low = @import("low");
const mcfg = @import("mcfg");
const fixup = @import("../fixup.zig");
const tldr_image = @import("tldr_image");
const Allocator = std.mem.Allocator;

const layout = @import("layout.zig");
const verify_bytes = @import("verify_bytes.zig");
pub const Code = layout.Code;

pub const Linker = struct {
    architecture: tldr_image.Architecture,
    pad: u8,

    pub fn of(architecture: tldr_image.Architecture) Linker {
        return .{ .architecture = architecture, .pad = tldr_image.bridge.pad(architecture) };
    }
};

pub const Machine = struct {
    select: type,
    binding: type,
    linker: Linker,
    architecture: fixup.Architecture,
    x86_features: isa.x86.spec.Features = isa.x86.spec.v2_features,
    aarch64_features: isa.aarch64.spec.Features = isa.aarch64.spec.v8_1_features,
    vector_bytes: u8 = 16,
    pic: bool = false,
    static: bool = false,

    pub fn requiredFeatures(self: Machine) u32 {
        return switch (self.architecture) {
            .x86_64 => self.x86_features.bits(),
            .aarch64 => self.aarch64_features.bits(),
            .riscv64 => 0,
        };
    }
};

pub const x86_64_linker: Linker = .of(.x86_64);
pub const aarch64_linker: Linker = .of(.aarch64);
pub const riscv64_linker: Linker = .of(.riscv64);

const x86_scalar_features: isa.x86.spec.Features = .{ .cmov = true, .popcnt = true };

pub const x86_64_v2_linux: Machine = .{ .select = select_x64.v2_linux, .binding = select_x64.x64, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = isa.x86.spec.v2_features, .vector_bytes = 16 };
pub const x86_64_v2_linux_pic: Machine = .{ .select = select_x64.v2_linux_pic, .binding = select_x64.x64, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = isa.x86.spec.v2_features, .vector_bytes = 16, .pic = true };
pub const x86_64_v2_linux_scalar: Machine = .{ .select = select_x64.v2_linux_scalar, .binding = select_x64.x64, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = x86_scalar_features, .vector_bytes = 0 };
pub const x86_64_v2_linux_scalar_pic: Machine = .{ .select = select_x64.v2_linux_scalar_pic, .binding = select_x64.x64, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = x86_scalar_features, .vector_bytes = 0, .pic = true };
pub const x86_64_v2_linux_scalar_static: Machine = statically(x86_64_v2_linux_scalar);
pub const x86_64_v2_linux_static: Machine = statically(x86_64_v2_linux);
pub const x86_64_v3_linux_static: Machine = statically(x86_64_v3_linux);
pub const x86_64_v4_linux_static: Machine = statically(x86_64_v4_linux);
pub const x86_64_v2_darwin: Machine = .{ .select = select_x64.v2_darwin, .binding = select_x64.x64, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = isa.x86.spec.v2_features, .vector_bytes = 16 };
pub const x86_64_v2_uefi: Machine = .{ .select = select_x64.v2_uefi, .binding = select_x64.x64, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = isa.x86.spec.v2_features, .vector_bytes = 0 };
pub const x86_64_v2_uefi_scalar: Machine = .{ .select = select_x64.v2_uefi, .binding = select_x64.x64, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = x86_scalar_features, .vector_bytes = 0 };
pub const x86_64_v3_linux: Machine = .{ .select = select_x64.v3_linux, .binding = select_x64.x64.v3, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = isa.x86.spec.v3_features, .vector_bytes = 32 };
pub const x86_64_v3_linux_pic: Machine = .{ .select = select_x64.v3_linux_pic, .binding = select_x64.x64.v3, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = isa.x86.spec.v3_features, .vector_bytes = 32, .pic = true };
pub const x86_64_v3_darwin: Machine = .{ .select = select_x64.v3_darwin, .binding = select_x64.x64.v3, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = isa.x86.spec.v3_features, .vector_bytes = 32 };
pub const x86_64_v4_linux: Machine = .{ .select = select_x64.v4_linux, .binding = select_x64.x64.v4, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = isa.x86.spec.v4_features, .vector_bytes = 64 };
pub const x86_64_v4_linux_pic: Machine = .{ .select = select_x64.v4_linux_pic, .binding = select_x64.x64.v4, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = isa.x86.spec.v4_features, .vector_bytes = 64, .pic = true };
pub const x86_64_v4_darwin: Machine = .{ .select = select_x64.v4_darwin, .binding = select_x64.x64.v4, .linker = x86_64_linker, .architecture = .x86_64, .x86_features = isa.x86.spec.v4_features, .vector_bytes = 64 };
pub const aarch64_v8_1_linux: Machine = .{ .select = select_a64.linux, .binding = select_a64.a64, .linker = aarch64_linker, .architecture = .aarch64, .aarch64_features = isa.aarch64.spec.v8_1_features, .vector_bytes = 16 };
pub const aarch64_v8_1_darwin: Machine = .{ .select = select_a64.darwin, .binding = select_a64.a64, .linker = aarch64_linker, .architecture = .aarch64, .aarch64_features = isa.aarch64.spec.v8_1_features, .vector_bytes = 16 };

pub const x86_64_linux: Machine = x86_64_v2_linux;
pub const x86_64_darwin: Machine = x86_64_v2_darwin;
pub const aarch64_linux: Machine = aarch64_v8_1_linux;
pub const aarch64_darwin: Machine = aarch64_v8_1_darwin;
pub const riscv64_linux: Machine = .{ .select = select_rv64.linux, .binding = select_rv64.rv64, .linker = riscv64_linker, .architecture = .riscv64 };

fn statically(comptime base: Machine) Machine {
    var m = base;
    m.static = true;
    return m;
}

pub fn nativeVectorBytes() u32 {
    return tldr_image.host.hostVectorBytes();
}

pub fn vectorWidthForElementBytes(vector_bytes: u32, element_bytes: u32) ?u32 {
    if (element_bytes == 0 or vector_bytes < element_bytes * 2) return null;
    const lanes = vector_bytes / element_bytes;
    if (!std.math.isPowerOfTwo(lanes) or lanes < 2) return null;
    return lanes;
}

pub fn onHost(comptime architecture: fixup.Architecture) Machine {
    const darwin = @import("builtin").os.tag.isDarwin();
    return switch (architecture) {
        .x86_64 => if (darwin) x86_64_darwin else x86_64_linux,
        .aarch64 => if (darwin) aarch64_darwin else aarch64_linux,
        .riscv64 => riscv64_linux,
    };
}

pub const host: Machine = onHost(switch (@import("builtin").cpu.arch) {
    .aarch64 => .aarch64,
    .riscv64 => .riscv64,
    else => .x86_64,
});

pub const row = &host.select.row;

pub const Refusal = union(enum) {
    select: ?select.Refusal,
    allocate: anyerror,
    check: mcfg.checker.RefusalKind,
    encode: anyerror,
    verify_bytes: verify_bytes.Refusal,

    pub fn format(self: Refusal, w: *std.Io.Writer) std.Io.Writer.Error!void {
        switch (self) {
            .select => |r| if (r) |s| try w.print("select {s} ({t})", .{ s.name, s.reason }) else try w.writeAll("select"),
            .allocate => |err| try w.print("allocate {t}", .{err}),
            .check => |kind| try w.print("checker {t}", .{kind}),
            .encode => |err| try w.print("encode {t}", .{err}),
            .verify_bytes => |refusal| try refusal.format(w),
        }
    }
};

pub fn compile(gpa: Allocator, m: *const low.Module, symbol: low.SymbolId, refusal: *?Refusal) !?Code {
    return compileFor(host, gpa, m, symbol, refusal);
}

pub const Step = enum { select, allocate, check, encode };

pub const Observed = struct {
    timed: bool = true,
    verified: verify_bytes.Report = .{},
    verify_bytes_ns: u64 = 0,
    ns: [@typeInfo(Step).@"enum".field_names.len]u64 = @splat(0),
    stats: mcfg.alloc.Stats = .{},
    cost: mcfg.checker.Cost = .{},
    instructions: u32 = 0,

    fn lap(self: *Observed, step: Step, since: *i128) void {
        if (!self.timed) return;
        const at = work_parallel.nowNanos(null);
        self.ns[@backingInt(step)] += @intCast(at - since.*);
        since.* = at;
    }
};

pub fn slots(f: *const low.Function) layout.Slot {
    var widest: u8 = 0;
    for (f.insts.items(.ty)) |t| {
        if (t.isVector() and t.element() != .i1) widest = @max(widest, t.bytes());
    }
    if (widest > 32) return .wide512;
    if (widest > 16) return .wide256;
    if (widest != 0) return .whole;
    return .word;
}

pub fn room(f: *const low.Function) usize {
    return (32 << 10) + 768 * @as(usize, f.instCount());
}

pub const CompileError = error{ OutOfMemory, Undefined };

pub fn working(m: *const low.Module) usize {
    var most: usize = 0;
    for (m.bodies.items) |*f| most = @max(most, room(f));
    return most;
}

pub fn compileFor(comptime machine: Machine, gpa: Allocator, m: *const low.Module, symbol: low.SymbolId, refusal: *?Refusal) !?Code {
    var scratch = mcfg.Scratch.init(gpa);
    defer scratch.deinit();
    if (m.body(symbol)) |f| try scratch.reserve(room(f));
    return compileObserved(machine, gpa, &scratch, m, symbol, refusal, null);
}

pub const CompileOptions = struct {
    verify: bool = true,
    frame_pointers: bool = true,
    async_unwind: bool = false,
    optimize_for_size: bool = false,
};

fn hasFrameAddr(f: *const low.Function) bool {
    for (f.insts.items(.op)) |op| {
        if (op == .frame_addr) return true;
    }
    return false;
}

pub fn compileObserved(comptime machine: Machine, gpa: Allocator, region: *mcfg.Scratch, m: *const low.Module, symbol: low.SymbolId, refusal: *?Refusal, observed: ?*Observed) CompileError!?Code {
    return compileObservedWith(machine, gpa, region, m, symbol, refusal, observed, .{});
}

pub fn compileObservedWith(comptime machine: Machine, gpa: Allocator, region: *mcfg.Scratch, m: *const low.Module, symbol: low.SymbolId, refusal: *?Refusal, observed: ?*Observed, options: CompileOptions) CompileError!?Code {
    const f = m.body(symbol) orelse return error.Undefined;
    const code = if (comptime @hasDecl(machine.binding, "encodeConfigured")) blk: {
        const cfg: layout.EncodeConfig = .{
            .slot = slots(f),
            .static = machine.static,
            .frame_pointers = options.frame_pointers,
            .async_unwind = options.async_unwind,
            .optimize_for_size = options.optimize_for_size,
        };
        break :blk try compileBodyWith(machine, region, m, f, m.symbols.items[symbol].name, &machine.binding.target, machine.binding.encodeConfigured, cfg, refusal, observed, options) orelse return null;
    } else blk: {
        const encode = if (machine.static) machine.binding.encodeStatic else machine.binding.encodeSlots;
        break :blk try compileBodyWith(machine, region, m, f, m.symbols.items[symbol].name, &machine.binding.target, encode, slots(f), refusal, observed, options) orelse return null;
    };
    var since: i128 = if (observed != null and observed.?.timed) work_parallel.nowNanos(null) else 0;
    const owned = try code.copy(gpa);
    if (observed) |o| o.lap(.encode, &since);
    return owned;
}

pub fn compileBody(
    comptime machine: Machine,
    region: *mcfg.Scratch,
    m: *const low.Module,
    f: *const low.Function,
    name: []const u8,
    target: *const mcfg.Target,
    comptime encode: anytype,
    encoding: anytype,
    refusal: *?Refusal,
    observed: ?*Observed,
) Allocator.Error!?Code {
    return compileBodyWith(machine, region, m, f, name, target, encode, encoding, refusal, observed, .{});
}

pub fn compileBodyWith(
    comptime machine: Machine,
    region: *mcfg.Scratch,
    m: *const low.Module,
    f: *const low.Function,
    name: []const u8,
    target: *const mcfg.Target,
    comptime encode: anytype,
    encoding: anytype,
    refusal: *?Refusal,
    observed: ?*Observed,
    options: CompileOptions,
) Allocator.Error!?Code {
    const scratch = region.allocator();
    var since: i128 = if (observed != null and observed.?.timed) work_parallel.nowNanos(null) else 0;
    var selected: ?select.Refusal = null;
    const mf = machine.select.Selector.run(scratch, m, f, target, &selected) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        refusal.* = .{ .select = selected };
        return null;
    };
    if (observed) |o| o.lap(.select, &since);
    const binding_force_fp = if (comptime @hasDecl(machine.binding, "requiresFramePointer"))
        machine.binding.requiresFramePointer(&mf)
    else
        false;
    const force_fp = mf.bare_entry or mf.win64_unwind or mf.seh_unwind or hasFrameAddr(f) or binding_force_fp;
    const effective_target: *const mcfg.Target = if (@TypeOf(encoding) == layout.EncodeConfig and !encoding.frame_pointers and !force_fp and @hasDecl(machine.binding, "omit_fp_target"))
        &machine.binding.omit_fp_target
    else
        target;
    const a = mcfg.allocate(scratch, &mf, effective_target, .{}) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        refusal.* = .{ .allocate = err };
        return null;
    };
    if (observed) |o| o.lap(.allocate, &since);
    var cost: mcfg.checker.Cost = .{};
    if (options.verify) {
        const verdict = blk: {
            region.enter();
            defer region.leave();
            break :blk try mcfg.check(region.working(), &mf, &a, effective_target, .{ .mode = .certify }, &cost);
        };
        if (observed) |o| o.lap(.check, &since);
        if (verdict != .accepted) {
            refusal.* = .{ .check = verdict.refused.kind };
            return null;
        }
    }
    const effective_encoding = if (@TypeOf(encoding) == layout.EncodeConfig) blk: {
        var cfg = encoding;
        if (force_fp) cfg.frame_pointers = true;
        break :blk cfg;
    } else encoding;
    var code = encode(scratch, &mf, &a, effective_encoding) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        refusal.* = .{ .encode = err };
        return null;
    };
    if (observed) |o| {
        o.lap(.encode, &since);
        o.stats = a.stats;
        o.cost = cost;
        o.instructions = @intCast(mf.insts.len);
    }
    if (options.verify or (machine.architecture == .x86_64 and !machine.x86_features.sse)) {
        const verdict_bytes = try verify_bytes.verifyCode(scratch, machine.architecture, &code, .{
            .function = name,
            .symbol_count = m.symbols.items.len,
            .x86_features = machine.x86_features,
            .aarch64_features = machine.aarch64_features,
        });
        switch (verdict_bytes) {
            .verified => |report| {
                code.required_features = report.observed_features;
                if (observed) |o| {
                    o.verified = report;
                    if (o.timed) o.verify_bytes_ns = @intCast(work_parallel.nowNanos(null) - since);
                }
            },
            .refused => |why| {
                refusal.* = .{ .verify_bytes = why };
                return null;
            },
        }
    } else {
        code.required_features = machine.requiredFeatures();
        if (observed) |o| {
            o.verified = .{
                .frame_bytes = code.frame_bytes,
                .instructions = code.instructions,
                .observed_features = code.required_features,
            };
        }
    }
    return code;
}

pub const Piece = struct { symbol: low.SymbolId, code: *const Code };

pub const Resolver = struct {
    context: *anyopaque,
    resolve: *const fn (context: *anyopaque, symbol: low.SymbolId) ?usize,
};

pub const Dropped = struct {
    symbol: low.SymbolId,
    callee: low.SymbolId,
    reason: Reason = .unresolved,

    pub const Reason = enum {
        unresolved,
        thread_local,

        pub fn why(self: Reason) []const u8 {
            return switch (self) {
                .unresolved => "the symbol did not resolve",
                .thread_local => "an in-memory image cannot give each thread its own copy of a thread-local variable; an object linked into an executable can",
            };
        }
    };
};

const executable_policy: tldr_image.host.ExecutablePolicy = if (@import("builtin").os.tag == .macos) .macos_non_hardened else .linux;

pub const Loaded = struct {
    table: tldr_image.Table,
    handle: tldr_image.Handle,
    entries: std.AutoArrayHashMapUnmanaged(low.SymbolId, usize) = .empty,
    data: []u8 = &.{},
    initial: []u8 = &.{},

    pub fn address(self: *const Loaded, symbol: low.SymbolId) ?usize {
        return self.entries.get(symbol);
    }

    pub fn reset(self: *Loaded) void {
        @memcpy(self.data, self.initial);
    }

    pub fn deinit(self: *Loaded, gpa: Allocator) void {
        self.table.deinit();
        self.entries.deinit(gpa);
        gpa.free(self.initial);
    }
};

const Node = struct {
    symbol: low.SymbolId,
    piece: ?usize,
    live: bool = true,
};

fn placeable(m: *const low.Module, symbol: low.SymbolId) bool {
    const s = m.symbol(symbol);
    return s.kind == .data and s.linkage != .import and s.def != low.module.none;
}

fn references(m: *const low.Module, pieces: []const Piece, n: Node, buffer: *std.ArrayList(low.SymbolId), gpa: Allocator) ![]const low.SymbolId {
    buffer.clearRetainingCapacity();
    if (n.piece) |k| {
        for (pieces[k].code.relocs.items) |site| if (site.symbol != Code.Reloc.own) try buffer.append(gpa, @intCast(site.symbol));
    } else {
        for (m.data.items[m.symbol(n.symbol).def].relocs) |r| try buffer.append(gpa, r.symbol);
    }
    return buffer.items;
}

pub fn load(gpa: Allocator, m: *const low.Module, pieces: []const Piece, resolver: Resolver, dropped: *std.ArrayList(Dropped)) !Loaded {
    return loadFor(host.linker, gpa, m, pieces, resolver, dropped);
}

pub fn loadFor(comptime linker: Linker, gpa: Allocator, m: *const low.Module, pieces: []const Piece, resolver: Resolver, dropped: *std.ArrayList(Dropped)) !Loaded {
    var nodes: std.AutoArrayHashMapUnmanaged(low.SymbolId, Node) = .empty;
    defer nodes.deinit(gpa);
    var external: std.AutoArrayHashMapUnmanaged(low.SymbolId, ?usize) = .empty;
    defer external.deinit(gpa);
    var buffer: std.ArrayList(low.SymbolId) = .empty;
    defer buffer.deinit(gpa);
    for (pieces, 0..) |p, k| try nodes.put(gpa, p.symbol, .{ .symbol = p.symbol, .piece = k });

    var next: usize = 0;
    while (next < nodes.count()) : (next += 1) {
        for (try references(m, pieces, nodes.values()[next], &buffer, gpa)) |target| {
            if (nodes.contains(target) or external.contains(target)) continue;
            if (placeable(m, target)) {
                try nodes.put(gpa, target, .{ .symbol = target, .piece = null });
            } else try external.put(gpa, target, if (m.symbol(target).kind == .tls) null else resolver.resolve(resolver.context, target));
        }
    }

    var changed = true;
    while (changed) {
        changed = false;
        for (nodes.values()) |*n| {
            if (!n.live) continue;
            for (try references(m, pieces, n.*, &buffer, gpa)) |target| {
                const available = if (nodes.get(target)) |t| t.live else external.get(target).? != null;
                if (available) continue;
                n.live = false;
                try dropped.append(gpa, .{ .symbol = n.symbol, .callee = target, .reason = if (m.symbol(target).kind == .tls) .thread_local else .unresolved });
                changed = true;
                break;
            }
        }
    }

    var live: std.ArrayList(Piece) = .empty;
    defer live.deinit(gpa);
    for (nodes.values()) |n| {
        if (n.live) if (n.piece) |k| try live.append(gpa, pieces[k]);
    }
    var undescribed: std.ArrayList(Dropped) = .empty;
    defer undescribed.deinit(gpa);
    var described = try describeFor(linker, gpa, m, live.items, &undescribed);
    defer described.deinit();
    std.debug.assert(undescribed.items.len == 0);

    var name_bytes: usize = 0;
    for (described.imports) |import| name_bytes += import.name.len;
    var table = try tldr_image.Table.init(gpa, .{
        .images = 1,
        .mapped_bytes = std.math.maxInt(u32),
        .external_symbols = @intCast(@max(described.imports.len, 1)),
        .external_name_bytes = @intCast(@max(name_bytes, 1)),
        .sections = @intCast(@max(described.sections.len, 1)),
        .imports = @intCast(@max(described.imports.len, 1)),
        .relocations = @intCast(@max(described.relocations.len, 1)),
    }, tldr_image.host.mapper(executable_policy));
    errdefer table.deinit();
    for (described.imports) |import| try table.bind(import.name, external.get(m.find(import.name).?).?.?);
    const description: tldr_image.Description = .{
        .architecture = linker.architecture,
        .required_features = described.required_features,
        .sections = described.sections,
        .symbols = described.symbols,
        .imports = described.imports,
        .relocations = described.relocations,
    };
    const handle = try table.load(&description);
    var entries: std.AutoArrayHashMapUnmanaged(low.SymbolId, usize) = .empty;
    errdefer entries.deinit(gpa);
    for (described.functions, 0..) |symbol, index| {
        try entries.put(gpa, symbol, (try table.symbol(handle, @intCast(index))).address);
    }
    const data = try table.writableData(handle);
    return .{ .table = table, .handle = handle, .entries = entries, .data = data, .initial = try gpa.dupe(u8, data) };
}

pub const Described = struct {
    arena: alloc_arena.Arena,
    required_features: u32 = 0,
    sections: []const tldr_image.Section = &.{},
    symbols: []const tldr_image.Symbol = &.{},
    imports: []const tldr_image.Import = &.{},
    relocations: []const tldr_image.Relocation = &.{},
    functions: []const low.SymbolId = &.{},

    pub fn view(self: *const Described, architecture: fixup.Architecture) tldr_image.Description {
        return .{
            .architecture = switch (architecture) {
                .x86_64 => .x86_64,
                .aarch64 => .aarch64,
                .riscv64 => .riscv64,
            },
            .required_features = self.required_features,
            .sections = self.sections,
            .symbols = self.symbols,
            .imports = self.imports,
            .relocations = self.relocations,
        };
    }

    pub fn deinit(self: *Described) void {
        self.arena.deinit();
    }
};

const Placed = struct { section: u16, offset: u64 };

const Sections = struct {
    code: std.ArrayList(u8) = .empty,
    rodata: std.ArrayList(u8) = .empty,
    data: std.ArrayList(u8) = .empty,
    code_alignment: u32 = 16,
    rodata_alignment: u32 = 1,
    data_alignment: u32 = 8,

    fn place(self: *Sections, gpa: Allocator, object: low.module.Data) !Placed {
        const alignment: u32 = @as(u32, 1) << @intCast(object.align_log2);
        if (alignment > tldr_image.max_alignment) return error.DataAlignment;
        const into, const bound, const section: u16 = if (object.writable)
            .{ &self.data, &self.data_alignment, 2 }
        else
            .{ &self.rodata, &self.rodata_alignment, 1 };
        bound.* = @max(bound.*, alignment);
        try into.appendNTimes(gpa, 0, std.mem.alignForward(usize, into.items.len, alignment) - into.items.len);
        const offset = into.items.len;
        try into.appendSlice(gpa, object.bytes);
        try into.appendNTimes(gpa, 0, @max(object.size, 1) - object.bytes.len);
        return .{ .section = section, .offset = offset };
    }
};

pub fn describe(gpa: Allocator, m: *const low.Module, pieces: []const Piece, dropped: *std.ArrayList(Dropped)) !Described {
    return describeFor(host.linker, gpa, m, pieces, dropped);
}

pub fn describeFor(comptime linker: Linker, gpa: Allocator, m: *const low.Module, pieces: []const Piece, dropped: *std.ArrayList(Dropped)) !Described {
    var described: Described = .{ .arena = .init(gpa) };
    errdefer described.deinit();
    const arena = described.arena.allocator();
    if (pieces.len == 0) return described;

    var nodes: std.AutoArrayHashMapUnmanaged(low.SymbolId, Node) = .empty;
    defer nodes.deinit(gpa);
    var external: std.AutoArrayHashMapUnmanaged(low.SymbolId, u32) = .empty;
    defer external.deinit(gpa);
    var buffer: std.ArrayList(low.SymbolId) = .empty;
    defer buffer.deinit(gpa);
    var imports: std.ArrayList(tldr_image.Import) = .empty;
    for (pieces, 0..) |p, k| try nodes.put(gpa, p.symbol, .{ .symbol = p.symbol, .piece = k });
    var next: usize = 0;
    while (next < nodes.count()) : (next += 1) {
        const n = nodes.values()[next];
        for (try references(m, pieces, n, &buffer, gpa)) |target| {
            if (nodes.contains(target) or external.contains(target)) continue;
            const s = m.symbol(target);
            if (s.kind == .tls) {
                try dropped.append(gpa, .{ .symbol = n.symbol, .callee = target, .reason = .thread_local });
                continue;
            }
            if (placeable(m, target)) {
                try nodes.put(gpa, target, .{ .symbol = target, .piece = null });
                continue;
            }
            try external.put(gpa, target, @intCast(imports.items.len));
            try imports.append(arena, .{ .name = try arena.dupe(u8, s.name), .kind = if (s.kind == .function) .function else .object });
        }
    }
    if (dropped.items.len != 0) return described;

    var sections: Sections = .{};
    defer {
        sections.code.deinit(gpa);
        sections.rodata.deinit(gpa);
        sections.data.deinit(gpa);
    }
    var placed: std.AutoArrayHashMapUnmanaged(low.SymbolId, Placed) = .empty;
    defer placed.deinit(gpa);
    var symbols: std.ArrayList(tldr_image.Symbol) = .empty;
    var functions: std.ArrayList(low.SymbolId) = .empty;
    for (nodes.values()) |n| {
        if (n.piece) |k| {
            const code = pieces[k].code.bytes.items;
            sections.code_alignment = @max(sections.code_alignment, pieces[k].code.alignment);
            try sections.code.appendNTimes(gpa, linker.pad, std.mem.alignForward(usize, sections.code.items.len, pieces[k].code.alignment) - sections.code.items.len);
            const offset = sections.code.items.len;
            try placed.put(gpa, n.symbol, .{ .section = 0, .offset = offset });
            try sections.code.appendSlice(gpa, code);
            try symbols.append(arena, .{ .name = try arena.dupe(u8, m.symbol(n.symbol).name), .section = 0, .offset = offset, .size = code.len, .kind = .function });
            try functions.append(arena, n.symbol);
        } else try placed.put(gpa, n.symbol, try sections.place(gpa, m.data.items[m.symbol(n.symbol).def]));
    }

    var relocations: std.ArrayList(tldr_image.Relocation) = .empty;
    const Locate = struct {
        placed: *const std.AutoArrayHashMapUnmanaged(low.SymbolId, Placed),
        external: *const std.AutoArrayHashMapUnmanaged(low.SymbolId, u32),
        fn of(self: @This(), symbol: low.SymbolId) tldr_image.Target {
            if (self.placed.get(symbol)) |at| return .{ .local = .{ .section = at.section, .offset = at.offset } };
            return .{ .import = self.external.get(symbol).? };
        }
    };
    const locate: Locate = .{ .placed = &placed, .external = &external };
    var got: std.AutoArrayHashMapUnmanaged(low.SymbolId, u64) = .empty;
    defer got.deinit(gpa);
    for (nodes.values()) |n| {
        const k = n.piece orelse continue;
        const start = placed.get(n.symbol).?.offset;
        for (pieces[k].code.relocs.items) |site| {
            const symbol: low.SymbolId = if (site.symbol == Code.Reloc.own) n.symbol else @intCast(site.symbol);
            if (site.site.got) {
                const entry = try got.getOrPut(gpa, symbol);
                if (!entry.found_existing) {
                    try sections.data.appendNTimes(gpa, 0, std.mem.alignForward(usize, sections.data.items.len, 8) - sections.data.items.len);
                    entry.value_ptr.* = sections.data.items.len;
                    try sections.data.appendNTimes(gpa, 0, 8);
                    try relocations.append(arena, .{ .section = 2, .offset = entry.value_ptr.*, .target = locate.of(symbol), .kind = .abs64, .addend = 0 });
                }
            }
            const target: tldr_image.Target = if (site.site.got) .{ .local = .{ .section = 2, .offset = got.get(symbol).? } } else locate.of(symbol);
            const kind: tldr_image.Kind = if (site.branch) .branch else .site;
            try relocations.append(arena, .{ .section = 0, .offset = start + site.offset, .target = target, .kind = kind, .addend = site.addend, .site = site.site });
        }
    }
    try sections.code.appendNTimes(gpa, linker.pad, std.mem.alignForward(usize, sections.code.items.len, 16) - sections.code.items.len);
    for (nodes.values()) |n| {
        if (n.piece != null) continue;
        const at = placed.get(n.symbol).?;
        for (m.data.items[m.symbol(n.symbol).def].relocs) |r| {
            try relocations.append(arena, .{ .section = at.section, .offset = at.offset + r.offset, .target = locate.of(r.symbol), .kind = .abs64, .addend = r.addend });
        }
    }

    const built = [3]tldr_image.Section{
        .{ .access = .code, .bytes = sections.code.items, .size = sections.code.items.len, .alignment = sections.code_alignment },
        .{ .access = .rodata, .bytes = sections.rodata.items, .size = sections.rodata.items.len, .alignment = sections.rodata_alignment },
        .{ .access = .data, .bytes = sections.data.items, .size = sections.data.items.len, .alignment = sections.data_alignment },
    };
    var required_features: u32 = 0;
    for (pieces) |p| required_features |= p.code.required_features;
    const bridged = try tldr_image.bridge.bridged(arena, &.{
        .architecture = linker.architecture,
        .required_features = required_features,
        .sections = &built,
        .symbols = symbols.items,
        .imports = imports.items,
        .relocations = relocations.items,
    });
    const all = try arena.alloc(tldr_image.Section, built.len);
    for (all, bridged.sections, built) |*section, result, given| {
        section.* = result;
        if (result.bytes.ptr == given.bytes.ptr) section.bytes = try arena.dupe(u8, given.bytes);
    }
    described.required_features = bridged.required_features;
    described.sections = all;
    described.symbols = bridged.symbols;
    described.imports = bridged.imports;
    described.relocations = bridged.relocations;
    described.functions = functions.items;
    return described;
}
