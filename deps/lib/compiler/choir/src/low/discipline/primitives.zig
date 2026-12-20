const std = @import("std");
const op_mod = @import("../op.zig");
const module_mod = @import("../module.zig");
const function_mod = @import("../function.zig");
const builder_mod = @import("../builder.zig");

const Op = op_mod.Op;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const Loc = function_mod.Loc;
const Builder = builder_mod.Builder;
const none = function_mod.none;

pub const prefix = "discipline.";
pub const acquire_name = "discipline.acquire";
pub const release_name = "discipline.release";
pub const transfer_name = "discipline.transfer";
pub const phase_name = "discipline.phase";
pub const foreign_name = "discipline.foreign";

pub const OwnerId = u32;
pub const ResourceId = u32;
pub const BoundaryId = u32;

pub const no_owner: OwnerId = std.math.maxInt(u32);
pub const foreign_owner: OwnerId = std.math.maxInt(u32) - 1;

pub const Phase = enum(u8) {
    init = 0,
    steady = 1,
    teardown = 2,

    pub fn fromInt(v: u64) ?Phase {
        return switch (v) {
            0 => .init,
            1 => .steady,
            2 => .teardown,
            else => null,
        };
    }
};

pub const ResourceKind = enum(u8) {
    memory = 0,
    thread = 1,
    descriptor = 2,
    handle = 3,
    region = 4,
    custom = 5,

    pub fn fromInt(v: u64) ?ResourceKind {
        return switch (v) {
            0 => .memory,
            1 => .thread,
            2 => .descriptor,
            3 => .handle,
            4 => .region,
            5 => .custom,
            else => null,
        };
    }

    pub fn isStorage(self: ResourceKind) bool {
        return self == .memory or self == .region;
    }
};

pub const BoundaryKind = enum(u8) {
    opaque_call = 0,
    blocking_wait = 1,
    owned_wait = 2,
    thread_spawn = 3,
    thread_join = 4,
    thread_detach = 5,
    dynamic_alloc = 6,
    dynamic_free = 7,
    environment = 8,

    pub fn fromInt(v: u64) ?BoundaryKind {
        return switch (v) {
            0 => .opaque_call,
            1 => .blocking_wait,
            2 => .owned_wait,
            3 => .thread_spawn,
            4 => .thread_join,
            5 => .thread_detach,
            6 => .dynamic_alloc,
            7 => .dynamic_free,
            8 => .environment,
            else => null,
        };
    }
};

pub const OpKind = enum(u3) {
    acquire,
    release,
    transfer,
    phase,
    foreign,
};

pub fn isDisciplineName(name: []const u8) bool {
    return std.mem.startsWith(u8, name, prefix);
}

pub fn classifyName(name: []const u8) ?OpKind {
    if (!isDisciplineName(name)) return null;
    if (std.mem.eql(u8, name, acquire_name)) return .acquire;
    if (std.mem.eql(u8, name, release_name)) return .release;
    if (std.mem.eql(u8, name, transfer_name)) return .transfer;
    if (std.mem.eql(u8, name, phase_name)) return .phase;
    if (std.mem.eql(u8, name, foreign_name)) return .foreign;
    return null;
}

pub fn isDisciplineOp(m: *const Module, o: Op) bool {
    if (o.isCore()) return false;
    return isDisciplineName(m.opName(o));
}

pub fn classifyOp(m: *const Module, o: Op) ?OpKind {
    if (o.isCore()) return null;
    return classifyName(m.opName(o));
}

pub const Emitter = struct {
    acquire_op: ?Op = null,
    release_op: ?Op = null,
    transfer_op: ?Op = null,
    phase_op: ?Op = null,
    foreign_op: ?Op = null,

    pub const EmitError = builder_mod.Error || error{DuplicateIntrinsic};

    fn ensureAcquire(self: *Emitter, m: *Module) error{ OutOfMemory, DuplicateIntrinsic }!Op {
        if (self.acquire_op) |o| return o;
        if (m.findIntrinsic(acquire_name)) |o| {
            self.acquire_op = o;
            return o;
        }
        const o = try m.intrinsic(.{
            .name = acquire_name,
            .operands = &.{ .i64, .i64, .i64, .ptr },
            .result = .ptr,
            .effect = .writes,
        });
        self.acquire_op = o;
        return o;
    }

    fn ensureRelease(self: *Emitter, m: *Module) error{ OutOfMemory, DuplicateIntrinsic }!Op {
        if (self.release_op) |o| return o;
        if (m.findIntrinsic(release_name)) |o| {
            self.release_op = o;
            return o;
        }
        const o = try m.intrinsic(.{
            .name = release_name,
            .operands = &.{ .i64, .ptr },
            .result = .none,
            .effect = .writes,
        });
        self.release_op = o;
        return o;
    }

    fn ensureTransfer(self: *Emitter, m: *Module) error{ OutOfMemory, DuplicateIntrinsic }!Op {
        if (self.transfer_op) |o| return o;
        if (m.findIntrinsic(transfer_name)) |o| {
            self.transfer_op = o;
            return o;
        }
        const o = try m.intrinsic(.{
            .name = transfer_name,
            .operands = &.{ .ptr, .i64 },
            .result = .none,
            .effect = .writes,
        });
        self.transfer_op = o;
        return o;
    }

    fn ensurePhase(self: *Emitter, m: *Module) error{ OutOfMemory, DuplicateIntrinsic }!Op {
        if (self.phase_op) |o| return o;
        if (m.findIntrinsic(phase_name)) |o| {
            self.phase_op = o;
            return o;
        }
        const o = try m.intrinsic(.{
            .name = phase_name,
            .operands = &.{ .i64, .i64 },
            .result = .none,
            .effect = .writes,
        });
        self.phase_op = o;
        return o;
    }

    fn ensureForeign(self: *Emitter, m: *Module) error{ OutOfMemory, DuplicateIntrinsic }!Op {
        if (self.foreign_op) |o| return o;
        if (m.findIntrinsic(foreign_name)) |o| {
            self.foreign_op = o;
            return o;
        }
        const o = try m.intrinsic(.{
            .name = foreign_name,
            .operands = &.{ .i64, .i64, .ptr },
            .result = .none,
            .effect = .writes,
        });
        self.foreign_op = o;
        return o;
    }

    pub fn acquire(
        self: *Emitter,
        m: *Module,
        b: *Builder,
        owner: OwnerId,
        kind: ResourceKind,
        demand: Value,
        resource: Value,
    ) EmitError!Value {
        const o = try self.ensureAcquire(m);
        const owner_v = try b.iconst(.i64, owner);
        const kind_v = try b.iconst(.i64, @backingInt(kind));
        return b.intrinsic(o, &.{ owner_v, kind_v, demand, resource });
    }

    pub fn acquireConst(
        self: *Emitter,
        m: *Module,
        b: *Builder,
        owner: OwnerId,
        kind: ResourceKind,
        demand_bytes: u64,
        resource: Value,
    ) EmitError!Value {
        const demand_v = try b.iconstBits(.i64, demand_bytes);
        return self.acquire(m, b, owner, kind, demand_v, resource);
    }

    pub fn release(
        self: *Emitter,
        m: *Module,
        b: *Builder,
        owner: OwnerId,
        resource: Value,
    ) EmitError!void {
        const o = try self.ensureRelease(m);
        const owner_v = try b.iconst(.i64, owner);
        _ = try b.intrinsic(o, &.{ owner_v, resource });
    }

    pub fn transfer(
        self: *Emitter,
        m: *Module,
        b: *Builder,
        resource: Value,
        destination: OwnerId,
    ) EmitError!void {
        const o = try self.ensureTransfer(m);
        const dest_v = try b.iconst(.i64, destination);
        _ = try b.intrinsic(o, &.{ resource, dest_v });
    }

    pub fn phase(
        self: *Emitter,
        m: *Module,
        b: *Builder,
        owner: OwnerId,
        next: Phase,
    ) EmitError!void {
        const o = try self.ensurePhase(m);
        const owner_v = try b.iconst(.i64, owner);
        const phase_v = try b.iconst(.i64, @backingInt(next));
        _ = try b.intrinsic(o, &.{ owner_v, phase_v });
    }

    pub fn foreign(
        self: *Emitter,
        m: *Module,
        b: *Builder,
        boundary: BoundaryId,
        kind: BoundaryKind,
        subject: ?Value,
    ) EmitError!void {
        const o = try self.ensureForeign(m);
        const boundary_v = try b.iconst(.i64, boundary);
        const kind_v = try b.iconst(.i64, @backingInt(kind));
        const ptr_v = subject orelse try b.convert(.int_to_ptr, .ptr, try b.iconst(.i64, 0));
        _ = try b.intrinsic(o, &.{ boundary_v, kind_v, ptr_v });
    }
};

pub const Event = union(enum) {
    acquire: struct {
        inst: Value,
        owner: ?OwnerId,
        kind: ResourceKind,
        demand_val: Value,
        demand_const: ?u64,
        resource_in: Value,
    },
    release: struct {
        inst: Value,
        owner: ?OwnerId,
        resource: Value,
    },
    transfer: struct {
        inst: Value,
        resource: Value,
        destination: ?OwnerId,
    },
    phase: struct {
        inst: Value,
        owner: ?OwnerId,
        next: Phase,
    },
    foreign: struct {
        inst: Value,
        boundary: ?BoundaryId,
        kind: BoundaryKind,
        subject: Value,
    },
};

fn constU64(f: *const Function, v: Value) ?u64 {
    if (v >= f.instCount()) return null;
    if (f.op(v) != .iconst) return null;
    return f.iconstValue(v);
}

fn constU32(f: *const Function, v: Value) ?u32 {
    const raw = constU64(f, v) orelse return null;
    return std.math.cast(u32, raw);
}

pub fn decode(m: *const Module, f: *const Function, i: Value) ?Event {
    const kind = classifyOp(m, f.op(i)) orelse return null;
    const args = f.operandList(i);
    return switch (kind) {
        .acquire => {
            if (args.len != 4) return null;
            const res_kind = ResourceKind.fromInt(constU64(f, args[1]) orelse return null) orelse return null;
            return .{ .acquire = .{
                .inst = i,
                .owner = constU32(f, args[0]),
                .kind = res_kind,
                .demand_val = args[2],
                .demand_const = constU64(f, args[2]),
                .resource_in = args[3],
            } };
        },
        .release => {
            if (args.len != 2) return null;
            return .{ .release = .{
                .inst = i,
                .owner = constU32(f, args[0]),
                .resource = args[1],
            } };
        },
        .transfer => {
            if (args.len != 2) return null;
            return .{ .transfer = .{
                .inst = i,
                .resource = args[0],
                .destination = constU32(f, args[1]),
            } };
        },
        .phase => {
            if (args.len != 2) return null;
            const next = Phase.fromInt(constU64(f, args[1]) orelse return null) orelse return null;
            return .{ .phase = .{
                .inst = i,
                .owner = constU32(f, args[0]),
                .next = next,
            } };
        },
        .foreign => {
            if (args.len != 3) return null;
            const b_kind = BoundaryKind.fromInt(constU64(f, args[1]) orelse return null) orelse return null;
            return .{ .foreign = .{
                .inst = i,
                .boundary = constU32(f, args[0]),
                .kind = b_kind,
                .subject = args[2],
            } };
        },
    };
}

pub const Restriction = enum(u4) {
    storage_after_seal = 0,
    boundary_wait_steady = 1,
    no_recursion = 2,
    known_call_targets = 3,
    bounded_loops = 4,
    startup_only_threads = 5,
    no_dynamic_attachment = 6,
    no_task_termination = 7,
    stack_budget = 8,
    demand_budget = 9,
};

pub const RestrictionSet = packed struct(u16) {
    storage_after_seal: bool = false,
    boundary_wait_steady: bool = false,
    no_recursion: bool = false,
    known_call_targets: bool = false,
    bounded_loops: bool = false,
    startup_only_threads: bool = false,
    no_dynamic_attachment: bool = false,
    no_task_termination: bool = false,
    stack_budget: bool = false,
    demand_budget: bool = false,
    reserved: u6 = 0,

    pub fn baseline() RestrictionSet {
        return .{
            .storage_after_seal = true,
            .boundary_wait_steady = true,
            .no_recursion = true,
            .known_call_targets = true,
            .bounded_loops = true,
        };
    }

    pub fn ravenscar() RestrictionSet {
        return .{
            .storage_after_seal = true,
            .boundary_wait_steady = true,
            .no_recursion = true,
            .known_call_targets = true,
            .bounded_loops = true,
            .startup_only_threads = true,
            .no_dynamic_attachment = true,
            .no_task_termination = true,
        };
    }

    pub fn bits(self: RestrictionSet) u16 {
        return @bitCast(self);
    }

    pub fn join(lhs: RestrictionSet, rhs: RestrictionSet) RestrictionSet {
        return @bitCast(lhs.bits() | rhs.bits());
    }

    pub fn contains(self: RestrictionSet, r: Restriction) bool {
        return (self.bits() & (@as(u16, 1) << @backingInt(r))) != 0;
    }

    pub fn count(self: RestrictionSet) u8 {
        return @intCast(@popCount(self.bits()));
    }
};

pub const Verdict = enum(u8) {
    proved,
    refuted,
    incomplete,
    not_applicable,

    pub fn aggregate(a: Verdict, b: Verdict) Verdict {
        if (a == .refuted or b == .refuted) return .refuted;
        if (a == .incomplete or b == .incomplete) return .incomplete;
        if (a == .proved or b == .proved) return .proved;
        return .not_applicable;
    }
};

pub const IncompleteReason = enum(u8) {
    open_indirect_call,
    unbounded_loop,
    opaque_foreign,
    unknown_owner,
    unknown_demand,
    unmeasured_frame,
    missing_seal,
    unreached_seal,
    recursion_present,
    overflow,
    custody_ambiguous,
    empty_subject,
    missing_root,
};

pub const Site = struct {
    symbol: SymbolId = none,
    block: BlockId = none,
    inst: Value = none,
    loc: Loc = 0,
};

pub const ExternStackBound = struct {
    symbol: SymbolId,
    bytes: u64,
};

pub const IndirectTargets = struct {
    caller: SymbolId,
    inst: Value,
    targets: []const SymbolId,
};

pub const CollapsedComponent = struct {
    members: []const SymbolId,
};

pub const Claim = struct {
    label: []const u8 = "",
    entries: []const SymbolId = &.{},
    owner: OwnerId = 0,
    restrictions: RestrictionSet = RestrictionSet.baseline(),
    stack_budget: ?u64 = null,
    demand_budget: ?u64 = null,
    require_seal: bool = false,
    require_teardown: bool = false,
};

pub const Spec = struct {
    claims: []const Claim = &.{},
    baseline_restrictions: RestrictionSet = RestrictionSet.baseline(),
    frame_bytes: []const ?u32 = &.{},
    extern_stack_bounds: []const ExternStackBound = &.{},
    entry_overheads: []const ExternStackBound = &.{},
    indirect_targets: []const IndirectTargets = &.{},
    collapsed_components: []const CollapsedComponent = &.{},
    owner_names: []const []const u8 = &.{},
    boundary_names: []const []const u8 = &.{},
    analyzed_roots: []const []const u8 = &.{},
    missing_roots: []const []const u8 = &.{},
    scope_symbols: ?[]const bool = null,
};
