const module_mod = @import("../module.zig");
const function_mod = @import("../function.zig");
const primitives = @import("primitives.zig");
const custody = @import("custody.zig");
const phase = @import("phase.zig");
const capacity = @import("capacity.zig");

const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const none = function_mod.none;
const OwnerId = primitives.OwnerId;

pub const Query = struct {
    m: ?*const Module = null,
    custodies: []const custody.FunctionResult = &.{},
    phases: ?*const phase.ModuleResult = null,
    graph: ?*const capacity.CallGraph = null,
    loops: []const capacity.FunctionLoops = &.{},
    stack: ?*const capacity.StackFootprint = null,
    single_sym: SymbolId = none,
    single_custody: ?*const custody.FunctionResult = null,
    single_loops: ?*const capacity.FunctionLoops = null,

    pub const empty: Query = .{};

    fn custodyFor(self: Query, fn_sym: SymbolId) ?*const custody.FunctionResult {
        if (fn_sym < self.custodies.len) return &self.custodies[fn_sym];
        if (self.single_custody != null and fn_sym == self.single_sym) return self.single_custody;
        return null;
    }

    fn loopsFor(self: Query, fn_sym: SymbolId) ?*const capacity.FunctionLoops {
        if (fn_sym < self.loops.len) return &self.loops[fn_sym];
        if (self.single_loops != null and fn_sym == self.single_sym) return self.single_loops;
        return null;
    }

    fn rootPointer(f: *const Function, v: Value) Value {
        var cur = v;
        var depth: u8 = 0;
        while (depth < 16 and cur < f.instCount()) : (depth += 1) {
            switch (f.op(cur)) {
                .ptr_add, .bitcast => cur = f.a(cur),
                else => return cur,
            }
        }
        return cur;
    }

    pub fn resourceOwner(self: Query, fn_sym: SymbolId, v: Value) ?OwnerId {
        const c = self.custodyFor(fn_sym) orelse return null;
        if (v < c.value_owner.len and c.value_owner[v] != primitives.no_owner) {
            return c.value_owner[v];
        }
        const m = self.m orelse return null;
        const f = m.body(fn_sym) orelse return null;
        const root = rootPointer(f, v);
        if (root < c.value_owner.len and c.value_owner[root] != primitives.no_owner) {
            return c.value_owner[root];
        }
        return null;
    }

    pub fn resourceId(self: Query, fn_sym: SymbolId, v: Value) ?primitives.ResourceId {
        const c = self.custodyFor(fn_sym) orelse return null;
        if (v < c.value_resource.len and c.value_resource[v] != none) {
            return c.value_resource[v];
        }
        const m = self.m orelse return null;
        const f = m.body(fn_sym) orelse return null;
        const root = rootPointer(f, v);
        if (root < c.value_resource.len and c.value_resource[root] != none) {
            return c.value_resource[root];
        }
        return null;
    }

    fn slotDoesNotEscape(f: *const Function, slot_id: u32) bool {
        for (0..f.instCount()) |k| {
            const i: Value = @intCast(k);
            const o = f.op(i);
            for (0..f.operandCount(i)) |a_idx| {
                const u = f.operand(i, @intCast(a_idx));
                const ru = rootPointer(f, u);
                if (f.op(ru) != .slot_addr or f.a(ru) != slot_id) continue;
                if (!o.isCore()) return false;
                const escapes = switch (o) {
                    .load, .ptr_add, .icmp => false,
                    .store => a_idx == 0,
                    .mem_copy => a_idx == 2,
                    .mem_set => a_idx != 0,
                    .atomic_rmw => a_idx != 0,
                    .cmpxchg => a_idx != 0,
                    else => true,
                };
                if (escapes) return false;
            }
            if (o.isCore() and o.isTerminator()) {
                var sit = f.successors(i);
                while (sit.next()) |e| {
                    for (e.args) |arg| {
                        const ra = rootPointer(f, arg);
                        if (f.op(ra) == .slot_addr and f.a(ra) == slot_id) return false;
                    }
                }
            }
        }
        return true;
    }

    pub fn disjoint(self: Query, fn_sym: SymbolId, a: Value, b: Value) bool {
        if (a == b) return false;
        const m = self.m orelse return false;
        const f = m.body(fn_sym) orelse return false;
        if (a >= f.instCount() or b >= f.instCount()) return false;
        const ra = rootPointer(f, a);
        const rb = rootPointer(f, b);
        if (ra == rb or ra >= f.instCount() or rb >= f.instCount()) return false;

        const owner_a = self.resourceOwner(fn_sym, a);
        const owner_b = self.resourceOwner(fn_sym, b);
        const res_a = self.resourceId(fn_sym, a);
        const res_b = self.resourceId(fn_sym, b);
        if (res_a != null and res_b != null and res_a.? != res_b.?) {
            const c = self.custodyFor(fn_sym).?;
            const cert_a = c.certificates[res_a.?];
            const cert_b = c.certificates[res_b.?];
            const ev_a = primitives.decode(m, f, cert_a.value);
            const ev_b = primitives.decode(m, f, cert_b.value);
            const same_backing = if (ev_a != null and ev_b != null and ev_a.? == .acquire and ev_b.? == .acquire)
                rootPointer(f, ev_a.?.acquire.resource_in) == rootPointer(f, ev_b.?.acquire.resource_in)
            else
                false;
            if (!same_backing) {
                if (owner_a != null and owner_b != null and owner_a.? != owner_b.?) return true;
                if (cert_a.preconditions_ok and cert_b.preconditions_ok) return true;
            }
        }

        if (res_a != null and res_b == null) {
            if (f.op(rb) == .slot_addr and slotDoesNotEscape(f, f.a(rb))) return true;
        }
        if (res_b != null and res_a == null) {
            if (f.op(ra) == .slot_addr and slotDoesNotEscape(f, f.a(ra))) return true;
        }
        if (f.op(ra) == .slot_addr and f.op(rb) == .slot_addr and f.a(ra) != f.a(rb)) return true;
        if (f.op(ra) == .symbol_addr and f.op(rb) == .symbol_addr and f.a(ra) != f.a(rb)) return true;
        if ((f.op(ra) == .slot_addr and f.op(rb) == .symbol_addr) or
            (f.op(ra) == .symbol_addr and f.op(rb) == .slot_addr)) return true;
        return false;
    }

    pub fn isOwnerSealedAt(self: Query, fn_sym: SymbolId, blk: BlockId, owner: OwnerId) bool {
        const p = self.phases orelse return false;
        if (fn_sym >= p.functions.len) return false;
        const cert = p.functions[fn_sym].certificateFor(owner) orelse return false;
        if (blk >= cert.block_in.len) return false;
        const st = cert.block_in[blk];
        return st.reachable and st.sealed and st.phases.isDefinitelySteady();
    }

    pub fn isPostSealImmutable(self: Query, fn_sym: SymbolId, blk: BlockId, ptr: Value) bool {
        const owner = self.resourceOwner(fn_sym, ptr) orelse return false;
        return self.isOwnerSealedAt(fn_sym, blk, owner);
    }

    pub fn loopTripBound(self: Query, fn_sym: SymbolId, header: BlockId) ?u64 {
        const fl = self.loopsFor(fn_sym) orelse return null;
        return fl.boundForHeader(header);
    }

    pub fn isNonRecursive(self: Query, fn_sym: SymbolId) bool {
        const g = self.graph orelse return false;
        if (fn_sym >= g.is_recursive.len) return false;
        return !g.is_recursive[fn_sym];
    }

    pub fn peakStackBytes(self: Query, fn_sym: SymbolId) ?u64 {
        const st = self.stack orelse return null;
        if (st.overflow or fn_sym >= st.depth.len) return null;
        if (!st.measured[fn_sym]) return null;
        return st.depth[fn_sym];
    }
};
