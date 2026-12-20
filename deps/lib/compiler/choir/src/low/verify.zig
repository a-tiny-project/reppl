const std = @import("std");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const dom = @import("dom.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Ordering = op_mod.Ordering;
const Module = module_mod.Module;
const Signature = module_mod.Signature;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const none = function_mod.none;

pub const Reason = enum {
    no_blocks,
    block_range,
    empty_block,
    unterminated_block,
    terminator_inside_block,
    param_misplaced,
    param_index,
    entry_params,
    unknown_op,
    vector_signature,
    result_type,
    extra_range,
    operand_range,
    operand_not_value,
    operand_type,
    constant_range,
    condition_range,
    memory_flags,
    slot_range,
    symbol_range,
    symbol_kind,
    signature_range,
    argument_count,
    return_count,
    return_type,
    proj_misplaced,
    memory_type,
    aux_range,
    target_range,
    branch_to_entry,
    edge_arity,
    edge_type,
    switch_duplicate_case,
    use_not_dominated,
    layout_range,
    convention_range,
    param_type,
    data_range,
    reloc_range,
    symbol_extent,
    fact_order,
    fact_type,
    fact_bounds,
    fact_object,
};

pub const Refusal = struct {
    reason: Reason,
    inst: u32 = none,
    block: u32 = none,
    symbol: u32 = none,
};

pub const Result = union(enum) {
    accepted,
    refused: Refusal,

    pub fn reason(self: Result) ?Reason {
        return switch (self) {
            .accepted => null,
            .refused => |r| r.reason,
        };
    }
};

const Fail = error{Refused} || Allocator.Error;

const Checker = struct {
    gpa: Allocator,
    m: *const Module,
    f: *const Function,
    sig: Signature,
    refusal: Refusal = .{ .reason = .no_blocks },
    block_of: []u32 = &.{},

    fn refuse(self: *Checker, why: Reason, at: u32) Fail {
        self.refusal = .{ .reason = why, .inst = at, .block = if (at != none and at < self.block_of.len) self.block_of[at] else none };
        return error.Refused;
    }

    fn refuseBlock(self: *Checker, why: Reason, at: u32) Fail {
        self.refusal = .{ .reason = why, .block = at };
        return error.Refused;
    }

    fn extraHas(self: *Checker, i: Value, at: u64, len: u64) Fail!void {
        if (at + len > self.f.extra.len) return self.refuse(.extra_range, i);
    }

    fn value(self: *Checker, i: Value, v: Value) Fail!Type {
        if (v >= self.f.insts.len) return self.refuse(.operand_range, i);
        const t = self.f.ty(v);
        if (!t.isValue()) return self.refuse(.operand_not_value, i);
        return t;
    }

    fn expect(self: *Checker, i: Value, v: Value, t: Type) Fail!void {
        if (try self.value(i, v) != t) return self.refuse(.operand_type, i);
    }

    fn result(self: *Checker, i: Value, ok: bool) Fail!void {
        if (!ok) return self.refuse(.result_type, i);
    }

    fn structure(self: *Checker) Fail!void {
        const f = self.f;
        if (f.blocks.len == 0) return self.refuseBlock(.no_blocks, none);
        var at: u32 = 0;
        for (f.blocks, 0..) |blk, id| {
            const bid: u32 = @intCast(id);
            if (blk.first != at or @as(u64, blk.first) + blk.count > f.insts.len) return self.refuseBlock(.block_range, bid);
            if (blk.count == 0) return self.refuseBlock(.empty_block, bid);
            @memset(self.block_of[blk.first..blk.end()], bid);
            at = blk.end();
        }
        if (at != f.insts.len) return self.refuseBlock(.block_range, @intCast(f.blocks.len - 1));
        for (f.blocks) |blk| {
            for (blk.first..blk.end()) |k| {
                const i: u32 = @intCast(k);
                const o = f.op(i);
                if (!o.isCore() and self.m.intrinsicInfo(o) == null) return self.refuse(.unknown_op, i);
                const last = i == blk.terminator();
                if (o.isTerminator() and !last) return self.refuse(.terminator_inside_block, i);
                if (last and !o.isTerminator()) return self.refuse(.unterminated_block, i);
                const head = i - blk.first < blk.params;
                if ((o == .param) != head) return self.refuse(.param_misplaced, i);
                if (head and f.a(i) != i - blk.first) return self.refuse(.param_index, i);
            }
        }
        const entry = f.blocks[0];
        if (hasVector(self.sig)) return self.refuse(.vector_signature, entry.first);
        if (entry.params != self.sig.params.len) return self.refuse(.entry_params, entry.first);
        for (self.sig.params, 0..) |p, k| {
            if (f.ty(entry.first + @as(u32, @intCast(k))) != p.ty) return self.refuse(.entry_params, entry.first + @as(u32, @intCast(k)));
        }
    }

    fn edges(self: *Checker, i: Value) Fail!void {
        const f = self.f;
        var at: u64 = switch (f.op(i)) {
            .br => f.a(i),
            .cond_br => f.b(i),
            .@"switch" => @as(u64, f.b(i)) + 1,
            else => unreachable,
        };
        var cases: u64 = 0;
        if (f.op(i) == .@"switch") {
            try self.extraHas(i, f.b(i), 1);
            cases = f.extra[f.b(i)];
        }
        const total: u64 = switch (f.op(i)) {
            .br => 1,
            .cond_br => 2,
            else => cases + 1,
        };
        var n: u64 = 0;
        while (n < total) : (n += 1) {
            if (n != 0 and f.op(i) == .@"switch") {
                try self.extraHas(i, at, 2);
                at += 2;
            }
            try self.extraHas(i, at, 2);
            const target = f.extra[at];
            const argc = f.extra[at + 1];
            try self.extraHas(i, at + 2, argc);
            if (target >= f.blocks.len) return self.refuse(.target_range, i);
            if (target == 0) return self.refuse(.branch_to_entry, i);
            const dest = f.blocks[target];
            if (argc != dest.params) return self.refuse(.edge_arity, i);
            for (0..argc) |k| {
                const arg = f.extra[@intCast(at + 2 + k)];
                if (try self.value(i, arg) != f.ty(dest.first + @as(u32, @intCast(k)))) return self.refuse(.edge_type, i);
            }
            at += 2 + argc;
        }
        if (f.op(i) == .@"switch") {
            const t = try self.value(i, f.a(i));
            if (!t.isWideInt()) return self.refuse(.operand_type, i);
            var k: u32 = 0;
            while (k < cases) : (k += 1) {
                const v = f.caseValue(i, k);
                if (v & ~t.mask() != 0) return self.refuse(.constant_range, i);
                var j: u32 = 0;
                while (j < k) : (j += 1) {
                    if (f.caseValue(i, j) == v) return self.refuse(.switch_duplicate_case, i);
                }
            }
        }
    }

    fn callArgs(self: *Checker, i: Value, s: Signature, args: []const Value) Fail!void {
        if (hasVector(s)) return self.refuse(.vector_signature, i);
        const fixed = s.fixedCount();
        if (s.variadic()) {
            if (args.len < fixed) return self.refuse(.argument_count, i);
        } else if (args.len != s.params.len) return self.refuse(.argument_count, i);
        for (args, 0..) |v, k| {
            const t = try self.value(i, v);
            if (k < fixed) {
                if (t != s.params[k].ty) return self.refuse(.operand_type, i);
            } else if (t.isVector() and t.element() == .i1) {
                return self.refuse(.vector_signature, i);
            }
        }
    }

    fn callResult(self: *Checker, i: Value, s: Signature) Fail!void {
        const f = self.f;
        if (f.op(i).isTerminator()) {
            try self.result(i, f.ty(i) == .none);
            if (s.results.len != self.sig.results.len) return self.refuse(.return_count, i);
            for (s.results, self.sig.results) |x, y| {
                if (x.ty != y.ty) return self.refuse(.return_type, i);
            }
            return;
        }
        const expected: Type = switch (s.results.len) {
            0 => .none,
            1 => s.results[0].ty,
            else => .multi,
        };
        try self.result(i, f.ty(i) == expected);
        if (expected != .multi) return;
        for (s.results, 0..) |r, k| {
            const p = i + 1 + @as(u32, @intCast(k));
            if (p >= f.insts.len or f.op(p) != .proj or f.a(p) != i or f.b(p) != k or self.block_of[p] != self.block_of[i]) return self.refuse(.proj_misplaced, i);
            if (f.ty(p) != r.ty) return self.refuse(.result_type, p);
        }
    }

    fn symbolOf(self: *Checker, i: Value, s: SymbolId) Fail!module_mod.Symbol {
        if (s >= self.m.symbols.items.len) return self.refuse(.symbol_range, i);
        return self.m.symbols.items[s];
    }

    fn signatureOf(self: *Checker, i: Value, s: u32) Fail!Signature {
        if (s >= self.m.signatures.items.len) return self.refuse(.signature_range, i);
        return self.m.sig(s);
    }

    fn memory(self: *Checker, i: Value, flags: op_mod.MemFlags, allowed: []const Ordering, natural: Type) Fail!void {
        if (std.mem.indexOfScalar(Ordering, allowed, flags.ordering) == null) return self.refuse(.memory_flags, i);
        if (flags.ordering != .plain and flags.alignment() < natural.bytes()) return self.refuse(.memory_flags, i);
    }

    fn instruction(self: *Checker, i: Value) Fail!void {
        const f = self.f;
        const o = f.op(i);
        const t = f.ty(i);
        if (!o.isCore()) {
            const d = self.m.intrinsicInfo(o).?;
            try self.extraHas(i, f.a(i), f.b(i));
            if (f.b(i) != d.operands.len) return self.refuse(.argument_count, i);
            for (f.operandList(i), d.operands) |v, want| try self.expect(i, v, want);
            return self.result(i, t == d.result);
        }
        switch (o.shape()) {
            .list => try self.extraHas(i, f.a(i), f.b(i)),
            .call => try self.extraHas(i, f.a(i), @as(u64, f.b(i)) + 1),
            else => {},
        }
        const aux_free = switch (o.family()) {
            .int_binary, .int_unary, .overflow, .select, .convert, .float_binary, .float_unary, .fma, .splat, .shuffle, .slot_addr, .symbol_addr, .tls_addr, .frame_addr, .ptr_add, .call, .call_indirect, .proj, .param, .br, .cond_br, .switch_, .ret, .trap, .unreachable_, .iconst, .fconst => true,
            else => false,
        };
        if (o == .call or o == .call_indirect) {
            if (f.callFlags(i).reserved != 0) return self.refuse(.aux_range, i);
        } else if (aux_free and f.aux(i) != 0 and !(op_mod.guardable(o) and f.aux(i) == op_mod.guarded)) return self.refuse(.aux_range, i);
        if (op_mod.arity(o.family())) |n| {
            if (f.b(i) != n) return self.refuse(.argument_count, i);
        }
        switch (o.family()) {
            .iconst => {
                try self.result(i, t.isInt());
                if (f.iconstValue(i) & ~t.mask() != 0) return self.refuse(.constant_range, i);
            },
            .fconst => {
                try self.result(i, t.isFloat());
                if (t == .f32 and f.b(i) != 0) return self.refuse(.constant_range, i);
            },
            .int_binary => {
                const bitwise = o == .@"and" or o == .@"or" or o == .xor;
                try self.result(i, if (bitwise) t.element().isInt() else t.element().isWideInt());
                try self.expect(i, f.a(i), t);
                try self.expect(i, f.b(i), t);
            },
            .int_unary => {
                try self.result(i, t.element().isWideInt() and (o != .bswap or t.element() != .i8));
                try self.expect(i, f.a(i), t);
            },
            .overflow => {
                try self.result(i, t == .i1);
                const x = try self.value(i, f.a(i));
                if (!x.isWideInt()) return self.refuse(.operand_type, i);
                try self.expect(i, f.b(i), x);
            },
            .icmp, .fcmp => {
                const x = try self.value(i, f.a(i));
                try self.result(i, t == x.withElement(.i1));
                const ok = if (o == .icmp) x.element().isInt() or x == .ptr else x.element().isFloat();
                if (!ok) return self.refuse(.operand_type, i);
                try self.expect(i, f.b(i), x);
                const limit: u8 = if (o == .icmp) 10 else 14;
                if (f.aux(i) >= limit) return self.refuse(.condition_range, i);
            },
            .select => {
                const vs = f.operandList(i);
                try self.result(i, t.isValue());
                const c = try self.value(i, vs[0]);
                if (c != .i1 and c != t.withElement(.i1)) return self.refuse(.operand_type, i);
                try self.expect(i, vs[1], t);
                try self.expect(i, vs[2], t);
            },
            .convert => try self.conversion(i),
            .float_binary => {
                try self.result(i, t.element().isFloat());
                try self.expect(i, f.a(i), t);
                try self.expect(i, f.b(i), t);
            },
            .float_unary => {
                try self.result(i, t.element().isFloat());
                try self.expect(i, f.a(i), t);
            },
            .fma => {
                try self.result(i, t.element().isFloat());
                for (f.operandList(i)) |v| try self.expect(i, v, t);
            },
            .slot_addr => {
                try self.result(i, t == .ptr);
                if (f.a(i) >= f.slots.len) return self.refuse(.slot_range, i);
            },
            .frame_addr => try self.result(i, t == .ptr),
            .symbol_addr, .tls_addr => {
                try self.result(i, t == .ptr);
                const s = try self.symbolOf(i, f.a(i));
                if ((s.kind == .tls) != (o == .tls_addr)) return self.refuse(.symbol_kind, i);
            },
            .ptr_add => {
                try self.result(i, t == .ptr);
                try self.expect(i, f.a(i), .ptr);
                try self.expect(i, f.b(i), .i64);
            },
            .load => {
                try self.result(i, t.isValue() and t.element() != .i1);
                if (t == .ptr and self.m.address_bytes != 8) return self.refuse(.memory_type, i);
                try self.expect(i, f.a(i), .ptr);
                const flags = f.memFlags(i);
                if (t.isVector() and flags.ordering != .plain) return self.refuse(.memory_flags, i);
                if (f.b(i) != 0) {
                    const mem: Type = @fromBackingInt(@intCast(std.math.cast(u8, f.b(i)) orelse return self.refuse(.memory_type, i)));
                    const scalar_widen = mem.isWideInt() and t.isWideInt() and mem.bits() < t.bits();
                    const vec_widen = mem.isVector() and t.isVector() and mem.lanes() == t.lanes() and mem.element().isInt() and t.element().isInt() and mem.element().bits() < t.element().bits();
                    if (!scalar_widen and !vec_widen) return self.refuse(.memory_type, i);
                } else if (flags.sign) return self.refuse(.memory_flags, i);
                try self.memory(i, flags, &.{ .plain, .relaxed, .acquire, .seq_cst }, f.memoryType(i));
            },
            .store => {
                const v = try self.value(i, f.a(i));
                if (v.element() == .i1) return self.refuse(.operand_type, i);
                if (v == .ptr and self.m.address_bytes != 8) return self.refuse(.memory_type, i);
                if (v.isVector() and f.memFlags(i).ordering != .plain) return self.refuse(.memory_flags, i);
                if (t != .none) {
                    const scalar_narrow = t.isWideInt() and v.isWideInt() and t.bits() < v.bits();
                    const vec_narrow = t.isVector() and v.isVector() and t.lanes() == v.lanes() and t.element().isWideInt() and v.element().isWideInt() and t.element().bits() < v.element().bits();
                    if (!scalar_narrow and !vec_narrow) return self.refuse(.memory_type, i);
                }
                try self.expect(i, f.b(i), .ptr);
                const flags = f.memFlags(i);
                if (flags.sign) return self.refuse(.memory_flags, i);
                try self.memory(i, flags, &.{ .plain, .relaxed, .release, .seq_cst }, f.memoryType(i));
            },
            .atomic_rmw => {
                try self.result(i, t.isWideInt());
                try self.expect(i, f.a(i), .ptr);
                try self.expect(i, f.b(i), t);
                const flags: op_mod.RmwFlags = @bitCast(f.aux(i));
                if (@backingInt(flags.rmw) > @backingInt(op_mod.Rmw.smax) or flags.reserved != 0) return self.refuse(.memory_flags, i);
                if (flags.ordering == .plain or @backingInt(flags.ordering) > @backingInt(Ordering.seq_cst)) return self.refuse(.memory_flags, i);
            },
            .cmpxchg => {
                const vs = f.operandList(i);
                try self.result(i, t.isWideInt() or t == .ptr);
                try self.expect(i, vs[0], .ptr);
                try self.expect(i, vs[1], t);
                try self.expect(i, vs[2], t);
                const flags: op_mod.CasFlags = @bitCast(f.aux(i));
                const ok_success = flags.success != .plain and @backingInt(flags.success) <= @backingInt(Ordering.seq_cst);
                const ok_failure = flags.failure == .relaxed or flags.failure == .acquire or flags.failure == .seq_cst;
                if (!ok_success or !ok_failure or flags.reserved != 0) return self.refuse(.memory_flags, i);
            },
            .fence => {
                try self.result(i, t == .none);
                const ok = switch (@as(Ordering, @fromBackingInt(@intCast(@as(u3, @truncate(f.aux(i))))))) {
                    .acquire, .release, .acq_rel, .seq_cst => f.aux(i) < 8,
                    else => false,
                };
                if (!ok) return self.refuse(.memory_flags, i);
            },
            .prefetch => {
                try self.result(i, t == .none);
                try self.expect(i, f.a(i), .ptr);
                const flags: op_mod.PrefetchFlags = @bitCast(@as(u8, @truncate(f.aux(i))));
                if (flags.reserved != 0 or f.aux(i) > 0xff) return self.refuse(.memory_flags, i);
            },
            .mem_copy, .mem_set => {
                try self.result(i, t == .none);
                const vs = f.operandList(i);
                try self.expect(i, vs[0], .ptr);
                try self.expect(i, vs[1], if (o == .mem_copy) .ptr else .i8);
                try self.expect(i, vs[2], .i64);
                const flags = f.memFlags(i);
                if (flags.ordering != .plain or (o == .mem_set and flags.sign)) return self.refuse(.memory_flags, i);
            },
            .call => {
                const s = try self.symbolOf(i, f.callee(i));
                if (s.sig == none) return self.refuse(.symbol_kind, i);
                const sig = try self.signatureOf(i, s.sig);
                try self.callArgs(i, sig, f.operandList(i));
                try self.callResult(i, sig);
            },
            .call_indirect => {
                const sig = try self.signatureOf(i, f.extra[f.a(i)]);
                if (f.b(i) == 0) return self.refuse(.argument_count, i);
                const vs = f.operandList(i);
                try self.expect(i, vs[0], .ptr);
                try self.callArgs(i, sig, vs[1..]);
                try self.callResult(i, sig);
            },
            .proj => {
                const c = f.a(i);
                if (c >= i or f.ty(c) != .multi or i != c + 1 + f.b(i)) return self.refuse(.proj_misplaced, i);
            },
            .param => try self.result(i, t.isValue()),
            .br, .cond_br, .switch_ => {
                try self.result(i, t == .none);
                if (o == .cond_br) try self.expect(i, f.a(i), .i1);
                try self.edges(i);
            },
            .ret => {
                try self.result(i, t == .none);
                const vs = f.operandList(i);
                if (vs.len != self.sig.results.len) return self.refuse(.return_count, i);
                for (vs, self.sig.results) |v, r| {
                    if (try self.value(i, v) != r.ty) return self.refuse(.return_type, i);
                }
            },
            .trap, .unreachable_ => try self.result(i, t == .none),
            .splat => {
                try self.result(i, t.isVector());
                try self.expect(i, f.a(i), t.element());
            },
            .extract => {
                const x = try self.value(i, f.a(i));
                if (!x.isVector()) return self.refuse(.operand_type, i);
                if (f.aux(i) >= x.lanes()) return self.refuse(.aux_range, i);
                try self.result(i, t == x.element());
            },
            .insert => {
                try self.result(i, t.isVector());
                try self.expect(i, f.a(i), t);
                try self.expect(i, f.b(i), t.element());
                if (f.aux(i) >= t.lanes()) return self.refuse(.aux_range, i);
            },
            .shuffle => {
                try self.result(i, t.isVector());
                const mask_words = Function.shuffleMaskWords(t.lanes());
                try self.extraHas(i, f.a(i), @as(u64, 2) + mask_words);
                const vs = f.operandList(i);
                const x = try self.value(i, vs[0]);
                if (!x.isVector()) return self.refuse(.operand_type, i);
                try self.expect(i, vs[1], x);
                if (x.element() != t.element()) return self.refuse(.result_type, i);
                const limit: u16 = @as(u16, x.lanes()) * 2;
                for (0..t.lanes()) |k| {
                    if (f.shuffleLane(i, @intCast(k)) >= limit) return self.refuse(.constant_range, i);
                }
                for (t.lanes()..mask_words * 4) |k| {
                    const w = f.extra[f.a(i) + 2 + k / 4];
                    if ((w >> @intCast((k % 4) * 8)) & 0xff != 0) return self.refuse(.constant_range, i);
                }
            },
            .reduce => {
                const x = try self.value(i, f.a(i));
                if (!x.isVector()) return self.refuse(.operand_type, i);
                if (f.aux(i) >= @typeInfo(op_mod.ReduceKind).@"enum".field_names.len) return self.refuse(.aux_range, i);
                const e = x.element();
                const ok = switch (f.reduceKind(i)) {
                    .add, .mul => e.isWideInt() or e.isFloat(),
                    .smin, .smax, .umin, .umax => e.isWideInt(),
                    .fmin, .fmax => e.isFloat(),
                    .@"and", .@"or", .xor => e.isInt(),
                };
                if (!ok) return self.refuse(.operand_type, i);
                try self.result(i, t == e);
            },
            .bitmask => {
                const x = try self.value(i, f.a(i));
                if (!x.isVector() or !x.element().isInt()) return self.refuse(.operand_type, i);
                try self.result(i, t.isWideInt() and t.bits() >= x.lanes());
            },
            .intrinsic => unreachable,
        }
    }

    fn conversion(self: *Checker, i: Value) Fail!void {
        const f = self.f;
        const result_type = f.ty(i);
        const whole = try self.value(i, f.a(i));
        if (f.op(i) == .bitcast and whole.isVector() and result_type.isVector()) {
            const x = whole.element();
            const t = result_type.element();
            const ok = whole != result_type and
                (x.isWideInt() or x.isFloat()) and
                (t.isWideInt() or t.isFloat()) and
                whole.bytes() == result_type.bytes();
            if (!ok) return self.refuse(.result_type, i);
            return;
        }
        if (whole.lanes() != result_type.lanes() or whole.isVector() != result_type.isVector()) return self.refuse(.result_type, i);
        const t = result_type.element();
        const x = whole.element();
        const ok = switch (f.op(i)) {
            .zext, .sext => x.isInt() and t.isWideInt() and t.bits() > x.bits(),
            .trunc => x.isWideInt() and t.isInt() and t.bits() < x.bits(),
            .fpromote => x == .f32 and t == .f64,
            .fdemote => x == .f64 and t == .f32,
            .sitofp, .uitofp => x.isWideInt() and t.isFloat(),
            .fptosi, .fptoui, .fptosi_sat, .fptoui_sat => x.isFloat() and t.isWideInt(),
            .bitcast => x.bits() == t.bits() and ((x.isFloat() and t.isWideInt()) or (x.isWideInt() and t.isFloat())),
            .ptr_to_int => x == .ptr and t == .i64,
            .int_to_ptr => x == .i64 and t == .ptr,
            else => unreachable,
        };
        if (!ok) return self.refuse(.result_type, i);
    }

    fn dominance(self: *Checker) Fail!void {
        const f = self.f;
        var tree = try dom.Tree.init(self.gpa, f);
        defer tree.deinit(self.gpa);
        for (tree.order) |blk| {
            const b = f.blocks[blk];
            for (b.first..b.end()) |k| {
                const i: u32 = @intCast(k);
                var it = f.uses(i);
                while (it.next()) |v| {
                    const d = self.block_of[v];
                    if (d == blk) {
                        if (v >= i) return self.refuse(.use_not_dominated, i);
                        continue;
                    }
                    if (!tree.reaches(d) or !tree.dominates(d, blk)) return self.refuse(.use_not_dominated, i);
                }
            }
        }
    }

    fn run(self: *Checker) Fail!void {
        self.block_of = try self.gpa.alloc(u32, self.f.insts.len);
        @memset(self.block_of, none);
        try self.structure();
        for (0..self.f.insts.len) |k| try self.instruction(@intCast(k));
        try self.dominance();
        try self.facts();
    }

    fn facts(self: *Checker) Fail!void {
        const f = self.f;
        for (f.facts, 0..) |s, k| {
            const v = s.value;
            if (v >= f.insts.len or (k != 0 and f.facts[k - 1].value >= v)) return self.refuse(.fact_order, if (v < f.insts.len) v else none);
            const t = f.ty(v);
            const x = s.fact;
            if (x.lo > x.hi) return self.refuse(.fact_bounds, v);
            switch (x.kind) {
                .range => {
                    if (!t.isInt()) return self.refuse(.fact_type, v);
                    if (x.hi > t.mask()) return self.refuse(.fact_bounds, v);
                },
                .mem => {
                    if (t != .ptr) return self.refuse(.fact_type, v);
                    const known = switch (x.object) {
                        .slot => x.id < f.slots.len,
                        .data => x.id < self.m.symbols.items.len and self.m.symbols.items[x.id].kind == .data and (self.m.symbols.items[x.id].def != none or self.m.symbols.items[x.id].extent != 0),
                        .param => x.id < self.sig.params.len and self.sig.params[x.id].extent != 0,
                    };
                    if (!known) return self.refuse(.fact_object, v);
                },
            }
        }
    }
};

pub fn function(gpa: Allocator, m: *const Module, f: *const Function) Allocator.Error!Result {
    if (f.sig >= m.signatures.items.len) return .{ .refused = .{ .reason = .signature_range } };
    var c: Checker = .{ .gpa = gpa, .m = m, .f = f, .sig = m.sig(f.sig) };
    defer gpa.free(c.block_of);
    c.run() catch |err| switch (err) {
        error.Refused => return .{ .refused = c.refusal },
        error.OutOfMemory => return error.OutOfMemory,
    };
    return .accepted;
}

fn badVectorParam(p: module_mod.Param) bool {
    return p.ty.isVector() and p.ty.element() == .i1;
}

fn hasVector(s: Signature) bool {
    for (s.params) |p| if (badVectorParam(p)) return true;
    for (s.results) |r| if (badVectorParam(r)) return true;
    return false;
}

fn params(m: *const Module, list: []const module_mod.Param) ?Reason {
    for (list) |p| {
        if (badVectorParam(p)) return .vector_signature;
        if (p.layout != none) {
            if (p.layout >= m.layouts.items.len) return .layout_range;
            if (p.ty != .ptr) return .param_type;
        } else if (!p.ty.isValue()) return .param_type;
        if (p.ext != .none and !p.ty.isInt()) return .param_type;
        if (p.extent != 0 and (p.ty != .ptr or p.layout != none)) return .param_type;
        if (p.span != module_mod.no_span and (p.ty != .ptr or p.layout != none or p.span >= list.len or !list[p.span].ty.isInt())) return .param_type;
        if (p.sret and (p.ty != .ptr or p.layout != none)) return .param_type;
    }
    return null;
}

pub fn module(gpa: Allocator, m: *const Module) Allocator.Error!Result {
    for (m.signatures.items, 0..) |s, k| {
        const why: ?Reason = if (s.conv >= m.conventions.items.len) .convention_range else params(m, s.params) orelse params(m, s.results) orelse for (s.results) |r| {
            if (r.extent != 0 or r.span != module_mod.no_span or r.sret) break .param_type;
        } else null;
        if (why) |r| return .{ .refused = .{ .reason = r, .symbol = @intCast(k) } };
    }
    for (m.symbols.items, 0..) |s, k| {
        const id: u32 = @intCast(k);
        const refuse = struct {
            fn at(r: Reason, sym: u32) Result {
                return .{ .refused = .{ .reason = r, .symbol = sym } };
            }
        }.at;
        switch (s.kind) {
            .function, .absolute => {
                if (s.extent != 0) return refuse(.symbol_extent, id);
                if (s.sig >= m.signatures.items.len) return refuse(.signature_range, id);
                if (s.kind == .function and s.def != none) {
                    if (s.def >= m.bodies.items.len) return refuse(.symbol_range, id);
                    switch (try function(gpa, m, &m.bodies.items[s.def])) {
                        .accepted => {},
                        .refused => |r| {
                            var out = r;
                            out.symbol = id;
                            return .{ .refused = out };
                        },
                    }
                }
            },
            .data, .tls => {
                if (s.extent != 0 and (s.kind != .data or s.def != none)) return refuse(.symbol_extent, id);
                if (s.def == none) continue;
                if (s.def >= m.data.items.len) return refuse(.symbol_range, id);
                const d = m.data.items[s.def];
                if (d.bytes.len > d.size) return refuse(.data_range, id);
                for (d.relocs) |r| {
                    if (@as(u64, r.offset) + m.address_bytes > d.size) return refuse(.reloc_range, id);
                    if (r.symbol >= m.symbols.items.len) return refuse(.symbol_range, id);
                }
            },
        }
    }
    return .accepted;
}
