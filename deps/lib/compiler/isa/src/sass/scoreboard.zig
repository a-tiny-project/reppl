const std = @import("std");
const types = @import("types.zig");
const enc = @import("encode.zig");

pub const Item = union(enum) {
    inst: enc.Inst,
    label: u32,
    bra_label: struct {
        guard: types.Guard = types.Guard.always,
        target: u32,
    },
    bssy_label: struct {
        guard: types.Guard = types.Guard.always,
        bar: types.BarrierReg = 0,
        target: u32,
    },
};

pub const AssembleError = types.EncodeError || error{
    DuplicateLabel,
    UnknownLabel,
    BranchOutOfRange,
    OutOfMemory,
};

pub const Assembled = struct {
    instructions: []types.Encoded,
    exit_offsets: []u32,
    registers: u32,
    barriers: u8,

    pub fn deinit(self: *Assembled, allocator: std.mem.Allocator) void {
        allocator.free(self.instructions);
        allocator.free(self.exit_offsets);
        self.* = undefined;
    }

    pub fn codeBytes(self: *const Assembled, allocator: std.mem.Allocator) std.mem.Allocator.Error![]u8 {
        const bytes = try allocator.alloc(u8, self.instructions.len * 16);
        for (self.instructions, 0..) |insn, idx| {
            const raw = insn.toBytes();
            @memcpy(bytes[idx * 16 ..][0..16], &raw);
        }
        return bytes;
    }
};

const RegState = struct {
    write_bar: ?u3 = null,
    read_bars: u6 = 0,
    ready_cycle: u32 = 0,
    war_ready_cycle: u32 = 0,
    guard_ready_cycle: u32 = 0,
};

const Fixup = struct {
    insn_index: usize,
    target_label: u32,
};

const Tracker = struct {
    arch: types.Arch = .sm_89,
    regs: [255]RegState = @splat(.{}),
    preds: [7]RegState = @splat(.{}),
    uniforms: [63]RegState = @splat(.{}),
    active_bars: u6 = 0,
    reserved_bars: u6 = 0,
    next_bar: u3 = 0,
    cycle: u32 = 0,
    prev_insn_index: ?usize = null,
    max_reg_count: u32 = 4,
    barriers_used: u8 = 0,

    fn resetBlock(self: *Tracker) void {
        self.regs = @splat(.{});
        self.preds = @splat(.{});
        self.uniforms = @splat(.{});
        self.active_bars = 0;
        self.cycle = 0;
        self.prev_insn_index = null;
    }

    fn noteReg(self: *Tracker, reg: types.Reg) void {
        if (reg == types.rz) return;
        const count = @as(u32, reg) + 1;
        if (count > self.max_reg_count) self.max_reg_count = count;
    }

    fn clearWaited(self: *Tracker, mask: u6) void {
        if (mask == 0) return;
        self.active_bars &= ~mask;
        for (&self.regs) |*r| {
            if (r.write_bar) |b| {
                if ((mask & (@as(u6, 1) << b)) != 0) r.write_bar = null;
            }
            r.read_bars &= ~mask;
        }
        for (&self.preds) |*p| {
            if (p.write_bar) |b| {
                if ((mask & (@as(u6, 1) << b)) != 0) p.write_bar = null;
            }
            p.read_bars &= ~mask;
        }
        for (&self.uniforms) |*u| {
            if (u.write_bar) |b| {
                if ((mask & (@as(u6, 1) << b)) != 0) u.write_bar = null;
            }
            u.read_bars &= ~mask;
        }
    }

    fn allocBarrier(self: *Tracker, wait_mask: *u6) u3 {
        var i: u3 = 0;
        while (i < 6) : (i += 1) {
            const candidate: u3 = @intCast((@as(u8, self.next_bar) + i) % 6);
            const bit = @as(u6, 1) << candidate;
            if ((self.reserved_bars & bit) != 0) continue;
            if ((self.active_bars & bit) == 0) {
                self.next_bar = @intCast((@as(u8, candidate) + 1) % 6);
                return candidate;
            }
        }
        var j: u3 = 0;
        while (j < 6) : (j += 1) {
            const evicted: u3 = @intCast((@as(u8, self.next_bar) + j) % 6);
            const bit = @as(u6, 1) << evicted;
            if ((self.reserved_bars & bit) != 0) continue;
            self.next_bar = @intCast((@as(u8, evicted) + 1) % 6);
            wait_mask.* |= bit;
            return evicted;
        }
        unreachable;
    }

    fn applyPrevStall(
        self: *Tracker,
        out: *std.ArrayListUnmanaged(types.Encoded),
        required_stall: u32,
    ) void {
        const prev_idx = self.prev_insn_index orelse return;
        const clamped: u4 = @intCast(@min(@max(required_stall, 1), 15));
        const prev = out.items[prev_idx];
        var prev_ctrl = prev.control();
        if (clamped > prev_ctrl.stall) {
            const delta: u32 = @as(u32, clamped) - @as(u32, prev_ctrl.stall);
            prev_ctrl.stall = clamped;
            if (clamped >= 5) prev_ctrl.yield = true;
            out.items[prev_idx] = prev.withControl(prev_ctrl) catch unreachable;
            self.cycle += delta;
        }
    }

    fn maxPendingCycle(self: *const Tracker) u32 {
        var max_cycle: u32 = self.cycle;
        for (self.regs) |r| {
            if (r.ready_cycle > max_cycle) max_cycle = r.ready_cycle;
            if (r.war_ready_cycle > max_cycle) max_cycle = r.war_ready_cycle;
        }
        for (self.preds) |p| {
            if (p.ready_cycle > max_cycle) max_cycle = p.ready_cycle;
            if (p.guard_ready_cycle > max_cycle) max_cycle = p.guard_ready_cycle;
        }
        for (self.uniforms) |u| {
            if (u.ready_cycle > max_cycle) max_cycle = u.ready_cycle;
        }
        return max_cycle;
    }

    fn advanceToCycle(
        self: *Tracker,
        allocator: std.mem.Allocator,
        out: *std.ArrayListUnmanaged(types.Encoded),
        target_cycle: u32,
    ) AssembleError!void {
        if (target_cycle <= self.cycle or self.prev_insn_index == null) return;
        const prev_ctrl = out.items[self.prev_insn_index.?].control();
        const want_total: u32 = @as(u32, prev_ctrl.stall) + (target_cycle - self.cycle);
        self.applyPrevStall(out, want_total);
        while (target_cycle > self.cycle) {
            const rem: u4 = @intCast(@min(target_cycle - self.cycle, 15));
            const pad = try enc.encodeArch(self.arch, .{ .nop = .{} }, .{ .stall = rem, .yield = true });
            try out.append(allocator, pad);
            self.cycle += rem;
            self.prev_insn_index = out.items.len - 1;
        }
    }

    fn emitDrainNop(
        self: *Tracker,
        allocator: std.mem.Allocator,
        out: *std.ArrayListUnmanaged(types.Encoded),
    ) AssembleError!void {
        if (self.active_bars == 0) return;
        const nop = try enc.encodeArch(self.arch, .{ .nop = .{} }, .{
            .stall = 1,
            .yield = true,
            .wait_mask = self.active_bars,
        });
        try out.append(allocator, nop);
        self.clearWaited(self.active_bars);
        self.cycle += 1;
        self.prev_insn_index = out.items.len - 1;
    }

    fn emitInst(
        self: *Tracker,
        allocator: std.mem.Allocator,
        out: *std.ArrayListUnmanaged(types.Encoded),
        exit_offsets: *std.ArrayListUnmanaged(u32),
        inst: enc.Inst,
    ) AssembleError!usize {
        const eff = enc.effectsArch(self.arch, inst);
        if (eff.barrier_id_used) |bid| {
            const needed: u8 = @as(u8, bid) + 1;
            if (needed > self.barriers_used) self.barriers_used = needed;
        }
        for (eff.read_regs.slice()) |r| self.noteReg(r);
        for (eff.write_regs.slice()) |r| self.noteReg(r);

        var wait_mask: u6 = 0;
        var needed_cycle: u32 = self.cycle;

        if (eff.drains_all) {
            wait_mask |= self.active_bars;
            const pending = self.maxPendingCycle();
            if (pending > needed_cycle) needed_cycle = pending;
        }

        for (eff.read_regs.slice()) |r| {
            const st = self.regs[r];
            if (st.write_bar) |b| wait_mask |= @as(u6, 1) << b;
            if (st.ready_cycle > needed_cycle) needed_cycle = st.ready_cycle;
        }
        for (eff.read_preds.slice()) |p| {
            const st = self.preds[p];
            if (st.write_bar) |b| wait_mask |= @as(u6, 1) << b;
            var ready = st.ready_cycle;
            if (eff.guard_pred) |gp| {
                if (gp == p and st.write_bar == null and st.guard_ready_cycle > ready) {
                    ready = st.guard_ready_cycle;
                }
            }
            if (ready > needed_cycle) needed_cycle = ready;
        }
        for (eff.read_uniforms.slice()) |u| {
            const st = self.uniforms[u];
            if (st.write_bar) |b| wait_mask |= @as(u6, 1) << b;
            if (st.ready_cycle > needed_cycle) needed_cycle = st.ready_cycle;
        }

        for (eff.write_regs.slice()) |r| {
            const st = self.regs[r];
            if (st.write_bar) |b| wait_mask |= @as(u6, 1) << b;
            wait_mask |= st.read_bars;
            if (st.ready_cycle > needed_cycle) needed_cycle = st.ready_cycle;
            if (st.war_ready_cycle > needed_cycle) needed_cycle = st.war_ready_cycle;
        }
        for (eff.write_preds.slice()) |p| {
            const st = self.preds[p];
            if (st.write_bar) |b| wait_mask |= @as(u6, 1) << b;
            wait_mask |= st.read_bars;
            if (st.ready_cycle > needed_cycle) needed_cycle = st.ready_cycle;
        }
        for (eff.write_uniforms.slice()) |u| {
            const st = self.uniforms[u];
            if (st.write_bar) |b| wait_mask |= @as(u6, 1) << b;
            wait_mask |= st.read_bars;
            if (st.ready_cycle > needed_cycle) needed_cycle = st.ready_cycle;
        }

        try self.advanceToCycle(allocator, out, needed_cycle);

        if (wait_mask != 0) {
            self.clearWaited(wait_mask);
        }

        var wr_bar: ?u3 = null;
        var rd_bar: ?u3 = null;
        switch (eff.barrier_class) {
            .fixed => {},
            .var_write_read => {
                if (eff.write_regs.len > 0 or eff.write_preds.len > 0 or eff.write_uniforms.len > 0) {
                    const b = self.allocBarrier(&wait_mask);
                    if ((wait_mask & (@as(u6, 1) << b)) != 0) self.clearWaited(@as(u6, 1) << b);
                    wr_bar = b;
                    self.active_bars |= @as(u6, 1) << b;
                }
                if (eff.read_regs.len > 0) {
                    const rb = self.allocBarrier(&wait_mask);
                    if ((wait_mask & (@as(u6, 1) << rb)) != 0) self.clearWaited(@as(u6, 1) << rb);
                    rd_bar = rb;
                    self.active_bars |= @as(u6, 1) << rb;
                }
            },
            .var_read_only => {
                if (eff.read_regs.len > 0) {
                    const rb = self.allocBarrier(&wait_mask);
                    if ((wait_mask & (@as(u6, 1) << rb)) != 0) self.clearWaited(@as(u6, 1) << rb);
                    rd_bar = rb;
                    self.active_bars |= @as(u6, 1) << rb;
                }
            },
        }

        if (eff.async_commit_sb) |sb| {
            wr_bar = sb;
        }

        const is_async_wait = eff.async_wait_sb != null;
        const base_stall: u4 = if (eff.drains_all) 5 else if (is_async_wait) 4 else 2;
        const encoded = try enc.encodeArch(self.arch, inst, .{
            .stall = base_stall,
            .yield = eff.drains_all or is_async_wait,
            .write_barrier = wr_bar,
            .read_barrier = rd_bar,
            .wait_mask = wait_mask,
        });
        const idx = out.items.len;
        try out.append(allocator, encoded);

        if (eff.is_exit) {
            try exit_offsets.append(allocator, @intCast(idx * 16));
        }

        if (rd_bar) |rb| {
            const bit = @as(u6, 1) << rb;
            for (eff.read_regs.slice()) |r| self.regs[r].read_bars |= bit;
            for (eff.read_preds.slice()) |p| self.preds[p].read_bars |= bit;
            for (eff.read_uniforms.slice()) |u| self.uniforms[u].read_bars |= bit;
        }

        if (eff.war_latency > 0) {
            const war_done = self.cycle + @as(u32, eff.war_latency);
            for (eff.read_regs.slice()) |r| {
                if (war_done > self.regs[r].war_ready_cycle) {
                    self.regs[r].war_ready_cycle = war_done;
                }
            }
        }

        const done_cycle = self.cycle + @as(u32, eff.fixed_latency);
        for (eff.write_regs.slice()) |r| {
            self.regs[r].write_bar = wr_bar;
            self.regs[r].ready_cycle = if (wr_bar != null) self.cycle + 2 else done_cycle;
        }
        for (eff.write_preds.slice()) |p| {
            self.preds[p].write_bar = wr_bar;
            self.preds[p].ready_cycle = if (wr_bar != null) self.cycle + 2 else done_cycle;
            self.preds[p].guard_ready_cycle = if (wr_bar != null) self.cycle + 2 else self.cycle + @max(@as(u32, eff.fixed_latency), 13);
        }
        for (eff.write_uniforms.slice()) |u| {
            self.uniforms[u].write_bar = wr_bar;
            self.uniforms[u].ready_cycle = if (wr_bar != null) self.cycle + 2 else done_cycle;
        }

        self.cycle += base_stall;
        self.prev_insn_index = idx;

        if (eff.drains_all) {
            self.applyPrevStall(out, @max(eff.fixed_latency, base_stall));
            if (eff.terminates_block) {
                self.resetBlock();
            }
        }
        return idx;
    }
};

pub fn assemble(
    allocator: std.mem.Allocator,
    items: []const Item,
    append_tail: bool,
) AssembleError!Assembled {
    return assembleForArch(allocator, .sm_89, items, append_tail);
}

pub fn assembleForArch(
    allocator: std.mem.Allocator,
    arch: types.Arch,
    items: []const Item,
    append_tail: bool,
) AssembleError!Assembled {
    var out: std.ArrayListUnmanaged(types.Encoded) = .empty;
    errdefer out.deinit(allocator);
    var exit_offsets: std.ArrayListUnmanaged(u32) = .empty;
    errdefer exit_offsets.deinit(allocator);
    var label_positions: std.AutoHashMapUnmanaged(u32, usize) = .{};
    defer label_positions.deinit(allocator);
    var fixups: std.ArrayListUnmanaged(Fixup) = .empty;
    defer fixups.deinit(allocator);

    var tracker: Tracker = .{ .arch = arch };
    for (items) |item| {
        if (item == .inst) {
            const eff = enc.effectsArch(arch, item.inst);
            if (eff.async_commit_sb) |sb| {
                if (sb >= 6) return error.InvalidBarrier;
                tracker.reserved_bars |= @as(u6, 1) << sb;
            }
            if (eff.async_wait_sb) |sb| {
                if (sb >= 6) return error.InvalidBarrier;
                tracker.reserved_bars |= @as(u6, 1) << sb;
            }
        }
    }
    if (tracker.reserved_bars == 0x3f) return error.InvalidBarrier;

    for (items) |item| {
        switch (item) {
            .label => |id| {
                const pending = tracker.maxPendingCycle();
                try tracker.advanceToCycle(allocator, &out, pending);
                try tracker.emitDrainNop(allocator, &out);
                const gop = try label_positions.getOrPut(allocator, id);
                if (gop.found_existing) return error.DuplicateLabel;
                gop.value_ptr.* = out.items.len;
                tracker.resetBlock();
            },
            .inst => |inst| {
                _ = try tracker.emitInst(allocator, &out, &exit_offsets, inst);
            },
            .bra_label => |br| {
                const idx = try tracker.emitInst(allocator, &out, &exit_offsets, .{
                    .bra = .{ .guard = br.guard, .rel_bytes = 0 },
                });
                try fixups.append(allocator, .{ .insn_index = idx, .target_label = br.target });
            },
            .bssy_label => |bs| {
                const idx = try tracker.emitInst(allocator, &out, &exit_offsets, .{
                    .bssy = .{ .guard = bs.guard, .bar = bs.bar, .rel_bytes = 0 },
                });
                try fixups.append(allocator, .{ .insn_index = idx, .target_label = bs.target });
            },
        }
    }

    for (fixups.items) |fixup| {
        const target_idx = label_positions.get(fixup.target_label) orelse return error.UnknownLabel;
        const next_pc: i64 = @intCast((fixup.insn_index + 1) * 16);
        const target_pc: i64 = @intCast(target_idx * 16);
        const delta: i64 = target_pc - next_pc;
        const rel = std.math.cast(i32, delta) orelse return error.BranchOutOfRange;
        try enc.patchBranchOffsetArch(arch, &out.items[fixup.insn_index], rel);
    }

    if (append_tail) {
        try enc.appendSectionTailArch(arch, allocator, &out);
    }

    return .{
        .instructions = try out.toOwnedSlice(allocator),
        .exit_offsets = try exit_offsets.toOwnedSlice(allocator),
        .registers = @min(@max(tracker.max_reg_count, 2) + 2, 255),
        .barriers = tracker.barriers_used,
    };
}
