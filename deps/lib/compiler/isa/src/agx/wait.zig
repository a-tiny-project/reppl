const std = @import("std");
const types = @import("types.zig");
const enc = @import("encode.zig");

pub const Item = union(enum) {
    inst: enc.Inst,
    label: u32,
    jmp_exec_any: u32,
    jmp_exec_none: u32,
};

pub const AssembleError = types.EncodeError || error{
    DuplicateLabel,
    UnknownLabel,
    BranchOutOfRange,
    OutOfMemory,
};

pub const Assembled = struct {
    code: []u8,
    num_regs: u32,

    pub fn deinit(self: *Assembled, allocator: std.mem.Allocator) void {
        allocator.free(self.code);
        self.* = undefined;
    }
};

const Fixup = struct {
    byte_offset: usize,
    target_label: u32,
};

const Tracker = struct {
    reg_slot: [32]?types.Slot = @splat(null),
    active_slots: types.WaitMask = 0,
    next_slot: types.Slot = 0,
    max_reg_count: u32 = 1,

    fn noteReg(self: *Tracker, reg: types.Reg) void {
        const count = @as(u32, reg) + 1;
        if (count > self.max_reg_count) self.max_reg_count = count;
    }

    fn clearWaited(self: *Tracker, mask: types.WaitMask) void {
        if (mask == 0) return;
        self.active_slots &= ~mask;
        for (&self.reg_slot) |*slot_opt| {
            if (slot_opt.*) |s| {
                if ((mask & (@as(types.WaitMask, 1) << s)) != 0) {
                    slot_opt.* = null;
                }
            }
        }
    }

    fn allocSlot(
        self: *Tracker,
        allocator: std.mem.Allocator,
        out: *std.ArrayListUnmanaged(u8),
        wait_mask: *types.WaitMask,
    ) AssembleError!types.Slot {
        var i: u3 = 0;
        while (i < 6) : (i += 1) {
            const cand: types.Slot = @intCast((@as(u8, self.next_slot) + i) % 6);
            if ((self.active_slots & (@as(types.WaitMask, 1) << cand)) == 0) {
                self.next_slot = @intCast((@as(u8, cand) + 1) % 6);
                return cand;
            }
        }
        const evicted = self.next_slot;
        self.next_slot = @intCast((@as(u8, evicted) + 1) % 6);
        const evict_mask: types.WaitMask = (@as(types.WaitMask, 1) << evicted) | wait_mask.*;
        try self.emitDrain(allocator, out, evict_mask);
        wait_mask.* = 0;
        return evicted;
    }

    fn emitDrain(
        self: *Tracker,
        allocator: std.mem.Allocator,
        out: *std.ArrayListUnmanaged(u8),
        mask: types.WaitMask,
    ) AssembleError!void {
        if (mask == 0) return;
        var eff_mask = mask;
        const drain_reg: types.Reg = 0;
        if (self.reg_slot[drain_reg]) |s| {
            eff_mask |= @as(types.WaitMask, 1) << s;
        }
        self.noteReg(drain_reg);
        const raw = try enc.encode(.{ .iadd_ri = .{ .dst = drain_reg, .a = drain_reg, .imm = 0 } }, eff_mask);
        try out.appendSlice(allocator, raw.slice());
        self.clearWaited(eff_mask);
    }

    fn emitInst(
        self: *Tracker,
        allocator: std.mem.Allocator,
        out: *std.ArrayListUnmanaged(u8),
        inst_in: enc.Inst,
    ) AssembleError!usize {
        var inst = inst_in;
        const eff = enc.effects(inst);
        for (eff.reads.slice()) |r| self.noteReg(r);
        for (eff.writes.slice()) |r| self.noteReg(r);

        var wait_mask: types.WaitMask = 0;
        if (eff.drains_all) {
            wait_mask |= self.active_slots;
        } else {
            for (eff.reads.slice()) |r| {
                if (r < self.reg_slot.len) {
                    if (self.reg_slot[r]) |s| wait_mask |= @as(types.WaitMask, 1) << s;
                }
            }
            for (eff.writes.slice()) |r| {
                if (r < self.reg_slot.len) {
                    if (self.reg_slot[r]) |s| wait_mask |= @as(types.WaitMask, 1) << s;
                }
            }
        }

        if (eff.produces_slot != null) {
            const assigned = try self.allocSlot(allocator, out, &wait_mask);
            inst = enc.withSlot(inst, assigned);
        }

        var inline_wait: types.WaitMask = 0;
        switch (eff.wait_support) {
            .full_mask => {
                inline_wait = wait_mask;
                self.clearWaited(wait_mask);
            },
            .single_slot => {
                if (@popCount(wait_mask) == 1) {
                    inline_wait = wait_mask;
                    self.clearWaited(wait_mask);
                } else if (wait_mask != 0) {
                    try self.emitDrain(allocator, out, wait_mask);
                }
            },
            .none => {
                if (wait_mask != 0) {
                    try self.emitDrain(allocator, out, wait_mask);
                }
            },
        }

        const start_off = out.items.len;
        const encoded = try enc.encode(inst, inline_wait);
        try out.appendSlice(allocator, encoded.slice());

        if (eff.produces_slot != null) {
            const prod_slot = enc.effects(inst).produces_slot.?;
            self.active_slots |= @as(types.WaitMask, 1) << prod_slot;
            for (eff.writes.slice()) |r| {
                if (r < self.reg_slot.len) self.reg_slot[r] = prod_slot;
            }
        }
        return start_off;
    }
};

pub fn assemble(
    allocator: std.mem.Allocator,
    items: []const Item,
) AssembleError!Assembled {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);
    var label_offsets: std.AutoHashMapUnmanaged(u32, usize) = .{};
    defer label_offsets.deinit(allocator);
    var fixups: std.ArrayListUnmanaged(Fixup) = .empty;
    defer fixups.deinit(allocator);

    var tracker: Tracker = .{};

    for (items) |item| {
        switch (item) {
            .label => |id| {
                try tracker.emitDrain(allocator, &out, tracker.active_slots);
                const gop = try label_offsets.getOrPut(allocator, id);
                if (gop.found_existing) return error.DuplicateLabel;
                gop.value_ptr.* = out.items.len;
            },
            .inst => |inst| {
                _ = try tracker.emitInst(allocator, &out, inst);
            },
            .jmp_exec_any => |target| {
                const off = try tracker.emitInst(allocator, &out, .{ .jmp_exec_any = .{ .rel_bytes = 0 } });
                try fixups.append(allocator, .{ .byte_offset = off, .target_label = target });
            },
            .jmp_exec_none => |target| {
                const off = try tracker.emitInst(allocator, &out, .{ .jmp_exec_none = .{ .rel_bytes = 0 } });
                try fixups.append(allocator, .{ .byte_offset = off, .target_label = target });
            },
        }
    }

    for (fixups.items) |fixup| {
        const target_off = label_offsets.get(fixup.target_label) orelse return error.UnknownLabel;
        const delta: i64 = @as(i64, @intCast(target_off)) - @as(i64, @intCast(fixup.byte_offset));
        const rel = std.math.cast(i32, delta) orelse return error.BranchOutOfRange;
        var encoded = types.Encoded.fromSlice(out.items[fixup.byte_offset..][0..10]);
        try enc.patchBranchOffset(&encoded, rel);
        @memcpy(out.items[fixup.byte_offset..][0..10], encoded.slice());
    }

    return .{
        .code = try out.toOwnedSlice(allocator),
        .num_regs = tracker.max_reg_count,
    };
}
