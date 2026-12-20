const std = @import("std");
const function = @import("function.zig");
const abstract = @import("abstract.zig");

const Allocator = std.mem.Allocator;
const Builder = function.Builder;
const VReg = function.VReg;
const BlockId = function.BlockId;

pub const Config = struct {
    max_depth: u8 = 3,
    region_steps: u8 = 6,
    max_args: u8 = 3,
    call_percent: u8 = 6,
    flags_percent: u8 = 30,
    float_percent: u8 = 30,
    irreducible_percent: u8 = 0,
};

const Value = struct { vreg: VReg, class: u8 };

pub const Binop = enum { add, sub, mul, xor, add_any, add_tied, add_early };

pub const Inst = union(enum) {
    args: []const VReg,
    iconst: struct { d: VReg, value: i64 },
    binop: struct { kind: Binop, d: VReg, x: VReg, y: VReg },
    cvt: struct { d: VReg, x: VReg },
    load: struct { d: VReg, addr: u8 },
    store: struct { x: VReg, addr: u8 },
    call: struct { d: VReg, args: []const VReg, imm: i32 },
    branch: struct { flags: bool, x: VReg, y: VReg, then: function.Succ, otherwise: function.Succ },
    jump: function.Succ,
    ret: VReg,
};

pub const Isa = struct {
    context: *anyopaque,
    emitFn: *const fn (context: *anyopaque, b: *Builder, block: BlockId, inst: Inst) anyerror!void,

    pub fn emit(self: Isa, b: *Builder, block: BlockId, inst: Inst) !void {
        return self.emitFn(self.context, b, block, inst);
    }
};

const Gen = struct {
    b: *Builder,
    random: std.Random,
    config: Config,
    isa: Isa,
    pool: std.ArrayList(Value) = .empty,
    arena: Allocator,

    fn emit(self: *Gen, block: BlockId, inst: Inst) !void {
        try self.isa.emit(self.b, block, inst);
    }

    fn pick(self: *Gen, class: u8) !VReg {
        var count: usize = 0;
        for (self.pool.items) |v| {
            if (v.class == class) count += 1;
        }
        if (count == 0) return error.EmptyPool;
        var n = self.random.uintLessThan(usize, count);
        var bias = self.random.uintLessThan(u8, 4);
        if (bias == 0 and count > 2) n = count - 1 - self.random.uintLessThan(usize, @min(count, 3));
        bias = 0;
        for (self.pool.items) |v| {
            if (v.class != class) continue;
            if (n == 0) return v.vreg;
            n -= 1;
        }
        unreachable;
    }

    fn fresh(self: *Gen, class: u8) !VReg {
        const v = try self.b.vreg(class);
        try self.pool.append(self.arena, .{ .vreg = v, .class = class });
        return v;
    }

    fn constant(self: *Gen, block: BlockId, class: u8, value: i64) !VReg {
        const v = try self.fresh(class);
        try self.emit(block, .{ .iconst = .{ .d = v, .value = value } });
        return v;
    }

    fn randomClass(self: *Gen) u8 {
        return if (self.random.uintLessThan(u8, 100) < self.config.float_percent) 1 else 0;
    }

    fn ensure(self: *Gen, block: BlockId, class: u8) !void {
        for (self.pool.items) |v| if (v.class == class) return;
        _ = try self.constant(block, class, self.random.int(i8));
    }

    fn simple(self: *Gen, block: BlockId) !void {
        const class = self.randomClass();
        try self.ensure(block, class);
        const roll = self.random.uintLessThan(u8, 100);
        if (roll < 8) {
            _ = try self.constant(block, class, self.random.int(i16));
        } else if (roll < 14) {
            const other: u8 = 1 - class;
            try self.ensure(block, other);
            const src = try self.pick(other);
            const d = try self.fresh(class);
            try self.emit(block, .{ .cvt = .{ .d = d, .x = src } });
        } else if (roll < 22) {
            const src = try self.pick(class);
            try self.emit(block, .{ .store = .{ .x = src, .addr = self.random.uintLessThan(u8, abstract.memory_words) } });
        } else if (roll < 27) {
            const d = try self.fresh(class);
            try self.emit(block, .{ .load = .{ .d = d, .addr = self.random.uintLessThan(u8, abstract.memory_words) } });
        } else {
            const x = try self.pick(class);
            const y = try self.pick(class);
            const d = try self.fresh(class);
            var kind: Binop = @fromBackingInt(@intCast(self.random.uintLessThan(u8, 7)));
            if (class == 1 and kind == .mul) kind = .xor;
            try self.emit(block, .{ .binop = .{ .kind = kind, .d = d, .x = x, .y = y } });
        }
    }

    fn call(self: *Gen, block: BlockId) !void {
        try self.ensure(block, 0);
        const count = self.random.uintLessThan(u8, self.config.max_args + 1);
        const args = try self.arena.alloc(VReg, count);
        for (args) |*arg| arg.* = try self.pick(0);
        const d = try self.b.vreg(0);
        try self.emit(block, .{ .call = .{ .d = d, .args = args, .imm = self.random.int(i32) } });
        try self.pool.append(self.arena, .{ .vreg = d, .class = 0 });
    }

    fn branch(self: *Gen, block: BlockId, then_block: BlockId, then_args: []const VReg, else_block: BlockId, else_args: []const VReg) !void {
        try self.ensure(block, 0);
        const x = try self.pick(0);
        const y = try self.pick(0);
        const flags = self.random.uintLessThan(u8, 100) < self.config.flags_percent;
        try self.emit(block, .{ .branch = .{
            .flags = flags,
            .x = x,
            .y = y,
            .then = .{ .target = then_block, .args = then_args },
            .otherwise = .{ .target = else_block, .args = else_args },
        } });
    }

    fn jump(self: *Gen, block: BlockId, target: BlockId, args: []const VReg) !void {
        try self.emit(block, .{ .jump = .{ .target = target, .args = args } });
    }

    fn mergeClasses(self: *Gen) ![]u8 {
        const count = 1 + self.random.uintLessThan(u8, 3);
        const classes = try self.arena.alloc(u8, count);
        for (classes) |*c| c.* = self.randomClass();
        return classes;
    }

    fn argsFor(self: *Gen, block: BlockId, classes: []const u8) ![]VReg {
        const args = try self.arena.alloc(VReg, classes.len);
        for (classes, args) |class, *arg| {
            try self.ensure(block, class);
            arg.* = try self.pick(class);
        }
        return args;
    }

    fn ifElse(self: *Gen, block: BlockId, depth: u8) !BlockId {
        const classes = try self.mergeClasses();
        for (classes) |class| try self.ensure(block, class);
        const one_armed = self.random.boolean();
        const then_block = try self.b.block();
        const else_block = if (one_armed) undefined else try self.b.block();
        const merge = try self.b.block();
        const outer = self.pool.items.len;
        if (one_armed) {
            const direct = try self.argsFor(block, classes);
            try self.branch(block, then_block, &.{}, merge, direct);
        } else {
            try self.branch(block, then_block, &.{}, else_block, &.{});
        }
        const then_end = try self.region(then_block, depth + 1);
        try self.jump(then_end, merge, try self.argsFor(then_end, classes));
        self.pool.items.len = outer;
        if (!one_armed) {
            const else_end = try self.region(else_block, depth + 1);
            try self.jump(else_end, merge, try self.argsFor(else_end, classes));
            self.pool.items.len = outer;
        }
        for (classes) |class| {
            const p = try self.fresh(class);
            try self.b.param(merge, p);
        }
        return merge;
    }

    fn loop(self: *Gen, block: BlockId, depth: u8) !BlockId {
        const classes = try self.mergeClasses();
        const n = try self.constant(block, 0, 1 + self.random.uintLessThan(u8, 3));
        const zero = try self.constant(block, 0, 0);
        const init_args = try self.arena.alloc(VReg, classes.len + 1);
        init_args[0] = zero;
        @memcpy(init_args[1..], try self.argsFor(block, classes));
        const header = try self.b.block();
        try self.jump(block, header, init_args);
        const counter = try self.fresh(0);
        try self.b.param(header, counter);
        for (classes) |class| try self.b.param(header, try self.fresh(class));
        const outer = self.pool.items.len;
        const do_while = self.random.boolean();
        if (do_while) {
            const latch = try self.region(header, depth + 1);
            const one = try self.constant(latch, 0, 1);
            const next = try self.fresh(0);
            try self.emit(latch, .{ .binop = .{ .kind = .add, .d = next, .x = counter, .y = one } });
            const back = try self.arena.alloc(VReg, classes.len + 1);
            back[0] = next;
            @memcpy(back[1..], try self.argsFor(latch, classes));
            const exit = try self.b.block();
            try self.emit(latch, .{ .branch = .{ .flags = false, .x = next, .y = n, .then = .{ .target = header, .args = back }, .otherwise = .{ .target = exit } } });
            return exit;
        }
        const body = try self.b.block();
        const exit = try self.b.block();
        try self.emit(header, .{ .branch = .{ .flags = false, .x = counter, .y = n, .then = .{ .target = body }, .otherwise = .{ .target = exit } } });
        const end = try self.region(body, depth + 1);
        const one = try self.constant(end, 0, 1);
        const next = try self.fresh(0);
        try self.emit(end, .{ .binop = .{ .kind = .add, .d = next, .x = counter, .y = one } });
        const back = try self.arena.alloc(VReg, classes.len + 1);
        back[0] = next;
        @memcpy(back[1..], try self.argsFor(end, classes));
        try self.jump(end, header, back);
        self.pool.items.len = outer;
        return exit;
    }

    fn twoEntryCycle(self: *Gen, block: BlockId) !BlockId {
        const first = try self.b.block();
        const second = try self.b.block();
        const exit = try self.b.block();
        try self.branch(block, first, &.{}, second, &.{});
        try self.simple(first);
        try self.jump(first, second, &.{});
        try self.branch(second, first, &.{}, exit, &.{});
        return exit;
    }

    fn region(self: *Gen, start: BlockId, depth: u8) anyerror!BlockId {
        var block = start;
        const steps = 1 + self.random.uintLessThan(u8, self.config.region_steps);
        for (0..steps) |_| {
            const roll = self.random.uintLessThan(u8, 100);
            if (self.random.uintLessThan(u8, 100) < self.config.irreducible_percent) {
                block = try self.twoEntryCycle(block);
            } else if (depth < self.config.max_depth and roll < 12) {
                block = try self.ifElse(block, depth);
            } else if (depth < self.config.max_depth and roll < 20) {
                block = try self.loop(block, depth);
            } else if (roll < 20 + self.config.call_percent) {
                try self.call(block);
            } else {
                try self.simple(block);
            }
        }
        return block;
    }
};

pub fn generate(gpa: Allocator, machine: *const abstract.Machine, seed: u64, config: Config) !function.Function {
    var lowering: abstract.Lowering = .{ .machine = machine };
    return generateFor(gpa, lowering.isa(), &machine.target, seed, config);
}

pub fn generateFor(gpa: Allocator, isa: Isa, target: *const function.Target, seed: u64, config: Config) !function.Function {
    var prng = std.Random.DefaultPrng.init(seed);
    var b = Builder.init(gpa);
    defer b.deinit();
    var g: Gen = .{ .b = &b, .random = prng.random(), .config = config, .isa = isa, .arena = b.arena_state.allocator() };
    const entry = try b.block();
    const arg_count = g.random.uintLessThan(u8, config.max_args + 1);
    const args = try g.arena.alloc(VReg, arg_count);
    for (args) |*arg| arg.* = try g.fresh(0);
    try g.emit(entry, .{ .args = args });
    const end = try g.region(entry, 0);
    try g.ensure(end, 0);
    const result = try g.pick(0);
    try g.emit(end, .{ .ret = result });
    return b.finish(gpa, target);
}
