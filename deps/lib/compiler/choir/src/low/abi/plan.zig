const std = @import("std");
const op = @import("../op.zig");
const module = @import("../module.zig");
const layout = @import("../layout.zig");

const Allocator = std.mem.Allocator;
const Type = op.Type;
const Param = module.Param;
const Signature = module.Signature;
const Extension = module.Extension;
const Shape = layout.Shape;
const DataLayout = layout.DataLayout;

pub const int: u8 = 0;
pub const float: u8 = 1;
pub const class_count = 2;

pub const Reg = struct {
    class: u8,
    index: u8,

    pub fn eql(a: Reg, b: Reg) bool {
        return a.class == b.class and a.index == b.index;
    }
};

pub const Loc = union(enum) {
    reg: Reg,
    stack: u32,
    entry_stack,

    pub fn eql(a: Loc, b: Loc) bool {
        return switch (a) {
            .reg => |r| b == .reg and r.eql(b.reg),
            .stack => |s| b == .stack and s == b.stack,
            .entry_stack => b == .entry_stack,
        };
    }
};

pub const Piece = struct {
    loc: Loc,
    offset: u32,
    size: u32,
    ty: Type,
    ext: Extension = .none,
    width: u8 = 0,
};

pub const Span = struct {
    start: u32,
    len: u32,
};

pub const Passing = struct {
    pieces: Span,
    indirect: bool = false,
};

pub const MemoryRule = enum { none, sysv, aapcs64, lp64d, win64 };
pub const StackPacking = enum { slots, natural };
pub const Variadic = enum { refuse, same, stack, count_vectors, win64 };

pub const ResultMemory = union(enum) {
    none,
    first_param: Reg,
    register: Reg,
};

pub const ConvTable = struct {
    name: []const u8,
    params: [class_count][]const u8,
    results: [class_count][]const u8,
    preserved: [class_count][]const u8,
    preserved_bits: [class_count]u16 = .{ 64, 128 },
    pinned: []const Reg = &.{},
    stack_params: bool = true,
    positional_params: bool = false,
    shadow_bytes: u8 = 0,
    max_results: u16 = std.math.maxInt(u16),
    memory: MemoryRule = .none,
    packing: StackPacking = .slots,
    variadic: Variadic = .refuse,
    vector_count: ?Reg = null,
    extend_bits: u8 = 0,
    callee_trusts_ext: bool = false,
    result_memory: ResultMemory = .none,
    entry_stack: bool = false,
    return_address_bytes: u8 = 0,
    slot_bytes: u8 = 8,
    stack_align_log2: u8 = 4,

    pub fn preserves(t: *const ConvTable, r: Reg) bool {
        return std.mem.indexOfScalar(u8, t.preserved[r.class], r.index) != null;
    }

    pub fn preservesBits(t: *const ConvTable, r: Reg, bits: u16) bool {
        return t.preserves(r) and t.preserved_bits[r.class] >= bits;
    }
};

pub const ClassInfo = struct {
    name: []const u8,
    count: u8,
    names: []const []const u8,
};

pub const Target = struct {
    name: []const u8,
    data: *const DataLayout,
    classes: [class_count]ClassInfo,
    conventions: []const *const ConvTable,

    pub fn find(t: *const Target, name: []const u8) ?*const ConvTable {
        for (t.conventions) |c| if (std.mem.eql(u8, c.name, name)) return c;
        return null;
    }

    pub fn regName(t: *const Target, r: Reg) []const u8 {
        return t.classes[r.class].names[r.index];
    }
};

pub const Error = error{
    OutOfMemory,
    UnknownConvention,
    MemoryByValue,
    NoStackParams,
    NotVariadic,
    TooManyResults,
    ResultsExceedRegisters,
    UnknownLayout,
};

pub const Assignment = struct {
    pieces: std.ArrayList(Piece) = .empty,
    params: std.ArrayList(Passing) = .empty,
    results: std.ArrayList(Passing) = .empty,
    result_memory: ?Loc = null,
    result_memory_returned: ?Reg = null,
    stack_bytes: u32 = 0,
    vector_count: ?Reg = null,
    vectors_used: u8 = 0,

    pub fn deinit(a: *Assignment, gpa: Allocator) void {
        a.pieces.deinit(gpa);
        a.params.deinit(gpa);
        a.results.deinit(gpa);
        a.* = undefined;
    }

    pub fn clear(a: *Assignment) void {
        a.pieces.clearRetainingCapacity();
        a.params.clearRetainingCapacity();
        a.results.clearRetainingCapacity();
        a.result_memory = null;
        a.result_memory_returned = null;
        a.stack_bytes = 0;
        a.vector_count = null;
        a.vectors_used = 0;
    }

    pub fn piecesOf(a: *const Assignment, p: Passing) []const Piece {
        return a.pieces.items[p.pieces.start..][0..p.pieces.len];
    }
};

const SysvClass = enum { none, integer, sse };

const Classified = union(enum) {
    memory,
    eightbytes: struct { count: u8, classes: [2]SysvClass, float_bytes: [2]u8 },
};

fn classifySysv(shape: Shape) Classified {
    if (shape.size == 0 or shape.size > 16) return .memory;
    var out: [2]SysvClass = .{ .none, .none };
    var float_end: [2]u8 = .{ 0, 0 };
    for (shape.fields) |f| {
        const bytes: u32 = f.ty.bytes();
        if (f.offset % bytes != 0) return .memory;
        const word = f.offset / 8;
        const class: SysvClass = if (f.ty.isFloat()) .sse else .integer;
        out[word] = merge(out[word], class);
        float_end[word] = @max(float_end[word], @as(u8, @intCast(f.offset % 8 + bytes)));
    }
    const count: u8 = @intCast((shape.size + 7) / 8);
    for (out[0..count]) |*c| if (c.* == .none) {
        c.* = .sse;
    };
    return .{ .eightbytes = .{ .count = count, .classes = out, .float_bytes = float_end } };
}

fn merge(a: SysvClass, b: SysvClass) SysvClass {
    if (a == b) return a;
    if (a == .none) return b;
    if (b == .none) return a;
    return .integer;
}

fn homogeneousFloat(shape: Shape) ?Type {
    if (shape.fields.len == 0 or shape.fields.len > 4) return null;
    const first = shape.fields[0].ty;
    if (!first.isFloat()) return null;
    const bytes: u32 = first.bytes();
    for (shape.fields, 0..) |f, k| {
        if (f.ty != first or f.offset != k * bytes) return null;
    }
    if (shape.size != bytes * shape.fields.len) return null;
    return first;
}

const Lp64dFp = struct {
    count: u8,
    floats: u8,
    ints: u8,
    fields: [2]module.Field,
};

fn classifyLp64dFp(shape: Shape) ?Lp64dFp {
    if (shape.fields.len == 0 or shape.fields.len > 2 or shape.size == 0 or shape.size > 16) return null;
    var result: Lp64dFp = .{ .count = 0, .floats = 0, .ints = 0, .fields = undefined };
    for (shape.fields) |f| {
        if (f.ty.bytes() > 8) return null;
        if (f.ty.isFloat()) {
            result.floats += 1;
        } else {
            result.ints += 1;
        }
        result.fields[result.count] = f;
        result.count += 1;
    }
    if (result.floats == 0) return null;
    return result;
}

pub const Request = struct {
    target: *const Target,
    table: *const ConvTable,
    sig: Signature,
    layouts: []const module.Layout,
};

const Lists = struct {
    regs: [class_count][]const u8,
    next: [class_count]usize = .{ 0, 0 },

    fn left(l: *const Lists, class: u8) usize {
        return l.regs[class].len - l.next[class];
    }

    fn take(l: *Lists, class: u8) Reg {
        const r: Reg = .{ .class = class, .index = l.regs[class][l.next[class]] };
        l.next[class] += 1;
        return r;
    }

    fn takePositional(l: *Lists, class: u8, positional: bool) Reg {
        const r = l.take(class);
        if (positional) {
            const other = 1 - class;
            if (l.next[other] < l.regs[other].len) l.next[other] += 1;
        }
        return r;
    }

    fn exhaust(l: *Lists, class: u8) void {
        l.next[class] = l.regs[class].len;
    }
};

const Builder = struct {
    gpa: Allocator,
    req: Request,
    out: *Assignment,
    stack: u32 = 0,

    fn table(b: *const Builder) *const ConvTable {
        return b.req.table;
    }

    fn data(b: *const Builder) *const DataLayout {
        return b.req.target.data;
    }

    fn shapeOf(b: *const Builder, p: Param) Error!?Shape {
        if (p.layout == module.none) return null;
        if (p.layout >= b.req.layouts.len) return error.UnknownLayout;
        return Shape.of(b.req.layouts[p.layout]);
    }

    fn piece(b: *Builder, p: Piece) Error!void {
        try b.out.pieces.append(b.gpa, p);
    }

    fn widthFor(b: *const Builder, ty: Type, ext: Extension) u8 {
        if (ext == .none or !ty.isInt()) return 0;
        const bits = b.table().extend_bits;
        if (bits <= ty.bits()) return 0;
        return bits;
    }

    fn stackSlot(b: *Builder, bytes: u32, align_log2: u8, packed_: bool) u32 {
        const slot: u32 = b.table().slot_bytes;
        const alignment: u32 = if (packed_) @as(u32, 1) << @intCast(align_log2) else @max(slot, @as(u32, 1) << @intCast(align_log2));
        const at = std.mem.alignForward(u32, b.stack, alignment);
        b.stack = at + if (packed_) bytes else std.mem.alignForward(u32, bytes, slot);
        return at;
    }

    fn scalarParam(b: *Builder, lists: *Lists, p: Param, variadic: bool) Error!void {
        const t = b.table();
        if (t.memory == .win64 and p.ty.isVector()) return error.MemoryByValue;
        const class: u8 = if (p.ty.isFloat() or p.ty.isVector()) float else int;
        const width = b.widthFor(p.ty, p.ext);
        const bytes = b.data().size(p.ty);
        const on_stack = variadic and t.variadic == .stack;
        if (t.memory == .lp64d and class == float) {
            if (!variadic and lists.left(float) > 0) {
                return b.piece(.{ .loc = .{ .reg = lists.take(float) }, .offset = 0, .size = bytes, .ty = p.ty, .ext = p.ext, .width = width });
            }
            if (lists.left(int) > 0) {
                return b.piece(.{ .loc = .{ .reg = lists.take(int) }, .offset = 0, .size = bytes, .ty = p.ty, .ext = p.ext, .width = width });
            }
        } else if (!on_stack and lists.left(class) > 0) {
            return b.piece(.{ .loc = .{ .reg = lists.takePositional(class, t.positional_params) }, .offset = 0, .size = bytes, .ty = p.ty, .ext = p.ext, .width = width });
        }
        if (!t.stack_params) return error.NoStackParams;
        const packed_ = t.packing == .natural and !on_stack;
        const raw_align = b.data().alignLog2(p.ty);
        const slot_align = if (p.ty.isVector()) @min(raw_align, t.stack_align_log2) else raw_align;
        const at = b.stackSlot(bytes, slot_align, packed_);
        try b.piece(.{ .loc = .{ .stack = at }, .offset = 0, .size = bytes, .ty = p.ty, .ext = p.ext, .width = width });
    }

    fn memoryOnStack(b: *Builder, shape: Shape, natural_align_log2: ?u8) Error!void {
        if (!b.table().stack_params) return error.NoStackParams;
        const at = if (natural_align_log2) |a|
            b.stackSlot(shape.size, a, true)
        else
            b.stackSlot(shape.size, shape.align_log2, false);
        try b.piece(.{ .loc = .{ .stack = at }, .offset = 0, .size = shape.size, .ty = .none });
    }

    fn memoryParam(b: *Builder, lists: *Lists, shape: Shape, variadic: bool) Error!bool {
        const t = b.table();
        switch (t.memory) {
            .none => return error.MemoryByValue,
            .sysv => switch (classifySysv(shape)) {
                .memory => {
                    try b.memoryOnStack(shape, null);
                    return false;
                },
                .eightbytes => |e| {
                    var need: [class_count]usize = .{ 0, 0 };
                    for (e.classes[0..e.count]) |c| need[if (c == .sse) float else int] += 1;
                    if (lists.left(int) < need[int] or lists.left(float) < need[float]) {
                        try b.memoryOnStack(shape, null);
                        return false;
                    }
                    for (e.classes[0..e.count], 0..) |c, k| {
                        const offset: u32 = @intCast(k * 8);
                        const size = @min(8, shape.size - offset);
                        if (c == .sse) {
                            const ty: Type = if (e.float_bytes[k] <= 4) .f32 else .f64;
                            try b.piece(.{ .loc = .{ .reg = lists.take(float) }, .offset = offset, .size = size, .ty = ty });
                        } else {
                            try b.piece(.{ .loc = .{ .reg = lists.take(int) }, .offset = offset, .size = size, .ty = .i64 });
                        }
                    }
                    return false;
                },
            },
            .aapcs64 => {
                const on_stack_variadic = variadic and t.variadic == .stack;
                if (homogeneousFloat(shape)) |element| {
                    const n = shape.fields.len;
                    if (!on_stack_variadic and lists.left(float) >= n) {
                        for (shape.fields) |f| try b.piece(.{ .loc = .{ .reg = lists.take(float) }, .offset = f.offset, .size = f.ty.bytes(), .ty = element });
                        return false;
                    }
                    lists.exhaust(float);
                    const natural_ = if (t.packing == .natural and !on_stack_variadic) b.data().alignLog2(element) else null;
                    try b.memoryOnStack(shape, natural_);
                    return false;
                }
                if (shape.size > 16) {
                    if (!on_stack_variadic and lists.left(int) > 0) {
                        try b.piece(.{ .loc = .{ .reg = lists.take(int) }, .offset = 0, .size = 8, .ty = .ptr });
                    } else {
                        if (!t.stack_params) return error.NoStackParams;
                        try b.piece(.{ .loc = .{ .stack = b.stackSlot(8, 3, false) }, .offset = 0, .size = 8, .ty = .ptr });
                    }
                    return true;
                }
                const words: usize = (shape.size + 7) / 8;
                if (!on_stack_variadic) {
                    if (shape.align_log2 >= 4 and lists.next[int] % 2 == 1) lists.next[int] += @intFromBool(lists.left(int) > 0);
                    if (lists.left(int) >= words) {
                        for (0..words) |k| {
                            const offset: u32 = @intCast(k * 8);
                            try b.piece(.{ .loc = .{ .reg = lists.take(int) }, .offset = offset, .size = @min(8, shape.size - offset), .ty = .i64 });
                        }
                        return false;
                    }
                    lists.exhaust(int);
                }
                try b.memoryOnStack(shape, null);
                return false;
            },
            .lp64d => {
                if (!variadic) {
                    if (classifyLp64dFp(shape)) |fp| {
                        if (lists.left(float) >= fp.floats and lists.left(int) >= fp.ints) {
                            for (fp.fields[0..fp.count]) |f| {
                                const class: u8 = if (f.ty.isFloat()) float else int;
                                try b.piece(.{ .loc = .{ .reg = lists.take(class) }, .offset = f.offset, .size = f.ty.bytes(), .ty = f.ty });
                            }
                            return false;
                        }
                    }
                }
                if (shape.size > 16) {
                    if (lists.left(int) > 0) {
                        try b.piece(.{ .loc = .{ .reg = lists.take(int) }, .offset = 0, .size = 8, .ty = .ptr });
                    } else {
                        if (!t.stack_params) return error.NoStackParams;
                        try b.piece(.{ .loc = .{ .stack = b.stackSlot(8, 3, false) }, .offset = 0, .size = 8, .ty = .ptr });
                    }
                    return true;
                }
                if (shape.size == 0) return false;
                const words: usize = (shape.size + 7) / 8;
                if (shape.align_log2 >= 4 and lists.next[int] % 2 == 1 and lists.left(int) > 0) {
                    lists.next[int] += 1;
                }
                if (lists.left(int) == 0) {
                    try b.memoryOnStack(shape, null);
                    return false;
                }
                for (0..words) |k| {
                    const offset: u32 = @intCast(k * 8);
                    const size = @min(8, shape.size - offset);
                    if (lists.left(int) > 0) {
                        try b.piece(.{ .loc = .{ .reg = lists.take(int) }, .offset = offset, .size = size, .ty = .i64 });
                    } else {
                        if (!t.stack_params) return error.NoStackParams;
                        try b.piece(.{ .loc = .{ .stack = b.stackSlot(size, 3, false) }, .offset = offset, .size = size, .ty = .i64 });
                    }
                }
                return false;
            },
            .win64 => {
                const by_value = shape.size == 1 or shape.size == 2 or shape.size == 4 or shape.size == 8;
                if (by_value) {
                    if (lists.left(int) > 0) {
                        try b.piece(.{ .loc = .{ .reg = lists.takePositional(int, t.positional_params) }, .offset = 0, .size = shape.size, .ty = .i64 });
                    } else {
                        if (!t.stack_params) return error.NoStackParams;
                        try b.piece(.{ .loc = .{ .stack = b.stackSlot(8, 3, false) }, .offset = 0, .size = shape.size, .ty = .i64 });
                    }
                    return false;
                }
                if (lists.left(int) > 0) {
                    try b.piece(.{ .loc = .{ .reg = lists.takePositional(int, t.positional_params) }, .offset = 0, .size = 8, .ty = .ptr });
                } else {
                    if (!t.stack_params) return error.NoStackParams;
                    try b.piece(.{ .loc = .{ .stack = b.stackSlot(8, 3, false) }, .offset = 0, .size = 8, .ty = .ptr });
                }
                return true;
            },
        }
    }

    fn result(b: *Builder, lists: *Lists, p: Param) Error!bool {
        const start: u32 = @intCast(b.out.pieces.items.len);
        if (try b.shapeOf(p)) |shape| {
            switch (b.table().memory) {
                .none => return error.MemoryByValue,
                .sysv => switch (classifySysv(shape)) {
                    .memory => return true,
                    .eightbytes => |e| {
                        for (e.classes[0..e.count], 0..) |c, k| {
                            const class = if (c == .sse) float else int;
                            if (lists.left(class) == 0) return error.ResultsExceedRegisters;
                            const offset: u32 = @intCast(k * 8);
                            const ty: Type = if (c == .sse) (if (e.float_bytes[k] <= 4) .f32 else .f64) else .i64;
                            try b.piece(.{ .loc = .{ .reg = lists.take(class) }, .offset = offset, .size = @min(8, shape.size - offset), .ty = ty });
                        }
                    },
                },
                .aapcs64 => {
                    if (homogeneousFloat(shape)) |element| {
                        if (lists.left(float) < shape.fields.len) return error.ResultsExceedRegisters;
                        for (shape.fields) |f| try b.piece(.{ .loc = .{ .reg = lists.take(float) }, .offset = f.offset, .size = f.ty.bytes(), .ty = element });
                    } else if (shape.size > 16) {
                        return true;
                    } else {
                        const words: usize = (shape.size + 7) / 8;
                        if (lists.left(int) < words) return error.ResultsExceedRegisters;
                        for (0..words) |k| {
                            const offset: u32 = @intCast(k * 8);
                            try b.piece(.{ .loc = .{ .reg = lists.take(int) }, .offset = offset, .size = @min(8, shape.size - offset), .ty = .i64 });
                        }
                    }
                },
                .lp64d => {
                    if (classifyLp64dFp(shape)) |fp| {
                        if (lists.left(float) >= fp.floats and lists.left(int) >= fp.ints) {
                            for (fp.fields[0..fp.count]) |f| {
                                const class: u8 = if (f.ty.isFloat()) float else int;
                                try b.piece(.{ .loc = .{ .reg = lists.take(class) }, .offset = f.offset, .size = f.ty.bytes(), .ty = f.ty });
                            }
                        } else return error.ResultsExceedRegisters;
                    } else if (shape.size > 16) {
                        return true;
                    } else if (shape.size > 0) {
                        const words: usize = (shape.size + 7) / 8;
                        if (lists.left(int) < words) return error.ResultsExceedRegisters;
                        for (0..words) |k| {
                            const offset: u32 = @intCast(k * 8);
                            try b.piece(.{ .loc = .{ .reg = lists.take(int) }, .offset = offset, .size = @min(8, shape.size - offset), .ty = .i64 });
                        }
                    }
                },
                .win64 => {
                    if (shape.size == 1 or shape.size == 2 or shape.size == 4 or shape.size == 8) {
                        if (lists.left(int) == 0) return error.ResultsExceedRegisters;
                        try b.piece(.{ .loc = .{ .reg = lists.take(int) }, .offset = 0, .size = shape.size, .ty = .i64 });
                    } else if (shape.size > 0) {
                        return true;
                    }
                },
            }
        } else {
            if (b.table().memory == .win64 and p.ty.isVector()) return error.MemoryByValue;
            const class: u8 = if (p.ty.isFloat() or p.ty.isVector()) float else int;
            const bytes = b.data().size(p.ty);
            const raw_align = b.data().alignLog2(p.ty);
            const slot_align = if (p.ty.isVector()) @min(raw_align, b.table().stack_align_log2) else raw_align;
            const loc: Loc = if (lists.left(class) > 0)
                .{ .reg = lists.take(class) }
            else if (b.table().stack_params)
                .{ .stack = b.stackSlot(bytes, slot_align, b.table().packing == .natural) }
            else
                return error.ResultsExceedRegisters;
            try b.piece(.{ .loc = loc, .offset = 0, .size = bytes, .ty = p.ty, .ext = p.ext, .width = b.widthFor(p.ty, p.ext) });
        }
        try b.out.results.append(b.gpa, .{ .pieces = .{ .start = start, .len = @as(u32, @intCast(b.out.pieces.items.len)) - start } });
        return false;
    }
};

pub fn assign(gpa: Allocator, req: Request, out: *Assignment) Error!void {
    out.clear();
    const t = req.table;
    const sig = req.sig;
    if (sig.params.len > sig.fixedCount() and t.variadic == .refuse) return error.NotVariadic;
    if (sig.results.len > t.max_results) return error.TooManyResults;
    var b: Builder = .{ .gpa = gpa, .req = req, .out = out, .stack = t.shadow_bytes };

    var results: Lists = .{ .regs = t.results };
    var memory_result = false;
    for (sig.results) |p| {
        if (try b.result(&results, p)) {
            if (sig.results.len != 1) return error.TooManyResults;
            memory_result = true;
        }
    }

    var params: Lists = .{ .regs = t.params };
    if (memory_result) {
        out.results.clearRetainingCapacity();
        out.pieces.clearRetainingCapacity();
        switch (t.result_memory) {
            .none => return error.MemoryByValue,
            .first_param => |returned| {
                out.result_memory = .{ .reg = params.takePositional(int, t.positional_params) };
                out.result_memory_returned = returned;
            },
            .register => |r| out.result_memory = .{ .reg = r },
        }
        try out.results.append(gpa, .{ .pieces = .{ .start = 0, .len = 0 }, .indirect = true });
    }

    for (sig.params, 0..) |p, k| {
        const start: u32 = @intCast(out.pieces.items.len);
        var indirect = false;
        if (t.entry_stack and k == 0) {
            try b.piece(.{ .loc = .entry_stack, .offset = 0, .size = req.target.data.size(.ptr), .ty = .ptr });
        } else if (try b.shapeOf(p)) |shape| {
            indirect = try b.memoryParam(&params, shape, k >= sig.fixedCount());
        } else {
            try b.scalarParam(&params, p, k >= sig.fixedCount());
        }
        try out.params.append(gpa, .{ .pieces = .{ .start = start, .len = @as(u32, @intCast(out.pieces.items.len)) - start }, .indirect = indirect });
    }

    if (sig.variadic() and t.variadic == .count_vectors) {
        out.vector_count = t.vector_count;
        out.vectors_used = @intCast(params.next[float]);
    }
    out.stack_bytes = std.mem.alignForward(u32, b.stack, t.slot_bytes);
}

pub const TableError = error{ PinnedPassed, PinnedClobbered, UnknownRegister, TrustWithoutExtension };

pub fn validate(target: *const Target, t: *const ConvTable) TableError!void {
    if (t.callee_trusts_ext and t.extend_bits == 0) return error.TrustWithoutExtension;
    for (0..class_count) |c| {
        for ([_][]const u8{ t.params[c], t.results[c], t.preserved[c] }) |list| {
            for (list) |index| if (index >= target.classes[c].count) return error.UnknownRegister;
        }
    }
    for (t.pinned) |pin| {
        if (std.mem.indexOfScalar(u8, t.params[pin.class], pin.index) != null) return error.PinnedPassed;
        if (std.mem.indexOfScalar(u8, t.results[pin.class], pin.index) != null) return error.PinnedPassed;
        if (!t.preserves(pin)) return error.PinnedClobbered;
    }
}
