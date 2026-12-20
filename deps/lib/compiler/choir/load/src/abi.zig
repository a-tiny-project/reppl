const std = @import("std");
const artifact = @import("artifact/root.zig");

const Signature = artifact.Signature;

pub const int: u8 = 0;
pub const float: u8 = 1;
pub const class_count = 2;
pub const no_layout: u32 = std.math.maxInt(u32);

pub const max_parameters = Signature.max_parameters + 1;
pub const max_pieces = max_parameters + Signature.max_results + 1;

pub const Type = enum {
    none,
    i1,
    i8,
    i16,
    i32,
    i64,
    ptr,
    f32,
    f64,

    pub fn bits(t: Type) u8 {
        return switch (t) {
            .none => 0,
            .i1 => 1,
            .i8 => 8,
            .i16 => 16,
            .i32, .f32 => 32,
            .i64, .ptr, .f64 => 64,
        };
    }

    pub fn bytes(t: Type) u32 {
        return switch (t) {
            .none => 0,
            .i1, .i8 => 1,
            .i16 => 2,
            .i32, .f32 => 4,
            .i64, .ptr, .f64 => 8,
        };
    }

    pub fn alignLog2(t: Type) u8 {
        return switch (t) {
            .none, .i1, .i8 => 0,
            .i16 => 1,
            .i32, .f32 => 2,
            .i64, .ptr, .f64 => 3,
        };
    }

    pub fn isFloat(t: Type) bool {
        return t == .f32 or t == .f64;
    }

    pub fn isInt(t: Type) bool {
        return switch (t) {
            .i1, .i8, .i16, .i32, .i64 => true,
            else => false,
        };
    }
};

pub const Extension = enum { none, sign, zero };

pub const Field = struct {
    offset: u32,
    ty: Type,
};

pub const Layout = struct {
    size: u32,
    align_log2: u8,
    fields: []const Field,
};

pub const Param = struct {
    ty: Type = .none,
    ext: Extension = .none,
    layout: u32 = no_layout,

    pub fn scalar(ty: Type) Param {
        return .{ .ty = ty };
    }

    pub fn memory(layout: u32) Param {
        return .{ .layout = layout };
    }
};

pub const CallSignature = struct {
    params: []const Param,
    results: []const Param,
};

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

pub const MemoryRule = enum { none, sysv, aapcs64, lp64d };
pub const StackPacking = enum { slots, natural };

pub const ResultMemory = union(enum) {
    none,
    first_param: Reg,
    register: Reg,
};

pub const ConvTable = struct {
    name: []const u8,
    params: [class_count][]const u8,
    results: [class_count][]const u8,
    stack_params: bool = true,
    max_results: u16 = std.math.maxInt(u16),
    memory: MemoryRule = .none,
    packing: StackPacking = .slots,
    extend_bits: u8 = 0,
    result_memory: ResultMemory = .none,
    slot_bytes: u8 = 8,
};

pub const Target = struct {
    name: []const u8,
    conventions: []const *const ConvTable,

    pub fn find(t: *const Target, name: []const u8) ?*const ConvTable {
        for (t.conventions) |c| if (std.mem.eql(u8, c.name, name)) return c;
        return null;
    }
};

pub const Error = error{
    CapacityExceeded,
    MemoryByValue,
    NoStackParams,
    TooManyResults,
    ResultsExceedRegisters,
    UnknownLayout,
};

pub const Assignment = struct {
    pieces_buf: [max_pieces]Piece = undefined,
    pieces_len: usize = 0,
    params_buf: [max_parameters]Passing = undefined,
    params_len: usize = 0,
    results_buf: [Signature.max_results]Passing = undefined,
    results_len: usize = 0,
    result_memory: ?Loc = null,
    result_memory_returned: ?Reg = null,
    stack_bytes: u32 = 0,

    pub fn clear(a: *Assignment) void {
        a.pieces_len = 0;
        a.params_len = 0;
        a.results_len = 0;
        a.result_memory = null;
        a.result_memory_returned = null;
        a.stack_bytes = 0;
    }

    pub fn pieces(a: *const Assignment) []const Piece {
        return a.pieces_buf[0..a.pieces_len];
    }

    pub fn params(a: *const Assignment) []const Passing {
        return a.params_buf[0..a.params_len];
    }

    pub fn results(a: *const Assignment) []const Passing {
        return a.results_buf[0..a.results_len];
    }

    pub fn piecesOf(a: *const Assignment, p: Passing) []const Piece {
        return a.pieces_buf[p.pieces.start..][0..p.pieces.len];
    }

    fn appendPiece(a: *Assignment, piece: Piece) Error!void {
        if (a.pieces_len == a.pieces_buf.len) return error.CapacityExceeded;
        a.pieces_buf[a.pieces_len] = piece;
        a.pieces_len += 1;
    }

    fn appendParam(a: *Assignment, passing: Passing) Error!void {
        if (a.params_len == a.params_buf.len) return error.CapacityExceeded;
        a.params_buf[a.params_len] = passing;
        a.params_len += 1;
    }

    fn appendResult(a: *Assignment, passing: Passing) Error!void {
        if (a.results_len == a.results_buf.len) return error.CapacityExceeded;
        a.results_buf[a.results_len] = passing;
        a.results_len += 1;
    }
};

const SysvClass = enum { none, integer, sse };

const Classified = union(enum) {
    memory,
    eightbytes: struct { count: u8, classes: [2]SysvClass, float_bytes: [2]u8 },
};

fn classifySysv(shape: Layout) Classified {
    if (shape.size == 0 or shape.size > 16) return .memory;
    var out: [2]SysvClass = .{ .none, .none };
    var float_end: [2]u8 = .{ 0, 0 };
    for (shape.fields) |f| {
        const size_bytes: u32 = f.ty.bytes();
        if (f.offset % size_bytes != 0) return .memory;
        const word = f.offset / 8;
        const class: SysvClass = if (f.ty.isFloat()) .sse else .integer;
        out[word] = merge(out[word], class);
        float_end[word] = @max(float_end[word], @as(u8, @intCast(f.offset % 8 + size_bytes)));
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

fn homogeneousFloat(shape: Layout) ?Type {
    if (shape.fields.len == 0 or shape.fields.len > 4) return null;
    const first = shape.fields[0].ty;
    if (!first.isFloat()) return null;
    const size_bytes: u32 = first.bytes();
    for (shape.fields, 0..) |f, k| {
        if (f.ty != first or f.offset != k * size_bytes) return null;
    }
    if (shape.size != size_bytes * shape.fields.len) return null;
    return first;
}

const Lp64dFp = struct {
    count: u8,
    floats: u8,
    ints: u8,
    fields: [2]Field,
};

fn classifyLp64dFp(shape: Layout) ?Lp64dFp {
    if (shape.fields.len == 0 or shape.fields.len > 2 or shape.size == 0 or shape.size > 16) return null;
    var res: Lp64dFp = .{ .count = 0, .floats = 0, .ints = 0, .fields = undefined };
    for (shape.fields) |f| {
        if (f.ty.bytes() > 8) return null;
        if (f.ty.isFloat()) {
            res.floats += 1;
        } else {
            res.ints += 1;
        }
        res.fields[res.count] = f;
        res.count += 1;
    }
    if (res.floats == 0) return null;
    return res;
}

pub const Request = struct {
    table: *const ConvTable,
    sig: CallSignature,
    layouts: []const Layout,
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
};

const Builder = struct {
    req: Request,
    out: *Assignment,
    stack: u32 = 0,

    fn table(b: *const Builder) *const ConvTable {
        return b.req.table;
    }

    fn shapeOf(b: *const Builder, p: Param) Error!?Layout {
        if (p.layout == no_layout) return null;
        if (p.layout >= b.req.layouts.len) return error.UnknownLayout;
        return b.req.layouts[p.layout];
    }

    fn widthFor(b: *const Builder, ty: Type, ext: Extension) u8 {
        if (ext == .none or !ty.isInt()) return 0;
        const nbits = b.table().extend_bits;
        if (nbits <= ty.bits()) return 0;
        return nbits;
    }

    fn stackSlot(b: *Builder, size_bytes: u32, align_log2: u8, packed_: bool) u32 {
        const slot: u32 = b.table().slot_bytes;
        const alignment: u32 = if (packed_) @as(u32, 1) << @intCast(align_log2) else @max(slot, @as(u32, 1) << @intCast(align_log2));
        const at = std.mem.alignForward(u32, b.stack, alignment);
        b.stack = at + if (packed_) size_bytes else std.mem.alignForward(u32, size_bytes, slot);
        return at;
    }

    fn scalarParam(b: *Builder, lists: *Lists, p: Param) Error!void {
        const t = b.table();
        const class: u8 = if (p.ty.isFloat()) float else int;
        const width = b.widthFor(p.ty, p.ext);
        const size_bytes = p.ty.bytes();
        if (t.memory == .lp64d and class == float) {
            if (lists.left(float) > 0) {
                return b.out.appendPiece(.{ .loc = .{ .reg = lists.take(float) }, .offset = 0, .size = size_bytes, .ty = p.ty, .ext = p.ext, .width = width });
            }
            if (lists.left(int) > 0) {
                return b.out.appendPiece(.{ .loc = .{ .reg = lists.take(int) }, .offset = 0, .size = size_bytes, .ty = p.ty, .ext = p.ext, .width = width });
            }
        } else if (lists.left(class) > 0) {
            return b.out.appendPiece(.{ .loc = .{ .reg = lists.take(class) }, .offset = 0, .size = size_bytes, .ty = p.ty, .ext = p.ext, .width = width });
        }
        if (!t.stack_params) return error.NoStackParams;
        const at = b.stackSlot(size_bytes, p.ty.alignLog2(), t.packing == .natural);
        try b.out.appendPiece(.{ .loc = .{ .stack = at }, .offset = 0, .size = size_bytes, .ty = p.ty, .ext = p.ext, .width = width });
    }

    fn result(b: *Builder, lists: *Lists, p: Param) Error!bool {
        const start: u32 = @intCast(b.out.pieces_len);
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
                            try b.out.appendPiece(.{ .loc = .{ .reg = lists.take(class) }, .offset = offset, .size = @min(8, shape.size - offset), .ty = ty });
                        }
                    },
                },
                .aapcs64 => {
                    if (homogeneousFloat(shape)) |element| {
                        if (lists.left(float) < shape.fields.len) return error.ResultsExceedRegisters;
                        for (shape.fields) |f| try b.out.appendPiece(.{ .loc = .{ .reg = lists.take(float) }, .offset = f.offset, .size = f.ty.bytes(), .ty = element });
                    } else if (shape.size > 16) {
                        return true;
                    } else {
                        const words: usize = (shape.size + 7) / 8;
                        if (lists.left(int) < words) return error.ResultsExceedRegisters;
                        for (0..words) |k| {
                            const offset: u32 = @intCast(k * 8);
                            try b.out.appendPiece(.{ .loc = .{ .reg = lists.take(int) }, .offset = offset, .size = @min(8, shape.size - offset), .ty = .i64 });
                        }
                    }
                },
                .lp64d => {
                    if (classifyLp64dFp(shape)) |fp| {
                        if (lists.left(float) >= fp.floats and lists.left(int) >= fp.ints) {
                            for (fp.fields[0..fp.count]) |f| {
                                const class: u8 = if (f.ty.isFloat()) float else int;
                                try b.out.appendPiece(.{ .loc = .{ .reg = lists.take(class) }, .offset = f.offset, .size = f.ty.bytes(), .ty = f.ty });
                            }
                        } else return error.ResultsExceedRegisters;
                    } else if (shape.size > 16) {
                        return true;
                    } else if (shape.size > 0) {
                        const words: usize = (shape.size + 7) / 8;
                        if (lists.left(int) < words) return error.ResultsExceedRegisters;
                        for (0..words) |k| {
                            const offset: u32 = @intCast(k * 8);
                            try b.out.appendPiece(.{ .loc = .{ .reg = lists.take(int) }, .offset = offset, .size = @min(8, shape.size - offset), .ty = .i64 });
                        }
                    }
                },
            }
        } else {
            const class: u8 = if (p.ty.isFloat()) float else int;
            const size_bytes = p.ty.bytes();
            const loc: Loc = if (lists.left(class) > 0)
                .{ .reg = lists.take(class) }
            else if (b.table().stack_params)
                .{ .stack = b.stackSlot(size_bytes, p.ty.alignLog2(), b.table().packing == .natural) }
            else
                return error.ResultsExceedRegisters;
            try b.out.appendPiece(.{ .loc = loc, .offset = 0, .size = size_bytes, .ty = p.ty, .ext = p.ext, .width = b.widthFor(p.ty, p.ext) });
        }
        try b.out.appendResult(.{ .pieces = .{ .start = start, .len = @as(u32, @intCast(b.out.pieces_len)) - start } });
        return false;
    }
};

pub fn assign(req: Request, out: *Assignment) Error!void {
    out.clear();
    const t = req.table;
    const sig = req.sig;
    if (sig.results.len > t.max_results) return error.TooManyResults;
    var b: Builder = .{ .req = req, .out = out };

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
        out.results_len = 0;
        out.pieces_len = 0;
        switch (t.result_memory) {
            .none => return error.MemoryByValue,
            .first_param => |returned| {
                out.result_memory = .{ .reg = params.take(int) };
                out.result_memory_returned = returned;
            },
            .register => |r| out.result_memory = .{ .reg = r },
        }
        try out.appendResult(.{ .pieces = .{ .start = 0, .len = 0 }, .indirect = true });
    }

    for (sig.params) |p| {
        const start: u32 = @intCast(out.pieces_len);
        std.debug.assert(p.layout == no_layout);
        try b.scalarParam(&params, p);
        try out.appendParam(.{ .pieces = .{ .start = start, .len = @as(u32, @intCast(out.pieces_len)) - start }, .indirect = false });
    }
    out.stack_bytes = std.mem.alignForward(u32, b.stack, t.slot_bytes);
}

pub const x86_64 = struct {
    const rax: u8 = 0;
    const rcx: u8 = 1;
    const rdx: u8 = 2;
    const rsi: u8 = 6;
    const rdi: u8 = 7;
    const r8: u8 = 8;
    const r9: u8 = 9;
    const r10: u8 = 10;
    const r11: u8 = 11;

    const int_params = [_]u8{ rdi, rsi, rdx, rcx, r8, r9 };
    const float_params = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7 };
    const c_int_results = [_]u8{ rax, rdx };
    const c_float_results = [_]u8{ 0, 1 };
    const caller_saved = [_]u8{ rax, rdx, rcx, rsi, rdi, r8, r9, r10, r11 };
    const all_xmm = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };

    pub const c: ConvTable = .{
        .name = "c",
        .params = .{ &int_params, &float_params },
        .results = .{ &c_int_results, &c_float_results },
        .max_results = 1,
        .memory = .sysv,
        .extend_bits = 32,
        .result_memory = .{ .first_param = .{ .class = int, .index = rax } },
    };

    pub const choir: ConvTable = .{
        .name = "choir",
        .params = .{ &int_params, &float_params },
        .results = .{ &caller_saved, &all_xmm },
        .extend_bits = 64,
    };

    pub const linux: Target = .{
        .name = "x86_64-linux",
        .conventions = &.{ &choir, &c },
    };

    pub const darwin: Target = .{
        .name = "x86_64-macos",
        .conventions = &.{ &choir, &c },
    };
};

pub const aarch64 = struct {
    const x8: u8 = 8;
    const eight = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7 };
    const int_results = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15 };
    const float_results = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31 };

    pub const linux_c: ConvTable = .{
        .name = "c",
        .params = .{ &eight, &eight },
        .results = .{ &eight, &eight },
        .max_results = 1,
        .memory = .aapcs64,
        .result_memory = .{ .register = .{ .class = int, .index = x8 } },
    };

    pub const darwin_c: ConvTable = .{
        .name = "c",
        .params = .{ &eight, &eight },
        .results = .{ &eight, &eight },
        .max_results = 1,
        .memory = .aapcs64,
        .packing = .natural,
        .extend_bits = 32,
        .result_memory = .{ .register = .{ .class = int, .index = x8 } },
    };

    pub const choir: ConvTable = .{
        .name = "choir",
        .params = .{ &eight, &eight },
        .results = .{ &int_results, &float_results },
        .extend_bits = 64,
    };

    pub const linux: Target = .{
        .name = "aarch64-linux",
        .conventions = &.{ &choir, &linux_c },
    };

    pub const darwin: Target = .{
        .name = "aarch64-macos",
        .conventions = &.{ &choir, &darwin_c },
    };
};

pub const riscv64 = struct {
    const a0: u8 = 10;
    const arg_regs = [_]u8{ 10, 11, 12, 13, 14, 15, 16, 17 };
    const c_results = [_]u8{ 10, 11 };
    const int_results = [_]u8{ 10, 11, 12, 13, 14, 15, 16, 17, 5, 6, 7, 28, 29 };
    const float_results = [_]u8{ 10, 11, 12, 13, 14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 28, 29, 30 };

    pub const linux_c: ConvTable = .{
        .name = "c",
        .params = .{ &arg_regs, &arg_regs },
        .results = .{ &c_results, &c_results },
        .max_results = 1,
        .memory = .lp64d,
        .extend_bits = 64,
        .result_memory = .{ .first_param = .{ .class = int, .index = a0 } },
    };

    pub const choir: ConvTable = .{
        .name = "choir",
        .params = .{ &arg_regs, &arg_regs },
        .results = .{ &int_results, &float_results },
        .extend_bits = 64,
    };

    pub const linux: Target = .{
        .name = "riscv64-linux",
        .conventions = &.{ &choir, &linux_c },
    };
};
