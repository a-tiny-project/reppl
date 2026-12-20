const std = @import("std");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const fact_mod = @import("fact/root.zig");

const Writer = std.Io.Writer;
const Type = op_mod.Type;
const Module = module_mod.Module;
const Signature = module_mod.Signature;
const Param = module_mod.Param;
const Function = function_mod.Function;
const Value = function_mod.Value;
const Edge = function_mod.Edge;
const none = function_mod.none;

pub fn plainName(name: []const u8) bool {
    if (name.len == 0) return false;
    for (name) |c| {
        if (!(std.ascii.isAlphanumeric(c) or c == '_' or c == '.' or c == '$')) return false;
    }
    return true;
}

pub fn symbolName(w: *Writer, name: []const u8) Writer.Error!void {
    if (plainName(name)) return w.print("@{s}", .{name});
    try w.writeAll("@\"");
    for (name) |c| {
        if (c == '"' or c == '\\' or c < 0x20 or c >= 0x7f) {
            try w.print("\\x{x:0>2}", .{c});
        } else try w.writeByte(c);
    }
    try w.writeByte('"');
}

fn symbol(w: *Writer, m: *const Module, id: u32) Writer.Error!void {
    if (id >= m.symbols.items.len) return w.print("@?{d}", .{id});
    try symbolName(w, m.symbols.items[id].name);
}

fn param(w: *Writer, m: *const Module, p: Param) Writer.Error!void {
    if (p.layout != none and p.layout < m.layouts.items.len) {
        const l = m.layouts.items[p.layout];
        try w.print("mem({d}, {d}, [", .{ l.size, @as(u64, 1) << @intCast(l.align_log2) });
        for (l.fields, 0..) |field, k| {
            if (k != 0) try w.writeAll(", ");
            try w.print("{d}: {s}", .{ field.offset, field.ty.name() });
        }
        try w.writeAll("])");
    } else try w.writeAll(p.ty.name());
    if (p.extent != 0) try w.print(" extent {d}", .{p.extent});
    if (p.span != module_mod.no_span) try w.print(" span {d}", .{p.span});
    if (p.sret) try w.writeAll(" sret");
    switch (p.ext) {
        .none => {},
        .zero => try w.writeAll(" zext"),
        .sign => try w.writeAll(" sext"),
    }
}

pub fn signature(w: *Writer, m: *const Module, s: Signature) Writer.Error!void {
    try w.writeByte('(');
    const fixed = s.fixedCount();
    for (s.params, 0..) |p, k| {
        if (k != 0) try w.writeAll(", ");
        if (k == fixed and s.variadic()) try w.writeAll("... ");
        try param(w, m, p);
    }
    if (s.variadic() and fixed == s.params.len) try w.writeAll(if (s.params.len == 0) "..." else ", ...");
    try w.writeByte(')');
    if (s.results.len == 1) {
        try w.writeAll(" -> ");
        try param(w, m, s.results[0]);
    } else if (s.results.len > 1) {
        try w.writeAll(" -> (");
        for (s.results, 0..) |p, k| {
            if (k != 0) try w.writeAll(", ");
            try param(w, m, p);
        }
        try w.writeByte(')');
    }
    const conv = if (s.conv < m.conventions.items.len) m.conventions.items[s.conv].name else "?";
    try w.print(" conv({s})", .{conv});
}

fn sigId(w: *Writer, m: *const Module, id: u32) Writer.Error!void {
    if (id >= m.signatures.items.len) return w.print("sig?{d}", .{id});
    try signature(w, m, m.sig(id));
}

fn value(w: *Writer, v: Value) Writer.Error!void {
    try w.print("%{d}", .{v});
}

fn values(w: *Writer, vs: []const Value) Writer.Error!void {
    for (vs, 0..) |v, k| {
        if (k != 0) try w.writeAll(", ");
        try value(w, v);
    }
}

fn edge(w: *Writer, e: Edge) Writer.Error!void {
    try w.print("b{d}(", .{e.block});
    try values(w, e.args);
    try w.writeByte(')');
}

pub fn integer(w: *Writer, bits: u64, t: Type) Writer.Error!void {
    if (t == .i1 or !t.isInt()) return w.print("{d}", .{bits});
    try w.print("{d}", .{function_mod.signExtend(bits, t)});
}

pub fn float(w: *Writer, bits: u64, t: Type) Writer.Error!void {
    var buffer: [64]u8 = undefined;
    const text: []const u8 = (if (t == .f32)
        std.fmt.bufPrint(&buffer, "{d}", .{@as(f32, @bitCast(@as(u32, @truncate(bits))))})
    else
        std.fmt.bufPrint(&buffer, "{d}", .{@as(f64, @bitCast(bits))})) catch "";
    if (floatText(text, t)) |back| {
        if (back == bits) return w.writeAll(text);
    }
    if (t == .f32) return w.print("0x{x:0>8}", .{bits});
    try w.print("0x{x:0>16}", .{bits});
}

pub fn floatText(text: []const u8, t: Type) ?u64 {
    for (text) |c| {
        if (!(std.ascii.isDigit(c) or c == '-' or c == '.' or c == 'e' or c == '+')) return null;
    }
    if (t == .f32) {
        const x = std.fmt.parseFloat(f32, text) catch return null;
        return @as(u32, @bitCast(x));
    }
    const x = std.fmt.parseFloat(f64, text) catch return null;
    return @bitCast(x);
}

fn memSuffix(w: *Writer, flags: op_mod.MemFlags) Writer.Error!void {
    try w.print(" align {d}", .{flags.alignment()});
    if (flags.ordering != .plain) try w.print(" {s}", .{op_mod.enumName(op_mod.Ordering, flags.ordering) orelse "?"});
    if (flags.@"volatile") try w.writeAll(" volatile");
}

fn ordering(w: *Writer, o: op_mod.Ordering) Writer.Error!void {
    try w.print(" {s}", .{op_mod.enumName(op_mod.Ordering, o) orelse "?"});
}

pub fn instruction(w: *Writer, m: *const Module, f: *const Function, i: Value) Writer.Error!void {
    const o = f.op(i);
    const t = f.ty(i);
    if (t != .none) try w.print("%{d} = ", .{i});
    try w.writeAll(m.opName(o));
    if (!o.isCore()) {
        if (f.b(i) != 0) try w.writeByte(' ');
        return values(w, f.operandList(i));
    }
    switch (o.family()) {
        .iconst => {
            try w.writeByte(' ');
            try integer(w, f.iconstValue(i), t);
            try w.print(" : {s}", .{t.name()});
        },
        .fconst => {
            try w.writeByte(' ');
            try float(w, f.fconstBits(i), t);
            try w.print(" : {s}", .{t.name()});
        },
        .param => try w.print(" {d} : {s}", .{ f.a(i), t.name() }),
        .int_binary, .float_binary, .overflow, .ptr_add => {
            try w.print(" %{d}, %{d}", .{ f.a(i), f.b(i) });
            if (f.isGuarded(i)) try w.writeAll(" guarded");
        },
        .int_unary, .float_unary => try w.print(" %{d}", .{f.a(i)}),
        .splat, .bitmask => try w.print(" %{d} : {s}", .{ f.a(i), t.name() }),
        .extract => try w.print(" %{d}, {d}", .{ f.a(i), f.aux(i) }),
        .insert => try w.print(" %{d}, %{d}, {d}", .{ f.a(i), f.b(i), f.aux(i) }),
        .shuffle => {
            const vs = f.operandList(i);
            try w.print(" %{d}, %{d}, [", .{ vs[0], vs[1] });
            for (0..t.lanes()) |k| {
                if (k != 0) try w.writeAll(", ");
                try w.print("{d}", .{f.shuffleLane(i, @intCast(k))});
            }
            try w.print("] : {s}", .{t.name()});
        },
        .reduce => try w.print(" {s} %{d}", .{ op_mod.enumName(op_mod.ReduceKind, f.reduceKind(i)) orelse "?", f.a(i) }),
        .icmp => try w.print(" {s} %{d}, %{d}", .{ op_mod.enumName(op_mod.IntCond, f.intCond(i)) orelse "?", f.a(i), f.b(i) }),
        .fcmp => try w.print(" {s} %{d}, %{d}", .{ op_mod.enumName(op_mod.FloatCond, f.floatCond(i)) orelse "?", f.a(i), f.b(i) }),
        .select, .fma => {
            try w.writeByte(' ');
            try values(w, f.operandList(i));
        },
        .convert => {
            try w.print(" %{d} : {s}", .{ f.a(i), t.name() });
            if (f.isGuarded(i)) try w.writeAll(" guarded");
        },
        .slot_addr => try w.print(" s{d}", .{f.a(i)}),
        .symbol_addr, .tls_addr => {
            try w.writeByte(' ');
            try symbol(w, m, f.a(i));
        },
        .load => {
            const flags = f.memFlags(i);
            try w.print(" %{d} : {s}", .{ f.a(i), t.name() });
            if (f.b(i) != 0) try w.print(" from {s} {s}", .{ f.memoryType(i).name(), if (flags.sign) "sext" else "zext" });
            try memSuffix(w, flags);
        },
        .store => {
            try w.print(" %{d}, %{d}", .{ f.a(i), f.b(i) });
            if (t != .none) try w.print(" : {s}", .{t.name()});
            try memSuffix(w, f.memFlags(i));
        },
        .atomic_rmw => {
            const flags: op_mod.RmwFlags = @bitCast(f.aux(i));
            try w.print(" {s} %{d}, %{d}", .{ op_mod.enumName(op_mod.Rmw, flags.rmw) orelse "?", f.a(i), f.b(i) });
            try ordering(w, flags.ordering);
        },
        .cmpxchg => {
            const flags: op_mod.CasFlags = @bitCast(f.aux(i));
            try w.writeByte(' ');
            try values(w, f.operandList(i));
            try ordering(w, flags.success);
            try ordering(w, flags.failure);
        },
        .fence => try ordering(w, @fromBackingInt(@intCast(@as(u3, @truncate(f.aux(i)))))),
        .prefetch => {
            const flags: op_mod.PrefetchFlags = @bitCast(@as(u8, @truncate(f.aux(i))));
            try w.print(" %{d} {s} {s} {s}", .{ f.a(i), if (flags.write) "write" else "read", @tagName(flags.locality), if (flags.instruction) "instruction" else "data" });
        },
        .mem_copy, .mem_set => {
            try w.writeByte(' ');
            try values(w, f.operandList(i));
            try w.print(" align {d}", .{f.memFlags(i).alignment()});
        },
        .call => {
            try w.writeByte(' ');
            try symbol(w, m, f.callee(i));
            try w.writeByte('(');
            try values(w, f.operandList(i));
            try w.writeByte(')');
        },
        .call_indirect => {
            const vs = f.operandList(i);
            try w.print(" %{d}(", .{vs[0]});
            try values(w, vs[1..]);
            try w.writeAll(") : ");
            try sigId(w, m, f.extra[f.a(i)]);
        },
        .proj => try w.print(" %{d}, {d}", .{ f.a(i), f.b(i) }),
        .br => {
            try w.writeByte(' ');
            try edge(w, f.succ(i, 0));
        },
        .cond_br => {
            try w.print(" %{d}, ", .{f.a(i)});
            try edge(w, f.succ(i, 0));
            try w.writeAll(", ");
            try edge(w, f.succ(i, 1));
        },
        .switch_ => {
            const st = if (f.a(i) < f.insts.len) f.ty(f.a(i)) else .none;
            try w.print(" %{d}, ", .{f.a(i)});
            try edge(w, f.succ(i, 0));
            try w.writeAll(", [");
            for (1..f.succCount(i)) |k| {
                if (k != 1) try w.writeAll(", ");
                try integer(w, f.caseValue(i, @intCast(k - 1)), st);
                try w.writeAll(": ");
                try edge(w, f.succ(i, @intCast(k)));
            }
            try w.writeByte(']');
        },
        .ret => {
            if (f.b(i) != 0) try w.writeByte(' ');
            try values(w, f.operandList(i));
        },
        .trap => {
            const code: op_mod.TrapCode = @fromBackingInt(@intCast(f.a(i)));
            if (op_mod.enumName(op_mod.TrapCode, code)) |name| try w.print(" {s}", .{name}) else try w.print(" {d}", .{f.a(i)});
        },
        .unreachable_, .frame_addr => {},
        .intrinsic => unreachable,
    }
    if (o == .call or o == .call_indirect) {
        if (f.callFlags(i).no_inline) try w.writeAll(" no_inline");
        if (f.callFlags(i).may_tail) try w.writeAll(" may_tail");
    }
}

pub fn fact(w: *Writer, m: *const Module, x: fact_mod.Fact) Writer.Error!void {
    switch (x.kind) {
        .range => try w.print("!range({d}, {d})", .{ x.lo, x.hi }),
        .mem => {
            try w.writeAll("!mem(");
            switch (x.object) {
                .slot => try w.print("s{d}", .{x.id}),
                .param => try w.print("p{d}", .{x.id}),
                .data => try symbol(w, m, x.id),
            }
            try w.print(", {d}, {d})", .{ x.lo, x.hi });
        },
    }
}

pub fn body(w: *Writer, m: *const Module, f: *const Function) Writer.Error!void {
    try w.writeAll(" {\n");
    for (f.slots, 0..) |s, k| try w.print("  slot s{d} {d} align {d}\n", .{ k, s.size, @as(u64, 1) << @intCast(s.align_log2) });
    for (f.blocks, 0..) |blk, id| {
        try w.print("b{d}{s}:\n", .{ id, if (blk.cold) " cold" else "" });
        for (blk.first..blk.end()) |i| {
            try w.writeAll("  ");
            try instruction(w, m, f, @intCast(i));
            if (f.fact(@intCast(i))) |x| {
                try w.writeByte(' ');
                try fact(w, m, x);
            }
            try w.writeByte('\n');
        }
    }
    try w.writeAll("}\n");
}

pub fn function(w: *Writer, m: *const Module, f: *const Function) Writer.Error!void {
    try w.writeAll("func ");
    try sigId(w, m, f.sig);
    try body(w, m, f);
}

pub fn module(w: *Writer, m: *const Module) Writer.Error!void {
    for (m.conventions.items[module_mod.builtin_conventions.len..]) |c| try w.print("convention {s}\n", .{c.name});
    for (m.intrinsics.items) |d| {
        try w.print("intrinsic {s}(", .{d.name});
        for (d.operands, 0..) |t, k| {
            if (k != 0) try w.writeAll(", ");
            try w.writeAll(t.name());
        }
        try w.print(") -> {s} {s}\n", .{ d.result.name(), @tagName(d.effect) });
    }
    for (m.symbols.items, 0..) |s, k| {
        const linkage = if (s.linkage == .@"export") "export " else "";
        switch (s.kind) {
            .function => {
                try w.print("{s}func {s}{s}", .{ if (s.linkage == .import) "declare " else "", linkage, if (s.inlinable) "" else "noinline " });
                try symbolName(w, s.name);
                try sigId(w, m, s.sig);
                if (m.body(@intCast(k))) |f| try body(w, m, f) else try w.writeByte('\n');
            },
            .absolute => {
                try w.writeAll("absolute ");
                try symbolName(w, s.name);
                if (s.sig != none) try sigId(w, m, s.sig);
                try w.writeByte('\n');
            },
            .data, .tls => {
                if (s.linkage == .import) {
                    try w.print("declare {s} ", .{@tagName(s.kind)});
                    try symbolName(w, s.name);
                    if (s.extent != 0) try w.print(" extent {d}", .{s.extent});
                    try w.writeByte('\n');
                    continue;
                }
                const d = m.data.items[s.def];
                try w.print("{s} {s}", .{ @tagName(s.kind), linkage });
                try symbolName(w, s.name);
                try w.print(" size {d} align {d}{s}", .{ d.size, @as(u64, 1) << @intCast(d.align_log2), if (d.writable) " writable" else "" });
                if (d.bytes.len != 0) {
                    try w.writeAll(" x\"");
                    for (d.bytes) |byte| try w.print("{x:0>2}", .{byte});
                    try w.writeByte('"');
                }
                for (d.relocs) |r| {
                    try w.print(" reloc {d} ", .{r.offset});
                    try symbol(w, m, r.symbol);
                    try w.print(" {d}", .{r.addend});
                }
                try w.writeByte('\n');
            },
        }
    }
}
