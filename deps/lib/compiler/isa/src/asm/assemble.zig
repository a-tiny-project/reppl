const std = @import("std");
const pp = @import("preprocess.zig");
const expr = @import("expr.zig");
const x86_asm = @import("x86.zig");
const aarch64_asm = @import("aarch64.zig");
const root = @import("root.zig");

const Arch = root.Arch;
const Options = root.Options;
const SectionKind = root.SectionKind;
const SectionFlags = root.SectionFlags;
const Section = root.Section;
const Binding = root.Binding;
const Symbol = root.Symbol;
const RelocKind = root.RelocKind;
const Relocation = root.Relocation;
const Object = root.Object;
const Error = root.Error;

const BuildSection = struct {
    name: []const u8,
    kind: SectionKind,
    flags: SectionFlags,
    alignment: u32 = 1,
    bytes: std.ArrayList(u8) = .empty,
    size: u64 = 0,
};

const LocalDef = struct {
    num: u32,
    section: u32,
    offset: u64,
};

const PendingFixup = struct {
    section: u32,
    offset: u64,
    inst_offset: u64,
    inst_seq: usize = 0,
    origin: u8,
    size: u8,
    kind: RelocKind,
    value: expr.Value,
    local_snapshot: usize,
    is_branch: bool,
    is_data: bool,
};

const PendingSize = struct {
    symbol_index: usize,
    section: u32,
    offset: u64,
    expr_text: []const u8,
    local_snapshot: usize,
};

const PendingAlias = struct {
    symbol_index: usize,
    target_name: []const u8,
    addend: i64,
};

const AsmMacro = struct {
    params: [][]const u8,
    lines: [][]const u8,
};

const State = struct {
    alloc: std.mem.Allocator,
    options: Options,
    align_pow2: bool,
    altmacro: bool = false,
    macros: std.StringHashMapUnmanaged(AsmMacro) = .empty,
    macro_counter: usize = 0,
    def_symbol: ?usize = null,
    long_branches: ?*const std.AutoHashMapUnmanaged(usize, void) = null,
    inst_seq: usize = 0,
    sections: std.ArrayList(BuildSection) = .empty,
    section_map: std.StringHashMapUnmanaged(u32) = .empty,
    current_section: u32 = 0,
    prev_section: u32 = 0,
    section_stack: std.ArrayList(u32) = .empty,
    symbols: std.ArrayList(Symbol) = .empty,
    symbol_map: std.StringHashMapUnmanaged(usize) = .empty,
    const_defs: std.StringHashMapUnmanaged(i64) = .empty,
    local_labels: std.ArrayList(LocalDef) = .empty,
    fixups: std.ArrayList(PendingFixup) = .empty,
    pending_sizes: std.ArrayList(PendingSize) = .empty,
    pending_aliases: std.ArrayList(PendingAlias) = .empty,

    fn currentSec(self: *State) *BuildSection {
        return &self.sections.items[self.current_section];
    }

    fn currentOffset(self: *const State) u64 {
        return self.sections.items[self.current_section].size;
    }

    fn ensureSection(
        self: *State,
        name: []const u8,
        kind: SectionKind,
        flags: SectionFlags,
    ) Error!u32 {
        if (self.section_map.get(name)) |idx| return idx;
        const idx: u32 = @intCast(self.sections.items.len);
        const dup_name = try self.alloc.dupe(u8, name);
        try self.sections.append(self.alloc, .{
            .name = dup_name,
            .kind = kind,
            .flags = flags,
        });
        try self.section_map.put(self.alloc, dup_name, idx);
        return idx;
    }

    fn switchSection(
        self: *State,
        name: []const u8,
        kind: SectionKind,
        flags: SectionFlags,
    ) Error!void {
        const idx = try self.ensureSection(name, kind, flags);
        if (idx != self.current_section) {
            self.prev_section = self.current_section;
            self.current_section = idx;
        }
    }

    fn ensureSymbol(self: *State, name: []const u8) Error!usize {
        if (self.symbol_map.get(name)) |idx| return idx;
        const idx = self.symbols.items.len;
        const dup_name = try self.alloc.dupe(u8, name);
        try self.symbols.append(self.alloc, .{ .name = dup_name });
        try self.symbol_map.put(self.alloc, dup_name, idx);
        return idx;
    }

    fn emitBytes(self: *State, data: []const u8) Error!void {
        const sec = self.currentSec();
        if (sec.flags.progbits) {
            try sec.bytes.appendSlice(self.alloc, data);
        }
        sec.size += data.len;
    }

    fn emitZero(self: *State, count: u64, fill: u8) Error!void {
        const sec = self.currentSec();
        if (sec.flags.progbits) {
            const n: usize = @intCast(count);
            try sec.bytes.appendNTimes(self.alloc, fill, n);
        }
        sec.size += count;
    }

    fn makeResolver(self: *const State, sec: u32, off: u64, snapshot: usize) ResolverBox {
        return .{
            .state = self,
            .snapshot = snapshot,
            .resolver = .{
                .ctx = undefined,
                .current_offset = off,
                .current_section = sec,
                .lookup_const = lookupConstCb,
                .lookup_sym = lookupSymCb,
                .lookup_local = lookupLocalCb,
            },
        };
    }
};

const ResolverBox = struct {
    state: *const State,
    snapshot: usize,
    resolver: expr.Resolver,

    fn ptr(self: *ResolverBox) *const expr.Resolver {
        self.resolver.ctx = self;
        return &self.resolver;
    }
};

fn lookupConstCb(ctx: *const anyopaque, name: []const u8) ?i64 {
    const box: *const ResolverBox = @ptrCast(@alignCast(ctx));
    return box.state.const_defs.get(name);
}

fn lookupSymCb(ctx: *const anyopaque, name: []const u8) ?expr.SymLoc {
    const box: *const ResolverBox = @ptrCast(@alignCast(ctx));
    const idx = box.state.symbol_map.get(name) orelse return null;
    const sym = box.state.symbols.items[idx];
    if (!sym.defined or sym.is_absolute) return null;
    return .{ .section = sym.section.?, .offset = sym.offset };
}

fn lookupLocalCb(ctx: *const anyopaque, num: u32, forward: bool) ?expr.SymLoc {
    const box: *const ResolverBox = @ptrCast(@alignCast(ctx));
    return resolveLocalLabel(box.state.local_labels.items, box.snapshot, num, forward);
}

fn resolveLocalLabel(
    defs: []const LocalDef,
    snapshot: usize,
    num: u32,
    forward: bool,
) ?expr.SymLoc {
    if (forward) {
        for (defs[snapshot..]) |d| {
            if (d.num == num) return .{ .section = d.section, .offset = d.offset };
        }
        return null;
    }
    var i = snapshot;
    while (i > 0) {
        i -= 1;
        if (defs[i].num == num) return .{ .section = defs[i].section, .offset = defs[i].offset };
    }
    return null;
}

fn shortBranchFits(state: *const State, f: PendingFixup) Error!bool {
    if (f.value.sub_symbol != null or f.value.sub_local != null) return false;
    const target_off: u64 = blk: {
        if (f.value.local != null) {
            const loc = (try resolveTerm(state, null, f.value.local, f)) orelse return false;
            if (loc.section != f.section) return false;
            break :blk loc.offset;
        }
        const sym_name = f.value.symbol orelse return false;
        if (std.mem.eql(u8, sym_name, ".")) break :blk f.inst_offset;
        const sym_idx = state.symbol_map.get(sym_name) orelse return false;
        const sym = state.symbols.items[sym_idx];
        if (!sym.defined or sym.is_absolute or sym.binding != .local or
            sym.section.? != f.section)
        {
            return false;
        }
        break :blk sym.offset;
    };
    const pc = f.inst_offset + f.origin;
    const rel = @as(i128, @intCast(target_off)) - @as(i128, @intCast(pc)) + @as(i128, f.value.constant);
    return rel >= std.math.minInt(i8) and rel <= std.math.maxInt(i8);
}

pub fn assemble(gpa: std.mem.Allocator, source: []const u8, options: Options) Error!Object {
    var scratch_arena = std.heap.ArenaAllocator.init(gpa);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    const preprocessed = try pp.preprocess(scratch, source, options.defines);

    var has_mach = false;
    for (options.defines) |d| {
        if (std.mem.eql(u8, d.name, "__MACH__")) has_mach = true;
    }

    var raw_lines: std.ArrayList([]const u8) = .empty;
    var line_it = std.mem.splitScalar(u8, preprocessed, '\n');
    while (line_it.next()) |raw_line| {
        try raw_lines.append(scratch, raw_line);
    }

    var long_branches: std.AutoHashMapUnmanaged(usize, void) = .empty;
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const alloc = arena.allocator();
    var state: State = undefined;
    while (true) {
        state = .{
            .alloc = alloc,
            .options = options,
            .align_pow2 = options.align_is_pow2 orelse (options.arch == .aarch64 or has_mach),
            .long_branches = &long_branches,
        };
        state.current_section = try state.ensureSection(".text", .text, .{
            .alloc = true,
            .exec = true,
            .progbits = true,
        });
        if (options.arch == .x86_64) state.sections.items[state.current_section].alignment = 4;
        state.prev_section = state.current_section;

        try processLines(&state, raw_lines.items);
        try resolveAliases(&state);

        if (options.arch != .x86_64) break;
        var widened = false;
        for (state.fixups.items) |f| {
            if (!f.is_branch or f.size != 1) continue;
            if (try shortBranchFits(&state, f)) continue;
            const gop = try long_branches.getOrPut(scratch, f.inst_seq);
            if (!gop.found_existing) {
                gop.value_ptr.* = {};
                widened = true;
            }
        }
        if (!widened) break;
        _ = arena.reset(.retain_capacity);
    }

    try resolveSizes(&state);
    const relocations = try resolveFixups(&state);

    var out_sections = try alloc.alloc(Section, state.sections.items.len);
    for (state.sections.items, 0..) |*bs, i| {
        out_sections[i] = .{
            .name = bs.name,
            .kind = bs.kind,
            .flags = bs.flags,
            .alignment = bs.alignment,
            .bytes = bs.bytes.items,
            .size = bs.size,
        };
    }

    return .{
        .arena = arena,
        .arch = options.arch,
        .sections = out_sections,
        .symbols = state.symbols.items,
        .relocations = relocations,
    };
}

fn stripAsmComment(line: []const u8, arch: Arch) []const u8 {
    if (arch != .x86_64) return line;
    var in_quote: u8 = 0;
    var i: usize = 0;
    while (i < line.len) : (i += 1) {
        const c = line[i];
        if (in_quote != 0) {
            if (c == '\\' and i + 1 < line.len) {
                i += 1;
                continue;
            }
            if (c == in_quote) in_quote = 0;
            continue;
        }
        if (c == '"' or c == '\'') {
            in_quote = c;
            continue;
        }
        if (c == '#') return line[0..i];
    }
    return line;
}

fn splitStatements(
    alloc: std.mem.Allocator,
    line: []const u8,
    out: *std.ArrayList([]const u8),
) Error!void {
    var in_quote: u8 = 0;
    var start: usize = 0;
    var i: usize = 0;
    while (i < line.len) : (i += 1) {
        const c = line[i];
        if (in_quote != 0) {
            if (c == '\\' and i + 1 < line.len) {
                i += 1;
                continue;
            }
            if (c == in_quote) in_quote = 0;
            continue;
        }
        if (c == '"' or c == '\'') {
            in_quote = c;
            continue;
        }
        if (c == ';') {
            const s = std.mem.trim(u8, line[start..i], " \t");
            if (s.len > 0) try out.append(alloc, s);
            start = i + 1;
        }
    }
    const tail = std.mem.trim(u8, line[start..], " \t");
    if (tail.len > 0) try out.append(alloc, tail);
}

fn isLabelChar(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or (c >= '0' and c <= '9') or
        c == '_' or c == '.' or c == '$';
}

fn isAllDigits(s: []const u8) bool {
    if (s.len == 0) return false;
    for (s) |c| if (c < '0' or c > '9') return false;
    return true;
}

fn leadingDirective(line: []const u8, buf: *[64]u8) ?struct { dir: []const u8, rest: []const u8 } {
    const trimmed = std.mem.trim(u8, line, " \t");
    if (trimmed.len == 0 or trimmed[0] != '.') return null;
    var end: usize = 0;
    while (end < trimmed.len and trimmed[end] != ' ' and trimmed[end] != '\t') end += 1;
    if (end > buf.len) return null;
    return .{
        .dir = std.ascii.lowerString(buf, trimmed[0..end]),
        .rest = std.mem.trim(u8, trimmed[end..], " \t"),
    };
}

fn processLines(state: *State, lines: []const []const u8) Error!void {
    var i: usize = 0;
    while (i < lines.len) {
        const no_comment = stripAsmComment(lines[i], state.options.arch);
        var dir_buf: [64]u8 = undefined;
        if (leadingDirective(no_comment, &dir_buf)) |d| {
            if (std.mem.eql(u8, d.dir, ".altmacro")) {
                state.altmacro = true;
                i += 1;
                continue;
            }
            if (std.mem.eql(u8, d.dir, ".noaltmacro")) {
                state.altmacro = false;
                i += 1;
                continue;
            }
            if (std.mem.eql(u8, d.dir, ".macro")) {
                const start = i + 1;
                var depth: usize = 1;
                i += 1;
                while (i < lines.len and depth > 0) : (i += 1) {
                    const inner = stripAsmComment(lines[i], state.options.arch);
                    var ibuf: [64]u8 = undefined;
                    if (leadingDirective(inner, &ibuf)) |id| {
                        if (std.mem.eql(
                            u8,
                            id.dir,
                            ".macro",
                        )) depth += 1 else if (std.mem.eql(u8, id.dir, ".endm")) depth -= 1;
                    }
                }
                if (depth != 0) return error.InvalidDirective;
                const body = lines[start .. i - 1];
                try defineMacro(state, d.rest, body);
                continue;
            }
            if (std.mem.eql(u8, d.dir, ".rept")) {
                const start = i + 1;
                var depth: usize = 1;
                i += 1;
                while (i < lines.len and depth > 0) : (i += 1) {
                    const inner = stripAsmComment(lines[i], state.options.arch);
                    var ibuf: [64]u8 = undefined;
                    if (leadingDirective(inner, &ibuf)) |id| {
                        if (std.mem.eql(
                            u8,
                            id.dir,
                            ".rept",
                        )) depth += 1 else if (std.mem.eql(u8, id.dir, ".endr")) depth -= 1;
                    }
                }
                if (depth != 0) return error.InvalidDirective;
                const body = lines[start .. i - 1];
                var box = state.makeResolver(
                    state.current_section,
                    state.currentOffset(),
                    state.local_labels.items.len,
                );
                const cv = try expr.evaluate(d.rest, box.ptr());
                if (!cv.isConstant() or cv.constant < 0) return error.InvalidDirective;
                const count: usize = @intCast(cv.constant);
                for (0..count) |_| {
                    try processLines(state, body);
                }
                continue;
            }
            if (std.mem.eql(u8, d.dir, ".if")) {
                const start = i + 1;
                var else_idx: ?usize = null;
                var depth: usize = 1;
                i += 1;
                while (i < lines.len and depth > 0) : (i += 1) {
                    const inner = stripAsmComment(lines[i], state.options.arch);
                    var ibuf: [64]u8 = undefined;
                    if (leadingDirective(inner, &ibuf)) |id| {
                        if (std.mem.eql(u8, id.dir, ".if") or std.mem.eql(u8, id.dir, ".ifdef") or
                            std.mem.eql(u8, id.dir, ".ifndef"))
                        {
                            depth += 1;
                        } else if (std.mem.eql(u8, id.dir, ".else") and depth == 1 and
                            else_idx == null)
                        {
                            else_idx = i;
                        } else if (std.mem.eql(u8, id.dir, ".endif")) {
                            depth -= 1;
                        }
                    }
                }
                if (depth != 0) return error.InvalidDirective;
                const end_idx = i - 1;
                var box = state.makeResolver(
                    state.current_section,
                    state.currentOffset(),
                    state.local_labels.items.len,
                );
                const cond = try expr.evaluate(d.rest, box.ptr());
                if (!cond.isConstant()) return error.InvalidDirective;
                if (cond.constant != 0) {
                    try processLines(state, lines[start..(else_idx orelse end_idx)]);
                } else if (else_idx) |eidx| {
                    try processLines(state, lines[eidx + 1 .. end_idx]);
                }
                continue;
            }
        }
        var stmts: std.ArrayList([]const u8) = .empty;
        try splitStatements(state.alloc, no_comment, &stmts);
        for (stmts.items) |stmt| {
            try processStatement(state, stmt);
        }
        i += 1;
    }
}

fn defineMacro(state: *State, rest: []const u8, body: []const []const u8) Error!void {
    const trimmed = std.mem.trim(u8, rest, " \t");
    if (trimmed.len == 0) return error.InvalidDirective;
    var name_end: usize = 0;
    while (name_end < trimmed.len and trimmed[name_end] != ' ' and trimmed[name_end] != '\t' and
        trimmed[name_end] != ',') name_end += 1;
    const raw_name = trimmed[0..name_end];
    const key = try state.alloc.alloc(u8, raw_name.len);
    _ = std.ascii.lowerString(key, raw_name);
    var params: std.ArrayList([]const u8) = .empty;
    var p_rest = std.mem.trim(u8, trimmed[name_end..], " \t,");
    while (p_rest.len > 0) {
        var pend: usize = 0;
        while (pend < p_rest.len and p_rest[pend] != ' ' and p_rest[pend] != '\t' and
            p_rest[pend] != ',') pend += 1;
        const p = p_rest[0..pend];
        if (p.len > 0) try params.append(state.alloc, try state.alloc.dupe(u8, p));
        p_rest = std.mem.trim(u8, p_rest[pend..], " \t,");
    }
    const body_copy = try state.alloc.alloc([]const u8, body.len);
    for (body, 0..) |line, idx| body_copy[idx] = try state.alloc.dupe(u8, line);
    try state.macros.put(state.alloc, key, .{ .params = params.items, .lines = body_copy });
}

fn tryExpandMacro(state: *State, stmt: []const u8) Error!bool {
    var end: usize = 0;
    while (end < stmt.len and stmt[end] != ' ' and stmt[end] != '\t') end += 1;
    if (end == 0 or end > 64) return false;
    var lbuf: [64]u8 = undefined;
    const key = std.ascii.lowerString(&lbuf, stmt[0..end]);
    const macro = state.macros.get(key) orelse return false;

    var args: std.ArrayList([]const u8) = .empty;
    const rest = std.mem.trim(u8, stmt[end..], " \t");
    if (rest.len > 0) {
        var it = std.mem.splitScalar(u8, rest, ',');
        while (it.next()) |raw_arg| {
            var a = std.mem.trim(u8, raw_arg, " \t");
            if (state.altmacro and a.len > 1 and a[0] == '%') {
                var box = state.makeResolver(
                    state.current_section,
                    state.currentOffset(),
                    state.local_labels.items.len,
                );
                const val = try expr.evaluate(a[1..], box.ptr());
                if (!val.isConstant()) return error.InvalidExpression;
                a = try std.fmt.allocPrint(state.alloc, "{d}", .{val.constant});
            }
            try args.append(state.alloc, a);
        }
    }

    const inv_id = state.macro_counter;
    state.macro_counter += 1;
    const inv_str = try std.fmt.allocPrint(state.alloc, "{d}", .{inv_id});

    var expanded: std.ArrayList([]const u8) = .empty;
    for (macro.lines) |line| {
        var out: std.ArrayList(u8) = .empty;
        var pos: usize = 0;
        while (pos < line.len) {
            if (line[pos] == '\\') {
                if (pos + 1 < line.len and line[pos + 1] == '@') {
                    try out.appendSlice(state.alloc, inv_str);
                    pos += 2;
                    continue;
                }
                var matched = false;
                for (macro.params, 0..) |pname, pidx| {
                    if (pos + 1 + pname.len <= line.len and std.mem.eql(
                        u8,
                        line[pos + 1 ..][0..pname.len],
                        pname,
                    )) {
                        const after = pos + 1 + pname.len;
                        if (after == line.len or !isLabelChar(line[after])) {
                            if (pidx < args.items.len) {
                                try out.appendSlice(state.alloc, args.items[pidx]);
                            }
                            pos = after;
                            if (pos + 2 <= line.len and line[pos] == '\\' and
                                line[pos + 1] == '(' and pos + 2 < line.len and
                                line[pos + 2] == ')')
                            {
                                pos += 3;
                            }
                            matched = true;
                            break;
                        }
                    }
                }
                if (matched) continue;
            }
            try out.append(state.alloc, line[pos]);
            pos += 1;
        }
        try expanded.append(state.alloc, out.items);
    }
    try processLines(state, expanded.items);
    return true;
}

fn processStatement(state: *State, stmt_in: []const u8) Error!void {
    var s = std.mem.trim(u8, stmt_in, " \t");
    while (s.len > 0) {
        var i: usize = 0;
        while (i < s.len and isLabelChar(s[i])) i += 1;
        if (i > 0 and i < s.len and s[i] == ':') {
            const label = s[0..i];
            if (isAllDigits(label)) {
                const num = std.fmt.parseInt(u32, label, 10) catch return error.InvalidDirective;
                try state.local_labels.append(state.alloc, .{
                    .num = num,
                    .section = state.current_section,
                    .offset = state.currentOffset(),
                });
            } else {
                const idx = try state.ensureSymbol(label);
                state.symbols.items[idx].section = state.current_section;
                state.symbols.items[idx].offset = state.currentOffset();
                state.symbols.items[idx].defined = true;
            }
            s = std.mem.trimStart(u8, s[i + 1 ..], " \t");
            continue;
        }
        break;
    }

    if (s.len == 0) return;

    if (s[0] == '.') {
        return processDirective(state, s);
    }

    var eq_end: usize = 0;
    while (eq_end < s.len and isLabelChar(s[eq_end])) eq_end += 1;
    if (eq_end > 0) {
        const after = std.mem.trimStart(u8, s[eq_end..], " \t");
        if (after.len > 0 and after[0] == '=') {
            const name = s[0..eq_end];
            const rhs = std.mem.trim(u8, after[1..], " \t");
            return defineSet(state, name, rhs);
        }
    }

    if (try tryExpandMacro(state, s)) return;

    try processInstruction(state, s);
}

fn processDirective(state: *State, line: []const u8) Error!void {
    var end: usize = 0;
    while (end < line.len and line[end] != ' ' and line[end] != '\t') end += 1;
    var dir_buf: [64]u8 = undefined;
    if (end > dir_buf.len) return error.InvalidDirective;
    const dir = std.ascii.lowerString(&dir_buf, line[0..end]);
    const rest = std.mem.trim(u8, line[end..], " \t");

    if (std.mem.startsWith(u8, dir, ".cfi_")) return;
    if (std.mem.eql(u8, dir, ".code64") or
        std.mem.eql(u8, dir, ".att_syntax") or
        std.mem.eql(u8, dir, ".intel_syntax") or
        std.mem.eql(u8, dir, ".file") or
        std.mem.eql(u8, dir, ".loc") or
        std.mem.eql(u8, dir, ".ident") or
        std.mem.eql(u8, dir, ".arch") or
        std.mem.eql(u8, dir, ".arch_extension") or
        std.mem.eql(u8, dir, ".cpu") or
        std.mem.eql(u8, dir, ".fpu") or
        std.mem.eql(u8, dir, ".syntax") or
        std.mem.eql(u8, dir, ".extern") or
        std.mem.eql(u8, dir, ".subsections_via_symbols") or
        std.mem.eql(u8, dir, ".scl") or
        std.mem.eql(u8, dir, ".hidden") or
        std.mem.eql(u8, dir, ".protected") or
        std.mem.eql(u8, dir, ".internal"))
    {
        return;
    }
    if (std.mem.eql(u8, dir, ".def")) {
        if (rest.len > 0) state.def_symbol = try state.ensureSymbol(rest);
        return;
    }
    if (std.mem.eql(u8, dir, ".endef")) {
        state.def_symbol = null;
        return;
    }

    if (std.mem.eql(u8, dir, ".text")) {
        return state.switchSection(
            ".text",
            .text,
            .{ .alloc = true, .exec = true, .progbits = true },
        );
    }
    if (std.mem.eql(u8, dir, ".rodata")) {
        return state.switchSection(".rodata", .rodata, .{ .alloc = true, .progbits = true });
    }
    if (std.mem.eql(u8, dir, ".data")) {
        return state.switchSection(
            ".data",
            .data,
            .{ .alloc = true, .write = true, .progbits = true },
        );
    }
    if (std.mem.eql(u8, dir, ".bss")) {
        return state.switchSection(
            ".bss",
            .bss,
            .{ .alloc = true, .write = true, .progbits = false },
        );
    }
    if (std.mem.eql(u8, dir, ".section") or std.mem.eql(u8, dir, ".pushsection")) {
        if (std.mem.eql(u8, dir, ".pushsection")) {
            try state.section_stack.append(state.alloc, state.current_section);
        }
        return parseSectionDirective(state, rest);
    }
    if (std.mem.eql(u8, dir, ".popsection")) {
        if (state.section_stack.items.len == 0) return error.InvalidSection;
        state.prev_section = state.current_section;
        state.current_section = state.section_stack.pop().?;
        return;
    }
    if (std.mem.eql(u8, dir, ".previous")) {
        const tmp = state.current_section;
        state.current_section = state.prev_section;
        state.prev_section = tmp;
        return;
    }

    if (std.mem.eql(u8, dir, ".globl") or std.mem.eql(u8, dir, ".global")) {
        return setBinding(state, rest, .global);
    }
    if (std.mem.eql(u8, dir, ".local")) {
        return setBinding(state, rest, .local);
    }
    if (std.mem.eql(u8, dir, ".weak")) {
        return setBinding(state, rest, .weak);
    }

    if (std.mem.eql(u8, dir, ".type")) {
        return parseTypeDirective(state, rest);
    }
    if (std.mem.eql(u8, dir, ".size")) {
        return parseSizeDirective(state, rest);
    }
    if (std.mem.eql(u8, dir, ".set") or std.mem.eql(u8, dir, ".equ") or
        std.mem.eql(u8, dir, ".equiv"))
    {
        const comma = std.mem.indexOfScalar(u8, rest, ',') orelse return error.InvalidDirective;
        const name = std.mem.trim(u8, rest[0..comma], " \t");
        const val_str = std.mem.trim(u8, rest[comma + 1 ..], " \t");
        return defineSet(state, name, val_str);
    }

    if (std.mem.eql(u8, dir, ".align")) {
        return parseAlignDirective(state, rest, state.align_pow2);
    }
    if (std.mem.eql(u8, dir, ".p2align")) {
        return parseAlignDirective(state, rest, true);
    }
    if (std.mem.eql(u8, dir, ".balign")) {
        return parseAlignDirective(state, rest, false);
    }

    if (std.mem.eql(u8, dir, ".byte")) return emitDataList(state, rest, 1);
    if (std.mem.eql(u8, dir, ".short") or std.mem.eql(u8, dir, ".2byte") or
        std.mem.eql(u8, dir, ".hword") or std.mem.eql(u8, dir, ".value"))
    {
        return emitDataList(state, rest, 2);
    }
    if (std.mem.eql(u8, dir, ".word") or std.mem.eql(u8, dir, ".long") or
        std.mem.eql(u8, dir, ".4byte") or std.mem.eql(u8, dir, ".int"))
    {
        return emitDataList(state, rest, 4);
    }
    if (std.mem.eql(u8, dir, ".quad") or std.mem.eql(u8, dir, ".8byte") or
        std.mem.eql(u8, dir, ".xword"))
    {
        return emitDataList(state, rest, 8);
    }
    if (std.mem.eql(u8, dir, ".ascii")) return emitStrings(state, rest, false);
    if (std.mem.eql(u8, dir, ".asciz") or std.mem.eql(u8, dir, ".string")) {
        return emitStrings(state, rest, true);
    }
    if (std.mem.eql(u8, dir, ".zero") or std.mem.eql(u8, dir, ".space") or
        std.mem.eql(u8, dir, ".skip"))
    {
        return emitSpace(state, rest);
    }

    return error.InvalidDirective;
}

fn parseSectionDirective(state: *State, rest: []const u8) Error!void {
    if (rest.len == 0) return error.InvalidSection;
    var parts: [4][]const u8 = .{ "", "", "", "" };
    var count: usize = 0;
    var in_quote = false;
    var start: usize = 0;
    for (rest, 0..) |c, i| {
        if (c == '"') in_quote = !in_quote else if (c == ',' and !in_quote) {
            if (count < parts.len) {
                parts[count] = std.mem.trim(u8, rest[start..i], " \t");
                count += 1;
            }
            start = i + 1;
        }
    }
    if (count < parts.len) {
        parts[count] = std.mem.trim(u8, rest[start..], " \t");
        count += 1;
    }

    var name = parts[0];
    if (name.len >= 2 and name[0] == '"' and name[name.len - 1] == '"') {
        name = name[1 .. name.len - 1];
    }
    if (name.len == 0) return error.InvalidSection;

    var flags: SectionFlags = .{ .progbits = true };
    if (count >= 2 and parts[1].len >= 2 and parts[1][0] == '"' and
        parts[1][parts[1].len - 1] == '"')
    {
        const fstr = parts[1][1 .. parts[1].len - 1];
        for (fstr) |fc| switch (fc) {
            'a' => flags.alloc = true,
            'w' => flags.write = true,
            'x' => flags.exec = true,
            'M' => flags.merge = true,
            'S' => flags.strings = true,
            else => {},
        };
    } else if (std.mem.eql(u8, name, ".text") or std.mem.startsWith(u8, name, ".text.")) {
        flags = .{ .alloc = true, .exec = true, .progbits = true };
    } else if (std.mem.eql(u8, name, ".rodata") or std.mem.startsWith(u8, name, ".rodata.")) {
        flags = .{ .alloc = true, .progbits = true };
    } else if (std.mem.eql(u8, name, ".data") or std.mem.startsWith(u8, name, ".data.")) {
        flags = .{ .alloc = true, .write = true, .progbits = true };
    } else if (std.mem.eql(u8, name, ".bss") or std.mem.startsWith(u8, name, ".bss.")) {
        flags = .{ .alloc = true, .write = true, .progbits = false };
    }

    if (count >= 3) {
        var tbuf: [32]u8 = undefined;
        const t = parts[2];
        if (t.len <= tbuf.len) {
            const lower = std.ascii.lowerString(&tbuf, t);
            if (std.mem.eql(u8, lower, "@nobits") or std.mem.eql(u8, lower, "%nobits")) {
                flags.progbits = false;
            } else if (std.mem.eql(u8, lower, "@progbits") or std.mem.eql(u8, lower, "%progbits")) {
                flags.progbits = true;
            }
        }
    }

    const kind: SectionKind =
        if (std.mem.eql(u8, name, ".text") or std.mem.startsWith(u8, name, ".text."))
            .text
        else if (std.mem.eql(u8, name, ".rodata") or std.mem.startsWith(u8, name, ".rodata."))
            .rodata
        else if (std.mem.eql(u8, name, ".data") or std.mem.startsWith(u8, name, ".data."))
            .data
        else if (std.mem.eql(u8, name, ".bss") or std.mem.startsWith(u8, name, ".bss."))
            .bss
        else if (std.mem.startsWith(u8, name, ".note"))
            .note
        else
            .custom;

    try state.switchSection(name, kind, flags);
}

fn setBinding(state: *State, rest: []const u8, binding: Binding) Error!void {
    var it = std.mem.splitScalar(u8, rest, ',');
    while (it.next()) |raw| {
        const name = std.mem.trim(u8, raw, " \t");
        if (name.len == 0) continue;
        const idx = try state.ensureSymbol(name);
        state.symbols.items[idx].binding = binding;
    }
}

fn parseTypeDirective(state: *State, rest: []const u8) Error!void {
    const comma = std.mem.indexOfScalar(u8, rest, ',') orelse {
        if (state.def_symbol) |sym_idx| {
            const val = std.fmt.parseInt(u32, rest, 0) catch return;
            if (val == 32) state.symbols.items[sym_idx].sym_type = .func;
        }
        return;
    };
    const name = std.mem.trim(u8, rest[0..comma], " \t");
    var ty = std.mem.trim(u8, rest[comma + 1 ..], " \t");
    if (ty.len > 0 and (ty[0] == '@' or ty[0] == '%')) ty = ty[1..];
    var buf: [32]u8 = undefined;
    if (ty.len > buf.len) return error.InvalidDirective;
    const lower = std.ascii.lowerString(&buf, ty);
    const idx = try state.ensureSymbol(name);
    if (std.mem.eql(u8, lower, "function")) {
        state.symbols.items[idx].sym_type = .func;
    } else if (std.mem.eql(u8, lower, "object")) {
        state.symbols.items[idx].sym_type = .object;
    } else if (std.mem.eql(u8, lower, "notype")) {
        state.symbols.items[idx].sym_type = .none;
    }
}

fn parseSizeDirective(state: *State, rest: []const u8) Error!void {
    const comma = std.mem.indexOfScalar(u8, rest, ',') orelse return error.InvalidDirective;
    const name = std.mem.trim(u8, rest[0..comma], " \t");
    const expr_text = std.mem.trim(u8, rest[comma + 1 ..], " \t");
    const idx = try state.ensureSymbol(name);
    try state.pending_sizes.append(state.alloc, .{
        .symbol_index = idx,
        .section = state.current_section,
        .offset = state.currentOffset(),
        .expr_text = try state.alloc.dupe(u8, expr_text),
        .local_snapshot = state.local_labels.items.len,
    });
}

fn defineSet(state: *State, name: []const u8, expr_text: []const u8) Error!void {
    var box = state.makeResolver(
        state.current_section,
        state.currentOffset(),
        state.local_labels.items.len,
    );
    const val = try expr.evaluate(expr_text, box.ptr());
    if (val.isConstant()) {
        const dup = try state.alloc.dupe(u8, name);
        try state.const_defs.put(state.alloc, dup, val.constant);
        const idx = try state.ensureSymbol(name);
        state.symbols.items[idx].defined = true;
        state.symbols.items[idx].is_absolute = true;
        state.symbols.items[idx].offset = @bitCast(val.constant);
        return;
    }
    if (val.symbol) |sym_name| {
        if (val.sub_symbol == null and val.local == null and val.sub_local == null) {
            const idx = try state.ensureSymbol(name);
            if (std.mem.eql(u8, sym_name, ".")) {
                state.symbols.items[idx].section = state.current_section;
                state.symbols.items[idx].offset = @intCast(
                    @as(i64, @intCast(state.currentOffset())) + val.constant,
                );
                state.symbols.items[idx].defined = true;
                return;
            }
            const target_dup = try state.alloc.dupe(u8, sym_name);
            state.symbols.items[idx].alias_of = target_dup;
            try state.pending_aliases.append(state.alloc, .{
                .symbol_index = idx,
                .target_name = target_dup,
                .addend = val.constant,
            });
            return;
        }
    }
    return error.InvalidExpression;
}

fn parseAlignDirective(state: *State, rest: []const u8, pow2: bool) Error!void {
    if (rest.len == 0) return error.InvalidAlignment;
    var parts: [3][]const u8 = .{ "", "", "" };
    var count: usize = 0;
    var it = std.mem.splitScalar(u8, rest, ',');
    while (it.next()) |p| {
        if (count >= 3) break;
        parts[count] = std.mem.trim(u8, p, " \t");
        count += 1;
    }
    var box = state.makeResolver(
        state.current_section,
        state.currentOffset(),
        state.local_labels.items.len,
    );
    const arg = try expr.evaluate(parts[0], box.ptr());
    if (!arg.isConstant() or arg.constant < 0) return error.InvalidAlignment;

    const align_bytes: u64 = if (pow2) blk: {
        if (arg.constant > 16) return error.InvalidAlignment;
        break :blk @as(u64, 1) << @intCast(arg.constant);
    } else blk: {
        if (arg.constant == 0) break :blk 1;
        const a: u64 = @intCast(arg.constant);
        if (a & (a - 1) != 0) return error.InvalidAlignment;
        break :blk a;
    };

    var fill_opt: ?u8 = null;
    if (count >= 2 and parts[1].len > 0) {
        const fv = try expr.evaluate(parts[1], box.ptr());
        if (!fv.isConstant()) return error.InvalidAlignment;
        fill_opt = @truncate(@as(u64, @bitCast(fv.constant)));
    }

    const sec = state.currentSec();
    if (align_bytes > sec.alignment) sec.alignment = @intCast(align_bytes);
    const rem = sec.size & (align_bytes - 1);
    if (rem == 0) return;
    const pad = align_bytes - rem;

    if (!sec.flags.progbits) {
        sec.size += pad;
        return;
    }
    if (fill_opt) |f| {
        return state.emitZero(pad, f);
    }
    if (sec.flags.exec) {
        switch (state.options.arch) {
            .x86_64 => {
                const nops = [_][]const u8{
                    &.{0x90},
                    &.{ 0x66, 0x90 },
                    &.{ 0x0f, 0x1f, 0x00 },
                    &.{ 0x0f, 0x1f, 0x40, 0x00 },
                    &.{ 0x0f, 0x1f, 0x44, 0x00, 0x00 },
                    &.{ 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00 },
                    &.{ 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00 },
                    &.{ 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00 },
                    &.{ 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00 },
                };
                var left = pad;
                while (left > 0) {
                    const chunk: usize = @intCast(@min(left, nops.len));
                    try state.emitBytes(nops[chunk - 1]);
                    left -= chunk;
                }
                return;
            },
            .aarch64 => {
                var left = pad;
                const nop_bytes = [_]u8{ 0x1f, 0x20, 0x03, 0xd5 };
                while (left >= 4) : (left -= 4) {
                    try state.emitBytes(&nop_bytes);
                }
                if (left > 0) try state.emitZero(left, 0);
                return;
            },
        }
    }
    try state.emitZero(pad, 0);
}

fn emitDataList(state: *State, rest: []const u8, width: u8) Error!void {
    var it = std.mem.splitScalar(u8, rest, ',');
    while (it.next()) |raw| {
        const item = std.mem.trim(u8, raw, " \t");
        if (item.len == 0) continue;
        const off = state.currentOffset();
        const snap = state.local_labels.items.len;
        var box = state.makeResolver(state.current_section, off, snap);
        const val = try expr.evaluate(item, box.ptr());
        if (val.isConstant()) {
            var buf: [8]u8 = undefined;
            const raw_u64: u64 = @bitCast(val.constant);
            for (0..width) |k| buf[k] = @truncate(raw_u64 >> @intCast(8 * k));
            try state.emitBytes(buf[0..width]);
        } else {
            const zeros: [8]u8 = @splat(0);
            try state.emitBytes(zeros[0..width]);
            const kind: RelocKind = switch (state.options.arch) {
                .x86_64 => switch (width) {
                    4 => .x86_abs32,
                    8 => .x86_abs64,
                    else => return error.InvalidExpression,
                },
                .aarch64 => switch (width) {
                    4 => .aarch64_abs32,
                    8 => .aarch64_abs64,
                    else => return error.InvalidExpression,
                },
            };
            try state.fixups.append(state.alloc, .{
                .section = state.current_section,
                .offset = off,
                .inst_offset = off,
                .origin = 0,
                .size = width,
                .kind = kind,
                .value = try dupeExpr(state.alloc, val),
                .local_snapshot = snap,
                .is_branch = false,
                .is_data = true,
            });
        }
    }
}

fn emitStrings(state: *State, rest: []const u8, nul_terminate: bool) Error!void {
    var i: usize = 0;
    while (i < rest.len) {
        while (i < rest.len and (rest[i] == ' ' or rest[i] == '\t' or rest[i] == ',')) i += 1;
        if (i >= rest.len) break;
        if (rest[i] != '"') return error.InvalidString;
        i += 1;
        var buf: std.ArrayList(u8) = .empty;
        while (i < rest.len and rest[i] != '"') {
            if (rest[i] == '\\') {
                i += 1;
                if (i >= rest.len) return error.InvalidString;
                const esc = rest[i];
                i += 1;
                switch (esc) {
                    'n' => try buf.append(state.alloc, '\n'),
                    'r' => try buf.append(state.alloc, '\r'),
                    't' => try buf.append(state.alloc, '\t'),
                    'b' => try buf.append(state.alloc, 0x08),
                    'f' => try buf.append(state.alloc, 0x0c),
                    'v' => try buf.append(state.alloc, 0x0b),
                    '\\' => try buf.append(state.alloc, '\\'),
                    '"' => try buf.append(state.alloc, '"'),
                    '\'' => try buf.append(state.alloc, '\''),
                    'x' => {
                        var val: u8 = 0;
                        var digits: usize = 0;
                        while (i < rest.len and digits < 2) {
                            const d = std.fmt.charToDigit(rest[i], 16) catch break;
                            val = (val << 4) | d;
                            i += 1;
                            digits += 1;
                        }
                        try buf.append(state.alloc, val);
                    },
                    '0'...'7' => {
                        var val: u8 = esc - '0';
                        var digits: usize = 1;
                        while (i < rest.len and digits < 3 and rest[i] >= '0' and rest[i] <= '7') {
                            val = (val << 3) | (rest[i] - '0');
                            i += 1;
                            digits += 1;
                        }
                        try buf.append(state.alloc, val);
                    },
                    else => try buf.append(state.alloc, esc),
                }
            } else {
                try buf.append(state.alloc, rest[i]);
                i += 1;
            }
        }
        if (i >= rest.len or rest[i] != '"') return error.InvalidString;
        i += 1;
        if (nul_terminate) try buf.append(state.alloc, 0);
        try state.emitBytes(buf.items);
    }
}

fn emitSpace(state: *State, rest: []const u8) Error!void {
    var box = state.makeResolver(
        state.current_section,
        state.currentOffset(),
        state.local_labels.items.len,
    );
    const comma = std.mem.indexOfScalar(u8, rest, ',');
    const count_str = std.mem.trim(u8, if (comma) |c| rest[0..c] else rest, " \t");
    const count_val = try expr.evaluate(count_str, box.ptr());
    if (!count_val.isConstant() or count_val.constant < 0) return error.InvalidExpression;
    var fill: u8 = 0;
    if (comma) |c| {
        const fill_str = std.mem.trim(u8, rest[c + 1 ..], " \t");
        if (fill_str.len > 0) {
            const fill_val = try expr.evaluate(fill_str, box.ptr());
            if (!fill_val.isConstant()) return error.InvalidExpression;
            fill = @truncate(@as(u64, @bitCast(fill_val.constant)));
        }
    }
    try state.emitZero(@intCast(count_val.constant), fill);
}

fn processInstruction(state: *State, line: []const u8) Error!void {
    const inst_off = state.currentOffset();
    const snap = state.local_labels.items.len;
    var box = state.makeResolver(state.current_section, inst_off, snap);

    const inst_seq = state.inst_seq;
    state.inst_seq += 1;
    switch (state.options.arch) {
        .x86_64 => {
            const want_short = if (state.long_branches) |lb| !lb.contains(inst_seq) else false;
            const enc = try x86_asm.encodeLineWith(line, box.ptr(), want_short);
            if (enc.len == 0) return;
            try state.emitBytes(enc.slice());
            if (enc.fixup) |f| {
                try state.fixups.append(state.alloc, .{
                    .section = state.current_section,
                    .offset = inst_off + f.byte_offset,
                    .inst_offset = inst_off,
                    .inst_seq = inst_seq,
                    .origin = f.origin,
                    .size = f.size,
                    .kind = f.kind,
                    .value = try dupeExpr(state.alloc, f.value),
                    .local_snapshot = snap,
                    .is_branch = f.is_branch,
                    .is_data = false,
                });
            }
        },
        .aarch64 => {
            const enc = try aarch64_asm.encodeLine(line, box.ptr());
            if (enc.len == 0) return;
            try state.emitBytes(enc.slice());
            if (enc.fixup) |f| {
                try state.fixups.append(state.alloc, .{
                    .section = state.current_section,
                    .offset = inst_off,
                    .inst_offset = inst_off,
                    .origin = 0,
                    .size = 4,
                    .kind = f.kind,
                    .value = try dupeExpr(state.alloc, f.value),
                    .local_snapshot = snap,
                    .is_branch = f.is_branch,
                    .is_data = false,
                });
            }
        },
    }
}

fn dupeExpr(alloc: std.mem.Allocator, v: expr.Value) Error!expr.Value {
    var out = v;
    if (v.symbol) |s| out.symbol = try alloc.dupe(u8, s);
    if (v.sub_symbol) |s| out.sub_symbol = try alloc.dupe(u8, s);
    return out;
}

fn resolveAliases(state: *State) Error!void {
    var changed = true;
    var iter: usize = 0;
    while (changed and iter < 32) : (iter += 1) {
        changed = false;
        for (state.pending_aliases.items) |alias| {
            const sym = &state.symbols.items[alias.symbol_index];
            if (sym.defined) continue;
            if (state.symbol_map.get(alias.target_name)) |t_idx| {
                const target = state.symbols.items[t_idx];
                if (target.defined) {
                    sym.section = target.section;
                    sym.offset = @intCast(@as(i64, @intCast(target.offset)) + alias.addend);
                    sym.is_absolute = target.is_absolute;
                    sym.defined = true;
                    changed = true;
                }
            }
        }
    }
}

fn resolveSizes(state: *State) Error!void {
    for (state.pending_sizes.items) |ps| {
        var box = state.makeResolver(ps.section, ps.offset, ps.local_snapshot);
        const val = try expr.evaluate(ps.expr_text, box.ptr());
        if (!val.isConstant() or val.constant < 0) return error.InvalidExpression;
        state.symbols.items[ps.symbol_index].size = @intCast(val.constant);
    }
}

fn resolveTerm(
    state: *const State,
    sym_opt: ?[]const u8,
    local_opt: ?expr.LocalRef,
    fixup: PendingFixup,
) Error!?expr.SymLoc {
    if (sym_opt) |name| {
        if (std.mem.eql(u8, name, ".")) {
            return .{ .section = fixup.section, .offset = fixup.inst_offset };
        }
        if (state.symbol_map.get(name)) |idx| {
            const s = state.symbols.items[idx];
            if (s.defined and !s.is_absolute) {
                return .{ .section = s.section.?, .offset = s.offset };
            }
        }
        return null;
    }
    if (local_opt) |loc| {
        return resolveLocalLabel(
            state.local_labels.items,
            fixup.local_snapshot,
            loc.num,
            loc.forward,
        ) orelse error.UndefinedSymbol;
    }
    return null;
}

fn resolveFixups(state: *State) Error![]Relocation {
    var relocs: std.ArrayList(Relocation) = .empty;

    for (state.fixups.items) |f| {
        const sec = &state.sections.items[f.section];
        const a_loc = try resolveTerm(state, f.value.symbol, f.value.local, f);
        const b_loc = try resolveTerm(state, f.value.sub_symbol, f.value.sub_local, f);

        if (f.value.sub_symbol != null or f.value.sub_local != null) {
            if (a_loc == null or b_loc == null or a_loc.?.section != b_loc.?.section) {
                return error.InvalidExpression;
            }
            const diff: i64 = @as(i64, @intCast(a_loc.?.offset)) -
                @as(i64, @intCast(b_loc.?.offset)) +% f.value.constant;
            patchRawInt(sec.bytes.items, f.offset, f.size, diff);
            continue;
        }

        if (f.value.local != null) {
            const loc = a_loc orelse return error.UndefinedSymbol;
            if (loc.section != f.section) return error.RelocationOutOfRange;
            try patchInternal(sec.bytes.items, f, loc.offset);
            continue;
        }

        const sym_name = f.value.symbol orelse return error.InvalidExpression;
        if (std.mem.eql(u8, sym_name, ".")) {
            try patchInternal(sec.bytes.items, f, f.inst_offset);
            continue;
        }

        const sym_idx = try state.ensureSymbol(sym_name);
        const sym = state.symbols.items[sym_idx];

        const can_resolve_internal =
            sym.defined and !sym.is_absolute and sym.section.? == f.section and switch (f.kind) {
                .x86_pc32, .x86_plt32 => f.is_branch and sym.binding == .local,
                .x86_rip_disp32 => sym.binding == .local,
                .aarch64_branch26, .aarch64_call26, .aarch64_condbr19 => f.is_branch,
                .aarch64_adr_prel_lo21 => true,
                else => false,
            };

        if (can_resolve_internal) {
            try patchInternal(sec.bytes.items, f, sym.offset);
            continue;
        }

        const addend: i64 = switch (f.kind) {
            .x86_pc32, .x86_plt32, .x86_rip_disp32, .x86_gotpcrel => blk: {
                const delta: i64 = @intCast((f.inst_offset + f.origin) - f.offset);
                break :blk f.value.constant - delta;
            },
            else => f.value.constant,
        };

        try relocs.append(state.alloc, .{
            .section = f.section,
            .offset = f.offset,
            .symbol = sym.name,
            .kind = f.kind,
            .addend = addend,
        });
    }

    return relocs.items;
}

fn patchRawInt(bytes: []u8, offset: u64, size: u8, value: i64) void {
    const off: usize = @intCast(offset);
    const raw: u64 = @bitCast(value);
    for (0..size) |k| {
        bytes[off + k] = @truncate(raw >> @intCast(8 * k));
    }
}

fn patchInternal(bytes: []u8, f: PendingFixup, target_offset: u64) Error!void {
    switch (f.kind) {
        .x86_pc32, .x86_plt32, .x86_rip_disp32 => {
            const pc = f.inst_offset + f.origin;
            const rel: i64 =
                @as(i64, @intCast(target_offset)) - @as(i64, @intCast(pc)) +% f.value.constant;
            if (f.size == 1) {
                const rel8 = std.math.cast(i8, rel) orelse return error.RelocationOutOfRange;
                patchRawInt(bytes, f.offset, 1, rel8);
            } else {
                const rel32 = std.math.cast(i32, rel) orelse return error.RelocationOutOfRange;
                patchRawInt(bytes, f.offset, 4, rel32);
            }
        },
        .aarch64_branch26, .aarch64_call26 => {
            const rel: i64 = @as(i64, @intCast(target_offset)) -
                @as(i64, @intCast(f.inst_offset)) +% f.value.constant;
            if ((rel & 3) != 0) return error.RelocationMisaligned;
            const imm26 = rel >> 2;
            if (imm26 < -(1 << 25) or imm26 >= (1 << 25)) return error.RelocationOutOfRange;
            const off: usize = @intCast(f.offset);
            var w = std.mem.readInt(u32, bytes[off..][0..4], .little);
            w = (w & ~@as(u32, 0x03ff_ffff)) | @as(
                u32,
                @truncate(@as(u64, @bitCast(imm26)) & 0x03ff_ffff),
            );
            std.mem.writeInt(u32, bytes[off..][0..4], w, .little);
        },
        .aarch64_condbr19 => {
            const rel: i64 = @as(i64, @intCast(target_offset)) -
                @as(i64, @intCast(f.inst_offset)) +% f.value.constant;
            if ((rel & 3) != 0) return error.RelocationMisaligned;
            const imm19 = rel >> 2;
            if (imm19 < -(1 << 18) or imm19 >= (1 << 18)) return error.RelocationOutOfRange;
            const off: usize = @intCast(f.offset);
            var w = std.mem.readInt(u32, bytes[off..][0..4], .little);
            w = (w & ~(@as(u32, 0x7ffff) << 5)) | (@as(
                u32,
                @truncate(@as(u64, @bitCast(imm19)) & 0x7ffff),
            ) << 5);
            std.mem.writeInt(u32, bytes[off..][0..4], w, .little);
        },
        .aarch64_adr_prel_lo21 => {
            const rel: i64 = @as(i64, @intCast(target_offset)) -
                @as(i64, @intCast(f.inst_offset)) +% f.value.constant;
            if (rel < -(1 << 20) or rel >= (1 << 20)) return error.RelocationOutOfRange;
            const imm: u32 = @truncate(@as(u64, @bitCast(rel)) & 0x1f_ffff);
            const off: usize = @intCast(f.offset);
            var w = std.mem.readInt(u32, bytes[off..][0..4], .little);
            w = (w & ~((@as(u32, 3) << 29) | (@as(u32, 0x7ffff) << 5))) | ((imm & 3) << 29) |
                ((imm >> 2) << 5);
            std.mem.writeInt(u32, bytes[off..][0..4], w, .little);
        },
        else => return error.InvalidExpression,
    }
}
