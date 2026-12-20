const std = @import("std");

pub const MacroDef = struct {
    name: []const u8,
    value: []const u8 = "1",
};

pub const Error = error{
    OutOfMemory,
    PreprocessorError,
    InvalidDirective,
    UnterminatedConditional,
    UnmatchedConditional,
    InvalidMacro,
    InvalidExpression,
};

const Macro = struct {
    params: ?[]const []const u8 = null,
    body: []const u8,
};

const CondFrame = struct {
    parent_active: bool,
    branch_taken: bool,
    current_active: bool,
    seen_else: bool = false,
};

pub fn preprocess(gpa: std.mem.Allocator, source: []const u8, defines: []const MacroDef) Error![]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const alloc = arena.allocator();

    const cleaned = try stripCommentsAndJoin(alloc, source);

    var macros: std.StringHashMapUnmanaged(Macro) = .empty;
    for (defines) |d| {
        try macros.put(alloc, d.name, .{ .params = null, .body = d.value });
    }

    var stack: std.ArrayList(CondFrame) = .empty;
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(gpa);

    var line_it = std.mem.splitScalar(u8, cleaned, '\n');
    while (line_it.next()) |raw_line| {
        const active = if (stack.items.len == 0) true else stack.items[stack.items.len - 1].current_active;
        const trimmed = std.mem.trimStart(u8, raw_line, " \t");
        if (trimmed.len > 0 and trimmed[0] == '#') {
            const after_hash = std.mem.trimStart(u8, trimmed[1..], " \t");
            const dir_end = identEnd(after_hash, 0);
            const dir = after_hash[0..dir_end];
            const rest = std.mem.trim(u8, after_hash[dir_end..], " \t");

            if (std.mem.eql(u8, dir, "ifdef")) {
                const name_end = identEnd(rest, 0);
                if (name_end == 0) return error.InvalidDirective;
                const name = rest[0..name_end];
                const cond = active and macros.contains(name);
                try stack.append(alloc, .{
                    .parent_active = active,
                    .branch_taken = cond,
                    .current_active = cond,
                });
                try out.append(gpa, '\n');
                continue;
            } else if (std.mem.eql(u8, dir, "ifndef")) {
                const name_end = identEnd(rest, 0);
                if (name_end == 0) return error.InvalidDirective;
                const name = rest[0..name_end];
                const cond = active and !macros.contains(name);
                try stack.append(alloc, .{
                    .parent_active = active,
                    .branch_taken = cond,
                    .current_active = cond,
                });
                try out.append(gpa, '\n');
                continue;
            } else if (std.mem.eql(u8, dir, "if")) {
                const cond = if (active) (try evalIfExpr(alloc, rest, &macros)) != 0 else false;
                try stack.append(alloc, .{
                    .parent_active = active,
                    .branch_taken = cond,
                    .current_active = cond,
                });
                try out.append(gpa, '\n');
                continue;
            } else if (std.mem.eql(u8, dir, "elif")) {
                if (stack.items.len == 0) return error.UnmatchedConditional;
                const top = &stack.items[stack.items.len - 1];
                if (top.seen_else) return error.UnmatchedConditional;
                if (top.parent_active and !top.branch_taken) {
                    const cond = (try evalIfExpr(alloc, rest, &macros)) != 0;
                    top.current_active = cond;
                    if (cond) top.branch_taken = true;
                } else {
                    top.current_active = false;
                }
                try out.append(gpa, '\n');
                continue;
            } else if (std.mem.eql(u8, dir, "else")) {
                if (stack.items.len == 0) return error.UnmatchedConditional;
                const top = &stack.items[stack.items.len - 1];
                if (top.seen_else) return error.UnmatchedConditional;
                top.seen_else = true;
                top.current_active = top.parent_active and !top.branch_taken;
                if (top.current_active) top.branch_taken = true;
                try out.append(gpa, '\n');
                continue;
            } else if (std.mem.eql(u8, dir, "endif")) {
                if (stack.items.len == 0) return error.UnmatchedConditional;
                _ = stack.pop();
                try out.append(gpa, '\n');
                continue;
            } else if (std.mem.eql(u8, dir, "define")) {
                if (active) {
                    try parseDefine(alloc, rest, &macros);
                }
                try out.append(gpa, '\n');
                continue;
            } else if (std.mem.eql(u8, dir, "undef")) {
                if (active) {
                    const name_end = identEnd(rest, 0);
                    if (name_end == 0) return error.InvalidDirective;
                    _ = macros.remove(rest[0..name_end]);
                }
                try out.append(gpa, '\n');
                continue;
            } else if (std.mem.eql(u8, dir, "error")) {
                if (active) return error.PreprocessorError;
                try out.append(gpa, '\n');
                continue;
            } else if (std.mem.eql(u8, dir, "warning") or std.mem.eql(u8, dir, "pragma") or std.mem.eql(u8, dir, "line") or dir.len == 0) {
                try out.append(gpa, '\n');
                continue;
            } else if (std.mem.eql(u8, dir, "include")) {
                if (active) return error.InvalidDirective;
                try out.append(gpa, '\n');
                continue;
            } else {
                try out.append(gpa, '\n');
                continue;
            }
        }

        if (!active) {
            try out.append(gpa, '\n');
            continue;
        }

        var expanding: std.ArrayList([]const u8) = .empty;
        const expanded = try expandLine(alloc, raw_line, &macros, &expanding);
        try out.appendSlice(gpa, expanded);
        try out.append(gpa, '\n');
    }

    if (stack.items.len != 0) return error.UnterminatedConditional;
    return out.toOwnedSlice(gpa);
}

fn stripCommentsAndJoin(alloc: std.mem.Allocator, source: []const u8) Error![]u8 {
    var joined: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < source.len) {
        if (source[i] == '\\' and i + 1 < source.len) {
            if (source[i + 1] == '\n') {
                i += 2;
                continue;
            }
            if (source[i + 1] == '\r' and i + 2 < source.len and source[i + 2] == '\n') {
                i += 3;
                continue;
            }
        }
        if (source[i] == '\r' and i + 1 < source.len and source[i + 1] == '\n') {
            try joined.append(alloc, '\n');
            i += 2;
            continue;
        }
        try joined.append(alloc, source[i]);
        i += 1;
    }

    const src = joined.items;
    var out: std.ArrayList(u8) = .empty;
    i = 0;
    while (i < src.len) {
        const c = src[i];
        if (c == '"' or c == '\'') {
            const quote = c;
            try out.append(alloc, c);
            i += 1;
            while (i < src.len) {
                const sc = src[i];
                try out.append(alloc, sc);
                i += 1;
                if (sc == '\\' and i < src.len) {
                    try out.append(alloc, src[i]);
                    i += 1;
                    continue;
                }
                if (sc == quote) break;
                if (sc == '\n') break;
            }
            continue;
        }
        if (c == '/' and i + 1 < src.len and src[i + 1] == '/') {
            i += 2;
            while (i < src.len and src[i] != '\n') i += 1;
            continue;
        }
        if (c == '/' and i + 1 < src.len and src[i + 1] == '*') {
            i += 2;
            try out.append(alloc, ' ');
            while (i < src.len) {
                if (src[i] == '*' and i + 1 < src.len and src[i + 1] == '/') {
                    i += 2;
                    break;
                }
                if (src[i] == '\n') try out.append(alloc, '\n');
                i += 1;
            }
            continue;
        }
        try out.append(alloc, c);
        i += 1;
    }
    return out.items;
}

fn isIdentStart(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or c == '_';
}

fn isIdentContinue(c: u8) bool {
    return isIdentStart(c) or (c >= '0' and c <= '9');
}

fn identEnd(s: []const u8, start: usize) usize {
    if (start >= s.len or !isIdentStart(s[start])) return start;
    var i = start + 1;
    while (i < s.len and isIdentContinue(s[i])) i += 1;
    return i;
}

fn parseDefine(alloc: std.mem.Allocator, rest: []const u8, macros: *std.StringHashMapUnmanaged(Macro)) Error!void {
    const name_end = identEnd(rest, 0);
    if (name_end == 0) return error.InvalidMacro;
    const name = rest[0..name_end];
    if (name_end < rest.len and rest[name_end] == '(') {
        var params: std.ArrayList([]const u8) = .empty;
        var i = name_end + 1;
        while (i < rest.len and (rest[i] == ' ' or rest[i] == '\t')) i += 1;
        if (i < rest.len and rest[i] == ')') {
            i += 1;
        } else {
            while (true) {
                while (i < rest.len and (rest[i] == ' ' or rest[i] == '\t')) i += 1;
                const p_end = identEnd(rest, i);
                if (p_end == i) return error.InvalidMacro;
                try params.append(alloc, rest[i..p_end]);
                i = p_end;
                while (i < rest.len and (rest[i] == ' ' or rest[i] == '\t')) i += 1;
                if (i >= rest.len) return error.InvalidMacro;
                if (rest[i] == ',') {
                    i += 1;
                    continue;
                }
                if (rest[i] == ')') {
                    i += 1;
                    break;
                }
                return error.InvalidMacro;
            }
        }
        const body = std.mem.trim(u8, rest[i..], " \t");
        try macros.put(alloc, name, .{ .params = params.items, .body = body });
    } else {
        const body = std.mem.trim(u8, rest[name_end..], " \t");
        try macros.put(alloc, name, .{ .params = null, .body = body });
    }
}

fn isExpanding(expanding: []const []const u8, name: []const u8) bool {
    for (expanding) |e| {
        if (std.mem.eql(u8, e, name)) return true;
    }
    return false;
}

fn expandLine(
    alloc: std.mem.Allocator,
    input: []const u8,
    macros: *const std.StringHashMapUnmanaged(Macro),
    expanding: *std.ArrayList([]const u8),
) Error![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < input.len) {
        const c = input[i];
        if (c == '"' or c == '\'') {
            const quote = c;
            try out.append(alloc, c);
            i += 1;
            while (i < input.len) {
                const sc = input[i];
                try out.append(alloc, sc);
                i += 1;
                if (sc == '\\' and i < input.len) {
                    try out.append(alloc, input[i]);
                    i += 1;
                    continue;
                }
                if (sc == quote) break;
            }
            continue;
        }
        if (isIdentStart(c)) {
            const end = identEnd(input, i);
            const name = input[i..end];
            if (macros.get(name)) |m| {
                if (!isExpanding(expanding.items, name)) {
                    if (m.params) |params| {
                        var j = end;
                        while (j < input.len and (input[j] == ' ' or input[j] == '\t')) j += 1;
                        if (j < input.len and input[j] == '(') {
                            const call = try parseMacroArgs(alloc, input, j + 1);
                            if (call.args.len != params.len) return error.InvalidMacro;
                            var expanded_args: std.ArrayList([]const u8) = .empty;
                            for (call.args) |arg| {
                                const earg = try expandLine(alloc, arg, macros, expanding);
                                try expanded_args.append(alloc, earg);
                            }
                            const substituted = try substituteParams(alloc, m.body, params, expanded_args.items);
                            try expanding.append(alloc, name);
                            const res = try expandLine(alloc, substituted, macros, expanding);
                            _ = expanding.pop();
                            try out.appendSlice(alloc, res);
                            i = call.next_index;
                            continue;
                        }
                    } else {
                        try expanding.append(alloc, name);
                        const res = try expandLine(alloc, m.body, macros, expanding);
                        _ = expanding.pop();
                        try out.appendSlice(alloc, res);
                        i = end;
                        continue;
                    }
                }
            }
            try out.appendSlice(alloc, name);
            i = end;
            continue;
        }
        try out.append(alloc, c);
        i += 1;
    }
    return out.items;
}

const MacroCall = struct {
    args: []const []const u8,
    next_index: usize,
};

fn parseMacroArgs(alloc: std.mem.Allocator, input: []const u8, start: usize) Error!MacroCall {
    var args: std.ArrayList([]const u8) = .empty;
    var i = start;
    var depth: usize = 0;
    var arg_start = i;
    while (i < input.len) {
        const c = input[i];
        if (c == '"' or c == '\'') {
            const quote = c;
            i += 1;
            while (i < input.len) {
                const sc = input[i];
                i += 1;
                if (sc == '\\' and i < input.len) {
                    i += 1;
                    continue;
                }
                if (sc == quote) break;
            }
            continue;
        }
        if (c == '(') {
            depth += 1;
            i += 1;
            continue;
        }
        if (c == ')') {
            if (depth == 0) {
                const slice = std.mem.trim(u8, input[arg_start..i], " \t");
                if (args.items.len > 0 or slice.len > 0) {
                    try args.append(alloc, slice);
                }
                return .{ .args = args.items, .next_index = i + 1 };
            }
            depth -= 1;
            i += 1;
            continue;
        }
        if (c == ',' and depth == 0) {
            try args.append(alloc, std.mem.trim(u8, input[arg_start..i], " \t"));
            i += 1;
            arg_start = i;
            continue;
        }
        i += 1;
    }
    return error.InvalidMacro;
}

fn substituteParams(
    alloc: std.mem.Allocator,
    body: []const u8,
    params: []const []const u8,
    args: []const []const u8,
) Error![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < body.len) {
        const c = body[i];
        if (c == '"' or c == '\'') {
            const quote = c;
            try out.append(alloc, c);
            i += 1;
            while (i < body.len) {
                const sc = body[i];
                try out.append(alloc, sc);
                i += 1;
                if (sc == '\\' and i < body.len) {
                    try out.append(alloc, body[i]);
                    i += 1;
                    continue;
                }
                if (sc == quote) break;
            }
            continue;
        }
        if (isIdentStart(c)) {
            const end = identEnd(body, i);
            const tok = body[i..end];
            var replaced = false;
            for (params, args) |p, a| {
                if (std.mem.eql(u8, tok, p)) {
                    try out.appendSlice(alloc, a);
                    replaced = true;
                    break;
                }
            }
            if (!replaced) try out.appendSlice(alloc, tok);
            i = end;
            continue;
        }
        try out.append(alloc, c);
        i += 1;
    }
    return out.items;
}

fn evalIfExpr(alloc: std.mem.Allocator, expr_text: []const u8, macros: *const std.StringHashMapUnmanaged(Macro)) Error!i64 {
    var resolved: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < expr_text.len) {
        if (isIdentStart(expr_text[i])) {
            const end = identEnd(expr_text, i);
            const tok = expr_text[i..end];
            if (std.mem.eql(u8, tok, "defined")) {
                var j = end;
                while (j < expr_text.len and (expr_text[j] == ' ' or expr_text[j] == '\t')) j += 1;
                var parens = false;
                if (j < expr_text.len and expr_text[j] == '(') {
                    parens = true;
                    j += 1;
                    while (j < expr_text.len and (expr_text[j] == ' ' or expr_text[j] == '\t')) j += 1;
                }
                const name_end = identEnd(expr_text, j);
                if (name_end == j) return error.InvalidExpression;
                const name = expr_text[j..name_end];
                j = name_end;
                if (parens) {
                    while (j < expr_text.len and (expr_text[j] == ' ' or expr_text[j] == '\t')) j += 1;
                    if (j >= expr_text.len or expr_text[j] != ')') return error.InvalidExpression;
                    j += 1;
                }
                try resolved.append(alloc, if (macros.contains(name)) '1' else '0');
                i = j;
                continue;
            }
            try resolved.appendSlice(alloc, tok);
            i = end;
            continue;
        }
        try resolved.append(alloc, expr_text[i]);
        i += 1;
    }

    var expanding: std.ArrayList([]const u8) = .empty;
    const expanded = try expandLine(alloc, resolved.items, macros, &expanding);

    var p: IfParser = .{ .src = expanded, .pos = 0 };
    const val = try p.parseTernary();
    p.skipWs();
    if (p.pos != p.src.len) return error.InvalidExpression;
    return val;
}

const IfParser = struct {
    src: []const u8,
    pos: usize,

    fn skipWs(self: *IfParser) void {
        while (self.pos < self.src.len and (self.src[self.pos] == ' ' or self.src[self.pos] == '\t')) self.pos += 1;
    }

    fn match(self: *IfParser, s: []const u8) bool {
        self.skipWs();
        if (self.pos + s.len <= self.src.len and std.mem.eql(u8, self.src[self.pos .. self.pos + s.len], s)) {
            if (s.len == 1) {
                const next = if (self.pos + 1 < self.src.len) self.src[self.pos + 1] else 0;
                if ((s[0] == '&' and next == '&') or
                    (s[0] == '|' and next == '|') or
                    (s[0] == '<' and (next == '<' or next == '=')) or
                    (s[0] == '>' and (next == '>' or next == '=')) or
                    (s[0] == '=' and next == '=') or
                    (s[0] == '!' and next == '='))
                {
                    return false;
                }
            }
            self.pos += s.len;
            return true;
        }
        return false;
    }

    fn parseTernary(self: *IfParser) Error!i64 {
        const cond = try self.parseOr();
        if (self.match("?")) {
            const t = try self.parseTernary();
            if (!self.match(":")) return error.InvalidExpression;
            const f = try self.parseTernary();
            return if (cond != 0) t else f;
        }
        return cond;
    }

    fn parseOr(self: *IfParser) Error!i64 {
        var v = try self.parseAnd();
        while (self.match("||")) {
            const rhs = try self.parseAnd();
            v = if (v != 0 or rhs != 0) 1 else 0;
        }
        return v;
    }

    fn parseAnd(self: *IfParser) Error!i64 {
        var v = try self.parseBitOr();
        while (self.match("&&")) {
            const rhs = try self.parseBitOr();
            v = if (v != 0 and rhs != 0) 1 else 0;
        }
        return v;
    }

    fn parseBitOr(self: *IfParser) Error!i64 {
        var v = try self.parseBitXor();
        while (self.match("|")) {
            v |= try self.parseBitXor();
        }
        return v;
    }

    fn parseBitXor(self: *IfParser) Error!i64 {
        var v = try self.parseBitAnd();
        while (self.match("^")) {
            v ^= try self.parseBitAnd();
        }
        return v;
    }

    fn parseBitAnd(self: *IfParser) Error!i64 {
        var v = try self.parseEq();
        while (self.match("&")) {
            v &= try self.parseEq();
        }
        return v;
    }

    fn parseEq(self: *IfParser) Error!i64 {
        var v = try self.parseRel();
        while (true) {
            if (self.match("==")) {
                v = if (v == try self.parseRel()) 1 else 0;
            } else if (self.match("!=")) {
                v = if (v != try self.parseRel()) 1 else 0;
            } else break;
        }
        return v;
    }

    fn parseRel(self: *IfParser) Error!i64 {
        var v = try self.parseShift();
        while (true) {
            if (self.match("<=")) {
                v = if (v <= try self.parseShift()) 1 else 0;
            } else if (self.match(">=")) {
                v = if (v >= try self.parseShift()) 1 else 0;
            } else if (self.match("<")) {
                v = if (v < try self.parseShift()) 1 else 0;
            } else if (self.match(">")) {
                v = if (v > try self.parseShift()) 1 else 0;
            } else break;
        }
        return v;
    }

    fn parseShift(self: *IfParser) Error!i64 {
        var v = try self.parseAdd();
        while (true) {
            if (self.match("<<")) {
                const rhs = try self.parseAdd();
                v = v << @intCast(@as(u6, @truncate(@as(u64, @bitCast(rhs)))));
            } else if (self.match(">>")) {
                const rhs = try self.parseAdd();
                v = v >> @intCast(@as(u6, @truncate(@as(u64, @bitCast(rhs)))));
            } else break;
        }
        return v;
    }

    fn parseAdd(self: *IfParser) Error!i64 {
        var v = try self.parseMul();
        while (true) {
            if (self.match("+")) {
                v +%= try self.parseMul();
            } else if (self.match("-")) {
                v -%= try self.parseMul();
            } else break;
        }
        return v;
    }

    fn parseMul(self: *IfParser) Error!i64 {
        var v = try self.parseUnary();
        while (true) {
            if (self.match("*")) {
                v *%= try self.parseUnary();
            } else if (self.match("/")) {
                const rhs = try self.parseUnary();
                if (rhs == 0) return error.InvalidExpression;
                v = @divTrunc(v, rhs);
            } else if (self.match("%")) {
                const rhs = try self.parseUnary();
                if (rhs == 0) return error.InvalidExpression;
                v = @rem(v, rhs);
            } else break;
        }
        return v;
    }

    fn parseUnary(self: *IfParser) Error!i64 {
        self.skipWs();
        if (self.match("+")) return self.parseUnary();
        if (self.match("-")) return -%(try self.parseUnary());
        if (self.match("~")) return ~(try self.parseUnary());
        if (self.match("!")) return if ((try self.parseUnary()) == 0) 1 else 0;
        return self.parsePrimary();
    }

    fn parsePrimary(self: *IfParser) Error!i64 {
        self.skipWs();
        if (self.pos >= self.src.len) return error.InvalidExpression;
        if (self.src[self.pos] == '(') {
            self.pos += 1;
            const v = try self.parseTernary();
            self.skipWs();
            if (self.pos >= self.src.len or self.src[self.pos] != ')') return error.InvalidExpression;
            self.pos += 1;
            return v;
        }
        if (self.src[self.pos] == '\'') {
            self.pos += 1;
            if (self.pos >= self.src.len) return error.InvalidExpression;
            var ch: u8 = self.src[self.pos];
            self.pos += 1;
            if (ch == '\\' and self.pos < self.src.len) {
                ch = switch (self.src[self.pos]) {
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    '0' => 0,
                    else => |e| e,
                };
                self.pos += 1;
            }
            if (self.pos >= self.src.len or self.src[self.pos] != '\'') return error.InvalidExpression;
            self.pos += 1;
            return ch;
        }
        if (self.src[self.pos] >= '0' and self.src[self.pos] <= '9') {
            return parseIntLiteral(self.src, &self.pos);
        }
        if (isIdentStart(self.src[self.pos])) {
            self.pos = identEnd(self.src, self.pos);
            return 0;
        }
        return error.InvalidExpression;
    }
};

pub fn parseIntLiteral(src: []const u8, pos: *usize) Error!i64 {
    const start = pos.*;
    var base: u8 = 10;
    var digits_start = start;
    if (src[start] == '0' and start + 1 < src.len) {
        if (src[start + 1] == 'x' or src[start + 1] == 'X') {
            base = 16;
            digits_start = start + 2;
        } else if (src[start + 1] == 'b' or src[start + 1] == 'B') {
            base = 2;
            digits_start = start + 2;
        } else if (src[start + 1] >= '0' and src[start + 1] <= '7') {
            base = 8;
            digits_start = start + 1;
        }
    }
    var i = digits_start;
    while (i < src.len) {
        const c = src[i];
        const ok = switch (base) {
            2 => c == '0' or c == '1',
            8 => c >= '0' and c <= '7',
            10 => c >= '0' and c <= '9',
            16 => (c >= '0' and c <= '9') or (c >= 'a' and c <= 'f') or (c >= 'A' and c <= 'F'),
            else => unreachable,
        };
        if (!ok) break;
        i += 1;
    }
    if (i == digits_start) return error.InvalidExpression;
    const val = std.fmt.parseInt(u64, src[digits_start..i], base) catch return error.InvalidExpression;
    while (i < src.len and (src[i] == 'u' or src[i] == 'U' or src[i] == 'l' or src[i] == 'L')) i += 1;
    pos.* = i;
    return @bitCast(val);
}
