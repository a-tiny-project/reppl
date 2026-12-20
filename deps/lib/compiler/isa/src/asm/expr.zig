const std = @import("std");
const pp = @import("preprocess.zig");

pub const Error = error{
    InvalidExpression,
    UndefinedSymbol,
};

pub const LocalRef = struct {
    num: u32,
    forward: bool,
};

pub const Value = struct {
    constant: i64 = 0,
    symbol: ?[]const u8 = null,
    sub_symbol: ?[]const u8 = null,
    local: ?LocalRef = null,
    sub_local: ?LocalRef = null,

    pub fn isConstant(self: Value) bool {
        return self.symbol == null and self.sub_symbol == null and self.local == null and self.sub_local == null;
    }
};

pub const Resolver = struct {
    ctx: *const anyopaque,
    current_offset: u64,
    current_section: u32,
    lookup_const: *const fn (ctx: *const anyopaque, name: []const u8) ?i64,
    lookup_sym: *const fn (ctx: *const anyopaque, name: []const u8) ?SymLoc,
    lookup_local: *const fn (ctx: *const anyopaque, num: u32, forward: bool) ?SymLoc,
};

pub const SymLoc = struct {
    section: u32,
    offset: u64,
};

pub fn evaluate(text: []const u8, resolver: ?*const Resolver) Error!Value {
    var p: Parser = .{
        .src = text,
        .pos = 0,
        .resolver = resolver,
    };
    const v = try p.parseLogOr();
    p.skipWs();
    if (p.pos != p.src.len) return error.InvalidExpression;
    return v;
}

fn isSymStart(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or c == '_' or c == '.' or c == '$';
}

fn isSymContinue(c: u8) bool {
    return isSymStart(c) or (c >= '0' and c <= '9');
}

const Parser = struct {
    src: []const u8,
    pos: usize,
    resolver: ?*const Resolver,

    fn skipWs(self: *Parser) void {
        while (self.pos < self.src.len and (self.src[self.pos] == ' ' or self.src[self.pos] == '\t')) self.pos += 1;
    }

    fn match(self: *Parser, s: []const u8) bool {
        self.skipWs();
        if (self.pos + s.len <= self.src.len and std.mem.eql(u8, self.src[self.pos .. self.pos + s.len], s)) {
            if (s.len == 1) {
                const next = if (self.pos + 1 < self.src.len) self.src[self.pos + 1] else 0;
                if ((s[0] == '<' and (next == '<' or next == '=')) or
                    (s[0] == '>' and (next == '>' or next == '=')) or
                    (s[0] == '|' and next == '|') or
                    (s[0] == '&' and next == '&') or
                    (s[0] == '=' and next == '=') or
                    (s[0] == '!' and next == '=')) return false;
            }
            self.pos += s.len;
            return true;
        }
        return false;
    }

    fn parseLogOr(self: *Parser) Error!Value {
        var v = try self.parseLogAnd();
        while (self.match("||")) {
            const rhs = try self.parseLogAnd();
            if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
            v.constant = if (v.constant != 0 or rhs.constant != 0) 1 else 0;
        }
        return v;
    }

    fn parseLogAnd(self: *Parser) Error!Value {
        var v = try self.parseEq();
        while (self.match("&&")) {
            const rhs = try self.parseEq();
            if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
            v.constant = if (v.constant != 0 and rhs.constant != 0) 1 else 0;
        }
        return v;
    }

    fn parseEq(self: *Parser) Error!Value {
        var v = try self.parseRel();
        while (true) {
            if (self.match("==")) {
                const rhs = try self.parseRel();
                if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
                v.constant = if (v.constant == rhs.constant) 1 else 0;
            } else if (self.match("!=")) {
                const rhs = try self.parseRel();
                if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
                v.constant = if (v.constant != rhs.constant) 1 else 0;
            } else break;
        }
        return v;
    }

    fn parseRel(self: *Parser) Error!Value {
        var v = try self.parseBitOr();
        while (true) {
            if (self.match("<=")) {
                const rhs = try self.parseBitOr();
                if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
                v.constant = if (v.constant <= rhs.constant) 1 else 0;
            } else if (self.match(">=")) {
                const rhs = try self.parseBitOr();
                if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
                v.constant = if (v.constant >= rhs.constant) 1 else 0;
            } else if (self.match("<")) {
                const rhs = try self.parseBitOr();
                if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
                v.constant = if (v.constant < rhs.constant) 1 else 0;
            } else if (self.match(">")) {
                const rhs = try self.parseBitOr();
                if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
                v.constant = if (v.constant > rhs.constant) 1 else 0;
            } else break;
        }
        return v;
    }

    fn parseBitOr(self: *Parser) Error!Value {
        var v = try self.parseBitXor();
        while (self.match("|")) {
            const rhs = try self.parseBitXor();
            if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
            v.constant |= rhs.constant;
        }
        return v;
    }

    fn parseBitXor(self: *Parser) Error!Value {
        var v = try self.parseBitAnd();
        while (self.match("^")) {
            const rhs = try self.parseBitAnd();
            if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
            v.constant ^= rhs.constant;
        }
        return v;
    }

    fn parseBitAnd(self: *Parser) Error!Value {
        var v = try self.parseShift();
        while (self.match("&")) {
            const rhs = try self.parseShift();
            if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
            v.constant &= rhs.constant;
        }
        return v;
    }

    fn parseShift(self: *Parser) Error!Value {
        var v = try self.parseAdd();
        while (true) {
            if (self.match("<<")) {
                const rhs = try self.parseAdd();
                if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
                v.constant = v.constant << @intCast(@as(u6, @truncate(@as(u64, @bitCast(rhs.constant)))));
            } else if (self.match(">>")) {
                const rhs = try self.parseAdd();
                if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
                v.constant = v.constant >> @intCast(@as(u6, @truncate(@as(u64, @bitCast(rhs.constant)))));
            } else break;
        }
        return v;
    }

    fn parseAdd(self: *Parser) Error!Value {
        var v = try self.parseMul();
        while (true) {
            if (self.match("+")) {
                const rhs = try self.parseMul();
                v = try addValues(v, rhs);
            } else if (self.match("-")) {
                const rhs = try self.parseMul();
                v = try subValues(v, rhs, self.resolver);
            } else break;
        }
        return v;
    }

    fn parseMul(self: *Parser) Error!Value {
        var v = try self.parseUnary();
        while (true) {
            if (self.match("*")) {
                const rhs = try self.parseUnary();
                if (!v.isConstant() or !rhs.isConstant()) return error.InvalidExpression;
                v.constant *%= rhs.constant;
            } else if (self.match("/")) {
                const rhs = try self.parseUnary();
                if (!v.isConstant() or !rhs.isConstant() or rhs.constant == 0) return error.InvalidExpression;
                v.constant = @divTrunc(v.constant, rhs.constant);
            } else if (self.match("%")) {
                const rhs = try self.parseUnary();
                if (!v.isConstant() or !rhs.isConstant() or rhs.constant == 0) return error.InvalidExpression;
                v.constant = @rem(v.constant, rhs.constant);
            } else break;
        }
        return v;
    }

    fn parseUnary(self: *Parser) Error!Value {
        self.skipWs();
        if (self.match("+")) return self.parseUnary();
        if (self.match("-")) {
            var v = try self.parseUnary();
            if (!v.isConstant()) return error.InvalidExpression;
            v.constant = -%v.constant;
            return v;
        }
        if (self.match("~")) {
            var v = try self.parseUnary();
            if (!v.isConstant()) return error.InvalidExpression;
            v.constant = ~v.constant;
            return v;
        }
        if (self.match("!")) {
            var v = try self.parseUnary();
            if (!v.isConstant()) return error.InvalidExpression;
            v.constant = if (v.constant == 0) 1 else 0;
            return v;
        }
        return self.parsePrimary();
    }

    fn parsePrimary(self: *Parser) Error!Value {
        self.skipWs();
        if (self.pos >= self.src.len) return error.InvalidExpression;
        if (self.src[self.pos] == '(') {
            self.pos += 1;
            const v = try self.parseLogOr();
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
            return .{ .constant = ch };
        }
        if (self.src[self.pos] >= '0' and self.src[self.pos] <= '9') {
            const start = self.pos;
            var i = start;
            while (i < self.src.len and self.src[i] >= '0' and self.src[i] <= '9') i += 1;
            if (i < self.src.len and (self.src[i] == 'f' or self.src[i] == 'b' or self.src[i] == 'F' or self.src[i] == 'B')) {
                const after = i + 1;
                if (after >= self.src.len or !isSymContinue(self.src[after])) {
                    const num = std.fmt.parseInt(u32, self.src[start..i], 10) catch return error.InvalidExpression;
                    const forward = self.src[i] == 'f' or self.src[i] == 'F';
                    self.pos = after;
                    return .{ .local = .{ .num = num, .forward = forward } };
                }
            }
            const val = pp.parseIntLiteral(self.src, &self.pos) catch return error.InvalidExpression;
            return .{ .constant = val };
        }
        if (isSymStart(self.src[self.pos])) {
            const start = self.pos;
            self.pos += 1;
            while (self.pos < self.src.len and isSymContinue(self.src[self.pos])) self.pos += 1;
            const name = self.src[start..self.pos];
            if (std.mem.eql(u8, name, ".")) {
                return .{ .symbol = "." };
            }
            if (self.resolver) |r| {
                if (r.lookup_const(r.ctx, name)) |c| {
                    return .{ .constant = c };
                }
            }
            return .{ .symbol = name };
        }
        return error.InvalidExpression;
    }
};

fn addValues(a: Value, b: Value) Error!Value {
    if (b.isConstant()) {
        var out = a;
        out.constant +%= b.constant;
        return out;
    }
    if (a.isConstant()) {
        var out = b;
        out.constant +%= a.constant;
        return out;
    }
    return error.InvalidExpression;
}

fn subValues(a: Value, b: Value, resolver: ?*const Resolver) Error!Value {
    if (b.isConstant()) {
        var out = a;
        out.constant -%= b.constant;
        return out;
    }
    if (a.sub_symbol != null or a.sub_local != null or b.sub_symbol != null or b.sub_local != null) {
        return error.InvalidExpression;
    }
    if (resolver) |r| {
        const loc_a = resolveLoc(a, r);
        const loc_b = resolveLoc(b, r);
        if (loc_a != null and loc_b != null and loc_a.?.section == loc_b.?.section) {
            const diff: i64 = @as(i64, @intCast(loc_a.?.offset)) - @as(i64, @intCast(loc_b.?.offset));
            return .{ .constant = diff +% a.constant -% b.constant };
        }
    }
    return .{
        .constant = a.constant -% b.constant,
        .symbol = a.symbol,
        .local = a.local,
        .sub_symbol = b.symbol,
        .sub_local = b.local,
    };
}

fn resolveLoc(v: Value, r: *const Resolver) ?SymLoc {
    if (v.symbol) |name| {
        if (std.mem.eql(u8, name, ".")) {
            return .{ .section = r.current_section, .offset = r.current_offset };
        }
        return r.lookup_sym(r.ctx, name);
    }
    if (v.local) |loc| {
        return r.lookup_local(r.ctx, loc.num, loc.forward);
    }
    return null;
}
