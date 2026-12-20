const std = @import("std");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const fact_mod = @import("fact/root.zig");
const print_mod = @import("print.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Op = op_mod.Op;
const Module = module_mod.Module;
const Param = module_mod.Param;
const Builder = builder_mod.Builder;
const Value = function_mod.Value;
const none = function_mod.none;

pub const Error = error{ OutOfMemory, Parse };

pub const Diagnostic = struct {
    line: u32 = 0,
    column: u32 = 0,
    buffer: [160]u8 = undefined,
    len: usize = 0,

    pub fn message(self: *const Diagnostic) []const u8 {
        return self.buffer[0..self.len];
    }
};

const Kind = enum { ident, value, symbol, number, bytes, lparen, rparen, comma, colon, equals, lbrace, rbrace, lbracket, rbracket, bang, arrow, ellipsis, newline, eof, invalid };

const Token = struct {
    kind: Kind,
    text: []const u8,
    line: u32,
    column: u32,
};

fn nameChar(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_' or c == '.' or c == '$';
}

const Lexer = struct {
    text: []const u8,
    pos: usize = 0,
    line: u32 = 1,
    line_start: usize = 0,

    fn make(self: *Lexer, kind: Kind, start: usize) Token {
        return .{ .kind = kind, .text = self.text[start..self.pos], .line = self.line, .column = @intCast(start - self.line_start + 1) };
    }

    fn next(self: *Lexer) Token {
        const t = self.text;
        while (self.pos < t.len and (t[self.pos] == ' ' or t[self.pos] == '\t' or t[self.pos] == '\r')) self.pos += 1;
        if (self.pos < t.len and t[self.pos] == ';') {
            while (self.pos < t.len and t[self.pos] != '\n') self.pos += 1;
        }
        const start = self.pos;
        if (self.pos >= t.len) return self.make(.eof, start);
        const c = t[self.pos];
        self.pos += 1;
        switch (c) {
            '\n' => {
                const tok = self.make(.newline, start);
                self.line += 1;
                self.line_start = self.pos;
                return tok;
            },
            '(' => return self.make(.lparen, start),
            ')' => return self.make(.rparen, start),
            ',' => return self.make(.comma, start),
            ':' => return self.make(.colon, start),
            '=' => return self.make(.equals, start),
            '{' => return self.make(.lbrace, start),
            '}' => return self.make(.rbrace, start),
            '[' => return self.make(.lbracket, start),
            ']' => return self.make(.rbracket, start),
            '!' => return self.make(.bang, start),
            '.' => {
                if (std.mem.startsWith(u8, t[start..], "...")) {
                    self.pos = start + 3;
                    return self.make(.ellipsis, start);
                }
                return self.make(.invalid, start);
            },
            '%' => {
                while (self.pos < t.len and nameChar(t[self.pos])) self.pos += 1;
                return self.make(.value, start);
            },
            '@' => {
                if (self.pos < t.len and t[self.pos] == '"') {
                    self.pos += 1;
                    while (self.pos < t.len and t[self.pos] != '"' and t[self.pos] != '\n') self.pos += 1;
                    if (self.pos >= t.len or t[self.pos] != '"') return self.make(.invalid, start);
                    self.pos += 1;
                    return self.make(.symbol, start);
                }
                while (self.pos < t.len and nameChar(t[self.pos])) self.pos += 1;
                return self.make(.symbol, start);
            },
            '-' => {
                if (self.pos < t.len and t[self.pos] == '>') {
                    self.pos += 1;
                    return self.make(.arrow, start);
                }
                if (self.pos < t.len and std.ascii.isDigit(t[self.pos])) return self.number(start);
                return self.make(.invalid, start);
            },
            else => {
                if (std.ascii.isDigit(c)) return self.number(start);
                if (c == 'x' and self.pos < t.len and t[self.pos] == '"') {
                    self.pos += 1;
                    while (self.pos < t.len and std.ascii.isHex(t[self.pos])) self.pos += 1;
                    if (self.pos >= t.len or t[self.pos] != '"') return self.make(.invalid, start);
                    self.pos += 1;
                    return self.make(.bytes, start);
                }
                if (nameChar(c)) {
                    while (self.pos < t.len and nameChar(t[self.pos])) self.pos += 1;
                    return self.make(.ident, start);
                }
                return self.make(.invalid, start);
            },
        }
    }

    fn number(self: *Lexer, start: usize) Token {
        const t = self.text;
        while (self.pos < t.len) : (self.pos += 1) {
            const c = t[self.pos];
            if (std.ascii.isAlphanumeric(c) or c == '.') continue;
            if ((c == '+' or c == '-') and (t[self.pos - 1] == 'e' or t[self.pos - 1] == 'E') and !std.mem.startsWith(u8, t[start..], "0x")) continue;
            break;
        }
        return self.make(.number, start);
    }
};

const Labels = std.StringHashMapUnmanaged(u32);

const Parser = struct {
    gpa: Allocator,
    m: *Module,
    diag: *Diagnostic,
    lex: Lexer,
    tok: Token,
    symbols: Labels = .empty,
    values: Labels = .empty,
    blocks: Labels = .empty,
    b: Builder,
    scratch: std.ArrayList(u32) = .empty,
    params: std.ArrayList(Param) = .empty,
    results: std.ArrayList(Param) = .empty,
    names: std.ArrayList(u8) = .empty,

    fn deinit(self: *Parser) void {
        self.symbols.deinit(self.gpa);
        self.values.deinit(self.gpa);
        self.blocks.deinit(self.gpa);
        self.b.deinit();
        self.scratch.deinit(self.gpa);
        self.params.deinit(self.gpa);
        self.results.deinit(self.gpa);
        self.names.deinit(self.gpa);
    }

    fn fail(self: *Parser, comptime fmt: []const u8, args: anytype) Error {
        return self.failAt(self.tok, fmt, args);
    }

    fn failAt(self: *Parser, at: Token, comptime fmt: []const u8, args: anytype) Error {
        self.diag.line = at.line;
        self.diag.column = at.column;
        const written = std.fmt.bufPrint(&self.diag.buffer, fmt, args) catch self.diag.buffer[0..];
        self.diag.len = written.len;
        return error.Parse;
    }

    fn advance(self: *Parser) Token {
        const t = self.tok;
        self.tok = self.lex.next();
        return t;
    }

    fn seek(self: *Parser, lex: Lexer) void {
        self.lex = lex;
        self.tok = self.lex.next();
    }

    fn labelFollows(self: *const Parser) bool {
        const t = self.lex.text;
        var k = self.lex.pos;
        while (k < t.len and (t[k] == ' ' or t[k] == '\t')) k += 1;
        return k < t.len and (t[k] == ':' or std.mem.startsWith(u8, t[k..], "cold"));
    }

    fn expect(self: *Parser, kind: Kind) Error!Token {
        if (self.tok.kind != kind) return self.fail("expected {s}, found '{s}'", .{ @tagName(kind), self.tok.text });
        return self.advance();
    }

    fn accept(self: *Parser, kind: Kind) bool {
        if (self.tok.kind != kind) return false;
        _ = self.advance();
        return true;
    }

    fn isWord(self: *const Parser, word: []const u8) bool {
        return self.tok.kind == .ident and std.mem.eql(u8, self.tok.text, word);
    }

    fn acceptWord(self: *Parser, word: []const u8) bool {
        if (!self.isWord(word)) return false;
        _ = self.advance();
        return true;
    }

    fn expectWord(self: *Parser, word: []const u8) Error!void {
        if (!self.acceptWord(word)) return self.fail("expected '{s}', found '{s}'", .{ word, self.tok.text });
    }

    fn skipNewlines(self: *Parser) void {
        while (self.tok.kind == .newline) _ = self.advance();
    }

    fn endLine(self: *Parser) Error!void {
        if (self.tok.kind == .eof) return;
        _ = try self.expect(.newline);
    }

    fn ident(self: *Parser) Error![]const u8 {
        return (try self.expect(.ident)).text;
    }

    fn symbolText(self: *Parser) Error![]const u8 {
        const t = try self.expect(.symbol);
        if (t.text.len >= 2 and t.text[1] == '"') {
            self.names.clearRetainingCapacity();
            const inner = t.text[2 .. t.text.len - 1];
            var k: usize = 0;
            while (k < inner.len) : (k += 1) {
                if (inner[k] == '\\' and k + 3 < inner.len + 0 and inner[k + 1] == 'x') {
                    const byte = std.fmt.parseInt(u8, inner[k + 2 .. k + 4], 16) catch return self.fail("bad escape in symbol name", .{});
                    try self.names.append(self.gpa, byte);
                    k += 3;
                } else try self.names.append(self.gpa, inner[k]);
            }
            return self.names.items;
        }
        return t.text[1..];
    }

    fn symbolRef(self: *Parser) Error!u32 {
        const name = try self.symbolText();
        return self.symbols.get(name) orelse self.fail("unknown symbol @{s}", .{name});
    }

    fn unsigned(self: *Parser, comptime T: type) Error!T {
        const t = try self.expect(.number);
        return std.fmt.parseInt(T, t.text, 0) catch self.fail("expected an unsigned number, found '{s}'", .{t.text});
    }

    fn signed(self: *Parser) Error!i128 {
        const t = try self.expect(.number);
        return std.fmt.parseInt(i128, t.text, 0) catch self.fail("expected an integer, found '{s}'", .{t.text});
    }

    fn alignLog2(self: *Parser) Error!u8 {
        const n = try self.unsigned(u64);
        if (n == 0 or !std.math.isPowerOfTwo(n) or n > 1 << 15) return self.fail("alignment {d} is not a power of two", .{n});
        return @intCast(std.math.log2_int(u64, n));
    }

    fn typeName(self: *Parser) Error!Type {
        const t = try self.expect(.ident);
        return Type.parse(t.text) orelse self.fail("unknown type '{s}'", .{t.text});
    }

    fn enumWord(self: *Parser, comptime E: type) Error!E {
        const t = try self.expect(.ident);
        return op_mod.enumParse(E, t.text) orelse self.fail("unknown {s} '{s}'", .{ @typeName(E), t.text });
    }

    fn param(self: *Parser) Error!Param {
        var p: Param = undefined;
        if (self.acceptWord("mem")) {
            _ = try self.expect(.lparen);
            const size = try self.unsigned(u32);
            _ = try self.expect(.comma);
            const align_log2 = try self.alignLog2();
            _ = try self.expect(.comma);
            _ = try self.expect(.lbracket);
            var fields: std.ArrayList(module_mod.Field) = .empty;
            defer fields.deinit(self.gpa);
            while (self.tok.kind != .rbracket) {
                if (fields.items.len != 0) _ = try self.expect(.comma);
                const offset = try self.unsigned(u32);
                _ = try self.expect(.colon);
                try fields.append(self.gpa, .{ .offset = offset, .ty = try self.typeName() });
            }
            _ = try self.expect(.rbracket);
            _ = try self.expect(.rparen);
            p = .memory(try self.m.layout(size, align_log2, fields.items));
        } else p = .scalar(try self.typeName());
        if (self.acceptWord("extent")) p.extent = try self.unsigned(u32);
        if (self.acceptWord("span")) p.span = try self.unsigned(u16);
        if (self.acceptWord("sret")) p.sret = true;
        if (self.acceptWord("zext")) p.ext = .zero else if (self.acceptWord("sext")) p.ext = .sign;
        return p;
    }

    fn signature(self: *Parser) Error!module_mod.SigId {
        self.params.clearRetainingCapacity();
        self.results.clearRetainingCapacity();
        var fixed: u16 = module_mod.all_fixed;
        _ = try self.expect(.lparen);
        while (self.tok.kind != .rparen) {
            if (self.params.items.len != 0 or fixed != module_mod.all_fixed) _ = try self.expect(.comma);
            if (self.accept(.ellipsis)) {
                if (fixed != module_mod.all_fixed) return self.fail("a signature has one '...'", .{});
                fixed = @intCast(self.params.items.len);
                if (self.tok.kind == .rparen) break;
                if (self.tok.kind == .comma) continue;
            }
            try self.params.append(self.gpa, try self.param());
        }
        _ = try self.expect(.rparen);
        if (self.accept(.arrow)) {
            if (self.accept(.lparen)) {
                while (self.tok.kind != .rparen) {
                    if (self.results.items.len != 0) _ = try self.expect(.comma);
                    try self.results.append(self.gpa, try self.param());
                }
                _ = try self.expect(.rparen);
            } else try self.results.append(self.gpa, try self.param());
        }
        var conv = module_mod.conv_choir;
        if (self.acceptWord("conv")) {
            _ = try self.expect(.lparen);
            const name = try self.ident();
            conv = self.m.findConvention(name) orelse return self.fail("unknown convention '{s}'", .{name});
            _ = try self.expect(.rparen);
        }
        return self.m.signature(.{ .params = self.params.items, .results = self.results.items, .conv = conv, .fixed = fixed });
    }

    const Line = struct { start: usize, end: usize, next: usize };

    fn lineAt(self: *const Parser, at: usize) Line {
        const t = self.lex.text;
        var start = at;
        while (start < t.len and (t[start] == ' ' or t[start] == '\t' or t[start] == '\r')) start += 1;
        const end = std.mem.indexOfScalarPos(u8, t, start, '\n') orelse t.len;
        return .{ .start = start, .end = end, .next = @min(end + 1, t.len) };
    }

    fn closesBody(self: *const Parser, line: Line) bool {
        return line.start < line.end and self.lex.text[line.start] == '}';
    }

    fn bodyStart(self: *const Parser) usize {
        return self.lex.pos - self.tok.text.len;
    }

    fn jumpToClose(self: *Parser, from: usize) Error!void {
        const t = self.lex.text;
        var at = from;
        var line = self.tok.line;
        while (at < t.len) {
            const l = self.lineAt(at);
            if (self.closesBody(l)) {
                self.lex = .{ .text = t, .pos = l.start, .line = line, .line_start = at };
                self.tok = self.lex.next();
                return;
            }
            if (l.end < t.len) line += 1;
            at = l.next;
            if (l.end >= t.len) break;
        }
        return self.fail("unterminated function body", .{});
    }

    fn skipBody(self: *Parser) Error!void {
        _ = try self.expect(.lbrace);
        try self.jumpToClose(self.bodyStart());
        _ = try self.expect(.rbrace);
    }

    fn newSymbolName(self: *Parser) Error![]const u8 {
        const name = try self.symbolText();
        if (self.symbols.contains(name)) return self.fail("@{s} is defined twice", .{name});
        return self.m.arena_state.allocator().dupe(u8, name);
    }

    fn collectDeclarations(self: *Parser) Error!void {
        while (true) {
            self.skipNewlines();
            if (self.tok.kind == .eof) return;
            try self.declareItem();
        }
    }

    fn linkage(self: *Parser) module_mod.Linkage {
        return if (self.acceptWord("export")) .@"export" else .local;
    }

    fn declareItem(self: *Parser) Error!void {
        if (self.acceptWord("convention")) {
            const name = try self.ident();
            _ = self.m.convention(name) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return self.fail("convention '{s}' is declared twice", .{name}),
            };
            return self.endLine();
        }
        if (self.acceptWord("intrinsic")) {
            const name = try self.ident();
            var types: std.ArrayList(Type) = .empty;
            defer types.deinit(self.gpa);
            _ = try self.expect(.lparen);
            while (self.tok.kind != .rparen) {
                if (types.items.len != 0) _ = try self.expect(.comma);
                try types.append(self.gpa, try self.typeName());
            }
            _ = try self.expect(.rparen);
            _ = try self.expect(.arrow);
            const result = if (self.acceptWord("none")) Type.none else try self.typeName();
            const effect = try self.enumWord(op_mod.Effect);
            _ = self.m.intrinsic(.{ .name = name, .operands = types.items, .result = result, .effect = effect }) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return self.fail("intrinsic '{s}' is declared twice", .{name}),
            };
            return self.endLine();
        }
        if (self.acceptWord("declare")) {
            if (self.acceptWord("func")) {
                const name = try self.newSymbolName();
                const id = self.m.function(name, try self.signature(), .import) catch |err| return self.lift(err);
                try self.symbols.put(self.gpa, name, id);
            } else {
                const kind: module_mod.SymbolKind = if (self.acceptWord("data")) .data else if (self.acceptWord("tls")) .tls else return self.fail("expected func, data or tls", .{});
                const name = try self.newSymbolName();
                const extent = if (self.acceptWord("extent")) try self.unsigned(u32) else 0;
                const id = self.m.importDataExtent(name, kind, extent) catch |err| return self.lift(err);
                try self.symbols.put(self.gpa, name, id);
            }
            return self.endLine();
        }
        if (self.acceptWord("absolute")) {
            const name = try self.newSymbolName();
            const sig = if (self.tok.kind == .lparen) try self.signature() else none;
            const id = self.m.absolute(name, sig) catch |err| return self.lift(err);
            try self.symbols.put(self.gpa, name, id);
            return self.endLine();
        }
        if (self.acceptWord("func")) {
            const link = self.linkage();
            const inlinable = !self.acceptWord("noinline");
            const name = try self.newSymbolName();
            const sig = try self.signature();
            const id = self.m.function(name, sig, link) catch |err| return self.lift(err);
            self.m.symbols.items[id].inlinable = inlinable;
            try self.symbols.put(self.gpa, name, id);
            if (self.tok.kind == .lbrace) try self.skipBody();
            return self.endLine();
        }
        const kind: module_mod.SymbolKind = if (self.acceptWord("data")) .data else if (self.acceptWord("tls")) .tls else return self.fail("expected an item, found '{s}'", .{self.tok.text});
        const link = self.linkage();
        const name = try self.newSymbolName();
        const id = self.m.dataObject(name, kind, link, .{ .size = 0, .align_log2 = 0, .writable = false, .bytes = &.{}, .relocs = &.{} }) catch |err| return self.lift(err);
        try self.symbols.put(self.gpa, name, id);
        while (self.tok.kind != .newline and self.tok.kind != .eof) _ = self.advance();
    }

    fn defineItem(self: *Parser) Error!void {
        if (self.isWord("convention") or self.isWord("intrinsic") or self.isWord("declare") or self.isWord("absolute")) {
            while (self.tok.kind != .newline and self.tok.kind != .eof) _ = self.advance();
            return;
        }
        if (self.acceptWord("func")) {
            _ = self.linkage();
            _ = self.acceptWord("noinline");
            const id = try self.symbolRef();
            const sig = self.m.symbols.items[id].sig;
            while (self.tok.kind != .lbrace and self.tok.kind != .newline and self.tok.kind != .eof) _ = self.advance();
            if (self.tok.kind == .lbrace) {
                const f = try self.body(sig);
                self.m.define(id, f) catch |err| return self.lift(err);
            }
            return self.endLine();
        }
        _ = self.advance();
        _ = self.linkage();
        const id = try self.symbolRef();
        try self.expectWord("size");
        const size = try self.unsigned(u32);
        try self.expectWord("align");
        const align_log2 = try self.alignLog2();
        const writable = self.acceptWord("writable");
        var bytes: std.ArrayList(u8) = .empty;
        defer bytes.deinit(self.gpa);
        if (self.tok.kind == .bytes) {
            const hex = self.advance().text;
            const digits = hex[2 .. hex.len - 1];
            if (digits.len % 2 != 0) return self.fail("odd number of hex digits", .{});
            var k: usize = 0;
            while (k < digits.len) : (k += 2) try bytes.append(self.gpa, std.fmt.parseInt(u8, digits[k .. k + 2], 16) catch unreachable);
        }
        var relocs: std.ArrayList(module_mod.Reloc) = .empty;
        defer relocs.deinit(self.gpa);
        while (self.acceptWord("reloc")) {
            const offset = try self.unsigned(u32);
            const reloc_symbol = try self.symbolRef();
            const addend = try self.signed();
            try relocs.append(self.gpa, .{ .offset = offset, .symbol = reloc_symbol, .addend = std.math.cast(i64, addend) orelse return self.fail("addend out of range", .{}) });
        }
        self.m.replaceData(id, .{ .size = size, .align_log2 = align_log2, .writable = writable, .bytes = bytes.items, .relocs = relocs.items }) catch |err| return self.lift(err);
        return self.endLine();
    }

    fn label(self: *Parser, map: *Labels, text: []const u8, index: u32) Error!void {
        const slot = try map.getOrPut(self.gpa, text);
        if (slot.found_existing) return self.fail("'{s}' is defined twice", .{text});
        slot.value_ptr.* = index;
    }

    fn scanBody(self: *Parser) Error!u32 {
        const t = self.lex.text;
        var insts: u32 = 0;
        var blocks: u32 = 0;
        var at = self.bodyStart();
        while (at < t.len) {
            const l = self.lineAt(at);
            at = if (l.end >= t.len) t.len else l.next;
            if (l.start >= l.end or t[l.start] == ';' or t[l.start] == '\n') continue;
            if (self.closesBody(l)) break;
            var k = l.start + 1;
            while (k < l.end and nameChar(t[k])) k += 1;
            const name = t[l.start..k];
            while (k < l.end and (t[k] == ' ' or t[k] == '\t')) k += 1;
            if (t[l.start] == '%') {
                if (k < l.end and t[k] == '=') try self.label(&self.values, name, insts);
                insts += 1;
            } else if (std.mem.eql(u8, name, "slot")) {} else if (k < l.end and (t[k] == ':' or std.mem.startsWith(u8, t[k..l.end], "cold"))) {
                try self.label(&self.blocks, name, blocks);
                blocks += 1;
            } else insts += 1;
        }
        return blocks;
    }

    fn valueRef(self: *Parser) Error!Value {
        const t = try self.expect(.value);
        return self.values.get(t.text) orelse self.fail("unknown value {s}", .{t.text});
    }

    fn valueList(self: *Parser, close: Kind) Error!void {
        self.scratch.clearRetainingCapacity();
        while (self.tok.kind != close and !(close == .newline and (self.tok.kind == .bang or self.tok.kind == .eof))) {
            if (self.scratch.items.len != 0) _ = try self.expect(.comma);
            try self.scratch.append(self.gpa, try self.valueRef());
        }
    }

    fn operands(self: *Parser, n: usize) Error![3]Value {
        var out: [3]Value = undefined;
        for (0..n) |k| {
            if (k != 0) _ = try self.expect(.comma);
            out[k] = try self.valueRef();
        }
        return out;
    }

    fn blockRef(self: *Parser) Error!u32 {
        const t = try self.expect(.ident);
        return self.blocks.get(t.text) orelse self.fail("unknown block '{s}'", .{t.text});
    }

    fn target(self: *Parser, args: *std.ArrayList(u32)) Error!builder_mod.Target {
        const blk = try self.blockRef();
        _ = try self.expect(.lparen);
        const start = args.items.len;
        while (self.tok.kind != .rparen) {
            if (args.items.len != start) _ = try self.expect(.comma);
            try args.append(self.gpa, try self.valueRef());
        }
        _ = try self.expect(.rparen);
        return .{ .block = blk, .args = args.items[start..] };
    }

    fn memFlags(self: *Parser) Error!op_mod.MemFlags {
        try self.expectWord("align");
        const log2 = try self.alignLog2();
        if (log2 > 7) return self.fail("alignment above 128", .{});
        var flags: op_mod.MemFlags = .{ .align_log2 = @intCast(log2) };
        if (self.tok.kind == .ident and !self.isWord("volatile")) flags.ordering = try self.enumWord(op_mod.Ordering);
        if (self.acceptWord("volatile")) flags.@"volatile" = true;
        return flags;
    }

    fn iconstValue(self: *Parser, lit: Token, t: Type) Error!i128 {
        const v = std.fmt.parseInt(i128, lit.text, 0) catch return self.failAt(lit, "expected an integer, found '{s}'", .{lit.text});
        if (!t.isInt()) return self.failAt(lit, "iconst needs an integer type", .{});
        const n = t.bits();
        const low: i128 = if (n == 1) -1 else -(@as(i128, 1) << @intCast(n - 1));
        const high: i128 = (@as(i128, 1) << @intCast(n)) - 1;
        if (v < low or v > high) return self.failAt(lit, "{d} does not fit {s}", .{ v, t.name() });
        return v;
    }

    fn instruction(self: *Parser, index: u32) (Error || builder_mod.Error)!void {
        if (self.tok.kind == .value) {
            _ = self.advance();
            _ = try self.expect(.equals);
        }
        const word = try self.expect(.ident);
        const o = Op.fromName(word.text) orelse self.m.findIntrinsic(word.text) orelse return self.fail("unknown operation '{s}'", .{word.text});
        const b = &self.b;
        if (o != .proj and b.count() != index) return self.failAt(word, "a call's results must be followed by one proj line each", .{});
        if (!o.isCore()) {
            try self.valueList(.newline);
            _ = try b.intrinsic(o, self.scratch.items);
            return;
        }
        switch (o.family()) {
            .iconst, .fconst, .param => {
                const lit = self.tok;
                if (o == .param) _ = try self.unsigned(u32) else _ = try self.expect(.number);
                _ = try self.expect(.colon);
                const t = try self.typeName();
                switch (o) {
                    .param => _ = try b.param(t),
                    .iconst => _ = try b.iconst(t, try self.iconstValue(lit, t)),
                    else => {
                        if (!t.isFloat()) return self.fail("fconst needs a float type", .{});
                        const bits = print_mod.floatText(lit.text, t) orelse (std.fmt.parseInt(u64, lit.text, 0) catch return self.fail("bad float '{s}'", .{lit.text}));
                        _ = try b.fconstBits(t, bits);
                    },
                }
            },
            .int_binary, .float_binary, .overflow, .ptr_add => {
                const v = try self.operands(2);
                if (self.acceptWord("guarded")) _ = try b.guardedBinary(o, v[0], v[1]) else _ = try b.binary(o, v[0], v[1]);
            },
            .int_unary, .float_unary => _ = try b.unary(o, try self.valueRef()),
            .splat => {
                const x = try self.valueRef();
                _ = try self.expect(.colon);
                const t = try self.typeName();
                if (!t.isVector()) return self.fail("splat needs a vector type", .{});
                _ = try b.splat(t, x);
            },
            .extract => {
                const x = try self.valueRef();
                _ = try self.expect(.comma);
                _ = try b.extract(x, try self.unsigned(u8));
            },
            .insert => {
                const v = try self.operands(2);
                _ = try self.expect(.comma);
                _ = try b.insert(v[0], v[1], try self.unsigned(u8));
            },
            .shuffle => {
                const v = try self.operands(2);
                _ = try self.expect(.comma);
                _ = try self.expect(.lbracket);
                var mask: [op_mod.max_lanes]u8 = undefined;
                var n: usize = 0;
                while (self.tok.kind != .rbracket) {
                    if (n != 0) _ = try self.expect(.comma);
                    if (n >= op_mod.max_lanes) return self.fail("shuffle mask exceeds {d} lanes", .{op_mod.max_lanes});
                    mask[n] = try self.unsigned(u8);
                    n += 1;
                }
                _ = try self.expect(.rbracket);
                _ = try self.expect(.colon);
                const t = try self.typeName();
                if (!t.isVector()) return self.fail("shuffle needs a vector type", .{});
                if (n != t.lanes()) return self.fail("shuffle mask length {d} does not match {s}", .{ n, t.name() });
                _ = try b.shuffle(t, v[0], v[1], mask[0..n]);
            },
            .reduce => {
                const kind = try self.enumWord(op_mod.ReduceKind);
                _ = try b.reduce(kind, try self.valueRef());
            },
            .bitmask => {
                const x = try self.valueRef();
                _ = try self.expect(.colon);
                _ = try b.bitmask(try self.typeName(), x);
            },
            .icmp => {
                const c = try self.enumWord(op_mod.IntCond);
                const v = try self.operands(2);
                _ = try b.icmp(c, v[0], v[1]);
            },
            .fcmp => {
                const c = try self.enumWord(op_mod.FloatCond);
                const v = try self.operands(2);
                _ = try b.fcmp(c, v[0], v[1]);
            },
            .select => {
                const v = try self.operands(3);
                _ = try b.select(v[0], v[1], v[2]);
            },
            .fma => {
                const v = try self.operands(3);
                _ = try b.fma(v[0], v[1], v[2]);
            },
            .convert => {
                const x = try self.valueRef();
                _ = try self.expect(.colon);
                const t = try self.typeName();
                if (self.acceptWord("guarded")) _ = try b.guardedConvert(o, t, x) else _ = try b.convert(o, t, x);
            },
            .slot_addr => {
                const t = try self.expect(.ident);
                if (t.text.len < 2 or t.text[0] != 's') return self.fail("expected a slot, found '{s}'", .{t.text});
                const k = std.fmt.parseInt(u32, t.text[1..], 10) catch return self.fail("expected a slot, found '{s}'", .{t.text});
                _ = try b.slotAddr(k);
            },
            .symbol_addr => _ = try b.symbolAddr(try self.symbolRef()),
            .tls_addr => _ = try b.tlsAddr(try self.symbolRef()),
            .frame_addr => _ = try b.frameAddr(),
            .load => {
                const p = try self.valueRef();
                _ = try self.expect(.colon);
                const t = try self.typeName();
                if (self.acceptWord("from")) {
                    const mem = try self.typeName();
                    const sign = if (self.acceptWord("sext")) true else if (self.acceptWord("zext")) false else return self.fail("expected zext or sext", .{});
                    var flags = try self.memFlags();
                    flags.sign = sign;
                    _ = try b.loadNarrow(t, mem, p, flags);
                } else _ = try b.load(t, p, try self.memFlags());
            },
            .store => {
                const v = try self.operands(2);
                if (self.accept(.colon)) {
                    const mem = try self.typeName();
                    try b.storeNarrow(v[0], v[1], mem, try self.memFlags());
                } else try b.store(v[0], v[1], try self.memFlags());
            },
            .atomic_rmw => {
                const rmw = try self.enumWord(op_mod.Rmw);
                const v = try self.operands(2);
                _ = try b.atomicRmw(rmw, try self.enumWord(op_mod.Ordering), v[0], v[1]);
            },
            .cmpxchg => {
                const v = try self.operands(3);
                const success = try self.enumWord(op_mod.Ordering);
                _ = try b.cmpxchg(v[0], v[1], v[2], success, try self.enumWord(op_mod.Ordering));
            },
            .fence => try b.fence(try self.enumWord(op_mod.Ordering)),
            .prefetch => {
                const v = try self.operands(1);
                const write = if (self.acceptWord("write")) true else if (self.acceptWord("read")) false else return self.fail("expected read or write", .{});
                const locality = try self.enumWord(op_mod.Locality);
                const icache = if (self.acceptWord("instruction")) true else if (self.acceptWord("data")) false else return self.fail("expected data or instruction", .{});
                try b.prefetch(v[0], .{ .write = write, .locality = locality, .instruction = icache });
            },
            .mem_copy, .mem_set => {
                const v = try self.operands(3);
                const flags = try self.memFlags();
                if (flags.ordering != .plain or flags.@"volatile") return self.fail("{s} takes only an alignment", .{word.text});
                if (o == .mem_copy) try b.memCopy(v[0], v[1], v[2], flags.align_log2) else try b.memSet(v[0], v[1], v[2], flags.align_log2);
            },
            .call => {
                const callee = try self.symbolRef();
                _ = try self.expect(.lparen);
                try self.valueList(.rparen);
                _ = try self.expect(.rparen);
                if (o == .call) _ = try b.call(callee, self.scratch.items) else try b.tailCall(callee, self.scratch.items);
            },
            .call_indirect => {
                const callee = try self.valueRef();
                _ = try self.expect(.lparen);
                try self.valueList(.rparen);
                _ = try self.expect(.rparen);
                _ = try self.expect(.colon);
                const sig = try self.signature();
                if (o == .call_indirect) _ = try b.callIndirect(sig, callee, self.scratch.items) else try b.tailCallIndirect(sig, callee, self.scratch.items);
            },
            .proj => {
                const c = try self.valueRef();
                _ = try self.expect(.comma);
                const k = try self.unsigned(u32);
                if (index >= b.count() or b.insts.items(.op)[index] != .proj or b.insts.items(.a)[index] != c or b.insts.items(.b)[index] != k)
                    return self.fail("proj must follow its call, one per result in order", .{});
            },
            .br => {
                var args: std.ArrayList(u32) = .empty;
                defer args.deinit(self.gpa);
                try b.br(try self.target(&args));
            },
            .cond_br => {
                var args: std.ArrayList(u32) = .empty;
                defer args.deinit(self.gpa);
                try args.ensureTotalCapacity(self.gpa, 64);
                const c = try self.valueRef();
                _ = try self.expect(.comma);
                const then = try self.target(&args);
                _ = try self.expect(.comma);
                const then_len = then.args.len;
                const otherwise = try self.target(&args);
                try b.condBr(c, .{ .block = then.block, .args = args.items[0..then_len] }, otherwise);
            },
            .switch_ => try self.switchInst(),
            .ret => {
                try self.valueList(.newline);
                try b.ret(self.scratch.items);
            },
            .trap => {
                if (self.tok.kind == .ident) {
                    try b.trap(@backingInt(try self.enumWord(op_mod.TrapCode)));
                } else try b.trap(try self.unsigned(u32));
            },
            .unreachable_ => try b.unreachable_(),
            .intrinsic => unreachable,
        }
        if (o == .call or o == .call_indirect) b.setCallFlags(index, .{
            .no_inline = self.acceptWord("no_inline"),
            .may_tail = self.acceptWord("may_tail"),
        });
    }

    fn fact(self: *Parser) Error!fact_mod.Fact {
        const word = try self.expect(.ident);
        _ = try self.expect(.lparen);
        var x: fact_mod.Fact = undefined;
        if (std.mem.eql(u8, word.text, "range")) {
            x = .range(0, 0);
        } else if (std.mem.eql(u8, word.text, "mem")) {
            x = .mem(.slot, 0, 0, 0);
            if (self.tok.kind == .symbol) {
                x.object = .data;
                x.id = try self.symbolRef();
            } else {
                const t = try self.expect(.ident);
                if (t.text.len < 2 or (t.text[0] != 's' and t.text[0] != 'p')) return self.fail("expected s<n>, p<n> or a symbol, found '{s}'", .{t.text});
                x.object = if (t.text[0] == 's') .slot else .param;
                x.id = std.fmt.parseInt(u32, t.text[1..], 10) catch return self.fail("expected s<n>, p<n> or a symbol, found '{s}'", .{t.text});
            }
            _ = try self.expect(.comma);
        } else return self.fail("unknown fact '{s}'", .{word.text});
        x.lo = try self.unsigned(u64);
        _ = try self.expect(.comma);
        x.hi = try self.unsigned(u64);
        _ = try self.expect(.rparen);
        return x;
    }

    fn switchInst(self: *Parser) (Error || builder_mod.Error)!void {
        const b = &self.b;
        const x = try self.valueRef();
        const t = b.typeOf(x);
        _ = try self.expect(.comma);
        var args: std.ArrayList(u32) = .empty;
        defer args.deinit(self.gpa);
        const Raw = struct { value: u64, block: u32, start: usize, len: usize };
        var raws: std.ArrayList(Raw) = .empty;
        defer raws.deinit(self.gpa);
        const default = try self.target(&args);
        const default_len = default.args.len;
        _ = try self.expect(.comma);
        _ = try self.expect(.lbracket);
        while (self.tok.kind != .rbracket) {
            if (raws.items.len != 0) _ = try self.expect(.comma);
            const v = try self.signed();
            if (v < 0 and t == null) return self.fail("a negative case needs the scrutinee's type", .{});
            const mask = if (t) |ty| ty.mask() else std.math.maxInt(u64);
            const bits: u64 = @truncate(@as(u128, @bitCast(v)));
            _ = try self.expect(.colon);
            const start = args.items.len;
            const tgt = try self.target(&args);
            try raws.append(self.gpa, .{ .value = bits & mask, .block = tgt.block, .start = start, .len = tgt.args.len });
        }
        _ = try self.expect(.rbracket);
        var cases = try self.gpa.alloc(builder_mod.Case, raws.items.len);
        defer self.gpa.free(cases);
        for (raws.items, 0..) |r, k| cases[k] = .{ .value = r.value, .target = .{ .block = r.block, .args = args.items[r.start..][0..r.len] } };
        try b.switch_(x, .{ .block = default.block, .args = args.items[0..default_len] }, cases);
    }

    fn body(self: *Parser, sig: module_mod.SigId) Error!function_mod.Function {
        _ = try self.expect(.lbrace);
        self.values.clearRetainingCapacity();
        self.blocks.clearRetainingCapacity();
        const block_count = try self.scanBody();
        const b = &self.b;
        b.begin(self.m, sig);
        for (0..block_count) |_| _ = b.block() catch |err| return self.builderError(err);
        var index: u32 = 0;
        var started: u32 = 0;
        while (true) {
            self.skipNewlines();
            if (self.tok.kind == .rbrace) break;
            if (self.acceptWord("slot")) {
                _ = try self.expect(.ident);
                const size = try self.unsigned(u32);
                try self.expectWord("align");
                _ = b.slot(size, try self.alignLog2()) catch |err| return self.builderError(err);
                try self.endLine();
                continue;
            }
            if (self.tok.kind == .ident and self.labelFollows()) {
                if (started >= block_count or self.blocks.get(self.tok.text) != started) return self.fail("block '{s}' is out of order", .{self.tok.text});
                _ = self.advance();
                const cold = self.acceptWord("cold");
                _ = try self.expect(.colon);
                b.start(started) catch |err| return self.builderError(err);
                if (cold) b.markCold(started);
                started += 1;
                try self.endLine();
                continue;
            }
            self.instruction(index) catch |err| return self.builderError(err);
            index += 1;
            if (b.count() < index) return self.fail("instruction numbering: the text names {d} instructions where the function has {d}", .{ index, b.count() });
            if (self.accept(.bang)) b.fact(index - 1, try self.fact()) catch |err| return self.builderError(err);
            try self.endLine();
        }
        if (b.count() != index) return self.fail("a call's results must be followed by one proj line each", .{});
        _ = try self.expect(.rbrace);
        return b.finish() catch |err| switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            else => self.builderError(err),
        };
    }

    fn lift(self: *Parser, err: anyerror) Error {
        return self.builderError(err);
    }

    fn builderError(self: *Parser, err: anyerror) Error {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        if (err == error.Parse) return error.Parse;
        return self.fail("{s}", .{@errorName(err)});
    }
};

pub fn module(gpa: Allocator, text: []const u8, m: *Module, diag: *Diagnostic) Error!void {
    var p: Parser = .{ .gpa = gpa, .m = m, .diag = diag, .lex = .{ .text = text }, .tok = undefined, .b = Builder.init(gpa) };
    defer p.deinit();
    p.tok = p.lex.next();
    try p.collectDeclarations();
    p.seek(.{ .text = text });
    while (true) {
        p.skipNewlines();
        if (p.tok.kind == .eof) return;
        try p.defineItem();
    }
}
