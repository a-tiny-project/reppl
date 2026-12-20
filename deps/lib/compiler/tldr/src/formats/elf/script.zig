const std = @import("std");
const root = @import("../../root.zig");
const output_section = @import("section.zig");

const Allocator = std.mem.Allocator;
const model = root.model;
const OutputSectionKind = output_section.OutputSectionKind;

pub const Placement = union(enum) {
    in_place,
    insert_before: []const u8,
    insert_after: []const u8,
};

pub const SectionRule = struct {
    output_name: []const u8,
    pad_bytes: u64 = 0,
    input_patterns: []const []const u8 = &.{},
    placement: Placement = .in_place,

    pub fn matchBucket(self: SectionRule, section_name: []const u8) usize {
        for (self.input_patterns, 0..) |pattern, index| {
            if (matchesPattern(pattern, section_name)) return index;
        }
        return self.input_patterns.len;
    }
};

pub const LayoutScript = struct {
    rules: []const SectionRule,

    pub fn findRule(self: LayoutScript, output_name: []const u8) ?SectionRule {
        for (self.rules) |rule| {
            if (std.mem.eql(u8, rule.output_name, output_name)) return rule;
        }
        return null;
    }

    pub fn hasCustomSections(self: LayoutScript) bool {
        for (self.rules) |rule| {
            if (fixedKindByName(rule.output_name) == null) return true;
        }
        return false;
    }

    pub fn hasOrderingRules(self: LayoutScript) bool {
        for (self.rules) |rule| {
            if (rule.input_patterns.len != 0) return true;
        }
        return false;
    }
};

pub fn fixedKindByName(name: []const u8) ?OutputSectionKind {
    inline for (std.meta.tags(OutputSectionKind)) |kind| {
        if (std.mem.eql(u8, kind.name(), name)) return kind;
    }
    return null;
}

pub fn parse(allocator: Allocator, text: []const u8) model.Error!LayoutScript {
    var parser: Parser = .{ .text = text };
    var rules: std.ArrayListUnmanaged(SectionRule) = .empty;
    errdefer {
        for (rules.items) |rule| allocator.free(rule.input_patterns);
        rules.deinit(allocator);
    }

    try parser.skipIgnored();
    if (parser.atEnd()) return error.InvalidLinkerScript;

    while (!parser.atEnd()) {
        const keyword = try parser.readWord();
        if (!std.mem.eql(u8, keyword, "SECTIONS")) return error.UnsupportedLinkerScript;
        try parser.expectChar('{');

        const block_start = rules.items.len;
        while (true) {
            try parser.skipIgnored();
            if (parser.consumeChar('}')) break;
            if (parser.atEnd()) return error.InvalidLinkerScript;
            const rule = try parser.parseSectionRule(allocator);
            for (rules.items) |existing| {
                if (std.mem.eql(u8, existing.output_name, rule.output_name)) {
                    allocator.free(rule.input_patterns);
                    return error.UnsupportedLinkerScript;
                }
            }
            try rules.append(allocator, rule);
        }

        try parser.skipIgnored();
        var placement: Placement = .in_place;
        if (parser.peekWord("INSERT")) {
            _ = try parser.readWord();
            const direction = try parser.readWord();
            const anchor = try parser.readSectionName();
            if (std.mem.eql(u8, direction, "BEFORE")) {
                placement = .{ .insert_before = anchor };
            } else if (std.mem.eql(u8, direction, "AFTER")) {
                placement = .{ .insert_after = anchor };
            } else {
                return error.InvalidLinkerScript;
            }
            try parser.expectChar(';');
        } else {
            _ = parser.consumeChar(';');
        }

        for (rules.items[block_start..]) |*rule| {
            rule.placement = placement;
        }
        try parser.skipIgnored();
    }

    if (rules.items.len == 0) return error.InvalidLinkerScript;
    const owned = try rules.toOwnedSlice(allocator);
    try validateRules(owned);
    return .{ .rules = owned };
}

fn validateRules(rules: []const SectionRule) model.Error!void {
    for (rules, 0..) |rule, index| {
        const is_fixed = fixedKindByName(rule.output_name) != null;
        if (!is_fixed and rule.input_patterns.len != 0) return error.UnsupportedLinkerScript;

        switch (rule.placement) {
            .in_place => {
                if (!is_fixed) return error.UnsupportedLinkerScript;
            },
            .insert_before, .insert_after => |anchor| {
                const anchor_fixed = fixedKindByName(anchor) != null;
                var anchor_prior = false;
                for (rules[0..index]) |prior| {
                    if (std.mem.eql(u8, prior.output_name, anchor)) {
                        anchor_prior = true;
                        break;
                    }
                }
                if (!anchor_fixed and !anchor_prior) return error.UnsupportedLinkerScript;

                if (is_fixed and anchor_prior) {
                    const expected_valid = switch (rule.placement) {
                        .insert_after => blk: {
                            for (rules[0..index]) |prior| {
                                if (!std.mem.eql(u8, prior.output_name, anchor)) continue;
                                break :blk switch (prior.placement) {
                                    .insert_before => |target| std.mem.eql(u8, target, rule.output_name),
                                    else => false,
                                };
                            }
                            break :blk false;
                        },
                        .insert_before => blk: {
                            for (rules[0..index]) |prior| {
                                if (!std.mem.eql(u8, prior.output_name, anchor)) continue;
                                break :blk switch (prior.placement) {
                                    .insert_after => |target| std.mem.eql(u8, target, rule.output_name),
                                    else => false,
                                };
                            }
                            break :blk false;
                        },
                        .in_place => true,
                    };
                    if (!expected_valid) return error.UnsupportedLinkerScript;
                } else if (is_fixed) {
                    return error.UnsupportedLinkerScript;
                }
            },
        }
    }
}

const Parser = struct {
    text: []const u8,
    index: usize = 0,

    fn atEnd(self: Parser) bool {
        return self.index >= self.text.len;
    }

    fn skipIgnored(self: *Parser) model.Error!void {
        while (self.index < self.text.len) {
            const c = self.text[self.index];
            if (std.ascii.isWhitespace(c)) {
                self.index += 1;
                continue;
            }
            if (c == '/' and self.index + 1 < self.text.len and self.text[self.index + 1] == '*') {
                self.index += 2;
                const end = std.mem.indexOfPos(u8, self.text, self.index, "*/") orelse
                    return error.InvalidLinkerScript;
                self.index = end + 2;
                continue;
            }
            break;
        }
    }

    fn consumeChar(self: *Parser, expected: u8) bool {
        if (self.index < self.text.len and self.text[self.index] == expected) {
            self.index += 1;
            return true;
        }
        return false;
    }

    fn expectChar(self: *Parser, expected: u8) model.Error!void {
        try self.skipIgnored();
        if (!self.consumeChar(expected)) return error.InvalidLinkerScript;
    }

    fn peekWord(self: Parser, word: []const u8) bool {
        if (self.index + word.len > self.text.len) return false;
        if (!std.mem.eql(u8, self.text[self.index..][0..word.len], word)) return false;
        if (self.index + word.len == self.text.len) return true;
        const next = self.text[self.index + word.len];
        return !isWordChar(next);
    }

    fn readWord(self: *Parser) model.Error![]const u8 {
        try self.skipIgnored();
        const start = self.index;
        while (self.index < self.text.len and isWordChar(self.text[self.index])) {
            self.index += 1;
        }
        if (self.index == start) return error.InvalidLinkerScript;
        return self.text[start..self.index];
    }

    fn readSectionName(self: *Parser) model.Error![]const u8 {
        try self.skipIgnored();
        const start = self.index;
        while (self.index < self.text.len and isSectionNameChar(self.text[self.index])) {
            self.index += 1;
        }
        if (self.index == start) return error.InvalidLinkerScript;
        return self.text[start..self.index];
    }

    fn parseSectionRule(self: *Parser, allocator: Allocator) model.Error!SectionRule {
        const output_name = try self.readSectionName();
        if (std.mem.eql(u8, output_name, ".")) return error.UnsupportedLinkerScript;
        try self.expectChar(':');
        try self.expectChar('{');

        var pad_bytes: u64 = 0;
        var patterns: std.ArrayListUnmanaged([]const u8) = .empty;
        errdefer patterns.deinit(allocator);

        while (true) {
            try self.skipIgnored();
            if (self.consumeChar('}')) break;
            if (self.atEnd()) return error.InvalidLinkerScript;

            if (self.text[self.index] == '.') {
                self.index += 1;
                try self.skipIgnored();
                if (self.index + 1 < self.text.len and self.text[self.index] == '+' and self.text[self.index + 1] == '=') {
                    self.index += 2;
                    const amount = try self.readUnsignedInt();
                    pad_bytes = std.math.add(u64, pad_bytes, amount) catch return error.SectionLayoutOverflow;
                    try self.expectChar(';');
                    continue;
                }
                return error.UnsupportedLinkerScript;
            }

            if (self.peekWord("KEEP")) {
                _ = try self.readWord();
                try self.expectChar('(');
                try self.parseWildcardInput(allocator, &patterns);
                try self.expectChar(')');
                _ = self.consumeChar(';');
                continue;
            }

            if (self.text[self.index] == '*') {
                try self.parseWildcardInput(allocator, &patterns);
                _ = self.consumeChar(';');
                continue;
            }

            return error.UnsupportedLinkerScript;
        }

        try self.skipIgnored();
        if (!self.atEnd() and self.text[self.index] == '>') return error.UnsupportedLinkerScript;
        _ = self.consumeChar(';');

        return .{
            .output_name = output_name,
            .pad_bytes = pad_bytes,
            .input_patterns = try patterns.toOwnedSlice(allocator),
        };
    }

    fn parseWildcardInput(
        self: *Parser,
        allocator: Allocator,
        patterns: *std.ArrayListUnmanaged([]const u8),
    ) model.Error!void {
        try self.expectChar('*');
        try self.expectChar('(');
        var found: usize = 0;
        while (true) {
            try self.skipIgnored();
            if (self.consumeChar(')')) break;
            if (self.atEnd()) return error.InvalidLinkerScript;
            const pattern = try self.readPattern();
            try validatePattern(pattern);
            try patterns.append(allocator, pattern);
            found += 1;
        }
        if (found == 0) return error.InvalidLinkerScript;
    }

    fn readPattern(self: *Parser) model.Error![]const u8 {
        try self.skipIgnored();
        const start = self.index;
        while (self.index < self.text.len) {
            const c = self.text[self.index];
            if (std.ascii.isWhitespace(c) or c == ')' or c == '(' or c == '{' or c == '}' or c == ';') break;
            self.index += 1;
        }
        if (self.index == start) return error.InvalidLinkerScript;
        return self.text[start..self.index];
    }

    fn readUnsignedInt(self: *Parser) model.Error!u64 {
        try self.skipIgnored();
        const start = self.index;
        while (self.index < self.text.len and (std.ascii.isAlphanumeric(self.text[self.index]) or self.text[self.index] == '_')) {
            self.index += 1;
        }
        if (self.index == start) return error.InvalidLinkerScript;
        const token = self.text[start..self.index];
        if (std.mem.startsWith(u8, token, "0x") or std.mem.startsWith(u8, token, "0X")) {
            return std.fmt.parseInt(u64, token[2..], 16) catch return error.InvalidLinkerScript;
        }
        return std.fmt.parseInt(u64, token, 10) catch return error.InvalidLinkerScript;
    }
};

fn isWordChar(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_';
}

fn isSectionNameChar(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '.' or c == '_' or c == '-';
}

fn validatePattern(pattern: []const u8) model.Error!void {
    var i: usize = 0;
    while (i < pattern.len) : (i += 1) {
        if (pattern[i] != '[') continue;
        var j = i + 1;
        if (j < pattern.len and (pattern[j] == '^' or pattern[j] == '!')) j += 1;
        if (j >= pattern.len) return error.InvalidLinkerScript;
        if (pattern[j] == ']') j += 1;
        while (j < pattern.len and pattern[j] != ']') : (j += 1) {}
        if (j >= pattern.len) return error.InvalidLinkerScript;
        i = j;
    }
}

const CharClassMatch = struct {
    matched: bool,
    consumed: usize,
};

fn matchCharClass(pattern: []const u8, value: u8) ?CharClassMatch {
    std.debug.assert(pattern.len > 0 and pattern[0] == '[');
    var idx: usize = 1;
    var negated = false;
    if (idx < pattern.len and (pattern[idx] == '^' or pattern[idx] == '!')) {
        negated = true;
        idx += 1;
    }
    var matched = false;
    var first = true;
    while (idx < pattern.len) {
        if (pattern[idx] == ']' and !first) {
            return .{
                .matched = if (negated) !matched else matched,
                .consumed = idx + 1,
            };
        }
        first = false;
        const lo = pattern[idx];
        if (idx + 2 < pattern.len and pattern[idx + 1] == '-' and pattern[idx + 2] != ']') {
            const hi = pattern[idx + 2];
            if (value >= lo and value <= hi) matched = true;
            idx += 3;
        } else {
            if (value == lo) matched = true;
            idx += 1;
        }
    }
    return null;
}

pub fn matchesPattern(pattern: []const u8, text: []const u8) bool {
    var pi: usize = 0;
    var ti: usize = 0;
    var star_pi: ?usize = null;
    var star_ti: usize = 0;

    while (ti < text.len) {
        if (pi < pattern.len and pattern[pi] == '*') {
            star_pi = pi;
            pi += 1;
            star_ti = ti;
        } else if (pi < pattern.len and pattern[pi] == '?') {
            pi += 1;
            ti += 1;
        } else if (pi < pattern.len and pattern[pi] == '[') {
            const class = matchCharClass(pattern[pi..], text[ti]) orelse return false;
            if (class.matched) {
                pi += class.consumed;
                ti += 1;
            } else if (star_pi) |sp| {
                pi = sp + 1;
                star_ti += 1;
                ti = star_ti;
            } else {
                return false;
            }
        } else if (pi < pattern.len and pattern[pi] == text[ti]) {
            pi += 1;
            ti += 1;
        } else if (star_pi) |sp| {
            pi = sp + 1;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while (pi < pattern.len and pattern[pi] == '*') pi += 1;
    return pi == pattern.len;
}
