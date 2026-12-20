const std = @import("std");
const binary = @import("binary.zig");
const description = @import("description.zig");

pub const Kind = description.Kind;
pub const Relocation = description.Relocation;

pub const Error = error{
    RelocationOverflow,
};

pub const PatchError = Error || error{RelocationMisaligned};

pub const PatchWindow = struct {
    start: u64,
    end: u64,
};

pub const Anchor = struct {
    offset: u64,
    length: u64,
};

pub const WindowError = error{
    ArithmeticOverflow,
    InvalidRelocation,
};

pub const ValueError = Error || error{
    InvalidRelocation,
};

pub const ExpectedValue = union(enum) {
    bits64: u64,
    unsigned32: u32,
    signed32: i32,
};

pub fn encode(kind: Kind, place: u64, target: u64, addend: i64) Error![8]u8 {
    var bytes: [8]u8 = @splat(0);
    switch (kind) {
        .abs64 => std.mem.writeInt(u64, &bytes, try abs64(target, addend), .little),
        .x86_64_pc32, .x86_64_branch32 => std.mem.writeInt(i32, bytes[0..4], try pc32(place, target, addend), .little),
        .site, .branch => unreachable,
    }
    return bytes;
}

pub fn patch(entry: Relocation, original: []const u8, place: u64, target: u64) PatchError![8]u8 {
    const site = entry.site orelse return encode(entry.kind, place, target, entry.addend);
    var bytes: [8]u8 = @splat(0);
    const width = entry.width();
    @memcpy(bytes[0..width], original[0..width]);
    site.apply(bytes[0..width], target +% @as(u64, @bitCast(entry.addend)), place) catch |err| return switch (err) {
        error.RelocationOutOfRange => error.RelocationOverflow,
        error.RelocationMisaligned => error.RelocationMisaligned,
    };
    return bytes;
}

pub fn abs64(target: i128, addend: i128) Error!u64 {
    return field64(target + addend);
}

pub fn pc32(place: i128, target: i128, addend: i128) Error!i32 {
    return signed32(target + addend - place);
}

pub fn field64(value: i128) Error!u64 {
    if (value < std.math.minInt(i64) or value > std.math.maxInt(u64)) return error.RelocationOverflow;
    if (value < 0) return @bitCast(@as(i64, @intCast(value)));
    return @intCast(value);
}

pub fn unsigned64(value: i128) Error!u64 {
    if (value < 0 or value > std.math.maxInt(u64)) return error.RelocationOverflow;
    return @intCast(value);
}

pub fn unsigned32(value: i128) Error!u32 {
    if (value < 0 or value > std.math.maxInt(u32)) return error.RelocationOverflow;
    return @intCast(value);
}

pub fn signed32(value: i128) Error!i32 {
    return std.math.cast(i32, value) orelse error.RelocationOverflow;
}

pub fn longestAnchor(
    section_size: u64,
    count: usize,
    context: anytype,
    comptime patchAtFn: fn (@TypeOf(context), usize) WindowError!PatchWindow,
) WindowError!Anchor {
    var result = Anchor{ .offset = 0, .length = 0 };
    var cursor: u64 = 0;
    for (0..count) |index| {
        const window = try patchAtFn(context, index);
        if (window.start < cursor) return error.InvalidRelocation;
        if (window.start - cursor > result.length) {
            result = .{
                .offset = cursor,
                .length = window.start - cursor,
            };
        }
        cursor = window.end;
    }
    if (section_size - cursor > result.length) {
        result = .{
            .offset = cursor,
            .length = section_size - cursor,
        };
    }
    return result;
}

pub fn maskedEqual(
    source: []const u8,
    final: []const u8,
    count: usize,
    context: anytype,
    comptime patchAtFn: fn (@TypeOf(context), usize) WindowError!PatchWindow,
    work: *u64,
) WindowError!bool {
    var cursor: u64 = 0;
    for (0..count) |index| {
        const window = try patchAtFn(context, index);
        const start: usize = @intCast(cursor);
        const end: usize = @intCast(window.start);
        work.* += end - start;
        if (!std.mem.eql(u8, source[start..end], final[start..end])) {
            return false;
        }
        cursor = window.end;
    }
    const start: usize = @intCast(cursor);
    work.* += source.len - start;
    return std.mem.eql(u8, source[start..], final[start..]);
}

pub const x86_64 = struct {
    pub const r_64: u32 = @backingInt(std.elf.R_X86_64.@"64");
    pub const r_pc32: u32 = @backingInt(std.elf.R_X86_64.PC32);
    pub const r_plt32: u32 = @backingInt(std.elf.R_X86_64.PLT32);
    pub const r_gotpcrel: u32 = @backingInt(std.elf.R_X86_64.GOTPCREL);
    pub const r_32: u32 = @backingInt(std.elf.R_X86_64.@"32");
    pub const r_32s: u32 = @backingInt(std.elf.R_X86_64.@"32S");
    pub const r_gotpcrelx: u32 = @backingInt(std.elf.R_X86_64.GOTPCRELX);
    pub const r_rex_gotpcrelx: u32 = @backingInt(std.elf.R_X86_64.REX_GOTPCRELX);

    pub const Form = enum {
        standard,
        got_immediate,
    };

    pub const GotRewrite = union(enum) {
        address,
        branch: u8,
        immediate: u8,
    };

    pub fn width(relocation_type: u32) u8 {
        return switch (relocation_type) {
            @backingInt(std.elf.R_X86_64.@"64"),
            @backingInt(std.elf.R_X86_64.PC64),
            @backingInt(std.elf.R_X86_64.SIZE64),
            @backingInt(std.elf.R_X86_64.TPOFF64),
            @backingInt(std.elf.R_X86_64.DTPOFF64),
            => 8,
            @backingInt(std.elf.R_X86_64.@"16"),
            @backingInt(std.elf.R_X86_64.PC16),
            => 2,
            @backingInt(std.elf.R_X86_64.@"8"),
            @backingInt(std.elf.R_X86_64.PC8),
            => 1,
            else => 4,
        };
    }

    pub fn field(relocation_type: u32, value: i128) Error!u64 {
        const bits: u64 = @truncate(@as(u128, @bitCast(value)));
        const signed: i64 = @bitCast(bits);
        const bounds: [2]i64 = switch (relocation_type) {
            @backingInt(std.elf.R_X86_64.@"64"),
            @backingInt(std.elf.R_X86_64.PC64),
            @backingInt(std.elf.R_X86_64.SIZE64),
            @backingInt(std.elf.R_X86_64.TPOFF64),
            @backingInt(std.elf.R_X86_64.DTPOFF64),
            => return bits,
            @backingInt(std.elf.R_X86_64.@"32") => .{ 0, std.math.maxInt(u32) },
            @backingInt(std.elf.R_X86_64.@"16") => .{ std.math.minInt(i16), std.math.maxInt(u16) },
            @backingInt(std.elf.R_X86_64.PC16) => .{ std.math.minInt(i16), std.math.maxInt(i16) },
            @backingInt(std.elf.R_X86_64.@"8") => .{ std.math.minInt(i8), std.math.maxInt(u8) },
            @backingInt(std.elf.R_X86_64.PC8) => .{ std.math.minInt(i8), std.math.maxInt(i8) },
            else => .{ std.math.minInt(i32), std.math.maxInt(i32) },
        };
        if (signed < bounds[0] or signed > bounds[1]) return error.RelocationOverflow;
        return bits;
    }

    pub fn write(image: []u8, offset: usize, relocation_type: u32, bits: u64) void {
        const size = width(relocation_type);
        var bytes: [8]u8 = undefined;
        std.mem.writeInt(u64, &bytes, bits, .little);
        @memcpy(image[offset..][0..size], bytes[0..size]);
    }

    pub fn classifyGotRewrite(
        bytes: []const u8,
        executable: bool,
        place: usize,
        relocation_type: u32,
        addend: i64,
    ) ?GotRewrite {
        if (addend != -4) return null;
        if (place > bytes.len or bytes.len - place < 4) return null;
        if (relocation_type == r_gotpcrel) {
            return if (executable and isGotLoad(bytes, place, relocation_type)) .address else null;
        }
        if (isGotLoad(bytes, place, relocation_type)) return .address;
        if (gotIndirectBranch(bytes, place, relocation_type)) |opcode| return .{ .branch = opcode };
        if (gotBinaryOperation(bytes, place, relocation_type)) |operation| return .{ .immediate = operation };
        return null;
    }

    pub fn applyGotRewrite(bytes: []u8, place: usize, rewrite: GotRewrite) void {
        switch (rewrite) {
            .address => bytes[place - 2] = 0x8d,
            .branch => |opcode| {
                bytes[place - 2] = 0x67;
                bytes[place - 1] = opcode;
            },
            .immediate => |operation| {
                const reg = (bytes[place - 1] >> 3) & 0x7;
                const high_reg = (bytes[place - 3] >> 2) & 0x1;
                bytes[place - 3] = 0x48 | high_reg;
                bytes[place - 2] = 0x81;
                bytes[place - 1] = 0xc0 | (operation << 3) | reg;
            },
        }
    }

    pub fn verifyRexGotRelaxation(source_prefix: []const u8, final_prefix: []const u8, addend: i64) error{InvalidRelocation}!Form {
        std.debug.assert(source_prefix.len == 3 and final_prefix.len == 3);
        if (source_prefix[1] == 0x8b and
            final_prefix[1] == 0x8d and
            source_prefix[0] == final_prefix[0] and
            source_prefix[2] == final_prefix[2])
        {
            return .standard;
        }
        if (addend != -4 or
            source_prefix[0] & 0xf9 != 0x48 or
            !isRipRelativeMemoryOperand(source_prefix[2]) or
            final_prefix[0] != (0x48 | ((source_prefix[0] >> 2) & 1)) or
            final_prefix[1] != 0x81)
        {
            return error.InvalidRelocation;
        }
        const operation: u8 = switch (source_prefix[1]) {
            0x03 => 0,
            0x3b => 7,
            else => return error.InvalidRelocation,
        };
        const register = (source_prefix[2] >> 3) & 7;
        const expected_modrm = 0xc0 | (operation << 3) | register;
        if (final_prefix[2] != expected_modrm) return error.InvalidRelocation;
        return .got_immediate;
    }

    pub fn patchWindow(kind: u32, relative: u64, section_size: u64) WindowError!PatchWindow {
        const size: u64 = switch (kind) {
            r_64 => 8,
            r_pc32, r_plt32, r_32, r_32s, r_rex_gotpcrelx => 4,
            else => return error.InvalidRelocation,
        };
        const start = if (kind == r_rex_gotpcrelx) blk: {
            if (relative < 3) return error.InvalidRelocation;
            break :blk relative - 3;
        } else relative;
        const end = std.math.add(u64, relative, size) catch return error.ArithmeticOverflow;
        if (end > section_size) return error.InvalidRelocation;
        return .{ .start = start, .end = end };
    }

    pub fn expectedValue(
        kind: u32,
        form: Form,
        place: u64,
        symbol: u64,
        addend: i64,
    ) ValueError!ExpectedValue {
        if (form == .got_immediate) {
            return .{ .signed32 = try signed32(@as(i128, symbol) + addend + 4) };
        }
        const value: i128 = switch (kind) {
            r_64, r_32, r_32s => @as(i128, symbol) + addend,
            r_pc32, r_plt32, r_rex_gotpcrelx => @as(i128, symbol) + addend - place,
            else => return error.InvalidRelocation,
        };
        return switch (kind) {
            r_64 => .{ .bits64 = try unsigned64(value) },
            r_32 => .{ .unsigned32 = try unsigned32(value) },
            r_32s, r_pc32, r_plt32, r_rex_gotpcrelx => .{ .signed32 = try signed32(value) },
            else => error.InvalidRelocation,
        };
    }

    pub fn decodeTarget(
        bytes: []const u8,
        offset: u64,
        place: u64,
        kind: u32,
        addend: i64,
        form: Form,
    ) (binary.Error || ValueError)!u64 {
        if (form == .got_immediate) {
            const actual = try binary.readI32(bytes, offset);
            return unsigned64(@as(i128, actual) - addend - 4);
        }
        const value: i128 = switch (kind) {
            r_64 => try binary.read64(bytes, offset),
            r_32 => try binary.read32(bytes, offset),
            r_32s => try binary.readI32(bytes, offset),
            r_pc32, r_plt32, r_rex_gotpcrelx => @as(i128, place) + try binary.readI32(bytes, offset),
            else => return error.InvalidRelocation,
        };
        return unsigned64(value - addend);
    }

    pub fn isRexPrefix(byte: u8) bool {
        return byte >= 0x40 and byte <= 0x4f;
    }

    pub fn isRipRelativeMemoryOperand(modrm: u8) bool {
        return (modrm & 0xc7) == 0x05;
    }

    fn isGotLoad(bytes: []const u8, place: usize, relocation_type: u32) bool {
        if (place < 2) return false;
        if (relocation_type == r_rex_gotpcrelx) {
            if (place < 3 or !isRexPrefix(bytes[place - 3])) return false;
        }
        if (bytes[place - 2] != 0x8b) return false;
        return isRipRelativeMemoryOperand(bytes[place - 1]);
    }

    fn gotIndirectBranch(bytes: []const u8, place: usize, relocation_type: u32) ?u8 {
        if (relocation_type == r_rex_gotpcrelx) return null;
        if (place < 2) return null;
        if (bytes[place - 2] != 0xff) return null;
        const modrm = bytes[place - 1];
        if (!isRipRelativeMemoryOperand(modrm)) return null;
        return switch ((modrm >> 3) & 0x7) {
            2 => 0xe8,
            4 => 0xe9,
            else => null,
        };
    }

    fn gotBinaryOperation(bytes: []const u8, place: usize, relocation_type: u32) ?u8 {
        if (relocation_type != r_rex_gotpcrelx) return null;
        if (place < 3) return null;
        const rex = bytes[place - 3];
        if (!isRexPrefix(rex) or (rex & 0x08) == 0) return null;
        const operation: u8 = switch (bytes[place - 2]) {
            0x03 => 0,
            0x0b => 1,
            0x13 => 2,
            0x1b => 3,
            0x23 => 4,
            0x2b => 5,
            0x33 => 6,
            0x3b => 7,
            else => return null,
        };
        if (!isRipRelativeMemoryOperand(bytes[place - 1])) return null;
        return operation;
    }
};

pub const coff_amd64 = struct {
    pub const addr64: u16 = 0x0001;
    pub const addr32: u16 = 0x0002;
    pub const addr32nb: u16 = 0x0003;
    pub const rel32: u16 = 0x0004;
    pub const rel32_1: u16 = 0x0005;
    pub const rel32_2: u16 = 0x0006;
    pub const rel32_3: u16 = 0x0007;
    pub const rel32_4: u16 = 0x0008;
    pub const rel32_5: u16 = 0x0009;

    pub fn width(kind: u16) ?u8 {
        return switch (kind) {
            addr64 => 8,
            addr32, addr32nb, rel32, rel32_1, rel32_2, rel32_3, rel32_4, rel32_5 => 4,
            else => null,
        };
    }

    pub fn relativeBias(kind: u16) ?u8 {
        return switch (kind) {
            rel32 => 0,
            rel32_1 => 1,
            rel32_2 => 2,
            rel32_3 => 3,
            rel32_4 => 4,
            rel32_5 => 5,
            else => null,
        };
    }

    pub fn patchWindow(kind: u16, virtual_address: u64, section_size: u64) WindowError!PatchWindow {
        const size: u64 = width(kind) orelse return error.InvalidRelocation;
        const end = std.math.add(u64, virtual_address, size) catch return error.ArithmeticOverflow;
        if (end > section_size) return error.InvalidRelocation;
        return .{ .start = virtual_address, .end = end };
    }

    pub fn readAddend(bytes: []const u8, offset: u64, kind: u16) (binary.Error || error{InvalidRelocation})!i64 {
        return switch (kind) {
            addr64 => @bitCast(try binary.read64(bytes, offset)),
            addr32, addr32nb => try binary.read32(bytes, offset),
            rel32, rel32_1, rel32_2, rel32_3, rel32_4, rel32_5 => try binary.readI32(bytes, offset),
            else => error.InvalidRelocation,
        };
    }

    pub fn expectedValue(
        kind: u16,
        place: u64,
        image_base: u64,
        symbol: u64,
        addend: i64,
    ) ValueError!ExpectedValue {
        const value: i128 = switch (kind) {
            addr64, addr32 => @as(i128, symbol) + addend,
            addr32nb => @as(i128, symbol) + addend - image_base,
            rel32, rel32_1, rel32_2, rel32_3, rel32_4, rel32_5 => @as(i128, symbol) + addend - place - 4 - relativeBias(kind).?,
            else => return error.InvalidRelocation,
        };
        return switch (kind) {
            addr64 => .{ .bits64 = try unsigned64(value) },
            addr32, addr32nb => .{ .unsigned32 = try unsigned32(value) },
            rel32, rel32_1, rel32_2, rel32_3, rel32_4, rel32_5 => .{ .signed32 = try signed32(value) },
            else => error.InvalidRelocation,
        };
    }

    pub fn decodeTarget(
        bytes: []const u8,
        offset: u64,
        place: u64,
        image_base: u64,
        kind: u16,
        addend: i64,
    ) (binary.Error || ValueError)!u64 {
        const value: i128 = switch (kind) {
            addr64 => try binary.read64(bytes, offset),
            addr32 => try binary.read32(bytes, offset),
            addr32nb => @as(i128, image_base) + try binary.read32(bytes, offset),
            rel32, rel32_1, rel32_2, rel32_3, rel32_4, rel32_5 => @as(i128, place) + 4 + relativeBias(kind).? + try binary.readI32(bytes, offset),
            else => return error.InvalidRelocation,
        };
        return unsigned64(value - addend);
    }
};

pub const aarch64 = struct {
    pub const r_none: u32 = @backingInt(std.elf.R_AARCH64.NONE);
    pub const r_abs64: u32 = @backingInt(std.elf.R_AARCH64.ABS64);
    pub const r_adr_prel_pg_hi21: u32 = @backingInt(std.elf.R_AARCH64.ADR_PREL_PG_HI21);
    pub const r_adr_prel_pg_hi21_nc: u32 = @backingInt(std.elf.R_AARCH64.ADR_PREL_PG_HI21_NC);
    pub const r_add_abs_lo12_nc: u32 = @backingInt(std.elf.R_AARCH64.ADD_ABS_LO12_NC);
    pub const r_ldst8_abs_lo12_nc: u32 = @backingInt(std.elf.R_AARCH64.LDST8_ABS_LO12_NC);
    pub const r_ldst16_abs_lo12_nc: u32 = @backingInt(std.elf.R_AARCH64.LDST16_ABS_LO12_NC);
    pub const r_ldst32_abs_lo12_nc: u32 = @backingInt(std.elf.R_AARCH64.LDST32_ABS_LO12_NC);
    pub const r_ldst64_abs_lo12_nc: u32 = @backingInt(std.elf.R_AARCH64.LDST64_ABS_LO12_NC);
    pub const r_ldst128_abs_lo12_nc: u32 = @backingInt(std.elf.R_AARCH64.LDST128_ABS_LO12_NC);
    pub const r_jump26: u32 = @backingInt(std.elf.R_AARCH64.JUMP26);
    pub const r_call26: u32 = @backingInt(std.elf.R_AARCH64.CALL26);
    pub const r_glob_dat: u32 = @backingInt(std.elf.R_AARCH64.GLOB_DAT);
    pub const r_jump_slot: u32 = @backingInt(std.elf.R_AARCH64.JUMP_SLOT);
    pub const r_relative: u32 = @backingInt(std.elf.R_AARCH64.RELATIVE);

    pub const ApplyError = PatchError || error{InvalidRelocation};

    pub fn width(relocation_type: u32) ?u8 {
        return switch (relocation_type) {
            r_none => 0,
            r_abs64, r_glob_dat, r_jump_slot, r_relative => 8,
            r_adr_prel_pg_hi21,
            r_adr_prel_pg_hi21_nc,
            r_add_abs_lo12_nc,
            r_ldst8_abs_lo12_nc,
            r_ldst16_abs_lo12_nc,
            r_ldst32_abs_lo12_nc,
            r_ldst64_abs_lo12_nc,
            r_ldst128_abs_lo12_nc,
            r_jump26,
            r_call26,
            => 4,
            else => null,
        };
    }

    pub fn isDynamic(relocation_type: u32) bool {
        return switch (relocation_type) {
            r_relative, r_glob_dat, r_jump_slot => true,
            else => false,
        };
    }

    pub fn site(relocation_type: u32) ?description.Site {
        return switch (relocation_type) {
            r_adr_prel_pg_hi21 => .{
                .kind = .page,
                .bytes = 4,
                .pieces = .{ .{ .lo = 29, .len = 2 }, .{ .lo = 5, .len = 19 }, .{}, .{} },
                .shift = 12,
                .signed = true,
                .check = true,
            },
            r_adr_prel_pg_hi21_nc => .{
                .kind = .page,
                .bytes = 4,
                .pieces = .{ .{ .lo = 29, .len = 2 }, .{ .lo = 5, .len = 19 }, .{}, .{} },
                .shift = 12,
                .signed = true,
                .check = false,
            },
            r_add_abs_lo12_nc, r_ldst8_abs_lo12_nc => .{
                .kind = .page_offset,
                .bytes = 4,
                .pieces = .{ .{ .lo = 10, .len = 12 }, .{}, .{}, .{} },
                .shift = 0,
                .signed = false,
                .check = false,
            },
            r_ldst16_abs_lo12_nc => .{
                .kind = .page_offset,
                .bytes = 4,
                .pieces = .{ .{ .lo = 10, .len = 12 }, .{}, .{}, .{} },
                .shift = 1,
                .signed = false,
                .check = true,
            },
            r_ldst32_abs_lo12_nc => .{
                .kind = .page_offset,
                .bytes = 4,
                .pieces = .{ .{ .lo = 10, .len = 12 }, .{}, .{}, .{} },
                .shift = 2,
                .signed = false,
                .check = true,
            },
            r_ldst64_abs_lo12_nc => .{
                .kind = .page_offset,
                .bytes = 4,
                .pieces = .{ .{ .lo = 10, .len = 12 }, .{}, .{}, .{} },
                .shift = 3,
                .signed = false,
                .check = true,
            },
            r_ldst128_abs_lo12_nc => .{
                .kind = .page_offset,
                .bytes = 4,
                .pieces = .{ .{ .lo = 10, .len = 12 }, .{}, .{}, .{} },
                .shift = 4,
                .signed = false,
                .check = true,
            },
            r_jump26, r_call26 => .{
                .kind = .relative,
                .bytes = 4,
                .pieces = .{ .{ .lo = 0, .len = 26 }, .{}, .{}, .{} },
                .shift = 2,
                .signed = true,
                .check = true,
            },
            else => null,
        };
    }

    pub fn patchWindow(kind: u32, relative: u64, section_size: u64) WindowError!PatchWindow {
        const size: u64 = width(kind) orelse return error.InvalidRelocation;
        const end = std.math.add(u64, relative, size) catch return error.ArithmeticOverflow;
        if (end > section_size) return error.InvalidRelocation;
        return .{ .start = relative, .end = end };
    }

    pub fn pageOf(value: i128) i128 {
        return value & ~@as(i128, 0xfff);
    }

    pub fn apply(
        image: []u8,
        offset: usize,
        relocation_type: u32,
        place: u64,
        base: u64,
        symbol: u64,
        addend: i64,
    ) ApplyError!void {
        const size = width(relocation_type) orelse return error.InvalidRelocation;
        if (size == 0) return;
        if (offset > image.len or size > image.len - offset) return error.InvalidRelocation;

        switch (relocation_type) {
            r_relative => {
                const value = try abs64(base, addend);
                std.mem.writeInt(u64, image[offset..][0..8], value, .little);
            },
            r_abs64, r_glob_dat, r_jump_slot => {
                const value = try abs64(symbol, addend);
                std.mem.writeInt(u64, image[offset..][0..8], value, .little);
            },
            r_adr_prel_pg_hi21, r_adr_prel_pg_hi21_nc => {
                const target = @as(i128, symbol) + addend;
                const delta = pageOf(target) - pageOf(@as(i128, place));
                if (relocation_type == r_adr_prel_pg_hi21) {
                    if (delta < -(@as(i128, 1) << 32) or delta >= (@as(i128, 1) << 32)) {
                        return error.RelocationOverflow;
                    }
                }
                const imm: u32 = @truncate(@as(u128, @bitCast(delta >> 12)));
                const immlo = imm & 0x3;
                const immhi = (imm >> 2) & 0x7ffff;
                const insn = std.mem.readInt(u32, image[offset..][0..4], .little);
                std.mem.writeInt(u32, image[offset..][0..4], (insn & 0x9f00_001f) | (immlo << 29) | (immhi << 5), .little);
            },
            r_add_abs_lo12_nc,
            r_ldst8_abs_lo12_nc,
            r_ldst16_abs_lo12_nc,
            r_ldst32_abs_lo12_nc,
            r_ldst64_abs_lo12_nc,
            r_ldst128_abs_lo12_nc,
            => {
                const shift: u4 = switch (relocation_type) {
                    r_add_abs_lo12_nc, r_ldst8_abs_lo12_nc => 0,
                    r_ldst16_abs_lo12_nc => 1,
                    r_ldst32_abs_lo12_nc => 2,
                    r_ldst64_abs_lo12_nc => 3,
                    r_ldst128_abs_lo12_nc => 4,
                    else => unreachable,
                };
                const target = @as(i128, symbol) + addend;
                const low12: u32 = @as(u32, @truncate(@as(u128, @bitCast(target)))) & 0xfff;
                const align_mask: u32 = (@as(u32, 1) << shift) - 1;
                if ((low12 & align_mask) != 0) return error.RelocationMisaligned;
                const scaled = low12 >> shift;
                const insn = std.mem.readInt(u32, image[offset..][0..4], .little);
                std.mem.writeInt(u32, image[offset..][0..4], (insn & 0xffc0_03ff) | (scaled << 10), .little);
            },
            r_jump26, r_call26 => {
                const delta = @as(i128, symbol) + addend - @as(i128, place);
                if ((delta & 3) != 0) return error.RelocationMisaligned;
                if (delta < -(@as(i128, 1) << 27) or delta >= (@as(i128, 1) << 27)) {
                    return error.RelocationOverflow;
                }
                const imm26: u32 = @as(u32, @truncate(@as(u128, @bitCast(delta >> 2)))) & 0x03ff_ffff;
                const insn = std.mem.readInt(u32, image[offset..][0..4], .little);
                std.mem.writeInt(u32, image[offset..][0..4], (insn & 0xfc00_0000) | imm26, .little);
            },
            else => return error.InvalidRelocation,
        }
    }
};
