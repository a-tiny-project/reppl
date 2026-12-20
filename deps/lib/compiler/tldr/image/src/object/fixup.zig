const std = @import("std");
const isa = @import("isa");

const a64 = isa.aarch64.spec;

pub const Site = isa.machine.Reloc;
pub const Piece = Site.Piece;

pub const Architecture = enum(u2) { x86_64, aarch64, riscv64 };
pub const Section = enum(u3) { text, rodata, data, relro, thread };
pub const Target = enum(u2) { unknown, function, object, thread };

pub const Error = error{UnsupportedRelocation};

pub const Fixup = struct {
    section: Section = .text,
    offset: u64,
    symbol: []const u8,
    target: Target = .unknown,
    addend: i64 = 0,
    site: Site,

    pub fn place(self: Fixup) u64 {
        return self.offset + self.site.at;
    }

    pub fn end(self: Fixup) u64 {
        return self.place() + self.site.bytes;
    }
};

pub fn absolute(bytes: u8, signed: bool) Site {
    return .{ .kind = .absolute, .bytes = bytes, .pieces = .{ .{ .len = @intCast(@as(u16, bytes) * 8) }, .{}, .{}, .{} }, .signed = signed, .check = false };
}

pub fn relative32(origin: u8, got: bool) Site {
    return .{ .kind = .relative, .bytes = 4, .pieces = .{ .{ .len = 32 }, .{}, .{}, .{} }, .signed = true, .check = false, .got = got, .origin = origin };
}

pub fn branch26() Site {
    return .{ .kind = .relative, .bytes = 4, .pieces = .{ imm26, none, none, none }, .shift = 2, .signed = true, .check = false };
}

pub fn clear(site: Site, field: []u8) void {
    var at = site;
    at.at = 0;
    at.insert(field, 0);
}

fn whole(s: Site) bool {
    return s.pieces[1].len == 0 and s.pieces[0].lo == 0 and s.width() == @as(u16, s.bytes) * 8;
}

fn shaped(s: Site, a: Piece, b: Piece, shift: u6) bool {
    return s.bytes == 4 and s.shift == shift and
        s.pieces[0].lo == a.lo and s.pieces[0].len == a.len and
        s.pieces[1].lo == b.lo and s.pieces[1].len == b.len;
}

const imm26: Piece = .{ .lo = 0, .len = 26 };
const imm19: Piece = .{ .lo = 5, .len = 19 };
const imm14: Piece = .{ .lo = 5, .len = 14 };
const imm12: Piece = .{ .lo = 10, .len = 12 };
const imm16: Piece = .{ .lo = 5, .len = 16 };
const adr_low: Piece = .{ .lo = 29, .len = 2 };
const none: Piece = .{};

const Instruction = struct { call: bool, memory: bool, literal: bool };

fn instruction(word: u32) Error!Instruction {
    var bytes: [4]u8 = undefined;
    std.mem.writeInt(u32, &bytes, word, .little);
    const decoded = a64.decode(&bytes) catch return error.UnsupportedRelocation;
    @setEvalBranchQuota(1_000_000);
    return switch (decoded.inst.id) {
        inline else => |id| comptime blk: {
            const e = a64.entry(id);
            var memory = false;
            var literal = false;
            for (e.operands) |op| {
                if (op.kind == .memory) memory = true;
                if (op.kind == .relative and op.field == .imm19 and std.mem.eql(u8, e.mnemonic, "ldr")) literal = true;
            }
            break :blk .{ .call = e.control == .call, .memory = memory, .literal = literal };
        },
    };
}

fn signedDistance(s: Site) i16 {
    return @as(i16, s.origin) - @as(i16, s.at) - @as(i16, s.bytes);
}

pub fn elfAddend(f: Fixup) i64 {
    return if (f.site.kind == .relative) f.addend + f.site.at - f.site.origin else f.addend;
}

pub fn elfType(arch: Architecture, f: Fixup, word: u32) Error!u32 {
    const s = f.site;
    switch (arch) {
        .x86_64 => {
            const R = std.elf.R_X86_64;
            if (s.thread) {
                if (s.bytes != 4 or !whole(s)) return error.UnsupportedRelocation;
                if (s.kind == .relative and s.got) return @backingInt(R.GOTTPOFF);
                if (s.kind == .relative and !s.got) return @backingInt(R.TLSGD);
                if (s.kind == .absolute and s.signed and !s.got) return @backingInt(R.TPOFF32);
                return error.UnsupportedRelocation;
            }
            if (s.kind == .relative and s.bytes == 4 and whole(s)) {
                return @backingInt(if (s.got) R.GOTPCREL else if (f.target == .function) R.PLT32 else R.PC32);
            }
            if (s.kind == .absolute and !s.got and whole(s)) switch (s.bytes) {
                8 => return @backingInt(R.@"64"),
                4 => return @backingInt(if (s.signed) R.@"32S" else R.@"32"),
                else => {},
            };
        },
        .aarch64 => {
            const R = std.elf.R_AARCH64;
            if (s.thread) {
                if (!s.got and s.kind == .page_offset and s.bytes == 4 and s.pieces[0].lo == imm12.lo and s.pieces[0].len == imm12.len and s.pieces[1].len == 0) {
                    if (s.shift == 12) return @backingInt(R.TLSLE_ADD_TPREL_HI12);
                    if (s.shift == 0) return @backingInt(R.TLSLE_ADD_TPREL_LO12_NC);
                }
                return error.UnsupportedRelocation;
            }
            switch (s.kind) {
                .relative => if (!s.got) {
                    if (shaped(s, imm26, none, 2)) return @backingInt(if ((try instruction(word)).call) R.CALL26 else R.JUMP26);
                    if (shaped(s, imm19, none, 2)) return @backingInt(if ((try instruction(word)).literal) R.LD_PREL_LO19 else R.CONDBR19);
                    if (shaped(s, imm14, none, 2)) return @backingInt(R.TSTBR14);
                    if (shaped(s, adr_low, imm19, 0)) return @backingInt(R.ADR_PREL_LO21);
                },
                .page => if (shaped(s, adr_low, imm19, 12)) return @backingInt(if (s.got) R.ADR_GOT_PAGE else R.ADR_PREL_PG_HI21),
                .page_offset => if (s.bytes == 4 and s.pieces[0].lo == imm12.lo and s.pieces[0].len == imm12.len and s.pieces[1].len == 0) {
                    if ((try instruction(word)).memory) {
                        if (s.got) return if (s.shift == 3) @backingInt(R.LD64_GOT_LO12_NC) else error.UnsupportedRelocation;
                        return @backingInt(switch (s.shift) {
                            0 => R.LDST8_ABS_LO12_NC,
                            1 => R.LDST16_ABS_LO12_NC,
                            2 => R.LDST32_ABS_LO12_NC,
                            3 => R.LDST64_ABS_LO12_NC,
                            4 => R.LDST128_ABS_LO12_NC,
                            else => return error.UnsupportedRelocation,
                        });
                    }
                    if (!s.got and s.shift == 0) return @backingInt(R.ADD_ABS_LO12_NC);
                },
                .absolute => if (!s.got) {
                    if (s.bytes == 8 and whole(s)) return @backingInt(R.ABS64);
                    if (s.bytes == 4 and s.pieces[0].lo == imm16.lo and s.pieces[0].len == imm16.len and s.pieces[1].len == 0) {
                        return @backingInt(switch (s.shift) {
                            0 => R.MOVW_UABS_G0_NC,
                            16 => R.MOVW_UABS_G1_NC,
                            32 => R.MOVW_UABS_G2_NC,
                            48 => R.MOVW_UABS_G3,
                            else => return error.UnsupportedRelocation,
                        });
                    }
                },
                .pcrel_hi20, .pcrel_lo12 => {},
            }
        },
        .riscv64 => {
            const R = std.elf.R_RISCV;
            if (s.thread) return error.UnsupportedRelocation;
            switch (s.kind) {
                .absolute => if (!s.got and s.bytes == 8 and whole(s)) return @backingInt(R.@"64"),
                .relative => if (!s.got and s.bytes == 4 and s.shift == 1 and s.signed) {
                    if (s.pieces[0].lo == 21 and s.pieces[0].len == 10 and s.pieces[1].lo == 20 and s.pieces[1].len == 1 and s.pieces[2].lo == 12 and s.pieces[2].len == 8 and s.pieces[3].lo == 31 and s.pieces[3].len == 1) {
                        return @backingInt(R.JAL);
                    }
                    if (s.pieces[0].lo == 8 and s.pieces[0].len == 4 and s.pieces[1].lo == 25 and s.pieces[1].len == 6 and s.pieces[2].lo == 7 and s.pieces[2].len == 1 and s.pieces[3].lo == 31 and s.pieces[3].len == 1) {
                        return @backingInt(R.BRANCH);
                    }
                },
                .pcrel_hi20 => if (s.bytes == 4 and s.shift == 12 and s.signed and s.pieces[0].lo == 12 and s.pieces[0].len == 20 and s.pieces[1].len == 0) {
                    return @backingInt(if (s.got) R.GOT_HI20 else R.PCREL_HI20);
                },
                .pcrel_lo12 => if (s.bytes == 4 and s.shift == 0 and s.signed) {
                    if (s.pieces[0].lo == 20 and s.pieces[0].len == 12 and s.pieces[1].len == 0) {
                        return @backingInt(R.PCREL_LO12_I);
                    }
                    if (s.pieces[0].lo == 7 and s.pieces[0].len == 5 and s.pieces[1].lo == 25 and s.pieces[1].len == 7 and s.pieces[2].len == 0) {
                        return @backingInt(R.PCREL_LO12_S);
                    }
                },
                .page, .page_offset => {},
            }
        },
    }
    return error.UnsupportedRelocation;
}

pub const MachO = struct {
    kind: u4,
    pcrel: bool,
    length: u2,
    in_place: bool,
};

pub fn machoType(arch: Architecture, f: Fixup) Error!MachO {
    const s = f.site;
    if (s.thread and !s.got) return error.UnsupportedRelocation;
    switch (arch) {
        .x86_64 => {
            const R = std.macho.reloc_type_x86_64;
            if (s.thread) {
                if (s.kind != .relative or s.bytes != 4 or !whole(s) or signedDistance(s) != 0) return error.UnsupportedRelocation;
                return .{ .kind = @backingInt(R.X86_64_RELOC_TLV), .pcrel = true, .length = 2, .in_place = true };
            }
            if (s.kind == .relative and s.bytes == 4 and whole(s)) {
                const kind: R = switch (signedDistance(s)) {
                    0 => if (s.got) .X86_64_RELOC_GOT_LOAD else if (f.target == .function) .X86_64_RELOC_BRANCH else .X86_64_RELOC_SIGNED,
                    1 => if (s.got) return error.UnsupportedRelocation else .X86_64_RELOC_SIGNED_1,
                    2 => if (s.got) return error.UnsupportedRelocation else .X86_64_RELOC_SIGNED_2,
                    4 => if (s.got) return error.UnsupportedRelocation else .X86_64_RELOC_SIGNED_4,
                    else => return error.UnsupportedRelocation,
                };
                return .{ .kind = @backingInt(kind), .pcrel = true, .length = 2, .in_place = true };
            }
            if (s.kind == .absolute and !s.got and s.bytes == 8 and whole(s)) {
                return .{ .kind = @backingInt(R.X86_64_RELOC_UNSIGNED), .pcrel = false, .length = 3, .in_place = true };
            }
        },
        .aarch64 => {
            const R = std.macho.reloc_type_arm64;
            switch (s.kind) {
                .relative => if (!s.got and shaped(s, imm26, none, 2)) {
                    return .{ .kind = @backingInt(R.ARM64_RELOC_BRANCH26), .pcrel = true, .length = 2, .in_place = false };
                },
                .page => if (shaped(s, adr_low, imm19, 12)) {
                    const kind: R = if (s.thread) .ARM64_RELOC_TLVP_LOAD_PAGE21 else if (s.got) .ARM64_RELOC_GOT_LOAD_PAGE21 else .ARM64_RELOC_PAGE21;
                    return .{ .kind = @backingInt(kind), .pcrel = true, .length = 2, .in_place = false };
                },
                .page_offset => if (s.bytes == 4 and s.pieces[0].lo == imm12.lo and s.pieces[0].len == imm12.len and s.pieces[1].len == 0) {
                    if (s.got and s.shift != 3) return error.UnsupportedRelocation;
                    const kind: R = if (s.thread) .ARM64_RELOC_TLVP_LOAD_PAGEOFF12 else if (s.got) .ARM64_RELOC_GOT_LOAD_PAGEOFF12 else .ARM64_RELOC_PAGEOFF12;
                    return .{ .kind = @backingInt(kind), .pcrel = false, .length = 2, .in_place = false };
                },
                .absolute => if (!s.got and s.bytes == 8 and whole(s)) {
                    return .{ .kind = @backingInt(R.ARM64_RELOC_UNSIGNED), .pcrel = false, .length = 3, .in_place = true };
                },
                .pcrel_hi20, .pcrel_lo12 => {},
            }
        },
        .riscv64 => {},
    }
    return error.UnsupportedRelocation;
}

pub const macho_addend_kind: u4 = @backingInt(std.macho.reloc_type_arm64.ARM64_RELOC_ADDEND);
pub const macho_addend_range: isa.machine.Range = .of(24, true);

pub fn coffType(arch: Architecture, f: Fixup) Error!u16 {
    const s = f.site;
    if (s.thread or s.got) return error.UnsupportedRelocation;
    switch (arch) {
        .x86_64 => {
            const R = std.coff.IMAGE.REL.AMD64;
            if (s.kind == .relative and s.bytes == 4 and whole(s)) {
                return @backingInt(switch (signedDistance(s)) {
                    0 => R.REL32,
                    1 => R.REL32_1,
                    2 => R.REL32_2,
                    3 => R.REL32_3,
                    4 => R.REL32_4,
                    5 => R.REL32_5,
                    else => return error.UnsupportedRelocation,
                });
            }
            if (s.kind == .absolute and whole(s)) switch (s.bytes) {
                8 => return @backingInt(R.ADDR64),
                4 => return @backingInt(R.ADDR32),
                else => {},
            };
        },
        .aarch64, .riscv64 => {},
    }
    return error.UnsupportedRelocation;
}
