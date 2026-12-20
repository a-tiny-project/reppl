const std = @import("std");
const pp = @import("preprocess.zig");
const expr = @import("expr.zig");
const x86_asm = @import("x86.zig");
const aarch64_asm = @import("aarch64.zig");
const assembler = @import("assemble.zig");

pub const preprocess = pp.preprocess;
pub const Macro = pp.MacroDef;
pub const assemble = assembler.assemble;

pub const Arch = enum {
    x86_64,
    aarch64,
};

pub const Syntax = enum {
    att,
};

pub const Options = struct {
    arch: Arch,
    defines: []const Macro = &.{},
    syntax: Syntax = .att,
    align_is_pow2: ?bool = null,
};

pub const SectionKind = enum {
    text,
    rodata,
    data,
    bss,
    note,
    custom,
};

pub const SectionFlags = packed struct(u8) {
    alloc: bool = false,
    write: bool = false,
    exec: bool = false,
    progbits: bool = true,
    strings: bool = false,
    merge: bool = false,
    reserved: u2 = 0,
};

pub const Section = struct {
    name: []const u8,
    kind: SectionKind,
    flags: SectionFlags,
    alignment: u32 = 1,
    bytes: []u8 = &.{},
    size: u64 = 0,
};

pub const Binding = enum {
    local,
    global,
    weak,
};

pub const SymbolType = enum {
    none,
    func,
    object,
};

pub const Symbol = struct {
    name: []const u8,
    section: ?u32 = null,
    offset: u64 = 0,
    size: u64 = 0,
    binding: Binding = .local,
    sym_type: SymbolType = .none,
    defined: bool = false,
    is_absolute: bool = false,
    alias_of: ?[]const u8 = null,
};

pub const RelocKind = enum {
    x86_pc32,
    x86_plt32,
    x86_rip_disp32,
    x86_gotpcrel,
    x86_abs64,
    x86_abs32,
    x86_abs32s,
    aarch64_branch26,
    aarch64_call26,
    aarch64_condbr19,
    aarch64_adr_prel_lo21,
    aarch64_adr_prel_pg_hi21,
    aarch64_add_abs_lo12_nc,
    aarch64_ldst8_abs_lo12_nc,
    aarch64_ldst16_abs_lo12_nc,
    aarch64_ldst32_abs_lo12_nc,
    aarch64_ldst64_abs_lo12_nc,
    aarch64_ldst128_abs_lo12_nc,
    aarch64_adr_got_page,
    aarch64_ld64_got_lo12_nc,
    aarch64_abs64,
    aarch64_abs32,
};

pub const Relocation = struct {
    section: u32,
    offset: u64,
    symbol: []const u8,
    kind: RelocKind,
    addend: i64 = 0,
};

pub const Object = struct {
    arena: std.heap.ArenaAllocator,
    arch: Arch,
    sections: []Section,
    symbols: []Symbol,
    relocations: []Relocation,

    pub fn deinit(self: *Object) void {
        self.arena.deinit();
    }

    pub fn sectionByName(self: *const Object, name: []const u8) ?*const Section {
        for (self.sections) |*s| {
            if (std.mem.eql(u8, s.name, name)) return s;
        }
        return null;
    }

    pub fn symbolByName(self: *const Object, name: []const u8) ?*const Symbol {
        for (self.symbols) |*s| {
            if (std.mem.eql(u8, s.name, name)) return s;
        }
        return null;
    }
};

pub const Error = pp.Error || expr.Error || x86_asm.Error || aarch64_asm.Error || error{
    InvalidDirective,
    InvalidAlignment,
    InvalidString,
    RelocationOutOfRange,
    RelocationMisaligned,
    InvalidSection,
};
