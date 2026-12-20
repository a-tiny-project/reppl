const std = @import("std");
const isa = @import("isa");
const tldr_image = @import("tldr_image");
const layout = @import("layout.zig");
const cache_mod = @import("cache.zig");
const mcfg = @import("mcfg");

const Allocator = std.mem.Allocator;
const Control = isa.machine.Control;
const Access = isa.machine.Access;
const x86_spec = isa.x86.spec;
const a64_spec = isa.aarch64.spec;
const rv64_spec = isa.riscv64.spec;

pub const Target = @import("../fixup.zig").Architecture;

pub const Reason = enum {
    empty_function,
    undecodable,
    non_canonical,
    unpredictable,
    unsupported_feature,
    branch_outside,
    branch_misaligned,
    falls_off_end,
    stack_write,
    frame_unknown,
    unbalanced_exit,
    misaligned_call,
    inconsistent_join,
    frame_bytes_mismatch,
    frame_out_of_bounds,
    frame_clobber,
    callee_saved_clobber,
    callee_saved_unrestored,
    flags_clobbered,
    relocation_out_of_bounds,
    relocation_misaligned,
    overlapping_relocation,
    invalid_relocation,
};

pub const Refusal = struct {
    target: Target,
    function: []const u8 = "",
    offset: u32 = 0,
    instruction: []const u8 = "",
    reason: Reason,
    expected: i64 = 0,
    actual: i64 = 0,
    register: ?[]const u8 = null,

    pub fn format(self: Refusal, w: *std.Io.Writer) std.Io.Writer.Error!void {
        const fname = if (self.function.len != 0) self.function else "<anonymous>";
        const iname = if (self.instruction.len != 0) self.instruction else "<bytes>";
        try w.print("{t} {s} at byte {d} ({s}): {t}", .{ self.target, fname, self.offset, iname, self.reason });
        if (self.register) |reg| try w.print(" [{s}]", .{reg});
        try w.print(" (expected {d}, actual {d})", .{ self.expected, self.actual });
    }
};

pub const Report = struct {
    frame_bytes: u32 = 0,
    calls: u32 = 0,
    exits: u32 = 0,
    instructions: u32 = 0,
    observed_features: u32 = 0,
};

pub const Outcome = union(enum) {
    verified: Report,
    refused: Refusal,
};

pub const x86_64_v2_features: x86_spec.Features = x86_spec.v2_features;
pub const x86_64_v3_features: x86_spec.Features = x86_spec.v3_features;
pub const x86_64_v4_features: x86_spec.Features = x86_spec.v4_features;
pub const aarch64_v8_1_features: a64_spec.Features = a64_spec.v8_1_features;

pub const riscv64_gc_features: rv64_spec.Features = rv64_spec.baseline;

pub const Options = struct {
    function: []const u8 = "",
    expected_frame_bytes: ?u32 = null,
    bare_entry: bool = false,
    direct_entry: ?u32 = null,
    symbol_count: ?usize = null,
    x86_features: x86_spec.Features = x86_64_v2_features,
    aarch64_features: a64_spec.Features = aarch64_v8_1_features,
    riscv64_features: rv64_spec.Features = riscv64_gc_features,
    tables: []const layout.Code.Table = &.{},
};

fn codeEnd(bytes: []const u8, options: Options) usize {
    return if (options.tables.len != 0) options.tables[0].at else bytes.len;
}

fn tableAt(options: Options, offset: u32) ?layout.Code.Table {
    for (options.tables) |t| if (t.jump == offset) return t;
    return null;
}

fn tableTarget(bytes: []const u8, t: layout.Code.Table, k: usize) i64 {
    if (t.absolute) return @bitCast(std.mem.readInt(u64, bytes[t.at + 8 * k ..][0..8], .little));
    return @as(i64, t.at) + std.mem.readInt(i32, bytes[t.at + 4 * k ..][0..4], .little);
}

fn tableEntry(options: Options, r: layout.Code.Reloc) bool {
    for (options.tables) |t| {
        if (!t.absolute or r.offset < t.at or r.offset >= t.at + 8 * t.count) continue;
        return (r.offset - t.at) % 8 == 0 and r.symbol == layout.Code.Reloc.own and r.site.kind == .absolute and r.site.bytes == 8 and r.site.at == 0 and !r.branch;
    }
    return false;
}

fn tablesFit(bytes: []const u8, options: Options) bool {
    for (options.tables) |t| {
        if (t.at % t.entryBytes() != 0 or @as(usize, t.at) + t.entryBytes() * @as(usize, t.count) > bytes.len or t.jump >= t.at) return false;
    }
    return true;
}

pub fn verifyCode(allocator: Allocator, target: Target, code: *const layout.Code, options: Options) Allocator.Error!Outcome {
    var opts = options;
    if (opts.expected_frame_bytes == null) opts.expected_frame_bytes = code.frame_bytes;
    opts.direct_entry = code.direct;
    opts.bare_entry = code.bare_entry;
    opts.tables = code.tables.items;
    return verify(allocator, target, code.bytes.items[0..code.bytes.items.len -| code.literal_bytes], code.relocs.items, opts);
}

pub fn verify(
    allocator: Allocator,
    target: Target,
    bytes: []const u8,
    relocs: []const layout.Code.Reloc,
    options: Options,
) Allocator.Error!Outcome {
    if (bytes.len == 0) {
        return .{ .refused = .{
            .target = target,
            .function = options.function,
            .offset = 0,
            .instruction = "",
            .reason = .empty_function,
            .expected = 1,
            .actual = 0,
        } };
    }
    if (options.direct_entry) |entry| {
        if (entry >= bytes.len or (target != .x86_64 and entry % 4 != 0)) return .{ .refused = .{
            .target = target,
            .function = options.function,
            .offset = entry,
            .instruction = "entry",
            .reason = if (entry >= bytes.len) .branch_outside else .branch_misaligned,
        } };
    }
    var working = mcfg.scratch.Working.init(allocator);
    defer working.deinit();
    const scratch = working.allocator();
    return switch (target) {
        .x86_64 => verifyX64(scratch, bytes, relocs, options),
        .aarch64 => verifyA64(scratch, bytes, relocs, options),
        .riscv64 => verifyRv64(scratch, bytes, relocs, options),
    };
}

const none_u32: u32 = std.math.maxInt(u32);
const no_offset: i32 = std.math.maxInt(i32);

fn entryLeaders(ids: []u32, direct: u32) u32 {
    ids[0] = 0;
    if (direct == 0) return 1;
    ids[direct] = 1;
    return 2;
}

fn seedEntries(scratch: Allocator, states: anytype, work: *std.ArrayList(u32), direct: u32) Allocator.Error!void {
    states[0].visited = true;
    try work.append(scratch, 0);
    if (direct != 0) {
        states[1].visited = true;
        try work.append(scratch, direct);
    }
}

fn overlaps(a_start: i64, a_end: i64, b_start: i64, b_end: i64) bool {
    return a_start < b_end and b_start < a_end;
}

fn flagBits(comptime SetType: type, set: SetType) u8 {
    return @intCast(set.bits.mask);
}

const RelocWindow = struct {
    start: u32,
    end: u32,
    offset: u32,

    fn lessThan(_: void, a: RelocWindow, b: RelocWindow) bool {
        if (a.start != b.start) return a.start < b.start;
        return a.end < b.end;
    }
};

fn checkRelocSiteWellFormed(site: isa.machine.Reloc, inst_len: u8) ?Reason {
    if (site.bytes == 0 or site.bytes > 8) return .invalid_relocation;
    if (@as(u16, site.at) + site.bytes > inst_len) return .relocation_out_of_bounds;
    const field_bits: u16 = 8 * @as(u16, site.bytes);
    var width: u16 = 0;
    for (site.pieces) |p| {
        width += p.len;
        if (p.len != 0 and @as(u16, p.lo) + p.len > field_bits) return .invalid_relocation;
    }
    if (width == 0 or width > field_bits) return .invalid_relocation;
    if (site.origin > inst_len) return .invalid_relocation;
    const desc_reloc: tldr_image.Relocation = .{
        .section = 0,
        .offset = 0,
        .target = .{ .local = .{ .section = 0, .offset = 0 } },
        .kind = .site,
        .addend = 0,
        .site = site,
    };
    if (desc_reloc.width() > inst_len) return .relocation_out_of_bounds;
    return null;
}

fn checkRelocWindowsDisjoint(scratch: Allocator, relocs: []const layout.Code.Reloc, target: Target, function: []const u8) Allocator.Error!?Refusal {
    if (relocs.len <= 1) return null;
    var sorted = true;
    var prev_end: u32 = 0;
    for (relocs, 0..) |r, idx| {
        const start = r.offset + r.site.at;
        const end = start + r.site.bytes;
        if (idx > 0 and start < prev_end) {
            sorted = false;
            break;
        }
        prev_end = end;
    }
    if (sorted) return null;
    const windows = try scratch.alloc(RelocWindow, relocs.len);
    for (relocs, windows) |r, *w| {
        const start = r.offset + r.site.at;
        w.* = .{ .start = start, .end = start + r.site.bytes, .offset = r.offset };
    }
    std.mem.sortUnstable(RelocWindow, windows, {}, RelocWindow.lessThan);
    for (windows[0 .. windows.len - 1], windows[1..]) |a, b| {
        if (b.start < a.end) {
            return .{
                .target = target,
                .function = function,
                .offset = b.offset,
                .instruction = "",
                .reason = .overlapping_relocation,
                .expected = a.end,
                .actual = b.start,
            };
        }
    }
    return null;
}

const x64_callee_count = 6;
const x64_callee_all: u32 = (@as(u32, 1) << x64_callee_count) - 1;
const x64_callee_names = [x64_callee_count][]const u8{ "rbx", "rbp", "r12", "r13", "r14", "r15" };

fn x64CalleeIndex(gpr_reg: u5) ?u3 {
    return switch (gpr_reg) {
        3 => 0,
        5 => 1,
        12 => 2,
        13 => 3,
        14 => 4,
        15 => 5,
        else => null,
    };
}

const x64_cond_reads: [16]u8 = blk: {
    var out: [16]u8 = undefined;
    for (0..16) |k| {
        const c: x86_spec.Condition = @fromBackingInt(@as(u4, @intCast(k)));
        out[k] = flagBits(x86_spec.Flags.Set, c.reads());
    }
    break :blk out;
};

const X64ModRmKind = enum(u2) { none, reg, digit, fixed };

const X64Meta = struct {
    mnemonic: []const u8,
    features: u32,
    control: Control,
    w: bool,
    modrm_kind: X64ModRmKind,
    modrm_val: u8,
    rm_admits_reg: bool,
    rm_admits_mem: bool,
    reg_op: u8,
    rm_op: u8,
    opreg_op: u8,
    reg_is_byte8: bool,
    rm_is_byte8: bool,
    opreg_is_byte8: bool,
    reg_writes_gpr: bool,
    rm_writes_gpr: bool,
    opreg_writes_gpr: bool,
    trailing_bytes: u8,
    trailing_signed: bool,
    trailing_is_rel: bool,
    trailing_is_imm: bool,
    has_opcode_cond: bool,
    multi_trailing: bool,
    mem_access: Access,
    mem_bytes: u8,
    flags_read: u8,
    flags_defined: u8,
    flags_undefined: u8,
    flags_count_nonzero: bool,
    flags_condition: bool,
    implicit_writes_rsp: bool,
    implicit_writes_rbp: bool,
    implicit_callee_writes: u8,
    implicit_stack: bool,
};

const x64_meta: [x86_spec.entries.len]X64Meta = blk: {
    @setEvalBranchQuota(10_000_000);
    var table: [x86_spec.entries.len]X64Meta = undefined;
    for (x86_spec.entries, 0..) |e, idx| {
        var reg_op: u8 = 0xff;
        var rm_op: u8 = 0xff;
        var opreg_op: u8 = 0xff;
        var rm_admits_reg = false;
        var rm_admits_mem = false;
        var reg_is_byte8 = false;
        var rm_is_byte8 = false;
        var opreg_is_byte8 = false;
        var reg_writes_gpr = false;
        var rm_writes_gpr = false;
        var opreg_writes_gpr = false;
        var trailing_bytes: u8 = 0;
        var trailing_signed = false;
        var trailing_is_rel = false;
        var trailing_is_imm = false;
        var trailing_count: u8 = 0;
        var has_opcode_cond = false;
        var mem_access: Access = .none;
        var mem_bytes: u8 = 0;

        for (e.operands, 0..) |op, k| {
            const ko: u8 = @intCast(k);
            switch (op.field) {
                .modrm_reg => {
                    reg_op = ko;
                    reg_is_byte8 = op.class == x86_spec.gpr and op.bits == 8;
                    reg_writes_gpr = op.access.writes() and op.class == x86_spec.gpr;
                },
                .modrm_rm => {
                    rm_op = ko;
                    rm_admits_reg = op.kind.admitsRegister();
                    rm_admits_mem = op.kind.admitsMemory();
                    rm_is_byte8 = op.class == x86_spec.gpr and op.bits == 8;
                    rm_writes_gpr = op.access.writes() and op.kind.admitsRegister() and op.class == x86_spec.gpr;
                    if (op.kind.admitsMemory()) {
                        mem_access = op.access;
                        mem_bytes = @intCast(@max(1, op.bits / 8));
                    }
                },
                .opcode_reg => {
                    opreg_op = ko;
                    opreg_is_byte8 = op.class == x86_spec.gpr and op.bits == 8;
                    opreg_writes_gpr = op.access.writes() and op.class == x86_spec.gpr;
                },
                .opcode_condition => has_opcode_cond = true,
                .immediate => {
                    trailing_bytes += op.encoded / 8;
                    trailing_signed = op.extend == .sign;
                    trailing_is_imm = true;
                    trailing_count += 1;
                },
                .relative => {
                    trailing_bytes += op.encoded / 8;
                    trailing_signed = true;
                    trailing_is_rel = true;
                    trailing_count += 1;
                },
                .vvvv, .aaa => {},
            }
        }
        var imp_rsp = false;
        var imp_rbp = false;
        var imp_callee: u8 = 0;
        var imp_stack = false;
        for (e.implicit) |imp| switch (imp.place) {
            .register => |r| if (imp.access.writes() and r.class == x86_spec.gpr) {
                if (r.index == 4) imp_rsp = true;
                if (r.index == 5) imp_rbp = true;
                if (x64CalleeIndex(@intCast(r.index))) |ci| imp_callee |= @as(u8, 1) << ci;
            },
            .stack => imp_stack = true,
        };
        const modrm_kind: X64ModRmKind = switch (e.encoding.modrm) {
            .none => .none,
            .reg => .reg,
            .digit => .digit,
            .fixed => .fixed,
        };
        const modrm_val: u8 = switch (e.encoding.modrm) {
            .digit => |d| d,
            .fixed => |f| f,
            else => 0,
        };
        table[idx] = .{
            .mnemonic = e.mnemonic,
            .features = @bitCast(e.features),
            .control = e.control,
            .w = e.encoding.w,
            .modrm_kind = modrm_kind,
            .modrm_val = modrm_val,
            .rm_admits_reg = rm_admits_reg,
            .rm_admits_mem = rm_admits_mem,
            .reg_op = reg_op,
            .rm_op = rm_op,
            .opreg_op = opreg_op,
            .reg_is_byte8 = reg_is_byte8,
            .rm_is_byte8 = rm_is_byte8,
            .opreg_is_byte8 = opreg_is_byte8,
            .reg_writes_gpr = reg_writes_gpr,
            .rm_writes_gpr = rm_writes_gpr,
            .opreg_writes_gpr = opreg_writes_gpr,
            .trailing_bytes = trailing_bytes,
            .trailing_signed = trailing_signed,
            .trailing_is_rel = trailing_is_rel,
            .trailing_is_imm = trailing_is_imm,
            .has_opcode_cond = has_opcode_cond,
            .multi_trailing = trailing_count > 1,
            .mem_access = mem_access,
            .mem_bytes = mem_bytes,
            .flags_read = flagBits(x86_spec.Flags.Set, e.flags.read),
            .flags_defined = flagBits(x86_spec.Flags.Set, e.flags.defined),
            .flags_undefined = flagBits(x86_spec.Flags.Set, e.flags.undefined),
            .flags_count_nonzero = e.flags.when == .count_nonzero,
            .flags_condition = e.flags.condition,
            .implicit_writes_rsp = imp_rsp,
            .implicit_writes_rbp = imp_rbp,
            .implicit_callee_writes = imp_callee,
            .implicit_stack = imp_stack,
        };
    }
    break :blk table;
};

fn x64PrefixKey(prefix: x86_spec.Prefix, wide: bool, lock: bool) u4 {
    return @as(u4, @backingInt(prefix)) | (@as(u4, @intFromBool(wide)) << 2) | (@as(u4, @intFromBool(lock)) << 3);
}

const x64_legacy_index = blk: {
    @setEvalBranchQuota(2_000_000);
    var buckets: [16][4][256][]const u16 = @splat(@splat(@splat(&.{})));
    for (x86_spec.entries, 0..) |e, k| {
        if (e.encoding.form != .legacy or e.encoding.repeat_x66) continue;
        const id: u16 = @intCast(k);
        const map = @backingInt(e.encoding.map);
        const key = x64PrefixKey(e.encoding.prefix, e.encoding.w, e.encoding.lock);
        var span: usize = 1;
        for (e.operands) |op| switch (op.field) {
            .opcode_reg => span = 8,
            .opcode_condition => span = 16,
            else => {},
        };
        for (0..span) |delta| {
            const op_byte = e.encoding.opcode + delta;
            buckets[key][map][op_byte] = buckets[key][map][op_byte] ++ .{id};
        }
    }
    break :blk buckets;
};

pub const x64_no_reg: u8 = 0xff;
pub const x64_mem_none: u8 = 0xff;
pub const x64_mem_rip: u8 = 0xfe;
pub const x64_mem_other: u8 = 0xfd;
pub const x64_mem_indexed: u8 = 0xfc;

pub const X64Step = struct {
    id: x86_spec.Id,
    len: u8,
    relocated: bool = false,
    counted: bool = false,
    offset: u32,
    reg_reg: u8 = x64_no_reg,
    rm_reg: u8 = x64_no_reg,
    op_reg: u8 = x64_no_reg,
    cond: u4 = 0,
    mem_kind: u8 = x64_mem_none,
    disp_or_imm: i32 = 0,
};

fn readSignedInt(bytes: []const u8, len: u8) i32 {
    return switch (len) {
        1 => @as(i8, @bitCast(bytes[0])),
        2 => std.mem.readInt(i16, bytes[0..2], .little),
        4 => std.mem.readInt(i32, bytes[0..4], .little),
        else => 0,
    };
}

fn readImmediateI32(bytes: []const u8, len: u8, signed: bool) ?i32 {
    if (len == 8) return std.math.cast(i32, std.mem.readInt(i64, bytes[0..8], .little));
    if (signed) return readSignedInt(bytes, len);
    return switch (len) {
        1 => bytes[0],
        2 => std.mem.readInt(u16, bytes[0..2], .little),
        4 => std.math.cast(i32, std.mem.readInt(u32, bytes[0..4], .little)),
        else => null,
    };
}

pub fn fastDecodeX64(bytes: []const u8) ?X64Step {
    var cursor: usize = 0;
    var has_seg = false;
    var prefix: x86_spec.Prefix = .none;
    var lock = false;

    if (cursor >= bytes.len) return null;
    if (bytes[cursor] == 0x64 or bytes[cursor] == 0x65) {
        has_seg = true;
        cursor += 1;
        if (cursor >= bytes.len) return null;
    }
    switch (bytes[cursor]) {
        0x66 => {
            prefix = .x66;
            cursor += 1;
        },
        0xf2 => {
            prefix = .xf2;
            cursor += 1;
        },
        0xf3 => {
            prefix = .xf3;
            cursor += 1;
        },
        else => {},
    }
    if (cursor >= bytes.len) return null;
    if (bytes[cursor] == 0xf0) {
        lock = true;
        cursor += 1;
        if (cursor >= bytes.len) return null;
    }
    var first = bytes[cursor];
    if (first == 0xc4 or first == 0xc5 or first == 0x62 or first == 0x66 or first == 0xf2 or first == 0xf3 or first == 0xf0 or first == 0x64 or first == 0x65 or first == 0x26 or first == 0x2e or first == 0x36 or first == 0x3e or first == 0x67) return null;
    var rex: u8 = 0;
    if ((first & 0xf0) == 0x40) {
        rex = first;
        cursor += 1;
        if (cursor >= bytes.len) return null;
        first = bytes[cursor];
    }
    var map: u2 = 0;
    if (first == 0x0f) {
        map = 1;
        cursor += 1;
        if (cursor >= bytes.len) return null;
        first = bytes[cursor];
        if (first == 0x38 or first == 0x3a) {
            map = if (first == 0x38) 2 else 3;
            cursor += 1;
            if (cursor >= bytes.len) return null;
            first = bytes[cursor];
        }
    }
    const opcode = first;
    cursor += 1;
    const after_opcode = cursor;

    const key = x64PrefixKey(prefix, (rex & 0x08) != 0, lock);
    for (x64_legacy_index[key][map][opcode]) |id_num| {
        const m = x64_meta[id_num];
        if (m.multi_trailing) return null;

        var c = after_opcode;
        var mod: u2 = 0;
        var reg_low: u3 = 0;
        var rm_low: u3 = 0;
        if (m.modrm_kind != .none) {
            if (c >= bytes.len) return null;
            const modrm_byte = bytes[c];
            mod = @truncate(modrm_byte >> 6);
            reg_low = @truncate(modrm_byte >> 3);
            rm_low = @truncate(modrm_byte);
            switch (m.modrm_kind) {
                .none => unreachable,
                .digit => if (reg_low != m.modrm_val) continue,
                .fixed => if (modrm_byte != m.modrm_val) continue,
                .reg => {},
            }
            if (m.modrm_kind != .fixed) {
                if (mod == 0b11 and !m.rm_admits_reg) continue;
                if (mod != 0b11 and !m.rm_admits_mem) continue;
            }
            c += 1;
        }

        var expected_rex: u8 = if (m.w) 0x08 else 0;
        var rex_required = false;
        var step: X64Step = .{
            .id = @fromBackingInt(id_num),
            .len = 0,
            .offset = 0,
            .cond = if (m.has_opcode_cond) @as(u4, @truncate(opcode)) else 0,
        };

        if (m.reg_op != 0xff) {
            const n: u8 = @as(u8, reg_low) | (if ((rex & 0x04) != 0) @as(u8, 8) else 0);
            if (n >= 8) expected_rex |= 0x04;
            if (m.reg_is_byte8 and n >= 4 and n <= 7) {
                if (rex == 0) return null;
                rex_required = true;
            }
            step.reg_reg = n;
        }

        if (m.opreg_op != 0xff) {
            const n: u8 = @as(u8, @as(u3, @truncate(opcode))) | (if ((rex & 0x01) != 0) @as(u8, 8) else 0);
            if (n >= 8) expected_rex |= 0x01;
            if (m.opreg_is_byte8 and n >= 4 and n <= 7) {
                if (rex == 0) return null;
                rex_required = true;
            }
            step.op_reg = n;
        }

        if (m.modrm_kind == .reg or m.modrm_kind == .digit) {
            if (mod == 0b11) {
                if (has_seg) return null;
                const n: u8 = @as(u8, rm_low) | (if ((rex & 0x01) != 0) @as(u8, 8) else 0);
                if (n >= 8) expected_rex |= 0x01;
                if (m.rm_is_byte8 and n >= 4 and n <= 7) {
                    if (rex == 0) return null;
                    rex_required = true;
                }
                step.rm_reg = n;
            } else {
                var absolute = false;
                var has_index = false;
                var base_reg: u8 = x64_mem_other;
                var base_low: u3 = rm_low;
                if (rm_low == 0b100) {
                    if (c >= bytes.len) return null;
                    const sib = bytes[c];
                    c += 1;
                    const idx_low: u3 = @truncate(sib >> 3);
                    base_low = @truncate(sib);
                    const idx_num: u8 = @as(u8, idx_low) | (if ((rex & 0x02) != 0) @as(u8, 8) else 0);
                    if (idx_num != 4) {
                        has_index = true;
                        if (idx_num >= 8) expected_rex |= 0x02;
                    }
                    if (base_low == 0b101 and mod == 0b00) {
                        absolute = true;
                        base_reg = x64_mem_other;
                    } else {
                        const bn: u8 = @as(u8, base_low) | (if ((rex & 0x01) != 0) @as(u8, 8) else 0);
                        if (bn >= 8) expected_rex |= 0x01;
                        if (!has_index and base_low != 0b100) return null;
                        base_reg = bn;
                    }
                } else if (rm_low == 0b101 and mod == 0b00) {
                    absolute = true;
                    base_reg = x64_mem_rip;
                } else {
                    const bn: u8 = @as(u8, rm_low) | (if ((rex & 0x01) != 0) @as(u8, 8) else 0);
                    if (bn >= 8) expected_rex |= 0x01;
                    base_reg = bn;
                }
                var disp: i32 = 0;
                if (absolute) {
                    if (c + 4 > bytes.len) return null;
                    disp = std.mem.readInt(i32, bytes[c..][0..4], .little);
                    c += 4;
                } else if (mod == 0b01) {
                    if (c >= bytes.len) return null;
                    disp = @as(i8, @bitCast(bytes[c]));
                    c += 1;
                    if (disp == 0 and base_low != 0b101) return null;
                } else if (mod == 0b10) {
                    if (c + 4 > bytes.len) return null;
                    disp = std.mem.readInt(i32, bytes[c..][0..4], .little);
                    c += 4;
                }
                step.mem_kind = if (has_seg) x64_mem_other else if (has_index) x64_mem_indexed else base_reg;
                step.disp_or_imm = disp;
            }
        } else if (has_seg) {
            return null;
        }

        const need_rex = expected_rex != 0 or rex_required;
        if ((rex != 0) != need_rex) return null;
        if (rex != 0 and (rex & 0x0f) != expected_rex) return null;

        if (m.trailing_bytes != 0) {
            if (c + m.trailing_bytes > bytes.len) return null;
            if (m.trailing_is_rel) {
                step.disp_or_imm = readSignedInt(bytes[c..], m.trailing_bytes);
            } else if (m.trailing_is_imm and step.mem_kind == x64_mem_none) {
                if (readImmediateI32(bytes[c..], m.trailing_bytes, m.trailing_signed)) |narrow| {
                    step.disp_or_imm = narrow;
                }
            }
            c += m.trailing_bytes;
        }
        if (c > x86_spec.max_bytes) return null;
        step.len = @intCast(c);
        return step;
    }
    return null;
}

pub fn slowStepFromDecodedX64(decoded: x86_spec.Decoded) X64Step {
    const inst = decoded.inst;
    const m = x64_meta[@backingInt(inst.id)];
    var step: X64Step = .{
        .id = inst.id,
        .len = decoded.len,
        .offset = 0,
    };
    if (m.reg_op != 0xff and inst.operands[m.reg_op] == .reg) step.reg_reg = inst.operands[m.reg_op].reg;
    if (m.opreg_op != 0xff and inst.operands[m.opreg_op] == .reg) step.op_reg = inst.operands[m.opreg_op].reg;
    if (m.rm_op != 0xff) {
        switch (inst.operands[m.rm_op]) {
            .reg => |r| step.rm_reg = r,
            .mem => |mem| {
                step.mem_kind = if (mem.segment != .none) x64_mem_other else if (mem.rip) x64_mem_rip else if (mem.index != null) x64_mem_indexed else if (mem.base) |b| b else x64_mem_other;
                step.disp_or_imm = mem.disp;
            },
            else => {},
        }
    }
    for (inst.operands) |v| switch (v) {
        .cond => |c| step.cond = @backingInt(c),
        .rel => |r| step.disp_or_imm = r,
        .imm => |im| if (step.mem_kind == x64_mem_none) {
            if (std.math.cast(i32, im)) |narrow| step.disp_or_imm = narrow;
        },
        else => {},
    };
    return step;
}

const general_rbp = no_offset - 1;

const X64State = struct {
    sp: i32 = 0,
    fp: i32 = no_offset,
    reg_entry_mask: u32 = x64_callee_all,
    live_flags: u8 = 0,
    visited: bool = false,
    saved_slot: [x64_callee_count]i32 = @splat(no_offset),

    fn isFrameBase(self: *const X64State, reg: u8) bool {
        return reg == 4 or (reg == 5 and self.fp != general_rbp);
    }

    fn hasFramePointer(self: *const X64State) bool {
        return self.fp != no_offset and self.fp != general_rbp;
    }

    fn clearPopped(self: *X64State) void {
        for (&self.saved_slot) |*slot| {
            if (slot.* != no_offset and slot.* < self.sp) slot.* = no_offset;
        }
    }

    fn mergeFrom(self: *X64State, other: X64State) enum { mismatch, unchanged, narrowed } {
        if (self.sp != other.sp) return .mismatch;
        var changed = false;
        const next_fp = if (self.fp == other.fp) self.fp else no_offset;
        if (next_fp != self.fp) {
            self.fp = next_fp;
            changed = true;
        }
        const next_regs = self.reg_entry_mask & other.reg_entry_mask;
        if (next_regs != self.reg_entry_mask) {
            self.reg_entry_mask = next_regs;
            changed = true;
        }
        const next_flags = self.live_flags & other.live_flags;
        if (next_flags != self.live_flags) {
            self.live_flags = next_flags;
            changed = true;
        }
        for (&self.saved_slot, other.saved_slot) |*a, b| {
            const next_slot = if (a.* == b) a.* else no_offset;
            if (next_slot != a.*) {
                a.* = next_slot;
                changed = true;
            }
        }
        return if (changed) .narrowed else .unchanged;
    }
};

fn x64RelocValid(r: layout.Code.Reloc, d: X64Step, m: X64Meta) ?Reason {
    if (checkRelocSiteWellFormed(r.site, d.len)) |reason| return reason;
    const s = r.site;
    if (r.branch != m.control.branches()) return .invalid_relocation;
    if (s.pieces[1].len != 0 or s.pieces[0].lo != 0 or s.width() != @as(u16, s.bytes) * 8) return .invalid_relocation;
    if (s.shift != 0) return .invalid_relocation;
    switch (s.kind) {
        .relative => {
            if (s.bytes != 4 or !s.signed or s.origin != d.len) return .invalid_relocation;
            const end = @as(u16, s.at) + s.bytes;
            if (m.trailing_is_rel) {
                if (s.bytes != m.trailing_bytes or end != d.len) return .invalid_relocation;
            } else if (d.mem_kind != x64_mem_rip or end + m.trailing_bytes != d.len) return .invalid_relocation;
        },
        .absolute => {
            if (s.got or (s.bytes != 4 and s.bytes != 8) or s.origin != 0) return .invalid_relocation;
            const end = @as(u16, s.at) + s.bytes;
            const displacement = s.bytes == 4 and s.signed and d.mem_kind != x64_mem_none and d.mem_kind != x64_mem_rip and end + m.trailing_bytes == d.len;
            const immediate = m.trailing_is_imm and s.bytes == m.trailing_bytes and end == d.len;
            if (!displacement and !immediate) return .invalid_relocation;
        },
        .page, .page_offset, .pcrel_hi20, .pcrel_lo12 => return .invalid_relocation,
    }
    return null;
}

fn x64Refuse(options: Options, offset: u32, instruction: []const u8, reason: Reason, expected: i64, actual: i64, register: ?[]const u8) Outcome {
    return .{ .refused = .{
        .target = .x86_64,
        .function = options.function,
        .offset = offset,
        .instruction = instruction,
        .reason = reason,
        .expected = expected,
        .actual = actual,
        .register = register,
    } };
}

fn x64ClobbersSaved(state: *const X64State, start: i64, end: i64, allow_idx: ?u3) ?u3 {
    for (state.saved_slot, 0..) |slot, k| {
        if (slot == no_offset) continue;
        if (allow_idx) |allowed| if (allowed == k) continue;
        if (overlaps(start, end, slot, @as(i64, slot) + 8)) return @intCast(k);
    }
    return null;
}

fn x64CheckMem(
    state: *const X64State,
    mem_kind: u8,
    disp: i32,
    access: Access,
    size: u8,
    offset: u32,
    mnemonic: []const u8,
    options: Options,
) ?Outcome {
    if (!state.isFrameBase(mem_kind)) return null;
    const base_off: i64 = if (mem_kind == 4) state.sp else blk_fp: {
        if (!state.hasFramePointer()) return x64Refuse(options, offset, mnemonic, .frame_unknown, 0, -1, "rbp");
        break :blk_fp state.fp;
    };
    const addr = base_off + disp;
    const end = addr + size;
    if (addr < state.sp) return x64Refuse(options, offset, mnemonic, .frame_out_of_bounds, state.sp, addr, null);
    if (access.writes()) {
        if (overlaps(addr, end, 0, 8)) return x64Refuse(options, offset, mnemonic, .frame_clobber, 0, addr, null);
        if (end > 0) return x64Refuse(options, offset, mnemonic, .frame_out_of_bounds, 0, end, null);
        if (x64ClobbersSaved(state, addr, end, null)) |hit| {
            return x64Refuse(options, offset, mnemonic, .frame_clobber, state.saved_slot[hit], addr, x64_callee_names[hit]);
        }
    } else {
        if (overlaps(addr, end, 0, 8)) return x64Refuse(options, offset, mnemonic, .frame_out_of_bounds, 8, addr, null);
    }
    return null;
}

fn verifyX64(
    scratch: Allocator,
    bytes: []const u8,
    relocs: []const layout.Code.Reloc,
    options: Options,
) Allocator.Error!Outcome {
    const allowed_features: u32 = @bitCast(options.x86_features);
    const inst_at = try scratch.alloc(u32, bytes.len);
    @memset(inst_at, none_u32);
    const steps_buf = try scratch.alloc(X64Step, bytes.len);
    var inst_count: usize = 0;

    if (!tablesFit(bytes, options)) return x64Refuse(options, 0, "table", .branch_outside, @intCast(bytes.len), 0, null);
    const code_end = codeEnd(bytes, options);
    var cursor: usize = 0;
    var observed_features: u32 = 0;
    while (cursor < code_end) {
        var step = fastDecodeX64(bytes[cursor..]) orelse blk_slow: {
            const decoded = x86_spec.decode(bytes[cursor..]) catch |err| {
                const reason: Reason = switch (err) {
                    error.NonCanonical => .non_canonical,
                    else => .undecodable,
                };
                return x64Refuse(options, @intCast(cursor), "", reason, 0, bytes[cursor], null);
            };
            break :blk_slow slowStepFromDecodedX64(decoded);
        };
        const meta = x64_meta[@backingInt(step.id)];
        if ((meta.features & ~allowed_features) != 0) {
            return x64Refuse(options, @intCast(cursor), meta.mnemonic, .unsupported_feature, allowed_features, meta.features, null);
        }
        observed_features |= meta.features;
        step.offset = @intCast(cursor);
        inst_at[cursor] = @intCast(inst_count);
        steps_buf[inst_count] = step;
        inst_count += 1;
        cursor += step.len;
    }
    const insts = steps_buf[0..inst_count];

    for (relocs) |r| {
        if (options.symbol_count) |count| {
            const is_helper = r.symbol >= cache_mod.helper_sym_base and r.symbol - cache_mod.helper_sym_base < cache_mod.helper_names.len;
            if (r.symbol >= count and !is_helper and r.symbol != layout.Code.Reloc.own) {
                return x64Refuse(options, r.offset, "", .invalid_relocation, @intCast(count), r.symbol, null);
            }
        }
        if (tableEntry(options, r)) continue;
        if (r.offset >= bytes.len) {
            return x64Refuse(options, r.offset, "", .relocation_out_of_bounds, @intCast(bytes.len), r.offset, null);
        }
        const idx = inst_at[r.offset];
        if (idx == none_u32) {
            return x64Refuse(options, r.offset, "", .relocation_misaligned, 0, r.offset, null);
        }
        const d = &insts[idx];
        const meta = x64_meta[@backingInt(d.id)];
        if (d.relocated) {
            return x64Refuse(options, r.offset, meta.mnemonic, .overlapping_relocation, 1, 2, null);
        }
        if (x64RelocValid(r, d.*, meta)) |reason| {
            return x64Refuse(options, r.offset, meta.mnemonic, reason, d.len, @as(i64, r.site.at) + r.site.bytes, null);
        }
        d.relocated = true;
    }
    if (try checkRelocWindowsDisjoint(scratch, relocs, .x86_64, options.function)) |refusal| {
        return .{ .refused = refusal };
    }

    const leader_id = try scratch.alloc(u32, inst_count);
    @memset(leader_id, none_u32);
    const direct = inst_at[options.direct_entry orelse 0];
    if (direct == none_u32) return x64Refuse(options, options.direct_entry.?, "entry", .branch_misaligned, 0, options.direct_entry.?, null);
    var leader_count = entryLeaders(leader_id, direct);

    for (insts) |d| {
        const meta = x64_meta[@backingInt(d.id)];
        if ((meta.control == .jump or meta.control == .branch) and !d.relocated) {
            const target = @as(i64, d.offset) + @as(i64, d.len) + d.disp_or_imm;
            if (target < 0 or target >= @as(i64, @intCast(bytes.len))) {
                return x64Refuse(options, d.offset, meta.mnemonic, .branch_outside, @intCast(bytes.len), target, null);
            }
            const target_idx = inst_at[@intCast(target)];
            if (target_idx == none_u32) {
                return x64Refuse(options, d.offset, meta.mnemonic, .branch_misaligned, 0, target, null);
            }
            if (leader_id[target_idx] == none_u32) {
                leader_id[target_idx] = leader_count;
                leader_count += 1;
            }
        }
    }

    for (options.tables) |t| {
        for (0..t.count) |k| {
            const target = tableTarget(bytes, t, k);
            if (target < 0 or target >= @as(i64, @intCast(code_end))) return x64Refuse(options, t.jump, "jmp", .branch_outside, @intCast(code_end), target, null);
            const target_idx = inst_at[@intCast(target)];
            if (target_idx == none_u32) return x64Refuse(options, t.jump, "jmp", .branch_misaligned, 0, target, null);
            if (leader_id[target_idx] == none_u32) {
                leader_id[target_idx] = leader_count;
                leader_count += 1;
            }
        }
    }

    const states = try scratch.alloc(X64State, leader_count);
    for (states) |*s| s.* = .{};
    var work: std.ArrayList(u32) = .empty;
    try work.ensureTotalCapacity(scratch, leader_count);
    try seedEntries(scratch, states, &work, direct);
    if (options.bare_entry) states[0].sp = 8;

    var report: Report = .{ .observed_features = observed_features };
    while (work.pop()) |start_idx| {
        var idx = start_idx;
        var state = states[leader_id[start_idx]];
        var first = true;
        while (true) {
            if (idx >= inst_count) {
                return x64Refuse(options, @intCast(bytes.len), "", .falls_off_end, 0, @intCast(bytes.len), null);
            }
            if (!first and leader_id[idx] != none_u32) {
                const lid = leader_id[idx];
                if (!states[lid].visited) {
                    states[lid] = state;
                    states[lid].visited = true;
                } else switch (states[lid].mergeFrom(state)) {
                    .mismatch => return x64Refuse(options, insts[idx].offset, x64_meta[@backingInt(insts[idx].id)].mnemonic, .inconsistent_join, states[lid].sp, state.sp, null),
                    .unchanged => break,
                    .narrowed => state = states[lid],
                }
            }
            first = false;
            const d = insts[idx];
            const meta = x64_meta[@backingInt(d.id)];
            if (!d.counted) {
                insts[idx].counted = true;
                report.instructions += 1;
            }

            var needed_flags: u8 = meta.flags_read;
            if (meta.flags_condition) needed_flags |= x64_cond_reads[d.cond];
            if ((needed_flags & ~state.live_flags) != 0) {
                return x64Refuse(options, d.offset, meta.mnemonic, .flags_clobbered, needed_flags, state.live_flags, null);
            }

            var handled = false;
            switch (d.id) {
                .push_r64 => {
                    handled = true;
                    state.sp -= 8;
                    const r: u5 = @intCast(d.op_reg);
                    if (x64CalleeIndex(r)) |ci| {
                        if ((state.reg_entry_mask & (@as(u32, 1) << ci)) != 0 and state.saved_slot[ci] == no_offset) {
                            state.saved_slot[ci] = state.sp;
                        }
                    }
                },
                .pop_r64 => {
                    handled = true;
                    if (state.sp + 8 > 0) {
                        return x64Refuse(options, d.offset, meta.mnemonic, .frame_out_of_bounds, 0, @as(i64, state.sp) + 8, null);
                    }
                    const slot = state.sp;
                    state.sp += 8;
                    const r: u5 = @intCast(d.op_reg);
                    if (r == 4) return x64Refuse(options, d.offset, meta.mnemonic, .stack_write, state.sp, 0, "rsp");
                    if (r == 5) {
                        state.fp = if (state.saved_slot[1] != no_offset and state.saved_slot[1] == slot) no_offset else general_rbp;
                    }
                    if (x64CalleeIndex(r)) |ci| {
                        const bit = @as(u32, 1) << ci;
                        if (state.saved_slot[ci] == slot) {
                            state.reg_entry_mask |= bit;
                            state.saved_slot[ci] = no_offset;
                        } else {
                            if (state.saved_slot[ci] == no_offset) {
                                return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_clobber, 1, 0, x64_callee_names[ci]);
                            }
                            state.reg_entry_mask &= ~bit;
                        }
                    }
                    state.clearPopped();
                },
                .leave => {
                    handled = true;
                    if (!state.hasFramePointer()) return x64Refuse(options, d.offset, meta.mnemonic, .frame_unknown, 0, -1, "rbp");
                    if (state.fp + 8 > 0) return x64Refuse(options, d.offset, meta.mnemonic, .frame_out_of_bounds, 0, @as(i64, state.fp) + 8, "rbp");
                    const rbp_ci: u3 = 1;
                    if (state.saved_slot[rbp_ci] == state.fp) {
                        state.reg_entry_mask |= @as(u32, 1) << rbp_ci;
                        state.saved_slot[rbp_ci] = no_offset;
                    } else {
                        return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_unrestored, state.fp, state.saved_slot[rbp_ci], "rbp");
                    }
                    state.sp = state.fp + 8;
                    state.fp = no_offset;
                    state.clearPopped();
                },
                .sub_rm64_imm8, .sub_rm64_imm32, .add_rm64_imm8, .add_rm64_imm32 => if (d.rm_reg == 4) {
                    handled = true;
                    const sign: i64 = if (d.id == .sub_rm64_imm8 or d.id == .sub_rm64_imm32) -1 else 1;
                    const next_sp = @as(i64, state.sp) + sign * d.disp_or_imm;
                    if (next_sp > 0 or next_sp < std.math.minInt(i32) + 16) {
                        return x64Refuse(options, d.offset, meta.mnemonic, .frame_out_of_bounds, 0, next_sp, "rsp");
                    }
                    state.sp = @intCast(next_sp);
                    state.clearPopped();
                },
                .mov_r64_rm64 => {
                    if (d.rm_reg != x64_no_reg) {
                        if (d.reg_reg == 5 and d.rm_reg == 4) {
                            handled = true;
                            const rbp_ci: u3 = 1;
                            if (state.saved_slot[rbp_ci] == no_offset) return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_clobber, 1, 0, "rbp");
                            state.reg_entry_mask &= ~(@as(u32, 1) << rbp_ci);
                            state.fp = state.sp;
                        } else if (d.reg_reg == 4 and d.rm_reg == 5) {
                            handled = true;
                            if (!state.hasFramePointer()) return x64Refuse(options, d.offset, meta.mnemonic, .frame_unknown, 0, -1, "rbp");
                            state.sp = state.fp;
                            state.clearPopped();
                        }
                    } else if (state.isFrameBase(d.mem_kind)) {
                        handled = true;
                        const base_off: i64 = if (d.mem_kind == 4) state.sp else blk_fp: {
                            if (!state.hasFramePointer()) return x64Refuse(options, d.offset, meta.mnemonic, .frame_unknown, 0, -1, "rbp");
                            break :blk_fp state.fp;
                        };
                        const addr = base_off + d.disp_or_imm;
                        const end = addr + 8;
                        if (addr < state.sp) return x64Refuse(options, d.offset, meta.mnemonic, .frame_out_of_bounds, state.sp, addr, null);
                        if (overlaps(addr, end, 0, 8)) return x64Refuse(options, d.offset, meta.mnemonic, .frame_out_of_bounds, 8, addr, null);
                        const dst: u5 = @intCast(d.reg_reg);
                        if (dst == 4) return x64Refuse(options, d.offset, meta.mnemonic, .stack_write, state.sp, addr, "rsp");
                        if (dst == 5) {
                            state.fp = if (state.saved_slot[1] != no_offset and state.saved_slot[1] == addr) no_offset else general_rbp;
                        }
                        if (x64CalleeIndex(dst)) |ci| {
                            const bit = @as(u32, 1) << ci;
                            if (state.saved_slot[ci] != no_offset and state.saved_slot[ci] == addr) {
                                state.reg_entry_mask |= bit;
                            } else {
                                if (state.saved_slot[ci] == no_offset) return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_clobber, 1, 0, x64_callee_names[ci]);
                                state.reg_entry_mask &= ~bit;
                            }
                        }
                    }
                },
                .mov_rm64_r64 => {
                    if (d.rm_reg != x64_no_reg) {
                        if (d.rm_reg == 5 and d.reg_reg == 4) {
                            handled = true;
                            const rbp_ci: u3 = 1;
                            if (state.saved_slot[rbp_ci] == no_offset) return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_clobber, 1, 0, "rbp");
                            state.reg_entry_mask &= ~(@as(u32, 1) << rbp_ci);
                            state.fp = state.sp;
                        } else if (d.rm_reg == 4 and d.reg_reg == 5) {
                            handled = true;
                            if (!state.hasFramePointer()) return x64Refuse(options, d.offset, meta.mnemonic, .frame_unknown, 0, -1, "rbp");
                            state.sp = state.fp;
                            state.clearPopped();
                        }
                    } else if (state.isFrameBase(d.mem_kind)) {
                        handled = true;
                        const base_off: i64 = if (d.mem_kind == 4) state.sp else blk_fp: {
                            if (!state.hasFramePointer()) return x64Refuse(options, d.offset, meta.mnemonic, .frame_unknown, 0, -1, "rbp");
                            break :blk_fp state.fp;
                        };
                        const addr = base_off + d.disp_or_imm;
                        const end = addr + 8;
                        if (addr < state.sp) return x64Refuse(options, d.offset, meta.mnemonic, .frame_out_of_bounds, state.sp, addr, null);
                        if (overlaps(addr, end, 0, 8)) return x64Refuse(options, d.offset, meta.mnemonic, .frame_clobber, 0, addr, null);
                        if (end > 0) return x64Refuse(options, d.offset, meta.mnemonic, .frame_out_of_bounds, 0, end, null);
                        const src_ci = x64CalleeIndex(@intCast(d.reg_reg));
                        const saving = if (src_ci) |ci| ((state.reg_entry_mask & (@as(u32, 1) << ci)) != 0 and state.saved_slot[ci] == no_offset) else false;
                        if (x64ClobbersSaved(&state, addr, end, if (saving) src_ci else null)) |hit| {
                            return x64Refuse(options, d.offset, meta.mnemonic, .frame_clobber, state.saved_slot[hit], addr, x64_callee_names[hit]);
                        }
                        if (saving) state.saved_slot[src_ci.?] = @intCast(addr);
                    }
                },
                .lea_r64_m => if (d.reg_reg == 4) {
                    handled = true;
                    if (d.mem_kind != 5) return x64Refuse(options, d.offset, meta.mnemonic, .stack_write, 5, d.mem_kind, "rsp");
                    if (!state.hasFramePointer()) return x64Refuse(options, d.offset, meta.mnemonic, .frame_unknown, 0, -1, "rbp");
                    const next_sp = @as(i64, state.fp) + d.disp_or_imm;
                    if (next_sp > 0 or next_sp < std.math.minInt(i32) + 16) {
                        return x64Refuse(options, d.offset, meta.mnemonic, .frame_out_of_bounds, 0, next_sp, "rsp");
                    }
                    state.sp = @intCast(next_sp);
                    state.clearPopped();
                },
                .call_rel32, .tlsgd_call_rel32, .call_rm64, .ret => {
                    handled = true;
                    if (d.id == .call_rm64 and d.mem_kind != x64_mem_none) {
                        if (x64CheckMem(&state, d.mem_kind, d.disp_or_imm, .read, 8, d.offset, meta.mnemonic, options)) |out| return out;
                    }
                },
                else => {},
            }

            if (!handled) {
                if (d.mem_kind != x64_mem_none and meta.mem_access != .none) {
                    if (x64CheckMem(&state, d.mem_kind, d.disp_or_imm, meta.mem_access, meta.mem_bytes, d.offset, meta.mnemonic, options)) |out| return out;
                }
                if (meta.reg_writes_gpr and d.reg_reg != x64_no_reg) {
                    const r: u5 = @intCast(d.reg_reg);
                    if (r == 4) return x64Refuse(options, d.offset, meta.mnemonic, .stack_write, state.sp, 0, "rsp");
                    if (r == 5 and !(d.id == .mov_r64_rm64 and d.rm_reg == 5)) state.fp = general_rbp;
                    if (x64CalleeIndex(r)) |ci| {
                        if (state.saved_slot[ci] == no_offset) return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_clobber, 1, 0, x64_callee_names[ci]);
                        state.reg_entry_mask &= ~(@as(u32, 1) << ci);
                    }
                }
                if (meta.rm_writes_gpr and d.rm_reg != x64_no_reg) {
                    const r: u5 = @intCast(d.rm_reg);
                    if (r == 4) return x64Refuse(options, d.offset, meta.mnemonic, .stack_write, state.sp, 0, "rsp");
                    if (r == 5 and !(d.id == .mov_rm64_r64 and d.reg_reg == 5)) state.fp = general_rbp;
                    if (x64CalleeIndex(r)) |ci| {
                        if (state.saved_slot[ci] == no_offset) return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_clobber, 1, 0, x64_callee_names[ci]);
                        state.reg_entry_mask &= ~(@as(u32, 1) << ci);
                    }
                }
                if (meta.opreg_writes_gpr and d.op_reg != x64_no_reg) {
                    const r: u5 = @intCast(d.op_reg);
                    if (r == 4) return x64Refuse(options, d.offset, meta.mnemonic, .stack_write, state.sp, 0, "rsp");
                    if (r == 5) state.fp = general_rbp;
                    if (x64CalleeIndex(r)) |ci| {
                        if (state.saved_slot[ci] == no_offset) return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_clobber, 1, 0, x64_callee_names[ci]);
                        state.reg_entry_mask &= ~(@as(u32, 1) << ci);
                    }
                }
                if (meta.implicit_writes_rsp or meta.implicit_stack) {
                    return x64Refuse(options, d.offset, meta.mnemonic, .stack_write, state.sp, 0, "rsp");
                }
                if (meta.implicit_writes_rbp) state.fp = general_rbp;
                if (meta.implicit_callee_writes != 0) {
                    for (0..x64_callee_count) |k| {
                        const bit = @as(u8, 1) << @intCast(k);
                        if ((meta.implicit_callee_writes & bit) != 0) {
                            if (state.saved_slot[k] == no_offset) {
                                return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_clobber, 1, 0, x64_callee_names[k]);
                            }
                            state.reg_entry_mask &= ~(@as(u32, 1) << @intCast(k));
                        }
                    }
                }
            }

            const depth: u32 = @intCast(@max(0, -@as(i64, state.sp)));
            report.frame_bytes = @max(report.frame_bytes, depth);

            switch (meta.control) {
                .call, .call_indirect => {
                    if (@mod(state.sp, 16) != 8) {
                        return x64Refuse(options, d.offset, meta.mnemonic, .misaligned_call, 8, @mod(state.sp, 16), "rsp");
                    }
                    state.live_flags = 0;
                    report.calls += 1;
                },
                .system => {
                    state.live_flags = 0;
                },
                .ret, .jump_indirect => {
                    if (meta.control == .jump_indirect) if (tableAt(options, d.offset)) |t| {
                        for (0..t.count) |k| {
                            const target_idx = inst_at[@intCast(tableTarget(bytes, t, k))];
                            const lid = leader_id[target_idx];
                            if (!states[lid].visited) {
                                states[lid] = state;
                                states[lid].visited = true;
                                try work.append(scratch, target_idx);
                            } else switch (states[lid].mergeFrom(state)) {
                                .mismatch => return x64Refuse(options, insts[target_idx].offset, x64_meta[@backingInt(insts[target_idx].id)].mnemonic, .inconsistent_join, states[lid].sp, state.sp, null),
                                .unchanged => {},
                                .narrowed => try work.append(scratch, target_idx),
                            }
                        }
                        break;
                    };
                    if (state.sp != 0) {
                        return x64Refuse(options, d.offset, meta.mnemonic, .unbalanced_exit, 0, state.sp, "rsp");
                    }
                    if (state.reg_entry_mask != x64_callee_all) {
                        const missing = x64_callee_all & ~state.reg_entry_mask;
                        const first_reg: u3 = @intCast(@ctz(missing));
                        return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_unrestored, x64_callee_all, state.reg_entry_mask, x64_callee_names[first_reg]);
                    }
                    report.exits += 1;
                    break;
                },
                .trap => break,
                .jump => {
                    if (d.relocated) {
                        if (state.sp != 0) {
                            return x64Refuse(options, d.offset, meta.mnemonic, .unbalanced_exit, 0, state.sp, "rsp");
                        }
                        if (state.reg_entry_mask != x64_callee_all) {
                            const missing = x64_callee_all & ~state.reg_entry_mask;
                            const first_reg: u3 = @intCast(@ctz(missing));
                            return x64Refuse(options, d.offset, meta.mnemonic, .callee_saved_unrestored, x64_callee_all, state.reg_entry_mask, x64_callee_names[first_reg]);
                        }
                        report.exits += 1;
                        break;
                    }
                    const target: usize = @intCast(@as(i64, d.offset) + @as(i64, d.len) + d.disp_or_imm);
                    idx = inst_at[target];
                    continue;
                },
                .branch => {
                    const target: usize = @intCast(@as(i64, d.offset) + @as(i64, d.len) + d.disp_or_imm);
                    const target_idx = inst_at[target];
                    const lid = leader_id[target_idx];
                    if (!states[lid].visited) {
                        states[lid] = state;
                        states[lid].visited = true;
                        try work.append(scratch, target_idx);
                    } else switch (states[lid].mergeFrom(state)) {
                        .mismatch => return x64Refuse(options, insts[target_idx].offset, x64_meta[@backingInt(insts[target_idx].id)].mnemonic, .inconsistent_join, states[lid].sp, state.sp, null),
                        .unchanged => {},
                        .narrowed => try work.append(scratch, target_idx),
                    }
                },
                .next => {
                    if (meta.flags_count_nonzero) {
                        state.live_flags &= ~(meta.flags_defined | meta.flags_undefined);
                    } else {
                        state.live_flags = (state.live_flags & ~meta.flags_undefined) | meta.flags_defined;
                    }
                },
            }
            idx += 1;
        }
    }

    if (options.expected_frame_bytes) |expected| {
        if (report.frame_bytes != expected) {
            return x64Refuse(options, 0, "", .frame_bytes_mismatch, expected, report.frame_bytes, "rsp");
        }
    }
    return .{ .verified = report };
}

const a64_callee_count = 20;
const a64_callee_all: u32 = (@as(u32, 1) << a64_callee_count) - 1;
const a64_fp_ci: u5 = 10;
const a64_lr_ci: u5 = 11;
const a64_callee_names = [a64_callee_count][]const u8{
    "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28",
    "x29", "x30", "d8",  "d9",  "d10", "d11", "d12", "d13", "d14", "d15",
};

fn a64CalleeIndex(class: u8, reg: u5) ?u5 {
    if (class == a64_spec.gpr and reg >= 19 and reg <= 30) return @intCast(reg - 19);
    if (class == a64_spec.fpr and reg >= 8 and reg <= 15) return @intCast(12 + (reg - 8));
    return null;
}

const a64_cond_reads: [16]u8 = blk: {
    var out: [16]u8 = undefined;
    for (0..16) |k| {
        const c: a64_spec.Condition = @fromBackingInt(@as(u4, @intCast(k)));
        out[k] = flagBits(a64_spec.Flags.Set, a64_spec.reads(c));
    }
    break :blk out;
};

const A64WriteOp = struct {
    shift: u5 = 0,
    class: u8 = 0,
    stack_pointer: bool = false,
};

const A64MemKind = enum(u3) { none, offset, unscaled, indexed, pair, pair_pre, pair_post, base };

const A64Meta = struct {
    mnemonic: []const u8,
    features: u8,
    control: Control,
    rel_field: a64_spec.Field,
    has_rel: bool,
    cond_shift: u5,
    mem_kind: A64MemKind,
    mem_access: Access,
    mem_bytes: u8,
    mem_scale: u4,
    op0_class: u8,
    op1_class: u8,
    flags_read: u8,
    flags_defined: u8,
    flags_undefined: u8,
    flags_condition: bool,
    implicit_writes_lr: bool,
    needs_slow_check: bool,
    write_count: u8,
    writes: [2]A64WriteOp,
};

const a64_meta: [a64_spec.entries.len]A64Meta = blk: {
    @setEvalBranchQuota(10_000_000);
    var table: [a64_spec.entries.len]A64Meta = undefined;
    for (a64_spec.entries, 0..) |e, idx| {
        var rel_field: a64_spec.Field = .imm26;
        var has_rel = false;
        var cond_shift: u5 = 0;
        var mem_kind: A64MemKind = .none;
        var mem_access: Access = .none;
        var mem_bytes: u8 = 0;
        var mem_scale: u4 = 0;
        var needs_slow = e.distinct.len != 0;
        var writes: [2]A64WriteOp = .{ .{}, .{} };
        var write_count: u8 = 0;
        for (e.operands) |op| {
            if (op.predicate != null or op.field == .bitmask) needs_slow = true;
            if (op.kind == .relative) {
                rel_field = op.field;
                has_rel = true;
            } else if (op.kind == .condition) {
                cond_shift = op.field.pieces()[0].lo;
            } else if (op.kind == .memory) {
                mem_access = op.access;
                mem_bytes = @intCast(@max(1, op.bits / 8));
                mem_scale = a64_spec.accessScale(op);
                mem_kind = switch (op.field) {
                    .offset => .offset,
                    .unscaled => .unscaled,
                    .indexed => .indexed,
                    .pair => .pair,
                    .pair_pre => .pair_pre,
                    .pair_post => .pair_post,
                    .base => .base,
                    else => .none,
                };
                if (op.field == .indexed and op.bits == 8) needs_slow = true;
            } else if (op.kind == .register and op.access.writes() and (op.class == a64_spec.gpr or op.class == a64_spec.fpr)) {
                writes[write_count] = .{
                    .shift = op.field.pieces()[0].lo,
                    .class = op.class,
                    .stack_pointer = op.field.stackPointer(),
                };
                write_count += 1;
            }
        }
        var imp_lr = false;
        for (e.implicit) |imp| switch (imp.place) {
            .register => |r| if (imp.access.writes() and r.class == a64_spec.gpr and r.index == 30) {
                imp_lr = true;
            },
            .stack => {},
        };
        table[idx] = .{
            .mnemonic = e.mnemonic,
            .features = @bitCast(e.features),
            .control = e.control,
            .rel_field = rel_field,
            .has_rel = has_rel,
            .cond_shift = cond_shift,
            .mem_kind = mem_kind,
            .mem_access = mem_access,
            .mem_bytes = mem_bytes,
            .mem_scale = mem_scale,
            .op0_class = if (e.operands.len > 0) e.operands[0].class else 0,
            .op1_class = if (e.operands.len > 1) e.operands[1].class else 0,
            .flags_read = flagBits(a64_spec.Flags.Set, e.flags.read),
            .flags_defined = flagBits(a64_spec.Flags.Set, e.flags.defined),
            .flags_undefined = flagBits(a64_spec.Flags.Set, e.flags.undefined),
            .flags_condition = e.flags.condition,
            .implicit_writes_lr = imp_lr,
            .needs_slow_check = needs_slow,
            .write_count = write_count,
            .writes = writes,
        };
    }
    break :blk table;
};

fn signExtend(raw: u64, comptime bits: u7) i64 {
    const shift: u6 = @intCast(64 - bits);
    return @as(i64, @bitCast(raw << shift)) >> shift;
}

fn a64RelOffset(field: a64_spec.Field, w: u32) i64 {
    return switch (field) {
        .imm26 => signExtend(w & 0x03ff_ffff, 26) << 2,
        .imm19 => signExtend((w >> 5) & 0x7ffff, 19) << 2,
        .imm14 => signExtend((w >> 5) & 0x3fff, 14) << 2,
        .adr => signExtend(((w >> 29) & 3) | (((w >> 5) & 0x7ffff) << 2), 21),
        else => 0,
    };
}

fn a64MemOffset(kind: A64MemKind, scale: u4, w: u32) i64 {
    return switch (kind) {
        .offset => @as(i64, (w >> 10) & 0xfff) << scale,
        .unscaled => signExtend((w >> 12) & 0x1ff, 9),
        .pair, .pair_pre, .pair_post => signExtend((w >> 15) & 0x7f, 7) << scale,
        .indexed, .base, .none => 0,
    };
}

const A64State = struct {
    sp: i32 = 0,
    fp: i32 = no_offset,
    reg_entry_mask: u32 = a64_callee_all,
    live_flags: u8 = 0,
    visited: bool = false,
    saved_slot: [a64_callee_count]i32 = @splat(no_offset),

    fn isFrameBase(self: *const A64State, base: u5) bool {
        return base == 31 or (base == 29 and self.fp != general_rbp);
    }

    fn hasFramePointer(self: *const A64State) bool {
        return self.fp != no_offset and self.fp != general_rbp;
    }

    fn clearPopped(self: *A64State) void {
        for (&self.saved_slot) |*slot| {
            if (slot.* != no_offset and slot.* < self.sp) slot.* = no_offset;
        }
    }

    fn mergeFrom(self: *A64State, other: A64State) enum { mismatch, unchanged, narrowed } {
        if (self.sp != other.sp) return .mismatch;
        var changed = false;
        const next_fp = if (self.fp == other.fp) self.fp else no_offset;
        if (next_fp != self.fp) {
            self.fp = next_fp;
            changed = true;
        }
        const next_regs = self.reg_entry_mask & other.reg_entry_mask;
        if (next_regs != self.reg_entry_mask) {
            self.reg_entry_mask = next_regs;
            changed = true;
        }
        const next_flags = self.live_flags & other.live_flags;
        if (next_flags != self.live_flags) {
            self.live_flags = next_flags;
            changed = true;
        }
        for (&self.saved_slot, other.saved_slot) |*a, b| {
            const next_slot = if (a.* == b) a.* else no_offset;
            if (next_slot != a.*) {
                a.* = next_slot;
                changed = true;
            }
        }
        return if (changed) .narrowed else .unchanged;
    }
};

fn shaped(s: isa.machine.Reloc, lo0: u6, len0: u7, lo1: u6, len1: u7, shift: u6) bool {
    return s.bytes == 4 and s.at == 0 and s.origin == 0 and s.shift == shift and
        s.pieces[0].lo == lo0 and s.pieces[0].len == len0 and
        s.pieces[1].lo == lo1 and s.pieces[1].len == len1;
}

fn a64RelocValid(r: layout.Code.Reloc, id: a64_spec.Id, m: A64Meta) ?Reason {
    if (checkRelocSiteWellFormed(r.site, 4)) |reason| return reason;
    const s = r.site;
    if (r.branch != m.control.branches()) return .invalid_relocation;
    if (s.at != 0 or s.bytes != 4 or s.origin != 0) return .invalid_relocation;
    switch (s.kind) {
        .relative => {
            if (s.got or s.thread or !s.signed) return .invalid_relocation;
            if (!m.has_rel) return .invalid_relocation;
            const ok = switch (m.rel_field) {
                .imm26 => shaped(s, 0, 26, 0, 0, 2),
                .imm19 => shaped(s, 5, 19, 0, 0, 2),
                .imm14 => shaped(s, 5, 14, 0, 0, 2),
                .adr => shaped(s, 29, 2, 5, 19, 0),
                else => false,
            };
            if (!ok) return .invalid_relocation;
        },
        .page => {
            if (id != .adrp_x_page21 or !s.signed) return .invalid_relocation;
            if (!shaped(s, 29, 2, 5, 19, 12)) return .invalid_relocation;
        },
        .page_offset => {
            if (s.pieces[0].lo != 10 or s.pieces[0].len != 12 or s.pieces[1].len != 0) return .invalid_relocation;
            if (m.mem_kind == .offset) {
                if (s.shift != m.mem_scale) return .invalid_relocation;
                if (s.got and s.shift != 3) return .invalid_relocation;
            } else if (id == .add_xsp_xsp_imm12_sh) {
                if (s.got) return .invalid_relocation;
                if (s.thread) {
                    if (s.shift != 0 and s.shift != 12) return .invalid_relocation;
                } else if (s.shift != 0) {
                    return .invalid_relocation;
                }
            } else {
                return .invalid_relocation;
            }
        },
        .absolute => {
            if (s.got or s.thread) return .invalid_relocation;
            if (id != .movz_x_imm16_hw and id != .movk_x_imm16_hw) return .invalid_relocation;
            if (s.pieces[0].lo != 5 or s.pieces[0].len != 16 or s.pieces[1].len != 0) return .invalid_relocation;
            if (s.shift != 0 and s.shift != 16 and s.shift != 32 and s.shift != 48) return .invalid_relocation;
        },
        .pcrel_hi20, .pcrel_lo12 => return .invalid_relocation,
    }
    return null;
}

fn a64Refuse(options: Options, offset: u32, instruction: []const u8, reason: Reason, expected: i64, actual: i64, register: ?[]const u8) Outcome {
    return .{ .refused = .{
        .target = .aarch64,
        .function = options.function,
        .offset = offset,
        .instruction = instruction,
        .reason = reason,
        .expected = expected,
        .actual = actual,
        .register = register,
    } };
}

fn a64ClobbersSaved(state: *const A64State, start: i64, end: i64, allow_idx: ?u5) ?u5 {
    for (state.saved_slot, 0..) |slot, k| {
        if (slot == no_offset) continue;
        if (allow_idx) |allowed| if (allowed == k) continue;
        if (overlaps(start, end, slot, @as(i64, slot) + 8)) return @intCast(k);
    }
    return null;
}

const a64_reloc_bit: u16 = 0x8000;
const a64_table_bit: u16 = 0x4000;
const a64_id_mask: u16 = 0x3fff;

comptime {
    std.debug.assert(a64_meta.len <= a64_id_mask);
}

fn verifyA64(
    scratch: Allocator,
    bytes: []const u8,
    relocs: []const layout.Code.Reloc,
    options: Options,
) Allocator.Error!Outcome {
    if ((bytes.len & 3) != 0) {
        return a64Refuse(options, @intCast(bytes.len & ~@as(usize, 3)), "", .undecodable, 4, @intCast(bytes.len & 3), null);
    }
    const allowed_features: u8 = @bitCast(options.aarch64_features);
    if (!tablesFit(bytes, options)) return a64Refuse(options, 0, "table", .branch_outside, @intCast(bytes.len), 0, null);
    const inst_count = bytes.len >> 2;
    const ids = try scratch.alloc(u16, inst_count);
    @memset(ids, 0);
    for (options.tables) |t| {
        const start_idx: usize = @intCast(t.at >> 2);
        const word_count: usize = (@as(usize, t.count) * t.entryBytes()) >> 2;
        @memset(ids[start_idx .. start_idx + word_count], a64_table_bit);
    }
    for (options.tables) |t| {
        if ((t.jump & 3) != 0 or (ids[t.jump >> 2] & a64_table_bit) != 0) {
            return a64Refuse(options, t.jump, "table", .branch_outside, @intCast(bytes.len), t.jump, null);
        }
    }
    var observed_features: u32 = 0;

    for (0..inst_count) |k| {
        if ((ids[k] & a64_table_bit) != 0) continue;
        const off: u32 = @intCast(k << 2);
        const w = std.mem.readInt(u32, bytes[off..][0..4], .little);
        const id = a64_spec.identify(w) orelse return a64Refuse(options, off, "", .undecodable, 0, w, null);
        const id_num = @backingInt(id);
        const meta = a64_meta[id_num];
        if (meta.needs_slow_check) {
            _ = a64_spec.decodeAs(id, w) catch |err| {
                const reason: Reason = switch (err) {
                    error.NonCanonical => .non_canonical,
                    error.Unpredictable => .unpredictable,
                    else => .undecodable,
                };
                return a64Refuse(options, off, meta.mnemonic, reason, 0, w, null);
            };
        }
        if ((meta.features & ~allowed_features) != 0) {
            return a64Refuse(options, off, meta.mnemonic, .unsupported_feature, allowed_features, meta.features, null);
        }
        observed_features |= meta.features;
        ids[k] = id_num;
    }

    for (relocs) |r| {
        if (options.symbol_count) |count| {
            const is_helper = r.symbol >= cache_mod.helper_sym_base and r.symbol - cache_mod.helper_sym_base < cache_mod.helper_names.len;
            if (r.symbol >= count and !is_helper and r.symbol != layout.Code.Reloc.own) {
                return a64Refuse(options, r.offset, "", .invalid_relocation, @intCast(count), r.symbol, null);
            }
        }
        if (tableEntry(options, r)) continue;
        if (r.offset >= bytes.len) {
            return a64Refuse(options, r.offset, "", .relocation_out_of_bounds, @intCast(bytes.len), r.offset, null);
        }
        if ((r.offset & 3) != 0) {
            return a64Refuse(options, r.offset, "", .relocation_misaligned, 0, r.offset & 3, null);
        }
        const idx = r.offset >> 2;
        const entry = ids[idx];
        if ((entry & a64_table_bit) != 0) {
            return a64Refuse(options, r.offset, "", .relocation_out_of_bounds, @intCast(bytes.len), r.offset, null);
        }
        const id_num = entry & a64_id_mask;
        const meta = a64_meta[id_num];
        if ((entry & a64_reloc_bit) != 0) {
            return a64Refuse(options, r.offset, meta.mnemonic, .overlapping_relocation, 1, 2, null);
        }
        if (a64RelocValid(r, @fromBackingInt(id_num), meta)) |reason| {
            return a64Refuse(options, r.offset, meta.mnemonic, reason, 4, @as(i64, r.site.at) + r.site.bytes, null);
        }
        ids[idx] = entry | a64_reloc_bit;
    }
    if (try checkRelocWindowsDisjoint(scratch, relocs, .aarch64, options.function)) |refusal| {
        return .{ .refused = refusal };
    }

    const leader_id = try scratch.alloc(u32, inst_count);
    @memset(leader_id, none_u32);
    const direct = (options.direct_entry orelse 0) >> 2;
    if ((ids[0] & a64_table_bit) != 0 or direct >= inst_count or (ids[direct] & a64_table_bit) != 0) {
        return a64Refuse(options, options.direct_entry orelse 0, "", .branch_outside, @intCast(bytes.len), options.direct_entry orelse 0, null);
    }
    var leader_count = entryLeaders(leader_id, direct);

    for (ids, 0..) |entry, k| {
        if ((entry & a64_table_bit) != 0) continue;
        const meta = a64_meta[entry & a64_id_mask];
        if ((meta.control == .jump or meta.control == .branch) and (entry & a64_reloc_bit) == 0) {
            const off: u32 = @intCast(k << 2);
            const w = std.mem.readInt(u32, bytes[off..][0..4], .little);
            const rel = a64RelOffset(meta.rel_field, w);
            const target = @as(i64, off) + rel;
            if (target < 0 or target >= @as(i64, @intCast(bytes.len))) {
                return a64Refuse(options, off, meta.mnemonic, .branch_outside, @intCast(bytes.len), target, null);
            }
            if ((target & 3) != 0) {
                return a64Refuse(options, off, meta.mnemonic, .branch_misaligned, 0, target, null);
            }
            const target_idx: usize = @intCast(target >> 2);
            if ((ids[target_idx] & a64_table_bit) != 0) {
                return a64Refuse(options, off, meta.mnemonic, .branch_outside, @intCast(bytes.len), target, null);
            }
            if (leader_id[target_idx] == none_u32) {
                leader_id[target_idx] = leader_count;
                leader_count += 1;
            }
        }
    }

    for (options.tables) |t| {
        for (0..t.count) |k| {
            const target = tableTarget(bytes, t, k);
            if (target < 0 or target >= @as(i64, @intCast(bytes.len))) return a64Refuse(options, t.jump, "br", .branch_outside, @intCast(bytes.len), target, null);
            if ((target & 3) != 0) return a64Refuse(options, t.jump, "br", .branch_misaligned, 0, target, null);
            const target_idx: usize = @intCast(target >> 2);
            if ((ids[target_idx] & a64_table_bit) != 0) return a64Refuse(options, t.jump, "br", .branch_outside, @intCast(bytes.len), target, null);
            if (leader_id[target_idx] == none_u32) {
                leader_id[target_idx] = leader_count;
                leader_count += 1;
            }
        }
    }

    const states = try scratch.alloc(A64State, leader_count);
    for (states) |*s| s.* = .{};
    var work: std.ArrayList(u32) = .empty;
    try work.ensureTotalCapacity(scratch, leader_count);
    try seedEntries(scratch, states, &work, direct);

    const counted = try scratch.alloc(bool, inst_count);
    @memset(counted, false);

    const darwin_carry_bit = flagBits(a64_spec.Flags.Set, .initMany(&.{.c}));
    const caller_known_mask: u32 = ~@as(u32, 0x0007_ffff);

    var report: Report = .{ .observed_features = observed_features };
    while (work.pop()) |start_idx| {
        var idx: usize = start_idx;
        var state = states[leader_id[start_idx]];
        var known: [32]u64 = @splat(0);
        var known_mask: u32 = 0;
        var first = true;
        while (true) {
            if (idx >= inst_count or (ids[idx] & a64_table_bit) != 0) {
                const end_off: u32 = @intCast(idx << 2);
                return a64Refuse(options, end_off, "", .falls_off_end, 0, end_off, null);
            }
            if (!first and leader_id[idx] != none_u32) {
                known_mask = 0;
                const lid = leader_id[idx];
                if (!states[lid].visited) {
                    states[lid] = state;
                    states[lid].visited = true;
                } else switch (states[lid].mergeFrom(state)) {
                    .mismatch => return a64Refuse(options, @intCast(idx << 2), a64_meta[ids[idx] & a64_id_mask].mnemonic, .inconsistent_join, states[lid].sp, state.sp, null),
                    .unchanged => break,
                    .narrowed => state = states[lid],
                }
            }
            first = false;
            const off: u32 = @intCast(idx << 2);
            const entry = ids[idx];
            const id_num = entry & a64_id_mask;
            const id: a64_spec.Id = @fromBackingInt(id_num);
            const meta = a64_meta[id_num];
            const relocated = (entry & a64_reloc_bit) != 0;
            const w = std.mem.readInt(u32, bytes[off..][0..4], .little);
            if (!counted[idx]) {
                counted[idx] = true;
                report.instructions += 1;
            }

            var needed_flags: u8 = meta.flags_read;
            if (meta.flags_condition) {
                const cond: u4 = @truncate(w >> meta.cond_shift);
                needed_flags |= a64_cond_reads[cond];
            }
            if ((needed_flags & ~state.live_flags) != 0) {
                return a64Refuse(options, off, meta.mnemonic, .flags_clobbered, needed_flags, state.live_flags, null);
            }

            var handled = false;
            switch (id) {
                .add_xsp_xsp_imm12_sh, .sub_xsp_xsp_imm12_sh => {
                    const rd: u5 = @truncate(w);
                    if (rd == 31 or rd == 29) {
                        handled = true;
                        const rn: u5 = @truncate(w >> 5);
                        const imm12: i64 = @intCast((w >> 10) & 0xfff);
                        const sh: u1 = @truncate(w >> 22);
                        const amount = imm12 << @intCast(12 * @as(u6, sh));
                        const signed = if (id == .sub_xsp_xsp_imm12_sh) -amount else amount;
                        if (rd == 31) {
                            const from: i64 = if (rn == 31) state.sp else if (rn == 29) blk_fp: {
                                if (!state.hasFramePointer()) return a64Refuse(options, off, meta.mnemonic, .frame_unknown, 0, -1, "x29");
                                break :blk_fp state.fp;
                            } else return a64Refuse(options, off, meta.mnemonic, .stack_write, 31, rn, "sp");
                            const next_sp = from + signed;
                            if (next_sp > 0 or next_sp < std.math.minInt(i32) + 16) {
                                return a64Refuse(options, off, meta.mnemonic, .frame_out_of_bounds, 0, next_sp, "sp");
                            }
                            state.sp = @intCast(next_sp);
                            state.clearPopped();
                        } else {
                            if (state.saved_slot[a64_fp_ci] == no_offset) {
                                return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 1, 0, "x29");
                            }
                            state.reg_entry_mask &= ~(@as(u32, 1) << a64_fp_ci);
                            known_mask &= ~(@as(u32, 1) << 29);
                            if (rn == 31 and signed == 0) {
                                state.fp = state.sp;
                            } else {
                                state.fp = general_rbp;
                            }
                        }
                    }
                },
                .add_xsp_xsp_x_imm3_uxtx, .sub_xsp_xsp_x_imm3_uxtx => {
                    const rd: u5 = @truncate(w);
                    if (rd == 31) {
                        handled = true;
                        const rn: u5 = @truncate(w >> 5);
                        const rm: u5 = @truncate(w >> 16);
                        const imm3: u3 = @truncate(w >> 10);
                        if (rn != 31 or imm3 != 0) {
                            return a64Refuse(options, off, meta.mnemonic, .stack_write, 31, rn, "sp");
                        }
                        if ((known_mask & (@as(u32, 1) << rm)) == 0) {
                            return a64Refuse(options, off, meta.mnemonic, .stack_write, 1, 0, "sp");
                        }
                        const amount: i64 = @bitCast(known[rm]);
                        const next_sp = @as(i64, state.sp) + (if (id == .sub_xsp_xsp_x_imm3_uxtx) -amount else amount);
                        if (next_sp > 0 or next_sp < std.math.minInt(i32) + 16) {
                            return a64Refuse(options, off, meta.mnemonic, .frame_out_of_bounds, 0, next_sp, "sp");
                        }
                        state.sp = @intCast(next_sp);
                        state.clearPopped();
                    }
                },
                .movz_x_imm16_hw => {
                    handled = true;
                    const rd: u5 = @truncate(w);
                    if (a64CalleeIndex(a64_spec.gpr, rd)) |ci| {
                        if (state.saved_slot[ci] == no_offset) return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 1, 0, a64_callee_names[ci]);
                        state.reg_entry_mask &= ~(@as(u32, 1) << ci);
                        if (rd == 29) state.fp = general_rbp;
                    }
                    if (rd < 31) {
                        const imm16: u64 = (w >> 5) & 0xffff;
                        const hw: u6 = @as(u6, @as(u2, @truncate(w >> 21))) * 16;
                        known[rd] = imm16 << hw;
                        known_mask |= @as(u32, 1) << rd;
                    }
                },
                .movn_x_imm16_hw => {
                    handled = true;
                    const rd: u5 = @truncate(w);
                    if (a64CalleeIndex(a64_spec.gpr, rd)) |ci| {
                        if (state.saved_slot[ci] == no_offset) return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 1, 0, a64_callee_names[ci]);
                        state.reg_entry_mask &= ~(@as(u32, 1) << ci);
                        if (rd == 29) state.fp = general_rbp;
                    }
                    if (rd < 31) {
                        const imm16: u64 = (w >> 5) & 0xffff;
                        const hw: u6 = @as(u6, @as(u2, @truncate(w >> 21))) * 16;
                        known[rd] = ~(imm16 << hw);
                        known_mask |= @as(u32, 1) << rd;
                    }
                },
                .movk_x_imm16_hw => {
                    handled = true;
                    const rd: u5 = @truncate(w);
                    if (a64CalleeIndex(a64_spec.gpr, rd)) |ci| {
                        if (state.saved_slot[ci] == no_offset) return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 1, 0, a64_callee_names[ci]);
                        state.reg_entry_mask &= ~(@as(u32, 1) << ci);
                        if (rd == 29) state.fp = general_rbp;
                    }
                    if (rd < 31 and (known_mask & (@as(u32, 1) << rd)) != 0) {
                        const imm16: u64 = (w >> 5) & 0xffff;
                        const hw: u6 = @as(u6, @as(u2, @truncate(w >> 21))) * 16;
                        known[rd] = (known[rd] & ~(@as(u64, 0xffff) << hw)) | (imm16 << hw);
                    }
                },
                .orr_xsp_x_bimm64 => {
                    const rd: u5 = @truncate(w);
                    const rn: u5 = @truncate(w >> 5);
                    if (rd < 31 and rn == 31) {
                        handled = true;
                        if (a64CalleeIndex(a64_spec.gpr, rd)) |ci| {
                            if (state.saved_slot[ci] == no_offset) return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 1, 0, a64_callee_names[ci]);
                            state.reg_entry_mask &= ~(@as(u32, 1) << ci);
                            if (rd == 29) state.fp = general_rbp;
                        }
                        if (a64_spec.decodeAs(id, w)) |decoded| {
                            known[rd] = @bitCast(decoded.inst.operands[2].imm);
                            known_mask |= @as(u32, 1) << rd;
                        } else |_| {
                            known_mask &= ~(@as(u32, 1) << rd);
                        }
                    }
                },
                else => {},
            }

            if (!handled and meta.mem_kind != .none) {
                const base: u5 = @truncate(w >> 5);
                const mem_off = a64MemOffset(meta.mem_kind, meta.mem_scale, w);
                const is_pair = meta.mem_kind == .pair or meta.mem_kind == .pair_pre or meta.mem_kind == .pair_post;
                if (is_pair) {
                    const elem: i64 = meta.mem_bytes;
                    if (state.isFrameBase(base)) {
                        handled = true;
                        var access_sp: i64 = state.sp;
                        var addr: i64 = 0;
                        if (base == 31) {
                            if (meta.mem_kind == .pair_pre) {
                                const next_sp = @as(i64, state.sp) + mem_off;
                                if (next_sp > 0 or next_sp < std.math.minInt(i32) + 16) {
                                    return a64Refuse(options, off, meta.mnemonic, .frame_out_of_bounds, 0, next_sp, "sp");
                                }
                                state.sp = @intCast(next_sp);
                                access_sp = state.sp;
                                addr = state.sp;
                            } else if (meta.mem_kind == .pair_post) {
                                access_sp = state.sp;
                                addr = state.sp;
                            } else {
                                addr = @as(i64, state.sp) + mem_off;
                            }
                        } else {
                            if (meta.mem_kind != .pair) return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 0, mem_off, "x29");
                            if (!state.hasFramePointer()) return a64Refuse(options, off, meta.mnemonic, .frame_unknown, 0, -1, "x29");
                            addr = @as(i64, state.fp) + mem_off;
                        }
                        if (addr < access_sp) return a64Refuse(options, off, meta.mnemonic, .frame_out_of_bounds, access_sp, addr, null);
                        const rt1: u5 = @truncate(w);
                        const rt2: u5 = @truncate(w >> 10);
                        const regs = [2]struct { r: u5, class: u8 }{
                            .{ .r = rt1, .class = meta.op0_class },
                            .{ .r = rt2, .class = meta.op1_class },
                        };
                        if (meta.mem_access.writes()) {
                            if (addr + 2 * elem > 0) return a64Refuse(options, off, meta.mnemonic, .frame_out_of_bounds, 0, addr + 2 * elem, null);
                            for (regs, 0..) |item, half| {
                                const h_addr = addr + @as(i64, @intCast(half)) * elem;
                                const ci = a64CalleeIndex(item.class, item.r);
                                const saving = if (ci) |c| (elem >= 8 and (state.reg_entry_mask & (@as(u32, 1) << c)) != 0 and state.saved_slot[c] == no_offset) else false;
                                if (a64ClobbersSaved(&state, h_addr, h_addr + elem, if (saving) ci else null)) |hit| {
                                    return a64Refuse(options, off, meta.mnemonic, .frame_clobber, state.saved_slot[hit], h_addr, a64_callee_names[hit]);
                                }
                                if (saving) state.saved_slot[ci.?] = @intCast(h_addr);
                            }
                        } else {
                            for (regs, 0..) |item, half| {
                                const h_addr = addr + @as(i64, @intCast(half)) * elem;
                                if (item.class == a64_spec.gpr and item.r < 31) known_mask &= ~(@as(u32, 1) << item.r);
                                if (a64CalleeIndex(item.class, item.r)) |ci| {
                                    const bit = @as(u32, 1) << ci;
                                    const restored = elem >= 8 and state.saved_slot[ci] != no_offset and state.saved_slot[ci] == h_addr;
                                    if (restored) {
                                        state.reg_entry_mask |= bit;
                                    } else {
                                        if (state.saved_slot[ci] == no_offset) {
                                            return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 1, 0, a64_callee_names[ci]);
                                        }
                                        state.reg_entry_mask &= ~bit;
                                    }
                                    if (item.class == a64_spec.gpr and item.r == 29) {
                                        state.fp = if (restored) no_offset else general_rbp;
                                    }
                                }
                            }
                        }
                        if (base == 31 and meta.mem_kind == .pair_post) {
                            const next_sp = @as(i64, state.sp) + mem_off;
                            if (next_sp > 0 or next_sp < std.math.minInt(i32) + 16) {
                                return a64Refuse(options, off, meta.mnemonic, .frame_out_of_bounds, 0, next_sp, "sp");
                            }
                            state.sp = @intCast(next_sp);
                            state.clearPopped();
                        }
                    } else if (meta.mem_kind == .pair_pre or meta.mem_kind == .pair_post) {
                        if (base < 31) known_mask &= ~(@as(u32, 1) << base);
                        if (a64CalleeIndex(a64_spec.gpr, base)) |ci| {
                            if (state.saved_slot[ci] == no_offset) return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 1, 0, a64_callee_names[ci]);
                            state.reg_entry_mask &= ~(@as(u32, 1) << ci);
                            if (base == 29) state.fp = general_rbp;
                        }
                    }
                } else if (meta.mem_kind != .indexed and state.isFrameBase(base)) {
                    const base_off: i64 = if (base == 31) state.sp else blk_fp: {
                        if (!state.hasFramePointer()) return a64Refuse(options, off, meta.mnemonic, .frame_unknown, 0, -1, "x29");
                        break :blk_fp state.fp;
                    };
                    const addr = base_off + mem_off;
                    const size: i64 = meta.mem_bytes;
                    if (addr < state.sp) return a64Refuse(options, off, meta.mnemonic, .frame_out_of_bounds, state.sp, addr, null);
                    const rt: u5 = @truncate(w);
                    if (meta.mem_access == .write) {
                        handled = true;
                        if (addr + size > 0) return a64Refuse(options, off, meta.mnemonic, .frame_out_of_bounds, 0, addr + size, null);
                        const ci = a64CalleeIndex(meta.op0_class, rt);
                        const saving = if (ci) |c| (size >= 8 and (state.reg_entry_mask & (@as(u32, 1) << c)) != 0 and state.saved_slot[c] == no_offset) else false;
                        if (a64ClobbersSaved(&state, addr, addr + size, if (saving) ci else null)) |hit| {
                            return a64Refuse(options, off, meta.mnemonic, .frame_clobber, state.saved_slot[hit], addr, a64_callee_names[hit]);
                        }
                        if (saving) state.saved_slot[ci.?] = @intCast(addr);
                    } else if (meta.mem_access == .read) {
                        handled = true;
                        if (meta.op0_class == a64_spec.gpr and rt < 31) known_mask &= ~(@as(u32, 1) << rt);
                        if (a64CalleeIndex(meta.op0_class, rt)) |ci| {
                            const bit = @as(u32, 1) << ci;
                            const restored = size >= 8 and state.saved_slot[ci] != no_offset and state.saved_slot[ci] == addr;
                            if (restored) {
                                state.reg_entry_mask |= bit;
                            } else {
                                if (state.saved_slot[ci] == no_offset) {
                                    return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 1, 0, a64_callee_names[ci]);
                                }
                                state.reg_entry_mask &= ~bit;
                            }
                            if (meta.op0_class == a64_spec.gpr and rt == 29) {
                                state.fp = if (restored) no_offset else general_rbp;
                            }
                        }
                    } else if (meta.mem_access == .read_write) {
                        if (addr + size > 0) return a64Refuse(options, off, meta.mnemonic, .frame_out_of_bounds, 0, addr + size, null);
                        if (a64ClobbersSaved(&state, addr, addr + size, null)) |hit| {
                            return a64Refuse(options, off, meta.mnemonic, .frame_clobber, state.saved_slot[hit], addr, a64_callee_names[hit]);
                        }
                    }
                }
            }

            if (!handled) {
                for (meta.writes[0..meta.write_count]) |wr| {
                    const r: u5 = @truncate(w >> wr.shift);
                    if (wr.class == a64_spec.gpr) {
                        if (r == 31 and wr.stack_pointer) {
                            return a64Refuse(options, off, meta.mnemonic, .stack_write, state.sp, 0, "sp");
                        }
                        if (r < 31) known_mask &= ~(@as(u32, 1) << r);
                        if (r == 29) state.fp = general_rbp;
                    }
                    if (a64CalleeIndex(wr.class, r)) |ci| {
                        if (state.saved_slot[ci] == no_offset) {
                            return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 1, 0, a64_callee_names[ci]);
                        }
                        state.reg_entry_mask &= ~(@as(u32, 1) << ci);
                    }
                }
                if (meta.implicit_writes_lr) {
                    if (state.saved_slot[a64_lr_ci] == no_offset) {
                        return a64Refuse(options, off, meta.mnemonic, .callee_saved_clobber, 1, 0, "x30");
                    }
                    state.reg_entry_mask &= ~(@as(u32, 1) << a64_lr_ci);
                    known_mask &= ~(@as(u32, 1) << 30);
                }
            }

            const depth: u32 = @intCast(@max(0, -@as(i64, state.sp)));
            report.frame_bytes = @max(report.frame_bytes, depth);

            switch (meta.control) {
                .call, .call_indirect => {
                    if (@mod(state.sp, 16) != 0) {
                        return a64Refuse(options, off, meta.mnemonic, .misaligned_call, 0, @mod(state.sp, 16), "sp");
                    }
                    state.live_flags = 0;
                    known_mask &= caller_known_mask;
                    report.calls += 1;
                },
                .system => {
                    const imm16 = (w >> 5) & 0xffff;
                    if (id == .svc_imm16 and imm16 == 0x80) {
                        state.live_flags = darwin_carry_bit;
                    } else {
                        state.live_flags = 0;
                    }
                    known_mask &= caller_known_mask;
                },
                .ret, .jump_indirect => {
                    if (meta.control == .jump_indirect) if (tableAt(options, off)) |t| {
                        for (0..t.count) |k| {
                            const target_idx: u32 = @intCast(tableTarget(bytes, t, k) >> 2);
                            const lid = leader_id[target_idx];
                            if (!states[lid].visited) {
                                states[lid] = state;
                                states[lid].visited = true;
                                try work.append(scratch, target_idx);
                            } else switch (states[lid].mergeFrom(state)) {
                                .mismatch => return a64Refuse(options, target_idx << 2, a64_meta[ids[target_idx] & a64_id_mask].mnemonic, .inconsistent_join, states[lid].sp, state.sp, null),
                                .unchanged => {},
                                .narrowed => try work.append(scratch, target_idx),
                            }
                        }
                        break;
                    };
                    if (state.sp != 0) {
                        return a64Refuse(options, off, meta.mnemonic, .unbalanced_exit, 0, state.sp, "sp");
                    }
                    if (state.reg_entry_mask != a64_callee_all) {
                        const missing = a64_callee_all & ~state.reg_entry_mask;
                        const first_reg: u5 = @intCast(@ctz(missing));
                        return a64Refuse(options, off, meta.mnemonic, .callee_saved_unrestored, a64_callee_all, state.reg_entry_mask, a64_callee_names[first_reg]);
                    }
                    report.exits += 1;
                    break;
                },
                .trap => break,
                .jump => {
                    if (relocated) {
                        if (state.sp != 0) {
                            return a64Refuse(options, off, meta.mnemonic, .unbalanced_exit, 0, state.sp, "sp");
                        }
                        if (state.reg_entry_mask != a64_callee_all) {
                            const missing = a64_callee_all & ~state.reg_entry_mask;
                            const first_reg: u5 = @intCast(@ctz(missing));
                            return a64Refuse(options, off, meta.mnemonic, .callee_saved_unrestored, a64_callee_all, state.reg_entry_mask, a64_callee_names[first_reg]);
                        }
                        report.exits += 1;
                        break;
                    }
                    const target: usize = @intCast((@as(i64, off) + a64RelOffset(meta.rel_field, w)) >> 2);
                    idx = target;
                    continue;
                },
                .branch => {
                    const target_idx: u32 = @intCast((@as(i64, off) + a64RelOffset(meta.rel_field, w)) >> 2);
                    const lid = leader_id[target_idx];
                    if (!states[lid].visited) {
                        states[lid] = state;
                        states[lid].visited = true;
                        try work.append(scratch, target_idx);
                    } else switch (states[lid].mergeFrom(state)) {
                        .mismatch => return a64Refuse(options, target_idx << 2, a64_meta[ids[target_idx] & a64_id_mask].mnemonic, .inconsistent_join, states[lid].sp, state.sp, null),
                        .unchanged => {},
                        .narrowed => try work.append(scratch, target_idx),
                    }
                },
                .next => {
                    state.live_flags = (state.live_flags & ~meta.flags_undefined) | meta.flags_defined;
                },
            }
            idx += 1;
        }
    }

    if (options.expected_frame_bytes) |expected| {
        if (report.frame_bytes != expected) {
            return a64Refuse(options, 0, "", .frame_bytes_mismatch, expected, report.frame_bytes, "sp");
        }
    }
    return .{ .verified = report };
}

const rv64_callee_count = 25;
const rv64_callee_all: u32 = (@as(u32, 1) << rv64_callee_count) - 1;
const rv64_callee_names = [rv64_callee_count][]const u8{
    "ra",  "s0",  "s1",  "s2",   "s3",   "s4",  "s5",  "s6",  "s7",  "s8",
    "s9",  "s10", "s11", "fs0",  "fs1",  "fs2", "fs3", "fs4", "fs5", "fs6",
    "fs7", "fs8", "fs9", "fs10", "fs11",
};

fn rv64CalleeIdx(class: u8, index: u5) ?u5 {
    if (class == rv64_spec.gpr) {
        return switch (index) {
            1 => 0,
            8 => 1,
            9 => 2,
            18...27 => @intCast(3 + (index - 18)),
            else => null,
        };
    }
    if (class == rv64_spec.fpr) {
        return switch (index) {
            8 => 13,
            9 => 14,
            18...27 => @intCast(15 + (index - 18)),
            else => null,
        };
    }
    return null;
}

const Rv64State = struct {
    visited: bool = false,
    sp: i32 = 0,
    fp: i32 = no_offset,
    reg_entry_mask: u32 = rv64_callee_all,
    saved_slot: [rv64_callee_count]i32 = @splat(no_offset),
    scratch_const: [2]?i64 = .{ null, null },
    scratch_sp_off: [2]?i32 = .{ null, null },

    fn mergeFrom(self: *Rv64State, other: Rv64State) enum { mismatch, unchanged, narrowed } {
        if (self.sp != other.sp) return .mismatch;
        var changed = false;
        if (self.fp != other.fp and self.fp != no_offset) {
            self.fp = no_offset;
            changed = true;
        }
        const next_regs = self.reg_entry_mask & other.reg_entry_mask;
        if (next_regs != self.reg_entry_mask) {
            self.reg_entry_mask = next_regs;
            changed = true;
        }
        for (&self.saved_slot, other.saved_slot) |*a, b| {
            const next_slot = if (a.* == b) a.* else no_offset;
            if (next_slot != a.*) {
                a.* = next_slot;
                changed = true;
            }
        }
        for (0..2) |k| {
            if (self.scratch_const[k] != other.scratch_const[k] and self.scratch_const[k] != null) {
                self.scratch_const[k] = null;
                changed = true;
            }
            if (self.scratch_sp_off[k] != other.scratch_sp_off[k] and self.scratch_sp_off[k] != null) {
                self.scratch_sp_off[k] = null;
                changed = true;
            }
        }
        return if (changed) .narrowed else .unchanged;
    }
};

fn rv64Refuse(options: Options, offset: u32, instruction: []const u8, reason: Reason, expected: i64, actual: i64, register: ?[]const u8) Outcome {
    return .{ .refused = .{
        .target = .riscv64,
        .function = options.function,
        .offset = offset,
        .instruction = instruction,
        .reason = reason,
        .expected = expected,
        .actual = actual,
        .register = register,
    } };
}

fn rv64ClobbersSaved(state: *const Rv64State, start: i64, end: i64, allow_idx: ?u5) ?u5 {
    for (state.saved_slot, 0..) |slot, k| {
        if (slot == no_offset) continue;
        if (allow_idx) |allowed| if (allowed == k) continue;
        if (overlaps(start, end, slot, @as(i64, slot) + 8)) return @intCast(k);
    }
    return null;
}

fn rv64RelocValid(r: layout.Code.Reloc, inst: rv64_spec.Inst) ?Reason {
    if (checkRelocSiteWellFormed(r.site, 4)) |reason| return reason;
    const s = r.site;
    if (s.at != 0 or s.bytes != 4 or s.thread) return .invalid_relocation;
    switch (s.kind) {
        .relative => {
            if (s.got or !s.signed or s.origin != 0 or s.shift != 1) return .invalid_relocation;
            if (!r.branch) return .invalid_relocation;
            if (inst.id == .jal_x_rel20) {
                if (s.pieces[0].lo != 21 or s.pieces[0].len != 10 or s.pieces[1].lo != 20 or s.pieces[1].len != 1 or s.pieces[2].lo != 12 or s.pieces[2].len != 8 or s.pieces[3].lo != 31 or s.pieces[3].len != 1) return .invalid_relocation;
                return null;
            }
            if (rv64_spec.describe(inst.id).control == .branch) {
                if (s.pieces[0].lo != 8 or s.pieces[0].len != 4 or s.pieces[1].lo != 25 or s.pieces[1].len != 6 or s.pieces[2].lo != 7 or s.pieces[2].len != 1 or s.pieces[3].lo != 31 or s.pieces[3].len != 1) return .invalid_relocation;
                return null;
            }
            return .invalid_relocation;
        },
        .pcrel_hi20 => {
            if (r.branch or !s.signed or s.origin != 0 or s.shift != 12) return .invalid_relocation;
            if (inst.id != .auipc_x_rel20) return .invalid_relocation;
            if (s.pieces[0].lo != 12 or s.pieces[0].len != 20 or s.pieces[1].len != 0) return .invalid_relocation;
            return null;
        },
        .pcrel_lo12 => {
            if (r.branch or !s.signed or s.origin != 4 or s.shift != 0) return .invalid_relocation;
            if (s.pieces[0].lo == 20 and s.pieces[0].len == 12 and s.pieces[1].len == 0) {
                return switch (inst.id) {
                    .addi_x_x_imm12, .ld_x_ml64, .lw_x_ml32, .lwu_x_ml32, .lh_x_ml16, .lhu_x_ml16, .lb_x_ml8, .lbu_x_ml8, .flw_fs_ml32, .fld_fd_ml64 => null,
                    else => .invalid_relocation,
                };
            }
            if (s.pieces[0].lo == 7 and s.pieces[0].len == 5 and s.pieces[1].lo == 25 and s.pieces[1].len == 7 and s.pieces[2].len == 0) {
                return switch (inst.id) {
                    .sd_x_ms64, .sw_x_ms32, .sh_x_ms16, .sb_x_ms8, .fsw_fs_ms32, .fsd_fd_ms64 => null,
                    else => .invalid_relocation,
                };
            }
            return .invalid_relocation;
        },
        .absolute, .page, .page_offset => return .invalid_relocation,
    }
}

fn rv64ScratchIndex(r: u5) ?u1 {
    return switch (r) {
        30 => 0,
        31 => 1,
        else => null,
    };
}

fn verifyRv64(
    scratch: Allocator,
    bytes: []const u8,
    relocs: []const layout.Code.Reloc,
    options: Options,
) Allocator.Error!Outcome {
    if ((bytes.len & 3) != 0) {
        return rv64Refuse(options, @intCast(bytes.len & ~@as(usize, 3)), "", .undecodable, 4, @intCast(bytes.len & 3), null);
    }
    const inst_count = bytes.len >> 2;
    const insts = try scratch.alloc(rv64_spec.Inst, inst_count);
    const has_reloc = try scratch.alloc(bool, inst_count);
    @memset(has_reloc, false);

    for (0..inst_count) |k| {
        const off: u32 = @intCast(k << 2);
        const decoded = rv64_spec.decode(bytes[off..][0..4]) catch |err| {
            const reason: Reason = switch (err) {
                error.NonCanonical => .non_canonical,
                else => .undecodable,
            };
            const w = std.mem.readInt(u32, bytes[off..][0..4], .little);
            return rv64Refuse(options, off, "", reason, 0, w, null);
        };
        const entry = rv64_spec.describe(decoded.inst.id);
        if (!entry.features.within(options.riscv64_features)) {
            return rv64Refuse(options, off, entry.mnemonic, .unsupported_feature, @as(u8, @bitCast(options.riscv64_features)), @as(u8, @bitCast(entry.features)), null);
        }
        insts[k] = decoded.inst;
    }

    for (relocs) |r| {
        if (options.symbol_count) |count| {
            const is_helper = r.symbol >= cache_mod.helper_sym_base and r.symbol - cache_mod.helper_sym_base < cache_mod.helper_names.len;
            if (r.symbol >= count and !is_helper and r.symbol != layout.Code.Reloc.own) {
                return rv64Refuse(options, r.offset, "", .invalid_relocation, @intCast(count), r.symbol, null);
            }
        }
        if (tableEntry(options, r)) continue;
        if (r.offset >= bytes.len) {
            return rv64Refuse(options, r.offset, "", .relocation_out_of_bounds, @intCast(bytes.len), r.offset, null);
        }
        if ((r.offset & 3) != 0) {
            return rv64Refuse(options, r.offset, "", .relocation_misaligned, 4, r.offset & 3, null);
        }
        const k = r.offset >> 2;
        if (rv64RelocValid(r, insts[k])) |reason| {
            return rv64Refuse(options, r.offset, rv64_spec.describe(insts[k].id).mnemonic, reason, 0, @backingInt(r.site.kind), null);
        }
        has_reloc[k] = true;
    }
    if (try checkRelocWindowsDisjoint(scratch, relocs, .riscv64, options.function)) |refusal| {
        return .{ .refused = refusal };
    }

    const leader_id = try scratch.alloc(u32, inst_count);
    @memset(leader_id, none_u32);
    const direct = (options.direct_entry orelse 0) >> 2;
    var leader_count = entryLeaders(leader_id, direct);

    for (0..inst_count) |k| {
        const inst = insts[k];
        const entry = rv64_spec.describe(inst.id);
        const off: u32 = @intCast(k << 2);
        if (has_reloc[k]) continue;
        switch (entry.control) {
            .branch => {
                const target_off = @as(i64, off) + inst.operands[2].rel;
                if (target_off < 0 or target_off >= @as(i64, @intCast(bytes.len))) {
                    return rv64Refuse(options, off, entry.mnemonic, .branch_outside, @intCast(bytes.len), target_off, null);
                }
                if ((target_off & 3) != 0) {
                    return rv64Refuse(options, off, entry.mnemonic, .branch_misaligned, 4, target_off & 3, null);
                }
                const tidx: usize = @intCast(target_off >> 2);
                if (leader_id[tidx] == none_u32) {
                    leader_id[tidx] = leader_count;
                    leader_count += 1;
                }
                if (k + 1 < inst_count and leader_id[k + 1] == none_u32) {
                    leader_id[k + 1] = leader_count;
                    leader_count += 1;
                }
            },
            .jump => {
                const rd = inst.operands[0].reg;
                const target_off = @as(i64, off) + inst.operands[1].rel;
                if (target_off < 0 or target_off >= @as(i64, @intCast(bytes.len))) {
                    return rv64Refuse(options, off, entry.mnemonic, .branch_outside, @intCast(bytes.len), target_off, null);
                }
                if ((target_off & 3) != 0) {
                    return rv64Refuse(options, off, entry.mnemonic, .branch_misaligned, 4, target_off & 3, null);
                }
                if (rd == 0) {
                    const tidx: usize = @intCast(target_off >> 2);
                    if (leader_id[tidx] == none_u32) {
                        leader_id[tidx] = leader_count;
                        leader_count += 1;
                    }
                }
            },
            else => {},
        }
    }

    const states = try scratch.alloc(Rv64State, leader_count);
    @memset(states, .{});
    var work: std.ArrayList(u32) = .empty;
    try seedEntries(scratch, states, &work, direct);

    var report: Report = .{ .instructions = @intCast(inst_count) };

    while (work.pop()) |start_idx| {
        var state = states[leader_id[start_idx]];
        var idx: usize = start_idx;
        while (true) {
            if (idx >= inst_count) {
                return rv64Refuse(options, @intCast(bytes.len), "", .falls_off_end, 0, 0, null);
            }
            if (idx != start_idx and leader_id[idx] != none_u32) {
                const lid = leader_id[idx];
                if (!states[lid].visited) {
                    states[lid] = state;
                    states[lid].visited = true;
                    try work.append(scratch, @intCast(idx));
                } else switch (states[lid].mergeFrom(state)) {
                    .mismatch => return rv64Refuse(options, @intCast(idx << 2), rv64_spec.describe(insts[idx].id).mnemonic, .inconsistent_join, states[lid].sp, state.sp, null),
                    .unchanged => {},
                    .narrowed => try work.append(scratch, @intCast(idx)),
                }
                break;
            }

            const inst = insts[idx];
            const entry = rv64_spec.describe(inst.id);
            const off: u32 = @intCast(idx << 2);
            const relocated = has_reloc[idx];

            var is_load = false;
            var is_store = false;
            var mem_op: rv64_spec.Mem = undefined;
            var mem_width: i64 = 0;
            var data_reg: u5 = 0;
            var data_class: u8 = rv64_spec.gpr;
            for (entry.operands, 0..) |op, k| {
                if (op.kind == .memory) {
                    mem_op = inst.operands[k].mem;
                    mem_width = @intCast(op.bits / 8);
                    is_load = op.access.reads();
                    is_store = op.access.writes();
                } else if (k == 0 and op.kind == .register) {
                    data_reg = inst.operands[k].reg;
                    data_class = op.class;
                }
            }

            if (is_store or is_load) {
                var eff_from_sp: ?i64 = null;
                var from_fp = false;
                if (mem_op.base == 2) {
                    eff_from_sp = mem_op.offset;
                } else if (mem_op.base == 8 and state.fp != no_offset) {
                    eff_from_sp = @as(i64, state.sp) - @as(i64, state.fp) + mem_op.offset;
                    from_fp = true;
                } else if (rv64ScratchIndex(mem_op.base)) |si| {
                    if (state.scratch_sp_off[si]) |so| {
                        eff_from_sp = @as(i64, so) + mem_op.offset;
                    }
                }
                if (eff_from_sp) |sp_off| {
                    const slot_from_entry = sp_off - @as(i64, state.sp);
                    if (is_store) {
                        if (sp_off < 0 or sp_off + mem_width > @as(i64, state.sp)) {
                            return rv64Refuse(options, off, entry.mnemonic, .frame_out_of_bounds, state.sp, sp_off, "sp");
                        }
                        var saving: ?u5 = null;
                        if (mem_width == 8) {
                            if (rv64CalleeIdx(data_class, data_reg)) |cidx| {
                                if ((state.reg_entry_mask & (@as(u32, 1) << cidx)) != 0 and state.saved_slot[cidx] == no_offset) {
                                    saving = cidx;
                                }
                            }
                        }
                        if (rv64ClobbersSaved(&state, slot_from_entry, slot_from_entry + mem_width, saving)) |victim| {
                            return rv64Refuse(options, off, entry.mnemonic, .frame_clobber, state.saved_slot[victim], slot_from_entry, rv64_callee_names[victim]);
                        }
                        if (saving) |cidx| {
                            state.saved_slot[cidx] = @intCast(slot_from_entry);
                        }
                    } else if (is_load) {
                        if (!from_fp and (sp_off < 0 or sp_off + mem_width > @as(i64, state.sp))) {
                            return rv64Refuse(options, off, entry.mnemonic, .frame_out_of_bounds, state.sp, sp_off, "sp");
                        }
                        if (mem_width == 8) {
                            if (rv64CalleeIdx(data_class, data_reg)) |cidx| {
                                if (state.saved_slot[cidx] != no_offset and slot_from_entry == state.saved_slot[cidx]) {
                                    state.reg_entry_mask |= @as(u32, 1) << cidx;
                                    if (cidx == 1) state.fp = no_offset;
                                    idx += 1;
                                    continue;
                                }
                            }
                        }
                    }
                }
            }

            switch (entry.control) {
                .trap => break,
                .branch => {
                    const target_idx: u32 = @intCast((@as(i64, off) + inst.operands[2].rel) >> 2);
                    const lid = leader_id[target_idx];
                    if (!states[lid].visited) {
                        states[lid] = state;
                        states[lid].visited = true;
                        try work.append(scratch, target_idx);
                    } else switch (states[lid].mergeFrom(state)) {
                        .mismatch => return rv64Refuse(options, target_idx << 2, rv64_spec.describe(insts[target_idx].id).mnemonic, .inconsistent_join, states[lid].sp, state.sp, null),
                        .unchanged => {},
                        .narrowed => try work.append(scratch, target_idx),
                    }
                    idx += 1;
                    continue;
                },
                .jump => {
                    const rd = inst.operands[0].reg;
                    if (rd == 1) {
                        if ((state.reg_entry_mask & 1) != 0 and state.saved_slot[0] == no_offset) {
                            return rv64Refuse(options, off, entry.mnemonic, .callee_saved_clobber, 0, 1, "ra");
                        }
                        state.reg_entry_mask &= ~@as(u32, 1);
                        if ((state.sp & 15) != 0) {
                            return rv64Refuse(options, off, entry.mnemonic, .misaligned_call, 0, state.sp & 15, "sp");
                        }
                        state.scratch_const = .{ null, null };
                        state.scratch_sp_off = .{ null, null };
                        report.calls += 1;
                        idx += 1;
                        continue;
                    }
                    if (rd == 0) {
                        if (relocated) {
                            if (state.sp != 0) {
                                return rv64Refuse(options, off, entry.mnemonic, .unbalanced_exit, 0, state.sp, "sp");
                            }
                            if (state.reg_entry_mask != rv64_callee_all) {
                                const missing = rv64_callee_all & ~state.reg_entry_mask;
                                const first_reg: u5 = @intCast(@ctz(missing));
                                return rv64Refuse(options, off, entry.mnemonic, .callee_saved_unrestored, rv64_callee_all, state.reg_entry_mask, rv64_callee_names[first_reg]);
                            }
                            report.exits += 1;
                            break;
                        }
                        const target_idx: u32 = @intCast((@as(i64, off) + inst.operands[1].rel) >> 2);
                        const lid = leader_id[target_idx];
                        if (!states[lid].visited) {
                            states[lid] = state;
                            states[lid].visited = true;
                            try work.append(scratch, target_idx);
                        } else switch (states[lid].mergeFrom(state)) {
                            .mismatch => return rv64Refuse(options, target_idx << 2, rv64_spec.describe(insts[target_idx].id).mnemonic, .inconsistent_join, states[lid].sp, state.sp, null),
                            .unchanged => {},
                            .narrowed => try work.append(scratch, target_idx),
                        }
                        break;
                    }
                    return rv64Refuse(options, off, entry.mnemonic, .callee_saved_clobber, 0, rd, null);
                },
                .jump_indirect => {
                    const rd = inst.operands[0].reg;
                    if (rd == 1) {
                        if ((state.reg_entry_mask & 1) != 0 and state.saved_slot[0] == no_offset) {
                            return rv64Refuse(options, off, entry.mnemonic, .callee_saved_clobber, 0, 1, "ra");
                        }
                        state.reg_entry_mask &= ~@as(u32, 1);
                        if ((state.sp & 15) != 0) {
                            return rv64Refuse(options, off, entry.mnemonic, .misaligned_call, 0, state.sp & 15, "sp");
                        }
                        state.scratch_const = .{ null, null };
                        state.scratch_sp_off = .{ null, null };
                        report.calls += 1;
                        idx += 1;
                        continue;
                    }
                    if (rd == 0) {
                        if (state.sp != 0) {
                            return rv64Refuse(options, off, entry.mnemonic, .unbalanced_exit, 0, state.sp, "sp");
                        }
                        if (state.reg_entry_mask != rv64_callee_all) {
                            const missing = rv64_callee_all & ~state.reg_entry_mask;
                            const first_reg: u5 = @intCast(@ctz(missing));
                            return rv64Refuse(options, off, entry.mnemonic, .callee_saved_unrestored, rv64_callee_all, state.reg_entry_mask, rv64_callee_names[first_reg]);
                        }
                        report.exits += 1;
                        break;
                    }
                    return rv64Refuse(options, off, entry.mnemonic, .callee_saved_clobber, 0, rd, null);
                },
                .system => {
                    idx += 1;
                    continue;
                },
                .next, .call, .call_indirect, .ret => {},
            }

            if (entry.operands.len > 0 and entry.operands[0].kind == .register and entry.operands[0].access.writes()) {
                const rd = inst.operands[0].reg;
                const class = entry.operands[0].class;
                if (class == rv64_spec.gpr and rd == 2) {
                    const next_sp: ?i64 = switch (inst.id) {
                        .addi_x_x_imm12 => if (inst.operands[1].reg == 2)
                            @as(i64, state.sp) - inst.operands[2].imm
                        else if (inst.operands[1].reg == 8 and state.fp != no_offset)
                            @as(i64, state.fp) - inst.operands[2].imm
                        else
                            null,
                        .sub_x_x_x => if (inst.operands[1].reg == 2) blk: {
                            if (rv64ScratchIndex(inst.operands[2].reg)) |si| {
                                if (state.scratch_const[si]) |c| break :blk @as(i64, state.sp) + c;
                            }
                            break :blk null;
                        } else null,
                        .add_x_x_x => blk: {
                            const a = inst.operands[1].reg;
                            const b = inst.operands[2].reg;
                            const other: ?u5 = if (a == 2) b else if (b == 2) a else null;
                            if (other) |o| if (rv64ScratchIndex(o)) |si| if (state.scratch_const[si]) |c| break :blk @as(i64, state.sp) - c;
                            break :blk null;
                        },
                        else => null,
                    };
                    const resolved = next_sp orelse return rv64Refuse(options, off, entry.mnemonic, .frame_unknown, state.sp, 0, "sp");
                    if (resolved < 0 or resolved > std.math.maxInt(i32)) {
                        return rv64Refuse(options, off, entry.mnemonic, .frame_out_of_bounds, 0, resolved, "sp");
                    }
                    state.sp = @intCast(resolved);
                    state.scratch_sp_off = .{ null, null };
                    report.frame_bytes = @max(report.frame_bytes, @as(u32, @intCast(state.sp)));
                } else if (class == rv64_spec.gpr and rd == 8) {
                    if ((state.reg_entry_mask & (@as(u32, 1) << 1)) != 0 and state.saved_slot[1] == no_offset) {
                        return rv64Refuse(options, off, entry.mnemonic, .callee_saved_clobber, 0, 8, "s0");
                    }
                    state.reg_entry_mask &= ~(@as(u32, 1) << 1);
                    state.fp = switch (inst.id) {
                        .addi_x_x_imm12 => if (inst.operands[1].reg == 2) @intCast(@as(i64, state.sp) - inst.operands[2].imm) else no_offset,
                        .add_x_x_x => blk: {
                            const a = inst.operands[1].reg;
                            const b = inst.operands[2].reg;
                            const other: ?u5 = if (a == 2) b else if (b == 2) a else null;
                            if (other) |o| if (rv64ScratchIndex(o)) |si| if (state.scratch_const[si]) |c| break :blk @intCast(@as(i64, state.sp) - c);
                            break :blk no_offset;
                        },
                        else => no_offset,
                    };
                } else if (class == rv64_spec.gpr and rv64ScratchIndex(rd) != null) {
                    const si = rv64ScratchIndex(rd).?;
                    switch (inst.id) {
                        .addi_x_x_imm12 => {
                            const rs1 = inst.operands[1].reg;
                            const imm = inst.operands[2].imm;
                            if (rs1 == 0) {
                                state.scratch_const[si] = imm;
                                state.scratch_sp_off[si] = null;
                            } else if (rs1 == 2) {
                                state.scratch_const[si] = null;
                                state.scratch_sp_off[si] = @intCast(imm);
                            } else if (rs1 == rd) {
                                if (state.scratch_const[si]) |c| state.scratch_const[si] = c +% imm;
                                if (state.scratch_sp_off[si]) |so| state.scratch_sp_off[si] = @intCast(@as(i64, so) + imm);
                            } else {
                                state.scratch_const[si] = null;
                                state.scratch_sp_off[si] = null;
                            }
                        },
                        .lui_x_imm20 => {
                            state.scratch_const[si] = inst.operands[1].imm;
                            state.scratch_sp_off[si] = null;
                        },
                        .addiw_w_w_imm12 => {
                            const rs1 = inst.operands[1].reg;
                            if (rs1 == rd and state.scratch_const[si] != null) {
                                const low32: i32 = @bitCast(@as(u32, @truncate(@as(u64, @bitCast(state.scratch_const[si].?)))));
                                const sum32: i32 = low32 +% @as(i32, @intCast(inst.operands[2].imm));
                                state.scratch_const[si] = sum32;
                            } else {
                                state.scratch_const[si] = null;
                            }
                            state.scratch_sp_off[si] = null;
                        },
                        .slli_x_x_imm6 => {
                            if (inst.operands[1].reg == rd and state.scratch_const[si] != null) {
                                const sh: u6 = @intCast(inst.operands[2].imm);
                                state.scratch_const[si] = @bitCast(@as(u64, @bitCast(state.scratch_const[si].?)) << sh);
                            } else {
                                state.scratch_const[si] = null;
                            }
                            state.scratch_sp_off[si] = null;
                        },
                        .add_x_x_x => {
                            const a = inst.operands[1].reg;
                            const b = inst.operands[2].reg;
                            const other: ?u5 = if (a == 2) b else if (b == 2) a else null;
                            if (other) |o| {
                                if (rv64ScratchIndex(o)) |oi| {
                                    if (state.scratch_const[oi]) |c| {
                                        state.scratch_sp_off[si] = std.math.cast(i32, c);
                                        state.scratch_const[si] = null;
                                    } else {
                                        state.scratch_const[si] = null;
                                        state.scratch_sp_off[si] = null;
                                    }
                                } else {
                                    state.scratch_const[si] = null;
                                    state.scratch_sp_off[si] = null;
                                }
                            } else {
                                state.scratch_const[si] = null;
                                state.scratch_sp_off[si] = null;
                            }
                        },
                        else => {
                            state.scratch_const[si] = null;
                            state.scratch_sp_off[si] = null;
                        },
                    }
                } else if (class == rv64_spec.gpr and rd == 0) {} else if (rv64CalleeIdx(class, rd)) |cidx| {
                    if ((state.reg_entry_mask & (@as(u32, 1) << cidx)) != 0 and state.saved_slot[cidx] == no_offset) {
                        return rv64Refuse(options, off, entry.mnemonic, .callee_saved_clobber, 0, rd, rv64_callee_names[cidx]);
                    }
                    state.reg_entry_mask &= ~(@as(u32, 1) << cidx);
                }
            }

            idx += 1;
        }
    }

    if (options.expected_frame_bytes) |expected| {
        if (report.frame_bytes != expected) {
            return rv64Refuse(options, 0, "", .frame_bytes_mismatch, expected, report.frame_bytes, "sp");
        }
    }
    return .{ .verified = report };
}
