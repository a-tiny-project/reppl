const std = @import("std");
const isa = @import("isa");
const op_table = @import("op_table.zig");
const spec = isa.aarch64.spec;

const Template = spec.Template;
const Step = spec.Step;
const Arg = spec.Arg;
const Id = spec.Id;
const Reg = spec.Reg;

pub const Def = op_table.Def(Template);

pub const x16: Reg = .{ .class = spec.gpr, .index = 16 };
pub const x19: Reg = .{ .class = spec.gpr, .index = 19 };

fn r(k: u8) Arg {
    return .{ .read = k };
}

fn w(k: u8) Arg {
    return .{ .write = k };
}

fn rw(read: u8, write: u8) Arg {
    return .{ .rw = .{ .read = read, .write = write } };
}

fn param(k: u8) Arg {
    return .{ .imm = .{ .param = k } };
}

fn lit(v: i64) Arg {
    return .{ .imm = .{ .literal = v } };
}

fn symbol(comptime kind: isa.machine.Reloc.Mode, comptime shift: u6) Arg {
    return .{ .imm = .{ .symbol = .{ .param = 0, .kind = kind, .shift = shift, .check = kind != .absolute } } };
}

fn got(comptime kind: isa.machine.Reloc.Mode) Arg {
    return .{ .imm = .{ .symbol = .{ .param = 0, .kind = kind, .got = true } } };
}

fn threadEntry(comptime kind: isa.machine.Reloc.Mode) Arg {
    return .{ .imm = .{ .symbol = .{ .param = 0, .kind = kind, .got = true, .thread = true } } };
}

fn threadOffset(comptime shift: u6) Arg {
    return .{ .imm = .{ .symbol = .{ .param = 0, .kind = .page_offset, .shift = shift, .thread = true } } };
}

const target: Arg = .{ .target = 0 };
const zr: Arg = .{ .register = spec.zr };
const discard: Arg = .{ .reserved = spec.zr };
const scratch: Arg = .{ .reserved = x16 };
const through_scratch: Arg = .{ .address = .{ .base = .{ .register = x16 } } };

fn base(k: u8, disp: u8) Arg {
    return .{ .address = .{ .base = .{ .operand = k }, .disp = .{ .param = disp } } };
}

fn at(k: u8) Arg {
    return .{ .address = .{ .base = .{ .operand = k } } };
}

fn indexed(b: u8, i: u8, scale: u3) Arg {
    return .{ .address = .{ .base = .{ .operand = b }, .index = i, .scale = scale } };
}

fn scratchIndexed(i: u8, scale: u2) Arg {
    return .{ .address = .{ .base = .{ .register = x16 }, .index = i, .scale = scale } };
}

fn frame(disp: u8) Arg {
    return .{ .address = .{ .base = .frame, .disp = .{ .param = disp } } };
}

fn frameIndexed(i: u8, scale: u3, disp: u8) Arg {
    return .{ .address = .{ .base = .frame, .index = i, .scale = scale, .disp = .{ .param = disp } } };
}

fn step(id: Id, args: []const Arg) Step {
    return .{ .id = id, .args = args };
}

const D = spec.Role.def;
const U = spec.Role.use;

fn seq(name: [:0]const u8, roles: []const spec.Role, steps: []const Step) Def {
    return .{ .name = name, .forms = &.{.{ .template = .{ .operands = roles, .steps = steps } }} };
}

fn single(name: [:0]const u8, roles: []const spec.Role, s: Step) Def {
    return seq(name, roles, &.{s});
}

fn wide(comptime name: [:0]const u8, comptime first: Id, comptime n: u8) Def {
    comptime {
        var steps: [n]Step = undefined;
        for (0..n) |k| {
            const value = if (n == 4) param(k) else param(2 * k);
            const hw = if (n == 4) lit(k) else param(2 * k + 1);
            steps[k] = if (k == 0)
                step(first, &.{ w(0), value, hw })
            else
                step(.movk_x_imm16_hw, &.{ rw(0, 0), value, hw });
        }
        const final = steps;
        return seq(name, &.{D}, &final);
    }
}

pub const wide_chunks = 4;

const Size = struct {
    name: []const u8,
    load: Id,
    store: Id,
    load_idx: Id,
    store_idx: Id,
    load_sext: ?Id = null,
    load_sext_idx: ?Id = null,
    scale: u2,
};

const sizes = [_]Size{
    .{ .name = "1", .load = .ldrb_w_m8, .store = .strb_w_m8, .load_idx = .ldrb_w_mi8, .store_idx = .strb_w_mi8, .load_sext = .ldrsb_x_m8, .load_sext_idx = .ldrsb_x_mi8, .scale = 0 },
    .{ .name = "2", .load = .ldrh_w_m16, .store = .strh_w_m16, .load_idx = .ldrh_w_mi16, .store_idx = .strh_w_mi16, .load_sext = .ldrsh_x_m16, .load_sext_idx = .ldrsh_x_mi16, .scale = 1 },
    .{ .name = "4", .load = .ldr_w_m32, .store = .str_w_m32, .load_idx = .ldr_w_mi32, .store_idx = .str_w_mi32, .load_sext = .ldrsw_x_m32, .load_sext_idx = .ldrsw_x_mi32, .scale = 2 },
    .{ .name = "8", .load = .ldr_x_m64, .store = .str_x_m64, .load_idx = .ldr_x_mi64, .store_idx = .str_x_mi64, .scale = 3 },
};

const Arith = struct { name: []const u8, imm: Id, reg: Id };

const ariths = [_]Arith{
    .{ .name = "add", .imm = .add_xsp_xsp_imm12_sh, .reg = .add_x_x_x_shift_imm6 },
    .{ .name = "sub", .imm = .sub_xsp_xsp_imm12_sh, .reg = .sub_x_x_x_shift_imm6 },
};

const logicals = [_]struct { name: []const u8, imm: Id, reg: Id }{
    .{ .name = "and", .imm = .and_xsp_x_bimm64, .reg = .and_x_x_x_shift_imm6 },
    .{ .name = "orr", .imm = .orr_xsp_x_bimm64, .reg = .orr_x_x_x_shift_imm6 },
    .{ .name = "eor", .imm = .eor_xsp_x_bimm64, .reg = .eor_x_x_x_shift_imm6 },
};

pub const defs: []const Def = blk: {
    @setEvalBranchQuota(400_000);
    var out: []const Def = &.{
        single("mov_bitmask", &.{D}, step(.orr_xsp_x_bimm64, &.{ w(0), zr, param(0) })),
        single("alu_mul", &.{ D, U, U }, step(.madd_x_x_x_x, &.{ w(0), r(1), r(2), zr })),
        seq("ptr_add_mul_add_lsl", &.{ D, U, U }, &.{
            step(.add_x_x_x_shift_imm6, &.{ w(0), r(2), r(2), lit(0), param(0) }),
            step(.add_x_x_x_shift_imm6, &.{ w(0), r(1), r(0), lit(0), param(1) }),
        }),
        single("alu_ands", &.{ D, U, U }, step(.ands_x_x_x_shift_imm6, &.{ w(0), r(1), r(2), lit(0), lit(0) })),
        single("ands_imm", &.{ D, U }, step(.ands_x_x_bimm64, &.{ w(0), r(1), param(0) })),
        seq("adds_imm", &.{ D, U }, &.{step(.adds_x_xsp_imm12_sh, &.{ w(0), r(1), param(0), param(1) })}),
        seq("subs_imm", &.{ D, U }, &.{step(.subs_x_xsp_imm12_sh, &.{ w(0), r(1), param(0), param(1) })}),
        seq("cmp_imm", &.{U}, &.{step(.subs_x_xsp_imm12_sh, &.{ discard, r(0), param(0), param(1) })}),
        seq("cmn_imm", &.{U}, &.{step(.adds_x_xsp_imm12_sh, &.{ discard, r(0), param(0), param(1) })}),
        seq("cmp32_imm", &.{U}, &.{step(.subs_w_wsp_imm12_sh, &.{ discard, r(0), param(0), param(1) })}),
        seq("cmn32_imm", &.{U}, &.{step(.adds_w_wsp_imm12_sh, &.{ discard, r(0), param(0), param(1) })}),
        seq("adds", &.{ D, U, U }, &.{step(.adds_x_x_x_shift_imm6, &.{ w(0), r(1), r(2), lit(0), lit(0) })}),
        seq("subs", &.{ D, U, U }, &.{step(.subs_x_x_x_shift_imm6, &.{ w(0), r(1), r(2), lit(0), lit(0) })}),
        seq("cmp", &.{ U, U }, &.{step(.subs_x_x_x_shift_imm6, &.{ discard, r(0), r(1), lit(0), lit(0) })}),
        seq("cmp32", &.{ U, U }, &.{step(.subs_w_w_w_shift_imm5, &.{ discard, r(0), r(1), lit(0), lit(0) })}),
        seq("tst_imm", &.{U}, &.{step(.ands_x_x_bimm64, &.{ discard, r(0), param(0) })}),
        seq("tst32_imm", &.{U}, &.{step(.ands_w_w_bimm32, &.{ discard, r(0), param(0) })}),
        seq("tst_reg", &.{ U, U }, &.{step(.ands_x_x_x_shift_imm6, &.{ discard, r(0), r(1), lit(0), lit(0) })}),
        seq("tst32_reg", &.{ U, U }, &.{step(.ands_w_w_w_shift_imm5, &.{ discard, r(0), r(1), lit(0), lit(0) })}),
        seq("tst_imm_eq_set", &.{ D, U }, &.{
            step(.ands_x_x_bimm64, &.{ discard, r(1), param(0) }),
            step(.csinc_x_x_x_cond, &.{ w(0), zr, zr, lit(ne) }),
        }),
        seq("tst_imm_ne_set", &.{ D, U }, &.{
            step(.ands_x_x_bimm64, &.{ discard, r(1), param(0) }),
            step(.csinc_x_x_x_cond, &.{ w(0), zr, zr, lit(eq) }),
        }),
        seq("tst32_imm_set", &.{ D, U }, &.{
            step(.ands_w_w_bimm32, &.{ discard, r(1), param(1) }),
            step(.csinc_w_w_w_cond, &.{ w(0), zr, zr, param(0) }),
        }),
        seq("tst_reg_set", &.{ D, U, U }, &.{
            step(.ands_x_x_x_shift_imm6, &.{ discard, r(1), r(2), lit(0), lit(0) }),
            step(.csinc_x_x_x_cond, &.{ w(0), zr, zr, param(0) }),
        }),
        seq("tst32_reg_set", &.{ D, U, U }, &.{
            step(.ands_w_w_w_shift_imm5, &.{ discard, r(1), r(2), lit(0), lit(0) }),
            step(.csinc_w_w_w_cond, &.{ w(0), zr, zr, param(0) }),
        }),
        seq("cmp_asr63", &.{ U, U }, &.{step(.subs_x_x_x_shift_imm6, &.{ discard, r(0), r(1), lit(2), lit(63) })}),
        single("smulh", &.{ D, U, U }, step(.smulh_x_x_x, &.{ w(0), r(1), r(2) })),
        single("csinc_zr", &.{D}, step(.csinc_x_x_x_cond, &.{ w(0), zr, zr, param(0) })),
        single("csel", &.{ D, U, U }, step(.csel_x_x_x_cond, &.{ w(0), r(1), r(2), param(0) })),
        single("fcsel", &.{ D, U, U }, step(.fcsel_d_d_d_cond, &.{ w(0), r(1), r(2), param(0) })),
        single("sdiv", &.{ D, U, U }, step(.sdiv_x_x_x, &.{ w(0), r(1), r(2) })),
        single("udiv", &.{ D, U, U }, step(.udiv_x_x_x, &.{ w(0), r(1), r(2) })),
        single("msub", &.{ D, U, U, U }, step(.msub_x_x_x_x, &.{ w(0), r(1), r(2), r(3) })),
        single("msub32", &.{ D, U, U, U }, step(.msub_w_w_w_w, &.{ w(0), r(1), r(2), r(3) })),
        single("umull", &.{ D, U, U }, step(.umaddl_x_w_w_x, &.{ w(0), r(1), r(2), zr })),
        single("smull", &.{ D, U, U }, step(.smaddl_x_w_w_x, &.{ w(0), r(1), r(2), zr })),
        single("ubfm", &.{ D, U }, step(.ubfm_x_x_imm6_imm6, &.{ w(0), r(1), param(0), param(1) })),
        single("sbfm", &.{ D, U }, step(.sbfm_x_x_imm6_imm6, &.{ w(0), r(1), param(0), param(1) })),
        single("b_cond", &.{}, step(.b_rel19_cond, &.{ target, param(0) })),
        single("cbz", &.{U}, step(.cbz_x_rel19, &.{ r(0), target })),
        single("cbnz", &.{U}, step(.cbnz_x_rel19, &.{ r(0), target })),
        seq("tst_imm_eq", &.{U}, &.{
            step(.ands_x_x_bimm64, &.{ discard, r(0), param(0) }),
            step(.b_rel19_cond, &.{ target, lit(eq) }),
        }),
        seq("tst_imm_ne", &.{U}, &.{
            step(.ands_x_x_bimm64, &.{ discard, r(0), param(0) }),
            step(.b_rel19_cond, &.{ target, lit(ne) }),
        }),
        seq("tst32_imm_eq", &.{U}, &.{
            step(.ands_w_w_bimm32, &.{ discard, r(0), param(0) }),
            step(.b_rel19_cond, &.{ target, lit(eq) }),
        }),
        seq("tst32_imm_ne", &.{U}, &.{
            step(.ands_w_w_bimm32, &.{ discard, r(0), param(0) }),
            step(.b_rel19_cond, &.{ target, lit(ne) }),
        }),
        seq("tst_reg_jcc", &.{ U, U }, &.{
            step(.ands_x_x_x_shift_imm6, &.{ discard, r(0), r(1), lit(0), lit(0) }),
            step(.b_rel19_cond, &.{ target, param(0) }),
        }),
        seq("tst32_reg_jcc", &.{ U, U }, &.{
            step(.ands_w_w_w_shift_imm5, &.{ discard, r(0), r(1), lit(0), lit(0) }),
            step(.b_rel19_cond, &.{ target, param(0) }),
        }),
        single("mov_from_sp", &.{D}, step(.add_xsp_xsp_imm12_sh, &.{ w(0), .{ .register = .{ .class = spec.stack, .index = 0 } }, lit(0), lit(0) })),
        seq("global_addr", &.{D}, &.{
            step(.adrp_x_page21, &.{ w(0), symbol(.page, 0) }),
            step(.add_xsp_xsp_imm12_sh, &.{ w(0), r(0), symbol(.page_offset, 0), lit(0) }),
        }),
        seq("got_addr", &.{D}, &.{
            step(.adrp_x_page21, &.{ scratch, got(.page) }),
            step(.ldr_x_m64, &.{ w(0), .{ .address = .{ .base = .{ .register = x16 }, .disp = got(.page_offset).imm } } }),
        }),
        seq("thread_descriptor", &.{D}, &.{
            step(.adrp_x_page21, &.{ scratch, threadEntry(.page) }),
            step(.ldr_x_m64, &.{ w(0), .{ .address = .{ .base = .{ .register = x16 }, .disp = threadEntry(.page_offset).imm } } }),
        }),
        seq("thread_addr", &.{D}, &.{
            step(.mrs_x_tpidr_el0, &.{w(0)}),
            step(.add_xsp_xsp_imm12_sh, &.{ w(0), r(0), threadOffset(12), lit(1) }),
            step(.add_xsp_xsp_imm12_sh, &.{ w(0), r(0), threadOffset(0), lit(0) }),
        }),
        single("load_d", &.{ D, U }, step(.ldr_d_m64, &.{ w(0), base(1, 0) })),
        single("store_d", &.{ U, U }, step(.str_d_m64, &.{ r(0), base(1, 0) })),
        single("fmov_dx", &.{ D, U }, step(.fmov_d_x, &.{ w(0), r(1) })),
        single("fmov_xd", &.{ D, U }, step(.fmov_x_d, &.{ w(0), r(1) })),
        single("vec_add", &.{ D, U, U }, step(.add_d_d_d, &.{ w(0), r(1), r(2) })),
        single("vec_sub", &.{ D, U, U }, step(.sub_d_d_d, &.{ w(0), r(1), r(2) })),
        single("vec_eor", &.{ D, U, U }, step(.eor_d_d_d_8b, &.{ w(0), r(1), r(2) })),
    };
    for (1..wide_chunks + 1) |n| out = out ++ &[_]Def{
        wide(std.fmt.comptimePrint("movz_{d}", .{n}), .movz_x_imm16_hw, n),
        wide(std.fmt.comptimePrint("movn_{d}", .{n}), .movn_x_imm16_hw, n),
    };
    for (ariths) |a| out = out ++ &[_]Def{
        single("alu_" ++ a.name, &.{ D, U, U }, step(a.reg, &.{ w(0), r(1), r(2), lit(0), lit(0) })),
        single("alu_" ++ a.name ++ "_lsl", &.{ D, U, U }, step(a.reg, &.{ w(0), r(1), r(2), lit(0), param(0) })),
        single("alu_" ++ a.name ++ "_lsr", &.{ D, U, U }, step(a.reg, &.{ w(0), r(1), r(2), lit(1), param(0) })),
        single("alu_" ++ a.name ++ "_asr", &.{ D, U, U }, step(a.reg, &.{ w(0), r(1), r(2), lit(2), param(0) })),
        single(a.name ++ "_imm", &.{ D, U }, step(a.imm, &.{ w(0), r(1), param(0), param(1) })),
    };
    out = out ++ &[_]Def{
        single("add_uxtw", &.{ D, U, U }, step(.add_xsp_xsp_w_imm3_uxtw, &.{ w(0), r(1), r(2), param(0) })),
        single("sub_uxtw", &.{ D, U, U }, step(.sub_xsp_xsp_w_imm3_uxtw, &.{ w(0), r(1), r(2), param(0) })),
        single("add_sxtw", &.{ D, U, U }, step(.add_xsp_xsp_w_imm3_sxtw, &.{ w(0), r(1), r(2), param(0) })),
        single("sub_sxtw", &.{ D, U, U }, step(.sub_xsp_xsp_w_imm3_sxtw, &.{ w(0), r(1), r(2), param(0) })),
    };
    for (logicals) |l| out = out ++ &[_]Def{
        single("alu_" ++ l.name, &.{ D, U, U }, step(l.reg, &.{ w(0), r(1), r(2), lit(0), lit(0) })),
        single("alu_" ++ l.name ++ "_lsl", &.{ D, U, U }, step(l.reg, &.{ w(0), r(1), r(2), lit(0), param(0) })),
        single("alu_" ++ l.name ++ "_lsr", &.{ D, U, U }, step(l.reg, &.{ w(0), r(1), r(2), lit(1), param(0) })),
        single("alu_" ++ l.name ++ "_asr", &.{ D, U, U }, step(l.reg, &.{ w(0), r(1), r(2), lit(2), param(0) })),
        single(l.name ++ "_imm", &.{ D, U }, step(l.imm, &.{ w(0), r(1), param(0) })),
    };
    for (sizes) |s| {
        out = out ++ &[_]Def{
            single("mload_" ++ s.name, &.{ D, U }, step(s.load, &.{ w(0), base(1, 0) })),
            single("mstore_" ++ s.name, &.{ U, U }, step(s.store, &.{ r(0), base(1, 0) })),
            single("mclear_" ++ s.name, &.{U}, step(s.store, &.{ zr, base(0, 0) })),
            single("mload_idx_" ++ s.name, &.{ D, U, U }, step(s.load_idx, &.{ w(0), indexed(1, 2, s.scale) })),
            single("mstore_idx_" ++ s.name, &.{ U, U, U }, step(s.store_idx, &.{ r(0), indexed(1, 2, s.scale) })),
            single("mclear_idx_" ++ s.name, &.{ U, U }, step(s.store_idx, &.{ zr, indexed(0, 1, s.scale) })),
            single("fload_" ++ s.name, &.{D}, step(s.load, &.{ w(0), frame(0) })),
            single("fstore_" ++ s.name, &.{U}, step(s.store, &.{ r(0), frame(0) })),
            single("fclear_" ++ s.name, &.{}, step(s.store, &.{ zr, frame(0) })),
            single("fload_idx_" ++ s.name, &.{ D, U }, step(s.load_idx, &.{ w(0), frameIndexed(1, s.scale, 0) })),
            single("fstore_idx_" ++ s.name, &.{ U, U }, step(s.store_idx, &.{ r(0), frameIndexed(1, s.scale, 0) })),
            single("fclear_idx_" ++ s.name, &.{U}, step(s.store_idx, &.{ zr, frameIndexed(0, s.scale, 0) })),
        };
        if (s.scale != 0) out = out ++ &[_]Def{
            single("mload_off_" ++ s.name, &.{ D, U, U }, step(s.load_idx, &.{ w(0), indexed(1, 2, 0) })),
            single("mstore_off_" ++ s.name, &.{ U, U, U }, step(s.store_idx, &.{ r(0), indexed(1, 2, 0) })),
            single("mclear_off_" ++ s.name, &.{ U, U }, step(s.store_idx, &.{ zr, indexed(0, 1, 0) })),
        };
        if (s.load_sext) |load_sext| {
            const load_sext_idx = s.load_sext_idx.?;
            out = out ++ &[_]Def{
                single("mload_sext_" ++ s.name, &.{ D, U }, step(load_sext, &.{ w(0), base(1, 0) })),
                single("mload_idx_sext_" ++ s.name, &.{ D, U, U }, step(load_sext_idx, &.{ w(0), indexed(1, 2, s.scale) })),
                single("fload_sext_" ++ s.name, &.{D}, step(load_sext, &.{ w(0), frame(0) })),
                single("fload_idx_sext_" ++ s.name, &.{ D, U }, step(load_sext_idx, &.{ w(0), frameIndexed(1, s.scale, 0) })),
            };
            if (s.scale != 0) out = out ++ &[_]Def{
                single("mload_off_sext_" ++ s.name, &.{ D, U, U }, step(load_sext_idx, &.{ w(0), indexed(1, 2, 0) })),
            };
        }
        for (ariths) |a| out = out ++ &[_]Def{
            seq("mload_" ++ a.name ++ "_" ++ s.name, &.{ D, U }, &.{
                step(a.imm, &.{ scratch, r(1), param(0), param(1) }),
                step(s.load, &.{ w(0), through_scratch }),
            }),
            seq("mstore_" ++ a.name ++ "_" ++ s.name, &.{ U, U }, &.{
                step(a.imm, &.{ scratch, r(1), param(0), param(1) }),
                step(s.store, &.{ r(0), through_scratch }),
            }),
            seq("mload_idx_" ++ a.name ++ "_" ++ s.name, &.{ D, U, U }, &.{
                step(a.imm, &.{ scratch, r(1), param(0), param(1) }),
                step(s.load_idx, &.{ w(0), scratchIndexed(2, s.scale) }),
            }),
            seq("mstore_idx_" ++ a.name ++ "_" ++ s.name, &.{ U, U, U }, &.{
                step(a.imm, &.{ scratch, r(1), param(0), param(1) }),
                step(s.store_idx, &.{ r(0), scratchIndexed(2, s.scale) }),
            }),
        };
    }
    for (families) |f| out = out ++ family(f);
    for (atomic_widths) |a| out = out ++ atomics(a);
    out = out ++ &[_]Def{
        single("fence_ish", &.{}, step(.dmb_ish, &.{})),
        single("mprefetch", &.{U}, step(.prfm_imm5_m64, &.{ param(0), base(0, 1) })),
        single("fprefetch", &.{}, step(.prfm_imm5_m64, &.{ param(0), frame(1) })),
        single("mprefetch_idx_1", &.{ U, U }, step(.prfm_imm5_mi64, &.{ param(0), indexed(0, 1, 0) })),
        single("mprefetch_idx_8", &.{ U, U }, step(.prfm_imm5_mi64, &.{ param(0), indexed(0, 1, 3) })),
        single("fprefetch_idx_1", &.{U}, step(.prfm_imm5_mi64, &.{ param(0), frameIndexed(0, 0, 1) })),
        single("fprefetch_idx_8", &.{U}, step(.prfm_imm5_mi64, &.{ param(0), frameIndexed(0, 3, 1) })),
        single("fence_ishld", &.{}, step(.dmb_ishld, &.{})),
        single("pinned_read", &.{D}, step(.orr_x_x_x_shift_imm6, &.{ w(0), zr, .{ .register = x19 }, lit(0), lit(0) })),
    };
    for (sizes) |s| out = out ++ &[_]Def{
        single("pinned_load_" ++ s.name, &.{D}, step(s.load, &.{ w(0), .{ .address = .{ .base = .{ .register = x19 }, .disp = .{ .param = 0 } } } })),
    };
    for (floats) |f| out = out ++ floatDefs(f);
    for (lanes) |v| out = out ++ laneDefs(v);
    out = out ++ vector_defs;
    for (int_lanes) |v| out = out ++ intLaneDefs(v);
    out = out ++ &[_]Def{
        seq("select", &.{ D, U, U, U }, &.{
            step(.subs_x_xsp_imm12_sh, &.{ discard, r(1), lit(0), lit(0) }),
            step(.csel_x_x_x_cond, &.{ w(0), r(2), r(3), lit(ne) }),
        }),
        seq("fselect", &.{ D, U, U, U }, &.{
            step(.subs_x_xsp_imm12_sh, &.{ discard, r(1), lit(0), lit(0) }),
            step(.fcsel_d_d_d_cond, &.{ w(0), r(2), r(3), lit(ne) }),
        }),
        seq("flagged_add", &.{ D, D, U, U }, &.{
            step(.adds_x_x_x_shift_imm6, &.{ w(0), r(2), r(3), lit(0), lit(0) }),
            step(.csinc_x_x_x_cond, &.{ w(1), zr, zr, lit(vc) }),
        }),
        seq("flagged_sub", &.{ D, D, U, U }, &.{
            step(.subs_x_x_x_shift_imm6, &.{ w(0), r(2), r(3), lit(0), lit(0) }),
            step(.csinc_x_x_x_cond, &.{ w(1), zr, zr, lit(vc) }),
        }),
        seq("mul_ovf", &.{ D, D, U, U }, &.{
            step(.smulh_x_x_x, &.{ w(1), r(2), r(3) }),
            step(.madd_x_x_x_x, &.{ w(0), r(2), r(3), zr }),
            step(.subs_x_x_x_shift_imm6, &.{ discard, r(1), r(0), lit(2), lit(63) }),
        }),
        seq("flagged_mul", &.{ D, D, U, U }, &.{
            step(.smulh_x_x_x, &.{ w(1), r(2), r(3) }),
            step(.madd_x_x_x_x, &.{ w(0), r(2), r(3), zr }),
            step(.subs_x_x_x_shift_imm6, &.{ discard, r(1), r(0), lit(2), lit(63) }),
            step(.csinc_x_x_x_cond, &.{ w(1), zr, zr, lit(eq) }),
        }),
        single("umulh", &.{ D, U, U }, step(.umulh_x_x_x, &.{ w(0), r(1), r(2) })),
        seq("umul_ovf", &.{ D, D, U, U }, &.{
            step(.umulh_x_x_x, &.{ w(1), r(2), r(3) }),
            step(.madd_x_x_x_x, &.{ w(0), r(2), r(3), zr }),
            step(.subs_x_xsp_imm12_sh, &.{ discard, r(1), lit(0), lit(0) }),
        }),
        seq("flagged_umul", &.{ D, D, U, U }, &.{
            step(.umulh_x_x_x, &.{ w(1), r(2), r(3) }),
            step(.madd_x_x_x_x, &.{ w(0), r(2), r(3), zr }),
            step(.subs_x_xsp_imm12_sh, &.{ discard, r(1), lit(0), lit(0) }),
            step(.csinc_x_x_x_cond, &.{ w(1), zr, zr, lit(eq) }),
        }),
        seq("umul32_ovf", &.{ D, U, U }, &.{
            step(.umaddl_x_w_w_x, &.{ w(0), r(1), r(2), zr }),
            step(.subs_x_x_x_shift_imm6, &.{ discard, zr, r(0), lit(lsr), lit(32) }),
            step(.orr_w_w_w_shift_imm5, &.{ w(0), zr, r(0), lit(0), lit(0) }),
        }),
        seq("flagged_umul32", &.{ D, D, U, U }, &.{
            step(.umaddl_x_w_w_x, &.{ w(0), r(2), r(3), zr }),
            step(.subs_x_x_x_shift_imm6, &.{ discard, zr, r(0), lit(lsr), lit(32) }),
            step(.csinc_w_w_w_cond, &.{ w(1), zr, zr, lit(eq) }),
            step(.orr_w_w_w_shift_imm5, &.{ w(0), zr, r(0), lit(0), lit(0) }),
        }),
        seq("mul32_ovf", &.{ D, D, U, U }, &.{
            step(.smaddl_x_w_w_x, &.{ w(0), r(2), r(3), zr }),
            step(.sbfm_x_x_imm6_imm6, &.{ w(1), r(0), lit(0), lit(31) }),
            step(.subs_x_x_x_shift_imm6, &.{ discard, r(1), r(0), lit(0), lit(0) }),
            step(.orr_w_w_w_shift_imm5, &.{ w(0), zr, r(0), lit(0), lit(0) }),
        }),
        seq("flagged_mul32", &.{ D, D, U, U }, &.{
            step(.smaddl_x_w_w_x, &.{ w(0), r(2), r(3), zr }),
            step(.sbfm_x_x_imm6_imm6, &.{ w(1), r(0), lit(0), lit(31) }),
            step(.subs_x_x_x_shift_imm6, &.{ discard, r(1), r(0), lit(0), lit(0) }),
            step(.csinc_w_w_w_cond, &.{ w(1), zr, zr, lit(eq) }),
            step(.orr_w_w_w_shift_imm5, &.{ w(0), zr, r(0), lit(0), lit(0) }),
        }),
        seq("umulh32", &.{ D, U, U }, &.{
            step(.umaddl_x_w_w_x, &.{ w(0), r(1), r(2), zr }),
            step(.ubfm_x_x_imm6_imm6, &.{ w(0), r(0), lit(32), lit(63) }),
        }),
        seq("smulh32", &.{ D, U, U }, &.{
            step(.smaddl_x_w_w_x, &.{ w(0), r(1), r(2), zr }),
            step(.ubfm_x_x_imm6_imm6, &.{ w(0), r(0), lit(32), lit(63) }),
        }),
        single("trap", &.{}, step(.udf_imm16, &.{lit(0)})),
        single("movi_16b", &.{D}, step(.movi_q_imm8_16b, &.{ w(0), param(0) })),
        single("movi_8h", &.{D}, step(.movi_q_imm8_8h, &.{ w(0), param(0) })),
        single("movi_4s", &.{D}, step(.movi_q_imm8_4s, &.{ w(0), param(0) })),
    };
    break :blk out;
};

const eq = 0;
const ne = 1;
const cs = 2;
const cc = 3;
const vc = 7;
const lsr = 1;

const Family = struct { infix: []const u8, reg: []const u8, shift: []const u8, mask: []const u8, existing: bool };

const families = [_]Family{
    .{ .infix = "", .reg = "x", .shift = "imm6", .mask = "bimm64", .existing = true },
    .{ .infix = "32", .reg = "w", .shift = "imm5", .mask = "bimm32", .existing = false },
};

const AtomicWidth = struct { infix: []const u8, bits: []const u8, suffix: []const u8, f: Family };

const atomic_widths = [_]AtomicWidth{
    .{ .infix = "8", .bits = "8", .suffix = "b", .f = families[1] },
    .{ .infix = "16", .bits = "16", .suffix = "h", .f = families[1] },
    .{ .infix = "32", .bits = "32", .suffix = "", .f = families[1] },
    .{ .infix = "", .bits = "64", .suffix = "", .f = families[0] },
};

fn atomics(comptime a: AtomicWidth) []const Def {
    comptime {
        const x = a.f.reg;
        const n = a.infix;
        const shifted = "_" ++ x ++ "_" ++ x ++ "_" ++ x ++ "_shift_" ++ a.f.shift;
        const memory = "_" ++ x ++ "_" ++ x ++ "_mb" ++ a.bits;
        var out: []const Def = &.{
            single("load_acquire" ++ a.bits, &.{ D, U }, step(entry("ldar" ++ a.suffix ++ "_" ++ x ++ "_mb" ++ a.bits), &.{ w(0), at(1) })),
            single("store_release" ++ a.bits, &.{ U, U }, step(entry("stlr" ++ a.suffix ++ "_" ++ x ++ "_mb" ++ a.bits), &.{ r(0), at(1) })),
        };
        for ([_][]const u8{ "", "al" }) |order| {
            const lse = order ++ a.suffix ++ memory;
            for ([_][]const u8{ "swp", "ldadd", "ldset", "ldeor", "ldsmax", "ldsmin", "ldumax", "ldumin" }) |o| out = out ++ &[_]Def{
                single("atomic" ++ n ++ "_" ++ o ++ order, &.{ D, U, U }, step(entry(o ++ lse), &.{ r(2), w(0), at(1) })),
            };
            out = out ++ &[_]Def{
                seq("atomic" ++ n ++ "_sub" ++ order, &.{ D, D, U, U }, &.{
                    step(entry("sub" ++ shifted), &.{ w(1), zr, r(3), lit(0), lit(0) }),
                    step(entry("ldadd" ++ lse), &.{ r(1), w(0), at(2) }),
                }),
                seq("atomic" ++ n ++ "_and" ++ order, &.{ D, D, U, U }, &.{
                    step(entry("orn" ++ shifted), &.{ w(1), zr, r(3), lit(0), lit(0) }),
                    step(entry("ldclr" ++ lse), &.{ r(1), w(0), at(2) }),
                }),
                seq("cas" ++ n ++ order, &.{ D, U, U, U }, &.{
                    step(entry("orr" ++ shifted), &.{ w(0), zr, r(2), lit(0), lit(0) }),
                    step(entry("cas" ++ lse), &.{ rw(0, 0), r(3), at(1) }),
                }),
            };
        }
        return out;
    }
}

fn entry(comptime name: []const u8) Id {
    return @field(Id, name);
}

fn family(comptime f: Family) []const Def {
    comptime {
        const x = f.reg;
        const n = f.infix;
        const shifted = "_" ++ x ++ "_" ++ x ++ "_" ++ x ++ "_shift_" ++ f.shift;
        const three = "_" ++ x ++ "_" ++ x ++ "_" ++ x;
        const flags_imm = "_" ++ x ++ "_" ++ x ++ "sp_imm12_sh";
        const plain_imm = "_" ++ x ++ "sp_" ++ x ++ "sp_imm12_sh";
        const field = "_" ++ x ++ "_" ++ x ++ "_" ++ f.shift ++ "_" ++ f.shift;
        const set = entry("csinc" ++ three ++ "_cond");
        var out: []const Def = &.{};
        if (!f.existing) {
            for ([_][]const u8{ "add", "sub", "and", "orr", "eor" }) |a| out = out ++ &[_]Def{
                single("alu" ++ n ++ "_" ++ a, &.{ D, U, U }, step(entry(a ++ shifted), &.{ w(0), r(1), r(2), lit(0), lit(0) })),
                single("alu" ++ n ++ "_" ++ a ++ "_lsl", &.{ D, U, U }, step(entry(a ++ shifted), &.{ w(0), r(1), r(2), lit(0), param(0) })),
                single("alu" ++ n ++ "_" ++ a ++ "_lsr", &.{ D, U, U }, step(entry(a ++ shifted), &.{ w(0), r(1), r(2), lit(1), param(0) })),
                single("alu" ++ n ++ "_" ++ a ++ "_asr", &.{ D, U, U }, step(entry(a ++ shifted), &.{ w(0), r(1), r(2), lit(2), param(0) })),
            };
            for ([_][]const u8{ "add", "sub" }) |a| out = out ++ &[_]Def{
                single(a ++ n ++ "_imm" ++ "", &.{ D, U }, step(entry(a ++ plain_imm), &.{ w(0), r(1), param(0), param(1) })),
            };
            for ([_][]const u8{ "and", "orr", "eor" }) |a| out = out ++ &[_]Def{
                single(a ++ n ++ "_imm" ++ "", &.{ D, U }, step(entry(a ++ "_" ++ x ++ "sp_" ++ x ++ "_" ++ f.mask), &.{ w(0), r(1), param(0) })),
            };
            out = out ++ &[_]Def{
                single("alu" ++ n ++ "_mul", &.{ D, U, U }, step(entry("madd" ++ three ++ "_" ++ x), &.{ w(0), r(1), r(2), zr })),
                single("sdiv" ++ n, &.{ D, U, U }, step(entry("sdiv" ++ three), &.{ w(0), r(1), r(2) })),
                single("udiv" ++ n, &.{ D, U, U }, step(entry("udiv" ++ three), &.{ w(0), r(1), r(2) })),
                single("ubfm" ++ n, &.{ D, U }, step(entry("ubfm" ++ field), &.{ w(0), r(1), param(0), param(1) })),
                single("sbfm" ++ n, &.{ D, U }, step(entry("sbfm" ++ field), &.{ w(0), r(1), param(0), param(1) })),
            };
        }
        if (!f.existing) {
            for ([_]struct { []const u8, []const u8 }{ .{ "add", "adds" }, .{ "sub", "subs" } }) |c| out = out ++ &[_]Def{
                seq(c[1] ++ n ++ "", &.{ D, U, U }, &.{step(entry(c[1] ++ shifted), &.{ w(0), r(1), r(2), lit(0), lit(0) })}),
                seq(c[1] ++ n ++ "_imm", &.{ D, U }, &.{step(entry(c[1] ++ flags_imm), &.{ w(0), r(1), param(0), param(1) })}),
                seq("flagged_" ++ c[0] ++ n, &.{ D, D, U, U }, &.{
                    step(entry(c[1] ++ shifted), &.{ w(0), r(2), r(3), lit(0), lit(0) }),
                    step(set, &.{ w(1), zr, zr, lit(vc) }),
                }),
            };
            out = out ++ &[_]Def{
                single("alu" ++ n ++ "_ands", &.{ D, U, U }, step(entry("ands" ++ shifted), &.{ w(0), r(1), r(2), lit(0), lit(0) })),
                single("ands" ++ n ++ "_imm", &.{ D, U }, step(entry("ands_" ++ x ++ "_" ++ x ++ "_" ++ f.mask), &.{ w(0), r(1), param(0) })),
            };
        }
        for ([_][]const u8{ "adds", "subs", "ands" }) |s| out = out ++ &[_]Def{
            single(s ++ n ++ "_lsl", &.{ D, U, U }, step(entry(s ++ shifted), &.{ w(0), r(1), r(2), lit(0), param(0) })),
            single(s ++ n ++ "_lsr", &.{ D, U, U }, step(entry(s ++ shifted), &.{ w(0), r(1), r(2), lit(1), param(0) })),
            single(s ++ n ++ "_asr", &.{ D, U, U }, step(entry(s ++ shifted), &.{ w(0), r(1), r(2), lit(2), param(0) })),
        };
        out = out ++ &[_]Def{
            single("madd" ++ n, &.{ D, U, U, U }, step(entry("madd" ++ three ++ "_" ++ x), &.{ w(0), r(1), r(2), r(3) })),
            seq("mul" ++ n ++ "_add_lsl", &.{ D, U }, &.{
                step(entry("add" ++ shifted), &.{ w(0), r(1), r(1), lit(0), param(0) }),
                step(entry("ubfm" ++ field), &.{ w(0), r(0), param(1), param(2) }),
            }),
            seq("mul" ++ n ++ "_sub_lsl", &.{ D, U }, &.{
                step(entry("ubfm" ++ field), &.{ w(0), r(1), param(0), param(1) }),
                step(entry("sub" ++ shifted), &.{ w(0), r(0), r(1), lit(0), param(2) }),
            }),
        };
        if (!f.existing) out = out ++ &[_]Def{
            single("cbz" ++ n, &.{U}, step(.cbz_w_rel19, &.{ r(0), target })),
            single("cbnz" ++ n, &.{U}, step(.cbnz_w_rel19, &.{ r(0), target })),
        };
        for ([_]struct { []const u8, []const u8 }{ .{ "add", "adds" }, .{ "sub", "subs" } }) |c| out = out ++ &[_]Def{
            seq("flagged_" ++ c[0] ++ n ++ "_imm", &.{ D, D, U }, &.{
                step(entry(c[1] ++ flags_imm), &.{ w(0), r(2), param(0), param(1) }),
                step(set, &.{ w(1), zr, zr, lit(vc) }),
            }),
        };
        for ([_]struct { []const u8, []const u8 }{ .{ "srem", "sdiv" }, .{ "urem", "udiv" } }) |d| out = out ++ &[_]Def{
            seq(d[0] ++ n ++ "", &.{ D, D, U, U }, &.{
                step(entry(d[1] ++ three), &.{ w(1), r(2), r(3) }),
                step(entry("msub" ++ three ++ "_" ++ x), &.{ w(0), r(1), r(3), r(2) }),
            }),
        };
        for ([_]struct { []const u8, []const u8 }{ .{ "lsl", "lslv" }, .{ "lsr", "lsrv" }, .{ "asr", "asrv" }, .{ "ror", "rorv" } }) |v| out = out ++ &[_]Def{
            single(v[0] ++ n ++ "", &.{ D, U, U }, step(entry(v[1] ++ three), &.{ w(0), r(1), r(2) })),
        };
        const vector = if (f.infix.len == 0) "d" else "s";
        out = out ++ &[_]Def{
            seq("rol" ++ n, &.{ D, U, U }, &.{
                step(entry("sub" ++ shifted), &.{ w(0), zr, r(2), lit(0), lit(0) }),
                step(entry("rorv" ++ three), &.{ w(0), r(1), r(0) }),
            }),
            single("ror" ++ n ++ "_imm", &.{ D, U }, step(entry("extr" ++ three ++ "_" ++ f.shift), &.{ w(0), r(1), r(1), param(0) })),
            single("clz" ++ n, &.{ D, U }, step(entry("clz_" ++ x ++ "_" ++ x), &.{ w(0), r(1) })),
            seq("ctz" ++ n, &.{ D, U }, &.{
                step(entry("rbit_" ++ x ++ "_" ++ x), &.{ w(0), r(1) }),
                step(entry("clz_" ++ x ++ "_" ++ x), &.{ w(0), r(0) }),
            }),
            seq("popcnt" ++ n, &.{ D, D, U }, &.{
                step(entry("fmov_" ++ vector ++ "_" ++ x), &.{ w(1), r(2) }),
                step(.cnt_d_d_8b, &.{ w(1), r(1) }),
                step(.addv_b_d_8b, &.{ w(1), r(1) }),
                step(entry("fmov_" ++ x ++ "_" ++ vector), &.{ w(0), r(1) }),
            }),
            single("bswap" ++ n, &.{ D, U }, step(entry("rev_" ++ x ++ "_" ++ x), &.{ w(0), r(1) })),
        };
        for ([_]struct { []const u8, []const u8, i64 }{ .{ "flagged_uadd", "adds", cs }, .{ "flagged_usub", "subs", cc } }) |c| out = out ++ &[_]Def{
            seq(c[0] ++ n ++ "", &.{ D, D, U, U }, &.{
                step(entry(c[1] ++ shifted), &.{ w(0), r(2), r(3), lit(0), lit(0) }),
                step(set, &.{ w(1), zr, zr, lit(c[2] ^ 1) }),
            }),
            seq(c[0] ++ n ++ "_imm", &.{ D, D, U }, &.{
                step(entry(c[1] ++ flags_imm), &.{ w(0), r(2), param(0), param(1) }),
                step(set, &.{ w(1), zr, zr, lit(c[2] ^ 1) }),
            }),
        };
        out = out ++ &[_]Def{
            single("not" ++ n, &.{ D, U }, step(entry("orn" ++ shifted), &.{ w(0), zr, r(1), lit(0), lit(0) })),
            single("neg" ++ n, &.{ D, U }, step(entry("sub" ++ shifted), &.{ w(0), zr, r(1), lit(0), lit(0) })),
            single("negs" ++ n, &.{ D, U }, step(entry("subs" ++ shifted), &.{ w(0), zr, r(1), lit(0), lit(0) })),
            seq("cmp" ++ n ++ "_set", &.{ D, U, U }, &.{
                step(entry("subs" ++ shifted), &.{ discard, r(1), r(2), lit(0), lit(0) }),
                step(set, &.{ w(0), zr, zr, param(0) }),
            }),
            seq("cmp" ++ n ++ "_jcc", &.{ U, U }, &.{
                step(entry("subs" ++ shifted), &.{ discard, r(0), r(1), lit(0), lit(0) }),
                step(.b_rel19_cond, &.{ target, param(0) }),
            }),
            seq("cmp" ++ n ++ "_select", &.{ D, U, U, U, U }, &.{
                step(entry("subs" ++ shifted), &.{ discard, r(1), r(2), lit(0), lit(0) }),
                step(.csel_x_x_x_cond, &.{ w(0), r(3), r(4), param(0) }),
            }),
            seq("cmp" ++ n ++ "_fselect", &.{ D, U, U, U, U }, &.{
                step(entry("subs" ++ shifted), &.{ discard, r(1), r(2), lit(0), lit(0) }),
                step(.fcsel_d_d_d_cond, &.{ w(0), r(3), r(4), param(0) }),
            }),
        };
        for ([_]struct { []const u8, []const u8 }{ .{ "cmp", "subs" }, .{ "cmn", "adds" } }) |c| out = out ++ &[_]Def{
            seq(c[0] ++ n ++ "_imm_set" ++ "", &.{ D, U }, &.{
                step(entry(c[1] ++ flags_imm), &.{ discard, r(1), param(1), param(2) }),
                step(set, &.{ w(0), zr, zr, param(0) }),
            }),
            seq(c[0] ++ n ++ "_imm_jcc" ++ "", &.{U}, &.{
                step(entry(c[1] ++ flags_imm), &.{ discard, r(0), param(1), param(2) }),
                step(.b_rel19_cond, &.{ target, param(0) }),
            }),
            seq(c[0] ++ n ++ "_imm_select" ++ "", &.{ D, U, U, U }, &.{
                step(entry(c[1] ++ flags_imm), &.{ discard, r(1), param(1), param(2) }),
                step(.csel_x_x_x_cond, &.{ w(0), r(2), r(3), param(0) }),
            }),
            seq(c[0] ++ n ++ "_imm_fselect" ++ "", &.{ D, U, U, U }, &.{
                step(entry(c[1] ++ flags_imm), &.{ discard, r(1), param(1), param(2) }),
                step(.fcsel_d_d_d_cond, &.{ w(0), r(2), r(3), param(0) }),
            }),
        };
        return out;
    }
}

const Float = struct { name: []const u8, reg: []const u8, other: []const u8, chunks: u8, size: Size };

const floats = [_]Float{
    .{ .name = "f32", .reg = "s", .other = "d", .chunks = 2, .size = .{ .name = "f32", .load = .ldr_s_m32, .store = .str_s_m32, .load_idx = .ldr_s_mi32, .store_idx = .str_s_mi32, .scale = 2 } },
    .{ .name = "f64", .reg = "d", .other = "s", .chunks = 4, .size = .{ .name = "f64", .load = .ldr_d_m64, .store = .str_d_m64, .load_idx = .ldr_d_mi64, .store_idx = .str_d_mi64, .scale = 3 } },
};

fn floatDefs(comptime f: Float) []const Def {
    comptime {
        const s = f.size;
        const n = f.name;
        const v = f.reg;
        const one = "_" ++ v ++ "_" ++ v;
        const bits = if (f.chunks == 2) "w" else "x";
        var out: []const Def = &.{
            single("mload_" ++ n, &.{ D, U }, step(s.load, &.{ w(0), base(1, 0) })),
            single("mstore_" ++ n, &.{ U, U }, step(s.store, &.{ r(0), base(1, 0) })),
            single("mload_idx_" ++ n, &.{ D, U, U }, step(s.load_idx, &.{ w(0), indexed(1, 2, s.scale) })),
            single("mstore_idx_" ++ n, &.{ U, U, U }, step(s.store_idx, &.{ r(0), indexed(1, 2, s.scale) })),
            single("mload_off_" ++ n, &.{ D, U, U }, step(s.load_idx, &.{ w(0), indexed(1, 2, 0) })),
            single("mstore_off_" ++ n, &.{ U, U, U }, step(s.store_idx, &.{ r(0), indexed(1, 2, 0) })),
            single("fload_" ++ n, &.{D}, step(s.load, &.{ w(0), frame(0) })),
            single("fstore_" ++ n, &.{U}, step(s.store, &.{ r(0), frame(0) })),
            single("fload_idx_" ++ n, &.{ D, U }, step(s.load_idx, &.{ w(0), frameIndexed(1, s.scale, 0) })),
            single("fstore_idx_" ++ n, &.{ U, U }, step(s.store_idx, &.{ r(0), frameIndexed(1, s.scale, 0) })),
            single("sqrt_" ++ n, &.{ D, U }, step(entry("fsqrt" ++ one), &.{ w(0), r(1) })),
            single("ffloor_" ++ n, &.{ D, U }, step(entry("frintm" ++ one), &.{ w(0), r(1) })),
            single("fceil_" ++ n, &.{ D, U }, step(entry("frintp" ++ one), &.{ w(0), r(1) })),
            single("ftrunc_" ++ n, &.{ D, U }, step(entry("frintz" ++ one), &.{ w(0), r(1) })),
            single("fnearest_" ++ n, &.{ D, U }, step(entry("frintn" ++ one), &.{ w(0), r(1) })),
            single("fneg_" ++ n, &.{ D, U }, step(entry("fneg" ++ one), &.{ w(0), r(1) })),
            single("fabs_" ++ n, &.{ D, U }, step(entry("fabs" ++ one), &.{ w(0), r(1) })),
            single("fconvert_" ++ n, &.{ D, U }, step(entry("fcvt_" ++ v ++ "_" ++ f.other), &.{ w(0), r(1) })),
            single("bits_to_" ++ n, &.{ D, U }, step(entry("fmov_" ++ v ++ "_" ++ bits), &.{ w(0), r(1) })),
            single("bits_of_" ++ n, &.{ D, U }, step(entry("fmov_" ++ bits ++ "_" ++ v), &.{ w(0), r(1) })),
            seq("fcmp_" ++ n ++ "_set", &.{ D, U, U }, &.{
                step(entry("fcmp" ++ one), &.{ r(1), r(2) }),
                step(.csinc_x_x_x_cond, &.{ w(0), zr, zr, param(0) }),
            }),
            seq("fcmp_" ++ n ++ "_either", &.{ D, U, U }, &.{
                step(entry("fcmp" ++ one), &.{ r(1), r(2) }),
                step(.csinc_x_x_x_cond, &.{ w(0), zr, zr, param(0) }),
                step(.csinc_x_x_x_cond, &.{ w(0), r(0), zr, param(1) }),
            }),
            seq("fcmp_" ++ n ++ "_select", &.{ D, U, U, U, U }, &.{
                step(entry("fcmp" ++ one), &.{ r(1), r(2) }),
                step(.csel_x_x_x_cond, &.{ w(0), r(3), r(4), param(0) }),
            }),
            seq("fcmp_" ++ n ++ "_fselect", &.{ D, U, U, U, U }, &.{
                step(entry("fcmp" ++ one), &.{ r(1), r(2) }),
                step(.fcsel_d_d_d_cond, &.{ w(0), r(3), r(4), param(0) }),
            }),
            seq("fcmp_" ++ n ++ "_jcc", &.{ U, U }, &.{
                step(entry("fcmp" ++ one), &.{ r(0), r(1) }),
                step(.b_rel19_cond, &.{ target, param(0) }),
            }),
        };
        for ([_][]const u8{ "add", "sub", "mul", "div", "min", "max" }) |a| out = out ++ &[_]Def{
            single("f" ++ a ++ "_" ++ n, &.{ D, U, U }, step(entry("f" ++ a ++ one ++ "_" ++ v), &.{ w(0), r(1), r(2) })),
        };
        for ([_][]const u8{ "w", "x" }, [_][]const u8{ "32", "64" }) |x, width| out = out ++ &[_]Def{
            single("sitofp" ++ width ++ "_" ++ n, &.{ D, U }, step(entry("scvtf_" ++ v ++ "_" ++ x), &.{ w(0), r(1) })),
            single("uitofp" ++ width ++ "_" ++ n, &.{ D, U }, step(entry("ucvtf_" ++ v ++ "_" ++ x), &.{ w(0), r(1) })),
            single("fptosi" ++ width ++ "_" ++ n, &.{ D, U }, step(entry("fcvtzs_" ++ x ++ "_" ++ v), &.{ w(0), r(1) })),
            single("fptoui" ++ width ++ "_" ++ n, &.{ D, U }, step(entry("fcvtzu_" ++ x ++ "_" ++ v), &.{ w(0), r(1) })),
        };
        out = out ++ &[_]Def{
            single("fma_" ++ n, &.{ D, U, U, U }, step(entry("fmadd" ++ one ++ "_" ++ v ++ "_" ++ v), &.{ w(0), r(1), r(2), r(3) })),
        };
        var steps: [f.chunks + 1]Step = undefined;
        for (0..f.chunks) |k| steps[k] = if (k == 0)
            step(.movz_x_imm16_hw, &.{ w(1), param(0), lit(0) })
        else
            step(.movk_x_imm16_hw, &.{ rw(1, 1), param(k), lit(k) });
        steps[f.chunks] = step(entry("fmov_" ++ v ++ "_" ++ bits), &.{ w(0), r(1) });
        const final = steps;
        return out ++ &[_]Def{
            single("fzero_" ++ n, &.{D}, step(entry("fmov_" ++ v ++ "_" ++ bits), &.{ w(0), zr })),
            seq("fconst_" ++ n, &.{ D, D }, &final),
        };
    }
}

const pseudo = op_table.pseudo ++ [_]op_table.Pseudo{
    .{ .name = "call_far", .desc = .{ .variadic = true, .flags = .clobber, .clobbers = .call } },
    .{ .name = "faddr", .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .class = spec.gpr }} } },
    .{ .name = "reserve", .desc = .{} },
    .{ .name = "syscall_carry", .desc = .{ .variadic = true, .flags = .clobber, .clobbers = .call } },
    .{ .name = "thread_call", .symbol = true, .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .constraint = .{ .fixed = 0 }, .class = spec.gpr }}, .flags = .clobber } },
    .{ .name = "incoming_addr", .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .class = spec.gpr }} } },
    .{ .name = "outgoing_addr", .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .class = spec.gpr }} } },
    .{ .name = "cmp32_imm_jcc3", .desc = .{ .operands = &.{.{ .kind = .use, .pos = .early, .class = spec.gpr }}, .flags = .def, .terminator = true } },
    .{ .name = "jump_table", .desc = .{ .operands = &.{.{ .kind = .use, .pos = .early, .class = spec.gpr }}, .flags = .clobber, .terminator = true } },
} ++ framed("incoming_load_", .def) ++ framed("outgoing_store_", .use);

fn framed(comptime prefix: []const u8, comptime kind: @FieldType(op_table.Slot, "kind")) [4]op_table.Pseudo {
    var out: [4]op_table.Pseudo = undefined;
    for (sizes, &out) |s, *p| p.* = .{ .name = std.fmt.comptimePrint("{s}{s}", .{ prefix, s.name }), .desc = .{ .operands = &.{.{ .kind = kind, .pos = if (kind == .def) .late else .early, .class = spec.gpr }} } };
    return out;
}

const table = op_table.Table(spec, &pseudo, defs);

pub const Op = table.Op;
pub const Width = table.Width;
pub const def = table.def;
pub const derived = table.derived;
pub const describe = table.describe;
pub const zero = table.zero;
pub const Described = spec.Described;
pub const params = table.params;
pub const range = table.range;
pub const admits = table.admits;
pub const unpack = table.unpack;
pub const pack = table.pack;
pub const inst = table.inst;
pub const terminate = table.terminate;

const Lanes = struct { name: []const u8, arrangement: []const u8, element: []const u8, lane: []const u8 };

const lanes = [_]Lanes{
    .{ .name = "f32x4", .arrangement = "4s", .element = "s", .lane = "imm2" },
    .{ .name = "f64x2", .arrangement = "2d", .element = "d", .lane = "imm1" },
};

const IntLanes = struct {
    name: []const u8,
    arrangement: []const u8,
    elem: []const u8,
    general: []const u8,
    lane: []const u8,
    bits: u8,
    lshift_imm: []const u8,
    rshift_imm: []const u8,
    mul: bool,
};

const int_lanes = [_]IntLanes{
    .{ .name = "i8x16", .arrangement = "16b", .elem = "b", .general = "w", .lane = "imm4", .bits = 8, .lshift_imm = "imm3", .rshift_imm = "imm4", .mul = true },
    .{ .name = "i16x8", .arrangement = "8h", .elem = "h", .general = "w", .lane = "imm3", .bits = 16, .lshift_imm = "imm4", .rshift_imm = "imm5", .mul = true },
    .{ .name = "i32x4", .arrangement = "4s", .elem = "s", .general = "w", .lane = "imm2", .bits = 32, .lshift_imm = "imm5", .rshift_imm = "imm6", .mul = true },
    .{ .name = "i64x2", .arrangement = "2d", .elem = "d", .general = "x", .lane = "imm1", .bits = 64, .lshift_imm = "imm6", .rshift_imm = "imm7", .mul = false },
};

const vector_defs = [_]Def{
    single("mload_i128", &.{ D, U }, step(.ldr_q_m128, &.{ w(0), base(1, 0) })),
    single("mstore_i128", &.{ U, U }, step(.str_q_m128, &.{ r(0), base(1, 0) })),
    single("mload_idx_i128", &.{ D, U, U }, step(.ldr_q_mi128, &.{ w(0), indexed(1, 2, 4) })),
    single("mstore_idx_i128", &.{ U, U, U }, step(.str_q_mi128, &.{ r(0), indexed(1, 2, 4) })),
    single("mload_off_i128", &.{ D, U, U }, step(.ldr_q_mi128, &.{ w(0), indexed(1, 2, 0) })),
    single("mstore_off_i128", &.{ U, U, U }, step(.str_q_mi128, &.{ r(0), indexed(1, 2, 0) })),
    single("fload_i128", &.{D}, step(.ldr_q_m128, &.{ w(0), frame(0) })),
    single("fstore_i128", &.{U}, step(.str_q_m128, &.{ r(0), frame(0) })),
    single("fload_idx_i128", &.{ D, U }, step(.ldr_q_mi128, &.{ w(0), frameIndexed(1, 4, 0) })),
    single("fstore_idx_i128", &.{ U, U }, step(.str_q_mi128, &.{ r(0), frameIndexed(1, 4, 0) })),
    single("fload_off_i128", &.{ D, U }, step(.ldr_q_mi128, &.{ w(0), frameIndexed(1, 0, 0) })),
    single("fstore_off_i128", &.{ U, U }, step(.str_q_mi128, &.{ r(0), frameIndexed(1, 0, 0) })),
    single("and_i128", &.{ D, U, U }, step(.and_q_q_q_16b, &.{ w(0), r(1), r(2) })),
    single("or_i128", &.{ D, U, U }, step(.orr_q_q_q_16b, &.{ w(0), r(1), r(2) })),
    single("xor_i128", &.{ D, U, U }, step(.eor_q_q_q_16b, &.{ w(0), r(1), r(2) })),
    single("andn_i128", &.{ D, U, U }, step(.bic_q_q_q_16b, &.{ w(0), r(1), r(2) })),
    single("bswap_i16x8", &.{ D, U }, step(.rev16_q_q_16b, &.{ w(0), r(1) })),
    single("bswap_i32x4", &.{ D, U }, step(.rev32_q_q_16b, &.{ w(0), r(1) })),
    single("bswap_i64x2", &.{ D, U }, step(.rev64_q_q_16b, &.{ w(0), r(1) })),
    single("not_i128", &.{ D, U }, step(.not_q_q_16b, &.{ w(0), r(1) })),
    single("blend_i128", &.{ D, U, U, U }, step(.bsl_q_q_q_16b, &.{ rw(1, 0), r(2), r(3) })),
    seq("shuffle_i128", &.{ D, U, D, D, D, D }, &.{
        step(.movz_x_imm16_hw, &.{ w(2), param(0), lit(0) }),
        step(.movk_x_imm16_hw, &.{ rw(2, 2), param(1), lit(1) }),
        step(.movk_x_imm16_hw, &.{ rw(2, 2), param(2), lit(2) }),
        step(.movk_x_imm16_hw, &.{ rw(2, 2), param(3), lit(3) }),
        step(.ubfm_x_x_imm6_imm6, &.{ w(3), r(2), lit(4), lit(63) }),
        step(.and_xsp_x_bimm64, &.{ w(2), r(2), lit(0x0f0f_0f0f_0f0f_0f0f) }),
        step(.and_xsp_x_bimm64, &.{ w(3), r(3), lit(0x0f0f_0f0f_0f0f_0f0f) }),
        step(.fmov_d_x, &.{ w(4), r(2) }),
        step(.fmov_d_x, &.{ w(5), r(3) }),
        step(.zip1_q_q_q_16b, &.{ w(4), r(4), r(5) }),
        step(.tbl_q_q_q_16b, &.{ w(0), r(1), r(4) }),
    }),
    single("reduce_add_f64x2", &.{ D, U }, step(.faddp_d_q_2d, &.{ w(0), r(1) })),
};

fn intLaneDefs(comptime v: IntLanes) []const Def {
    comptime {
        const n = v.name;
        var out: []const Def = &.{
            single("splat_" ++ n, &.{ D, U }, step(entry("dup_q_" ++ v.general ++ "_" ++ v.arrangement), &.{ w(0), r(1) })),
            single("extract_" ++ n, &.{ D, U }, step(entry("umov_" ++ v.general ++ "_q_" ++ v.lane), &.{ w(0), r(1), param(0) })),
            seq("insert_" ++ n, &.{ D, U, U }, &.{
                step(.orr_q_q_q_16b, &.{ w(0), r(1), r(1) }),
                step(entry("ins_q_" ++ v.lane ++ "_" ++ v.general), &.{ rw(0, 0), param(0), r(2) }),
            }),
        };
        const arithmetic: []const []const u8 = if (v.mul) &.{ "add", "sub", "mul" } else &.{ "add", "sub" };
        for (arithmetic ++ [_][]const u8{ "cmeq", "cmgt", "cmge", "cmhi", "cmhs" }) |a| out = out ++ &[_]Def{
            single(a ++ "_" ++ n, &.{ D, U, U }, step(entry(a ++ "_q_q_q_" ++ v.arrangement), &.{ w(0), r(1), r(2) })),
        };
        const dup_id = entry("dup_q_" ++ v.general ++ "_" ++ v.arrangement);
        const ushl_id = entry("ushl_q_q_q_" ++ v.arrangement);
        const sshl_id = entry("sshl_q_q_q_" ++ v.arrangement);
        const neg_id = entry("neg_q_q_" ++ v.arrangement);
        out = out ++ &[_]Def{
            single("shl_imm_" ++ n, &.{ D, U }, step(entry("shl_q_q_" ++ v.lshift_imm ++ "_" ++ v.arrangement), &.{ w(0), r(1), param(0) })),
            single("lshr_imm_" ++ n, &.{ D, U }, step(entry("ushr_q_q_" ++ v.rshift_imm ++ "_" ++ v.arrangement), &.{ w(0), r(1), param(0) })),
            single("ashr_imm_" ++ n, &.{ D, U }, step(entry("sshr_q_q_" ++ v.rshift_imm ++ "_" ++ v.arrangement), &.{ w(0), r(1), param(0) })),
            seq("shl_splat_" ++ n, &.{ D, D, D, U, U }, &.{
                step(.and_xsp_x_bimm64, &.{ w(1), r(4), lit(v.bits - 1) }),
                step(dup_id, &.{ w(2), r(1) }),
                step(ushl_id, &.{ w(0), r(3), r(2) }),
            }),
            seq("lshr_splat_" ++ n, &.{ D, D, D, U, U }, &.{
                step(.and_xsp_x_bimm64, &.{ w(1), r(4), lit(v.bits - 1) }),
                step(.sub_x_x_x_shift_imm6, &.{ w(1), zr, r(1), lit(0), lit(0) }),
                step(dup_id, &.{ w(2), r(1) }),
                step(ushl_id, &.{ w(0), r(3), r(2) }),
            }),
            seq("ashr_splat_" ++ n, &.{ D, D, D, U, U }, &.{
                step(.and_xsp_x_bimm64, &.{ w(1), r(4), lit(v.bits - 1) }),
                step(.sub_x_x_x_shift_imm6, &.{ w(1), zr, r(1), lit(0), lit(0) }),
                step(dup_id, &.{ w(2), r(1) }),
                step(sshl_id, &.{ w(0), r(3), r(2) }),
            }),
            seq("shl_" ++ n, &.{ D, D, D, U, U }, &.{
                step(.movz_x_imm16_hw, &.{ w(1), lit(v.bits - 1), lit(0) }),
                step(dup_id, &.{ w(2), r(1) }),
                step(.and_q_q_q_16b, &.{ w(2), r(4), r(2) }),
                step(ushl_id, &.{ w(0), r(3), r(2) }),
            }),
            seq("lshr_" ++ n, &.{ D, D, D, U, U }, &.{
                step(.movz_x_imm16_hw, &.{ w(1), lit(v.bits - 1), lit(0) }),
                step(dup_id, &.{ w(2), r(1) }),
                step(.and_q_q_q_16b, &.{ w(2), r(4), r(2) }),
                step(neg_id, &.{ w(2), r(2) }),
                step(ushl_id, &.{ w(0), r(3), r(2) }),
            }),
            seq("ashr_" ++ n, &.{ D, D, D, U, U }, &.{
                step(.movz_x_imm16_hw, &.{ w(1), lit(v.bits - 1), lit(0) }),
                step(dup_id, &.{ w(2), r(1) }),
                step(.and_q_q_q_16b, &.{ w(2), r(4), r(2) }),
                step(neg_id, &.{ w(2), r(2) }),
                step(sshl_id, &.{ w(0), r(3), r(2) }),
            }),
        };
        if (v.mul) {
            for ([_]struct { []const u8, []const u8 }{
                .{ "add", "addv" },
                .{ "smin", "sminv" },
                .{ "smax", "smaxv" },
                .{ "umin", "uminv" },
                .{ "umax", "umaxv" },
            }) |red| out = out ++ &[_]Def{
                seq("reduce_" ++ red[0] ++ "_" ++ n, &.{ D, D, U }, &.{
                    step(entry(red[1] ++ "_" ++ v.elem ++ "_q_" ++ v.arrangement), &.{ w(1), r(2) }),
                    step(entry("umov_" ++ v.general ++ "_q_" ++ v.lane), &.{ w(0), r(1), lit(0) }),
                }),
            };
        }
        return out;
    }
}

fn laneDefs(comptime v: Lanes) []const Def {
    comptime {
        const n = v.name;
        const across = "_q_q_" ++ v.lane;
        var out: []const Def = &.{
            single("sqrt_" ++ n, &.{ D, U }, step(entry("fsqrt_q_q_" ++ v.arrangement), &.{ w(0), r(1) })),
            single("splat_" ++ n, &.{ D, U }, step(entry("dup" ++ across ++ "_" ++ v.arrangement), &.{ w(0), r(1), lit(0) })),
            single("extract_" ++ n, &.{ D, U }, step(entry("dup_" ++ v.element ++ "_q_" ++ v.lane), &.{ w(0), r(1), param(0) })),
            seq("insert_" ++ n, &.{ D, U, U }, &.{
                step(.orr_q_q_q_16b, &.{ w(0), r(1), r(1) }),
                step(entry("ins_q_" ++ v.lane ++ across[2..]), &.{ rw(0, 0), param(0), r(2), lit(0) }),
            }),
        };
        for ([_][]const u8{ "add", "sub", "mul", "div", "min", "max", "cmeq", "cmgt", "cmge" }) |a| out = out ++ &[_]Def{
            single("f" ++ a ++ "_" ++ n, &.{ D, U, U }, step(entry("f" ++ a ++ "_q_q_q_" ++ v.arrangement), &.{ w(0), r(1), r(2) })),
        };
        return out;
    }
}
