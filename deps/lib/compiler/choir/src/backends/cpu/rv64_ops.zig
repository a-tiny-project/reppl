const std = @import("std");
const isa = @import("isa");
const op_table = @import("op_table.zig");
const spec = isa.riscv64.spec;

const Template = spec.Template;
const Step = spec.Step;
const Arg = spec.Arg;
const Id = spec.Id;
const Reg = spec.Reg;

pub const Def = op_table.Def(Template);

pub const t5: Reg = .{ .class = spec.gpr, .index = 30 };
pub const t6: Reg = .{ .class = spec.gpr, .index = 31 };
pub const ft11: Reg = .{ .class = spec.fpr, .index = 31 };

fn r(k: u8) Arg {
    return .{ .read = k };
}

fn w(k: u8) Arg {
    return .{ .write = k };
}

fn param(k: u8) Arg {
    return .{ .imm = .{ .param = k } };
}

fn lit(v: i64) Arg {
    return .{ .imm = .{ .literal = v } };
}

fn symbol(comptime kind: isa.machine.Reloc.Mode) Arg {
    return .{ .imm = .{ .symbol = .{ .param = 0, .kind = kind, .check = kind != .pcrel_lo12 } } };
}

fn got(comptime kind: isa.machine.Reloc.Mode) Arg {
    return .{ .imm = .{ .symbol = .{ .param = 0, .kind = kind, .got = true, .check = kind != .pcrel_lo12 } } };
}

const target: Arg = .{ .target = 0 };
const zero_reg: Arg = .{ .register = spec.zero };
const scratch1: Arg = .{ .reserved = t5 };
const scratch2: Arg = .{ .reserved = t6 };

fn base(k: u8, disp: u8) Arg {
    return .{ .address = .{ .base = .{ .operand = k }, .disp = .{ .param = disp } } };
}

fn at(k: u8) Arg {
    return .{ .address = .{ .base = .{ .operand = k } } };
}

fn frame(disp: u8) Arg {
    return .{ .address = .{ .base = .frame, .disp = .{ .param = disp } } };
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

const Size = struct { name: []const u8, load_u: Id, load_s: Id, store: Id };

const sizes = [_]Size{
    .{ .name = "1", .load_u = .lbu_x_ml8, .load_s = .lb_x_ml8, .store = .sb_x_ms8 },
    .{ .name = "2", .load_u = .lhu_x_ml16, .load_s = .lh_x_ml16, .store = .sh_x_ms16 },
    .{ .name = "4", .load_u = .lwu_x_ml32, .load_s = .lw_x_ml32, .store = .sw_x_ms32 },
    .{ .name = "8", .load_u = .ld_x_ml64, .load_s = .ld_x_ml64, .store = .sd_x_ms64 },
};

const FloatDesc = struct {
    name: []const u8,
    suffix: []const u8,
    reg_tok: []const u8,
    load: Id,
    store: Id,
    fmv_from_int: Id,
    fmv_to_int: Id,
    fcvt_from_other: Id,
};

const floats = [_]FloatDesc{
    .{
        .name = "f32",
        .suffix = "s",
        .reg_tok = "fs",
        .load = .flw_fs_ml32,
        .store = .fsw_fs_ms32,
        .fmv_from_int = .fmv_w_x_fs_w,
        .fmv_to_int = .fmv_x_w_w_fs,
        .fcvt_from_other = .fcvt_s_d_fs_fd_rm,
    },
    .{
        .name = "f64",
        .suffix = "d",
        .reg_tok = "fd",
        .load = .fld_fd_ml64,
        .store = .fsd_fd_ms64,
        .fmv_from_int = .fmv_d_x_fd_x,
        .fmv_to_int = .fmv_x_d_x_fd,
        .fcvt_from_other = .fcvt_d_s_fd_fs_rm,
    },
};

fn entry(comptime name: []const u8) Id {
    return @field(Id, name);
}

fn floatDefs(comptime f: FloatDesc) []const Def {
    comptime {
        const n = f.name;
        const s = f.suffix;
        const rt = f.reg_tok;
        const dyn = lit(7);
        const rtz = lit(1);
        const fadd = entry("fadd_" ++ s ++ "_" ++ rt ++ "_" ++ rt ++ "_" ++ rt ++ "_rm");
        const fsub = entry("fsub_" ++ s ++ "_" ++ rt ++ "_" ++ rt ++ "_" ++ rt ++ "_rm");
        const fmul = entry("fmul_" ++ s ++ "_" ++ rt ++ "_" ++ rt ++ "_" ++ rt ++ "_rm");
        const fdiv = entry("fdiv_" ++ s ++ "_" ++ rt ++ "_" ++ rt ++ "_" ++ rt ++ "_rm");
        const fsqrt = entry("fsqrt_" ++ s ++ "_" ++ rt ++ "_" ++ rt ++ "_rm");
        const fmadd = entry("fmadd_" ++ s ++ "_" ++ rt ++ "_" ++ rt ++ "_" ++ rt ++ "_" ++ rt ++ "_rm");
        const fsgnj = entry("fsgnj_" ++ s ++ "_" ++ rt ++ "_" ++ rt ++ "_" ++ rt);
        const fsgnjn = entry("fsgnjn_" ++ s ++ "_" ++ rt ++ "_" ++ rt ++ "_" ++ rt);
        const fsgnjx = entry("fsgnjx_" ++ s ++ "_" ++ rt ++ "_" ++ rt ++ "_" ++ rt);
        const feq = entry("feq_" ++ s ++ "_x_" ++ rt ++ "_" ++ rt);
        const flt = entry("flt_" ++ s ++ "_x_" ++ rt ++ "_" ++ rt);
        const fle = entry("fle_" ++ s ++ "_x_" ++ rt ++ "_" ++ rt);
        return &.{
            single("mload_" ++ n, &.{ D, U }, step(f.load, &.{ w(0), base(1, 0) })),
            single("mstore_" ++ n, &.{ U, U }, step(f.store, &.{ r(0), base(1, 0) })),
            single("fload_" ++ n, &.{D}, step(f.load, &.{ w(0), frame(0) })),
            single("fstore_" ++ n, &.{U}, step(f.store, &.{ r(0), frame(0) })),
            single("fadd_" ++ n, &.{ D, U, U }, step(fadd, &.{ w(0), r(1), r(2), dyn })),
            single("fsub_" ++ n, &.{ D, U, U }, step(fsub, &.{ w(0), r(1), r(2), dyn })),
            single("fmul_" ++ n, &.{ D, U, U }, step(fmul, &.{ w(0), r(1), r(2), dyn })),
            single("fdiv_" ++ n, &.{ D, U, U }, step(fdiv, &.{ w(0), r(1), r(2), dyn })),
            single("fsqrt_" ++ n, &.{ D, U }, step(fsqrt, &.{ w(0), r(1), dyn })),
            single("fma_" ++ n, &.{ D, U, U, U }, step(fmadd, &.{ w(0), r(1), r(2), r(3), dyn })),
            single("fneg_" ++ n, &.{ D, U }, step(fsgnjn, &.{ w(0), r(1), r(1) })),
            single("fabs_" ++ n, &.{ D, U }, step(fsgnjx, &.{ w(0), r(1), r(1) })),
            single("fcopysign_" ++ n, &.{ D, U, U }, step(fsgnj, &.{ w(0), r(1), r(2) })),
            single("fconvert_" ++ n, &.{ D, U }, step(f.fcvt_from_other, &.{ w(0), r(1), dyn })),
            single("bits_to_" ++ n, &.{ D, U }, step(f.fmv_from_int, &.{ w(0), r(1) })),
            single("bits_of_" ++ n, &.{ D, U }, step(f.fmv_to_int, &.{ w(0), r(1) })),
            single("sitofp32_" ++ n, &.{ D, U }, step(entry("fcvt_" ++ s ++ "_w_" ++ rt ++ "_w_rm"), &.{ w(0), r(1), dyn })),
            single("uitofp32_" ++ n, &.{ D, U }, step(entry("fcvt_" ++ s ++ "_wu_" ++ rt ++ "_w_rm"), &.{ w(0), r(1), dyn })),
            single("sitofp64_" ++ n, &.{ D, U }, step(entry("fcvt_" ++ s ++ "_l_" ++ rt ++ "_x_rm"), &.{ w(0), r(1), dyn })),
            single("uitofp64_" ++ n, &.{ D, U }, step(entry("fcvt_" ++ s ++ "_lu_" ++ rt ++ "_x_rm"), &.{ w(0), r(1), dyn })),
            single("fptosi32_" ++ n, &.{ D, U }, step(entry("fcvt_w_" ++ s ++ "_w_" ++ rt ++ "_rm"), &.{ w(0), r(1), rtz })),
            single("fptoui32_" ++ n, &.{ D, U }, step(entry("fcvt_wu_" ++ s ++ "_w_" ++ rt ++ "_rm"), &.{ w(0), r(1), rtz })),
            single("fptosi64_" ++ n, &.{ D, U }, step(entry("fcvt_l_" ++ s ++ "_x_" ++ rt ++ "_rm"), &.{ w(0), r(1), rtz })),
            single("fptoui64_" ++ n, &.{ D, U }, step(entry("fcvt_lu_" ++ s ++ "_x_" ++ rt ++ "_rm"), &.{ w(0), r(1), rtz })),
            single("fcmp_oeq_" ++ n, &.{ D, U, U }, step(feq, &.{ w(0), r(1), r(2) })),
            single("fcmp_olt_" ++ n, &.{ D, U, U }, step(flt, &.{ w(0), r(1), r(2) })),
            single("fcmp_ole_" ++ n, &.{ D, U, U }, step(fle, &.{ w(0), r(1), r(2) })),
            single("fcmp_ogt_" ++ n, &.{ D, U, U }, step(flt, &.{ w(0), r(2), r(1) })),
            single("fcmp_oge_" ++ n, &.{ D, U, U }, step(fle, &.{ w(0), r(2), r(1) })),
            seq("fcmp_une_" ++ n, &.{ D, U, U }, &.{
                step(feq, &.{ w(0), r(1), r(2) }),
                step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
            }),
            seq("fcmp_ugt_" ++ n, &.{ D, U, U }, &.{
                step(fle, &.{ w(0), r(1), r(2) }),
                step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
            }),
            seq("fcmp_uge_" ++ n, &.{ D, U, U }, &.{
                step(flt, &.{ w(0), r(1), r(2) }),
                step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
            }),
            seq("fcmp_ult_" ++ n, &.{ D, U, U }, &.{
                step(fle, &.{ w(0), r(2), r(1) }),
                step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
            }),
            seq("fcmp_ule_" ++ n, &.{ D, U, U }, &.{
                step(flt, &.{ w(0), r(2), r(1) }),
                step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
            }),
            seq("fcmp_ord_" ++ n, &.{ D, U, U }, &.{
                step(feq, &.{ scratch1, r(1), r(1) }),
                step(feq, &.{ scratch2, r(2), r(2) }),
                step(.and_x_x_x, &.{ w(0), scratch1, scratch2 }),
            }),
            seq("fcmp_uno_" ++ n, &.{ D, U, U }, &.{
                step(feq, &.{ scratch1, r(1), r(1) }),
                step(feq, &.{ scratch2, r(2), r(2) }),
                step(.and_x_x_x, &.{ w(0), scratch1, scratch2 }),
                step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
            }),
            seq("fcmp_one_" ++ n, &.{ D, U, U }, &.{
                step(flt, &.{ scratch1, r(1), r(2) }),
                step(flt, &.{ scratch2, r(2), r(1) }),
                step(.or_x_x_x, &.{ w(0), scratch1, scratch2 }),
            }),
            seq("fcmp_ueq_" ++ n, &.{ D, U, U }, &.{
                step(flt, &.{ scratch1, r(1), r(2) }),
                step(flt, &.{ scratch2, r(2), r(1) }),
                step(.or_x_x_x, &.{ w(0), scratch1, scratch2 }),
                step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
            }),
        };
    }
}

const AmoOp = struct { name: []const u8, w_id: Id, d_id: Id };

const amo_ops = [_]AmoOp{
    .{ .name = "xchg", .w_id = .amoswap_w_w_w_ma32_aqrl, .d_id = .amoswap_d_x_x_ma64_aqrl },
    .{ .name = "add", .w_id = .amoadd_w_w_w_ma32_aqrl, .d_id = .amoadd_d_x_x_ma64_aqrl },
    .{ .name = "and", .w_id = .amoand_w_w_w_ma32_aqrl, .d_id = .amoand_d_x_x_ma64_aqrl },
    .{ .name = "or", .w_id = .amoor_w_w_w_ma32_aqrl, .d_id = .amoor_d_x_x_ma64_aqrl },
    .{ .name = "xor", .w_id = .amoxor_w_w_w_ma32_aqrl, .d_id = .amoxor_d_x_x_ma64_aqrl },
    .{ .name = "smin", .w_id = .amomin_w_w_w_ma32_aqrl, .d_id = .amomin_d_x_x_ma64_aqrl },
    .{ .name = "smax", .w_id = .amomax_w_w_w_ma32_aqrl, .d_id = .amomax_d_x_x_ma64_aqrl },
    .{ .name = "umin", .w_id = .amominu_w_w_w_ma32_aqrl, .d_id = .amominu_d_x_x_ma64_aqrl },
    .{ .name = "umax", .w_id = .amomaxu_w_w_w_ma32_aqrl, .d_id = .amomaxu_d_x_x_ma64_aqrl },
};

pub const defs: []const Def = blk: {
    @setEvalBranchQuota(500_000);
    var out: []const Def = &.{
        single("alu_add", &.{ D, U, U }, step(.add_x_x_x, &.{ w(0), r(1), r(2) })),
        single("alu_sub", &.{ D, U, U }, step(.sub_x_x_x, &.{ w(0), r(1), r(2) })),
        single("alu_mul", &.{ D, U, U }, step(.mul_x_x_x, &.{ w(0), r(1), r(2) })),
        single("alu_and", &.{ D, U, U }, step(.and_x_x_x, &.{ w(0), r(1), r(2) })),
        single("alu_or", &.{ D, U, U }, step(.or_x_x_x, &.{ w(0), r(1), r(2) })),
        single("alu_xor", &.{ D, U, U }, step(.xor_x_x_x, &.{ w(0), r(1), r(2) })),
        single("alu_sll", &.{ D, U, U }, step(.sll_x_x_x, &.{ w(0), r(1), r(2) })),
        single("alu_srl", &.{ D, U, U }, step(.srl_x_x_x, &.{ w(0), r(1), r(2) })),
        single("alu_sra", &.{ D, U, U }, step(.sra_x_x_x, &.{ w(0), r(1), r(2) })),
        single("sdiv", &.{ D, U, U }, step(.div_x_x_x, &.{ w(0), r(1), r(2) })),
        single("udiv", &.{ D, U, U }, step(.divu_x_x_x, &.{ w(0), r(1), r(2) })),
        single("srem", &.{ D, U, U }, step(.rem_x_x_x, &.{ w(0), r(1), r(2) })),
        single("urem", &.{ D, U, U }, step(.remu_x_x_x, &.{ w(0), r(1), r(2) })),
        single("smulh", &.{ D, U, U }, step(.mulh_x_x_x, &.{ w(0), r(1), r(2) })),
        single("umulh", &.{ D, U, U }, step(.mulhu_x_x_x, &.{ w(0), r(1), r(2) })),

        single("add_imm", &.{ D, U }, step(.addi_x_x_imm12, &.{ w(0), r(1), param(0) })),
        single("and_imm", &.{ D, U }, step(.andi_x_x_imm12, &.{ w(0), r(1), param(0) })),
        single("or_imm", &.{ D, U }, step(.ori_x_x_imm12, &.{ w(0), r(1), param(0) })),
        single("xor_imm", &.{ D, U }, step(.xori_x_x_imm12, &.{ w(0), r(1), param(0) })),
        single("sll_imm", &.{ D, U }, step(.slli_x_x_imm6, &.{ w(0), r(1), param(0) })),
        single("srl_imm", &.{ D, U }, step(.srli_x_x_imm6, &.{ w(0), r(1), param(0) })),
        single("sra_imm", &.{ D, U }, step(.srai_x_x_imm6, &.{ w(0), r(1), param(0) })),
        single("neg", &.{ D, U }, step(.sub_x_x_x, &.{ w(0), zero_reg, r(1) })),
        single("not", &.{ D, U }, step(.xori_x_x_imm12, &.{ w(0), r(1), lit(-1) })),

        single("alu32_add", &.{ D, U, U }, step(.addw_w_w_w, &.{ w(0), r(1), r(2) })),
        single("alu32_sub", &.{ D, U, U }, step(.subw_w_w_w, &.{ w(0), r(1), r(2) })),
        single("alu32_mul", &.{ D, U, U }, step(.mulw_w_w_w, &.{ w(0), r(1), r(2) })),
        single("alu32_sll", &.{ D, U, U }, step(.sllw_w_w_w, &.{ w(0), r(1), r(2) })),
        single("alu32_srl", &.{ D, U, U }, step(.srlw_w_w_w, &.{ w(0), r(1), r(2) })),
        single("alu32_sra", &.{ D, U, U }, step(.sraw_w_w_w, &.{ w(0), r(1), r(2) })),
        single("sdiv32", &.{ D, U, U }, step(.divw_w_w_w, &.{ w(0), r(1), r(2) })),
        single("udiv32", &.{ D, U, U }, step(.divuw_w_w_w, &.{ w(0), r(1), r(2) })),
        single("srem32", &.{ D, U, U }, step(.remw_w_w_w, &.{ w(0), r(1), r(2) })),
        single("urem32", &.{ D, U, U }, step(.remuw_w_w_w, &.{ w(0), r(1), r(2) })),
        single("add32_imm", &.{ D, U }, step(.addiw_w_w_imm12, &.{ w(0), r(1), param(0) })),
        single("sll32_imm", &.{ D, U }, step(.slliw_w_w_imm5, &.{ w(0), r(1), param(0) })),
        single("srl32_imm", &.{ D, U }, step(.srliw_w_w_imm5, &.{ w(0), r(1), param(0) })),
        single("sra32_imm", &.{ D, U }, step(.sraiw_w_w_imm5, &.{ w(0), r(1), param(0) })),
        single("neg32", &.{ D, U }, step(.subw_w_w_w, &.{ w(0), zero_reg, r(1) })),
        single("sext_w", &.{ D, U }, step(.addiw_w_w_imm12, &.{ w(0), r(1), lit(0) })),

        seq("zext_i8", &.{ D, U }, &.{step(.andi_x_x_imm12, &.{ w(0), r(1), lit(0xff) })}),
        seq("zext_i16", &.{ D, U }, &.{
            step(.slli_x_x_imm6, &.{ w(0), r(1), lit(48) }),
            step(.srli_x_x_imm6, &.{ w(0), r(0), lit(48) }),
        }),
        seq("zext_i32", &.{ D, U }, &.{
            step(.slli_x_x_imm6, &.{ w(0), r(1), lit(32) }),
            step(.srli_x_x_imm6, &.{ w(0), r(0), lit(32) }),
        }),
        seq("sext_i8", &.{ D, U }, &.{
            step(.slli_x_x_imm6, &.{ w(0), r(1), lit(56) }),
            step(.srai_x_x_imm6, &.{ w(0), r(0), lit(56) }),
        }),
        seq("sext_i16", &.{ D, U }, &.{
            step(.slli_x_x_imm6, &.{ w(0), r(1), lit(48) }),
            step(.srai_x_x_imm6, &.{ w(0), r(0), lit(48) }),
        }),

        seq("rotr64", &.{ D, U, U }, &.{
            step(.srl_x_x_x, &.{ scratch1, r(1), r(2) }),
            step(.sub_x_x_x, &.{ scratch2, zero_reg, r(2) }),
            step(.sll_x_x_x, &.{ scratch2, r(1), scratch2 }),
            step(.or_x_x_x, &.{ w(0), scratch1, scratch2 }),
        }),
        seq("rotr32", &.{ D, U, U }, &.{
            step(.srlw_w_w_w, &.{ scratch1, r(1), r(2) }),
            step(.subw_w_w_w, &.{ scratch2, zero_reg, r(2) }),
            step(.sllw_w_w_w, &.{ scratch2, r(1), scratch2 }),
            step(.or_x_x_x, &.{ w(0), scratch1, scratch2 }),
        }),

        seq("cmp_eq", &.{ D, U, U }, &.{
            step(.xor_x_x_x, &.{ w(0), r(1), r(2) }),
            step(.sltiu_x_x_imm12, &.{ w(0), r(0), lit(1) }),
        }),
        seq("cmp_ne", &.{ D, U, U }, &.{
            step(.xor_x_x_x, &.{ w(0), r(1), r(2) }),
            step(.sltu_x_x_x, &.{ w(0), zero_reg, r(0) }),
        }),
        single("cmp_slt", &.{ D, U, U }, step(.slt_x_x_x, &.{ w(0), r(1), r(2) })),
        single("cmp_sgt", &.{ D, U, U }, step(.slt_x_x_x, &.{ w(0), r(2), r(1) })),
        seq("cmp_sle", &.{ D, U, U }, &.{
            step(.slt_x_x_x, &.{ w(0), r(2), r(1) }),
            step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
        }),
        seq("cmp_sge", &.{ D, U, U }, &.{
            step(.slt_x_x_x, &.{ w(0), r(1), r(2) }),
            step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
        }),
        single("cmp_ult", &.{ D, U, U }, step(.sltu_x_x_x, &.{ w(0), r(1), r(2) })),
        single("cmp_ugt", &.{ D, U, U }, step(.sltu_x_x_x, &.{ w(0), r(2), r(1) })),
        seq("cmp_ule", &.{ D, U, U }, &.{
            step(.sltu_x_x_x, &.{ w(0), r(2), r(1) }),
            step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
        }),
        seq("cmp_uge", &.{ D, U, U }, &.{
            step(.sltu_x_x_x, &.{ w(0), r(1), r(2) }),
            step(.xori_x_x_imm12, &.{ w(0), r(0), lit(1) }),
        }),

        single("br_nz", &.{U}, step(.bne_x_x_rel12, &.{ r(0), zero_reg, target })),
        single("br_eq", &.{ U, U }, step(.beq_x_x_rel12, &.{ r(0), r(1), target })),
        single("br_ne", &.{ U, U }, step(.bne_x_x_rel12, &.{ r(0), r(1), target })),
        single("br_slt", &.{ U, U }, step(.blt_x_x_rel12, &.{ r(0), r(1), target })),
        single("br_sge", &.{ U, U }, step(.bge_x_x_rel12, &.{ r(0), r(1), target })),
        single("br_sgt", &.{ U, U }, step(.blt_x_x_rel12, &.{ r(1), r(0), target })),
        single("br_sle", &.{ U, U }, step(.bge_x_x_rel12, &.{ r(1), r(0), target })),
        single("br_ult", &.{ U, U }, step(.bltu_x_x_rel12, &.{ r(0), r(1), target })),
        single("br_uge", &.{ U, U }, step(.bgeu_x_x_rel12, &.{ r(0), r(1), target })),
        single("br_ugt", &.{ U, U }, step(.bltu_x_x_rel12, &.{ r(1), r(0), target })),
        single("br_ule", &.{ U, U }, step(.bgeu_x_x_rel12, &.{ r(1), r(0), target })),

        seq("select", &.{ D, U, U, U }, &.{
            step(.addi_x_x_imm12, &.{ w(0), r(3), lit(0) }),
            step(.beq_x_x_rel12, &.{ r(1), zero_reg, .past }),
            step(.addi_x_x_imm12, &.{ w(0), r(2), lit(0) }),
        }),
        seq("fselect", &.{ D, U, U, U }, &.{
            step(.fsgnj_d_fd_fd_fd, &.{ w(0), r(3), r(3) }),
            step(.beq_x_x_rel12, &.{ r(1), zero_reg, .past }),
            step(.fsgnj_d_fd_fd_fd, &.{ w(0), r(2), r(2) }),
        }),

        seq("flagged_uadd64", &.{ D, D, U, U }, &.{
            step(.add_x_x_x, &.{ scratch1, r(2), r(3) }),
            step(.sltu_x_x_x, &.{ w(1), scratch1, r(2) }),
            step(.addi_x_x_imm12, &.{ w(0), scratch1, lit(0) }),
        }),
        seq("flagged_usub64", &.{ D, D, U, U }, &.{
            step(.sltu_x_x_x, &.{ scratch1, r(2), r(3) }),
            step(.sub_x_x_x, &.{ w(0), r(2), r(3) }),
            step(.addi_x_x_imm12, &.{ w(1), scratch1, lit(0) }),
        }),
        seq("flagged_sadd64", &.{ D, D, U, U }, &.{
            step(.add_x_x_x, &.{ scratch1, r(2), r(3) }),
            step(.xor_x_x_x, &.{ scratch2, scratch1, r(2) }),
            step(.xor_x_x_x, &.{ w(1), scratch1, r(3) }),
            step(.and_x_x_x, &.{ w(1), scratch2, r(1) }),
            step(.slti_x_x_imm12, &.{ w(1), r(1), lit(0) }),
            step(.addi_x_x_imm12, &.{ w(0), scratch1, lit(0) }),
        }),
        seq("flagged_ssub64", &.{ D, D, U, U }, &.{
            step(.sub_x_x_x, &.{ scratch1, r(2), r(3) }),
            step(.xor_x_x_x, &.{ scratch2, r(2), r(3) }),
            step(.xor_x_x_x, &.{ w(1), r(2), scratch1 }),
            step(.and_x_x_x, &.{ w(1), scratch2, r(1) }),
            step(.slti_x_x_imm12, &.{ w(1), r(1), lit(0) }),
            step(.addi_x_x_imm12, &.{ w(0), scratch1, lit(0) }),
        }),
        seq("flagged_uadd32", &.{ D, D, U, U }, &.{
            step(.addw_w_w_w, &.{ scratch1, r(2), r(3) }),
            step(.sltu_x_x_x, &.{ w(1), scratch1, r(2) }),
            step(.addi_x_x_imm12, &.{ w(0), scratch1, lit(0) }),
        }),
        seq("flagged_usub32", &.{ D, D, U, U }, &.{
            step(.sltu_x_x_x, &.{ scratch1, r(2), r(3) }),
            step(.subw_w_w_w, &.{ w(0), r(2), r(3) }),
            step(.addi_x_x_imm12, &.{ w(1), scratch1, lit(0) }),
        }),
        seq("flagged_sadd32", &.{ D, D, U, U }, &.{
            step(.addw_w_w_w, &.{ scratch1, r(2), r(3) }),
            step(.xor_x_x_x, &.{ scratch2, scratch1, r(2) }),
            step(.xor_x_x_x, &.{ w(1), scratch1, r(3) }),
            step(.and_x_x_x, &.{ w(1), scratch2, r(1) }),
            step(.slti_x_x_imm12, &.{ w(1), r(1), lit(0) }),
            step(.addi_x_x_imm12, &.{ w(0), scratch1, lit(0) }),
        }),
        seq("flagged_ssub32", &.{ D, D, U, U }, &.{
            step(.subw_w_w_w, &.{ scratch1, r(2), r(3) }),
            step(.xor_x_x_x, &.{ scratch2, r(2), r(3) }),
            step(.xor_x_x_x, &.{ w(1), r(2), scratch1 }),
            step(.and_x_x_x, &.{ w(1), scratch2, r(1) }),
            step(.slti_x_x_imm12, &.{ w(1), r(1), lit(0) }),
            step(.addi_x_x_imm12, &.{ w(0), scratch1, lit(0) }),
        }),

        seq("global_addr", &.{D}, &.{
            step(.auipc_x_rel20, &.{ w(0), symbol(.pcrel_hi20) }),
            step(.addi_x_x_imm12, &.{ w(0), r(0), symbol(.pcrel_lo12) }),
        }),
        seq("got_addr", &.{D}, &.{
            step(.auipc_x_rel20, &.{ scratch1, got(.pcrel_hi20) }),
            step(.ld_x_ml64, &.{ w(0), .{ .address = .{ .base = .{ .register = t5 }, .disp = got(.pcrel_lo12).imm } } }),
        }),

        single("fence_acquire", &.{}, step(.fence_pred_succ, &.{ lit(0b0010), lit(0b0011) })),
        single("fence_release", &.{}, step(.fence_pred_succ, &.{ lit(0b0011), lit(0b0001) })),
        single("fence_full", &.{}, step(.fence_pred_succ, &.{ lit(0b0011), lit(0b0011) })),

        single("fmv_dx", &.{ D, U }, step(.fmv_d_x_fd_x, &.{ w(0), r(1) })),
        single("fmv_wx", &.{ D, U }, step(.fmv_w_x_fs_w, &.{ w(0), r(1) })),
        single("fmv_xd", &.{ D, U }, step(.fmv_x_d_x_fd, &.{ w(0), r(1) })),
        single("trap", &.{}, step(.ebreak, &.{})),
    };

    for (sizes) |s| {
        out = out ++ &[_]Def{
            single("mload_" ++ s.name, &.{ D, U }, step(s.load_u, &.{ w(0), base(1, 0) })),
            single("mloads_" ++ s.name, &.{ D, U }, step(s.load_s, &.{ w(0), base(1, 0) })),
            single("mstore_" ++ s.name, &.{ U, U }, step(s.store, &.{ r(0), base(1, 0) })),
            single("fload_" ++ s.name, &.{D}, step(s.load_u, &.{ w(0), frame(0) })),
            single("floads_" ++ s.name, &.{D}, step(s.load_s, &.{ w(0), frame(0) })),
            single("fstore_" ++ s.name, &.{U}, step(s.store, &.{ r(0), frame(0) })),
            seq("load_ord_" ++ s.name, &.{ D, U }, &.{
                step(.fence_pred_succ, &.{ lit(0b0011), lit(0b0011) }),
                step(s.load_u, &.{ w(0), at(1) }),
                step(.fence_pred_succ, &.{ lit(0b0011), lit(0b0011) }),
            }),
            seq("loads_ord_" ++ s.name, &.{ D, U }, &.{
                step(.fence_pred_succ, &.{ lit(0b0011), lit(0b0011) }),
                step(s.load_s, &.{ w(0), at(1) }),
                step(.fence_pred_succ, &.{ lit(0b0011), lit(0b0011) }),
            }),
            seq("store_ord_" ++ s.name, &.{ U, U }, &.{
                step(.fence_pred_succ, &.{ lit(0b0011), lit(0b0011) }),
                step(s.store, &.{ r(0), at(1) }),
                step(.fence_pred_succ, &.{ lit(0b0011), lit(0b0011) }),
            }),
        };
    }

    for (amo_ops) |a| {
        out = out ++ &[_]Def{
            single("amo32_" ++ a.name, &.{ D, U, U }, step(a.w_id, &.{ w(0), r(2), at(1), lit(0) })),
            single("amo32_" ++ a.name ++ "_ord", &.{ D, U, U }, step(a.w_id, &.{ w(0), r(2), at(1), lit(3) })),
            single("amo64_" ++ a.name, &.{ D, U, U }, step(a.d_id, &.{ w(0), r(2), at(1), lit(0) })),
            single("amo64_" ++ a.name ++ "_ord", &.{ D, U, U }, step(a.d_id, &.{ w(0), r(2), at(1), lit(3) })),
        };
    }

    for (floats) |f| out = out ++ floatDefs(f);
    break :blk out;
};

fn earlyUnary(comptime class: u8) []const op_table.Slot {
    return &.{
        .{ .kind = .def, .pos = .early, .class = class },
        .{ .kind = .use, .pos = .early, .class = class },
    };
}

fn earlyCas() []const op_table.Slot {
    return &.{
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .use, .pos = .early, .class = spec.gpr },
        .{ .kind = .use, .pos = .early, .class = spec.gpr },
        .{ .kind = .use, .pos = .early, .class = spec.gpr },
    };
}

fn earlySubwordCas() []const op_table.Slot {
    return &.{
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .use, .pos = .early, .class = spec.gpr },
        .{ .kind = .use, .pos = .early, .class = spec.gpr },
        .{ .kind = .use, .pos = .early, .class = spec.gpr },
    };
}

fn earlySubwordRmw() []const op_table.Slot {
    return &.{
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .use, .pos = .early, .class = spec.gpr },
        .{ .kind = .use, .pos = .early, .class = spec.gpr },
    };
}

fn framed(comptime prefix: []const u8, comptime kind: @FieldType(op_table.Slot, "kind")) [4]op_table.Pseudo {
    var out: [4]op_table.Pseudo = undefined;
    for (sizes, &out) |s, *p| p.* = .{
        .name = std.fmt.comptimePrint("{s}{s}", .{ prefix, s.name }),
        .desc = .{ .operands = &.{.{ .kind = kind, .pos = if (kind == .def) .late else .early, .class = spec.gpr }} },
    };
    return out;
}

const pseudo = op_table.pseudo ++ [_]op_table.Pseudo{
    .{ .name = "mov_i64", .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .class = spec.gpr }} } },
    .{ .name = "fconst_f32", .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .class = spec.fpr }} } },
    .{ .name = "fconst_f64", .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .class = spec.fpr }} } },
    .{ .name = "clz32", .desc = .{ .operands = earlyUnary(spec.gpr) } },
    .{ .name = "clz64", .desc = .{ .operands = earlyUnary(spec.gpr) } },
    .{ .name = "ctz32", .desc = .{ .operands = earlyUnary(spec.gpr) } },
    .{ .name = "ctz64", .desc = .{ .operands = earlyUnary(spec.gpr) } },
    .{ .name = "popcnt32", .desc = .{ .operands = earlyUnary(spec.gpr) } },
    .{ .name = "popcnt64", .desc = .{ .operands = earlyUnary(spec.gpr) } },
    .{ .name = "bswap32", .desc = .{ .operands = &.{
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .use, .pos = .early, .class = spec.gpr },
    } } },
    .{ .name = "bswap64", .desc = .{ .operands = &.{
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .def, .pos = .early, .class = spec.gpr },
        .{ .kind = .use, .pos = .early, .class = spec.gpr },
    } } },
    .{ .name = "ffloor_f32", .desc = .{ .operands = earlyUnary(spec.fpr) } },
    .{ .name = "fceil_f32", .desc = .{ .operands = earlyUnary(spec.fpr) } },
    .{ .name = "ftrunc_f32", .desc = .{ .operands = earlyUnary(spec.fpr) } },
    .{ .name = "fnearest_f32", .desc = .{ .operands = earlyUnary(spec.fpr) } },
    .{ .name = "ffloor_f64", .desc = .{ .operands = earlyUnary(spec.fpr) } },
    .{ .name = "fceil_f64", .desc = .{ .operands = earlyUnary(spec.fpr) } },
    .{ .name = "ftrunc_f64", .desc = .{ .operands = earlyUnary(spec.fpr) } },
    .{ .name = "fnearest_f64", .desc = .{ .operands = earlyUnary(spec.fpr) } },
    .{ .name = "cas32", .desc = .{ .operands = earlyCas() } },
    .{ .name = "cas32_ord", .desc = .{ .operands = earlyCas() } },
    .{ .name = "cas64", .desc = .{ .operands = earlyCas() } },
    .{ .name = "cas64_ord", .desc = .{ .operands = earlyCas() } },
    .{ .name = "cas8", .desc = .{ .operands = earlySubwordCas() } },
    .{ .name = "cas8_ord", .desc = .{ .operands = earlySubwordCas() } },
    .{ .name = "cas16", .desc = .{ .operands = earlySubwordCas() } },
    .{ .name = "cas16_ord", .desc = .{ .operands = earlySubwordCas() } },
    .{ .name = "amo8", .desc = .{ .operands = earlySubwordRmw() } },
    .{ .name = "amo8_ord", .desc = .{ .operands = earlySubwordRmw() } },
    .{ .name = "amo16", .desc = .{ .operands = earlySubwordRmw() } },
    .{ .name = "amo16_ord", .desc = .{ .operands = earlySubwordRmw() } },
    .{ .name = "call_far", .desc = .{ .variadic = true, .flags = .clobber, .clobbers = .call } },
    .{ .name = "faddr", .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .class = spec.gpr }} } },
    .{ .name = "reserve", .desc = .{} },
    .{ .name = "incoming_addr", .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .class = spec.gpr }} } },
    .{ .name = "outgoing_addr", .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .class = spec.gpr }} } },
} ++ framed("incoming_load_", .def) ++ framed("outgoing_store_", .use);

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
