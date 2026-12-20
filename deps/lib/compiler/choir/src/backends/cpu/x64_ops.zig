const std = @import("std");
const isa = @import("isa");
const op_table = @import("op_table.zig");
const spec = isa.x86.spec;

const Template = spec.Template;
const Step = spec.Step;
const Arg = spec.Arg;
const Id = spec.Id;

pub const Def = op_table.Def(Template);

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

fn cc(c: spec.Condition) Arg {
    return lit(@backingInt(c));
}

const target: Arg = .{ .target = 0 };

fn base(k: u8, disp: u8) Arg {
    return .{ .address = .{ .base = .{ .operand = k }, .disp = .{ .param = disp } } };
}

fn at(k: u8) Arg {
    return .{ .address = .{ .base = .{ .operand = k } } };
}

const thread_pointer: Arg = .{ .address = .{ .segment = .fs } };

const thread_entry: Arg = .{ .address = .{ .base = .pc, .disp = .{ .symbol = .{ .param = 0, .kind = .relative, .got = true, .thread = true } } } };

fn pc(got: bool) Arg {
    return .{ .address = .{ .base = .pc, .disp = .{ .symbol = .{ .param = 0, .kind = .relative, .got = got } } } };
}

fn indexed(b: u8, i: u8, scale: u2, disp: u8) Arg {
    return .{ .address = .{ .base = .{ .operand = b }, .index = i, .scale = scale, .disp = .{ .param = disp } } };
}

fn frame(disp: u8) Arg {
    return .{ .address = .{ .base = .frame, .disp = .{ .param = disp } } };
}

fn stack(index: u8, disp: u8) Arg {
    return .{ .address = .{ .base = .{ .register = .{ .class = 0, .index = index } }, .disp = .{ .param = disp } } };
}

fn frameIndexed(i: u8, scale: u2, disp: u8) Arg {
    return .{ .address = .{ .base = .frame, .index = i, .scale = scale, .disp = .{ .param = disp } } };
}

fn step(id: Id, args: []const Arg) Step {
    return .{ .id = id, .args = args };
}

const D = spec.Role.def;
const U = spec.Role.use;

fn single(name: [:0]const u8, roles: []const spec.Role, s: Step, in_register: []const u8) Def {
    return .{ .name = name, .forms = &.{.{ .template = .{ .operands = roles, .steps = &.{s}, .in_register = in_register } }} };
}

fn seq(name: [:0]const u8, roles: []const spec.Role, steps: []const Step, in_register: []const u8) Def {
    return .{ .name = name, .forms = &.{.{ .template = .{ .operands = roles, .steps = steps, .in_register = in_register } }} };
}

const Cmp = struct { rm_r: Id, r_rm: Id };
const cmp64: Cmp = .{ .rm_r = .cmp_rm64_r64, .r_rm = .cmp_r64_rm64 };
const cmp32: Cmp = .{ .rm_r = .cmp_rm32_r32, .r_rm = .cmp_r32_rm32 };

fn compared(name: [:0]const u8, c: Cmp, roles: []const spec.Role, a: u8, b: u8, tail: []const Step) Def {
    return .{ .name = name, .forms = &.{
        .{ .when = .registers, .template = .{ .operands = roles, .steps = &[_]Step{step(c.rm_r, &.{ r(a), r(b) })} ++ tail } },
        .{ .template = .{ .operands = roles, .steps = &[_]Step{step(c.r_rm, &.{ r(a), r(b) })} ++ tail } },
    } };
}

fn comparedSelects(comptime infix: []const u8, comptime both: Id, comptime imm8: Id, comptime imm32: Id) []const Def {
    const move = step(.cmovcc_r64_rm64, &.{ rw(4, 0), r(3), param(0) });
    const float = &[_]Step{ step(.jcc_rel8, &.{ .past, param(0) }), step(.movaps_x_xm128, &.{ rw(4, 0), r(3) }) };
    var out: []const Def = &.{
        seq("cmp" ++ infix ++ "_select", &.{ D, U, U, U, U }, &.{ step(both, &.{ r(1), r(2) }), move }, &.{ 2, 3 }),
        seq("cmp" ++ infix ++ "_fselect", &.{ D, U, U, U, U }, &[_]Step{step(both, &.{ r(1), r(2) })} ++ float, &.{ 2, 3 }),
    };
    for ([_]struct { [:0]const u8, Id }{ .{ "8", imm8 }, .{ "32", imm32 } }) |c| {
        const compare = step(c[1], &.{ r(1), param(1) });
        out = out ++ &[_]Def{
            seq("cmp" ++ infix ++ "_imm" ++ c[0] ++ "_select", &.{ D, U, U, U }, &.{ compare, step(.cmovcc_r64_rm64, &.{ rw(3, 0), r(2), param(0) }) }, &.{ 1, 2 }),
            seq("cmp" ++ infix ++ "_imm" ++ c[0] ++ "_fselect", &.{ D, U, U, U }, &.{ compare, step(.jcc_rel8, &.{ .past, param(0) }), step(.movaps_x_xm128, &.{ rw(3, 0), r(2) }) }, &.{ 1, 2 }),
        };
    }
    return out;
}

fn immediateMultiply(name: [:0]const u8, imul: Id, mov: Id) Def {
    return .{ .name = name, .forms = &.{
        .{ .when = .registers, .template = .{ .operands = &.{ D, U }, .steps = &.{step(imul, &.{ w(0), r(1), param(0) })} } },
        .{ .template = .{ .operands = &.{ D, U }, .steps = &.{ step(mov, &.{ w(0), r(1) }), step(imul, &.{ w(0), r(0), param(0) }) } } },
    } };
}

const Family = struct {
    infix: []const u8,
    alus: [5]Alu,
    imul: Id,
    imul8: Id,
    imul32: Id,
    load: Id,
    neg: Id,
    not: Id,
    shifts: [3]Shift,
    cmp: Cmp,
    cmp8: Id,
    cmp32: Id,
    extend: Id,
    idiv: Id,
    div: Id,
};

fn divisions(comptime x: Family) []const Def {
    return &.{
        seq("idiv" ++ x.infix, &.{ D, D, U, U }, &.{
            .{ .id = x.extend, .implicit = &.{ r(2), w(1) } },
            .{ .id = x.idiv, .args = &.{r(3)}, .implicit = &.{ rw(2, 0), rw(1, 1) } },
        }, &.{3}),
        seq("udiv" ++ x.infix, &.{ D, D, U, U }, &.{
            step(.xor_rm32_r32, &.{ .{ .clear = 1 }, .{ .clear = 1 } }),
            .{ .id = x.div, .args = &.{r(3)}, .implicit = &.{ rw(2, 0), rw(1, 1) } },
        }, &.{3}),
    };
}

const Alu = struct { name: []const u8, rm: Id, imm8: Id, imm32: Id };
const Shift = struct { name: []const u8, imm: Id, cl: Id };

const alus = [_]Alu{
    .{ .name = "add", .rm = .add_r64_rm64, .imm8 = .add_rm64_imm8, .imm32 = .add_rm64_imm32 },
    .{ .name = "sub", .rm = .sub_r64_rm64, .imm8 = .sub_rm64_imm8, .imm32 = .sub_rm64_imm32 },
    .{ .name = "and", .rm = .and_r64_rm64, .imm8 = .and_rm64_imm8, .imm32 = .and_rm64_imm32 },
    .{ .name = "or", .rm = .or_r64_rm64, .imm8 = .or_rm64_imm8, .imm32 = .or_rm64_imm32 },
    .{ .name = "xor", .rm = .xor_r64_rm64, .imm8 = .xor_rm64_imm8, .imm32 = .xor_rm64_imm32 },
};

const overflows = [_]struct { name: []const u8, id: Id }{
    .{ .name = "add", .id = .add_r64_rm64 },
    .{ .name = "sub", .id = .sub_r64_rm64 },
    .{ .name = "imul", .id = .imul_r64_rm64 },
    .{ .name = "add32", .id = .add_r32_rm32 },
    .{ .name = "sub32", .id = .sub_r32_rm32 },
    .{ .name = "imul32", .id = .imul_r32_rm32 },
};

const shifts = [_]Shift{
    .{ .name = "shl", .imm = .shl_rm64_imm8, .cl = .shl_rm64 },
    .{ .name = "shr", .imm = .shr_rm64_imm8, .cl = .shr_rm64 },
    .{ .name = "sar", .imm = .sar_rm64_imm8, .cl = .sar_rm64 },
};

const sses = [_]struct { name: []const u8, id: Id }{
    .{ .name = "addsd", .id = .addsd_x_xm64 },
    .{ .name = "subsd", .id = .subsd_x_xm64 },
    .{ .name = "mulsd", .id = .mulsd_x_xm64 },
    .{ .name = "divsd", .id = .divsd_x_xm64 },
    .{ .name = "minsd", .id = .minsd_x_xm64 },
    .{ .name = "maxsd", .id = .maxsd_x_xm64 },
    .{ .name = "addss", .id = .addss_x_xm32 },
    .{ .name = "subss", .id = .subss_x_xm32 },
    .{ .name = "mulss", .id = .mulss_x_xm32 },
    .{ .name = "divss", .id = .divss_x_xm32 },
    .{ .name = "minss", .id = .minss_x_xm32 },
    .{ .name = "maxss", .id = .maxss_x_xm32 },
    .{ .name = "paddq", .id = .paddq_x_xm128 },
    .{ .name = "psubq", .id = .psubq_x_xm128 },
    .{ .name = "pxor", .id = .pxor_x_xm128 },
};

const Float = struct {
    name: []const u8,
    load: Id,
    store: Id,
    scale: u2,
    ucomi: Id,
    sqrt: Id,
    round: Id,
    convert: Id,
    from32: Id,
    from64: Id,
    to32: Id,
    to64: Id,
    into: Id,
    outof: Id,
    imm: Id,
    sign: i64,
};

const floats = [_]Float{
    .{ .name = "f32", .load = .movss_x_m32, .store = .movss_m32_x, .scale = 2, .ucomi = .ucomiss_x_xm32, .sqrt = .sqrtss_x_xm32, .round = .roundss_x_xm32_imm8, .convert = .cvtss2sd_x_xm32, .from32 = .cvtsi2ss_x_rm32, .from64 = .cvtsi2ss_x_rm64, .to32 = .cvttss2si_r32_xm32, .to64 = .cvttss2si_r64_xm32, .into = .movd_x_rm32, .outof = .movd_rm32_x, .imm = .mov_r32_imm32, .sign = 0x8000_0000 },
    .{ .name = "f64", .load = .movsd_x_m64, .store = .movsd_m64_x, .scale = 3, .ucomi = .ucomisd_x_xm64, .sqrt = .sqrtsd_x_xm64, .round = .roundsd_x_xm64_imm8, .convert = .cvtsd2ss_x_xm64, .from32 = .cvtsi2sd_x_rm32, .from64 = .cvtsi2sd_x_rm64, .to32 = .cvttsd2si_r32_xm64, .to64 = .cvttsd2si_r64_xm64, .into = .movq_x_rm64, .outof = .movq_rm64_x, .imm = .mov_r64_imm64, .sign = std.math.minInt(i64) },
};

fn floatDefs(comptime f: Float) []const Def {
    const n = f.name;
    const masked = struct {
        fn of(comptime name: [:0]const u8, comptime id: Id, comptime mask: i64, comptime fl: Float) Def {
            return seq(name, &.{ D, D, U }, &.{
                step(fl.imm, &.{ w(1), lit(mask) }),
                step(fl.into, &.{ w(0), r(1) }),
                step(id, &.{ rw(0, 0), r(2) }),
            }, &.{});
        }
    };
    const magnitude: i64 = if (f.sign == std.math.minInt(i64)) std.math.maxInt(i64) else f.sign - 1;
    return &.{
        single("fload_" ++ n, &.{D}, step(f.load, &.{ w(0), frame(0) }), &.{}),
        single("fstore_" ++ n, &.{U}, step(f.store, &.{ frame(0), r(0) }), &.{}),
        single("fload_idx_" ++ n, &.{ D, U }, step(f.load, &.{ w(0), frameIndexed(1, f.scale, 0) }), &.{}),
        single("fstore_idx_" ++ n, &.{ U, U }, step(f.store, &.{ frameIndexed(1, f.scale, 0), r(0) }), &.{}),
        single("mload_" ++ n, &.{ D, U }, step(f.load, &.{ w(0), base(1, 0) }), &.{}),
        single("mstore_" ++ n, &.{ U, U }, step(f.store, &.{ base(1, 0), r(0) }), &.{}),
        single("mload_idx_" ++ n, &.{ D, U, U }, step(f.load, &.{ w(0), indexed(1, 2, f.scale, 0) }), &.{}),
        single("mstore_idx_" ++ n, &.{ U, U, U }, step(f.store, &.{ indexed(1, 2, f.scale, 0), r(0) }), &.{}),
        single("mload_off_" ++ n, &.{ D, U, U }, step(f.load, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
        single("mstore_off_" ++ n, &.{ U, U, U }, step(f.store, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
        single("sqrt_" ++ n, &.{ D, U }, step(f.sqrt, &.{ w(0), r(1) }), &.{1}),
        single("ffloor_" ++ n, &.{ D, U }, step(f.round, &.{ w(0), r(1), lit(9) }), &.{1}),
        single("fceil_" ++ n, &.{ D, U }, step(f.round, &.{ w(0), r(1), lit(10) }), &.{1}),
        single("ftrunc_" ++ n, &.{ D, U }, step(f.round, &.{ w(0), r(1), lit(11) }), &.{1}),
        single("fnearest_" ++ n, &.{ D, U }, step(f.round, &.{ w(0), r(1), lit(8) }), &.{1}),
        single("fconvert_" ++ n, &.{ D, U }, step(f.convert, &.{ w(0), r(1) }), &.{1}),
        single("sitofp32_" ++ n, &.{ D, U }, step(f.from32, &.{ w(0), r(1) }), &.{}),
        single("sitofp64_" ++ n, &.{ D, U }, step(f.from64, &.{ w(0), r(1) }), &.{}),
        seq("uitofp32_" ++ n, &.{ D, D, U }, &.{ step(.mov_r32_rm32, &.{ w(1), r(2) }), step(f.from64, &.{ w(0), r(1) }) }, &.{}),
        single("fptosi32_" ++ n, &.{ D, U }, step(f.to32, &.{ w(0), r(1) }), &.{1}),
        single("fptosi64_" ++ n, &.{ D, U }, step(f.to64, &.{ w(0), r(1) }), &.{1}),
        single("bits_to_" ++ n, &.{ D, U }, step(f.into, &.{ w(0), r(1) }), &.{1}),
        single("bits_of_" ++ n, &.{ D, U }, step(f.outof, &.{ w(0), r(1) }), &.{}),
        seq("fconst_" ++ n, &.{ D, D }, &.{ step(f.imm, &.{ w(1), param(0) }), step(f.into, &.{ w(0), r(1) }) }, &.{}),
        masked.of("fneg_" ++ n, .xorps_x_xm128, f.sign, f),
        masked.of("fabs_" ++ n, .andps_x_xm128, magnitude, f),
        seq("fcmp_" ++ n ++ "_set", &.{ D, U, U }, &[_]Step{step(f.ucomi, &.{ r(1), r(2) })} ++ setBitAt(0), &.{2}),
        seq("fcmp_" ++ n ++ "_jcc", &.{ U, U }, &.{ step(f.ucomi, &.{ r(0), r(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{1}),
        seq("fcmp_" ++ n ++ "_select", &.{ D, U, U, U, U }, &.{ step(f.ucomi, &.{ r(1), r(2) }), step(.cmovcc_r64_rm64, &.{ rw(4, 0), r(3), param(0) }) }, &.{ 2, 3 }),
        seq("fcmp_" ++ n ++ "_fselect", &.{ D, U, U, U, U }, &.{
            step(f.ucomi, &.{ r(1), r(2) }),
            step(.jcc_rel8, &.{ .past, param(0) }),
            step(.movaps_x_xm128, &.{ rw(4, 0), r(3) }),
        }, &.{3}),
        seq("fcmp_" ++ n ++ "_oeq", &.{ D, D, U, U }, &.{
            step(f.ucomi, &.{ r(2), r(3) }),
            step(.setcc_rm8, &.{ w(0), cc(.e) }),
            step(.setcc_rm8, &.{ w(1), cc(.np) }),
            step(.and_r8_rm8, &.{ rw(0, 0), r(1) }),
            step(.movzx_r32_rm8, &.{ w(0), r(0) }),
        }, &.{3}),
        seq("fcmp_" ++ n ++ "_une", &.{ D, D, U, U }, &.{
            step(f.ucomi, &.{ r(2), r(3) }),
            step(.setcc_rm8, &.{ w(0), cc(.ne) }),
            step(.setcc_rm8, &.{ w(1), cc(.p) }),
            step(.or_r8_rm8, &.{ rw(0, 0), r(1) }),
            step(.movzx_r32_rm8, &.{ w(0), r(0) }),
        }, &.{3}),
    };
}

const Lanes = struct { name: []const u8, load: Id, store: Id, sqrt: Id, compare: Id, arithmetic: [4]Id };

const lanes = [_]Lanes{
    .{ .name = "f32x4", .load = .movups_x_xm128, .store = .movups_m128_x, .sqrt = .sqrtps_x_xm128, .compare = .cmpps_x_xm128_imm8, .arithmetic = .{ .addps_x_xm128, .subps_x_xm128, .mulps_x_xm128, .divps_x_xm128 } },
    .{ .name = "f64x2", .load = .movupd_x_xm128, .store = .movupd_m128_x, .sqrt = .sqrtpd_x_xm128, .compare = .cmppd_x_xm128_imm8, .arithmetic = .{ .addpd_x_xm128, .subpd_x_xm128, .mulpd_x_xm128, .divpd_x_xm128 } },
};

fn laneDefs(comptime v: Lanes) []const Def {
    const n = v.name;
    var out: []const Def = &.{
        single("fload_" ++ n, &.{D}, step(v.load, &.{ w(0), frame(0) }), &.{}),
        single("fstore_" ++ n, &.{U}, step(v.store, &.{ frame(0), r(0) }), &.{}),
        single("fload_idx_" ++ n, &.{ D, U }, step(v.load, &.{ w(0), frameIndexed(1, 0, 0) }), &.{}),
        single("fstore_idx_" ++ n, &.{ U, U }, step(v.store, &.{ frameIndexed(1, 0, 0), r(0) }), &.{}),
        single("mload_" ++ n, &.{ D, U }, step(v.load, &.{ w(0), base(1, 0) }), &.{}),
        single("mstore_" ++ n, &.{ U, U }, step(v.store, &.{ base(1, 0), r(0) }), &.{}),
        single("mload_idx_" ++ n, &.{ D, U, U }, step(v.load, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
        single("mstore_idx_" ++ n, &.{ U, U, U }, step(v.store, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
        single("sqrt_" ++ n, &.{ D, U }, step(v.sqrt, &.{ w(0), r(1) }), &.{1}),
        single("cmp_" ++ n, &.{ D, U, U }, step(v.compare, &.{ rw(1, 0), r(2), param(0) }), &.{2}),
    };
    for ([_][]const u8{ "add", "sub", "mul", "div" }, v.arithmetic) |a, id| out = out ++ &[_]Def{
        single(a ++ "_" ++ n, &.{ D, U, U }, step(id, &.{ rw(1, 0), r(2) }), &.{2}),
    };
    return out;
}

const IntLanes = struct { name: []const u8, ops: []const LaneOp, extract: Id, insert: Id, splat: []const Step, temp: bool };

const LaneOp = struct { []const u8, Id };

const int_vector_defs = [_]Def{
    single("fload_i128", &.{D}, step(.movdqu_x_xm128, &.{ w(0), frame(0) }), &.{}),
    single("fstore_i128", &.{U}, step(.movdqu_m128_x, &.{ frame(0), r(0) }), &.{}),
    single("fload_idx_i128", &.{ D, U }, step(.movdqu_x_xm128, &.{ w(0), frameIndexed(1, 0, 0) }), &.{}),
    single("fstore_idx_i128", &.{ U, U }, step(.movdqu_m128_x, &.{ frameIndexed(1, 0, 0), r(0) }), &.{}),
    single("mload_i128", &.{ D, U }, step(.movdqu_x_xm128, &.{ w(0), base(1, 0) }), &.{}),
    single("mstore_i128", &.{ U, U }, step(.movdqu_m128_x, &.{ base(1, 0), r(0) }), &.{}),
    single("mload_idx_i128", &.{ D, U, U }, step(.movdqu_x_xm128, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
    single("mstore_idx_i128", &.{ U, U, U }, step(.movdqu_m128_x, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
    single("and_i128", &.{ D, U, U }, step(.pand_x_xm128, &.{ rw(1, 0), r(2) }), &.{2}),
    single("or_i128", &.{ D, U, U }, step(.por_x_xm128, &.{ rw(1, 0), r(2) }), &.{2}),
    single("xor_i128", &.{ D, U, U }, step(.pxor_x_xm128, &.{ rw(1, 0), r(2) }), &.{2}),
    single("andn_i128", &.{ D, U, U }, step(.pandn_x_xm128, &.{ rw(1, 0), r(2) }), &.{2}),
    single("ones_i128", &.{D}, step(.pcmpeqd_x_xm128, &.{ .{ .clear = 0 }, .{ .clear = 0 } }), &.{0}),
    single("zero_i128", &.{D}, step(.pxor_x_xm128, &.{ .{ .clear = 0 }, .{ .clear = 0 } }), &.{0}),
};

const SseShift = struct {
    name: []const u8,
    mask: i64,
    shl_imm: Id,
    lshr_imm: Id,
    ashr_imm: ?Id,
    shl_reg: Id,
    lshr_reg: Id,
    ashr_reg: ?Id,
};

fn sseShiftDefs() []const Def {
    comptime {
        var out: []const Def = &.{};
        for ([_]SseShift{
            .{ .name = "i16x8", .mask = 15, .shl_imm = .psllw_x_imm8, .lshr_imm = .psrlw_x_imm8, .ashr_imm = .psraw_x_imm8, .shl_reg = .psllw_x_xm128, .lshr_reg = .psrlw_x_xm128, .ashr_reg = .psraw_x_xm128 },
            .{ .name = "i32x4", .mask = 31, .shl_imm = .pslld_x_imm8, .lshr_imm = .psrld_x_imm8, .ashr_imm = .psrad_x_imm8, .shl_reg = .pslld_x_xm128, .lshr_reg = .psrld_x_xm128, .ashr_reg = .psrad_x_xm128 },
            .{ .name = "i64x2", .mask = 63, .shl_imm = .psllq_x_imm8, .lshr_imm = .psrlq_x_imm8, .ashr_imm = null, .shl_reg = .psllq_x_xm128, .lshr_reg = .psrlq_x_xm128, .ashr_reg = null },
        }) |s| {
            const n = s.name;
            const pairs = [_]struct { []const u8, Id, Id }{
                .{ "shl", s.shl_imm, s.shl_reg },
                .{ "lshr", s.lshr_imm, s.lshr_reg },
            };
            for (pairs) |p| {
                out = out ++ &[_]Def{
                    single(p[0] ++ "_imm_" ++ n, &.{ D, U }, step(p[1], &.{ rw(1, 0), param(0) }), &.{1}),
                    seq(p[0] ++ "_splat_" ++ n, &.{ D, D, D, U, U }, &.{
                        step(.mov_r32_rm32, &.{ w(1), r(4) }),
                        step(.and_rm32_imm8, &.{ rw(1, 1), lit(s.mask) }),
                        step(.movd_x_rm32, &.{ w(2), r(1) }),
                        step(p[2], &.{ rw(3, 0), r(2) }),
                    }, &.{ 1, 2, 3, 4 }),
                    seq(p[0] ++ "_" ++ n, &.{ D, D, D, U, U }, &.{
                        step(.movd_rm32_x, &.{ w(1), r(4) }),
                        step(.and_rm32_imm8, &.{ rw(1, 1), lit(s.mask) }),
                        step(.movd_x_rm32, &.{ w(2), r(1) }),
                        step(p[2], &.{ rw(3, 0), r(2) }),
                    }, &.{ 1, 2, 3, 4 }),
                };
            }
            if (s.ashr_imm) |ai| {
                const ar = s.ashr_reg.?;
                out = out ++ &[_]Def{
                    single("ashr_imm_" ++ n, &.{ D, U }, step(ai, &.{ rw(1, 0), param(0) }), &.{1}),
                    seq("ashr_splat_" ++ n, &.{ D, D, D, U, U }, &.{
                        step(.mov_r32_rm32, &.{ w(1), r(4) }),
                        step(.and_rm32_imm8, &.{ rw(1, 1), lit(s.mask) }),
                        step(.movd_x_rm32, &.{ w(2), r(1) }),
                        step(ar, &.{ rw(3, 0), r(2) }),
                    }, &.{ 1, 2, 3, 4 }),
                    seq("ashr_" ++ n, &.{ D, D, D, U, U }, &.{
                        step(.movd_rm32_x, &.{ w(1), r(4) }),
                        step(.and_rm32_imm8, &.{ rw(1, 1), lit(s.mask) }),
                        step(.movd_x_rm32, &.{ w(2), r(1) }),
                        step(ar, &.{ rw(3, 0), r(2) }),
                    }, &.{ 1, 2, 3, 4 }),
                };
            }
        }
        return out;
    }
}

const int_lanes = [_]IntLanes{
    .{ .name = "i8x16", .ops = &([_]LaneOp{ .{ "uadd_sat", .paddusb_x_xm128 }, .{ "sadd_sat", .paddsb_x_xm128 }, .{ "usub_sat", .psubusb_x_xm128 }, .{ "ssub_sat", .psubsb_x_xm128 }, .{ "smin", .pminsb_x_xm128 }, .{ "smax", .pmaxsb_x_xm128 }, .{ "umin", .pminub_x_xm128 }, .{ "umax", .pmaxub_x_xm128 }, .{ "add", .paddb_x_xm128 }, .{ "sub", .psubb_x_xm128 }, .{ "cmpeq", .pcmpeqb_x_xm128 }, .{ "cmpgt", .pcmpgtb_x_xm128 } }), .extract = .pextrb_r32_x_imm8, .insert = .pinsrb_x_r32_imm8, .splat = &.{
        step(.movzx_r32_rm8, &.{ w(2), r(1) }),
        step(.imul_r32_rm32_imm32, &.{ w(2), r(2), lit(0x01010101) }),
        step(.movd_x_rm32, &.{ w(0), r(2) }),
        step(.pshufd_x_xm128_imm8, &.{ w(0), r(0), lit(0) }),
    }, .temp = true },
    .{ .name = "i16x8", .ops = &([_]LaneOp{ .{ "uadd_sat", .paddusw_x_xm128 }, .{ "sadd_sat", .paddsw_x_xm128 }, .{ "usub_sat", .psubusw_x_xm128 }, .{ "ssub_sat", .psubsw_x_xm128 }, .{ "smin", .pminsw_x_xm128 }, .{ "smax", .pmaxsw_x_xm128 }, .{ "umin", .pminuw_x_xm128 }, .{ "umax", .pmaxuw_x_xm128 }, .{ "add", .paddw_x_xm128 }, .{ "sub", .psubw_x_xm128 }, .{ "mul", .pmullw_x_xm128 }, .{ "cmpeq", .pcmpeqw_x_xm128 }, .{ "cmpgt", .pcmpgtw_x_xm128 } }), .extract = .pextrw_r32_x_imm8, .insert = .pinsrw_x_r32_imm8, .splat = &.{
        step(.movd_x_rm32, &.{ w(0), r(1) }),
        step(.pshuflw_x_xm128_imm8, &.{ w(0), r(0), lit(0) }),
        step(.pshufd_x_xm128_imm8, &.{ w(0), r(0), lit(0) }),
    }, .temp = false },
    .{ .name = "i32x4", .ops = &([_]LaneOp{ .{ "smin", .pminsd_x_xm128 }, .{ "smax", .pmaxsd_x_xm128 }, .{ "umin", .pminud_x_xm128 }, .{ "umax", .pmaxud_x_xm128 }, .{ "add", .paddd_x_xm128 }, .{ "sub", .psubd_x_xm128 }, .{ "mul", .pmulld_x_xm128 }, .{ "cmpeq", .pcmpeqd_x_xm128 }, .{ "cmpgt", .pcmpgtd_x_xm128 } }), .extract = .pextrd_rm32_x_imm8, .insert = .pinsrd_x_rm32_imm8, .splat = &.{
        step(.movd_x_rm32, &.{ w(0), r(1) }),
        step(.pshufd_x_xm128_imm8, &.{ w(0), r(0), lit(0) }),
    }, .temp = false },
    .{ .name = "i64x2", .ops = &([_]LaneOp{ .{ "add", .paddq_x_xm128 }, .{ "sub", .psubq_x_xm128 }, .{ "cmpeq", .pcmpeqq_x_xm128 }, .{ "cmpgt", .pcmpgtq_x_xm128 } }), .extract = .pextrq_rm64_x_imm8, .insert = .pinsrq_x_rm64_imm8, .splat = &.{
        step(.movq_x_rm64, &.{ w(0), r(1) }),
        step(.pshufd_x_xm128_imm8, &.{ w(0), r(0), lit(0x44) }),
    }, .temp = false },
};

fn intLaneDefs(comptime v: IntLanes) []const Def {
    const n = v.name;
    var out: []const Def = &.{
        seq("splat_" ++ n, if (v.temp) &.{ D, U, D } else &.{ D, U }, v.splat, &.{1}),
        single("extract_" ++ n, &.{ D, U }, step(v.extract, &.{ w(0), r(1), param(0) }), &.{1}),
        seq("insert_" ++ n, &.{ D, U, U }, &.{
            step(.movaps_x_xm128, &.{ w(0), r(1) }),
            step(v.insert, &.{ rw(0, 0), r(2), param(0) }),
        }, &.{2}),
    };
    for (v.ops) |o| out = out ++ &[_]Def{
        single(o[0] ++ "_" ++ n, &.{ D, U, U }, step(o[1], &.{ rw(1, 0), r(2) }), &.{2}),
    };
    return out;
}

fn writeShuffle(imm: i64, bytes: []u8) void {
    const indices: u64 = @bitCast(imm);
    for (bytes, 0..) |*b, k| b.* = @as(u4, @truncate(indices >> @intCast(4 * (k % 16))));
}

fn shuffle(comptime name: [:0]const u8, comptime id: Id, comptime bytes: u8) Def {
    const mask = pc(false);
    const args: []const Arg = if (id == .pshufb_x_xm128) &.{ rw(1, 0), mask } else &.{ w(0), r(1), mask };
    var d = single(name, &.{ D, U }, step(id, args), &.{1});
    d.literal = .{ .bytes = bytes, .alignment = .@"16", .write = writeShuffle };
    return d;
}

const lane_defs = [_]Def{
    single("lanes", &.{ D, U }, step(.pshufd_x_xm128_imm8, &.{ w(0), r(1), param(0) }), &.{1}),
    shuffle("shuffle_i128", .pshufb_x_xm128, 16),
    seq("insert_f32x4", &.{ D, U, U }, &.{
        step(.movaps_x_xm128, &.{ w(0), r(1) }),
        step(.insertps_x_x_imm8, &.{ rw(0, 0), r(2), param(0) }),
    }, &.{}),
    seq("blend_f64x2", &.{ D, U, U }, &.{
        step(.movaps_x_xm128, &.{ w(0), r(1) }),
        step(.shufpd_x_xm128_imm8, &.{ rw(0, 0), r(2), param(0) }),
    }, &.{2}),
};

const sizes = [_]struct { name: []const u8, load: Id, store: Id, scale: u2 }{
    .{ .name = "1", .load = .movzx_r64_rm8, .store = .mov_rm8_r8, .scale = 0 },
    .{ .name = "2", .load = .movzx_r64_rm16, .store = .mov_rm16_r16, .scale = 1 },
    .{ .name = "4", .load = .mov_r32_rm32, .store = .mov_rm32_r32, .scale = 2 },
    .{ .name = "8", .load = .mov_r64_rm64, .store = .mov_rm64_r64, .scale = 3 },
};

pub const Widening = struct { dst_bits: u8, src_bits: u8, lanes: u8, bytes: u8, sign: bool, name: []const u8, stem: []const u8 };

pub fn widenings(comptime bits: u16) []const Widening {
    comptime {
        const letters = [_]struct { u16, []const u8 }{ .{ 8, "b" }, .{ 16, "w" }, .{ 32, "d" }, .{ 64, "q" } };
        var out: []const Widening = &.{};
        for (letters[1..]) |d| for (letters) |s| {
            if (s[0] >= d[0]) continue;
            const count = bits / d[0];
            for ([_]bool{ true, false }) |sign| out = out ++ &[_]Widening{.{
                .dst_bits = d[0],
                .src_bits = s[0],
                .lanes = count,
                .bytes = count * s[0] / 8,
                .sign = sign,
                .name = std.fmt.comptimePrint("i{d}x{d}_{s}_i{d}x{d}", .{ d[0], count, if (sign) "sext" else "zext", s[0], count }),
                .stem = (if (sign) "pmovsx" else "pmovzx") ++ s[1] ++ d[1],
            }};
        };
        return out;
    }
}

pub const Encoding = enum { sse, vex, evex };

fn widenDefs(comptime prefix: []const u8, comptime bits: u16, comptime enc: Encoding) []const Def {
    comptime {
        var out: []const Def = &.{};
        for (widenings(bits)) |wl| {
            const reg = switch (bits) {
                128 => "_x",
                256 => "_y",
                else => "_z",
            };
            const id = @field(Id, (if (enc == .sse) "" else "v") ++ wl.stem ++ reg ++ std.fmt.comptimePrint("_{s}m{d}", .{ if (wl.bytes == 32) "y" else "x", @as(u16, wl.bytes) * 8 }) ++ (if (enc == .evex) "_evex" else ""));
            const n = wl.name;
            out = out ++ &[_]Def{
                single(prefix ++ "fload_" ++ n, &.{D}, step(id, &.{ w(0), frame(0) }), &.{}),
                single(prefix ++ "fload_idx_" ++ n, &.{ D, U }, step(id, &.{ w(0), frameIndexed(1, 0, 0) }), &.{}),
                single(prefix ++ "mload_" ++ n, &.{ D, U }, step(id, &.{ w(0), base(1, 0) }), &.{}),
                single(prefix ++ "mload_idx_" ++ n, &.{ D, U, U }, step(id, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
            };
            if (wl.bytes >= 16) out = out ++ &[_]Def{single(prefix ++ "ext_" ++ n, &.{ D, U }, step(id, &.{ w(0), r(1) }), &.{1})};
        }
        return out;
    }
}

pub const Narrowing = struct { src_bits: u8, dst_bits: u8, lanes: u8, bytes: u8, name: []const u8, stem: []const u8, mask: i64, half: u8 };

pub fn narrowings(comptime bits: u16) []const Narrowing {
    comptime {
        const letters = [_]struct { u16, []const u8 }{ .{ 8, "b" }, .{ 16, "w" }, .{ 32, "d" }, .{ 64, "q" } };
        var out: []const Narrowing = &.{};
        for (letters[1..]) |s| for (letters) |d| {
            if (d[0] >= s[0]) continue;
            const count = bits / s[0];
            const half = 128 / s[0] * d[0] / 8;
            var mask: u64 = 0;
            for (0..8) |j| {
                const byte: u64 = if (j < half) j / (d[0] / 8) * (s[0] / 8) + j % (d[0] / 8) else 0x80;
                mask |= byte << @intCast(8 * j);
            }
            out = out ++ &[_]Narrowing{.{
                .src_bits = s[0],
                .dst_bits = d[0],
                .lanes = count,
                .bytes = count * d[0] / 8,
                .name = std.fmt.comptimePrint("i{d}x{d}_to_i{d}", .{ s[0], count, d[0] }),
                .stem = "vpmov" ++ s[1] ++ d[1],
                .mask = @bitCast(mask),
                .half = half,
            }};
        };
        return out;
    }
}

const store_places = [_]struct { []const u8, u8 }{ .{ "fstore_", 0 }, .{ "fstore_idx_", 1 }, .{ "mstore_", 1 }, .{ "mstore_idx_", 2 } };

fn scaledLanes(comptime given: []const Def) []const Def {
    comptime {
        @setEvalBranchQuota(given.len * 400);
        var out: []const Def = &.{};
        for (given) |d| {
            const at_ = std.mem.indexOf(u8, d.name, "_idx_") orelse continue;
            if (!indexedLanes(d)) continue;
            for ([_][]const u8{ "2", "4", "8" }, 1..) |factor, s| {
                var forms: []const op_table.Form(Template) = &.{};
                for (d.forms) |form| {
                    var steps: []const Step = &.{};
                    for (form.template.steps) |st| {
                        var args: []const Arg = &.{};
                        for (st.args) |a| args = args ++ &[_]Arg{switch (a) {
                            .address => |m| if (m.index != null) .{ .address = .{ .segment = m.segment, .base = m.base, .index = m.index, .scale = s, .disp = m.disp } } else a,
                            else => a,
                        }};
                        steps = steps ++ &[_]Step{.{ .id = st.id, .args = args, .implicit = st.implicit }};
                    }
                    var t = form.template;
                    t.steps = steps;
                    forms = forms ++ &[_]op_table.Form(Template){.{ .when = form.when, .template = t }};
                }
                out = out ++ &[_]Def{.{ .name = std.fmt.comptimePrint("{s}_idx_s{s}{s}", .{ d.name[0..at_], factor, d.name[at_ + 4 ..] }), .forms = forms }};
            }
        }
        return out;
    }
}

fn indexedLanes(comptime d: Def) bool {
    var indexed_at_one = false;
    for (d.forms) |form| for (form.template.steps) |st| {
        const id = @tagName(st.id);
        const vector = std.mem.indexOf(u8, id, "_x") != null or std.mem.indexOf(u8, id, "_y") != null or std.mem.indexOf(u8, id, "_z") != null;
        for (st.args) |a| switch (a) {
            .address => |m| if (m.index != null) {
                if (m.scale != 0 or !vector) return false;
                indexed_at_one = true;
            },
            else => {},
        };
    };
    return indexed_at_one;
}

fn storePlace(comptime k: usize) Arg {
    return switch (k) {
        0 => frame(0),
        1 => frameIndexed(1, 0, 0),
        2 => base(1, 0),
        else => indexed(1, 2, 0, 0),
    };
}

fn narrowDefs(comptime prefix: []const u8, comptime bits: u16, comptime enc: Encoding) []const Def {
    comptime {
        var out: []const Def = &.{};
        for (narrowings(bits)) |nl| for (store_places, 0..) |place, k| {
            const name = std.fmt.comptimePrint("{s}{s}{s}", .{ prefix, place[0], nl.name });
            const at_ = storePlace(k);
            const t = 1 + place[1];
            const uses: [1 + place[1]]spec.Role = @splat(U);
            if (enc == .evex) {
                const reg = switch (bits) {
                    128 => "_x",
                    256 => "_y",
                    else => "_z",
                };
                const id = @field(Id, nl.stem ++ std.fmt.comptimePrint("_m{d}", .{@as(u16, nl.bytes) * 8}) ++ reg ++ "_evex");
                out = out ++ &[_]Def{single(name, &uses, step(id, &.{ at_, r(0) }), &.{})};
                continue;
            }
            const v = if (enc == .vex) "v" else "";
            const put = switch (nl.bytes) {
                2 => step(@field(Id, v ++ "pextrw_m16_x_imm8"), &.{ at_, r(t + 2), lit(0) }),
                4 => step(@field(Id, v ++ "movd_rm32_x"), &.{ at_, r(t + 2) }),
                8 => step(@field(Id, v ++ "movq_rm64_x"), &.{ at_, r(t + 2) }),
                else => step(.vmovdqu_m128_x, &.{ at_, r(t + 2) }),
            };
            const mask = [_]Step{
                step(.mov_r64_imm64, &.{ w(t), lit(nl.mask) }),
                step(@field(Id, v ++ "movq_x_rm64"), &.{ w(t + 1), r(t) }),
            };
            if (bits == 128) {
                const pick: []const Step = if (enc == .vex) &.{step(.vpshufb_x_x_xm128, &.{ w(t + 2), r(0), r(t + 1) })} else &.{
                    step(.movdqa_x_xm128, &.{ w(t + 2), r(0) }),
                    step(.pshufb_x_xm128, &.{ rw(t + 2, t + 2), r(t + 1) }),
                };
                out = out ++ &[_]Def{seq(name, &(uses ++ [_]spec.Role{ D, D, D }), mask ++ pick ++ &[_]Step{put}, &.{})};
            } else {
                const join: Id = switch (nl.half) {
                    2 => .vpunpcklwd_x_x_xm128,
                    4 => .vpunpckldq_x_x_xm128,
                    else => .vpunpcklqdq_x_x_xm128,
                };
                out = out ++ &[_]Def{seq(name, &(uses ++ [_]spec.Role{ D, D, D, D }), &(mask ++ [_]Step{
                    step(.vextracti128_xm128_y_imm8, &.{ w(t + 3), r(0), lit(1) }),
                    step(.vpshufb_x_x_xm128, &.{ w(t + 2), r(0), r(t + 1) }),
                    step(.vpshufb_x_x_xm128, &.{ w(t + 3), r(t + 3), r(t + 1) }),
                    step(join, &.{ w(t + 2), r(t + 2), r(t + 3) }),
                    put,
                }), &.{})};
            }
        };
        return out;
    }
}

pub const Blend = struct { name: []const u8, bits: u16, sse: []const u8, vex: []const u8, evex: []const u8 };

pub const blends = [_]Blend{
    .{ .name = "f32x4", .bits = 128, .sse = "blendps", .vex = "vblendps", .evex = "vblendmps" },
    .{ .name = "i32x4", .bits = 128, .sse = "blendps", .vex = "vpblendd", .evex = "vpblendmd" },
    .{ .name = "f64x2", .bits = 128, .sse = "blendpd", .vex = "vblendpd", .evex = "vblendmpd" },
    .{ .name = "i64x2", .bits = 128, .sse = "blendpd", .vex = "vblendpd", .evex = "vpblendmq" },
    .{ .name = "i16x8", .bits = 128, .sse = "pblendw", .vex = "vpblendw", .evex = "vpblendmw" },
    .{ .name = "i8x16", .bits = 128, .sse = "", .vex = "", .evex = "vpblendmb" },
    .{ .name = "f32x8", .bits = 256, .sse = "", .vex = "vblendps", .evex = "vblendmps" },
    .{ .name = "i32x8", .bits = 256, .sse = "", .vex = "vpblendd", .evex = "vpblendmd" },
    .{ .name = "f64x4", .bits = 256, .sse = "", .vex = "vblendpd", .evex = "vblendmpd" },
    .{ .name = "i64x4", .bits = 256, .sse = "", .vex = "vblendpd", .evex = "vpblendmq" },
    .{ .name = "f64x8", .bits = 512, .sse = "", .vex = "", .evex = "vblendmpd" },
    .{ .name = "i64x8", .bits = 512, .sse = "", .vex = "", .evex = "vpblendmq" },
};

fn blendDefs(comptime prefix: []const u8, comptime enc: Encoding) []const Def {
    comptime {
        var out: []const Def = &.{};
        for (blends) |bl| {
            const name = std.fmt.comptimePrint("{s}mix_{s}", .{ prefix, bl.name });
            const reg = switch (bl.bits) {
                128 => "_x",
                256 => "_y",
                else => "_z",
            };
            const rm = switch (bl.bits) {
                128 => "_xm128",
                256 => "_ym256",
                else => "_zm512",
            };
            switch (enc) {
                .sse => if (bl.sse.len != 0) {
                    out = out ++ &[_]Def{single(name, &.{ D, U, U }, step(@field(Id, bl.sse ++ "_x_xm128_imm8"), &.{ rw(1, 0), r(2), param(0) }), &.{2})};
                },
                .vex => if (bl.vex.len != 0 and (bl.bits == 256) == (prefix.len == 0)) {
                    out = out ++ &[_]Def{single(name, &.{ D, U, U }, step(@field(Id, bl.vex ++ reg ++ reg ++ rm ++ "_imm8"), &.{ w(0), r(1), r(2), param(0) }), &.{2})};
                },
                .evex => {
                    out = out ++ &[_]Def{seq(name, &.{ D, U, U, D, D }, &.{
                        step(.mov_r64_imm64, &.{ w(3), param(0) }),
                        step(.kmovq_k_r64, &.{ w(4), r(3) }),
                        step(@field(Id, bl.evex ++ reg ++ "_k" ++ reg ++ rm ++ "_evex"), &.{ w(0), r(4), r(1), r(2) }),
                    }, &.{})};
                },
            }
        }
        return out;
    }
}

pub const Permute = struct { name: []const u8, lanes: u8, bits: u16, perm: []const u8, extend: []const u8 };

pub const permutes = [_]Permute{
    .{ .name = "i32x8", .lanes = 8, .bits = 256, .perm = "vpermd", .extend = "vpmovzxbd" },
    .{ .name = "f32x8", .lanes = 8, .bits = 256, .perm = "vpermps", .extend = "vpmovzxbd" },
    .{ .name = "i64x4", .lanes = 4, .bits = 256, .perm = "vpermq", .extend = "vpmovzxbq" },
    .{ .name = "f64x4", .lanes = 4, .bits = 256, .perm = "vpermpd", .extend = "vpmovzxbq" },
    .{ .name = "i64x8", .lanes = 8, .bits = 512, .perm = "vpermq", .extend = "vpmovzxbq" },
    .{ .name = "f64x8", .lanes = 8, .bits = 512, .perm = "vpermpd", .extend = "vpmovzxbq" },
};

fn permuteDefs(comptime prefix: []const u8, comptime enc: Encoding) []const Def {
    comptime {
        var out: []const Def = &.{};
        for (permutes) |p| {
            if (enc == .vex and p.bits != 256) continue;
            const name = std.fmt.comptimePrint("{s}perm_{s}", .{ prefix, p.name });
            if (enc == .vex and p.lanes == 4) {
                out = out ++ &[_]Def{single(name, &.{ D, U }, step(@field(Id, p.perm ++ "_y_ym256_imm8"), &.{ w(0), r(1), param(0) }), &.{1})};
                continue;
            }
            const sfx = if (enc == .evex) "_evex" else "";
            const reg = if (p.bits == 256) "_y" else "_z";
            const perm = @field(Id, p.perm ++ reg ++ reg ++ (if (p.bits == 256) "_ym256" else "_zm512") ++ sfx);
            const extend = @field(Id, p.extend ++ reg ++ std.fmt.comptimePrint("_xm{d}", .{@as(u16, p.lanes) * 8}) ++ sfx);
            const movq = @field(Id, "vmovq_x_rm64" ++ sfx);
            out = out ++ &[_]Def{seq(name, &.{ D, U, D, D, D }, &.{
                step(.mov_r64_imm64, &.{ w(2), param(0) }),
                step(movq, &.{ w(3), r(2) }),
                step(extend, &.{ w(4), r(3) }),
                step(perm, &.{ w(0), r(4), r(1) }),
            }, &.{})};
        }
        return out;
    }
}

fn setBitAt(cond: u8) []const Step {
    return &.{
        step(.setcc_rm8, &.{ w(0), param(cond) }),
        step(.movzx_r32_rm8, &.{ w(0), r(0) }),
    };
}

const Bits = struct {
    infix: []const u8,
    bits: i64,
    bsr: Id,
    bsf: Id,
    popcnt: Id,
    bswap: Id,
    rotates: [2]Shift,
    cmov: Id,
    xor8: Id,
    add: Id,
    sub: Id,
    mul: Id,
};

const bitFamilies = [_]Bits{
    .{
        .infix = "",
        .bits = 64,
        .bsr = .bsr_r64_rm64,
        .bsf = .bsf_r64_rm64,
        .popcnt = .popcnt_r64_rm64,
        .bswap = .bswap_r64,
        .rotates = .{ .{ .name = "rol", .imm = .rol_rm64_imm8, .cl = .rol_rm64 }, .{ .name = "ror", .imm = .ror_rm64_imm8, .cl = .ror_rm64 } },
        .cmov = .cmovcc_r64_rm64,
        .xor8 = .xor_rm64_imm8,
        .add = .add_r64_rm64,
        .sub = .sub_r64_rm64,
        .mul = .mul_rm64,
    },
    .{
        .infix = "32",
        .bits = 32,
        .bsr = .bsr_r32_rm32,
        .bsf = .bsf_r32_rm32,
        .popcnt = .popcnt_r32_rm32,
        .bswap = .bswap_r32,
        .rotates = .{ .{ .name = "rol", .imm = .rol_rm32_imm8, .cl = .rol_rm32 }, .{ .name = "ror", .imm = .ror_rm32_imm8, .cl = .ror_rm32 } },
        .cmov = .cmovcc_r32_rm32,
        .xor8 = .xor_rm32_imm8,
        .add = .add_r32_rm32,
        .sub = .sub_r32_rm32,
        .mul = .mul_rm32,
    },
};

fn carried(name: [:0]const u8, id: Id) Def {
    return seq(name, &.{ D, D, U, U }, &.{
        step(id, &.{ rw(2, 0), r(3) }),
        step(.setcc_rm8, &.{ w(1), cc(.b) }),
        step(.movzx_r32_rm8, &.{ w(1), r(1) }),
    }, &.{});
}

fn bitDefs(comptime b: Bits) []const Def {
    const x = b.infix;
    var out: []const Def = &.{
        seq("clz" ++ x, &.{ D, D, U }, &.{
            step(b.bsr, &.{ w(0), r(2) }),
            step(.mov_r32_imm32, &.{ w(1), lit(2 * b.bits - 1) }),
            step(b.cmov, &.{ rw(0, 0), r(1), cc(.e) }),
            step(b.xor8, &.{ rw(0, 0), lit(b.bits - 1) }),
        }, &.{}),
        seq("ctz" ++ x, &.{ D, D, U }, &.{
            step(b.bsf, &.{ w(0), r(2) }),
            step(.mov_r32_imm32, &.{ w(1), lit(b.bits) }),
            step(b.cmov, &.{ rw(0, 0), r(1), cc(.e) }),
        }, &.{}),
        single("popcnt" ++ x, &.{ D, U }, step(b.popcnt, &.{ w(0), r(1) }), &.{}),
        single("bswap" ++ x, &.{ D, U }, step(b.bswap, &.{rw(1, 0)}), &.{}),
        carried("flagged_uadd" ++ x, b.add),
        carried("flagged_usub" ++ x, b.sub),
        seq("mul_ovf" ++ x, &.{ D, D, U, U }, &.{
            .{ .id = b.mul, .args = &.{r(3)}, .implicit = &.{ rw(2, 0), w(1) } },
        }, &.{}),
        seq("flagged_mul" ++ x, &.{ D, D, D, U, U }, &.{
            .{ .id = b.mul, .args = &.{r(4)}, .implicit = &.{ rw(3, 0), w(2) } },
            step(.setcc_rm8, &.{ w(1), cc(.o) }),
            step(.movzx_r32_rm8, &.{ w(1), r(1) }),
        }, &.{}),
    };
    for (b.rotates) |t| out = out ++ &[_]Def{
        single(t.name ++ x ++ "_imm", &.{ D, U }, step(t.imm, &.{ rw(1, 0), param(0) }), &.{}),
        seq(t.name ++ x ++ "_cl", &.{ D, U, U }, &.{.{ .id = t.cl, .args = &.{rw(1, 0)}, .implicit = &.{r(2)} }}, &.{}),
    };
    return out;
}

const extended = [_]struct { name: []const u8, load: Id, scale: u2 }{
    .{ .name = "1", .load = .movsx_r64_rm8, .scale = 0 },
    .{ .name = "2", .load = .movsx_r64_rm16, .scale = 1 },
    .{ .name = "4", .load = .movsxd_r64_rm32, .scale = 2 },
};

const AtomicWidth = struct { infix: []const u8, xchg: Id, xadd: Id, cmpxchg: Id, neg: Id };

const atomic_widths = [_]AtomicWidth{
    .{ .infix = "8", .xchg = .xchg_rm8_r8, .xadd = .lock_xadd_m8_r8, .cmpxchg = .lock_cmpxchg_m8_r8, .neg = .neg_rm32 },
    .{ .infix = "16", .xchg = .xchg_rm16_r16, .xadd = .lock_xadd_m16_r16, .cmpxchg = .lock_cmpxchg_m16_r16, .neg = .neg_rm32 },
    .{ .infix = "32", .xchg = .xchg_rm32_r32, .xadd = .lock_xadd_m32_r32, .cmpxchg = .lock_cmpxchg_m32_r32, .neg = .neg_rm32 },
    .{ .infix = "", .xchg = .xchg_rm64_r64, .xadd = .lock_xadd_m64_r64, .cmpxchg = .lock_cmpxchg_m64_r64, .neg = .neg_rm64 },
};

fn atomics(comptime a: AtomicWidth) []const Def {
    return &.{
        single("atomic" ++ a.infix ++ "_xchg", &.{ D, U, U }, step(a.xchg, &.{ at(1), rw(2, 0) }), &.{}),
        single("atomic" ++ a.infix ++ "_add", &.{ D, U, U }, step(a.xadd, &.{ at(1), rw(2, 0) }), &.{}),
        seq("atomic" ++ a.infix ++ "_sub", &.{ D, U, U }, &.{
            step(.mov_r64_rm64, &.{ w(0), r(2) }),
            step(a.neg, &.{rw(0, 0)}),
            step(a.xadd, &.{ at(1), rw(0, 0) }),
        }, &.{}),
        seq("store_sc" ++ a.infix, &.{ D, U, U }, &.{
            step(.mov_r64_rm64, &.{ w(0), r(2) }),
            step(a.xchg, &.{ at(1), rw(0, 0) }),
        }, &.{}),
        seq("cas" ++ a.infix, &.{ D, U, U, U }, &.{
            .{ .id = a.cmpxchg, .args = &.{ at(1), r(3) }, .implicit = &.{rw(2, 0)} },
        }, &.{}),
    };
}

pub const defs: []const Def = blk: {
    @setEvalBranchQuota(200_000);
    var out: []const Def = comparedSelects("", cmp64.r_rm, .cmp_rm64_imm8, .cmp_rm64_imm32) ++ &[_]Def{
        single("mov_imm32", &.{D}, step(.mov_r32_imm32, &.{ w(0), param(0) }), &.{}),
        single("mov_simm32", &.{D}, step(.mov_rm64_imm32, &.{ w(0), param(0) }), &.{}),
        single("mov_imm64", &.{D}, step(.mov_r64_imm64, &.{ w(0), param(0) }), &.{}),
        single("fzero_xmm", &.{D}, step(.xorps_x_xm128, &.{ .{ .clear = 0 }, .{ .clear = 0 } }), &.{0}),
        single("vex_fzero_xmm", &.{D}, step(.vpxor_x_x_xm128, &.{ .{ .clear = 0 }, .{ .clear = 0 }, .{ .clear = 0 } }), &.{0}),
        single("evex_fzero_xmm", &.{D}, step(.vpxord_x_x_xm128_evex, &.{ .{ .clear = 0 }, .{ .clear = 0 }, .{ .clear = 0 } }), &.{0}),
        immediateMultiply("imul_imm8", .imul_r64_rm64_imm8, .mov_r64_rm64),
        immediateMultiply("imul_imm32", .imul_r64_rm64_imm32, .mov_r64_rm64),
        single("lea_add", &.{ D, U, U }, step(.lea_r64_m, &.{ w(0), .{ .address = .{ .base = .{ .operand = 1 }, .index = 2 } } }), &.{}),
        single("lea_add_disp", &.{ D, U, U }, step(.lea_r64_m, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
        single("lea_scale2", &.{ D, U, U }, step(.lea_r64_m, &.{ w(0), indexed(1, 2, 1, 0) }), &.{}),
        single("lea_scale4", &.{ D, U, U }, step(.lea_r64_m, &.{ w(0), indexed(1, 2, 2, 0) }), &.{}),
        single("lea_scale8", &.{ D, U, U }, step(.lea_r64_m, &.{ w(0), indexed(1, 2, 3, 0) }), &.{}),
        single("lea_mul3", &.{ D, U }, step(.lea_r64_m, &.{ w(0), .{ .address = .{ .base = .{ .operand = 1 }, .index = 1, .scale = 1 } } }), &.{}),
        single("lea_mul5", &.{ D, U }, step(.lea_r64_m, &.{ w(0), .{ .address = .{ .base = .{ .operand = 1 }, .index = 1, .scale = 2 } } }), &.{}),
        single("lea_mul9", &.{ D, U }, step(.lea_r64_m, &.{ w(0), .{ .address = .{ .base = .{ .operand = 1 }, .index = 1, .scale = 3 } } }), &.{}),
        single("lea32_disp", &.{ D, U }, step(.lea_r32_m, &.{ w(0), base(1, 0) }), &.{}),
        single("lea32_add", &.{ D, U, U }, step(.lea_r32_m, &.{ w(0), .{ .address = .{ .base = .{ .operand = 1 }, .index = 2 } } }), &.{}),
        single("lea32_add_disp", &.{ D, U, U }, step(.lea_r32_m, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
        single("lea32_scale2", &.{ D, U, U }, step(.lea_r32_m, &.{ w(0), indexed(1, 2, 1, 0) }), &.{}),
        single("lea32_scale4", &.{ D, U, U }, step(.lea_r32_m, &.{ w(0), indexed(1, 2, 2, 0) }), &.{}),
        single("lea32_scale8", &.{ D, U, U }, step(.lea_r32_m, &.{ w(0), indexed(1, 2, 3, 0) }), &.{}),
        single("lea32_mul3", &.{ D, U }, step(.lea_r32_m, &.{ w(0), .{ .address = .{ .base = .{ .operand = 1 }, .index = 1, .scale = 1 } } }), &.{}),
        single("lea32_mul5", &.{ D, U }, step(.lea_r32_m, &.{ w(0), .{ .address = .{ .base = .{ .operand = 1 }, .index = 1, .scale = 2 } } }), &.{}),
        single("lea32_mul9", &.{ D, U }, step(.lea_r32_m, &.{ w(0), .{ .address = .{ .base = .{ .operand = 1 }, .index = 1, .scale = 3 } } }), &.{}),
        single("neg", &.{ D, U }, step(.neg_rm64, &.{rw(1, 0)}), &.{}),
        single("alu_imul", &.{ D, U, U }, step(.imul_r64_rm64, &.{ rw(1, 0), r(2) }), &.{}),
        single("alu_m_imul", &.{ D, U, U }, step(.imul_r64_rm64, &.{ rw(1, 0), base(2, 0) }), &.{}),
        single("alu_f_imul", &.{ D, U }, step(.imul_r64_rm64, &.{ rw(1, 0), frame(0) }), &.{}),
        single("alu_mi_imul", &.{ D, U, U, U }, step(.imul_r64_rm64, &.{ rw(1, 0), indexed(2, 3, 3, 0) }), &.{}),
        single("alu_mo_imul", &.{ D, U, U, U }, step(.imul_r64_rm64, &.{ rw(1, 0), indexed(2, 3, 0, 0) }), &.{}),
        compared("cmp", cmp64, &.{ U, U }, 0, 1, &.{}),
        seq("cmp_imm8", &.{U}, &.{step(.cmp_rm64_imm8, &.{ r(0), param(0) })}, &.{0}),
        seq("cmp_imm32", &.{U}, &.{step(.cmp_rm64_imm32, &.{ r(0), param(0) })}, &.{0}),
        compared("cmp_set", cmp64, &.{ D, U, U }, 1, 2, setBitAt(0)),
        seq("cmp_imm8_set", &.{ D, U }, &[_]Step{step(.cmp_rm64_imm8, &.{ r(1), param(1) })} ++ setBitAt(0), &.{1}),
        seq("cmp_imm32_set", &.{ D, U }, &[_]Step{step(.cmp_rm64_imm32, &.{ r(1), param(1) })} ++ setBitAt(0), &.{1}),
        seq("setcc_r", &.{D}, setBitAt(0), &.{}),
        single("jcc", &.{}, step(.jcc_rel32, &.{ target, param(0) }), &.{}),
        compared("cmp_jcc", cmp64, &.{ U, U }, 0, 1, &.{step(.jcc_rel32, &.{ target, param(0) })}),
        seq("cmp_imm8_jcc", &.{U}, &.{ step(.cmp_rm64_imm8, &.{ r(0), param(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{0}),
        seq("cmp_imm32_jcc", &.{U}, &.{ step(.cmp_rm64_imm32, &.{ r(0), param(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{0}),
        seq("test_jnz", &.{U}, &.{ step(.cmp_rm64_imm8, &.{ r(0), lit(0) }), step(.jcc_rel32, &.{ target, cc(.ne) }) }, &.{0}),
        seq("test_jz", &.{U}, &.{ step(.test_rm64_r64, &.{ r(0), r(0) }), step(.jcc_rel32, &.{ target, cc(.e) }) }, &.{0}),
        single("cmovcc_select", &.{ D, U, U }, step(.cmovcc_r64_rm64, &.{ rw(2, 0), r(1), param(0) }), &.{1}),
        seq("select", &.{ D, U, U, U }, &.{ step(.cmp_rm64_imm8, &.{ r(1), lit(0) }), step(.cmovcc_r64_rm64, &.{ rw(3, 0), r(2), cc(.ne) }) }, &.{ 1, 2 }),
        seq("fselect", &.{ D, U, U, U }, &.{
            step(.movaps_x_xm128, &.{ w(0), r(3) }),
            step(.cmp_rm64_imm8, &.{ r(1), lit(0) }),
            step(.jcc_rel8, &.{ .past, cc(.e) }),
            step(.movaps_x_xm128, &.{ w(0), r(2) }),
        }, &.{ 2, 3 }),
        seq("idiv", &.{ D, D, U, U }, &.{
            .{ .id = .cqo, .implicit = &.{ r(2), w(1) } },
            .{ .id = .idiv_rm64, .args = &.{r(3)}, .implicit = &.{ rw(2, 0), rw(1, 1) } },
        }, &.{3}),
        seq("udiv", &.{ D, D, U, U }, &.{
            step(.xor_rm32_r32, &.{ .{ .clear = 1 }, .{ .clear = 1 } }),
            .{ .id = .div_rm64, .args = &.{r(3)}, .implicit = &.{ rw(2, 0), rw(1, 1) } },
        }, &.{3}),
        single("load", &.{ D, U }, step(.mov_r64_rm64, &.{ w(0), base(1, 0) }), &.{}),
        single("store", &.{ U, U }, step(.mov_rm64_r64, &.{ base(1, 0), r(0) }), &.{}),
        single("load_idx", &.{ D, U, U }, step(.mov_r64_rm64, &.{ w(0), indexed(1, 2, 3, 0) }), &.{}),
        single("store_idx", &.{ U, U, U }, step(.mov_rm64_r64, &.{ indexed(1, 2, 3, 0), r(0) }), &.{}),
        single("load_x", &.{ D, U }, step(.movq_x_rm64, &.{ w(0), base(1, 0) }), &.{}),
        single("store_x", &.{ U, U }, step(.movq_rm64_x, &.{ base(1, 0), r(0) }), &.{}),
        single("movq_xr", &.{ D, U }, step(.movq_x_rm64, &.{ w(0), r(1) }), &.{1}),
        single("movq_rx", &.{ D, U }, step(.movq_rm64_x, &.{ w(0), r(1) }), &.{}),
        .{ .name = "ucomi", .forms = &.{.{ .template = .{ .operands = &.{ U, U }, .steps = &.{step(.ucomisd_x_xm64, &.{ r(0), r(1) })}, .in_register = &.{1} } }} },
        single("cvtsi2sd", &.{ D, U }, step(.cvtsi2sd_x_rm64, &.{ w(0), r(1) }), &.{1}),
        single("cvttsd2si", &.{ D, U }, step(.cvttsd2si_r64_xm64, &.{ w(0), r(1) }), &.{1}),
        single("faddr", &.{D}, step(.lea_r64_m, &.{ w(0), frame(0) }), &.{}),
        single("incoming_addr", &.{D}, step(.lea_r64_m, &.{ w(0), stack(5, 0) }), &.{}),
        single("outgoing_addr", &.{D}, step(.lea_r64_m, &.{ w(0), stack(4, 0) }), &.{}),
        single("global_addr", &.{D}, step(.lea_r64_m, &.{ w(0), pc(false) }), &.{}),
        single("got_addr", &.{D}, step(.mov_r64_rm64, &.{ w(0), pc(true) }), &.{}),
        seq("thread_exec_addr", &.{D}, &.{
            step(.mov_r64_rm64, &.{ w(0), thread_pointer }),
            step(.add_rm64_imm32, &.{ rw(0, 0), .{ .imm = .{ .symbol = .{ .param = 0, .kind = .absolute, .thread = true } } } }),
        }, &.{}),
        seq("thread_initial_addr", &.{D}, &.{
            step(.mov_r64_rm64, &.{ w(0), thread_pointer }),
            step(.add_r64_rm64, &.{ rw(0, 0), thread_entry }),
        }, &.{}),
        single("thread_descriptor", &.{D}, step(.mov_r64_rm64, &.{ w(0), thread_entry }), &.{}),
        single("not", &.{ D, U }, step(.not_rm64, &.{rw(1, 0)}), &.{}),
        seq("umulh", &.{ D, D, U, U }, &.{.{ .id = .mul_rm64, .args = &.{r(3)}, .implicit = &.{ rw(2, 1), w(0) } }}, &.{}),
        single("zext8", &.{ D, U }, step(.movzx_r32_rm8, &.{ w(0), r(1) }), &.{}),
        single("zext16", &.{ D, U }, step(.movzx_r32_rm16, &.{ w(0), r(1) }), &.{}),
        single("zext32", &.{ D, U }, step(.mov_r32_rm32, &.{ w(0), r(1) }), &.{}),
        single("sext8", &.{ D, U }, step(.movsx_r64_rm8, &.{ w(0), r(1) }), &.{}),
        single("sext16", &.{ D, U }, step(.movsx_r64_rm16, &.{ w(0), r(1) }), &.{}),
        single("sext32", &.{ D, U }, step(.movsxd_r64_rm32, &.{ w(0), r(1) }), &.{}),
        seq("trap", &.{}, &.{step(.ud2, &.{})}, &.{}),
    };
    for (alus) |a| out = out ++ &[_]Def{
        single("alu_" ++ a.name, &.{ D, U, U }, step(a.rm, &.{ rw(1, 0), r(2) }), &.{}),
        single("alu_imm8_" ++ a.name, &.{ D, U }, step(a.imm8, &.{ rw(1, 0), param(0) }), &.{}),
        single("alu_imm32_" ++ a.name, &.{ D, U }, step(a.imm32, &.{ rw(1, 0), param(0) }), &.{}),
        single("alu_m_" ++ a.name, &.{ D, U, U }, step(a.rm, &.{ rw(1, 0), base(2, 0) }), &.{}),
        single("alu_f_" ++ a.name, &.{ D, U }, step(a.rm, &.{ rw(1, 0), frame(0) }), &.{}),
        single("alu_mi_" ++ a.name, &.{ D, U, U, U }, step(a.rm, &.{ rw(1, 0), indexed(2, 3, 3, 0) }), &.{}),
        single("alu_mo_" ++ a.name, &.{ D, U, U, U }, step(a.rm, &.{ rw(1, 0), indexed(2, 3, 0, 0) }), &.{}),
    };
    for ([_]struct { []const u8, Id, u2 }{ .{ "8", .cmp_rm8_imm8, 0 }, .{ "16", .cmp_rm16_imm16, 1 } }) |c| {
        for ([_][]const u8{ "f", "m", "mo", "mi" }) |form| {
            if (c[2] == 0 and std.mem.eql(u8, form, "mi")) continue;
            const n: usize = if (form[0] == 'f') 0 else if (form.len == 1) 1 else 2;
            const mem = struct {
                fn at(comptime o: u8, comptime d: u8) Arg {
                    if (form[0] == 'f') return frame(d);
                    if (form.len == 1) return base(o, d);
                    return indexed(o, o + 1, if (form[1] == 'i') c[2] else 0, d);
                }
            };
            const uses: [n]spec.Role = @splat(U);
            const stem = "cmp" ++ c[0] ++ "_" ++ form ++ "_imm";
            out = out ++ &[_]Def{
                seq(stem, &uses, &.{step(c[1], &.{ mem.at(0, 0), param(1) })}, &.{}),
                seq(stem ++ "_set", &[_]spec.Role{D} ++ uses, &[_]Step{step(c[1], &.{ mem.at(1, 1), param(2) })} ++ setBitAt(0), &.{}),
                seq(stem ++ "_jcc", &uses, &.{ step(c[1], &.{ mem.at(0, 1), param(2) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
            };
        }
    }
    for (shifts) |s| out = out ++ &[_]Def{
        single(s.name ++ "_imm", &.{ D, U }, step(s.imm, &.{ rw(1, 0), param(0) }), &.{}),
        seq(s.name ++ "_cl", &.{ D, U, U }, &.{.{ .id = s.cl, .args = &.{rw(1, 0)}, .implicit = &.{r(2)} }}, &.{}),
    };
    for (sses) |s| {
        const narrow = std.mem.endsWith(u8, @tagName(s.id), "xm64") or std.mem.endsWith(u8, @tagName(s.id), "xm32");
        const pinned: []const u8 = if (narrow) &.{2} else &.{};
        out = out ++ &[_]Def{
            single("sse_" ++ s.name, &.{ D, U, U }, step(s.id, &.{ rw(1, 0), r(2) }), pinned),
            seq("sse_early_" ++ s.name, &.{ D, U, U }, &.{
                step(.movaps_x_xm128, &.{ w(0), r(1) }),
                step(s.id, &.{ rw(0, 0), r(2) }),
            }, pinned),
        };
        if (narrow and (std.mem.startsWith(u8, s.name, "add") or std.mem.startsWith(u8, s.name, "sub") or std.mem.startsWith(u8, s.name, "mul") or std.mem.startsWith(u8, s.name, "div"))) {
            const sc: u2 = if (std.mem.endsWith(u8, s.name, "sd")) 3 else 2;
            out = out ++ &[_]Def{
                single("sse_m_" ++ s.name, &.{ D, U, U }, step(s.id, &.{ rw(1, 0), base(2, 0) }), &.{}),
                single("sse_f_" ++ s.name, &.{ D, U }, step(s.id, &.{ rw(1, 0), frame(0) }), &.{}),
                single("sse_mi_" ++ s.name, &.{ D, U, U, U }, step(s.id, &.{ rw(1, 0), indexed(2, 3, sc, 0) }), &.{}),
                single("sse_mo_" ++ s.name, &.{ D, U, U, U }, step(s.id, &.{ rw(1, 0), indexed(2, 3, 0, 0) }), &.{}),
            };
        }
    }
    for (overflows) |a| out = out ++ &[_]Def{
        seq("flagged_" ++ a.name, &.{ D, D, U, U }, &.{
            step(a.id, &.{ rw(2, 0), r(3) }),
            step(.setcc_rm8, &.{ w(1), cc(.o) }),
            step(.movzx_r32_rm8, &.{ w(1), r(1) }),
        }, &.{}),
        seq("flagged_or_" ++ a.name, &.{ D, D, D, U, U, U }, &.{
            step(a.id, &.{ rw(3, 0), r(4) }),
            step(.setcc_rm8, &.{ w(2), cc(.o) }),
            step(.or_r8_rm8, &.{ rw(5, 1), r(2) }),
        }, &.{}),
    };
    for ([_]struct { name: []const u8, id: Id }{
        .{ .name = "add8", .id = .add_rm64_imm8 },
        .{ .name = "add32", .id = .add_rm64_imm32 },
        .{ .name = "sub8", .id = .sub_rm64_imm8 },
        .{ .name = "sub32", .id = .sub_rm64_imm32 },
    }) |a| out = out ++ &[_]Def{
        seq("flagged_imm_" ++ a.name, &.{ D, D, U }, &.{
            step(a.id, &.{ rw(2, 0), param(0) }),
            step(.setcc_rm8, &.{ w(1), cc(.o) }),
            step(.movzx_r32_rm8, &.{ w(1), r(1) }),
        }, &.{}),
        seq("flagged_or_imm_" ++ a.name, &.{ D, D, D, U, U }, &.{
            step(a.id, &.{ rw(3, 0), param(0) }),
            step(.setcc_rm8, &.{ w(2), cc(.o) }),
            step(.or_r8_rm8, &.{ rw(4, 1), r(2) }),
        }, &.{}),
    };
    for ([_]struct { name: []const u8, id: Id }{
        .{ .name = "add32_8", .id = .add_rm32_imm8 },
        .{ .name = "add32_32", .id = .add_rm32_imm32 },
        .{ .name = "sub32_8", .id = .sub_rm32_imm8 },
        .{ .name = "sub32_32", .id = .sub_rm32_imm32 },
    }) |a| out = out ++ &[_]Def{
        seq("flagged_imm_" ++ a.name, &.{ D, D, U }, &.{
            step(a.id, &.{ rw(2, 0), param(0) }),
            step(.setcc_rm8, &.{ w(1), cc(.o) }),
            step(.movzx_r32_rm8, &.{ w(1), r(1) }),
        }, &.{}),
    };
    for ([_]struct { name: []const u8, id: Id }{
        .{ .name = "uadd8", .id = .add_rm64_imm8 },
        .{ .name = "uadd32", .id = .add_rm64_imm32 },
        .{ .name = "usub8", .id = .sub_rm64_imm8 },
        .{ .name = "usub32", .id = .sub_rm64_imm32 },
        .{ .name = "uadd32_8", .id = .add_rm32_imm8 },
        .{ .name = "uadd32_32", .id = .add_rm32_imm32 },
        .{ .name = "usub32_8", .id = .sub_rm32_imm8 },
        .{ .name = "usub32_32", .id = .sub_rm32_imm32 },
    }) |a| out = out ++ &[_]Def{
        seq("flagged_imm_" ++ a.name, &.{ D, D, U }, &.{
            step(a.id, &.{ rw(2, 0), param(0) }),
            step(.setcc_rm8, &.{ w(1), cc(.b) }),
            step(.movzx_r32_rm8, &.{ w(1), r(1) }),
        }, &.{}),
    };
    for ([_]bool{ false, true }) |by_one| {
        const head: []const Step = if (by_one)
            &.{ step(.mov_rm64_r64, &.{ w(1), r(2) }), step(.shr_rm64_imm8, &.{ rw(1, 1), lit(63) }) }
        else
            &.{ step(.mov_rm64_r64, &.{ w(1), r(2) }), step(.sar_rm64_imm8, &.{ rw(1, 1), lit(63) }), step(.shr_rm64_imm8, &.{ rw(1, 1), param(0) }) };
        const suffix = if (by_one) "_1" else "";
        const k: u8 = if (by_one) 0 else 1;
        out = out ++ &[_]Def{seq("div_pow2" ++ suffix, &.{ D, D, U }, head ++ &[_]Step{
            step(.add_r64_rm64, &.{ rw(2, 0), r(1) }),
            step(.sar_rm64_imm8, &.{ rw(0, 0), param(k) }),
        }, &.{})};
        for ([_]struct { name: []const u8, id: Id }{ .{ .name = "_8", .id = .and_rm64_imm8 }, .{ .name = "_32", .id = .and_rm64_imm32 } }) |m| {
            if (by_one and m.id == .and_rm64_imm32) continue;
            out = out ++ &[_]Def{seq("rem_pow2" ++ suffix ++ m.name, &.{ D, D, U }, head ++ &[_]Step{
                step(.add_r64_rm64, &.{ rw(1, 1), r(2) }),
                step(m.id, &.{ rw(1, 1), param(k) }),
                step(.sub_r64_rm64, &.{ rw(2, 0), r(1) }),
            }, &.{})};
        }
    }
    for (sizes) |s| out = out ++ &[_]Def{
        single("fload_" ++ s.name, &.{D}, step(s.load, &.{ w(0), frame(0) }), &.{}),
        single("fstore_" ++ s.name, &.{U}, step(s.store, &.{ frame(0), r(0) }), &.{}),
        single("fload_idx_" ++ s.name, &.{ D, U }, step(s.load, &.{ w(0), frameIndexed(1, s.scale, 0) }), &.{}),
        single("fstore_idx_" ++ s.name, &.{ U, U }, step(s.store, &.{ frameIndexed(1, s.scale, 0), r(0) }), &.{}),
        single("incoming_load_" ++ s.name, &.{D}, step(s.load, &.{ w(0), stack(5, 0) }), &.{}),
        single("outgoing_store_" ++ s.name, &.{U}, step(s.store, &.{ stack(4, 0), r(0) }), &.{}),
        single("mload_" ++ s.name, &.{ D, U }, step(s.load, &.{ w(0), base(1, 0) }), &.{}),
        single("mstore_" ++ s.name, &.{ U, U }, step(s.store, &.{ base(1, 0), r(0) }), &.{}),
        single("mload_idx_" ++ s.name, &.{ D, U, U }, step(s.load, &.{ w(0), indexed(1, 2, s.scale, 0) }), &.{}),
        single("mstore_idx_" ++ s.name, &.{ U, U, U }, step(s.store, &.{ indexed(1, 2, s.scale, 0), r(0) }), &.{}),
    };
    const x32: Family = .{
        .infix = "32",
        .alus = .{
            .{ .name = "add", .rm = .add_r32_rm32, .imm8 = .add_rm32_imm8, .imm32 = .add_rm32_imm32 },
            .{ .name = "sub", .rm = .sub_r32_rm32, .imm8 = .sub_rm32_imm8, .imm32 = .sub_rm32_imm32 },
            .{ .name = "and", .rm = .and_r32_rm32, .imm8 = .and_rm32_imm8, .imm32 = .and_rm32_imm32 },
            .{ .name = "or", .rm = .or_r32_rm32, .imm8 = .or_rm32_imm8, .imm32 = .or_rm32_imm32 },
            .{ .name = "xor", .rm = .xor_r32_rm32, .imm8 = .xor_rm32_imm8, .imm32 = .xor_rm32_imm32 },
        },
        .imul = .imul_r32_rm32,
        .imul8 = .imul_r32_rm32_imm8,
        .imul32 = .imul_r32_rm32_imm32,
        .load = .mov_r32_rm32,
        .neg = .neg_rm32,
        .not = .not_rm32,
        .shifts = .{
            .{ .name = "shl", .imm = .shl_rm32_imm8, .cl = .shl_rm32 },
            .{ .name = "shr", .imm = .shr_rm32_imm8, .cl = .shr_rm32 },
            .{ .name = "sar", .imm = .sar_rm32_imm8, .cl = .sar_rm32 },
        },
        .cmp = cmp32,
        .cmp8 = .cmp_rm32_imm8,
        .cmp32 = .cmp_rm32_imm32,
        .extend = .cdq,
        .idiv = .idiv_rm32,
        .div = .div_rm32,
    };
    const x = x32;
    for (x.alus) |a| out = out ++ &[_]Def{
        single("alu" ++ x.infix ++ "_" ++ a.name, &.{ D, U, U }, step(a.rm, &.{ rw(1, 0), r(2) }), &.{}),
        single("alu" ++ x.infix ++ "_imm8_" ++ a.name, &.{ D, U }, step(a.imm8, &.{ rw(1, 0), param(0) }), &.{}),
        single("alu" ++ x.infix ++ "_imm32_" ++ a.name, &.{ D, U }, step(a.imm32, &.{ rw(1, 0), param(0) }), &.{}),
        single("alu" ++ x.infix ++ "_m_" ++ a.name, &.{ D, U, U }, step(a.rm, &.{ rw(1, 0), base(2, 0) }), &.{}),
        single("alu" ++ x.infix ++ "_f_" ++ a.name, &.{ D, U }, step(a.rm, &.{ rw(1, 0), frame(0) }), &.{}),
        single("alu" ++ x.infix ++ "_mi_" ++ a.name, &.{ D, U, U, U }, step(a.rm, &.{ rw(1, 0), indexed(2, 3, 2, 0) }), &.{}),
        single("alu" ++ x.infix ++ "_mo_" ++ a.name, &.{ D, U, U, U }, step(a.rm, &.{ rw(1, 0), indexed(2, 3, 0, 0) }), &.{}),
    };
    for (x.shifts) |sh| out = out ++ &[_]Def{
        single(sh.name ++ x.infix ++ "_imm", &.{ D, U }, step(sh.imm, &.{ rw(1, 0), param(0) }), &.{}),
        seq(sh.name ++ x.infix ++ "_cl", &.{ D, U, U }, &.{.{ .id = sh.cl, .args = &.{rw(1, 0)}, .implicit = &.{r(2)} }}, &.{}),
    };
    out = out ++ &[_]Def{
        single("alu" ++ x.infix ++ "_imul", &.{ D, U, U }, step(x.imul, &.{ rw(1, 0), r(2) }), &.{}),
        single("alu" ++ x.infix ++ "_m_imul", &.{ D, U, U }, step(x.imul, &.{ rw(1, 0), base(2, 0) }), &.{}),
        single("alu" ++ x.infix ++ "_f_imul", &.{ D, U }, step(x.imul, &.{ rw(1, 0), frame(0) }), &.{}),
        single("alu" ++ x.infix ++ "_mi_imul", &.{ D, U, U, U }, step(x.imul, &.{ rw(1, 0), indexed(2, 3, 2, 0) }), &.{}),
        single("alu" ++ x.infix ++ "_mo_imul", &.{ D, U, U, U }, step(x.imul, &.{ rw(1, 0), indexed(2, 3, 0, 0) }), &.{}),
        immediateMultiply("imul" ++ x.infix ++ "_imm8", x.imul8, x.load),
        immediateMultiply("imul" ++ x.infix ++ "_imm32", x.imul32, x.load),
        single("neg" ++ x.infix, &.{ D, U }, step(x.neg, &.{rw(1, 0)}), &.{}),
        single("not" ++ x.infix, &.{ D, U }, step(x.not, &.{rw(1, 0)}), &.{}),
        compared("cmp" ++ x.infix, x.cmp, &.{ U, U }, 0, 1, &.{}),
        seq("cmp" ++ x.infix ++ "_imm8", &.{U}, &.{step(x.cmp8, &.{ r(0), param(0) })}, &.{0}),
        seq("cmp" ++ x.infix ++ "_imm32", &.{U}, &.{step(x.cmp32, &.{ r(0), param(0) })}, &.{0}),
        compared("cmp" ++ x.infix ++ "_set", x.cmp, &.{ D, U, U }, 1, 2, setBitAt(0)),
        compared("cmp" ++ x.infix ++ "_jcc", x.cmp, &.{ U, U }, 0, 1, &.{step(.jcc_rel32, &.{ target, param(0) })}),
        seq("cmp" ++ x.infix ++ "_imm8_set", &.{ D, U }, &[_]Step{step(x.cmp8, &.{ r(1), param(1) })} ++ setBitAt(0), &.{1}),
        seq("cmp" ++ x.infix ++ "_imm32_set", &.{ D, U }, &[_]Step{step(x.cmp32, &.{ r(1), param(1) })} ++ setBitAt(0), &.{1}),
        seq("cmp" ++ x.infix ++ "_imm8_jcc", &.{U}, &.{ step(x.cmp8, &.{ r(0), param(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{0}),
        seq("cmp" ++ x.infix ++ "_imm32_jcc", &.{U}, &.{ step(x.cmp32, &.{ r(0), param(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{0}),
        seq("test" ++ x.infix ++ "_jnz", &.{U}, &.{ step(x.cmp8, &.{ r(0), lit(0) }), step(.jcc_rel32, &.{ target, cc(.ne) }) }, &.{0}),
    } ++ comparedSelects(x.infix, x.cmp.r_rm, x.cmp8, x.cmp32) ++ divisions(x);
    for (bitFamilies) |b| out = out ++ bitDefs(b);
    out = out ++ &[_]Def{
        seq("smulh", &.{ D, D, U, U }, &.{.{ .id = .imul_rm64, .args = &.{r(3)}, .implicit = &.{ rw(2, 1), w(0) } }}, &.{}),
    };
    for (extended) |e| out = out ++ &[_]Def{
        single("fload_sext_" ++ e.name, &.{D}, step(e.load, &.{ w(0), frame(0) }), &.{}),
        single("fload_idx_sext_" ++ e.name, &.{ D, U }, step(e.load, &.{ w(0), frameIndexed(1, e.scale, 0) }), &.{}),
        single("mload_sext_" ++ e.name, &.{ D, U }, step(e.load, &.{ w(0), base(1, 0) }), &.{}),
        single("mload_idx_sext_" ++ e.name, &.{ D, U, U }, step(e.load, &.{ w(0), indexed(1, 2, e.scale, 0) }), &.{}),
    };
    for (floats) |f| out = out ++ floatDefs(f);
    for (lanes) |v| out = out ++ laneDefs(v);
    out = out ++ int_vector_defs ++ sseShiftDefs() ++ widenDefs("", 128, .sse) ++ narrowDefs("", 128, .sse) ++ blendDefs("", .sse);
    for (int_lanes) |v| out = out ++ intLaneDefs(v);
    out = out ++ &lane_defs;
    for (atomic_widths) |a| out = out ++ atomics(a);
    for ([_]struct { []const u8, Id }{
        .{ "t0", .prefetcht0_m8 },
        .{ "t1", .prefetcht1_m8 },
        .{ "t2", .prefetcht2_m8 },
        .{ "nta", .prefetchnta_m8 },
        .{ "w", .prefetchw_m8 },
    }) |p| {
        out = out ++ &[_]Def{
            single("fprefetch_" ++ p[0], &.{}, step(p[1], &.{frame(0)}), &.{}),
            single("mprefetch_" ++ p[0], &.{U}, step(p[1], &.{base(0, 0)}), &.{}),
        };
        for ([_]struct { []const u8, u2 }{ .{ "", 0 }, .{ "2", 1 }, .{ "4", 2 }, .{ "8", 3 } }) |s| out = out ++ &[_]Def{
            single("fprefetch_idx" ++ s[0] ++ "_" ++ p[0], &.{U}, step(p[1], &.{frameIndexed(0, s[1], 0)}), &.{}),
            single("mprefetch_idx" ++ s[0] ++ "_" ++ p[0], &.{ U, U }, step(p[1], &.{indexed(0, 1, s[1], 0)}), &.{}),
        };
    }
    out = out ++ &[_]Def{
        single("mfence", &.{}, step(.mfence, &.{}), &.{}),
        seq("fence_none", &.{}, &.{}, &.{}),
        seq("prefetch_none", &.{}, &.{}, &.{}),
        single("mload_idx4_8", &.{ D, U, U }, step(.mov_r64_rm64, &.{ w(0), indexed(1, 2, 2, 0) }), &.{}),
        single("mstore_idx4_8", &.{ U, U, U }, step(.mov_rm64_r64, &.{ indexed(1, 2, 2, 0), r(0) }), &.{}),
        single("mload_off_2", &.{ D, U, U }, step(.movzx_r64_rm16, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
        single("mstore_off_2", &.{ U, U, U }, step(.mov_rm16_r16, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
        single("mload_off_4", &.{ D, U, U }, step(.mov_r32_rm32, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
        single("mstore_off_4", &.{ U, U, U }, step(.mov_rm32_r32, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
        single("mload_off_8", &.{ D, U, U }, step(.mov_r64_rm64, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
        single("mstore_off_8", &.{ U, U, U }, step(.mov_rm64_r64, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
        single("mload_off_sext_2", &.{ D, U, U }, step(.movsx_r64_rm16, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
        single("mload_off_sext_4", &.{ D, U, U }, step(.movsxd_r64_rm32, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
        single("mload_idx4_1", &.{ D, U, U }, step(.movzx_r64_rm8, &.{ w(0), indexed(1, 2, 2, 0) }), &.{}),
        single("mstore_idx4_1", &.{ U, U, U }, step(.mov_rm8_r8, &.{ indexed(1, 2, 2, 0), r(0) }), &.{}),
        single("mload_idx4_2", &.{ D, U, U }, step(.movzx_r64_rm16, &.{ w(0), indexed(1, 2, 2, 0) }), &.{}),
        single("mstore_idx4_2", &.{ U, U, U }, step(.mov_rm16_r16, &.{ indexed(1, 2, 2, 0), r(0) }), &.{}),
        single("mload_idx4_sext_1", &.{ D, U, U }, step(.movsx_r64_rm8, &.{ w(0), indexed(1, 2, 2, 0) }), &.{}),
        single("mload_idx4_sext_2", &.{ D, U, U }, step(.movsx_r64_rm16, &.{ w(0), indexed(1, 2, 2, 0) }), &.{}),
        single("mload_idx8_1", &.{ D, U, U }, step(.movzx_r64_rm8, &.{ w(0), indexed(1, 2, 3, 0) }), &.{}),
        single("mstore_idx8_1", &.{ U, U, U }, step(.mov_rm8_r8, &.{ indexed(1, 2, 3, 0), r(0) }), &.{}),
        single("mload_idx8_2", &.{ D, U, U }, step(.movzx_r64_rm16, &.{ w(0), indexed(1, 2, 3, 0) }), &.{}),
        single("mstore_idx8_2", &.{ U, U, U }, step(.mov_rm16_r16, &.{ indexed(1, 2, 3, 0), r(0) }), &.{}),
        single("mload_idx8_4", &.{ D, U, U }, step(.mov_r32_rm32, &.{ w(0), indexed(1, 2, 3, 0) }), &.{}),
        single("mstore_idx8_4", &.{ U, U, U }, step(.mov_rm32_r32, &.{ indexed(1, 2, 3, 0), r(0) }), &.{}),
        single("mload_idx8_sext_1", &.{ D, U, U }, step(.movsx_r64_rm8, &.{ w(0), indexed(1, 2, 3, 0) }), &.{}),
        single("mload_idx8_sext_2", &.{ D, U, U }, step(.movsx_r64_rm16, &.{ w(0), indexed(1, 2, 3, 0) }), &.{}),
        single("mload_idx8_sext_4", &.{ D, U, U }, step(.movsxd_r64_rm32, &.{ w(0), indexed(1, 2, 3, 0) }), &.{}),
        seq("cmp_rm_jcc", &.{ U, U }, &.{ step(.cmp_r64_rm64, &.{ r(0), base(1, 1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp_mr_jcc", &.{ U, U }, &.{ step(.cmp_rm64_r64, &.{ base(0, 1), r(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp_rf_jcc", &.{U}, &.{ step(.cmp_r64_rm64, &.{ r(0), frame(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp_fr_jcc", &.{U}, &.{ step(.cmp_rm64_r64, &.{ frame(1), r(0) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp_m_imm8_jcc", &.{U}, &.{ step(.cmp_rm64_imm8, &.{ base(0, 1), param(2) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp_f_imm8_jcc", &.{}, &.{ step(.cmp_rm64_imm8, &.{ frame(1), param(2) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp_m0_imm32_jcc", &.{U}, &.{ step(.cmp_rm64_imm32, &.{ at(0), param(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp_rm", &.{ U, U }, &.{step(.cmp_r64_rm64, &.{ r(0), base(1, 0) })}, &.{}),
        seq("cmp_mr", &.{ U, U }, &.{step(.cmp_rm64_r64, &.{ base(0, 0), r(1) })}, &.{}),
        seq("cmp_rf", &.{U}, &.{step(.cmp_r64_rm64, &.{ r(0), frame(0) })}, &.{}),
        seq("cmp_fr", &.{U}, &.{step(.cmp_rm64_r64, &.{ frame(0), r(0) })}, &.{}),
        seq("cmp_m_imm8", &.{U}, &.{step(.cmp_rm64_imm8, &.{ base(0, 0), param(1) })}, &.{}),
        seq("cmp_f_imm8", &.{}, &.{step(.cmp_rm64_imm8, &.{ frame(0), param(1) })}, &.{}),
        seq("cmp_m0_imm32", &.{U}, &.{step(.cmp_rm64_imm32, &.{ at(0), param(0) })}, &.{}),
        seq("cmp_rm_set", &.{ D, U, U }, &[_]Step{step(.cmp_r64_rm64, &.{ r(1), base(2, 1) })} ++ setBitAt(0), &.{}),
        seq("cmp_mr_set", &.{ D, U, U }, &[_]Step{step(.cmp_rm64_r64, &.{ base(1, 1), r(2) })} ++ setBitAt(0), &.{}),
        seq("cmp_rf_set", &.{ D, U }, &[_]Step{step(.cmp_r64_rm64, &.{ r(1), frame(1) })} ++ setBitAt(0), &.{}),
        seq("cmp_fr_set", &.{ D, U }, &[_]Step{step(.cmp_rm64_r64, &.{ frame(1), r(1) })} ++ setBitAt(0), &.{}),
        seq("cmp_m_imm8_set", &.{ D, U }, &[_]Step{step(.cmp_rm64_imm8, &.{ base(1, 1), param(2) })} ++ setBitAt(0), &.{}),
        seq("cmp_f_imm8_set", &.{D}, &[_]Step{step(.cmp_rm64_imm8, &.{ frame(1), param(2) })} ++ setBitAt(0), &.{}),
        seq("cmp_m0_imm32_set", &.{ D, U }, &[_]Step{step(.cmp_rm64_imm32, &.{ at(1), param(1) })} ++ setBitAt(0), &.{}),
        seq("cmp32_rm", &.{ U, U }, &.{step(.cmp_r32_rm32, &.{ r(0), base(1, 0) })}, &.{}),
        seq("cmp32_mr", &.{ U, U }, &.{step(.cmp_rm32_r32, &.{ base(0, 0), r(1) })}, &.{}),
        seq("cmp32_rf", &.{U}, &.{step(.cmp_r32_rm32, &.{ r(0), frame(0) })}, &.{}),
        seq("cmp32_fr", &.{U}, &.{step(.cmp_rm32_r32, &.{ frame(0), r(0) })}, &.{}),
        seq("cmp32_m_imm8", &.{U}, &.{step(.cmp_rm32_imm8, &.{ base(0, 0), param(1) })}, &.{}),
        seq("cmp32_f_imm8", &.{}, &.{step(.cmp_rm32_imm8, &.{ frame(0), param(1) })}, &.{}),
        seq("cmp32_m0_imm32", &.{U}, &.{step(.cmp_rm32_imm32, &.{ at(0), param(0) })}, &.{}),
        seq("cmp32_rm_jcc", &.{ U, U }, &.{ step(.cmp_r32_rm32, &.{ r(0), base(1, 1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp32_mr_jcc", &.{ U, U }, &.{ step(.cmp_rm32_r32, &.{ base(0, 1), r(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp32_rf_jcc", &.{U}, &.{ step(.cmp_r32_rm32, &.{ r(0), frame(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp32_fr_jcc", &.{U}, &.{ step(.cmp_rm32_r32, &.{ frame(1), r(0) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp32_m_imm8_jcc", &.{U}, &.{ step(.cmp_rm32_imm8, &.{ base(0, 1), param(2) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp32_f_imm8_jcc", &.{}, &.{ step(.cmp_rm32_imm8, &.{ frame(1), param(2) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp32_m0_imm32_jcc", &.{U}, &.{ step(.cmp_rm32_imm32, &.{ at(0), param(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        seq("cmp32_rm_set", &.{ D, U, U }, &[_]Step{step(.cmp_r32_rm32, &.{ r(1), base(2, 1) })} ++ setBitAt(0), &.{}),
        seq("cmp32_mr_set", &.{ D, U, U }, &[_]Step{step(.cmp_rm32_r32, &.{ base(1, 1), r(2) })} ++ setBitAt(0), &.{}),
        seq("cmp32_rf_set", &.{ D, U }, &[_]Step{step(.cmp_r32_rm32, &.{ r(1), frame(1) })} ++ setBitAt(0), &.{}),
        seq("cmp32_fr_set", &.{ D, U }, &[_]Step{step(.cmp_rm32_r32, &.{ frame(1), r(1) })} ++ setBitAt(0), &.{}),
        seq("cmp32_m_imm8_set", &.{ D, U }, &[_]Step{step(.cmp_rm32_imm8, &.{ base(1, 1), param(2) })} ++ setBitAt(0), &.{}),
        seq("cmp32_f_imm8_set", &.{D}, &[_]Step{step(.cmp_rm32_imm8, &.{ frame(1), param(2) })} ++ setBitAt(0), &.{}),
        seq("cmp32_m0_imm32_set", &.{ D, U }, &[_]Step{step(.cmp_rm32_imm32, &.{ at(1), param(1) })} ++ setBitAt(0), &.{}),
        seq("test_imm8", &.{U}, &.{step(.test_rm8_imm8, &.{ r(0), param(0) })}, &.{0}),
        seq("test_imm32", &.{U}, &.{step(.test_rm64_imm32, &.{ r(0), param(0) })}, &.{0}),
        seq("test32_imm32", &.{U}, &.{step(.test_rm32_imm32, &.{ r(0), param(0) })}, &.{0}),
        seq("test_reg", &.{ U, U }, &.{step(.test_rm64_r64, &.{ r(0), r(1) })}, &.{1}),
        seq("test32_reg", &.{ U, U }, &.{step(.test_rm32_r32, &.{ r(0), r(1) })}, &.{1}),
        seq("test_imm8_set", &.{ D, U }, &[_]Step{step(.test_rm8_imm8, &.{ r(1), param(1) })} ++ setBitAt(0), &.{1}),
        seq("test_imm32_set", &.{ D, U }, &[_]Step{step(.test_rm64_imm32, &.{ r(1), param(1) })} ++ setBitAt(0), &.{1}),
        seq("test32_imm32_set", &.{ D, U }, &[_]Step{step(.test_rm32_imm32, &.{ r(1), param(1) })} ++ setBitAt(0), &.{1}),
        seq("test_reg_set", &.{ D, U, U }, &[_]Step{step(.test_rm64_r64, &.{ r(1), r(2) })} ++ setBitAt(0), &.{2}),
        seq("test32_reg_set", &.{ D, U, U }, &[_]Step{step(.test_rm32_r32, &.{ r(1), r(2) })} ++ setBitAt(0), &.{2}),
        seq("test_imm8_jcc", &.{U}, &.{ step(.test_rm8_imm8, &.{ r(0), param(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{0}),
        seq("test_imm32_jcc", &.{U}, &.{ step(.test_rm64_imm32, &.{ r(0), param(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{0}),
        seq("test32_imm32_jcc", &.{U}, &.{ step(.test_rm32_imm32, &.{ r(0), param(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{0}),
        seq("test_reg_jcc", &.{ U, U }, &.{ step(.test_rm64_r64, &.{ r(0), r(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{1}),
        seq("test32_reg_jcc", &.{ U, U }, &.{ step(.test_rm32_r32, &.{ r(0), r(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{1}),
        seq("test8_jcc", &.{U}, &.{ step(.test_rm8_r8, &.{ r(0), r(0) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{0}),
        seq("test16_jcc", &.{U}, &.{ step(.test_rm16_r16, &.{ r(0), r(0) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{0}),
        seq("test32_jcc", &.{U}, &.{ step(.test_rm32_r32, &.{ r(0), r(0) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{0}),
        seq("bt_jnz", &.{ U, U }, &.{ step(.bt_rm64_r64, &.{ r(0), r(1) }), step(.jcc_rel32, &.{ target, cc(.b) }) }, &.{ 0, 1 }),
        seq("bt_jz", &.{ U, U }, &.{ step(.bt_rm64_r64, &.{ r(0), r(1) }), step(.jcc_rel32, &.{ target, cc(.ae) }) }, &.{ 0, 1 }),
        seq("bt32_jnz", &.{ U, U }, &.{ step(.bt_rm32_r32, &.{ r(0), r(1) }), step(.jcc_rel32, &.{ target, cc(.b) }) }, &.{ 0, 1 }),
        seq("bt32_jz", &.{ U, U }, &.{ step(.bt_rm32_r32, &.{ r(0), r(1) }), step(.jcc_rel32, &.{ target, cc(.ae) }) }, &.{ 0, 1 }),
        single("madd32_imm8", &.{U}, step(.add_rm32_imm8, &.{ base(0, 0), param(1) }), &.{}),
        single("madd32_imm32", &.{U}, step(.add_rm32_imm32, &.{ base(0, 0), param(1) }), &.{}),
        single("msub32_imm8", &.{U}, step(.sub_rm32_imm8, &.{ base(0, 0), param(1) }), &.{}),
        single("msub32_imm32", &.{U}, step(.sub_rm32_imm32, &.{ base(0, 0), param(1) }), &.{}),
        single("lock_sub32_imm8", &.{U}, step(.lock_sub_m32_imm8, &.{ base(0, 0), param(1) }), &.{}),
        single("lock_sub32_imm32", &.{U}, step(.lock_sub_m32_imm32, &.{ base(0, 0), param(1) }), &.{}),
        single("mov_from_sp", &.{D}, step(.mov_r64_rm64, &.{ w(0), .{ .register = .{ .class = spec.gpr, .index = 4 } } }), &.{}),
        seq("cmp_sp_mem_jcc", &.{U}, &.{ step(.cmp_r64_rm64, &.{ .{ .register = .{ .class = spec.gpr, .index = 4 } }, base(0, 1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
        single("tls_load_fs", &.{D}, step(.mov_r64_rm64, &.{ w(0), .{ .address = .{ .segment = .fs, .disp = .{ .param = 0 } } } }), &.{}),
        single("tls_inc_fs", &.{}, step(.inc_rm64, &.{.{ .address = .{ .segment = .fs, .disp = .{ .param = 0 } } }}), &.{}),
        single("lea_disp", &.{ D, U }, step(.lea_r64_m, &.{ w(0), base(1, 0) }), &.{}),
        single("pinned_read", &.{D}, step(.mov_rm64_r64, &.{ w(0), .{ .register = .{ .class = spec.gpr, .index = 3 } } }), &.{}),
        seq("pinned_cmp_sp_jcc", &.{}, &.{ step(.cmp_r64_rm64, &.{ .{ .register = .{ .class = spec.gpr, .index = 4 } }, stack(3, 1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{}),
    };
    for (sizes) |s| out = out ++ &[_]Def{
        single("pinned_load_" ++ s.name, &.{D}, step(s.load, &.{ w(0), stack(3, 0) }), &.{}),
    };
    out = out ++ v3Defs() ++ v4Defs() ++ widenDefs("evex_", 128, .evex) ++ widenDefs("evex_", 256, .evex) ++ widenDefs("evex_", 512, .evex) ++ narrowDefs("evex_", 128, .evex) ++ narrowDefs("evex_", 256, .evex) ++ narrowDefs("evex_", 512, .evex) ++ permuteDefs("evex_", .evex) ++ blendDefs("evex_", .evex) ++ bitmaskDefs();
    out = out ++ scaledLanes(out);
    break :blk out;
};

fn bitmaskDefs() []const Def {
    const DU = &[_]spec.Role{ D, U };
    const DUD = &[_]spec.Role{ D, U, D };
    return &[_]Def{
        single("bitmask_i8x16", DU, step(.pmovmskb_r32_x, &.{ w(0), r(1) }), &.{1}),
        single("bitmask_i32x4", DU, step(.movmskps_r32_x, &.{ w(0), r(1) }), &.{1}),
        single("bitmask_i64x2", DU, step(.movmskpd_r32_x, &.{ w(0), r(1) }), &.{1}),
        seq("bitmask_i16x8", DUD, &.{
            step(.movaps_x_xm128, &.{ w(2), r(1) }),
            step(.packsswb_x_xm128, &.{ rw(2, 2), r(2) }),
            step(.pmovmskb_r32_x, &.{ w(0), r(2) }),
            step(.movzx_r32_rm8, &.{ w(0), r(0) }),
        }, &.{1}),
        single("vex_bitmask_i8x16", DU, step(.vpmovmskb_r32_x, &.{ w(0), r(1) }), &.{1}),
        single("vex_bitmask_i32x4", DU, step(.vmovmskps_r32_x, &.{ w(0), r(1) }), &.{1}),
        single("vex_bitmask_i64x2", DU, step(.vmovmskpd_r32_x, &.{ w(0), r(1) }), &.{1}),
        seq("vex_bitmask_i16x8", DUD, &.{
            step(.vpacksswb_x_x_xm128, &.{ w(2), r(1), r(1) }),
            step(.vpmovmskb_r32_x, &.{ w(0), r(2) }),
            step(.movzx_r32_rm8, &.{ w(0), r(0) }),
        }, &.{1}),
        single("bitmask_i8x32", DU, step(.vpmovmskb_r32_y, &.{ w(0), r(1) }), &.{1}),
        single("bitmask_i32x8", DU, step(.vmovmskps_r32_y, &.{ w(0), r(1) }), &.{1}),
        single("bitmask_i64x4", DU, step(.vmovmskpd_r32_y, &.{ w(0), r(1) }), &.{1}),
        seq("bitmask_i16x16", DUD, &.{
            step(.vextracti128_xm128_y_imm8, &.{ w(2), r(1), lit(1) }),
            step(.vpacksswb_x_x_xm128, &.{ w(2), r(1), r(2) }),
            step(.vpmovmskb_r32_x, &.{ w(0), r(2) }),
        }, &.{1}),
        single("kbitmask64", DU, step(.kmovq_r64_k, &.{ w(0), r(1) }), &.{}),
        single("kbitmask32", DU, step(.kmovd_r32_k, &.{ w(0), r(1) }), &.{}),
        single("kbitmask16", DU, step(.kmovw_r32_k, &.{ w(0), r(1) }), &.{}),
        single("kbitmask8", DU, step(.kmovb_r32_k, &.{ w(0), r(1) }), &.{}),
        seq("kbitmask_low", DU, &.{
            step(.kmovb_r32_k, &.{ w(0), r(1) }),
            step(.and_rm32_imm8, &.{ rw(0, 0), param(0) }),
        }, &.{}),
    };
}

fn v3Defs() []const Def {
    @setEvalBranchQuota(1_500_000);
    var out: []const Def = vexFloatScalarDefs() ++ &[_]Def{
        single("lzcnt", &.{ D, U }, step(.lzcnt_r64_rm64, &.{ w(0), r(1) }), &.{}),
        single("lzcnt32", &.{ D, U }, step(.lzcnt_r32_rm32, &.{ w(0), r(1) }), &.{}),
        single("tzcnt", &.{ D, U }, step(.tzcnt_r64_rm64, &.{ w(0), r(1) }), &.{}),
        single("tzcnt32", &.{ D, U }, step(.tzcnt_r32_rm32, &.{ w(0), r(1) }), &.{}),
        single("andn", &.{ D, U, U }, step(.andn_r64_r64_rm64, &.{ w(0), r(1), r(2) }), &.{}),
        single("andn32", &.{ D, U, U }, step(.andn_r32_r32_rm32, &.{ w(0), r(1), r(2) }), &.{}),
        single("shlx", &.{ D, U, U }, step(.shlx_r64_rm64_r64, &.{ w(0), r(1), r(2) }), &.{}),
        single("shlx32", &.{ D, U, U }, step(.shlx_r32_rm32_r32, &.{ w(0), r(1), r(2) }), &.{}),
        single("shrx", &.{ D, U, U }, step(.shrx_r64_rm64_r64, &.{ w(0), r(1), r(2) }), &.{}),
        single("shrx32", &.{ D, U, U }, step(.shrx_r32_rm32_r32, &.{ w(0), r(1), r(2) }), &.{}),
        single("sarx", &.{ D, U, U }, step(.sarx_r64_rm64_r64, &.{ w(0), r(1), r(2) }), &.{}),
        single("sarx32", &.{ D, U, U }, step(.sarx_r32_rm32_r32, &.{ w(0), r(1), r(2) }), &.{}),
        single("rorx", &.{ D, U }, step(.rorx_r64_rm64_imm8, &.{ w(0), r(1), param(0) }), &.{}),
        single("rorx32", &.{ D, U }, step(.rorx_r32_rm32_imm8, &.{ w(0), r(1), param(0) }), &.{}),
        seq("mulx_umulh", &.{ D, D, U, U }, &.{.{ .id = .mulx_r64_r64_rm64, .args = &.{ w(0), w(1), r(3) }, .implicit = &.{r(2)} }}, &.{}),
        single("vex_lanes", &.{ D, U }, step(.vpshufd_x_xm128_imm8, &.{ w(0), r(1), param(0) }), &.{1}),
        shuffle("vex_shuffle_i128", .vpshufb_x_x_xm128, 16),
        shuffle("shuffle_i256", .vpshufb_y_y_ym256, 32),
        single("vex_insert_f32x4", &.{ D, U, U }, step(.vinsertps_x_x_x_imm8, &.{ w(0), r(1), r(2), param(0) }), &.{ 1, 2 }),
        single("vex_shuf_f64x2", &.{ D, U, U }, step(.vshufpd_x_x_xm128_imm8, &.{ w(0), r(1), r(2), param(0) }), &.{2}),
        single("extract_q1_f128", &.{ D, U }, step(.vextractf128_xm128_y_imm8, &.{ w(0), r(1), lit(1) }), &.{1}),
        single("extract_q1_i128", &.{ D, U }, step(.vextracti128_xm128_y_imm8, &.{ w(0), r(1), lit(1) }), &.{1}),
    };
    const VexFloatLanes = struct { prefix: []const u8, name: []const u8, load: Id, store: Id, sqrt: Id, fma: Id, compare: Id, splat: ?Id, arithmetic: [4]Id };
    const vex_floats = [_]VexFloatLanes{
        .{ .prefix = "vex_", .name = "f32x4", .load = .vmovups_x_xm128, .store = .vmovups_m128_x, .sqrt = .vsqrtps_x_xm128, .fma = .vfmadd213ps_x_x_xm128, .compare = .vcmpps_x_x_xm128_imm8, .splat = .vbroadcastss_x_x, .arithmetic = .{ .vaddps_x_x_xm128, .vsubps_x_x_xm128, .vmulps_x_x_xm128, .vdivps_x_x_xm128 } },
        .{ .prefix = "vex_", .name = "f64x2", .load = .vmovupd_x_xm128, .store = .vmovupd_m128_x, .sqrt = .vsqrtpd_x_xm128, .fma = .vfmadd213pd_x_x_xm128, .compare = .vcmppd_x_x_xm128_imm8, .splat = null, .arithmetic = .{ .vaddpd_x_x_xm128, .vsubpd_x_x_xm128, .vmulpd_x_x_xm128, .vdivpd_x_x_xm128 } },
        .{ .prefix = "", .name = "f32x8", .load = .vmovups_y_ym256, .store = .vmovups_m256_y, .sqrt = .vsqrtps_y_ym256, .fma = .vfmadd213ps_y_y_ym256, .compare = .vcmpps_y_y_ym256_imm8, .splat = .vbroadcastss_y_x, .arithmetic = .{ .vaddps_y_y_ym256, .vsubps_y_y_ym256, .vmulps_y_y_ym256, .vdivps_y_y_ym256 } },
        .{ .prefix = "", .name = "f64x4", .load = .vmovupd_y_ym256, .store = .vmovupd_m256_y, .sqrt = .vsqrtpd_y_ym256, .fma = .vfmadd213pd_y_y_ym256, .compare = .vcmppd_y_y_ym256_imm8, .splat = .vbroadcastsd_y_x, .arithmetic = .{ .vaddpd_y_y_ym256, .vsubpd_y_y_ym256, .vmulpd_y_y_ym256, .vdivpd_y_y_ym256 } },
    };
    for (vex_floats) |v| {
        const p = v.prefix;
        const n = v.name;
        out = out ++ &[_]Def{
            single(p ++ "fload_" ++ n, &.{D}, step(v.load, &.{ w(0), frame(0) }), &.{}),
            single(p ++ "fstore_" ++ n, &.{U}, step(v.store, &.{ frame(0), r(0) }), &.{}),
            single(p ++ "fload_idx_" ++ n, &.{ D, U }, step(v.load, &.{ w(0), frameIndexed(1, 0, 0) }), &.{}),
            single(p ++ "fstore_idx_" ++ n, &.{ U, U }, step(v.store, &.{ frameIndexed(1, 0, 0), r(0) }), &.{}),
            single(p ++ "mload_" ++ n, &.{ D, U }, step(v.load, &.{ w(0), base(1, 0) }), &.{}),
            single(p ++ "mstore_" ++ n, &.{ U, U }, step(v.store, &.{ base(1, 0), r(0) }), &.{}),
            single(p ++ "mload_idx_" ++ n, &.{ D, U, U }, step(v.load, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
            single(p ++ "mstore_idx_" ++ n, &.{ U, U, U }, step(v.store, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
            single(p ++ "sqrt_" ++ n, &.{ D, U }, step(v.sqrt, &.{ w(0), r(1) }), &.{1}),
            single(p ++ "fma_" ++ n, &.{ D, U, U, U }, step(v.fma, &.{ rw(1, 0), r(2), r(3) }), &.{3}),
            single(p ++ "cmp_" ++ n, &.{ D, U, U }, step(v.compare, &.{ w(0), r(1), r(2), param(0) }), &.{2}),
        };
        if (v.splat) |sp| out = out ++ &[_]Def{
            single(p ++ "splat_" ++ n, &.{ D, U }, step(sp, &.{ w(0), r(1) }), &.{1}),
        };
        for ([_][]const u8{ "add", "sub", "mul", "div" }, v.arithmetic) |a, id| out = out ++ &[_]Def{
            single(p ++ a ++ "_" ++ n, &.{ D, U, U }, step(id, &.{ w(0), r(1), r(2) }), &.{2}),
        };
    }
    for ([_]u8{ 0, 1 }) |q| {
        const qs = std.fmt.comptimePrint("{d}", .{q});
        out = out ++ &[_]Def{
            seq("extract_f32x8_q" ++ qs, &.{ D, U }, &.{
                step(.vextractf128_xm128_y_imm8, &.{ w(0), r(1), lit(q) }),
                step(.vpshufd_x_xm128_imm8, &.{ w(0), r(0), param(0) }),
            }, &.{1}),
            seq("insert_f32x8_q" ++ qs, &.{ D, D, U, U }, &.{
                step(.vextractf128_xm128_y_imm8, &.{ w(1), r(2), lit(q) }),
                step(.vinsertps_x_x_x_imm8, &.{ w(1), r(1), r(3), param(0) }),
                step(.vinsertf128_y_y_xm128_imm8, &.{ w(0), r(2), r(1), lit(q) }),
            }, &.{ 2, 3 }),
            seq("extract_f64x4_q" ++ qs, &.{ D, U }, &.{
                step(.vextractf128_xm128_y_imm8, &.{ w(0), r(1), lit(q) }),
                step(.vpshufd_x_xm128_imm8, &.{ w(0), r(0), param(0) }),
            }, &.{1}),
            seq("insert_f64x4_lo_q" ++ qs, &.{ D, D, U, U }, &.{
                step(.vextractf128_xm128_y_imm8, &.{ w(1), r(2), lit(q) }),
                step(.vshufpd_x_x_xm128_imm8, &.{ w(1), r(3), r(1), lit(2) }),
                step(.vinsertf128_y_y_xm128_imm8, &.{ w(0), r(2), r(1), lit(q) }),
            }, &.{ 2, 3 }),
            seq("insert_f64x4_hi_q" ++ qs, &.{ D, D, U, U }, &.{
                step(.vextractf128_xm128_y_imm8, &.{ w(1), r(2), lit(q) }),
                step(.vshufpd_x_x_xm128_imm8, &.{ w(1), r(1), r(3), lit(0) }),
                step(.vinsertf128_y_y_xm128_imm8, &.{ w(0), r(2), r(1), lit(q) }),
            }, &.{ 2, 3 }),
        };
    }
    const VexRawInt = struct { prefix: []const u8, bits: []const u8, load: Id, store: Id, and_id: Id, or_id: Id, xor_id: Id, andn_id: Id, ones_id: Id };
    for ([_]VexRawInt{
        .{ .prefix = "vex_", .bits = "128", .load = .vmovdqu_x_xm128, .store = .vmovdqu_m128_x, .and_id = .vpand_x_x_xm128, .or_id = .vpor_x_x_xm128, .xor_id = .vpxor_x_x_xm128, .andn_id = .vpandn_x_x_xm128, .ones_id = .vpcmpeqd_x_x_xm128 },
        .{ .prefix = "", .bits = "256", .load = .vmovdqu_y_ym256, .store = .vmovdqu_m256_y, .and_id = .vpand_y_y_ym256, .or_id = .vpor_y_y_ym256, .xor_id = .vpxor_y_y_ym256, .andn_id = .vpandn_y_y_ym256, .ones_id = .vpcmpeqd_y_y_ym256 },
    }) |w_| {
        const p = w_.prefix;
        const b = w_.bits;
        out = out ++ &[_]Def{
            single(p ++ "fload_i" ++ b, &.{D}, step(w_.load, &.{ w(0), frame(0) }), &.{}),
            single(p ++ "fstore_i" ++ b, &.{U}, step(w_.store, &.{ frame(0), r(0) }), &.{}),
            single(p ++ "fload_idx_i" ++ b, &.{ D, U }, step(w_.load, &.{ w(0), frameIndexed(1, 0, 0) }), &.{}),
            single(p ++ "fstore_idx_i" ++ b, &.{ U, U }, step(w_.store, &.{ frameIndexed(1, 0, 0), r(0) }), &.{}),
            single(p ++ "mload_i" ++ b, &.{ D, U }, step(w_.load, &.{ w(0), base(1, 0) }), &.{}),
            single(p ++ "mstore_i" ++ b, &.{ U, U }, step(w_.store, &.{ base(1, 0), r(0) }), &.{}),
            single(p ++ "mload_idx_i" ++ b, &.{ D, U, U }, step(w_.load, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
            single(p ++ "mstore_idx_i" ++ b, &.{ U, U, U }, step(w_.store, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
            single(p ++ "and_i" ++ b, &.{ D, U, U }, step(w_.and_id, &.{ w(0), r(1), r(2) }), &.{2}),
            single(p ++ "or_i" ++ b, &.{ D, U, U }, step(w_.or_id, &.{ w(0), r(1), r(2) }), &.{2}),
            single(p ++ "xor_i" ++ b, &.{ D, U, U }, step(w_.xor_id, &.{ w(0), r(1), r(2) }), &.{2}),
            single(p ++ "andn_i" ++ b, &.{ D, U, U }, step(w_.andn_id, &.{ w(0), r(1), r(2) }), &.{2}),
            single(p ++ "ones_i" ++ b, &.{D}, step(w_.ones_id, &.{ .{ .clear = 0 }, .{ .clear = 0 }, .{ .clear = 0 } }), &.{0}),
            single(p ++ "zero_i" ++ b, &.{D}, step(w_.xor_id, &.{ .{ .clear = 0 }, .{ .clear = 0 }, .{ .clear = 0 } }), &.{0}),
        };
    }
    const VexIntLane = struct { prefix: []const u8, name: []const u8, wide: bool, ops: []const LaneOp, mov_in: Id, broadcast: Id, extract: Id, insert: Id };
    const vex_ints = [_]VexIntLane{
        .{ .prefix = "vex_", .name = "i8x16", .wide = false, .ops = &.{ .{ "uadd_sat", .vpaddusb_x_x_xm128 }, .{ "sadd_sat", .vpaddsb_x_x_xm128 }, .{ "usub_sat", .vpsubusb_x_x_xm128 }, .{ "ssub_sat", .vpsubsb_x_x_xm128 }, .{ "smin", .vpminsb_x_x_xm128 }, .{ "smax", .vpmaxsb_x_x_xm128 }, .{ "umin", .vpminub_x_x_xm128 }, .{ "umax", .vpmaxub_x_x_xm128 }, .{ "add", .vpaddb_x_x_xm128 }, .{ "sub", .vpsubb_x_x_xm128 }, .{ "cmpeq", .vpcmpeqb_x_x_xm128 }, .{ "cmpgt", .vpcmpgtb_x_x_xm128 } }, .mov_in = .vmovd_x_rm32, .broadcast = .vpbroadcastb_x_x, .extract = .vpextrb_r32_x_imm8, .insert = .vpinsrb_x_x_r32_imm8 },
        .{ .prefix = "vex_", .name = "i16x8", .wide = false, .ops = &.{ .{ "uadd_sat", .vpaddusw_x_x_xm128 }, .{ "sadd_sat", .vpaddsw_x_x_xm128 }, .{ "usub_sat", .vpsubusw_x_x_xm128 }, .{ "ssub_sat", .vpsubsw_x_x_xm128 }, .{ "smin", .vpminsw_x_x_xm128 }, .{ "smax", .vpmaxsw_x_x_xm128 }, .{ "umin", .vpminuw_x_x_xm128 }, .{ "umax", .vpmaxuw_x_x_xm128 }, .{ "add", .vpaddw_x_x_xm128 }, .{ "sub", .vpsubw_x_x_xm128 }, .{ "mul", .vpmullw_x_x_xm128 }, .{ "cmpeq", .vpcmpeqw_x_x_xm128 }, .{ "cmpgt", .vpcmpgtw_x_x_xm128 } }, .mov_in = .vmovd_x_rm32, .broadcast = .vpbroadcastw_x_x, .extract = .vpextrw_r32_x_imm8, .insert = .vpinsrw_x_x_r32_imm8 },
        .{ .prefix = "vex_", .name = "i32x4", .wide = false, .ops = &.{ .{ "smin", .vpminsd_x_x_xm128 }, .{ "smax", .vpmaxsd_x_x_xm128 }, .{ "umin", .vpminud_x_x_xm128 }, .{ "umax", .vpmaxud_x_x_xm128 }, .{ "add", .vpaddd_x_x_xm128 }, .{ "sub", .vpsubd_x_x_xm128 }, .{ "mul", .vpmulld_x_x_xm128 }, .{ "cmpeq", .vpcmpeqd_x_x_xm128 }, .{ "cmpgt", .vpcmpgtd_x_x_xm128 } }, .mov_in = .vmovd_x_rm32, .broadcast = .vpbroadcastd_x_x, .extract = .vpextrd_rm32_x_imm8, .insert = .vpinsrd_x_x_rm32_imm8 },
        .{ .prefix = "vex_", .name = "i64x2", .wide = false, .ops = &.{ .{ "add", .vpaddq_x_x_xm128 }, .{ "sub", .vpsubq_x_x_xm128 }, .{ "cmpeq", .vpcmpeqq_x_x_xm128 }, .{ "cmpgt", .vpcmpgtq_x_x_xm128 } }, .mov_in = .vmovq_x_rm64, .broadcast = .vpbroadcastq_x_x, .extract = .vpextrq_rm64_x_imm8, .insert = .vpinsrq_x_x_rm64_imm8 },
        .{ .prefix = "", .name = "i8x32", .wide = true, .ops = &.{ .{ "uadd_sat", .vpaddusb_y_y_ym256 }, .{ "sadd_sat", .vpaddsb_y_y_ym256 }, .{ "usub_sat", .vpsubusb_y_y_ym256 }, .{ "ssub_sat", .vpsubsb_y_y_ym256 }, .{ "smin", .vpminsb_y_y_ym256 }, .{ "smax", .vpmaxsb_y_y_ym256 }, .{ "umin", .vpminub_y_y_ym256 }, .{ "umax", .vpmaxub_y_y_ym256 }, .{ "add", .vpaddb_y_y_ym256 }, .{ "sub", .vpsubb_y_y_ym256 }, .{ "cmpeq", .vpcmpeqb_y_y_ym256 }, .{ "cmpgt", .vpcmpgtb_y_y_ym256 } }, .mov_in = .vmovd_x_rm32, .broadcast = .vpbroadcastb_y_x, .extract = .vpextrb_r32_x_imm8, .insert = .vpinsrb_x_x_r32_imm8 },
        .{ .prefix = "", .name = "i16x16", .wide = true, .ops = &.{ .{ "uadd_sat", .vpaddusw_y_y_ym256 }, .{ "sadd_sat", .vpaddsw_y_y_ym256 }, .{ "usub_sat", .vpsubusw_y_y_ym256 }, .{ "ssub_sat", .vpsubsw_y_y_ym256 }, .{ "smin", .vpminsw_y_y_ym256 }, .{ "smax", .vpmaxsw_y_y_ym256 }, .{ "umin", .vpminuw_y_y_ym256 }, .{ "umax", .vpmaxuw_y_y_ym256 }, .{ "add", .vpaddw_y_y_ym256 }, .{ "sub", .vpsubw_y_y_ym256 }, .{ "mul", .vpmullw_y_y_ym256 }, .{ "cmpeq", .vpcmpeqw_y_y_ym256 }, .{ "cmpgt", .vpcmpgtw_y_y_ym256 } }, .mov_in = .vmovd_x_rm32, .broadcast = .vpbroadcastw_y_x, .extract = .vpextrw_r32_x_imm8, .insert = .vpinsrw_x_x_r32_imm8 },
        .{ .prefix = "", .name = "i32x8", .wide = true, .ops = &.{ .{ "smin", .vpminsd_y_y_ym256 }, .{ "smax", .vpmaxsd_y_y_ym256 }, .{ "umin", .vpminud_y_y_ym256 }, .{ "umax", .vpmaxud_y_y_ym256 }, .{ "add", .vpaddd_y_y_ym256 }, .{ "sub", .vpsubd_y_y_ym256 }, .{ "mul", .vpmulld_y_y_ym256 }, .{ "cmpeq", .vpcmpeqd_y_y_ym256 }, .{ "cmpgt", .vpcmpgtd_y_y_ym256 } }, .mov_in = .vmovd_x_rm32, .broadcast = .vpbroadcastd_y_x, .extract = .vpextrd_rm32_x_imm8, .insert = .vpinsrd_x_x_rm32_imm8 },
        .{ .prefix = "", .name = "i64x4", .wide = true, .ops = &.{ .{ "add", .vpaddq_y_y_ym256 }, .{ "sub", .vpsubq_y_y_ym256 }, .{ "cmpeq", .vpcmpeqq_y_y_ym256 }, .{ "cmpgt", .vpcmpgtq_y_y_ym256 } }, .mov_in = .vmovq_x_rm64, .broadcast = .vpbroadcastq_y_x, .extract = .vpextrq_rm64_x_imm8, .insert = .vpinsrq_x_x_rm64_imm8 },
    };
    for (vex_ints) |v| {
        const p = v.prefix;
        const n = v.name;
        out = out ++ &[_]Def{
            seq(p ++ "splat_" ++ n, &.{ D, U }, &.{
                step(v.mov_in, &.{ w(0), r(1) }),
                step(v.broadcast, &.{ w(0), r(0) }),
            }, &.{1}),
        };
        for (v.ops) |o| out = out ++ &[_]Def{
            single(p ++ o[0] ++ "_" ++ n, &.{ D, U, U }, step(o[1], &.{ w(0), r(1), r(2) }), &.{2}),
        };
        if (!v.wide) {
            out = out ++ &[_]Def{
                single(p ++ "extract_" ++ n, &.{ D, U }, step(v.extract, &.{ w(0), r(1), param(0) }), &.{1}),
                single(p ++ "insert_" ++ n, &.{ D, U, U }, step(v.insert, &.{ w(0), r(1), r(2), param(0) }), &.{2}),
            };
        } else {
            for ([_]u8{ 0, 1 }) |q| {
                const qs = std.fmt.comptimePrint("{d}", .{q});
                out = out ++ &[_]Def{
                    seq("extract_" ++ n ++ "_q" ++ qs, &.{ D, D, U }, &.{
                        step(.vextracti128_xm128_y_imm8, &.{ w(1), r(2), lit(q) }),
                        step(v.extract, &.{ w(0), r(1), param(0) }),
                    }, &.{2}),
                    seq("insert_" ++ n ++ "_q" ++ qs, &.{ D, D, U, U }, &.{
                        step(.vextracti128_xm128_y_imm8, &.{ w(1), r(2), lit(q) }),
                        step(v.insert, &.{ w(1), r(1), r(3), param(0) }),
                        step(.vinserti128_y_y_xm128_imm8, &.{ w(0), r(2), r(1), lit(q) }),
                    }, &.{ 2, 3 }),
                };
            }
        }
    }
    const VexMul64 = struct { name: [:0]const u8, srlq: Id, sllq: Id, muludq: Id, addq: Id };
    for ([_]VexMul64{
        .{ .name = "vex_mul_i64x2", .srlq = .vpsrlq_x_x_imm8, .sllq = .vpsllq_x_x_imm8, .muludq = .vpmuludq_x_x_xm128, .addq = .vpaddq_x_x_xm128 },
        .{ .name = "mul_i64x4", .srlq = .vpsrlq_y_y_imm8, .sllq = .vpsllq_y_y_imm8, .muludq = .vpmuludq_y_y_ym256, .addq = .vpaddq_y_y_ym256 },
    }) |m| {
        out = out ++ &[_]Def{
            seq(m.name, &.{ D, D, D, U, U }, &.{
                step(m.srlq, &.{ w(1), r(3), lit(32) }),
                step(m.srlq, &.{ w(2), r(4), lit(32) }),
                step(m.muludq, &.{ w(1), r(1), r(4) }),
                step(m.muludq, &.{ w(2), r(2), r(3) }),
                step(m.addq, &.{ w(1), r(1), r(2) }),
                step(m.sllq, &.{ w(1), r(1), lit(32) }),
                step(m.muludq, &.{ w(2), r(3), r(4) }),
                step(m.addq, &.{ w(0), r(2), r(1) }),
            }, &.{ 3, 4 }),
        };
    }
    const VexShift = struct {
        prefix: []const u8,
        name: []const u8,
        mask: i64,
        mov_in: Id,
        broadcast: Id,
        and_id: Id,
        shl_imm: Id,
        lshr_imm: Id,
        ashr_imm: ?Id,
        shl_var: Id,
        lshr_var: Id,
        ashr_var: ?Id,
    };
    for ([_]VexShift{
        .{ .prefix = "vex_", .name = "i32x4", .mask = 31, .mov_in = .vmovd_x_rm32, .broadcast = .vpbroadcastd_x_x, .and_id = .vpand_x_x_xm128, .shl_imm = .vpslld_x_x_imm8, .lshr_imm = .vpsrld_x_x_imm8, .ashr_imm = .vpsrad_x_x_imm8, .shl_var = .vpsllvd_x_x_xm128, .lshr_var = .vpsrlvd_x_x_xm128, .ashr_var = .vpsravd_x_x_xm128 },
        .{ .prefix = "vex_", .name = "i64x2", .mask = 63, .mov_in = .vmovq_x_rm64, .broadcast = .vpbroadcastq_x_x, .and_id = .vpand_x_x_xm128, .shl_imm = .vpsllq_x_x_imm8, .lshr_imm = .vpsrlq_x_x_imm8, .ashr_imm = null, .shl_var = .vpsllvq_x_x_xm128, .lshr_var = .vpsrlvq_x_x_xm128, .ashr_var = null },
        .{ .prefix = "", .name = "i32x8", .mask = 31, .mov_in = .vmovd_x_rm32, .broadcast = .vpbroadcastd_y_x, .and_id = .vpand_y_y_ym256, .shl_imm = .vpslld_y_y_imm8, .lshr_imm = .vpsrld_y_y_imm8, .ashr_imm = .vpsrad_y_y_imm8, .shl_var = .vpsllvd_y_y_ym256, .lshr_var = .vpsrlvd_y_y_ym256, .ashr_var = .vpsravd_y_y_ym256 },
        .{ .prefix = "", .name = "i64x4", .mask = 63, .mov_in = .vmovq_x_rm64, .broadcast = .vpbroadcastq_y_x, .and_id = .vpand_y_y_ym256, .shl_imm = .vpsllq_y_y_imm8, .lshr_imm = .vpsrlq_y_y_imm8, .ashr_imm = null, .shl_var = .vpsllvq_y_y_ym256, .lshr_var = .vpsrlvq_y_y_ym256, .ashr_var = null },
    }) |s| {
        const p = s.prefix;
        const n = s.name;
        const ops_list = [_]struct { []const u8, Id, Id }{
            .{ "shl", s.shl_imm, s.shl_var },
            .{ "lshr", s.lshr_imm, s.lshr_var },
        };
        for (ops_list) |o| {
            out = out ++ &[_]Def{
                single(p ++ o[0] ++ "_imm_" ++ n, &.{ D, U }, step(o[1], &.{ w(0), r(1), param(0) }), &.{1}),
                seq(p ++ o[0] ++ "_" ++ n, &.{ D, D, D, U, U }, &.{
                    step(.mov_r32_imm32, &.{ w(1), lit(s.mask) }),
                    step(s.mov_in, &.{ w(2), r(1) }),
                    step(s.broadcast, &.{ w(2), r(2) }),
                    step(s.and_id, &.{ w(2), r(4), r(2) }),
                    step(o[2], &.{ w(0), r(3), r(2) }),
                }, &.{ 3, 4 }),
            };
        }
        if (s.ashr_imm) |ai| {
            const av = s.ashr_var.?;
            out = out ++ &[_]Def{
                single(p ++ "ashr_imm_" ++ n, &.{ D, U }, step(ai, &.{ w(0), r(1), param(0) }), &.{1}),
                seq(p ++ "ashr_" ++ n, &.{ D, D, D, U, U }, &.{
                    step(.mov_r32_imm32, &.{ w(1), lit(s.mask) }),
                    step(s.mov_in, &.{ w(2), r(1) }),
                    step(s.broadcast, &.{ w(2), r(2) }),
                    step(s.and_id, &.{ w(2), r(4), r(2) }),
                    step(av, &.{ w(0), r(3), r(2) }),
                }, &.{ 3, 4 }),
            };
        }
    }
    out = out ++ widenDefs("vex_", 128, .vex) ++ widenDefs("", 256, .vex) ++ narrowDefs("vex_", 128, .vex) ++ narrowDefs("", 256, .vex) ++ permuteDefs("", .vex) ++ blendDefs("vex_", .vex) ++ blendDefs("", .vex);
    return out;
}

const VectorFloatScalar = struct {
    name: []const u8,
    load: Id,
    store: Id,
    scale: u2,
    add: Id,
    sub: Id,
    mul: Id,
    div: Id,
    min: Id,
    max: Id,
    fma: Id,
    sqrt: Id,
    ucomi: Id,
    round: Id,
    convert: Id,
    from32: Id,
    from64: Id,
    to32: Id,
    to64: Id,
    into: Id,
    outof: Id,
    imm: Id,
    sign: i64,
};

fn vectorFloatScalarDefs(
    comptime prefix: []const u8,
    comptime list: [2]VectorFloatScalar,
    comptime move_id: Id,
    comptime movq_xr: Id,
    comptime movq_rx: Id,
    comptime xor_id: Id,
    comptime and_id: Id,
) []const Def {
    @setEvalBranchQuota(600_000);
    var out: []const Def = &.{
        single(prefix ++ "movq_xr", &.{ D, U }, step(movq_xr, &.{ w(0), r(1) }), &.{1}),
        single(prefix ++ "movq_rx", &.{ D, U }, step(movq_rx, &.{ w(0), r(1) }), &.{}),
        seq(prefix ++ "fselect", &.{ D, U, U, U }, &.{
            step(move_id, &.{ w(0), r(3) }),
            step(.cmp_rm64_imm8, &.{ r(1), lit(0) }),
            step(.jcc_rel8, &.{ .past, cc(.e) }),
            step(move_id, &.{ w(0), r(2) }),
        }, &.{ 2, 3 }),
        seq(prefix ++ "cmp_fselect", &.{ D, U, U, U, U }, &.{
            step(.cmp_r64_rm64, &.{ r(1), r(2) }),
            step(.jcc_rel8, &.{ .past, param(0) }),
            step(move_id, &.{ rw(4, 0), r(3) }),
        }, &.{ 2, 3 }),
        seq(prefix ++ "cmp_imm8_fselect", &.{ D, U, U, U }, &.{
            step(.cmp_rm64_imm8, &.{ r(1), param(1) }),
            step(.jcc_rel8, &.{ .past, param(0) }),
            step(move_id, &.{ rw(3, 0), r(2) }),
        }, &.{ 1, 2 }),
        seq(prefix ++ "cmp_imm32_fselect", &.{ D, U, U, U }, &.{
            step(.cmp_rm64_imm32, &.{ r(1), param(1) }),
            step(.jcc_rel8, &.{ .past, param(0) }),
            step(move_id, &.{ rw(3, 0), r(2) }),
        }, &.{ 1, 2 }),
        seq(prefix ++ "cmp32_fselect", &.{ D, U, U, U, U }, &.{
            step(.cmp_r32_rm32, &.{ r(1), r(2) }),
            step(.jcc_rel8, &.{ .past, param(0) }),
            step(move_id, &.{ rw(4, 0), r(3) }),
        }, &.{ 2, 3 }),
        seq(prefix ++ "cmp32_imm8_fselect", &.{ D, U, U, U }, &.{
            step(.cmp_rm32_imm8, &.{ r(1), param(1) }),
            step(.jcc_rel8, &.{ .past, param(0) }),
            step(move_id, &.{ rw(3, 0), r(2) }),
        }, &.{ 1, 2 }),
        seq(prefix ++ "cmp32_imm32_fselect", &.{ D, U, U, U }, &.{
            step(.cmp_rm32_imm32, &.{ r(1), param(1) }),
            step(.jcc_rel8, &.{ .past, param(0) }),
            step(move_id, &.{ rw(3, 0), r(2) }),
        }, &.{ 1, 2 }),
    };
    for (list) |f| {
        const n = f.name;
        const magnitude: i64 = if (f.sign == std.math.minInt(i64)) std.math.maxInt(i64) else f.sign - 1;
        out = out ++ &[_]Def{
            single(prefix ++ "fload_" ++ n, &.{D}, step(f.load, &.{ w(0), frame(0) }), &.{}),
            single(prefix ++ "fstore_" ++ n, &.{U}, step(f.store, &.{ frame(0), r(0) }), &.{}),
            single(prefix ++ "fload_idx_" ++ n, &.{ D, U }, step(f.load, &.{ w(0), frameIndexed(1, f.scale, 0) }), &.{}),
            single(prefix ++ "fstore_idx_" ++ n, &.{ U, U }, step(f.store, &.{ frameIndexed(1, f.scale, 0), r(0) }), &.{}),
            single(prefix ++ "mload_" ++ n, &.{ D, U }, step(f.load, &.{ w(0), base(1, 0) }), &.{}),
            single(prefix ++ "mstore_" ++ n, &.{ U, U }, step(f.store, &.{ base(1, 0), r(0) }), &.{}),
            single(prefix ++ "mload_idx_" ++ n, &.{ D, U, U }, step(f.load, &.{ w(0), indexed(1, 2, f.scale, 0) }), &.{}),
            single(prefix ++ "mstore_idx_" ++ n, &.{ U, U, U }, step(f.store, &.{ indexed(1, 2, f.scale, 0), r(0) }), &.{}),
            single(prefix ++ "mload_off_" ++ n, &.{ D, U, U }, step(f.load, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
            single(prefix ++ "mstore_off_" ++ n, &.{ U, U, U }, step(f.store, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
            single(prefix ++ "add_" ++ n, &.{ D, U, U }, step(f.add, &.{ w(0), r(1), r(2) }), &.{2}),
            single(prefix ++ "sub_" ++ n, &.{ D, U, U }, step(f.sub, &.{ w(0), r(1), r(2) }), &.{2}),
            single(prefix ++ "mul_" ++ n, &.{ D, U, U }, step(f.mul, &.{ w(0), r(1), r(2) }), &.{2}),
            single(prefix ++ "div_" ++ n, &.{ D, U, U }, step(f.div, &.{ w(0), r(1), r(2) }), &.{2}),
            single(prefix ++ "m_add_" ++ n, &.{ D, U, U }, step(f.add, &.{ w(0), r(1), base(2, 0) }), &.{}),
            single(prefix ++ "m_sub_" ++ n, &.{ D, U, U }, step(f.sub, &.{ w(0), r(1), base(2, 0) }), &.{}),
            single(prefix ++ "m_mul_" ++ n, &.{ D, U, U }, step(f.mul, &.{ w(0), r(1), base(2, 0) }), &.{}),
            single(prefix ++ "m_div_" ++ n, &.{ D, U, U }, step(f.div, &.{ w(0), r(1), base(2, 0) }), &.{}),
            single(prefix ++ "f_add_" ++ n, &.{ D, U }, step(f.add, &.{ w(0), r(1), frame(0) }), &.{}),
            single(prefix ++ "f_sub_" ++ n, &.{ D, U }, step(f.sub, &.{ w(0), r(1), frame(0) }), &.{}),
            single(prefix ++ "f_mul_" ++ n, &.{ D, U }, step(f.mul, &.{ w(0), r(1), frame(0) }), &.{}),
            single(prefix ++ "f_div_" ++ n, &.{ D, U }, step(f.div, &.{ w(0), r(1), frame(0) }), &.{}),
            single(prefix ++ "mi_add_" ++ n, &.{ D, U, U, U }, step(f.add, &.{ w(0), r(1), indexed(2, 3, f.scale, 0) }), &.{}),
            single(prefix ++ "mi_sub_" ++ n, &.{ D, U, U, U }, step(f.sub, &.{ w(0), r(1), indexed(2, 3, f.scale, 0) }), &.{}),
            single(prefix ++ "mi_mul_" ++ n, &.{ D, U, U, U }, step(f.mul, &.{ w(0), r(1), indexed(2, 3, f.scale, 0) }), &.{}),
            single(prefix ++ "mi_div_" ++ n, &.{ D, U, U, U }, step(f.div, &.{ w(0), r(1), indexed(2, 3, f.scale, 0) }), &.{}),
            single(prefix ++ "mo_add_" ++ n, &.{ D, U, U, U }, step(f.add, &.{ w(0), r(1), indexed(2, 3, 0, 0) }), &.{}),
            single(prefix ++ "mo_sub_" ++ n, &.{ D, U, U, U }, step(f.sub, &.{ w(0), r(1), indexed(2, 3, 0, 0) }), &.{}),
            single(prefix ++ "mo_mul_" ++ n, &.{ D, U, U, U }, step(f.mul, &.{ w(0), r(1), indexed(2, 3, 0, 0) }), &.{}),
            single(prefix ++ "mo_div_" ++ n, &.{ D, U, U, U }, step(f.div, &.{ w(0), r(1), indexed(2, 3, 0, 0) }), &.{}),
            single(prefix ++ "min_" ++ n, &.{ D, U, U }, step(f.min, &.{ w(0), r(1), r(2) }), &.{2}),
            single(prefix ++ "max_" ++ n, &.{ D, U, U }, step(f.max, &.{ w(0), r(1), r(2) }), &.{2}),
            single(prefix ++ "fma_" ++ n, &.{ D, U, U, U }, step(f.fma, &.{ rw(1, 0), r(2), r(3) }), &.{3}),
            single(prefix ++ "sqrt_" ++ n, &.{ D, U }, step(f.sqrt, &.{ w(0), r(1), r(1) }), &.{1}),
            single(prefix ++ "ffloor_" ++ n, &.{ D, U }, step(f.round, &.{ w(0), r(1), r(1), lit(9) }), &.{1}),
            single(prefix ++ "fceil_" ++ n, &.{ D, U }, step(f.round, &.{ w(0), r(1), r(1), lit(10) }), &.{1}),
            single(prefix ++ "ftrunc_" ++ n, &.{ D, U }, step(f.round, &.{ w(0), r(1), r(1), lit(11) }), &.{1}),
            single(prefix ++ "fnearest_" ++ n, &.{ D, U }, step(f.round, &.{ w(0), r(1), r(1), lit(8) }), &.{1}),
            single(prefix ++ "fconvert_" ++ n, &.{ D, U }, step(f.convert, &.{ w(0), r(1), r(1) }), &.{1}),
            seq(prefix ++ "sitofp32_" ++ n, &.{ D, U }, &.{
                step(xor_id, &.{ .{ .clear = 0 }, .{ .clear = 0 }, .{ .clear = 0 } }),
                step(f.from32, &.{ w(0), r(0), r(1) }),
            }, &.{}),
            seq(prefix ++ "sitofp64_" ++ n, &.{ D, U }, &.{
                step(xor_id, &.{ .{ .clear = 0 }, .{ .clear = 0 }, .{ .clear = 0 } }),
                step(f.from64, &.{ w(0), r(0), r(1) }),
            }, &.{}),
            seq(prefix ++ "uitofp32_" ++ n, &.{ D, D, U }, &.{
                step(.mov_r32_rm32, &.{ w(1), r(2) }),
                step(xor_id, &.{ .{ .clear = 0 }, .{ .clear = 0 }, .{ .clear = 0 } }),
                step(f.from64, &.{ w(0), r(0), r(1) }),
            }, &.{}),
            single(prefix ++ "fptosi32_" ++ n, &.{ D, U }, step(f.to32, &.{ w(0), r(1) }), &.{1}),
            single(prefix ++ "fptosi64_" ++ n, &.{ D, U }, step(f.to64, &.{ w(0), r(1) }), &.{1}),
            single(prefix ++ "bits_to_" ++ n, &.{ D, U }, step(f.into, &.{ w(0), r(1) }), &.{1}),
            single(prefix ++ "bits_of_" ++ n, &.{ D, U }, step(f.outof, &.{ w(0), r(1) }), &.{}),
            seq(prefix ++ "fconst_" ++ n, &.{ D, D }, &.{ step(f.imm, &.{ w(1), param(0) }), step(f.into, &.{ w(0), r(1) }) }, &.{}),
            seq(prefix ++ "fneg_" ++ n, &.{ D, D, U }, &.{
                step(f.imm, &.{ w(1), lit(f.sign) }),
                step(f.into, &.{ w(0), r(1) }),
                step(xor_id, &.{ w(0), r(0), r(2) }),
            }, &.{2}),
            seq(prefix ++ "fabs_" ++ n, &.{ D, D, U }, &.{
                step(f.imm, &.{ w(1), lit(magnitude) }),
                step(f.into, &.{ w(0), r(1) }),
                step(and_id, &.{ w(0), r(0), r(2) }),
            }, &.{2}),
            seq(prefix ++ "fcmp_" ++ n ++ "_set", &.{ D, U, U }, &[_]Step{step(f.ucomi, &.{ r(1), r(2) })} ++ setBitAt(0), &.{2}),
            seq(prefix ++ "fcmp_" ++ n ++ "_jcc", &.{ U, U }, &.{ step(f.ucomi, &.{ r(0), r(1) }), step(.jcc_rel32, &.{ target, param(0) }) }, &.{1}),
            seq(prefix ++ "fcmp_" ++ n ++ "_select", &.{ D, U, U, U, U }, &.{ step(f.ucomi, &.{ r(1), r(2) }), step(.cmovcc_r64_rm64, &.{ rw(4, 0), r(3), param(0) }) }, &.{ 2, 3 }),
            seq(prefix ++ "fcmp_" ++ n ++ "_fselect", &.{ D, U, U, U, U }, &.{
                step(f.ucomi, &.{ r(1), r(2) }),
                step(.jcc_rel8, &.{ .past, param(0) }),
                step(move_id, &.{ rw(4, 0), r(3) }),
            }, &.{3}),
            seq(prefix ++ "fcmp_" ++ n ++ "_oeq", &.{ D, D, U, U }, &.{
                step(f.ucomi, &.{ r(2), r(3) }),
                step(.setcc_rm8, &.{ w(0), cc(.e) }),
                step(.setcc_rm8, &.{ w(1), cc(.np) }),
                step(.and_r8_rm8, &.{ rw(0, 0), r(1) }),
                step(.movzx_r32_rm8, &.{ w(0), r(0) }),
            }, &.{3}),
            seq(prefix ++ "fcmp_" ++ n ++ "_une", &.{ D, D, U, U }, &.{
                step(f.ucomi, &.{ r(2), r(3) }),
                step(.setcc_rm8, &.{ w(0), cc(.ne) }),
                step(.setcc_rm8, &.{ w(1), cc(.p) }),
                step(.or_r8_rm8, &.{ rw(0, 0), r(1) }),
                step(.movzx_r32_rm8, &.{ w(0), r(0) }),
            }, &.{3}),
        };
    }
    return out;
}

fn vexFloatScalarDefs() []const Def {
    const list = [2]VectorFloatScalar{
        .{ .name = "f32", .load = .vmovss_x_m32, .store = .vmovss_m32_x, .scale = 2, .add = .vaddss_x_x_xm32, .sub = .vsubss_x_x_xm32, .mul = .vmulss_x_x_xm32, .div = .vdivss_x_x_xm32, .min = .vminss_x_x_xm32, .max = .vmaxss_x_x_xm32, .fma = .vfmadd213ss_x_x_xm32, .sqrt = .vsqrtss_x_x_xm32, .ucomi = .vucomiss_x_xm32, .round = .vroundss_x_x_xm32_imm8, .convert = .vcvtss2sd_x_x_xm32, .from32 = .vcvtsi2ss_x_x_rm32, .from64 = .vcvtsi2ss_x_x_rm64, .to32 = .vcvttss2si_r32_xm32, .to64 = .vcvttss2si_r64_xm32, .into = .vmovd_x_rm32, .outof = .vmovd_rm32_x, .imm = .mov_r32_imm32, .sign = 0x8000_0000 },
        .{ .name = "f64", .load = .vmovsd_x_m64, .store = .vmovsd_m64_x, .scale = 3, .add = .vaddsd_x_x_xm64, .sub = .vsubsd_x_x_xm64, .mul = .vmulsd_x_x_xm64, .div = .vdivsd_x_x_xm64, .min = .vminsd_x_x_xm64, .max = .vmaxsd_x_x_xm64, .fma = .vfmadd213sd_x_x_xm64, .sqrt = .vsqrtsd_x_x_xm64, .ucomi = .vucomisd_x_xm64, .round = .vroundsd_x_x_xm64_imm8, .convert = .vcvtsd2ss_x_x_xm64, .from32 = .vcvtsi2sd_x_x_rm32, .from64 = .vcvtsi2sd_x_x_rm64, .to32 = .vcvttsd2si_r32_xm64, .to64 = .vcvttsd2si_r64_xm64, .into = .vmovq_x_rm64, .outof = .vmovq_rm64_x, .imm = .mov_r64_imm64, .sign = std.math.minInt(i64) },
    };
    return vectorFloatScalarDefs("vex_", list, .vmovaps_x_xm128, .vmovq_x_rm64, .vmovq_rm64_x, .vpxor_x_x_xm128, .vpand_x_x_xm128);
}

fn evexFloatScalarDefs() []const Def {
    const list = [2]VectorFloatScalar{
        .{ .name = "f32", .load = .vmovss_x_m32_evex, .store = .vmovss_m32_x_evex, .scale = 2, .add = .vaddss_x_x_xm32_evex, .sub = .vsubss_x_x_xm32_evex, .mul = .vmulss_x_x_xm32_evex, .div = .vdivss_x_x_xm32_evex, .min = .vminss_x_x_xm32_evex, .max = .vmaxss_x_x_xm32_evex, .fma = .vfmadd213ss_x_x_xm32_evex, .sqrt = .vsqrtss_x_x_xm32_evex, .ucomi = .vucomiss_x_xm32_evex, .round = .vrndscaless_x_x_xm32_imm8_evex, .convert = .vcvtss2sd_x_x_xm32_evex, .from32 = .vcvtsi2ss_x_x_rm32_evex, .from64 = .vcvtsi2ss_x_x_rm64_evex, .to32 = .vcvttss2si_r32_xm32_evex, .to64 = .vcvttss2si_r64_xm32_evex, .into = .vmovd_x_rm32_evex, .outof = .vmovd_rm32_x_evex, .imm = .mov_r32_imm32, .sign = 0x8000_0000 },
        .{ .name = "f64", .load = .vmovsd_x_m64_evex, .store = .vmovsd_m64_x_evex, .scale = 3, .add = .vaddsd_x_x_xm64_evex, .sub = .vsubsd_x_x_xm64_evex, .mul = .vmulsd_x_x_xm64_evex, .div = .vdivsd_x_x_xm64_evex, .min = .vminsd_x_x_xm64_evex, .max = .vmaxsd_x_x_xm64_evex, .fma = .vfmadd213sd_x_x_xm64_evex, .sqrt = .vsqrtsd_x_x_xm64_evex, .ucomi = .vucomisd_x_xm64_evex, .round = .vrndscalesd_x_x_xm64_imm8_evex, .convert = .vcvtsd2ss_x_x_xm64_evex, .from32 = .vcvtsi2sd_x_x_rm32_evex, .from64 = .vcvtsi2sd_x_x_rm64_evex, .to32 = .vcvttsd2si_r32_xm64_evex, .to64 = .vcvttsd2si_r64_xm64_evex, .into = .vmovq_x_rm64_evex, .outof = .vmovq_rm64_x_evex, .imm = .mov_r64_imm64, .sign = std.math.minInt(i64) },
    };
    return vectorFloatScalarDefs("evex_", list, .vmovups_x_xm128_evex, .vmovq_x_rm64_evex, .vmovq_rm64_x_evex, .vpxord_x_x_xm128_evex, .vpandd_x_x_xm128_evex);
}

fn v4Defs() []const Def {
    @setEvalBranchQuota(1_500_000);
    var out: []const Def = evexFloatScalarDefs() ++ &[_]Def{
        single("kand", &.{ D, U, U }, step(.kandq_k_k_k, &.{ w(0), r(1), r(2) }), &.{}),
        single("kor", &.{ D, U, U }, step(.korq_k_k_k, &.{ w(0), r(1), r(2) }), &.{}),
        single("kxor", &.{ D, U, U }, step(.kxorq_k_k_k, &.{ w(0), r(1), r(2) }), &.{}),
        seq("ksplat", &.{ D, D, U }, &.{
            step(.mov_r32_rm32, &.{ w(1), r(2) }),
            step(.and_rm64_imm8, &.{ rw(1, 1), lit(1) }),
            step(.neg_rm64, &.{rw(1, 1)}),
            step(.kmovq_k_r64, &.{ w(0), r(1) }),
        }, &.{}),
        seq("kextract", &.{ D, U }, &.{
            step(.kmovq_r64_k, &.{ w(0), r(1) }),
            step(.shr_rm64_imm8, &.{ rw(0, 0), param(0) }),
            step(.and_rm64_imm8, &.{ rw(0, 0), lit(1) }),
        }, &.{}),
        seq("kinsert", &.{ D, D, D, D, U, U }, &.{
            step(.mov_r32_imm32, &.{ w(1), param(0) }),
            step(.mov_r32_imm32, &.{ w(2), lit(1) }),
            step(.shlx_r64_rm64_r64, &.{ w(2), r(2), r(1) }),
            step(.kmovq_r64_k, &.{ w(3), r(4) }),
            step(.andn_r64_r64_rm64, &.{ w(3), r(2), r(3) }),
            step(.mov_r32_imm32, &.{ w(2), lit(1) }),
            step(.and_r64_rm64, &.{ rw(2, 2), r(5) }),
            step(.shlx_r64_rm64_r64, &.{ w(2), r(2), r(1) }),
            step(.or_r64_rm64, &.{ rw(3, 3), r(2) }),
            step(.kmovq_k_r64, &.{ w(0), r(3) }),
        }, &.{}),
        single("evex_lanes", &.{ D, U }, step(.vpshufd_x_xm128_imm8_evex, &.{ w(0), r(1), param(0) }), &.{1}),
        shuffle("evex_shuffle_i128", .vpshufb_x_x_xm128_evex, 16),
        single("evex_extract_q_f128_y", &.{ D, U }, step(.vextractf32x4_xm128_y_imm8_evex, &.{ w(0), r(1), param(0) }), &.{1}),
        single("evex_extract_q_i128_y", &.{ D, U }, step(.vextracti32x4_xm128_y_imm8_evex, &.{ w(0), r(1), param(0) }), &.{1}),
        single("evex_extract_q_f128_z", &.{ D, U }, step(.vextractf32x4_xm128_z_imm8_evex, &.{ w(0), r(1), param(0) }), &.{1}),
        single("evex_extract_q_i128_z", &.{ D, U }, step(.vextracti32x4_xm128_z_imm8_evex, &.{ w(0), r(1), param(0) }), &.{1}),
        single("evex_insert_f32x4", &.{ D, U, U }, step(.vinsertps_x_x_x_imm8_evex, &.{ w(0), r(1), r(2), param(0) }), &.{ 1, 2 }),
        single("evex_shuf_f64x2", &.{ D, U, U }, step(.vshufpd_x_x_xm128_imm8_evex, &.{ w(0), r(1), r(2), param(0) }), &.{2}),
    };

    const EvexRawInt = struct { bits: []const u8, load: Id, store: Id, and_id: Id, or_id: Id, xor_id: Id, andn_id: Id, ternlog: Id };
    const raw_ints = [_]EvexRawInt{
        .{ .bits = "128", .load = .vmovdqu64_x_xm128_evex, .store = .vmovdqu64_m128_x_evex, .and_id = .vpandd_x_x_xm128_evex, .or_id = .vpord_x_x_xm128_evex, .xor_id = .vpxord_x_x_xm128_evex, .andn_id = .vpandnd_x_x_xm128_evex, .ternlog = .vpternlogd_x_x_xm128_imm8_evex },
        .{ .bits = "256", .load = .vmovdqu64_y_ym256_evex, .store = .vmovdqu64_m256_y_evex, .and_id = .vpandd_y_y_ym256_evex, .or_id = .vpord_y_y_ym256_evex, .xor_id = .vpxord_y_y_ym256_evex, .andn_id = .vpandnd_y_y_ym256_evex, .ternlog = .vpternlogd_y_y_ym256_imm8_evex },
        .{ .bits = "512", .load = .vmovdqu64_z_zm512_evex, .store = .vmovdqu64_m512_z_evex, .and_id = .vpandd_z_z_zm512_evex, .or_id = .vpord_z_z_zm512_evex, .xor_id = .vpxord_z_z_zm512_evex, .andn_id = .vpandnd_z_z_zm512_evex, .ternlog = .vpternlogd_z_z_zm512_imm8_evex },
    };
    for (raw_ints) |w_| {
        const b = w_.bits;
        out = out ++ &[_]Def{
            single("evex_fload_i" ++ b, &.{D}, step(w_.load, &.{ w(0), frame(0) }), &.{}),
            single("evex_fstore_i" ++ b, &.{U}, step(w_.store, &.{ frame(0), r(0) }), &.{}),
            single("evex_fload_idx_i" ++ b, &.{ D, U }, step(w_.load, &.{ w(0), frameIndexed(1, 0, 0) }), &.{}),
            single("evex_fstore_idx_i" ++ b, &.{ U, U }, step(w_.store, &.{ frameIndexed(1, 0, 0), r(0) }), &.{}),
            single("evex_mload_i" ++ b, &.{ D, U }, step(w_.load, &.{ w(0), base(1, 0) }), &.{}),
            single("evex_mstore_i" ++ b, &.{ U, U }, step(w_.store, &.{ base(1, 0), r(0) }), &.{}),
            single("evex_mload_idx_i" ++ b, &.{ D, U, U }, step(w_.load, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
            single("evex_mstore_idx_i" ++ b, &.{ U, U, U }, step(w_.store, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
            single("evex_and_i" ++ b, &.{ D, U, U }, step(w_.and_id, &.{ w(0), r(1), r(2) }), &.{2}),
            single("evex_or_i" ++ b, &.{ D, U, U }, step(w_.or_id, &.{ w(0), r(1), r(2) }), &.{2}),
            single("evex_xor_i" ++ b, &.{ D, U, U }, step(w_.xor_id, &.{ w(0), r(1), r(2) }), &.{2}),
            single("evex_andn_i" ++ b, &.{ D, U, U }, step(w_.andn_id, &.{ w(0), r(1), r(2) }), &.{2}),
            single("evex_ones_i" ++ b, &.{D}, step(w_.ternlog, &.{ .{ .clear = 0 }, .{ .clear = 0 }, .{ .clear = 0 }, lit(0xff) }), &.{0}),
            single("evex_zero_i" ++ b, &.{D}, step(w_.xor_id, &.{ .{ .clear = 0 }, .{ .clear = 0 }, .{ .clear = 0 } }), &.{0}),
        };
    }

    const EvexFloatVec = struct {
        name: []const u8,
        load: Id,
        store: Id,
        add: Id,
        sub: Id,
        mul: Id,
        div: Id,
        sqrt: Id,
        fma: Id,
        cmp: Id,
        blend: Id,
        splat: ?Id,
        quarters: u8,
        ext_q: ?Id,
        ins_q: ?Id,
        is_f64: bool,
    };
    const evex_floats = [_]EvexFloatVec{
        .{ .name = "f32x4", .load = .vmovups_x_xm128_evex, .store = .vmovups_m128_x_evex, .add = .vaddps_x_x_xm128_evex, .sub = .vsubps_x_x_xm128_evex, .mul = .vmulps_x_x_xm128_evex, .div = .vdivps_x_x_xm128_evex, .sqrt = .vsqrtps_x_xm128_evex, .fma = .vfmadd213ps_x_x_xm128_evex, .cmp = .vcmpps_k_x_xm128_imm8_evex, .blend = .vblendmps_x_k_x_xm128_evex, .splat = .vbroadcastss_x_x_evex, .quarters = 1, .ext_q = null, .ins_q = null, .is_f64 = false },
        .{ .name = "f64x2", .load = .vmovupd_x_xm128_evex, .store = .vmovupd_m128_x_evex, .add = .vaddpd_x_x_xm128_evex, .sub = .vsubpd_x_x_xm128_evex, .mul = .vmulpd_x_x_xm128_evex, .div = .vdivpd_x_x_xm128_evex, .sqrt = .vsqrtpd_x_xm128_evex, .fma = .vfmadd213pd_x_x_xm128_evex, .cmp = .vcmppd_k_x_xm128_imm8_evex, .blend = .vblendmpd_x_k_x_xm128_evex, .splat = null, .quarters = 1, .ext_q = null, .ins_q = null, .is_f64 = true },
        .{ .name = "f32x8", .load = .vmovups_y_ym256_evex, .store = .vmovups_m256_y_evex, .add = .vaddps_y_y_ym256_evex, .sub = .vsubps_y_y_ym256_evex, .mul = .vmulps_y_y_ym256_evex, .div = .vdivps_y_y_ym256_evex, .sqrt = .vsqrtps_y_ym256_evex, .fma = .vfmadd213ps_y_y_ym256_evex, .cmp = .vcmpps_k_y_ym256_imm8_evex, .blend = .vblendmps_y_k_y_ym256_evex, .splat = .vbroadcastss_y_x_evex, .quarters = 2, .ext_q = .vextractf32x4_xm128_y_imm8_evex, .ins_q = .vinsertf32x4_y_y_xm128_imm8_evex, .is_f64 = false },
        .{ .name = "f64x4", .load = .vmovupd_y_ym256_evex, .store = .vmovupd_m256_y_evex, .add = .vaddpd_y_y_ym256_evex, .sub = .vsubpd_y_y_ym256_evex, .mul = .vmulpd_y_y_ym256_evex, .div = .vdivpd_y_y_ym256_evex, .sqrt = .vsqrtpd_y_ym256_evex, .fma = .vfmadd213pd_y_y_ym256_evex, .cmp = .vcmppd_k_y_ym256_imm8_evex, .blend = .vblendmpd_y_k_y_ym256_evex, .splat = .vbroadcastsd_y_x_evex, .quarters = 2, .ext_q = .vextractf32x4_xm128_y_imm8_evex, .ins_q = .vinsertf32x4_y_y_xm128_imm8_evex, .is_f64 = true },
        .{ .name = "f32x16", .load = .vmovups_z_zm512_evex, .store = .vmovups_m512_z_evex, .add = .vaddps_z_z_zm512_evex, .sub = .vsubps_z_z_zm512_evex, .mul = .vmulps_z_z_zm512_evex, .div = .vdivps_z_z_zm512_evex, .sqrt = .vsqrtps_z_zm512_evex, .fma = .vfmadd213ps_z_z_zm512_evex, .cmp = .vcmpps_k_z_zm512_imm8_evex, .blend = .vblendmps_z_k_z_zm512_evex, .splat = .vbroadcastss_z_x_evex, .quarters = 4, .ext_q = .vextractf32x4_xm128_z_imm8_evex, .ins_q = .vinsertf32x4_z_z_xm128_imm8_evex, .is_f64 = false },
        .{ .name = "f64x8", .load = .vmovupd_z_zm512_evex, .store = .vmovupd_m512_z_evex, .add = .vaddpd_z_z_zm512_evex, .sub = .vsubpd_z_z_zm512_evex, .mul = .vmulpd_z_z_zm512_evex, .div = .vdivpd_z_z_zm512_evex, .sqrt = .vsqrtpd_z_zm512_evex, .fma = .vfmadd213pd_z_z_zm512_evex, .cmp = .vcmppd_k_z_zm512_imm8_evex, .blend = .vblendmpd_z_k_z_zm512_evex, .splat = .vbroadcastsd_z_x_evex, .quarters = 4, .ext_q = .vextractf32x4_xm128_z_imm8_evex, .ins_q = .vinsertf32x4_z_z_xm128_imm8_evex, .is_f64 = true },
    };
    for (evex_floats) |v| {
        const n = v.name;
        out = out ++ &[_]Def{
            single("evex_fload_" ++ n, &.{D}, step(v.load, &.{ w(0), frame(0) }), &.{}),
            single("evex_fstore_" ++ n, &.{U}, step(v.store, &.{ frame(0), r(0) }), &.{}),
            single("evex_fload_idx_" ++ n, &.{ D, U }, step(v.load, &.{ w(0), frameIndexed(1, 0, 0) }), &.{}),
            single("evex_fstore_idx_" ++ n, &.{ U, U }, step(v.store, &.{ frameIndexed(1, 0, 0), r(0) }), &.{}),
            single("evex_mload_" ++ n, &.{ D, U }, step(v.load, &.{ w(0), base(1, 0) }), &.{}),
            single("evex_mstore_" ++ n, &.{ U, U }, step(v.store, &.{ base(1, 0), r(0) }), &.{}),
            single("evex_mload_idx_" ++ n, &.{ D, U, U }, step(v.load, &.{ w(0), indexed(1, 2, 0, 0) }), &.{}),
            single("evex_mstore_idx_" ++ n, &.{ U, U, U }, step(v.store, &.{ indexed(1, 2, 0, 0), r(0) }), &.{}),
            single("evex_add_" ++ n, &.{ D, U, U }, step(v.add, &.{ w(0), r(1), r(2) }), &.{2}),
            single("evex_sub_" ++ n, &.{ D, U, U }, step(v.sub, &.{ w(0), r(1), r(2) }), &.{2}),
            single("evex_mul_" ++ n, &.{ D, U, U }, step(v.mul, &.{ w(0), r(1), r(2) }), &.{2}),
            single("evex_div_" ++ n, &.{ D, U, U }, step(v.div, &.{ w(0), r(1), r(2) }), &.{2}),
            single("evex_sqrt_" ++ n, &.{ D, U }, step(v.sqrt, &.{ w(0), r(1) }), &.{1}),
            single("evex_fma_" ++ n, &.{ D, U, U, U }, step(v.fma, &.{ rw(1, 0), r(2), r(3) }), &.{3}),
            single("evex_cmp_" ++ n, &.{ D, U, U }, step(v.cmp, &.{ w(0), r(1), r(2), param(0) }), &.{2}),
            single("evex_blend_" ++ n, &.{ D, U, U, U }, step(v.blend, &.{ w(0), r(1), r(2), r(3) }), &.{3}),
        };
        if (v.splat) |sp| out = out ++ &[_]Def{
            single("evex_splat_" ++ n, &.{ D, U }, step(sp, &.{ w(0), r(1) }), &.{1}),
        };
        if (v.quarters > 1) {
            for (0..v.quarters) |q| {
                const qs = std.fmt.comptimePrint("{d}", .{q});
                out = out ++ &[_]Def{
                    seq("evex_extract_" ++ n ++ "_q" ++ qs, &.{ D, U }, &.{
                        step(v.ext_q.?, &.{ w(0), r(1), lit(q) }),
                        step(.vpshufd_x_xm128_imm8_evex, &.{ w(0), r(0), param(0) }),
                    }, &.{1}),
                };
                if (!v.is_f64) {
                    out = out ++ &[_]Def{
                        seq("evex_insert_" ++ n ++ "_q" ++ qs, &.{ D, D, U, U }, &.{
                            step(v.ext_q.?, &.{ w(1), r(2), lit(q) }),
                            step(.vinsertps_x_x_x_imm8_evex, &.{ w(1), r(1), r(3), param(0) }),
                            step(v.ins_q.?, &.{ w(0), r(2), r(1), lit(q) }),
                        }, &.{ 2, 3 }),
                    };
                } else {
                    out = out ++ &[_]Def{
                        seq("evex_insert_" ++ n ++ "_lo_q" ++ qs, &.{ D, D, U, U }, &.{
                            step(v.ext_q.?, &.{ w(1), r(2), lit(q) }),
                            step(.vshufpd_x_x_xm128_imm8_evex, &.{ w(1), r(3), r(1), lit(2) }),
                            step(v.ins_q.?, &.{ w(0), r(2), r(1), lit(q) }),
                        }, &.{ 2, 3 }),
                        seq("evex_insert_" ++ n ++ "_hi_q" ++ qs, &.{ D, D, U, U }, &.{
                            step(v.ext_q.?, &.{ w(1), r(2), lit(q) }),
                            step(.vshufpd_x_x_xm128_imm8_evex, &.{ w(1), r(1), r(3), lit(0) }),
                            step(v.ins_q.?, &.{ w(0), r(2), r(1), lit(q) }),
                        }, &.{ 2, 3 }),
                    };
                }
            }
        }
    }

    const EvexIntVec = struct {
        name: []const u8,
        add: Id,
        sub: Id,
        mul: ?Id,
        scmp: Id,
        ucmp: Id,
        blend: Id,
        sext_m: Id,
        zero: Id,
        splat: Id,
        extract128: Id,
        insert128: Id,
        quarters: u8,
        ext_q: ?Id,
        ins_q: ?Id,
    };
    const evex_ints = [_]EvexIntVec{
        .{ .name = "i8x16", .add = .vpaddb_x_x_xm128_evex, .sub = .vpsubb_x_x_xm128_evex, .mul = null, .scmp = .vpcmpb_k_x_xm128_imm8_evex, .ucmp = .vpcmpub_k_x_xm128_imm8_evex, .blend = .vpblendmb_x_k_x_xm128_evex, .sext_m = .vpmovm2b_x_k_evex, .zero = .vpxord_x_x_xm128_evex, .splat = .vpbroadcastb_x_r32_evex, .extract128 = .vpextrb_r32_x_imm8_evex, .insert128 = .vpinsrb_x_x_r32_imm8_evex, .quarters = 1, .ext_q = null, .ins_q = null },
        .{ .name = "i16x8", .add = .vpaddw_x_x_xm128_evex, .sub = .vpsubw_x_x_xm128_evex, .mul = .vpmullw_x_x_xm128_evex, .scmp = .vpcmpw_k_x_xm128_imm8_evex, .ucmp = .vpcmpuw_k_x_xm128_imm8_evex, .blend = .vpblendmw_x_k_x_xm128_evex, .sext_m = .vpmovm2w_x_k_evex, .zero = .vpxord_x_x_xm128_evex, .splat = .vpbroadcastw_x_r32_evex, .extract128 = .vpextrw_r32_x_imm8_evex, .insert128 = .vpinsrw_x_x_r32_imm8_evex, .quarters = 1, .ext_q = null, .ins_q = null },
        .{ .name = "i32x4", .add = .vpaddd_x_x_xm128_evex, .sub = .vpsubd_x_x_xm128_evex, .mul = .vpmulld_x_x_xm128_evex, .scmp = .vpcmpd_k_x_xm128_imm8_evex, .ucmp = .vpcmpud_k_x_xm128_imm8_evex, .blend = .vpblendmd_x_k_x_xm128_evex, .sext_m = .vpmovm2d_x_k_evex, .zero = .vpxord_x_x_xm128_evex, .splat = .vpbroadcastd_x_r32_evex, .extract128 = .vpextrd_rm32_x_imm8_evex, .insert128 = .vpinsrd_x_x_rm32_imm8_evex, .quarters = 1, .ext_q = null, .ins_q = null },
        .{ .name = "i64x2", .add = .vpaddq_x_x_xm128_evex, .sub = .vpsubq_x_x_xm128_evex, .mul = .vpmullq_x_x_xm128_evex, .scmp = .vpcmpq_k_x_xm128_imm8_evex, .ucmp = .vpcmpuq_k_x_xm128_imm8_evex, .blend = .vpblendmq_x_k_x_xm128_evex, .sext_m = .vpmovm2q_x_k_evex, .zero = .vpxord_x_x_xm128_evex, .splat = .vpbroadcastq_x_r64_evex, .extract128 = .vpextrq_rm64_x_imm8_evex, .insert128 = .vpinsrq_x_x_rm64_imm8_evex, .quarters = 1, .ext_q = null, .ins_q = null },
        .{ .name = "i8x32", .add = .vpaddb_y_y_ym256_evex, .sub = .vpsubb_y_y_ym256_evex, .mul = null, .scmp = .vpcmpb_k_y_ym256_imm8_evex, .ucmp = .vpcmpub_k_y_ym256_imm8_evex, .blend = .vpblendmb_y_k_y_ym256_evex, .sext_m = .vpmovm2b_y_k_evex, .zero = .vpxord_y_y_ym256_evex, .splat = .vpbroadcastb_y_r32_evex, .extract128 = .vpextrb_r32_x_imm8_evex, .insert128 = .vpinsrb_x_x_r32_imm8_evex, .quarters = 2, .ext_q = .vextracti32x4_xm128_y_imm8_evex, .ins_q = .vinserti32x4_y_y_xm128_imm8_evex },
        .{ .name = "i16x16", .add = .vpaddw_y_y_ym256_evex, .sub = .vpsubw_y_y_ym256_evex, .mul = .vpmullw_y_y_ym256_evex, .scmp = .vpcmpw_k_y_ym256_imm8_evex, .ucmp = .vpcmpuw_k_y_ym256_imm8_evex, .blend = .vpblendmw_y_k_y_ym256_evex, .sext_m = .vpmovm2w_y_k_evex, .zero = .vpxord_y_y_ym256_evex, .splat = .vpbroadcastw_y_r32_evex, .extract128 = .vpextrw_r32_x_imm8_evex, .insert128 = .vpinsrw_x_x_r32_imm8_evex, .quarters = 2, .ext_q = .vextracti32x4_xm128_y_imm8_evex, .ins_q = .vinserti32x4_y_y_xm128_imm8_evex },
        .{ .name = "i32x8", .add = .vpaddd_y_y_ym256_evex, .sub = .vpsubd_y_y_ym256_evex, .mul = .vpmulld_y_y_ym256_evex, .scmp = .vpcmpd_k_y_ym256_imm8_evex, .ucmp = .vpcmpud_k_y_ym256_imm8_evex, .blend = .vpblendmd_y_k_y_ym256_evex, .sext_m = .vpmovm2d_y_k_evex, .zero = .vpxord_y_y_ym256_evex, .splat = .vpbroadcastd_y_r32_evex, .extract128 = .vpextrd_rm32_x_imm8_evex, .insert128 = .vpinsrd_x_x_rm32_imm8_evex, .quarters = 2, .ext_q = .vextracti32x4_xm128_y_imm8_evex, .ins_q = .vinserti32x4_y_y_xm128_imm8_evex },
        .{ .name = "i64x4", .add = .vpaddq_y_y_ym256_evex, .sub = .vpsubq_y_y_ym256_evex, .mul = .vpmullq_y_y_ym256_evex, .scmp = .vpcmpq_k_y_ym256_imm8_evex, .ucmp = .vpcmpuq_k_y_ym256_imm8_evex, .blend = .vpblendmq_y_k_y_ym256_evex, .sext_m = .vpmovm2q_y_k_evex, .zero = .vpxord_y_y_ym256_evex, .splat = .vpbroadcastq_y_r64_evex, .extract128 = .vpextrq_rm64_x_imm8_evex, .insert128 = .vpinsrq_x_x_rm64_imm8_evex, .quarters = 2, .ext_q = .vextracti32x4_xm128_y_imm8_evex, .ins_q = .vinserti32x4_y_y_xm128_imm8_evex },
        .{ .name = "i8x64", .add = .vpaddb_z_z_zm512_evex, .sub = .vpsubb_z_z_zm512_evex, .mul = null, .scmp = .vpcmpb_k_z_zm512_imm8_evex, .ucmp = .vpcmpub_k_z_zm512_imm8_evex, .blend = .vpblendmb_z_k_z_zm512_evex, .sext_m = .vpmovm2b_z_k_evex, .zero = .vpxord_z_z_zm512_evex, .splat = .vpbroadcastb_z_r32_evex, .extract128 = .vpextrb_r32_x_imm8_evex, .insert128 = .vpinsrb_x_x_r32_imm8_evex, .quarters = 4, .ext_q = .vextracti32x4_xm128_z_imm8_evex, .ins_q = .vinserti32x4_z_z_xm128_imm8_evex },
        .{ .name = "i16x32", .add = .vpaddw_z_z_zm512_evex, .sub = .vpsubw_z_z_zm512_evex, .mul = .vpmullw_z_z_zm512_evex, .scmp = .vpcmpw_k_z_zm512_imm8_evex, .ucmp = .vpcmpuw_k_z_zm512_imm8_evex, .blend = .vpblendmw_z_k_z_zm512_evex, .sext_m = .vpmovm2w_z_k_evex, .zero = .vpxord_z_z_zm512_evex, .splat = .vpbroadcastw_z_r32_evex, .extract128 = .vpextrw_r32_x_imm8_evex, .insert128 = .vpinsrw_x_x_r32_imm8_evex, .quarters = 4, .ext_q = .vextracti32x4_xm128_z_imm8_evex, .ins_q = .vinserti32x4_z_z_xm128_imm8_evex },
        .{ .name = "i32x16", .add = .vpaddd_z_z_zm512_evex, .sub = .vpsubd_z_z_zm512_evex, .mul = .vpmulld_z_z_zm512_evex, .scmp = .vpcmpd_k_z_zm512_imm8_evex, .ucmp = .vpcmpud_k_z_zm512_imm8_evex, .blend = .vpblendmd_z_k_z_zm512_evex, .sext_m = .vpmovm2d_z_k_evex, .zero = .vpxord_z_z_zm512_evex, .splat = .vpbroadcastd_z_r32_evex, .extract128 = .vpextrd_rm32_x_imm8_evex, .insert128 = .vpinsrd_x_x_rm32_imm8_evex, .quarters = 4, .ext_q = .vextracti32x4_xm128_z_imm8_evex, .ins_q = .vinserti32x4_z_z_xm128_imm8_evex },
        .{ .name = "i64x8", .add = .vpaddq_z_z_zm512_evex, .sub = .vpsubq_z_z_zm512_evex, .mul = .vpmullq_z_z_zm512_evex, .scmp = .vpcmpq_k_z_zm512_imm8_evex, .ucmp = .vpcmpuq_k_z_zm512_imm8_evex, .blend = .vpblendmq_z_k_z_zm512_evex, .sext_m = .vpmovm2q_z_k_evex, .zero = .vpxord_z_z_zm512_evex, .splat = .vpbroadcastq_z_r64_evex, .extract128 = .vpextrq_rm64_x_imm8_evex, .insert128 = .vpinsrq_x_x_rm64_imm8_evex, .quarters = 4, .ext_q = .vextracti32x4_xm128_z_imm8_evex, .ins_q = .vinserti32x4_z_z_xm128_imm8_evex },
    };
    for ([_]struct { []const u8, []const u8, []const u8 }{
        .{ "i8x16", "b", "x_x_xm128" }, .{ "i16x8", "w", "x_x_xm128" },
        .{ "i8x32", "b", "y_y_ym256" }, .{ "i16x16", "w", "y_y_ym256" },
        .{ "i8x64", "b", "z_z_zm512" }, .{ "i16x32", "w", "z_z_zm512" },
    }) |sv| {
        for ([_][2][]const u8{ .{ "uadd_sat", "vpaddus" }, .{ "sadd_sat", "vpadds" }, .{ "usub_sat", "vpsubus" }, .{ "ssub_sat", "vpsubs" } }) |o| out = out ++ &[_]Def{
            single("evex_" ++ o[0] ++ "_" ++ sv[0], &.{ D, U, U }, step(@field(Id, o[1] ++ sv[1] ++ "_" ++ sv[2] ++ "_evex"), &.{ w(0), r(1), r(2) }), &.{2}),
        };
    }
    for ([_]struct { []const u8, []const u8, []const u8 }{
        .{ "i8x16", "b", "x_x_xm128" }, .{ "i16x8", "w", "x_x_xm128" },  .{ "i32x4", "d", "x_x_xm128" },  .{ "i64x2", "q", "x_x_xm128" },
        .{ "i8x32", "b", "y_y_ym256" }, .{ "i16x16", "w", "y_y_ym256" }, .{ "i32x8", "d", "y_y_ym256" },  .{ "i64x4", "q", "y_y_ym256" },
        .{ "i8x64", "b", "z_z_zm512" }, .{ "i16x32", "w", "z_z_zm512" }, .{ "i32x16", "d", "z_z_zm512" }, .{ "i64x8", "q", "z_z_zm512" },
    }) |mv| {
        for ([_][2][]const u8{ .{ "smin", "vpmins" }, .{ "smax", "vpmaxs" }, .{ "umin", "vpminu" }, .{ "umax", "vpmaxu" } }) |o| out = out ++ &[_]Def{
            single("evex_" ++ o[0] ++ "_" ++ mv[0], &.{ D, U, U }, step(@field(Id, o[1] ++ mv[1] ++ "_" ++ mv[2] ++ "_evex"), &.{ w(0), r(1), r(2) }), &.{2}),
        };
    }
    for (evex_ints) |v| {
        const n = v.name;
        out = out ++ &[_]Def{
            single("evex_add_" ++ n, &.{ D, U, U }, step(v.add, &.{ w(0), r(1), r(2) }), &.{2}),
            single("evex_sub_" ++ n, &.{ D, U, U }, step(v.sub, &.{ w(0), r(1), r(2) }), &.{2}),
            single("evex_scmp_" ++ n, &.{ D, U, U }, step(v.scmp, &.{ w(0), r(1), r(2), param(0) }), &.{2}),
            single("evex_ucmp_" ++ n, &.{ D, U, U }, step(v.ucmp, &.{ w(0), r(1), r(2), param(0) }), &.{2}),
            single("evex_blend_" ++ n, &.{ D, U, U, U }, step(v.blend, &.{ w(0), r(1), r(2), r(3) }), &.{3}),
            single("evex_sext_" ++ n, &.{ D, U }, step(v.sext_m, &.{ w(0), r(1) }), &.{}),
            seq("evex_zext_" ++ n, &.{ D, D, U }, &.{
                step(v.zero, &.{ .{ .clear = 0 }, .{ .clear = 0 }, .{ .clear = 0 } }),
                step(v.sext_m, &.{ w(1), r(2) }),
                step(v.sub, &.{ w(0), r(0), r(1) }),
            }, &.{}),
            single("evex_splat_" ++ n, &.{ D, U }, step(v.splat, &.{ w(0), r(1) }), &.{1}),
        };
        if (v.mul) |m_id| out = out ++ &[_]Def{
            single("evex_mul_" ++ n, &.{ D, U, U }, step(m_id, &.{ w(0), r(1), r(2) }), &.{2}),
        };
        if (v.quarters == 1) {
            out = out ++ &[_]Def{
                single("evex_extract_" ++ n, &.{ D, U }, step(v.extract128, &.{ w(0), r(1), param(0) }), &.{1}),
                single("evex_insert_" ++ n, &.{ D, U, U }, step(v.insert128, &.{ w(0), r(1), r(2), param(0) }), &.{2}),
            };
        } else {
            for (0..v.quarters) |q| {
                const qs = std.fmt.comptimePrint("{d}", .{q});
                out = out ++ &[_]Def{
                    seq("evex_extract_" ++ n ++ "_q" ++ qs, &.{ D, D, U }, &.{
                        step(v.ext_q.?, &.{ w(1), r(2), lit(q) }),
                        step(v.extract128, &.{ w(0), r(1), param(0) }),
                    }, &.{2}),
                    seq("evex_insert_" ++ n ++ "_q" ++ qs, &.{ D, D, U, U }, &.{
                        step(v.ext_q.?, &.{ w(1), r(2), lit(q) }),
                        step(v.insert128, &.{ w(1), r(1), r(3), param(0) }),
                        step(v.ins_q.?, &.{ w(0), r(2), r(1), lit(q) }),
                    }, &.{ 2, 3 }),
                };
            }
        }
    }
    const EvexShift = struct {
        name: []const u8,
        mask: i64,
        broadcast: Id,
        and_id: Id,
        shl_imm: Id,
        lshr_imm: Id,
        ashr_imm: Id,
        shl_var: Id,
        lshr_var: Id,
        ashr_var: Id,
    };
    for ([_]EvexShift{
        .{ .name = "i32x4", .mask = 31, .broadcast = .vpbroadcastd_x_r32_evex, .and_id = .vpandd_x_x_xm128_evex, .shl_imm = .vpslld_x_xm128_imm8_evex, .lshr_imm = .vpsrld_x_xm128_imm8_evex, .ashr_imm = .vpsrad_x_xm128_imm8_evex, .shl_var = .vpsllvd_x_x_xm128_evex, .lshr_var = .vpsrlvd_x_x_xm128_evex, .ashr_var = .vpsravd_x_x_xm128_evex },
        .{ .name = "i64x2", .mask = 63, .broadcast = .vpbroadcastq_x_r64_evex, .and_id = .vpandq_x_x_xm128_evex, .shl_imm = .vpsllq_x_xm128_imm8_evex, .lshr_imm = .vpsrlq_x_xm128_imm8_evex, .ashr_imm = .vpsraq_x_xm128_imm8_evex, .shl_var = .vpsllvq_x_x_xm128_evex, .lshr_var = .vpsrlvq_x_x_xm128_evex, .ashr_var = .vpsravq_x_x_xm128_evex },
        .{ .name = "i32x8", .mask = 31, .broadcast = .vpbroadcastd_y_r32_evex, .and_id = .vpandd_y_y_ym256_evex, .shl_imm = .vpslld_y_ym256_imm8_evex, .lshr_imm = .vpsrld_y_ym256_imm8_evex, .ashr_imm = .vpsrad_y_ym256_imm8_evex, .shl_var = .vpsllvd_y_y_ym256_evex, .lshr_var = .vpsrlvd_y_y_ym256_evex, .ashr_var = .vpsravd_y_y_ym256_evex },
        .{ .name = "i64x4", .mask = 63, .broadcast = .vpbroadcastq_y_r64_evex, .and_id = .vpandq_y_y_ym256_evex, .shl_imm = .vpsllq_y_ym256_imm8_evex, .lshr_imm = .vpsrlq_y_ym256_imm8_evex, .ashr_imm = .vpsraq_y_ym256_imm8_evex, .shl_var = .vpsllvq_y_y_ym256_evex, .lshr_var = .vpsrlvq_y_y_ym256_evex, .ashr_var = .vpsravq_y_y_ym256_evex },
        .{ .name = "i32x16", .mask = 31, .broadcast = .vpbroadcastd_z_r32_evex, .and_id = .vpandd_z_z_zm512_evex, .shl_imm = .vpslld_z_zm512_imm8_evex, .lshr_imm = .vpsrld_z_zm512_imm8_evex, .ashr_imm = .vpsrad_z_zm512_imm8_evex, .shl_var = .vpsllvd_z_z_zm512_evex, .lshr_var = .vpsrlvd_z_z_zm512_evex, .ashr_var = .vpsravd_z_z_zm512_evex },
        .{ .name = "i64x8", .mask = 63, .broadcast = .vpbroadcastq_z_r64_evex, .and_id = .vpandq_z_z_zm512_evex, .shl_imm = .vpsllq_z_zm512_imm8_evex, .lshr_imm = .vpsrlq_z_zm512_imm8_evex, .ashr_imm = .vpsraq_z_zm512_imm8_evex, .shl_var = .vpsllvq_z_z_zm512_evex, .lshr_var = .vpsrlvq_z_z_zm512_evex, .ashr_var = .vpsravq_z_z_zm512_evex },
    }) |s| {
        const n = s.name;
        for ([_]struct { []const u8, Id, Id }{
            .{ "shl", s.shl_imm, s.shl_var },
            .{ "lshr", s.lshr_imm, s.lshr_var },
            .{ "ashr", s.ashr_imm, s.ashr_var },
        }) |o| {
            out = out ++ &[_]Def{
                single("evex_" ++ o[0] ++ "_imm_" ++ n, &.{ D, U }, step(o[1], &.{ w(0), r(1), param(0) }), &.{1}),
                seq("evex_" ++ o[0] ++ "_" ++ n, &.{ D, D, D, U, U }, &.{
                    step(.mov_r32_imm32, &.{ w(1), lit(s.mask) }),
                    step(s.broadcast, &.{ w(2), r(1) }),
                    step(s.and_id, &.{ w(2), r(4), r(2) }),
                    step(o[2], &.{ w(0), r(3), r(2) }),
                }, &.{ 3, 4 }),
            };
        }
    }
    return out;
}

pub const rax: u8 = 0;
pub const rdi: u8 = 7;
pub const r10: u8 = 10;
pub const r11: u8 = 11;
const jump_table_clobbers = [_]op_table.Reg{ .{ .class = spec.gpr, .index = r10 }, .{ .class = spec.gpr, .index = r11 } };

const thread_clobbers = blk: {
    var out: [17]op_table.Reg = undefined;
    out[0] = .{ .class = spec.gpr, .index = rdi };
    for (out[1..], 0..) |*clobbered, k| clobbered.* = .{ .class = spec.xmm, .index = k };
    break :blk out;
};

pub const thread_clobbers_v4 = blk: {
    var out: [40]op_table.Reg = undefined;
    out[0] = .{ .class = spec.gpr, .index = rdi };
    for (out[1..33], 0..) |*clobbered, k| clobbered.* = .{ .class = spec.xmm, .index = k };
    for (out[33..40], 1..) |*clobbered, k| clobbered.* = .{ .class = spec.mask, .index = k };
    break :blk out;
};

const thread_gd_clobbers = blk: {
    const gprs = [_]u8{ 1, 2, 6, 7, 8, 9, 10, 11 };
    var out: [gprs.len + 16]op_table.Reg = undefined;
    for (gprs, 0..) |reg_idx, k| out[k] = .{ .class = spec.gpr, .index = reg_idx };
    for (0..16) |k| out[gprs.len + k] = .{ .class = spec.xmm, .index = k };
    break :blk out;
};

pub const thread_gd_clobbers_v4 = blk: {
    const gprs = [_]u8{ 1, 2, 6, 7, 8, 9, 10, 11 };
    var out: [gprs.len + 32 + 7]op_table.Reg = undefined;
    for (gprs, 0..) |reg_idx, k| out[k] = .{ .class = spec.gpr, .index = reg_idx };
    for (0..32) |k| out[gprs.len + k] = .{ .class = spec.xmm, .index = k };
    for (1..8) |k| out[gprs.len + 32 + k - 1] = .{ .class = spec.mask, .index = k };
    break :blk out;
};

const pseudo = op_table.pseudo ++ [_]op_table.Pseudo{
    .{ .name = "reserve", .desc = .{} },
    .{ .name = "nop_imm32", .desc = .{} },
    .{ .name = "pause", .desc = .{} },
    .{ .name = "thread_call", .symbol = true, .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .constraint = .{ .fixed = rax }, .class = spec.gpr }}, .flags = .clobber, .clobbered = &thread_clobbers } },
    .{ .name = "thread_call_v4", .symbol = true, .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .constraint = .{ .fixed = rax }, .class = spec.gpr }}, .flags = .clobber, .clobbered = &thread_clobbers_v4 } },
    .{ .name = "thread_gd_call", .symbol = true, .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .constraint = .{ .fixed = rax }, .class = spec.gpr }}, .flags = .clobber, .clobbered = &thread_gd_clobbers } },
    .{ .name = "thread_gd_call_v4", .symbol = true, .desc = .{ .operands = &.{.{ .kind = .def, .pos = .late, .constraint = .{ .fixed = rax }, .class = spec.gpr }}, .flags = .clobber, .clobbered = &thread_gd_clobbers_v4 } },
    .{ .name = "cmp32_imm_jcc3", .desc = .{ .operands = &.{.{ .kind = .use, .pos = .early, .class = spec.gpr }}, .flags = .def, .terminator = true } },
    .{ .name = "jump_table", .desc = .{ .operands = &.{.{ .kind = .use, .pos = .late, .class = spec.gpr }}, .flags = .clobber, .clobbered = &jump_table_clobbers, .terminator = true } },
};

const table = op_table.Table(spec, &pseudo, defs);

pub const Op = table.Op;
pub const Width = table.Width;
pub const def = table.def;
pub const defRuntime = table.defRuntime;
pub const derived = table.derived;
pub const describe = table.describe;
pub const zero = table.zero;
pub const Described = spec.Described;
pub const params = table.params;
pub const range = table.range;
pub const admits = table.admits;
pub const unpack = table.unpack;
pub const unpackRuntime = table.unpackRuntime;
pub const pack = table.pack;
pub const inst = table.inst;
pub const terminate = table.terminate;

const wide_ops: [std.enums.values(Op).len]bool = blk: {
    @setEvalBranchQuota(5_000_000);
    var out: [std.enums.values(Op).len]bool = @splat(false);
    for (std.enums.values(Op)) |op| {
        const d = def(op) orelse continue;
        var wide = false;
        for (d.forms) |form| {
            const t = form.template;
            for (t.steps, 0..) |s, step_idx| {
                const e = spec.entry(s.id);
                if (e.encoding.length != .bits128) wide = true;
                for (s.args, e.operands, 0..) |arg, operand, k| {
                    if (arg == .past) {
                        if (operand.encoded != 8) @compileError(@tagName(s.id) ++ ": a branch past the rest of an op has a one-byte displacement");
                        const after = t.steps.len - step_idx - 1;
                        if (after * spec.max_bytes > std.math.maxInt(i8)) @compileError(@tagName(op) ++ ": the steps a branch passes over outrun its displacement");
                    }
                    const sym: ?isa.machine.Symbol = switch (arg) {
                        .imm => |v| if (v == .symbol) v.symbol else null,
                        .address => |a| if (a.disp == .symbol) a.disp.symbol else null,
                        else => null,
                    };
                    if (sym) |sy| _ = spec.relocation(s.id, k, sy, spec.max_bytes);
                }
            }
        }
        out[@backingInt(op)] = wide;
    }
    break :blk out;
};

pub fn usesWide(op: Op) bool {
    return wide_ops[@backingInt(op)];
}
