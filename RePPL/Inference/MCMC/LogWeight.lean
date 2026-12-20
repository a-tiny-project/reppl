module
import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Type.Glyph

import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import Probability.Analysis.Exponential
meta import RePPL.Inference.Core.Tactic.Options
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Signed-zero log-space nonnegative weight combinators

Represents a nonnegative real weight in `λCh` as `LogWeight := 𝔹 × ℝ`:
`(zeroed, logValue)` where `zeroed = true` denotes `0` and `zeroed = false`
denotes `exp logValue`. Shared by log-space MCMC kernels (`MCMC.CRP`) and
collapsed table marginalization (`Marginal.TableVMap`) without introducing
cross-peer import inversions. -/

set_option autoImplicit false
set_option reppl.derive.production true

namespace RePPL.Inference.MCMC.LogWeight

open RePPL RePPL.Ch Ch.Syntax Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open Probability Probability.QuasiBorel
open Probability.Real Probability.Real.Construction Probability.Analysis

private theorem pair_pure {context : Ctx} {a b : Ty} {left : Val context a} {right : Val context b}
    (hl : Core.Pure left) (hr : Core.Pure right) : Core.Pure (Phrase.pair left right) :=
  Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem fst_pure {context : Ctx} {a b : Ty} {val : Val context (.product a b)}
    (ha : a.total = true) (hb : b.total = true) (hp : Core.Pure val) :
    Core.Pure (Phrase.projectFirst val) :=
  Bool.and_eq_true_iff.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨hb, hp⟩⟩

private theorem snd_pure {context : Ctx} {a b : Ty} {val : Val context (.product a b)}
    (ha : a.total = true) (hb : b.total = true) (hp : Core.Pure val) :
    Core.Pure (Phrase.projectSecond val) :=
  Bool.and_eq_true_iff.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨hb, hp⟩⟩

private theorem ite_pure {context : Ctx} {ty : Ty} {c : Val context .bool}
    {t e : Val context ty} (hc : Core.Pure c) (ht : Core.Pure t) (he : Core.Pure e) :
    Core.Pure (Phrase.ite c t e) :=
  Bool.and_eq_true_iff.mpr ⟨hc, Bool.and_eq_true_iff.mpr ⟨ht, he⟩⟩

private theorem sumCases_pure {context : Ctx} {a b r : Ty} {s : Val context (.sum a b)}
    {l : Val (a :: context) r} {ri : Val (b :: context) r}
    (hs : Core.Pure s) (hl : Core.Pure l) (hr : Core.Pure ri) :
    Core.Pure (Phrase.valueSumCases s l ri) :=
  Bool.and_eq_true_iff.mpr ⟨hs, Bool.and_eq_true_iff.mpr ⟨hl, hr⟩⟩

private theorem weaken_pure {context : Ctx} {ty bound : Ty} {v : Val context ty}
    (hv : Core.Pure v) : Core.Pure (v.weaken bound) :=
  (Phrase.admitted_rename _ _).trans hv

/-- Log-space nonnegative weight: `(zeroed, logValue)` where `zeroed = true` represents `0`
and `zeroed = false` represents `exp logValue`. -/
abbrev LogWeight : Ty := ty% {zeroed : 𝔹, logValue : ℝ}

/-- Multiplicative identity `1` in log space. -/
@[reducible] def logWeightOne {context : Ctx} : Val context LogWeight :=
  ch% {zeroed := false, logValue := 0}

/-- Multiply a log-space weight by a finite nonnegative factor `w`. -/
@[reducible] def logWeightMul {context : Ctx} (lw : Val context LogWeight)
    (w : Val context (.real .nonneg)) : Val context LogWeight :=
  ch% match toPositive? (toReal w) with
    | none => (true, lw.logValue)
    | some factor => (lw.zeroed, lw.logValue + log factor)

/-- Decode a log-space weight `(zeroed, logValue)` back to `ℝ≥0`. -/
@[reducible] def logWeightDecode {context : Ctx} (lw : Val context LogWeight) :
    Val context (.real .nonneg) := ch% if lw.zeroed then 0 else toNNReal (exp lw.logValue : ℝ>0)

/-- Semantic decoding of a log-space weight into `NNReal`. -/
noncomputable def decodeLog (lw : (space LogWeight).Carrier) : NNReal :=
  cond lw.1 NNReal.zero (NNReal.ofReal (Analysis.exp lw.2.val))

theorem logWeightMul_safe {context : Ctx} {lw : Val context LogWeight}
    {w : Val context (.real .nonneg)}
    (lwSafe : Safe lw Measure.Set.univ) (wSafe : Safe w Measure.Set.univ) :
    Safe (logWeightMul lw w) Measure.Set.univ :=
  Safe.valueSumCases
    (Safe.unary _ (Safe.unary _ wSafe))
    (Safe.pair (Safe.bool true) (Safe.projectSecond (Safe.rename _ _ lwSafe)))
    (Safe.pair (Safe.projectFirst (Safe.rename _ _ lwSafe))
      (Safe.binary _ (Safe.projectSecond (Safe.rename _ _ lwSafe)) (Safe.unary _ (Safe.var _))))

theorem logWeightDecode_safe {context : Ctx} {lw : Val context LogWeight}
    (lwSafe : Safe lw Measure.Set.univ) :
    Safe (logWeightDecode lw) Measure.Set.univ :=
  Safe.ite (Safe.projectFirst lwSafe) (Safe.literal _ _)
    (Safe.unary _ (Safe.unary _ (Safe.projectSecond lwSafe)))

theorem logWeightMul_pure {context : Ctx} {lw : Val context LogWeight}
    {w : Val context (.real .nonneg)} (lwPure : Core.Pure lw) (wPure : Core.Pure w) :
    Core.Pure (logWeightMul lw w) :=
  sumCases_pure wPure
    (pair_pure rfl (snd_pure (a := .bool) (b := .real .all) rfl rfl (weaken_pure lwPure)))
    (pair_pure (fst_pure (a := .bool) (b := .real .all) rfl rfl (weaken_pure lwPure))
      (Bool.and_eq_true_iff.mpr
        ⟨snd_pure (a := .bool) (b := .real .all) rfl rfl (weaken_pure lwPure), rfl⟩))

theorem logWeightDecode_pure {context : Ctx} {lw : Val context LogWeight}
    (lwPure : Core.Pure lw) : Core.Pure (logWeightDecode lw) :=
  ite_pure (fst_pure (a := .bool) (b := .real .all) rfl rfl lwPure) rfl
    (snd_pure (a := .bool) (b := .real .all) rfl rfl lwPure)

/-- Multiply two log-space weights `(zeroed, logValue)`. -/
@[reducible] def logWeightCombine {context : Ctx} (left right : Val context LogWeight) :
    Val context LogWeight :=
  ch% (if left.zeroed then true else right.zeroed, left.logValue + right.logValue)

theorem logWeightCombine_safe {context : Ctx} {left right : Val context LogWeight}
    (leftSafe : Safe left Measure.Set.univ) (rightSafe : Safe right Measure.Set.univ) :
    Safe (logWeightCombine left right) Measure.Set.univ :=
  Safe.pair
    (Safe.ite (Safe.projectFirst leftSafe) (Safe.bool true) (Safe.projectFirst rightSafe))
    (Safe.binary _ (Safe.projectSecond leftSafe) (Safe.projectSecond rightSafe))

theorem logWeightCombine_pure {context : Ctx} {left right : Val context LogWeight}
    (leftPure : Core.Pure left) (rightPure : Core.Pure right) :
    Core.Pure (logWeightCombine left right) :=
  pair_pure
    (ite_pure (fst_pure (a := .bool) (b := .real .all) rfl rfl leftPure) rfl
      (fst_pure (a := .bool) (b := .real .all) rfl rfl rightPure))
    (Bool.and_eq_true_iff.mpr
      ⟨snd_pure (a := .bool) (b := .real .all) rfl rfl leftPure,
       snd_pure (a := .bool) (b := .real .all) rfl rfl rightPure⟩)

theorem logWeightCombine_apply {context : Ctx} (left right : Val context LogWeight)
    (leftSafe : Safe left Measure.Set.univ) (rightSafe : Safe right Measure.Set.univ)
    (input : (environment context).Carrier) :
    decodeLog (meaning (logWeightCombine left right)
        (logWeightCombine_safe leftSafe rightSafe) input) =
      NNReal.mul (decodeLog (meaning left leftSafe input))
        (decodeLog (meaning right rightSafe input)) := by
  rw [Safe.Rules.pair_apply _ _ (logWeightCombine_safe leftSafe rightSafe)
      (Safe.ite (Safe.projectFirst leftSafe) (Safe.bool true) (Safe.projectFirst rightSafe))
      (Safe.binary _ (Safe.projectSecond leftSafe) (Safe.projectSecond rightSafe)) input,
    Safe.Values.ite_apply _ _ _ _ (Safe.projectFirst leftSafe) (Safe.bool true)
      (Safe.projectFirst rightSafe),
    Safe.Rules.projectFirst_apply _ _ leftSafe, Safe.Rules.bool_apply,
    Safe.Rules.projectFirst_apply _ _ rightSafe,
    Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond leftSafe) (Safe.projectSecond rightSafe),
    Safe.Rules.projectSecond_apply _ _ leftSafe, Safe.Rules.projectSecond_apply _ _ rightSafe]
  unfold decodeLog
  cases hl : (meaning left leftSafe input).1
  · cases hr : (meaning right rightSafe input).1
    · simp only [Bool.cond_false]
      refine NNReal.ext ?_
      change NNReal.toReal (NNReal.ofReal (Analysis.exp
        (Dedekind.add (meaning left leftSafe input).2.val
          (meaning right rightSafe input).2.val))) = _
      rw [NNReal.toReal_ofReal (Analysis.exp_positive _).1, Analysis.exp_add,
        NNReal.toReal_mul, NNReal.toReal_ofReal (Analysis.exp_positive _).1,
        NNReal.toReal_ofReal (Analysis.exp_positive _).1]
    · simp only [Bool.cond_false, Bool.cond_true, NNReal.mul_zero]
  · simp only [Bool.cond_true, NNReal.zero_mul]

theorem decodeLog_one :
    decodeLog (false, Space.Values.literalPoint (place := .top) (.real .all) ⟨0, rfl⟩) =
      NNReal.one := by
  refine NNReal.ext ?_
  unfold decodeLog
  change NNReal.toReal (NNReal.ofReal (Analysis.exp (Dedekind.selection.ofRat 0))) = _
  rw [Dedekind.ofRat_zero, Analysis.exp_zero, NNReal.toReal_ofReal Dedekind.one_nonnegative,
    NNReal.toReal_one]

theorem logWeightMul_apply {context : Ctx} (lw : Val context LogWeight)
    (w : Val context (.real .nonneg))
    (lwSafe : Safe lw Measure.Set.univ) (wSafe : Safe w Measure.Set.univ)
    (input : (environment context).Carrier) :
    decodeLog (meaning (logWeightMul lw w) (logWeightMul_safe lwSafe wSafe) input) =
      NNReal.mul (decodeLog (meaning lw lwSafe input)) (meaning w wSafe input) := by
  have clsSafe : Safe (Phrase.unary (.classify .positive)
      (.unary (.widen (d := .nonneg) (e := .all) rfl) w)) Measure.Set.univ :=
    Safe.unary _ (Safe.unary _ wSafe)
  have leftSafe : Safe (Phrase.pair (.bool true) (.projectSecond (lw.weaken .unit)))
      Measure.Set.univ := Safe.pair (Safe.bool true) (Safe.projectSecond (Safe.rename _ _ lwSafe))
  have rightSafe : Safe (Phrase.pair (.projectFirst (lw.weaken (.real .positive)))
      (.binary (.add rfl) (.projectSecond (lw.weaken (.real .positive)))
        (.unary .log (.var .head)))) Measure.Set.univ :=
    Safe.pair (Safe.projectFirst (Safe.rename _ _ lwSafe))
      (Safe.binary _ (Safe.projectSecond (Safe.rename _ _ lwSafe)) (Safe.unary _ (Safe.var _)))
  rw [Safe.Values.valueSumCases_apply _ _ _ (logWeightMul_safe lwSafe wSafe) clsSafe
      leftSafe rightSafe input,
    Space.Operations.sumCases_apply,
    Safe.Values.unary_apply _ _ clsSafe (Safe.unary _ wSafe),
    Safe.Values.unary_apply _ _ (Safe.unary _ wSafe) wSafe]
  by_cases pos : Dedekind.lt Dedekind.zero (NNReal.toReal (meaning w wSafe input))
  · have classified : Space.Operations.unaryValue (.classify .positive)
        (Space.Operations.unaryValue (.widen (d := .nonneg) (e := .all) rfl)
          (meaning w wSafe input)) =
        Sum.inr ⟨NNReal.toReal (meaning w wSafe input), pos⟩ :=
      Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .positive) pos
    rw [classified]
    dsimp only
    rw [Safe.Rules.pair_apply _ _ rightSafe (Safe.projectFirst (Safe.weaken lwSafe))
        (Safe.binary _ (Safe.projectSecond (Safe.weaken lwSafe)) (Safe.unary _ (Safe.var _))),
      Safe.Rules.projectFirst_apply _ _ (Safe.weaken lwSafe),
      Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond (Safe.weaken lwSafe))
        (Safe.unary _ (Safe.var _)),
      Safe.Rules.projectSecond_apply _ _ (Safe.weaken lwSafe),
      Safe.Values.unary_apply _ _ (Safe.unary _ (Safe.var _)) (Safe.var _),
      Safe.Values.var_apply,
      Safe.Meaning.weaken (bound := .real .positive) lw lwSafe _ _ input]
    unfold decodeLog
    cases hz : (meaning lw lwSafe input).1
    · simp only [Bool.cond_false]
      refine NNReal.ext ?_
      change NNReal.toReal (NNReal.ofReal (Analysis.exp
        (Dedekind.add (meaning lw lwSafe input).2.val
          (Analysis.Logarithm.logIntegral (NNReal.toReal (meaning w wSafe input)))))) = _
      rw [NNReal.toReal_ofReal (Analysis.exp_positive _).1, Analysis.exp_add,
        Analysis.exp_log _ pos, NNReal.toReal_mul, NNReal.toReal_ofReal (Analysis.exp_positive _).1]
    · simp only [Bool.cond_true, NNReal.zero_mul]
  · have zeroW : meaning w wSafe input = NNReal.zero :=
      Classical.byContradiction fun ne =>
        pos ((NNReal.zero_lt_iff_ne_zero (meaning w wSafe input)).mpr ne)
    have classified : Space.Operations.unaryValue (.classify .positive)
        (Space.Operations.unaryValue (.widen (d := .nonneg) (e := .all) rfl)
          (meaning w wSafe input)) =
        Sum.inl () :=
      Ch.Carrier.Base.classify_of_not_holds (holds := Domain.Holds .positive) pos
    rw [classified]
    dsimp only
    rw [Safe.Rules.pair_apply _ _ leftSafe (Safe.bool true)
        (Safe.projectSecond (Safe.weaken lwSafe)),
      Safe.Rules.bool_apply, zeroW, NNReal.mul_zero]
    rfl

theorem logWeightDecode_apply {context : Ctx} (lw : Val context LogWeight)
    (lwSafe : Safe lw Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (logWeightDecode lw) (logWeightDecode_safe lwSafe) input =
      decodeLog (meaning lw lwSafe input) := by
  refine (Safe.Values.ite_apply _ _ _ (logWeightDecode_safe lwSafe)
    (Safe.projectFirst lwSafe) (Safe.literal _ _)
    (Safe.unary _ (Safe.unary _ (Safe.projectSecond lwSafe))) input).trans ?_
  rw [Safe.Rules.projectFirst_apply _ _ lwSafe, Safe.Rules.literal_apply,
    Safe.Values.unary_apply _ _ _ (Safe.unary _ (Safe.projectSecond lwSafe)),
    Safe.Values.unary_apply _ _ _ (Safe.projectSecond lwSafe),
    Safe.Rules.projectSecond_apply _ _ lwSafe]
  unfold decodeLog
  cases (meaning lw lwSafe input).1 with
  | true =>
      simp only [Bool.cond_true]
      exact NNReal.ofRat_zero
  | false =>
      simp only [Bool.cond_false]
      refine NNReal.ext ?_
      change Analysis.exp _ = NNReal.toReal (NNReal.ofReal (Analysis.exp _))
      exact (NNReal.toReal_ofReal (Analysis.exp_positive _).1).symm

end RePPL.Inference.MCMC.LogWeight

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
