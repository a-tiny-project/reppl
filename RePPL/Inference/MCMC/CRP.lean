module
public import RePPL.Ch.Syntax.Type.Glyph

public import RePPL.Ch.Meaning.Safe.Repeat
public import RePPL.Inference.MCMC.LogWeight
public import RePPL.Inference.MCMC.Invariant.Sweep
public import RePPL.Inference.MCMC.Sequence
public import RePPL.Distributions.PitmanYor.Finite
public import RePPL.Distributions.Stick.CanonicalSource
public import RePPL.Distributions.Stick.History
public import RePPL.Ch.Meaning.Retry.Kernel
public import RePPL.Ch.Surface.Derived.Bool
public import RePPL.Ch.Syntax.Type.WalkSimp
import RePPL.Ch.Syntax.EvalSimp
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

set_option autoImplicit false
set_option reppl.derive.production true

/-! # Collapsed Pitman–Yor and CRP Gibbs Rejuvenation

General checked collapsed Gibbs updates for Pitman–Yor and Chinese Restaurant
Process (CRP) partition posteriors, plus product-space conditional invariance
combinators for multi-sort Infinite Relational Models (IRMs).

Every site update (`crpSiteCode`) evaluates only the `K + 1` active+new cluster
slots of the deleted canonical partition `w = deleteCanon i z`, combines prior
seat factors with any pure log-space likelihood `logLik : Val (.list .nat :: context) LogWeight`
via `LogWeight.logWeightMul`, shifts log-weights by their maximum before calling
`Categorical.Runtime.Call.call`, and returns the canonicalized re-seating
`insertCanon i w a`. Full coordinate sweeps (`crpSweep`) fold `crpSiteCode`
over a runtime position list via `MCMC.Invariant.Sweep.sweepAt`, giving `O(1)`
AST size independent of item count.

Multi-sort IRMs lift single-sort sweeps onto product states via `invariantFst`
and `invariantSnd`, composed with `MCMC.Sequence.invariantThen` or
`invariantCycle`.
-/

namespace RePPL.Inference.MCMC.CRP

open RePPL RePPL.Ch Ch.Syntax Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open Probability Probability.QuasiBorel
open Probability.Real Probability.Real.Construction
open Probability.Measure
open Probability.Measure.Exchangeable
open Probability.Measure.Exchangeable.PitmanYor
open Probability.Measure.Kernel.Site
open RePPL.Distributions.PitmanYor
open RePPL.Distributions.Stick.CanonicalSource
open RePPL.Distributions.Categorical.Runtime
open RePPL.Inference.MCMC.LogWeight
open RePPL.Inference.MCMC.Invariant.Law

attribute [local implicit_reducible] Probability.QuasiBorel.Space.list
attribute [local instance] Classical.propDecidable

section PureHelpers

private theorem product_total {a b : Ty} (ha : a.total = true) (hb : b.total = true) :
    (Ty.product a b).total = true := by
  simp [Ty.total, ha, hb]

private theorem arrow_total {a b : Ty} (ha : a.total = true) (hb : b.total = true) :
    (Ty.arrow a b).total = true := by
  simp [Ty.total, ha, hb]

private theorem list_fields_total (element : Ty) (elementTotal : element.total = true) :
    (Ch.Syntax.List.Declaration.fields element).total = true := by
  show (true && ((element.total && true) && true)) = true
  rw [elementTotal]
  rfl

private theorem listTy_total (element : Ty) (elementTotal : element.total = true) :
    (Ty.list element).total = true :=
  list_fields_total element elementTotal

private theorem var_pure {context : Ctx} {a : Ty} (v : Var context a) (ha : a.total = true) :
    Core.Pure (Phrase.var v) := by
  simp [Core.Pure, Phrase.admitted, phrase_walk, ha]

private theorem weaken_pure {context : Ctx} {a b : Ty} {v : Val context a}
    (hv : Core.Pure v) : Core.Pure (v.weaken b) := by
  simpa [Core.Pure, Phrase.weaken] using (Phrase.admitted_rename v (Renaming.weaken b)).trans hv

private theorem pair_pure {context : Ctx} {a b : Ty} {x : Val context a} {y : Val context b}
    (hx : Core.Pure x) (hy : Core.Pure y) : Core.Pure (Phrase.pair x y) := by
  simp [Core.Pure, Phrase.admitted, phrase_walk, hx, hy]

private theorem fst_pure {context : Ctx} {a b : Ty} {v : Val context (.product a b)}
    (ha : a.total = true) (hb : b.total = true) (hv : Core.Pure v) :
    Core.Pure (Phrase.projectFirst v) := by
  simp [Core.Pure, Phrase.admitted, phrase_walk, ha, hb, hv]

private theorem snd_pure {context : Ctx} {a b : Ty} {v : Val context (.product a b)}
    (ha : a.total = true) (hb : b.total = true) (hv : Core.Pure v) :
    Core.Pure (Phrase.projectSecond v) := by
  simp [Core.Pure, Phrase.admitted, phrase_walk, ha, hb, hv]

private theorem ite_pure {context : Ctx} {a : Ty} {c : Val context .bool} {t f : Val context a}
    (hc : Core.Pure c) (ht : Core.Pure t) (hf : Core.Pure f) :
    Core.Pure (Phrase.ite c t f) := by
  simp [Core.Pure, Phrase.admitted, phrase_walk, hc, ht, hf]

private theorem lam_pure {context : Ctx} {a b : Ty} {body : Val (a :: context) b}
    (ha : a.total = true) (hb : b.total = true) (hbody : Core.Pure body) :
    Core.Pure (Phrase.lam body) := by
  simp [Core.Pure, Phrase.admitted, phrase_walk, ha, hb, hbody]

private theorem app_pure {context : Ctx} {a b : Ty}
    {f : Val context (.arrow a b)} {x : Val context a}
    (hf : Core.Pure f) (hx : Core.Pure x) : Core.Pure (Phrase.app f x) := by
  simp [Core.Pure, Phrase.admitted, phrase_walk, hf, hx]

private theorem binary_pure {context : Ctx} {a b c : Ty} {op : BinaryOp a b c}
    {x : Val context a} {y : Val context b}
    (hx : Core.Pure x) (hy : Core.Pure y) : Core.Pure (Phrase.binary op x y) := by
  simp [Core.Pure, Phrase.admitted, phrase_walk, hx, hy]

private theorem unary_pure {context : Ctx} {a b : Ty} {op : UnaryOp a b}
    {x : Val context a} (hx : Core.Pure x) : Core.Pure (Phrase.unary op x) := by
  simp [Core.Pure, Phrase.admitted, phrase_walk, hx]

private theorem foldValue_pure_of {context : Ctx} {elem res : Ty}
    {step : Val context (.arrow elem (.arrow res res))}
    {init : Val context res} {xs : Val context (.list elem)}
    (hstep : Core.Pure step) (hinit : Core.Pure init) (hxs : Core.Pure xs) :
    Core.Pure (Phrase.listFold step init xs) :=
  (Ch.Surface.Derived.List.foldValue_pure_iff step init xs).mpr ⟨hstep, hinit, hxs⟩

private theorem consValue_pure_of {context : Ctx} {elem : Ty}
    {hd : Val context elem} {tl : Val context (.list elem)}
    (hhd : Core.Pure hd) (htl : Core.Pure tl) :
    Core.Pure (Phrase.listCons hd tl) :=
  (Ch.Surface.Derived.List.consValue_pure_iff hd tl).mpr ⟨hhd, htl⟩

private theorem nilValue_pure_of {context : Ctx} {elem : Ty} (he : elem.total = true) :
    Core.Pure (Phrase.listNil : Val context (.list elem)) :=
  Ch.Surface.Derived.List.nilValue_pure (context := context) (element := elem) he

private theorem listNat_total : (Ty.list .nat).total = true := listTy_total .nat rfl
private theorem logWeight_total : LogWeight.total = true := product_total rfl rfl
private theorem listLogWeight_total : (Ty.list LogWeight).total = true :=
  listTy_total LogWeight logWeight_total
private theorem listNonneg_total : (Ty.list (.real .nonneg)).total = true :=
  listTy_total (.real .nonneg) rfl

private theorem weaken_safe {context : Ctx} {elem : Ty} {v : Val context elem} (bound : Ty)
    (hs : Safe v Measure.Set.univ) : Safe (v.weaken bound) Measure.Set.univ :=
  Safe.rename v (Renaming.weaken bound) hs

private theorem weaken_apply {context : Ctx} {elem : Ty} (v : Val context elem)
    (hs : Safe v Measure.Set.univ) (input : (environment context).Carrier) {bound : Ty}
    (pt : (space bound).Carrier) :
    meaning (v.weaken bound) (weaken_safe bound hs) (pt, input) = meaning v hs input :=
  rename_at v hs (Renaming.weaken bound) (weaken_safe bound hs) (pt, input) input (fun _ => rfl)

end PureHelpers

section LogCategorical

/-- Maximum active log-weight in a runtime `List LogWeight`, defaulting to `0`. -/
@[reducible] def maxLogCode {context : Ctx} (logs : Val context (.list LogWeight)) :
    Val context (.real .all) :=
  ch% (foldr (fun (weight : LogWeight) (best : LogWeight) =>
      if weight.zeroed then best
      else if best.zeroed then (false, weight.logValue)
      else (false, if best.logValue < weight.logValue then weight.logValue else best.logValue))
    {zeroed := true, logValue := 0} logs).logValue

theorem maxLogCode_safe {context : Ctx} {logs : Val context (.list LogWeight)}
    (logsSafe : Safe logs Measure.Set.univ) : Safe (maxLogCode logs) Measure.Set.univ :=
  Safe.projectSecond
    (Safe.listFold
      (Safe.lam (Safe.lam
        (Safe.ite (Safe.projectFirst (Safe.var _))
          (Safe.var _)
          (Safe.ite (Safe.projectFirst (Safe.var _))
            (Safe.pair (Safe.bool false) (Safe.projectSecond (Safe.var _)))
            (Safe.pair (Safe.bool false)
              (Safe.ite (Safe.binary _ (Safe.projectSecond (Safe.var _))
                  (Safe.projectSecond (Safe.var _)))
                (Safe.projectSecond (Safe.var _))
                (Safe.projectSecond (Safe.var _))))))))
      (Safe.pair (Safe.bool true) (Safe.literal _ _))
      logsSafe)

theorem maxLogCode_pure {context : Ctx} {logs : Val context (.list LogWeight)}
    (logsPure : Core.Pure logs) : Core.Pure (maxLogCode logs) :=
  snd_pure (a := .bool) (b := .real .all) rfl rfl
    (foldValue_pure_of
      (lam_pure logWeight_total (arrow_total logWeight_total logWeight_total)
        (lam_pure logWeight_total logWeight_total
          (ite_pure (fst_pure rfl rfl (var_pure _ logWeight_total))
            (var_pure _ logWeight_total)
            (ite_pure (fst_pure rfl rfl (var_pure _ logWeight_total))
              (pair_pure rfl (snd_pure rfl rfl (var_pure _ logWeight_total)))
              (pair_pure rfl
                (ite_pure
                  (binary_pure (snd_pure rfl rfl (var_pure _ logWeight_total))
                    (snd_pure rfl rfl (var_pure _ logWeight_total)))
                  (snd_pure rfl rfl (var_pure _ logWeight_total))
                  (snd_pure rfl rfl (var_pure _ logWeight_total))))))))
      (pair_pure rfl rfl) logsPure)

@[reducible] def shiftLogStep {context : Ctx} :
    (context, ℝ, LogWeight, List ℝ≥0) ⊢ List ℝ≥0 :=
  ch% peak, weight, rest ⊢
    (if weight.zeroed then 0 else toNNReal (exp (weight.logValue - peak) : ℝ>0)) :: rest

/-- Exponentiate a `List LogWeight` shifted by `-maxLog` into nonnegative weights. -/
@[reducible] def shiftLogWeightsCode {context : Ctx} (logs : Val context (.list LogWeight)) :
    Val context (.list (.real .nonneg)) :=
  ch%
    let peak := maxLogCode logs
    foldr (fun weight rest => shiftLogStep) [] logs

theorem shiftLogWeightsCode_safe {context : Ctx} {logs : Val context (.list LogWeight)}
    (logsSafe : Safe logs Measure.Set.univ) :
    Safe (shiftLogWeightsCode logs) Measure.Set.univ :=
  Safe.app
    (Safe.lam
      (Safe.listFold
        (Safe.lam (Safe.lam
          (Safe.listCons
            (Safe.ite (Safe.projectFirst (Safe.var _))
              (Safe.literal _ _)
              (Safe.unary _ (Safe.unary _ (Safe.binary _
                (Safe.projectSecond (Safe.var _)) (Safe.var _)))))
            (Safe.var _))))
        Safe.listNil
        (weaken_safe _ logsSafe)))
    (maxLogCode_safe logsSafe)

theorem shiftLogWeightsCode_pure {context : Ctx} {logs : Val context (.list LogWeight)}
    (logsPure : Core.Pure logs) : Core.Pure (shiftLogWeightsCode logs) :=
  app_pure
    (lam_pure rfl listNonneg_total
      (foldValue_pure_of
        (lam_pure logWeight_total (arrow_total listNonneg_total listNonneg_total)
          (lam_pure listNonneg_total listNonneg_total
            (consValue_pure_of
              (ite_pure (fst_pure rfl rfl (var_pure _ logWeight_total))
                rfl
                (unary_pure (unary_pure
                  (binary_pure (snd_pure rfl rfl (var_pure _ logWeight_total)) (var_pure _ rfl)))))
              (var_pure _ listNonneg_total))))
        (nilValue_pure_of rfl)
        (weaken_pure logsPure)))
    (maxLogCode_pure logsPure)

private theorem shifted_entry_eq (m : Dedekind.selection.Carrier)
    (lw : (space LogWeight).Carrier) :
    cond lw.1 NNReal.zero (NNReal.ofReal (Analysis.exp (Dedekind.sub lw.2.val m))) =
      NNReal.mul (NNReal.ofReal (Analysis.exp (Dedekind.neg m))) (decodeLog lw) := by
  unfold decodeLog
  cases lw.1 with
  | true => exact (NNReal.mul_zero _).symm
  | false =>
      refine NNReal.ext ?_
      rw [Bool.cond_false, Bool.cond_false, NNReal.toReal_mul,
        NNReal.toReal_ofReal (Analysis.exp_positive _).1,
        NNReal.toReal_ofReal (Analysis.exp_positive _).1,
        NNReal.toReal_ofReal (Analysis.exp_positive _).1,
        Dedekind.sub_eq_add_neg, Analysis.exp_add, Dedekind.mul_comm]

theorem shiftLogWeightsCode_apply {context : Ctx} (logs : Val context (.list LogWeight))
    (logsSafe : Safe logs Measure.Set.univ) (input : (environment context).Carrier) :
    let m := (meaning (maxLogCode logs) (maxLogCode_safe logsSafe) input).val
    let factor := NNReal.ofReal (Analysis.exp (Dedekind.neg m))
    FirstOrder.List.decode
        (meaning (shiftLogWeightsCode logs) (shiftLogWeightsCode_safe logsSafe) input) =
      (FirstOrder.List.decode (meaning logs logsSafe input)).map
        (fun lw => NNReal.mul factor (decodeLog lw)) := by
  let mVal := meaning (maxLogCode logs) (maxLogCode_safe logsSafe) input
  let cell := shiftLogStep (context := context)
  have cellSafe : Safe cell Measure.Set.univ :=
    Safe.listCons
      (Safe.ite (Safe.projectFirst (Safe.var _))
        (Safe.literal _ _)
        (Safe.unary _ (Safe.unary _ (Safe.binary _
          (Safe.projectSecond (Safe.var _)) (Safe.var _)))))
      (Safe.var _)
  have bodySafe : Safe (.listFold (.lam (.lam cell)) .listNil (logs.weaken (.real .all)))
      Measure.Set.univ :=
    Safe.listFold (Safe.lam (Safe.lam cellSafe)) Safe.listNil (weaken_safe _ logsSafe)
  rw [Safe.Values.app_apply _ _ (shiftLogWeightsCode_safe logsSafe) (Safe.lam bodySafe)
      (maxLogCode_safe logsSafe) input,
    Safe.Values.lam_apply _ (Safe.lam bodySafe) bodySafe input mVal,
    Safe.Values.listFold_apply _ _ _ bodySafe (Safe.lam (Safe.lam cellSafe)) Safe.listNil
      (weaken_safe _ logsSafe) (mVal, input),
    Safe.Rules.listNil_apply, weaken_apply logs logsSafe input mVal]
  have hStep : ∀ (lw : (space LogWeight).Carrier)
      (rest : (space (.list (.real .nonneg))).Carrier),
      meaning (.lam (.lam cell)) (Safe.lam (Safe.lam cellSafe)) (mVal, input) lw rest =
        FirstOrder.List.encode (element := .real .nonneg)
          (NNReal.mul (NNReal.ofReal (Analysis.exp (Dedekind.neg mVal.val))) (decodeLog lw) ::
            FirstOrder.List.decode rest) := by
    intro lw rest
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam cellSafe)) (Safe.lam cellSafe),
      Safe.Values.lam_apply _ (Safe.lam cellSafe) cellSafe,
      Safe.Rules.listCons_apply _ _ cellSafe
        (Safe.ite (Safe.projectFirst (Safe.var _)) (Safe.literal _ _)
          (Safe.unary _ (Safe.unary _ (Safe.binary _
            (Safe.projectSecond (Safe.var _)) (Safe.var _)))))
        (Safe.var _),
      Safe.Values.ite_apply _ _ _ _ (Safe.projectFirst (Safe.var _)) (Safe.literal _ _)
        (Safe.unary _ (Safe.unary _ (Safe.binary _
          (Safe.projectSecond (Safe.var _)) (Safe.var _)))),
      Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.literal_apply,
      Safe.Values.unary_apply _ _ _ (Safe.unary _ (Safe.binary _
        (Safe.projectSecond (Safe.var _)) (Safe.var _))),
      Safe.Values.unary_apply _ _ _ (Safe.binary _
        (Safe.projectSecond (Safe.var _)) (Safe.var _)),
      Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond (Safe.var _)) (Safe.var _),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply]
    have hZero : Space.Values.literalPoint (place := .top) (.real .nonneg) ⟨0, by decide⟩ =
        NNReal.zero := NNReal.ext Dedekind.ofRat_zero
    have hExp : Space.Operations.unaryValue (.widen (d := .positive) (e := .nonneg) rfl)
        (Space.Operations.unaryValue .exp
          (Space.Operations.binaryValue .sub (lw.2, mVal))) =
        NNReal.ofReal (Analysis.exp (Dedekind.sub lw.2.val mVal.val)) :=
      NNReal.ext (NNReal.toReal_ofReal (Analysis.exp_positive _).1).symm
    change FirstOrder.List.encode (element := .real .nonneg)
      (cond lw.1 (Space.Values.literalPoint (place := .top) (.real .nonneg) ⟨0, by decide⟩)
        (Space.Operations.unaryValue (.widen (d := .positive) (e := .nonneg) rfl)
          (Space.Operations.unaryValue .exp
            (Space.Operations.binaryValue .sub (lw.2, mVal)))) ::
        FirstOrder.List.decode rest) = _
    rw [hZero, hExp, shifted_entry_eq]
  generalize FirstOrder.List.decode (meaning logs logsSafe input) = entries
  induction entries with
  | nil => simp [FirstOrder.List.decode_encode]
  | cons lw rest ih =>
      rw [List.foldr_cons, hStep, FirstOrder.List.decode_encode, ih]
      rfl

private theorem exp_nnreal_ne_zero (x : Dedekind.selection.Carrier) :
    NNReal.ofReal (Analysis.exp x) ≠ NNReal.zero := by
  intro h
  have hPos := Analysis.exp_positive x
  have hEq : Analysis.exp x = Dedekind.zero := by
    have := congrArg NNReal.toReal h
    rw [NNReal.toReal_ofReal hPos.1, NNReal.toReal_zero] at this
    exact this
  exact hPos.2 (hEq ▸ Dedekind.le_refl _)

private theorem listSum_map_scale (factor : NNReal) (ws : List NNReal) :
    Code.total (ws.map (NNReal.mul factor)) = NNReal.mul factor (Code.total ws) := by
  induction ws with
  | nil => exact (NNReal.mul_zero factor).symm
  | cons w rest ih =>
      show NNReal.add (NNReal.mul factor w) (Code.total (rest.map (NNReal.mul factor))) =
        NNReal.mul factor (NNReal.add w (Code.total rest))
      rw [ih, NNReal.mul_add]

private theorem mul_eq_zero_of_left_ne_zero {a b : NNReal} (ha : a ≠ NNReal.zero)
    (hab : NNReal.mul a b = NNReal.zero) : b = NNReal.zero := by
  by_cases hb : b = NNReal.zero
  · exact hb
  · exfalso
    have haPos : Dedekind.lt Dedekind.zero a.toReal := by
      simpa only [NNReal.lt, NNReal.le, NNReal.toReal_zero, Dedekind.lt] using
        (NNReal.zero_lt_iff_ne_zero a).mpr ha
    have hbPos : Dedekind.lt Dedekind.zero b.toReal := by
      simpa only [NNReal.lt, NNReal.le, NNReal.toReal_zero, Dedekind.lt] using
        (NNReal.zero_lt_iff_ne_zero b).mpr hb
    have hProd := Dedekind.mul_positive haPos hbPos
    have hEq : Dedekind.mul a.toReal b.toReal = Dedekind.zero := by
      have := congrArg NNReal.toReal hab
      rw [NNReal.toReal_mul, NNReal.toReal_zero] at this
      exact this
    exact hProd.2 (hEq ▸ Dedekind.le_refl _)

/-- Scaling a runtime categorical weight list by any positive factor preserves its law. -/
@[trust_claim] theorem runtime_law_scale {factor : NNReal} (nonzero : factor ≠ NNReal.zero)
    (ws : List NNReal) :
    Code.law (ws.map (NNReal.mul factor)) = Code.law ws := by
  cases ws with
  | nil => rfl
  | cons w rest =>
      unfold Code.law
      have hNe1 : (w :: rest).map (NNReal.mul factor) ≠ [] := by simp
      have hNe2 : w :: rest ≠ [] := List.cons_ne_nil _ _
      rw [ite_eq_right hNe1, ite_eq_right hNe2, List.length_map]
      by_cases hZero : Code.total (w :: rest) = NNReal.zero
      · have hZero' : Code.total ((w :: rest).map (NNReal.mul factor)) = NNReal.zero := by
          rw [listSum_map_scale, hZero, NNReal.mul_zero]
        have hRead : Code.readAt ((w :: rest).map (NNReal.mul factor)) = Code.readAt (w :: rest) := by
          funext a
          unfold Code.readAt
          rw [ite_eq_left hZero', ite_eq_left hZero]
        rw [hRead]
      · have hNe' : Code.total ((w :: rest).map (NNReal.mul factor)) ≠ NNReal.zero := by
          intro h
          rw [listSum_map_scale] at h
          exact hZero (mul_eq_zero_of_left_ne_zero nonzero h)
        have hRead : Code.readAt ((w :: rest).map (NNReal.mul factor)) =
            fun a => NNReal.mul factor (Code.readAt (w :: rest) a) := by
          funext a
          unfold Code.readAt
          rw [ite_eq_right hNe', ite_eq_right hZero,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases (w :: rest)[a]? with
          | none => exact (NNReal.mul_zero factor).symm
          | some x => rfl
        rw [hRead]
        exact Analysis.categorical_scale _ nonzero (Code.readAt (w :: rest))

/-- Log-space runtime categorical draw: shifts by `-maxLog` before exponentiating. -/
@[reducible] def logCategoricalCode {context : Ctx} (logs : Val context (.list LogWeight)) :
    Code context .prob .nat :=
  Call.call (shiftLogWeightsCode logs)

theorem logCategoricalCode_safe {context : Ctx} {logs : Val context (.list LogWeight)}
    (logsSafe : Safe logs Measure.Set.univ) :
    Safe (logCategoricalCode logs) Measure.Set.univ :=
  Call.call_safe (shiftLogWeightsCode_safe logsSafe)

/-- `logCategoricalCode` has the exact runtime categorical law of the decoded weights. -/
@[trust_claim] theorem logCategoricalCode_law {context : Ctx}
    (logs : Val context (.list LogWeight)) (logsSafe : Safe logs Measure.Set.univ)
    (callSafe : Safe (logCategoricalCode logs) Measure.Set.univ)
    (input : (environment context).Carrier) :
    (Space.Monad.Laws.embed .prob (space .nat)
        (meaning (logCategoricalCode logs) callSafe input)).val.map
        (Space.Comparison.toAtomic FirstOrder.nat)
        (FirstOrder.Values.toAtomic_measurable FirstOrder.nat) =
      Code.law ((FirstOrder.List.decode (meaning logs logsSafe input)).map decodeLog) := by
  rw [Call.call_law (shiftLogWeightsCode_safe logsSafe) callSafe input,
    shiftLogWeightsCode_apply logs logsSafe input]
  have hMap :
      (FirstOrder.List.decode (meaning logs logsSafe input)).map
        (fun lw => NNReal.mul
          (NNReal.ofReal (Analysis.exp (Dedekind.neg (meaning (maxLogCode logs)
            (maxLogCode_safe logsSafe) input).val)))
          (decodeLog lw)) =
      ((FirstOrder.List.decode (meaning logs logsSafe input)).map decodeLog).map
        (NNReal.mul (NNReal.ofReal (Analysis.exp (Dedekind.neg (meaning (maxLogCode logs)
          (maxLogCode_safe logsSafe) input).val)))) :=
    (List.map_map (f := decodeLog)
      (g := NNReal.mul (NNReal.ofReal (Analysis.exp (Dedekind.neg (meaning (maxLogCode logs)
        (maxLogCode_safe logsSafe) input).val))))).symm
  rw [hMap]
  exact runtime_law_scale (exp_nnreal_ne_zero _) _

end LogCategorical

section PartitionOps

/-- Runtime length of a list. -/
@[reducible] def listLengthCode {context : Ctx} {elem : Ty} (xs : Val context (.list elem)) :
    Val context .nat :=
  Safe.List.lengthCode xs

theorem listLengthCode_safe {context : Ctx} {elem : Ty} {xs : Val context (.list elem)}
    (xsSafe : Safe xs Measure.Set.univ) : Safe (listLengthCode xs) Measure.Set.univ :=
  Safe.List.length_safe xsSafe

theorem listLengthCode_pure {context : Ctx} {elem : Ty} {xs : Val context (.list elem)}
    (he : elem.total = true) (xsPure : Core.Pure xs) : Core.Pure (listLengthCode xs) :=
  foldValue_pure_of
    (lam_pure he (arrow_total rfl rfl) (lam_pure rfl rfl (binary_pure (var_pure _ rfl) rfl)))
    rfl xsPure

theorem listLengthCode_apply {context : Ctx} {elem : Ty} (xs : Val context (.list elem))
    (xsSafe : Safe xs Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (listLengthCode xs) (listLengthCode_safe xsSafe) input =
      (FirstOrder.List.decode (meaning xs xsSafe input)).length :=
  Safe.List.length_apply xs xsSafe input

/-- Static list `[0, 1, ..., n - 1]` of runtime item positions. -/
def rangePositionsCode {context : Ctx} (n : Nat) : Val context (.list .nat) :=
  FirstOrder.Fold.ofList ((List.range n).map .nat)

theorem rangePositionsCode_safe {context : Ctx} (n : Nat) :
    Safe (rangePositionsCode (context := context) n) Measure.Set.univ := by
  refine Ch.Meaning.Fold.Laws.Fold.ofList_safe ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
  exact Safe.nat k

theorem rangePositionsCode_pure {context : Ctx} (n : Nat) :
    Core.Pure (rangePositionsCode (context := context) n) := by
  unfold rangePositionsCode
  have hAll : ∀ ks : List Nat,
      Core.Pure (FirstOrder.Fold.ofList (context := context) (element := .nat) (ks.map .nat)) := by
    intro ks
    induction ks with
    | nil => exact nilValue_pure_of rfl
    | cons k rest ih => exact consValue_pure_of rfl ih
  exact hAll (List.range n)

abbrev PartitionFold (α : Ty) : Ty := ty% {output : List α, seen : ℕ}

private abbrev partitionRenaming {context : Ctx} :
    Renaming context (PartitionFold .nat :: .nat :: .nat :: context) :=
  Renaming.skip _ (Renaming.skip _ (Renaming.weaken .nat))

private theorem partition_apply {context : Ctx} (v : Val context .nat)
    (hs : Safe v Measure.Set.univ) (input : (environment context).Carrier)
    (size label : Nat) (state : (space (PartitionFold .nat)).Carrier) :
    meaning (v.rename partitionRenaming) (Safe.rename _ _ hs) (state, label, size, input) =
      meaning v hs input :=
  rename_at v hs partitionRenaming (Safe.rename _ _ hs) _ input (fun _ => rfl)

@[reducible] def eraseStep {context : Ctx} (item : Val context .nat) :
    (context, ℕ, ℕ, PartitionFold ℕ) ⊢ PartitionFold ℕ :=
  ch% size, label, state ⊢
    (if item + state.seen + 1 == size then state.output else label :: state.output,
     state.seen + 1)

/-- Runtime deletion at index `item` of a `List ℕ` without subtraction. -/
@[reducible] def eraseAtCode {context : Ctx} (item : Val context .nat)
    (xs : Val context (.list .nat)) : Val context (.list .nat) :=
  ch%
    let size := listLengthCode xs
    (foldr (fun label state => eraseStep item) {output := [], seen := 0} xs).output

theorem eraseAtCode_safe {context : Ctx} {item : Val context .nat}
    {xs : Val context (.list .nat)}
    (itemSafe : Safe item Measure.Set.univ) (xsSafe : Safe xs Measure.Set.univ) :
    Safe (eraseAtCode item xs) Measure.Set.univ :=
  Safe.app
    (Safe.lam
      (Safe.projectFirst
        (Safe.listFold
          (Safe.lam (Safe.lam
            (Safe.pair
              (Safe.ite
                (Safe.binary _
                  (Safe.binary _
                    (Safe.binary _
                      (Safe.rename _ partitionRenaming itemSafe)
                      (Safe.projectSecond (Safe.var _)))
                    (Safe.nat 1))
                  (Safe.var _))
                (Safe.projectFirst (Safe.var _))
                (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))))
              (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1)))))
          (Safe.pair Safe.listNil (Safe.nat 0))
          (weaken_safe _ xsSafe))))
    (listLengthCode_safe xsSafe)

theorem eraseAtCode_pure {context : Ctx} {item : Val context .nat}
    {xs : Val context (.list .nat)}
    (itemPure : Core.Pure item) (xsPure : Core.Pure xs) :
    Core.Pure (eraseAtCode item xs) := by
  have stTot : (Ty.product (.list .nat) .nat).total = true := product_total listNat_total rfl
  exact app_pure
    (lam_pure rfl listNat_total
      (fst_pure listNat_total rfl
        (foldValue_pure_of
          (lam_pure rfl (arrow_total stTot stTot)
            (lam_pure stTot stTot
              (pair_pure
                (ite_pure
                  (binary_pure
                    (binary_pure
                      (binary_pure ((Phrase.admitted_rename item partitionRenaming).trans itemPure)
                        (snd_pure listNat_total rfl (var_pure _ stTot)))
                      rfl)
                    (var_pure _ rfl))
                  (fst_pure listNat_total rfl (var_pure _ stTot))
                  (consValue_pure_of (var_pure _ rfl)
                    (fst_pure listNat_total rfl (var_pure _ stTot))))
                (binary_pure (snd_pure listNat_total rfl (var_pure _ stTot)) rfl))))
          (pair_pure (nilValue_pure_of rfl) rfl)
          (weaken_pure xsPure))))
    (listLengthCode_pure rfl xsPure)

private theorem foldr_eraseAt (item total : Nat) :
    ∀ (xs : List Nat), xs.length ≤ total →
      xs.foldr
        (fun x (st : List Nat × Nat) =>
          (if item + st.2 + 1 = total then st.1 else x :: st.1, st.2 + 1))
        ([], 0) =
      (if item < total - xs.length then xs
        else xs.eraseIdx (item - (total - xs.length)), xs.length)
  | [], _ => by simp
  | x :: rest, hLen => by
      have hRest : rest.length ≤ total := by simp only [List.length_cons] at hLen; omega
      rw [List.foldr_cons, foldr_eraseAt item total rest hRest]
      simp only [List.length_cons] at hLen ⊢
      refine Prod.ext ?_ rfl
      by_cases hHit : item + rest.length + 1 = total
      · have hSub1 : item < total - rest.length := by omega
        have hSub2 : ¬ item < total - (rest.length + 1) := by omega
        have hZero : item - (total - (rest.length + 1)) = 0 := by omega
        rw [ite_eq_left hHit, ite_eq_left hSub1, ite_eq_right hSub2, hZero,
          List.eraseIdx_cons_zero]
      · rw [ite_eq_right hHit]
        by_cases hBefore : item < total - (rest.length + 1)
        · have hBefore' : item < total - rest.length := by omega
          rw [ite_eq_left hBefore', ite_eq_left hBefore]
        · have hAfter' : ¬ item < total - rest.length := by omega
          have hSucc : item - (total - (rest.length + 1)) =
              (item - (total - rest.length)) + 1 := by omega
          rw [ite_eq_right hAfter', ite_eq_right hBefore, hSucc, List.eraseIdx_cons_succ]

theorem eraseAtCode_apply {context : Ctx} (item : Val context .nat)
    (xs : Val context (.list .nat)) (itemSafe : Safe item Measure.Set.univ)
    (xsSafe : Safe xs Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (eraseAtCode item xs) (eraseAtCode_safe itemSafe xsSafe) input =
      FirstOrder.List.encode (element := .nat)
        ((FirstOrder.List.decode (meaning xs xsSafe input)).eraseIdx
          (meaning item itemSafe input)) := by
  let stTy := PartitionFold .nat
  let itemVal : Nat := meaning item itemSafe input
  let xsList := FirstOrder.List.decode (meaning xs xsSafe input)
  let cell := eraseStep item
  have cellSafe : Safe cell Measure.Set.univ :=
    Safe.pair
      (Safe.ite
        (Safe.binary _
          (Safe.binary _
            (Safe.binary _
              (Safe.rename _ partitionRenaming itemSafe)
              (Safe.projectSecond (Safe.var _)))
            (Safe.nat 1))
          (Safe.var _))
        (Safe.projectFirst (Safe.var _))
        (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))))
      (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1))
  have foldSafe : Safe (.listFold (.lam (.lam cell)) (.pair .listNil (.nat 0)) (xs.weaken .nat))
      Measure.Set.univ :=
    Safe.listFold (Safe.lam (Safe.lam cellSafe)) (Safe.pair Safe.listNil (Safe.nat 0))
      (weaken_safe _ xsSafe)
  rw [Safe.Values.app_apply _ _ (eraseAtCode_safe itemSafe xsSafe)
      (Safe.lam (Safe.projectFirst foldSafe)) (listLengthCode_safe xsSafe) input,
    Safe.Values.lam_apply _ (Safe.lam (Safe.projectFirst foldSafe)) (Safe.projectFirst foldSafe),
    Safe.Rules.projectFirst_apply _ _ foldSafe,
    Safe.Values.listFold_apply _ _ _ foldSafe (Safe.lam (Safe.lam cellSafe))
      (Safe.pair Safe.listNil (Safe.nat 0)) (weaken_safe _ xsSafe),
    Safe.Rules.pair_apply _ _ _ Safe.listNil (Safe.nat 0),
    Safe.Rules.listNil_apply, Safe.Rules.nat_apply,
    listLengthCode_apply xs xsSafe input, weaken_apply xs xsSafe input]
  have hStep : ∀ (x : Nat) (st : (space (.list .nat)).Carrier × Nat),
      meaning (.lam (.lam cell)) (Safe.lam (Safe.lam cellSafe)) (xsList.length, input) x st =
        (FirstOrder.List.encode (element := .nat)
            (if itemVal + st.2 + 1 = xsList.length then FirstOrder.List.decode st.1
              else x :: FirstOrder.List.decode st.1),
          st.2 + 1) := by
    intro x st
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam cellSafe)) (Safe.lam cellSafe),
      Safe.Values.lam_apply _ (Safe.lam cellSafe) cellSafe,
      Safe.Rules.pair_apply _ _ cellSafe
        (Safe.ite
          (Safe.binary _
            (Safe.binary _
              (Safe.binary _
                (Safe.rename _ partitionRenaming itemSafe)
                (Safe.projectSecond (Safe.var _)))
              (Safe.nat 1))
            (Safe.var _))
          (Safe.projectFirst (Safe.var _))
          (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))))
        (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1)),
      Safe.Values.ite_apply _ _ _ _
        (Safe.binary _
          (Safe.binary _
            (Safe.binary _
              (Safe.rename _ partitionRenaming itemSafe)
              (Safe.projectSecond (Safe.var _)))
            (Safe.nat 1))
          (Safe.var _))
        (Safe.projectFirst (Safe.var _))
        (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))),
      Safe.Values.binary_apply _ _ _ _
        (Safe.binary _
          (Safe.binary _
            (Safe.rename _ partitionRenaming itemSafe)
            (Safe.projectSecond (Safe.var _)))
          (Safe.nat 1))
        (Safe.var _),
      Safe.Values.binary_apply _ _ _ _
        (Safe.binary _
          (Safe.rename _ partitionRenaming itemSafe)
          (Safe.projectSecond (Safe.var _)))
        (Safe.nat 1),
      Safe.Values.binary_apply _ _ _ _
        (Safe.rename _ partitionRenaming itemSafe)
        (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _),
      Safe.Rules.projectFirst_apply _ _ (Safe.var _),
      Safe.Rules.listCons_apply _ _ _ (Safe.var _) (Safe.projectFirst (Safe.var _)),
      Safe.Rules.projectFirst_apply _ _ (Safe.var _),
      Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply, Safe.Rules.nat_apply,
      partition_apply item itemSafe input xsList.length x st]
    refine Prod.ext ?_ rfl
    change cond (Nat.beq (itemVal + st.2 + 1) xsList.length) st.1
        (FirstOrder.List.encode (element := .nat) (x :: FirstOrder.List.decode st.1)) = _
    cases hEq : Nat.beq (itemVal + st.2 + 1) xsList.length with
    | true =>
        rw [ite_eq_left (Nat.eq_of_beq_eq_true hEq)]
        exact (FirstOrder.List.encode_decode st.1).symm
    | false =>
        rw [ite_eq_right (Nat.ne_of_beq_eq_false hEq)]
        rfl
  let pureStep : Nat → List Nat × Nat → List Nat × Nat := fun x st =>
    (if itemVal + st.2 + 1 = xsList.length then st.1 else x :: st.1, st.2 + 1)
  have hFold : ∀ ys : List Nat,
      ys.foldr
          (fun x st =>
            meaning (.lam (.lam cell)) (Safe.lam (Safe.lam cellSafe)) (xsList.length, input) x st)
          (FirstOrder.List.encode (element := .nat) [], (0 : Nat)) =
        (FirstOrder.List.encode (element := .nat) (ys.foldr pureStep ([], 0)).1,
          (ys.foldr pureStep ([], 0)).2) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x rest ih =>
        rw [List.foldr_cons, ih, hStep, FirstOrder.List.decode_encode]
        rfl
  change (xsList.foldr
    (fun x st =>
      meaning (.lam (.lam cell)) (Safe.lam (Safe.lam cellSafe)) (xsList.length, input) x st)
    (FirstOrder.List.encode (element := .nat) [], (0 : Nat))).1 = _
  rw [hFold xsList, foldr_eraseAt itemVal xsList.length xsList (Nat.le_refl _)]
  simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  rfl

@[reducible] def insertStep {context : Ctx} (item slot : Val context .nat) :
    (context, ℕ, ℕ, PartitionFold ℕ) ⊢ PartitionFold ℕ :=
  ch% size, label, state ⊢
    (if item + state.seen + 1 == size then slot :: label :: state.output else label :: state.output,
     state.seen + 1)

/-- Runtime insertion of `slot` at position `item` of `w` without subtraction. -/
@[reducible] def insertAtCode {context : Ctx} (item : Val context .nat)
    (w : Val context (.list .nat)) (slot : Val context .nat) : Val context (.list .nat) :=
  ch%
    let size := listLengthCode w
    (foldr (fun label state => insertStep item slot)
      {output := if item == size then [slot] else [], seen := 0} w).output

theorem insertAtCode_safe {context : Ctx} {item : Val context .nat}
    {w : Val context (.list .nat)} {slot : Val context .nat}
    (itemSafe : Safe item Measure.Set.univ) (wSafe : Safe w Measure.Set.univ)
    (slotSafe : Safe slot Measure.Set.univ) :
    Safe (insertAtCode item w slot) Measure.Set.univ :=
  Safe.app
    (Safe.lam
      (Safe.projectFirst
        (Safe.listFold
          (Safe.lam (Safe.lam
            (Safe.pair
              (Safe.ite
                (Safe.binary _
                  (Safe.binary _
                    (Safe.binary _
                      (Safe.rename _ partitionRenaming itemSafe)
                      (Safe.projectSecond (Safe.var _)))
                    (Safe.nat 1))
                  (Safe.var _))
                (Safe.listCons
                  (Safe.rename _ partitionRenaming slotSafe)
                  (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))))
                (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))))
              (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1)))))
          (Safe.pair
            (Safe.ite (Safe.binary _ (weaken_safe _ itemSafe) (Safe.var _))
              (Safe.listCons (weaken_safe _ slotSafe) Safe.listNil)
              Safe.listNil)
            (Safe.nat 0))
          (weaken_safe _ wSafe))))
    (listLengthCode_safe wSafe)

theorem insertAtCode_pure {context : Ctx} {item : Val context .nat}
    {w : Val context (.list .nat)} {slot : Val context .nat}
    (itemPure : Core.Pure item) (wPure : Core.Pure w) (slotPure : Core.Pure slot) :
    Core.Pure (insertAtCode item w slot) := by
  have stTot : (Ty.product (.list .nat) .nat).total = true := product_total listNat_total rfl
  exact app_pure
    (lam_pure rfl listNat_total
      (fst_pure listNat_total rfl
        (foldValue_pure_of
          (lam_pure rfl (arrow_total stTot stTot)
            (lam_pure stTot stTot
              (pair_pure
                (ite_pure
                  (binary_pure
                    (binary_pure
                      (binary_pure ((Phrase.admitted_rename item partitionRenaming).trans itemPure)
                        (snd_pure listNat_total rfl (var_pure _ stTot)))
                      rfl)
                    (var_pure _ rfl))
                  (consValue_pure_of ((Phrase.admitted_rename slot partitionRenaming).trans slotPure)
                    (consValue_pure_of (var_pure _ rfl)
                      (fst_pure listNat_total rfl (var_pure _ stTot))))
                  (consValue_pure_of (var_pure _ rfl)
                    (fst_pure listNat_total rfl (var_pure _ stTot))))
                (binary_pure (snd_pure listNat_total rfl (var_pure _ stTot)) rfl))))
          (pair_pure
            (ite_pure (binary_pure (weaken_pure itemPure) (var_pure _ rfl))
              (consValue_pure_of (weaken_pure slotPure) (nilValue_pure_of rfl))
              (nilValue_pure_of rfl))
            rfl)
          (weaken_pure wPure))))
    (listLengthCode_pure rfl wPure)

private theorem getLast?_snoc (slot : Nat) : ∀ w : List Nat, (w ++ [slot]).getLast? = some slot
  | [] => rfl
  | x :: [] => rfl
  | x :: y :: rest => by
      simpa [List.cons_append, List.getLast?] using getLast?_snoc slot (y :: rest)

private theorem dropLast_snoc (slot : Nat) : ∀ w : List Nat, (w ++ [slot]).dropLast = w
  | [] => rfl
  | x :: [] => rfl
  | x :: y :: rest => by
      simp [List.cons_append, List.dropLast]

private theorem moveBack_snoc_eq (slot : Nat) :
    ∀ (i : Nat) (w : List Nat), i ≤ w.length →
      moveBack i (w ++ [slot]) = w.take i ++ [slot] ++ w.drop i
  | 0, w, _ => by
      simp [moveBack]
  | i + 1, [], h => by simp at h
  | i + 1, x :: rest, h => by
      simp only [List.cons_append, moveBack, List.take_succ_cons, List.drop_succ_cons]
      exact congrArg (List.cons x) (moveBack_snoc_eq slot i rest (by simpa using h))

private theorem foldr_insertAt (item slot total : Nat) (hLe : item ≤ total) :
    ∀ (w : List Nat), w.length ≤ total →
      w.foldr
        (fun x (st : List Nat × Nat) =>
          (if item + st.2 + 1 = total then slot :: x :: st.1 else x :: st.1, st.2 + 1))
        (if item = total then [slot] else [], 0) =
      (if item < total - w.length then w
        else w.take (item - (total - w.length)) ++ [slot] ++ w.drop (item - (total - w.length)),
        w.length)
  | [], _ => by
      simp only [List.foldr_nil, List.length_nil, Nat.sub_zero, List.take_nil, List.drop_nil,
        List.nil_append, List.append_nil]
      refine Prod.ext ?_ rfl
      by_cases hEq : item = total
      · rw [ite_eq_left hEq, ite_eq_right (by omega)]
      · rw [ite_eq_right hEq, ite_eq_left (by omega)]
  | x :: rest, hLen => by
      have hRest : rest.length ≤ total := by simp only [List.length_cons] at hLen; omega
      rw [List.foldr_cons, foldr_insertAt item slot total hLe rest hRest]
      simp only [List.length_cons] at hLen ⊢
      refine Prod.ext ?_ rfl
      by_cases hHit : item + rest.length + 1 = total
      · have hBefore : item < total - rest.length := by omega
        have hNotBefore : ¬ item < total - (rest.length + 1) := by omega
        have hZero : item - (total - (rest.length + 1)) = 0 := by omega
        rw [ite_eq_left hHit, ite_eq_left hBefore, ite_eq_right hNotBefore, hZero]
        rfl
      · rw [ite_eq_right hHit]
        by_cases hBefore : item < total - (rest.length + 1)
        · have hBefore' : item < total - rest.length := by omega
          rw [ite_eq_left hBefore', ite_eq_left hBefore]
        · have hAfter' : ¬ item < total - rest.length := by omega
          have hSucc : item - (total - (rest.length + 1)) =
              (item - (total - rest.length)) + 1 := by omega
          rw [ite_eq_right hAfter', ite_eq_right hBefore, hSucc, List.take_succ_cons,
            List.drop_succ_cons, List.cons_append, List.cons_append]

theorem insertAtCode_apply {context : Ctx} (item : Val context .nat)
    (w : Val context (.list .nat)) (slot : Val context .nat)
    (itemSafe : Safe item Measure.Set.univ) (wSafe : Safe w Measure.Set.univ)
    (slotSafe : Safe slot Measure.Set.univ) (input : (environment context).Carrier)
    (hBound : (show Nat from meaning item itemSafe input) ≤
      (FirstOrder.List.decode (meaning w wSafe input)).length) :
    meaning (insertAtCode item w slot) (insertAtCode_safe itemSafe wSafe slotSafe) input =
      FirstOrder.List.encode (element := .nat)
        ((lastShuffle (meaning item itemSafe input)).backward
          (FirstOrder.List.decode (meaning w wSafe input) ++ [meaning slot slotSafe input])) := by
  let stTy := PartitionFold .nat
  let itemVal : Nat := meaning item itemSafe input
  let slotVal : Nat := meaning slot slotSafe input
  let wList := FirstOrder.List.decode (meaning w wSafe input)
  let cell := insertStep item slot
  have cellSafe : Safe cell Measure.Set.univ :=
    Safe.pair
      (Safe.ite
        (Safe.binary _
          (Safe.binary _
            (Safe.binary _
              (Safe.rename _ partitionRenaming itemSafe)
              (Safe.projectSecond (Safe.var _)))
            (Safe.nat 1))
          (Safe.var _))
        (Safe.listCons
          (Safe.rename _ partitionRenaming slotSafe)
          (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))))
        (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))))
      (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1))
  let initVal : Val (.nat :: context) stTy :=
    ch% size ⊢ {output := if item == size then [slot] else [], seen := 0}
  have initSafe : Safe initVal Measure.Set.univ :=
    Safe.pair
      (Safe.ite (Safe.binary _ (weaken_safe _ itemSafe) (Safe.var _))
        (Safe.listCons (weaken_safe _ slotSafe) Safe.listNil)
        Safe.listNil)
      (Safe.nat 0)
  have foldSafe : Safe (.listFold (.lam (.lam cell)) initVal (w.weaken .nat)) Measure.Set.univ :=
    Safe.listFold (Safe.lam (Safe.lam cellSafe)) initSafe (weaken_safe _ wSafe)
  rw [Safe.Values.app_apply _ _ (insertAtCode_safe itemSafe wSafe slotSafe)
      (Safe.lam (Safe.projectFirst foldSafe)) (listLengthCode_safe wSafe) input,
    Safe.Values.lam_apply _ (Safe.lam (Safe.projectFirst foldSafe)) (Safe.projectFirst foldSafe),
    Safe.Rules.projectFirst_apply _ _ foldSafe,
    Safe.Values.listFold_apply _ _ _ foldSafe (Safe.lam (Safe.lam cellSafe)) initSafe
      (weaken_safe _ wSafe),
    listLengthCode_apply w wSafe input, weaken_apply w wSafe input]
  have hInit : meaning initVal initSafe (wList.length, input) =
      (FirstOrder.List.encode (element := .nat)
        (if itemVal = wList.length then [slotVal] else []),
        (0 : Nat)) := by
    rw [Safe.Rules.pair_apply _ _ initSafe
        (Safe.ite (Safe.binary _ (weaken_safe _ itemSafe) (Safe.var _))
          (Safe.listCons (weaken_safe _ slotSafe) Safe.listNil)
          Safe.listNil)
        (Safe.nat 0),
      Safe.Values.ite_apply _ _ _ _ (Safe.binary _ (weaken_safe _ itemSafe) (Safe.var _))
        (Safe.listCons (weaken_safe _ slotSafe) Safe.listNil) Safe.listNil,
      Safe.Values.binary_apply _ _ _ _ (weaken_safe _ itemSafe) (Safe.var _),
      Safe.Rules.listCons_apply _ _ _ (weaken_safe _ slotSafe) Safe.listNil,
      Safe.Rules.listNil_apply, Safe.Values.var_apply, Safe.Rules.nat_apply,
      weaken_apply item itemSafe input (bound := .nat) wList.length,
      weaken_apply slot slotSafe input (bound := .nat) wList.length, FirstOrder.List.decode_encode]
    refine Prod.ext ?_ rfl
    change cond (Nat.beq itemVal wList.length)
      (FirstOrder.List.encode (element := .nat) [slotVal])
      (FirstOrder.List.encode (element := .nat) []) = _
    cases hEq : Nat.beq itemVal wList.length with
    | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true hEq)]; rfl
    | false => rw [ite_eq_right (Nat.ne_of_beq_eq_false hEq)]; rfl
  have hStep : ∀ (x : Nat) (st : (space (.list .nat)).Carrier × Nat),
      meaning (.lam (.lam cell)) (Safe.lam (Safe.lam cellSafe)) (wList.length, input) x st =
        (FirstOrder.List.encode (element := .nat)
            (if itemVal + st.2 + 1 = wList.length then slotVal :: x :: FirstOrder.List.decode st.1
              else x :: FirstOrder.List.decode st.1),
          st.2 + 1) := by
    intro x st
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam cellSafe)) (Safe.lam cellSafe),
      Safe.Values.lam_apply _ (Safe.lam cellSafe) cellSafe,
      Safe.Rules.pair_apply _ _ cellSafe
        (Safe.ite
          (Safe.binary _
            (Safe.binary _
              (Safe.binary _
                (Safe.rename _ partitionRenaming itemSafe)
                (Safe.projectSecond (Safe.var _)))
              (Safe.nat 1))
            (Safe.var _))
          (Safe.listCons
            (Safe.rename _ partitionRenaming slotSafe)
            (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))))
          (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))))
        (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1)),
      Safe.Values.ite_apply _ _ _ _
        (Safe.binary _
          (Safe.binary _
            (Safe.binary _
              (Safe.rename _ partitionRenaming itemSafe)
              (Safe.projectSecond (Safe.var _)))
            (Safe.nat 1))
          (Safe.var _))
        (Safe.listCons
          (Safe.rename _ partitionRenaming slotSafe)
          (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))))
        (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))),
      Safe.Values.binary_apply _ _ _ _
        (Safe.binary _
          (Safe.binary _
            (Safe.rename _ partitionRenaming itemSafe)
            (Safe.projectSecond (Safe.var _)))
          (Safe.nat 1))
        (Safe.var _),
      Safe.Values.binary_apply _ _ _ _
        (Safe.binary _
          (Safe.rename _ partitionRenaming itemSafe)
          (Safe.projectSecond (Safe.var _)))
        (Safe.nat 1),
      Safe.Values.binary_apply _ _ _ _
        (Safe.rename _ partitionRenaming itemSafe)
        (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _),
      Safe.Rules.listCons_apply _ _ _
        (Safe.rename _ partitionRenaming slotSafe)
        (Safe.listCons (Safe.var _) (Safe.projectFirst (Safe.var _))),
      Safe.Rules.listCons_apply _ _ _ (Safe.var _) (Safe.projectFirst (Safe.var _)),
      Safe.Rules.projectFirst_apply _ _ (Safe.var _),
      Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply, Safe.Rules.nat_apply,
      partition_apply item itemSafe input wList.length x st,
      partition_apply slot slotSafe input wList.length x st,
      FirstOrder.List.decode_encode]
    refine Prod.ext ?_ rfl
    change cond (Nat.beq (itemVal + st.2 + 1) wList.length)
      (FirstOrder.List.encode (element := .nat) (slotVal :: x :: FirstOrder.List.decode st.1))
      (FirstOrder.List.encode (element := .nat) (x :: FirstOrder.List.decode st.1)) = _
    cases hEq : Nat.beq (itemVal + st.2 + 1) wList.length with
    | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true hEq)]; rfl
    | false => rw [ite_eq_right (Nat.ne_of_beq_eq_false hEq)]; rfl
  let pureStep : Nat → List Nat × Nat → List Nat × Nat := fun x st =>
    (if itemVal + st.2 + 1 = wList.length then slotVal :: x :: st.1 else x :: st.1, st.2 + 1)
  let pureInit : List Nat × Nat := (if itemVal = wList.length then [slotVal] else [], 0)
  have hFold : ∀ ys : List Nat,
      ys.foldr
          (fun x st =>
            meaning (.lam (.lam cell)) (Safe.lam (Safe.lam cellSafe)) (wList.length, input) x st)
          (FirstOrder.List.encode (element := .nat) pureInit.1, (0 : Nat)) =
        (FirstOrder.List.encode (element := .nat) (ys.foldr pureStep pureInit).1,
          (ys.foldr pureStep pureInit).2) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x rest ih =>
        rw [List.foldr_cons, ih, hStep, FirstOrder.List.decode_encode]
        rfl
  change (wList.foldr
    (fun x st =>
      meaning (.lam (.lam cell)) (Safe.lam (Safe.lam cellSafe)) (wList.length, input) x st)
    (meaning initVal initSafe (wList.length, input))).1 = _
  rw [hInit, hFold wList, foldr_insertAt itemVal slotVal wList.length hBound wList (Nat.le_refl _)]
  simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  exact congrArg (FirstOrder.List.encode (element := .nat))
    (moveBack_snoc_eq slotVal itemVal wList hBound).symm

/-- Delete item `item` and restore first-use canonical partition labels. -/
@[reducible] def deleteCanonCode {context : Ctx} (item : Val context .nat)
    (z : Val context (.list .nat)) : Val context (.list .nat) :=
  canon (eraseAtCode item z)

theorem deleteCanonCode_safe {context : Ctx} {item : Val context .nat}
    {z : Val context (.list .nat)}
    (itemSafe : Safe item Measure.Set.univ) (zSafe : Safe z Measure.Set.univ) :
    Safe (deleteCanonCode item z) Measure.Set.univ :=
  canon_safe (eraseAtCode_safe itemSafe zSafe)

theorem deleteCanonCode_apply {context : Ctx} (item : Val context .nat)
    (z : Val context (.list .nat))
    (itemSafe : Safe item Measure.Set.univ) (zSafe : Safe z Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (deleteCanonCode item z) (deleteCanonCode_safe itemSafe zSafe) input =
      FirstOrder.List.encode (element := .nat)
        (PitmanYor.canon
          ((FirstOrder.List.decode (meaning z zSafe input)).eraseIdx
            (meaning item itemSafe input))) := by
  rw [canon_apply (eraseAtCode item z) (eraseAtCode_safe itemSafe zSafe),
    eraseAtCode_apply, FirstOrder.List.decode_encode]

/-- Re-seat item `item` at slot `slot` of `w` and restore first-use canonical labels. -/
@[reducible] def insertCanonCode {context : Ctx} (item : Val context .nat)
    (w : Val context (.list .nat)) (slot : Val context .nat) : Val context (.list .nat) :=
  canon (insertAtCode item w slot)

theorem insertCanonCode_safe {context : Ctx} {item : Val context .nat}
    {w : Val context (.list .nat)} {slot : Val context .nat}
    (itemSafe : Safe item Measure.Set.univ) (wSafe : Safe w Measure.Set.univ)
    (slotSafe : Safe slot Measure.Set.univ) :
    Safe (insertCanonCode item w slot) Measure.Set.univ :=
  canon_safe (insertAtCode_safe itemSafe wSafe slotSafe)

theorem insertCanonCode_apply {context : Ctx} (item : Val context .nat)
    (w : Val context (.list .nat)) (slot : Val context .nat)
    (itemSafe : Safe item Measure.Set.univ) (wSafe : Safe w Measure.Set.univ)
    (slotSafe : Safe slot Measure.Set.univ) (input : (environment context).Carrier)
    (hBound : (show Nat from meaning item itemSafe input) ≤
      (FirstOrder.List.decode (meaning w wSafe input)).length) :
    meaning (insertCanonCode item w slot) (insertCanonCode_safe itemSafe wSafe slotSafe) input =
      FirstOrder.List.encode (element := .nat)
        (PitmanYor.insertCanon (meaning item itemSafe input)
          (FirstOrder.List.decode (meaning w wSafe input)) (meaning slot slotSafe input)) := by
  rw [canon_apply (insertAtCode item w slot) (insertAtCode_safe itemSafe wSafe slotSafe),
    insertAtCode_apply item w slot itemSafe wSafe slotSafe input hBound,
    FirstOrder.List.decode_encode]
  rfl

end PartitionOps

section SeatWeightsBridge

private theorem seatWeights_meaning (w : List Nat) (valid : Valid w)
    (θ d : (space (.real .all)).Carrier) :
    FirstOrder.List.decode
        (meaning Runtime.seatWeights (Safe.of_pure Runtime.seatWeights_pure _)
          (FirstOrder.List.encode (element := .nat) w, θ, d, ())) =
      (List.range (tables w + 1)).map fun a =>
        NNReal.ofReal (seatFactor θ.val d.val w a) := by
  have seatingEnv : Carrier.Space.FirstOrderContext Runtime.Seating :=
    ⟨.list .nat, ⟨.real .all, ⟨.real .all, True.intro⟩⟩⟩
  have hRel := Safe.FirstOrder.toAtomic_meaning seatingEnv (.list (.real .nonneg))
    Runtime.seatWeights Runtime.seatWeights_pure
    (Safe.of_pure Runtime.seatWeights_pure _)
    (FirstOrder.List.encode (element := .nat) w, θ, d, ())
  have hNat : Space.Comparison.toAtomic (FirstOrder.list FirstOrder.nat)
      (FirstOrder.List.encode (element := .nat) w) =
      Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat w := by
    have hDec := Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode FirstOrder.nat
      (FirstOrder.List.encode (element := .nat) w)
    rw [FirstOrder.List.decode_encode] at hDec
    have hId : w.map (Space.Comparison.toAtomic FirstOrder.nat) = w := List.map_id _
    rw [hId] at hDec
    have hEnc := congrArg (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat) hDec
    rw [Surface.Derived.ListLaw.denoteEncode_decode] at hEnc
    exact hEnc
  have hDecOut := Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode
    (FirstOrder.real .nonneg)
    (meaning Runtime.seatWeights (Safe.of_pure Runtime.seatWeights_pure _)
      (FirstOrder.List.encode (element := .nat) w, θ, d, ()))
  have hIdNN : ∀ xs : List NNReal,
      xs.map (Space.Comparison.toAtomic (FirstOrder.real .nonneg)) = xs := List.map_id
  rw [hIdNN] at hDecOut
  rw [← hDecOut, hRel]
  have hEnvEq : FirstOrder.Values.toAtomicEnvironment seatingEnv
      (FirstOrder.List.encode (element := .nat) w, θ, d, ()) =
      (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat w,
        Carrier.Stock.Real.realLift θ.val, Carrier.Stock.Real.realLift d.val, ()) := by
    refine Prod.ext hNat (Prod.ext ?_ (Prod.ext ?_ rfl))
    · rfl
    · rfl
  rw [hEnvEq]
  exact Runtime.seatWeights_valid valid θ.val d.val

theorem seatParameters_apply {context : Ctx} (θ d : Val context (.real .all))
    (θPure : Core.Pure θ) (dPure : Core.Pure d)
    (w : List Nat) (valid : Valid w) (input : (environment context).Carrier) :
    FirstOrder.List.decode
        (meaning (Runtime.seatParameters θ d)
          (Safe.of_pure (Runtime.seatParameters_pure θPure dPure) _)
          (FirstOrder.List.encode (element := .nat) w, input)) =
      (List.range (tables w + 1)).map fun a =>
        NNReal.ofReal (seatFactor
          (meaning θ (Safe.of_pure θPure _) input).val
          (meaning d (Safe.of_pure dPure _) input).val w a) := by
  have wSafe : Safe (Runtime.seatWeights.rename (Runtime.parameterScope (context := context)))
      Measure.Set.univ :=
    Safe.rename Runtime.seatWeights Runtime.parameterScope
      (Safe.of_pure Runtime.seatWeights_pure _)
  have dSafe : Safe (d.rename (Renaming.weaken (.list .nat))) Measure.Set.univ :=
    Safe.rename d _ (Safe.of_pure dPure _)
  have θSafe : Safe ((θ.rename (Renaming.weaken (.list .nat))).rename (Renaming.weaken (.real .all)))
      Measure.Set.univ :=
    Safe.rename _ _ (Safe.rename θ _ (Safe.of_pure θPure _))
  have hEval : meaning (Runtime.seatParameters θ d)
      (Safe.of_pure (Runtime.seatParameters_pure θPure dPure) _)
      (FirstOrder.List.encode (element := .nat) w, input) =
      meaning Runtime.seatWeights (Safe.of_pure Runtime.seatWeights_pure _)
        (FirstOrder.List.encode (element := .nat) w,
          meaning θ (Safe.of_pure θPure _) input,
          meaning d (Safe.of_pure dPure _) input, ()) := by
    unfold Runtime.seatParameters
    rw [Safe.Values.app_apply _ _ _ (Safe.lam (Safe.app (Safe.lam wSafe) θSafe)) dSafe,
      Safe.Values.lam_apply _ (Safe.lam (Safe.app (Safe.lam wSafe) θSafe))
        (Safe.app (Safe.lam wSafe) θSafe),
      Safe.Values.app_apply _ _ _ (Safe.lam wSafe) θSafe,
      Safe.Values.lam_apply _ (Safe.lam wSafe) wSafe]
    have hd : meaning (d.rename (Renaming.weaken (.list .nat))) dSafe
        (FirstOrder.List.encode (element := .nat) w, input) =
        meaning d (Safe.of_pure dPure _) input :=
      rename_at d (Safe.of_pure dPure _) (Renaming.weaken (.list .nat)) dSafe _ input
        (fun _ => rfl)
    have hθ : meaning ((θ.rename (Renaming.weaken (.list .nat))).rename (Renaming.weaken (.real .all)))
        θSafe (meaning d (Safe.of_pure dPure _) input,
          FirstOrder.List.encode (element := .nat) w, input) =
        meaning θ (Safe.of_pure θPure _) input := by
      have h1 : meaning ((θ.rename (Renaming.weaken (.list .nat))).rename (Renaming.weaken (.real .all)))
          θSafe (meaning d (Safe.of_pure dPure _) input,
            FirstOrder.List.encode (element := .nat) w, input) =
          meaning (θ.rename (Renaming.weaken (.list .nat)))
            (Safe.rename θ (Renaming.weaken (.list .nat)) (Safe.of_pure θPure _))
            (FirstOrder.List.encode (element := .nat) w, input) :=
        rename_at _ (Safe.rename θ (Renaming.weaken (.list .nat)) (Safe.of_pure θPure _))
          (Renaming.weaken (.real .all)) θSafe _ _ (fun _ => rfl)
      exact h1.trans (rename_at θ (Safe.of_pure θPure _) (Renaming.weaken (.list .nat)) _ _ input
        (fun _ => rfl))
    rw [hd, hθ]
    exact rename_at Runtime.seatWeights (Safe.of_pure Runtime.seatWeights_pure _)
      Runtime.parameterScope wSafe _ _ fun
        | .head => rfl
        | .tail .head => rfl
        | .tail (.tail .head) => rfl
  rw [hEval]
  exact seatWeights_meaning w valid _ _

end SeatWeightsBridge

section CRPPrior

/-- Pitman–Yor / CRP prior measure on `Space.discrete (List Nat)` for `n` items. -/
noncomputable def pyPriorMeasure (θ d : Dedekind.selection.Carrier) (regime : InfinitePY θ d)
    (n : Nat) : Measure (Space.discrete (List Nat)) :=
  ((pyUrn θ d).law (pySampled regime) (pyUrn θ d).init n).map toList
    (fun _ => historySpace_nat_measurable n _)

/-- Pitman–Yor / CRP prior measure on `patternView.space n` (`Fin n → Nat`). -/
noncomputable def pyPatternMeasure (θ d : Dedekind.selection.Carrier) (regime : InfinitePY θ d)
    (n : Nat) : Measure (patternView.space n) :=
  ((pyUrn θ d).law (pySampled regime) (pyUrn θ d).init n).map (patternView.view n)
    (patternView.view_measurable n)

/-- Pushing `pyPatternMeasure` forward along `toList` gives `pyPriorMeasure`. -/
@[trust_claim] theorem pyPatternMeasure_map_toList {θ d : Dedekind.selection.Carrier}
    (regime : InfinitePY θ d) (n : Nat) :
    (pyPatternMeasure θ d regime n).map (fun y : patternView.V n => toList y)
        (fun _ => Space.discrete_measurable _) =
      pyPriorMeasure θ d regime n := by
  unfold pyPatternMeasure pyPriorMeasure
  rw [Measure.map_comp _ _ _ (patternView.view_measurable n) (fun _ => Space.discrete_measurable _)]
  apply Measure.ext
  intro set hSet
  rw [Measure.map_apply _ _ _ hSet,
    Measure.map_apply _ toList (fun _ => historySpace_nat_measurable n _) hSet]
  have hAe : ((pyUrn θ d).law (pySampled regime) (pyUrn θ d).init n).AE fun ys =>
      Valid (toList ys) := by
    have hPos : ((pyUrn θ d).law (pySampled regime) (pyUrn θ d).init n).AE fun ys =>
        (pyUrn θ d).chain (pyUrn θ d).init (toList ys) ≠ ENNReal.zero :=
      Urn.law_null (pySampled regime) rfl n fun ys h => Classical.byContradiction h
    exact hPos.mono fun ys h => py_valid regime h
  rw [apply_eq_lintegral_indicator _ (historySpace_nat_measurable n _),
    apply_eq_lintegral_indicator _ (historySpace_nat_measurable n _)]
  refine lintegral_congr_ae (hAe.mono fun ys hValid => ?_)
  have hPat : pattern ys = ys := pattern_canonical hValid
  change ennrealIndicator (fun ys => set (toList (pattern ys))) _ ys =
    ennrealIndicator (fun ys => set (toList ys)) _ ys
  by_cases hm : set (toList ys)
  · rw [ennrealIndicator_of_mem (region := fun ys => set (toList (pattern ys))) (by rwa [hPat]),
      ennrealIndicator_of_mem (region := fun ys => set (toList ys)) hm]
  · rw [ennrealIndicator_of_not_mem (region := fun ys => set (toList (pattern ys))) (by rwa [hPat]),
      ennrealIndicator_of_not_mem (region := fun ys => set (toList ys)) hm]

/-- Pointwise mass of `pyPriorMeasure` at any list `z`: `ENNReal.ofReal (eppf θ d z)`
if `Valid z ∧ z.length = n`, and `0` otherwise. -/
@[trust_claim] theorem pyPriorMeasure_singleton {θ d : Dedekind.selection.Carrier}
    (regime : InfinitePY θ d) (n : Nat) (z : List Nat) :
    pyPriorMeasure θ d regime n (· = z) =
      if Valid z ∧ z.length = n then ENNReal.ofReal (eppf θ d z) else ENNReal.zero := by
  unfold pyPriorMeasure
  rw [Measure.map_apply _ toList (fun _ => historySpace_nat_measurable n _)
    (Space.discrete_measurable _)]
  by_cases hGood : Valid z ∧ z.length = n
  · rw [ite_eq_left hGood]
    have hUniq := Urn.law_unique (pySampled regime) rfl n
      (set := Set.preimage toList (· = z)) (h := ofSeating n z)
      (toList_ofSeating hGood.2)
      (fun ys hMem _ => toList_injective (hMem.trans (toList_ofSeating hGood.2).symm))
    rw [hUniq, toList_ofSeating hGood.2, py_chain regime hGood.1]
  · rw [ite_eq_right hGood]
    exact Urn.law_null (pySampled regime) rfl n fun ys hMem => by
      by_cases hZero : (pyUrn θ d).chain (pyUrn θ d).init (toList ys) = ENNReal.zero
      · exact hZero
      · exfalso
        have hEq : toList ys = z := hMem
        exact hGood ⟨hEq ▸ py_valid regime hZero, hEq ▸ toList_length ys⟩

/-- Runtime Pitman–Yor / CRP prior sampler over a list of `n` items. -/
@[reducible] def crpPriorCode {context : Ctx} (θ d : Val context (.real .all))
    (items : Val context (.list .nat)) : Code context .prob (.list .nat) :=
  let step := Ch.Meaning.Fold.Realizes.simStep
    (Call.call (Runtime.seatParameters θ d)) Realize.appendLabel
  ch% Code.foldM (pure []) step items

theorem crpPriorCode_safe {context : Ctx} {θ d : Val context (.real .all)}
    {items : Val context (.list .nat)}
    (θPure : Core.Pure θ) (dPure : Core.Pure d) (itemsSafe : Safe items Measure.Set.univ) :
    Safe (crpPriorCode θ d items) Measure.Set.univ :=
  Ch.Meaning.Fold.Rule.Fold.foldM_safe
    (Safe.ret Safe.listNil)
    (Safe.bind (Safe.rename _ _ (Runtime.seatCall_safe θPure dPure))
      (Safe.ret (Safe.rename _ _ (Safe.of_pure Realize.appendLabel_pure _))))
    itemsSafe

/-- `crpPriorCode` realizes `pyPriorMeasure` for any `FirstOrderContext`. -/
@[trust_claim] theorem crpPriorCode_law {context : Ctx}
    (env : Carrier.Space.FirstOrderContext context)
    {θ d : Val context (.real .all)} {items : Val context (.list .nat)}
    (θPure : Core.Pure θ) (dPure : Core.Pure d) (itemsPure : Core.Pure items)
    (regime : ∀ ρ, InfinitePY (θ.eval Carrier.Base.base θPure ρ).val
      (d.eval Carrier.Base.base dPure ρ).val)
    (ρ : Env Carrier.Base.base context) :
    let interp : Safe.FirstOrder.FirstOrderInterpretation env (.list .nat) (crpPriorCode θ d items) :=
      ⟨crpPriorCode_safe θPure dPure (Safe.of_pure itemsPure _)⟩
    ((interp.kernel ρ).map (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat)
        (Ch.Syntax.FirstOrder.list_decode_measurable .nat)).map id
        (positions_map_measurable (Space.discrete (List Nat)) id) =
      pyPriorMeasure (θ.eval Carrier.Base.base θPure ρ).val
        (d.eval Carrier.Base.base dPure ρ).val (regime ρ)
        (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat
          (items.eval Carrier.Base.base itemsPure ρ)).length := by
  intro interp
  rw [Realize.pyPartition env θPure dPure regime .nat itemsPure interp ρ,
    Measure.map_comp _ _ _ (toList_measurable (Space.discrete Nat) _)
      (positions_map_measurable (Space.discrete (List Nat)) id)]
  rfl

end CRPPrior

section CRPGibbsSite

abbrev SlotStepCtx (context : Ctx) : Ctx :=
  PartitionFold LogWeight :: .real .nonneg :: .nat :: .list (.real .nonneg) ::
    .list .nat :: .nat :: context

def slotSubst {context : Ctx} (zCand : Val (SlotStepCtx context) (.list .nat)) :
    Substitution (.list .nat :: context) (SlotStepCtx context)
  | _, .head => zCand
  | _, .tail v => .var (.tail (.tail (.tail (.tail (.tail (.tail v))))))

theorem slotSubst_safe {context : Ctx} {zCand : Val (SlotStepCtx context) (.list .nat)}
    (zSafe : Safe zCand Measure.Set.univ) :
    ∀ {ty : Ty} (v : Var (.list .nat :: context) ty),
      Safe (slotSubst zCand v) Measure.Set.univ
  | _, .head => zSafe
  | _, .tail _ => Safe.var _

@[reducible] def slotLogStep {context : Ctx} (logLik : Val (.list .nat :: context) LogWeight) :
    Val (SlotStepCtx context) (PartitionFold LogWeight) :=
  let candidate : Val (SlotStepCtx context) (.list .nat) :=
    ch% item, seating, weights, size, prior, state ⊢
      insertCanonCode item seating (size - state.seen - 1)
  let likelihood := logLik.subst (slotSubst candidate)
  ch% prior, state ⊢ (logWeightMul likelihood prior :: state.output, state.seen + 1)

/-- Log-space weights for candidate slots `0, ..., K` of deleted canonical partition `w`. -/
@[reducible] def slotLogWeightsCode {context : Ctx} (θ d : Val context (.real .all))
    (logLik : Val (.list .nat :: context) LogWeight) :
    Val (.list .nat :: .nat :: context) (.list LogWeight) :=
  let priorWeights := Runtime.seatParameters (θ.weaken .nat) (d.weaken .nat)
  ch%
    let weights := priorWeights
    let size := listLengthCode weights
    (foldr (fun prior state => slotLogStep logLik) {output := [], seen := 0} weights).output

theorem slotLogWeightsCode_safe {context : Ctx} {θ d : Val context (.real .all)}
    {logLik : Val (.list .nat :: context) LogWeight}
    (θPure : Core.Pure θ) (dPure : Core.Pure d) (logLikSafe : Safe logLik Measure.Set.univ) :
    Safe (slotLogWeightsCode θ d logLik) Measure.Set.univ := by
  have swSafe : Safe (Runtime.seatParameters (θ.weaken .nat) (d.weaken .nat)) Measure.Set.univ :=
    Safe.of_pure (Runtime.seatParameters_pure (weaken_pure θPure) (weaken_pure dPure)) _
  have idxSafe : Safe (ch% size, prior, state ⊢ size - state.seen - 1 :
      Val (SlotStepCtx context) .nat) Measure.Set.univ :=
    Safe.binary _ (Safe.binary _ (Safe.var _) (Safe.projectSecond (Safe.var _))) (Safe.nat 1)
  have zSafe := insertCanonCode_safe
    (Safe.var (.tail (.tail (.tail (.tail (.tail .head))))))
    (Safe.var (.tail (.tail (.tail (.tail .head))))) idxSafe
  have stepSafe : Safe (slotLogStep logLik) Measure.Set.univ :=
    Safe.pair
      (Safe.listCons
        (logWeightMul_safe (Safe.subst logLik _ (slotSubst_safe zSafe) logLikSafe) (Safe.var _))
        (Safe.projectFirst (Safe.var _)))
      (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1))
  exact Safe.app
    (Safe.lam
      (Safe.app
        (Safe.lam
          (Safe.projectFirst
            (Safe.listFold (Safe.lam (Safe.lam stepSafe))
              (Safe.pair Safe.listNil (Safe.nat 0)) (Safe.var _))))
        (listLengthCode_safe (Safe.var _))))
    swSafe

private theorem foldr_slotLogWeights {α : Type} (total : Nat) (f : Nat → NNReal → α) :
    ∀ (ws : List NNReal), ws.length ≤ total →
      (ws.foldr
        (fun s (st : List α × Nat) => (f (total - st.2 - 1) s :: st.1, st.2 + 1))
        ([], 0)) =
      ((List.range ws.length).map (fun k =>
          f (total - ws.length + k) (ws.getD k NNReal.zero)),
        ws.length)
  | [], _ => rfl
  | s :: rest, hLen => by
      have hRest : rest.length ≤ total := by simp only [List.length_cons] at hLen; omega
      rw [List.foldr_cons, foldr_slotLogWeights total f rest hRest]
      simp only [List.length_cons] at hLen ⊢
      refine Prod.ext ?_ rfl
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have hHead : total - rest.length - 1 = total - (rest.length + 1) + 0 := by omega
      rw [hHead]
      refine congrArg (List.cons _) ?_
      apply List.map_congr_left
      intro k hk
      have hIdx : total - rest.length + k = total - (rest.length + 1) + (k + 1) := by omega
      simp only [Function.comp_apply, hIdx, List.getD_cons_succ]

theorem slotLogWeightsCode_apply {context : Ctx} (θ d : Val context (.real .all))
    (logLik : Val (.list .nat :: context) LogWeight)
    (θPure : Core.Pure θ) (dPure : Core.Pure d) (logLikSafe : Safe logLik Measure.Set.univ)
    (w : List Nat) (valid : Valid w) (item : Nat) (hBound : item ≤ w.length)
    (input : (environment context).Carrier) :
    (FirstOrder.List.decode
        (meaning (slotLogWeightsCode θ d logLik)
          (slotLogWeightsCode_safe θPure dPure logLikSafe)
          (FirstOrder.List.encode (element := .nat) w, item, input))).map decodeLog =
      (List.range (tables w + 1)).map fun a =>
        NNReal.mul
          (NNReal.ofReal (seatFactor
            (meaning θ (Safe.of_pure θPure _) input).val
            (meaning d (Safe.of_pure dPure _) input).val w a))
          (decodeLog (meaning logLik logLikSafe
            (FirstOrder.List.encode (element := .nat) (insertCanon item w a), input))) := by
  let θVal := meaning θ (Safe.of_pure θPure _) input
  let dVal := meaning d (Safe.of_pure dPure _) input
  let swCode : Val (.list .nat :: .nat :: context) (.list (.real .nonneg)) :=
    Runtime.seatParameters (θ.weaken .nat) (d.weaken .nat)
  have swSafe : Safe swCode Measure.Set.univ :=
    Safe.of_pure (Runtime.seatParameters_pure (weaken_pure θPure) (weaken_pure dPure)) _
  let swEncoded := meaning swCode swSafe (FirstOrder.List.encode (element := .nat) w, item, input)
  let swList := FirstOrder.List.decode swEncoded
  have hSw : swList = (List.range (tables w + 1)).map fun a =>
      NNReal.ofReal (seatFactor θVal.val dVal.val w a) := by
    have h1 := seatParameters_apply (θ.weaken .nat) (d.weaken .nat)
      (weaken_pure θPure) (weaken_pure dPure) w valid (item, input)
    have hθ : meaning (θ.weaken .nat) (Safe.of_pure (weaken_pure θPure) _) (item, input) = θVal :=
      weaken_apply θ (Safe.of_pure θPure _) input (bound := .nat) item
    have hd : meaning (d.weaken .nat) (Safe.of_pure (weaken_pure dPure) _) (item, input) = dVal :=
      weaken_apply d (Safe.of_pure dPure _) input (bound := .nat) item
    simpa only [swList, swEncoded, swCode, hθ, hd] using h1
  let slotIdx : Val (SlotStepCtx context) .nat := ch% size, prior, state ⊢ size - state.seen - 1
  have idxSafe : Safe slotIdx Measure.Set.univ :=
    Safe.binary _ (Safe.binary _ (Safe.var _) (Safe.projectSecond (Safe.var _))) (Safe.nat 1)
  let zCand : Val (SlotStepCtx context) (.list .nat) :=
    ch% item, seating, weights, size, prior, state ⊢ insertCanonCode item seating slotIdx
  have zSafe : Safe zCand Measure.Set.univ :=
    insertCanonCode_safe (Safe.var _) (Safe.var _) idxSafe
  let likelihood := logLik.subst (slotSubst zCand)
  let combined : Val (SlotStepCtx context) LogWeight :=
    ch% prior, state ⊢ logWeightMul likelihood prior
  have combSafe : Safe combined Measure.Set.univ :=
    logWeightMul_safe (Safe.subst logLik _ (slotSubst_safe zSafe) logLikSafe) (Safe.var _)
  let stepBody := slotLogStep logLik
  have stepSafe : Safe stepBody Measure.Set.univ :=
    Safe.pair (Safe.listCons combSafe (Safe.projectFirst (Safe.var _)))
      (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1))
  have foldSafe : Safe (.listFold (.lam (.lam stepBody)) (.pair .listNil (.nat 0)) (.var (.tail .head)))
      Measure.Set.univ :=
    Safe.listFold (Safe.lam (Safe.lam stepSafe)) (Safe.pair Safe.listNil (Safe.nat 0)) (Safe.var _)
  have innerSafe : Safe
      (.app (.lam (.projectFirst (.listFold (.lam (.lam stepBody))
        (.pair .listNil (.nat 0)) (.var (.tail .head)))))
        (listLengthCode (.var .head)))
      Measure.Set.univ :=
    Safe.app (Safe.lam (Safe.projectFirst foldSafe)) (listLengthCode_safe (Safe.var _))
  have hTop : meaning (slotLogWeightsCode θ d logLik)
      (slotLogWeightsCode_safe θPure dPure logLikSafe)
      (FirstOrder.List.encode (element := .nat) w, item, input) =
      (swList.foldr
        (fun s st =>
          meaning (.lam (.lam stepBody)) (Safe.lam (Safe.lam stepSafe))
            (swList.length, swEncoded, FirstOrder.List.encode (element := .nat) w, item, input) s st)
        (FirstOrder.List.encode (element := LogWeight) [], (0 : Nat))).1 := by
    unfold slotLogWeightsCode
    rw [Safe.Values.app_apply _ _ _ (Safe.lam innerSafe) swSafe,
      Safe.Values.lam_apply _ (Safe.lam innerSafe) innerSafe,
      Safe.Values.app_apply _ _ innerSafe (Safe.lam (Safe.projectFirst foldSafe))
        (listLengthCode_safe (Safe.var _)),
      Safe.Values.lam_apply _ (Safe.lam (Safe.projectFirst foldSafe)) (Safe.projectFirst foldSafe),
      Safe.Rules.projectFirst_apply _ _ foldSafe,
      Safe.Values.listFold_apply _ _ _ foldSafe (Safe.lam (Safe.lam stepSafe))
        (Safe.pair Safe.listNil (Safe.nat 0)) (Safe.var _),
      Safe.Rules.pair_apply _ _ _ Safe.listNil (Safe.nat 0),
      Safe.Rules.listNil_apply, Safe.Rules.nat_apply,
      listLengthCode_apply (.var .head) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  let f : Nat → NNReal → NNReal := fun a s =>
    NNReal.mul s (decodeLog (meaning logLik logLikSafe
      (FirstOrder.List.encode (element := .nat) (insertCanon item w a), input)))
  have hStep : ∀ (s : NNReal) (st : (space (.list LogWeight)).Carrier × Nat),
      let res := meaning (.lam (.lam stepBody)) (Safe.lam (Safe.lam stepSafe))
        (swList.length, swEncoded, FirstOrder.List.encode (element := .nat) w, item, input) s st
      (FirstOrder.List.decode res.1).map decodeLog =
        f (swList.length - st.2 - 1) s :: (FirstOrder.List.decode st.1).map decodeLog ∧
      res.2 = st.2 + 1 := by
    intro s st
    let envStep : (environment (SlotStepCtx context)).Carrier :=
      (st, s, swList.length, swEncoded, FirstOrder.List.encode (element := .nat) w, item, input)
    have hIdxEval : meaning slotIdx idxSafe envStep = swList.length - st.2 - 1 := by
      unfold slotIdx
      rw [Safe.Values.binary_apply _ _ _ _
          (Safe.binary _ (Safe.var _) (Safe.projectSecond (Safe.var _))) (Safe.nat 1),
        Safe.Values.binary_apply _ _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)),
        Safe.Rules.projectSecond_apply _ _ (Safe.var _),
        Safe.Values.var_apply, Safe.Values.var_apply, Safe.Rules.nat_apply]
      rfl
    have hZCand : meaning zCand zSafe envStep =
        FirstOrder.List.encode (element := .nat) (insertCanon item w (swList.length - st.2 - 1)) := by
      refine (insertCanonCode_apply _ _ _ (Safe.var _) (Safe.var _) idxSafe envStep ?_).trans ?_
      · rw [Safe.Values.var_apply, Safe.Values.var_apply]
        dsimp only [lookup, envStep, Space.first, Space.second, Hom.apply, Hom.comp]
        rw [FirstOrder.List.decode_encode]
        exact hBound
      · rw [Safe.Values.var_apply, Safe.Values.var_apply, hIdxEval]
        dsimp only [lookup, envStep, Space.first, Space.second, Hom.apply, Hom.comp]
        rw [FirstOrder.List.decode_encode]
    have hLik : meaning (logLik.subst (slotSubst zCand))
        (Safe.subst logLik _ (slotSubst_safe zSafe) logLikSafe) envStep =
        meaning logLik logLikSafe
          (FirstOrder.List.encode (element := .nat) (insertCanon item w (swList.length - st.2 - 1)),
            input) := by
      refine subst_at logLik logLikSafe (slotSubst zCand) (slotSubst_safe zSafe) _ envStep _ ?_
      intro ty v
      cases v with
      | head => exact hZCand
      | tail v => exact Safe.Values.var_apply _ _ _
    have hComb : decodeLog (meaning combined combSafe envStep) =
        f (swList.length - st.2 - 1) s := by
      refine (logWeightMul_apply _ _ (Safe.subst logLik _ (slotSubst_safe zSafe) logLikSafe)
        (Safe.var _) envStep).trans ?_
      rw [hLik, Safe.Values.var_apply]
      exact NNReal.mul_comm _ _
    have hEval : meaning (.lam (.lam stepBody)) (Safe.lam (Safe.lam stepSafe))
        (swList.length, swEncoded, FirstOrder.List.encode (element := .nat) w, item, input) s st =
        (FirstOrder.List.encode (element := LogWeight)
            (meaning combined combSafe envStep :: FirstOrder.List.decode st.1),
          (st.2 + 1 : Nat)) := by
      rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam stepSafe)) (Safe.lam stepSafe),
        Safe.Values.lam_apply _ (Safe.lam stepSafe) stepSafe,
        Safe.Rules.pair_apply _ _ stepSafe (Safe.listCons combSafe (Safe.projectFirst (Safe.var _)))
          (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1)),
        Safe.Rules.listCons_apply _ _ _ combSafe (Safe.projectFirst (Safe.var _)),
        Safe.Rules.projectFirst_apply _ _ (Safe.var _),
        Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond (Safe.var _)) (Safe.nat 1),
        Safe.Rules.projectSecond_apply _ _ (Safe.var _),
        Safe.Values.var_apply, Safe.Rules.nat_apply]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hEval, FirstOrder.List.decode_encode, List.map_cons, hComb]
    · rw [hEval]
  let pureStep : NNReal → List NNReal × Nat → List NNReal × Nat := fun s st =>
    (f (swList.length - st.2 - 1) s :: st.1, st.2 + 1)
  have hFold : ∀ ys : List NNReal,
      let res := ys.foldr
        (fun s st =>
          meaning (.lam (.lam stepBody)) (Safe.lam (Safe.lam stepSafe))
            (swList.length, swEncoded, FirstOrder.List.encode (element := .nat) w, item, input) s st)
        (FirstOrder.List.encode (element := LogWeight) [], (0 : Nat))
      (FirstOrder.List.decode res.1).map decodeLog = (ys.foldr pureStep ([], 0)).1 ∧
        (show Nat from res.2) = (ys.foldr pureStep ([], 0)).2 := by
    intro ys
    induction ys with
    | nil =>
        refine ⟨?_, rfl⟩
        rw [List.foldr_nil, FirstOrder.List.decode_encode]
        rfl
    | cons s rest ih =>
        dsimp only at ih ⊢
        rw [List.foldr_cons, List.foldr_cons]
        let acc := rest.foldr
          (fun s st =>
            meaning (.lam (.lam stepBody)) (Safe.lam (Safe.lam stepSafe))
              (swList.length, swEncoded, FirstOrder.List.encode (element := .nat) w, item, input) s st)
          (FirstOrder.List.encode (element := LogWeight) [], (0 : Nat))
        have hS := hStep s (acc.1, (acc.2 : Nat))
        have hAccEq : (acc.1, (acc.2 : Nat)) = acc := rfl
        rw [hAccEq] at hS
        refine ⟨?_, ?_⟩
        · exact hS.1.trans (by rw [ih.1, ih.2])
        · exact hS.2.trans (congrArg (· + 1) ih.2)
  rw [hTop]
  have hFoldSw := (hFold swList).1
  rw [hFoldSw, foldr_slotLogWeights swList.length f swList (Nat.le_refl _)]
  have hLen : swList.length = tables w + 1 := by
    rw [hSw, List.length_map, List.length_range]
  rw [hLen]
  apply List.map_congr_left
  intro a ha
  have hLt : a < tables w + 1 := List.mem_range.mp ha
  simp only [Nat.sub_self, Nat.zero_add]
  have hGet : swList.getD a NNReal.zero = NNReal.ofReal (seatFactor θVal.val dVal.val w a) := by
    rw [hSw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hLt]
    rfl
  rw [hGet]

@[reducible] def reseatCode {context : Ctx} (θ d : Val context (.real .all))
    (logLik : Val (.list .nat :: context) LogWeight) :
    Code (.list .nat :: .nat :: context) .prob (.list .nat) :=
  ch% item, seating ⊢ do
    let rest ← pure (deleteCanonCode item seating)
    let slot ← logCategoricalCode (slotLogWeightsCode θ d logLik item rest)
    return insertCanonCode item rest slot

/-- Single-site collapsed Pitman–Yor / CRP Gibbs kernel in log space.
Re-seats item `item` when `item < z.length` and leaves `z` unchanged otherwise. -/
@[reducible] def crpSiteCode {context : Ctx} (θ d : Val context (.real .all))
    (logLik : Val (.list .nat :: context) LogWeight) :
    Code (.list .nat :: .nat :: context) .prob (.list .nat) :=
  ch% item, seating ⊢ do
    if item < listLengthCode seating then reseatCode θ d logLik else return seating

theorem crpSiteCode_safe {context : Ctx} {θ d : Val context (.real .all)}
    {logLik : Val (.list .nat :: context) LogWeight}
    (θPure : Core.Pure θ) (dPure : Core.Pure d) (logLikSafe : Safe logLik Measure.Set.univ) :
    Safe (crpSiteCode θ d logLik) Measure.Set.univ :=
  Safe.sumCases
    (Safe.ite
      (Safe.binary _ (Safe.var (.tail .head)) (listLengthCode_safe (Safe.var .head)))
      (Safe.inl Safe.unit)
      (Safe.inr Safe.unit))
    (Safe.safe_restrict _ (fun _ _ => trivial)
      (Safe.rename _ _
        (Safe.bind
          (Safe.ret (deleteCanonCode_safe (Safe.var (.tail .head)) (Safe.var .head)))
          (Safe.bind
            (logCategoricalCode_safe
              (Safe.rename _ _ (slotLogWeightsCode_safe θPure dPure logLikSafe)))
            (Safe.ret (insertCanonCode_safe
              (Safe.var (.tail (.tail (.tail .head))))
              (Safe.var (.tail .head))
              (Safe.var .head)))))))
    (Safe.safe_restrict _ (fun _ _ => trivial)
      (Safe.ret (Safe.var (.tail .head))))

private theorem map_runtime_law_to_draw {β : Type} {X : Space β} {γ : Type} {C : Space γ}
    (F : FiniteSite X C Nat) (c : γ) (ws : List NNReal)
    (hSlots : F.slots c = List.range ws.length)
    (hWeights : ∀ a, a < ws.length → ws.getD a NNReal.zero = F.weight c a)
    (hPos : F.total c ≠ NNReal.zero) :
    (Code.law ws).map (F.insert c) (fun _ => Space.discrete_measurable _) = F.draw c := by
  have hTot : Code.total ws = F.total c := by
    unfold Code.total FiniteSite.total
    rw [hSlots]
    have hMap : (List.range ws.length).map (F.weight c) = ws :=
      List.ext_getElem (by rw [List.length_map, List.length_range]) fun k hk _ => by
        rw [List.getElem_map, List.getElem_range]
        rw [List.length_map, List.length_range] at hk
        have := hWeights k hk
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
        exact this.symm
    rw [hMap]
  have hNe : ws ≠ [] := by
    intro hNil
    subst hNil
    exact hPos (hTot.symm.trans rfl)
  have hRead : ∀ a ∈ List.range ws.length, Code.readAt ws a = F.weight c a := by
    intro a ha
    unfold Code.readAt
    rw [ite_eq_right (hTot ▸ hPos)]
    exact hWeights a (List.mem_range.mp ha)
  have hReadSum : NNReal.additiveLaws.listSum ((List.range ws.length).map (Code.readAt ws)) =
      F.total c := by
    rw [List.map_congr_left hRead, ← hSlots]
    rfl
  unfold Code.law Analysis.categorical FiniteSite.draw FiniteSite.spread
  rw [ite_eq_right hNe, hSlots]
  apply Measure.ext
  intro set hSet
  rw [Measure.map_apply _ _ _ hSet,
    Measure.listSum_apply _ (Space.discrete_measurable _),
    Measure.listSum_apply _ hSet, List.map_map, List.map_map]
  refine ENNReal.additiveLaws.listSum_map_congr _ fun a ha => ?_
  simp only [Function.comp_apply, Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
    Measure.smul_apply_measurable _ _ hSet]
  have hShare : Analysis.categoricalShare (List.range ws.length) (Code.readAt ws) a =
      F.share c a := by
    unfold Analysis.categoricalShare FiniteSite.share
    rw [hRead a ha, hReadSum]
  rw [hShare]
  by_cases hMem : set (F.insert c a)
  · rw [Measure.dirac_apply_of_mem _ a (Space.discrete_measurable _) hMem,
      Measure.dirac_apply_of_mem _ (F.insert c a) hSet hMem]
  · rw [Measure.dirac_apply_of_not_mem _ a (Space.discrete_measurable _) hMem,
      Measure.dirac_apply_of_not_mem _ (F.insert c a) hSet hMem]

private theorem pyKernel_singleton_finitePart {θ d : Dedekind.selection.Carrier}
    (regime : InfinitePY θ d) {w : List Nat} (valid : Valid w) (a : Nat) :
    ENNReal.finitePart (pyKernel θ d w (· = a)) = NNReal.ofReal (seatFactor θ d w a) := by
  have hMeas : pyKernel θ d w (· = a) = ENNReal.ofReal (seatFactor θ d w a) := by
    change (Measure.counting.withDensity fun k => ENNReal.ofReal (seatFactor θ d w k))
      (Set.singleton a) = _
    rw [Measure.withDensity_apply _ _ (Space.discrete_measurable _),
      ← lintegral_indicator _ _ (Space.discrete_measurable _), lintegral_discrete,
      ENNReal.tsum_eq_of_at_most_one_nonzero _ a fun b hNe => by
        rw [ennrealIndicator_of_not_mem (region := Set.singleton a) hNe, ENNReal.zero_mul],
      ennrealIndicator_of_mem (show Set.singleton a a from rfl),
      show Measure.counting (Set.singleton a) = ENNReal.one from Measure.counting_singleton a,
      ENNReal.mul_one]
  rw [hMeas]
  have hNn : Dedekind.le Dedekind.zero (seatFactor θ d w a) := by
    rw [Probability.Real.Grind.zero_eq]
    exact seatFactor_nonnegative regime valid a
  have hFin : ENNReal.ofReal (seatFactor θ d w a) =
      ENNReal.finite (NNReal.ofReal (seatFactor θ d w a)) := rfl
  rw [hFin]
  rfl

/-- Raw decoded measure of a `SFinite.Law (space (.list .nat))` on `Space.discrete (List Nat)`. -/
noncomputable def decodeListMeasure (law : SFinite.Law (space (.list .nat))) :
    Measure (Space.discrete (List Nat)) :=
  law.val.map (FirstOrder.List.decode (element := .nat))
    RePPL.Distributions.Stick.History.history_discrete_measurable

theorem decodeListMeasure_injective {law₁ law₂ : SFinite.Law (space (.list .nat))}
    (hEq : decodeListMeasure law₁ = decodeListMeasure law₂) : law₁ = law₂ := by
  apply SFinite.Law.ext
  apply Measure.ext
  intro set hSet
  have h1 := congrArg (fun m => m (Set.preimage (FirstOrder.List.encode (element := .nat)) set)) hEq
  unfold decodeListMeasure at h1
  rw [Measure.map_apply _ _ _ (Space.discrete_measurable _),
    Measure.map_apply _ _ _ (Space.discrete_measurable _)] at h1
  have hPre : Set.preimage (FirstOrder.List.decode (element := .nat))
      (Set.preimage (FirstOrder.List.encode (element := .nat)) set) = set := by
    funext x
    exact congrArg set (FirstOrder.List.encode_decode (element := .nat) x)
  rwa [hPre] at h1

private theorem decodeListMeasure_pure (zs : List Nat) :
    decodeListMeasure (SFinite.pure (space (.list .nat))
        (FirstOrder.List.encode (element := .nat) zs)) =
      Measure.dirac (Space.discrete (List Nat)) zs := by
  unfold decodeListMeasure
  rw [SFinite.pure_val,
    Measure.map_dirac _ RePPL.Distributions.Stick.History.history_discrete_measurable _,
    FirstOrder.List.decode_encode]

private theorem decodeListMeasure_bind (law : SFinite.Law (space (.list .nat)))
    (k : Hom (space (.list .nat)) (SFinite.object (space (.list .nat)))) :
    decodeListMeasure (SFinite.bind law k) =
      (decodeListMeasure law).bind
        { toFun := fun zs => decodeListMeasure (k (FirstOrder.List.encode (element := .nat) zs))
          measurable := fun _ _ => Space.discrete_measurable _ } := by
  unfold decodeListMeasure
  apply Measure.ext
  intro set hSet
  have hPre : (space (.list .nat)).toMeasurable.Measurable
      (Set.preimage (FirstOrder.List.decode (element := .nat)) set) :=
    @RePPL.Distributions.Stick.History.history_discrete_measurable set hSet
  rw [Measure.map_apply _ _ _ hSet, SFinite.bind_val,
    Measure.bind_apply _ _ @hPre,
    Measure.bind_apply _ _ hSet,
    lintegral_map _ _ _ (fun _ => Space.discrete_measurable _)]
  refine lintegral_congr _ fun raw => ?_
  change (k raw).val (Set.preimage (FirstOrder.List.decode (element := .nat)) set) =
    (k (FirstOrder.List.encode (element := .nat)
      (FirstOrder.List.decode (element := .nat) raw))).val.map
      (FirstOrder.List.decode (element := .nat))
      RePPL.Distributions.Stick.History.history_discrete_measurable set
  rw [FirstOrder.List.encode_decode]
  exact (Measure.map_apply _ _ _ hSet).symm

private theorem crpSiteCode_measure {context : Ctx} (θ d : Val context (.real .all))
    (logLik : Val (.list .nat :: context) LogWeight)
    (θPure : Core.Pure θ) (dPure : Core.Pure d) (logLikSafe : Safe logLik Measure.Set.univ)
    (siteSafe : Safe (crpSiteCode θ d logLik) Measure.Set.univ)
    (item : Nat) (z : List Nat) (input : (environment context).Carrier) :
    decodeListMeasure
        (Space.Monad.Laws.embed .prob (space (.list .nat))
          (meaning (crpSiteCode θ d logLik) siteSafe
            (FirstOrder.List.encode (element := .nat) z, item, input))) =
      if item < z.length then
        let w := PitmanYor.canon (z.eraseIdx item)
        let logs := FirstOrder.List.decode
          (meaning (slotLogWeightsCode θ d logLik)
            (slotLogWeightsCode_safe θPure dPure logLikSafe)
            (FirstOrder.List.encode (element := .nat) w, item, input))
        (Code.law (logs.map decodeLog)).map
          (fun slot => PitmanYor.insertCanon item w slot)
          (fun _ => Space.discrete_measurable _)
      else
        Measure.dirac (Space.discrete (List Nat)) z := by
  let envSite : (environment (.list .nat :: .nat :: context)).Carrier :=
    (FirstOrder.List.encode (element := .nat) z, item, input)
  let onTrue := reseatCode θ d logLik
  have onTrueSafe : Safe onTrue Measure.Set.univ :=
    Safe.bind (Safe.ret (deleteCanonCode_safe (Safe.var (.tail .head)) (Safe.var .head)))
      (Safe.bind (logCategoricalCode_safe
          (Safe.rename _ _ (slotLogWeightsCode_safe θPure dPure logLikSafe)))
        (Safe.ret (insertCanonCode_safe
          (Safe.var (.tail (.tail (.tail .head))))
          (Safe.var (.tail .head))
          (Safe.var .head))))
  let condVal : Val (.list .nat :: .nat :: context) .bool :=
    ch% item, seating ⊢ item < listLengthCode seating
  have condSafe : Safe condVal Measure.Set.univ :=
    Safe.binary _ (Safe.var (.tail .head)) (listLengthCode_safe (Safe.var .head))
  have hCond : meaning condVal condSafe envSite = Nat.blt item z.length := by
    unfold condVal
    rw [Safe.Values.binary_apply _ _ _ _ (Safe.var (.tail .head)) (listLengthCode_safe (Safe.var .head)),
      Safe.Values.var_apply, listLengthCode_apply (.var .head) (Safe.var .head),
      Safe.Values.var_apply]
    dsimp only [lookup, envSite, Space.first, Space.second, Hom.apply]
    rw [FirstOrder.List.decode_encode]
    rfl
  have hBranch : meaning (crpSiteCode θ d logLik) siteSafe envSite =
      cond (Nat.blt item z.length)
        (meaning onTrue onTrueSafe envSite)
        (Probability.pure (space (.list .nat)) (FirstOrder.List.encode (element := .nat) z)) := by
    let retHead : Code (.list .nat :: .nat :: context) .prob (.list .nat) :=
      Phrase.ret (.var .head)
    have hLeftSafe : Safe (onTrue.weaken .unit) Measure.Set.univ :=
      Safe.rename onTrue (Renaming.weaken .unit) onTrueSafe
    have hRightSafe : Safe (retHead.weaken .unit) Measure.Set.univ :=
      Safe.rename retHead (Renaming.weaken .unit) (Safe.ret (Safe.var .head))
    unfold crpSiteCode
    rw [Safe.Meaning.sumCases_everywhere _ _ _ siteSafe
        (Safe.ite condSafe (Safe.inl Safe.unit) (Safe.inr Safe.unit))
        (Safe.safe_restrict _ (fun _ _ => trivial) hLeftSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) hRightSafe)
        envSite]
    have hSel : meaning (.ite condVal (.inl .unit) (.inr .unit))
        (Safe.ite condSafe (Safe.inl Safe.unit) (Safe.inr Safe.unit)) envSite =
        cond (Nat.blt item z.length) (Sum.inl ()) (Sum.inr ()) := by
      rw [Safe.Values.ite_apply _ _ _ _ condSafe (Safe.inl Safe.unit) (Safe.inr Safe.unit),
        Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.inr_apply _ _ Safe.unit,
        Safe.Rules.unit_apply, hCond]
      rfl
    change Space.Operations.sumCases
        (meaning (.ite condVal (.inl .unit) (.inr .unit))
          (Safe.ite condSafe (Safe.inl Safe.unit) (Safe.inr Safe.unit)))
        (meaning (onTrue.weaken .unit) hLeftSafe)
        (meaning ((Phrase.ret (.var .head)).weaken .unit) hRightSafe) envSite = _
    rw [Space.Operations.sumCases_apply, hSel]
    cases Nat.blt item z.length with
    | true =>
        simp only [Bool.cond_true]
        exact rename_at onTrue onTrueSafe (Renaming.weaken .unit) hLeftSafe ((), envSite) envSite
          (fun _ => rfl)
    | false =>
        simp only [Bool.cond_false]
        exact (rename_at retHead (Safe.ret (Safe.var .head))
            (Renaming.weaken .unit) hRightSafe ((), envSite) envSite (fun _ => rfl)).trans
          (by rw [Safe.Rules.ret_everywhere_of _ _ (Safe.var .head) envSite, Safe.Values.var_apply]; rfl)
  rw [hBranch]
  cases hLt : Nat.blt item z.length with
  | false =>
      have hNot : ¬ item < z.length := fun h => by rw [Nat.blt_eq.mpr h] at hLt; cases hLt
      rw [Bool.cond_false, ite_eq_right hNot]
      change decodeListMeasure (Space.Monad.Laws.embed .prob (space (.list .nat))
        (Space.Monad.Laws.unit .prob (space (.list .nat))
          (FirstOrder.List.encode (element := .nat) z))) = _
      rw [Space.Laws.embed_unit .prob]
      exact decodeListMeasure_pure z
  | true =>
      have hYes : item < z.length := Nat.blt_eq.mp hLt
      rw [Bool.cond_true, ite_eq_left hYes]
      let w := PitmanYor.canon (z.eraseIdx item)
      have hwLen : w.length = z.length - 1 := by
        rw [PitmanYor.canon_length, List.length_eraseIdx_of_lt hYes]
      have hwBound : item ≤ w.length := by omega
      have hDel : meaning (deleteCanonCode (.var (.tail .head)) (.var .head))
          (deleteCanonCode_safe (Safe.var (.tail .head)) (Safe.var .head)) envSite =
          FirstOrder.List.encode (element := .nat) w := by
        rw [deleteCanonCode_apply _ _ (Safe.var (.tail .head)) (Safe.var .head) envSite,
          Safe.Values.var_apply, Safe.Values.var_apply]
        dsimp only [lookup, envSite, Space.first, Space.second, Hom.apply, Hom.comp]
        rw [FirstOrder.List.decode_encode]
      let logsCode : Val (.list .nat :: .list .nat :: .nat :: context) (.list LogWeight) :=
        (slotLogWeightsCode θ d logLik).rename (Renaming.lift (Renaming.weaken (.list .nat)))
      have logsSafe : Safe logsCode Measure.Set.univ :=
        Safe.rename _ _ (slotLogWeightsCode_safe θPure dPure logLikSafe)
      have hLogs : meaning logsCode logsSafe
          (FirstOrder.List.encode (element := .nat) w, envSite) =
          meaning (slotLogWeightsCode θ d logLik)
            (slotLogWeightsCode_safe θPure dPure logLikSafe)
            (FirstOrder.List.encode (element := .nat) w, item, input) :=
        rename_at _ (slotLogWeightsCode_safe θPure dPure logLikSafe) _ logsSafe _ _
          fun
            | .head => rfl
            | .tail .head => rfl
            | .tail (.tail _) => rfl
      let innerCode : Code (.list .nat :: .list .nat :: .nat :: context) .prob (.list .nat) :=
        Code.bind (logCategoricalCode logsCode)
          (.ret (insertCanonCode (.var (.tail (.tail (.tail .head))))
            (.var (.tail .head)) (.var .head)))
      have innerSafe : Safe innerCode Measure.Set.univ :=
        Safe.bind (logCategoricalCode_safe logsSafe)
          (Safe.ret (insertCanonCode_safe
            (Safe.var (.tail (.tail (.tail .head))))
            (Safe.var (.tail .head))
            (Safe.var .head)))
      have hOuter : Space.Monad.Laws.embed .prob (space (.list .nat))
          (meaning onTrue onTrueSafe envSite) =
          Space.Monad.Laws.embed .prob (space (.list .nat))
            (meaning innerCode innerSafe
              (FirstOrder.List.encode (element := .nat) w, envSite)) := by
        change Space.Monad.Laws.embed (Grade.join .prob .prob) (space (.list .nat))
            (meaning onTrue onTrueSafe envSite) = _
        rw [Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob)
            (.ret (deleteCanonCode (.var (.tail .head)) (.var .head))) innerCode
            onTrueSafe
            (Safe.ret (deleteCanonCode_safe (Safe.var (.tail .head)) (Safe.var .head)))
            innerSafe envSite,
          Safe.Rules.ret_everywhere_of _ _
            (deleteCanonCode_safe (Safe.var (.tail .head)) (Safe.var .head)) envSite]
        change SFinite.bind
            (Space.Monad.Laws.embed .prob (space (.list .nat))
              (Space.Monad.Laws.unit .prob (space (.list .nat)) _)) _ = _
        rw [Space.Laws.embed_unit .prob, SFinite.pure_bind, hDel]
        rfl
      rw [hOuter]
      have hInner : Space.Monad.Laws.embed .prob (space (.list .nat))
          (meaning innerCode innerSafe
            (FirstOrder.List.encode (element := .nat) w, envSite)) =
          SFinite.bind
            (Space.Monad.Laws.embed .prob (space .nat)
              (meaning (logCategoricalCode logsCode) (logCategoricalCode_safe logsSafe)
                (FirstOrder.List.encode (element := .nat) w, envSite)))
            (Hom.comp (Space.Monad.Laws.embed .prob (space (.list .nat)))
              (Hom.comp
                (meaning (.ret (insertCanonCode (.var (.tail (.tail (.tail .head))))
                  (.var (.tail .head)) (.var .head)))
                  (Safe.ret (insertCanonCode_safe
                    (Safe.var (.tail (.tail (.tail .head))))
                    (Safe.var (.tail .head))
                    (Safe.var .head))))
                (Space.pair (Hom.identity (space .nat))
                  (Hom.constant _ _ (FirstOrder.List.encode (element := .nat) w, envSite))))) := by
        change Space.Monad.Laws.embed (Grade.join .prob .prob) (space (.list .nat))
            (meaning innerCode innerSafe _) = _
        exact Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) _ _ innerSafe
          (logCategoricalCode_safe logsSafe)
          (Safe.ret (insertCanonCode_safe
            (Safe.var (.tail (.tail (.tail .head))))
            (Safe.var (.tail .head))
            (Safe.var .head))) _
      rw [hInner]
      have hCat := logCategoricalCode_law logsCode logsSafe (logCategoricalCode_safe logsSafe)
        (FirstOrder.List.encode (element := .nat) w, envSite)
      rw [hLogs] at hCat
      unfold decodeListMeasure
      apply Measure.ext
      intro set hSet
      have hPre : (space (.list .nat)).toMeasurable.Measurable
          (Set.preimage (FirstOrder.List.decode (element := .nat)) set) :=
        @RePPL.Distributions.Stick.History.history_discrete_measurable set hSet
      let natRegion : Set (space .nat).Carrier :=
        Set.preimage (Space.Comparison.toAtomic FirstOrder.nat).apply
          (Set.preimage (fun slot => PitmanYor.insertCanon item (PitmanYor.canon (z.eraseIdx item)) slot) set)
      have hNatPre : (space .nat).toMeasurable.Measurable natRegion :=
        @FirstOrder.Values.toAtomic_measurable .nat FirstOrder.nat _ (Space.discrete_measurable _)
      rw [Measure.map_apply _ _ _ hSet, SFinite.bind_val,
        Measure.bind_apply _ _ @hPre,
        Measure.map_apply _ _ _ hSet, ← hCat,
        Measure.map_apply _ (Space.Comparison.toAtomic FirstOrder.nat).apply
          (FirstOrder.Values.toAtomic_measurable FirstOrder.nat) (Space.discrete_measurable _)]
      have hRhsEq := apply_eq_lintegral_indicator
        ((Space.Monad.Laws.embed .prob (space .nat)
          (meaning (logCategoricalCode logsCode) (logCategoricalCode_safe logsSafe)
            (FirstOrder.List.encode (element := .nat) w, envSite))).val)
        @hNatPre
      refine Eq.trans ?_ hRhsEq.symm
      refine lintegral_congr _ fun slot => ?_
      have hContAt :
          (Hom.comp (Space.Monad.Laws.embed .prob (space (.list .nat)))
            (Hom.comp
              (meaning (.ret (insertCanonCode (.var (.tail (.tail (.tail .head))))
                (.var (.tail .head)) (.var .head)))
                (Safe.ret (insertCanonCode_safe
                  (Safe.var (.tail (.tail (.tail .head))))
                  (Safe.var (.tail .head))
                  (Safe.var .head))))
              (Space.pair (Hom.identity (space .nat))
                (Hom.constant _ _ (FirstOrder.List.encode (element := .nat) w, envSite))))) slot =
          SFinite.pure (space (.list .nat))
            (FirstOrder.List.encode (element := .nat) (PitmanYor.insertCanon item w slot)) := by
        change Space.Monad.Laws.embed .prob (space (.list .nat))
            (meaning (.ret (insertCanonCode (.var (.tail (.tail (.tail .head))))
              (.var (.tail .head)) (.var .head)))
              (Safe.ret (insertCanonCode_safe
                (Safe.var (.tail (.tail (.tail .head))))
                (Safe.var (.tail .head))
                (Safe.var .head)))
              (slot, FirstOrder.List.encode (element := .nat) w, envSite)) = _
        rw [Safe.Rules.ret_everywhere_of _ _
            (insertCanonCode_safe
              (Safe.var (.tail (.tail (.tail .head))))
              (Safe.var (.tail .head))
              (Safe.var .head))]
        change Space.Monad.Laws.embed .prob (space (.list .nat))
            (Space.Monad.Laws.unit .prob (space (.list .nat)) _) = _
        rw [Space.Laws.embed_unit .prob]
        congr 1
        refine (insertCanonCode_apply _ _ _
            (Safe.var (.tail (.tail (.tail .head))))
            (Safe.var (.tail .head))
            (Safe.var .head) _ ?_).trans ?_
        · rw [Safe.Values.var_apply, Safe.Values.var_apply]
          dsimp only [lookup, envSite, Space.first, Space.second, Hom.apply, Hom.comp]
          rw [FirstOrder.List.decode_encode]
          exact hwBound
        · rw [Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply]
          dsimp only [lookup, envSite, Space.first, Space.second, Hom.apply, Hom.comp]
          rw [FirstOrder.List.decode_encode]
      change ((Hom.comp (Space.Monad.Laws.embed .prob (space (.list .nat)))
          (Hom.comp
            (meaning (.ret (insertCanonCode (.var (.tail (.tail (.tail .head))))
              (.var (.tail .head)) (.var .head)))
              (Safe.ret (insertCanonCode_safe
                (Safe.var (.tail (.tail (.tail .head))))
                (Safe.var (.tail .head))
                (Safe.var .head))))
            (Space.pair (Hom.identity (space .nat))
              (Hom.constant _ _ (FirstOrder.List.encode (element := .nat) w, envSite))))) slot).val
          (Set.preimage (FirstOrder.List.decode (element := .nat)) set) =
        ennrealIndicator natRegion (fun _ => ENNReal.one) slot
      rw [hContAt, SFinite.pure_val]
      by_cases hIn : set (PitmanYor.insertCanon item w slot)
      · rw [Measure.dirac_apply_of_mem _ _ @hPre
            (by show set (FirstOrder.List.decode (FirstOrder.List.encode (element := .nat)
                  (PitmanYor.insertCanon item w slot)))
                rw [FirstOrder.List.decode_encode]; exact hIn),
          ennrealIndicator_of_mem (region := natRegion) (show natRegion slot from hIn)]
      · rw [Measure.dirac_apply_of_not_mem _ _ @hPre
            (by show ¬ set (FirstOrder.List.decode (FirstOrder.List.encode (element := .nat)
                  (PitmanYor.insertCanon item w slot)))
                rw [FirstOrder.List.decode_encode]; exact hIn),
          ennrealIndicator_of_not_mem (region := natRegion) (show ¬ natRegion slot from hIn)]

/-- Core invariance theorem: `crpSiteCode` leaves any collapsed Pitman–Yor / CRP
posterior target invariant at every runtime site index `item : ℕ`. -/
@[macro_inline, trust_claim] def crpSite_invariant {context : Ctx} {grade : Grade}
    {X : Core.Law.QSpace.{0}} {encode : Hom X (environment context)}
    {target : Code context grade (.list .nat)}
    (targetSafe : Safe target Measure.Set.univ)
    (θ d : Val context (.real .all))
    (θPure : Core.Pure θ) (dPure : Core.Pure d)
    (logLik : Val (.list .nat :: context) LogWeight)
    (logLikSafe : Safe logLik Measure.Set.univ)
    (count : X.Carrier → Nat)
    (regime : ∀ x, InfinitePY
      (meaning θ (Safe.of_pure θPure _) (encode x)).val
      (meaning d (Safe.of_pure dPure _) (encode x)).val)
    (posterior : ∀ x,
      decodeListMeasure
          (Space.Monad.Laws.embed grade (space (.list .nat))
            (meaning target targetSafe (encode x))) =
        (pyPriorMeasure _ _ (regime x) (count x)).withDensity
          (fun z => ENNReal.finite (decodeLog
            (meaning logLik logLikSafe
              (FirstOrder.List.encode (element := .nat) z, encode x))))) :
    Core.Law.LawAnswer
      (invariantAt (Weighted.Law.extendEncoding .nat encode) (.list .nat))
      (target.weaken .nat) where
  exhibit := crpSiteCode θ d logLik
  holds := by
    have weakSafe : Safe (target.weaken .nat) Measure.Set.univ :=
      Safe.rename target (Renaming.weaken .nat) targetSafe
    have siteSafe : Safe (crpSiteCode θ d logLik) Measure.Set.univ :=
      crpSiteCode_safe θPure dPure logLikSafe
    refine ⟨_, _, Core.Law.lawDenotation _ weakSafe, fun ⟨item, x⟩ => ?_, ⟨siteSafe, rfl⟩⟩
    let itemNat : Nat := item
    let input := encode x
    let θVal := (meaning θ (Safe.of_pure θPure _) input).val
    let dVal := (meaning d (Safe.of_pure dPure _) input).val
    let reg := regime x
    have hWeak : meaning (target.weaken .nat) weakSafe (item, input) =
        meaning target targetSafe input :=
      rename_at target targetSafe (Renaming.weaken .nat) weakSafe (item, input) input (fun _ => rfl)
    change SFinite.bind
        (Space.Monad.Laws.embed grade (space (.list .nat))
          (meaning (target.weaken .nat) weakSafe (item, input)))
        (sectionLaw (Hom.comp (Space.Monad.Laws.embed .prob (space (.list .nat)))
          (meaning (crpSiteCode θ d logLik) siteSafe)) (item, input)) =
      Space.Monad.Laws.embed grade (space (.list .nat))
        (meaning (target.weaken .nat) weakSafe (item, input))
    rw [hWeak]
    apply decodeListMeasure_injective
    rw [decodeListMeasure_bind, posterior x]
    let siteK : Kernel (Space.discrete (List Nat)) (Space.discrete (List Nat)) :=
      { toFun := fun z =>
          decodeListMeasure
            (Space.Monad.Laws.embed .prob (space (.list .nat))
              (meaning (crpSiteCode θ d logLik) siteSafe
                (FirstOrder.List.encode (element := .nat) z, item, input)))
        measurable := fun _ _ => Space.discrete_measurable _ }
    change ((pyPriorMeasure θVal dVal reg (count x)).withDensity _).bind siteK = _
    by_cases hIn : itemNat < count x
    · obtain ⟨m, hm⟩ : ∃ m, count x = m + 1 := ⟨count x - 1, by omega⟩
      have hLtM : itemNat < m + 1 := hm ▸ hIn
      let i : Fin (m + 1) := ⟨itemNat, hLtM⟩
      let F := (Finite.pyFinite reg).site (pySite reg)
        (fun _ _ => Space.discrete_measurable _) (Finite.pySlot_of_mem reg)
        (Finite.pySiteDelete reg) m i (m + 1) (Finite.pySlots_length reg m)
      let toListV : patternView.V (m + 1) → List Nat := fun y => toList y
      let ofSeatingV : List Nat → patternView.V (m + 1) := fun z => ofSeating (m + 1) z
      have toListV_meas :
          MeasurableMap (patternView.space (m + 1)) (Space.discrete (List Nat)) toListV :=
        fun _ => Space.discrete_measurable _
      have ofSeatingV_meas :
          MeasurableMap (Space.discrete (List Nat)) (patternView.space (m + 1)) ofSeatingV :=
        fun _ => Space.discrete_measurable _
      let factor : patternView.V m → Nat → NNReal := fun c a =>
        decodeLog (meaning logLik logLikSafe
          (FirstOrder.List.encode (element := .nat) (insertCanon itemNat (toList c) a), input))
      let dens : patternView.V (m + 1) → ENNReal := fun y =>
        ENNReal.finite (decodeLog (meaning logLik logLikSafe
          (FirstOrder.List.encode (element := .nat) (toListV y), input)))
      let postFin : Measure (patternView.space (m + 1)) :=
        (pyPatternMeasure θVal dVal reg (m + 1)).withDensity dens
      have hPushPost : postFin.map toListV toListV_meas =
          (pyPriorMeasure θVal dVal reg (count x)).withDensity
            (fun z => ENNReal.finite (decodeLog (meaning logLik logLikSafe
              (FirstOrder.List.encode (element := .nat) z, input)))) := by
        rw [hm]
        apply Measure.ext
        intro s hs
        rw [Measure.map_apply _ toListV toListV_meas hs,
          Measure.withDensity_apply _ _ (toListV_meas hs),
          Measure.withDensity_apply _ _ hs,
          ← pyPatternMeasure_map_toList reg (m + 1),
          ← lintegral_indicator _ _ (toListV_meas hs),
          ← lintegral_indicator _ _ hs,
          lintegral_map _ toListV toListV_meas (fun _ => Space.discrete_measurable _)]
        refine lintegral_congr _ fun y => ?_
        by_cases hy : s (toListV y)
        · rw [ennrealIndicator_of_mem (show Set.preimage toListV s y from hy),
            ennrealIndicator_of_mem hy]
        · rw [ennrealIndicator_of_not_mem (show ¬ Set.preimage toListV s y from hy),
            ennrealIndicator_of_not_mem hy]
      have hDisint : postFin =
          ((pyPatternMeasure θVal dVal reg m).withDensity (fun _ => ENNReal.one)).bind
            (F.reweight factor).mass :=
        Exchangeable.collapsed_site (py_exchangeable reg) (pySite reg) (Finite.pyFinite reg)
          (fun _ _ => Space.discrete_measurable _) rfl (Finite.pySlot_of_mem reg)
          (Finite.pySiteDelete reg) m i (m + 1) (Finite.pySlots_length reg m)
          (density := dens) (outer := fun _ => ENNReal.one) (factor := factor)
          fun c _ a _ => by
            unfold dens factor toListV
            rw [ENNReal.one_mul]
            change _ = ENNReal.finite (decodeLog (meaning logLik logLikSafe
              (FirstOrder.List.encode (element := .nat)
                (insertCanon i.val (toList c) a), input)))
            rw [show toList ((pySite reg).insert m i c a) = insertCanon i.val (toList c) a from
              toList_ofSeating (insertCanon_length i.val (toList_length c) a)]
      let moveFin : Kernel (patternView.space (m + 1)) (patternView.space (m + 1)) :=
        { toFun := fun y =>
            (siteK (toListV y)).map ofSeatingV ofSeatingV_meas
          measurable := fun _ _ => Space.discrete_measurable _ }
      have hMoveAgrees : ∀ y, (F.reweight factor).total ((F.reweight factor).delete y) ≠ NNReal.zero →
          moveFin y = (F.reweight factor).draw ((F.reweight factor).delete y) := by
        intro y hPos
        let c := (F.reweight factor).delete y
        let yFin : Fin (m + 1) → Nat := y
        have hCValid : Valid (toList c) := pattern_valid (eraseAt i yFin)
        have hCLen : (toList c).length = m := toList_length c
        have hW : PitmanYor.canon ((toListV y).eraseIdx itemNat) = toList c := by
          change PitmanYor.canon ((toList yFin).eraseIdx itemNat) = toList (pattern (eraseAt i yFin))
          rw [toList_pattern, toList_eraseAt]
        have hSite : siteK (toListV y) =
            (Code.law ((FirstOrder.List.decode
              (meaning (slotLogWeightsCode θ d logLik)
                (slotLogWeightsCode_safe θPure dPure logLikSafe)
                (FirstOrder.List.encode (element := .nat) (toList c), itemNat, input))).map decodeLog)).map
              (fun slot => PitmanYor.insertCanon itemNat (toList c) slot)
              (fun _ => Space.discrete_measurable _) := by
          show decodeListMeasure _ = _
          rw [crpSiteCode_measure θ d logLik θPure dPure logLikSafe siteSafe itemNat (toListV y) input,
            show (toListV y).length = m + 1 from toList_length yFin, ite_eq_left hLtM, hW]
        let ws := (FirstOrder.List.decode
          (meaning (slotLogWeightsCode θ d logLik)
            (slotLogWeightsCode_safe θPure dPure logLikSafe)
            (FirstOrder.List.encode (element := .nat) (toList c), itemNat, input))).map decodeLog
        have hWs : ws = (List.range (tables (toList c) + 1)).map fun a =>
            NNReal.mul (NNReal.ofReal (seatFactor θVal dVal (toList c) a)) (factor c a) :=
          slotLogWeightsCode_apply θ d logLik θPure dPure logLikSafe (toList c) hCValid itemNat
            (by omega) input
        have hSlots : (F.reweight factor).slots c = List.range ws.length := by
          change List.range (min (tables ((pyUrn θVal dVal).stat (pyUrn θVal dVal).init (toList c)))
            ((pyUrn θVal dVal).stat (pyUrn θVal dVal).init (toList c)).length + 1) = _
          rw [py_stat_init, Nat.min_eq_left hCValid.tables_le_length, hWs, List.length_map,
            List.length_range]
        have hWeights : ∀ a, a < ws.length → ws.getD a NNReal.zero = (F.reweight factor).weight c a := by
          intro a ha
          have hLtA : a < tables (toList c) + 1 := by
            rw [hWs, List.length_map, List.length_range] at ha
            exact ha
          rw [hWs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hLtA]
          change NNReal.mul (NNReal.ofReal (seatFactor θVal dVal (toList c) a)) (factor c a) =
            NNReal.mul
              (ENNReal.finitePart (pyKernel θVal dVal
                ((pyUrn θVal dVal).stat (pyUrn θVal dVal).init (toList c)) (· = a)))
              (factor c a)
          rw [py_stat_init, pyKernel_singleton_finitePart reg hCValid a]
        have hComp : moveFin y = (Code.law ws).map ((F.reweight factor).insert c)
            (fun _ => Space.discrete_measurable _) := by
          change (siteK (toListV y)).map ofSeatingV ofSeatingV_meas = _
          rw [hSite]
          exact Measure.map_comp (Code.law ws)
            (fun slot => PitmanYor.insertCanon itemNat (toList c) slot) ofSeatingV
            (fun _ => Space.discrete_measurable _) ofSeatingV_meas
        rw [hComp]
        exact map_runtime_law_to_draw (F.reweight factor) c ws hSlots hWeights hPos
      have hValidAe : ((pyPatternMeasure θVal dVal reg m).withDensity (fun _ => ENNReal.one)).AE
          (F.reweight factor).Valid :=
        (SiteTransport.view_valid (pySite reg) (fun _ _ => Space.discrete_measurable _) rfl m).withDensity _
      have hInvFin : postFin.bind moveFin = postFin :=
        (F.reweight factor).invariant_of_agrees hDisint hValidAe moveFin hMoveAgrees
      have hPushMove : ∀ y : patternView.V (m + 1),
          (moveFin y).map toListV toListV_meas = siteK (toListV y) := by
        intro y
        let yFin : Fin (m + 1) → Nat := y
        change ((siteK (toListV y)).map ofSeatingV ofSeatingV_meas).map toListV toListV_meas =
          siteK (toListV y)
        rw [Measure.map_comp _ ofSeatingV toListV ofSeatingV_meas toListV_meas]
        have hSite : siteK (toListV y) =
            (Code.law ((FirstOrder.List.decode
              (meaning (slotLogWeightsCode θ d logLik)
                (slotLogWeightsCode_safe θPure dPure logLikSafe)
                (FirstOrder.List.encode (element := .nat) (PitmanYor.canon ((toListV y).eraseIdx itemNat)),
                  itemNat, input))).map decodeLog)).map
              (fun slot => PitmanYor.insertCanon itemNat (PitmanYor.canon ((toListV y).eraseIdx itemNat)) slot)
              (fun _ => Space.discrete_measurable _) := by
          show decodeListMeasure _ = _
          rw [crpSiteCode_measure θ d logLik θPure dPure logLikSafe siteSafe itemNat (toListV y) input,
            show (toListV y).length = m + 1 from toList_length yFin, ite_eq_left hLtM]
        rw [hSite, Measure.map_comp _ _ _ (fun _ => Space.discrete_measurable _)
          (fun _ => Space.discrete_measurable _)]
        have hWLen : (PitmanYor.canon ((toListV y).eraseIdx itemNat)).length = m := by
          rw [PitmanYor.canon_length,
            List.length_eraseIdx_of_lt (by rw [show (toListV y).length = m + 1 from toList_length yFin]; exact hLtM),
            show (toListV y).length = m + 1 from toList_length yFin]
          rfl
        have hFn : (fun slot => toListV (ofSeatingV
            (PitmanYor.insertCanon itemNat (PitmanYor.canon ((toListV y).eraseIdx itemNat)) slot))) =
            fun slot => PitmanYor.insertCanon itemNat (PitmanYor.canon ((toListV y).eraseIdx itemNat)) slot := by
          funext slot
          exact toList_ofSeating (insertCanon_length itemNat hWLen slot)
        apply Measure.ext
        intro s hs
        rw [Measure.map_apply _ _ _ hs, Measure.map_apply _ _ _ hs]
        exact congrArg (Code.law _) (by funext slot; exact congrArg s (congrFun hFn slot))
      rw [← hPushPost]
      apply Measure.ext
      intro set hSet
      have hRhs : (postFin.map toListV toListV_meas) set =
          lintegral postFin fun y => moveFin y (Set.preimage toListV set) :=
        calc (postFin.map toListV toListV_meas) set
          _ = postFin (Set.preimage toListV set) := Measure.map_apply _ toListV toListV_meas hSet
          _ = (postFin.bind moveFin) (Set.preimage toListV set) :=
                congrArg (fun μ => μ (Set.preimage toListV set)) hInvFin.symm
          _ = lintegral postFin fun y => moveFin y (Set.preimage toListV set) :=
                Measure.bind_apply _ _ (toListV_meas hSet)
      rw [Measure.bind_apply _ _ hSet,
        lintegral_map _ toListV toListV_meas (fun _ => Space.discrete_measurable _), hRhs]
      refine lintegral_congr _ fun y => ?_
      rw [← hPushMove y, Measure.map_apply _ toListV toListV_meas hSet]
    · apply Measure.ext
      intro set hSet
      rw [Measure.bind_apply _ _ hSet,
        lintegral_withDensity _ (fun _ => Space.discrete_measurable _)
          (fun _ => Space.discrete_measurable _),
        Measure.withDensity_apply _ _ hSet,
        ← lintegral_indicator _ _ hSet]
      have hLenAe : (pyPriorMeasure θVal dVal reg (count x)).AE fun z => z.length = count x := by
        unfold pyPriorMeasure
        rw [Measure.ae_map_iff _ (fun _ => historySpace_nat_measurable (count x) _)
          (Space.discrete_measurable _)]
        exact Measure.ae_of_forall fun ys => toList_length ys
      refine lintegral_congr_ae (hLenAe.mono fun z hLen => ?_)
      have hNot : ¬ itemNat < z.length := hLen ▸ hIn
      have hDirac : siteK z = Measure.dirac (Space.discrete (List Nat)) z := by
        show decodeListMeasure _ = _
        rw [crpSiteCode_measure θ d logLik θPure dPure logLikSafe siteSafe itemNat z input,
          ite_eq_right hNot]
      dsimp only
      rw [hDirac]
      by_cases hMem : set z
      · rw [Measure.dirac_apply_of_mem _ _ hSet hMem, ennrealIndicator_of_mem hMem, ENNReal.mul_one]
      · rw [Measure.dirac_apply_of_not_mem _ _ hSet hMem, ennrealIndicator_of_not_mem hMem,
          ENNReal.mul_zero]

/-- Full `O(1)`-AST collapsed Pitman–Yor / CRP Gibbs coordinate sweep over a runtime
position list `positions` (e.g. `rangePositionsCode n`). -/
@[macro_inline, trust_claim] def crpSweep {context : Ctx} {grade : Grade}
    {X : Core.Law.QSpace.{0}} {encode : Hom X (environment context)}
    {target : Code context grade (.list .nat)}
    (targetSafe : Safe target Measure.Set.univ)
    (positions : Val context (.list .nat))
    (positionsSafe : Safe positions Measure.Set.univ)
    (θ d : Val context (.real .all))
    (θPure : Core.Pure θ) (dPure : Core.Pure d)
    (logLik : Val (.list .nat :: context) LogWeight)
    (logLikSafe : Safe logLik Measure.Set.univ)
    (count : X.Carrier → Nat)
    (regime : ∀ x, InfinitePY
      (meaning θ (Safe.of_pure θPure _) (encode x)).val
      (meaning d (Safe.of_pure dPure _) (encode x)).val)
    (posterior : ∀ x,
      decodeListMeasure
          (Space.Monad.Laws.embed grade (space (.list .nat))
            (meaning target targetSafe (encode x))) =
        (pyPriorMeasure _ _ (regime x) (count x)).withDensity
          (fun z => ENNReal.finite (decodeLog
            (meaning logLik logLikSafe
              (FirstOrder.List.encode (element := .nat) z, encode x))))) :
    Core.Law.LawAnswer (invariantAt encode (.list .nat)) target :=
  MCMC.Invariant.Sweep.sweepAt targetSafe positionsSafe
    (crpSite_invariant targetSafe θ d θPure dPure logLik logLikSafe count regime posterior)

end CRPGibbsSite

section ProductLifting

def fstSubst {context : Ctx} {left right : Ty} :
    Substitution (left :: right :: context) (.product left right :: context)
  | _, .head => .projectFirst (.var .head)
  | _, .tail .head => .projectSecond (.var .head)
  | _, .tail (.tail v) => .var (.tail v)

theorem fstSubst_safe {context : Ctx} {left right : Ty} :
    ∀ {ty : Ty} (v : Var (left :: right :: context) ty), Safe (fstSubst v) Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail .head => Safe.projectSecond (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

/-- Lift a conditional kernel on the first coordinate `left` given `right` to `.product left right`. -/
@[reducible] def liftFstCode {context : Ctx} {left right : Ty}
    (step : Code (left :: right :: context) .prob left) :
    Code (.product left right :: context) .prob (.product left right) :=
  let sample := step.subst fstSubst
  ch% pair ⊢ do
    let first ← sample
    return (first, pair.2)

theorem liftFstCode_safe {context : Ctx} {left right : Ty}
    {step : Code (left :: right :: context) .prob left} (stepSafe : Safe step Measure.Set.univ) :
    Safe (liftFstCode step) Measure.Set.univ :=
  Safe.bind (Safe.subst step fstSubst fstSubst_safe stepSafe)
    (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))

/-- Lift a first-coordinate conditional-invariant kernel onto a product target. -/
@[macro_inline, trust_claim] def invariantFst {context : Ctx} {grade : Grade} {left right : Ty}
    {X : Core.Law.QSpace.{0}} {encode : Hom X (environment context)}
    {target : Code context grade (.product left right)}
    (targetSafe : Safe target Measure.Set.univ)
    (step : Code (left :: right :: context) .prob left)
    (stepSafe : Safe step Measure.Set.univ)
    (marginal : X.Carrier → SFinite.Law (space right))
    (condLaw : X.Carrier → Hom (space right) (SFinite.object (space left)))
    (liftLeft : X.Carrier → Hom (space right) (SFinite.object (space (.product left right))))
    (liftLeft_apply : ∀ x b, liftLeft x b =
      SFinite.map (Space.pair (Hom.identity (space left)) (Hom.constant _ _ b)) (condLaw x b))
    (disint : ∀ x,
      Space.Monad.Laws.embed grade (space (.product left right))
          (meaning target targetSafe (encode x)) =
        SFinite.bind (marginal x) (liftLeft x))
    (condInv : ∀ x b,
      SFinite.bind (condLaw x b)
          (sectionLaw (Hom.comp (Space.Monad.Laws.embed .prob (space left))
            (meaning step stepSafe)) (b, encode x)) =
        condLaw x b) :
    Core.Law.LawAnswer (invariantAt encode (.product left right)) target where
  exhibit := liftFstCode step
  holds := by
    have liftedSafe := liftFstCode_safe stepSafe
    refine ⟨_, _, Core.Law.lawDenotation target targetSafe, fun x => ?_, ⟨liftedSafe, rfl⟩⟩
    let input := encode x
    let kSec : Hom (space (.product left right)) (SFinite.object (space (.product left right))) :=
      sectionLaw (Hom.comp (Space.Monad.Laws.embed .prob (space (.product left right)))
        (meaning (liftFstCode step) liftedSafe)) input
    have hKSec : ∀ a b, kSec (a, b) =
        SFinite.map (Space.pair (Hom.identity (space left)) (Hom.constant _ _ b))
          (sectionLaw (Hom.comp (Space.Monad.Laws.embed .prob (space left))
            (meaning step stepSafe)) (b, input) a) := by
      intro a b
      change Space.Monad.Laws.embed (Grade.join .prob .prob) (space (.product left right))
        (meaning (liftFstCode step) liftedSafe ((a, b), input)) = _
      rw [Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) _ _ liftedSafe
        (Safe.subst step fstSubst fstSubst_safe stepSafe)
        (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))) ((a, b), input)]
      have hSubst : meaning (step.subst fstSubst)
          (Safe.subst step fstSubst fstSubst_safe stepSafe) ((a, b), input) =
          meaning step stepSafe (a, b, input) := by
        refine subst_at step stepSafe fstSubst fstSubst_safe _ ((a, b), input) (a, b, input) ?_
        intro ty v
        cases v with
        | head =>
            exact (Safe.Rules.projectFirst_apply (context := .product left right :: context)
              (.var .head) (Safe.projectFirst (Safe.var .head)) (Safe.var .head)
              ((a, b), input)).trans (by rw [Safe.Values.var_apply]; rfl)
        | tail v =>
            cases v with
            | head =>
                exact (Safe.Rules.projectSecond_apply (context := .product left right :: context)
                  (.var .head) (Safe.projectSecond (Safe.var .head)) (Safe.var .head)
                  ((a, b), input)).trans (by rw [Safe.Values.var_apply]; rfl)
            | tail v => exact Safe.Values.var_apply _ _ _
      rw [hSubst]
      have hCont :
          Hom.comp (Space.Monad.Laws.embed .prob (space (.product left right)))
            (Hom.comp
              (meaning (.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))))
                (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))))
              (Space.pair (Hom.identity (space left)) (Hom.constant _ _ ((a, b), input)))) =
          Hom.comp (SFinite.unit (space (.product left right)))
            (Space.pair (Hom.identity (space left)) (Hom.constant _ _ b)) := by
        refine Hom.ext fun a' => ?_
        change Space.Monad.Laws.embed .prob (space (.product left right))
          (meaning (.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))))
            (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))
            (a', (a, b), input)) = _
        rw [Safe.Rules.ret_everywhere_of _ _ (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))]
        change Space.Monad.Laws.embed .prob (space (.product left right))
          (Space.Monad.Laws.unit .prob (space (.product left right)) _) = _
        rw [Space.Laws.embed_unit .prob,
          Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)),
          Safe.Rules.projectSecond_apply _ _ (Safe.var _),
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl
      rw [hCont]
      exact (SFinite.bind_map _ _ _).symm.trans (SFinite.bind_unit _)
    change SFinite.bind (Space.Monad.Laws.embed grade (space (.product left right))
      (meaning target targetSafe input)) kSec =
      Space.Monad.Laws.embed grade (space (.product left right))
        (meaning target targetSafe input)
    rw [disint x, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun b => ?_
    change SFinite.bind (liftLeft x b) kSec = _
    rw [liftLeft_apply x b, SFinite.bind_map]
    have hComp : Hom.comp kSec (Space.pair (Hom.identity (space left)) (Hom.constant _ _ b)) =
        Hom.comp (SFinite.map (Space.pair (Hom.identity (space left)) (Hom.constant _ _ b)))
          (sectionLaw (Hom.comp (Space.Monad.Laws.embed .prob (space left))
            (meaning step stepSafe)) (b, input)) :=
      Hom.ext fun a => hKSec a b
    rw [hComp, ← SFinite.map_bind, condInv x b]

def sndSubst {context : Ctx} {left right : Ty} :
    Substitution (right :: left :: context) (.product left right :: context)
  | _, .head => .projectSecond (.var .head)
  | _, .tail .head => .projectFirst (.var .head)
  | _, .tail (.tail v) => .var (.tail v)

theorem sndSubst_safe {context : Ctx} {left right : Ty} :
    ∀ {ty : Ty} (v : Var (right :: left :: context) ty), Safe (sndSubst v) Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

/-- Lift a conditional kernel on the second coordinate `right` given `left` to `.product left right`. -/
@[reducible] def liftSndCode {context : Ctx} {left right : Ty}
    (step : Code (right :: left :: context) .prob right) :
    Code (.product left right :: context) .prob (.product left right) :=
  let sample := step.subst sndSubst
  ch% pair ⊢ do
    let second ← sample
    return (pair.1, second)

theorem liftSndCode_safe {context : Ctx} {left right : Ty}
    {step : Code (right :: left :: context) .prob right} (stepSafe : Safe step Measure.Set.univ) :
    Safe (liftSndCode step) Measure.Set.univ :=
  Safe.bind (Safe.subst step sndSubst sndSubst_safe stepSafe)
    (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.var _)))

/-- Lift a second-coordinate conditional-invariant kernel onto a product target. -/
@[macro_inline, trust_claim] def invariantSnd {context : Ctx} {grade : Grade} {left right : Ty}
    {X : Core.Law.QSpace.{0}} {encode : Hom X (environment context)}
    {target : Code context grade (.product left right)}
    (targetSafe : Safe target Measure.Set.univ)
    (step : Code (right :: left :: context) .prob right)
    (stepSafe : Safe step Measure.Set.univ)
    (marginal : X.Carrier → SFinite.Law (space left))
    (condLaw : X.Carrier → Hom (space left) (SFinite.object (space right)))
    (liftRight : X.Carrier → Hom (space left) (SFinite.object (space (.product left right))))
    (liftRight_apply : ∀ x a, liftRight x a =
      SFinite.map (Space.pair (Hom.constant _ _ a) (Hom.identity (space right))) (condLaw x a))
    (disint : ∀ x,
      Space.Monad.Laws.embed grade (space (.product left right))
          (meaning target targetSafe (encode x)) =
        SFinite.bind (marginal x) (liftRight x))
    (condInv : ∀ x a,
      SFinite.bind (condLaw x a)
          (sectionLaw (Hom.comp (Space.Monad.Laws.embed .prob (space right))
            (meaning step stepSafe)) (a, encode x)) =
        condLaw x a) :
    Core.Law.LawAnswer (invariantAt encode (.product left right)) target where
  exhibit := liftSndCode step
  holds := by
    have liftedSafe := liftSndCode_safe stepSafe
    refine ⟨_, _, Core.Law.lawDenotation target targetSafe, fun x => ?_, ⟨liftedSafe, rfl⟩⟩
    let input := encode x
    let kSec : Hom (space (.product left right)) (SFinite.object (space (.product left right))) :=
      sectionLaw (Hom.comp (Space.Monad.Laws.embed .prob (space (.product left right)))
        (meaning (liftSndCode step) liftedSafe)) input
    have hKSec : ∀ a b, kSec (a, b) =
        SFinite.map (Space.pair (Hom.constant _ _ a) (Hom.identity (space right)))
          (sectionLaw (Hom.comp (Space.Monad.Laws.embed .prob (space right))
            (meaning step stepSafe)) (a, input) b) := by
      intro a b
      change Space.Monad.Laws.embed (Grade.join .prob .prob) (space (.product left right))
        (meaning (liftSndCode step) liftedSafe ((a, b), input)) = _
      rw [Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) _ _ liftedSafe
        (Safe.subst step sndSubst sndSubst_safe stepSafe)
        (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.var _))) ((a, b), input)]
      have hSubst : meaning (step.subst sndSubst)
          (Safe.subst step sndSubst sndSubst_safe stepSafe) ((a, b), input) =
          meaning step stepSafe (b, a, input) := by
        refine subst_at step stepSafe sndSubst sndSubst_safe _ ((a, b), input) (b, a, input) ?_
        intro ty v
        cases v with
        | head =>
            exact (Safe.Rules.projectSecond_apply (context := .product left right :: context)
              (.var .head) (Safe.projectSecond (Safe.var .head)) (Safe.var .head)
              ((a, b), input)).trans (by rw [Safe.Values.var_apply]; rfl)
        | tail v =>
            cases v with
            | head =>
                exact (Safe.Rules.projectFirst_apply (context := .product left right :: context)
                  (.var .head) (Safe.projectFirst (Safe.var .head)) (Safe.var .head)
                  ((a, b), input)).trans (by rw [Safe.Values.var_apply]; rfl)
            | tail v => exact Safe.Values.var_apply _ _ _
      rw [hSubst]
      have hCont :
          Hom.comp (Space.Monad.Laws.embed .prob (space (.product left right)))
            (Hom.comp
              (meaning (.ret (.pair (.projectFirst (.var (.tail .head))) (.var .head)))
                (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.var _))))
              (Space.pair (Hom.identity (space right)) (Hom.constant _ _ ((a, b), input)))) =
          Hom.comp (SFinite.unit (space (.product left right)))
            (Space.pair (Hom.constant _ _ a) (Hom.identity (space right))) := by
        refine Hom.ext fun b' => ?_
        change Space.Monad.Laws.embed .prob (space (.product left right))
          (meaning (.ret (.pair (.projectFirst (.var (.tail .head))) (.var .head)))
            (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.var _)))
            (b', (a, b), input)) = _
        rw [Safe.Rules.ret_everywhere_of _ _ (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.var _))]
        change Space.Monad.Laws.embed .prob (space (.product left right))
          (Space.Monad.Laws.unit .prob (space (.product left right)) _) = _
        rw [Space.Laws.embed_unit .prob,
          Safe.Rules.pair_apply _ _ _ (Safe.projectFirst (Safe.var _)) (Safe.var _),
          Safe.Rules.projectFirst_apply _ _ (Safe.var _),
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl
      rw [hCont]
      exact (SFinite.bind_map _ _ _).symm.trans (SFinite.bind_unit _)
    change SFinite.bind (Space.Monad.Laws.embed grade (space (.product left right))
      (meaning target targetSafe input)) kSec =
      Space.Monad.Laws.embed grade (space (.product left right))
        (meaning target targetSafe input)
    rw [disint x, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun a => ?_
    change SFinite.bind (liftRight x a) kSec = _
    rw [liftRight_apply x a, SFinite.bind_map]
    have hComp : Hom.comp kSec (Space.pair (Hom.constant _ _ a) (Hom.identity (space right))) =
        Hom.comp (SFinite.map (Space.pair (Hom.constant _ _ a) (Hom.identity (space right))))
          (sectionLaw (Hom.comp (Space.Monad.Laws.embed .prob (space right))
            (meaning step stepSafe)) (a, input)) :=
      Hom.ext fun b => hKSec a b
    rw [hComp, ← SFinite.map_bind, condInv x a]

end ProductLifting

end RePPL.Inference.MCMC.CRP

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
