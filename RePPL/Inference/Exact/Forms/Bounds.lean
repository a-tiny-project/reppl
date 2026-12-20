module

import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Inference.Core.Bounds
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
public import RePPL.Inference.Exact.Forms.MonteCarlo
public import RePPL.Inference.Exact.Forms.Qualifications
public import RePPL.Inference.Exact.Plan
public import Probability.Measure.Divergence.ChiSquare
public import Probability.Measure.Divergence.DataProcessing
public import Probability.Measure.Divergence.Jeffreys
public import Probability.Real.Grind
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

namespace RePPL.Inference.Exact.Forms.Bounds

open RePPL.Inference.Core
open RePPL.Inference.Core.Bounds
open RePPL.Inference.Exact.Requests
open RePPL.Inference.Exact.Plan
open RePPL.Inference.Exact.Forms.MonteCarlo
open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Divergence
open Probability.Analysis.Logarithm
open Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable
open RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Reduce RePPL.Ch.Meaning.Space
open RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section Bridge

variable {α τ : Type} {source : Space α} {tables : Space τ}

/-- Convert a `MonteCarlo.Estimator` to a `Core.Bounds.RealBoundEstimator`. -/
def ofMonteCarlo (est : Estimator source tables) :
    RealBoundEstimator source tables where
  draws := est.draws
  estimate := est.estimate

/-- Convert a `Core.Bounds.RealBoundEstimator` to a `MonteCarlo.Estimator`. -/
def toMonteCarlo (est : RealBoundEstimator source tables) :
    Estimator source tables where
  draws := est.draws
  estimate := est.estimate

/-- `MonteCarlo.unbiased` coincides identically with `Core.Bounds.unbiasedReal`. -/
@[trust_claim] theorem unbiased_iff_unbiasedReal (exact : α → Carrier)
    (est : Estimator source tables) :
    MonteCarlo.unbiased exact est ↔ unbiasedReal exact (ofMonteCarlo est) :=
  Iff.rfl

/-- Real bound estimator delivery as Church code, reusing `ChurchEstimator`. -/
@[implicit_reducible, trust_claim] noncomputable def churchRealBoundFamily {context : Ctx}
    {tableTy : Ty} (source : Space α) (environment : FirstOrderContext context)
    (table : FirstOrder tableTy) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Core.Request.Interface (RealBoundEstimator source table.space) where
  Exhibit := ChurchEstimator environment table
  realizes delivered estimator :=
    (∃ reading : FirstOrderInterpretation environment table delivered.draws,
        reading.kernel.precomp encode measurable = estimator.draws) ∧
      ∀ parameter tbl,
        (delivered.estimate.eval (tbl, encode parameter)).val = estimator.estimate parameter tbl

/-- Extended `Unit ⊕ ℝ` estimator as Church code: a probability program drawing
a table and a pure `Unit ⊕ ℝ` reading of it (`inl ()` witnessing `+∞` or `-∞`). -/
@[trust_claim] structure ChurchExtEstimator {context : Ctx} {tableTy : Ty}
    (environment : FirstOrderContext context) (table : FirstOrder tableTy) : Type where
  draws : context ⊢ Prob tableTy
  estimate : ChurchValue (FirstOrderContext.cons table environment) (.sum .unit (.real .all))

/-- Project a Church `Unit ⊕ ℝ` runtime value to `Unit ⊕ Carrier`. -/
def extSumToCarrier : (Ty.sum .unit (.real .all)).denote base → Unit ⊕ Carrier
  | .inl () => .inl ()
  | .inr v => .inr v.val

/-- Extended `Unit ⊕ ℝ` bound estimator delivery as Church code. -/
@[implicit_reducible, trust_claim] noncomputable def churchExtBoundFamily {context : Ctx}
    {tableTy : Ty} (source : Space α) (environment : FirstOrderContext context)
    (table : FirstOrder tableTy) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Core.Request.Interface (ExtBoundEstimator source table.space) where
  Exhibit := ChurchExtEstimator environment table
  realizes delivered estimator :=
    (∃ reading : FirstOrderInterpretation environment table delivered.draws,
        reading.kernel.precomp encode measurable = estimator.draws) ∧
      ∀ parameter tbl,
        extSumToCarrier (delivered.estimate.eval (tbl, encode parameter)) =
          estimator.estimate parameter tbl

/-- A real upper-bound estimator qualification on a real-valued anchor request. -/
scoped macro "UpperBound[" delivery:term "]" anchor:term:arg : term =>
  `(RePPL.Inference.Core.Guarantee.qualify $anchor $delivery
      RePPL.Inference.Core.Bounds.upperBoundReal)

/-- A real lower-bound estimator qualification on a real-valued anchor request. -/
scoped macro "LowerBound[" delivery:term "]" anchor:term:arg : term =>
  `(RePPL.Inference.Core.Guarantee.qualify $anchor $delivery
      RePPL.Inference.Core.Bounds.lowerBoundReal)

/-- A real two-sided sandwich qualification on a real-valued anchor request. -/
scoped macro "Sandwich[" deliveryL:term "," deliveryU:term "]" anchor:term:arg : term =>
  `(RePPL.Inference.Core.Guarantee.qualify $anchor
      (RePPL.Inference.Core.Bounds.pairInterface $deliveryL $deliveryU)
      RePPL.Inference.Core.Bounds.sandwichReal)

/-- A finite-real upper-bound qualification on an `EReal`-valued anchor request. -/
scoped macro "UpperBoundEReal[" delivery:term "]" anchor:term:arg : term =>
  `(RePPL.Inference.Core.Guarantee.qualify $anchor $delivery
      RePPL.Inference.Core.Bounds.upperBoundEReal)

/-- A finite-real lower-bound qualification on an `EReal`-valued anchor request. -/
scoped macro "LowerBoundEReal[" delivery:term "]" anchor:term:arg : term =>
  `(RePPL.Inference.Core.Guarantee.qualify $anchor $delivery
      RePPL.Inference.Core.Bounds.lowerBoundEReal)

/-- A two-sided finite-real sandwich qualification on an `EReal`-valued anchor. -/
scoped macro "SandwichEReal[" deliveryL:term "," deliveryU:term "]" anchor:term:arg : term =>
  `(RePPL.Inference.Core.Guarantee.qualify $anchor
      (RePPL.Inference.Core.Bounds.pairInterface $deliveryL $deliveryU)
      RePPL.Inference.Core.Bounds.sandwichEReal)

/-- An extended `Unit ⊕ ℝ` upper-bound qualification on an `EReal`-valued anchor. -/
scoped macro "UpperBoundExt[" delivery:term "]" anchor:term:arg : term =>
  `(RePPL.Inference.Core.Guarantee.qualify $anchor $delivery
      RePPL.Inference.Core.Bounds.upperBoundExt)

/-- An extended `Unit ⊕ ℝ` lower-bound qualification on an `EReal`-valued anchor. -/
scoped macro "LowerBoundExt[" delivery:term "]" anchor:term:arg : term =>
  `(RePPL.Inference.Core.Guarantee.qualify $anchor $delivery
      RePPL.Inference.Core.Bounds.lowerBoundExt)

/-- A two-sided extended `Unit ⊕ ℝ` sandwich qualification on an `EReal`-valued anchor. -/
scoped macro "SandwichExt[" deliveryL:term "," deliveryU:term "]" anchor:term:arg : term =>
  `(RePPL.Inference.Core.Guarantee.qualify $anchor
      (RePPL.Inference.Core.Bounds.pairInterface $deliveryL $deliveryU)
      RePPL.Inference.Core.Bounds.sandwichExt)

end Bridge

section ReplicateAveraging

variable {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- Replicate averaging (`vmap` over `count > 0` draws) preserves
`upperBoundReal` with the exact same expectation. -/
@[trust_claim] theorem monte_carlo_upperBoundReal (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {target : Env base context → Carrier}
    (bound : upperBoundReal target
      ⟨sampler.kernel, fun input sample =>
        (integrand.eval base integrandPure (sample, input)).val⟩) :
    upperBoundReal target
      ⟨(drawsFirstOrder count sampler).kernel, fun input table =>
        ((monteCarloEstimate count integrand).eval base
          (monteCarloEstimate_pure count environment result integrandPure)
          (table, input)).val⟩ := by
  intro input
  obtain ⟨m, hInt, hLe⟩ := bound input
  exact ⟨m, monte_carlo_delivers count positive sampler integrandPure input hInt, hLe⟩

/-- Replicate averaging (`vmap` over `count > 0` draws) preserves
`lowerBoundReal` with the exact same expectation. -/
@[trust_claim] theorem monte_carlo_lowerBoundReal (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {target : Env base context → Carrier}
    (bound : lowerBoundReal target
      ⟨sampler.kernel, fun input sample =>
        (integrand.eval base integrandPure (sample, input)).val⟩) :
    lowerBoundReal target
      ⟨(drawsFirstOrder count sampler).kernel, fun input table =>
        ((monteCarloEstimate count integrand).eval base
          (monteCarloEstimate_pure count environment result integrandPure)
          (table, input)).val⟩ := by
  intro input
  obtain ⟨m, hInt, hLe⟩ := bound input
  exact ⟨m, monte_carlo_delivers count positive sampler integrandPure input hInt, hLe⟩

/-- Replicate averaging (`vmap` over `count > 0` draws) preserves
`upperBoundEReal`. -/
@[trust_claim] theorem monte_carlo_upperBoundEReal (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {target : Env base context → EReal}
    (bound : upperBoundEReal target
      ⟨sampler.kernel, fun input sample =>
        (integrand.eval base integrandPure (sample, input)).val⟩) :
    upperBoundEReal target
      ⟨(drawsFirstOrder count sampler).kernel, fun input table =>
        ((monteCarloEstimate count integrand).eval base
          (monteCarloEstimate_pure count environment result integrandPure)
          (table, input)).val⟩ := by
  intro input
  obtain ⟨m, hInt, hLe⟩ := bound input
  exact ⟨m, monte_carlo_delivers count positive sampler integrandPure input hInt, hLe⟩

/-- Replicate averaging (`vmap` over `count > 0` draws) preserves
`lowerBoundEReal`. -/
@[trust_claim] theorem monte_carlo_lowerBoundEReal (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {target : Env base context → EReal}
    (bound : lowerBoundEReal target
      ⟨sampler.kernel, fun input sample =>
        (integrand.eval base integrandPure (sample, input)).val⟩) :
    lowerBoundEReal target
      ⟨(drawsFirstOrder count sampler).kernel, fun input table =>
        ((monteCarloEstimate count integrand).eval base
          (monteCarloEstimate_pure count environment result integrandPure)
          (table, input)).val⟩ := by
  intro input
  obtain ⟨m, hInt, hLe⟩ := bound input
  exact ⟨m, monte_carlo_delivers count positive sampler integrandPure input hInt, hLe⟩

/-- Replicate averaging preserves `sandwichEReal` across independent lower and
upper samplers. -/
@[trust_claim] theorem monte_carlo_sandwichEReal {tyL tyU : Ty}
    {resultL : FirstOrder tyL} {resultU : FirstOrder tyU}
    (countL countU : Nat) (posL : 0 < countL) (posU : 0 < countU)
    {progL : context ⊢ Prob tyL} {progU : context ⊢ Prob tyU}
    (samplerL : FirstOrderInterpretation environment resultL progL)
    (samplerU : FirstOrderInterpretation environment resultU progU)
    {intL : (context, tyL) ⊢ ℝ} {intU : (context, tyU) ⊢ ℝ}
    (pureL : Pure intL) (pureU : Pure intU)
    {target : Env base context → EReal}
    (sand : sandwichEReal target
      (⟨samplerL.kernel, fun input sample => (intL.eval base pureL (sample, input)).val⟩,
       ⟨samplerU.kernel, fun input sample => (intU.eval base pureU (sample, input)).val⟩)) :
    sandwichEReal target
      (⟨(drawsFirstOrder countL samplerL).kernel, fun input table =>
          ((monteCarloEstimate countL intL).eval base
            (monteCarloEstimate_pure countL environment resultL pureL) (table, input)).val⟩,
       ⟨(drawsFirstOrder countU samplerU).kernel, fun input table =>
          ((monteCarloEstimate countU intU).eval base
            (monteCarloEstimate_pure countU environment resultU pureU) (table, input)).val⟩) :=
  ⟨monte_carlo_lowerBoundEReal countL posL samplerL pureL sand.1,
   monte_carlo_upperBoundEReal countU posU samplerU pureU sand.2⟩

/-- Pure λCh payload extraction from a `Unit ⊕ ℝ` value (`inl () ↦ 0`, `inr v ↦ v`). -/
@[trust_claim] def extPayloadVal (integrand : (context, ty) ⊢ Unit ⊕ ℝ) : (context, ty) ⊢ ℝ :=
  ch%
    match integrand with
    | inl _ => 0
    | inr value => value

/-- Pure λCh missing-sentinel indicator (`inl () ↦ 1`, `inr _ ↦ 0` in `ℝ≥0`). -/
@[trust_claim] def extMissingFlagVal (integrand : (context, ty) ⊢ Unit ⊕ ℝ) :
    (context, ty) ⊢ ℝ≥0 :=
  ch%
    match integrand with
    | inl _ => 1
    | inr _ => 0

/-- Extended `Unit ⊕ ℝ` replicate average in λCh: propagates `inl ()` if any
replicate produces `inl ()`, and otherwise returns `inr` of the sample mean. -/
@[trust_claim] def monteCarloExtEstimate (count : Nat)
    (integrand : (context, ty) ⊢ Unit ⊕ ℝ) : (context, ty^[count]) ⊢ Unit ⊕ ℝ :=
  let missing := (extMissingFlagVal integrand).subst (entrySubstitution count)
  let estimate := monteCarloEstimate count (extPayloadVal integrand)
  ch%
    match toPositive? (toReal (∑ i : Fin [count], missing)) with
    | inl _ => inr estimate
    | inr _ => inl ()

@[trust_claim] theorem extPayloadVal_pure {integrand : (context, ty) ⊢ Unit ⊕ ℝ}
    (integrandPure : Pure integrand) : Pure (extPayloadVal integrand) := by
  change Phrase.admitted _ = true
  simp [extPayloadVal, Phrase.admitted, Ty.total, integrandPure]

@[trust_claim] theorem extMissingFlagVal_pure {integrand : (context, ty) ⊢ Unit ⊕ ℝ}
    (integrandPure : Pure integrand) : Pure (extMissingFlagVal integrand) := by
  change Phrase.admitted _ = true
  simp [extMissingFlagVal, Phrase.admitted, integrandPure]

@[trust_claim] theorem monteCarloExtEstimate_pure (count : Nat)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {integrand : (context, ty) ⊢ Unit ⊕ ℝ} (integrandPure : Pure integrand) :
    Pure (monteCarloExtEstimate count integrand) := by
  have flagSub : Pure ((extMissingFlagVal integrand).subst (entrySubstitution count)) :=
    subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
      (entrySubstitution_pure count environment result)
  have meanPure : Pure ((monteCarloEstimate count (extPayloadVal integrand)).rename
      (Renaming.weaken .unit)) :=
    (Phrase.admitted_rename _ _).trans
      (monteCarloEstimate_pure count environment result (extPayloadVal_pure integrandPure))
  change Phrase.admitted _ = true
  simp [monteCarloExtEstimate, Phrase.admitted, Phrase.weaken, Ty.total, flagSub, meanPure]

@[trust_claim] theorem extPayloadVal_eval {integrand : (context, ty) ⊢ Unit ⊕ ℝ}
    (integrandPure : Pure integrand) (sample : ty.denote base) (input : Env base context) :
    ((extPayloadVal integrand).eval base (extPayloadVal_pure integrandPure) (sample, input)).val =
      sumPayload (extSumToCarrier (integrand.eval base integrandPure (sample, input))) := by
  unfold extPayloadVal
  simp only [phrase_eval]
  cases integrand.eval base integrandPure (sample, input) with
  | inl u => cases u; exact Dedekind.ofRat_zero
  | inr v => simp only [Var.get]; rfl

@[trust_claim] theorem extMissingFlagVal_eval {integrand : (context, ty) ⊢ Unit ⊕ ℝ}
    (integrandPure : Pure integrand) (sample : ty.denote base) (input : Env base context) :
    (extMissingFlagVal integrand).eval base (extMissingFlagVal_pure integrandPure) (sample, input) =
      match extSumToCarrier (integrand.eval base integrandPure (sample, input)) with
      | .inl () => NNReal.one
      | .inr _ => NNReal.zero := by
  unfold extMissingFlagVal
  simp only [phrase_eval]
  cases integrand.eval base integrandPure (sample, input) with
  | inl u =>
      cases u
      exact NNReal.ofRat_one
  | inr v =>
      exact NNReal.ofRat_zero

private theorem listSum_nnreal_eq_zero_iff {entries : List NNReal} :
    NNReal.additiveLaws.listSum entries = NNReal.zero ↔ ∀ x ∈ entries, x = NNReal.zero := by
  induction entries with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | cons head tail ih =>
      show NNReal.add head (NNReal.additiveLaws.listSum tail) = NNReal.zero ↔ _
      rw [NNReal.add_eq_zero_iff, ih]
      constructor
      · intro ⟨hHead, hTail⟩ x hx
        cases hx with
        | head => exact hHead
        | tail _ hMem => exact hTail x hMem
      · intro hAll
        exact ⟨hAll head (.head _), fun x hx => hAll x (.tail _ hx)⟩

private theorem reduceAt_sum_nonneg_eq_listSum {count : Nat}
    (reading : Shape.Index [count] → NNReal) :
    base.reduceAt .sum .nonneg rfl reading =
      NNReal.additiveLaws.listSum ((Shape.enumerate [count]).map reading) := by
  apply NNReal.ext
  have hSum := reduceAt_sum_eq_listSum (domain := .nonneg) (shape := [count]) rfl reading
  have hHom := NNReal.additiveLaws.listSum_map_hom Dedekind.additiveLaws NNReal.toReal rfl
    (fun _ _ => rfl) (Shape.enumerate [count]) reading
  exact hSum.trans hHom.symm

@[trust_claim] theorem monteCarloExtEstimate_eval_inl_iff (count : Nat)
    {integrand : (context, ty) ⊢ Unit ⊕ ℝ} (integrandPure : Pure integrand)
    (table : Shape.Index [count] → ty.denote base) (input : Env base context) :
    extSumToCarrier ((monteCarloExtEstimate count integrand).eval base
        (monteCarloExtEstimate_pure count environment result integrandPure) (table, input)) =
        .inl () ↔
      ∃ index : Shape.Index [count],
        extSumToCarrier (integrand.eval base integrandPure (table index, input)) = .inl () := by
  have hpure := monteCarloExtEstimate_pure count environment result integrandPure
  revert hpure
  unfold monteCarloExtEstimate
  intro hpure
  simp only [phrase_eval, Syntax.Core.UnaryOp.eval]
  let flagSum : NNReal :=
    base.reduceAt .sum .nonneg rfl fun index : Shape.Index [count] =>
      ((extMissingFlagVal integrand).subst (entrySubstitution count)).eval base
        (subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
          (entrySubstitution_pure count environment result))
        (index, table, input)
  have flagEntry : ∀ index : Shape.Index [count],
      ((extMissingFlagVal integrand).subst (entrySubstitution count)).eval base
          (subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
            (entrySubstitution_pure count environment result))
          (index, table, input) =
        match extSumToCarrier (integrand.eval base integrandPure (table index, input)) with
        | .inl () => NNReal.one
        | .inr _ => NNReal.zero := by
    intro index
    have hSub :
        ((extMissingFlagVal integrand).subst (entrySubstitution count)).eval base
            (subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
              (entrySubstitution_pure count environment result))
            (index, table, input) =
          (extMissingFlagVal integrand).eval base (extMissingFlagVal_pure integrandPure)
            (table index, input) := by
      refine Phrase.eval_subst base (extMissingFlagVal integrand) (entrySubstitution count)
        (table index, input) (index, table, input) ?_ (extMissingFlagVal_pure integrandPure) _
      intro _ boundVar _
      cases boundVar with
      | head =>
          change Phrase.eval base (Val.tensorIndex (.var (.tail .head)) (.var .head)) _ _ = _
          simp only [phrase_eval, Var.get]
      | tail boundVar =>
          change Phrase.eval base (Val.var (.tail (.tail boundVar))) _ _ = _
          simp only [phrase_eval, Var.get]
    exact hSub.trans (extMissingFlagVal_eval integrandPure (table index) input)
  have flagSumZeroIff : flagSum = NNReal.zero ↔
      ∀ index : Shape.Index [count],
        extSumToCarrier (integrand.eval base integrandPure (table index, input)) ≠ .inl () := by
    dsimp only [flagSum]
    rw [reduceAt_sum_nonneg_eq_listSum, listSum_nnreal_eq_zero_iff]
    constructor
    · intro hAll index hInl
      have hMem := List.mem_map_of_mem (f := fun i =>
        ((extMissingFlagVal integrand).subst (entrySubstitution count)).eval base
          (subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
            (entrySubstitution_pure count environment result))
          (i, table, input)) (Shape.mem_enumerate [count] index)
      have hZero := hAll _ hMem
      rw [flagEntry index, hInl] at hZero
      exact NNReal.one_ne_zero hZero
    · intro hNone x hx
      obtain ⟨index, _, rfl⟩ := List.mem_map.mp hx
      rw [flagEntry index]
      cases hc : extSumToCarrier (integrand.eval base integrandPure (table index, input)) with
      | inl u => cases u; exact False.elim (hNone index hc)
      | inr _ => rfl
  by_cases pos : Dedekind.lt zero flagSum.val
  · have classified : base.classify .positive
        (base.reduce .sum (.real .nonneg rfl) fun index : Shape.Index [count] =>
          ((extMissingFlagVal integrand).subst (entrySubstitution count)).eval base
            (subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
              (entrySubstitution_pure count environment result))
            (index, table, input)).val = .inr ⟨flagSum.val, pos⟩ :=
      Ch.Carrier.Uniform.toPositive_of_positive pos
    simp only [classified]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    apply Classical.byContradiction
    intro hNotEx
    have hZero : flagSum = NNReal.zero := flagSumZeroIff.mpr fun i hi => hNotEx ⟨i, hi⟩
    rw [hZero] at pos
    exact Dedekind.lt_irrefl zero pos
  · have classified : base.classify .positive
        (base.reduce .sum (.real .nonneg rfl) fun index : Shape.Index [count] =>
          ((extMissingFlagVal integrand).subst (entrySubstitution count)).eval base
            (subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
              (entrySubstitution_pure count environment result))
            (index, table, input)).val = .inl () :=
      Ch.Carrier.Uniform.toPositive_of_not_positive pos
    have hZero : flagSum = NNReal.zero := by
      rcases NNReal.eq_zero_or_zero_lt flagSum with h0 | hpos
      · exact h0
      · exact absurd hpos pos
    simp only [classified]
    constructor
    · intro hInl
      cases hInl
    · intro ⟨index, hInl⟩
      exact False.elim (flagSumZeroIff.mp hZero index hInl)

@[trust_claim] theorem monteCarloExtEstimate_eval_of_all_inr (count : Nat)
    {integrand : (context, ty) ⊢ Unit ⊕ ℝ} (integrandPure : Pure integrand)
    (table : Shape.Index [count] → ty.denote base) (input : Env base context)
    (allInr : ∀ index : Shape.Index [count],
      extSumToCarrier (integrand.eval base integrandPure (table index, input)) ≠ .inl ()) :
    extSumToCarrier ((monteCarloExtEstimate count integrand).eval base
        (monteCarloExtEstimate_pure count environment result integrandPure) (table, input)) =
      .inr (((monteCarloEstimate count (extPayloadVal integrand)).eval base
        (monteCarloEstimate_pure count environment result (extPayloadVal_pure integrandPure))
        (table, input)).val) := by
  have hpure := monteCarloExtEstimate_pure count environment result integrandPure
  revert hpure
  unfold monteCarloExtEstimate
  intro hpure
  simp only [phrase_eval, Syntax.Core.UnaryOp.eval]
  let flagSum : NNReal :=
    base.reduceAt .sum .nonneg rfl fun index : Shape.Index [count] =>
      ((extMissingFlagVal integrand).subst (entrySubstitution count)).eval base
        (subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
          (entrySubstitution_pure count environment result))
        (index, table, input)
  have flagZero : flagSum = NNReal.zero := by
    dsimp only [flagSum]
    rw [reduceAt_sum_nonneg_eq_listSum, listSum_nnreal_eq_zero_iff]
    intro x hx
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp hx
    have hSub :
        ((extMissingFlagVal integrand).subst (entrySubstitution count)).eval base
            (subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
              (entrySubstitution_pure count environment result))
            (index, table, input) =
          (extMissingFlagVal integrand).eval base (extMissingFlagVal_pure integrandPure)
            (table index, input) := by
      refine Phrase.eval_subst base (extMissingFlagVal integrand) (entrySubstitution count)
        (table index, input) (index, table, input) ?_ (extMissingFlagVal_pure integrandPure) _
      intro _ boundVar _
      cases boundVar with
      | head =>
          change Phrase.eval base (Val.tensorIndex (.var (.tail .head)) (.var .head)) _ _ = _
          simp only [phrase_eval, Var.get]
      | tail boundVar =>
          change Phrase.eval base (Val.var (.tail (.tail boundVar))) _ _ = _
          simp only [phrase_eval, Var.get]
    rw [hSub, extMissingFlagVal_eval integrandPure (table index) input]
    cases hc : extSumToCarrier (integrand.eval base integrandPure (table index, input)) with
    | inl u => cases u; exact False.elim (allInr index hc)
    | inr _ => rfl
  have notPos : ¬ Dedekind.lt zero flagSum.val := by
    rw [flagZero]
    exact Dedekind.lt_irrefl zero
  have classified : base.classify .positive
      (base.reduce .sum (.real .nonneg rfl) fun index : Shape.Index [count] =>
        ((extMissingFlagVal integrand).subst (entrySubstitution count)).eval base
          (subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
            (entrySubstitution_pure count environment result))
          (index, table, input)).val = .inl () :=
    Ch.Carrier.Uniform.toPositive_of_not_positive notPos
  simp only [classified]
  change Sum.inr (((monteCarloEstimate count (extPayloadVal integrand)).rename
      (Renaming.weaken .unit)).eval base _ ((), table, input)).val = _
  rw [Phrase.eval_rename]
  simp only [JDen.comap, Renaming.eval_weaken]

@[trust_claim] theorem monteCarloExtEstimate_measurable (count : Nat)
    {integrand : (context, ty) ⊢ Unit ⊕ ℝ} {integrandPure : Pure integrand}
    (measurable : ValueMeasurable (FirstOrderContext.cons result environment)
      (.sum .unit (.real .all)) integrand integrandPure) :
    ValueMeasurable (FirstOrderContext.cons (.tensor [count] result) environment)
      (.sum .unit (.real .all))
      (monteCarloExtEstimate count integrand)
      (monteCarloExtEstimate_pure count environment result integrandPure) := by
  have payloadMeas : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .all) (extPayloadVal integrand) (extPayloadVal_pure integrandPure) :=
    ValueMeasurable.sumCases .unit (.real .all) measurable
      (ValueMeasurable.literal _ (.real .all) ⟨0, rfl⟩)
      (ValueMeasurable.var _ .head)
  have flagMeas : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .nonneg) (extMissingFlagVal integrand) (extMissingFlagVal_pure integrandPure) :=
    ValueMeasurable.sumCases .unit (.real .all) measurable
      (ValueMeasurable.literal _ (.real .nonneg) ⟨1, by decide⟩)
      (ValueMeasurable.literal _ (.real .nonneg) ⟨0, by decide⟩)
  have flagSubMeas : ValueMeasurable
      (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (.tensor [count] result) environment))
      (.real .nonneg) ((extMissingFlagVal integrand).subst (entrySubstitution count))
      (subst_pure (extMissingFlagVal_pure integrandPure) (entrySubstitution count)
        (entrySubstitution_pure count environment result)) :=
    ValueMeasurable.subst flagMeas (entrySubstitution count)
      (entrySubstitution_pure count environment result) fun boundVar => by
        cases boundVar with
        | head =>
            exact ValueMeasurable.tensorIndex
              (ValueMeasurable.var _ (.tail .head))
              (ValueMeasurable.var _ .head)
        | tail boundVar =>
            exact ValueMeasurable.var _ (.tail (.tail boundVar))
  have hM : ValueMeasurable (FirstOrderContext.cons (.tensor [count] result) environment)
      (.sum .unit (.real .all))
      (.valueSumCases
        (.unary (.classify .positive)
          (.unary (.widen (d := .nonneg) (e := .all) rfl)
            (.reduce .sum (.real .nonneg rfl)
              (.tabulate ((extMissingFlagVal integrand).subst (entrySubstitution count))))))
        (.inr ((monteCarloEstimate count (extPayloadVal integrand)).rename (Renaming.weaken .unit)))
        (.inl .unit))
      (monteCarloExtEstimate_pure count environment result integrandPure) :=
    ValueMeasurable.sumCases (environment := FirstOrderContext.cons (.tensor [count] result) environment)
      .unit (.real .positive)
      (ValueMeasurable.unary (resultType := .sum .unit (.real .positive)) (.classify .positive)
        (ValueMeasurable.unary (resultType := .real .all) (.widen rfl)
          (ValueMeasurable.reduce .sum (.real .nonneg rfl)
            (ValueMeasurable.tabulate flagSubMeas))))
      (ValueMeasurable.inr (leftType := .unit)
        (ValueMeasurable.rename
          (monteCarloEstimate_measurable (environment := environment) (result := result)
            count payloadMeas)
          (FirstOrderContext.cons .unit (FirstOrderContext.cons (.tensor [count] result) environment))
          (Renaming.weaken .unit)))
      (ValueMeasurable.inl (rightType := .real .all)
        (ValueMeasurable.unit
          (FirstOrderContext.cons (.real .positive)
            (FirstOrderContext.cons (.tensor [count] result) environment))))
  exact fun {set} h => hM h

private theorem draws_coordinate_map (count : Nat) {program : context ⊢ Prob ty}
    (sampler : FirstOrderInterpretation environment result program)
    (index : Shape.Index [count]) (input : Env base context) :
    ((drawsFirstOrder count sampler).kernel input).map (fun table => table index)
        (Space.coordinate_measurable (fun _ : Shape.Index [count] => result.space) index) =
      sampler.kernel input := by
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply _ _ _ hE, draws_kernel count (drawsFirstOrder count sampler) sampler input]
  have indMeas : ENNRealMeasurable result.space (ennrealIndicator E (fun _ => ENNReal.one)) :=
    ENNRealMeasurable.indicator hE (ENNRealMeasurable.constant result.space ENNReal.one)
  have lhsEq : ((GradedKernel.product [count] (fun _ => sampler.graded)).kernel input)
      (Set.preimage (fun table : Shape.Index [count] → ty.denote base => table index) E) =
      lintegral ((GradedKernel.product [count] (fun _ => sampler.graded)).kernel input)
        (fun table => ennrealIndicator E (fun _ => ENNReal.one) (table index)) := by
    have preInd : (fun table : Shape.Index [count] → ty.denote base =>
          ennrealIndicator E (fun _ => ENNReal.one) (table index)) =
        ennrealIndicator
          (Set.preimage (fun table : Shape.Index [count] → ty.denote base => table index) E)
          (fun _ => ENNReal.one) := by
      funext table
      classical
      by_cases h : E (table index)
      · rw [ennrealIndicator_of_mem h,
          ennrealIndicator_of_mem
            (region := Set.preimage (fun table : Shape.Index [count] → ty.denote base => table index) E)
            (point := table) h]
      · rw [ennrealIndicator_of_not_mem h,
          ennrealIndicator_of_not_mem
            (region := Set.preimage (fun table : Shape.Index [count] → ty.denote base => table index) E)
            (point := table) h]
    rw [preInd, lintegral_indicator _ _ (Space.coordinate_measurable _ index hE),
      lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul]
  have rhsEq : sampler.kernel input E =
      lintegral (sampler.kernel input) (ennrealIndicator E (fun _ => ENNReal.one)) := by
    rw [lintegral_indicator _ _ hE, lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul]
  exact lhsEq.trans
    ((GradedKernel.lintegral_product_coordinate [count] (fun _ => sampler.graded) index input
      (ennrealIndicator E (fun _ => ENNReal.one)) indMeas).trans rhsEq.symm)

private theorem ae_all_shape_indices {count : Nat} {space : Space (Shape.Index [count] → ty.denote base)}
    {μ : Measure space} {P : Shape.Index [count] → (Shape.Index [count] → ty.denote base) → Prop}
    (each : ∀ index, μ.AE (P index)) :
    μ.AE (fun table => ∀ index : Shape.Index [count], P index table) := by
  have listAE : ∀ (idxs : List (Shape.Index [count])),
      μ.AE (fun table => ∀ index ∈ idxs, P index table) := by
    intro idxs
    induction idxs with
    | nil => exact Measure.ae_of_forall fun _ _ h => nomatch h
    | cons head tail ih =>
        exact ((each head).and ih).mono fun table ⟨hHead, hTail⟩ idx hMem => by
          cases hMem with
          | head => exact hHead
          | tail _ hIn => exact hTail idx hIn
  exact (listAE (Shape.enumerate [count])).mono fun table hAll idx =>
    hAll idx (Shape.mem_enumerate [count] idx)

/-- Replicate averaging (`vmap` over `count > 0` draws) preserves
`UpperExtendedIntegral` exactly, propagating `inl ()` (`+∞`) whenever any
replicate hits `inl ()` and never clipping missing support to `0`. -/
@[trust_claim] theorem monte_carlo_upperExtendedIntegral (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ Unit ⊕ ℝ} (integrandPure : Pure integrand)
    (integrandMeas : ValueMeasurable (FirstOrderContext.cons result environment)
      (.sum .unit (.real .all)) integrand integrandPure)
    (input : Env base context) {mean : EReal}
    (hInt : UpperExtendedIntegral (sampler.kernel input)
      (fun sample => extSumToCarrier (integrand.eval base integrandPure (sample, input))) mean) :
    UpperExtendedIntegral ((drawsFirstOrder count sampler).kernel input)
      (fun table => extSumToCarrier ((monteCarloExtEstimate count integrand).eval base
        (monteCarloExtEstimate_pure count environment result integrandPure) (table, input)))
      mean := by
  have singleInlMeas : result.space.Measurable
      (fun sample => extSumToCarrier (integrand.eval base integrandPure (sample, input)) = .inl ()) := by
    have evalMeas : MeasurableMap result.space (Space.sum (Space.discrete Unit) (realSpace .all))
        (fun sample => integrand.eval base integrandPure (sample, input)) :=
      MeasurableMap.comp integrandMeas
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant result.space environment.space input))
    have inlSetMeas : (Space.sum (Space.discrete Unit) (realSpace .all)).Measurable
        (fun v => extSumToCarrier v = .inl ()) := by
      refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
      have emptyR : Set.preimage
          (Sum.inr : base.Refined .all → (Ty.sum .unit (.real .all)).denote base)
          (fun v => extSumToCarrier v = .inl ()) = Set.empty :=
        Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
      exact emptyR ▸ (realSpace .all).empty
    exact evalMeas inlSetMeas
  rcases hInt with ⟨hPos, hTop⟩ | ⟨hAE, v, hReal, hFin⟩
  · refine Or.inl ⟨?_, hTop⟩
    let idx0 : Shape.Index [count] := (⟨0, positive⟩, ())
    have subSet : Set.Subset
        (Set.preimage (fun table : Shape.Index [count] → ty.denote base => table idx0)
          (fun sample => extSumToCarrier (integrand.eval base integrandPure (sample, input)) = .inl ()))
        (fun table => extSumToCarrier ((monteCarloExtEstimate count integrand).eval base
          (monteCarloExtEstimate_pure count environment result integrandPure) (table, input)) = .inl ()) :=
      fun table h0 =>
        (monteCarloExtEstimate_eval_inl_iff (environment := environment) (result := result)
          count integrandPure table input).mpr ⟨idx0, h0⟩
    have coordMeas : MeasurableMap (FirstOrder.tensor [count] result).space result.space
        (fun table => table idx0) :=
      Space.coordinate_measurable (fun _ : Shape.Index [count] => result.space) idx0
    have leM : ENNReal.le
        ((sampler.kernel input)
          (fun sample => extSumToCarrier (integrand.eval base integrandPure (sample, input)) = .inl ()))
        (((drawsFirstOrder count sampler).kernel input)
          (fun table => extSumToCarrier ((monteCarloExtEstimate count integrand).eval base
            (monteCarloExtEstimate_pure count environment result integrandPure) (table, input)) = .inl ())) := by
      rw [← draws_coordinate_map count sampler idx0 input,
        Measure.map_apply _ _ coordMeas singleInlMeas]
      exact Measure.mono _ subSet
    intro hZero
    rw [hZero] at leM
    exact hPos (ENNReal.eq_zero_of_le_zero leM)
  · have allNotInl : ((drawsFirstOrder count sampler).kernel input).AE
        (fun table => ∀ index : Shape.Index [count],
          extSumToCarrier (integrand.eval base integrandPure (table index, input)) ≠ .inl ()) := by
      refine ae_all_shape_indices fun index => ?_
      have coordMeas : MeasurableMap (FirstOrder.tensor [count] result).space result.space
          (fun table => table index) :=
        Space.coordinate_measurable (fun _ : Shape.Index [count] => result.space) index
      exact (Measure.ae_map_iff _ coordMeas (result.space.complement singleInlMeas)).mp
        (by rw [draws_coordinate_map count sampler index input]; exact hAE)
    refine Or.inr ⟨?_, v, ?_, hFin⟩
    · exact allNotInl.mono fun table hAll hInl => by
        obtain ⟨idx, hIdx⟩ := (monteCarloExtEstimate_eval_inl_iff (environment := environment)
          (result := result) count integrandPure table input).mp hInl
        exact hAll idx hIdx
    · have payloadInt : HasRealIntegral (sampler.kernel input)
          (fun sample => ((extPayloadVal integrand).eval base (extPayloadVal_pure integrandPure)
            (sample, input)).val) v :=
        hReal.congr fun sample => (extPayloadVal_eval integrandPure sample input).symm
      have meanInt := monte_carlo_delivers count positive sampler
        (extPayloadVal_pure integrandPure) input payloadInt
      have extPayloadMeas : MeasurableMap (FirstOrder.tensor [count] result).space borel
          (fun table => sumPayload (extSumToCarrier
            ((monteCarloExtEstimate count integrand).eval base
              (monteCarloExtEstimate_pure count environment result integrandPure) (table, input)))) := by
        have evalM : MeasurableMap (FirstOrder.tensor [count] result).space
            (Space.sum (Space.discrete Unit) (realSpace .all))
            (fun table => (monteCarloExtEstimate count integrand).eval base
              (monteCarloExtEstimate_pure count environment result integrandPure) (table, input)) :=
          MeasurableMap.comp
            (monteCarloExtEstimate_measurable (environment := environment) (result := result)
              count integrandMeas)
            (Space.pair_measurable (MeasurableMap.identity (FirstOrder.tensor [count] result).space)
              (MeasurableMap.constant (FirstOrder.tensor [count] result).space environment.space input))
        have projM : MeasurableMap (Space.sum (Space.discrete Unit) (realSpace .all)) borel
            (fun x => sumPayload (extSumToCarrier x)) := by
          have eqElim : (fun x : Unit ⊕ base.Refined .all => sumPayload (extSumToCarrier x)) =
              Sum.elim (fun _ => zero) (fun v : base.Refined .all => v.val) := by
            funext x
            cases x with
            | inl u => cases u; rfl
            | inr v => rfl
          exact fun {set} h => eqElim ▸ MeasurableMap.sum_elim
            (MeasurableMap.constant (Space.discrete Unit) borel zero)
            (Space.comap_map Subtype.val borel) h
        exact fun {set} h => MeasurableMap.comp projM evalM h
      have aeEq : ((drawsFirstOrder count sampler).kernel input).AEEq
          (fun table => ((monteCarloEstimate count (extPayloadVal integrand)).eval base
            (monteCarloEstimate_pure count environment result (extPayloadVal_pure integrandPure))
            (table, input)).val)
          (fun table => sumPayload (extSumToCarrier
            ((monteCarloExtEstimate count integrand).eval base
              (monteCarloExtEstimate_pure count environment result integrandPure) (table, input)))) :=
        allNotInl.mono fun table hAll => by
          dsimp only
          rw [monteCarloExtEstimate_eval_of_all_inr (environment := environment) (result := result)
            count integrandPure table input hAll]
          rfl
      exact meanInt.congr_ae extPayloadMeas aeEq

/-- Replicate averaging (`vmap` over `count > 0` draws) preserves
`LowerExtendedIntegral` exactly. -/
@[trust_claim] theorem monte_carlo_lowerExtendedIntegral (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ Unit ⊕ ℝ} (integrandPure : Pure integrand)
    (integrandMeas : ValueMeasurable (FirstOrderContext.cons result environment)
      (.sum .unit (.real .all)) integrand integrandPure)
    (input : Env base context) {mean : EReal}
    (hInt : LowerExtendedIntegral (sampler.kernel input)
      (fun sample => extSumToCarrier (integrand.eval base integrandPure (sample, input))) mean) :
    LowerExtendedIntegral ((drawsFirstOrder count sampler).kernel input)
      (fun table => extSumToCarrier ((monteCarloExtEstimate count integrand).eval base
        (monteCarloExtEstimate_pure count environment result integrandPure) (table, input)))
      mean := by
  have hUpper : UpperExtendedIntegral (sampler.kernel input)
      (fun sample => extSumToCarrier (integrand.eval base integrandPure (sample, input)))
      (match mean with | .bot => .top | .finite v => .finite v | .top => .top) := by
    rcases hInt with ⟨hPos, rfl⟩ | ⟨hAE, v, hReal, rfl⟩
    · exact Or.inl ⟨hPos, rfl⟩
    · exact Or.inr ⟨hAE, v, hReal, rfl⟩
  have hUpDraw := monte_carlo_upperExtendedIntegral count positive sampler integrandPure
    integrandMeas input hUpper
  rcases hInt with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · rcases hUpDraw with ⟨hPos, _⟩ | ⟨_, _, _, hEq⟩
    · exact Or.inl ⟨hPos, rfl⟩
    · cases hEq
  · rcases hUpDraw with ⟨_, hEq⟩ | ⟨hAE, v', hReal', hEq⟩
    · cases hEq
    · exact Or.inr ⟨hAE, v', hReal', hEq⟩

/-- Replicate averaging (`vmap` over `count > 0` draws) preserves `upperBoundExt`
without clipping `inl ()` support violations. -/
@[trust_claim] theorem monte_carlo_upperBoundExt (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ Unit ⊕ ℝ} (integrandPure : Pure integrand)
    (integrandMeas : ValueMeasurable (FirstOrderContext.cons result environment)
      (.sum .unit (.real .all)) integrand integrandPure)
    {target : Env base context → EReal}
    (bound : upperBoundExt target
      ⟨sampler.kernel, fun input sample =>
        extSumToCarrier (integrand.eval base integrandPure (sample, input))⟩) :
    upperBoundExt target
      ⟨(drawsFirstOrder count sampler).kernel, fun input table =>
        extSumToCarrier ((monteCarloExtEstimate count integrand).eval base
          (monteCarloExtEstimate_pure count environment result integrandPure) (table, input))⟩ := by
  intro input
  obtain ⟨m, hInt, hLe⟩ := bound input
  exact ⟨m, monte_carlo_upperExtendedIntegral count positive sampler integrandPure
    integrandMeas input hInt, hLe⟩

/-- Replicate averaging (`vmap` over `count > 0` draws) preserves `lowerBoundExt`
without clipping `inl ()` sentinels. -/
@[trust_claim] theorem monte_carlo_lowerBoundExt (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ Unit ⊕ ℝ} (integrandPure : Pure integrand)
    (integrandMeas : ValueMeasurable (FirstOrderContext.cons result environment)
      (.sum .unit (.real .all)) integrand integrandPure)
    {target : Env base context → EReal}
    (bound : lowerBoundExt target
      ⟨sampler.kernel, fun input sample =>
        extSumToCarrier (integrand.eval base integrandPure (sample, input))⟩) :
    lowerBoundExt target
      ⟨(drawsFirstOrder count sampler).kernel, fun input table =>
        extSumToCarrier ((monteCarloExtEstimate count integrand).eval base
          (monteCarloExtEstimate_pure count environment result integrandPure) (table, input))⟩ := by
  intro input
  obtain ⟨m, hInt, hLe⟩ := bound input
  exact ⟨m, monte_carlo_lowerExtendedIntegral count positive sampler integrandPure
    integrandMeas input hInt, hLe⟩

end ReplicateAveraging

section SemanticTargetsAndRequests

variable {α β γ : Type} {source : Space α} {result : Space β} {obs : Space γ}

/-- Extended log total mass `log Z` of a measure in `EReal`. -/
noncomputable def logMass (μ : Measure result) : EReal :=
  erealLogENNReal (μ Set.univ)

/-- Extended KL divergence `KL(μ ‖ ν)` in `EReal`. -/
noncomputable def klEReal (μ ν : Measure result) : EReal :=
  EReal.ofENNReal (Divergence.kl μ ν)

/-- Extended Jeffreys divergence `J(μ, ν)` in `EReal`. -/
noncomputable def jeffreysEReal (μ ν : Measure result) : EReal :=
  EReal.ofENNReal (Divergence.jeffreys μ ν)

/-- Extended Pearson `χ²` divergence `χ²(μ ‖ ν)` in `EReal`. -/
noncomputable def chiSquareEReal (μ ν : Measure result) : EReal :=
  EReal.ofENNReal (Divergence.chiSquare μ ν)

/-- Rényi divergence of order 2 (`log(1 + χ²(μ ‖ ν))`) in `EReal`. -/
noncomputable def renyi2EReal (μ ν : Measure result) : EReal :=
  erealLogENNReal (ENNReal.add (Divergence.chiSquare μ ν) ENNReal.one)

/-- Canonical expected Jeffreys divergence of a conditional proposal kernel
`proposal : Kernel obs result` against a joint law `joint` on `β × γ` (latent ×
observed), defined canonically as the joint Jeffreys divergence between
`swap_* joint` and `(snd_* joint) ⋉ proposal` without pre-selecting a
disintegration. -/
noncomputable def jointJeffreysAgainst
    (joint : Measure (Space.product result obs))
    (proposal : Kernel obs result) (hProp : Kernel.IsSFinite proposal) : ENNReal :=
  Divergence.jeffreys
    (joint.map Prod.swap (Space.swap_measurable result obs))
    ((joint.map Prod.snd (Space.second_measurable result obs)).semiproduct proposal hProp)

/-- For any disintegration `joint.map Prod.swap = marginal ⋉ posterior` with
jointly measurable kernel Radon-Nikodym derivatives, `jointJeffreysAgainst`
equals `Divergence.expectedJeffreys marginal posterior proposal`. -/
@[trust_claim] theorem jointJeffreysAgainst_eq_expectedJeffreys
    {joint : Measure (Space.product result obs)}
    {marginal : Measure obs} (hMarg : Measure.IsProbability marginal)
    {posterior proposal : Kernel obs result}
    (hPost : ∀ x, Measure.IsProbability (posterior x))
    (hProp : ∀ x, Measure.IsProbability (proposal x))
    (disint : joint.map Prod.swap (Space.swap_measurable result obs) =
      marginal.semiproduct posterior (Kernel.IsSFinite.ofMarkov hPost))
    (dPQ : Kernel.RadonNikodymDerivative posterior proposal)
    (dQP : Kernel.RadonNikodymDerivative proposal posterior) :
    jointJeffreysAgainst joint proposal (Kernel.IsSFinite.ofMarkov hProp) =
      Divergence.expectedJeffreys marginal posterior proposal := by
  have margEq : joint.map Prod.snd (Space.second_measurable result obs) = marginal := by
    have sndSwap : Prod.snd = (Prod.fst : γ × β → γ) ∘ (Prod.swap : β × γ → γ × β) := rfl
    have compEq : joint.map Prod.snd (Space.second_measurable result obs) =
        (joint.map Prod.swap (Space.swap_measurable result obs)).map Prod.fst
          (Space.first_measurable obs result) := by
      rw [Measure.map_comp]
      exact Measure.map_congr_function joint _ _ sndSwap
    rw [compEq, disint]
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply _ _ _ hA,
      Measure.semiproduct_apply _ _ _ (Space.first_measurable obs result hA)]
    have sliceEq : (fun x => posterior x (Set.preimage (fun z => (x, z)) (Set.preimage Prod.fst A))) =
        ennrealIndicator A (fun _ => ENNReal.one) := by
      funext x
      classical
      by_cases hx : A x
      · rw [ennrealIndicator_of_mem hx]
        have preU : Set.preimage (fun z : β => (x, z)) (Set.preimage Prod.fst A) = Set.univ :=
          Set.ext fun _ => ⟨fun _ => True.intro, fun _ => hx⟩
        rw [preU, (hPost x).univ_eq_one]
      · rw [ennrealIndicator_of_not_mem hx]
        have preE : Set.preimage (fun z : β => (x, z)) (Set.preimage Prod.fst A) = Set.empty :=
          Set.ext fun _ => ⟨fun h => hx h, False.elim⟩
        rw [preE, Measure.empty_apply]
    rw [sliceEq, lintegral_indicator marginal A hA, lintegral_const, Measure.restrict_apply_univ,
      ENNReal.one_mul]
  unfold jointJeffreysAgainst
  rw [disint, margEq, ← expectedJeffreys_eq_joint_jeffreys hMarg hPost hProp dPQ dQP]

/-- `jointJeffreysAgainst` vanishes when `proposal` is an exact posterior
disintegration of `joint`. -/
@[trust_claim] theorem jointJeffreysAgainst_self
    {joint : Measure (Space.product result obs)}
    {marginal : Measure obs} (hMarg : Measure.IsProbability marginal)
    {proposal : Kernel obs result} (hProp : ∀ x, Measure.IsProbability (proposal x))
    (disint : joint.map Prod.swap (Space.swap_measurable result obs) =
      marginal.semiproduct proposal (Kernel.IsSFinite.ofMarkov hProp)) :
    jointJeffreysAgainst joint proposal (Kernel.IsSFinite.ofMarkov hProp) = ENNReal.zero := by
  have eqExp := jointJeffreysAgainst_eq_expectedJeffreys hMarg hProp hProp disint
    (Kernel.RadonNikodymDerivative.identity proposal)
    (Kernel.RadonNikodymDerivative.identity proposal)
  rw [eqExp]
  unfold Divergence.expectedJeffreys
  have zeroFn : (fun x => Divergence.jeffreys (proposal x) (proposal x)) = fun _ => ENNReal.zero :=
    funext fun x => Divergence.jeffreys_self (hProp x).to_finite
  rw [zeroFn, lintegral_zero]

/-- Anchor request for extended log total mass `log Z` of a kernel. -/
@[implicit_reducible, trust_claim] def logMassRequest
    (delivery : Core.Request.Interface (α → EReal)) :
    Core.Request (Kernel source result) :=
  Core.Request.request delivery fun kernel value =>
    ∀ a, value a = logMass (kernel a)

/-- Anchor request for forward `KL(target ‖ reference)` in `EReal`. -/
@[implicit_reducible, trust_claim] def klRequest
    (delivery : Core.Request.Interface (α → EReal))
    (reference : Kernel source result) :
    Core.Request (Kernel source result) :=
  Core.Request.request delivery fun kernel value =>
    ∀ a, value a = klEReal (kernel a) (reference a)

/-- Anchor request for reverse `KL(reference ‖ target)` in `EReal`. -/
@[implicit_reducible, trust_claim] def reverseKLRequest
    (delivery : Core.Request.Interface (α → EReal))
    (reference : Kernel source result) :
    Core.Request (Kernel source result) :=
  Core.Request.request delivery fun kernel value =>
    ∀ a, value a = klEReal (reference a) (kernel a)

/-- Anchor request for Jeffreys divergence `J(target, reference)` in `EReal`. -/
@[implicit_reducible, trust_claim] def jeffreysRequest
    (delivery : Core.Request.Interface (α → EReal))
    (reference : Kernel source result) :
    Core.Request (Kernel source result) :=
  Core.Request.request delivery fun kernel value =>
    ∀ a, value a = jeffreysEReal (kernel a) (reference a)

/-- Anchor request for prior-predictive expected Jeffreys divergence of a
conditional proposal family `proposal` against a joint latent-observed kernel. -/
@[implicit_reducible, trust_claim] def expectedJeffreysRequest
    (delivery : Core.Request.Interface (α → EReal))
    (proposal : α → Kernel obs result) (hProp : ∀ a, Kernel.IsSFinite (proposal a)) :
    Core.Request (Kernel source (Space.product result obs)) :=
  Core.Request.request delivery fun joint value =>
    ∀ a, value a = EReal.ofENNReal (jointJeffreysAgainst (joint a) (proposal a) (hProp a))

/-- Anchor request for Pearson `χ²` divergence `χ²(target ‖ reference)` in `EReal`. -/
@[implicit_reducible, trust_claim] def chiSquareRequest
    (delivery : Core.Request.Interface (α → EReal))
    (reference : Kernel source result) :
    Core.Request (Kernel source result) :=
  Core.Request.request delivery fun kernel value =>
    ∀ a, value a = chiSquareEReal (kernel a) (reference a)

/-- Anchor request for order-2 Rényi divergence `log(1 + χ²(target ‖ reference))`
in `EReal`. -/
@[implicit_reducible, trust_claim] def renyi2Request
    (delivery : Core.Request.Interface (α → EReal))
    (reference : Kernel source result) :
    Core.Request (Kernel source result) :=
  Core.Request.request delivery fun kernel value =>
    ∀ a, value a = renyi2EReal (kernel a) (reference a)

@[trust_claim] theorem logMassRequest_unique {delivery : Core.Request.Interface (α → EReal)}
    (k : Kernel source result) (w₁ w₂ : α → EReal)
    (h₁ : Core.Request.Sat (logMassRequest delivery) k w₁)
    (h₂ : Core.Request.Sat (logMassRequest delivery) k w₂) : w₁ = w₂ :=
  funext fun a => (h₁ a).trans (h₂ a).symm

@[trust_claim] theorem klRequest_unique {delivery : Core.Request.Interface (α → EReal)}
    {ref : Kernel source result} (k : Kernel source result) (w₁ w₂ : α → EReal)
    (h₁ : Core.Request.Sat (klRequest delivery ref) k w₁)
    (h₂ : Core.Request.Sat (klRequest delivery ref) k w₂) : w₁ = w₂ :=
  funext fun a => (h₁ a).trans (h₂ a).symm

@[trust_claim] theorem jeffreysRequest_unique {delivery : Core.Request.Interface (α → EReal)}
    {ref : Kernel source result} (k : Kernel source result) (w₁ w₂ : α → EReal)
    (h₁ : Core.Request.Sat (jeffreysRequest delivery ref) k w₁)
    (h₂ : Core.Request.Sat (jeffreysRequest delivery ref) k w₂) : w₁ = w₂ :=
  funext fun a => (h₁ a).trans (h₂ a).symm

@[trust_claim] theorem expectedJeffreysRequest_unique {delivery : Core.Request.Interface (α → EReal)}
    {proposal : α → Kernel obs result} {hProp : ∀ a, Kernel.IsSFinite (proposal a)}
    (k : Kernel source (Space.product result obs)) (w₁ w₂ : α → EReal)
    (h₁ : Core.Request.Sat (expectedJeffreysRequest delivery proposal hProp) k w₁)
    (h₂ : Core.Request.Sat (expectedJeffreysRequest delivery proposal hProp) k w₂) : w₁ = w₂ :=
  funext fun a => (h₁ a).trans (h₂ a).symm

/-- Construct a certified `LowerBoundEReal` answer for `logMassRequest` via
`Answer.ofGuarantee`. -/
@[macro_inline, trust_claim] def logMassLowerBoundAnswer {τ : Type} {tables : Space τ}
    {S : Core.Answer.Subject (Kernel source result)} {program : Core.Answer.Src S}
    {target : Kernel source result} (denotation : Core.Answer.Sem S program target)
    {est : RealBoundEstimator source tables}
    (bound : lowerBoundEReal (fun a => logMass (target a)) est)
    {anchorDelivery : Core.Request.Interface (α → EReal)}
    {delivery : Core.Request.Interface (RealBoundEstimator source tables)}
    (impl : Core.Request.Realizer delivery est) :
    Core.Answer S
      (Core.Guarantee.qualify (logMassRequest anchorDelivery) delivery lowerBoundEReal) program :=
  Core.Answer.ofGuarantee denotation (exact := fun a => logMass (target a)) (candidate := est)
    (fun _ => rfl) bound impl

/-- Construct a certified `UpperBoundEReal` answer for `logMassRequest` via
`Answer.ofGuarantee`. -/
@[macro_inline, trust_claim] def logMassUpperBoundAnswer {τ : Type} {tables : Space τ}
    {S : Core.Answer.Subject (Kernel source result)} {program : Core.Answer.Src S}
    {target : Kernel source result} (denotation : Core.Answer.Sem S program target)
    {est : RealBoundEstimator source tables}
    (bound : upperBoundEReal (fun a => logMass (target a)) est)
    {anchorDelivery : Core.Request.Interface (α → EReal)}
    {delivery : Core.Request.Interface (RealBoundEstimator source tables)}
    (impl : Core.Request.Realizer delivery est) :
    Core.Answer S
      (Core.Guarantee.qualify (logMassRequest anchorDelivery) delivery upperBoundEReal) program :=
  Core.Answer.ofGuarantee denotation (exact := fun a => logMass (target a)) (candidate := est)
    (fun _ => rfl) bound impl

/-- Construct a certified `UpperBoundEReal` answer for `klRequest`. -/
@[macro_inline, trust_claim] def klUpperBoundAnswer {τ : Type} {tables : Space τ}
    {S : Core.Answer.Subject (Kernel source result)} {program : Core.Answer.Src S}
    {target reference : Kernel source result} (denotation : Core.Answer.Sem S program target)
    {est : RealBoundEstimator source tables}
    (bound : upperBoundEReal (fun a => klEReal (target a) (reference a)) est)
    {anchorDelivery : Core.Request.Interface (α → EReal)}
    {delivery : Core.Request.Interface (RealBoundEstimator source tables)}
    (impl : Core.Request.Realizer delivery est) :
    Core.Answer S
      (Core.Guarantee.qualify (klRequest anchorDelivery reference) delivery upperBoundEReal)
      program :=
  Core.Answer.ofGuarantee denotation (exact := fun a => klEReal (target a) (reference a))
    (candidate := est) (fun _ => rfl) bound impl

/-- Construct a certified `UpperBoundEReal` answer for `jeffreysRequest`. -/
@[macro_inline, trust_claim] def jeffreysUpperBoundAnswer {τ : Type} {tables : Space τ}
    {S : Core.Answer.Subject (Kernel source result)} {program : Core.Answer.Src S}
    {target reference : Kernel source result} (denotation : Core.Answer.Sem S program target)
    {est : RealBoundEstimator source tables}
    (bound : upperBoundEReal (fun a => jeffreysEReal (target a) (reference a)) est)
    {anchorDelivery : Core.Request.Interface (α → EReal)}
    {delivery : Core.Request.Interface (RealBoundEstimator source tables)}
    (impl : Core.Request.Realizer delivery est) :
    Core.Answer S
      (Core.Guarantee.qualify (jeffreysRequest anchorDelivery reference) delivery upperBoundEReal)
      program :=
  Core.Answer.ofGuarantee denotation (exact := fun a => jeffreysEReal (target a) (reference a))
    (candidate := est) (fun _ => rfl) bound impl

/-- Construct a certified `UpperBoundExt` answer for `expectedJeffreysRequest`. -/
@[macro_inline, trust_claim] def expectedJeffreysExtUpperBoundAnswer {τ : Type} {tables : Space τ}
    {S : Core.Answer.Subject (Kernel source (Space.product result obs))}
    {program : Core.Answer.Src S}
    {joint : Kernel source (Space.product result obs)}
    (denotation : Core.Answer.Sem S program joint)
    {proposal : α → Kernel obs result} {hProp : ∀ a, Kernel.IsSFinite (proposal a)}
    {est : ExtBoundEstimator source tables}
    (bound : upperBoundExt
      (fun a => EReal.ofENNReal (jointJeffreysAgainst (joint a) (proposal a) (hProp a))) est)
    {anchorDelivery : Core.Request.Interface (α → EReal)}
    {delivery : Core.Request.Interface (ExtBoundEstimator source tables)}
    (impl : Core.Request.Realizer delivery est) :
    Core.Answer S
      (Core.Guarantee.qualify (expectedJeffreysRequest anchorDelivery proposal hProp)
        delivery upperBoundExt) program :=
  Core.Answer.ofGuarantee denotation
    (exact := fun a => EReal.ofENNReal (jointJeffreysAgainst (joint a) (proposal a) (hProp a)))
    (candidate := est) (fun _ => rfl) bound impl

end SemanticTargetsAndRequests

section RenyiAndCUBO

variable {β : Type} {space : Space β}

/-- Rényi-2 (`CUBO₂`) upper bound on KL divergence: for any probability measures
`μ` and `ν`, `KL(μ ‖ ν) ≤ log(1 + χ²(μ ‖ ν))` in `EReal`. -/
@[trust_claim] theorem kl_le_renyi2 {μ ν : Measure space}
    (hμ : Measure.IsProbability μ) (hν : Measure.IsProbability ν) :
    EReal.le (klEReal μ ν) (renyi2EReal μ ν) := by
  unfold klEReal renyi2EReal
  cases hChi : Divergence.chiSquare μ ν with
  | top =>
      rw [ENNReal.top_add, erealLogENNReal_top]
      cases EReal.ofENNReal (Divergence.kl μ ν) <;> exact True.intro
  | finite c =>
      have hAC : Measure.AbsolutelyContinuous μ ν := by
        apply Classical.byContradiction
        intro notAC
        rw [chiSquare_of_not_ac notAC] at hChi
        exact ENNReal.finite_ne_top c hChi.symm
      have klLeChi : ENNReal.le (Divergence.kl μ ν) (ENNReal.finite c) := by
        rw [← hChi]
        exact kl_le_chiSquare μ ν
      have klFin : ENNReal.Finite (Divergence.kl μ ν) := ENNReal.finite_of_le klLeChi True.intro
      rcases ENNReal.exists_finite_of_finite klFin with ⟨k, hk⟩
      let rn := Measure.RadonNikodymDerivative.ofFinite hμ.to_finite hν.to_finite hAC
      let d : β → ENNReal := rn.density
      have dMeas : ENNRealMeasurable space d := rn.density_measurable
      have dRec : Measure.IsDensity μ ν d := rn.reconstruct
      have muEq : μ = ν.withDensity d := rn.reconstruct_eq
      have lsq : lintegral μ d = ENNReal.finite (NNReal.add c NNReal.one) := by
        rw [muEq, lintegral_withDensity ν dMeas dMeas,
          ← chiSquare_add_one_eq_lintegral_sq hμ hν dMeas dRec, hChi]
        rfl
      have rFinMu : μ.AE (fun x => d x ≠ ENNReal.top) :=
        (ae_finite_of_lintegral_finite μ dMeas (by rw [lsq]; exact True.intro)).mono fun _ h =>
          ENNReal.finite_iff_ne_top.mp h
      have rPosMu : μ.AE (fun x => d x ≠ ENNReal.zero) := by
        have zeroMeas : space.Measurable (fun x => d x = ENNReal.zero) :=
          dMeas.eq_set (ENNRealMeasurable.constant space ENNReal.zero)
        have muZero : μ (fun x => d x = ENNReal.zero) = ENNReal.zero := by
          rw [muEq]
          apply (Measure.withDensity_apply_eq_zero_iff dMeas zeroMeas).mpr
          exact ν.null_empty.mono fun _ m => m.2 m.1
        exact Measure.NullSet.mono muZero fun _ h => Classical.byContradiction h
      let w : β → NNReal := fun x => NNReal.ofReal (d x).toReal
      have wMeas : MeasurableMap space nonnegativeBorel w :=
        nonnegative_measurable
          (ofReal_measurable.comp (MeasurableMap.comp toReal_measurable
            dMeas.measurableMap)).measurableMap
      have wAE : μ.AEEq (fun x => ENNReal.finite (w x)) d :=
        rFinMu.mono fun x hFin => by
          rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr hFin) with ⟨v, hv⟩
          show ENNReal.finite (NNReal.ofReal (d x).toReal) = d x
          rw [hv, ENNReal.toReal_finite, NNReal.ofReal_toReal]
      have wPosAE : μ.AE (fun x => w x ≠ NNReal.zero) :=
        (rFinMu.and rPosMu).mono fun x ⟨hFin, hPos⟩ hw0 => by
          rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr hFin) with ⟨v, hv⟩
          have vEq : w x = v := by
            show NNReal.ofReal (d x).toReal = v
            rw [hv, ENNReal.toReal_finite, NNReal.ofReal_toReal]
          rw [vEq] at hw0
          exact hPos (by rw [hv, hw0]; rfl)
      have meanW : lintegral μ (fun x => ENNReal.finite (w x)) =
          ENNReal.finite (NNReal.add c NNReal.one) :=
        (lintegral_congr_ae wAE).trans lsq
      have cAddNe : NNReal.add c NNReal.one ≠ NNReal.zero := fun eq0 => by
        have := (NNReal.add_eq_zero_iff.mp eq0).2
        exact NNReal.one_ne_zero this
      have klInt := kl_hasRealIntegral_of_finite hμ hν dMeas dRec klFin
      have wInt : HasRealIntegral μ (fun x => logIntegral (w x).toReal) k.toReal := by
        rw [hk, ENNReal.toReal_finite] at klInt
        exact klInt.congr fun x => by
          show logIntegral (d x).toReal = logIntegral (NNReal.ofReal (d x).toReal).toReal
          rw [NNReal.toReal_ofReal (ENNReal.toReal_nonnegative (d x))]
      have jensen := EReal.jensen_log_le hμ wMeas wPosAE cAddNe meanW wInt
      have addFinite : ENNReal.add (ENNReal.finite c) ENNReal.one =
          ENNReal.finite (NNReal.add c NNReal.one) := rfl
      rw [hk, addFinite, erealLogENNReal_finite_pos cAddNe]
      exact jensen

/-- `log(1 + χ²(μ ‖ ν)) ≤ χ²(μ ‖ ν)` in `EReal`. -/
@[trust_claim] theorem renyi2_le_chiSquare (μ ν : Measure space) :
    EReal.le (renyi2EReal μ ν) (chiSquareEReal μ ν) := by
  unfold renyi2EReal chiSquareEReal
  cases hChi : Divergence.chiSquare μ ν with
  | top =>
      exact True.intro
  | finite c =>
      have cAddNe : NNReal.add c NNReal.one ≠ NNReal.zero := fun eq0 =>
        NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp eq0).2
      have addFinite : ENNReal.add (ENNReal.finite c) ENNReal.one =
          ENNReal.finite (NNReal.add c NNReal.one) := rfl
      rw [addFinite, erealLogENNReal_finite_pos cAddNe]
      show Dedekind.le (logIntegral (NNReal.add c NNReal.one).toReal) c.toReal
      have pos : Dedekind.lt zero (NNReal.add c NNReal.one).toReal :=
        (NNReal.zero_lt_iff_ne_zero _).mpr cAddNe
      have tang : Dedekind.le (logIntegral (NNReal.add c NNReal.one).toReal)
          (Dedekind.sub (NNReal.add c NNReal.one).toReal one) := by
        by_cases hEq1 : (NNReal.add c NNReal.one).toReal = one
        · rw [hEq1, log_one, Dedekind.sub_self]
          exact Dedekind.le_refl zero
        · exact (Divergence.log_lt_sub_one_of_ne_one pos hEq1).1
      rw [NNReal.toReal_add, NNReal.toReal_one] at tang ⊢
      real_grind

/-- `CUBO₂` / second-moment upper bound on both `log Z` and `KL(posterior ‖ proposal)`:
for an unnormalized target `target = proposal.withDensity density` with mass
`Z > 0` and any unbiased `DensityEstimate` kernel `est`, whenever the second
moment `s = E[w²]` is positive and finite,
`KL(posterior ‖ proposal) ≤ log s - 2 log Z` and `log Z ≤ (1/2) log s`. -/
@[trust_claim] theorem cubo2_upperBound_logMass_and_kl
    {target proposal : Measure space} (hProp : Measure.IsProbability proposal)
    {density : β → NNReal} (densityMeas : MeasurableMap space nonnegativeBorel density)
    (exact : target = proposal.withDensity (fun x => ENNReal.finite (density x)))
    {Z : NNReal} (ZNeZero : Z ≠ NNReal.zero) (massEq : target Set.univ = ENNReal.finite Z)
    {est : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate (fun x => ENNReal.finite (density x)) est)
    {s : NNReal} (sNeZero : s ≠ NNReal.zero)
    (secondEq : secondMoment
      (proposal.semiproduct est (Kernel.IsSFinite.ofMarkov unbiased.probability)) Set.univ =
        ENNReal.finite s) :
    EReal.le
        (klEReal
          (Measure.normalize target (Measure.IsNormalizable.of_finite_mass massEq ZNeZero))
          proposal)
        (EReal.ofReal (Dedekind.sub (logIntegral s.toReal)
          (Dedekind.add (logIntegral Z.toReal) (logIntegral Z.toReal)))) ∧
      Dedekind.le (logIntegral Z.toReal)
        (Dedekind.mul (Dedekind.inverse (Dedekind.add one one)) (logIntegral s.toReal)) := by
  let normCert := Measure.IsNormalizable.of_finite_mass massEq ZNeZero
  let posterior := Measure.normalize target normCert
  have postProb : Measure.IsProbability posterior := Measure.normalize_isProbability target normCert
  have chiLe := chiSquare_le_secondMoment_of_unbiased hProp densityMeas exact ZNeZero massEq unbiased
  rw [secondEq] at chiLe
  have addOneLe : ENNReal.le (ENNReal.add (Divergence.chiSquare posterior proposal) ENNReal.one)
      (ENNReal.finite (NNReal.mul (NNReal.div NNReal.one (NNReal.mul Z Z)) s)) := by
    have sOverZ : ENNReal.le ENNReal.one
        (ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one (NNReal.mul Z Z)))
          (ENNReal.finite s)) := by
      have mono := UnbiasedEstimate.secondMoment_le proposal densityMeas unbiased
        (ENNRealMeasurable.constant space ENNReal.one)
      rw [lintegral_const, ENNReal.one_mul, lintegral_const, ENNReal.one_mul, secondEq] at mono
      have detLe := ENNReal.mul_le_mul_left mono
        (ENNReal.finite (NNReal.div NNReal.one (NNReal.mul Z Z)))
      have zPos : Dedekind.lt zero Z.toReal := (NNReal.zero_lt_iff_ne_zero Z).mpr ZNeZero
      have postRatio : Measure.IsDensity posterior proposal
          (fun x => ENNReal.finite (NNReal.div (density x) Z)) := by
        rw [Measure.IsDensity]
        apply Measure.ext
        intro E hE
        have hNorm : posterior = Measure.smul (ENNReal.finite (NNReal.div NNReal.one Z)) target :=
          Measure.normalize_eq_of_total_eq target normCert massEq
        rw [hNorm, Measure.smul_apply_measurable _ _ hE, Measure.withDensity_apply proposal _ hE,
          exact, Measure.withDensity_apply proposal _ hE,
          ← lintegral_smul (proposal.restrict E) (ENNReal.finite (NNReal.div NNReal.one Z))
            (finite_weight_measurable densityMeas)]
        apply lintegral_congr
        intro x
        rw [ENNReal.finite_mul_finite]
        apply congrArg ENNReal.finite
        apply NNReal.ext
        rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_div, NNReal.toReal_one,
          div_eq_mul_inverse, div_eq_mul_inverse, one_mul, mul_comm]
      have ratioMeas : MeasurableMap space nonnegativeBorel (fun x => NNReal.div (density x) Z) := by
        let invZ := NNReal.div NNReal.one Z
        have eqMul : (fun x => NNReal.div (density x) Z) = fun x => NNReal.mul (density x) invZ := by
          funext x
          apply NNReal.ext
          dsimp only [invZ]
          rw [NNReal.toReal_div, NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one,
            div_eq_mul_inverse, div_eq_mul_inverse, one_mul]
        rw [eqMul]
        exact fun {set} h => weight_mul_measurable densityMeas
          (MeasurableMap.constant space nonnegativeBorel invZ) h
      have add1 := chiSquare_add_one_eq_lintegral_sq postProb hProp
        (finite_weight_measurable ratioMeas) postRatio
      have smEq : ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one (NNReal.mul Z Z)))
            (secondMoment (proposal.map (fun x => (x, density x))
              (Space.pair_measurable (MeasurableMap.identity space) densityMeas)) Set.univ) =
          ENNReal.add (Divergence.chiSquare posterior proposal) ENNReal.one := by
        rw [secondMoment_importance proposal densityMeas,
          Measure.withDensity_apply proposal _ space.univ, proposal.restrict_univ,
          ← lintegral_smul proposal _
            (finite_weight_measurable (weight_mul_measurable densityMeas densityMeas)),
          add1]
        apply lintegral_congr
        intro x
        rw [ENNReal.finite_mul_finite, ENNReal.finite_mul_finite]
        apply congrArg ENNReal.finite
        apply NNReal.ext
        have ZNe : Z.toReal ≠ zero := (positive_iff_nonnegative_and_nonzero.mp zPos).2
        have zzPos : Dedekind.lt zero (Dedekind.mul Z.toReal Z.toReal) := mul_positive zPos zPos
        have zzRealNe : Dedekind.mul Z.toReal Z.toReal ≠ zero :=
          (positive_iff_nonnegative_and_nonzero.mp zzPos).2
        have invMul : Dedekind.inverse (Dedekind.mul Z.toReal Z.toReal) =
            Dedekind.mul (Dedekind.inverse Z.toReal) (Dedekind.inverse Z.toReal) := by
          apply mul_right_cancel_of_nonzero (factor := Dedekind.mul Z.toReal Z.toReal) zzRealNe
          rw [inverse_mul_cancel zzRealNe]
          symm
          calc
            Dedekind.mul (Dedekind.mul (Dedekind.inverse Z.toReal) (Dedekind.inverse Z.toReal))
                (Dedekind.mul Z.toReal Z.toReal) =
              Dedekind.mul (Dedekind.inverse Z.toReal)
                (Dedekind.mul (Dedekind.mul (Dedekind.inverse Z.toReal) Z.toReal) Z.toReal) := by
              real_grind
            _ = one := by rw [inverse_mul_cancel ZNe, one_mul, inverse_mul_cancel ZNe]
        rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one, NNReal.toReal_mul,
          NNReal.toReal_mul, NNReal.toReal_mul, NNReal.toReal_div,
          div_eq_mul_inverse, one_mul, invMul]
        real_grind
      rw [smEq] at detLe
      have oneLeAdd : ENNReal.le ENNReal.one (ENNReal.add (Divergence.chiSquare posterior proposal) ENNReal.one) := by
        have h := ENNReal.add_le_add_right (ENNReal.zero_le (Divergence.chiSquare posterior proposal)) ENNReal.one
        rwa [ENNReal.zero_add] at h
      exact ENNReal.le_trans oneLeAdd detLe
    have exactSubAdd :
        ENNReal.add (ENNReal.sub
          (ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one (NNReal.mul Z Z))) (ENNReal.finite s))
          ENNReal.one) ENNReal.one =
        ENNReal.finite (NNReal.mul (NNReal.div NNReal.one (NNReal.mul Z Z)) s) := by
      have := ENNReal.sub_add_cancel sOverZ
      simpa only [ENNReal.finite_mul_finite] using this
    exact exactSubAdd ▸ ENNReal.add_le_add_right chiLe ENNReal.one
  have zPos : Dedekind.lt zero Z.toReal := (NNReal.zero_lt_iff_ne_zero Z).mpr ZNeZero
  have sPos : Dedekind.lt zero s.toReal := (NNReal.zero_lt_iff_ne_zero s).mpr sNeZero
  have zzNe : NNReal.mul Z Z ≠ NNReal.zero := fun h0 =>
    (NNReal.mul_eq_zero_iff.mp h0).elim ZNeZero ZNeZero
  have invZZNe : NNReal.div NNReal.one (NNReal.mul Z Z) ≠ NNReal.zero := fun h0 => by
    have h1 := congrArg (fun x => NNReal.mul x (NNReal.mul Z Z)) h0
    rw [NNReal.div_mul_cancel NNReal.one zzNe, NNReal.zero_mul] at h1
    exact NNReal.one_ne_zero h1
  have prodNe : NNReal.mul (NNReal.div NNReal.one (NNReal.mul Z Z)) s ≠ NNReal.zero := fun h0 =>
    (NNReal.mul_eq_zero_iff.mp h0).elim invZZNe sNeZero
  have logRatio :
      logIntegral (NNReal.mul (NNReal.div NNReal.one (NNReal.mul Z Z)) s).toReal =
        Dedekind.sub (logIntegral s.toReal) (Dedekind.add (logIntegral Z.toReal) (logIntegral Z.toReal)) := by
    rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one, NNReal.toReal_mul,
      div_eq_mul_inverse, one_mul,
      log_mul (Dedekind.inverse (Dedekind.mul Z.toReal Z.toReal)) s.toReal
        (inverse_of_positive_positive (mul_positive zPos zPos)) sPos,
      log_inverse (Dedekind.mul Z.toReal Z.toReal) (mul_positive zPos zPos),
      log_mul Z.toReal Z.toReal zPos zPos]
    real_grind
  have renyiBound : EReal.le (renyi2EReal posterior proposal)
      (EReal.ofReal (Dedekind.sub (logIntegral s.toReal)
        (Dedekind.add (logIntegral Z.toReal) (logIntegral Z.toReal)))) := by
    unfold renyi2EReal
    have mono := erealLogENNReal_mono addOneLe
    rw [erealLogENNReal_finite_pos prodNe, logRatio] at mono
    exact mono
  have klBound := EReal.le_trans (kl_le_renyi2 postProb hProp) renyiBound
  refine ⟨klBound, ?_⟩
  have klNonneg : EReal.le (EReal.ofReal zero) (klEReal posterior proposal) := by
    unfold klEReal
    cases Divergence.kl posterior proposal with
    | top => exact True.intro
    | finite k => exact k.property
  have diffNonneg : Dedekind.le zero
      (Dedekind.sub (logIntegral s.toReal)
        (Dedekind.add (logIntegral Z.toReal) (logIntegral Z.toReal))) :=
    EReal.le_trans klNonneg klBound
  have twoPos : Dedekind.lt zero (Dedekind.add one one) := add_positive one_positive one_positive
  have invTwoPos : Dedekind.lt zero (Dedekind.inverse (Dedekind.add one one)) :=
    inverse_of_positive_positive twoPos
  have twoZLeS : Dedekind.le (Dedekind.mul (Dedekind.add one one) (logIntegral Z.toReal))
      (logIntegral s.toReal) := by
    real_grind
  have scaled := Dedekind.mul_le_mul_nonnegative_left twoZLeS invTwoPos.1
  rw [← Dedekind.mul_assoc,
    Dedekind.inverse_mul_cancel (positive_iff_nonnegative_and_nonzero.mp twoPos).2,
    Dedekind.one_mul] at scaled
  exact scaled

end RenyiAndCUBO

section JensenBoundRules

variable {α β τ : Type} {source : Space α} {result : Space β}

/-- ELBO lower bound on `logMass` from any `ProperlyWeighted` sampler kernel. -/
@[trust_claim] theorem elbo_lowerBound_of_properlyWeighted
    {target : Kernel source result}
    {weighted : Kernel source (Space.product result nonnegativeBorel)}
    (pw : ∀ a, ProperlyWeighted (target a) (weighted a))
    {Z : α → NNReal} (ZNeZero : ∀ a, Z a ≠ NNReal.zero)
    (massEq : ∀ a, target a Set.univ = ENNReal.finite (Z a))
    (wPosAE : ∀ a, (weighted a).AE (fun draw => draw.2 ≠ NNReal.zero))
    (integrable : ∀ a, ∃ m, HasRealIntegral (weighted a) (fun draw => logIntegral draw.2.toReal) m) :
    lowerBoundEReal (fun a => logMass (target a))
      ⟨weighted, fun _ draw => logIntegral draw.2.toReal⟩ := by
  intro a
  obtain ⟨m, hInt⟩ := integrable a
  refine ⟨m, hInt, ?_⟩
  unfold logMass
  dsimp only
  rw [massEq a, erealLogENNReal_finite_pos (ZNeZero a)]
  exact EReal.elbo_le_logMass_of_properlyWeighted (pw a) (ZNeZero a) (massEq a) (wPosAE a) hInt

/-- Importance-Weighted ELBO (`IWELBO_K`) lower bound on `logMass`: averaging
`K > 0` independent draws from a `ProperlyWeighted` sampler gives a mean weight
`W_K` with exact expectation `Z`, so `E[log W_K] ≤ log Z`. -/
@[trust_claim] theorem iwelbo_lowerBound_of_properlyWeighted
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context} {resultFo : FirstOrder ty}
    (count : Nat) (positive : 0 < count)
    {target : Kernel environment.space resultFo.space}
    {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (samplerMeaning : FirstOrderInterpretation environment (.product resultFo (.real .nonneg)) sampler)
    (pw : ∀ input, ProperlyWeighted (target input) (samplerMeaning.kernel input))
    {Z : Env base context → NNReal} (ZNeZero : ∀ input, Z input ≠ NNReal.zero)
    (massEq : ∀ input, target input Set.univ = ENNReal.finite (Z input))
    (wPosAE : ∀ input, (samplerMeaning.kernel input).AE (fun draw => draw.2 ≠ NNReal.zero))
    {meanWeightOf : (Shape.Index [count] → ty.denote base × NNReal) → NNReal}
    (meanWeightDef : ∀ table,
      (meanWeightOf table).toReal =
        Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count]))
          (Dedekind.additiveLaws.listSum ((Shape.enumerate [count]).map fun idx => (table idx).2.toReal)))
    (meanWeightMeas : MeasurableMap (FirstOrder.tensor [count] (.product resultFo (.real .nonneg))).space
      nonnegativeBorel meanWeightOf)
    (integrable : ∀ input, ∃ m,
      HasRealIntegral ((drawsFirstOrder count samplerMeaning).kernel input)
        (fun table => logIntegral (meanWeightOf table).toReal) m) :
    lowerBoundEReal (fun input => logMass (target input))
      ⟨(drawsFirstOrder count samplerMeaning).kernel,
        fun _ table => logIntegral (meanWeightOf table).toReal⟩ := by
  intro input
  obtain ⟨m, hInt⟩ := integrable input
  refine ⟨m, hInt, ?_⟩
  unfold logMass
  dsimp only
  rw [massEq input, erealLogENNReal_finite_pos (ZNeZero input)]
  have drawProb : Measure.IsProbability ((drawsFirstOrder count samplerMeaning).kernel input) :=
    (drawsFirstOrder count samplerMeaning).kernel_isProbability input
  have posTableAE : ((drawsFirstOrder count samplerMeaning).kernel input).AE
      (fun table => meanWeightOf table ≠ NNReal.zero) := by
    let idx0 : Shape.Index [count] := (⟨0, positive⟩, ())
    have coordMeas : MeasurableMap
        (FirstOrder.tensor [count] (.product resultFo (.real .nonneg))).space
        (FirstOrder.product resultFo (.real .nonneg)).space
        (fun table => table idx0) :=
      Space.coordinate_measurable
        (fun _ : Shape.Index [count] => (FirstOrder.product resultFo (.real .nonneg)).space) idx0
    have posSetMeas : (FirstOrder.product resultFo (.real .nonneg)).space.Measurable
        (fun draw : ty.denote base × NNReal => draw.2 ≠ NNReal.zero) :=
      Space.second_measurable resultFo.space nonnegativeBorel
        (weight_support_measurable (MeasurableMap.identity nonnegativeBorel))
    have idx0Pos : ((drawsFirstOrder count samplerMeaning).kernel input).AE
        (fun table => (table idx0).2 ≠ NNReal.zero) :=
      (Measure.ae_map_iff _ coordMeas posSetMeas).mp
        (by rw [draws_coordinate_map count samplerMeaning idx0 input]; exact wPosAE input)
    refine idx0Pos.mono fun table h0 hZero => ?_
    have toR := congrArg NNReal.toReal hZero
    rw [meanWeightDef table, NNReal.toReal_zero] at toR
    have recipPos : Dedekind.lt zero (Dedekind.selection.ofRat (Shape.reciprocalCount [count])) := by
      have cPos : Dedekind.lt zero (Dedekind.selection.ofRat (count : Rat)) := by
        have hRat : (0 : Rat) < (count : Rat) := by exact_mod_cast positive
        rw [← Dedekind.ofRat_zero]
        exact (Dedekind.ofRat_lt_iff 0 (count : Rat)).mpr hRat
      have invEq : Dedekind.selection.ofRat (Shape.reciprocalCount [count]) =
          Dedekind.inverse (Dedekind.selection.ofRat (count : Rat)) := by
        have cNe : Dedekind.selection.ofRat (count : Rat) ≠ zero :=
          (positive_iff_nonnegative_and_nonzero.mp cPos).2
        rw [← Dedekind.mul_one (Dedekind.selection.ofRat (Shape.reciprocalCount [count])),
          ← Dedekind.mul_inverse_cancel cNe, ← Dedekind.mul_assoc,
          reciprocalCount_mul count positive, Dedekind.one_mul]
      rw [invEq]
      exact inverse_of_positive_positive cPos
    have sumPos : Dedekind.lt zero
        (Dedekind.additiveLaws.listSum ((Shape.enumerate [count]).map fun idx => NNReal.toReal (table idx).2)) := by
      have listPos : ∀ (l : List (Shape.Index [count])),
          idx0 ∈ l → Dedekind.lt zero (Dedekind.additiveLaws.listSum (l.map fun idx => NNReal.toReal (table idx).2)) := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons hd tl ih =>
            intro hMem
            have tlNonneg : Dedekind.le zero
                (Dedekind.additiveLaws.listSum (tl.map fun idx => NNReal.toReal (table idx).2)) := by
              clear ih hMem
              induction tl with
              | nil => exact Dedekind.le_refl zero
              | cons a b ihb =>
                  show Dedekind.le zero (Dedekind.add (NNReal.toReal (table a).2) _)
                  exact add_nonnegative ((table a).2 : NNReal).property ihb
            cases hMem with
            | head =>
                show Dedekind.lt zero (Dedekind.add (NNReal.toReal (table idx0).2) _)
                have hdPos : Dedekind.lt zero (NNReal.toReal (table idx0).2) :=
                  (NNReal.zero_lt_iff_ne_zero _).mpr h0
                have hLe : Dedekind.le (NNReal.toReal (table idx0).2)
                    (Dedekind.add (NNReal.toReal (table idx0).2)
                      (Dedekind.additiveLaws.listSum (tl.map fun idx => NNReal.toReal (table idx).2))) := by
                  have h := (add_le_add_left_iff (shift := NNReal.toReal (table idx0).2)).mpr tlNonneg
                  rwa [add_zero] at h
                exact lt_of_lt_of_le hdPos hLe
            | tail _ hIn =>
                show Dedekind.lt zero (Dedekind.add (NNReal.toReal (table hd).2) _)
                have tlP := ih hIn
                have hdN := ((table hd).2 : NNReal).property
                have hLe : Dedekind.le
                    (Dedekind.additiveLaws.listSum (tl.map fun idx => NNReal.toReal (table idx).2))
                    (Dedekind.add (NNReal.toReal (table hd).2)
                      (Dedekind.additiveLaws.listSum (tl.map fun idx => NNReal.toReal (table idx).2))) := by
                  have h := (add_le_add_right_iff
                    (shift := Dedekind.additiveLaws.listSum (tl.map fun idx => NNReal.toReal (table idx).2))).mpr hdN
                  rwa [zero_add] at h
                exact lt_of_lt_of_le tlP hLe
      exact listPos (Shape.enumerate [count]) (Shape.mem_enumerate [count] idx0)
    have prodPos := mul_positive recipPos sumPos
    exact prodPos.2 (toR ▸ Dedekind.le_refl zero)
  have meanEq : lintegral ((drawsFirstOrder count samplerMeaning).kernel input)
      (fun table => ENNReal.finite (meanWeightOf table)) = ENNReal.finite (Z input) := by
    have singleMean : lintegral (samplerMeaning.kernel input) (fun draw => ENNReal.finite draw.2) =
        ENNReal.finite (Z input) :=
      (properlyWeighted_mass (pw input)).trans (massEq input)
    have singleRealInt : HasRealIntegral (samplerMeaning.kernel input)
        (fun draw => NNReal.toReal draw.2) (Z input).toReal :=
      HasRealIntegral.of_lintegral_ofReal
        (MeasurableMap.comp weight_toReal_measurable
          (Space.second_measurable resultFo.space nonnegativeBorel))
        (fun draw => (draw.2 : NNReal).property) (Z input).property
        ((lintegral_congr (samplerMeaning.kernel input)
            fun draw => ENNReal.ofReal_toReal_finite draw.2).trans
          (singleMean.trans (ENNReal.ofReal_toReal_finite (Z input)).symm))
    have coordInt : ∀ idx : Shape.Index [count],
        HasRealIntegral ((drawsFirstOrder count samplerMeaning).kernel input)
          (fun table => NNReal.toReal (table idx).2) (Z input).toReal :=
      fun idx => draws_coordinate count samplerMeaning idx input singleRealInt
    have sumInt := HasRealIntegral.listSum drawProb coordInt (Shape.enumerate [count])
    rw [Dedekind.listSum_map_const, enumerate_length] at sumInt
    have scaledInt := sumInt.smul (Dedekind.selection.ofRat (Shape.reciprocalCount [count]))
    have valEq : Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count]))
        (Dedekind.mul (Dedekind.selection.ofRat (count : Rat)) (Z input).toReal) =
        (Z input).toReal := by
      rw [← Dedekind.mul_assoc, reciprocalCount_mul count positive, Dedekind.one_mul]
    rw [valEq] at scaledInt
    have meanRealInt : HasRealIntegral ((drawsFirstOrder count samplerMeaning).kernel input)
        (fun table => (meanWeightOf table).toReal) (Z input).toReal :=
      scaledInt.congr fun table => (meanWeightDef table).symm
    obtain ⟨_, posM, negM, hPos, hNeg, hVal⟩ := hasRealIntegral_iff_parts.mp meanRealInt
    have negZero : negM = NNReal.zero := by
      have ae0 : ((drawsFirstOrder count samplerMeaning).kernel input).AE
          (fun table => ENNReal.ofReal (Dedekind.neg (meanWeightOf table).toReal) = ENNReal.zero) :=
        Measure.ae_of_forall fun table =>
          ENNReal.ofReal_eq_zero_iff.mpr (neg_nonpositive_iff.mp (meanWeightOf table).property)
      rw [lintegral_eq_zero_of_ae_zero ae0] at hNeg
      exact ENNReal.finite_injective hNeg.symm
    rw [negZero, NNReal.toReal_zero, Dedekind.sub_zero] at hVal
    have posEqZ : posM = Z input := NNReal.ext hVal.symm
    exact (lintegral_congr ((drawsFirstOrder count samplerMeaning).kernel input)
        fun table => (ENNReal.ofReal_toReal_finite (meanWeightOf table)).symm).trans
      (hPos.trans (congrArg ENNReal.finite posEqZ))
  exact EReal.jensen_log_le drawProb meanWeightMeas posTableAE (ZNeZero input) meanEq hInt

/-- Certified ELBO `lowerBoundEReal` on `logMass` from a `StrictReciprocal`
sampler family, together with the reverse-KL gap bound. -/
@[trust_claim] theorem elbo_lowerBound_of_strictReciprocal
    {base target qLaw : Kernel source result}
    {weighted : Kernel source (Space.product result nonnegativeBorel)}
    (baseSigma : ∀ a, Measure.SigmaFinite (base a))
    {pTilde q : α → β → NNReal}
    (pTildeMeas : ∀ a, MeasurableMap result nonnegativeBorel (pTilde a))
    (qMeas : ∀ a, MeasurableMap result nonnegativeBorel (q a))
    (targetDensity : ∀ a, Measure.IsDensity (target a) (base a) (fun z => ENNReal.finite (pTilde a z)))
    (qDensity : ∀ a, Measure.IsDensity (qLaw a) (base a) (fun z => ENNReal.finite (q a z)))
    {Z : α → NNReal} (ZNeZero : ∀ a, Z a ≠ NNReal.zero)
    (massEq : ∀ a, target a Set.univ = ENNReal.finite (Z a))
    (strict : ∀ a, StrictReciprocal (base a) (qLaw a) (weighted a))
    (hAC : ∀ a, Measure.AbsolutelyContinuous (qLaw a)
      (Measure.normalize (target a) (Measure.IsNormalizable.of_finite_mass (massEq a) (ZNeZero a))))
    (rPosAE : ∀ a, (weighted a).AE (fun draw => draw.2 ≠ NNReal.zero))
    {entQ logPTildeQ negLogR : α → Carrier}
    (entQInt : ∀ a, HasRealIntegral (qLaw a) (fun z => logIntegral (q a z).toReal) (entQ a))
    (logPTildeInt : ∀ a, HasRealIntegral (qLaw a) (fun z => logIntegral (pTilde a z).toReal)
      (logPTildeQ a))
    (rInt : ∀ a, HasRealIntegral (weighted a) (fun draw => Dedekind.neg (logIntegral draw.2.toReal))
      (negLogR a)) :
    lowerBoundEReal (fun a => logMass (target a))
      ⟨weighted, fun a draw => Dedekind.add (logIntegral (pTilde a draw.1).toReal)
        (logIntegral draw.2.toReal)⟩ := by
  intro a
  have pulledP : HasRealIntegral (weighted a) (fun draw => logIntegral (pTilde a draw.1).toReal)
      (logPTildeQ a) :=
    hasRealIntegral_comap_of_map_eq (Space.first_measurable result nonnegativeBorel)
      (strict a).marginal (logPTildeInt a)
  have logRInt : HasRealIntegral (weighted a) (fun draw => logIntegral draw.2.toReal)
      (Dedekind.neg (negLogR a)) :=
    (rInt a).neg.congr fun draw => Dedekind.neg_neg _
  have elboInt : HasRealIntegral (weighted a)
      (fun draw => Dedekind.add (logIntegral (pTilde a draw.1).toReal) (logIntegral draw.2.toReal))
      (Dedekind.sub (logPTildeQ a) (negLogR a)) := by
    rw [Dedekind.sub_eq_add_neg]
    exact pulledP.add logRInt
  have ⟨elboLe, _⟩ := elbo_le_logMass_of_strictReciprocal (baseSigma a) (pTildeMeas a) (qMeas a)
    (targetDensity a) (qDensity a) (ZNeZero a) (massEq a) (strict a) (hAC a) (rPosAE a)
    (entQInt a) (logPTildeInt a) (rInt a)
  refine ⟨Dedekind.sub (logPTildeQ a) (negLogR a), elboInt, ?_⟩
  unfold logMass
  dsimp only
  rw [massEq a, erealLogENNReal_finite_pos (ZNeZero a)]
  exact elboLe

/-- Certified AIDE `upperBoundEReal` on `KL(μ ‖ ν)` from a `StrictReciprocal`
sampler for `μ` paired with an `UnbiasedEstimate` kernel for `ν`. -/
@[trust_claim] theorem aide_kl_upperBound
    {base μ ν : Kernel source result}
    {weighted : Kernel source (Space.product result nonnegativeBorel)}
    (baseSigma : ∀ a, Measure.SigmaFinite (base a))
    {p q : α → β → NNReal}
    (pMeas : ∀ a, MeasurableMap result nonnegativeBorel (p a))
    (qMeas : ∀ a, MeasurableMap result nonnegativeBorel (q a))
    (hp : ∀ a, Measure.IsDensity (μ a) (base a) (fun z => ENNReal.finite (p a z)))
    (hq : ∀ a, Measure.IsDensity (ν a) (base a) (fun z => ENNReal.finite (q a z)))
    (hνProb : ∀ a, Measure.IsProbability (ν a))
    (hAC : ∀ a, Measure.AbsolutelyContinuous (μ a) (ν a))
    (strict : ∀ a, StrictReciprocal (base a) (μ a) (weighted a))
    (rPosAE : ∀ a, (weighted a).AE (fun draw => draw.2 ≠ NNReal.zero))
    {estQ : α → Kernel result nonnegativeBorel}
    (unbiased : ∀ a, UnbiasedEstimate (fun z => ENNReal.finite (q a z)) (estQ a))
    (estPosAE : ∀ a z, q a z ≠ NNReal.zero → (estQ a z).AE (fun w => w ≠ NNReal.zero))
    {entP negLogQ negLogR negLogEst : α → Carrier}
    {fiberBound : α → β → Carrier}
    (entPInt : ∀ a, HasRealIntegral (μ a) (fun z => logIntegral (p a z).toReal) (entP a))
    (negLogQInt : ∀ a, HasRealIntegral (μ a) (fun z => Dedekind.neg (logIntegral (q a z).toReal))
      (negLogQ a))
    (rInt : ∀ a, HasRealIntegral (weighted a)
      (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) (negLogR a))
    (fiberInt : ∀ a z, q a z ≠ NNReal.zero →
      HasRealIntegral (estQ a z) (fun w => Dedekind.neg (logIntegral w.toReal)) (fiberBound a z))
    (outerInt : ∀ a, HasRealIntegral (μ a) (fiberBound a) (negLogEst a))
    {draws : Kernel source (Space.product (Space.product result nonnegativeBorel) nonnegativeBorel)}
    (drawsInt : ∀ a, HasRealIntegral (draws a)
      (fun triple => Dedekind.add (Dedekind.neg (logIntegral triple.1.2.toReal))
        (Dedekind.neg (logIntegral triple.2.toReal)))
      (Dedekind.add (negLogR a) (negLogEst a))) :
    upperBoundEReal (fun a => klEReal (μ a) (ν a))
      ⟨draws, fun _ triple =>
        Dedekind.add (Dedekind.neg (logIntegral triple.1.2.toReal))
          (Dedekind.neg (logIntegral triple.2.toReal))⟩ := by
  intro a
  have klLe := kl_le_aide_of_strictReciprocal_and_unbiased (baseSigma a) (pMeas a) (qMeas a)
    (hp a) (hq a) (hνProb a) (hAC a) (strict a) (rPosAE a) (unbiased a) (estPosAE a)
    (entPInt a) (negLogQInt a) (rInt a) (fiberInt a) (outerInt a)
  have boundNonneg : Dedekind.le zero (Dedekind.add (negLogR a) (negLogEst a)) := by
    cases hkl : Divergence.kl (μ a) (ν a) with
    | top =>
        rw [hkl] at klLe
        exact False.elim (ENNReal.finite_ne_top (NNReal.ofReal _) (ENNReal.top_le_iff.mp klLe))
    | finite kv =>
        rw [hkl] at klLe
        rcases Dedekind.le_total zero (Dedekind.add (negLogR a) (negLogEst a)) with hnn | hnp
        · exact hnn
        · have zeroEq : ENNReal.ofReal (Dedekind.add (negLogR a) (negLogEst a)) = ENNReal.zero :=
            ENNReal.ofReal_eq_zero_iff.mpr hnp
          rw [zeroEq] at klLe
          have kv0 : kv = NNReal.zero := ENNReal.finite_injective (ENNReal.eq_zero_of_le_zero klLe)
          have rNonneg : Dedekind.le zero (Dedekind.add (negLogR a) (negLogEst a)) := by
            have := EReal.strictReciprocal_negLog_ge (strict a) (pMeas a) (hp a) (baseSigma a)
              (rPosAE a) (entPInt a) (rInt a)
            have klEq0 : Divergence.kl (μ a) (ν a) = ENNReal.zero := by rw [hkl, kv0]; rfl
            have eqMuNu : μ a = ν a :=
              (Divergence.kl_eq_zero_iff (strict a).probability.to_finite (hνProb a).to_finite).mp klEq0
            have aePQ := (hp a).ae_eq (eqMuNu ▸ hq a) (baseSigma a)
              (finite_weight_measurable (pMeas a)) (finite_weight_measurable (qMeas a))
            have aePQMu : (μ a).AEEq (fun z => logIntegral (p a z).toReal)
                (fun z => logIntegral (q a z).toReal) :=
              (Measure.AbsolutelyContinuous.ae (hp a).absolutelyContinuous aePQ).mono fun z hz => by
                have := ENNReal.finite_injective hz
                dsimp only
                rw [this]
            have negEntEq : Dedekind.neg (entP a) = negLogQ a := by
              have h1 := (entPInt a).neg.congr_ae (negLogQInt a).measurable
                (aePQMu.mono fun z hz => congrArg Dedekind.neg hz)
              exact h1.unique (negLogQInt a)
            have qPosMu : (μ a).AE (fun z => q a z ≠ NNReal.zero) := by
              have vanQ : result.Measurable (fun z => q a z = NNReal.zero) := by
                have h := (finite_weight_measurable (qMeas a)).eq_set
                  (ENNRealMeasurable.constant result ENNReal.zero)
                have eqS : (fun z => q a z = NNReal.zero) =
                    fun z => ENNReal.finite (q a z) = ENNReal.zero :=
                  Set.ext fun z => ⟨fun eq => by rw [eq]; rfl, fun eq => ENNReal.finite_injective eq⟩
                rw [eqS]
                exact h
              have qNull : (ν a) (fun z => q a z = NNReal.zero) = ENNReal.zero := by
                rw [(hq a).eq_withDensity]
                apply (Measure.withDensity_apply_eq_zero_iff
                  (finite_weight_measurable (qMeas a)) vanQ).mpr
                exact (base a).null_empty.mono fun _ m => m.2 (congrArg ENNReal.finite m.1)
              exact Measure.NullSet.mono (hAC a vanQ qNull) fun _ h => Classical.byContradiction h
            have fbGe : Dedekind.le (negLogQ a) (negLogEst a) :=
              hasRealIntegral_mono_ae (negLogQInt a) (outerInt a)
                (qPosMu.mono fun z hqz =>
                  EReal.unbiasedEstimate_negLog_ge (unbiased a) z hqz (estPosAE a z hqz)
                    (fiberInt a z hqz))
            real_grind
          exact rNonneg
  refine ⟨Dedekind.add (negLogR a) (negLogEst a), drawsInt a, ?_⟩
  unfold klEReal
  rw [← ereal_ofENNReal_ofReal boundNonneg]
  exact (ereal_ofENNReal_le_iff _ _).mpr klLe

/-- Certified `upperBoundEReal` on Jeffreys divergence from ELBO and EUBO bounds
on the same target `log Z`, cancelling `log Z` identically. -/
@[trust_claim] theorem jeffreys_upperBound_of_eubo_sub_elbo
    {μ ν : Kernel source result} {logZ elbo eubo : α → Carrier}
    (elboBound : ∀ a, ENNReal.le (Divergence.kl (ν a) (μ a))
      (ENNReal.ofReal (Dedekind.sub (logZ a) (elbo a))))
    (euboBound : ∀ a, ENNReal.le (Divergence.kl (μ a) (ν a))
      (ENNReal.ofReal (Dedekind.sub (eubo a) (logZ a))))
    (elboLe : ∀ a, Dedekind.le (elbo a) (logZ a))
    (logZLe : ∀ a, Dedekind.le (logZ a) (eubo a))
    {tables₁ tables₂ : Type} {sp₁ : Space tables₁} {sp₂ : Space tables₂}
    {estU : RealBoundEstimator source sp₁} {estL : RealBoundEstimator source sp₂}
    (probU : ∀ a, Measure.IsProbability (estU.draws a))
    (probL : ∀ a, Measure.IsProbability (estL.draws a))
    (intU : ∀ a, HasRealIntegral (estU.draws a) (estU.estimate a) (eubo a))
    (intL : ∀ a, HasRealIntegral (estL.draws a) (estL.estimate a) (elbo a)) :
    upperBoundEReal (fun a => jeffreysEReal (μ a) (ν a))
      (estU.subProd estL probU probL) := by
  have subBound : upperBoundReal (fun a => Dedekind.sub (eubo a) (elbo a))
      (estU.subProd estL probU probL) :=
    upperBoundReal_sub_prod probU probL
      (unbiasedReal_to_upperBoundReal intU) (unbiasedReal_to_lowerBoundReal intL)
  intro a
  obtain ⟨m, hInt, hLe⟩ := subBound a
  refine ⟨m, hInt, ?_⟩
  have ⟨_, _, jLe⟩ := jeffreys_le_eubo_sub_elbo (elboBound a) (euboBound a) (elboLe a) (logZLe a)
  have nonneg : Dedekind.le zero (Dedekind.sub (eubo a) (elbo a)) := by
    have h1 := elboLe a
    have h2 := logZLe a
    real_grind
  have jEReal : EReal.le (jeffreysEReal (μ a) (ν a))
      (EReal.ofReal (Dedekind.sub (eubo a) (elbo a))) := by
    unfold jeffreysEReal
    rw [← ereal_ofENNReal_ofReal nonneg]
    exact (ereal_ofENNReal_le_iff _ _).mpr jLe
  exact EReal.le_trans jEReal hLe

end JensenBoundRules

section BindCancellationAndChainRule

variable {α β γ δ τ : Type} {source : Space α} {mid : Space β} {target : Space γ}
  {obs : Space δ} {tables : Space τ}

/-- Shared trailing exact Markov continuation cancellation for `KL`:
`KL(P >>= K ‖ Q >>= K) ≤ KL(P ‖ Q)` so an upper bound on `(P, Q)` directly
upper-bounds `(P >>= K, Q >>= K)` with the EXACT same estimator (never executing
or scoring `K`). -/
@[trust_claim] theorem kl_bind_same_right_upperBound
    {P Q : Kernel source mid} (hP : ∀ a, Measure.IsProbability (P a))
    (hQ : ∀ a, Measure.IsProbability (Q a))
    {K : α → Kernel mid target} (hK : ∀ a x, Measure.IsProbability (K a x))
    {est : RealBoundEstimator source tables}
    (bound : upperBoundEReal (fun a => klEReal (P a) (Q a)) est) :
    upperBoundEReal (fun a => klEReal ((P a).bind (K a)) ((Q a).bind (K a))) est :=
  upperBoundEReal_mono
    (fun a => (ereal_ofENNReal_le_iff _ _).mpr (kl_bind_same_right (hP a) (hQ a) (hK a)))
    bound

/-- Shared trailing exact Markov continuation cancellation for `KL` with
`Unit ⊕ ℝ` extended estimators. -/
@[trust_claim] theorem kl_bind_same_right_upperBoundExt
    {P Q : Kernel source mid} (hP : ∀ a, Measure.IsProbability (P a))
    (hQ : ∀ a, Measure.IsProbability (Q a))
    {K : α → Kernel mid target} (hK : ∀ a x, Measure.IsProbability (K a x))
    {est : ExtBoundEstimator source tables}
    (bound : upperBoundExt (fun a => klEReal (P a) (Q a)) est) :
    upperBoundExt (fun a => klEReal ((P a).bind (K a)) ((Q a).bind (K a))) est :=
  upperBoundExt_mono
    (fun a => (ereal_ofENNReal_le_iff _ _).mpr (kl_bind_same_right (hP a) (hQ a) (hK a)))
    bound

/-- Shared trailing exact Markov continuation cancellation for Jeffreys
divergence: `J(P >>= K, Q >>= K) ≤ J(P, Q)`. -/
@[trust_claim] theorem jeffreys_bind_same_right_upperBound
    {P Q : Kernel source mid} (hP : ∀ a, Measure.IsProbability (P a))
    (hQ : ∀ a, Measure.IsProbability (Q a))
    {K : α → Kernel mid target} (hK : ∀ a x, Measure.IsProbability (K a x))
    {est : RealBoundEstimator source tables}
    (bound : upperBoundEReal (fun a => jeffreysEReal (P a) (Q a)) est) :
    upperBoundEReal (fun a => jeffreysEReal ((P a).bind (K a)) ((Q a).bind (K a))) est :=
  upperBoundEReal_mono
    (fun a => (ereal_ofENNReal_le_iff _ _).mpr (jeffreys_bind_same_right (hP a) (hQ a) (hK a)))
    bound

/-- Shared trailing exact Markov continuation cancellation for Jeffreys
divergence with `Unit ⊕ ℝ` extended estimators. -/
@[trust_claim] theorem jeffreys_bind_same_right_upperBoundExt
    {P Q : Kernel source mid} (hP : ∀ a, Measure.IsProbability (P a))
    (hQ : ∀ a, Measure.IsProbability (Q a))
    {K : α → Kernel mid target} (hK : ∀ a x, Measure.IsProbability (K a x))
    {est : ExtBoundEstimator source tables}
    (bound : upperBoundExt (fun a => jeffreysEReal (P a) (Q a)) est) :
    upperBoundExt (fun a => jeffreysEReal ((P a).bind (K a)) ((Q a).bind (K a))) est :=
  upperBoundExt_mono
    (fun a => (ereal_ofENNReal_le_iff _ _).mpr (jeffreys_bind_same_right (hP a) (hQ a) (hK a)))
    bound

/-- Exact shared-continuation cancellation for joint semiproducts preserves both
upper and lower bounds on `KL`. -/
@[trust_claim] theorem kl_semiproduct_same_right_upperBound
    {P Q : Kernel source mid} (hP : ∀ a, Measure.IsProbability (P a))
    (hQ : ∀ a, Measure.IsProbability (Q a))
    {K : α → Kernel mid target} (hK : ∀ a x, Measure.IsProbability (K a x))
    {est : RealBoundEstimator source tables}
    (bound : upperBoundEReal (fun a => klEReal (P a) (Q a)) est) :
    upperBoundEReal
      (fun a => klEReal ((P a).semiproduct (K a) (Kernel.IsSFinite.ofMarkov (hK a)))
        ((Q a).semiproduct (K a) (Kernel.IsSFinite.ofMarkov (hK a)))) est :=
  upperBoundEReal_mono
    (fun a => by
      unfold klEReal
      rw [kl_semiproduct_same_right (hP a) (hQ a) (hK a)]
      exact EReal.le_refl _)
    bound

/-- Exact shared-continuation cancellation for joint semiproducts preserves both
upper and lower bounds on Jeffreys divergence. -/
@[trust_claim] theorem jeffreys_semiproduct_same_right_upperBound
    {P Q : Kernel source mid} (hP : ∀ a, Measure.IsProbability (P a))
    (hQ : ∀ a, Measure.IsProbability (Q a))
    {K : α → Kernel mid target} (hK : ∀ a x, Measure.IsProbability (K a x))
    {est : RealBoundEstimator source tables}
    (bound : upperBoundEReal (fun a => jeffreysEReal (P a) (Q a)) est) :
    upperBoundEReal
      (fun a => jeffreysEReal ((P a).semiproduct (K a) (Kernel.IsSFinite.ofMarkov (hK a)))
        ((Q a).semiproduct (K a) (Kernel.IsSFinite.ofMarkov (hK a)))) est :=
  upperBoundEReal_mono
    (fun a => by
      unfold jeffreysEReal
      rw [jeffreys_semiproduct_same_right (hP a) (hQ a) (hK a)]
      exact EReal.le_refl _)
    bound

/-- Shared observation-dependent readback cancellation for `jointJeffreysAgainst`:
when both the joint law `(z, x)` and the conditional proposal `Q(z | x)` extend a
residual joint `joint₀(z₀, x)` and residual proposal `Q₀(z₀ | x)` by the SAME
exact Markov readback kernel `readback(z | z₀, x)`, expected Jeffreys divergence
contracts: `jointJeffreysAgainst joint Q ≤ jointJeffreysAgainst joint₀ Q₀`.
The delivered bound estimator runs strictly on the residual space and never
executes or scores `readback`. -/
@[trust_claim] theorem jointJeffreysAgainst_bind_same_readback
    {joint₀ : Measure (Space.product mid obs)} (hJoint₀ : Measure.IsProbability joint₀)
    {Q₀ : Kernel obs mid} (hQ₀ : ∀ x, Measure.IsProbability (Q₀ x))
    {readback : Kernel (Space.product mid obs) target}
    (hRead : ∀ p, Measure.IsProbability (readback p)) :
    let liftJoint : Kernel (Space.product mid obs) (Space.product target obs) :=
      { toFun := fun p => (readback p).map (fun z => (z, p.2))
          (Space.pair_measurable (MeasurableMap.identity target)
            (MeasurableMap.constant target obs p.2))
        measurable := fun {E} hE => by
          let attachK := Kernel.attach readback (Kernel.IsSFinite.ofMarkov hRead)
          have projM : MeasurableMap (Space.product (Space.product mid obs) target)
              (Space.product target obs) (fun q => (q.2, q.1.2)) :=
            Space.pair_measurable (Space.second_measurable _ _)
              (MeasurableMap.comp (Space.second_measurable mid obs) (Space.first_measurable _ _))
          have eqAt : (fun p => (readback p).map (fun z => (z, p.2))
                (Space.pair_measurable (MeasurableMap.identity target)
                  (MeasurableMap.constant target obs p.2)) E) =
              fun p => attachK p (Set.preimage (fun q => (q.2, q.1.2)) E) := by
            funext p
            rw [Measure.map_apply _ _ _ hE, Kernel.attach_apply,
              Measure.map_apply _ _ (Kernel.pair_left_measurable p) (projM hE)]
            rfl
          rw [eqAt]
          exact attachK.measurable (projM hE) }
    let liftedQ : Kernel obs target :=
      { toFun := fun x => (Q₀ x).bind
          (readback.precomp (fun z₀ => (z₀, x))
            (Space.pair_measurable (MeasurableMap.identity mid)
              (MeasurableMap.constant mid obs x)))
        measurable := fun {B} hB => by
          have secM : ENNRealMeasurable (Space.product obs mid)
              (fun p => readback (p.2, p.1) B) :=
            (readback.measurable hB).comp (Space.swap_measurable obs mid)
          have eqBind : (fun x => ((Q₀ x).bind (readback.precomp (fun z₀ => (z₀, x))
                (Space.pair_measurable (MeasurableMap.identity mid)
                  (MeasurableMap.constant mid obs x)))) B) =
              fun x => lintegral (Q₀ x) (fun z₀ => readback (z₀, x) B) := by
            funext x
            rw [Measure.bind_apply _ _ hB]
            rfl
          rw [eqBind]
          exact Kernel.lintegral_measurable_joint Q₀ (Kernel.IsSFinite.ofMarkov hQ₀) secM }
    ENNReal.le
      (jointJeffreysAgainst (joint₀.bind liftJoint) liftedQ
        (Kernel.IsSFinite.ofMarkov fun x => by
          constructor
          rw [Measure.bind_apply _ _ target.univ]
          have oneFn : (fun z₀ => readback (z₀, x) Set.univ) = fun _ => ENNReal.one :=
            funext fun z₀ => (hRead (z₀, x)).univ_eq_one
          change lintegral (Q₀ x) (fun z₀ => readback (z₀, x) Set.univ) = ENNReal.one
          rw [oneFn, lintegral_const, (hQ₀ x).univ_eq_one, ENNReal.mul_one]))
      (jointJeffreysAgainst joint₀ Q₀ (Kernel.IsSFinite.ofMarkov hQ₀)) := by
  intro liftJoint liftedQ
  have hLiftedQ : ∀ x, Measure.IsProbability (liftedQ x) := fun x => by
    constructor
    rw [Measure.bind_apply _ _ target.univ]
    have oneFn : (fun z₀ => readback (z₀, x) Set.univ) = fun _ => ENNReal.one :=
      funext fun z₀ => (hRead (z₀, x)).univ_eq_one
    change lintegral (Q₀ x) (fun z₀ => readback (z₀, x) Set.univ) = ENNReal.one
    rw [oneFn, lintegral_const, (hQ₀ x).univ_eq_one, ENNReal.mul_one]
  let liftSwap : Kernel (Space.product obs mid) (Space.product obs target) :=
    { toFun := fun p => (readback (p.2, p.1)).map (fun z => (p.1, z))
        (Space.pair_measurable (MeasurableMap.constant target obs p.1)
          (MeasurableMap.identity target))
      measurable := fun {E} hE => by
        let swapRead : Kernel (Space.product obs mid) target :=
          readback.precomp Prod.swap (Space.swap_measurable obs mid)
        have hSwapRead : Kernel.IsSFinite swapRead :=
          Kernel.IsSFinite.ofMarkov fun p => hRead (p.2, p.1)
        let attachK := Kernel.attach swapRead hSwapRead
        have projM : MeasurableMap (Space.product (Space.product obs mid) target)
            (Space.product obs target) (fun q => (q.1.1, q.2)) :=
          Space.pair_measurable
            (MeasurableMap.comp (Space.first_measurable obs mid) (Space.first_measurable _ _))
            (Space.second_measurable _ _)
        have eqAt : (fun p : δ × β => (readback (p.2, p.1)).map (fun z => (p.1, z))
              (Space.pair_measurable (MeasurableMap.constant target obs p.1)
                (MeasurableMap.identity target)) E) =
            fun p : δ × β => attachK p (Set.preimage (fun q : (δ × β) × γ => (q.1.1, q.2)) E) := by
          funext p
          rw [Measure.map_apply _ _
              (Space.pair_measurable (MeasurableMap.constant target obs p.1)
                (MeasurableMap.identity target)) hE,
            Kernel.attach_apply,
            Measure.map_apply _ _ (Kernel.pair_left_measurable p) (projM hE)]
          rfl
        rw [eqAt]
        exact attachK.measurable (projM hE) }
  have hLiftSwap : ∀ p, Measure.IsProbability (liftSwap p) := fun p =>
    (hRead (p.2, p.1)).map (fun z => (p.1, z))
      (Space.pair_measurable (MeasurableMap.constant target obs p.1)
        (MeasurableMap.identity target))
  have margSame : (joint₀.bind liftJoint).map Prod.snd (Space.second_measurable target obs) =
      joint₀.map Prod.snd (Space.second_measurable mid obs) := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply _ _ _ hA, Measure.bind_apply _ _ (Space.second_measurable target obs hA),
      Measure.map_apply _ _ _ hA]
    have sliceEq : (fun p : β × δ => liftJoint p (Set.preimage Prod.snd A)) =
        ennrealIndicator (Set.preimage Prod.snd A) (fun _ => ENNReal.one) := by
      funext p
      classical
      change ((readback p).map (fun z => (z, p.2)) _ (Set.preimage Prod.snd A)) = _
      rw [Measure.map_apply _ _ _ (Space.second_measurable target obs hA)]
      by_cases hp : A p.2
      · rw [ennrealIndicator_of_mem (region := Set.preimage Prod.snd A) hp]
        have preU : Set.preimage (fun z : γ => (z, p.2)) (Set.preimage Prod.snd A) = Set.univ :=
          Set.ext fun _ => ⟨fun _ => True.intro, fun _ => hp⟩
        rw [preU, (hRead p).univ_eq_one]
      · rw [ennrealIndicator_of_not_mem (region := Set.preimage Prod.snd A) hp]
        have preE : Set.preimage (fun z : γ => (z, p.2)) (Set.preimage Prod.snd A) = Set.empty :=
          Set.ext fun _ => ⟨fun h => hp h, False.elim⟩
        rw [preE, Measure.empty_apply]
    rw [sliceEq, lintegral_indicator joint₀ _ (Space.second_measurable mid obs hA),
      lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul]
  have swapJointEq : (joint₀.bind liftJoint).map Prod.swap (Space.swap_measurable target obs) =
      (joint₀.map Prod.swap (Space.swap_measurable mid obs)).bind liftSwap := by
    apply Measure.ext
    intro E hE
    have preSwapMeas : (Space.product target obs).Measurable (Set.preimage Prod.swap E) :=
      Space.swap_measurable target obs hE
    have swapMidMeas : MeasurableMap (Space.product mid obs) (Space.product obs mid) Prod.swap :=
      Space.swap_measurable mid obs
    rw [Measure.map_apply _ _ _ hE, Measure.bind_apply _ _ preSwapMeas,
      Measure.bind_apply _ _ hE,
      lintegral_map _ _ swapMidMeas (liftSwap.measurable hE)]
    apply lintegral_congr
    intro p
    change (readback p).map (fun z => (z, p.2)) _ (Set.preimage Prod.swap E) =
      (readback p).map (fun z => (p.2, z)) _ E
    rw [Measure.map_apply _ _ _ preSwapMeas, Measure.map_apply _ _ _ hE]
    rfl
  have semiEq : ((joint₀.map Prod.snd (Space.second_measurable mid obs)).semiproduct liftedQ
        (Kernel.IsSFinite.ofMarkov hLiftedQ)) =
      ((joint₀.map Prod.snd (Space.second_measurable mid obs)).semiproduct Q₀
        (Kernel.IsSFinite.ofMarkov hQ₀)).bind liftSwap := by
    apply Measure.ext
    intro E hE
    rw [Measure.semiproduct_apply _ _ _ hE, Measure.bind_apply _ _ hE,
      lintegral_semiproduct _ _ _ (liftSwap.measurable hE)]
    apply lintegral_congr
    intro x
    change ((Q₀ x).bind (readback.precomp (fun z₀ => (z₀, x)) _))
        (Set.preimage (fun z => (x, z)) E) =
      lintegral (Q₀ x) (fun z₀ => liftSwap (x, z₀) E)
    rw [Measure.bind_apply _ _
        ((Space.pair_measurable (MeasurableMap.constant target obs x)
          (MeasurableMap.identity target)) hE)]
    apply lintegral_congr
    intro z₀
    change readback (z₀, x) (Set.preimage (fun z => (x, z)) E) =
      ((readback (z₀, x)).map (fun z => (x, z)) _ E)
    rw [Measure.map_apply _ _ _ hE]
  unfold jointJeffreysAgainst
  rw [margSame, swapJointEq, semiEq]
  have prob1 : Measure.IsProbability (joint₀.map Prod.swap (Space.swap_measurable mid obs)) :=
    hJoint₀.map _ _
  have prob2 : Measure.IsProbability
      ((joint₀.map Prod.snd (Space.second_measurable mid obs)).semiproduct Q₀
        (Kernel.IsSFinite.ofMarkov hQ₀)) := by
    constructor
    rw [Measure.semiproduct_apply _ _ _ (Space.product obs mid).univ]
    have oneFn : (fun x => Q₀ x (Set.preimage (fun z₀ => (x, z₀)) Set.univ)) = fun _ => ENNReal.one :=
      funext fun x => (hQ₀ x).univ_eq_one
    rw [oneFn, lintegral_const, (hJoint₀.map _ _).univ_eq_one, ENNReal.mul_one]
  exact jeffreys_bind_same_right prob1 prob2 hLiftSwap

/-- Structural chain rule for `KL` across sequential `semiproduct`s: decomposes
an upper bound on `KL(μ₁ ⋉ K₁ ‖ μ₂ ⋉ K₂)` into the sum of an independent upper
bound on the marginal `KL(μ₁ ‖ μ₂)` and an independent upper bound on the
conditional step `∫ KL(K₁ x ‖ K₂ x) dμ₁(x)`, enabling per-step error
localization. -/
@[trust_claim] theorem kl_semiproduct_chain_rule_upperBound
    {tables₁ tables₂ : Type} {sp₁ : Space tables₁} {sp₂ : Space tables₂}
    {μ₁ μ₂ : Kernel source mid}
    (hμ₁ : ∀ a, Measure.IsProbability (μ₁ a)) (hμ₂ : ∀ a, Measure.IsProbability (μ₂ a))
    {K₁ K₂ : α → Kernel mid target}
    (hK₁ : ∀ a x, Measure.IsProbability (K₁ a x))
    (hK₂ : ∀ a x, Measure.IsProbability (K₂ a x))
    (d : ∀ a, Kernel.RadonNikodymDerivative (K₁ a) (K₂ a))
    {estMarg : RealBoundEstimator source sp₁} {estStep : RealBoundEstimator source sp₂}
    (probMarg : ∀ a, Measure.IsProbability (estMarg.draws a))
    (probStep : ∀ a, Measure.IsProbability (estStep.draws a))
    (boundMarg : upperBoundEReal (fun a => klEReal (μ₁ a) (μ₂ a)) estMarg)
    (boundStep : upperBoundEReal
      (fun a => EReal.ofENNReal (lintegral (μ₁ a) (fun x => Divergence.kl (K₁ a x) (K₂ a x))))
      estStep) :
    upperBoundEReal
      (fun a => klEReal
        ((μ₁ a).semiproduct (K₁ a) (Kernel.IsSFinite.ofMarkov (hK₁ a)))
        ((μ₂ a).semiproduct (K₂ a) (Kernel.IsSFinite.ofMarkov (hK₂ a))))
      (estMarg.addProd estStep probMarg probStep) := by
  have sumBound := upperBoundEReal_add_prod probMarg probStep boundMarg boundStep
  refine upperBoundEReal_mono (fun a => ?_) sumBound
  unfold klEReal
  rw [kl_semiproduct_chain_rule (hμ₁ a) (hμ₂ a) (hK₁ a) (hK₂ a) (d a), ereal_ofENNReal_add]
  exact EReal.le_refl _

/-- Structural chain rule for Jeffreys divergence across sequential
`semiproduct`s: decomposes an upper bound on `J(μ₁ ⋉ K₁, μ₂ ⋉ K₂)` into the
marginal bound plus the forward and reverse conditional step bounds. -/
@[trust_claim] theorem jeffreys_semiproduct_chain_rule_upperBound
    {tables₁ tables₂ : Type} {sp₁ : Space tables₁} {sp₂ : Space tables₂}
    {μ₁ μ₂ : Kernel source mid}
    (hμ₁ : ∀ a, Measure.IsProbability (μ₁ a)) (hμ₂ : ∀ a, Measure.IsProbability (μ₂ a))
    {K₁ K₂ : α → Kernel mid target}
    (hK₁ : ∀ a x, Measure.IsProbability (K₁ a x))
    (hK₂ : ∀ a x, Measure.IsProbability (K₂ a x))
    (d₁₂ : ∀ a, Kernel.RadonNikodymDerivative (K₁ a) (K₂ a))
    (d₂₁ : ∀ a, Kernel.RadonNikodymDerivative (K₂ a) (K₁ a))
    {estMarg : RealBoundEstimator source sp₁} {estStep : RealBoundEstimator source sp₂}
    (probMarg : ∀ a, Measure.IsProbability (estMarg.draws a))
    (probStep : ∀ a, Measure.IsProbability (estStep.draws a))
    (boundMarg : upperBoundEReal (fun a => jeffreysEReal (μ₁ a) (μ₂ a)) estMarg)
    (boundStep : upperBoundEReal
      (fun a => EReal.ofENNReal (ENNReal.add
        (lintegral (μ₁ a) (fun x => Divergence.kl (K₁ a x) (K₂ a x)))
        (lintegral (μ₂ a) (fun x => Divergence.kl (K₂ a x) (K₁ a x)))))
      estStep) :
    upperBoundEReal
      (fun a => jeffreysEReal
        ((μ₁ a).semiproduct (K₁ a) (Kernel.IsSFinite.ofMarkov (hK₁ a)))
        ((μ₂ a).semiproduct (K₂ a) (Kernel.IsSFinite.ofMarkov (hK₂ a))))
      (estMarg.addProd estStep probMarg probStep) := by
  have sumBound := upperBoundEReal_add_prod probMarg probStep boundMarg boundStep
  refine upperBoundEReal_mono (fun a => ?_) sumBound
  unfold jeffreysEReal
  rw [jeffreys_semiproduct_chain_rule (hμ₁ a) (hμ₂ a) (hK₁ a) (hK₂ a) (d₁₂ a) (d₂₁ a),
    ereal_ofENNReal_add]
  exact EReal.le_refl _

/-- First-order λCh `Code.bind` cancellation for `KL`: given `Code.bind p k`
and `Code.bind q k` sharing the exact `Prob` continuation `k`, any upper bound
on `KL(p ‖ q)` is directly an upper bound on `KL(p >>= k ‖ q >>= k)` with the
EXACT same exhibit (never executing `k`). -/
@[trust_claim] theorem code_kl_bind_same_right_upperBound
    {context : Ctx} {midTy outTy : Ty}
    {environment : FirstOrderContext context}
    {midFo : FirstOrder midTy} {outFo : FirstOrder outTy}
    {p q : context ⊢ Prob midTy} {k : (context, midTy) ⊢ Prob outTy}
    (pMeaning : FirstOrderInterpretation environment midFo p)
    (qMeaning : FirstOrderInterpretation environment midFo q)
    (kMeaning : FirstOrderInterpretation (FirstOrderContext.cons midFo environment) outFo k)
    {est : RealBoundEstimator environment.space tables}
    (bound : upperBoundEReal (fun env => klEReal (pMeaning.kernel env) (qMeaning.kernel env)) est) :
    upperBoundEReal
      (fun env => klEReal
        ((pMeaning.bind kMeaning).kernel env)
        ((qMeaning.bind kMeaning).kernel env)) est := by
  refine upperBoundEReal_mono (fun env => ?_)
    (kl_bind_same_right_upperBound
      (P := pMeaning.kernel) (Q := qMeaning.kernel)
      (fun env => pMeaning.kernel_isProbability env)
      (fun env => qMeaning.kernel_isProbability env)
      (K := fun env => kMeaning.kernel.precomp (fun x => (x, env))
        (Space.pair_measurable (MeasurableMap.identity midFo.space)
          (MeasurableMap.constant midFo.space environment.space env)))
      (fun env x => kMeaning.kernel_isProbability (x, env))
      bound)
  rw [FirstOrderInterpretation.kernel_bind pMeaning kMeaning env,
    FirstOrderInterpretation.kernel_bind qMeaning kMeaning env]
  exact EReal.le_refl _

/-- First-order λCh `Code.bind` cancellation for Jeffreys divergence: drops the
shared exact `Prob` continuation `k` at compile time without changing the
delivered estimator exhibit. -/
@[trust_claim] theorem code_jeffreys_bind_same_right_upperBound
    {context : Ctx} {midTy outTy : Ty}
    {environment : FirstOrderContext context}
    {midFo : FirstOrder midTy} {outFo : FirstOrder outTy}
    {p q : context ⊢ Prob midTy} {k : (context, midTy) ⊢ Prob outTy}
    (pMeaning : FirstOrderInterpretation environment midFo p)
    (qMeaning : FirstOrderInterpretation environment midFo q)
    (kMeaning : FirstOrderInterpretation (FirstOrderContext.cons midFo environment) outFo k)
    {est : RealBoundEstimator environment.space tables}
    (bound : upperBoundEReal
      (fun env => jeffreysEReal (pMeaning.kernel env) (qMeaning.kernel env)) est) :
    upperBoundEReal
      (fun env => jeffreysEReal
        ((pMeaning.bind kMeaning).kernel env)
        ((qMeaning.bind kMeaning).kernel env)) est := by
  refine upperBoundEReal_mono (fun env => ?_)
    (jeffreys_bind_same_right_upperBound
      (P := pMeaning.kernel) (Q := qMeaning.kernel)
      (fun env => pMeaning.kernel_isProbability env)
      (fun env => qMeaning.kernel_isProbability env)
      (K := fun env => kMeaning.kernel.precomp (fun x => (x, env))
        (Space.pair_measurable (MeasurableMap.identity midFo.space)
          (MeasurableMap.constant midFo.space environment.space env)))
      (fun env x => kMeaning.kernel_isProbability (x, env))
      bound)
  rw [FirstOrderInterpretation.kernel_bind pMeaning kMeaning env,
    FirstOrderInterpretation.kernel_bind qMeaning kMeaning env]
  exact EReal.le_refl _

end BindCancellationAndChainRule

request_reading {
  key := ``logMassRequest
  answer := ``logMassRequest
  constant := ``logMassRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.lowerBoundEReal
  programs := #[]
  explanation := "Certified stochastic lower bound (such as ELBO or IWELBO) on the log marginal likelihood `log Z`."
  reading := {
    noun := "a log-evidence lower bound (ELBO)"
    run := "each run returns a stochastic lower bound on `log Z`"
    returns := "a real-valued log-evidence lower bound estimate"
    gloss := "The expected value of `{answer}` is guaranteed to lie at or below the exact log \
      marginal likelihood `log Z` of the target model at every parameter. Maximizing `{answer}` \
      tightens the variational approximation toward the true posterior." } }

request_reading {
  key := ``logMassRequest
  answer := ``logMassRequest
  constant := ``logMassRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.lowerBoundExt
  programs := #[]
  explanation := "Certified extended stochastic lower bound (allowing `-∞`) on the log marginal likelihood `log Z`."
  reading := {
    noun := "an extended log-evidence lower bound (ELBO)"
    run := "each run returns a finite log-evidence lower bound or `-∞`"
    returns := "an extended real lower bound `Unit ⊕ ℝ`"
    gloss := "The extended expectation of `{answer}` is guaranteed to lie at or below the exact \
      log marginal likelihood `log Z` of the target model at every parameter, handling zero-weight \
      draws cleanly as `-∞`." } }

request_reading {
  key := ``logMassRequest
  answer := ``logMassRequest
  constant := ``logMassRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.upperBoundEReal
  programs := #[]
  explanation := "Certified stochastic upper bound (such as EUBO) on the log marginal likelihood `log Z`."
  reading := {
    noun := "a log-evidence upper bound (EUBO)"
    run := "each run returns a stochastic upper bound on `log Z`"
    returns := "a real-valued log-evidence upper bound estimate"
    gloss := "The expected value of `{answer}` is guaranteed to lie at or above the exact log \
      marginal likelihood `log Z` of the target model at every parameter. Paired with a lower \
      bound, it brackets the true evidence from both sides." } }

request_reading {
  key := ``logMassRequest
  answer := ``logMassRequest
  constant := ``logMassRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.upperBoundExt
  programs := #[]
  explanation := "Certified extended stochastic upper bound (allowing `+∞`) on the log marginal likelihood `log Z`."
  reading := {
    noun := "an extended log-evidence upper bound (EUBO)"
    run := "each run returns a finite log-evidence upper bound or `+∞`"
    returns := "an extended real upper bound `Unit ⊕ ℝ`"
    gloss := "The extended expectation of `{answer}` is guaranteed to lie at or above the exact \
      log marginal likelihood `log Z` of the target model at every parameter." } }

request_reading {
  key := ``logMassRequest
  answer := ``logMassRequest
  constant := ``logMassRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.sandwichEReal
  programs := #[]
  explanation := "Certified two-sided sandwich bounding the exact log marginal likelihood `log Z` from both below and above."
  reading := {
    noun := "a two-sided log-evidence sandwich"
    run := "each run returns a paired lower bound and upper bound on `log Z`"
    returns := "a pair of lower and upper log-evidence bound estimates"
    gloss := "The expected lower component of `{answer}` lies at or below `log Z`, and the \
      expected upper component lies at or above `log Z`. The gap between the two bounds \
      directly upper-bounds approximation error." } }

request_reading {
  key := ``logMassRequest
  answer := ``logMassRequest
  constant := ``logMassRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.sandwichExt
  programs := #[]
  explanation := "Certified extended two-sided sandwich bounding the exact log marginal likelihood `log Z` from both below and above."
  reading := {
    noun := "an extended two-sided log-evidence sandwich"
    run := "each run returns paired extended lower and upper bounds on `log Z`"
    returns := "paired extended lower and upper log-evidence estimates"
    gloss := "The extended lower expectation of `{answer}` lies at or below `log Z`, and the \
      extended upper expectation lies at or above `log Z`, certifying a rigorous bracket on \
      model evidence." } }

request_reading {
  key := ``klRequest
  answer := ``klRequest
  constant := ``klRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.upperBoundEReal
  programs := #[]
  explanation := "Certified stochastic upper bound on the forward Kullback-Leibler divergence `KL(target ‖ reference)`."
  reading := {
    noun := "an upper bound on forward KL divergence"
    run := "each run returns a stochastic upper bound on `KL(target ‖ reference)`"
    returns := "a real-valued KL upper bound estimate"
    gloss := "The expected value of `{answer}` is guaranteed to be at least `KL(target ‖ reference)` \
      at every parameter, certifying a conservative upper bound on posterior discrepancy." } }

request_reading {
  key := ``reverseKLRequest
  answer := ``reverseKLRequest
  constant := ``reverseKLRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.upperBoundEReal
  programs := #[]
  explanation := "Certified stochastic upper bound on the reverse Kullback-Leibler divergence `KL(reference ‖ target)`."
  reading := {
    noun := "an upper bound on reverse KL divergence"
    run := "each run returns a stochastic upper bound on `KL(reference ‖ target)`"
    returns := "a real-valued reverse KL upper bound estimate"
    gloss := "The expected value of `{answer}` is guaranteed to be at least `KL(reference ‖ target)` \
      at every parameter, bounding variational divergence against the target." } }

request_reading {
  key := ``jeffreysRequest
  answer := ``jeffreysRequest
  constant := ``jeffreysRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.upperBoundEReal
  programs := #[]
  explanation := "Certified stochastic upper bound on the symmetric Jeffreys divergence `J(target, reference)`."
  reading := {
    noun := "an upper bound on Jeffreys divergence"
    run := "each run returns a stochastic upper bound on `KL(p ‖ q) + KL(q ‖ p)`"
    returns := "a real-valued Jeffreys divergence upper bound estimate"
    gloss := "The expected value of `{answer}` is guaranteed to be at least the symmetric \
      Jeffreys divergence `KL(p ‖ q) + KL(q ‖ p)`, which simultaneously bounds both forward \
      and reverse KL." } }

request_reading {
  key := ``expectedJeffreysRequest
  answer := ``expectedJeffreysRequest
  constant := ``expectedJeffreysRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.upperBoundExt
  programs := #[]
  explanation := "Certified stochastic upper bound on prior-predictive expected Jeffreys divergence (SDOS) of a conditional proposal against a joint model."
  reading := {
    noun := "an expected Jeffreys divergence (SDOS) bound"
    run := "each run simulates from the joint model and scores bidirectional proposal ratios to bound expected Jeffreys divergence"
    returns := "an extended real upper bound `Unit ⊕ ℝ` on expected Jeffreys divergence"
    gloss := "The extended expectation of `{answer}` is guaranteed to be at least the \
      prior-predictive expected Jeffreys divergence between the exact posterior and the \
      candidate conditional proposal, vanishing when the proposal matches the exact posterior." } }

request_reading {
  key := ``chiSquareRequest
  answer := ``chiSquareRequest
  constant := ``chiSquareRequest
  guarantee? := some ``RePPL.Inference.Core.Bounds.upperBoundEReal
  programs := #[]
  explanation := "Certified stochastic upper bound on Pearson chi-square divergence `χ²(target ‖ reference)`."
  reading := {
    noun := "an upper bound on chi-square divergence"
    run := "each run returns a stochastic upper bound on `χ²(target ‖ reference)`"
    returns := "a real-valued chi-square divergence upper bound estimate"
    gloss := "The expected value of `{answer}` is guaranteed to be at least `χ²(target ‖ reference)`, \
      controlling importance-weight variance and effective sample size." } }

request_reading {
  key := ``renyi2Request
  answer := ``renyi2Request
  constant := ``renyi2Request
  guarantee? := some ``RePPL.Inference.Core.Bounds.upperBoundEReal
  programs := #[]
  explanation := "Certified stochastic upper bound on order-2 Rényi divergence `log(1 + χ²(target ‖ reference))`."
  reading := {
    noun := "an upper bound on order-2 Rényi divergence"
    run := "each run returns a stochastic upper bound on `D₂(target ‖ reference)`"
    returns := "a real-valued Rényi-2 divergence upper bound estimate"
    gloss := "The expected value of `{answer}` is guaranteed to be at least the order-2 Rényi \
      divergence `log(1 + χ²(target ‖ reference))` at every parameter." } }

end RePPL.Inference.Exact.Forms.Bounds

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
