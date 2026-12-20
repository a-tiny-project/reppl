module

import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.Weighted.Fix.Weighted
public import RePPL.Inference.Weighted.Fix.Marginal.Answers
public import RePPL.Inference.Weighted.Cells.Fold
public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Inference.Exact.Encoded
public import RePPL.Ch.Meaning.Fix.Law
public import Probability.Measure.Kernel.Density.Rules
meta import Trust.Claim

@[expose] public section

/-! # Fix decomposition cell (`Fix-W`) and certificate helpers (`Fix-Int`, `Fix-D`)

- `fixWeighted` (`Fix-W`): registered decomposition rule at `Phrase.fix init body`
  asking the body for a weighted sampler under the assumed answers of its calls,
  and the sampler's termination `T`.
- `fixMass`, `fixIntegral`, and `fixDensity`: leaf certificate helpers taking
  caller-supplied termination, unrolling-supremum, or increment-series exhibits
  and proofs (not registered in `@[decompose]`). -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.Fix

open Probability Probability.Measure Probability.Real Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Law.Continuous.Law

/-- Fix-Int (mass-one termination): a `fix` whose least law terminates with
mass `1` everywhere has exact total mass `1`. -/
@[macro_inline, trust_claim] def fixMass {context : Ctx} {state result : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (Space.Types.environment context)}
    {init : Val context state}
    {body : Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result}
    (safe : Safe (.fix init body) Measure.Set.univ)
    (terminates : ∀ x,
      (Safe.Meaning.meaning (.fix init body) safe (encode x)).val Measure.Set.univ = ENNReal.one) :
    IntegralAnswer encode (.fix init body) (fun _ => ENNReal.one) where
  exhibit := Fold.scalarOne
  holds := by
    refine ⟨_, fun _ => ENNReal.one, Core.Law.lawDenotation _ safe, fun x => ?_, fun x => ?_⟩
    · change Measure.lintegral (Safe.Meaning.meaning (.fix init body) safe (encode x)).val
        (fun _ => ENNReal.one) = ENNReal.one
      rw [Measure.lintegral_const, ENNReal.one_mul]
      exact terminates x
    · change ENNReal.finite ((Fold.scalarOne (context := context)).eval (encode x)) = ENNReal.one
      have h : (Fold.scalarOne (context := context)).eval (encode x) = NNReal.one :=
        (Safe.Rules.literal_apply (.real .nonneg) ⟨1, by decide⟩ _ (encode x)).trans NNReal.ofRat_one
      rw [h]
      rfl

/-- Fix-Int (unrolling supremum): any pure scalar realizing the supremum of the
zero-based unrolling integrals (`Ch.Meaning.Fix.Law.fix_lintegral`) answers
`IntegralAnswer` for `Phrase.fix init body`. -/
@[macro_inline, trust_claim] def fixIntegral {context : Ctx} {state result : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (Space.Types.environment context)}
    {init : Val context state}
    {body : Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result}
    {f : (Space.Types.space result).Carrier → ENNReal}
    (invariant : Safe.Invariant state context)
    (initSafe : Safe init Measure.Set.univ)
    (root : ∀ point : (Safe.Region.space (Measure.Set.univ : Safe.Region context)).Carrier,
      invariant ((Safe.denoteOn init Measure.Set.univ).get initSafe point, point.val))
    (reads : Ch.Meaning.Fix.Law.FixReads body invariant)
    (safe : Safe (.fix init body) Measure.Set.univ)
    (exhibit : Scalar context)
    (realizes : ∀ x,
      ENNReal.iSup (fun count =>
        Measure.lintegral
          (SFinite.unroll (Ch.Meaning.Fix.Law.fixOperator body invariant reads) count
            (Ch.Meaning.Fix.Law.fixStart initSafe root ⟨encode x, trivial⟩)).val f) =
      ENNReal.finite (exhibit.eval (encode x))) :
    IntegralAnswer encode (.fix init body) f where
  exhibit := exhibit
  holds := by
    refine ⟨_, fun x => ENNReal.finite (exhibit.eval (encode x)),
      Core.Law.lawDenotation _ safe, fun x => ?_, fun _ => rfl⟩
    change Measure.lintegral (Safe.Meaning.meaning (.fix init body) safe (encode x)).val f = _
    have hMeaning : Safe.Meaning.meaning (.fix init body) safe (encode x) =
        Safe.meaningOn (.fix init body) Measure.Set.univ safe ⟨encode x, trivial⟩ :=
      (Safe.Meaning.meaningOn_eq_meaning (.fix init body) safe safe ⟨encode x, trivial⟩).symm
    rw [hMeaning, Ch.Meaning.Fix.Law.fix_lintegral safe invariant initSafe root reads
      ⟨encode x, trivial⟩ f]
    exact realizes x

/-- Fix-D: a density code realizing the countable sum of increment densities
for `Phrase.fix init body` against `reference` (`density_recur_of_increments`)
answers `ChurchDensityCodeAnswer`. -/
@[macro_inline, trust_claim] def fixDensity {α : Type} {source : Measure.Space α}
    {context : Ctx} {state result : Ty}
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    {encoding : Exact.Encoded.Encoding source environment}
    {init : Val context state}
    {body : Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result}
    {reference : Kernel source resultType.space}
    (fixMeaning : FirstOrderInterpretation environment resultType (.fix init body))
    (increment : α → Nat → Measure resultType.space)
    (incrementDensity : α → Nat → result.denote base → ENNReal)
    (sumEq : ∀ parameter, fixMeaning.kernel (encoding.encode parameter) =
      Measure.sum (increment parameter))
    (incMeas : ∀ n, ENNRealMeasurable (Measure.Space.product source resultType.space)
      (fun pair => incrementDensity pair.1 n pair.2))
    (incReconstruct : ∀ parameter n,
      Measure.IsDensity (increment parameter n) (reference parameter)
        (incrementDensity parameter n))
    (exhibit : Code (result :: context) .prob (.real .nonneg))
    (realized : Core.Request.Realizes
      (Exact.Deterministic.churchDensityCode environment resultType encoding.encode)
      exhibit (fun parameter y => ENNReal.tsum (fun n => incrementDensity parameter n y))) :
    Exact.Encoded.ChurchDensityCodeAnswer source environment resultType .sfin
      (.fix init body) reference encoding where
  exhibit := exhibit
  holds := by
    apply Exact.Plan.law_view_of fixMeaning
    refine ⟨fun parameter y => ENNReal.tsum (fun n => incrementDensity parameter n y),
      ⟨ENNRealMeasurable.tsum incMeas, fun parameter => ?_⟩, realized⟩
    rw [Kernel.precomp_apply]
    exact Kernel.density_recur_of_increments
      (fixMeaning.kernel (encoding.encode parameter))
      (reference parameter)
      (increment parameter)
      (incrementDensity parameter)
      (sumEq parameter)
      (fun n => Kernel.jointly_measurable_slice
        (density := fun p y => incrementDensity p n y) (incMeas n) parameter)
      (incReconstruct parameter)

attribute [decompose fix weighted] RePPL.Inference.Weighted.Fix.Weighted.fixWeighted

end RePPL.Inference.Weighted.Cells.Fix
