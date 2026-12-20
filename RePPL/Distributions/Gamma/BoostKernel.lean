module
public import RePPL.Ch.Surface.Derived.RetryWithin
public import RePPL.Ch.Surface.Derived.Fold
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Safe.Equations
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind

public import RePPL.Distributions.Gamma.Boost
public import Probability.Analysis.Gamma.Boost
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Gamma.BoostKernel

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.FirstOrder.MemoCache RePPL.Ch.Meaning.FirstOrder.MemoProduct RePPL.Ch.Meaning.FirstOrder.ProductRead RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning.Fix.StateLoop RePPL.Ch.Meaning.Retry.Kernel RePPL.Ch.Meaning.Retry.Rule RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Cast RePPL.Ch.Meaning.Safe.Compare RePPL.Ch.Meaning.Safe.Equations RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Safe.List RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Promote RePPL.Ch.Meaning.Safe.Region RePPL.Ch.Meaning.Safe.Relation RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Safe.Tactic RePPL.Ch.Meaning.Safe.TacticAttr RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Space.Atoms RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Space.Laws RePPL.Ch.Meaning.Space.Memo RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space.Relation RePPL.Ch.Meaning.Space.Renaming RePPL.Ch.Meaning.Space.Support RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space.Traversal RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Values RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Surface.Derived.Retry RePPL.Ch.Surface.Derived.RetryWithin RePPL.Ch.Meaning.Space.Comparison
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- The chance that boosting a Gamma draw `point` and dividing by the rate
lands in the region. -/
noncomputable def boostSection (shape rate : base.Refined .positive) (region : Set Carrier)
    (point : Carrier) : ENNReal :=
  restrictedUnit (Set.preimage
    (fun second =>
      Construction.Dedekind.div (Analysis.Gamma.Boost.boost shape.val point second) rate.val)
    region)

theorem boostTailEnvironment :
    FirstOrderContext [.real .positive, .unit, .real .positive, .real .positive] :=
  FirstOrderContext.cons (.real .positive) Cheng.branchEnvironment

theorem boostDrawEnvironment :
    FirstOrderContext
      [.real .unitInterval, .real .positive, .unit, .real .positive, .real .positive] :=
  FirstOrderContext.cons (.real .unitInterval) boostTailEnvironment

/-- Off the endpoint, every reading of the boost finish is its positive point mass. -/
@[trust_claim] theorem boostDraw_kernel
    (reading : FirstOrderInterpretation boostDrawEnvironment (.real .positive) Code.boostDraw)
    (rate shape point : base.Refined .positive) (draw : UnitInterval) (away : draw ≠ unitOne) :
    reading.kernel (draw, (point, ((), (rate, (shape, ()))))) =
      Measure.dirac (FirstOrder.real .positive).space (Boost.boostPoint shape rate point draw) := by
  rw [FirstOrderInterpretation.kernel_apply, lawMeasure_eq, Boost.boostDraw_apply _ away]
  show (QuasiBorel.SFinite.pure _ _).val.map _ _ = _
  rw [QuasiBorel.SFinite.pure_val, Measure.map_dirac]
  rfl

/-- At every measurable set on the line, the promoted tail integrates the
mathematical boost over Uniform. Its refused endpoint is a null set. -/
@[trust_claim] theorem boostTail_section
    (reading : FirstOrderInterpretation boostTailEnvironment (.real .positive) Code.boostTail)
    (rate shape point : base.Refined .positive) {region : Set Carrier}
    (measurable : borel.Measurable region) :
    reading.kernel (point, ((), (rate, (shape, ()))))
        (Set.preimage Code.inclusion.function region) =
      boostSection shape rate region point.val := by
  let raw : FirstOrderInterpretation boostTailEnvironment (.real .positive)
      (.bind Uniform Code.boostDraw) := ⟨bind_safe _ _ (prim _ argsNil) Boost.boostDraw_safe⟩
  let finish : FirstOrderInterpretation boostDrawEnvironment (.real .positive) Code.boostDraw :=
    ⟨Boost.boostDraw_safe⟩
  refine (congrArg
      (fun measure : Measure (FirstOrder.real .positive).space =>
        measure (Set.preimage Code.inclusion.function region))
      (FirstOrderInterpretation.kernel_promote_apply reading raw
        (point, ((), (rate, (shape, ())))))).trans
    ?_
  refine (congrArg
      (fun measure : Measure (FirstOrder.real .positive).space =>
        measure (Set.preimage Code.inclusion.function region))
      (FirstOrderInterpretation.kernel_bind_apply (.real .unitInterval) raw finish
        (point, ((), (rate, (shape, ())))))).trans
    ?_
  erw [FirstOrderInterpretation.kernel_uniform_apply,
    Measure.bind_apply _ _ (Code.inclusion.measurable measurable)]
  let accepting : Set Carrier := Set.preimage
    (fun second => div (Analysis.Gamma.Boost.boost shape.val point.val second) rate.val) region
  have acceptingMeasurable : borel.Measurable accepting :=
    (MeasurableMap.comp
        (measurable_div (Analysis.Gamma.Boost.boost_measurable shape.val)
          (MeasurableMap.constant _ borel rate.val))
        (Space.pair_measurable (MeasurableMap.constant borel borel point.val)
          (MeasurableMap.identity borel)))
      measurable
  refine Eq.trans ?_
    (show lintegral uniform01
        (ennrealIndicator (Set.preimage unitInclusion accepting) (fun _ => ENNReal.one)) =
      boostSection shape rate region point.val
      from ?_)
  · refine Measure.lintegral_congr_ae ((Kernel.uniform_ne unitOne).mono fun draw away => ?_)
    dsimp only
    erw [Kernel.precomp_apply, boostDraw_kernel finish rate shape point draw away,
      Measure.dirac_apply _ _ (Code.inclusion.measurable measurable)]
    by_cases member : Set.preimage unitInclusion accepting draw
    · rw [ennrealIndicator_of_mem member]
      apply ite_eq_left
      exact member
    · rw [ennrealIndicator_of_not_mem member]
      apply ite_eq_right
      exact member
  · rw [lintegral_indicator _ _ (unitInclusion_measurable acceptingMeasurable), lintegral_const,
      ENNReal.one_mul, Measure.restrict_apply_univ,
      ← Measure.map_apply _ _ unitInclusion_measurable acceptingMeasurable,
      uniform01_map_unitInclusion]
    rfl

/-- The boosted branch draws Gamma at every positive shape and rate. -/
@[trust_claim] theorem boost_kernel
    (reading : FirstOrderInterpretation Cheng.branchEnvironment (.real .positive) Code.boost)
    (rate shape : base.Refined .positive) :
    (reading.kernel ((), (rate, (shape, ())))).map Code.inclusion.function
        Code.inclusion.measurable = Analysis.Gamma.law shape.val rate.val := by
  let tail : FirstOrderInterpretation boostTailEnvironment (.real .positive) Code.boostTail :=
    ⟨Boost.boostTail_safe⟩
  have bound := FirstOrderInterpretation.kernel_bind_apply (.real .positive) reading tail
    ((), (rate, (shape, ())))
  rw [Direct.boostCall_kernel _ rate shape] at bound
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ measurable]
  refine (congrArg
      (fun measure : Measure (FirstOrder.real .positive).space =>
        measure (Set.preimage Code.inclusion.function region))
      bound).trans
    ?_
  rw [Measure.bind_apply _ _ (Code.inclusion.measurable measurable)]
  refine (congrArg (lintegral _)
      (funext fun point => (?_ : _ = boostSection shape rate region point.val))).trans
    ?_
  · rw [Kernel.precomp_apply]
    exact boostTail_section tail rate shape point measurable
  have sectionMeasurable :=
    Analysis.Gamma.Boost.boost_section_measurable shape.val rate.val measurable
  refine (lintegral_map _ _ Code.inclusion.measurable sectionMeasurable).symm.trans ?_
  show lintegral
      (((Analysis.Gamma.law (add shape.val (selection.ofRat 1)) one).comap Code.inclusion).map
        Code.inclusion.function Code.inclusion.measurable)
      _ = _
  refine (congrArg (fun measure => lintegral measure _)
      (Analysis.Gamma.law_comap_map
        (by rw [ofRat_one]; have := one_positive; have := shape.property.1; real_grind)
        one_positive)).trans
    ?_
  rw [ofRat_one]
  exact Analysis.Gamma.Boost.boost_rate_law shape.property rate.property measurable

/-- At every positive shape and rate, the canonical source selects the
appropriate checked branch and reads Gamma on the positive carrier. -/
@[trust_claim] theorem gamma_kernel_raw
    (reading : FirstOrderInterpretation Code.gammaEnvironment (.real .positive) Code.gamma)
    (rate shape : base.Refined .positive) :
    reading.kernel (rate, (shape, ())) =
      (Analysis.Gamma.law shape.val rate.val).comap Code.inclusion := by
  let left : FirstOrderInterpretation Cheng.branchEnvironment (.real .positive) Code.direct :=
    ⟨Direct.direct_safe⟩
  let right : FirstOrderInterpretation Cheng.branchEnvironment (.real .positive) Code.boost :=
    ⟨Boost.boost_safe⟩
  have cases := FirstOrderInterpretation.kernel_sumCases_apply .unit .unit
    (scrutinee := Code.boosted) (first := Code.direct) (second := Code.boost) reading left right rfl
    (rate, (shape, ()))
  refine cases.trans ?_
  have back : ∀ measure : Measure (FirstOrder.real .positive).space,
      measure.map Code.inclusion.function Code.inclusion.measurable =
          Analysis.Gamma.law shape.val rate.val →
        measure = (Analysis.Gamma.law shape.val rate.val).comap Code.inclusion := by
    intro measure equal
    rw [← equal, Measure.comap_map]
  apply back
  simp only [Code.boosted, phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval]
  split
  · exact boost_kernel right rate shape
  · rename_i below
    have notBelow : ¬lt shape.val (selection.ofRat 1) := Cheng.realLt_false.mp below
    rw [ofRat_one] at notBelow
    exact Direct.direct_kernel left rate shape (not_lt_iff_le.mp notBelow)

/-- Every safe first-order reading has the canonical parameterized kernel. -/
@[trust_claim] theorem gamma_kernel
    (reading : FirstOrderInterpretation Code.gammaEnvironment (.real .positive) Code.gamma) :
    reading.kernel = Code.kernel := by
  apply Kernel.ext
  intro input
  obtain ⟨rate, shape, ⟨⟩⟩ := input
  exact gamma_kernel_raw reading rate shape

end RePPL.Distributions.Gamma.BoostKernel
