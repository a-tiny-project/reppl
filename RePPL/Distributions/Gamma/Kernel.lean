module
import RePPL.Ch.Syntax.Type.WalkSimp
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Gamma.Cheng
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Safe.Build
public import RePPL.Ch.Meaning.Retry.Law
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Gamma.Kernel

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning
open Probability Probability.Measure Probability.Measure.Real Probability.Real

@[trust_claim] theorem attemptValue_pure : Pure Code.attemptValue := rfl

@[trust_claim] theorem attemptValue_safe
    (scope : Safe.Region [.real .unitInterval, .real .unitInterval, .real .positive]) :
    Safe Code.attemptValue scope :=
  Safe.of_pure attemptValue_pure scope

@[trust_claim] theorem attemptSecond_safe : Safe Code.attemptSecond Set.univ :=
  Safe.build Code.attemptSecond (.sum .unit (.real .positive))

@[trust_claim] theorem attempt_safe : Safe Code.attempt Set.univ :=
  Safe.build Code.attempt (.sum .unit (.real .positive))

/-- The certified source's result at a pair of draws, including endpoint
rejections. The mathematical endpoint extension is related separately. -/
noncomputable def sourceOutcome (shape : base.Refined .positive)
    (first second : base.Refined .unitInterval) : Unit ⊕ base.Refined .positive :=
  Code.attemptValue.eval base attemptValue_pure (second, (first, (shape, ())))

open Probability.Real.Construction.Dedekind in
/-- Away from the three Uniform-null endpoints, all classified operands are
positive and the certified source computes Cheng's mathematical decision. -/
@[trust_claim] theorem sourceOutcome_eq (shape : base.Refined .positive)
    (first second : base.Refined .unitInterval) (positive : lt zero first.val)
    (firstBelow : lt first.val one) (secondBelow : lt second.val one) :
    sourceOutcome shape first second = Cheng.outcome shape first second := by
  have firstTail : lt zero (sub one first.val) := sub_positive_iff.mpr firstBelow
  have secondTail : lt zero (sub one second.val) := sub_positive_iff.mpr secondBelow
  have gate : base.lt (selection.ofRat 0) first.val = true := by
    exact Cheng.realLt_true.mpr (by simpa only [ofRat_zero] using positive)
  simp only [sourceOutcome, Code.attemptValue, Code.chengTest, ↓Val.eval_ite, phrase_eval,
    Phrase.call, Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    phrase_walk, Substitution.lift_head,
    Substitution.lift_tail, Phrase.weaken,
    Renaming.weaken, Var.get, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote, ofRat_one,
    show base.sub = sub from rfl, show base.rat = selection.ofRat from rfl,
    Carrier.Uniform.toPositive_of_positive positive,
    Carrier.Uniform.toPositive_of_positive firstTail,
    Carrier.Uniform.toPositive_of_positive secondTail, Cheng.outcome, gate, Cheng.decision]
  rfl

/-- One attempt integrates its actual classified value over two independent
uniform draws. -/
@[trust_claim] theorem attempt_kernel
    (reading : Safe.FirstOrder.FirstOrderInterpretation Cheng.shapeEnvironment
      (.sum .unit (.real .positive)) Code.attempt)
    (shape : base.Refined .positive) {region : Set (Unit ⊕ base.Refined .positive)}
    (measurable : (FirstOrder.sum .unit (.real .positive)).space.Measurable region) :
    reading.kernel (shape, ()) region =
      lintegral uniform01 (fun first =>
        lintegral uniform01 (fun second =>
          Measure.dirac (FirstOrder.sum .unit (.real .positive)).space
            (sourceOutcome shape first second) region)) := by
  let second : Safe.FirstOrder.FirstOrderInterpretation Cheng.drawEnvironment
      (.sum .unit (.real .positive)) Code.attemptSecond := ⟨attemptSecond_safe⟩
  let returned : Safe.FirstOrder.FirstOrderInterpretation Cheng.pairEnvironment
      (.sum .unit (.real .positive)) (.ret Code.attemptValue) :=
    ⟨Safe.ret (attemptValue_safe Set.univ)⟩
  refine (congrArg (fun law : Measure _ => law region)
      (Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (.real .unitInterval) reading
        second (shape, ()))).trans
    ?_
  erw [Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply,
    Measure.bind_apply _ _ measurable]
  apply congrArg (lintegral uniform01)
  funext first
  rw [Measure.Kernel.precomp_apply]
  refine (congrArg (fun law : Measure _ => law region)
      (Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (.real .unitInterval) second
        returned (first, (shape, ())))).trans
    ?_
  erw [Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply,
    Measure.bind_apply _ _ measurable]
  apply congrArg (lintegral uniform01)
  funext next
  rw [Measure.Kernel.precomp_apply,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval attemptValue_pure]
  rfl

/-- A Uniform draw misses every single endpoint. -/
theorem uniform_ne (point : base.Refined .unitInterval) : uniform01.AE fun draw => draw ≠ point :=
  (show uniform01.NullSet (Set.singleton point) from uniform01_singleton point).mono
    fun {_} member => Classical.byContradiction member

open Probability.Real.Construction.Dedekind in
/-- Endpoint rejection changes no accepted mass: both Uniform integrations
agree almost everywhere with Cheng's mathematical endpoint extension. -/
@[trust_claim] theorem attempt_accepted
    (reading : Safe.FirstOrder.FirstOrderInterpretation Cheng.shapeEnvironment
      (.sum .unit (.real .positive)) Code.attempt)
    (shape : base.Refined .positive) {region : Set (base.Refined .positive)}
    (measurable : (FirstOrder.real .positive).space.Measurable region) :
    Kernel.accepted reading.kernel (shape, ()) region =
      lintegral restrictedUnit
        (Analysis.Gamma.Cheng.accepted shape.val (Cheng.index shape)
          (Set.image Subtype.val region)) := by
  have sumMeasurable : (FirstOrder.sum .unit (.real .positive)).space.Measurable
      (Set.image Sum.inr region) :=
    (MeasurableEmbedding.inr (Space.discrete Unit)
        (FirstOrder.real .positive).space).image_measurable
      region measurable
  unfold Kernel.accepted
  rw [Kernel.comap_apply, Measure.comap_apply _ _ measurable]
  change reading.kernel (shape, ()) (Set.image Sum.inr region) = _
  rw [attempt_kernel reading shape sumMeasurable]
  refine Eq.trans ?_ (Cheng.outcome_integral_accepted shape measurable)
  refine lintegral_congr_ae
    (((uniform_ne unitZero).and (uniform_ne unitOne)).mono fun first away => ?_)
  refine lintegral_congr_ae ((uniform_ne unitOne).mono fun second secondAway => ?_)
  have positive : Construction.Dedekind.lt Construction.Dedekind.zero first.val :=
    Classical.byContradiction fun notPositive =>
      away.1 (Subtype.ext (le_antisymm (not_lt_iff_le.mp notPositive) first.property.1))
  have firstBelow : Construction.Dedekind.lt first.val Construction.Dedekind.one :=
    Classical.byContradiction fun above =>
      away.2 (Subtype.ext (le_antisymm first.property.2 (not_lt_iff_le.mp above)))
  have secondBelow : Construction.Dedekind.lt second.val Construction.Dedekind.one :=
    Classical.byContradiction fun above =>
      secondAway (Subtype.ext (le_antisymm second.property.2 (not_lt_iff_le.mp above)))
  dsimp only
  rw [sourceOutcome_eq shape first second positive firstBelow secondBelow]

/-- Every safe reading of the certified attempt accepts at every positive
shape. The endpoint refusals are Uniform-null. -/
@[trust_claim] theorem attempt_lawAccepts
    (reading : Safe.FirstOrder.FirstOrderInterpretation Cheng.shapeEnvironment
      (.sum .unit (.real .positive)) Code.attempt) :
    Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts (o := .real .positive) reading := by
  intro input
  obtain ⟨shape, ⟨⟩⟩ := input
  rw [attempt_accepted reading shape (FirstOrder.real .positive).space.univ,
    Cheng.accepted_positive_image]
  exact Analysis.Gamma.Cheng.acceptance_positive _ _

/-- The canonical Cheng retry promotes at every typed positive shape. -/
@[trust_claim] theorem standard_safe : Safe Code.standard Set.univ :=
  (Safe.FirstOrder.FirstOrderInterpretation.promote_retry (o := .real .positive) ⟨attempt_safe⟩
    (attempt_lawAccepts _)).safe

open Probability.Real.Construction.Dedekind in
/-- At every shape at least one, the canonical promoted retry draws the
normalized Cheng accepted law, which is Gamma at rate one. -/
@[trust_claim] theorem standard_kernel
    (reading : Safe.FirstOrder.FirstOrderInterpretation Cheng.shapeEnvironment (.real .positive)
      Code.standard)
    (shape : base.Refined .positive) (one_le : le one shape.val) :
    reading.kernel (shape, ()) = Cheng.standardLaw shape := by
  let attemptReading : Safe.FirstOrder.FirstOrderInterpretation Cheng.shapeEnvironment
      (.sum .unit (.real .positive)) Code.attempt := ⟨attempt_safe⟩
  refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_normalize reading
      attemptReading (shape, ()) (attempt_lawAccepts attemptReading (shape, ()))).trans
    ?_
  apply Measure.normalize_eq_of_smul_eq
  apply Measure.ext
  intro region measurable
  rw [Measure.smul_apply_measurable _ _ measurable, Cheng.standardLaw,
    Measure.comap_apply _ _ measurable,
    attempt_accepted attemptReading shape (FirstOrder.real .positive).space.univ,
    attempt_accepted attemptReading shape measurable]
  show ENNReal.mul _ (Analysis.Gamma.law shape.val one (Set.image Subtype.val region)) = _
  have lineMeasurable : borel.Measurable (Set.image Subtype.val region) :=
    Code.inclusion.image_measurable region measurable
  have univMeasurable : borel.Measurable
      (Set.image Subtype.val (Set.univ : Set (base.Refined .positive))) :=
    Code.inclusion.image_measurable _ (FirstOrder.real .positive).space.univ
  rw [Analysis.Gamma.Cheng.accepted_integral (Cheng.index_square shape) (Cheng.one_le_index one_le)
      lineMeasurable,
    Analysis.Gamma.Cheng.accepted_integral (Cheng.index_square shape) (Cheng.one_le_index one_le)
      univMeasurable,
    Cheng.positive_image_univ, Analysis.Gamma.law_positive shape.property one_positive,
    ENNReal.mul_one]

end RePPL.Distributions.Gamma.Kernel
