module

public import RePPL.Distributions.Gamma.Code
public import Probability.Analysis.Gamma.Cheng
meta import Trust.Claim

@[expose] public section

/-! Cheng's mathematical decision and accepted measure.

The line-valued decision extends the logarithm at Uniform endpoints. The
certified source rejects those endpoints instead. Relating that source to
this mathematical decision requires almost-everywhere agreement, rather than
using an endpoint extension as a runtime logarithm repair.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Gamma.Cheng

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open Probability Probability.Measure Probability.Measure.Real Probability.Real

theorem shapeEnvironment : FirstOrderContext [.real .positive] := ⟨.real .positive, True.intro⟩

theorem drawEnvironment : FirstOrderContext [.real .unitInterval, .real .positive] :=
  ⟨.real .unitInterval, .real .positive, True.intro⟩

theorem pairEnvironment :
    FirstOrderContext [.real .unitInterval, .real .unitInterval, .real .positive] :=
  ⟨.real .unitInterval, .real .unitInterval, .real .positive, True.intro⟩

open Probability.Real.Construction.Dedekind in
/-- Cheng's decision at a shape and two draws, as the test block computes it. -/
noncomputable def decision (shape : base.Refined .positive)
    (first second : base.Refined .unitInterval) : Unit ⊕ base.Refined .positive :=
  let head := Probability.Analysis.Logarithm.logIntegral first.val
  let tail := Probability.Analysis.Logarithm.logIntegral (sub (selection.ofRat 1) first.val)
  let coin := Probability.Analysis.Logarithm.logIntegral (sub (selection.ofRat 1) second.val)
  let two := Probability.Analysis.Logarithm.logIntegral (selection.ofRat 2)
  let offset := div (sub head tail) (UnaryOp.eval base (.sqrt (d := .positive) rfl) shape).val
  let point := BinaryOp.eval base (.mul (d := .positive) (e := .positive) rfl) shape
    (UnaryOp.eval base .exp ⟨offset, True.intro⟩)
  match base.lt (sub (add (sub shape.val (mul (selection.ofRat 2) two))
      (mul (add shape.val (UnaryOp.eval base (.sqrt (d := .positive) rfl) shape).val) offset)) point.val)
      (add (mul (selection.ofRat 2) head) coin) with
  | true => Sum.inl ()
  | false => Sum.inr point

open Probability.Real.Construction.Dedekind in
/-- One attempt's outcome: the guard, then Cheng's decision. -/
noncomputable def outcome (shape : base.Refined .positive)
    (first second : base.Refined .unitInterval) : Unit ⊕ base.Refined .positive :=
  match base.lt (selection.ofRat 0) first.val with
  | true => decision shape first second
  | false => Sum.inl ()

/-- The proposal's index, `√a`. -/
noncomputable abbrev index (shape : base.Refined .positive) : Carrier :=
  (UnaryOp.eval base (.sqrt (d := .positive) rfl) shape).val

theorem realLt_true {left right : Carrier} :
    base.lt left right = true ↔ Construction.Dedekind.lt left right :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

theorem realLt_false {left right : Carrier} :
    base.lt left right = false ↔ ¬Construction.Dedekind.lt left right :=
  @decide_eq_false_iff_not _ (Classical.propDecidable _)

open Probability.Real.Construction.Dedekind in
/-- The attempt accepts into `region` exactly where Cheng's test passes and
the proposal lies in `region`. -/
theorem outcome_accepts (shape : base.Refined .positive) (first second : base.Refined .unitInterval)
    (region : Set (base.Refined .positive)) :
    Set.image Sum.inr region (outcome shape first second) ↔
      Analysis.Gamma.Cheng.accepts shape.val (index shape) first.val second.val ∧
        Set.image Subtype.val region
          (Analysis.Gamma.Cheng.proposal shape.val (index shape) first.val) := by
  unfold outcome
  cases gateValue : base.lt (selection.ofRat 0) first.val with
  | false =>
      simp only
      have notPositive : ¬lt zero first.val := by rw [← ofRat_zero]; exact realLt_false.mp gateValue
      constructor
      · rintro ⟨_, _, equal⟩; cases equal
      · rintro ⟨⟨positive, _⟩, _⟩; exact absurd positive notPositive
  | true =>
      simp only
      have positive : lt zero first.val := by rw [← ofRat_zero]; exact realLt_true.mp gateValue
      unfold decision
      simp only [ofRat_one]
      cases testValue : base.lt _ _ with
      | true =>
          simp only
          constructor
          · rintro ⟨_, _, equal⟩; cases equal
          · rintro ⟨⟨_, test⟩, _⟩
            exact absurd test (not_le_of_lt (realLt_true.mp testValue))
      | false =>
          simp only
          have test := realLt_false.mp testValue
          constructor
          · rintro ⟨point, member, equal⟩
            exact ⟨⟨positive, not_lt_iff_le.mp test⟩, point, member,
              congrArg Subtype.val (Sum.inr.inj equal)⟩
          · rintro ⟨_, point, member, equal⟩
            refine ⟨point, member, congrArg Sum.inr (Subtype.ext equal)⟩

open Probability.Real.Construction.Dedekind in
theorem proposal_positive (shape : base.Refined .positive) (first : Carrier) :
    lt zero (Analysis.Gamma.Cheng.proposal shape.val (index shape) first) :=
  mul_positive shape.property (Analysis.exp_positive _)

theorem accepted_positive_image (shape : base.Refined .positive) :
    Analysis.Gamma.Cheng.accepted shape.val (index shape)
        (Set.image Subtype.val (Set.univ : Set (base.Refined .positive))) =
      Analysis.Gamma.Cheng.accepted shape.val (index shape) Set.univ := by
  funext first
  unfold Analysis.Gamma.Cheng.accepted
  congr 1
  funext second
  apply propext
  refine ⟨fun member => ⟨member.1, True.intro⟩, fun member => ⟨member.1, ?_⟩⟩
  exact ⟨⟨_, proposal_positive shape first⟩, True.intro, rfl⟩

open Probability.Real.Construction.Dedekind in
theorem index_square (shape : base.Refined .positive) :
    mul (index shape) (index shape) = shape.val := by
  have square := congrArg NNReal.toReal (Analysis.sqrt_square (NNReal.ofReal shape.val))
  rw [NNReal.toReal_mul, NNReal.toReal_ofReal shape.property.1] at square
  exact square

open Probability.Real.Construction.Dedekind in
theorem one_le_index {shape : base.Refined .positive} (one_le : le one shape.val) :
    le one (index shape) := by
  have nonnegative : le zero (index shape) :=
    (UnaryOp.eval base (.sqrt (d := .positive) rfl) shape).property.1
  apply not_lt_iff_le.mp
  intro below
  have product := mul_le_mul_nonnegative_left (le_of_lt below) nonnegative
  rw [mul_one, index_square] at product
  exact not_le_of_lt below (le_trans one_le product)

open Probability.Real.Construction.Dedekind in
theorem positive_image_univ :
    Set.image Subtype.val (Set.univ : Set (base.Refined .positive)) = Ioi zero := by
  funext value
  apply propext
  refine ⟨fun ⟨point, _, equal⟩ => equal ▸ point.property, fun positive => ?_⟩
  exact ⟨⟨value, positive⟩, True.intro, rfl⟩

/-- The Gamma law at a shape and rate one, on the positive reals. -/
noncomputable def standardLaw (shape : base.Refined .positive) :
    Measure (FirstOrder.real .positive).space :=
  (Analysis.Gamma.law shape.val Construction.Dedekind.one).comap Code.inclusion

theorem branchEnvironment : FirstOrderContext [.unit, .real .positive, .real .positive] :=
  ⟨.unit, .real .positive, .real .positive, True.intro⟩

/-- The mathematical endpoint extension integrates to Cheng's accepted mass.
The certified source will use this only after its almost-everywhere agreement
has been proved. -/
@[trust_claim] theorem outcome_integral_accepted (shape : base.Refined .positive)
    {region : Set (base.Refined .positive)}
    (measurable : (FirstOrder.real .positive).space.Measurable region) :
    lintegral uniform01 (fun first =>
        lintegral uniform01 (fun second =>
          Measure.dirac (FirstOrder.sum .unit (.real .positive)).space (outcome shape first second)
            (Set.image Sum.inr region))) =
      lintegral restrictedUnit
        (Analysis.Gamma.Cheng.accepted shape.val (index shape) (Set.image Subtype.val region)) := by
  have lineMeasurable : borel.Measurable (Set.image Subtype.val region) :=
    Code.inclusion.image_measurable region measurable
  have sumMeasurable : (FirstOrder.sum .unit (.real .positive)).space.Measurable
      (Set.image Sum.inr region) :=
    (MeasurableEmbedding.inr (Space.discrete Unit)
        (FirstOrder.real .positive).space).image_measurable
      region measurable
  rw [← uniform01_map_unitInclusion,
    lintegral_map _ _ unitInclusion_measurable
      (Analysis.Gamma.Cheng.accepted_measurable _ _ lineMeasurable)]
  congr 1
  funext first
  let accepting : Set Carrier := fun second =>
    Analysis.Gamma.Cheng.accepts shape.val (index shape) first.val second ∧
      Set.image Subtype.val region (Analysis.Gamma.Cheng.proposal shape.val (index shape) first.val)
  have pointwise : (fun second =>
        Measure.dirac (FirstOrder.sum .unit (.real .positive)).space (outcome shape first second)
          (Set.image Sum.inr region)) =
      ennrealIndicator (Set.preimage unitInclusion accepting) (fun _ => ENNReal.one) := by
    classical
    funext second
    rw [Measure.dirac_apply _ _ sumMeasurable]
    by_cases member : Set.image Sum.inr region (outcome shape first second)
    · rw [ite_eq_left member, ennrealIndicator_of_mem (region := Set.preimage unitInclusion accepting)
        ((outcome_accepts _ _ _ _).mp member)]
    · rw [ite_eq_right member, ennrealIndicator_of_not_mem
        (region := Set.preimage unitInclusion accepting)
        (fun accepted => member ((outcome_accepts _ _ _ _).mpr accepted))]
  have acceptingMeasurable : borel.Measurable accepting := Analysis.Gamma.Cheng.accepts_measurable
    shape.val (index shape) first.val (Set.image Subtype.val region)
  refine (congrArg (lintegral uniform01) pointwise).trans ?_
  rw [lintegral_indicator _ _ (unitInclusion_measurable acceptingMeasurable), lintegral_const,
    ENNReal.one_mul, Measure.restrict_apply_univ,
    ← Measure.map_apply _ _ unitInclusion_measurable acceptingMeasurable,
    uniform01_map_unitInclusion]
  rfl

end RePPL.Distributions.Gamma.Cheng
