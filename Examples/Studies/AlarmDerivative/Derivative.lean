module
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.AlarmDerivative
public import Examples.Studies.AlarmDerivative.Code
import RePPL.Inference.Derive
public import RePPL.Ch.Surface.Notation
public import RePPL.Inference.ADEV.Requests.Exact
public import Probability.Analysis.Real.Calculus
public import Probability.Measure.Uniform.Band
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

open Examples.Studies.AlarmDerivative

namespace Examples.Studies.AlarmDerivative.Derivative

open RePPL

open Ch Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Inference.ADEV.Requests.Exact Inference.Core.Request Inference.Core.Function Probability.Discrete

section RealPrior

open Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind Probability.Analysis.Real
open Inference.ADEV.Requests.Directional (Euclidean)

noncomputable def below (threshold : selection.Carrier) : ENNReal :=
  uniform01 (fun draw => lt draw.val threshold)

noncomputable def above (threshold : selection.Carrier) : ENNReal :=
  uniform01 (Set.complement fun draw => lt draw.val threshold)

def weight (hit falseAlarm : RatIn .nonneg) (outcome : Bool) : NNRat :=
  (if outcome then hit else falseAlarm).toNNRat

noncomputable def share (q : selection.Carrier) (outcome : Bool) : ENNReal :=
  if outcome then below q else above q

attribute [local implicit_reducible] Set.preimage Iio in
@[trust_claim] theorem priorModel_apply (hit falseAlarm : RatIn .nonneg) (q : selection.Carrier)
    (outcome : Bool) :
    ⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) (Set.singleton outcome) =
      ENNReal.mul (weight hit falseAlarm outcome).toENNReal (share q outcome) := by
  unfold priorModel fault
  churchSimp
  rw [Measure.withDensity_apply _ _ (Space.discrete_measurable _),
    ← lintegral_indicator _ _ (Space.discrete_measurable _),
    lintegral_congr _
      (right := ennrealIndicator (Set.singleton outcome)
        (fun _ => (weight hit falseAlarm outcome).toENNReal))
      (fun sampled => by
        cases sampled <;>
          cases outcome <;>
          simp [ennrealIndicator, ennrealPiecewise, Set.singleton, weight] <;>
          rfl),
    lintegral_indicator _ _ (Space.discrete_measurable _), lintegral_const,
    Measure.restrict_apply_univ]
  refine congrArg _
    ((Measure.map_apply _ _ (boolIndicator_measurable (unitInclusion_measurable (measurable_iio q)))
        (Space.discrete_measurable _)).trans
      ?_)
  cases outcome <;>
    exact congrArg uniform01
      (Set.ext
        fun draw => by
          simp [Set.preimage, Set.singleton, Set.complement, boolIndicator, Iio, unitInclusion])

@[church, trust_claim]
theorem priorModel_normalizable {hit falseAlarm : RatIn .nonneg} (hitNonzero : hit.val ≠ 0)
    (falseNonzero : falseAlarm.val ≠ 0) {environment : FirstOrderContext [.real .all]}
    {result : FirstOrder (ty% 𝔹)}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (priorModel hit falseAlarm))
    (input : Env base [.real .all]) : Measure.IsNormalizable (interpretation.kernel input) := by
  obtain ⟨⟨q, _⟩, ⟨⟩⟩ := input
  have kernel : interpretation.kernel = ⟦priorModel hit falseAlarm⟧ := rfl
  rw [kernel]
  have ofRatNonzero : ∀ value : RatIn .nonneg,
      value.val ≠ 0 →
        NNReal.ofRat value.val (Domain.holdsRat_nonneg value.property) ≠
          NNReal.zero := fun value nonzero => (NNReal.zero_lt_iff_ne_zero _).mp (by
            rw [← NNReal.ofRat_zero]
            exact (NNReal.ofRat_lt_iff 0 value.val
                (by decide) (Domain.holdsRat_nonneg value.property)).mpr
              (Rat.lt_of_le_of_ne (Domain.holdsRat_nonneg value.property) fun same =>
                nonzero same.symm))
  have other : Set.complement (Set.singleton true) = Set.singleton false :=
    Set.ext fun outcome => by cases outcome <;> simp [Set.complement, Set.singleton]
  have total : ENNReal.add
        (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) (Set.singleton true))
        (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) (Set.singleton false)) =
      ⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) Set.univ :=
    (congrArg
        (fun region =>
          ENNReal.add
            (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) (Set.singleton true))
            (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) region))
        other).symm.trans
      ((⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ())).add_complement
        (Space.discrete_measurable (Set.singleton true)))
  rw [priorModel_apply, priorModel_apply] at total
  simp only [weight, share, ite_true, ite_false, Bool.false_eq_true] at total
  have parts : ENNReal.add (below q) (above q) = ENNReal.one :=
    (uniform01.add_complement (unitInclusion_measurable (measurable_iio q))).trans uniform01_univ
  cases lower : below q with
  | top =>
      rw [lower, ENNReal.top_add] at parts
      cases parts
  | finite lowerValue =>
      cases upper : above q with
      | top =>
          rw [lower, upper, ENNReal.add_top] at parts
          cases parts
      | finite upperValue =>
          rw [lower, upper] at total parts
          let mass : NNReal := NNReal.add
            (NNReal.mul (NNReal.ofRat hit.val (Domain.holdsRat_nonneg hit.property)) lowerValue)
            (NNReal.mul (NNReal.ofRat falseAlarm.val (Domain.holdsRat_nonneg falseAlarm.property))
              upperValue)
          have totalMass : ⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ())
                Set.univ = ENNReal.finite mass := by
            rw [← total]
            rfl
          refine Measure.IsNormalizable.of_finite_mass totalMass fun zero => ?_
          obtain ⟨hitZero, falseZero⟩ := NNReal.add_eq_zero_iff.mp zero
          have lowerZero :=
            (NNReal.mul_eq_zero_iff.mp hitZero).resolve_left (ofRatNonzero hit hitNonzero)
          have upperZero := (NNReal.mul_eq_zero_iff.mp falseZero).resolve_left
            (ofRatNonzero falseAlarm falseNonzero)
          rw [lowerZero, upperZero] at parts
          have one := ENNReal.finite_injective parts
          rw [NNReal.add_zero] at one
          exact NNReal.one_ne_zero one.symm

noncomputable def realMass (hit falseAlarm : RatIn .nonneg) (value : selection.Carrier) :
    selection.Carrier :=
  add (mul (sub (selection.ofRat 1) value) (selection.ofRat falseAlarm.val))
    (mul value (selection.ofRat hit.val))

noncomputable def realProbability (hit falseAlarm : RatIn .nonneg) (value : selection.Carrier) :
    selection.Carrier :=
  div (mul value (selection.ofRat hit.val)) (realMass hit falseAlarm value)

noncomputable def realSlope (hit falseAlarm : RatIn .nonneg) (value : selection.Carrier) :
    selection.Carrier :=
  div (mul (selection.ofRat hit.val) (selection.ofRat falseAlarm.val))
    (mul (realMass hit falseAlarm value) (realMass hit falseAlarm value))

@[trust_claim] theorem posteriorInterpretation {hit falseAlarm : RatIn .nonneg}
    (hitNonzero : hit.val ≠ 0) (falseNonzero : falseAlarm.val ≠ 0) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation Euclidean.real.parameter_context .bool
      (posteriorModel hit falseAlarm) :=
  let prior := Meaning.Safe.FirstOrder.FirstOrderInterpretation.ofBuildable
    Euclidean.real.parameter_context .bool (priorModel hit falseAlarm)
  prior.promoteNormalizeOk (priorModel_normalizable hitNonzero falseNonzero prior)

@[trust_claim] theorem posteriorModel_apply {hit falseAlarm : RatIn .nonneg}
    (hitNonzero : hit.val ≠ 0) (falseNonzero : falseAlarm.val ≠ 0) (q : selection.Carrier)
    (defined : Measure.IsNormalizable
      (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()))) :
    (posteriorInterpretation hitNonzero falseNonzero).kernel (Carrier.Stock.Real.realLift q, ()) =
      Measure.normalize (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()))
        defined := by
  exact Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promoteNormalizeOk_apply
    (posteriorInterpretation hitNonzero falseNonzero)
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ofBuildable Euclidean.real.parameter_context
      .bool (priorModel hit falseAlarm))
    (Carrier.Stock.Real.realLift q, ()) defined

@[trust_claim] theorem posterior_true {hit falseAlarm : RatIn .nonneg} (hitNonzero : hit.val ≠ 0)
    (falseNonzero : falseAlarm.val ≠ 0) {q : selection.Carrier} (nonnegative : le zero q)
    (atMostOne : le q one) :
    ENNReal.toReal ((posteriorInterpretation hitNonzero falseNonzero).kernel
        (Carrier.Stock.Real.realLift q, ()) (Set.singleton true)) =
      realProbability hit falseAlarm q := by
  classical
  have trueMass := priorModel_apply hit falseAlarm q true
  have falseMass := priorModel_apply hit falseAlarm q false
  simp only [weight, share, ite_true, ite_false, Bool.false_eq_true] at trueMass falseMass
  rw [below, uniform01_real_initial_finite nonnegative atMostOne] at trueMass
  rw [above, uniform01_real_complement_finite nonnegative atMostOne] at falseMass
  have other : Set.complement (Set.singleton true) = Set.singleton false :=
    Set.ext fun outcome => by cases outcome <;> simp [Set.complement, Set.singleton]
  have total : ENNReal.add (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) (Set.singleton true))
      (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) (Set.singleton false)) =
      ⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) Set.univ :=
    (congrArg (fun region =>
      ENNReal.add (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) (Set.singleton true))
        (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) region)) other).symm.trans
      ((⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ())).add_complement
        (Space.discrete_measurable (Set.singleton true)))
  rw [trueMass, falseMass] at total
  let mass : NNReal := NNReal.add
    (NNReal.mul (NNReal.ofRat hit.val (Domain.holdsRat_nonneg hit.property)) ⟨q, nonnegative⟩)
    (NNReal.mul (NNReal.ofRat falseAlarm.val (Domain.holdsRat_nonneg falseAlarm.property))
      ⟨sub one q, sub_nonnegative atMostOne⟩)
  have totalMass : ⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) Set.univ = ENNReal.finite mass := by
    rw [← total]
    rfl
  have massValue : realMass hit falseAlarm q = NNReal.toReal mass := by
    show _ = add (mul (selection.ofRat hit.val) q)
      (mul (selection.ofRat falseAlarm.val) (sub one q))
    unfold realMass
    rw [ofRat_one, add_comm, mul_comm q, mul_comm (sub one q)]
  have defined : Measure.IsNormalizable (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ())) :=
    priorModel_normalizable hitNonzero falseNonzero _ (Carrier.Stock.Real.realLift q, ())
  have atTrue : (posteriorInterpretation hitNonzero falseNonzero).kernel (Carrier.Stock.Real.realLift q, ()) (Set.singleton true) =
      ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one mass))
        (⟦priorModel hit falseAlarm⟧ (Carrier.Stock.Real.realLift q, ()) (Set.singleton true)) :=
    (congrArg (fun measure => measure (Set.singleton true))
      ((posteriorModel_apply hitNonzero falseNonzero q defined).trans
        (Measure.normalize_eq_of_total_eq _ defined totalMass))).trans
      (Measure.smul_apply_measurable _ _ (Space.discrete_measurable _))
  rw [atTrue, trueMass]
  unfold realProbability
  rw [massValue]
  show mul (NNReal.toReal (NNReal.div NNReal.one mass))
      (mul (selection.ofRat hit.val) q) = _
  rw [NNReal.toReal_div, NNReal.toReal_one, ← div_mul_right, one_mul, mul_comm]

noncomputable def faultIndicator : Bool → ENNReal :=
  ennrealIndicator (Set.singleton true) fun _ => ENNReal.one

@[trust_claim] theorem fault_expectation {hit falseAlarm : RatIn .nonneg} (hitNonzero : hit.val ≠ 0)
    (falseNonzero : falseAlarm.val ≠ 0) {q : selection.Carrier} (nonnegative : le zero q)
    (atMostOne : le q one) :
    ENNReal.toReal (lintegral
        ((posteriorInterpretation hitNonzero falseNonzero).kernel
          (Carrier.Stock.Real.realLift q, ()))
        faultIndicator) = realProbability hit falseAlarm q := by
  have indicator : lintegral
        ((posteriorInterpretation hitNonzero falseNonzero).kernel
          (Carrier.Stock.Real.realLift q, ()))
        faultIndicator =
      (posteriorInterpretation hitNonzero falseNonzero).kernel (Carrier.Stock.Real.realLift q, ())
        (Set.singleton true) :=
    (lintegral_indicator _ _ (Space.discrete_measurable _) _).trans ((lintegral_const _ _).trans
      ((congrArg (ENNReal.mul ENNReal.one) (Measure.restrict_apply_univ _ _)).trans
        (ENNReal.one_mul _)))
  exact (congrArg ENNReal.toReal indicator).trans
    (posterior_true hitNonzero falseNonzero nonnegative atMostOne)

@[trust_claim] theorem slope_numerator (hit falseAlarm : RatIn .nonneg)
    (point : selection.Carrier) :
    sub (mul (selection.ofRat hit.val) (realMass hit falseAlarm point))
        (mul (mul point (selection.ofRat hit.val))
          (sub (selection.ofRat hit.val) (selection.ofRat falseAlarm.val))) =
      mul (selection.ofRat hit.val) (selection.ofRat falseAlarm.val) := by
  unfold realMass
  rw [ofRat_one]
  generalize selection.ofRat hit.val = h
  generalize selection.ofRat falseAlarm.val = f
  have expand : mul h (add (mul (sub one point) f) (mul point h)) =
      add (mul (mul point h) (sub h f)) (mul h f) := by
    rw [mul_add, sub_mul, one_mul, mul_sub, mul_sub, ← mul_assoc h point f, mul_comm h point,
      mul_comm h (mul point h), sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_assoc,
      add_comm (neg (mul (mul point h) f)) (mul (mul point h) h), add_comm (mul h f), add_assoc]
  rw [expand, add_sub_self]

@[trust_claim] theorem realProbability_derivative (hit falseAlarm : RatIn .nonneg)
    (point : selection.Carrier) (nonzero : realMass hit falseAlarm point ≠ zero) :
    HasDerivative (realProbability hit falseAlarm) point (realSlope hit falseAlarm point) := by
  have numerator := hasDerivative_mul (hasDerivative_identity point)
    (hasDerivative_const (selection.ofRat hit.val) point)
  have mass := hasDerivative_add
    (hasDerivative_mul
      (hasDerivative_sub (hasDerivative_const (selection.ofRat 1) point)
        (hasDerivative_identity point))
      (hasDerivative_const (selection.ofRat falseAlarm.val) point))
    (hasDerivative_mul (hasDerivative_identity point)
      (hasDerivative_const (selection.ofRat hit.val) point))
  have quotient := hasDerivative_div numerator mass nonzero
  simp only [one_mul, mul_zero, add_zero, zero_sub] at quotient
  rw [neg_mul, one_mul, add_comm (neg (selection.ofRat falseAlarm.val)),
    ← sub_eq_add_neg] at quotient
  have numeratorValue := slope_numerator hit falseAlarm point
  unfold realMass at numeratorValue
  rw [numeratorValue] at quotient
  exact quotient

def Interior (value : selection.Carrier) : Prop := lt zero value ∧ lt value one

@[trust_claim] theorem interior_neighborhood {point : selection.Carrier} (inside : Interior point) :
    IsNeighborhood Interior point := by
  obtain ⟨radius, radiusPositive, belowPoint, belowRest⟩ :=
    small_positive inside.1 (sub_positive_iff.mpr inside.2)
  refine ⟨radius, radiusPositive, fun displacement near => ?_⟩
  obtain ⟨lower, upper⟩ := abs_lt.mp near
  constructor
  · have shifted := add_lt_add_right point lower
    rw [add_comm displacement, add_comm (neg radius), ← sub_eq_add_neg] at shifted
    exact lt_of_le_of_lt (sub_nonnegative belowPoint) shifted
  · have shifted := add_lt_add_right point upper
    have bound := add_le_add belowRest (Construction.Dedekind.le_refl point)
    rw [add_comm displacement] at shifted
    rw [sub_add_cancel] at bound
    exact lt_of_lt_of_le shifted bound

@[trust_claim] theorem likelihood_nonnegative (value : RatIn .nonneg) :
    le zero (selection.ofRat value.val) := by
  rw [← ofRat_zero]
  exact (ofRat_le_iff 0 value.val).mpr (Domain.holdsRat_nonneg value.property)

@[trust_claim] theorem likelihood_positive {value : RatIn .nonneg} (nonzero : value.val ≠ 0) :
    lt zero (selection.ofRat value.val) := by
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 value.val).mpr
    (Rat.lt_of_le_of_ne (Domain.holdsRat_nonneg value.property) fun same => nonzero same.symm)

@[trust_claim] theorem realMass_ne_zero (hit falseAlarm : RatIn .nonneg) {value : selection.Carrier}
    (inside : Interior value) (likely : hit.val ≠ 0 ∨ falseAlarm.val ≠ 0) :
    realMass hit falseAlarm value ≠ zero := by
  have rest : lt zero (sub (selection.ofRat 1) value) := by
    rw [ofRat_one]
    exact sub_positive_iff.mpr inside.2
  have positive : lt zero (realMass hit falseAlarm value) := by
    unfold realMass
    rcases likely with hitNonzero | falseNonzero
    · have sum := add_lt_add_le (mul_positive inside.1 (likelihood_positive hitNonzero))
        (mul_nonnegative rest.left (likelihood_nonnegative falseAlarm))
      rwa [add_zero, add_comm] at sum
    · have sum := add_lt_add_le (mul_positive rest (likelihood_positive falseNonzero))
        (mul_nonnegative inside.1.left (likelihood_nonnegative hit))
      rwa [add_zero] at sum
  exact nonzero_of_positive positive

@[trust_claim] theorem realProbability_zero :
    realProbability ⟨0, rfl⟩ ⟨0, rfl⟩ = fun _ => zero := by
  funext value
  change div (mul value (selection.ofRat 0)) _ = zero
  rw [ofRat_zero, mul_zero, zero_div]

@[trust_claim] theorem realSlope_zero (value : selection.Carrier) :
    realSlope ⟨0, rfl⟩ ⟨0, rfl⟩ value = zero := by
  change div (mul (selection.ofRat 0) (selection.ofRat 0)) _ = zero
  rw [ofRat_zero, mul_zero, zero_div]

@[trust_claim] theorem realProbability_interior (hit falseAlarm : RatIn .nonneg)
    {point : selection.Carrier} (inside : Interior point) :
    HasDerivative (realProbability hit falseAlarm) point (realSlope hit falseAlarm point) := by
  by_cases likely : hit.val ≠ 0 ∨ falseAlarm.val ≠ 0
  · exact realProbability_derivative hit falseAlarm point
      (realMass_ne_zero hit falseAlarm inside likely)
  · have hitZero : hit = ⟨0, rfl⟩ :=
      Subtype.ext (Classical.byContradiction fun nonzero => likely (.inl nonzero))
    have falseZero : falseAlarm = ⟨0, rfl⟩ :=
      Subtype.ext (Classical.byContradiction fun nonzero => likely (.inr nonzero))
    subst hitZero falseZero
    rw [realProbability_zero, realSlope_zero]
    exact hasDerivative_const zero point

@[trust_claim] theorem posterior_derivative {hit falseAlarm : RatIn .nonneg}
    (hitNonzero : hit.val ≠ 0) (falseNonzero : falseAlarm.val ≠ 0) {point : selection.Carrier}
    (inside : Interior point) :
    HasDerivative
      (fun q =>
        ENNReal.toReal ((posteriorInterpretation hitNonzero falseNonzero).kernel
          (Carrier.Stock.Real.realLift q, ()) (Set.singleton true)))
      point (realSlope hit falseAlarm point) := by
  exact (realProbability_interior hit falseAlarm inside).congr_near
    ((interior_neighborhood inside).mono fun _ nearby =>
      (posterior_true hitNonzero falseNonzero nearby.1.left nearby.2.left).symm)

@[trust_claim] theorem code_slope (hit falseAlarm : RatIn .nonneg) (point : (ty% ℝ).denote base) :
    ((Code.probabilityDerivativeCode hit falseAlarm).eval base rfl () point).val =
      realSlope hit falseAlarm point.val := by
  obtain ⟨value, _⟩ := point
  simp only [Code.probabilityDerivativeCode, phrase_eval, UnaryOp.eval, BinaryOp.eval, Var.get,
    Ty.share, LiteralForm.denote]
  change _ = div (mul (selection.ofRat hit.val) (selection.ofRat falseAlarm.val))
    (mul (realMass hit falseAlarm value) (realMass hit falseAlarm value))
  split <;> rename_i classified
  · have vanishes : mul (realMass hit falseAlarm value) (realMass hit falseAlarm value) = zero :=
      Classical.byContradiction
        fun away => by cases classified.symm.trans (classify_of_holds (holds := (· ≠ zero)) away)
    rw [vanishes, div_zero]
    exact ofRat_zero
  · by_cases vanishes : mul (realMass hit falseAlarm value) (realMass hit falseAlarm value) = zero
    · cases classified.symm.trans
        (classify_of_not_holds (holds := (· ≠ zero)) fun away => away vanishes)
    · rename_i square
      show div _ square.val = _
      rw [classify_inr_val classified]
      rfl

@[trust_claim] def probabilityDerivativeRealizer (hit falseAlarm : RatIn .nonneg) :
    Realizer (functionInterface (ty% ℝ) (ty% ℝ)) fun value =>
      Carrier.Stock.Real.realLift (realSlope hit falseAlarm value.val) :=
  ⟨⟨Code.probabilityDerivativeCode hit falseAlarm, rfl⟩,
    fun point => Subtype.ext (code_slope hit falseAlarm point)⟩

@[trust_claim] def runtimeDerivative {hit falseAlarm : RatIn .nonneg} (hitNonzero : hit.val ≠ 0)
    (falseNonzero : falseAlarm.val ≠ 0) :
    DerivativeFamilyAnswer .bool Interior (posteriorModel hit falseAlarm) faultIndicator :=
  derivativeFamily (result := .bool) Interior faultIndicator (realProbability hit falseAlarm)
    (realSlope hit falseAlarm)
    ⟨posteriorInterpretation hitNonzero falseNonzero,
      fun point =>
        (fault_expectation hitNonzero falseNonzero point.property.1.left
          point.property.2.left).symm⟩
    (fun _ inside => interior_neighborhood inside)
    (fun _ inside => realProbability_interior hit falseAlarm inside)
    (probabilityDerivativeRealizer hit falseAlarm)

end RealPrior

end Examples.Studies.AlarmDerivative.Derivative
