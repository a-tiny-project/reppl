import RePPL.Examples.Alarm
import RePPL.Ch.Surface.Notation
import RePPL.Ag.Differentiation
import RePPL.Ch.Finite.Sound.Trust
import Problib.Analysis.Real.Calculus
import Problib.Measure.Uniform.Band
import Trust.Claim

/-! The Alarm expectation derivative on the real carrier. The prior enters
`priorModel` as a real variable, the posterior is its normalization, and
the probability of a fault under that posterior has an epsilon-delta derivative
along the prior at every point of the open unit interval. The delivered code is
one Church function. The finite interpreter checks it against the exact
rational witness, and on the real carrier it computes the real slope. Native
delivery evaluates the same code in floating point and is tested separately.
-/

set_option autoImplicit false

namespace RePPL.Examples.Alarm

open Ch Ag Problib.Probability

/-- The slope `h·f / mass²` at a rational prior: the finite interpreter's value
of the delivered code there. -/
def probabilityDerivative (hit falseAlarm : NNRat) (value : Rat) : Rat :=
  let mass := (1 - value) * (falseAlarm : Rat) + value * (hit : Rat)
  (hit : Rat) * (falseAlarm : Rat) / (mass * mass)

section Code

variable (hit falseAlarm : NNRat)

ch def probabilityDerivativeCode : ℝ → ℝ := fun (p : ℝ) =>
  let mass := (1 - p) * (falseAlarm : Rat) + p * (hit : Rat)
  (hit : Rat) * (falseAlarm : Rat) / mass²

end Code

/-! ### The prior as a real parameter

`model` specializes its prior into a Church literal, which the finite table, the
sampler, and Choir all read. `priorModel` keeps the prior as a real variable
instead: a fault is a uniform draw below it, conditioned by the alarm's
likelihood. It is a `Measure`, so it has an interpretation at every real prior
and needs no normalization premise. `posteriorModel` normalizes it, which needs
the observation mass positive and finite at every real prior. Both likelihoods
nonzero give that, by `priorModel_normalizable`.

On the real carrier the posterior probability of a fault is `realProbability`
and its derivative is `realSlope`. `probabilityDerivativeCode` evaluates to
`realSlope` at every real prior, which is the witness it delivers. At a
rational prior its finite value is `probabilityDerivative`, and the real slope
there is its embedding by `functionInterface.finite`. -/

section RealPrior

open Ch.Semantics Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind Problib.Analysis.Real
open Ag.Continuous (Euclidean)

/-- A fault below a real prior: a uniform draw under the threshold. -/
ch def fault (p : ℝ) ⊢ Prob 𝔹 := do
  let draw ← uniform
  return toReal draw < p

section Model

variable (hit falseAlarm : NNRat)

/-- Alarm with its prior as a real variable: `fault`, conditioned. -/
ch def priorModel (p : ℝ) ⊢ Measure 𝔹 := do
  let faulty ← fault
  score (if faulty then hit else falseAlarm)
  return faulty

/-- The Alarm posterior at a real prior: `priorModel`, normalized. -/
ch def posteriorModel (p : ℝ) ⊢ Prob 𝔹 := normalize (priorModel hit falseAlarm)

end Model

/-- The uniform mass below a real threshold. -/
noncomputable def below (threshold : selection.Carrier) : ENNReal :=
  uniform01 (fun draw => lt draw.val threshold)

/-- The uniform mass at or above a real threshold. -/
noncomputable def above (threshold : selection.Carrier) : ENNReal :=
  uniform01 (Set.complement fun draw => lt draw.val threshold)

@[trust_claim] theorem below_of_le_one {threshold : selection.Carrier} (atMostOne : le threshold one) :
    below threshold = ENNReal.ofReal threshold :=
  uniform01_real_initial threshold atMostOne

@[trust_claim] theorem below_of_one_le {threshold : selection.Carrier} (atLeastOne : le one threshold) :
    below threshold = ENNReal.one :=
  uniform01_real_initial_of_one_le threshold atLeastOne

@[trust_claim] theorem below_add_above (threshold : selection.Carrier) :
    ENNReal.add (below threshold) (above threshold) = ENNReal.one :=
  (uniform01.add_complement (unitInclusion_measurable (measurable_iio threshold))).trans
    uniform01_univ

/-- On the unit interval the mass below a prior is the prior itself. -/
@[trust_claim] theorem below_finite {q : selection.Carrier} (nonnegative : le zero q) (atMostOne : le q one) :
    below q = ENNReal.finite ⟨q, nonnegative⟩ := by
  rw [below_of_le_one atMostOne, ENNReal.ofReal_of_nonnegative nonnegative]

/-- On the unit interval the mass at or above a prior is its complement. -/
@[trust_claim] theorem above_finite {q : selection.Carrier} (nonnegative : le zero q) (atMostOne : le q one) :
    above q = ENNReal.finite ⟨sub one q, sub_nonnegative atMostOne⟩ := by
  apply ENNReal.add_left_cancel_of_finite (factor := below q)
    (by rw [below_finite nonnegative atMostOne]; exact True.intro)
  rw [below_add_above, below_finite nonnegative atMostOne]
  exact congrArg ENNReal.finite (NNReal.ext (add_sub_cancel one q).symm)

/-- The likelihood of an outcome. -/
def weight (hit falseAlarm : NNRat) (outcome : Bool) : NNRat :=
  if outcome then hit else falseAlarm

/-- The uniform mass of an outcome at a real prior. -/
noncomputable def share (q : selection.Carrier) (outcome : Bool) : ENNReal :=
  if outcome then below q else above q

-- The draw's event unfolds under `decide`, whose instance keeps the folded
-- event, and the last `simp` must see the two as one.
attribute [local implicit_reducible] Set.preimage Iio unitInclusion in
/-- The kernel law at a real prior `q`: each outcome carries its likelihood on
its share of the uniform draw. A fault is the mass below `q`, which
`below_of_le_one` and `below_of_one_le` clamp to the unit interval. -/
@[trust_claim] theorem priorModel_apply (hit falseAlarm : NNRat) (q : selection.Carrier) (outcome : Bool) :
    ⟦priorModel hit falseAlarm⟧ (q, ()) (Set.singleton outcome) =
      ENNReal.mul (weight hit falseAlarm outcome).toENNReal (share q outcome) := by
  unfold priorModel fault
  churchSimp
  rw [Measure.withDensity_apply _ _ (Space.discrete_measurable _),
    ← lintegral_indicator _ _ (Space.discrete_measurable _),
    lintegral_congr _ (right := ennrealIndicator (Set.singleton outcome)
      (fun _ => ENNReal.finite (base.nnrealLiteral (weight hit falseAlarm outcome))))
      (fun sampled => by
        cases sampled <;> cases outcome <;>
          simp [ennrealIndicator, ennrealPiecewise, Set.singleton, weight]),
    lintegral_indicator _ _ (Space.discrete_measurable _), lintegral_const,
    Measure.restrict_apply_univ, nnrealLiteral_finite]
  refine congrArg _ ((Measure.map_apply _ _
    (boolIndicator_measurable (unitInclusion_measurable (measurable_iio q)))
    (Space.discrete_measurable _)).trans ?_)
  cases outcome <;>
    exact congrArg uniform01 (Set.ext fun draw => by
      simp [Set.preimage, Set.singleton, Set.complement, boolIndicator, Iio, unitInclusion])

/-- With both likelihoods nonzero the observation mass is positive and finite
at every real prior: the uniform draw falls below the prior or at or above it,
and each side carries a positive likelihood. -/
@[church, trust_claim]
theorem priorModel_normalizable {hit falseAlarm : NNRat} (hitNonzero : hit ≠ 0)
    (falseNonzero : falseAlarm ≠ 0) {environment : FirstOrderContext [.real]}
    {result : FirstOrder (ty% 𝔹)}
    (interpretation : Interpretation environment result (priorModel hit falseAlarm))
    (input : Env base [.real]) :
    Measure.IsNormalizable (⟦interpretation⟧ input) := by
  obtain ⟨q, ⟨⟩⟩ := input
  have kernel : ⟦interpretation⟧ = ⟦priorModel hit falseAlarm⟧ := Interpretation.unique _ _
  rw [kernel]
  have ofRatNonzero : ∀ value : NNRat, value ≠ 0 →
      NNReal.ofRat value.val value.nonnegative ≠ NNReal.zero := fun value nonzero =>
    (NNReal.zero_lt_iff_ne_zero _).mp (by
      rw [← NNReal.ofRat_zero]
      exact (NNReal.ofRat_lt_iff 0 value.val (by decide) value.nonnegative).mpr
        (Rat.lt_of_le_of_ne value.nonnegative fun same => nonzero (NNRat.ext same.symm)))
  have other : Set.complement (Set.singleton true) = Set.singleton false :=
    Set.ext fun outcome => by cases outcome <;> simp [Set.complement, Set.singleton]
  have total : ENNReal.add (⟦priorModel hit falseAlarm⟧ (q, ()) (Set.singleton true))
      (⟦priorModel hit falseAlarm⟧ (q, ()) (Set.singleton false)) =
      ⟦priorModel hit falseAlarm⟧ (q, ()) Set.univ :=
    (congrArg (fun region =>
      ENNReal.add (⟦priorModel hit falseAlarm⟧ (q, ()) (Set.singleton true))
        (⟦priorModel hit falseAlarm⟧ (q, ()) region)) other).symm.trans
      ((⟦priorModel hit falseAlarm⟧ (q, ())).add_complement
        (Space.discrete_measurable (Set.singleton true)))
  rw [priorModel_apply, priorModel_apply] at total
  simp only [weight, share, ite_true, ite_false, Bool.false_eq_true] at total
  have parts := below_add_above q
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
            (NNReal.mul (NNReal.ofRat hit.val hit.nonnegative) lowerValue)
            (NNReal.mul (NNReal.ofRat falseAlarm.val falseAlarm.nonnegative) upperValue)
          have totalMass : ⟦priorModel hit falseAlarm⟧ (q, ()) Set.univ = ENNReal.finite mass := by
            rw [← total]
            rfl
          refine Measure.IsNormalizable.of_finite_mass totalMass fun zero => ?_
          obtain ⟨hitZero, falseZero⟩ := NNReal.add_eq_zero_iff.mp zero
          have lowerZero := (NNReal.mul_eq_zero_iff.mp hitZero).resolve_left
            (ofRatNonzero hit hitNonzero)
          have upperZero := (NNReal.mul_eq_zero_iff.mp falseZero).resolve_left
            (ofRatNonzero falseAlarm falseNonzero)
          rw [lowerZero, upperZero] at parts
          have one := ENNReal.finite_injective parts
          rw [NNReal.add_zero] at one
          exact NNReal.one_ne_zero one.symm

/-- The observation mass at a real prior, as the Church code writes it. -/
noncomputable def realMass (hit falseAlarm : NNRat) (value : selection.Carrier) :
    selection.Carrier :=
  add (mul (sub (selection.ofRat 1) value) (selection.ofRat (falseAlarm : Rat)))
    (mul value (selection.ofRat (hit : Rat)))

/-- The posterior probability of a fault at a real prior, as `probability`
writes it. -/
noncomputable def realProbability (hit falseAlarm : NNRat) (value : selection.Carrier) :
    selection.Carrier :=
  div (mul value (selection.ofRat (hit : Rat))) (realMass hit falseAlarm value)

/-- The slope `h·f / mass²`, as the Church code writes it. -/
noncomputable def realSlope (hit falseAlarm : NNRat) (value : selection.Carrier) :
    selection.Carrier :=
  div (mul (selection.ofRat (hit : Rat)) (selection.ofRat (falseAlarm : Rat)))
    (mul (realMass hit falseAlarm value) (realMass hit falseAlarm value))

/-- At every real prior the posterior is the prior model, normalized. -/
@[trust_claim] theorem posteriorModel_apply {hit falseAlarm : NNRat} (hitNonzero : hit ≠ 0)
    (falseNonzero : falseAlarm ≠ 0) (q : selection.Carrier)
    (defined : Measure.IsNormalizable (⟦priorModel hit falseAlarm⟧ (q, ()))) :
    ⟦posteriorModel hit falseAlarm⟧ (q, ()) =
      Measure.normalize (⟦priorModel hit falseAlarm⟧ (q, ())) defined := by
  have prior : Interpretation Euclidean.real.parameter_context .bool (priorModel hit falseAlarm) :=
    Interpretation.ofBuildable _ _ _
  have ready := priorModel_normalizable hitNonzero falseNonzero prior
  have priorKernel : ⟦prior⟧ = ⟦priorModel hit falseAlarm⟧ := Interpretation.unique _ _
  have posteriorKernel : ⟦posteriorModel hit falseAlarm⟧ = ⟦prior.normalize ready⟧ :=
    Interpretation.unique _ _
  rw [posteriorKernel]
  change (prior.meaning.normalize ready).kernel (q, ()) = _
  rw [Meaning.normalize_apply]
  have measureEqual : ⟦prior⟧ (q, ()) = ⟦priorModel hit falseAlarm⟧ (q, ()) :=
    congrArg (fun kernel => kernel (q, ())) priorKernel
  exact Measure.normalize_congr measureEqual _ defined

/-- On the unit interval the posterior probability of a fault is
`realProbability`. -/
@[trust_claim] theorem posterior_true {hit falseAlarm : NNRat} (hitNonzero : hit ≠ 0)
    (falseNonzero : falseAlarm ≠ 0) {q : selection.Carrier}
    (nonnegative : le zero q) (atMostOne : le q one) :
    ENNReal.toReal (⟦posteriorModel hit falseAlarm⟧ (q, ()) (Set.singleton true)) =
      realProbability hit falseAlarm q := by
  classical
  have trueMass := priorModel_apply hit falseAlarm q true
  have falseMass := priorModel_apply hit falseAlarm q false
  simp only [weight, share, ite_true, ite_false, Bool.false_eq_true] at trueMass falseMass
  rw [below_finite nonnegative atMostOne] at trueMass
  rw [above_finite nonnegative atMostOne] at falseMass
  have other : Set.complement (Set.singleton true) = Set.singleton false :=
    Set.ext fun outcome => by cases outcome <;> simp [Set.complement, Set.singleton]
  have total : ENNReal.add (⟦priorModel hit falseAlarm⟧ (q, ()) (Set.singleton true))
      (⟦priorModel hit falseAlarm⟧ (q, ()) (Set.singleton false)) =
      ⟦priorModel hit falseAlarm⟧ (q, ()) Set.univ :=
    (congrArg (fun region =>
      ENNReal.add (⟦priorModel hit falseAlarm⟧ (q, ()) (Set.singleton true))
        (⟦priorModel hit falseAlarm⟧ (q, ()) region)) other).symm.trans
      ((⟦priorModel hit falseAlarm⟧ (q, ())).add_complement
        (Space.discrete_measurable (Set.singleton true)))
  rw [trueMass, falseMass] at total
  let mass : NNReal := NNReal.add
    (NNReal.mul (NNReal.ofRat hit.val hit.nonnegative) ⟨q, nonnegative⟩)
    (NNReal.mul (NNReal.ofRat falseAlarm.val falseAlarm.nonnegative)
      ⟨sub one q, sub_nonnegative atMostOne⟩)
  have totalMass : ⟦priorModel hit falseAlarm⟧ (q, ()) Set.univ = ENNReal.finite mass := by
    rw [← total]
    rfl
  have massValue : realMass hit falseAlarm q = NNReal.toReal mass := by
    show _ = add (mul (selection.ofRat hit.val) q)
      (mul (selection.ofRat falseAlarm.val) (sub one q))
    unfold realMass
    rw [ofRat_one, add_comm, mul_comm q, mul_comm (sub one q)]
  have defined : Measure.IsNormalizable (⟦priorModel hit falseAlarm⟧ (q, ())) :=
    priorModel_normalizable hitNonzero falseNonzero _ (q, ())
  have atTrue : ⟦posteriorModel hit falseAlarm⟧ (q, ()) (Set.singleton true) =
      ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one mass))
        (⟦priorModel hit falseAlarm⟧ (q, ()) (Set.singleton true)) :=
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

/-- The indicator of a fault. -/
noncomputable def faultIndicator : Bool → ENNReal :=
  ennrealIndicator (Set.singleton true) fun _ => ENNReal.one

/-- The posterior expectation of the fault indicator is its probability. -/
@[trust_claim] theorem fault_expectation {hit falseAlarm : NNRat} (hitNonzero : hit ≠ 0)
    (falseNonzero : falseAlarm ≠ 0) {q : selection.Carrier}
    (nonnegative : le zero q) (atMostOne : le q one) :
    ENNReal.toReal (lintegral (⟦posteriorModel hit falseAlarm⟧ (q, ())) faultIndicator) =
      realProbability hit falseAlarm q := by
  have indicator : lintegral (⟦posteriorModel hit falseAlarm⟧ (q, ())) faultIndicator =
      ⟦posteriorModel hit falseAlarm⟧ (q, ()) (Set.singleton true) :=
    (lintegral_indicator _ _ (Space.discrete_measurable _) _).trans
      ((lintegral_const _ _).trans ((congrArg (ENNReal.mul ENNReal.one)
        (Measure.restrict_apply_univ _ _)).trans (ENNReal.one_mul _)))
  exact (congrArg ENNReal.toReal indicator).trans
    (posterior_true hitNonzero falseNonzero nonnegative atMostOne)

/-- The quotient rule's numerator for the posterior is `h·f`: the prior's own
contributions cancel. -/
@[trust_claim] theorem slope_numerator (hit falseAlarm : NNRat) (point : selection.Carrier) :
    sub (mul (selection.ofRat (hit : Rat)) (realMass hit falseAlarm point))
        (mul (mul point (selection.ofRat (hit : Rat)))
          (sub (selection.ofRat (hit : Rat)) (selection.ofRat (falseAlarm : Rat)))) =
      mul (selection.ofRat (hit : Rat)) (selection.ofRat (falseAlarm : Rat)) := by
  unfold realMass
  rw [ofRat_one]
  generalize selection.ofRat (hit : Rat) = h
  generalize selection.ofRat (falseAlarm : Rat) = f
  have expand : mul h (add (mul (sub one point) f) (mul point h)) =
      add (mul (mul point h) (sub h f)) (mul h f) := by
    rw [mul_add, sub_mul, one_mul, mul_sub, mul_sub, ← mul_assoc h point f, mul_comm h point,
      mul_comm h (mul point h), sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_assoc,
      add_comm (neg (mul (mul point h) f)) (mul (mul point h) h), add_comm (mul h f),
      add_assoc]
  rw [expand, add_sub_self]

/-- Wherever the observation mass is nonzero, the posterior probability of a
fault has derivative `realSlope` along the prior. -/
@[trust_claim] theorem realProbability_derivative (hit falseAlarm : NNRat) (point : selection.Carrier)
    (nonzero : realMass hit falseAlarm point ≠ zero) :
    HasDerivative (realProbability hit falseAlarm) point (realSlope hit falseAlarm point) := by
  have numerator := hasDerivative_mul (hasDerivative_identity point)
    (hasDerivative_const (selection.ofRat (hit : Rat)) point)
  have mass := hasDerivative_add
    (hasDerivative_mul (hasDerivative_sub (hasDerivative_const (selection.ofRat 1) point)
      (hasDerivative_identity point))
      (hasDerivative_const (selection.ofRat (falseAlarm : Rat)) point))
    (hasDerivative_mul (hasDerivative_identity point)
      (hasDerivative_const (selection.ofRat (hit : Rat)) point))
  have quotient := hasDerivative_div numerator mass nonzero
  simp only [one_mul, mul_zero, add_zero, zero_sub] at quotient
  rw [neg_mul, one_mul, add_comm (neg (selection.ofRat (falseAlarm : Rat))), ← sub_eq_add_neg]
    at quotient
  have numeratorValue := slope_numerator hit falseAlarm point
  unfold realMass at numeratorValue
  rw [numeratorValue] at quotient
  exact quotient

/-- Priors strictly inside the unit interval. -/
def Interior (value : selection.Carrier) : Prop :=
  lt zero value ∧ lt value one

/-- The open unit interval is a neighborhood of each of its points. -/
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
    have bound := add_le_add belowRest (le_refl point)
    rw [add_comm displacement] at shifted
    rw [sub_add_cancel] at bound
    exact lt_of_lt_of_le shifted bound

@[trust_claim] theorem likelihood_nonnegative (value : NNRat) : le zero (selection.ofRat (value : Rat)) := by
  rw [← ofRat_zero]
  exact (ofRat_le_iff 0 value.val).mpr value.nonnegative

@[trust_claim] theorem likelihood_positive {value : NNRat} (nonzero : value ≠ 0) :
    lt zero (selection.ofRat (value : Rat)) := by
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 value.val).mpr
    (Rat.lt_of_le_of_ne value.nonnegative fun same => nonzero (NNRat.ext same.symm))

/-- Inside the unit interval the observation mass vanishes only when both
likelihoods do. -/
@[trust_claim] theorem realMass_ne_zero (hit falseAlarm : NNRat) {value : selection.Carrier}
    (inside : Interior value) (likely : hit ≠ 0 ∨ falseAlarm ≠ 0) :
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

/-- With both likelihoods zero the observation never happens, and the
posterior probability of a fault is zero at every prior. -/
@[trust_claim] theorem realProbability_zero : realProbability 0 0 = fun _ => zero := by
  funext value
  change div (mul value (selection.ofRat 0)) _ = zero
  rw [ofRat_zero, mul_zero, zero_div]

@[trust_claim] theorem realSlope_zero (value : selection.Carrier) : realSlope 0 0 value = zero := by
  change div (mul (selection.ofRat 0) (selection.ofRat 0)) _ = zero
  rw [ofRat_zero, mul_zero, zero_div]

/-- Inside the unit interval the posterior probability of a fault has
derivative `realSlope`, whatever the likelihoods. -/
@[trust_claim] theorem realProbability_interior (hit falseAlarm : NNRat) {point : selection.Carrier}
    (inside : Interior point) :
    HasDerivative (realProbability hit falseAlarm) point (realSlope hit falseAlarm point) := by
  by_cases likely : hit ≠ 0 ∨ falseAlarm ≠ 0
  · exact realProbability_derivative hit falseAlarm point
      (realMass_ne_zero hit falseAlarm inside likely)
  · have hitZero : hit = 0 := Classical.byContradiction fun nonzero => likely (.inl nonzero)
    have falseZero : falseAlarm = 0 :=
      Classical.byContradiction fun nonzero => likely (.inr nonzero)
    subst hitZero falseZero
    rw [realProbability_zero, realSlope_zero]
    exact hasDerivative_const zero point

/-- The posterior probability of a fault, as a function of a real prior, has
derivative `h·f / mass²` at every prior strictly inside the unit interval. -/
@[trust_claim] theorem posterior_derivative {hit falseAlarm : NNRat} (hitNonzero : hit ≠ 0)
    (falseNonzero : falseAlarm ≠ 0) {point : selection.Carrier} (inside : Interior point) :
    HasDerivative
      (fun q => ENNReal.toReal (⟦posteriorModel hit falseAlarm⟧ (q, ()) (Set.singleton true)))
      point (realSlope hit falseAlarm point) := by
  exact (realProbability_interior hit falseAlarm inside).congr_near
    ((interior_neighborhood inside).mono fun _ nearby =>
      (posterior_true hitNonzero falseNonzero nearby.1.left nearby.2.left).symm)

/-- The Church code computes `realSlope` at every real prior. -/
@[trust_claim] theorem code_slope (hit falseAlarm : NNRat) (value : selection.Carrier) :
    (probabilityDerivativeCode hit falseAlarm).eval base rfl () value =
      realSlope hit falseAlarm value := by
  simp only [probabilityDerivativeCode, Phrase.eval, Var.get]
  rfl

/-- The delivered code realizes the real slope on the real carrier. -/
@[trust_claim] def probabilityDerivativeRealizer (hit falseAlarm : NNRat) :
    Realizer (functionInterface (ty% ℝ) (ty% ℝ)) (realSlope hit falseAlarm) :=
  ⟨⟨probabilityDerivativeCode hit falseAlarm, rfl⟩, code_slope hit falseAlarm⟩

/-- The posterior program's interpretation over the real prior. -/
@[trust_claim] noncomputable def posteriorInterpretation {hit falseAlarm : NNRat} (hitNonzero : hit ≠ 0)
    (falseNonzero : falseAlarm ≠ 0) :
    Interpretation Euclidean.real.parameter_context .bool (posteriorModel hit falseAlarm) :=
  let prior := Interpretation.ofBuildable Euclidean.real.parameter_context .bool
    (priorModel hit falseAlarm)
  prior.normalize (priorModel_normalizable hitNonzero falseNonzero prior)

/-- One certified derivative function for every prior strictly inside the unit
interval. -/
@[trust_claim] def runtimeDerivative {hit falseAlarm : NNRat} (hitNonzero : hit ≠ 0)
    (falseNonzero : falseAlarm ≠ 0) :
    DerivativeFamilyAnswer .bool Interior (posteriorModel hit falseAlarm) faultIndicator :=
  derivativeFamily (result := .bool) Interior faultIndicator
    (realProbability hit falseAlarm) (realSlope hit falseAlarm)
    ⟨posteriorInterpretation hitNonzero falseNonzero, fun point =>
      (fault_expectation hitNonzero falseNonzero point.property.1.left
        point.property.2.left).symm⟩
    (fun _ inside => interior_neighborhood inside)
    (fun _ inside => realProbability_interior hit falseAlarm inside)
    (probabilityDerivativeRealizer hit falseAlarm)

end RealPrior

end RePPL.Examples.Alarm
