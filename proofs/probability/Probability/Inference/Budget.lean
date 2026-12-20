module

public import Probability.Inference.Weighting
public import Probability.Inference.Population
public import Probability.Inference.Derivative.Continuous.Estimate
public import Probability.Inference.Derivative.Continuous.Integral
public import Probability.Measure.Normalization
public import Probability.Measure.Integral.Real.Nonnegative
public import Probability.Measure.Integral.Lebesgue.Markov
public import Probability.Measure.Kernel.Measurable
public import Probability.Measure.Kernel.Product.Transport
public import Probability.Analysis.Real.PowerSeries.Identity
public import Probability.Analysis.Real.PowerSeries.Product
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

/-! No fixed number of calls normalizes a weighted part.

A builder for weighted samplers of `normalize M` that sees `M` only through a
weighted sampler of `M` and its own randomness cannot be correct for every `M`
with any fixed budget of calls. The witness family is one oracle on Boolean
draws, for a parameter `t` strictly between zero and one (`Parameter`). The
oracle `Q_t` draws `false` at weight one with probability `1 - t` and `true` at
weight two with probability `t` (`oracle`), so it is properly weighted for
`μ_t = (1 - t)·δ false + 2t·δ true`. Normalizing `μ_t` puts mass
`2t / (1 + t)` at `true` (`normalizedMass`).

The model: a builder with private randomness and at most `k` calls to the
oracle is, after padding unused calls, a function of a seed and of the
transcript of `k` independent draws (`Transcript`, `transcriptLaw`). The seed
and the transcript are independent, and the seed's law does not depend on `t`
(`budgetLaw`). A builder sees `M` only through its sampler, so this is every
builder of that kind: an adaptive one decides its next call from draws already
in the transcript, and one that stops early ignores its remaining draws. A real
readout of the pair covers signed outputs.

The mean of any integrable readout is a polynomial in `t` of degree at most `k`
(`mean_analytic`, which carries it as an analytic function on `(-2, 2)`).
`2t/(1 + t)` is not one: `(1 + t)·m(t) - 2t` would vanish on `(0, 1)`, so by
the identity theorem at `-1` as well, where it is `2` (`no_fixed_budget`). The
oracle's weights are at most two and the mass `1 + t` lies in `[1, 2]`, so
neither a weight bound nor a mass interval rescues a fixed budget. -/

namespace Probability.Inference.Budget

open Probability.Real Probability.Measure
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real Probability.Analysis.Real.PowerSeries
open Probability.Measure.Real (borel ofReal_measurable neg_measurable measurable_add measurable_mul
  measurable_div)

public section

/-! ### The oracle -/

/-- Booleans with every set measurable, as RePPL's Boolean values carry them. -/
abbrev bools : Space Bool := Space.discrete Bool

/-- Weighted Boolean draws. -/
abbrev drawSpace : Space (Bool × NNReal) := Space.product bools nonnegativeBorel

/-- A parameter strictly between zero and one. -/
abbrev Parameter : Type := { t : selection.Carrier // lt zero t ∧ lt t one }

/-- The parameter one half. -/
@[expose] noncomputable def half : Parameter :=
  ⟨div one (selection.ofRat 2), by real_grind, by real_grind⟩

/-- The weight two. -/
@[expose] noncomputable def two : NNReal := NNReal.ofRat 2 (by decide +kernel)

/-- The draw `false` at weight one. -/
@[expose] noncomputable def low : Bool × NNReal := (false, NNReal.one)

/-- The draw `true` at weight two. -/
@[expose] noncomputable def high : Bool × NNReal := (true, two)

/-- The chance `1 - t` of the low draw. -/
@[expose] noncomputable def lowChance (t : Parameter) : NNReal := NNReal.ofReal (sub one t.val)

/-- The chance `t` of the high draw. -/
@[expose] noncomputable def highChance (t : Parameter) : NNReal := NNReal.ofReal t.val

theorem lowChance_toReal (t : Parameter) : (lowChance t).toReal = sub one t.val :=
  NNReal.toReal_ofReal (by have := t.property; real_grind)

theorem highChance_toReal (t : Parameter) : (highChance t).toReal = t.val :=
  NNReal.toReal_ofReal (by have := t.property; real_grind)

theorem lowChance_ne_zero (t : Parameter) : lowChance t ≠ NNReal.zero := fun same => by
  have value := congrArg NNReal.toReal same
  rw [lowChance_toReal, NNReal.toReal_zero] at value
  have := t.property
  real_grind

theorem highChance_ne_zero (t : Parameter) : highChance t ≠ NNReal.zero := fun same => by
  have value := congrArg NNReal.toReal same
  rw [highChance_toReal, NNReal.toReal_zero] at value
  have := t.property
  real_grind

/-- The oracle `Q_t`: `low` with probability `1 - t` and `high` with probability
`t`. -/
@[expose] noncomputable def oracle (t : Parameter) : Measure drawSpace :=
  Measure.add (Measure.smul (ENNReal.finite (lowChance t)) (Measure.dirac drawSpace low))
    (Measure.smul (ENNReal.finite (highChance t)) (Measure.dirac drawSpace high))

/-- Integrating against the oracle weighs the two draws by their chances. -/
theorem lintegral_oracle (t : Parameter) {function : Bool × NNReal → ENNReal}
    (measurable : ENNRealMeasurable drawSpace function) :
    lintegral (oracle t) function =
      ENNReal.add (ENNReal.mul (ENNReal.finite (lowChance t)) (function low))
        (ENNReal.mul (ENNReal.finite (highChance t)) (function high)) := by
  rw [oracle, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac _ _ measurable, lintegral_dirac _ _ measurable]

theorem oracle_probability (t : Parameter) : Measure.IsProbability (oracle t) := by
  constructor
  rw [oracle, Measure.add_apply_measurable _ _ drawSpace.univ,
    Measure.smul_apply_measurable _ _ drawSpace.univ,
    Measure.smul_apply_measurable _ _ drawSpace.univ, Measure.dirac_apply_univ,
    Measure.dirac_apply_univ, ENNReal.mul_one, ENNReal.mul_one]
  show ENNReal.finite (NNReal.add (lowChance t) (highChance t)) = ENNReal.finite NNReal.one
  congr 1
  apply NNReal.ext
  rw [NNReal.toReal_add, lowChance_toReal, highChance_toReal, NNReal.toReal_one]
  real_grind

/-- The oracle as one s-finite component. -/
@[expose] noncomputable def oracleFinite (t : Parameter) : Measure.SFinite (oracle t) :=
  Measure.SFinite.ofFinite ⟨by rw [(oracle_probability t).univ_eq_one]; exact True.intro⟩

/-! ### Transcripts -/

/-- The draws of `calls` oracle calls, oldest first. -/
@[expose, reducible] def Transcript : Nat → Type
  | 0 => Unit
  | calls + 1 => Transcript calls × (Bool × NNReal)

/-- Transcripts measured as iterated products of draws. -/
@[expose] noncomputable def transcriptSpace : (calls : Nat) → Space (Transcript calls)
  | 0 => Space.discrete Unit
  | calls + 1 => Space.product (transcriptSpace calls) drawSpace

/-- The law of `calls` independent oracle draws. -/
@[expose] noncomputable def transcriptLaw (t : Parameter) :
    (calls : Nat) → Measure (transcriptSpace calls)
  | 0 => Measure.dirac (Space.discrete Unit) ()
  | calls + 1 => Measure.prod (transcriptLaw t calls) (oracle t) (oracleFinite t)

private theorem prod_probability {β γ : Type} {first : Space β} {second : Space γ}
    {left : Measure first} {right : Measure second} (rightFinite : Measure.SFinite right)
    (leftProbability : Measure.IsProbability left) (rightProbability : Measure.IsProbability right) :
    Measure.IsProbability (Measure.prod left right rightFinite) := by
  constructor
  have whole : (Set.univ : Set (β × γ)) = Set.product Set.univ Set.univ := by
    funext input
    exact propext ⟨fun _ => ⟨True.intro, True.intro⟩, fun _ => True.intro⟩
  rw [whole, Measure.prod_apply_product _ _ _ first.univ second.univ,
    leftProbability.univ_eq_one, rightProbability.univ_eq_one, ENNReal.mul_one]

theorem transcriptLaw_probability (t : Parameter) :
    (calls : Nat) → Measure.IsProbability (transcriptLaw t calls)
  | 0 => Measure.IsProbability.dirac _ ()
  | calls + 1 => prod_probability _ (transcriptLaw_probability t calls) (oracle_probability t)

/-- The transcript law's s-finite presentation, built as the product's. -/
@[expose] noncomputable def transcriptFinite (t : Parameter) :
    (calls : Nat) → Measure.SFinite (transcriptLaw t calls)
  | 0 => Measure.SFinite.ofFinite ⟨by
      rw [(transcriptLaw_probability t 0).univ_eq_one]; exact True.intro⟩
  | calls + 1 => (transcriptFinite t calls).prod (oracleFinite t)

/-- The law of a builder's seed beside the transcript of `calls` independent
oracle draws. The seed's law is any measure and does not depend on `t`. -/
@[expose] noncomputable def budgetLaw {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (t : Parameter) (calls : Nat) : Measure (Space.product seedSpace (transcriptSpace calls)) :=
  Measure.prod seed (transcriptLaw t calls) (transcriptFinite t calls)

/-- Append one draw to a seeded transcript. -/
@[expose] def extend {Ω : Type} {calls : Nat} (draw : Bool × NNReal)
    (point : Ω × Transcript calls) : Ω × Transcript (calls + 1) :=
  (point.1, (point.2, draw))

theorem extend_measurable {Ω : Type} (seedSpace : Space Ω) (calls : Nat) (draw : Bool × NNReal) :
    MeasurableMap (Space.product seedSpace (transcriptSpace calls))
      (Space.product seedSpace (transcriptSpace (calls + 1))) (extend draw) :=
  Space.pair_measurable (Space.first_measurable _ _)
    (Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.constant _ drawSpace draw))

/-- One more call splits the integral over the new draw: the low draw with
weight `1 - t` and the high draw with weight `t`. -/
theorem lintegral_budgetLaw_succ {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (t : Parameter) (calls : Nat) {function : Ω × Transcript (calls + 1) → ENNReal}
    (measurable : ENNRealMeasurable (Space.product seedSpace (transcriptSpace (calls + 1)))
      function) :
    lintegral (budgetLaw seed t (calls + 1)) function =
      ENNReal.add
        (ENNReal.mul (ENNReal.finite (lowChance t))
          (lintegral (budgetLaw seed t calls) fun point => function (extend low point)))
        (ENNReal.mul (ENNReal.finite (highChance t))
          (lintegral (budgetLaw seed t calls) fun point => function (extend high point))) := by
  let regrouped : (Ω × Transcript calls) × (Bool × NNReal) → ENNReal :=
    fun point => function (point.1.1, (point.1.2, point.2))
  have regroupedMeasurable : ENNRealMeasurable
      (Space.product (Space.product seedSpace (transcriptSpace calls)) drawSpace) regrouped :=
    measurable.comp (Space.associate_measurable _ _ _)
  have sectionMeasurable : ∀ draw, ENNRealMeasurable
      (Space.product seedSpace (transcriptSpace calls)) fun point => function (extend draw point) :=
    fun draw => measurable.comp (extend_measurable seedSpace calls draw)
  have regroup := Measure.prod_associate seed (transcriptLaw t calls) (oracle t)
    (transcriptFinite t calls) (oracleFinite t)
  have expanded : lintegral (budgetLaw seed t (calls + 1)) function =
      lintegral (Measure.prod (Measure.prod seed (transcriptLaw t calls) (transcriptFinite t calls))
        (oracle t) (oracleFinite t)) regrouped := by
    rw [regroup, lintegral_map _ _ _ regroupedMeasurable]
    rfl
  have inner : ∀ point, lintegral (oracle t) (fun value => regrouped (point, value)) =
      ENNReal.add (ENNReal.mul (ENNReal.finite (lowChance t)) (function (extend low point)))
        (ENNReal.mul (ENNReal.finite (highChance t)) (function (extend high point))) :=
    fun point => lintegral_oracle t (regroupedMeasurable.comp
      (Space.pair_measurable (MeasurableMap.constant _ _ point) (MeasurableMap.identity _)))
  rw [expanded, lintegral_prod _ _ _ regroupedMeasurable, lintegral_congr _ inner,
    lintegral_add _ (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _) (sectionMeasurable low))
      (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _) (sectionMeasurable high)),
    lintegral_smul _ _ (sectionMeasurable low), lintegral_smul _ _ (sectionMeasurable high)]
  rfl

/-! ### Means of readouts -/

private theorem finite_of_scaled_left {factor : NNReal} (nonzero : factor ≠ NNReal.zero)
    {left right : ENNReal} (total : ENNReal.Finite (ENNReal.add (ENNReal.mul (ENNReal.finite factor) left) right)) :
    ENNReal.Finite left := by
  cases left with
  | top =>
      rw [ENNReal.finite_mul_top_of_ne_zero nonzero, ENNReal.top_add] at total
      exact total.elim
  | finite _ => exact True.intro

private theorem finite_of_scaled_right {factor : NNReal} (nonzero : factor ≠ NNReal.zero)
    {left right : ENNReal} (total : ENNReal.Finite (ENNReal.add left (ENNReal.mul (ENNReal.finite factor) right))) :
    ENNReal.Finite right := by
  cases right with
  | top =>
      rw [ENNReal.finite_mul_top_of_ne_zero nonzero, ENNReal.add_top] at total
      exact total.elim
  | finite _ => exact True.intro

/-- Integrable sections at the two new draws give an integrable readout one call
later, whose mean weighs the two section means by the draws' chances. -/
theorem hasRealIntegral_succ {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (t : Parameter) (calls : Nat) {readout : Ω × Transcript (calls + 1) → selection.Carrier}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace (calls + 1))) borel readout)
    {lowMean highMean : selection.Carrier}
    (lowIntegral : HasRealIntegral (budgetLaw seed t calls)
      (fun point => readout (extend low point)) lowMean)
    (highIntegral : HasRealIntegral (budgetLaw seed t calls)
      (fun point => readout (extend high point)) highMean) :
    HasRealIntegral (budgetLaw seed t (calls + 1)) readout
      (add (mul (sub one t.val) lowMean) (mul t.val highMean)) := by
  obtain ⟨_, lowPositive, lowNegative, lowPositiveIntegral, lowNegativeIntegral, rfl⟩ :=
    hasRealIntegral_iff_parts.mp lowIntegral
  obtain ⟨_, highPositive, highNegative, highPositiveIntegral, highNegativeIntegral, rfl⟩ :=
    hasRealIntegral_iff_parts.mp highIntegral
  have positiveMeasurable := ENNRealMeasurable.comp (map := ENNReal.ofReal) ofReal_measurable measurable
  have negativeMeasurable := ENNRealMeasurable.comp (map := ENNReal.ofReal) ofReal_measurable
    (MeasurableMap.comp neg_measurable measurable)
  refine hasRealIntegral_iff_parts.mpr ⟨measurable,
    NNReal.add (NNReal.mul (lowChance t) lowPositive) (NNReal.mul (highChance t) highPositive),
    NNReal.add (NNReal.mul (lowChance t) lowNegative) (NNReal.mul (highChance t) highNegative),
    ?_, ?_, ?_⟩
  · rw [lintegral_budgetLaw_succ seed t calls positiveMeasurable, lowPositiveIntegral,
      highPositiveIntegral, ENNReal.finite_mul_finite, ENNReal.finite_mul_finite]
    rfl
  · rw [lintegral_budgetLaw_succ seed t calls negativeMeasurable, lowNegativeIntegral,
      highNegativeIntegral, ENNReal.finite_mul_finite, ENNReal.finite_mul_finite]
    rfl
  · rw [NNReal.toReal_add, NNReal.toReal_add, NNReal.toReal_mul, NNReal.toReal_mul,
      NNReal.toReal_mul, NNReal.toReal_mul, lowChance_toReal, highChance_toReal]
    real_grind

/-- An integrable readout one call later has integrable sections at both new
draws. -/
theorem hasRealIntegral_sections {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (t : Parameter) (calls : Nat) {readout : Ω × Transcript (calls + 1) → selection.Carrier}
    {value : selection.Carrier} (integral : HasRealIntegral (budgetLaw seed t (calls + 1)) readout value) :
    (∃ lowMean, HasRealIntegral (budgetLaw seed t calls)
        (fun point => readout (extend low point)) lowMean) ∧
      ∃ highMean, HasRealIntegral (budgetLaw seed t calls)
        (fun point => readout (extend high point)) highMean := by
  obtain ⟨measurable, positive, negative, positiveIntegral, negativeIntegral, _⟩ :=
    hasRealIntegral_iff_parts.mp integral
  have positiveMeasurable := ENNRealMeasurable.comp (map := ENNReal.ofReal) ofReal_measurable measurable
  have negativeMeasurable := ENNRealMeasurable.comp (map := ENNReal.ofReal) ofReal_measurable
    (MeasurableMap.comp neg_measurable measurable)
  have positiveFinite : ENNReal.Finite (lintegral (budgetLaw seed t (calls + 1))
      fun point => ENNReal.ofReal (readout point)) := by
    rw [positiveIntegral]; exact True.intro
  have negativeFinite : ENNReal.Finite (lintegral (budgetLaw seed t (calls + 1))
      fun point => ENNReal.ofReal (neg (readout point))) := by
    rw [negativeIntegral]; exact True.intro
  rw [lintegral_budgetLaw_succ seed t calls positiveMeasurable] at positiveFinite
  rw [lintegral_budgetLaw_succ seed t calls negativeMeasurable] at negativeFinite
  have section_integral : ∀ draw, MeasurableMap (Space.product seedSpace (transcriptSpace calls)) borel
        (fun point => readout (extend draw point)) →
      ENNReal.Finite (lintegral (budgetLaw seed t calls)
        fun point => ENNReal.ofReal (readout (extend draw point))) →
      ENNReal.Finite (lintegral (budgetLaw seed t calls)
        fun point => ENNReal.ofReal (neg (readout (extend draw point)))) →
      ∃ mean, HasRealIntegral (budgetLaw seed t calls)
        (fun point => readout (extend draw point)) mean := by
    intro draw sectionMeasurable sectionPositive sectionNegative
    obtain ⟨sectionPositiveValue, sectionPositiveEq⟩ := ENNReal.exists_finite_of_finite sectionPositive
    obtain ⟨sectionNegativeValue, sectionNegativeEq⟩ := ENNReal.exists_finite_of_finite sectionNegative
    exact ⟨_, hasRealIntegral_iff_parts.mpr ⟨sectionMeasurable, sectionPositiveValue,
      sectionNegativeValue, sectionPositiveEq, sectionNegativeEq, rfl⟩⟩
  exact ⟨section_integral low (measurable.comp (extend_measurable seedSpace calls low))
      (finite_of_scaled_left (lowChance_ne_zero t) positiveFinite)
      (finite_of_scaled_left (lowChance_ne_zero t) negativeFinite),
    section_integral high (measurable.comp (extend_measurable seedSpace calls high))
      (finite_of_scaled_right (highChance_ne_zero t) positiveFinite)
      (finite_of_scaled_right (highChance_ne_zero t) negativeFinite)⟩

/-- The interval `(-2, 2)` as a one-coordinate ball. It holds the parameters and
the point `-1`. -/
abbrev wide : FiniteVector.carrier 1 → Prop :=
  FiniteVector.ball (linePoint zero) (selection.ofRat 2)

theorem wide_open : FiniteVector.IsOpen wide :=
  FiniteVector.ball_is_open _ (by real_grind)

/-- A readout integrable at one parameter has, at every parameter, a mean read
off one function analytic on `(-2, 2)`: a polynomial of degree at most `calls`,
built as `(1 - t)·m_low(t) + t·m_high(t)` one call at a time. -/
theorem mean_analytic {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace) :
    (calls : Nat) → (readout : Ω × Transcript calls → selection.Carrier) →
    (start : Parameter) → (value : selection.Carrier) →
    HasRealIntegral (budgetLaw seed start calls) readout value →
    ∃ mean : selection.Carrier → selection.Carrier,
      AnalyticOn wide (fun point => mean (point 0)) ∧
        ∀ t : Parameter, HasRealIntegral (budgetLaw seed t calls) readout (mean t.val)
  | 0, readout, _, value, integral =>
      ⟨fun _ => value, analytic_on_constant wide_open value, fun _ => integral⟩
  | calls + 1, readout, start, _, integral => by
      obtain ⟨⟨_, lowIntegral⟩, ⟨_, highIntegral⟩⟩ :=
        hasRealIntegral_sections seed start calls integral
      obtain ⟨lowMean, lowAnalytic, lowMeans⟩ :=
        mean_analytic seed calls _ start _ lowIntegral
      obtain ⟨highMean, highAnalytic, highMeans⟩ :=
        mean_analytic seed calls _ start _ highIntegral
      refine ⟨fun x => add (mul (sub one x) (lowMean x)) (mul x (highMean x)), ?_,
        fun t => hasRealIntegral_succ seed t calls integral.measurable (lowMeans t) (highMeans t)⟩
      have coordinate := analytic_on_coordinate wide_open (0 : Fin 1)
      have complement := analytic_on_add (analytic_on_constant wide_open one)
        (analytic_on_mul (analytic_on_constant wide_open (neg one)) coordinate)
      refine analytic_on_congr (fun point _ => ?_)
        (analytic_on_add (analytic_on_mul complement lowAnalytic)
          (analytic_on_mul coordinate highAnalytic))
      show add (mul (add one (mul (neg one) (point 0))) (lowMean (point 0)))
          (mul (point 0) (highMean (point 0))) =
        add (mul (sub one (point 0)) (lowMean (point 0))) (mul (point 0) (highMean (point 0)))
      real_grind

/-! ### No fixed budget -/

/-- The mass `2t / (1 + t)` that normalizing `μ_t` puts at `true`. -/
@[expose] noncomputable def normalizedMass (t : selection.Carrier) : selection.Carrier :=
  div (mul (selection.ofRat 2) t) (add one t)

private theorem ball_coordinate {center radius : selection.Carrier}
    {point : FiniteVector.carrier 1}
    (inside : FiniteVector.ball (linePoint center) radius point) :
    lt (neg radius) (sub (point 0) center) ∧ lt (sub (point 0) center) radius :=
  abs_lt.mp (inside 0)

/-- No builder with a fixed budget of oracle calls has a readout whose mean is
the normalized mass at `true` at every parameter. The seed's law is any
measure, the readout any real function of the seed and the transcript, and the
weights and mass stay bounded (weights at most two, mass in `[1, 2]`), so none
of them is a premise. -/
theorem no_fixed_budget {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (calls : Nat) (readout : Ω × Transcript calls → selection.Carrier) :
    ¬∀ t : Parameter, HasRealIntegral (budgetLaw seed t calls) readout (normalizedMass t.val) := by
  intro unbiased
  obtain ⟨mean, analytic, means⟩ :=
    mean_analytic seed calls readout half _ (unbiased half)
  let gap : FiniteVector.carrier 1 → selection.Carrier := fun point =>
    add (mul (add one (point 0)) (mean (point 0))) (mul (neg (selection.ofRat 2)) (point 0))
  have coordinate := analytic_on_coordinate wide_open (0 : Fin 1)
  have gapAnalytic : AnalyticOn wide gap :=
    analytic_on_add
      (analytic_on_mul (analytic_on_add (analytic_on_constant wide_open one) coordinate) analytic)
      (analytic_on_mul (analytic_on_constant wide_open _) coordinate)
  have halfPositive : lt zero half.val := half.property.1
  have vanish : ∀ point, FiniteVector.ball (linePoint half.val) half.val point → gap point = zero := by
    intro point inside
    obtain ⟨lower, upper⟩ := ball_coordinate inside
    have halfValue : half.val = div one (selection.ofRat 2) := rfl
    let t : Parameter := ⟨point 0, by rw [halfValue] at lower; real_grind,
      by rw [halfValue] at upper; real_grind⟩
    have exact : mean (point 0) = normalizedMass (point 0) :=
      (means t).unique (unbiased t)
    have positive : lt zero (point 0) := t.property.1
    show add (mul (add one (point 0)) (mean (point 0))) (mul (neg (selection.ofRat 2)) (point 0)) = zero
    rw [exact, normalizedMass]
    have nonzero : add one (point 0) ≠ zero := by real_grind
    real_grind
  have flat : FlatAt gap (linePoint half.val) := fun count =>
    lineDerivative_zero_on_open (FiniteVector.ball_is_open _ halfPositive) vanish count _
      (fun _ => by rw [sub_self, abs_zero]; exact halfPositive)
  have startInside : lt (abs (sub half.val zero)) (selection.ofRat 2) := by
    have halfValue : half.val = div one (selection.ofRat 2) := rfl
    refine abs_lt.mpr ⟨?_, ?_⟩ <;> rw [halfValue] <;> real_grind
  have targetInside : lt (abs (sub (neg one) zero)) (selection.ofRat 2) :=
    abs_lt.mpr ⟨by real_grind, by real_grind⟩
  have atMinusOne : gap (linePoint (neg one)) = zero :=
    line_identity gapAnalytic startInside flat targetInside 0
  change add (mul (add one (neg one)) (mean (neg one))) (mul (neg (selection.ofRat 2)) (neg one)) =
    zero at atMinusOne
  real_grind

/-! ### The target and its normalization -/

/-- The mass `2t` of the target at `true`. -/
@[expose] noncomputable def highMass (t : Parameter) : NNReal :=
  NNReal.ofReal (mul (selection.ofRat 2) t.val)

theorem highMass_toReal (t : Parameter) : (highMass t).toReal = mul (selection.ofRat 2) t.val :=
  NNReal.toReal_ofReal (by have := t.property; real_grind)

/-- The measure `μ_t = (1 - t)·δ false + 2t·δ true` that the oracle samples. -/
@[expose] noncomputable def target (t : Parameter) : Measure bools :=
  Measure.add (Measure.smul (ENNReal.finite (lowChance t)) (Measure.dirac bools false))
    (Measure.smul (ENNReal.finite (highMass t)) (Measure.dirac bools true))

/-- The target's mass `1 + t`. -/
@[expose] noncomputable def mass (t : Parameter) : NNReal := NNReal.add (lowChance t) (highMass t)

theorem mass_toReal (t : Parameter) : (mass t).toReal = add one t.val := by
  rw [mass, NNReal.toReal_add, lowChance_toReal, highMass_toReal]
  real_grind

theorem target_univ (t : Parameter) : target t Set.univ = ENNReal.finite (mass t) := by
  rw [target, Measure.add_apply_measurable _ _ bools.univ,
    Measure.smul_apply_measurable _ _ bools.univ,
    Measure.smul_apply_measurable _ _ bools.univ, Measure.dirac_apply_univ,
    Measure.dirac_apply_univ, ENNReal.mul_one, ENNReal.mul_one]
  rfl

theorem mass_ne_zero (t : Parameter) : mass t ≠ NNReal.zero := fun same => by
  have value := congrArg NNReal.toReal same
  rw [mass_toReal, NNReal.toReal_zero] at value
  have := t.property
  real_grind

theorem target_normalizable (t : Parameter) : Measure.IsNormalizable (target t) :=
  Measure.IsNormalizable.of_finite_mass (target_univ t) (mass_ne_zero t)

/-- `normalize μ_t`, the law a builder for the normalized part must sample. -/
@[expose] noncomputable def posterior (t : Parameter) : Measure bools :=
  Measure.normalize (target t) (target_normalizable t)

theorem posterior_eq (t : Parameter) :
    posterior t = Measure.smul (ENNReal.finite (NNReal.div NNReal.one (mass t))) (target t) :=
  Measure.normalize_eq_of_total_eq _ _ (target_univ t)

/-- The oracle is properly weighted for `μ_t`: it is a weighted sampler of the
part, which a builder may call. -/
theorem oracle_properlyWeighted (t : Parameter) : ProperlyWeighted (target t) (oracle t) := by
  refine properlyWeighted_iff_lintegral.mpr ⟨oracle_probability t, fun function measurable => ?_⟩
  rw [lintegral_oracle t (weighted_integrand_measurable measurable), target, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac _ _ measurable,
    lintegral_dirac _ _ measurable]
  show ENNReal.add
      (ENNReal.mul (ENNReal.finite (lowChance t)) (ENNReal.mul (ENNReal.finite NNReal.one) (function false)))
      (ENNReal.mul (ENNReal.finite (highChance t)) (ENNReal.mul (ENNReal.finite two) (function true))) = _
  rw [← ENNReal.mul_assoc, ← ENNReal.mul_assoc, ENNReal.finite_mul_finite, ENNReal.finite_mul_finite]
  have lowWeight : NNReal.mul (lowChance t) NNReal.one = lowChance t :=
    NNReal.ext (by rw [NNReal.toReal_mul, NNReal.toReal_one]; real_grind)
  have highWeight : NNReal.mul (highChance t) two = highMass t :=
    NNReal.ext (by
      rw [NNReal.toReal_mul, highChance_toReal, highMass_toReal, two, NNReal.toReal_ofRat]
      real_grind)
  rw [lowWeight, highWeight]

/-- The indicator of `true`, embedded. -/
@[expose] noncomputable def atTrue (value : Bool) : ENNReal := if value then ENNReal.one else ENNReal.zero

theorem atTrue_measurable : ENNRealMeasurable bools atTrue :=
  fun _ => True.intro

theorem normalizedMass_nonnegative (t : Parameter) : le zero (normalizedMass t.val) := by
  have := t.property
  exact div_nonnegative (by real_grind) (by real_grind)

/-- Normalizing `μ_t` puts mass `2t / (1 + t)` at `true`. -/
theorem lintegral_posterior_atTrue (t : Parameter) :
    lintegral (posterior t) atTrue = ENNReal.ofReal (normalizedMass t.val) := by
  rw [posterior_eq, lintegral_smul_measure, target, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac _ _ atTrue_measurable,
    lintegral_dirac _ _ atTrue_measurable]
  show ENNReal.mul _ (ENNReal.add (ENNReal.mul _ ENNReal.zero) (ENNReal.mul _ ENNReal.one)) = _
  rw [ENNReal.mul_zero, ENNReal.zero_add, ENNReal.mul_one, ENNReal.finite_mul_finite]
  show ENNReal.finite _ = ENNReal.finite (NNReal.ofReal (normalizedMass t.val))
  congr 1
  apply NNReal.ext
  rw [NNReal.toReal_ofReal (normalizedMass_nonnegative t), NNReal.toReal_mul, NNReal.toReal_div,
    NNReal.toReal_one, mass_toReal, highMass_toReal, normalizedMass]
  have := t.property
  have nonzero : add one t.val ≠ zero := by real_grind
  real_grind

/-! ### Readouts of the requests -/

/-- No nonnegative readout has the normalized mass as its mean at every
parameter. A finite integral makes the readout finite almost everywhere, so
its real part has the same mean. -/
theorem no_fixed_budget_lintegral {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (calls : Nat) {readout : Ω × Transcript calls → ENNReal}
    (measurable : ENNRealMeasurable (Space.product seedSpace (transcriptSpace calls)) readout) :
    ¬∀ t : Parameter,
      lintegral (budgetLaw seed t calls) readout = ENNReal.ofReal (normalizedMass t.val) := by
  intro unbiased
  apply no_fixed_budget seed calls fun point => ENNReal.toReal (readout point)
  intro t
  have finiteAE := ae_finite_of_lintegral_finite _ measurable
    (by rw [unbiased t]; exact ENNReal.ofReal_finite _)
  refine HasRealIntegral.of_lintegral_ofReal
    (MeasurableMap.comp Probability.Measure.Real.toReal_measurable measurable.measurableMap)
    (fun _ => ENNReal.toReal_nonnegative _) (normalizedMass_nonnegative t) ?_
  rw [lintegral_congr_ae (finiteAE.mono fun _ finite => ENNReal.ofReal_toReal finite), unbiased t]

/-- No builder with a fixed budget of oracle calls is a weighted sampler of
`normalize μ_t` at every parameter. The readout `w · 1{y = true}` has mean
`2t / (1 + t)` under any such sampler. -/
theorem no_fixed_budget_weighted {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (calls : Nat) {builder : Ω × Transcript calls → Bool × NNReal}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls)) drawSpace builder) :
    ¬∀ t : Parameter, ProperlyWeighted (posterior t) ((budgetLaw seed t calls).map builder measurable) := by
  intro weighted
  have readoutMeasurable := weighted_integrand_measurable (space := bools) atTrue_measurable
  apply no_fixed_budget_lintegral seed calls (readoutMeasurable.comp measurable)
  intro t
  rw [← lintegral_map _ _ measurable readoutMeasurable, (weighted t).lintegral atTrue_measurable,
    lintegral_posterior_atTrue]

/-- No measurable builder using one call to the part's weighted sampler and
private randomness is properly weighted for the normalized part at every
parameter. Each builder fails at some parameter in this family. -/
theorem no_one_call_weighted {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    {builder : Ω × Transcript 1 → Bool × NNReal}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace 1)) drawSpace builder) :
    ∃ t : Parameter, ¬ProperlyWeighted (posterior t) ((budgetLaw seed t 1).map builder measurable) :=
  Classical.byContradiction fun none =>
    no_fixed_budget_weighted seed 1 measurable fun t =>
      Classical.byContradiction fun failure => none ⟨t, failure⟩

/-- No builder with a fixed budget delivers populations invariant for
`normalize μ_t` at every parameter. The readout is the empirical mass at `true`,
whose mean is the target's. -/
theorem no_fixed_budget_population {ι : Type} (lanes : Lanes ι) {Ω : Type}
    {seedSpace : Space Ω} (seed : Measure seedSpace) (calls : Nat)
    {builder : Ω × Transcript calls → ι → Bool × NNReal}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls))
      (populationSpace ι bools) builder) :
    ¬∀ t : Parameter,
      EmpiricalInvariant lanes (posterior t) ((budgetLaw seed t calls).map builder measurable) := by
  intro invariant
  have readoutMeasurable := Kernel.lintegral_measurable (empirical lanes bools) atTrue_measurable
  apply no_fixed_budget_lintegral seed calls (readoutMeasurable.comp measurable)
  intro t
  rw [← lintegral_map _ _ measurable readoutMeasurable,
    ← Measure.lintegral_bind _ _ atTrue_measurable, (invariant t).mean, lintegral_posterior_atTrue]

/-- Counting measure on the Booleans. -/
@[expose] noncomputable def counting : Measure bools :=
  Measure.add (Measure.dirac bools false) (Measure.dirac bools true)

/-- No builder with a fixed budget delivers an unbiased estimate of the density
of `normalize μ_t` at `true` against counting measure, at every parameter. That
density is the normalized mass at `true`. -/
theorem no_fixed_budget_density {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (calls : Nat) {estimate : Ω × Transcript calls → NNReal}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls)) nonnegativeBorel estimate) :
    ¬∀ t : Parameter, ∃ density : Bool → ENNReal,
      Measure.IsDensity (posterior t) counting density ∧
        lintegral ((budgetLaw seed t calls).map estimate measurable)
          (fun weight => ENNReal.finite weight) = density true := by
  intro unbiased
  have weightMeasurable : ENNRealMeasurable nonnegativeBorel fun weight : NNReal => ENNReal.finite weight :=
    finite_weight_measurable (MeasurableMap.identity nonnegativeBorel)
  apply no_fixed_budget_lintegral seed calls (weightMeasurable.comp measurable)
  intro t
  obtain ⟨density, isDensity, mean⟩ := unbiased t
  rw [← lintegral_map _ _ measurable weightMeasurable, mean, ← lintegral_posterior_atTrue t,
    isDensity, lintegral_withDensity _ (fun _ => True.intro) atTrue_measurable, counting,
    lintegral_add_measure, lintegral_dirac _ _ (fun _ => True.intro),
    lintegral_dirac _ _ (fun _ => True.intro)]
  show density true = ENNReal.add (ENNReal.mul (density false) ENNReal.zero)
    (ENNReal.mul (density true) ENNReal.one)
  rw [ENNReal.mul_zero, ENNReal.zero_add, ENNReal.mul_one]

/-- No builder with a fixed budget delivers an estimator whose primal readout
has the normalized mass as its mean at every parameter, whatever its tangent
readout estimates. A directional request asks for the whole jet, so its
primal value is this mean. -/
theorem no_fixed_budget_estimate {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (calls : Nat) {Outcome : Type} {outcomeSpace : Space Outcome}
    {estimator : Ω × Transcript calls → Outcome}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls)) outcomeSpace estimator)
    (primal tangent : Outcome → selection.Carrier) :
    ¬∀ t : Parameter, ∃ slope,
      Derivative.Continuous.Estimates ((budgetLaw seed t calls).map estimator measurable)
        primal tangent (normalizedMass t.val) slope := by
  intro estimates
  apply no_fixed_budget seed calls fun point => primal (estimator point)
  intro t
  obtain ⟨_, estimate⟩ := estimates t
  exact Derivative.Continuous.hasRealIntegral_of_map _ _ measurable estimate.primalMean

/-! ### The self-normalized builder -/

private theorem hasRealIntegral_value_congr {β : Type} {space : Space β} {measure : Measure space}
    {integrand : β → selection.Carrier} {left right : selection.Carrier}
    (integral : HasRealIntegral measure integrand left) (same : left = right) :
    HasRealIntegral measure integrand right :=
  same ▸ integral

/-- The indicator of `true`, as a real. -/
@[expose] noncomputable def indicator (value : Bool) : selection.Carrier := if value then one else zero

/-- The self-normalized readout of two calls, `Σ wᵢ 1{xᵢ = true} / Σ wᵢ`. -/
@[expose] noncomputable def selfNormalized (transcript : Transcript 2) : selection.Carrier :=
  div (add (mul transcript.1.2.2.toReal (indicator transcript.1.2.1))
      (mul transcript.2.2.toReal (indicator transcript.2.1)))
    (add transcript.1.2.2.toReal transcript.2.2.toReal)

theorem selfNormalized_measurable :
    MeasurableMap (transcriptSpace 2) borel selfNormalized := by
  have firstDraw : MeasurableMap (transcriptSpace 2) drawSpace fun transcript => transcript.1.2 :=
    MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _)
  have secondDraw : MeasurableMap (transcriptSpace 2) drawSpace fun transcript => transcript.2 :=
    Space.second_measurable _ _
  have weight : ∀ {draw : Transcript 2 → Bool × NNReal},
      MeasurableMap (transcriptSpace 2) drawSpace draw →
        MeasurableMap (transcriptSpace 2) borel fun transcript => (draw transcript).2.toReal :=
    fun drawMeasurable => MeasurableMap.comp weight_toReal_measurable
      (MeasurableMap.comp (Space.second_measurable _ _) drawMeasurable)
  have value : ∀ {draw : Transcript 2 → Bool × NNReal},
      MeasurableMap (transcriptSpace 2) drawSpace draw →
        MeasurableMap (transcriptSpace 2) borel fun transcript => indicator (draw transcript).1 :=
    fun drawMeasurable => MeasurableMap.comp (fun _ => True.intro)
      (MeasurableMap.comp (Space.first_measurable _ _) drawMeasurable)
  have numerator : MeasurableMap (transcriptSpace 2) borel fun transcript : Transcript 2 =>
      add (mul transcript.1.2.2.toReal (indicator transcript.1.2.1))
        (mul transcript.2.2.toReal (indicator transcript.2.1)) :=
    measurable_add (measurable_mul (weight firstDraw) (value firstDraw))
      (measurable_mul (weight secondDraw) (value secondDraw))
  have denominator : MeasurableMap (transcriptSpace 2) borel fun transcript : Transcript 2 =>
      add transcript.1.2.2.toReal transcript.2.2.toReal :=
    measurable_add (weight firstDraw) (weight secondDraw)
  exact @measurable_div _ _ _ _ numerator denominator

/-- The self-normalized builder's mean is `(4t - t²)/3` under any probability
seed. -/
theorem selfNormalized_mean {Ω : Type} {seedSpace : Space Ω} {seed : Measure seedSpace}
    (probability : Measure.IsProbability seed) (t : Parameter) :
    HasRealIntegral (budgetLaw seed t 2) (fun point => selfNormalized point.2)
      (div (sub (mul (selection.ofRat 4) t.val) (mul t.val t.val)) (selection.ofRat 3)) := by
  have seeded : MeasurableMap (Space.product seedSpace (transcriptSpace 2)) borel
      fun point => selfNormalized point.2 :=
    MeasurableMap.comp selfNormalized_measurable (Space.second_measurable _ _)
  have initial : Measure.IsProbability (budgetLaw seed t 0) :=
    prod_probability _ probability (transcriptLaw_probability t 0)
  have constant : ∀ first second : Bool × NNReal,
      HasRealIntegral (budgetLaw seed t 0)
        (fun point => selfNormalized (extend second (extend first point)).2)
        (selfNormalized (((), first), second)) :=
    fun first second => (HasRealIntegral.const initial _).congr fun _ => rfl
  have afterOne : ∀ first : Bool × NNReal, HasRealIntegral (budgetLaw seed t 1)
      (fun point => selfNormalized (extend first point).2)
      (add (mul (sub one t.val) (selfNormalized (((), low), first)))
        (mul t.val (selfNormalized (((), high), first)))) := fun first =>
    hasRealIntegral_succ seed t 0
      (MeasurableMap.comp seeded (extend_measurable seedSpace 1 first))
      (constant low first) (constant high first)
  have lowLow : selfNormalized (((), low), low) = zero := by
    show div (add (mul one zero) (mul one zero)) (add one one) = zero
    real_grind
  have lowHigh : selfNormalized (((), low), high) = div (selection.ofRat 2) (selection.ofRat 3) := by
    show div (add (mul one zero) (mul (selection.ofRat 2) one)) (add one (selection.ofRat 2)) = _
    real_grind
  have highLow : selfNormalized (((), high), low) = div (selection.ofRat 2) (selection.ofRat 3) := by
    show div (add (mul (selection.ofRat 2) one) (mul one zero)) (add (selection.ofRat 2) one) = _
    real_grind
  have highHigh : selfNormalized (((), high), high) = one := by
    show div (add (mul (selection.ofRat 2) one) (mul (selection.ofRat 2) one))
      (add (selection.ofRat 2) (selection.ofRat 2)) = one
    real_grind
  have result := hasRealIntegral_succ seed t 1 seeded (afterOne low) (afterOne high)
  rw [lowLow, lowHigh, highLow, highHigh] at result
  exact hasRealIntegral_value_congr result (by real_grind)

/-- The self-normalized builder misses at one half: its mean is `7/12` and the
normalized mass is `2/3`. -/
theorem selfNormalized_biased :
    div (sub (mul (selection.ofRat 4) half.val) (mul half.val half.val)) (selection.ofRat 3) =
        div (selection.ofRat 7) (selection.ofRat 12) ∧
      normalizedMass half.val = div (selection.ofRat 2) (selection.ofRat 3) ∧
      div (selection.ofRat 7) (selection.ofRat 12) ≠ div (selection.ofRat 2) (selection.ofRat 3) := by
  have halfValue : half.val = div one (selection.ofRat 2) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [halfValue]
    real_grind
  · rw [halfValue, normalizedMass]
    real_grind
  · real_grind

/-! ### An exact mass rescues one call -/

/-- Divide a draw's weight by the target's mass. -/
@[expose] noncomputable def rescale (t : Parameter) (draw : Bool × NNReal) : Bool × NNReal :=
  (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (mass t)))

theorem rescale_measurable (t : Parameter) : MeasurableMap drawSpace drawSpace (rescale t) :=
  Space.pair_measurable (Space.first_measurable _ _)
    (weight_mul_measurable (Space.second_measurable _ _) (MeasurableMap.constant _ nonnegativeBorel _))

/-- Given the exact mass `1 + t`, one call to the oracle with its weight divided
by the mass is properly weighted for `normalize μ_t`. This is the edge of
`no_fixed_budget`: the builder reads the parameter through the mass, which a
builder seeing only the sampler cannot. -/
theorem exactMass_properlyWeighted (t : Parameter) :
    ProperlyWeighted (posterior t) ((oracle t).map (rescale t) (rescale_measurable t)) := by
  refine properlyWeighted_iff_lintegral.mpr
    ⟨(oracle_probability t).map _ _, fun function measurable => ?_⟩
  rw [lintegral_map _ _ _ (weighted_integrand_measurable measurable), posterior_eq,
    lintegral_smul_measure, ← (oracle_properlyWeighted t).lintegral measurable,
    ← lintegral_smul _ _ (weighted_integrand_measurable measurable)]
  apply lintegral_congr
  intro draw
  show ENNReal.mul (ENNReal.finite (NNReal.mul draw.2 (NNReal.div NNReal.one (mass t))))
      (function draw.1) =
    ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one (mass t)))
      (ENNReal.mul (ENNReal.finite draw.2) (function draw.1))
  rw [← ENNReal.finite_mul_finite, ENNReal.mul_comm (ENNReal.finite draw.2), ENNReal.mul_assoc]

end

end Probability.Inference.Budget
