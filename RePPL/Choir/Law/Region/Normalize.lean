module

public import RePPL.Choir.Law.Region.Basic
public import RePPL.Choir.Law.Region.Generated
public import RePPL.Choir.Law.Region.Quotient
public import RePPL.Ch.Meaning.Safe.Normalize
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

/-- Dividing by a value is multiplying by its reciprocal, also at zero. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.div_eq_reciprocal_mul
    (numerator denominator : Real.NNReal) :
    Real.NNReal.div numerator denominator =
      Real.NNReal.mul (Real.NNReal.div Real.NNReal.one denominator) numerator := by
  rw [← Dialect.Region.quotient_value, Measurable.WeightQuotient.weightQuotient_value,
    Real.NNReal.mul_comm]

/-- A finite-mass source's total-normalizer projection scales by its reciprocal
mass. At zero mass both sides are zero. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.normalizeOk_finite {context : Ctx}
    {result : Ty} (body : Code context .sfin result) (bodySafe : Safe body Measure.Set.univ)
    (safe : Safe (Code.normalizeOk body) Measure.Set.univ) (input : (environment context).Carrier)
    (mass : Real.NNReal)
    (total : (Safe.Meaning.meaning body bodySafe input).val Measure.Set.univ =
      Real.ENNReal.finite mass) :
    Safe.Meaning.meaning (Code.normalizeOk body) safe input =
      SFinite.scale (space result)
        (Real.ENNReal.finite (Real.NNReal.div Real.NNReal.one mass),
          Safe.Meaning.meaning body bodySafe input) := by
  by_cases zero : mass = Real.NNReal.zero
  · subst mass
    rw [Safe.Normalize.normalizeOk_zeroMass body safe bodySafe input total]
    have reciprocal : Real.NNReal.div Real.NNReal.one Real.NNReal.zero = Real.NNReal.zero := by
      apply Real.NNReal.ext
      rw [Real.NNReal.toReal_div, Real.NNReal.toReal_zero, Real.Construction.Dedekind.div_zero]
    rw [reciprocal]
    exact (SFinite.scale_zero _).symm
  · apply SFinite.Law.ext
    rw [SFinite.scale_val]
    exact (Safe.Normalize.normalizeOk_normalized body safe bodySafe input
        (Measure.Measure.IsNormalizable.of_finite_mass total zero)).trans
      (Measure.Measure.normalize_eq_of_total_eq _ _ total)

/-- Nested total normalization preserves the weighted answer at every caller
region, including a zero untilted mass. The supported syntax supplies safety
of the generated sampler independently of the original source's support.

A `Built` value is a pair of source expressions: a finite nonnegative mass
and a probability sampler. `Answers` requires that multiplying the sampler's
law by that mass recovers the source law weighted by the supplied density,
on each input region where the source and density are safe. `tiltedAnswers`
supplies this pair for `density`, and `untiltedAnswers` supplies it for the
constant density one.

The conclusion constructs such a pair for `normalizeOk body`: its mass is
the tilted mass divided by the untilted mass, and its sampler is the tilted
sampler. `normalizeOk` retains the successful part of total normalization,
with zero law at zero mass. `bodyAllowed`, `densityAllowed`, and the two
`BuiltSupported` premises restrict the source, density, mass expressions,
and samplers to the syntax for which the construction has a safe
interpretation. No strictly positive mass premise is needed. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_normalizeOk {context : Ctx}
    {result : Ty} (body : Code context .sfin result)
    (density : Val (result :: context) (.real .nonneg))
    (tilted untilted : Dialect.Region.Built context result)
    (bodyAllowed : Dialect.Region.supported body = true)
    (densityAllowed : Dialect.Region.suspends density = false)
    (tiltedAllowed : Dialect.Region.BuiltSupported tilted)
    (untiltedAllowed : Dialect.Region.BuiltSupported untilted)
    (tiltedAnswers : Dialect.Region.Answers body density tilted)
    (untiltedAnswers : Dialect.Region.Answers body Dialect.Region.one untilted) :
    Dialect.Region.Answers (Code.normalizeOk body) density
      (Dialect.Region.normalized tilted untilted) := by
  have bodySafe := Dialect.Region.code_safe body bodyAllowed Measure.Set.univ
  have sourceSafe := Safe.normalizeOk bodySafe
  have densitySafe := Dialect.Region.value_safe density densityAllowed
    (Safe.Region.extend (Measure.Set.univ : Safe.Region context) result)
  have oneSafe : Safe (Dialect.Region.one (context := result :: context))
      (Safe.Region.extend (Measure.Set.univ : Safe.Region context) result) := (Safe.literal _ _)
  have generated :=
    Dialect.Region.normalized_supported tilted untilted tiltedAllowed untiltedAllowed
  have massSafe := Dialect.Region.value_safe (Dialect.Region.normalized tilted untilted).1
    generated.1 Measure.Set.univ
  have samplerSafe := Dialect.Region.code_safe (Dialect.Region.normalized tilted untilted).2
    generated.2 Measure.Set.univ
  obtain ⟨tiltedMass, tiltedSampler, tiltedLaw⟩ := tiltedAnswers Measure.Set.univ bodySafe densitySafe
  obtain ⟨untiltedMass, untiltedSampler, untiltedLaw⟩ := untiltedAnswers Measure.Set.univ bodySafe oneSafe
  apply Dialect.Region.Answers.of_everywhere _ _ _ sourceSafe densitySafe massSafe samplerSafe
  intro input
  have whole : Safe.Meaning.meaning body bodySafe input =
      SFinite.scale (space result)
        (Real.ENNReal.finite (Safe.Meaning.meaning untilted.1 untiltedMass input),
          Laws.embed .prob (space result)
            (Safe.Meaning.meaning untilted.2 untiltedSampler input)) := by
    have equation := untiltedLaw (Safe.Region.everywhere context input)
    have constant : Dialect.Region.densityAt (Dialect.Region.one (context := result :: context))
          Measure.Set.univ oneSafe (Safe.Region.everywhere context input) =
        Hom.constant (space result) SFinite.weightSpace Real.ENNReal.one :=
      Dialect.Region.densityAt_one Measure.Set.univ oneSafe (Safe.Region.everywhere context input)
    rw [constant, SFinite.weight_one] at equation
    simp only [Safe.Meaning.meaning_eq_comp]
    exact equation
  have total : (Safe.Meaning.meaning body bodySafe input).val Measure.Set.univ =
      Real.ENNReal.finite (Safe.Meaning.meaning untilted.1 untiltedMass input) := by
    rw [whole, SFinite.scale_val,
      Measure.Measure.smul_apply_measurable _ _ (by exact (space result).toMeasurable.univ)]
    show Real.ENNReal.mul _ ((SFinite.ofProbability _).val Measure.Set.univ) = _
    rw [SFinite.ofProbability_univ, Real.ENNReal.mul_one]
  change SFinite.weight _ (Safe.Meaning.meaning (Code.normalizeOk body) sourceSafe input) = _
  rw [Dialect.Region.normalizeOk_finite body bodySafe sourceSafe input _ total,
    Dialect.Region.weight_scale]
  have tiltedEquation : SFinite.weight
        (Dialect.Region.densityAt density Measure.Set.univ densitySafe
          (Safe.Region.everywhere context input))
        (Safe.Meaning.meaning body bodySafe input) =
      SFinite.scale (space result)
        (Real.ENNReal.finite (Safe.Meaning.meaning tilted.1 tiltedMass input),
          Laws.embed .prob (space result) (Safe.Meaning.meaning tilted.2 tiltedSampler input)) := by
    simp only [Safe.Meaning.meaning_eq_comp]
    exact tiltedLaw (Safe.Region.everywhere context input)
  rw [tiltedEquation, SFinite.scale_scale]
  erw [Real.ENNReal.finite_mul_finite]
  have ratio :=
    Dialect.Region.meaning_quotient tilted.1 untilted.1 tiltedMass untiltedMass massSafe input
  change Safe.Meaning.meaning (Dialect.Region.normalized tilted untilted).1 massSafe input = _ at ratio
  rw [ratio]
  exact congrArg
    (fun factor =>
      SFinite.scale (space result)
        (Real.ENNReal.finite factor,
          Laws.embed .prob (space result) (Safe.Meaning.meaning tilted.2 tiltedSampler input)))
    (Dialect.Region.div_eq_reciprocal_mul _ _).symm

end RePPL.Choir.Region
