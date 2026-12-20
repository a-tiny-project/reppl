module

public import RePPL.Choir.Law.Region.Closure
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open Probability Probability.QuasiBorel

/-- A built sampler reconstructs its region's law by scaling with the built
finite mass, on every caller region where the original source is safe. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.sample_answer {context : Ctx} {result : Ty}
    (region : Code context .sfin result) (sampler : Code context .prob result)
    (found : Dialect.Region.sample region = some sampler) (scope : Region context)
    (sourceSafe : Safe region scope) :
    ∃ (weight : Val context (.real .nonneg)) (weightSafe : Safe weight scope) (samplerSafe : Safe sampler scope),
      Dialect.Region.mass region = some weight ∧
        ∀ input : scope.space.Carrier,
          meaningOn region scope sourceSafe input =
            SFinite.scale (Space.Types.space result)
              (Real.ENNReal.finite (meaningOn weight scope weightSafe input),
                Laws.embed .prob (Space.Types.space result)
                  (meaningOn sampler scope samplerSafe input)) := by
  obtain ⟨built, builtFound, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨weightSafe, samplerSafe, equation⟩ :=
    Dialect.Region.build_answers region Dialect.Region.one built builtFound scope sourceSafe ((Safe.literal _ _))
  refine ⟨built.1, weightSafe, samplerSafe, ?_, fun input => ?_⟩
  · exact congrArg (Option.map Prod.fst) builtFound
  · have whole := equation input
    have constant : Dialect.Region.densityAt (Dialect.Region.one (context := result :: context))
          scope ((Safe.literal _ _)) input =
        Hom.constant (Space.Types.space result) SFinite.weightSpace Real.ENNReal.one :=
      Dialect.Region.densityAt_one (result := result) scope ((Safe.literal _ _)) input
    rw [constant, SFinite.weight_one] at whole
    exact whole

/-- Reading reconstruction as measures retains every zero-mass case. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.sample_measure {context : Ctx}
    {result : Ty} (region : Code context .sfin result) (sampler : Code context .prob result)
    (found : Dialect.Region.sample region = some sampler) (scope : Region context)
    (sourceSafe : Safe region scope) :
    ∃ (weight : Val context (.real .nonneg)) (weightSafe : Safe weight scope) (samplerSafe : Safe sampler scope),
      Dialect.Region.mass region = some weight ∧
        ∀ input : scope.space.Carrier,
          (meaningOn region scope sourceSafe input).val =
            Measure.Measure.smul (Real.ENNReal.finite (meaningOn weight scope weightSafe input))
              (meaningOn sampler scope samplerSafe input).val.val := by
  obtain ⟨weight, weightSafe, samplerSafe, foundMass, equation⟩ :=
    Dialect.Region.sample_answer region sampler found scope sourceSafe
  refine ⟨weight, weightSafe, samplerSafe, foundMass, fun input => ?_⟩
  exact (congrArg Subtype.val (equation input)).trans (SFinite.scale_val _ _)

/-- On the finite positive-mass part of a caller region, the sampler is the
normalized law held by the total normalizer's `ok` outcome. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.sample_normalize_at {context : Ctx}
    {result : Ty} {region : Code context .sfin result} {sampler : Code context .prob result}
    (found : Dialect.Region.sample region = some sampler) (scope : Region context)
    (sourceSafe : Safe region scope) (samplerSafe : Safe sampler scope)
    (input : scope.space.Carrier)
    (ready : Measure.Measure.IsNormalizable (meaningOn region scope sourceSafe input).val) :
    (meaningOn sampler scope samplerSafe input).val.val =
      Measure.Measure.normalize (meaningOn region scope sourceSafe input).val ready := by
  obtain ⟨weight, weightSafe, _, _, equation⟩ := Dialect.Region.sample_measure region sampler found scope sourceSafe
  have whole := equation input
  have total : (meaningOn region scope sourceSafe input).val Measure.Set.univ =
      Real.ENNReal.finite (meaningOn weight scope weightSafe input) := by
    rw [whole,
      Measure.Measure.smul_apply_measurable _ _
        (by exact (Space.Types.space result).toMeasurable.univ),
      (meaningOn sampler scope samplerSafe input).val.property.univ_eq_one, Real.ENNReal.mul_one]
  refine (Measure.Measure.normalize_eq_of_smul_eq _ ready _ ?_).symm
  rw [total]
  exact whole.symm

/-- The total normalizer has no infinite-mass branch at a successfully built
region. This follows from finite reconstruction, without a positivity premise. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.sample_total_finite {context : Ctx}
    {result : Ty} {region : Code context .sfin result} {sampler : Code context .prob result}
    (found : Dialect.Region.sample region = some sampler) (scope : Region context)
    (sourceSafe : Safe region scope) (input : scope.space.Carrier) :
    Real.ENNReal.Finite ((meaningOn region scope sourceSafe input).val Measure.Set.univ) := by
  obtain ⟨weight, weightSafe, samplerSafe, _, equation⟩ := Dialect.Region.sample_measure region sampler found scope sourceSafe
  rw [equation input,
    Measure.Measure.smul_apply_measurable _ _
      (by exact (Space.Types.space result).toMeasurable.univ),
    (meaningOn sampler scope samplerSafe input).val.property.univ_eq_one, Real.ENNReal.mul_one]
  trivial

/-- A successfully built region's total normalizer selects the user's
zero-mass arm exactly at zero mass, and otherwise holds the built sampler.
The finite reconstruction excludes the infinite-mass arm. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.sample_classification {context : Ctx}
    {result : Ty} {region : Code context .sfin result} {sampler : Code context .prob result}
    (found : Dialect.Region.sample region = some sampler) (scope : Region context)
    (sourceSafe : Safe region scope) :
    ∃ (weight : Val context (.real .nonneg)) (weightSafe : Safe weight scope) (samplerSafe : Safe sampler scope),
      Dialect.Region.mass region = some weight ∧
        ∀ input : scope.space.Carrier,
          SFinite.normalizeTotal (meaningOn region scope sourceSafe) input =
            @_root_.ite _ (meaningOn weight scope weightSafe input = Real.NNReal.zero)
              (Classical.propDecidable _) (Sum.inr (Sum.inl ()))
              (Sum.inl (meaningOn sampler scope samplerSafe input)) := by
  classical
  obtain ⟨weight, weightSafe, samplerSafe, foundMass, equation⟩ :=
    Dialect.Region.sample_measure region sampler found scope sourceSafe
  refine ⟨weight, weightSafe, samplerSafe, foundMass, fun input => ?_⟩
  have total : (meaningOn region scope sourceSafe input).val Measure.Set.univ =
      Real.ENNReal.finite (meaningOn weight scope weightSafe input) := by
    rw [equation input,
      Measure.Measure.smul_apply_measurable _ _ (by exact (Space.Types.space result).toMeasurable.univ),
      (meaningOn sampler scope samplerSafe input).val.property.univ_eq_one, Real.ENNReal.mul_one]
  by_cases zero : meaningOn weight scope weightSafe input = Real.NNReal.zero
  · rw [ite_eq_left zero]
    exact SFinite.normalizeTotal_zero _ input (by rw [total, zero]; rfl)
  · rw [ite_eq_right zero]
    have ready : Measure.Measure.IsNormalizable (meaningOn region scope sourceSafe input).val := by
      refine ⟨⟨by rw [total]; trivial⟩, ?_⟩
      intro massZero
      exact zero (Real.ENNReal.finite_injective (total.symm.trans massZero))
    obtain ⟨law, answer, normalized⟩ :=
      SFinite.normalizeTotal_normalizable (meaningOn region scope sourceSafe) input ready
    rw [answer]
    apply congrArg Sum.inl
    apply Probability.Law.ext
    apply Subtype.ext
    exact normalized.trans (Dialect.Region.sample_normalize_at found scope sourceSafe samplerSafe input ready).symm

end RePPL.Choir.Region
