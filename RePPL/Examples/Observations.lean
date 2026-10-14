import RePPL.Ch.Surface
import RePPL.Ch.Semantics.List
import RePPL.Ch.Semantics.Interpretation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Examples.Observations
open Ch
open Problib.Measure

/-- Multiply the likelihoods of a runtime list of Boolean observations. -/
ch def likelihood (observations : List 𝔹) (hit : ℝ≥0) (miss : ℝ≥0) : ℝ≥0 :=
  foldr (fun (observed : 𝔹) => fun (rest : ℝ≥0) =>
    (if observed then hit else miss) * rest) 1 observations

/-- One fixed program accepts observation lists of every finite length. -/
ch def model (observations : List 𝔹) (hit : ℝ≥0) (miss : ℝ≥0) ⊢ Measure Unit := do
  score (likelihood observations hit miss)
  return ()

abbrev Context : Ctx := [.nnreal, .nnreal, .list .bool]

ch def weight (observations : List 𝔹) (hit : ℝ≥0) (miss : ℝ≥0) ⊢ ℝ≥0 :=
  likelihood observations hit miss

/-- Exact evaluation keeps both the input length and likelihoods dynamic. -/
@[trust_claim] theorem weight_eval (base : Base) (observations : List Bool)
    (hit miss : base.nnreal) :
    weight.eval base rfl (miss, hit, observations, ()) =
      observations.foldr (fun observed rest => base.nnrealMul (match observed with | true => hit | false => miss) rest)
        (base.nnrealLiteral 1) := by
  change observations.foldr _ _ = _
  congr 1
  funext observed rest
  cases observed <;> rfl

private def stepBody : (Context, 𝔹, ℝ≥0) ⊢ ℝ≥0 :=
  ch% observations, hit, miss, observed, rest ⊢ (if observed then hit else miss) * rest

private def step : Context ⊢ 𝔹 → ℝ≥0 → ℝ≥0 :=
  ch% observations, hit, miss ⊢ fun (observed : 𝔹) => fun (rest : ℝ≥0) => stepBody

private theorem environment : Semantics.FirstOrderContext Context :=
  ⟨.nnreal, .nnreal, .list .bool, True.intro⟩

private theorem body_measurable : Semantics.ValueMeasurable
    (Semantics.FirstOrderContext.cons .nnreal
      (Semantics.FirstOrderContext.cons .bool environment)) .nnreal stepBody rfl :=
  Semantics.ValueMeasurable.nnrealMul
    (Semantics.ValueMeasurable.ite
      (Semantics.ValueMeasurable.var _ (.tail .head))
      (Semantics.ValueMeasurable.var _ (.tail (.tail (.tail .head))))
      (Semantics.ValueMeasurable.var _ (.tail (.tail .head))))
    (Semantics.ValueMeasurable.var _ .head)

/-- The actual source likelihood is jointly measurable in observations and weights. -/
@[trust_claim] theorem weight_measurable : Semantics.ValueMeasurable environment .nnreal weight rfl := by
  change Semantics.ValueMeasurable environment .nnreal
    (.listFold step (.nnrat 1) (.var (.tail (.tail .head)))) rfl
  apply Semantics.ValueMeasurable.listFold (stepPure := rfl)
  · exact MeasurableMap.comp body_measurable
      (Space.pair_measurable
        (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))
        (Space.pair_measurable (Space.first_measurable _ _)
          (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))))
  · exact Semantics.ValueMeasurable.nnrat environment 1
  · exact Semantics.ValueMeasurable.var environment (.tail (.tail .head))

/-- The scored model has a checked continuous interpretation for every finite
observation list and every pair of finite nonnegative likelihoods. -/
@[trust_claim] noncomputable def interpretation : Semantics.Interpretation environment .unit model :=
  (Semantics.Interpretation.score weight weight_measurable).bind
    (Semantics.Interpretation.ret .unit (Semantics.ValueMeasurable.unit _))

end RePPL.Examples.Observations
