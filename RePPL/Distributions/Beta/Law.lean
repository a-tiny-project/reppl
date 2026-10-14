import RePPL.Distributions.Beta.Code
import RePPL.Ch.HigherOrder.Reads

/-! # The Beta sampler draws the Beta law

The sampler's kernel is the Dirichlet law at its two shapes, read at lane zero.
That reading is Problib's first coordinate of the Dirichlet law at two lanes,
the Beta law (`Analysis.Dirichlet.law_map_first`), carried to the positive
reals (`beta_kernel_raw`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Beta

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Ch.Semantics
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-- Lane zero of a positive tensor on two lanes. -/
@[reducible] ch def first (first : ℝ>0) (second : ℝ>0) (weights : Dirichlet.Weights 1) ⊢ ℝ>0 :=
  weights[0]

theorem beta_eq : beta = .bind (Dirichlet.code 1 shapes) (.ret first) :=
  rfl

theorem first_measurable (input : Env base [.positive, .positive]) :
    MeasurableMap (FirstOrder.tensor [1 + 1] FirstOrder.positive).space FirstOrder.positive.space
      (fun point => first.eval base rfl (point, input)) :=
  MeasurableMap.comp
    (ValueMeasurable.of_pure
      (FirstOrderContext.cons (FirstOrder.tensor [1 + 1] FirstOrder.positive) betaEnvironment)
      FirstOrder.positive first rfl)
    (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ betaEnvironment.space input))

/-- At every shape pair, every interpretation of the sampler draws the Beta law
there, read on the positive reals. -/
@[trust_claim] theorem beta_kernel_raw (b : FirstOrderInterpretation betaEnvironment .positive beta)
    (second first : base.positive) :
    b.kernel (second, (first, ())) =
      (Analysis.Beta.law first.val second.val).comap Gamma.inclusion := by
  let weights := shapes.eval base rfl ((second, (first, ())) : Env base [.positive, .positive])
  have positive : ∀ lane, lt zero (Dirichlet.lanes weights lane) :=
    fun lane => (weights (lane, ())).property
  rw [Dirichlet.kernel_congr_code beta_eq b,
    FirstOrderInterpretation.kernel_bind_ret (FirstOrder.tensor [1 + 1] FirstOrder.positive) rfl _ _
      (first_measurable _),
    Dirichlet.code_kernel rfl, Dirichlet.kernel_apply]
  refine (Measure.map_comp _ Dirichlet.tensorOf _ Dirichlet.tensorOf_measurable
    (first_measurable _)).trans ?_
  refine (Measure.map_comp _ (fun point : Fin 2 → Carrier => point 0) Dirichlet.clamp
    (Analysis.Dirichlet.first_measurable 1) Dirichlet.clamp_measurable).symm.trans ?_
  rw [Analysis.Dirichlet.law_map_first positive]
  exact Dirichlet.map_clamp (Analysis.Beta.law_comap_map first.property second.property)

/-- The sampler has a meaning. -/
@[trust_claim] theorem beta_interpretable : Interpretable beta :=
  ⟨Dirichlet.code_interpretable rfl, (Interpretable.of_pure (rfl : Pure first) : Interpretable first)⟩

/-- The sampler's meaning at two shapes is the Beta law there. -/
@[trust_claim] theorem beta_law (interpretable : Interpretable beta)
    (input : (HigherOrder.environment [.positive, .positive]).Carrier) :
    interpret beta interpretable input = value input := by
  apply Dirichlet.lawMeasure_injective FirstOrder.positive
  let b : FirstOrderInterpretation betaEnvironment .positive beta := ⟨interpretable⟩
  have read := FirstOrderInterpretation.kernel_apply b
    (HigherOrder.toAtomicEnvironment betaEnvironment input)
  rw [HigherOrder.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [← read]
  have valueRead : HigherOrder.lawMeasure .prob FirstOrder.positive (value input) =
      kernel (HigherOrder.toAtomicEnvironment betaEnvironment input) := by
    refine Eq.trans ?_ (value_toGiry input)
    show (QuasiBorel.Probability.StandardBorel.toGiry _
      (QuasiBorel.Probability.map (HigherOrder.toAtomic FirstOrder.positive) (value input))).val = _
    rw [show HigherOrder.toAtomic FirstOrder.positive = QuasiBorel.Hom.identity _ from
      QuasiBorel.Hom.ext fun _ => rfl, QuasiBorel.Probability.map_id]
    rfl
  rw [valueRead]
  generalize HigherOrder.toAtomicEnvironment betaEnvironment input = point
  obtain ⟨second, first, ⟨⟩⟩ := point
  exact beta_kernel_raw b second first

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- A call's first-order kernel is the Beta law at the call's shapes. A call
`beta first second` substitutes as a Gamma call does, the second shape above
the first. -/
@[trust_claim] theorem beta_kernel {environment : FirstOrderContext context}
    {first second : context ⊢ ℝ>0} (firstPure : Pure first) (secondPure : Pure second)
    (meaning : FirstOrderInterpretation environment .positive
      (beta.subst (Gamma.callSubstitution first second)))
    (input : Env base context) :
    meaning.kernel input =
      kernel (second.eval base secondPure input, (first.eval base firstPure input, ())) := by
  let source : FirstOrderInterpretation betaEnvironment .positive beta := ⟨beta_interpretable⟩
  rw [FirstOrderInterpretation.kernel_subst_apply meaning source
    (Gamma.callSubstitution_pure firstPure secondPure), Gamma.callSubstitution_eval]
  exact beta_kernel_raw source _ _

end Call

end RePPL.Distributions.Beta
