module
public import RePPL.Distributions.Gamma.Law
public import RePPL.Distributions.Dirichlet.Law
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Ch.Meaning.Measurable.Evidence

public import RePPL.Distributions.Beta.Code
public import RePPL.Ch.Meaning.FirstOrder.Reads

@[expose] public section

/-! # The Gamma ratio draws the Beta law

The Gamma ratio's kernel is the Dirichlet law at its two shapes, read at lane zero.
That reading is Probability's first coordinate of the Dirichlet law at two lanes,
the Beta law (`Analysis.Dirichlet.law_map_first`), carried to the positive
reals (`gammaRatio_kernel_raw`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Beta.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- Lane zero of a positive tensor on two lanes. -/
@[reducible] ch def first (first : ℝ>0) (second : ℝ>0) (weights : Dirichlet.Code.Weights 1) ⊢ ℝ>0 :=
  weights[0]

theorem gammaRatio_eq :
    Code.gammaRatio = .bind (Dirichlet.Code.code 1 Code.shapes) (.ret first) := rfl

theorem first_measurable (input : Env base [.real .positive, .real .positive]) :
    MeasurableMap (FirstOrder.tensor [1 + 1] (FirstOrder.real .positive)).space
      (FirstOrder.real .positive).space (fun point => first.eval base rfl (point, input)) :=
  MeasurableMap.comp
    (Measurable.Evidence.valueMeasurable
      (FirstOrderContext.cons (FirstOrder.tensor [1 + 1] (FirstOrder.real .positive))
        Code.betaEnvironment)
      (FirstOrder.real .positive) first rfl)
    (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ Code.betaEnvironment.space input))

/-- At every shape pair, every interpretation of the sampler draws the Beta law
there, read on the positive reals. -/
@[trust_claim] theorem gammaRatio_kernel_raw
    (b : Safe.FirstOrder.FirstOrderInterpretation Code.betaEnvironment (.real .positive)
      Code.gammaRatio)
    (second first : base.Refined .positive) :
    b.kernel (second, (first, ())) =
      (Analysis.Beta.law first.val second.val).comap Gamma.Code.inclusion := by
  let weights :=
    Code.shapes.eval base rfl ((second, (first, ())) : Env base [.real .positive, .real .positive])
  have positive : ∀ lane, lt zero (Dirichlet.Code.lanes weights lane) := fun lane =>
    (weights (lane, ())).property
  rw [Dirichlet.Law.kernel_congr_code gammaRatio_eq b,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret
      (FirstOrder.tensor [1 + 1] (FirstOrder.real .positive)) rfl _
      (Safe.FirstOrder.FirstOrderInterpretation.ret rfl) _ (first_measurable _),
    Dirichlet.Law.code_kernel rfl, Dirichlet.Code.kernel_apply]
  refine (Measure.map_comp _ Dirichlet.Code.tensorOf _ Dirichlet.Code.tensorOf_measurable
      (first_measurable _)).trans
    ?_
  simp only [Law.first, phrase_eval, Var.get]
  refine (Measure.map_comp _ (fun point : Fin 2 → Carrier => point 0) Dirichlet.Code.clamp
      (Analysis.Dirichlet.first_measurable 1) Dirichlet.Code.clamp_measurable).symm.trans
    ?_
  rw [Analysis.Dirichlet.law_map_first positive]
  simp only [weights, Code.shapes, Dirichlet.Code.lane, Dirichlet.Code.lanes, phrase_eval, Var.get]
  exact Dirichlet.Law.map_clamp (Analysis.Beta.law_comap_map first.property second.property)

/-- The sampler has a meaning. -/
@[trust_claim] theorem gammaRatio_safe : Safe Code.gammaRatio Set.univ :=
  Safe.Meaning.bind_safe _ _ (Dirichlet.Law.code_safe rfl)
    (Safe.ret (Safe.of_pure (rfl : Pure first) _))

/-- The sampler's meaning at two shapes is the Beta law there. -/
@[trust_claim] theorem gammaRatio_law (safe : Safe Code.gammaRatio Set.univ)
    (input : (Space.Types.environment [.real .positive, .real .positive]).Carrier) :
    Safe.Meaning.meaning Code.gammaRatio safe input = Code.value input := by
  apply FirstOrder.Values.lawMeasure_injective .prob (FirstOrder.real .positive)
  let b : Safe.FirstOrder.FirstOrderInterpretation Code.betaEnvironment (.real .positive)
      Code.gammaRatio := ⟨safe⟩
  have read := Safe.FirstOrder.FirstOrderInterpretation.kernel_apply b
    (FirstOrder.Values.toAtomicEnvironment Code.betaEnvironment input)
  rw [FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [← read]
  have valueRead : FirstOrder.Values.lawMeasure .prob (FirstOrder.real .positive)
        (Code.value input) =
      Code.kernel (FirstOrder.Values.toAtomicEnvironment Code.betaEnvironment input) := by
    refine Eq.trans ?_ (Code.value_toGiry input)
    show (QuasiBorel.Probability.StandardBorel.toGiry _
        (QuasiBorel.Probability.map (Space.Comparison.toAtomic (FirstOrder.real .positive))
          (Code.value input))).val = _
    rw [show Space.Comparison.toAtomic (FirstOrder.real .positive) = QuasiBorel.Hom.identity _
        from QuasiBorel.Hom.ext fun _ => rfl,
      QuasiBorel.Probability.map_id]
    rfl
  rw [valueRead]
  generalize FirstOrder.Values.toAtomicEnvironment Code.betaEnvironment input = point
  obtain ⟨second, first, ⟨⟩⟩ := point
  exact gammaRatio_kernel_raw b second first

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- A call's first-order kernel is the Beta law at the call's shapes. A call
`gammaRatio first second` substitutes as a Gamma call does, the second shape above
the first. -/
@[trust_claim] theorem gammaRatio_kernel {environment : FirstOrderContext context}
    {first second : context ⊢ ℝ>0} (firstPure : Pure first) (secondPure : Pure second)
    (meaning : Safe.FirstOrder.FirstOrderInterpretation environment (.real .positive)
      (Code.gammaRatio.subst (Gamma.Law.callSubstitution first second)))
    (input : Env base context) :
    meaning.kernel input =
      Code.kernel (second.eval base secondPure input, (first.eval base firstPure input, ())) := by
  let source : Safe.FirstOrder.FirstOrderInterpretation Code.betaEnvironment (.real .positive)
      Code.gammaRatio := ⟨gammaRatio_safe⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply meaning source
      (Gamma.Law.callSubstitution_pure firstPure secondPure) (fun boundVar =>
        Safe.of_pure (Gamma.Law.callSubstitution_pure firstPure secondPure boundVar) Set.univ),
    Gamma.Law.callSubstitution_eval]
  exact gammaRatio_kernel_raw source _ _

end Call

end RePPL.Distributions.Beta.Law
