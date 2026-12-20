module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Carrier.Stock.Real
public import Probability.Measure.Kernel.Composition.Piecewise
meta import Trust.Claim

/-!
# Kernels of conditioning on safe programs

Binding a source into a score and return weights its kernel by that score.
Conditioning is the probability-source instance. Each law retains the source
and continuation readings it needs. The real Uniform, a Uniform draw returned
through the inclusion into the reals, is restricted Lebesgue volume on the unit
interval.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder.FirstOrderInterpretation

open Probability.Measure Probability.Measure.Real Probability.Real

variable {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty} {e : Carrier.Space.FirstOrderContext Γ}

/-- Binding a source into a score of its draw that returns the draw weights
the source's kernel by the score's density, at any grade of the source. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_score_ret_apply
    {grade : Syntax.Type.Grade} {o : Syntax.FirstOrder τ} {source : Syntax.Core.Code Γ grade τ}
    {likelihood : Syntax.Core.Val (τ :: Γ) (.real .nonneg)}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.bind source (.bind (.score likelihood) (.ret (.var (.tail .head))))))
    (sourceMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o source)
    (k : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons o e)
      o (.bind (.score likelihood) (.ret (.var (.tail .head)))))
    (pure : Syntax.Core.Pure likelihood) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      (sourceMeaning.kernel ρ).withDensity
        (fun sampled => ENNReal.finite (likelihood.eval Carrier.Base.base pure (sampled, ρ))) := by
  have returned : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons Syntax.FirstOrder.unit
        (Carrier.Space.FirstOrderContext.cons o e))
      o (.ret (.var (.tail .head) : Syntax.Core.Val (.unit :: τ :: Γ) τ)) :=
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (Syntax.FirstOrder.total o)
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply o i k ρ).trans ?_
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.bind_apply _ _ setMeasurable, Measure.withDensity_apply _ _ setMeasurable,
    ← lintegral_indicator _ set setMeasurable]
  apply lintegral_congr
  intro sampled
  rw [Kernel.precomp_apply,
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply Syntax.FirstOrder.unit k
      returned (sampled, ρ),
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_score_apply _ pure, Measure.smul_bind,
    Measure.dirac_bind, Kernel.precomp_apply,
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval
      (value := (.var (.tail .head) : Syntax.Core.Val (.unit :: τ :: Γ) τ))
      (Syntax.FirstOrder.total o) returned,
    Measure.smul_apply_measurable _ _ setMeasurable, Measure.dirac_apply _ _ setMeasurable]
  classical
  simp only [phrase_eval, Syntax.Core.Var.get]
  change ENNReal.mul _ (if set sampled then ENNReal.one else ENNReal.zero) = _
  by_cases member : set sampled
  · simp [member, ennrealIndicator, ennrealPiecewise, ENNReal.mul_one]
  · simp [member, ennrealIndicator, ennrealPiecewise, ENNReal.mul_zero]

/-- Conditioning a source weights its kernel by the likelihood's density. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_condition_apply
    {o : Syntax.FirstOrder τ} {source : Syntax.Core.Code Γ .prob τ}
    {likelihood : Syntax.Core.Val (τ :: Γ) (.real .nonneg)}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.condition source likelihood))
    (sourceMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o source)
    (k : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons o e)
      o (.bind (.score likelihood) (.ret (.var (.tail .head)))))
    (pure : Syntax.Core.Pure likelihood) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      (sourceMeaning.kernel ρ).withDensity
        (fun sampled => ENNReal.finite (likelihood.eval Carrier.Base.base pure (sampled, ρ))) :=
  Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_score_ret_apply i sourceMeaning k
    pure ρ

/-- The real Uniform is first order. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.uniformReal
    {o : Syntax.FirstOrder (.real .all)} :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.uniformReal (context := Γ)) :=
  Meaning.Safe.FirstOrder.FirstOrderInterpretation.uniform (o := .real .unitInterval).bind
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret rfl)

/-- The real Uniform is restricted Lebesgue volume on the unit interval. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniformReal_map_apply
    {o : Syntax.FirstOrder (.real .all)}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.uniformReal (context := Γ)))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    (i.kernel ρ).map (Carrier.Stock.Real.refinedInclusion .all).function
        (Carrier.Stock.Real.refinedInclusion .all).measurable = restrictedUnit := by
  have law :=
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval) (i := i)
      (pure := rfl) (k := Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret rfl) (ρ := ρ) (by
        simp only [phrase_eval, Syntax.Core.Var.get, Syntax.Core.UnaryOp.eval]
        change MeasurableMap unitBorel (Carrier.Space.realSpace .all)
          (fun value : UnitInterval => ⟨value.val, True.intro⟩)
        apply Carrier.Space.subtype_measurable
        exact unitInclusion_measurable)
  refine (congrArg
      (fun measure : Measure o.space =>
        measure.map (Carrier.Stock.Real.refinedInclusion .all).function
          (Carrier.Stock.Real.refinedInclusion .all).measurable)
      law).trans
    ?_
  rw [Measure.map_comp, Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply]
  simp only [phrase_eval, Syntax.Core.Var.get, Syntax.Core.UnaryOp.eval]
  exact uniform01_map_unitInclusion

@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniformReal_apply
    {o : Syntax.FirstOrder (.real .all)}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.uniformReal (context := Γ)))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = restrictedUnit.comap (Carrier.Stock.Real.refinedInclusion .all) := by
  rw [← Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniformReal_map_apply i ρ,
    Measure.comap_map]

end RePPL.Ch.HigherOrder.FirstOrderInterpretation
