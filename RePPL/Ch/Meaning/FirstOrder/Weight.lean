module

public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Retry.WithinKernel
public import Probability.QuasiBorel.SFinite.Weight
public import Probability.Measure.Integral.Density.Change
meta import Trust.Claim

@[expose] public section

/-!
# Weights at first-order types

`finiteWeight` reads a value of the nonnegative real type as an extended
weight, the form `SFinite.weight` reweights by.

Reweighting a law at a first-order type is the density change of the measure
it stands for (`lawMeasure_weight`): the weight is read on the carrier through
the carrier's embedding.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning

open Probability Probability.QuasiBorel Probability.Measure

namespace Space.Types

/-- A nonnegative real read as an extended weight. -/
noncomputable def finiteWeight : Hom (space (.real .nonneg)) SFinite.weightSpace :=
  Hom.ofMeasurable (Measure.MeasurableMap.comp Probability.Measure.Real.finite_measurable
    (Probability.Measure.MeasurableMap.identity _))

/-- The weight is the value's finite extended real. -/
@[trust_claim] theorem finiteWeight_apply (value : (space (.real .nonneg)).Carrier) :
    finiteWeight value = Real.ENNReal.finite value :=
  rfl

end Space.Types

namespace FirstOrder.Values

/-- Reweighting a first-order law reads as the density change of its measure. -/
@[trust_claim] theorem lawMeasure_weight {ty : Syntax.Type.Ty} (evidence : Syntax.FirstOrder ty)
    (density : Hom (Space.Types.space ty) SFinite.weightSpace)
    (law : SFinite.Law (Space.Types.space ty)) :
    lawMeasure .sfin evidence (SFinite.weight density law) =
      (lawMeasure .sfin evidence law).withDensity
        (fun entry => density (Space.Comparison.ofAtomic evidence entry)) := by
  rw [lawMeasure_eq, lawMeasure_eq]
  change (SFinite.weight density law).val.map _ _ = (law.val.map _ _).withDensity _
  rw [SFinite.weight_val]
  have densityMeasurable : ENNRealMeasurable evidence.space
      (fun entry => density (Space.Comparison.ofAtomic evidence entry)) :=
    ENNRealMeasurable.comp (SFinite.weight_measurable density) (ofAtomic_measurable evidence)
  refine Eq.trans ?_ (Measure.map_withDensity law.val (Space.Comparison.toAtomic evidence)
    (toAtomic_measurable evidence) densityMeasurable)
  refine congrArg (fun measure => Measure.map measure _ _) ?_
  refine congrArg law.val.withDensity (funext fun value => ?_)
  rw [Space.Comparison.ofAtomic_toAtomic]

/-- A Dirac law at a nonnegative real determines the real. -/
@[trust_claim] theorem unit_weight_injective
    {left right : (Space.Types.space (.real .nonneg)).Carrier}
    (same : Space.Monad.Laws.unit .prob (Space.Types.space (.real .nonneg)) left =
      Space.Monad.Laws.unit .prob (Space.Types.space (.real .nonneg)) right) : left = right := by
  have reading : ∀ value : (Space.Types.space (.real .nonneg)).Carrier,
      lawMeasure .prob (.real .nonneg)
          (Space.Monad.Laws.unit .prob (Space.Types.space (.real .nonneg)) value) =
        Measure.dirac (Syntax.FirstOrder.real .nonneg).space
          (Space.Comparison.toAtomic (.real .nonneg) value) := fun value => by
    rw [← lawMeasure_embed, Space.Laws.embed_unit]
    exact Retry.WithinKernel.lawMeasure_unit (.real .nonneg) value
  have measures := (reading left).symm.trans
    ((congrArg (lawMeasure .prob (.real .nonneg)) same).trans (reading right))
  have measurable : ENNRealMeasurable (Syntax.FirstOrder.real .nonneg).space
      (fun entry => Space.Types.finiteWeight (Space.Comparison.ofAtomic (.real .nonneg) entry)) :=
    ENNRealMeasurable.comp (SFinite.weight_measurable Space.Types.finiteWeight)
      (ofAtomic_measurable (.real .nonneg))
  have integrals :
      lintegral (Measure.dirac (Syntax.FirstOrder.real .nonneg).space
          (Space.Comparison.toAtomic (.real .nonneg) left))
        (fun entry => Space.Types.finiteWeight (Space.Comparison.ofAtomic (.real .nonneg) entry)) =
      lintegral (Measure.dirac (Syntax.FirstOrder.real .nonneg).space
          (Space.Comparison.toAtomic (.real .nonneg) right))
        (fun entry => Space.Types.finiteWeight (Space.Comparison.ofAtomic (.real .nonneg) entry)) :=
    congrArg (fun measure => lintegral measure fun entry =>
      Space.Types.finiteWeight (Space.Comparison.ofAtomic (.real .nonneg) entry)) measures
  rw [lintegral_dirac _ _ measurable, lintegral_dirac _ _ measurable,
    Space.Comparison.ofAtomic_toAtomic, Space.Comparison.ofAtomic_toAtomic] at integrals
  exact Real.ENNReal.finite_injective integrals

end FirstOrder.Values

end RePPL.Ch.Meaning
