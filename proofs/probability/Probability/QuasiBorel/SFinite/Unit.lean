module

public import Probability.QuasiBorel.SFinite.Random

set_option autoImplicit false

/-!
# Dirac unit for s-finite quasi-Borel spaces

This module defines the Dirac unit for s-finite quasi-Borel spaces.
It proves that Dirac lifts are represented laws and assemble into a canonical
quasi-Borel morphism, independently of general kernel composition.
-/
namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Measure.Real (Carrier borel)

universe u v w

/-- A deterministic outcome `point` treated as an s-finite distribution, placing
all probability mass `1` on `point` (the Dirac point mass `δ point`).

Constructs a represented `Law space` whose underlying measure is
`Measure.dirac space.toMeasurable point`, corresponding to returning a value in
a probabilistic program with no randomness or reweighting. -/
@[expose] noncomputable def pure (space : Space realSource) (point : space.Carrier) : Law space := by
  let seed := Probability.Real.Construction.Dedekind.zero
  refine ⟨Measure.dirac space.toMeasurable point, ?_⟩
  refine ⟨Presentation.total (fun _ => point) (space.constant point)
    (Measure.dirac borel seed) (Measure.SFinite.ofFinite (Measure.IsFinite.dirac borel seed)), ?_⟩
  rw [Presentation.total_toMeasure]
  exact Measure.map_dirac (fun _ => point) (Space.random_measurable (space.constant point)) seed

/-- Proves that the pure law evaluates to the Dirac measure. -/
@[simp] theorem pure_val (space : Space realSource) (point : space.Carrier) :
    (pure space point).val = Measure.dirac space.toMeasurable point := rfl

/-- Embeds deterministic values into s-finite distributions as a quasi-Borel
morphism sending each `point` to the point mass `pure space point`.

Acts as the monad unit for `SFinite`, turning a value into a probabilistic
computation that returns it with probability `1`. -/
@[expose] noncomputable def unit (space : Space realSource) : Hom space (object space) where
  toFun := pure space
  map_random := by
    intro random accepted
    refine ⟨{
      random := fun seed => Sum.inr (random seed)
      accepted := SumRandom.inr accepted
      kernel := Kernel.deterministic (fun seed => seed) (MeasurableMap.identity borel)
      sfinite := Kernel.IsSFinite.deterministic (fun seed => seed) (MeasurableMap.identity borel)
      law := ?_
    }⟩
    intro seed
    change (Presentation.total random accepted (Measure.dirac borel seed)
      (Measure.SFinite.ofFinite (Measure.IsFinite.dirac borel seed))).toMeasure = _
    rw [Presentation.total_toMeasure]
    exact Measure.map_dirac random (Space.random_measurable accepted) seed

/-- Proves that the transition kernel induced by the unit is the identity kernel. -/
@[simp] theorem toKernel_unit (space : Space realSource) :
    toKernel (unit space) = Kernel.deterministic (fun point => point)
      (MeasurableMap.identity space.toMeasurable) := by
  apply Kernel.ext
  intro point
  rfl

end

end Probability.QuasiBorel.SFinite
