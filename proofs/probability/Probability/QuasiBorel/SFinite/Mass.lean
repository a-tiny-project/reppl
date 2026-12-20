module

public import Probability.QuasiBorel.SFinite.Unit
public import Probability.QuasiBorel.Measurable.Basic

/-!
# S-finite quasi-Borel law mass evaluation

This module formalizes the extended-nonnegative total mass evaluation morphism
on s-finite quasi-Borel laws into the quasi-Borel space `weightSpace` induced by
`ennrealBorel`, satisfying zero mass on zero laws and unit mass on Dirac masses.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Measure.Real (borel)
open Probability.Real (ENNReal)

universe u

/-- The quasi-Borel space of extended nonnegative weights `[0, ∞]` (`ENNReal`),
used for unnormalized masses, likelihood factors, and nonnegative test functions.

Induced via `Space.ofMeasurable borel ennrealBorel`. -/
@[expose, implicit_reducible] def weightSpace : Space realSource := Space.ofMeasurable borel ennrealBorel

theorem weight_measurable {space : Space.{0, u} realSource} (weight : Hom space weightSpace) :
    ENNRealMeasurable space.toMeasurable weight := by
  apply ENNRealMeasurable.of_measurableMap
  apply Space.measurableMap_iff_random.mpr
  intro random accepted
  exact weight.map_random accepted

/-- Evaluates the total mass (marginal likelihood or normalizing constant `Z`) of
an s-finite distribution or conditioned probabilistic program across all
possible outcomes.

Quasi-Borel morphism `Hom (object space) weightSpace` returning
`law.val Set.univ` in `ENNReal`. Equals `1` for normalized probability programs
and `0` for programs with zero weight everywhere. -/
@[expose] noncomputable def mass (space : Space.{0, u} realSource) : Hom (object space) weightSpace where
  toFun := fun law => law.val Set.univ
  map_random := by
    intro random accepted
    exact (ENNRealMeasurable.comp (evaluation_measurable space space.toMeasurable.univ)
      (Space.random_measurable accepted)).measurableMap

@[simp] theorem mass_apply {space : Space.{0, u} realSource} (law : Law space) :
    mass space law = law.val Set.univ := rfl

@[simp] theorem mass_zero (space : Space.{0, u} realSource) :
    mass space (zero space) = ENNReal.zero :=
  Measure.zero_apply Set.univ

/-- A deterministic point law has total mass one. `pure space point` is the
s-finite law concentrated at `point`, and `mass` evaluates its induced measure
on the whole carrier. `ENNReal.one` is one in the extended nonnegative reals.
The result holds for every point of every quasi-Borel space over `realSource`.
-/
@[simp] theorem mass_pure {space : Space.{0, u} realSource} (point : space.Carrier) :
    mass space (pure space point) = ENNReal.one :=
  Measure.dirac_apply_univ space.toMeasurable point

end

end Probability.QuasiBorel.SFinite
