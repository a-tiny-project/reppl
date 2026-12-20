module

public import Probability.QuasiBorel.SFinite.Hastings
public import Probability.QuasiBorel.SFinite.Product

set_option autoImplicit false

/-!
# A symmetric accepted flux, from densities

`acceptReject_reversible` asks that a law's accepted flux be symmetric.
Densities against one reference law give that. When the law is the reference
weighted by a target density, and the proposal at each state is the reference
weighted by a proposal density there, their joint law is the reference's
product with itself weighted by the flux density (`joint_density`). An
acceptance whose product with the flux density is symmetric then makes the
accepted flux symmetric (`symmetric_of_density`), because the product of a
law with itself is.

The reference is any s-finite quasi-Borel law, on any quasi-Borel space.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u

variable {space : Space.{0, u} realSource}

/-- The flux density of a target density and a proposal density: at a pair,
the proposal's density times the target's at the first state. -/
@[expose] noncomputable def fluxDensity (target : Hom space weightSpace)
    (density : Hom (Space.product space space) weightSpace) :
    Hom (Space.product space space) weightSpace :=
  Hom.comp weightMul (Space.pair density (Hom.comp target (Space.first space space)))

/-- A weighted reference's joint law with a proposal that has a density is the
reference's product with itself, weighted by the flux density. -/
theorem joint_density (reference : Law space) (target : Hom space weightSpace)
    (density : Hom (Space.product space space) weightSpace)
    (proposal : Hom space (object space))
    (represents : ∀ point, proposal point =
      weight (Hom.comp density (Space.pairLeft space space point)) reference) :
    joint (weight target reference) proposal =
      weight (fluxDensity target density) (product space space (reference, reference)) := by
  unfold joint
  rw [bind_weight, product_apply, weight_bind]
  refine bind_congr rfl fun point => ?_
  change scale (Space.product space space)
      (target point, map (Space.pairLeft space space point) (proposal point)) =
    weight (fluxDensity target density) (map (Space.pairLeft space space point) reference)
  rw [represents,
    ← weight_natural (Space.pairLeft space space point) (fluxDensity target density) reference,
    ← scale_natural, ← weight_const, weight_weight]
  rfl

/-- An acceptance whose product with the flux density is symmetric makes the
accepted flux symmetric. -/
theorem symmetric_of_density (reference : Law space) (target : Hom space weightSpace)
    (density : Hom (Space.product space space) weightSpace)
    (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace)
    (represents : ∀ point, proposal point =
      weight (Hom.comp density (Space.pairLeft space space point)) reference)
    (balanced : ∀ first second,
      ENNReal.mul (fluxDensity target density (first, second)) (accept (first, second)) =
        ENNReal.mul (fluxDensity target density (second, first)) (accept (second, first))) :
    map (Space.swap space space) (weight accept (joint (weight target reference) proposal)) =
      weight accept (joint (weight target reference) proposal) := by
  rw [joint_density reference target density proposal represents, weight_weight]
  have symmetric : Hom.comp weightMul (Space.pair (fluxDensity target density) accept) =
      Hom.comp (Hom.comp weightMul (Space.pair (fluxDensity target density) accept))
        (Space.swap space space) := by
    apply Hom.ext
    intro pair
    exact balanced pair.1 pair.2
  conv => lhs; rw [symmetric]
  rw [weight_natural, product_swap]

end

end Probability.QuasiBorel.SFinite
