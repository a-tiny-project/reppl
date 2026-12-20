module

public import Probability.Inference.MetropolisHastings.Law

set_option autoImplicit false

/-!
# The involutive step on quasi-Borel laws

An involutive step from a state `x` draws an auxiliary value `v`, maps the
pair through an involution `φ`, and moves the state to the image's first
coordinate with an acceptance of the pair and its image. It is
Metropolis–Hastings on the extended space whose proposal is the image's
Dirac law, keeping the state (`involutiveStep`).

Its invariance is a change of variables. When the extended law, the target
beside the auxiliary draw, is a reference weighted by a density, the reference
is preserved by `φ`, and the acceptance balances the density across `φ`, the
accepted flux of the deterministic proposal is symmetric
(`symmetric_of_involution`). Metropolis–Hastings then leaves the extended law
invariant, and its first marginal is the target (`involutive_invariant`).

Every space is any quasi-Borel space and every law any s-finite law: the
argument uses only weighting, pushforward and binding, so no standard Borel
carrier enters. A Jacobian, where one applies, lives in the density.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v

/-- The proposal that moves a point to its image, deterministically. -/
@[expose] noncomputable def deterministic {space : Space.{0, u} realSource}
    (function : Hom space space) : Hom space (object space) :=
  Hom.comp (unit space) function

/-- The joint law of a law and a deterministic proposal is the law pushed
along the graph. -/
theorem joint_deterministic {space : Space.{0, u} realSource} (law : Law space)
    (function : Hom space space) :
    joint law (deterministic function) =
      map (Space.pair (Hom.identity space) function) law :=
  bind_congr rfl fun point => strength_pure point (function point)

/-- A deterministic proposal has mass one at every point. -/
theorem deterministic_markov {space : Space.{0, u} realSource} (function : Hom space space)
    (point : space.Carrier) : Measure.IsProbability (deterministic function point).val :=
  Measure.IsProbability.dirac _ _

/-- Metropolis–Hastings with a deterministic proposal puts the acceptance of
the image on the image and the rest on the point. -/
theorem metropolisHastings_deterministic_val {space : Space.{0, u} realSource}
    (function : Hom space space) (accept : Hom (Space.product space space) weightSpace)
    (point : space.Carrier) {set : Set space.Carrier}
    (measurable : space.toMeasurable.Measurable set) :
    (metropolisHastings (deterministic function) accept point).val set =
      ENNReal.add
        (ENNReal.mul (accept (point, function point))
          (ennrealIndicator set (fun _ => ENNReal.one) (function point)))
        (ENNReal.mul (ENNReal.sub ENNReal.one (accept (point, function point)))
          (ennrealIndicator set (fun _ => ENNReal.one) point)) := by
  have indicatorMeasurable : ENNRealMeasurable space.toMeasurable
      (ennrealIndicator set fun _ => ENNReal.one) :=
    ENNRealMeasurable.indicator @measurable (ENNRealMeasurable.constant _ ENNReal.one)
  have acceptMeasurable : ENNRealMeasurable space.toMeasurable
      (fun next => accept (point, next)) :=
    weight_measurable (Hom.comp accept (Space.pairLeft space space point))
  rw [apply_eq_lintegral_indicator _ @measurable, metropolisHastings,
    lintegral_acceptReject _ _ _ _ indicatorMeasurable, rejectedMass_apply]
  change ENNReal.add (lintegral (Measure.dirac space.toMeasurable (function point)) _)
      (ENNReal.mul (lintegral (Measure.dirac space.toMeasurable (function point)) _) _) = _
  rw [lintegral_dirac _ _ (ENNRealMeasurable.mul acceptMeasurable indicatorMeasurable),
    lintegral_dirac _ _
      (ENNRealMeasurable.sub (ENNRealMeasurable.constant _ ENNReal.one) acceptMeasurable)]

/-- Metropolis–Hastings with a deterministic proposal, accepted at a point,
moves the point to its image. -/
theorem metropolisHastings_deterministic_accepted {space : Space.{0, u} realSource}
    (function : Hom space space) (accept : Hom (Space.product space space) weightSpace)
    (point : space.Carrier) (accepted : accept (point, function point) = ENNReal.one) :
    metropolisHastings (deterministic function) accept point = deterministic function point := by
  apply Law.ext
  apply Measure.ext
  intro set measurable
  rw [metropolisHastings_deterministic_val function accept point measurable, accepted,
    ENNReal.one_mul, ENNReal.sub_self, ENNReal.zero_mul, ENNReal.add_zero]
  change _ = (Measure.dirac space.toMeasurable (function point)) set
  rw [Measure.dirac_apply _ _ @measurable]
  by_cases member : set (function point)
  · rw [ennrealIndicator_of_mem member, ite_eq_left member]
  · rw [ennrealIndicator_of_not_mem member, ite_eq_right member]

/-- The accepted flux of an involution's deterministic proposal is symmetric
for a reference weighted by a density, when the involution preserves the
reference and the acceptance balances the density across it. -/
theorem symmetric_of_involution {space : Space.{0, u} realSource} (reference : Law space)
    (density : Hom space weightSpace) (involution : Hom space space)
    (involutive : ∀ point, involution (involution point) = point)
    (preserves : map involution reference = reference)
    (accept : Hom (Space.product space space) weightSpace)
    (balanced : ∀ point,
      ENNReal.mul (density point) (accept (point, involution point)) =
        ENNReal.mul (density (involution point)) (accept (involution point, point))) :
    map (Space.swap space space)
        (weight accept (joint (weight density reference) (deterministic involution))) =
      weight accept (joint (weight density reference) (deterministic involution)) := by
  let graph := Space.pair (Hom.identity space) involution
  let accepted := Hom.comp weightMul (Space.pair density (Hom.comp accept graph))
  have swapped : Hom.comp (Space.swap space space) graph = Hom.comp graph involution :=
    Hom.ext fun point => Prod.ext rfl (involutive point).symm
  have twice : accepted = Hom.comp (Hom.comp accepted involution) involution :=
    Hom.ext fun point => by
      change accepted point = accepted (involution (involution point))
      rw [involutive point]
  have fixed : Hom.comp accepted involution = accepted :=
    Hom.ext fun point => by
      change ENNReal.mul (density (involution point))
          (accept (involution point, involution (involution point))) =
        ENNReal.mul (density point) (accept (point, involution point))
      rw [involutive point]
      exact (balanced point).symm
  rw [joint_deterministic, ← weight_natural graph accept, weight_weight]
  change map (Space.swap space space) (map graph (weight accepted reference)) =
    map graph (weight accepted reference)
  have swapComposed : map (Space.swap space space) (map graph (weight accepted reference)) =
      map (Hom.comp (Space.swap space space) graph) (weight accepted reference) := by
    rw [map_comp]
    rfl
  have graphComposed : map (Hom.comp graph involution) (weight accepted reference) =
      map graph (map involution (weight accepted reference)) := by
    rw [map_comp]
    rfl
  rw [swapComposed, swapped, graphComposed]
  conv => lhs; rw [twice]
  rw [weight_natural, preserves, fixed]

variable {state : Space.{0, u} realSource} {auxiliary : Space.{0, v} realSource}

/-- The extended law of a state law and an auxiliary kernel: a state, beside
an auxiliary draw there. -/
@[expose] noncomputable def extended (auxiliaryKernel : Hom state (object auxiliary)) :
    Hom state (object (Space.product state auxiliary)) :=
  Hom.comp (strength state auxiliary) (Space.pair (Hom.identity state) auxiliaryKernel)

/-- A weighted reference's extended law with an auxiliary kernel that has a
density is the product of the references, weighted by the extended density:
the auxiliary density times the target's at the state. -/
theorem extended_density (reference : Law state) (auxiliaryReference : Law auxiliary)
    (target : Hom state weightSpace) (density : Hom (Space.product state auxiliary) weightSpace)
    (auxiliaryKernel : Hom state (object auxiliary))
    (represents : ∀ point, auxiliaryKernel point =
      weight (Hom.comp density (Space.pairLeft state auxiliary point)) auxiliaryReference) :
    bind (weight target reference) (extended auxiliaryKernel) =
      weight (Hom.comp weightMul (Space.pair density (Hom.comp target (Space.first state auxiliary))))
        (product state auxiliary (reference, auxiliaryReference)) := by
  rw [bind_weight, product_apply, weight_bind]
  refine bind_congr rfl fun point => ?_
  change scale (Space.product state auxiliary)
      (target point, map (Space.pairLeft state auxiliary point) (auxiliaryKernel point)) =
    weight (Hom.comp weightMul (Space.pair density (Hom.comp target (Space.first state auxiliary))))
      (map (Space.pairLeft state auxiliary point) auxiliaryReference)
  rw [represents, ← weight_natural (Space.pairLeft state auxiliary point), ← scale_natural,
    ← weight_const, weight_weight]
  rfl

/-- The involutive step: draw the auxiliary value, take Metropolis–Hastings on
the extended space with the involution's deterministic proposal, and keep the
state. -/
@[expose] noncomputable def involutiveStep (auxiliaryKernel : Hom state (object auxiliary))
    (involution : Hom (Space.product state auxiliary) (Space.product state auxiliary))
    (accept : Hom (Space.product (Space.product state auxiliary) (Space.product state auxiliary))
      weightSpace) :
    Hom state (object state) :=
  Hom.comp (map (Space.first state auxiliary))
    (Hom.comp (extend (metropolisHastings (deterministic involution) accept))
      (extended auxiliaryKernel))

theorem involutiveStep_apply (auxiliaryKernel : Hom state (object auxiliary))
    (involution : Hom (Space.product state auxiliary) (Space.product state auxiliary))
    (accept : Hom (Space.product (Space.product state auxiliary) (Space.product state auxiliary))
      weightSpace) (point : state.Carrier) :
    involutiveStep auxiliaryKernel involution accept point =
      map (Space.first state auxiliary)
        (bind (strength state auxiliary (point, auxiliaryKernel point))
          (metropolisHastings (deterministic involution) accept)) :=
  rfl

/-- An involutive step accepted at every pair from a point moves the point to
the image's state: the auxiliary law pushed along the involution beside the
point, then the first coordinate. -/
theorem involutiveStep_accepted (auxiliaryKernel : Hom state (object auxiliary))
    (involution : Hom (Space.product state auxiliary) (Space.product state auxiliary))
    (accept : Hom (Space.product (Space.product state auxiliary) (Space.product state auxiliary))
      weightSpace) (point : state.Carrier)
    (accepted : ∀ drawn, accept ((point, drawn), involution (point, drawn)) = ENNReal.one) :
    involutiveStep auxiliaryKernel involution accept point =
      map (Hom.comp (Space.first state auxiliary)
        (Hom.comp involution (Space.pairLeft state auxiliary point))) (auxiliaryKernel point) := by
  have strengthMap : strength state auxiliary (point, auxiliaryKernel point) =
      map (Space.pairLeft state auxiliary point) (auxiliaryKernel point) :=
    Law.ext (by rw [strength_val, map_val])
  rw [involutiveStep_apply, strengthMap, bind_map,
    bind_congr (right := Hom.comp (deterministic involution) (Space.pairLeft state auxiliary point))
      rfl fun drawn => metropolisHastings_deterministic_accepted involution accept
        (point, drawn) (accepted drawn)]
  change map (Space.first state auxiliary)
      (map (Hom.comp involution (Space.pairLeft state auxiliary point)) (auxiliaryKernel point)) = _
  simp only [map_comp]
  rfl

/-- INVOLUTIVE INVARIANCE. A target is invariant under the involutive step
when its extended law is a reference weighted by a density, the involution
preserves the reference, and the acceptance, at most one, balances the
density across the involution. -/
theorem involutive_invariant (target : Law state) (auxiliaryKernel : Hom state (object auxiliary))
    (involution : Hom (Space.product state auxiliary) (Space.product state auxiliary))
    (accept : Hom (Space.product (Space.product state auxiliary) (Space.product state auxiliary))
      weightSpace)
    (reference : Law (Space.product state auxiliary))
    (density : Hom (Space.product state auxiliary) weightSpace)
    (represents : bind target (extended auxiliaryKernel) = weight density reference)
    (involutive : ∀ point, involution (involution point) = point)
    (preserves : map involution reference = reference)
    (balanced : ∀ point,
      ENNReal.mul (density point) (accept (point, involution point)) =
        ENNReal.mul (density (involution point)) (accept (involution point, point)))
    (markov : ∀ point, Measure.IsProbability (auxiliaryKernel point).val)
    (bounded : ∀ pair, ENNReal.le (accept pair) ENNReal.one) :
    bind target (involutiveStep auxiliaryKernel involution accept) = target := by
  have invariant : bind (weight density reference)
      (metropolisHastings (deterministic involution) accept) = weight density reference :=
    metropolisHastings_invariant _ _ accept
      (symmetric_of_involution reference density involution involutive preserves accept balanced)
      (deterministic_markov involution) bounded
  have marginal : map (Space.first state auxiliary) (bind target (extended auxiliaryKernel)) =
      target := by
    rw [map_bind]
    exact (bind_congr rfl fun point =>
      strength_first point (auxiliaryKernel point) (markov point)).trans (bind_unit target)
  calc bind target (involutiveStep auxiliaryKernel involution accept)
      = map (Space.first state auxiliary)
          (bind (bind target (extended auxiliaryKernel))
            (metropolisHastings (deterministic involution) accept)) := by
        rw [bind_assoc, map_bind]
        rfl
    _ = target := by rw [represents, invariant, ← represents, marginal]

end

end Probability.QuasiBorel.SFinite
