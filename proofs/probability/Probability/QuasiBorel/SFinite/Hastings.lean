module

public import Probability.QuasiBorel.SFinite.Counting
public import Probability.QuasiBorel.SFinite.Reversible
public import Probability.QuasiBorel.SFinite.Weight

set_option autoImplicit false

/-!
# Accept-reject kernels on quasi-Borel laws

An accept-reject kernel proposes a successor, moves to it with the weight an
acceptance gives the pair, and stays where it is with a weight of its own
(`acceptReject`). It is the sum of the accepted move (`move`) and the stay
(`stay`).

A stay is reversible for every law (`stay_reversible`), and reversibility
passes to countable sums of kernels (`reversible_sum`). So an accept-reject
kernel is reversible for a law as soon as the accepted flux, the joint law
of a state and its proposed successor weighted by the acceptance, is
symmetric (`acceptReject_reversible`). This is the Hastings argument as an
equation of laws. It names no density and no reference measure: those are
one way to show the flux symmetric.

The stay's weight is a parameter. The kernel has mass one when that weight is
the mass the acceptance leaves, which `acceptReject_invariant` takes as a
premise.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space

universe u

variable {space : Space.{0, u} realSource}

/-- The joint law with a countable sum of kernels is the sum of the joint
laws. -/
theorem joint_sum (law : Law space) (kernels : Nat → Hom space (object space)) :
    joint law (sum kernels) = Law.sum (fun index => joint law (kernels index)) := by
  have graph : Hom.comp (strength space space) (Space.pair (Hom.identity space) (sum kernels)) =
      sum (fun index =>
        Hom.comp (strength space space) (Space.pair (Hom.identity space) (kernels index))) := by
    apply Hom.ext
    intro point
    exact map_sum (Space.pairLeft space space point) (fun index => kernels index point)
  unfold joint
  rw [graph]
  exact congrArg
    (fun extended : Hom (object space) (object (Space.product space space)) => extended law)
    (extend_sum _)

/-- A countable sum of kernels reversible for a law is reversible for it. -/
theorem reversible_sum {law : Law space} {kernels : Nat → Hom space (object space)}
    (reversible : ∀ index, Reversible law (kernels index)) : Reversible law (sum kernels) := by
  unfold Reversible
  rw [joint_sum, map_sum]
  exact congrArg Law.sum (funext reversible)

/-- The kernel with no mass is reversible for every law. -/
theorem zero_reversible (law : Law space) :
    Reversible law (Hom.constant space (object space) (zero space)) := by
  unfold Reversible joint
  rw [map_bind]
  refine bind_congr rfl fun point => ?_
  change map (Space.swap space space) (strength space space (point, zero space)) =
    strength space space (point, zero space)
  rw [strength_zero, map_zero]

/-- The kernel that stays at a state, with a weight there. -/
@[expose] noncomputable def stay (weight : Hom space weightSpace) : Hom space (object space) :=
  Hom.comp (weightedPoint space) (Space.pair weight (Hom.identity space))

/-- A state beside a stay there is the weighted diagonal point. -/
theorem strength_stay (weight : Hom space weightSpace) (point : space.Carrier) :
    strength space space (point, stay weight point) =
      scale (Space.product space space)
        (weight point, pure (Space.product space space) (point, point)) := by
  change map (Space.pairLeft space space point) (scale space (weight point, pure space point)) = _
  rw [scale_natural, map_pure]
  rfl

/-- A stay is reversible for every law: its joint law lies on the diagonal. -/
theorem stay_reversible (law : Law space) (weight : Hom space weightSpace) :
    Reversible law (stay weight) := by
  unfold Reversible joint
  rw [map_bind]
  refine bind_congr rfl fun point => ?_
  change map (Space.swap space space) (strength space space (point, stay weight point)) =
    strength space space (point, stay weight point)
  rw [strength_stay, scale_natural, map_pure]
  rfl

/-- The accepted flux from a state: the state beside a proposed successor,
weighted by the acceptance of the pair. -/
@[expose] noncomputable def acceptedFlux (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) :
    Hom space (object (Space.product space space)) :=
  Hom.comp (weight accept)
    (Hom.comp (strength space space) (Space.pair (Hom.identity space) proposal))

/-- The accepted move from a state: a proposed successor, weighted by its
acceptance. -/
@[expose] noncomputable def move (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) : Hom space (object space) :=
  Hom.comp (map (Space.second space space)) (acceptedFlux proposal accept)

/-- A law's accepted flux is its joint law with the proposal, weighted by the
acceptance. -/
theorem bind_acceptedFlux (law : Law space) (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) :
    bind law (acceptedFlux proposal accept) = weight accept (joint law proposal) := by
  unfold joint
  exact (weight_bind accept law _).symm

/-- The joint law with the accepted move is the accepted flux. -/
theorem joint_move (law : Law space) (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) :
    joint law (move proposal accept) = bind law (acceptedFlux proposal accept) := by
  unfold joint
  refine bind_congr rfl fun point => ?_
  have recovered : ∀ inner : Law space,
      map (Space.second space space) (map (Space.pairLeft space space point) inner) = inner :=
    fun inner => strength_second point inner
  change map (Space.pairLeft space space point)
      (map (Space.second space space)
        (weight accept (map (Space.pairLeft space space point) (proposal point)))) =
    weight accept (map (Space.pairLeft space space point) (proposal point))
  rw [← weight_natural (Space.pairLeft space space point) accept (proposal point), recovered]

/-- The summands of an accept-reject kernel: the accepted move, then the stay. -/
@[expose] noncomputable def acceptRejectTerms (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) (rejected : Hom space weightSpace) :
    Nat → Hom space (object space)
  | 0 => move proposal accept
  | 1 => stay rejected
  | _ + 2 => Hom.constant space (object space) (zero space)

/-- Propose a successor, move to it with its acceptance, and stay with the
rejected weight. -/
@[expose] noncomputable def acceptReject (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) (rejected : Hom space weightSpace) :
    Hom space (object space) :=
  sum (acceptRejectTerms proposal accept rejected)

/-- HASTINGS. An accept-reject kernel is reversible for a law whose accepted
flux is symmetric. -/
theorem acceptReject_reversible (law : Law space) (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) (rejected : Hom space weightSpace)
    (symmetric : map (Space.swap space space) (weight accept (joint law proposal)) =
      weight accept (joint law proposal)) :
    Reversible law (acceptReject proposal accept rejected) := by
  apply reversible_sum
  intro index
  match index with
  | 0 =>
      show map (Space.swap space space) (joint law (move proposal accept)) =
        joint law (move proposal accept)
      rw [joint_move, bind_acceptedFlux]
      exact symmetric
  | 1 => exact stay_reversible law rejected
  | _ + 2 => exact zero_reversible law

/-- A law with a symmetric accepted flux is invariant under an accept-reject
kernel of mass one. -/
theorem acceptReject_invariant (law : Law space) (proposal : Hom space (object space))
    (accept : Hom (Space.product space space) weightSpace) (rejected : Hom space weightSpace)
    (symmetric : map (Space.swap space space) (weight accept (joint law proposal)) =
      weight accept (joint law proposal))
    (markov : ∀ point, Measure.IsProbability (acceptReject proposal accept rejected point).val) :
    bind law (acceptReject proposal accept rejected) = law :=
  (acceptReject_reversible law proposal accept rejected symmetric).invariant markov

end

end Probability.QuasiBorel.SFinite
