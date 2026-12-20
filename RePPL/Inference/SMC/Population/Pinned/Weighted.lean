module

public import RePPL.Inference.SMC.Population.Pinned.Move

@[expose] public section

set_option autoImplicit false

/-!
# The pinned entry of a weighted sampler

A propagation lane runs a weighted sampler at the lane's value and multiplies
its weight into the lane's (`Weighted.Compose.reweightCode`). The law the
sampler is weighted for is the target's extension
(`Probability.QuasiBorel.SFinite.stepBarycenter`).

When the sampler's weight is a function of the value it returns
(`determined`), the pinned entry of a new value is that value at the lane's
weight times that function (`pinOf`), and the lane weighs as a conditional
propagation step asks (`weighs`). A weight drawn beside the value has no such
entry: conditioning on the value leaves the weight random.

`pinValue` is the entry as a value, from the weight as a value of the new
value and the lane's value (`pinValue_at`). A proposal paired with a density
is such a sampler, with the density as the weight
(`determined_weightedProgram`).
-/

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Pinned.Weighted

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Safe.Values Ch.Meaning.Safe.Rules
open Ch.Meaning.Safe.Images (push_lookup ofRenaming_lookup)
open Ch.Meaning.Safe.Substitution (images_push)
open Weighted.Compose (reweightCode)
open Weighted.ComposeQBS
  (reweight_safe reweight_law weightedSteps weightedProgram_safe weightedProgram_law densityPair)

variable {context : Ctx} {current next : Ty}
  {sampler : Code (current :: context) .prob (.product next (.real .nonneg))}
  (samplerSafe : Safe sampler Measure.Set.univ) (input : (environment context).Carrier)
  (weightOf : Hom (Space.product (space current) (space next)) SFinite.finiteWeightSpace)

/-- The pinned entry: the new value, at the lane's weight times the weight the
sampler gives the new value from the lane's value. -/
noncomputable def pinOf :
    Hom (Space.product (space (.product current (.real .nonneg))) (space next))
      (space (.product next (.real .nonneg))) :=
  Space.pair (Space.second _ _)
    (Hom.comp SFinite.weightProduct
      (Space.pair
        (Hom.comp (Space.second (space current) SFinite.finiteWeightSpace) (Space.first _ _))
        (Hom.comp weightOf
          (Space.productMap (Space.first (space current) SFinite.finiteWeightSpace)
            (Hom.identity _)))))

/-- A sampler whose weight its value determines weighs as a conditional
propagation step asks, for the law it is weighted for. -/
theorem weighs
    (determined : ∀ point,
      SFinite.Concentrated (SFinite.ofProbability (weightedSteps samplerSafe input point))
        fun drawn => drawn.2 = weightOf (point, drawn.1)) :
    Weighs (reweight_safe samplerSafe) input
      (SFinite.stepBarycenter (weightedSteps samplerSafe input)) (pinOf weightOf) := by
  intro entry
  show SFinite.bind
      (SFinite.ofProbability (meaning (reweightCode sampler) (reweight_safe samplerSafe)
        (entry, input))) _ = _
  rw [reweight_law samplerSafe input entry]
  show SFinite.bind
      (SFinite.ofProbability (Probability.map (SFinite.reweightLane (space next))
        (Probability.map
          (Space.pairLeft SFinite.finiteWeightSpace (SFinite.Lane (space next)) entry.2)
          (weightedSteps samplerSafe input entry.1)))) _ =
    SFinite.scale _ (SFinite.finiteWeight entry.2,
      SFinite.map (Space.curry (pinOf weightOf) entry)
        (SFinite.bind (SFinite.ofProbability (weightedSteps samplerSafe input entry.1))
          (SFinite.weightedLane (space next))))
  rw [SFinite.ofProbability_map, SFinite.ofProbability_map, SFinite.bind_map, SFinite.bind_map,
    SFinite.map_bind, SFinite.scale_bind, ← SFinite.weight_const, SFinite.bind_weight]
  refine determined entry.1 _ _ fun drawn here => ?_
  show SFinite.scale _ (SFinite.finiteWeight (Real.NNReal.mul entry.2 drawn.2),
      SFinite.pure _ (drawn.1, Real.NNReal.mul entry.2 drawn.2)) =
    SFinite.scale _ (SFinite.finiteWeight entry.2,
      SFinite.map (Space.curry (pinOf weightOf) entry)
        (SFinite.scale _ (SFinite.finiteWeight drawn.2, SFinite.pure _ drawn.1)))
  rw [SFinite.scale_natural, SFinite.map_pure, SFinite.scale_scale, here]
  exact congrArg (fun weight => SFinite.scale _ (weight, _))
    (Real.ENNReal.finite_mul_finite _ _).symm

variable (weight : Val (next :: current :: context) (.real .nonneg))
  (weightSafe : Safe weight Measure.Set.univ)

/-- The weight's context read at the new value and the lane's entry. -/
def weightRead :
    Substitution (next :: current :: context)
      (next :: .product current (.real .nonneg) :: context) :=
  Substitution.push
    (Substitution.push (Substitution.ofRenaming fun boundVar => .tail (.tail boundVar))
      (.projectFirst (.var (.tail .head))))
    (.var .head)

theorem weightRead_safe :
    ∀ {ty : Ty} (boundVar : Var (next :: current :: context) ty),
      Safe (weightRead (context := context) (current := current) (next := next) boundVar)
        Measure.Set.univ :=
  images_push (Safe.var _)
    (images_push (Safe.projectFirst (Safe.var _))
      (Safe.Images.ofRenaming fun boundVar => .tail (.tail boundVar)))

theorem weightRead_lookup (entry : (space (.product current (.real .nonneg))).Carrier)
    (arrival : (space next).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (next :: current :: context) ty),
      meaning (weightRead boundVar) (weightRead_safe boundVar)
          ((arrival, entry, input) :
            (environment (next :: .product current (.real .nonneg) :: context)).Carrier) =
        lookup boundVar ((arrival, entry.1, input) :
          (environment (next :: current :: context)).Carrier) :=
  push_lookup (Safe.var _)
    (images_push (Safe.projectFirst (Safe.var _))
      (Safe.Images.ofRenaming fun boundVar => .tail (.tail boundVar)))
    _ _ _
    (push_lookup (Safe.projectFirst (Safe.var _))
      (Safe.Images.ofRenaming fun boundVar => .tail (.tail boundVar)) _ _ _
      (fun boundVar => ofRenaming_lookup (fun boundVar => .tail (.tail boundVar)) _ boundVar)
      ((projectFirst_apply _ _ (Safe.var _) _).trans (congrArg Prod.fst (var_apply _ _ _))))
    (var_apply _ _ _)

/-- The pinned entry as a value of the new value and the lane's entry. -/
def pinValue :
    Val (next :: .product current (.real .nonneg) :: context) (.product next (.real .nonneg)) :=
  let increment := weight.subst weightRead
  ch% previous, pinned ⊢ (pinned, previous.2 * increment)

include weightSafe in
theorem pinValue_safe : Safe (pinValue weight) Measure.Set.univ :=
  Safe.pair (Safe.var _)
    (Safe.binary (.mul rfl) (Safe.projectSecond (Safe.var _))
      (Safe.subst weight weightRead (fun boundVar => weightRead_safe boundVar) weightSafe))

/-- The weight as a morphism of the lane's value and the new value, at one
environment. -/
noncomputable def weightAt :
    Hom (Space.product (space current) (space next)) SFinite.finiteWeightSpace :=
  Hom.comp (meaning weight weightSafe)
    (Space.pair (Space.second _ _)
      (Space.pair (Space.first _ _) (Hom.constant _ (environment context) input)))

/-- The value's meaning is the pinned entry of the weight's meaning. -/
theorem pinValue_at :
    Move.pinAt (pinValue weight) (pinValue_safe weight weightSafe) input =
      pinOf (weightAt input weight weightSafe) := by
  apply Hom.ext
  intro point
  show meaning (pinValue weight) (pinValue_safe weight weightSafe) (point.2, point.1, input) =
    (point.2, Real.NNReal.mul point.1.2 (meaning weight weightSafe (point.2, point.1.1, input)))
  unfold pinValue
  erw [pair_apply _ _ _ (Safe.var _)
      (Safe.binary (.mul rfl) (Safe.projectSecond (Safe.var _))
        (Safe.subst weight weightRead (fun boundVar => weightRead_safe boundVar) weightSafe)),
    binary_apply _ _ _ _ (Safe.projectSecond (Safe.var _))
      (Safe.subst weight weightRead (fun boundVar => weightRead_safe boundVar) weightSafe),
    projectSecond_apply _ _ (Safe.var _), var_apply, var_apply,
    subst_at weight weightSafe weightRead (fun boundVar => weightRead_safe boundVar) _ _ _
      (fun boundVar => weightRead_lookup input point.1 point.2 boundVar)]
  rfl

/-- A proposal paired with a density determines its weight: the density. -/
theorem determined_weightedProgram {proposal : Code (current :: context) .prob next}
    (proposalSafe : Safe proposal Measure.Set.univ) (point : (space current).Carrier) :
    SFinite.Concentrated
      (SFinite.ofProbability
        (weightedSteps (weightedProgram_safe proposalSafe weightSafe) input point))
      fun drawn => drawn.2 = weightAt input weight weightSafe (point, drawn.1) := by
  show SFinite.Concentrated
    (SFinite.ofProbability (meaning (Exact.Tools.weightedProgram proposal weight)
      (weightedProgram_safe proposalSafe weightSafe)
      ((point, input) : (environment (current :: context)).Carrier))) _
  rw [weightedProgram_law proposalSafe weightSafe, SFinite.ofProbability_map]
  refine SFinite.concentrated_bind _ _ fun drawn => ?_
  show SFinite.Concentrated (SFinite.pure _ (densityPair weightSafe (point, input) drawn)) _
  exact SFinite.concentrated_pure (domain := SFinite.Lane (space next))
    (holds := fun drawn : (SFinite.Lane (space next)).Carrier =>
      drawn.2 = weightAt input weight weightSafe (point, drawn.1)) _ rfl

/-- A proposal whose draws remember the value they left has a weighted law
that does: the density changes weights, not values. -/
theorem parented_weightedProgram {proposal : Code (current :: context) .prob next}
    (proposalSafe : Safe proposal Measure.Set.univ)
    {parent : Val (next :: context) current} (parentSafe : Safe parent Measure.Set.univ)
    (point : (space current).Carrier)
    (remembers : SFinite.Concentrated
      (SFinite.ofProbability (meaning proposal proposalSafe
        ((point, input) : (environment (current :: context)).Carrier)))
      fun arrival => Move.parentAt parent parentSafe input arrival = point) :
    SFinite.Concentrated
      (SFinite.stepBarycenter (weightedSteps (weightedProgram_safe proposalSafe weightSafe) input)
        point)
      fun arrival => Move.parentAt parent parentSafe input arrival = point := by
  show SFinite.Concentrated
    (SFinite.bind
      (SFinite.ofProbability (meaning (Exact.Tools.weightedProgram proposal weight)
        (weightedProgram_safe proposalSafe weightSafe)
        ((point, input) : (environment (current :: context)).Carrier)))
      (SFinite.weightedLane (space next))) _
  rw [weightedProgram_law proposalSafe weightSafe, SFinite.ofProbability_map, SFinite.bind_map]
  refine SFinite.concentrated_bind_on _ _
    (SFinite.concentrated_mono remembers fun arrival here => ?_)
  show SFinite.Concentrated (SFinite.scale (space next) (_, SFinite.pure (space next) arrival)) _
  exact SFinite.concentrated_scale _
    (SFinite.concentrated_pure (domain := space next)
      (holds := fun arrival : (space next).Carrier =>
        Move.parentAt parent parentSafe input arrival = point) arrival here)

end RePPL.Inference.SMC.Population.Pinned.Weighted
