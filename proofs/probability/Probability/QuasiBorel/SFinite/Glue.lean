module

public import Probability.QuasiBorel.Subtype
public import Probability.QuasiBorel.Measurable.Sum
public import Probability.QuasiBorel.SFinite.Closed
public import Probability.QuasiBorel.SFinite.Mass.Monad
public import Probability.QuasiBorel.SFinite.Probability.Normalized
import Probability.Measure.Integral.Lebesgue.AlmostEverywhere
import Probability.Measure.Integral.Lebesgue.Zero

/-!
# Gluing kernels defined on measurable safe regions

A continuation may have a law only on part of its inputs: on a measurable
region of context and intermediate value. This module extends such a kernel by
the zero law off its region and binds a source family against the extension.

The glued family is a morphism into the law object, so it is jointly
represented. The zero extension needs no premise beyond the region's
measurability: the piecewise axiom glues the kernel on the region with the
constant zero law off it. On the safe set, where the source puts no mass
outside the region, every represented completion of the kernel (a morphism on
the whole product that agrees with it on the region) gives the same law, and
probability inputs give a probability law. Restricted to the safe set, the
glued family of probability inputs is a morphism into probability laws.

Joint representation cannot be dropped. Laws chosen pointwise, such as a Dirac
law at one point on a non-Borel parameter set and at another point elsewhere,
form no morphism into the law object, so they have no place in this statement.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v w x

section Extend

variable {Ω : Type u} {source : Probability.Measure.Space Ω}
  {space : Space.{u, v} (Source.ofMeasurable source)}
  {codomain : Space.{u, w} (Source.ofMeasurable source)}
  {region : Set space.Carrier}

open Classical in
/-- Two random elements, selected seed by seed by whether a third random element
lands in a measurable region, form a random element. -/
theorem Space.select_random {target : Space.{u, x} (Source.ofMeasurable source)}
    (measurable : space.toMeasurable.Measurable region)
    {random : Ω → space.Carrier} (accepted : space.Random random)
    {left right : Ω → target.Carrier} (leftRandom : target.Random left)
    (rightRandom : target.Random right) :
    target.Random (fun seed => if region (random seed) then left seed else right seed) := by
  let tag : Ω → Nat := fun seed => if region (random seed) then 0 else 1
  have tagPartition : (Source.ofMeasurable source).Partition tag := by
    intro index
    cases index with
    | zero =>
        have equal : (fun seed => tag seed = 0) = Set.preimage random region := by
          funext seed
          apply propext
          by_cases member : region (random seed) <;> simp [tag, member, Set.preimage]
        rw [equal]
        exact measurable accepted
    | succ index =>
        cases index with
        | zero =>
            have equal : (fun seed => tag seed = 1) =
                Set.complement (Set.preimage random region) := by
              funext seed
              apply propext
              by_cases member : region (random seed) <;>
                simp [tag, member, Set.preimage, Set.complement]
            rw [equal]
            exact source.complement (measurable accepted)
        | succ index =>
            have equal : (fun seed => tag seed = index + 1 + 1) = Set.empty := by
              funext seed
              apply propext
              by_cases member : region (random seed) <;> simp [tag, member, Set.empty]
            rw [equal]
            exact source.empty
  have glued := target.piecewise tagPartition
    (branches := fun index => Nat.casesOn index left (fun _ => right))
    (by
      intro index
      cases index with
      | zero => exact leftRandom
      | succ _ => exact rightRandom)
  have equal : (fun seed => Nat.casesOn (motive := fun _ => Ω → target.Carrier) (tag seed)
      left (fun _ => right) seed) =
      (fun seed => if region (random seed) then left seed else right seed) := by
    funext seed
    by_cases member : region (random seed)
    · have tagZero : tag seed = 0 := ite_eq_left member
      rw [tagZero, ite_eq_left member]
      rfl
    · have tagOne : tag seed = 1 := ite_eq_right member
      rw [tagOne, ite_eq_right member]
      rfl
  exact (congrArg target.Random equal).mp glued

open Classical in
/-- Case assembly: a morphism on a measurable region's subspace and a morphism
on its complement's subspace, glued into a morphism on the whole space. -/
@[expose] noncomputable def Hom.cases (measurable : space.toMeasurable.Measurable region)
    (inside : Hom (space.subtype region) codomain)
    (outside : Hom (space.subtype (Set.complement region)) codomain) :
    Hom space codomain where
  toFun := fun point =>
    if member : region point then inside ⟨point, member⟩ else outside ⟨point, member⟩
  map_random := by
    intro random accepted
    let target : Ω → codomain.Carrier := fun seed =>
      if member : region (random seed) then inside ⟨random seed, member⟩
      else outside ⟨random seed, member⟩
    show codomain.Random target
    by_cases inhabitedInside : ∃ point, region point
    · by_cases inhabitedOutside : ∃ point, ¬region point
      · rcases inhabitedInside with ⟨anchorInside, memberInside⟩
        rcases inhabitedOutside with ⟨anchorOutside, memberOutside⟩
        -- Clip the random element into each branch at that branch's anchor.
        let liftedInside : Ω → (space.subtype region).Carrier := fun seed =>
          if member : region (random seed) then ⟨random seed, member⟩
          else ⟨anchorInside, memberInside⟩
        let liftedOutside : Ω → (space.subtype (Set.complement region)).Carrier := fun seed =>
          if member : region (random seed) then ⟨anchorOutside, memberOutside⟩
          else ⟨random seed, member⟩
        have insideRandom : (space.subtype region).Random liftedInside := by
          have equal : (fun seed => if region (random seed) then random seed else anchorInside) =
              (fun seed => (liftedInside seed).val) := by
            funext seed
            by_cases member : region (random seed) <;> simp [liftedInside, member]
          exact (congrArg space.Random equal).mp
            (Space.select_random measurable accepted accepted (space.constant anchorInside))
        have outsideRandom : (space.subtype (Set.complement region)).Random liftedOutside := by
          have equal : (fun seed => if region (random seed) then anchorOutside else random seed) =
              (fun seed => (liftedOutside seed).val) := by
            funext seed
            by_cases member : region (random seed) <;> simp [liftedOutside, member]
          exact (congrArg space.Random equal).mp
            (Space.select_random measurable accepted (space.constant anchorOutside) accepted)
        have equal : (fun seed => if region (random seed) then inside (liftedInside seed)
            else outside (liftedOutside seed)) = target := by
          funext seed
          by_cases member : region (random seed) <;>
            simp [target, liftedInside, liftedOutside, member]
        exact (congrArg codomain.Random equal).mp
          (Space.select_random measurable accepted (inside.map_random insideRandom)
            (outside.map_random outsideRandom))
      · have member : ∀ seed, region (random seed) := fun seed =>
          Classical.byContradiction fun nonmember => inhabitedOutside ⟨_, nonmember⟩
        have equal : (fun seed => inside ⟨random seed, member seed⟩) = target := by
          funext seed
          simp [target, member seed]
        exact (congrArg codomain.Random equal).mp (inside.map_random accepted)
    · have nonmember : ∀ seed, ¬region (random seed) := fun seed member =>
        inhabitedInside ⟨_, member⟩
      have equal : (fun seed => outside ⟨random seed, nonmember seed⟩) = target := by
        funext seed
        simp [target, nonmember seed]
      exact (congrArg codomain.Random equal).mp (outside.map_random accepted)

theorem Hom.cases_inside (measurable : space.toMeasurable.Measurable region)
    (inside : Hom (space.subtype region) codomain)
    (outside : Hom (space.subtype (Set.complement region)) codomain)
    (point : space.Carrier) (member : region point) :
    Hom.cases measurable inside outside point = inside ⟨point, member⟩ := by
  classical
  show (if member : region point then inside ⟨point, member⟩
    else outside ⟨point, member⟩) = _
  rw [dite_eq_left_of_eq_true (eq_true member)]

theorem Hom.cases_outside (measurable : space.toMeasurable.Measurable region)
    (inside : Hom (space.subtype region) codomain)
    (outside : Hom (space.subtype (Set.complement region)) codomain)
    (point : space.Carrier) (nonmember : ¬region point) :
    Hom.cases measurable inside outside point = outside ⟨point, nonmember⟩ := by
  classical
  show (if member : region point then inside ⟨point, member⟩
    else outside ⟨point, member⟩) = _
  rw [dite_eq_right_of_eq_false (eq_false nonmember)]

/-- A morphism on a measurable region's subspace, glued with a morphism on the
whole space that answers off the region. -/
@[expose] noncomputable def Hom.extend (measurable : space.toMeasurable.Measurable region)
    (inside : Hom (space.subtype region) codomain) (outside : Hom space codomain) :
    Hom space codomain :=
  Hom.cases measurable inside (Hom.comp outside (space.subtypeVal (Set.complement region)))

theorem Hom.extend_inside (measurable : space.toMeasurable.Measurable region)
    (inside : Hom (space.subtype region) codomain) (outside : Hom space codomain)
    (point : space.Carrier) (member : region point) :
    Hom.extend measurable inside outside point = inside ⟨point, member⟩ :=
  Hom.cases_inside measurable inside _ point member

theorem Hom.extend_outside (measurable : space.toMeasurable.Measurable region)
    (inside : Hom (space.subtype region) codomain) (outside : Hom space codomain)
    (point : space.Carrier) (nonmember : ¬region point) :
    Hom.extend measurable inside outside point = outside point :=
  Hom.cases_outside measurable inside _ point nonmember

/-- A set measurable in a measurable region's subspace is measurable in the
whole space: it is where the region's indicator of the set is true. -/
theorem Space.subtype_measurable (measurable : space.toMeasurable.Measurable region)
    {part : Set (space.subtype region).Carrier}
    (partMeasurable : (space.subtype region).toMeasurable.Measurable part) :
    space.toMeasurable.Measurable
      (fun point => ∃ member : region point, part ⟨point, member⟩) := by
  let booleans : Space.{u, 0} (Source.ofMeasurable source) :=
    Space.ofMeasurable source (Probability.Measure.Space.discrete Bool)
  let indicator : Hom space booleans :=
    Hom.extend measurable
      (Hom.extend partMeasurable (Hom.constant _ booleans true) (Hom.constant _ booleans false))
      (Hom.constant _ booleans false)
  have equal : (fun point => ∃ member : region point, part ⟨point, member⟩) =
      Set.preimage indicator (fun value => value = true) := by
    funext point
    apply propext
    show _ ↔ indicator point = true
    by_cases member : region point
    · rw [show indicator point = _ from Hom.extend_inside measurable _ _ point member]
      by_cases inside : part ⟨point, member⟩
      · rw [Hom.extend_inside partMeasurable _ _ _ inside]
        exact ⟨fun _ => rfl, fun _ => ⟨member, inside⟩⟩
      · rw [Hom.extend_outside partMeasurable _ _ _ inside]
        exact ⟨fun ⟨_, held⟩ => absurd held inside, fun wrong => Bool.noConfusion wrong⟩
    · rw [show indicator point = false from Hom.extend_outside measurable _ _ point member]
      exact ⟨fun ⟨held, _⟩ => absurd held member, fun wrong => Bool.noConfusion wrong⟩
  rw [equal]
  intro random accepted
  exact indicator.map_random accepted
    (Probability.Measure.Space.discrete_measurable (fun value : Bool => value = true))

end Extend

section Payload

variable {Ω : Type u} {source : Probability.Measure.Space Ω}
  {space : Space.{u, v} (Source.ofMeasurable source)}
  {left : Space.{u, w} (Source.ofMeasurable source)}
  {right : Space.{u, x} (Source.ofMeasurable source)}

/-- The left payload at a point of the left region. -/
@[expose] def Hom.leftPayload (tag : Hom space (Space.sum left right))
    (point : (space.subtype (Hom.leftRegion tag)).Carrier) : left.Carrier :=
  match equal : tag point.val with
  | .inl value => value
  | .inr _ => absurd point.property (by simp [Hom.leftRegion, equal])

/-- The right payload at a point of the right region. -/
@[expose] def Hom.rightPayload (tag : Hom space (Space.sum left right))
    (point : (space.subtype (Hom.rightRegion tag)).Carrier) : right.Carrier :=
  match equal : tag point.val with
  | .inl _ => absurd point.property (by simp [Hom.rightRegion, Hom.leftRegion, Set.complement, equal])
  | .inr value => value

theorem Hom.leftPayload_spec (tag : Hom space (Space.sum left right))
    (point : (space.subtype (Hom.leftRegion tag)).Carrier) :
    tag point.val = _root_.Sum.inl (Hom.leftPayload tag point) := by
  unfold Hom.leftPayload
  split
  · rename_i value equal
    exact equal
  · rename_i equal
    exact absurd point.property (by simp [Hom.leftRegion, equal])

theorem Hom.rightPayload_spec (tag : Hom space (Space.sum left right))
    (point : (space.subtype (Hom.rightRegion tag)).Carrier) :
    tag point.val = _root_.Sum.inr (Hom.rightPayload tag point) := by
  unfold Hom.rightPayload
  split
  · rename_i equal
    exact absurd point.property (by simp [Hom.rightRegion, Hom.leftRegion, Set.complement, equal])
  · rename_i value equal
    exact equal

/-- The left payload of a sum-valued morphism is a morphism on its left
region. -/
@[expose] def Hom.leftPart [Nonempty Ω] (tag : Hom space (Space.sum left right)) :
    Hom (space.subtype (Hom.leftRegion tag)) left where
  toFun := Hom.leftPayload tag
  map_random := by
    intro random accepted
    obtain ⟨start⟩ := (inferInstance : Nonempty Ω)
    have tagged := tag.map_random (show space.Random (fun seed => (random seed).val) from accepted)
    have payloads := SumRandom.elimLeft tagged (Hom.leftPayload tag (random start))
    have equal : (fun seed => _root_.Sum.elim id (fun _ => Hom.leftPayload tag (random start))
        (tag (random seed).val)) = (fun seed => Hom.leftPayload tag (random seed)) := by
      funext other
      rw [Hom.leftPayload_spec tag (random other)]
      rfl
    exact (congrArg left.Random equal).mp payloads

/-- The right payload of a sum-valued morphism is a morphism on its right
region. -/
@[expose] def Hom.rightPart [Nonempty Ω] (tag : Hom space (Space.sum left right)) :
    Hom (space.subtype (Hom.rightRegion tag)) right where
  toFun := Hom.rightPayload tag
  map_random := by
    intro random accepted
    obtain ⟨start⟩ := (inferInstance : Nonempty Ω)
    have tagged := tag.map_random (show space.Random (fun seed => (random seed).val) from accepted)
    have payloads := SumRandom.elimRight tagged (Hom.rightPayload tag (random start))
    have equal : (fun seed => _root_.Sum.elim (fun _ => Hom.rightPayload tag (random start)) id
        (tag (random seed).val)) = (fun seed => Hom.rightPayload tag (random seed)) := by
      funext other
      rw [Hom.rightPayload_spec tag (random other)]
      rfl
    exact (congrArg right.Random equal).mp payloads

end Payload


namespace SFinite

section Glue

variable {context : Space.{0, u} realSource} {domain : Space.{0, v} realSource}
  {codomain : Space.{0, w} realSource}

/-- A kernel on a measurable region, extended by the zero law off the region. -/
@[expose] noncomputable def extendZero {space : Space.{0, v} realSource}
    {region : Set space.Carrier} (measurable : space.toMeasurable.Measurable region)
    (kernel : Hom (space.subtype region) (object codomain)) : Hom space (object codomain) :=
  Hom.extend measurable kernel (Hom.constant space (object codomain) (zero codomain))

theorem extendZero_inside {space : Space.{0, v} realSource}
    {region : Set space.Carrier} (measurable : space.toMeasurable.Measurable region)
    (kernel : Hom (space.subtype region) (object codomain))
    (point : space.Carrier) (member : region point) :
    extendZero measurable kernel point = kernel ⟨point, member⟩ :=
  Hom.extend_inside measurable kernel _ point member

theorem extendZero_outside {space : Space.{0, v} realSource}
    {region : Set space.Carrier} (measurable : space.toMeasurable.Measurable region)
    (kernel : Hom (space.subtype region) (object codomain))
    (point : space.Carrier) (nonmember : ¬region point) :
    extendZero measurable kernel point = zero codomain :=
  Hom.extend_outside measurable kernel _ point nonmember

/-- The values a region admits after a fixed context. -/
@[expose] def regionSection (region : Set (Space.product context domain).Carrier)
    (point : context.Carrier) : Set domain.Carrier :=
  fun value => region (point, value)

/-- Each context's section of a measurable region is measurable. -/
theorem regionSection_measurable {region : Set (Space.product context domain).Carrier}
    (measurable : (Space.product context domain).toMeasurable.Measurable region)
    (point : context.Carrier) :
    domain.toMeasurable.Measurable (regionSection region point) :=
  Hom.toMeasurable (Space.pair (Hom.constant domain context point) (Hom.identity domain))
    measurable

/-- The safe set: the contexts whose source law puts no mass outside the
region. -/
@[expose] def safe (laws : Hom context (object domain))
    (region : Set (Space.product context domain).Carrier) : Set context.Carrier :=
  fun point => (laws point).val (Set.complement (regionSection region point)) = ENNReal.zero

/-- The safe set is measurable: it is where the source's mass off the region,
a measurable function of the context, vanishes. -/
theorem safe_measurable (laws : Hom context (object domain))
    {region : Set (Space.product context domain).Carrier}
    (measurable : (Space.product context domain).toMeasurable.Measurable region) :
    context.toMeasurable.Measurable (safe laws region) := by
  let outside : Hom (Space.product context domain) (object (Space.terminal realSource)) :=
    Hom.extend measurable (Hom.constant _ _ (zero _))
      (Hom.constant _ _ (pure (Space.terminal realSource) ()))
  let offMass : context.Carrier → ENNReal := fun point =>
    mass (Space.terminal realSource) (bindContext laws outside point)
  have offMeasurable : ENNRealMeasurable context.toMeasurable offMass :=
    weight_measurable (Hom.comp (mass (Space.terminal realSource)) (bindContext laws outside))
  have equal : ∀ point, offMass point =
      (laws point).val (Set.complement (regionSection region point)) := by
    intro point
    have complementMeasurable : domain.toMeasurable.Measurable
        (Set.complement (regionSection region point)) :=
      domain.toMeasurable.complement (regionSection_measurable measurable point)
    have pointwise : (fun value => toKernel (Space.curry outside point) value Set.univ) =
        ennrealIndicator (Set.complement (regionSection region point)) (fun _ => ENNReal.one) := by
      funext value
      by_cases member : region (point, value)
      · rw [ennrealIndicator_of_not_mem (fun nonmember => nonmember member)]
        exact (congrArg (fun law : Law (Space.terminal realSource) => law.val Set.univ)
          (Hom.extend_inside measurable _ _ (point, value) member)).trans
            (mass_zero (Space.terminal realSource))
      · rw [ennrealIndicator_of_mem (region := Set.complement (regionSection region point)) member]
        exact (congrArg (fun law : Law (Space.terminal realSource) => law.val Set.univ)
          (Hom.extend_outside measurable _ _ (point, value) member)).trans
            (mass_pure (space := Space.terminal realSource) ())
    have univMeasurable : (Space.terminal realSource).toMeasurable.Measurable Set.univ :=
      (Space.terminal realSource).toMeasurable.univ
    show (bindContext laws outside point).val Set.univ = _
    rw [bindContext_apply, bind_val, Measure.bind_apply _ _ @univMeasurable,
      pointwise, lintegral_indicator _ _ @complementMeasurable, lintegral_const,
      Measure.restrict_apply_univ, ENNReal.one_mul]
  have setEqual : safe laws region =
      Set.complement (Set.preimage offMass (ennrealIoi ENNReal.zero)) := by
    funext point
    apply propext
    show (laws point).val (Set.complement (regionSection region point)) = ENNReal.zero ↔
      ¬ENNReal.lt ENNReal.zero (offMass point)
    rw [← equal point, ENNReal.zero_lt_iff_ne_zero]
    exact ⟨fun zero nonzero => nonzero zero, fun notNonzero => Classical.not_not.mp notNonzero⟩
  have measured : context.toMeasurable.Measurable
      (Set.complement (Set.preimage offMass (ennrealIoi ENNReal.zero))) :=
    context.toMeasurable.complement (offMeasurable ENNReal.zero)
  rw [setEqual]
  exact @measured

/-- A bind that puts no mass off a measurable set: the source points at which
the kernel puts no mass off the set form a measurable set of full source
measure. -/
theorem bind_null_kernel (law : Law domain) (kernel : Hom domain (object codomain))
    {set : Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set)
    (null : (bind law kernel).val (Set.complement set) = ENNReal.zero) :
    domain.toMeasurable.Measurable
        (fun point => (kernel point).val (Set.complement set) = ENNReal.zero) ∧
      law.val (Set.complement
        (fun point => (kernel point).val (Set.complement set) = ENNReal.zero)) =
        ENNReal.zero := by
  have regionMeasurable : (Space.product domain codomain).toMeasurable.Measurable
      (fun pair => set pair.2) :=
    Hom.toMeasurable (Space.second domain codomain) measurable
  refine ⟨safe_measurable kernel regionMeasurable, ?_⟩
  have complementMeasurable : codomain.toMeasurable.Measurable (Set.complement set) :=
    codomain.toMeasurable.complement measurable
  rw [bind_val, Measure.bind_apply _ _ @complementMeasurable] at null
  exact (lintegral_eq_zero_iff ((toKernel kernel).measurable @complementMeasurable)).mp null

/-- A source law and a continuation on a region, composed through the zero
extension. -/
@[expose] noncomputable def glue (laws : Hom context (object domain))
    {region : Set (Space.product context domain).Carrier}
    (measurable : (Space.product context domain).toMeasurable.Measurable region)
    (kernel : Hom ((Space.product context domain).subtype region) (object codomain)) :
    Hom context (object codomain) :=
  bindContext laws (extendZero measurable kernel)

/-- The glued law integrates the zero-extended continuation against the
source.

`laws` maps each context to an s-finite law of intermediate values. `region`
is a measurable set of context-value pairs on which `kernel` supplies the
continuation law. Both families are quasi-Borel morphisms: the continuation
must vary jointly with context and intermediate value. Outside that region,
`extendZero` supplies the zero law.
At a fixed context `point`, the induced measure of `glue` is the source
measure bound through this zero-extended continuation. `Space.curry` fixes
the context, and `toKernel` reads the resulting family as a measurable kernel.
This equation itself does not assume the source gives full mass to the region:
any discarded mass is accounted for by the zero extension. -/
theorem glue_val (laws : Hom context (object domain))
    {region : Set (Space.product context domain).Carrier}
    (measurable : (Space.product context domain).toMeasurable.Measurable region)
    (kernel : Hom ((Space.product context domain).subtype region) (object codomain))
    (point : context.Carrier) :
    (glue laws measurable kernel point).val =
      (laws point).val.bind (toKernel (Space.curry (extendZero measurable kernel) point)) := by
  unfold glue
  rw [bindContext_apply, bind_val]

/-- At a safe context, a represented completion of the continuation on that
context's fiber gives the glued law there. -/
theorem glue_completion_at (laws : Hom context (object domain))
    {region : Set (Space.product context domain).Carrier}
    (measurable : (Space.product context domain).toMeasurable.Measurable region)
    (kernel : Hom ((Space.product context domain).subtype region) (object codomain))
    (completion : Hom (Space.product context domain) (object codomain))
    {point : context.Carrier}
    (agrees : ∀ value (member : region (point, value)),
      completion (point, value) = kernel ⟨(point, value), member⟩)
    (isSafe : safe laws region point) :
    glue laws measurable kernel point = bindContext laws completion point := by
  apply Law.ext
  rw [glue_val, bindContext_apply, bind_val]
  apply Measure.bind_congr_ae
  apply Measure.NullSet.mono isSafe
  intro value differ member
  apply differ
  show (extendZero measurable kernel (point, value)).val = (completion (point, value)).val
  rw [extendZero_inside measurable kernel (point, value) member, agrees value member]

/-- On the safe set, any represented completion of the continuation gives the
glued law. -/
theorem glue_completion (laws : Hom context (object domain))
    {region : Set (Space.product context domain).Carrier}
    (measurable : (Space.product context domain).toMeasurable.Measurable region)
    (kernel : Hom ((Space.product context domain).subtype region) (object codomain))
    (completion : Hom (Space.product context domain) (object codomain))
    (agrees : ∀ point (member : region point), completion point = kernel ⟨point, member⟩)
    {point : context.Carrier} (isSafe : safe laws region point) :
    glue laws measurable kernel point = bindContext laws completion point :=
  glue_completion_at laws measurable kernel completion
    (fun value member => agrees (point, value) member) isSafe

/-- Two glued laws agree at two contexts where their sources agree and are
safe, when their continuations agree wherever both regions hold. The regions
may differ: the source puts no mass off either one. -/
theorem glue_congr_at {other : Space.{0, x} realSource}
    (leftLaws : Hom context (object domain)) (rightLaws : Hom other (object domain))
    {leftRegion : Set (Space.product context domain).Carrier}
    {rightRegion : Set (Space.product other domain).Carrier}
    (leftMeasurable : (Space.product context domain).toMeasurable.Measurable leftRegion)
    (rightMeasurable : (Space.product other domain).toMeasurable.Measurable rightRegion)
    (leftKernel : Hom ((Space.product context domain).subtype leftRegion) (object codomain))
    (rightKernel : Hom ((Space.product other domain).subtype rightRegion) (object codomain))
    {leftPoint : context.Carrier} {rightPoint : other.Carrier}
    (lawsEqual : leftLaws leftPoint = rightLaws rightPoint)
    (leftSafe : safe leftLaws leftRegion leftPoint)
    (rightSafe : safe rightLaws rightRegion rightPoint)
    (agrees : ∀ value (leftMember : leftRegion (leftPoint, value))
      (rightMember : rightRegion (rightPoint, value)),
      leftKernel ⟨(leftPoint, value), leftMember⟩ =
        rightKernel ⟨(rightPoint, value), rightMember⟩) :
    glue leftLaws leftMeasurable leftKernel leftPoint =
      glue rightLaws rightMeasurable rightKernel rightPoint := by
  apply Law.ext
  rw [glue_val, glue_val, lawsEqual]
  apply Measure.bind_congr_ae
  have leftNull : (rightLaws rightPoint).val.NullSet
      (Set.complement (regionSection leftRegion leftPoint)) := lawsEqual ▸ leftSafe
  apply Measure.NullSet.mono (Measure.NullSet.union leftNull rightSafe)
  intro value differ
  by_cases leftMember : leftRegion (leftPoint, value)
  · by_cases rightMember : rightRegion (rightPoint, value)
    · apply absurd differ
      intro different
      apply different
      show (extendZero leftMeasurable leftKernel (leftPoint, value)).val =
        (extendZero rightMeasurable rightKernel (rightPoint, value)).val
      rw [extendZero_inside leftMeasurable leftKernel (leftPoint, value) leftMember,
        extendZero_inside rightMeasurable rightKernel (rightPoint, value) rightMember,
        agrees value leftMember rightMember]
    · exact Or.inr rightMember
  · exact Or.inl leftMember

/-- On the safe set, a probability source and a probability continuation give
a probability law. -/
theorem glue_probability (laws : Hom context (object domain))
    {region : Set (Space.product context domain).Carrier}
    (measurable : (Space.product context domain).toMeasurable.Measurable region)
    (kernel : Hom ((Space.product context domain).subtype region) (object codomain))
    (source : ∀ point, Measure.IsProbability (laws point).val)
    (fibers : ∀ point, Measure.IsProbability (kernel point).val)
    {point : context.Carrier} (isSafe : safe laws region point) :
    Measure.IsProbability (glue laws measurable kernel point).val := by
  have univMeasurable : codomain.toMeasurable.Measurable Set.univ := codomain.toMeasurable.univ
  refine ⟨?_⟩
  rw [glue_val, Measure.bind_apply _ _ @univMeasurable]
  have almost : (laws point).val.AEEq
      (fun value => toKernel (Space.curry (extendZero measurable kernel) point) value Set.univ)
      (fun _ => ENNReal.one) := by
    apply Measure.NullSet.mono isSafe
    intro value differ member
    apply differ
    show (extendZero measurable kernel (point, value)).val Set.univ = ENNReal.one
    rw [extendZero_inside measurable kernel (point, value) member]
    exact (fibers ⟨(point, value), member⟩).univ_eq_one
  rw [lintegral_congr_ae almost, lintegral_const, (source point).univ_eq_one, ENNReal.one_mul]

/-- Probability inputs glued on their safe set, as a morphism into probability
laws. -/
@[expose] noncomputable def glueProbability (laws : Hom context (Probability.object domain))
    {region : Set (Space.product context domain).Carrier}
    (measurable : (Space.product context domain).toMeasurable.Measurable region)
    (kernel : Hom ((Space.product context domain).subtype region) (Probability.object codomain)) :
    Hom (context.subtype (safe (Hom.comp (ofProbabilityHom domain) laws) region))
      (Probability.object codomain) :=
  Hom.comp (Normalized.toProbabilityHom codomain)
    ((Hom.comp (glue (Hom.comp (ofProbabilityHom domain) laws) measurable
        (Hom.comp (ofProbabilityHom codomain) kernel))
      (context.subtypeVal _)).subtypeLift (fun law => Measure.IsProbability law.val)
      (fun point => glue_probability _ measurable _
        (fun point => ofProbability_probability (laws point))
        (fun point => ofProbability_probability (kernel point)) point.property))

/-- On the safe set, the probability glue is the s-finite glue. -/
theorem glueProbability_val (laws : Hom context (Probability.object domain))
    {region : Set (Space.product context domain).Carrier}
    (measurable : (Space.product context domain).toMeasurable.Measurable region)
    (kernel : Hom ((Space.product context domain).subtype region) (Probability.object codomain))
    (point : (context.subtype (safe (Hom.comp (ofProbabilityHom domain) laws) region)).Carrier) :
    ofProbability (glueProbability laws measurable kernel point) =
      glue (Hom.comp (ofProbabilityHom domain) laws) measurable
        (Hom.comp (ofProbabilityHom codomain) kernel) point.val :=
  Law.ext rfl

end Glue

end SFinite

end

end Probability.QuasiBorel
