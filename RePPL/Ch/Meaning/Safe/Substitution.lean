module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Ch.Meaning.Safe
meta import Trust.Claim

/-!
# Substitution on safe regions

SUBSTITUTION. A phrase safe on a region `S`, with values substituted that are
safe on a target region `T` and whose meanings send `T` into `S`, is safe on
`T`. There it means the original meaning read at the substituted environment
(`denoteOn_subst`). A renaming is the substitution by variables, which are safe
everywhere (`weaken_safe`).

As in `Traversal`, the law is proved once, for a `SafeKit`: a class of values,
closed under weakening, each safe beneath a new binder wherever it was, with
the same meaning. The renaming kit proves that for variables. The substitution
kit admits every value and reads the fact off the renaming instance.

A `fix` body moves with its scope (`FixScope.Substitutes`). Its readings agree
at an invariant point and its pullback, at approximants that agree on the fiber
of the outer environment (`FixTransport`). That fiber is all a body reads, and
on it a target approximant has a source counterpart, built by cases on the
measurable set of states the invariant holds there.

BETA is the substitution of one value: an application of an abstraction safe
on a region is safe there as the instantiated body, with the same meaning
(`beta_safe`). FORCE of a thunk is its body on every region, by definition
(`force_thunk_safe`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Substitution

open Probability Probability.QuasiBorel

theorem images_push {source target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {value : Syntax.Core.Val target bound}
    {substitution : Syntax.Binding.Substitution source target}
    (valueSafe : Safe value Measure.Set.univ)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (substitution boundVar) Measure.Set.univ) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (bound :: source) ty),
      Safe (Syntax.Binding.Substitution.push substitution value boundVar) Measure.Set.univ
  | _, .head => valueSafe
  | _, .tail boundVar => images boundVar

/-- An environment assembled from one morphism per variable. -/
@[trust_claim] noncomputable def assembleOn {domain : Space Space.Types.randomSource} :
    {source : Syntax.Core.Ctx} →
      ({ty : Syntax.Type.Ty} → Syntax.Core.Var source ty → Hom domain (Space.Types.space ty)) →
      Hom domain (Space.Types.environment source)
  | [], _ => Space.terminate _
  | _ :: _, values => Space.pair (values .head) (assembleOn fun boundVar => values (.tail boundVar))

@[trust_claim] theorem lookup_assembleOn {domain : Space Space.Types.randomSource}
    {source : Syntax.Core.Ctx}
    (values : {ty : Syntax.Type.Ty} → Syntax.Core.Var source ty → Hom domain (Space.Types.space ty))
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty) (point : domain.Carrier) :
    Space.Types.lookup boundVar (assembleOn values point) = values boundVar point := by
  induction boundVar with
  | head => rfl
  | tail boundVar induction => exact induction _

/-- Two environments are equal when every variable reads the same value. -/
@[trust_claim] theorem environment_ext :
    {context : Syntax.Core.Ctx} →
      (first second : (Space.Types.environment context).Carrier) →
      (∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty),
        Space.Types.lookup boundVar first = Space.Types.lookup boundVar second) →
      first = second
  | [], _, _, _ => rfl
  | _ :: _, _, _, agree =>
      Prod.ext (agree .head) (environment_ext _ _ fun boundVar => agree (.tail boundVar))

/-- Two assembled environments agree where their coordinates do. -/
@[trust_claim] theorem assembleOn_congr {first second : Space Space.Types.randomSource}
    {source : Syntax.Core.Ctx}
    (firstValues : {ty : Syntax.Type.Ty} →
      Syntax.Core.Var source ty →
      Hom first (Space.Types.space ty))
    (secondValues : {ty : Syntax.Type.Ty} →
      Syntax.Core.Var source ty →
      Hom second (Space.Types.space ty))
    (firstPoint : first.Carrier) (secondPoint : second.Carrier)
    (agree : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      firstValues boundVar firstPoint = secondValues boundVar secondPoint) :
    assembleOn firstValues firstPoint = assembleOn secondValues secondPoint :=
  environment_ext _ _ fun boundVar => by
    rw [lookup_assembleOn, lookup_assembleOn]
    exact agree boundVar

/-- A meaning read at two points of a region's subspace that hold the same
environment. -/
@[trust_claim] theorem get_congr {context : Syntax.Core.Ctx} {region : Region context}
    {α : Space Space.Types.randomSource} (meaning : Space.Values.Denotation (Hom region.space α))
    (exists_ : meaning.Dom) {first second : region.space.Carrier} (same : first.val = second.val) :
    meaning.get exists_ first = meaning.get exists_ second :=
  congrArg _ (Subtype.ext same)

/-- The values a substitution may put for a variable on safe regions. They
include every variable and stay admitted under weakening, and a weakened value
is safe beneath a new binder wherever the value was, with the same meaning. -/
@[trust_claim] structure SafeKit where
  Admits : {context : Syntax.Core.Ctx} → {ty : Syntax.Type.Ty} → Syntax.Core.Val context ty → Prop
  var : ∀ {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty), Admits (.var boundVar)
  weaken : ∀ {context : Syntax.Core.Ctx} {ty bound : Syntax.Type.Ty} {value : Syntax.Core.Val context ty},
    Admits value → Admits (value.weaken bound)
  weakenOn : ∀ {context : Syntax.Core.Ctx} {ty bound : Syntax.Type.Ty} {value : Syntax.Core.Val context ty}, Admits value →
    ∀ {region : Region context} {extended : Region (bound :: context)},
      (∀ point, extended point → region point.2) → Safe value region →
      Safe (value.weaken bound) extended
  weaken_meaning : ∀ {context : Syntax.Core.Ctx} {ty bound : Syntax.Type.Ty} {value : Syntax.Core.Val context ty}, Admits value →
    ∀ {region : Region context} {extended : Region (bound :: context)}
      (projects : ∀ point, extended point → region point.2) (safe : Safe value region)
      (weakened : Safe (value.weaken bound) extended) (point : extended.space.Carrier),
      (denoteOn (value.weaken bound) extended).get weakened point =
        (denoteOn value region).get safe ⟨point.val.2, projects _ point.property⟩

namespace SafeKit

/-- A substitution whose images the kit admits and which are safe on a target
region. -/
@[trust_claim] structure Images (kit : SafeKit) {source target : Syntax.Core.Ctx}
    (substitution : Syntax.Binding.Substitution source target) (region : Region target) : Prop where
  admits : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty), kit.Admits (substitution boundVar)
  safe : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty), Safe (substitution boundVar) region

namespace Images

variable {kit : SafeKit} {source target : Syntax.Core.Ctx}
  {substitution : Syntax.Binding.Substitution source target} {region : Region target}

/-- The substituted environment: each variable read as its image's meaning. -/
@[trust_claim] noncomputable def map (images : kit.Images substitution region) :
    Hom region.space (Space.Types.environment source) :=
  assembleOn fun boundVar => (denoteOn (substitution boundVar) region).get (images.safe boundVar)

@[trust_claim] theorem lookup_map (images : kit.Images substitution region) {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var source ty) (point : region.space.Carrier) :
    Space.Types.lookup boundVar (images.map point) =
      meaningOn (substitution boundVar) region (images.safe boundVar) point := by
  rw [meaningOn_eq_get]
  exact lookup_assembleOn _ _ _

/-- Images safe on a region are safe on a smaller one. -/
@[trust_claim] theorem restrict (images : kit.Images substitution region) {smaller : Region target}
    (included : ∀ point, smaller point → region point) : kit.Images substitution smaller :=
  ⟨images.admits, fun boundVar => safe_restrict _ included (images.safe boundVar)⟩

@[trust_claim] theorem map_restrict (images : kit.Images substitution region)
    {smaller : Region target} (included : ∀ point, smaller point → region point)
    (point : smaller.space.Carrier) :
    (images.restrict included).map point = images.map ⟨point.val, included _ point.property⟩ :=
  assembleOn_congr _ _ _ _ fun boundVar => by
    rw [← meaningOn_eq_get, ← meaningOn_eq_get]
    exact denoteOn_coherent (substitution boundVar) _ _ _ _ _ _ rfl

/-- Images beneath one more binder, on a region that projects into theirs. -/
@[trust_claim] theorem lift (images : kit.Images substitution region) {bound : Syntax.Type.Ty}
    {extended : Region (bound :: target)} (projects : ∀ point, extended point → region point.2) :
    kit.Images (substitution.lift (bound := bound)) extended where
  admits := fun boundVar =>
    match boundVar with
    | .head => kit.var _
    | .tail boundVar => kit.weaken (images.admits boundVar)
  safe := fun boundVar =>
    match boundVar with
    | .head => Safe.var _
    | .tail boundVar => kit.weakenOn (images.admits boundVar) projects (images.safe boundVar)

@[trust_claim] theorem map_lift (images : kit.Images substitution region) {bound : Syntax.Type.Ty}
    {extended : Region (bound :: target)} (projects : ∀ point, extended point → region point.2)
    (point : extended.space.Carrier) :
    (images.lift projects).map point =
      (point.val.1, images.map ⟨point.val.2, projects _ point.property⟩) :=
  Prod.ext
    ((congrArg (fun meaning => Hom.toFun meaning point)
        (meaningOn_eq_get (Syntax.Core.Phrase.var .head) extended (Safe.var _))).symm.trans
      (varOn_apply _ _ point))
    (assembleOn_congr _ _ _ _ fun boundVar =>
      kit.weaken_meaning (images.admits boundVar) projects (images.safe boundVar) _ point)

/-- `map_lift` at a point whose tail is a named point of the outer region. -/
@[trust_claim] theorem map_lift_at (images : kit.Images substitution region)
    {bound : Syntax.Type.Ty} {extended : Region (bound :: target)}
    (projects : ∀ point, extended point → region point.2) (point : extended.space.Carrier)
    (inner : region.space.Carrier) (same : point.val.2 = inner.val) :
    (images.lift projects).map point = (point.val.1, images.map inner) :=
  (images.map_lift projects point).trans
    (congrArg (fun environment => (point.val.1, images.map environment)) (Subtype.ext same))

/-- `map_restrict` at a named point of the larger region. -/
@[trust_claim] theorem map_restrict_at (images : kit.Images substitution region)
    {smaller : Region target} (included : ∀ point, smaller point → region point)
    (point : smaller.space.Carrier) (inner : region.space.Carrier) (same : point.val = inner.val) :
    (images.restrict included).map point = images.map inner :=
  (images.map_restrict included point).trans (congrArg images.map.toFun (Subtype.ext same))

end Images

end SafeKit

namespace Region

variable {context other : Syntax.Core.Ctx} {codomain : Space Space.Types.randomSource}

/-- A Boolean case split at two points of two regions, possibly of different
contexts, agrees when the conditions do and the branches agree at the points
over them. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Region.holds_transport {first : Region context}
    {second : Region other} {firstTag : Hom first.space (Space.Types.space .bool)}
    {secondTag : Hom second.space (Space.Types.space .bool)}
    {firstThen : Hom (first.restrict (first.holds firstTag)).space codomain}
    {secondThen : Hom (second.restrict (second.holds secondTag)).space codomain}
    {firstElse : Hom (first.restrict (Measure.Set.complement (first.holds firstTag))).space
      codomain}
    {secondElse : Hom (second.restrict (Measure.Set.complement (second.holds secondTag))).space
      codomain}
    {firstPoint : first.space.Carrier} {secondPoint : second.space.Carrier}
    (tags : firstTag firstPoint = secondTag secondPoint)
    (thens : ∀ firstInner secondInner,
      Subtype.val firstInner = firstPoint.val →
        Subtype.val secondInner = secondPoint.val →
        firstThen firstInner = secondThen secondInner)
    (elses : ∀ firstInner secondInner,
      Subtype.val firstInner = firstPoint.val →
        Subtype.val secondInner = secondPoint.val →
        firstElse firstInner = secondElse secondInner) :
    Hom.cases (first.holds_measurable firstTag) (Hom.comp firstThen (first.restrictMap _))
        (Hom.comp firstElse (first.restrictMap _)) firstPoint =
      Hom.cases (second.holds_measurable secondTag) (Hom.comp secondThen (second.restrictMap _))
        (Hom.comp secondElse (second.restrictMap _)) secondPoint := by
  by_cases member : firstTag firstPoint = true
  · have secondMember : secondTag secondPoint = true := tags ▸ member
    rw [Hom.cases_inside (first.holds_measurable firstTag) _ _ firstPoint member,
      Hom.cases_inside (second.holds_measurable secondTag) _ _ secondPoint secondMember]
    exact thens _ _ rfl rfl
  · have secondMember : ¬secondTag secondPoint = true := tags ▸ member
    rw [Hom.cases_outside (first.holds_measurable firstTag) _ _ firstPoint member,
      Hom.cases_outside (second.holds_measurable secondTag) _ _ secondPoint secondMember]
    exact elses _ _ rfl rfl

/-- A sum case split at two points of two regions, possibly of different
contexts, agrees when the scrutinees do and the branches agree at the points
that pair the same payload with them. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Region.cases_transport
    {left right : Syntax.Type.Ty} {first : Region context} {second : Region other}
    {firstTag : Hom first.space (Space.Types.space (.sum left right))}
    {secondTag : Hom second.space (Space.Types.space (.sum left right))}
    {firstLeft : Hom (first.leftCases firstTag).space codomain}
    {secondLeft : Hom (second.leftCases secondTag).space codomain}
    {firstRight : Hom (first.rightCases firstTag).space codomain}
    {secondRight : Hom (second.rightCases secondTag).space codomain}
    {firstPoint : first.space.Carrier} {secondPoint : second.space.Carrier}
    (tags : firstTag firstPoint = secondTag secondPoint)
    (lefts : ∀ (firstInner : (first.leftCases firstTag).space.Carrier)
      (secondInner : (second.leftCases secondTag).space.Carrier),
      firstInner.val.1 = secondInner.val.1 →
        firstInner.val.2 = firstPoint.val →
        secondInner.val.2 = secondPoint.val →
        firstLeft firstInner = secondLeft secondInner)
    (rights : ∀ (firstInner : (first.rightCases firstTag).space.Carrier)
      (secondInner : (second.rightCases secondTag).space.Carrier),
      firstInner.val.1 = secondInner.val.1 →
        firstInner.val.2 = firstPoint.val →
        secondInner.val.2 = secondPoint.val →
        firstRight firstInner = secondRight secondInner) :
    Hom.cases (Hom.leftRegion_measurable firstTag)
        (Hom.comp firstLeft (first.leftCasesMap firstTag))
        (Hom.comp firstRight (first.rightCasesMap firstTag)) firstPoint =
      Hom.cases (Hom.leftRegion_measurable secondTag)
        (Hom.comp secondLeft (second.leftCasesMap secondTag))
        (Hom.comp secondRight (second.rightCasesMap secondTag)) secondPoint := by
  by_cases member : Hom.leftRegion firstTag firstPoint
  · have secondMember : Hom.leftRegion secondTag secondPoint := by
      show (secondTag secondPoint).isLeft = true
      rw [← tags]
      exact member
    rw [Hom.cases_inside (Hom.leftRegion_measurable firstTag) _ _ firstPoint member,
      Hom.cases_inside (Hom.leftRegion_measurable secondTag) _ _ secondPoint secondMember]
    refine lefts _ _ ?_ rfl rfl
    exact Sum.inl.inj ((Hom.leftPayload_spec firstTag ⟨firstPoint, member⟩).symm.trans
      (tags.trans (Hom.leftPayload_spec secondTag ⟨secondPoint, secondMember⟩)))
  · have secondMember : ¬Hom.leftRegion secondTag secondPoint := by
      show ¬(secondTag secondPoint).isLeft = true
      rw [← tags]
      exact member
    rw [Hom.cases_outside (Hom.leftRegion_measurable firstTag) _ _ firstPoint member,
      Hom.cases_outside (Hom.leftRegion_measurable secondTag) _ _ secondPoint secondMember]
    refine rights _ _ ?_ rfl rfl
    exact Sum.inr.inj ((Hom.rightPayload_spec firstTag ⟨firstPoint, member⟩).symm.trans
      (tags.trans (Hom.rightPayload_spec secondTag ⟨secondPoint, secondMember⟩)))

end Region

/-- A reading's law at two equal points. -/
@[trust_claim] theorem operator_congr {X Y U V : Space Space.Types.randomSource}
    (reading : SFinite.PositiveMap X Y U V) (family : SFinite.FamilyHom X Y)
    {first second : U.Carrier} (same : first = second) :
    reading.operator family first = reading.operator family second :=
  congrArg (reading.operator family).toFun same

/-- A partial renaming that defines every variable renames. -/
@[trust_claim] theorem renameOption_total {source target : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment)
    (rename : Syntax.Binding.Renaming source target) :
    Syntax.Binding.PartialRenaming.renameOption phrase
        (fun {_} boundVar => some (rename boundVar)) = some (phrase.rename rename) := by
  have mapped := Syntax.Binding.PartialRenaming.rename_renameOption phrase
    (fun {_} boundVar => some boundVar) rename (fun {_} boundVar => some (rename boundVar))
    (fun _ => rfl)
  rw [Syntax.Binding.PartialRenaming.renameOption_identity] at mapped
  exact mapped.symm

/-- What a substitution under a `fix` reads from the enclosing `fix`: the outer
substitution, its images on the target region, the source region they map
into, and the source invariant with the target invariant that pulls it back. -/
@[trust_claim] structure FixOuter (kit : SafeKit) (state result : Syntax.Type.Ty) (context target : Syntax.Core.Ctx) where
  substitution : Syntax.Binding.Substitution context target
  region : Region target
  images : kit.Images substitution region
  sourceRegion : Region context
  maps : ∀ point, sourceRegion (images.map point)
  invariant : Invariant state context
  measurable : Invariant.MeasurableOver invariant sourceRegion
  targetInvariant : Invariant state target
  invariantMaps : ∀ point, targetInvariant point ↔
    ∃ member : region point.2, invariant (point.1, images.map ⟨point.2, member⟩)

/-- A target invariant point and the source invariant point it pulls back. -/
def FixRelated {kit : SafeKit} {state result : Syntax.Type.Ty} {context target : Syntax.Core.Ctx}
    (outer : FixOuter kit state result context target)
    (targetState : (Invariant.space outer.targetInvariant).Carrier)
    (state : (Invariant.space outer.invariant).Carrier) : Prop :=
  ∃ member : outer.region targetState.val.2,
    state.val = (targetState.val.1, outer.images.map ⟨targetState.val.2, member⟩)

/-- How a `fix` body's scope moves under a substitution: `again` goes to
`again`, an erased substitution relates the erased contexts, and the outer
environment is read through the outer images. -/
@[trust_claim] structure _root_.RePPL.Ch.Meaning.Safe.FixScope.Substitutes {kit : SafeKit} {state result : Syntax.Type.Ty}
    {context target current targetCurrent : Syntax.Core.Ctx} (scope : FixScope state result context current)
    (targetScope : FixScope state result target targetCurrent)
    (substitution : Syntax.Binding.Substitution current targetCurrent)
    {outerSubstitution : Syntax.Binding.Substitution context target} {outerRegion : Region target}
    (outerImages : kit.Images outerSubstitution outerRegion) {region : Region targetCurrent}
    (images : kit.Images substitution region) : Prop where
  again : substitution scope.again = .var targetScope.again
  erases : ∃ erased : Syntax.Binding.Substitution scope.erased targetScope.erased,
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var current ty),
      Syntax.Binding.PartialRenaming.renameOption (substitution boundVar) targetScope.drop =
        (scope.drop boundVar).map (fun image => erased image)
  outerInside : ∀ point, region point → outerRegion (targetScope.outer point)
  outer : ∀ point : region.space.Carrier, scope.outer (images.map point) =
    outerImages.map ⟨targetScope.outer point.val, outerInside _ point.property⟩

namespace FixScope.Substitutes

variable {kit : SafeKit} {state result : Syntax.Type.Ty}
  {context target current targetCurrent : Syntax.Core.Ctx}
  {scope : FixScope state result context current}
  {targetScope : FixScope state result target targetCurrent}
  {substitution : Syntax.Binding.Substitution current targetCurrent}
  {outerSubstitution : Syntax.Binding.Substitution context target} {outerRegion : Region target}
  {outerImages : kit.Images outerSubstitution outerRegion} {region : Region targetCurrent}
  {images : kit.Images substitution region}

/-- A substituted phrase names `again` exactly when the phrase does. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FixScope.Substitutes.omits
    (substitutes : FixScope.Substitutes scope targetScope substitution outerImages images)
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase current judgment) :
    targetScope.omits (phrase.subst substitution) = scope.omits phrase := by
  obtain ⟨erased, agree⟩ := substitutes.erases
  unfold FixScope.omits
  rw [Syntax.Binding.PartialRenaming.renameOption_subst phrase scope.drop targetScope.drop
      substitution erased agree]
  cases Syntax.Binding.PartialRenaming.renameOption phrase scope.drop <;> rfl

/-- Beneath one more binder. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FixScope.Substitutes.cons
    (substitutes : FixScope.Substitutes scope targetScope substitution outerImages images)
    (first : Syntax.Type.Ty) {extended : Region (first :: targetCurrent)}
    (projects : ∀ point, extended point → region point.2) :
    FixScope.Substitutes (scope.cons first) (targetScope.cons first)
      (substitution.lift (bound := first)) outerImages (images.lift projects) where
  again := by
    show (substitution scope.again).weaken first = _
    rw [substitutes.again]
    rfl
  erases := by
    obtain ⟨erased, agree⟩ := substitutes.erases
    exact ⟨erased.lift, Syntax.Binding.PartialRenaming.lift_substitution_agree _ _ _ _ agree⟩
  outerInside := fun _ member => substitutes.outerInside _ (projects _ member)
  outer := fun point =>
    (congrArg
        (fun values : (Space.Types.environment (first :: current)).Carrier => scope.outer values.2)
        (images.map_lift projects point)).trans
      (substitutes.outer ⟨point.val.2, projects _ point.property⟩)

end FixScope.Substitutes

/-- A `fix` body's own scope moves under the outer substitution lifted past
the state and `again`. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FixScope.Substitutes.root {kit : SafeKit}
    {state result : Syntax.Type.Ty} {context target : Syntax.Core.Ctx}
    {substitution : Syntax.Binding.Substitution context target} {outerRegion : Region target}
    (outerImages : kit.Images substitution outerRegion)
    {region : Region (state :: .arrow state (.thunk .sfin result) :: target)}
    (projects : ∀ point, region point → outerRegion point.2.2) :
    FixScope.Substitutes (FixScope.root state result context) (FixScope.root state result target)
      (Syntax.Binding.Substitution.lift substitution.lift) outerImages
      ((outerImages.lift (extended := outerRegion.extend (.arrow state (.thunk .sfin result)))
          fun _ member => member).lift
        (extended := region) projects) where
  again := rfl
  erases :=
    ⟨substitution.lift, fun boundVar =>
      match boundVar with
      | .head => rfl
      | .tail .head => rfl
      | .tail (.tail outerVar) => by
          simp only [Syntax.Binding.Substitution.lift, Syntax.Core.Phrase.weaken]
          rw [Syntax.Binding.PartialRenaming.renameOption_rename _
              (Syntax.Binding.Renaming.weaken state) _
              (fun {_} boundVar => (FixScope.root state result target).drop (.tail boundVar))
              (by intro _ _; rfl)]
          rw [Syntax.Binding.PartialRenaming.renameOption_rename _
              (Syntax.Binding.Renaming.weaken _) _
              (fun {_} boundVar => some (Syntax.Binding.Renaming.weaken state boundVar))
              (by intro _ boundVar; exact FixScope.root_drop_outer boundVar)]
          rw [renameOption_total, FixScope.root_drop_outer]
          rfl⟩
  outerInside := fun _ member => projects _ member
  outer := fun point =>
    congrArg (fun values : (Space.Types.environment
        (state :: .arrow state (.thunk .sfin result) :: context)).Carrier =>
          values.2.2)
      ((SafeKit.Images.map_lift
          (outerImages.lift (extended := outerRegion.extend (.arrow state (.thunk .sfin result)))
            fun _ member => member)
          projects point).trans
        (congrArg (Prod.mk point.val.1)
          (SafeKit.Images.map_lift outerImages
            (extended := outerRegion.extend (.arrow state (.thunk .sfin result)))
            (fun _ member => member) ⟨point.val.2, projects _ point.property⟩)))

/-- What a `fix` reading and its substituted reading agree on, by judgment.
Code readings give equal laws at a target point and the source point under it,
at approximants that agree at related invariant points on the fiber of the
target point's outer environment. Call targets are related, on that fiber. -/
@[reducible] def FixTransport {state result : Syntax.Type.Ty}
    {context target current targetCurrent : Syntax.Core.Ctx} {invariant : Invariant state context}
    {targetInvariant : Invariant state target}
    (related : (Invariant.space targetInvariant).Carrier →
      (Invariant.space invariant).Carrier →
      Prop)
    (outerOf : Hom (Space.Types.environment targetCurrent) (Space.Types.environment target))
    {region : Region current} {targetRegion : Region targetCurrent}
    (map : targetRegion.space.Carrier → region.space.Carrier) :
    (judgment : Syntax.Core.Judgment) →
      FixReading (result := result) targetInvariant targetRegion judgment →
      FixReading (result := result) invariant region judgment →
      Prop
  | .code _ _, targetReading, reading =>
      ∀ (point : targetRegion.space.Carrier)
        (targetFamily : SFinite.FamilyHom (Invariant.space targetInvariant)
          (Space.Types.space result))
        (family : SFinite.FamilyHom (Invariant.space invariant) (Space.Types.space result)),
        (∀ targetState state,
            related targetState state →
              targetState.val.2 = outerOf point.val →
              targetFamily targetState = family state) →
          targetReading.operator targetFamily point = reading.operator family (map point)
  | .val _, targetTarget, sourceTarget =>
      ∀ point,
        related (targetTarget point) (sourceTarget (map point)) ∧
          (targetTarget point).val.2 = outerOf point.val
  | .args _, _, _ => True

/-- A `fix` body's code child moves under a substitution when its own law and
its open reading do. Both sides take the same branch, because a substituted
phrase names `again` exactly when the phrase does. -/
@[trust_claim] theorem fixChild_subst {state result : Syntax.Type.Ty}
    {context target current targetCurrent : Syntax.Core.Ctx} {invariant : Invariant state context}
    {targetInvariant : Invariant state target} {region : Region current}
    {targetRegion : Region targetCurrent}
    (related : (Invariant.space targetInvariant).Carrier →
      (Invariant.space invariant).Carrier →
      Prop)
    (outerOf : Hom (Space.Types.environment targetCurrent) (Space.Types.environment target))
    (map : targetRegion.space.Carrier → region.space.Carrier)
    (scope : FixScope state result context current)
    (targetScope : FixScope state result target targetCurrent) {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} (phrase : Syntax.Core.Phrase current (.code grade ty))
    (targetPhrase : Syntax.Core.Phrase targetCurrent (.code grade ty))
    {own : Space.Values.Denotation
      (Hom region.space (Space.Monad.laws grade (Space.Types.space ty)))}
    {targetOwn : Space.Values.Denotation
      (Hom targetRegion.space (Space.Monad.laws grade (Space.Types.space ty)))}
    {opened : Space.Values.Denotation
      (FixReading (result := result) invariant region (.code grade ty))}
    {targetOpened : Space.Values.Denotation
      (FixReading (result := result) targetInvariant targetRegion (.code grade ty))}
    (omits : targetScope.omits targetPhrase = scope.omits phrase)
    (owns : ∀ ownExists : own.Dom,
      ∃ targetExists : targetOwn.Dom,
        ∀ point, targetOwn.get targetExists point = own.get ownExists (map point))
    (opens : ∀ openExists : opened.Dom,
      ∃ targetExists : targetOpened.Dom,
        FixTransport related outerOf map (.code grade ty) (targetOpened.get targetExists)
          (opened.get openExists))
    (exists_ : (fixChild scope phrase own opened).Dom) :
    ∃ targetExists : (fixChild targetScope targetPhrase targetOwn targetOpened).Dom,
      FixTransport related outerOf map (.code grade ty)
        ((fixChild targetScope targetPhrase targetOwn targetOpened).get targetExists)
        ((fixChild scope phrase own opened).get exists_) := by
  revert exists_
  unfold fixChild
  rw [omits]
  split
  · intro exists_
    obtain ⟨targetExists, equal⟩ := owns exists_
    exact ⟨targetExists,
      fun point _ _ _ => congrArg (Space.Monad.Laws.embed grade _).toFun (equal point)⟩
  · intro exists_
    exact opens exists_

mutual

/-- Suppose the substitution's images are safe on the target region and take
it into a region where the phrase is safe. Then the substituted phrase is safe
on the target region and has the original meaning at the substituted
environment. -/
@[trust_claim] theorem denoteOn_subst (kit : SafeKit) :
    {source : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase source judgment) →
      {target : Syntax.Core.Ctx} →
      (substitution : Syntax.Binding.Substitution source target) →
      (region : Region source) →
      (targetRegion : Region target) →
      (images : kit.Images substitution targetRegion) →
      (maps : ∀ point, region (images.map point)) →
      (safe : Safe phrase region) →
      ∃ substituted : Safe (phrase.subst substitution) targetRegion,
        ∀ point,
          meaningOn (phrase.subst substitution) targetRegion substituted point =
            meaningOn phrase region safe ⟨images.map point, maps point⟩
  | _, _, .var boundVar, _ =>
      fun _ _ _ images maps safe =>
        ⟨images.safe boundVar,
          fun point =>
            (SafeKit.Images.lookup_map images boundVar point).symm.trans
              (varOn_apply boundVar safe ⟨images.map point, maps point⟩).symm⟩
  | _, _, .unit, _ =>
      fun _ _ _ _ _ safe =>
        ⟨Safe.unit, fun _ => (unitOn_apply _ _).trans (unitOn_apply safe _).symm⟩
  | _, _, .literal form value, _ =>
      fun _ _ _ _ _ safe =>
        ⟨Safe.literal form value,
          fun _ => (literalOn_apply form value _ _).trans (literalOn_apply form value safe _).symm⟩
  | _, _, .nullary op, _ =>
      fun _ _ _ _ _ safe =>
        ⟨Safe.nullary op, fun _ => (nullaryOn_apply op _ _).trans (nullaryOn_apply op safe _).symm⟩
  | _, _, .argsNil, _ =>
      fun _ _ _ _ _ safe =>
        ⟨Safe.argsNil, fun _ => (argsNilOn_apply _ _).trans (argsNilOn_apply safe _).symm⟩
  | _, _, .fail, _ =>
      fun _ _ _ _ _ safe =>
        ⟨Safe.failOn, fun _ => (failOn_apply _ _).trans (failOn_apply safe _).symm⟩
  | _, _, .atomEq left right, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨leftSafe, leftEq⟩ :=
          denoteOn_subst kit left substitution region targetRegion images maps safe.atomEq_left
        obtain ⟨rightSafe, rightEq⟩ :=
          denoteOn_subst kit right substitution region targetRegion images maps safe.atomEq_right
        dsimp only [phrase_walk]
        exact ⟨Safe.atomEq leftSafe rightSafe,
          fun point =>
            (atomEqOn_apply _ _ _ leftSafe rightSafe point).trans
              ((congr (congrArg (fun left right => Space.Atoms.atomEq (left, right)) (leftEq point))
                  (rightEq point)).trans
                (atomEqOn_apply _ _ safe safe.atomEq_left safe.atomEq_right _).symm)⟩
  | _, _, .indexEq left right, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨leftSafe, leftEq⟩ :=
          denoteOn_subst kit left substitution region targetRegion images maps safe.indexEq_left
        obtain ⟨rightSafe, rightEq⟩ :=
          denoteOn_subst kit right substitution region targetRegion images maps safe.indexEq_right
        dsimp only [phrase_walk]
        exact ⟨Safe.indexEq leftSafe rightSafe,
          fun point =>
            (indexEqOn_apply _ _ _ leftSafe rightSafe point).trans
              ((congr
                  (congrArg (fun left right => Space.Atoms.indexEq _ (left, right)) (leftEq point))
                  (rightEq point)).trans
                (indexEqOn_apply _ _ safe safe.indexEq_left safe.indexEq_right _).symm)⟩
  | _, _, .indexArith op left right, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨leftSafe, leftEq⟩ :=
          denoteOn_subst kit left substitution region targetRegion images maps safe.indexArith_left
        obtain ⟨rightSafe, rightEq⟩ :=
          denoteOn_subst kit right substitution region targetRegion images maps safe.indexArith_right
        dsimp only [phrase_walk]
        exact ⟨Safe.indexArith op leftSafe rightSafe,
          fun point =>
            (indexArithOn_apply _ _ _ _ leftSafe rightSafe point).trans
              ((congr
                  (congrArg (fun left right => Space.Atoms.indexArith op (left, right))
                    (leftEq point))
                  (rightEq point)).trans
                (indexArithOn_apply _ _ _ safe safe.indexArith_left safe.indexArith_right _).symm)⟩
  | _, _, .unary op child, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨childSafe, childEq⟩ :=
          denoteOn_subst kit child substitution region targetRegion images maps safe.unary_operand
        dsimp only [phrase_walk]
        exact ⟨Safe.unary op childSafe,
          fun point =>
            (unaryOn_apply _ _ _ childSafe point).trans
              ((congrArg (Space.Operations.unaryValue op) (childEq point)).trans
                (unaryOn_apply _ _ safe safe.unary_operand _).symm)⟩
  | _, _, .binary op left right, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨leftSafe, leftEq⟩ :=
          denoteOn_subst kit left substitution region targetRegion images maps safe.binary_left
        obtain ⟨rightSafe, rightEq⟩ :=
          denoteOn_subst kit right substitution region targetRegion images maps safe.binary_right
        dsimp only [phrase_walk]
        exact ⟨Safe.binary op leftSafe rightSafe,
          fun point =>
            (binaryOn_apply _ _ _ _ leftSafe rightSafe point).trans
              ((congr
                  (congrArg (fun left right => Space.Operations.binaryValue op (left, right))
                    (leftEq point))
                  (rightEq point)).trans
                (binaryOn_apply _ _ _ safe safe.binary_left safe.binary_right _).symm)⟩
  | _, _, .pair left right, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨leftSafe, leftEq⟩ :=
          denoteOn_subst kit left substitution region targetRegion images maps safe.pair_first
        obtain ⟨rightSafe, rightEq⟩ :=
          denoteOn_subst kit right substitution region targetRegion images maps safe.pair_second
        dsimp only [phrase_walk]
        exact ⟨Safe.pair leftSafe rightSafe,
          fun point =>
            (pairOn_apply _ _ _ leftSafe rightSafe point).trans
              ((congr (congrArg (Prod.mk) (leftEq point)) (rightEq point)).trans
                (pairOn_apply _ _ safe safe.pair_first safe.pair_second _).symm)⟩
  | _, _, .projectFirst child, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨childSafe, childEq⟩ :=
          denoteOn_subst kit child substitution region targetRegion images maps
            safe.projectFirst_child
        dsimp only [phrase_walk]
        exact ⟨Safe.projectFirst childSafe,
          fun point =>
            (projectFirstOn_apply _ _ childSafe point).trans
              ((congrArg Prod.fst (childEq point)).trans
                (projectFirstOn_apply _ safe safe.projectFirst_child _).symm)⟩
  | _, _, .projectSecond child, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨childSafe, childEq⟩ :=
          denoteOn_subst kit child substitution region targetRegion images maps
            safe.projectSecond_child
        dsimp only [phrase_walk]
        exact ⟨Safe.projectSecond childSafe,
          fun point =>
            (projectSecondOn_apply _ _ childSafe point).trans
              ((congrArg Prod.snd (childEq point)).trans
                (projectSecondOn_apply _ safe safe.projectSecond_child _).symm)⟩
  | _, _, .inl child, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨childSafe, childEq⟩ :=
          denoteOn_subst kit child substitution region targetRegion images maps safe.inl_child
        dsimp only [phrase_walk]
        exact ⟨Safe.inl childSafe,
          fun point =>
            (inlOn_apply _ _ childSafe point).trans
              ((congrArg Sum.inl (childEq point)).trans (inlOn_apply _ safe safe.inl_child _).symm)⟩
  | _, _, .inr child, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨childSafe, childEq⟩ :=
          denoteOn_subst kit child substitution region targetRegion images maps safe.inr_child
        dsimp only [phrase_walk]
        exact ⟨Safe.inr childSafe,
          fun point =>
            (inrOn_apply _ _ childSafe point).trans
              ((congrArg Sum.inr (childEq point)).trans (inrOn_apply _ safe safe.inr_child _).symm)⟩
  | _, _, .valueSumCases scrutinee onLeft onRight, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨tagSafe, tagEq⟩ := denoteOn_subst kit scrutinee substitution region targetRegion
          images maps safe.valueSumCases_scrutinee
        have leftProjects : ∀ point,
            (targetRegion.leftCases (meaningOn (scrutinee.subst substitution) targetRegion tagSafe))
                point → targetRegion point.2 := fun _ member => member.1
        have rightProjects : ∀ point,
            (targetRegion.rightCases
                  (meaningOn (scrutinee.subst substitution) targetRegion tagSafe))
                point → targetRegion point.2 := fun _ member => member.1
        have leftMaps : ∀ point,
            (region.leftCases (meaningOn scrutinee region safe.valueSumCases_scrutinee))
              ((images.lift leftProjects).map point) := fun point => by
          obtain ⟨inside, tagged⟩ := point.property
          rw [SafeKit.Images.map_lift_at images leftProjects point ⟨point.val.2, inside⟩ rfl]
          exact ⟨maps _, (tagEq ⟨point.val.2, inside⟩).symm.trans tagged⟩
        have rightMaps : ∀ point,
            (region.rightCases (meaningOn scrutinee region safe.valueSumCases_scrutinee))
              ((images.lift rightProjects).map point) := fun point => by
          obtain ⟨inside, tagged⟩ := point.property
          rw [SafeKit.Images.map_lift_at images rightProjects point ⟨point.val.2, inside⟩ rfl]
          exact ⟨maps _, (tagEq ⟨point.val.2, inside⟩).symm.trans tagged⟩
        obtain ⟨leftSafe, leftEq⟩ := denoteOn_subst kit onLeft substitution.lift _ _
          (images.lift leftProjects) leftMaps safe.valueSumCases_first
        obtain ⟨rightSafe, rightEq⟩ := denoteOn_subst kit onRight substitution.lift _ _
          (images.lift rightProjects) rightMaps safe.valueSumCases_second
        dsimp only [phrase_walk]
        refine ⟨Safe.valueSumCasesOn tagSafe leftSafe rightSafe, fun point => ?_⟩
        refine (valueSumCasesOn_apply _ _ _ _ tagSafe leftSafe rightSafe point).trans (Eq.trans ?_
          (valueSumCasesOn_apply _ _ _ safe safe.valueSumCases_scrutinee safe.valueSumCases_first
            safe.valueSumCases_second _).symm)
        exact Region.cases_transport (tagEq point)
          (fun inner sourceInner payload sameEnvironment sameSource =>
            (leftEq inner).trans (congrArg _
              (Subtype.ext
                ((SafeKit.Images.map_lift_at images leftProjects inner point sameEnvironment).trans
                  (Prod.ext payload sameSource.symm)))))
          (fun inner sourceInner payload sameEnvironment sameSource =>
            (rightEq inner).trans (congrArg _
              (Subtype.ext
                ((SafeKit.Images.map_lift_at images rightProjects inner point sameEnvironment).trans
                  (Prod.ext payload sameSource.symm)))))
  | _, _, .lam (argument := argument) body, _ =>
      fun substitution region targetRegion images maps safe => by
        have extends_ : ∀ point,
            targetRegion.extend argument point → targetRegion point.2 := fun _ member => member
        have bodyMaps : ∀ point,
            region.extend argument ((images.lift extends_).map point) := fun point => by
          rw [SafeKit.Images.map_lift_at images extends_ point ⟨point.val.2, point.property⟩ rfl]
          exact maps _
        obtain ⟨bodySafe, bodyEq⟩ := denoteOn_subst kit body substitution.lift _ _ _ bodyMaps
          safe.lam_body
        dsimp only [phrase_walk]
        exact ⟨Safe.lamOn bodySafe,
          fun point =>
            Hom.ext fun value =>
              (lamOn_apply _ _ bodySafe point value).trans
                (((bodyEq ⟨(value, point.val), point.property⟩).trans (congrArg _
                    (Subtype.ext (SafeKit.Images.map_lift_at images extends_
                      ⟨(value, point.val), point.property⟩ point rfl)))).trans
                  (lamOn_apply _ safe safe.lam_body _ value).symm)⟩
  | _, _, .app function argument, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨functionSafe, functionEq⟩ :=
          denoteOn_subst kit function substitution region targetRegion images maps safe.app_function
        obtain ⟨argumentSafe, argumentEq⟩ :=
          denoteOn_subst kit argument substitution region targetRegion images maps safe.app_argument
        dsimp only [phrase_walk]
        exact ⟨Safe.app functionSafe argumentSafe,
          fun point =>
            (appOn_apply _ _ _ functionSafe argumentSafe point).trans
              ((congr
                  (congrArg (fun function argument => Space.evaluate _ _ (function, argument))
                    (functionEq point))
                  (argumentEq point)).trans
                (appOn_apply _ _ safe safe.app_function safe.app_argument _).symm)⟩
  | _, _, .ite condition onTrue onFalse, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨tagSafe, tagEq⟩ :=
          denoteOn_subst kit condition substitution region targetRegion images maps safe.ite_condition
        have trueIncluded : ∀ point,
            (targetRegion.restrict (targetRegion.holds
                  (meaningOn (condition.subst substitution) targetRegion tagSafe)))
                point → targetRegion point := fun _ member => by
          obtain ⟨inside, _⟩ := member
          exact inside
        have falseIncluded : ∀ point,
            (targetRegion.restrict (Measure.Set.complement (targetRegion.holds
                  (meaningOn (condition.subst substitution) targetRegion tagSafe))))
                point → targetRegion point := fun _ member => by
          obtain ⟨inside, _⟩ := member
          exact inside
        have trueMaps : ∀ point,
            (region.restrict (region.holds (meaningOn condition region safe.ite_condition)))
              ((images.restrict trueIncluded).map point) := fun point => by
          obtain ⟨inside, holds⟩ := point.property
          rw [SafeKit.Images.map_restrict_at images trueIncluded point ⟨point.val, inside⟩ rfl]
          exact ⟨maps _, (tagEq ⟨point.val, inside⟩).symm.trans holds⟩
        have falseMaps : ∀ point,
            (region.restrict (Measure.Set.complement
                (region.holds (meaningOn condition region safe.ite_condition))))
              ((images.restrict falseIncluded).map point) := fun point => by
          obtain ⟨inside, fails⟩ := point.property
          rw [SafeKit.Images.map_restrict_at images falseIncluded point ⟨point.val, inside⟩ rfl]
          exact ⟨maps _, fun holds => fails ((tagEq ⟨point.val, inside⟩).trans holds)⟩
        obtain ⟨trueSafe, trueEq⟩ := denoteOn_subst kit onTrue substitution _ _
          (images.restrict trueIncluded) trueMaps safe.ite_first
        obtain ⟨falseSafe, falseEq⟩ := denoteOn_subst kit onFalse substitution _ _
          (images.restrict falseIncluded) falseMaps safe.ite_second
        dsimp only [phrase_walk]
        refine ⟨Safe.iteOn tagSafe trueSafe falseSafe, fun point => ?_⟩
        refine (iteOn_apply _ _ _ _ tagSafe trueSafe falseSafe point).trans (Eq.trans ?_
          (iteOn_apply _ _ _ safe safe.ite_condition safe.ite_first safe.ite_second _).symm)
        exact Region.holds_transport (tagEq point)
          (fun inner sourceInner sameEnvironment sameSource =>
            (trueEq inner).trans (congrArg _
              (Subtype.ext
                ((SafeKit.Images.map_restrict_at images trueIncluded inner point
                    sameEnvironment).trans
                  sameSource.symm))))
          (fun inner sourceInner sameEnvironment sameSource =>
            (falseEq inner).trans (congrArg _
              (Subtype.ext
                ((SafeKit.Images.map_restrict_at images falseIncluded inner point
                    sameEnvironment).trans
                  sameSource.symm))))
  | _, _, .reduce (shape := shape) op numeric child, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨childSafe, childEq⟩ :=
          denoteOn_subst kit child substitution region targetRegion images maps safe.reduce_child
        dsimp only [phrase_walk]
        exact ⟨Safe.reduce op numeric childSafe,
          fun point =>
            (reduceOn_apply _ _ _ _ childSafe point).trans
              ((congrArg (Space.Operations.reduce shape op numeric) (childEq point)).trans
                (reduceOn_apply _ _ _ safe safe.reduce_child _).symm)⟩
  | _, _, .tabulate (shape := shape) body, _ =>
      fun substitution region targetRegion images maps safe => by
        have extends_ : ∀ point,
            targetRegion.extend (.index shape) point → targetRegion point.2 := fun _ member =>
              member
        have bodyMaps : ∀ point,
            region.extend (.index shape) ((images.lift extends_).map point) := fun point => by
          rw [SafeKit.Images.map_lift_at images extends_ point ⟨point.val.2, point.property⟩ rfl]
          exact maps _
        obtain ⟨bodySafe, bodyEq⟩ := denoteOn_subst kit body substitution.lift _ _ _ bodyMaps
          safe.tabulate_body
        dsimp only [phrase_walk]
        exact ⟨Safe.tabulateOn bodySafe,
          fun point =>
            Hom.ext fun value =>
              (tabulateOn_apply _ _ bodySafe point value).trans
                (((bodyEq ⟨(value, point.val), point.property⟩).trans (congrArg _
                    (Subtype.ext (SafeKit.Images.map_lift_at images extends_
                      ⟨(value, point.val), point.property⟩ point rfl)))).trans
                  (tabulateOn_apply _ safe safe.tabulate_body _ value).symm)⟩
  | _, _, .tensorIndex tensor index, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨tensorSafe, tensorEq⟩ :=
          denoteOn_subst kit tensor substitution region targetRegion images maps
            safe.tensorIndex_tensor
        obtain ⟨indexSafe, indexEq⟩ :=
          denoteOn_subst kit index substitution region targetRegion images maps safe.tensorIndex_index
        dsimp only [phrase_walk]
        exact ⟨Safe.tensorIndex tensorSafe indexSafe,
          fun point =>
            (tensorIndexOn_apply _ _ _ tensorSafe indexSafe point).trans
              ((congr
                  (congrArg (fun tensor index => Space.evaluate _ _ (tensor, index))
                    (tensorEq point))
                  (indexEq point)).trans
                (tensorIndexOn_apply _ _ safe safe.tensorIndex_tensor safe.tensorIndex_index
                  _).symm)⟩
  | _, _, .dotGeneral spec numeric valid lhs rhs, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨lhsSafe, lhsEq⟩ :=
          denoteOn_subst kit lhs substitution region targetRegion images maps safe.dotGeneral_lhs
        obtain ⟨rhsSafe, rhsEq⟩ :=
          denoteOn_subst kit rhs substitution region targetRegion images maps safe.dotGeneral_rhs
        dsimp only [phrase_walk]
        exact ⟨Safe.dotGeneral spec numeric valid lhsSafe rhsSafe,
          fun point =>
            (dotGeneralOn_apply spec numeric valid _ _ _ lhsSafe rhsSafe point).trans
              ((congrArg (Space.Operations.dotGeneral spec numeric valid.down).toFun
                  (Prod.ext (lhsEq point) (rhsEq point))).trans
                (dotGeneralOn_apply spec numeric valid _ _ safe safe.dotGeneral_lhs
                  safe.dotGeneral_rhs _).symm)⟩
  | _, _, .scatterAdd numeric baseTensor indices updates, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨baseSafe, baseEq⟩ :=
          denoteOn_subst kit baseTensor substitution region targetRegion images maps
            safe.scatterAdd_base
        obtain ⟨indicesSafe, indicesEq⟩ :=
          denoteOn_subst kit indices substitution region targetRegion images maps
            safe.scatterAdd_indices
        obtain ⟨updatesSafe, updatesEq⟩ :=
          denoteOn_subst kit updates substitution region targetRegion images maps
            safe.scatterAdd_updates
        dsimp only [phrase_walk]
        exact ⟨Safe.scatterAdd numeric baseSafe indicesSafe updatesSafe,
          fun point =>
            (scatterAddOn_apply numeric _ _ _ _ baseSafe indicesSafe updatesSafe point).trans
              ((congrArg (Space.Operations.scatterAdd numeric).toFun
                  (Prod.ext (baseEq point) (Prod.ext (indicesEq point) (updatesEq point)))).trans
                (scatterAddOn_apply numeric _ _ _ safe safe.scatterAdd_base safe.scatterAdd_indices
                  safe.scatterAdd_updates _).symm)⟩
  | _, _, .roll child, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨childSafe, childEq⟩ :=
          denoteOn_subst kit child substitution region targetRegion images maps safe.roll_child
        dsimp only [phrase_walk]
        refine ⟨Safe.roll childSafe, fun point => ?_⟩
        refine (rollOn_apply _ _ childSafe point).trans
          (Eq.trans ?_ (rollOn_apply _ safe safe.roll_child _).symm)
        rw [childEq point]
  | _, _, .unroll child ⟨rfl⟩, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨childSafe, childEq⟩ :=
          denoteOn_subst kit child substitution region targetRegion images maps safe.unroll_child
        dsimp only [phrase_walk]
        refine ⟨Safe.unroll childSafe, fun point => ?_⟩
        refine (unrollOn_apply _ _ childSafe point).trans
          (Eq.trans ?_ (unrollOn_apply _ safe safe.unroll_child _).symm)
        rw [childEq point]
  | _, _, .fold algebra tree ⟨rfl⟩, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨algebraSafe, algebraEq⟩ := denoteOn_subst kit algebra substitution region
          targetRegion images maps safe.fold_algebra
        obtain ⟨treeSafe, treeEq⟩ :=
          denoteOn_subst kit tree substitution region targetRegion images maps safe.fold_tree
        dsimp only [phrase_walk]
        refine ⟨Safe.fold algebraSafe treeSafe, fun point => ?_⟩
        refine (foldOn_apply _ _ _ algebraSafe treeSafe point).trans
          (Eq.trans ?_ (foldOn_apply _ _ safe safe.fold_algebra safe.fold_tree _).symm)
        rw [algebraEq point, treeEq point]
  | _, _, .argsCons head rest, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨headSafe, headEq⟩ :=
          denoteOn_subst kit head substitution region targetRegion images maps safe.argsCons_first
        obtain ⟨restSafe, restEq⟩ :=
          denoteOn_subst kit rest substitution region targetRegion images maps safe.argsCons_rest
        dsimp only [phrase_walk]
        exact ⟨Safe.argsCons headSafe restSafe,
          fun point =>
            (argsConsOn_apply _ _ _ headSafe restSafe point).trans
              ((congr (congrArg (Prod.mk) (headEq point)) (restEq point)).trans
                (argsConsOn_apply _ _ safe safe.argsCons_first safe.argsCons_rest _).symm)⟩
  | _, _, .thunk body, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨bodySafe, bodyEq⟩ :=
          denoteOn_subst kit body substitution region targetRegion images maps safe.thunk_body
        dsimp only [phrase_walk]
        exact ⟨Safe.thunk bodySafe,
          fun point =>
            (thunkOn_apply _ _ bodySafe point).trans
              ((bodyEq point).trans (thunkOn_apply _ safe safe.thunk_body _).symm)⟩
  | _, _, .ret value, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨valueSafe, valueEq⟩ :=
          denoteOn_subst kit value substitution region targetRegion images maps safe.ret_value
        dsimp only [phrase_walk]
        exact ⟨Safe.ret valueSafe,
          fun point =>
            (ret_apply _ _ point).trans
              ((congrArg (Space.Monad.Laws.unit .prob _) (valueEq point)).trans
                (ret_apply _ safe _).symm)⟩
  | _, _, .prim primitive arguments, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨argumentsSafe, argumentsEq⟩ :=
          denoteOn_subst kit arguments substitution region targetRegion images maps
            safe.prim_arguments
        dsimp only [phrase_walk]
        exact ⟨Safe.prim primitive argumentsSafe,
          fun point =>
            (primOn_apply _ _ _ argumentsSafe point).trans
              ((congrArg (Space.Primitive.primitiveValue primitive) (argumentsEq point)).trans
                (primOn_apply _ _ safe safe.prim_arguments _).symm)⟩
  | _, _, .lift body, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨bodySafe, bodyEq⟩ :=
          denoteOn_subst kit body substitution region targetRegion images maps safe.lift_body
        dsimp only [phrase_walk]
        exact ⟨Safe.lift bodySafe,
          fun point =>
            (lift_apply _ _ point).trans
              ((congrArg SFinite.ofProbability (bodyEq point)).trans (lift_apply _ safe _).symm)⟩
  | _, _, .bind (first := first) (left := left) (right := right) source body, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨sourceSafe, sourceEq⟩ :=
          denoteOn_subst kit source substitution region targetRegion images maps safe.bind_source
        have chosen := Classical.choose_spec (bind_safe_witness safe).2
        let continuation' : Region (first :: _) := fun point =>
          ∃ member : targetRegion point.2,
            Classical.choose (bind_safe_witness safe).2 (point.1, images.map ⟨point.2, member⟩)
        have projects : ∀ point, continuation' point → targetRegion point.2 := fun _ member => by
          obtain ⟨inside, _⟩ := member
          exact inside
        have bodyMaps : ∀ point,
            Classical.choose (bind_safe_witness safe).2
              ((images.lift projects).map point) := fun point => by
          obtain ⟨member, inside⟩ := point.property
          rw [SafeKit.Images.map_lift_at images projects point ⟨point.val.2, member⟩ rfl]
          exact inside
        obtain ⟨bodySafe, bodyEq⟩ := denoteOn_subst kit body substitution.lift _ continuation'
          (images.lift projects) bodyMaps chosen.2.1
        have measurable :
            (Space.product targetRegion.space (Space.Types.space first)).toMeasurable.Measurable
                (targetRegion.bindRegion continuation') := by
          have same : targetRegion.bindRegion continuation' =
              Measure.Set.preimage
                (Space.productMap (Hom.subtypeLift images.map _ maps) (Hom.identity _)).toFun
                (region.bindRegion (Classical.choose (bind_safe_witness safe).2)) := by
            funext point
            exact propext ⟨fun ⟨_, inside⟩ => inside, fun inside => ⟨point.1.property, inside⟩⟩
          rw [same]
          intro random accepted
          exact Hom.toMeasurable
            (Space.productMap (Hom.subtypeLift images.map _ maps) (Hom.identity _)) chosen.1
            accepted
        have massInside : ∀ point,
            SFinite.safe
              (Hom.comp (Space.Monad.Laws.embed left _)
                (meaningOn (source.subst substitution) targetRegion sourceSafe))
              (targetRegion.bindRegion continuation') point := by
          intro point
          have sections : SFinite.regionSection (targetRegion.bindRegion continuation') point =
              SFinite.regionSection
                (region.bindRegion (Classical.choose (bind_safe_witness safe).2))
                ⟨images.map point, maps point⟩ := by
            funext value
            exact propext ⟨fun ⟨_, inside⟩ => inside, fun inside => ⟨point.property, inside⟩⟩
          have outside := chosen.2.2 ⟨images.map point, maps point⟩
          simp only [SFinite.safe] at outside ⊢
          rw [sections]
          exact (congrArg
              (fun law =>
                ((Space.Monad.Laws.embed left _).toFun law).val (Measure.Set.complement
                  (SFinite.regionSection
                    (region.bindRegion (Classical.choose (bind_safe_witness safe).2))
                    ⟨images.map point, maps point⟩)))
              (sourceEq point)).trans
            outside
        have targetSafe : Safe ((Syntax.Core.Phrase.bind source body).subst substitution)
            targetRegion := bind_safe_on _ _ sourceSafe continuation' measurable bodySafe massInside
        refine ⟨targetSafe, fun point => ?_⟩
        refine (bindOn_apply _ _ targetSafe point).trans
          (Eq.trans ?_ (bindOn_apply _ _ safe _).symm)
        exact glueSequence_congr_at left right _ _
          (Classical.choose_spec (bind_safe_witness targetSafe).2).1 chosen.1 _ _
          (Classical.choose_spec (bind_safe_witness targetSafe).2).2.2 chosen.2.2 (sourceEq point)
          fun value member inside =>
            (meaningOn_coherent (body.subst substitution.lift) _ bodySafe member
                ⟨point.property, inside⟩).trans
              ((bodyEq ⟨(value, point.val), ⟨point.property, inside⟩⟩).trans (congrArg _
                (Subtype.ext (SafeKit.Images.map_lift_at images projects
                  ⟨(value, point.val), ⟨point.property, inside⟩⟩ point rfl))))
  | _, _, .score weight, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨weightSafe, weightEq⟩ :=
          denoteOn_subst kit weight substitution region targetRegion images maps safe.score_weight
        dsimp only [phrase_walk]
        exact ⟨Safe.score weightSafe,
          fun point =>
            (scoreOn_apply _ _ weightSafe point).trans
              ((congrArg Space.Primitive.scoreValue (weightEq point)).trans
                (scoreOn_apply _ safe safe.score_weight _).symm)⟩
  | _, _, .sumCases scrutinee onLeft onRight, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨tagSafe, tagEq⟩ :=
          denoteOn_subst kit scrutinee substitution region targetRegion images maps
            safe.sumCases_scrutinee
        have leftProjects : ∀ point,
            (targetRegion.leftCases (meaningOn (scrutinee.subst substitution) targetRegion tagSafe))
                point → targetRegion point.2 := fun _ member => by
          obtain ⟨inside, _⟩ := member
          exact inside
        have rightProjects : ∀ point,
            (targetRegion.rightCases
                  (meaningOn (scrutinee.subst substitution) targetRegion tagSafe))
                point → targetRegion point.2 := fun _ member => by
          obtain ⟨inside, _⟩ := member
          exact inside
        have leftMaps : ∀ point,
            (region.leftCases (meaningOn scrutinee region safe.sumCases_scrutinee))
              ((images.lift leftProjects).map point) := fun point => by
          obtain ⟨inside, tagged⟩ := point.property
          rw [SafeKit.Images.map_lift_at images leftProjects point ⟨point.val.2, inside⟩ rfl]
          exact ⟨maps _, (tagEq ⟨point.val.2, inside⟩).symm.trans tagged⟩
        have rightMaps : ∀ point,
            (region.rightCases (meaningOn scrutinee region safe.sumCases_scrutinee))
              ((images.lift rightProjects).map point) := fun point => by
          obtain ⟨inside, tagged⟩ := point.property
          rw [SafeKit.Images.map_lift_at images rightProjects point ⟨point.val.2, inside⟩ rfl]
          exact ⟨maps _, (tagEq ⟨point.val.2, inside⟩).symm.trans tagged⟩
        obtain ⟨leftSafe, leftEq⟩ := denoteOn_subst kit onLeft substitution.lift _ _
          (images.lift leftProjects) leftMaps safe.sumCases_first
        obtain ⟨rightSafe, rightEq⟩ := denoteOn_subst kit onRight substitution.lift _ _
          (images.lift rightProjects) rightMaps safe.sumCases_second
        dsimp only [phrase_walk]
        refine ⟨Safe.sumCases tagSafe leftSafe rightSafe, fun point => ?_⟩
        refine (sumCasesOn_apply _ _ _ _ tagSafe leftSafe rightSafe point).trans (Eq.trans ?_
          (sumCasesOn_apply _ _ _ safe safe.sumCases_scrutinee safe.sumCases_first
            safe.sumCases_second _).symm)
        exact Region.cases_transport (tagEq point)
          (fun inner sourceInner payload sameEnvironment sameSource =>
            (leftEq inner).trans (congrArg _
              (Subtype.ext
                ((SafeKit.Images.map_lift_at images leftProjects inner point sameEnvironment).trans
                  (Prod.ext payload sameSource.symm)))))
          (fun inner sourceInner payload sameEnvironment sameSource =>
            (rightEq inner).trans (congrArg _
              (Subtype.ext
                ((SafeKit.Images.map_lift_at images rightProjects inner point sameEnvironment).trans
                  (Prod.ext payload sameSource.symm)))))
  | _, _, .superpose (index := index) countable body, _ =>
      fun substitution region targetRegion images maps safe => by
        have extends_ : ∀ point,
            targetRegion.extend index point → targetRegion point.2 := fun _ member => member
        have bodyMaps : ∀ point,
            region.extend index ((images.lift extends_).map point) := fun point => by
          rw [SafeKit.Images.map_lift_at images extends_ point ⟨point.val.2, point.property⟩ rfl]
          exact maps _
        obtain ⟨bodySafe, bodyEq⟩ := denoteOn_subst kit body substitution.lift _ _ _ bodyMaps
          safe.superpose_body
        dsimp only [phrase_walk]
        exact ⟨Safe.superpose countable bodySafe,
          fun point =>
            (superposeOn_apply _ _ _ point).trans
              ((Space.Countable.superposeValue_congr_at countable _ _ fun value =>
                  (bodyEq ⟨(value, point.val), point.property⟩).trans (congrArg _
                    (Subtype.ext (SafeKit.Images.map_lift_at images extends_
                      ⟨(value, point.val), point.property⟩ point rfl)))).trans
                (superposeOn_apply _ _ safe _).symm)⟩
  | _, _, .mem (key := key) keyEvidence body, _ =>
      fun substitution region targetRegion images maps safe => by
        have extends_ : ∀ point,
            targetRegion.extend key point → targetRegion point.2 := fun _ member => member
        have bodyMaps : ∀ point,
            region.extend key ((images.lift extends_).map point) := fun point => by
          rw [SafeKit.Images.map_lift_at images extends_ point ⟨point.val.2, point.property⟩ rfl]
          exact maps _
        obtain ⟨bodySafe, bodyEq⟩ :=
          denoteOn_subst kit body substitution.lift _ _ _ bodyMaps safe.mem_body
        dsimp only [phrase_walk]
        exact ⟨Safe.memOn keyEvidence bodySafe safe.mem_evidence,
          fun point =>
            (memOn_apply _ _ _ point).trans
              ((Space.Memo.selectedMemValue_congr_at keyEvidence safe.mem_evidence _ _ fun value =>
                  (bodyEq ⟨(value, point.val), point.property⟩).trans (congrArg _
                    (Subtype.ext (SafeKit.Images.map_lift_at images extends_
                      ⟨(value, point.val), point.property⟩ point rfl)))).trans
                (memOn_apply _ _ safe _).symm)⟩
  | _, _, .memRec (key := key) (result := result) keyEvidence order rank body, _ =>
      fun substitution region targetRegion images maps safe => by
        have extends_ : ∀ point,
            targetRegion.extend (.arrow key (.sum .unit result)) point → targetRegion point.2 :=
          fun _ member => member
        have projects : ∀ point,
            ((targetRegion.extend (.arrow key (.sum .unit result))).extend key) point →
              (targetRegion.extend (.arrow key (.sum .unit result))) point.2 := fun _ member => member
        have liftedMap : ∀ point,
            ((images.lift extends_).lift projects).map point =
              (point.val.1, point.val.2.1, images.map ⟨point.val.2.2, point.property⟩) := fun point => by
          rw [SafeKit.Images.map_lift_at (images.lift extends_) projects point
              ⟨point.val.2, point.property⟩ rfl,
            SafeKit.Images.map_lift_at images extends_ ⟨point.val.2, point.property⟩
              ⟨point.val.2.2, point.property⟩ rfl]
        have bodyMaps : ∀ point,
            ((region.extend (.arrow key (.sum .unit result))).extend key)
              (((images.lift extends_).lift projects).map point) := fun point => by
          rw [liftedMap]
          exact maps _
        obtain ⟨bodySafe, bodyEq⟩ :=
          denoteOn_subst kit body (Syntax.Binding.Substitution.lift substitution.lift) _ _ _
            bodyMaps safe.memRec_body
        dsimp only [phrase_walk]
        exact ⟨Safe.memRecOn keyEvidence order safe.memRec_rank safe.memRec_evidence bodySafe,
          fun point =>
            (memRecOn_apply _ _ _ _ _ point).trans
              ((Space.RecursiveMemo.value_congr_at keyEvidence safe.memRec_evidence
                (order.order Carrier.Base.base) (fun key => rank.evalV Carrier.Base.base (key, ()))
                _ _ fun value lower =>
                  (bodyEq ⟨(value, lower, point.val), point.property⟩).trans (congrArg _
                    (Subtype.ext (liftedMap ⟨(value, lower, point.val), point.property⟩)))).trans
                (memRecOn_apply _ _ _ _ safe _).symm)⟩
  | _, _, .vmap (shape := shape) (argument := argument) (result := result) (grade := grade)
      values body, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨tensorSafe, tensorEq⟩ :=
          denoteOn_subst kit values substitution region targetRegion images maps safe.vmap_values
        have projects : ∀ point,
            (targetRegion.lanes (meaningOn (values.subst substitution) targetRegion tensorSafe))
                point → targetRegion point.2 := fun _ member => by
          obtain ⟨inside, _⟩ := member
          exact inside
        have bodyMaps : ∀ point,
            (region.lanes (meaningOn values region safe.vmap_values))
              ((images.lift projects).map point) := fun point => by
          obtain ⟨inside, index, entry⟩ := point.property
          rw [SafeKit.Images.map_lift_at images projects point ⟨point.val.2, inside⟩ rfl]
          exact ⟨maps _, index,
            (congrArg
                (fun tensor : (Space.Types.space (.tensor shape argument)).Carrier =>
                  Space.evaluate _ _ (tensor, index))
                (tensorEq ⟨point.val.2, inside⟩)).symm.trans
              entry⟩
        obtain ⟨bodySafe, bodyEq⟩ := denoteOn_subst kit body substitution.lift _ _
          (images.lift projects) bodyMaps safe.vmap_body
        refine ⟨Safe.vmap tensorSafe bodySafe, fun point => ?_⟩
        refine (vmapOn_apply _ _ _ point).trans (Eq.trans ?_ (vmapOn_apply _ _ safe _).symm)
        exact congrArg (Space.Tensor.Laws.map grade (Space.Tensor.ofEntries shape result)).toFun
          (Space.Tensor.Laws.product_congr_at grade shape _ _ fun index =>
            (bodyEq _).trans (congrArg _
              (Subtype.ext ((SafeKit.Images.map_lift_at images projects _ point rfl).trans (Prod.ext
                (congrArg
                  (fun tensor : (Space.Types.space (.tensor shape argument)).Carrier =>
                    Space.evaluate _ _ (tensor, index))
                  (tensorEq point))
                rfl)))))
  | _, _, .force child, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨childSafe, childEq⟩ :=
          denoteOn_subst kit child substitution region targetRegion images maps safe.force_child
        dsimp only [phrase_walk]
        exact ⟨Safe.force childSafe,
          fun point =>
            (forceOn_apply _ _ childSafe point).trans
              ((childEq point).trans (forceOn_apply _ safe safe.force_child _).symm)⟩
  | _, _, .promote body, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨bodySafe, bodyEq⟩ :=
          denoteOn_subst kit body substitution region targetRegion images maps safe.promote_body
        dsimp only [phrase_walk]
        refine ⟨Safe.promoteOn bodySafe fun point => ?_, fun point => ?_⟩
        · rw [bodyEq point]
          exact safe.promote_probability _
        · exact SFinite.ofProbability_injective ((promoteOn_apply _ _ bodySafe point).trans
            ((bodyEq point).trans (promoteOn_apply _ safe safe.promote_body _).symm))
  | context, _, .fix (state := state) (result := result) init body, target =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨initSafe, initEq⟩ :=
          denoteOn_subst kit init substitution region targetRegion images maps safe.fix_init
        simp only [meaningOn_eq_get] at initEq
        have chosen := Classical.choose_spec safe.fix_held
        let invariant' : Invariant state target := fun point =>
          ∃ member : targetRegion point.2,
            Classical.choose safe.fix_held (point.1, images.map ⟨point.2, member⟩)
        have measurable : Invariant.MeasurableOver invariant' targetRegion := by
          have same : (fun point : (Space.product (Space.Types.space state)
                targetRegion.space).Carrier =>
                  invariant' (point.1, point.2.val)) =
              fun point => Classical.choose safe.fix_held (point.1, images.map point.2) := by
            funext point
            exact propext ⟨fun ⟨_, inside⟩ => inside, fun inside => ⟨point.2.property, inside⟩⟩
          show (Space.product (Space.Types.space state) targetRegion.space).toMeasurable.Measurable
            (fun point : (Space.product (Space.Types.space state)
              targetRegion.space).Carrier =>
                invariant' (point.1, point.2.val))
          rw [same]
          exact Hom.toMeasurable
            (Space.productMap (Hom.identity _) (Hom.subtypeLift images.map _ maps)) chosen.1
        have root : ∀ point,
            invariant' ((denoteOn (init.subst substitution) targetRegion).get initSafe point,
              point.val) := fun point =>
                ⟨point.property,
                  (congrArg (fun value => Classical.choose safe.fix_held (value, images.map point))
                      (initEq point)).mpr
                    (chosen.2.1 ⟨images.map point, maps point⟩)⟩
        let outer : FixOuter kit state result context target :=
          { substitution,
            region := targetRegion,
            images,
            sourceRegion := region,
            maps,
            invariant := Classical.choose safe.fix_held,
            measurable := chosen.1,
            targetInvariant := invariant',
            invariantMaps := fun _ => Iff.rfl }
        have extends_ : ∀ point,
            targetRegion.extend (.arrow state (.thunk .sfin result)) point →
              targetRegion point.2 := fun _ member => member
        have projects : ∀ point,
            Invariant.body (result := result) invariant' point →
              targetRegion.extend (.arrow state (.thunk .sfin result)) point.2 := fun _ member => by
          obtain ⟨inside, _⟩ := member
          exact inside
        have substitutes := FixScope.Substitutes.root images
          (region := Invariant.body (result := result) invariant') projects
        have bodyMaps : ∀ point,
            Invariant.body (result := result) (Classical.choose safe.fix_held)
              (((images.lift extends_).lift projects).map point) := fun point => by
          obtain ⟨member, inside⟩ := point.property
          rw [SafeKit.Images.map_lift_at (images.lift extends_) projects point
              ⟨point.val.2, projects _ point.property⟩ rfl,
            SafeKit.Images.map_lift_at images extends_ ⟨point.val.2, projects _ point.property⟩
              ⟨point.val.2.2, member⟩ rfl]
          exact inside
        obtain ⟨reading, transport⟩ := fixChild_subst (FixRelated outer)
          (FixScope.root state result target).outer
          (fun point => ⟨_, bodyMaps point⟩) (FixScope.root state result context)
          (FixScope.root state result target) body
          (body.subst (Syntax.Binding.Substitution.lift substitution.lift)) (substitutes.omits body)
          (fun ownExists => by
            obtain ⟨targetExists, equal⟩ := denoteOn_subst kit body _ _ _ _ bodyMaps ownExists
            simp only [meaningOn_eq_get] at equal
            exact ⟨targetExists, equal⟩)
          (fun openExists => fixRead_subst kit body (FixScope.root state result context)
            (FixScope.root state result target) _ outer _ _ _ bodyMaps substitutes openExists)
          chosen.2.2
        have targetSafe : Safe ((Syntax.Core.Phrase.fix init body).subst substitution)
            targetRegion := Safe.fixOn initSafe ⟨invariant', measurable, root, reading⟩
        refine ⟨targetSafe, fun point => ?_⟩
        rw [meaningOn_eq_get, meaningOn_eq_get]
        refine (fix_get_eq_with (init.subst substitution)
            (body.subst (Syntax.Binding.Substitution.lift substitution.lift)) targetSafe invariant'
            initSafe root reading point).trans
          (Eq.trans ?_
            (fix_get_eq_with init body safe (Classical.choose safe.fix_held) safe.fix_init
              chosen.2.1 chosen.2.2 _).symm)
        refine SFinite.least_congr_related _ _ (FixRelated outer) ?_ _ _
          ⟨point.property, Prod.ext (initEq point).symm rfl⟩
        intro targetFamily family families targetState sourceState related
        obtain ⟨member, same⟩ := related
        have lifted :=
          (SafeKit.Images.map_lift_at (images.lift extends_) projects
              (Invariant.entry (result := result) invariant' targetState)
              ⟨(Invariant.entry (result := result) invariant' targetState).val.2,
                projects _ (Invariant.entry (result := result) invariant' targetState).property⟩
              rfl).trans
            (congrArg (Prod.mk targetState.val.1)
              (SafeKit.Images.map_lift_at images extends_
                ⟨(Invariant.entry (result := result) invariant' targetState).val.2,
                  projects _ (Invariant.entry (result := result) invariant' targetState).property⟩
                ⟨targetState.val.2, member⟩ rfl))
        exact (transport (Invariant.entry (result := result) invariant' targetState) targetFamily
            family fun first second related _ => families first second related).trans
          (operator_congr
            ((fixChild (FixScope.root state result context) body
                (denoteOn body (Invariant.body (result := result) (Classical.choose safe.fix_held)))
                (fixRead body (FixScope.root state result context) (Classical.choose safe.fix_held)
                  (Invariant.body (result := result) (Classical.choose safe.fix_held)))).get
              chosen.2.2)
            family
            (Subtype.ext (lifted.trans (Prod.ext (congrArg Prod.fst same).symm
              (Prod.ext rfl (congrArg Prod.snd same).symm)))))
  | _, _, .rankFix (state := state) (result := result) (grade := grade) order rank init body, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨initSafe, initEq⟩ :=
          denoteOn_subst kit init substitution region targetRegion images maps safe.rankFix_init
        have outer : ∀ point,
            targetRegion.extend (.arrow state (.thunk grade (.sum .unit result))) point →
              targetRegion point.2 :=
          fun _ member => member
        have inner : ∀ point,
            (targetRegion.extend (.arrow state (.thunk grade (.sum .unit result)))).extend state
                point →
              targetRegion.extend (.arrow state (.thunk grade (.sum .unit result))) point.2 :=
          fun _ member => member
        have bodyMaps : ∀ point,
            (region.extend (.arrow state (.thunk grade (.sum .unit result)))).extend state
              (((images.lift outer).lift inner).map point) :=
          fun point => by
            rw [SafeKit.Images.map_lift_at (images.lift outer) inner point
                ⟨point.val.2, point.property⟩ rfl,
              SafeKit.Images.map_lift_at images outer ⟨point.val.2, point.property⟩
                ⟨point.val.2.2, point.property⟩ rfl]
            exact maps _
        obtain ⟨bodySafe, bodyEq⟩ := denoteOn_subst kit body
          (Syntax.Binding.Substitution.lift substitution.lift) _ _ _ bodyMaps safe.rankFix_body
        dsimp only [phrase_walk]
        refine ⟨Safe.rankFixOn order safe.rankFix_rank initSafe bodySafe, fun point => ?_⟩
        refine (rankFixOn_apply _ _ _ _ _ point).trans
          (Eq.trans ?_ (rankFixOn_apply _ _ _ _ safe _).symm)
        exact Space.Ranking.rankFixValue_congr_at order grade (fun _ => rfl) (initEq point)
          (fun current handle =>
            (bodyEq _).trans (congrArg _ (Subtype.ext
              ((SafeKit.Images.map_lift_at (images.lift outer) inner _
                  ⟨(handle, point.val), point.property⟩ rfl).trans
                (congrArg (Prod.mk current)
                  (SafeKit.Images.map_lift_at images outer ⟨(handle, point.val), point.property⟩
                    point rfl))))))
  | _, _, .foldM (element := element) (state := state) (grade := grade) initial step rows, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨initialSafe, initialEq⟩ :=
          denoteOn_subst kit initial substitution region targetRegion images maps
            safe.foldM_initial
        obtain ⟨rowsSafe, rowsEq⟩ :=
          denoteOn_subst kit rows substitution region targetRegion images maps safe.foldM_rows
        have outer : ∀ point, targetRegion.extend state point → targetRegion point.2 :=
          fun _ member => member
        have inner : ∀ point, (targetRegion.extend state).extend element point →
            targetRegion.extend state point.2 := fun _ member => member
        have stepMaps : ∀ point,
            (region.extend state).extend element (((images.lift outer).lift inner).map point) :=
          fun point => by
            rw [SafeKit.Images.map_lift_at (images.lift outer) inner point
                ⟨point.val.2, point.property⟩ rfl,
              SafeKit.Images.map_lift_at images outer ⟨point.val.2, point.property⟩
                ⟨point.val.2.2, point.property⟩ rfl]
            exact maps _
        obtain ⟨stepSafe, stepEq⟩ := denoteOn_subst kit step
          (Syntax.Binding.Substitution.lift substitution.lift) _ _ _ stepMaps safe.foldM_step
        dsimp only [phrase_walk]
        refine ⟨Safe.foldM initialSafe stepSafe rowsSafe, fun point => ?_⟩
        refine (foldMOn_apply _ _ _ _ point).trans
          (Eq.trans ?_ (foldMOn_apply _ _ _ safe _).symm)
        exact Space.Fold.foldM_congr_at grade (initialEq point) (rowsEq point)
          (fun head current =>
            (stepEq _).trans (congrArg _ (Subtype.ext
              ((SafeKit.Images.map_lift_at (images.lift outer) inner _
                  ⟨(current, point.val), point.property⟩ rfl).trans
                (congrArg (Prod.mk head)
                  (SafeKit.Images.map_lift_at images outer ⟨(current, point.val), point.property⟩
                    point rfl))))))
  | _, _, .normalizeTotal body, _ =>
      fun substitution region targetRegion images maps safe => by
        obtain ⟨bodySafe, bodyEq⟩ := denoteOn_subst kit body substitution region targetRegion
          images maps safe.normalizeTotal_body
        dsimp only [phrase_walk]
        exact ⟨Safe.normalizeTotal bodySafe,
          fun point =>
            (normalizeTotal_apply _ _ bodySafe point).trans
              ((congrArg (fun answer => Space.Monad.Laws.unit .prob _ (normalizedValue _ answer))
                  (SFinite.normalizeTotal_congr_at _ _ (bodyEq point))).trans
                (normalizeTotal_apply _ safe safe.normalizeTotal_body _).symm)⟩
termination_by structural _ _ phrase => phrase

/-- For a `fix` body, pull the invariant back along the substitution. The new
reading at each target point agrees with the body's reading at the
corresponding source point. -/
@[trust_claim] theorem fixRead_subst (kit : SafeKit) :
    {state result : Syntax.Type.Ty} →
      {context target current targetCurrent : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase current judgment) →
      (scope : FixScope state result context current) →
      (targetScope : FixScope state result target targetCurrent) →
      (substitution : Syntax.Binding.Substitution current targetCurrent) →
      (outer : FixOuter kit state result context target) →
      (region : Region current) →
      (targetRegion : Region targetCurrent) →
      (images : kit.Images substitution targetRegion) →
      (maps : ∀ point, region (images.map point)) →
      FixScope.Substitutes scope targetScope substitution outer.images images →
      (exists_ : (fixRead phrase scope outer.invariant region).Dom) →
      ∃ targetExists : (fixRead (phrase.subst substitution) targetScope outer.targetInvariant
          targetRegion).Dom,
        FixTransport (result := result) (FixRelated outer) targetScope.outer
          (fun point => ⟨images.map point, maps point⟩) judgment
          ((fixRead (phrase.subst substitution) targetScope outer.targetInvariant targetRegion).get
            targetExists)
          ((fixRead phrase scope outer.invariant region).get exists_)
  | _, _, _, _, _, _, _, .app function argument =>
      fun scope targetScope substitution outer region targetRegion images maps substitutes exists_ => by
        cases function with
        | var boundVar =>
            have call := fixRead_app_call exists_
            obtain ⟨valueSafe', valueEq⟩ := denoteOn_subst kit argument substitution region
              targetRegion images maps call.2.2.2.1
            obtain ⟨sameVar, omitted, sameState, valueSafe, inside⟩ := call
            obtain ⟨sameType, sameBound⟩ := Sigma.mk.inj sameVar
            cases sameType
            cases eq_of_heq sameBound
            cases sameState
            have key : (Syntax.Core.Phrase.app (.var scope.again) argument).subst substitution =
                .app (.var targetScope.again) (argument.subst substitution) := by
              show Syntax.Core.Phrase.app (substitution scope.again) (argument.subst substitution) =
                _
              rw [substitutes.again]
            rw [key]
            simp only [meaningOn_eq_get] at valueEq
            refine ⟨fixRead_app ⟨rfl, (substitutes.omits argument).trans omitted, rfl, valueSafe',
                fun point =>
                  (outer.invariantMaps _).mpr ⟨substitutes.outerInside _ point.property, ?_⟩⟩,
              ?_⟩
            · rw [valueEq point, ← substitutes.outer point]
              exact inside ⟨images.map point, maps point⟩
            · rw [fixRead_app_get, fixRead_app_get]
              exact fun point =>
                ⟨⟨substitutes.outerInside _ point.property,
                    Prod.ext (valueEq point).symm (substitutes.outer point)⟩,
                  rfl⟩
        | _ => exact False.elim (fixRead_app_call exists_)
  | _, _, _, _, _, _, _, .force child =>
      fun scope targetScope substitution outer region targetRegion images maps substitutes exists_ => by
        have sameResult := fixRead_force_same exists_
        subst sameResult
        obtain ⟨childExists', transport⟩ := fixRead_subst kit child scope targetScope substitution
          outer region targetRegion images maps substitutes (fixRead_force_child exists_)
        dsimp only [phrase_walk]
        refine ⟨fixRead_force rfl childExists', ?_⟩
        rw [fixRead_force_get, fixRead_force_get]
        exact fun point targetFamily family agree =>
          agree _ _ (transport point).1 (transport point).2
  | _, result, _, _, _, _, _, .bind (first := firstTy) source body =>
      fun scope targetScope substitution outer region targetRegion images maps substitutes exists_ => by
        obtain ⟨sourceExists, sourceTransport⟩ := fixChild_subst (FixRelated outer)
          targetScope.outer (fun point => ⟨images.map point, maps point⟩) scope targetScope source
          (source.subst substitution) (substitutes.omits source)
          (fun ownExists => by
            obtain ⟨targetExists, equal⟩ := denoteOn_subst kit source substitution region
              targetRegion images maps ownExists
            simp only [meaningOn_eq_get] at equal
            exact ⟨targetExists, equal⟩)
          (fun openExists => fixRead_subst kit source scope targetScope substitution outer region
            targetRegion images maps substitutes openExists)
          (fixRead_bind_source exists_)
        have chosen := Classical.choose_spec (fixRead_bind_rest exists_)
        let continuation' : Region (firstTy :: _) := fun point =>
          ∃ member : targetRegion point.2,
            Classical.choose (fixRead_bind_rest exists_) (point.1, images.map ⟨point.2, member⟩)
        have projects : ∀ point, continuation' point → targetRegion point.2 := fun _ member => by
          obtain ⟨inside, _⟩ := member
          exact inside
        have bodyMaps : ∀ point,
            Classical.choose (fixRead_bind_rest exists_)
              ((images.lift projects).map point) := fun point => by
          obtain ⟨member, inside⟩ := point.property
          rw [SafeKit.Images.map_lift_at images projects point ⟨point.val.2, member⟩ rfl]
          exact inside
        obtain ⟨bodyExists, bodyTransport⟩ := fixChild_subst (FixRelated outer)
          (targetScope.cons firstTy).outer (fun point => ⟨_, bodyMaps point⟩)
          (scope.cons firstTy) (targetScope.cons firstTy) body (body.subst substitution.lift)
          ((substitutes.cons firstTy projects).omits body)
          (fun ownExists => by
            obtain ⟨targetExists, equal⟩ := denoteOn_subst kit body substitution.lift _
              continuation' (images.lift projects) bodyMaps ownExists
            simp only [meaningOn_eq_get] at equal
            exact ⟨targetExists, equal⟩)
          (fun openExists => fixRead_subst kit body (scope.cons firstTy) (targetScope.cons firstTy)
            substitution.lift outer _ continuation' (images.lift projects) bodyMaps
            (substitutes.cons firstTy projects) openExists)
          chosen.2.1
        have measurable :
            (Space.product targetRegion.space (Space.Types.space firstTy)).toMeasurable.Measurable
                (targetRegion.bindRegion continuation') := by
          have same : targetRegion.bindRegion continuation' =
              Measure.Set.preimage
                (Space.productMap (Hom.subtypeLift images.map _ maps) (Hom.identity _)).toFun
                (region.bindRegion (Classical.choose (fixRead_bind_rest exists_))) := by
            funext point
            exact propext ⟨fun ⟨_, inside⟩ => inside, fun inside => ⟨point.1.property, inside⟩⟩
          rw [same]
          intro random accepted
          exact Hom.toMeasurable
            (Space.productMap (Hom.subtypeLift images.map _ maps) (Hom.identity _)) chosen.1
            accepted
        have massInside : ∀ targetFamily point,
            SFinite.safe
              (((fixChild targetScope (source.subst substitution)
                    (denoteOn (source.subst substitution) targetRegion)
                    (fixRead (source.subst substitution) targetScope outer.targetInvariant
                      targetRegion)).get
                  sourceExists).operator
                targetFamily)
              (targetRegion.bindRegion continuation') point := by
          intro targetFamily point
          have outerMember := substitutes.outerInside _ point.property
          let center : outer.sourceRegion.space.Carrier :=
            ⟨outer.images.map ⟨targetScope.outer point.val, outerMember⟩, outer.maps _⟩
          let fiber : Measure.Set (Invariant.space outer.invariant).Carrier := fun state =>
            outer.invariant (state.val.1, center.val)
          have fiberMeasurable : (Invariant.space outer.invariant).toMeasurable.Measurable fiber :=
            Hom.toMeasurable
              (Space.pair (Hom.comp (Space.first _ _) (Space.subtypeVal _ _))
                (Hom.constant _ _ center))
              outer.measurable
          let lifted : Hom ((Invariant.space outer.invariant).subtype fiber)
              (Invariant.space outer.targetInvariant) :=
            Hom.subtypeLift
              (Space.pair
                (Hom.comp (Space.first _ _)
                  (Hom.comp (Space.subtypeVal _ _) (Space.subtypeVal _ _)))
                (Hom.constant _ _ (targetScope.outer point.val)))
              _ (fun state => (outer.invariantMaps _).mpr ⟨outerMember, state.property⟩)
          let family : SFinite.FamilyHom (Invariant.space outer.invariant)
              (Space.Types.space result) :=
            Hom.cases fiberMeasurable (Hom.comp targetFamily lifted)
              (Hom.constant _ _ (SFinite.zero _))
          have agree : ∀ targetState state,
              FixRelated outer targetState state →
                targetState.val.2 = targetScope.outer point.val →
                targetFamily targetState = family state := by
            intro targetState state related sameOuter
            obtain ⟨member, same⟩ := related
            have centerEq : outer.images.map ⟨targetState.val.2, member⟩ = center.val :=
              congrArg outer.images.map.toFun (Subtype.ext sameOuter)
            have valueEq : state.val = (state.val.1, center.val) := by rw [same, centerEq]
            have inside : fiber state := by
              show outer.invariant (state.val.1, center.val)
              rw [← valueEq]
              exact state.property
            show _ = Hom.cases fiberMeasurable _ _ state
            rw [Hom.cases_inside fiberMeasurable _ _ state inside]
            exact congrArg targetFamily.toFun
              (Subtype.ext (Prod.ext (congrArg Prod.fst same).symm sameOuter))
          have sections : SFinite.regionSection (targetRegion.bindRegion continuation') point =
              SFinite.regionSection
                (region.bindRegion (Classical.choose (fixRead_bind_rest exists_)))
                ⟨images.map point, maps point⟩ := by
            funext value
            exact propext ⟨fun ⟨_, inside⟩ => inside, fun inside => ⟨point.property, inside⟩⟩
          have outside := chosen.2.2 family ⟨images.map point, maps point⟩
          simp only [SFinite.safe] at outside ⊢
          rw [sections, sourceTransport point targetFamily family agree]
          exact outside
        have targetDom : (fixRead ((Syntax.Core.Phrase.bind source body).subst substitution)
            targetScope outer.targetInvariant targetRegion).Dom :=
          fixRead_bind sourceExists continuation' measurable bodyExists massInside
        refine ⟨targetDom, fun point targetFamily family agree => ?_⟩
        have targetChosen := Classical.choose_spec (fixRead_bind_rest targetDom)
        refine (fixRead_bind_apply _ _ _ _ _ targetDom targetFamily point).trans
          (Eq.trans ?_ (fixRead_bind_apply _ _ _ _ _ exists_ family _).symm)
        exact SFinite.glue_congr_at _ _ targetChosen.1 chosen.1 _ _
          (sourceTransport point targetFamily family agree) (targetChosen.2.2 targetFamily point)
          (chosen.2.2 family _) fun value member inside =>
            (fixChild_coherent (targetScope.cons firstTy) (body.subst substitution.lift)
                (denoteOn_coherent (body.subst substitution.lift) _ _)
                (fixRead_coherent (body.subst substitution.lift) (targetScope.cons firstTy) _ _ _ _)
                _ bodyExists targetFamily targetFamily
                (fun _ _ equal => congrArg targetFamily.toFun (Subtype.ext equal))
                ⟨(value, point.val), member⟩ ⟨(value, point.val), ⟨point.property, inside⟩⟩
                rfl).trans
              ((bodyTransport ⟨(value, point.val), ⟨point.property, inside⟩⟩ targetFamily family
                  fun targetState state related sameOuter =>
                    agree targetState state related sameOuter).trans
                (operator_congr
                  ((fixChild (scope.cons firstTy) body
                      (denoteOn body (Classical.choose (fixRead_bind_rest exists_)))
                      (fixRead body (scope.cons firstTy) outer.invariant
                        (Classical.choose (fixRead_bind_rest exists_)))).get
                    chosen.2.1)
                  family
                  (Subtype.ext (SafeKit.Images.map_lift_at images projects
                    ⟨(value, point.val), ⟨point.property, inside⟩⟩ point rfl))))
  | _, _, _, _, _, _, _, .sumCases (left := left) (right := right) scrutinee onLeft onRight =>
      fun scope targetScope substitution outer region targetRegion images maps substitutes exists_ => by
        obtain ⟨tagSafe', tagEq⟩ := denoteOn_subst kit scrutinee substitution region targetRegion
          images maps (fixRead_sumCases_scrutinee exists_)
        have leftProjects : ∀ point,
            (targetRegion.leftCases
                  (meaningOn (scrutinee.subst substitution) targetRegion tagSafe'))
                point → targetRegion point.2 := fun _ member => by
          obtain ⟨inside, _⟩ := member
          exact inside
        have rightProjects : ∀ point,
            (targetRegion.rightCases
                  (meaningOn (scrutinee.subst substitution) targetRegion tagSafe'))
                point → targetRegion point.2 := fun _ member => by
          obtain ⟨inside, _⟩ := member
          exact inside
        have leftMaps : ∀ point,
            (region.leftCases (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_)))
              ((images.lift leftProjects).map point) := fun point => by
          obtain ⟨inside, tagged⟩ := point.property
          rw [SafeKit.Images.map_lift_at images leftProjects point ⟨point.val.2, inside⟩ rfl]
          exact ⟨maps _, (tagEq ⟨point.val.2, inside⟩).symm.trans tagged⟩
        have rightMaps : ∀ point,
            (region.rightCases (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_)))
              ((images.lift rightProjects).map point) := fun point => by
          obtain ⟨inside, tagged⟩ := point.property
          rw [SafeKit.Images.map_lift_at images rightProjects point ⟨point.val.2, inside⟩ rfl]
          exact ⟨maps _, (tagEq ⟨point.val.2, inside⟩).symm.trans tagged⟩
        obtain ⟨leftExists', leftTransport⟩ := fixChild_subst (FixRelated outer)
          (targetScope.cons left).outer (fun point => ⟨_, leftMaps point⟩) (scope.cons left)
          (targetScope.cons left) onLeft (onLeft.subst substitution.lift)
          ((substitutes.cons left leftProjects).omits onLeft)
          (fun ownExists => by
            obtain ⟨targetExists, equal⟩ := denoteOn_subst kit onLeft substitution.lift _ _
              (images.lift leftProjects) leftMaps ownExists
            exact ⟨targetExists, fun point =>
              (congrArg (fun meaning => Hom.toFun meaning point) (meaningOn_eq_get _ _ _)).symm.trans
                ((equal point).trans
                  (congrArg (fun meaning => Hom.toFun meaning _) (meaningOn_eq_get _ _ _)))⟩)
          (fun openExists => fixRead_subst kit onLeft (scope.cons left) (targetScope.cons left)
            substitution.lift outer _ _ (images.lift leftProjects) leftMaps
            (substitutes.cons left leftProjects) openExists)
          (fixRead_sumCases_first exists_)
        obtain ⟨rightExists', rightTransport⟩ := fixChild_subst (FixRelated outer)
          (targetScope.cons right).outer (fun point => ⟨_, rightMaps point⟩) (scope.cons right)
          (targetScope.cons right) onRight (onRight.subst substitution.lift)
          ((substitutes.cons right rightProjects).omits onRight)
          (fun ownExists => by
            obtain ⟨targetExists, equal⟩ := denoteOn_subst kit onRight substitution.lift _ _
              (images.lift rightProjects) rightMaps ownExists
            exact ⟨targetExists, fun point =>
              (congrArg (fun meaning => Hom.toFun meaning point) (meaningOn_eq_get _ _ _)).symm.trans
                ((equal point).trans
                  (congrArg (fun meaning => Hom.toFun meaning _) (meaningOn_eq_get _ _ _)))⟩)
          (fun openExists => fixRead_subst kit onRight (scope.cons right) (targetScope.cons right)
            substitution.lift outer _ _ (images.lift rightProjects) rightMaps
            (substitutes.cons right rightProjects) openExists)
          (fixRead_sumCases_second exists_)
        dsimp only [phrase_walk]
        refine ⟨fixRead_sumCases
            ((substitutes.omits scrutinee).trans (fixRead_sumCases_omits exists_)) tagSafe'
            (by rw [← meaningOn_eq_get]; exact leftExists')
            (by rw [← meaningOn_eq_get]; exact rightExists'),
          fun point targetFamily family agree => ?_⟩
        rw [fixRead_sumCases_get, fixRead_sumCases_get]
        exact Region.cases_transport (tagEq point)
          (fun inner sourceInner payload sameEnvironment sameSource =>
            (leftTransport inner targetFamily family fun targetState state related sameOuter =>
                agree targetState state related
                  (sameOuter.trans (congrArg targetScope.outer.toFun sameEnvironment))).trans
              (operator_congr _ family
                (Subtype.ext
                  ((SafeKit.Images.map_lift_at images leftProjects inner point
                      sameEnvironment).trans
                    (Prod.ext payload sameSource.symm)))))
          (fun inner sourceInner payload sameEnvironment sameSource =>
            (rightTransport inner targetFamily family fun targetState state related sameOuter =>
                agree targetState state related
                  (sameOuter.trans (congrArg targetScope.outer.toFun sameEnvironment))).trans
              (operator_congr _ family
                (Subtype.ext
                  ((SafeKit.Images.map_lift_at images rightProjects inner point
                      sameEnvironment).trans
                    (Prod.ext payload sameSource.symm)))))
  | _, _, _, _, _, _, _, .var _
  | _, _, _, _, _, _, _, .unit
  | _, _, _, _, _, _, _, .atomEq _ _
  | _, _, _, _, _, _, _, .indexEq _ _
  | _, _, _, _, _, _, _, .indexArith _ _ _
  | _, _, _, _, _, _, _, .literal _ _
  | _, _, _, _, _, _, _, .pair _ _
  | _, _, _, _, _, _, _, .projectFirst _
  | _, _, _, _, _, _, _, .projectSecond _
  | _, _, _, _, _, _, _, .inl _
  | _, _, _, _, _, _, _, .inr _
  | _, _, _, _, _, _, _, .valueSumCases _ _ _
  | _, _, _, _, _, _, _, .lam _
  | _, _, _, _, _, _, _, .ite _ _ _
  | _, _, _, _, _, _, _, .nullary _
  | _, _, _, _, _, _, _, .unary _ _
  | _, _, _, _, _, _, _, .binary _ _ _
  | _, _, _, _, _, _, _, .reduce _ _ _
  | _, _, _, _, _, _, _, .tabulate _
  | _, _, _, _, _, _, _, .tensorIndex _ _
  | _, _, _, _, _, _, _, .dotGeneral _ _ _ _ _
  | _, _, _, _, _, _, _, .scatterAdd _ _ _ _
  | _, _, _, _, _, _, _, .roll _
  | _, _, _, _, _, _, _, .unroll _ _
  | _, _, _, _, _, _, _, .fold _ _ _
  | _, _, _, _, _, _, _, .argsNil
  | _, _, _, _, _, _, _, .argsCons _ _
  | _, _, _, _, _, _, _, .ret _
  | _, _, _, _, _, _, _, .prim _ _
  | _, _, _, _, _, _, _, .lift _
  | _, _, _, _, _, _, _, .score _
  | _, _, _, _, _, _, _, .superpose _ _
  | _, _, _, _, _, _, _, .mem _ _
  | _, _, _, _, _, _, _, .memRec _ _ _ _
  | _, _, _, _, _, _, _, .vmap _ _
  | _, _, _, _, _, _, _, .thunk _
  | _, _, _, _, _, _, _, .promote _
  | _, _, _, _, _, _, _, .fail
  | _, _, _, _, _, _, _, .fix _ _
  | _, _, _, _, _, _, _, .rankFix _ _ _ _
  | _, _, _, _, _, _, _, .foldM _ _ _
  | _, _, _, _, _, _, _, .normalizeTotal _ =>
      fun _ _ _ _ _ _ _ _ _ exists_ => False.elim (fixRead_shape exists_)
termination_by structural _ _ _ _ _ _ _ phrase => phrase

end

/-- Renaming puts a variable for each variable, and variables are safe on every
region. -/
@[trust_claim] def SafeKit.renaming : SafeKit where
  Admits value := ∃ boundVar, value = .var boundVar
  var boundVar := ⟨boundVar, rfl⟩
  weaken := by
    rintro context ty bound value ⟨boundVar, rfl⟩
    exact ⟨.tail boundVar, rfl⟩
  weakenOn := by
    rintro context ty bound value ⟨boundVar, rfl⟩ region extended projects safe
    exact Safe.var _
  weaken_meaning := by
    rintro context ty bound value ⟨boundVar, rfl⟩ region extended projects safe weakened point
    rw [← meaningOn_eq_get, ← meaningOn_eq_get]
    exact (varOn_apply _ weakened point).trans
      (varOn_apply boundVar safe ⟨point.val.2, projects _ point.property⟩).symm

/-- Weakening preserves safety and meaning on any region that projects into
the original region when we drop the new binder. -/
@[trust_claim] theorem weaken_safe {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {bound : Syntax.Type.Ty} (phrase : Syntax.Core.Phrase context judgment)
    {region : Region context} {extended : Region (bound :: context)}
    (projects : ∀ point, extended point → region point.2) (safe : Safe phrase region) :
    ∃ weakened : Safe (phrase.weaken bound) extended,
      ∀ point,
        meaningOn (phrase.weaken bound) extended weakened point =
          meaningOn phrase region safe ⟨point.val.2, projects _ point.property⟩ := by
  have images : SafeKit.renaming.Images
      (Syntax.Binding.Substitution.ofRenaming (Syntax.Binding.Renaming.weaken bound)) extended :=
    ⟨fun boundVar => ⟨_, rfl⟩, fun _ => Safe.var _⟩
  have tail : ∀ point, images.map point = point.val.2 := fun point =>
    environment_ext _ _ fun boundVar =>
      (SafeKit.Images.lookup_map images boundVar point).trans (varOn_apply _ _ _)
  obtain ⟨substituted, equal⟩ := denoteOn_subst SafeKit.renaming phrase _ region extended images
    (fun point => (tail point) ▸ projects _ point.property) safe
  unfold Syntax.Core.Phrase.weaken
  rw [← Syntax.Core.Phrase.subst_ofRenaming]
  exact ⟨substituted, fun point => (equal point).trans (congrArg _ (Subtype.ext (tail point)))⟩

/-- Substitution admits every value: a weakened value is safe beneath a new
binder wherever the value was, by `weaken_safe`. -/
@[trust_claim] def SafeKit.substitution : SafeKit where
  Admits _ := True
  var _ := trivial
  weaken _ := trivial
  weakenOn := by
    intro context ty bound value _ region extended projects safe
    exact (weaken_safe value projects safe).1
  weaken_meaning := by
    intro context ty bound value _ region extended projects safe weakened point
    rw [← meaningOn_eq_get, ← meaningOn_eq_get]
    exact (weaken_safe value projects safe).2 point

/-- Images safe on a region, for the substitution kit. -/
@[trust_claim] theorem SafeKit.Images.ofSafe {source target : Syntax.Core.Ctx}
    {substitution : Syntax.Binding.Substitution source target} {region : Region target}
    (safe : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (substitution boundVar) region) : SafeKit.substitution.Images substitution region :=
  ⟨fun _ => trivial, safe⟩

/-- Substitution preserves safety wherever the substituted values are safe and
send the environment into the original region of safety. Evaluate the original
phrase in that environment to obtain the new meaning. -/
@[trust_claim] theorem subst_safe {source target : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment)
    (substitution : Syntax.Binding.Substitution source target) {region : Region source}
    {targetRegion : Region target} (images : SafeKit.substitution.Images substitution targetRegion)
    (maps : ∀ point, region (images.map point)) (safe : Safe phrase region) :
    ∃ substituted : Safe (phrase.subst substitution) targetRegion,
      ∀ point,
        meaningOn (phrase.subst substitution) targetRegion substituted point =
          meaningOn phrase region safe ⟨images.map point, maps point⟩ :=
  denoteOn_subst SafeKit.substitution phrase substitution region targetRegion images maps safe

/-- For a safe application of an abstraction to a value, substituting the
value into the body preserves safety and meaning on the same region. -/
@[trust_claim] theorem beta_safe {context : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (argument :: context) (.val result))
    (value : Syntax.Core.Phrase context (.val argument)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.app (Syntax.Core.Phrase.lam body) value) region) :
    ∃ instantiated : Safe (body.instantiate value) region,
      ∀ point,
        (denoteOn (body.instantiate value) region).get instantiated point =
          (denoteOn (Syntax.Core.Phrase.app (Syntax.Core.Phrase.lam body) value) region).get safe
            point := by
  have images : SafeKit.substitution.Images (Syntax.Binding.Substitution.single value) region :=
    SafeKit.Images.ofSafe fun boundVar => by
      cases boundVar with
      | head => exact safe.app_argument
      | tail boundVar => exact Safe.var _
  have tail : ∀ point, (images.map point).2 = point.val := fun point =>
    environment_ext _ _ fun boundVar =>
      (SafeKit.Images.lookup_map images (.tail boundVar) point).trans (varOn_apply _ _ _)
  have head : ∀ point,
      (images.map point).1 = meaningOn value region safe.app_argument point := fun point =>
        SafeKit.Images.lookup_map images .head point
  have maps : ∀ point, region.extend argument (images.map point) := fun point => by
    show region (images.map point).2
    rw [tail point]
    exact point.property
  obtain ⟨substituted, equal⟩ :=
    denoteOn_subst SafeKit.substitution body (Syntax.Binding.Substitution.single value) (region.extend argument)
      region images maps safe.app_function.lam_body
  exact ⟨substituted,
    fun point =>
      (congrArg (fun meaning => Hom.toFun meaning point)
          (meaningOn_eq_get _ _ substituted)).symm.trans
        ((equal point).trans ((congrArg _ (Subtype.ext (Prod.ext (head point) (tail point)))).trans
          (((appOn_apply _ _ safe safe.app_function safe.app_argument point).trans
              (lamOn_apply _ safe.app_function safe.app_function.lam_body point _)).symm.trans
            (congrArg (fun meaning => Hom.toFun meaning point) (meaningOn_eq_get _ _ safe)))))⟩

/-- Forcing a thunk is safe exactly where its body is safe and has the same
meaning there. -/
@[trust_claim] theorem force_thunk_safe {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {result : Syntax.Type.Ty} (body : Syntax.Core.Phrase context (.code grade result))
    (region : Region context) :
    ∃ same : Safe (Syntax.Core.Phrase.force (Syntax.Core.Phrase.thunk body)) region ↔ Safe body region,
      ∀ (safe : Safe body region),
        meaningOn (Syntax.Core.Phrase.force (Syntax.Core.Phrase.thunk body)) region
            (same.mpr safe) = meaningOn body region safe :=
  ⟨⟨fun safe => safe.force_child.thunk_body, fun safe => Safe.force (Safe.thunk safe)⟩,
    fun safe =>
      Hom.ext fun point =>
        (forceOn_apply _ _ (Safe.thunk safe) point).trans (thunkOn_apply _ _ safe point)⟩

/-- Given a substitution that undoes a renaming, recover the original phrase's
safety and meaning on any region that the substitution maps into the renamed
phrase's region of safety. -/
@[trust_claim] theorem rename_safe_reflect {source target : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment)
    (contextMap : Syntax.Binding.Renaming source target)
    (inverse : Syntax.Binding.Substitution target source)
    (undoes : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      inverse (contextMap boundVar) = .var boundVar)
    {extended : Region target} {region : Region source}
    (images : SafeKit.substitution.Images inverse region)
    (maps : ∀ point, extended (images.map point))
    (safe : Safe (phrase.rename contextMap) extended) :
    ∃ reflected : Safe phrase region,
      ∀ point,
        (denoteOn phrase region).get reflected point =
          (denoteOn (phrase.rename contextMap) extended).get safe
            ⟨images.map point, maps point⟩ := by
  have identity : @Syntax.Binding.Substitution.preRename source target source contextMap inverse =
      @Syntax.Binding.Substitution.id source := by
    funext ty boundVar
    exact undoes boundVar
  have restored : (phrase.rename contextMap).subst inverse = phrase := by
    rw [Syntax.Core.Phrase.subst_rename, identity, Syntax.Core.Phrase.subst_id]
  have substituted := denoteOn_subst SafeKit.substitution (phrase.rename contextMap) inverse
    extended region images maps safe
  simp only [meaningOn_eq_get] at substituted
  generalize (phrase.rename contextMap).subst inverse = image at restored substituted
  subst restored
  exact substituted

/-- Suppose a weakened phrase is safe on a region. If a safe value extends
each environment into that region, the original phrase is safe there with the
same meaning. -/
@[trust_claim] theorem weaken_safe_reflect {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} {bound : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase context judgment) {region : Region context}
    {extended : Region (bound :: context)} (value : Syntax.Core.Phrase context (.val bound))
    (valueSafe : Safe value region)
    (extends_ : ∀ point, extended ((denoteOn value region).get valueSafe point, point.val))
    (safe : Safe (phrase.weaken bound) extended) :
    ∃ reflected : Safe phrase region,
      ∀ point,
        (denoteOn phrase region).get reflected point =
          (denoteOn (phrase.weaken bound) extended).get safe
            ⟨((denoteOn value region).get valueSafe point, point.val), extends_ point⟩ := by
  have images : SafeKit.substitution.Images (Syntax.Binding.Substitution.single value) region :=
    SafeKit.Images.ofSafe fun boundVar => by
      cases boundVar with
      | head => exact valueSafe
      | tail boundVar => exact Safe.var _
  have same : ∀ point,
      images.map point = ((denoteOn value region).get valueSafe point, point.val) := fun point =>
        Prod.ext
          ((SafeKit.Images.lookup_map images .head point).trans
            (congrArg (fun meaning => Hom.toFun meaning point) (meaningOn_eq_get value region _)))
          (environment_ext _ _ fun boundVar =>
            (SafeKit.Images.lookup_map images (.tail boundVar) point).trans (varOn_apply _ _ _))
  obtain ⟨reflected, equal⟩ := rename_safe_reflect phrase (Syntax.Binding.Renaming.weaken bound)
    (Syntax.Binding.Substitution.single value) (fun _ => rfl) images
    (fun point => (same point) ▸ extends_ point) safe
  exact ⟨reflected, fun point => (equal point).trans (congrArg _ (Subtype.ext (same point)))⟩

end RePPL.Ch.Meaning.Safe.Substitution
