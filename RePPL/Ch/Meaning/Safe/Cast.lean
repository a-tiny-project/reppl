module
public import RePPL.Ch.Surface.Derived.Basic

public import RePPL.Ch.Meaning.Safe
-- seal owner: proves `denoteOn`'s laws from its body.
import all RePPL.Ch.Meaning.Safe.Core
meta import Trust.Claim

/-!
# Casts on safe regions

A cast classifies a value and fails off the carrier. It is safe wherever the
classified value is. Where the classifier answers a carrier value, the cast
means that value's Dirac law; elsewhere it means the zero law (`cast_get`).

THE CAST LAW. A bind of a cast, whose continuation is safe at every carrier
value over the region, is safe on the region. It means the zero-extended
kernel of the continuation: the continuation at the carrier value where the
classifier answers one, and the zero law elsewhere (`bind_cast_get`). Where the
classifier answers a carrier value at every environment and the continuation
is a probability program, the bind promotes to the continuation's law there
(`promote_bind_cast`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Cast

open Probability Probability.QuasiBorel

/-- A source puts no mass off the whole product. -/
@[trust_claim] theorem safe_univ {context domain : Space Space.Types.randomSource}
    (laws : Hom context (SFinite.object domain)) (point : context.Carrier) :
    SFinite.safe laws Measure.Set.univ point := by
  have empty : Measure.Set.complement
        (SFinite.regionSection (context := context) (domain := domain) Measure.Set.univ point) =
      Measure.Set.empty := funext fun _ => propext ⟨fun outside => outside trivial, False.elim⟩
  unfold SFinite.safe
  rw [empty]
  exact Measure.Measure.empty_apply _

namespace Region

variable {context : Syntax.Core.Ctx}

/-- Every binder value over a region is the whole product over its subspace. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Region.bindRegion_extend
    (region : Region context) (first : Syntax.Type.Ty) :
    region.bindRegion (region.extend first) = Measure.Set.univ :=
  funext fun point => propext ⟨fun _ => trivial, fun _ => point.1.property⟩

end Region

variable {context : Syntax.Core.Ctx} {domain : Syntax.Type.Ty}

/-- A cast is safe wherever its classified value is. -/
@[trust_claim] theorem cast_safe (classified : Syntax.Core.Val context (.sum .unit domain))
    {region : Region context} (safe : Safe classified region) :
    Safe (Syntax.Core.Code.cast classified) region :=
  ⟨safe, trivial, trivial⟩

/-- A cast means the Dirac law of the carrier value where the classifier
answers one, and the zero law elsewhere. -/
@[trust_claim] theorem cast_get (classified : Syntax.Core.Val context (.sum .unit domain))
    {region : Region context} (safe : Safe classified region) (point : region.space.Carrier) :
    (denoteOn (Syntax.Core.Code.cast classified) region).get (cast_safe classified safe) point =
      match (denoteOn classified region).get safe point with
      | .inl _ => SFinite.zero _
      | .inr value => SFinite.pure _ value := by
  by_cases member : Hom.leftRegion ((denoteOn classified region).get safe) point
  · have spec : (denoteOn classified region).get safe point = .inl _ :=
      Hom.leftPayload_spec _ ⟨point, member⟩
    refine (Hom.cases_inside (Hom.leftRegion_measurable ((denoteOn classified region).get safe)) _ _
        point member).trans
      ?_
    rw [spec]
    rfl
  · have spec : (denoteOn classified region).get safe point = .inr _ :=
      Hom.rightPayload_spec _ ⟨point, member⟩
    refine (Hom.cases_outside (Hom.leftRegion_measurable ((denoteOn classified region).get safe)) _
        _ point member).trans
      ?_
    rw [spec]
    exact SFinite.ofProbability_pure _

/-- A bind of a cast whose continuation is safe at every carrier value over the
region is safe on the region. -/
@[trust_claim] theorem bind_cast_safe {right : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (classified : Syntax.Core.Val context (.sum .unit domain))
    (body : Syntax.Core.Phrase (domain :: context) (.code right result)) {region : Region context}
    (safe : Safe classified region) (bodySafe : Safe body (region.extend domain)) :
    Safe (Syntax.Core.Code.bind (Syntax.Core.Code.cast classified) body) region := by
  refine ⟨cast_safe classified safe, region.extend domain, ?_, bodySafe, fun point => ?_⟩
  · rw [Region.bindRegion_extend]
    exact (Space.product _ _).toMeasurable.univ
  · rw [Region.bindRegion_extend]
    exact safe_univ _ point

/-- THE CAST LAW. A bind of a cast means the continuation at the carrier value
where the classifier answers one, and the zero law elsewhere. -/
@[trust_claim] theorem bind_cast_get {right : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (classified : Syntax.Core.Val context (.sum .unit domain))
    (body : Syntax.Core.Phrase (domain :: context) (.code right result)) {region : Region context}
    (safe : Safe classified region) (bodySafe : Safe body (region.extend domain))
    (point : region.space.Carrier) :
    (denoteOn (Syntax.Core.Code.bind (Syntax.Core.Code.cast classified) body) region).get
        (bind_cast_safe classified body safe bodySafe) point =
      match (denoteOn classified region).get safe point with
      | .inl _ => SFinite.zero _
      | .inr value =>
          Space.Monad.Laws.embed right (Space.Types.space result)
            ((denoteOn body (region.extend domain)).get bodySafe
              ⟨(value, point.val), point.property⟩) := by
  let bound := bind_cast_safe classified body safe bodySafe
  let continuation := Classical.choose bound.2
  let chosen := Classical.choose_spec bound.2
  let completion : Hom (Space.product region.space (Space.Types.space domain))
      (SFinite.object (Space.Types.space result)) :=
    Hom.comp (Space.Monad.Laws.embed right _)
      (Hom.comp ((denoteOn body (region.extend domain)).get bodySafe)
        (Hom.comp (region.extendMap domain) (Space.swap _ _)))
  have glued : (denoteOn (Syntax.Core.Code.bind (Syntax.Core.Code.cast classified) body) region).get
        bound point =
      SFinite.bindContext ((denoteOn (Syntax.Core.Code.cast classified) region).get bound.1)
        completion point :=
    SFinite.glue_completion_at _ chosen.1
      (Hom.comp (Space.Monad.Laws.embed right _)
        (Hom.comp ((denoteOn body continuation).get chosen.2.1) (region.bindMap continuation)))
      completion
      (fun value member =>
        congrArg (Space.Monad.Laws.embed right _).toFun
          (denoteOn_coherent body (region.extend domain) continuation bodySafe chosen.2.1
            ⟨(value, point.val), point.property⟩ _ rfl))
      (chosen.2.2 point)
  rw [glued, SFinite.bindContext_apply, cast_get classified safe point]
  cases (denoteOn classified region).get safe point with
  | inl _ => exact SFinite.zero_bind _
  | inr value => exact SFinite.pure_bind _ _

/-- A bind of a cast, promoted, on a region where the classifier answers a
carrier value at every environment: safe, with the continuation's law at that
value. -/
@[trust_claim] theorem promote_bind_cast {result : Syntax.Type.Ty}
    (classified : Syntax.Core.Val context (.sum .unit domain))
    (body : Syntax.Core.Phrase (domain :: context) (.code .prob result)) {region : Region context}
    (safe : Safe classified region) (bodySafe : Safe body (region.extend domain))
    (carrier : region.space.Carrier → (Space.Types.space domain).Carrier)
    (classifies : ∀ point, (denoteOn classified region).get safe point = .inr (carrier point)) :
    ∃ promoted : Safe (Syntax.Core.Code.promote (Syntax.Core.Code.bind (Syntax.Core.Code.cast classified) body)) region,
      ∀ point,
        meaningOn
            (Syntax.Core.Code.promote
              (Syntax.Core.Code.bind (Syntax.Core.Code.cast classified) body))
            region promoted point =
          (denoteOn body (region.extend domain)).get bodySafe
            ⟨(carrier point, point.val), point.property⟩ := by
  have law : ∀ point,
      (denoteOn (Syntax.Core.Code.bind (Syntax.Core.Code.cast classified) body) region).get
          (bind_cast_safe classified body safe bodySafe) point =
        SFinite.ofProbability ((denoteOn body (region.extend domain)).get bodySafe
          ⟨(carrier point, point.val), point.property⟩) := fun point => by
    rw [bind_cast_get classified body safe bodySafe point, classifies point]
    rfl
  refine ⟨⟨bind_cast_safe classified body safe bodySafe, fun point => ?_⟩, fun point => ?_⟩
  · rw [law point]
    exact SFinite.ofProbability_probability _
  · apply SFinite.ofProbability_injective
    exact (SFinite.Law.ext rfl).trans (law point)

end RePPL.Ch.Meaning.Safe.Cast
