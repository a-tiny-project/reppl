module

public import RePPL.Ch.Meaning.Safe.Certificate
public import RePPL.Ch.Meaning.Safe.Substitution
public import RePPL.Ch.Meaning.Space.Countable
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # Region certificates

Some promoted code is safe only where its environment is good: the stick
search over a table of sticks has mass one exactly where the sticks' weights
sum to one (`Stick.Support.search_promote_safe`), which no environment
satisfies by its syntax and the sticks' law satisfies almost surely. A
`RegionCertificate` supplies such a code's safety on a measurable region of its
context's environments, proved once.

A region certificate covers a code that is its code at admitted arguments, as a
`Certificate` does, and the covered code is safe where the arguments' values
land in the certified region (`regionAt?_safe`): the region pulled back along
the arguments (`pullback`), which is measurable when the certified region is
(`pullback_measurable`). Whoever binds the code's environment owes the rest:
that the law it draws the environment from puts it in that region almost
surely, which `bind_safe_on` composes. A certificate is the region certificate
of the whole space (`Certificate.toRegion`). An environment is in the pullback
exactly when the arguments' values there land in the region (`pullback_at`),
and a bind into certified code is safe when its source's law lands there
almost surely (`bind_safe`); for a probability source, almost-sure landing is
the bind's condition (`enters_of_ae`). A region quantified over every value of
a countable key is measurable when its body is (`forallKey_measurable`), so a
code that runs certified code at each key, as a memo table does, has a
measurable region.
-/

namespace RePPL.Ch.Meaning.Safe

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Syntax.Binding (Substitution)

/-- A probability code safe on a measurable region of its context's
environments. -/
structure RegionCertificate where
  context : Ctx
  ty : Ty
  code : Code context .prob ty
  region : Region context
  measurable : (Space.Types.environment context).toMeasurable.Measurable region
  safe : Safe code region

/-- A certificate is safe on the whole space. -/
def Certificate.toRegion (certificate : Certificate) : RegionCertificate where
  context := certificate.context
  ty := certificate.ty
  code := certificate.code
  region := Measure.Set.univ
  measurable := (Space.Types.environment certificate.context).toMeasurable.univ
  safe := certificate.safe

/-- A region universally quantified over a countable key's values is
measurable when the region is: it is the intersection, over the key's codes, of
the region's sections. -/
@[trust_claim] theorem forallKey_measurable {key : Ty} (keyEvidence : Key key) {context : Ctx}
    {region : Region (key :: context)}
    (measurable : (Space.Types.environment (key :: context)).toMeasurable.Measurable region) :
    (Space.Types.environment context).toMeasurable.Measurable
      (fun input => ∀ value : (Space.Types.space key).Carrier, region (value, input)) := by
  have sets : (fun input : (Space.Types.environment context).Carrier =>
      ∀ value : (Space.Types.space key).Carrier, region (value, input)) =
      Measure.Set.iInter fun code : Nat => fun input =>
        ∀ value : (Space.Types.space key).Carrier,
          Space.Countable.keyCode keyEvidence value = code → region (value, input) := by
    funext input
    exact propext ⟨fun holds _ value _ => holds value,
      fun holds value => holds _ value rfl⟩
  rw [sets]
  apply (Space.Types.environment context).toMeasurable.iInter
  intro code
  by_cases named : ∃ value : (Space.Types.space key).Carrier,
      Space.Countable.keyCode keyEvidence value = code
  · obtain ⟨value, encoded⟩ := named
    have section_ : (fun input : (Space.Types.environment context).Carrier =>
        ∀ other : (Space.Types.space key).Carrier,
          Space.Countable.keyCode keyEvidence other = code → region (other, input)) =
        fun input => region (value, input) := by
      funext input
      exact propext ⟨fun holds => holds value encoded, fun holds other same =>
        Space.Countable.keyCode_injective keyEvidence (same.trans encoded.symm) ▸ holds⟩
    rw [section_]
    exact (Space.pair (Hom.constant _ _ value) (Hom.identity _)).toMeasurable measurable
  · have whole : (fun input : (Space.Types.environment context).Carrier =>
        ∀ other : (Space.Types.space key).Carrier,
          Space.Countable.keyCode keyEvidence other = code → region (other, input)) =
        Measure.Set.univ := by
      funext input
      exact propext ⟨fun _ => trivial, fun _ other same => (named ⟨other, same⟩).elim⟩
    rw [whole]
    exact (Space.Types.environment context).toMeasurable.univ

/-- A probability source lands a bind's continuation region when its law puts
almost every value there. -/
@[trust_claim] theorem enters_of_ae {context : Ctx} {first : Ty} (source : Phrase context (.code .prob first))
    {region : Region context} (sourceSafe : Safe source region)
    {continuation : Region (first :: context)} (point : region.space.Carrier)
    (lands : (SFinite.ofProbability (meaningOn source region sourceSafe point)).val.AE
      fun value => continuation (value, point.val)) :
    SFinite.safe (Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space first)) (meaningOn source region sourceSafe))
      (region.bindRegion continuation) point :=
  lands

namespace RegionCertificate

/-- The images of admitted arguments, safe everywhere. -/
@[trust_claim] theorem images {source target : Ctx} (arguments : Substitution source target)
    (admitted : Admitted arguments = true) :
    Substitution.SafeKit.substitution.Images arguments (Measure.Set.univ : Region target) :=
  Substitution.SafeKit.Images.ofSafe fun boundVar => Safe.of_pure (Admitted.at admitted boundVar) _

/-- The environments at which admitted arguments' values land in a region. -/
noncomputable def pullback {source target : Ctx} (region : Region source)
    (arguments : Substitution source target) (admitted : Admitted arguments = true) :
    Region target :=
  fun environment => region ((images arguments admitted).map ⟨environment, trivial⟩)

/-- The pullback of a measurable region is measurable: it is the preimage under
the arguments' meanings. -/
@[trust_claim] theorem pullback_measurable {source target : Ctx} {region : Region source}
    (measurable : (Space.Types.environment source).toMeasurable.Measurable region)
    (arguments : Substitution source target) (admitted : Admitted arguments = true) :
    (Space.Types.environment target).toMeasurable.Measurable (pullback region arguments admitted) :=
  Hom.toMeasurable
    (Hom.comp (images arguments admitted).map
      (Hom.subtypeLift (Hom.identity _) _ fun _ => trivial))
    measurable

/-- A phrase safe on a region, at admitted arguments, is safe on the region's
pullback along them. -/
@[trust_claim] theorem subst_pullback {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) {region : Region source} (safe : Safe phrase region)
    (arguments : Substitution source target) (admitted : Admitted arguments = true) :
    Safe (phrase.subst arguments) (pullback region arguments admitted) := by
  have restricted := (images arguments admitted).restrict
    (smaller := pullback region arguments admitted) fun _ _ => trivial
  refine (Substitution.subst_safe phrase arguments restricted (fun point => ?_) safe).1
  rw [Substitution.SafeKit.Images.map_restrict (images arguments admitted)
    (smaller := pullback region arguments admitted) (fun _ _ => trivial) point]
  exact point.property

/-- An environment lies in a pullback exactly when the arguments' values there
form an environment in the certified region. -/
@[trust_claim] theorem pullback_at {source target : Ctx} {region : Region source}
    (arguments : Substitution source target) (admitted : Admitted arguments = true)
    (environment : (Space.Types.environment target).Carrier)
    (original : (Space.Types.environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty)
      (safe : Safe (arguments boundVar) Measure.Set.univ),
      Meaning.meaning (arguments boundVar) safe environment = Space.Types.lookup boundVar original) :
    pullback region arguments admitted environment ↔ region original := by
  unfold pullback
  rw [Substitution.environment_ext ((images arguments admitted).map ⟨environment, trivial⟩) original
    fun boundVar => (Substitution.SafeKit.Images.lookup_map _ boundVar _).trans
      ((Meaning.meaningOn_eq_meaning _ ((images arguments admitted).safe boundVar) _ _).trans
        (agreement boundVar _))]

/-- Suppose the source of a bind is safe on a region and its law almost surely
places the pair of the sampled value and environment in the pullback. A
certificate for the continuation at those arguments then establishes safety of
the bind. -/
@[trust_claim] theorem bind_safe (certificate : RegionCertificate) {context : Ctx}
    {left : Grade} {first : Ty} (source : Phrase context (.code left first))
    {region : Region context} (sourceSafe : Safe source region)
    (arguments : Substitution certificate.context (first :: context))
    (admitted : Admitted arguments = true)
    (enters : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
          (meaningOn source region sourceSafe))
        (region.bindRegion (pullback certificate.region arguments admitted)) point) :
    Safe (Phrase.bind source (certificate.code.subst arguments)) region :=
  bind_safe_on source _ sourceSafe _
    (Region.bindRegion_measurable region
      (pullback_measurable certificate.measurable arguments admitted))
    (subst_pullback certificate.code certificate.safe arguments admitted) enters

/-- The certified code at a result type. -/
def at? (certificate : RegionCertificate) (ty : Ty) : Option (Code certificate.context .prob ty) :=
  if same : certificate.ty = ty then some (same ▸ certificate.code) else none

theorem at?_safe {certificate : RegionCertificate} {ty : Ty}
    {code : Code certificate.context .prob ty} (found : certificate.at? ty = some code) :
    Safe code certificate.region := by
  unfold at? at found
  split at found
  next same =>
    cases found
    obtain ⟨context, ty', code', region, measurable, safe⟩ := certificate
    dsimp only at same ⊢
    subst same
    exact safe
  next => cases found

/-- The region on which a certificate makes a code safe: when the code is the
certified code at admitted arguments, the certified region pulled back along
them. -/
noncomputable def regionAt? (certificate : RegionCertificate) {context : Ctx} {ty : Ty}
    (code : Code context .prob ty) : Option (Region context) :=
  match certificate.at? ty with
  | some certified =>
      match Ch.Syntax.Walk.Instance.instance? certified code with
      | some arguments =>
          if admitted : Admitted arguments = true then
            if certified.subst arguments = code then
              some (pullback certificate.region arguments admitted)
            else none
          else none
      | none => none
  | none => none

/-- A code a certificate covers is safe on the region it answers, which is
measurable. -/
@[trust_claim] theorem regionAt?_safe (certificate : RegionCertificate) {context : Ctx} {ty : Ty}
    {code : Code context .prob ty} {region : Region context}
    (found : certificate.regionAt? code = some region) :
    (Space.Types.environment context).toMeasurable.Measurable region ∧ Safe code region := by
  unfold regionAt? at found
  split at found
  next certified located =>
    split at found
    next arguments _ =>
      split at found
      next admitted =>
        split at found
        next same =>
          cases found
          subst same
          exact ⟨pullback_measurable certificate.measurable arguments admitted,
            subst_pullback certified (at?_safe located) arguments admitted⟩
        next => cases found
      next => cases found
    next => cases found
  next => cases found

end RegionCertificate

end RePPL.Ch.Meaning.Safe
