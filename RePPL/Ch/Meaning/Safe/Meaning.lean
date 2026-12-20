module

public import RePPL.Ch.Meaning.Space.Laws
public import RePPL.Ch.Meaning.Space.Renaming
public import RePPL.Ch.Meaning.Safe.Cast
public import RePPL.Ch.Meaning.Safe.Compare
import all RePPL.Ch.Meaning.Safe.Core
meta import Trust.Claim

/-!
# The global meaning

A phrase safe on every environment has a meaning on the whole environment
space: its meaning on the universal region, read through the identity lifted
into that region (`meaning`). On any smaller region where it is safe, its
meaning there is the global meaning read at the included environment
(`meaningOn_eq_meaning`), so a law proved of the global meaning holds on every
region.

A bind on a region is the sequence of its source's meaning and its
continuation's at the binder value paired with the environment (`bind_apply`),
and read as s-finite laws it binds them (`bind_embed`). A return is the Dirac
law of its value, and a lifted return the s-finite one. Renaming and
substitution by values safe everywhere keep a phrase safe everywhere, and the
result at an environment is the phrase at the environment its variables read
(`rename_at`, `subst_at`, `weaken`). Everywhere, a bind binds its parts'
global meanings (`bind_embed_everywhere`), a case split selects a branch's
global meaning (`sumCases_everywhere`), and a superposition sums its body's
(`superpose_everywhere`): each child's meaning on the region its parent reads
it is its global meaning there.

A pure value or argument tuple is safe on every region (`Safe.of_pure`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Meaning

open Probability Probability.QuasiBorel

namespace Region

/-- Every environment, as a point of the universal region. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Meaning.Safe.Region.everywhere
    (context : Syntax.Core.Ctx) :
    Hom (Space.Types.environment context) (Region.space (Measure.Set.univ : Region context)) :=
  (Hom.identity _).subtypeLift _ (fun _ => trivial)

@[simp, trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Region.everywhere_apply
    {context : Syntax.Core.Ctx} (point : (Space.Types.environment context).Carrier) :
    (Region.everywhere context point).val = point :=
  rfl

end Region

/-- The mathematical meaning (`⟦M θ⟧`) of a `λCh` model or expression across
every well-typed parameter setting: running a `Prob` program gives a normalized
probability distribution over outcomes, running a `Measure` program gives an
unnormalized weighted measure over outcomes, and evaluating a `Val` gives its
deterministic value.

Requires `safe : Safe phrase Measure.Set.univ` and returns a quasi-Borel
morphism `Hom (Space.Types.environment context) (Space.Values.judgmentSpace
judgment)` mapping each typed parameter environment to its value, argument
tuple, or law according to `judgment` and effect `Grade`. -/
@[trust_claim, no_expose] noncomputable def meaning {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (safe : Safe phrase Measure.Set.univ) :
    Hom (Space.Types.environment context) (Space.Values.judgmentSpace judgment) :=
  Hom.comp (meaningOn phrase _ safe) (Region.everywhere context)

/-- The global meaning is the meaning on the universal region, read at every
environment. -/
@[trust_claim] theorem meaning_eq_comp {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) (safe : Safe phrase Measure.Set.univ) :
    meaning phrase safe = Hom.comp (meaningOn phrase _ safe) (Region.everywhere context) :=
  (rfl)

@[simp, trust_claim] theorem meaning_apply {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (safe : Safe phrase Measure.Set.univ) (point : (Space.Types.environment context).Carrier) :
    meaning phrase safe point = meaningOn phrase _ safe ⟨point, trivial⟩ :=
  (rfl)

/-- On any region where it is safe, a phrase safe everywhere means its global
meaning at the included environment. -/
@[trust_claim] theorem meaningOn_eq_meaning {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (safe : Safe phrase Measure.Set.univ) {region : Region context}
    (regionSafe : Safe phrase region) (point : region.space.Carrier) :
    meaningOn phrase region regionSafe point = meaning phrase safe point.val :=
  meaningOn_coherent phrase regionSafe safe point.property trivial

/-- Equal phrases have one meaning on a region where both are safe, whichever
derivations read them: a derivation is a proof. -/
@[trust_claim] theorem meaningOn_congr {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {first second : Syntax.Core.Phrase context judgment} {region : Region context}
    (firstSafe : Safe first region) (secondSafe : Safe second region) (same : first = second) :
    meaningOn first region firstSafe = meaningOn second region secondSafe := by
  cases same
  rfl

/-- Equal phrases safe everywhere have one global meaning. -/
@[trust_claim] theorem meaning_congr {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {first second : Syntax.Core.Phrase context judgment} (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) (same : first = second) :
    meaning first firstSafe = meaning second secondSafe := by
  cases same
  rfl

variable {context : Syntax.Core.Ctx}

/-- A bind whose continuation is safe at every binder value over a region is
safe on the region. -/
@[trust_claim] theorem bind_safe {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result)) {region : Region context}
    (sourceSafe : Safe source region) (bodySafe : Safe body (region.extend first)) :
    Safe (Syntax.Core.Phrase.bind source body) region := by
  refine ⟨sourceSafe, region.extend first, ?_, bodySafe, fun point => ?_⟩
  · rw [Region.bindRegion_extend]
    exact (Space.product _ _).toMeasurable.univ
  · rw [Region.bindRegion_extend]
    exact Cast.safe_univ _ point

/-- Interpret a bind by sequencing the source and the continuation, evaluating
the latter with the bound value paired with the original environment. -/
@[trust_claim] theorem bind_apply {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.bind source body) region) (sourceSafe : Safe source region)
    (bodySafe : Safe body (region.extend first)) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.bind source body) region safe point =
      Space.Monad.Laws.sequence left right (meaningOn source region sourceSafe)
        (Hom.comp (meaningOn body (region.extend first) bodySafe) (region.extendMap first)) point :=
  Compare.glueSequence_sequence left right _ (Classical.choose_spec safe.2).1 _
    (Classical.choose_spec safe.2).2.2 _ _ point point rfl fun _ _ =>
      denoteOn_coherent body _ _ (Classical.choose_spec safe.2).2.1 bodySafe _ _ rfl

/-- The law of a bind when both the source and the continuation are safe
everywhere. -/
@[trust_claim] theorem bind_apply_everywhere {left right : Syntax.Type.Grade}
    {first result : Syntax.Type.Ty} (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result))
    (safe : Safe (Syntax.Core.Phrase.bind source body) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (point : (Space.Types.environment context).Carrier) :
    meaning (Syntax.Core.Phrase.bind source body) safe point =
      Space.Monad.Laws.sequence left right (meaning source sourceSafe) (meaning body bodySafe)
        point := by
  refine (bind_apply source body safe sourceSafe bodySafe (Region.everywhere context point)).trans
    ?_
  rw [Space.Monad.Laws.sequence_apply, Space.Monad.Laws.sequence_apply]
  rfl

/-- After embedding both laws into the space of s-finite measures, bind the
source law to the law of the continuation at each bound value. -/
@[trust_claim] theorem bind_embed {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.bind source body) region) (sourceSafe : Safe source region)
    (bodySafe : Safe body (region.extend first)) (point : region.space.Carrier) :
    Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) (Space.Types.space result)
        (meaningOn (Syntax.Core.Phrase.bind source body) region safe point) =
      SFinite.bind
        (Space.Monad.Laws.embed left (Space.Types.space first)
          (meaningOn source region sourceSafe point))
        (Hom.comp (Space.Monad.Laws.embed right (Space.Types.space result))
          (Hom.comp (meaningOn body (region.extend first) bodySafe)
            (Hom.comp (region.extendMap first)
              (Space.pair (Hom.identity (Space.Types.space first))
                (Hom.constant (Space.Types.space first) region.space point))))) := by
  rw [bind_apply source body safe sourceSafe bodySafe, Space.Monad.Laws.sequence_apply,
    Space.Laws.embed_bind, Space.Laws.embed_widenLeft]
  exact congrArg (SFinite.bind _) (Hom.ext fun _ => Space.Laws.embed_widenRight left right _ _)

/-- At the s-finite grade the embedding is the identity, so the bind law
applies directly. -/
@[trust_claim] theorem bind_sfin_apply {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code .sfin first))
    (body : Syntax.Core.Phrase (first :: context) (.code .sfin result)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.bind source body) region) (sourceSafe : Safe source region)
    (bodySafe : Safe body (region.extend first)) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.bind source body) region safe point =
      SFinite.bind (meaningOn source region sourceSafe point)
        (Hom.comp (meaningOn body (region.extend first) bodySafe)
          (Hom.comp (region.extendMap first)
            (Space.pair (Hom.identity (Space.Types.space first))
              (Hom.constant (Space.Types.space first) region.space point)))) :=
  bind_embed source body safe sourceSafe bodySafe point

/-- A return means the Dirac law of its value, as a morphism. -/
@[trust_claim] theorem ret_eq {ty : Syntax.Type.Ty} (value : Syntax.Core.Phrase context (.val ty))
    {region : Region context} (safe : Safe (Syntax.Core.Phrase.ret value) region) :
    meaningOn (Syntax.Core.Phrase.ret value) region safe =
      Hom.comp (Space.Monad.Laws.unit .prob _) (meaningOn value region safe.ret_value) :=
  Hom.ext (ret_apply value safe)

/-- A lifted return is the s-finite Dirac law of its value. -/
@[trust_claim] theorem lift_ret {ty : Syntax.Type.Ty} (value : Syntax.Core.Phrase context (.val ty))
    {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret value)) region) :
    meaningOn (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret value)) region safe =
      Hom.comp (SFinite.unit (Space.Types.space ty))
        (meaningOn value region safe.lift_body.ret_value) :=
  Hom.ext fun _ => SFinite.ofProbability_pure _

/-- A lifted return at a point, everywhere. -/
@[trust_claim] theorem lift_ret_at {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val ty))
    (safe : Safe (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret value)) Measure.Set.univ)
    (point : (Space.Types.environment context).Carrier) :
    meaning (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret value)) safe point =
      SFinite.unit (Space.Types.space ty) (meaning value safe.lift_body.ret_value point) :=
  SFinite.ofProbability_pure _

/-- Sequencing two safe steps in a generative model integrates the second step's
distribution or weighted measure over the random outcome drawn by the first
step, at every parameter environment.

Requires `Safe` on `Measure.Set.univ` for `source`, `body`, and their `bind`.
`Space.Monad.Laws.embed` places both grades in the shared space of s-finite
laws, and `SFinite.bind` composes the continuation law against the source law
while passing the sampled value alongside the outer environment `point`. -/
@[trust_claim] theorem bind_embed_everywhere {left right : Syntax.Type.Grade}
    {first result : Syntax.Type.Ty} (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result))
    (safe : Safe (Syntax.Core.Phrase.bind source body) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (point : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) (Space.Types.space result)
        (meaning (Syntax.Core.Phrase.bind source body) safe point) =
      SFinite.bind
        (Space.Monad.Laws.embed left (Space.Types.space first) (meaning source sourceSafe point))
        (Hom.comp (Space.Monad.Laws.embed right (Space.Types.space result))
          (Hom.comp (meaning body bodySafe)
            (Space.pair (Hom.identity (Space.Types.space first))
              (Hom.constant (Space.Types.space first) (Space.Types.environment context)
                point)))) := by
  rw [bind_apply_everywhere source body safe sourceSafe bodySafe, Space.Monad.Laws.sequence_apply,
    Space.Laws.embed_bind, Space.Laws.embed_widenLeft]
  exact congrArg (SFinite.bind _) (Hom.ext fun _ => Space.Laws.embed_widenRight left right _ _)

/-- A case split everywhere selects the branch its scrutinee's tag names, at
the payload beside the environment. -/
@[trust_claim] theorem sumCases_everywhere {left right : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {result : Syntax.Type.Ty} (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: context) (.code grade result))
    (second : Syntax.Core.Phrase (right :: context) (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.sumCases scrutinee first second) Measure.Set.univ)
    (scrutineeSafe : Safe scrutinee Measure.Set.univ) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ)
    (point : (Space.Types.environment context).Carrier) :
    meaning (Syntax.Core.Phrase.sumCases scrutinee first second) safe point =
      Space.Operations.sumCases (meaning scrutinee scrutineeSafe) (meaning first firstSafe)
        (meaning second secondSafe) point :=
  Region.cases_sumCases (region := Measure.Set.univ) ⟨point, trivial⟩ rfl
    (fun inner => meaningOn_eq_meaning first firstSafe _ inner)
    (fun inner => meaningOn_eq_meaning second secondSafe _ inner)

/-- A superposition everywhere sums its body's laws at every inhabitant of the
index beside the environment. -/
@[trust_claim] theorem superpose_everywhere {index result : Syntax.Type.Ty}
    (countable : Syntax.Core.Key index)
    (body : Syntax.Core.Phrase (index :: context) (.code .sfin result))
    (safe : Safe (Syntax.Core.Phrase.superpose countable body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) :
    meaning (Syntax.Core.Phrase.superpose countable body) safe =
      Space.Countable.superposeValue countable (meaning body bodySafe) := by
  have extended : Safe body (Region.extend Measure.Set.univ index) := safe
  refine Hom.ext fun point => ?_
  change Space.Countable.superposeValue countable
      (Hom.comp (meaningOn body _ extended) (Region.extendMap Measure.Set.univ index))
      ⟨point, trivial⟩ = _
  refine (Space.Countable.superposeValue_apply countable _ _).trans
    ((congrArg SFinite.Law.sum (funext fun position => ?_)).trans
      (Space.Countable.superposeValue_apply countable _ point).symm)
  cases (countable.enumeration Carrier.Base.base).decode position with
  | none => rfl
  | some value => exact meaningOn_eq_meaning body bodySafe extended _

section Substitution

variable {source target : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}

/-- The variables of a renaming, safe on every region: a variable is total. -/
theorem renamingImages (contextMap : Syntax.Binding.Renaming source target)
    (region : Region target) :
    Substitution.SafeKit.renaming.Images (Syntax.Binding.Substitution.ofRenaming contextMap)
      region :=
  ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩

/-- A renaming's variables, read at a point of a region, assemble the renamed
environment. -/
theorem renamingImages_map (contextMap : Syntax.Binding.Renaming source target)
    (region : Region target) (point : region.space.Carrier) :
    (renamingImages contextMap region).map point =
      Space.Renaming.renameEnvironment contextMap point.val :=
  Substitution.environment_ext _ _ fun boundVar =>
    (Substitution.SafeKit.Images.lookup_map (renamingImages contextMap region) boundVar point).trans
      (Space.Traversal.lookup_assemble (fun boundVar => Space.Types.lookup (contextMap boundVar))
        boundVar point.val).symm

/-- A renaming lifted past a binder reads the new head as itself and the rest
through the renaming. -/
@[trust_claim] theorem renameEnvironment_lift {bound : Syntax.Type.Ty}
    (contextMap : Syntax.Binding.Renaming source target)
    (point : (Space.Types.environment (bound :: target)).Carrier) :
    Space.Renaming.renameEnvironment (Syntax.Binding.Renaming.lift (bound := bound) contextMap)
        point = (point.1, Space.Renaming.renameEnvironment contextMap point.2) :=
  Substitution.environment_ext _ _ fun boundVar => by
    cases boundVar with
    | head => exact Space.Traversal.lookup_assemble _ .head _
    | tail boundVar =>
        exact (Space.Traversal.lookup_assemble _ (.tail boundVar) _).trans
          (Space.Traversal.lookup_assemble
            (fun boundVar => Space.Types.lookup (contextMap boundVar)) boundVar point.2).symm

/-- The identity renaming reads every environment as itself. -/
@[trust_claim] theorem renameEnvironment_identity {context : Syntax.Core.Ctx}
    (input : (Space.Types.environment context).Carrier) :
    Space.Renaming.renameEnvironment
        (fun boundVar => boundVar : Syntax.Binding.Renaming context context) input = input :=
  Substitution.environment_ext _ _ fun boundVar =>
    Space.Traversal.lookup_assemble (fun boundVar => Space.Types.lookup boundVar) boundVar input

/-- Weakening reads the environment beneath the new binder. -/
@[trust_claim] theorem renameEnvironment_weaken {context : Syntax.Core.Ctx}
    {bound : Syntax.Type.Ty} (point : (Space.Types.environment (bound :: context)).Carrier) :
    Space.Renaming.renameEnvironment (source := context) (Syntax.Binding.Renaming.weaken bound)
      point = point.2 :=
  Substitution.environment_ext _ _ fun boundVar =>
    Space.Traversal.lookup_assemble
      (fun boundVar => Space.Types.lookup (Syntax.Binding.Renaming.weaken bound boundVar))
      boundVar point

/-- A renaming read past one more binder reads the environment beneath it
through the renaming. -/
@[trust_claim] theorem renameEnvironment_skip {bound : Syntax.Type.Ty}
    (contextMap : Syntax.Binding.Renaming source target)
    (point : (Space.Types.environment (bound :: target)).Carrier) :
    Space.Renaming.renameEnvironment (Syntax.Binding.Renaming.skip bound contextMap) point =
      Space.Renaming.renameEnvironment contextMap point.2 :=
  Substitution.environment_ext _ _ fun boundVar =>
    (Space.Traversal.lookup_assemble _ boundVar point).trans
      (Space.Traversal.lookup_assemble
        (fun boundVar => Space.Types.lookup (contextMap boundVar)) boundVar point.2).symm

/-- A renaming extended by a variable reads that variable as the new head and
the rest through the renaming. -/
@[trust_claim] theorem renameEnvironment_extend {bound : Syntax.Type.Ty}
    (contextMap : Syntax.Binding.Renaming source target) (boundVar : Syntax.Core.Var target bound)
    (input : (Space.Types.environment target).Carrier) :
    Space.Renaming.renameEnvironment (Syntax.Binding.Renaming.extend contextMap boundVar) input =
      (Space.Types.lookup boundVar input, Space.Renaming.renameEnvironment contextMap input) :=
  Substitution.environment_ext _ _ fun entry => by
    cases entry with
    | head => exact Space.Traversal.lookup_assemble _ .head _
    | tail entry =>
        exact (Space.Traversal.lookup_assemble _ (.tail entry) _).trans
          (Space.Traversal.lookup_assemble
            (fun boundVar => Space.Types.lookup (contextMap boundVar)) entry input).symm

/-- RENAMING keeps a phrase safe everywhere. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.rename
    (phrase : Syntax.Core.Phrase source judgment)
    (contextMap : Syntax.Binding.Renaming source target) (safe : Safe phrase Measure.Set.univ) :
    Safe (phrase.rename contextMap) Measure.Set.univ := by
  rw [← Syntax.Core.Phrase.subst_ofRenaming]
  exact (Substitution.denoteOn_subst Substitution.SafeKit.renaming phrase _ _ _
    (renamingImages contextMap Measure.Set.univ) (fun _ => trivial) safe).1

/-- The interpretation of a renamed phrase agrees with the original
interpretation whenever corresponding variables have the same value in the two
environments. -/
@[trust_claim] theorem rename_at (phrase : Syntax.Core.Phrase source judgment)
    (safe : Safe phrase Measure.Set.univ) (contextMap : Syntax.Binding.Renaming source target)
    (renamed : Safe (phrase.rename contextMap) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (original : (Space.Types.environment source).Carrier)
    (agreement : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Space.Types.lookup (contextMap boundVar) input = Space.Types.lookup boundVar original) :
    meaning (phrase.rename contextMap) renamed input = meaning phrase safe original := by
  obtain ⟨_, equal⟩ := Substitution.denoteOn_subst Substitution.SafeKit.renaming phrase _ _ _
    (renamingImages contextMap Measure.Set.univ) (fun _ => trivial) safe
  revert renamed
  rw [← Syntax.Core.Phrase.subst_ofRenaming]
  intro renamed
  exact (equal ⟨input, trivial⟩).trans (Substitution.get_congr _ _
    (Substitution.environment_ext _ _ fun boundVar =>
      (Substitution.SafeKit.Images.lookup_map (renamingImages contextMap Measure.Set.univ) boundVar
          _).trans
        (agreement boundVar)))

/-- RENAMING keeps a phrase safe on a region whose renamed points the source
region contains. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.renameOn
    (phrase : Syntax.Core.Phrase source judgment)
    (contextMap : Syntax.Binding.Renaming source target) {region : Region source}
    {targetRegion : Region target}
    (maps : ∀ point : targetRegion.space.Carrier,
      region (Space.Renaming.renameEnvironment contextMap point.val))
    (safe : Safe phrase region) : Safe (phrase.rename contextMap) targetRegion := by
  rw [← Syntax.Core.Phrase.subst_ofRenaming]
  exact (Substitution.denoteOn_subst Substitution.SafeKit.renaming phrase _ region targetRegion
    (renamingImages contextMap targetRegion)
    (fun point => (renamingImages_map contextMap targetRegion point).symm ▸ maps point) safe).1

/-- Interpret a renamed phrase on a region by evaluating the original phrase
at the renamed point. -/
@[trust_claim] theorem rename_on (phrase : Syntax.Core.Phrase source judgment)
    (contextMap : Syntax.Binding.Renaming source target) {region : Region source}
    {targetRegion : Region target}
    (maps : ∀ point : targetRegion.space.Carrier,
      region (Space.Renaming.renameEnvironment contextMap point.val))
    (safe : Safe phrase region) (renamed : Safe (phrase.rename contextMap) targetRegion)
    (point : targetRegion.space.Carrier) :
    meaningOn (phrase.rename contextMap) targetRegion renamed point =
      meaningOn phrase region safe
        ⟨Space.Renaming.renameEnvironment contextMap point.val, maps point⟩ := by
  obtain ⟨_, equal⟩ := Substitution.denoteOn_subst Substitution.SafeKit.renaming phrase _ region targetRegion
    (renamingImages contextMap targetRegion)
    (fun point => (renamingImages_map contextMap targetRegion point).symm ▸ maps point) safe
  revert renamed
  rw [← Syntax.Core.Phrase.subst_ofRenaming]
  intro renamed
  exact (equal point).trans
    (Substitution.get_congr _ _ (renamingImages_map contextMap targetRegion point))

/-- RENAMING is composition with the renamed environment. -/
@[trust_claim] theorem rename (phrase : Syntax.Core.Phrase source judgment)
    (safe : Safe phrase Measure.Set.univ) (contextMap : Syntax.Binding.Renaming source target) :
    meaning (phrase.rename contextMap) (Safe.rename phrase contextMap safe) =
      Hom.comp (meaning phrase safe) (Space.Renaming.renameEnvironment contextMap) :=
  Hom.ext fun input =>
    rename_at phrase safe contextMap _ input _ fun boundVar =>
      (Space.Traversal.lookup_assemble (fun boundVar => Space.Types.lookup (contextMap boundVar))
        boundVar input).symm

/-- Weakening a phrase beneath a new binder leaves its meaning independent of
the new variable. -/
@[trust_claim] theorem weaken {bound : Syntax.Type.Ty} (phrase : Syntax.Core.Phrase source judgment)
    (safe : Safe phrase Measure.Set.univ) (weakened : Safe (phrase.weaken bound) Measure.Set.univ)
    (head : (Space.Types.space bound).Carrier) (image : (Space.Types.environment source).Carrier) :
    meaning (phrase.weaken bound) weakened (head, image) = meaning phrase safe image :=
  rename_at phrase safe (Syntax.Binding.Renaming.weaken bound) weakened (head, image) image fun _ =>
    rfl

/-- Substituting values safe everywhere into a phrase safe everywhere
preserves safety on the whole space. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.subst
    (phrase : Syntax.Core.Phrase source judgment)
    (substitution : Syntax.Binding.Substitution source target)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (substitution boundVar) Measure.Set.univ)
    (safe : Safe phrase Measure.Set.univ) : Safe (phrase.subst substitution) Measure.Set.univ :=
  (Substitution.subst_safe phrase substitution (Substitution.SafeKit.Images.ofSafe images)
    (fun _ => trivial) safe).1

/-- Interpret a substituted phrase by using an environment in which each
variable has the value of its image under the substitution. -/
@[trust_claim] theorem subst_at (phrase : Syntax.Core.Phrase source judgment)
    (safe : Safe phrase Measure.Set.univ) (substitution : Syntax.Binding.Substitution source target)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (substitution boundVar) Measure.Set.univ)
    (substituted : Safe (phrase.subst substitution) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (original : (Space.Types.environment source).Carrier)
    (agreement : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      meaning (substitution boundVar) (images boundVar) input =
        Space.Types.lookup boundVar original) :
    meaning (phrase.subst substitution) substituted input = meaning phrase safe original := by
  obtain ⟨_, equal⟩ :=
    Substitution.subst_safe phrase substitution (Substitution.SafeKit.Images.ofSafe images) (fun _ => trivial) safe
  exact (equal ⟨input, trivial⟩).trans (Substitution.get_congr _ _
    (Substitution.environment_ext _ _ fun boundVar =>
      (Substitution.SafeKit.Images.lookup_map (Substitution.SafeKit.Images.ofSafe images) boundVar
          _).trans
        (agreement boundVar)))

end Substitution

/-- Every deterministic value expression or argument tuple without suspended
computations (`Pure`) is automatically semantically safe on every input region.

`NotCode judgment` restricts the phrase to a value or argument tuple, and
`Syntax.Core.Pure phrase` rules out embedded `thunk`s. The theorem supplies
`Safe phrase region` for every `region : Region context`. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.of_pure {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} {phrase : Syntax.Core.Phrase context judgment}
    [notCode : Space.Values.NotCode judgment] (pure : Syntax.Core.Pure phrase) :
    ∀ region : Region context, Safe phrase region := by
  revert notCode pure
  induction phrase with
  | var | unit | literal | nullary | argsNil => intros; trivial
  | ret
  | prim
  | lift
  | bind
  | score
  | sumCases
  | superpose
  | mem
  | memRec
  | vmap
  | force
  | promote
  | fail
  | fix
  | rankFix
  | foldM
  | normalizeTotal =>
      intro notCode; exact (notCode.notCode _ _ rfl).elim
  | thunk => intro _ pure; exact absurd pure Bool.false_ne_true
  | unary _ _ childIH => intro _ pure region; exact childIH pure region
  | binary _ _ _ leftIH rightIH =>
      intro _ pure region
      simp only [Syntax.Core.Pure, Syntax.Core.Phrase.admitted, Bool.and_eq_true] at pure
      exact ⟨leftIH pure.1 region, rightIH pure.2 region⟩
  | atomEq _ _ leftIH rightIH
  | indexEq _ _ leftIH rightIH
  | indexArith _ _ _ leftIH rightIH
  | pair _ _ leftIH rightIH
  | app _ _ leftIH rightIH
  | tensorIndex _ _ leftIH rightIH
  | dotGeneral _ _ _ _ _ leftIH rightIH
  | argsCons _ _ leftIH rightIH =>
      intro _ pure region
      simp only [Syntax.Core.Pure, Syntax.Core.Phrase.admitted, Bool.and_eq_true] at pure
      exact ⟨leftIH pure.1 region, rightIH pure.2 region⟩
  | scatterAdd _ _ _ _ baseIH indicesIH updatesIH =>
      intro _ pure region
      simp only [Syntax.Core.Pure, Syntax.Core.Phrase.admitted, Bool.and_eq_true] at pure
      exact ⟨baseIH pure.1 region, indicesIH pure.2.1 region, updatesIH pure.2.2 region⟩
  | projectFirst _ childIH | projectSecond _ childIH | inl _ childIH | inr _ childIH =>
      intro _ pure region
      simp only [Syntax.Core.Pure, Syntax.Core.Phrase.admitted, Bool.and_eq_true] at pure
      exact childIH pure.2.2 region
  | lam _ childIH =>
      intro _ pure region
      simp only [Syntax.Core.Pure, Syntax.Core.Phrase.admitted, Bool.and_eq_true] at pure
      exact childIH pure.2.2 _
  | reduce _ _ _ childIH => intro _ pure region; exact childIH pure region
  | roll _ childIH => intro _ pure region; exact childIH (Syntax.Core.Pure.right pure) region
  | unroll _ same childIH =>
      intro _ pure region
      obtain ⟨rfl⟩ := same
      exact childIH (Syntax.Core.Pure.right pure) region
  | fold _ _ same algebraIH treeIH =>
      intro _ pure region
      obtain ⟨rfl⟩ := same
      simp only [Syntax.Core.Pure, Syntax.Core.Phrase.admitted, Bool.and_eq_true] at pure
      exact ⟨treeIH pure.2.2 region, algebraIH pure.2.1 region⟩
  | tabulate _ childIH => intro _ pure _; exact childIH pure _
  | valueSumCases _ _ _ firstIH secondIH thirdIH | ite _ _ _ firstIH secondIH thirdIH =>
      intro _ pure region
      simp only [Syntax.Core.Pure, Syntax.Core.Phrase.admitted, Bool.and_eq_true] at pure
      exact ⟨firstIH pure.1 region, secondIH pure.2.1 _, thirdIH pure.2.2 _⟩

/-- How much of the continuation must be safe to interpret a bind? At each
environment the source law must give full mass to the values for which the
continuation is safe. We can ignore the other values.

`region` contains the outer environments. `continuation` contains pairs of a
sampled value and an outer environment. `measurable` requires this set of
pairs to be measurable relative to `region`, and `mass` says its complement
has zero source mass at each input. We need `bodySafe` only on this set.

`embed` puts both laws in the space of s-finite measures. `SFinite.glue`
extends the continuation by zero outside its region and integrates it against
the source. -/
@[trust_claim] theorem bind_glue {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result)) {region : Region context}
    {continuation : Region (first :: context)}
    (safe : Safe (Syntax.Core.Phrase.bind source body) region) (sourceSafe : Safe source region)
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (bodySafe : Safe body continuation)
    (mass : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
          (meaningOn source region sourceSafe))
        (region.bindRegion continuation) point)
    (point : region.space.Carrier) :
    Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) (Space.Types.space result)
        (meaningOn (Syntax.Core.Phrase.bind source body) region safe point) =
      SFinite.glue
        (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
          (meaningOn source region sourceSafe))
        measurable
        (Hom.comp (Space.Monad.Laws.embed right (Space.Types.space result))
          (Hom.comp (meaningOn body continuation bodySafe) (region.bindMap continuation)))
        point := by
  have same : meaningOn (Syntax.Core.Phrase.bind source body) region safe point =
      glueSequence left right (meaningOn source region sourceSafe) measurable
        (Hom.comp (meaningOn body continuation bodySafe) (region.bindMap continuation)) mass
        point :=
    glueSequence_congr_at left right _ _ (Classical.choose_spec safe.2).1 measurable _ _
      (Classical.choose_spec safe.2).2.2 mass
      (denoteOn_coherent source region region safe.1 sourceSafe point point rfl) fun _ _ _ =>
        denoteOn_coherent body _ _ _ bodySafe _ _ rfl
  rw [same]
  exact Compare.glueSequence_embed left right _ measurable _ mass point

end RePPL.Ch.Meaning.Safe.Meaning
