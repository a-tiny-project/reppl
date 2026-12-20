module

public import RePPL.Ch.Meaning.Memo.Translate.Sound
public import RePPL.Ch.Meaning.Memo.Translate.Evaluation
public import RePPL.Ch.Meaning.Safe.PartialRenaming

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

abbrev ValueRelation (carried : Carried) :=
  {ty passed : Ty} → (latent : Latent Effect ty) →
    (mapped : Latent.passing carried.store latent = passed) →
    Hom (Sound.TableSpace carried) (Space.Types.space ty) →
    (Space.Types.space passed).Carrier → (Sound.StoreSpace carried.store).Carrier → Prop

def Related {carried : Carried} {base : Ctx} (values : ValueRelation carried) :
    {source target : Ctx} → Hole carried base source target →
      (Sound.StoreSpace carried.store).Carrier → (Space.Types.environment target).Carrier →
      Hom (Sound.TableSpace carried) (Space.Types.environment source) → Prop
  | _, _, .here, _, input, source =>
      source = Space.pair (Hom.identity _) (Hom.constant _ _ input)
  | _, _, .there _ inner, store, input, source =>
      Hom.comp (Space.first _ _) source = Hom.constant _ _ input.1 ∧
        Related values inner store input.2 (Hom.comp (Space.second _ _) source)
  | _, _, .reading latent mapped inner, store, input, source =>
      values latent mapped (Hom.comp (Space.first _ _) source) input.1 store ∧
        Related values inner store input.2 (Hom.comp (Space.second _ _) source)
  | _, _, .rankAgain state answer inner, store, input, source =>
      values (rankAgainLatent state answer) (rankAgainPassing carried.store state answer)
        (Hom.comp (Space.first _ _) source)
        (Safe.Meaning.meaning (curriedRankAgain (store := carried.store) (state := state) (answer := answer))
          Sound.curriedRankAgain_safe (input.1, ())) store ∧
        Related values inner store input.2 (Hom.comp (Space.second _ _) source)
  | _, _, .extra _ inner, store, input, source =>
      Related values inner store input.2 source

namespace Related

variable {carried : Carried} {base : Ctx} {values : ValueRelation carried}

private theorem shifted {target : Ctx} {bound ty : Ty} (choice : Option (Var target ty))
    (image : Var (bound :: target) ty) (found : Var.tail <$> choice = some image)
    (input : (Space.Types.environment (bound :: target)).Carrier)
    (family : Hom (Sound.TableSpace carried) (Space.Types.space ty))
    (holds : ∀ image, choice = some image →
      family = Hom.constant _ _ (Space.Types.lookup image input.2)) :
    family = Hom.constant _ _ (Space.Types.lookup image input) := by
  cases choice with
  | none => cases found
  | some image' => cases found; exact holds image' rfl

theorem kept {source target : Ctx} (hole : Hole carried base source target) :
    ∀ (store : (Sound.StoreSpace carried.store).Carrier)
      (input : (Space.Types.environment target).Carrier)
      (family : Hom (Sound.TableSpace carried) (Space.Types.environment source)),
      Related values hole store input family →
        ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
          hole.drop boundVar = some image →
            Hom.comp (Space.Types.lookup boundVar) family =
              Hom.constant _ _ (Space.Types.lookup image input) := by
  induction hole with
  | here =>
      intro store input source related ty boundVar image found
      subst related
      cases boundVar with
      | head => cases found
      | tail boundVar => cases found; exact Hom.ext fun _ => rfl
  | there bound inner holds =>
      intro store input source related ty boundVar image found
      cases boundVar with
      | head => cases found; exact related.1
      | tail boundVar =>
          exact shifted (inner.drop boundVar) image found input _
            (fun image found => holds store input.2 _ related.2 boundVar image found)
  | reading latent mapped inner holds =>
      intro store input source related ty boundVar image found
      cases boundVar with
      | head => cases found
      | tail boundVar =>
          exact shifted (inner.drop boundVar) image found input _
            (fun image found => holds store input.2 _ related.2 boundVar image found)
  | rankAgain state answer inner holds =>
      intro store input source related ty boundVar image found
      cases boundVar with
      | head => cases found
      | tail boundVar =>
          exact shifted (inner.drop boundVar) image found input _
            (fun image found => holds store input.2 _ related.2 boundVar image found)
  | extra bound inner holds =>
      intro store input source related ty boundVar image found
      exact shifted (inner.drop boundVar) image found input _
        (fun image found => holds store input.2 source related boundVar image found)

theorem kept_meaning {source target : Ctx} {hole : Hole carried base source target}
    {store : (Sound.StoreSpace carried.store).Carrier} {input : (Space.Types.environment target).Carrier}
    {family : Hom (Sound.TableSpace carried) (Space.Types.environment source)}
    (related : Related values hole store input family)
    {judgment : Judgment} {phrase : Phrase source judgment} {out : Phrase target judgment}
    (found : PartialRenaming.renameOption phrase hole.drop = some out)
    (safe : Safe phrase Measure.Set.univ) (outSafe : Safe out Measure.Set.univ) :
    Hom.comp (Safe.Meaning.meaning phrase safe) family =
      Hom.constant _ _ (Safe.Meaning.meaning out outSafe input) := by
  refine Hom.ext fun table => ?_
  exact Safe.PartialRenaming.meaning_at phrase out hole.drop found safe outSafe (family table) input
    (fun boundVar image found => congrArg (fun reading => reading table)
      (kept hole store input family related boundVar image found))

theorem reading {source target : Ctx} {bound passed : Ty}
    {hole : Hole carried base source target} {latent : Latent Effect bound}
    {mapped : Latent.passing carried.store latent = passed}
    {store : (Sound.StoreSpace carried.store).Carrier}
    {input : (Space.Types.environment target).Carrier}
    {family : Hom (Sound.TableSpace carried) (Space.Types.environment source)}
    {value : Hom (Sound.TableSpace carried) (Space.Types.space bound)}
    {value' : (Space.Types.space passed).Carrier}
    (head : values latent mapped value value' store)
    (tail : Related values hole store input family) :
    Related values (.reading latent mapped hole) store (value', input) (Space.pair value family) := by
  change values latent mapped (Hom.comp (Space.first _ _) (Space.pair value family)) value' store ∧
    Related values hole store input (Hom.comp (Space.second _ _) (Space.pair value family))
  simpa only [Space.first_pair, Space.second_pair] using And.intro head tail

theorem there {source target : Ctx} {bound : Ty}
    {hole : Hole carried base source target}
    {store : (Sound.StoreSpace carried.store).Carrier}
    {input : (Space.Types.environment target).Carrier}
    {family : Hom (Sound.TableSpace carried) (Space.Types.environment source)}
    (value : (Space.Types.space bound).Carrier)
    (tail : Related values hole store input family) :
    Related values (.there bound hole) store (value, input)
      (Space.pair (Hom.constant _ _ value) family) := by
  change Hom.comp (Space.first _ _) (Space.pair (Hom.constant _ _ value) family) =
    Hom.constant _ _ value ∧ Related values hole store input
      (Hom.comp (Space.second _ _) (Space.pair (Hom.constant _ _ value) family))
  simp only [Space.first_pair, Space.second_pair]
  exact ⟨True.intro, tail⟩

theorem rankAgain {source target : Ctx} {state answer : Ty}
    {hole : Hole carried base source target}
    {store : (Sound.StoreSpace carried.store).Carrier}
    {input : (Space.Types.environment target).Carrier}
    {family : Hom (Sound.TableSpace carried) (Space.Types.environment source)}
    {value : Hom (Sound.TableSpace carried) (Space.Types.space (RankAgain state answer))}
    {value' : (Space.Types.space (RankAgainCarried carried.store state answer)).Carrier}
    (head : values (rankAgainLatent state answer) (rankAgainPassing carried.store state answer)
      value
      (Safe.Meaning.meaning (curriedRankAgain (store := carried.store) (state := state) (answer := answer))
        Sound.curriedRankAgain_safe (value', ())) store)
    (tail : Related values hole store input family) :
    Related values (.rankAgain state answer hole) store (value', input) (Space.pair value family) := by
  change values (rankAgainLatent state answer) (rankAgainPassing carried.store state answer)
      (Hom.comp (Space.first _ _) (Space.pair value family)) _ store ∧
    Related values hole store input (Hom.comp (Space.second _ _) (Space.pair value family))
  simpa only [Space.first_pair, Space.second_pair] using And.intro head tail

theorem rankVar {source target : Ctx} {state answer : Ty}
    {hole : Hole carried base source target}
    {sourceVar : Var source (RankAgain state answer)}
    {targetVar : Var target (RankAgainCarried carried.store state answer)}
    (found : Hole.RankVar hole sourceVar targetVar) :
    ∀ (store : (Sound.StoreSpace carried.store).Carrier)
      (input : (Space.Types.environment target).Carrier)
      (family : Hom (Sound.TableSpace carried) (Space.Types.environment source)),
      Related values hole store input family →
        values (rankAgainLatent state answer) (rankAgainPassing carried.store state answer)
          (Hom.comp (Space.Types.lookup sourceVar) family)
          (Safe.Meaning.meaning (curriedRankAgain (store := carried.store) (state := state) (answer := answer))
            Sound.curriedRankAgain_safe (Space.Types.lookup targetVar input, ())) store := by
  induction found with
  | here => intro _ _ _ related; exact related.1
  | there _ ih => intro store input _ related; exact ih store input.2 _ related.2
  | reading _ ih => intro store input _ related; exact ih store input.2 _ related.2
  | rankAgain _ ih => intro store input _ related; exact ih store input.2 _ related.2
  | extra _ ih => intro store input family related; exact ih store input.2 family related

/-- A hole with no reading position relates every input at every store to
some family: its kept positions are constants, and nothing else is asked. -/
theorem uniform : {source target : Ctx} → (hole : Hole carried base source target) →
    hole.uniform = true → ∀ (store : (Sound.StoreSpace carried.store).Carrier)
      (input : (Space.Types.environment target).Carrier),
      ∃ family : Hom (Sound.TableSpace carried) (Space.Types.environment source),
        Related values hole store input family
  | _, _, .here, _, _, _ => ⟨_, rfl⟩
  | _, _, .there _ inner, uniform', store, input =>
      let ⟨family, related⟩ := Related.uniform inner uniform' store input.2
      ⟨_, Related.there input.1 related⟩
  | _, _, .rankAgain .., uniform', _, _ => by cases uniform'
  | _, _, .extra _ inner, uniform', store, input => Related.uniform inner uniform' store input.2

theorem mono (world : Simulate.World (Sound.StoreSpace carried.store))
    (monotone : ∀ {ty passed : Ty} (latent : Latent Effect ty)
      (mapped : Latent.passing carried.store latent = passed)
      (source : Hom (Sound.TableSpace carried) (Space.Types.space ty))
      (target : (Space.Types.space passed).Carrier) (earlier later : (Sound.StoreSpace carried.store).Carrier),
      world.le earlier later → values latent mapped source target earlier →
        values latent mapped source target later)
    {source target : Ctx} (hole : Hole carried base source target) :
    ∀ (earlier later : (Sound.StoreSpace carried.store).Carrier)
      (input : (Space.Types.environment target).Carrier)
      (source : Hom (Sound.TableSpace carried) (Space.Types.environment source)),
      world.le earlier later → Related values hole earlier input source →
        Related values hole later input source := by
  induction hole with
  | here => intro earlier later input source above related; exact related
  | there bound inner holds =>
      intro earlier later input source above related
      exact ⟨related.1, holds earlier later input.2 _ above related.2⟩
  | reading latent mapped inner holds =>
      intro earlier later input source above related
      exact ⟨monotone latent mapped _ _ earlier later above related.1,
        holds earlier later input.2 _ above related.2⟩
  | rankAgain state answer inner holds =>
      intro earlier later input source above related
      exact ⟨monotone (rankAgainLatent state answer) (rankAgainPassing carried.store state answer)
          _ _ earlier later above related.1,
        holds earlier later input.2 _ above related.2⟩
  | extra bound inner holds =>
      intro earlier later input source above related
      exact holds earlier later input.2 _ above related

theorem table {source target : Ctx} (hole : Hole carried base source target) :
    ∀ (store : (Sound.StoreSpace carried.store).Carrier)
      (input : (Space.Types.environment target).Carrier)
      (source : Hom (Sound.TableSpace carried) (Space.Types.environment source)),
      Related values hole store input source →
        Hom.comp (Space.Types.lookup hole.tableVar) source = Hom.identity _ := by
  induction hole with
  | here =>
      intro store input source related
      subst related
      exact Hom.ext fun _ => rfl
  | there bound inner holds =>
      intro store input source related
      exact holds store input.2 _ related.2
  | reading latent mapped inner holds =>
      intro store input source related
      exact holds store input.2 _ related.2
  | rankAgain state answer inner holds =>
      intro store input source related
      exact holds store input.2 _ related.2
  | extra bound inner holds =>
      intro store input source related
      exact holds store input.2 _ related

end Related

namespace Sound

variable {carried : Carried} {base : Ctx}

theorem readAt_apply {source target : Ctx} {hole : Hole carried base source target}
    {key : Val source carried.key} (safe : Safe (readAt hole key) Measure.Set.univ)
    (keySafe : Safe key Measure.Set.univ)
    {family : Hom (TableSpace carried) (Space.Types.environment source)}
    {point : (Space.Types.space carried.key).Carrier}
    (tableAt : Hom.comp (Space.Types.lookup hole.tableVar) family = Hom.identity _)
    (keyAt : Hom.comp (Safe.Meaning.meaning key keySafe) family = Hom.constant _ _ point)
    (table : (TableSpace carried).Carrier) :
    Safe.Meaning.meaning (readAt hole key) safe (family table) = table point := by
  refine (Safe.Values.app_apply _ _ safe (Safe.var _) keySafe _).trans ?_
  rw [Safe.Values.var_apply]
  rw [show Space.Types.lookup hole.tableVar (family table) = table from
    congrArg (fun reading => reading table) tableAt]
  rw [show Safe.Meaning.meaning key keySafe (family table) = point from
    congrArg (fun reading => reading table) keyAt]

theorem lowered_reading {source target : Ctx} (hole : Hole carried base source target)
    {bound passed : Ty} (latent : Latent Effect bound)
    (mapped : Latent.passing carried.store latent = passed)
    (value : (Space.Types.space passed).Carrier) (input : (Space.Types.environment target).Carrier) :
    lowered (Hole.reading latent mapped hole) (value, input) = lowered hole input :=
  Safe.Substitution.environment_ext _ _ fun boundVar =>
    (Space.Traversal.lookup_assemble _ boundVar _).trans
      (Space.Traversal.lookup_assemble (fun {_} boundVar => Space.Types.lookup (hole.lower boundVar))
        boundVar input).symm

end Sound

end RePPL.Ch.Meaning.Memo.Translate
