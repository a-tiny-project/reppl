module

public import RePPL.Ch.Meaning.Memo.Translate.Values

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.ReadFamily

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

attribute [local instance low] Classical.propDecidable

variable {keyTy result : Ty} (keyed : Key keyTy) {base : Ctx}

noncomputable def sourceAt {source : Ctx} {grade : Grade} {ty : Ty}
    (code : Code source grade ty) (safe : Safe code Measure.Set.univ)
    (family : Hom (Sound.TableSpace (Carried.memo keyTy result)) (Space.Types.environment source)) :
    Hom (Sound.TableSpace (Carried.memo keyTy result)) (SFinite.object (Space.Types.space ty)) :=
  Hom.comp (Space.Monad.Laws.embed grade _) (Hom.comp (Safe.Meaning.meaning code safe) family)

theorem simulates (firstOrder : Syntax.FirstOrder result)
    (body : Code (keyTy :: base) .prob result) (bodySafe : Safe body Measure.Set.univ)
    (actualM : Hom (Sound.StoreSpace (Store keyTy result)) (SFinite.object (Sound.TableSpace (Carried.memo keyTy result))))
    {source target : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    {key : Val source keyTy} {key' : Val target keyTy}
    (keySafe : Safe key Measure.Set.univ) (keySafe' : Safe key' Measure.Set.univ)
    (safe : Safe (Code.ret (Translate.readAt hole key)) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (family : Hom (Sound.TableSpace (Carried.memo keyTy result)) (Space.Types.environment source))
    (tableAt : Hom.comp (Space.Types.lookup hole.tableVar) family = Hom.identity _)
    (keyAt : Hom.comp (Safe.Meaning.meaning key keySafe) family =
      Hom.constant _ _ (Safe.Meaning.meaning key' keySafe' input))
    (store : (Sound.StoreSpace (Store keyTy result)).Carrier)
    (insertion : Insertion := .append) :
    Simulate.Square Simulate.Observation.equal
      (Sound.realize keyed firstOrder body bodySafe hole input) Sound.storeWorld
      (V (Carried.memo keyTy result) actualM Sound.storeWorld
        (Latent.fill .pure result) (Latent.passing_fill_pure (Store keyTy result) result))
      (sourceAt (Code.ret (Translate.readAt hole key)) safe family)
      (Sound.targetAt (readCodeWith keyed body insertion hole key') (Sound.readCodeWith_safe keyed bodySafe keySafe' insertion) input) store := by
  apply Simulate.Square.mono (values := Simulate.Realizes (Space.first _ _))
    (fun value value' later related => (V.pure _ _ value value' later).mpr related)
  apply (Simulate.Square.iff_canonical
    (Sound.read_appends keyed hole bodySafe keySafe' (Sound.readCodeWith_safe keyed bodySafe keySafe' insertion) store input)).mpr
  intro codomain kernel
  have readSafe : Safe (Translate.readAt hole key) Measure.Set.univ := Safe.app (Safe.var _) keySafe
  have readAt := Sound.readAt_apply readSafe keySafe tableAt keyAt
  have sourceRun : Simulate.sourceRun (Sound.realize keyed firstOrder body bodySafe hole input)
      (sourceAt (Code.ret (Translate.readAt hole key)) safe family) kernel store =
      SFinite.bind (Sound.tableLaw keyed firstOrder body bodySafe (Sound.lowered hole input))
        (Sound.readKernel keyed store (Safe.Meaning.meaning key' keySafe' input) kernel) := by
    refine Sound.read_overlay keyed _ store _ kernel
      (sourceAt (Code.ret (Translate.readAt hole key)) safe family) fun table => ?_
    exact (Sound.ret_embed _ safe readSafe (family table)).trans (congrArg (SFinite.pure _) (readAt table))
  have targetRun : Simulate.targetRun
      (Sound.targetAt (readCodeWith keyed body insertion hole key') (Sound.readCodeWith_safe keyed bodySafe keySafe' insertion) input)
      (Simulate.canonical (Sound.realize keyed firstOrder body bodySafe hole input)
        (Space.first _ _) kernel) store =
      SFinite.bind
        (Space.Monad.Laws.embed .prob (Space.Types.space (.product result (Store keyTy result)))
          (Safe.Meaning.meaning (readCodeWith keyed body insertion hole key') (Sound.readCodeWith_safe keyed bodySafe keySafe' insertion)
            (store, input)))
        (Sound.observe keyed (Sound.tableLaw keyed firstOrder body bodySafe (Sound.lowered hole input)) kernel) := by
    unfold Simulate.targetRun
    refine SFinite.bind_congr rfl fun point => ?_
    obtain ⟨value, after⟩ := point
    unfold Simulate.canonical
    rw [SFinite.bindContext_apply, Hom.comp_apply]
    exact Sound.observe_overlay keyed _ kernel value after
  rw [sourceRun, targetRun]
  exact (Sound.read_kernel keyed firstOrder body bodySafe hole keySafe' input store kernel insertion).symm

theorem related (firstOrder : Syntax.FirstOrder result)
    (body : Code (keyTy :: base) .prob result) (bodySafe : Safe body Measure.Set.univ)
    (actualM : Hom (Sound.StoreSpace (Store keyTy result)) (SFinite.object (Sound.TableSpace (Carried.memo keyTy result))))
    {source target : Ctx} {hole : Hole (Carried.memo keyTy result) base source target}
    {key : Val source keyTy} {key' : Val target keyTy}
    (found : PartialRenaming.renameOption key hole.drop = some key')
    (keySafe : Safe key Measure.Set.univ) (keySafe' : Safe key' Measure.Set.univ)
    (safe : Safe (Code.ret (Translate.readAt hole key)) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (family : Hom (Sound.TableSpace (Carried.memo keyTy result)) (Space.Types.environment source))
    (store : (Sound.StoreSpace (Store keyTy result)).Carrier)
    (holds : Related (V (Carried.memo keyTy result) actualM Sound.storeWorld)
      hole store input family)
    (insertion : Insertion := .append) :
    Simulate.Square Simulate.Observation.equal
      (Sound.realize keyed firstOrder body bodySafe hole input) Sound.storeWorld
      (V (Carried.memo keyTy result) actualM Sound.storeWorld
        (Latent.fill .pure result) (Latent.passing_fill_pure (Store keyTy result) result))
      (sourceAt (Code.ret (Translate.readAt hole key)) safe family)
      (Sound.targetAt (readCodeWith keyed body insertion hole key') (Sound.readCodeWith_safe keyed bodySafe keySafe' insertion) input) store :=
  simulates keyed firstOrder body bodySafe actualM hole keySafe keySafe' safe input family
    (Related.table hole store input family holds) (Related.kept_meaning holds found keySafe keySafe') store insertion

theorem value_simulates (firstOrder : Syntax.FirstOrder result)
    (body : Code (keyTy :: base) .prob result) (bodySafe : Safe body Measure.Set.univ)
    (actualM : Hom (Sound.StoreSpace (Store keyTy result)) (SFinite.object (Sound.TableSpace (Carried.memo keyTy result))))
    {source target : Ctx} (hole : Hole (Carried.memo keyTy result) base source target)
    {key : Val source keyTy} {key' : Val target keyTy}
    (keySafe : Safe key Measure.Set.univ) (keySafe' : Safe key' Measure.Set.univ)
    (safe : Safe (Translate.readAt hole key) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (family : Hom (Sound.TableSpace (Carried.memo keyTy result)) (Space.Types.environment source))
    (tableAt : Hom.comp (Space.Types.lookup hole.tableVar) family = Hom.identity _)
    (keyAt : Hom.comp (Safe.Meaning.meaning key keySafe) family =
      Hom.constant _ _ (Safe.Meaning.meaning key' keySafe' input))
    (store : (Sound.StoreSpace (Store keyTy result)).Carrier)
    (insertion : Insertion := .append) :
    Simulate.Square Simulate.Observation.equal
      (Sound.realize keyed firstOrder body bodySafe hole input) Sound.storeWorld
      (V (Carried.memo keyTy result) actualM Sound.storeWorld
        (Latent.fill .pure result) (Latent.passing_fill_pure (Store keyTy result) result))
      (Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning (Translate.readAt hole key) safe) family))
      (Sound.targetAt (readCodeWith keyed body insertion hole key') (Sound.readCodeWith_safe keyed bodySafe keySafe' insertion) input) store := by
  have same : sourceAt (Code.ret (Translate.readAt hole key)) (Safe.ret safe) family =
      Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning (Translate.readAt hole key) safe) family) :=
    Hom.ext fun table => Sound.ret_embed _ (Safe.ret safe) safe (family table)
  rw [← same]
  intro observed continuation continuation' holds
  exact simulates keyed firstOrder body bodySafe actualM hole keySafe keySafe' (Safe.ret safe)
    input family tableAt keyAt store insertion continuation continuation' holds

theorem related_value (firstOrder : Syntax.FirstOrder result)
    (body : Code (keyTy :: base) .prob result) (bodySafe : Safe body Measure.Set.univ)
    (actualM : Hom (Sound.StoreSpace (Store keyTy result)) (SFinite.object (Sound.TableSpace (Carried.memo keyTy result))))
    {source target : Ctx} {hole : Hole (Carried.memo keyTy result) base source target}
    {key : Val source keyTy} {key' : Val target keyTy}
    (found : PartialRenaming.renameOption key hole.drop = some key')
    (keySafe : Safe key Measure.Set.univ) (keySafe' : Safe key' Measure.Set.univ)
    (safe : Safe (Translate.readAt hole key) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (family : Hom (Sound.TableSpace (Carried.memo keyTy result)) (Space.Types.environment source))
    (store : (Sound.StoreSpace (Store keyTy result)).Carrier)
    (holds : Related (V (Carried.memo keyTy result) actualM Sound.storeWorld)
      hole store input family)
    (insertion : Insertion := .append) :
    Simulate.Square Simulate.Observation.equal
      (Sound.realize keyed firstOrder body bodySafe hole input) Sound.storeWorld
      (V (Carried.memo keyTy result) actualM Sound.storeWorld
        (Latent.fill .pure result) (Latent.passing_fill_pure (Store keyTy result) result))
      (Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning (Translate.readAt hole key) safe) family))
      (Sound.targetAt (readCodeWith keyed body insertion hole key') (Sound.readCodeWith_safe keyed bodySafe keySafe' insertion) input) store :=
  value_simulates keyed firstOrder body bodySafe actualM hole keySafe keySafe' safe input family
    (Related.table hole store input family holds) (Related.kept_meaning holds found keySafe keySafe') store insertion

end RePPL.Ch.Meaning.Memo.Translate.ReadFamily
