module

public import RePPL.Ch.Meaning.Memo.Translate.Values

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.IterationValues

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding Sound

variable {carried : Carried}

theorem foldM {source target : Ctx} {grade : Grade} {element state : Ty}
    (realize : Hom (StoreSpace carried.store) (SFinite.object (TableSpace carried)))
    (world : Simulate.World (StoreSpace carried.store))
    (actualM : Hom (StoreSpace carried.store) (SFinite.object (TableSpace carried)))
    (latent : Latent Effect state)
    (initial : Code source grade state) (step : Code (element :: state :: source) grade state)
    (rows : Val source (.list element))
    (initial' : Code (carried.store :: target) grade (.product (Latent.passing carried.store latent) carried.store))
    (step' : Code (carried.store :: element :: (Latent.passing carried.store latent) :: target) grade (.product (Latent.passing carried.store latent) carried.store))
    (rowsKept : Val target (.list element))
    (safe : Safe (Phrase.foldM initial step rows) Measure.Set.univ)
    (outSafe : Safe (Phrase.foldM initial' (step'.subst foldSubst) (rowsKept.weaken carried.store)) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ)
    (initialSafe' : Safe initial' Measure.Set.univ) (stepSafe' : Safe step' Measure.Set.univ)
    (keptSafe : Safe rowsKept Measure.Set.univ)
    (family : Hom (TableSpace carried) (Space.Types.environment source))
    (input : (Space.Types.environment target).Carrier) (start : (StoreSpace carried.store).Carrier)
    (rowsAt : Hom.comp (Safe.Meaning.meaning rows rowsSafe) family =
      Hom.constant _ _ (Safe.Meaning.meaning rowsKept keptSafe input))
    (initialSquare : Simulate.Square Simulate.Observation.equal realize world
      (Values carried actualM world state latent)
      (Hom.comp (Space.Monad.Laws.embed grade _) (Hom.comp (Safe.Meaning.meaning initial initialSafe) family))
      (targetAt initial' initialSafe' input) start)
    (stepSquares : ∀ row value value' later, world.le start later → (Values carried actualM world state latent) value value' later →
      Simulate.Square Simulate.Observation.equal realize world
        (Values carried actualM world state latent)
        (Hom.comp (Space.Monad.Laws.embed grade _) (Hom.comp (Safe.Meaning.meaning step stepSafe)
          (Space.pair (Hom.constant _ _ row) (Space.pair value family))))
        (targetAt step' stepSafe' (row, (value', input))) later) :
    Simulate.Square Simulate.Observation.equal realize world
      (Values carried actualM world state latent)
      (Hom.comp (Space.Monad.Laws.embed grade _)
        (Hom.comp (Safe.Meaning.meaning (Phrase.foldM initial step rows) safe) family))
      (targetAt (Phrase.foldM initial' (step'.subst foldSubst) (rowsKept.weaken carried.store)) outSafe input) start := by
  exact Sound.foldM_family_values realize world (Values carried actualM world state latent)
    initial step rows initial' step' rowsKept safe outSafe initialSafe stepSafe rowsSafe
    initialSafe' stepSafe' keptSafe family input start rowsAt initialSquare stepSquares

theorem stateFix {source target : Ctx} {grade : Grade} {state answer : Ty}
    (realize : Hom (StoreSpace carried.store) (SFinite.object (TableSpace carried)))
    (world : Simulate.World (StoreSpace carried.store))
    (actualM : Hom (StoreSpace carried.store) (SFinite.object (TableSpace carried)))
    (stateLatent : Latent Effect state) (answerLatent : Latent Effect answer)
    (initial : Val source state) (step : Code (state :: source) grade (.sum state answer))
    (initialKept : Val target (Latent.passing carried.store stateLatent))
    (step' : Code (carried.store :: (Latent.passing carried.store stateLatent) :: target) grade (.product (.sum (Latent.passing carried.store stateLatent) (Latent.passing carried.store answerLatent)) carried.store))
    (safe : Safe (Code.stateFix initial step) Measure.Set.univ)
    (outSafe : Safe (Code.stateFix (.pair (initialKept.weaken carried.store) (.var .head)) (outcome step')) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (keptSafe : Safe initialKept Measure.Set.univ) (stepSafe' : Safe step' Measure.Set.univ)
    (family : Hom (TableSpace carried) (Space.Types.environment source))
    (input : (Space.Types.environment target).Carrier) (start : (StoreSpace carried.store).Carrier)
    (initialAt : (Values carried actualM world state stateLatent) (Hom.comp (Safe.Meaning.meaning initial initialSafe) family)
      (Safe.Meaning.meaning initialKept keptSafe input) start)
    (stepSquares : ∀ value value' later, world.le start later → (Values carried actualM world state stateLatent) value value' later →
      Simulate.Square Simulate.Observation.equal realize world
        (Simulate.sumRelation (Values carried actualM world state stateLatent) (Values carried actualM world answer answerLatent))
        (Hom.comp (Space.Monad.Laws.embed grade _) (Hom.comp (Safe.Meaning.meaning step stepSafe)
          (Space.pair value family)))
        (targetAt step' stepSafe' (value', input)) later) :
    Simulate.Square Simulate.Observation.equal realize world
      (Values carried actualM world answer answerLatent)
      (Hom.comp (Space.Monad.Laws.embed .sfin _)
        (Hom.comp (Safe.Meaning.meaning (Code.stateFix initial step) safe) family))
      (targetAt (Code.stateFix (.pair (initialKept.weaken carried.store) (.var .head)) (outcome step')) outSafe input) start := by
  exact Sound.stateFix_family_values realize world (Values carried actualM world state stateLatent)
    (Values carried actualM world answer answerLatent) initial step initialKept step' safe outSafe
    initialSafe stepSafe keptSafe stepSafe' family input start initialAt stepSquares

end RePPL.Ch.Meaning.Memo.Translate.IterationValues
