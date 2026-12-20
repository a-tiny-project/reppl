module

public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Syntax.Binding.PartialRenaming

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Rewrite

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

variable {context : Ctx} {first result : Ty} {left right : Grade}

theorem bind_weaken_embed (source : Code context left first) (body : Code context right result)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join left right) (Space.Types.space result)
        (Safe.Meaning.meaning (.bind source (body.weaken first))
          (Safe.bind sourceSafe (Safe.rename body (Renaming.weaken first) bodySafe)) input) =
      SFinite.scale (Space.Types.space result)
        (SFinite.mass (Space.Types.space first)
          (Space.Monad.Laws.embed left (Space.Types.space first)
            (Safe.Meaning.meaning source sourceSafe input)),
          Space.Monad.Laws.embed right (Space.Types.space result)
            (Safe.Meaning.meaning body bodySafe input)) := by
  rw [Safe.Meaning.bind_embed_everywhere source (body.weaken first)
    (Safe.bind sourceSafe (Safe.rename body (Renaming.weaken first) bodySafe))
    sourceSafe (Safe.rename body (Renaming.weaken first) bodySafe) input]
  refine (congrArg (SFinite.bind _) (Hom.ext fun value => ?_)).trans (SFinite.bind_const _ _)
  exact congrArg (Space.Monad.Laws.embed right (Space.Types.space result))
    (Safe.Meaning.weaken body bodySafe (Safe.rename body (Renaming.weaken first) bodySafe)
      value input)

theorem probability_bind_weaken_lawRefines (source : Code context .prob first)
    (body : Code context right result)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ) :
    LawRefines (.bind source (body.weaken first)) body := by
  refine LawRefines.of_meaning_eq
    (Safe.bind sourceSafe (Safe.rename body (Renaming.weaken first) bodySafe)) bodySafe ?_
  apply Space.Laws.ext_embed right
  intro input
  have equal := bind_weaken_embed source body sourceSafe bodySafe input
  change Space.Monad.Laws.embed right (Space.Types.space result) _ = _ at equal
  have mass : SFinite.mass (Space.Types.space first)
      (Space.Monad.Laws.embed .prob (Space.Types.space first)
        (Safe.Meaning.meaning source sourceSafe input)) = Real.ENNReal.one :=
    SFinite.ofProbability_univ _
  rw [mass, SFinite.scale_one] at equal
  exact equal.symm

theorem probability_bind_drop_lawRefines (source : Code context .prob first)
    (body : Code (first :: context) right result) (dropped : Code context right result)
    (unused : PartialRenaming.dropHead? body = some dropped)
    (sourceSafe : Safe source Measure.Set.univ) (droppedSafe : Safe dropped Measure.Set.univ) :
    LawRefines (.bind source body) dropped := by
  rw [← PartialRenaming.weaken_of_dropHead? unused]
  exact probability_bind_weaken_lawRefines source dropped sourceSafe droppedSafe

end RePPL.Ch.Meaning.Rewrite
