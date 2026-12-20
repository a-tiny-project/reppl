module

public import RePPL.Ch.Meaning.FirstOrder.MemoCache
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Equations
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo

open Probability Probability.QuasiBorel Syntax.Core Syntax.Type Safe.Meaning Space.Types
open Space.Monad FirstOrder.MemoCache

variable {context : Ctx} {key value result : Ty} {grade : Grade}
  (keyed : Key key) (order : Syntax.FirstOrder value)

@[trust_claim] theorem bind_coordinate {Y : Space SFinite.realSource}
    (body : Hom (environment (key :: context)) (laws .prob (space value)))
    (input : (environment context).Carrier) (i : (space key).Carrier)
    (k : Hom (space value) (SFinite.object Y)) :
    SFinite.bind (Laws.embed .prob (space (.arrow key value))
        (Space.Countable.memValue keyed order body input))
        (Hom.comp k (Keyed.readAt i)) =
      SFinite.bind (Laws.embed .prob (space value) (body (i, input))) k := by
  let table := Laws.embed .prob (space (.arrow key value)) (Space.Countable.memValue keyed order body input)
  refine (Keyed.lazyRead keyed order body input i
    (Hom.comp k (Space.first _ _)) (fun _ _ _ _ => rfl)).trans ?_
  refine SFinite.bind_congr rfl fun v => ?_
  rw [SFinite.bindContext_apply]
  change SFinite.bind table (Hom.constant _ _ (k v)) = k v
  rw [SFinite.bind_const, show SFinite.mass _ table = Real.ENNReal.one from SFinite.ofProbability_univ _,
    SFinite.scale_one]

@[trust_claim] theorem bind_single_key {body : Code (key :: context) .prob value}
    {observe : Code (.arrow key value :: context) grade result}
    {draw : Code context .prob value} {finish : Code (value :: context) grade result}
    (bodySafe : Safe body Measure.Set.univ) (observeSafe : Safe observe Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (finishSafe : Safe finish Measure.Set.univ)
    (input : (environment context).Carrier) (i : (space key).Carrier)
    (fresh : meaning draw drawSafe input = meaning body bodySafe (i, input))
    (only : ∀ table : (space (.arrow key value)).Carrier,
      meaning finish finishSafe (table i, input) = meaning observe observeSafe (table, input)) :
    meaning (.bind draw finish) (Safe.bind drawSafe finishSafe) input =
      meaning (.bind (.mem keyed body) observe)
        (Safe.bind (Safe.mem_firstOrder keyed bodySafe order) observeSafe) input := by
  apply Laws.embed_injective (Grade.join .prob grade) (space result)
  rw [bind_embed_everywhere draw finish _ drawSafe finishSafe,
    bind_embed_everywhere (.mem keyed body) observe _ (Safe.mem_firstOrder keyed bodySafe order) observeSafe,
    Safe.Values.mem_firstOrder keyed body bodySafe order, fresh,
    ← bind_coordinate keyed order (meaning body bodySafe) input i]
  exact SFinite.bind_congr rfl fun table => congrArg (Laws.embed grade (space result)) (only table)

end RePPL.Ch.Meaning.Memo
