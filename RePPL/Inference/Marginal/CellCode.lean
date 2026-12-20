module

import RePPL.Ch.Surface
public import RePPL.Inference.Marginal.Cell
public import RePPL.Inference.Marginal.Family

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.CellCode

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

export RePPL.Inference.Marginal (CellFamily)

theorem ret_embed {context : Ctx} {result : Ty} (returned : Val context result)
    (safe : Safe (Phrase.ret returned) Measure.Set.univ)
    (returnedSafe : Safe returned Measure.Set.univ) (input : (environment context).Carrier) :
    Space.Monad.Laws.embed .prob (space result) (Safe.Meaning.meaning (Phrase.ret returned) safe input) =
      SFinite.pure (space result) (Safe.Meaning.meaning returned returnedSafe input) :=
  (congrArg (Space.Monad.Laws.embed .prob (space result))
    (Safe.Rules.ret_everywhere_of returned safe returnedSafe input)).trans
    (Space.Laws.embed_unit .prob _)

/-- Scoring and then returning a value gives a point mass at that value,
scaled by the score. `weightSafe` and `returnedSafe` require the finite
nonnegative weight and returned value to have mathematical meanings at every
environment, and `safe` requires the composed code to be safe there.

`weaken .unit` makes the returned expression ignore the score's unit result.
`finiteWeight` embeds the weight into the extended nonnegative reals, `pure`
is the point-mass law, and `scale` multiplies that law by the weight. `embed`
views the program's result as an s-finite law. The equality is pointwise at
`input` and includes a zero weight, which yields the zero law. -/
theorem scoreRet_meaning {context : Ctx} {result : Ty}
    (weight : Val context (.real .nonneg)) (returned : Val context result)
    (weightSafe : Safe weight Measure.Set.univ) (returnedSafe : Safe returned Measure.Set.univ)
    (safe : Safe (Phrase.bind (Phrase.score weight) (Phrase.ret (returned.weaken .unit)))
      Measure.Set.univ)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join .sfin .prob) (space result)
        (Safe.Meaning.meaning (Phrase.bind (Phrase.score weight) (Phrase.ret (returned.weaken .unit)))
          safe input) =
      SFinite.scale (space result)
        (Ch.Meaning.Space.Types.finiteWeight (Safe.Meaning.meaning weight weightSafe input),
          SFinite.pure (space result) (Safe.Meaning.meaning returned returnedSafe input)) := by
  rw [Safe.Meaning.bind_embed_everywhere _ _ safe (Safe.score weightSafe)
    (Safe.ret (Safe.rename _ _ returnedSafe)) input, Safe.Rules.score_apply weight _ weightSafe input]
  show SFinite.bind (Space.Primitive.scoreValue _) _ = _
  rw [Space.Primitive.scoreValue_apply, SFinite.bind_map, SFinite.score_bind]
  have returns : Space.Monad.Laws.embed .prob (space result)
      (Safe.Meaning.meaning (Phrase.ret (returned.weaken .unit))
        (Safe.ret (Safe.rename _ _ returnedSafe)) ((), input)) =
      SFinite.pure (space result) (Safe.Meaning.meaning returned returnedSafe input) :=
    (ret_embed _ _ (Safe.rename _ _ returnedSafe) _).trans
      (congrArg _ (Safe.Meaning.weaken (bound := .unit) returned returnedSafe _ () input))
  exact congrArg (fun law => SFinite.scale (space result)
    (Ch.Meaning.Space.Types.finiteWeight (Safe.Meaning.meaning weight weightSafe input), law)) returns

end RePPL.Inference.Marginal.CellCode

namespace RePPL.Inference.Marginal.CellFamily

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal.Cell RePPL.Inference.Marginal.CellCode

variable {stat value obs : Ty} (F : CellFamily stat value obs)

abbrev updateResidual :
    Code [.sum stat value, obs] (Grade.join .sfin .prob) (.sum stat value) :=
  ch% do
    score F.cellWeight
    return F.cellMove

theorem updateResidual_safe : Safe F.updateResidual Measure.Set.univ :=
  Safe.bind (Safe.score F.cellWeight_safe) (Safe.ret (Safe.rename _ _ F.cellMove_safe))

end RePPL.Inference.Marginal.CellFamily
