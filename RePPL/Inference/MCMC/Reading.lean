module

public import RePPL.Inference.MCMC.Invariant.Bind
public import RePPL.Inference.Density.Law

@[expose] public section

/-! Readings of MCMC step code at the law, shared by the step templates.

A step's flux is the product of two density codes, each Dirac at a weight where
the step reads it (`product_law`), and a value the step returns and then reads
is the continuation at that value (`bind_ret_law`).
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Reading

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Ch.Meaning.Safe.Meaning (meaning bind_embed_everywhere)
open Probability.Real (NNReal)

/-- The product of the two weights a code reads beneath both. -/
def weightProduct {scope : Ctx} : Val ((.real .nonneg) :: (.real .nonneg) :: scope) (.real .nonneg) :=
  Val.mul rfl (.var .head) (.var (.tail .head))

/-- A product of two Dirac weight codes, the second read beneath the first, is
the Dirac law at the product of their weights. -/
theorem product_law {scope : Ctx} {first : Code scope .prob (.real .nonneg)}
    {second : Code ((.real .nonneg) :: scope) .prob (.real .nonneg)}
    (firstSafe : Ch.Meaning.Safe first Measure.Set.univ) (secondSafe : Ch.Meaning.Safe second Measure.Set.univ)
    (safe : Ch.Meaning.Safe (Phrase.bind first (Phrase.bind second
      (Phrase.ret weightProduct))) Measure.Set.univ)
    (point : (environment scope).Carrier) (outer inner : NNReal)
    (firstAt : meaning first firstSafe point = Laws.unit .prob (space (.real .nonneg)) outer)
    (secondAt : meaning second secondSafe (outer, point) =
      Laws.unit .prob (space (.real .nonneg)) inner) :
    Laws.embed .prob (space (.real .nonneg)) (meaning _ safe point) =
      SFinite.pure (space (.real .nonneg)) (NNReal.mul inner outer) := by
  have productSafe : Ch.Meaning.Safe
      (Phrase.ret (weightProduct (scope := scope)) : Code _ .prob (.real .nonneg)) Measure.Set.univ :=
    Safe.ret (Safe.binary _ (Safe.var _) (Safe.var _))
  have restSafe := Safe.bind secondSafe productSafe
  refine (bind_embed_everywhere _ _ safe firstSafe restSafe point).trans ?_
  rw [firstAt, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
  refine (bind_embed_everywhere _ _ restSafe secondSafe productSafe (outer, point)).trans ?_
  rw [secondAt, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
  refine (MCMC.Invariant.Bind.ret_law (Safe.binary _ (Safe.var _) (Safe.var _)) productSafe
    (inner, outer, point)).trans ?_
  rw [Ch.Meaning.Safe.Values.binary_apply _ _ _ _ (Safe.var _) (Safe.var _),
    Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply]
  rfl

/-- A bind after a returned value is the continuation at the value beside the
environment. -/
theorem bind_ret_law {scope : Ctx} {ty result : Ty} {value : Val scope ty}
    {rest : Code (ty :: scope) .prob result}
    (valueSafe : Ch.Meaning.Safe value Measure.Set.univ)
    (restSafe : Ch.Meaning.Safe rest Measure.Set.univ)
    (safe : Ch.Meaning.Safe (Phrase.bind (Phrase.ret value) rest) Measure.Set.univ)
    (point : (environment scope).Carrier) :
    Laws.embed .prob (space result) (meaning _ safe point) =
      Laws.embed .prob (space result) (meaning rest restSafe (meaning value valueSafe point, point)) := by
  refine (bind_embed_everywhere _ _ safe (Safe.ret valueSafe) restSafe point).trans ?_
  rw [MCMC.Invariant.Bind.ret_law valueSafe (Safe.ret valueSafe), SFinite.pure_bind]
  rfl

/-- A code density answer's exhibit is safe everywhere. -/
theorem codeExhibit_safe {context : Ctx} {current : Ty} {grade : Grade}
    {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space current)} {program : Code context grade current}
    (answer : Core.Law.LawAnswer
      (Density.Law.densityCodeAt encode current reference) program) :
    Ch.Meaning.Safe answer.exhibit Measure.Set.univ :=
  answer.realization.elim fun safe _ => safe

end RePPL.Inference.MCMC.Reading
