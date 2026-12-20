module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Rewrite
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # A promote, made total

`promote body` is safe only where its body has mass one, so a program holding
it may be safe only on a region. Its total form (`total`) normalizes the body
totally and runs the normalized law when there is one, the fallback otherwise.
It is safe wherever its body is and the fallback is, everywhere for a fallback
safe everywhere, and where the promote is safe it means what the promote
means (`promote_total_lawRefines`): the body has mass one there, so its total
normalization is its own law. Lifted through a program by the congruences of
`LawRefines`, a program safe everywhere refines to one whose promotes are total,
which is safe everywhere with no region.

Wherever the promote is safe the fallback is never read, so the rewritten
program's law does not depend on it.
-/

namespace RePPL.Ch.Meaning.Rewrite

open Probability Probability.QuasiBorel RePPL.Ch

variable {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}

/-- The total form of a promoted body: its normalized law when its mass is
finite and nonzero, the fallback otherwise. -/
def total (body : Syntax.Core.Code context .sfin result)
    (fallback : Syntax.Core.Code (.sum .unit .unit :: Syntax.Core.Normalized result :: context) .prob result) :
    Syntax.Core.Code context .prob result :=
  ch% do
    let outcome ← normalizeTotal body
    match outcome with
    | inl normalized => force normalized
    | inr reason => fallback

/-- A total form, at a point where its body has mass one, is its body's law:
the total normalization of a law of mass one is that law. -/
@[trust_claim] theorem total_embed (body : Syntax.Core.Code context .sfin result)
    (fallback : Syntax.Core.Code (.sum .unit .unit :: Syntax.Core.Normalized result :: context) .prob result)
    (fallbackSafe : ∀ region, Safe fallback region) {region : Safe.Region context}
    (totalSafe : Safe (total body fallback) region) (bodySafe : Safe body region)
    (point : region.space.Carrier)
    (probability : Measure.Measure.IsProbability (Safe.meaningOn body region bodySafe point).val) :
    Space.Monad.Laws.embed .prob (Space.Types.space result)
        (Safe.meaningOn (total body fallback) region totalSafe point) =
      Safe.meaningOn body region bodySafe point := by
  have casesSafe : ∀ cases : Safe.Region (Syntax.Core.Normalized result :: context),
      Safe (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.var .head)
        (Syntax.Core.Phrase.force (Syntax.Core.Phrase.var .head)) fallback) cases := fun _ =>
    Safe.sumCases (Safe.var _) (Safe.force (Safe.var _)) (fallbackSafe _)
  have sourceSafe : Safe (Syntax.Core.Code.normalizeTotal body) region := Safe.normalizeTotal bodySafe
  refine Eq.trans (Safe.Meaning.bind_embed _ _ totalSafe sourceSafe (casesSafe _) point) ?_
  rw [Safe.normalizeTotal_apply body sourceSafe bodySafe point]
  obtain ⟨law, tagged, same⟩ := SFinite.normalizeTotal_normalizable
    (Safe.meaningOn body region bodySafe) point probability.to_normalizable
  rw [tagged, Space.Laws.embed_unit, SFinite.pure_bind]
  show Space.Monad.Laws.embed .prob (Space.Types.space result)
      (Safe.meaningOn _ (region.extend (Syntax.Core.Normalized result)) (casesSafe _)
        ⟨(Sum.inl law, point.val), point.property⟩) = _
  refine (congrArg (Space.Monad.Laws.embed .prob (Space.Types.space result))
    (Safe.Region.sumCasesOn_left (region := region.extend (Syntax.Core.Normalized result)) _ _ _
      (casesSafe _) (Safe.var _) (Safe.force (Safe.var _))
      ⟨(Sum.inl law, point.val), point.property⟩ (value := law) (Safe.varOn_apply .head _ _))).trans ?_
  refine (congrArg (Space.Monad.Laws.embed .prob (Space.Types.space result))
    ((Safe.forceOn_apply _ _ (Safe.var _) _).trans (Safe.varOn_apply _ _ _))).trans ?_
  apply SFinite.Law.ext
  exact same.trans (Measure.Measure.normalize_eq_self probability)

/-- A total form with a fallback safe everywhere is safe wherever its body is. -/
@[trust_claim] theorem total_safe (body : Syntax.Core.Code context .sfin result)
    (fallback : Syntax.Core.Code (.sum .unit .unit :: Syntax.Core.Normalized result :: context) .prob result)
    (fallbackSafe : ∀ region, Safe fallback region) {region : Safe.Region context}
    (bodySafe : Safe body region) : Safe (total body fallback) region :=
  Safe.Meaning.bind_safe _ _ (Safe.normalizeTotal bodySafe)
    (Safe.sumCases (Safe.var _) (Safe.force (Safe.var _)) (fallbackSafe _))

/-- A total form's body is safe wherever the total form is. -/
@[trust_claim] theorem total_body_safe {body : Syntax.Core.Code context .sfin result}
    {fallback : Syntax.Core.Code (.sum .unit .unit :: Syntax.Core.Normalized result :: context) .prob result}
    {region : Safe.Region context} (safe : Safe (total body fallback) region) : Safe body region :=
  Safe.normalizeTotal_body safe.bind_source

/-- A promote rewrites to its total form, with any fallback safe everywhere:
where the promote is safe its body has mass one, and normalizing a law of mass
one leaves it. -/
@[trust_claim] theorem promote_total_lawRefines (body : Syntax.Core.Code context .sfin result)
    (fallback : Syntax.Core.Code (.sum .unit .unit :: Syntax.Core.Normalized result :: context) .prob result)
    (fallbackSafe : ∀ region, Safe fallback region) :
    LawRefines (Syntax.Core.Code.promote body) (total body fallback) := by
  intro region safe
  have bodySafe : Safe body region := Safe.promote_body safe
  have totalSafe := total_safe body fallback fallbackSafe bodySafe
  refine ⟨totalSafe, Hom.ext fun point => ?_⟩
  apply Space.Monad.Laws.embed_injective .prob (Space.Types.space result)
  exact (total_embed body fallback fallbackSafe totalSafe bodySafe point
    (Safe.promote_probability safe point)).trans (Safe.promoteOn_apply body safe bodySafe point).symm

/-- The fallback is not semantics: wherever the promote is safe, its total
forms at any two fallbacks safe everywhere mean the same, both the promote. -/
@[trust_claim] theorem total_fallback_irrelevant (body : Syntax.Core.Code context .sfin result)
    (first second : Syntax.Core.Code (.sum .unit .unit :: Syntax.Core.Normalized result :: context) .prob result)
    (firstSafe : ∀ region, Safe first region) (secondSafe : ∀ region, Safe second region)
    {region : Safe.Region context} (safe : Safe (Syntax.Core.Code.promote body) region) :
    ∃ (firstTotal : Safe (total body first) region) (secondTotal : Safe (total body second) region),
      Safe.meaningOn (total body first) region firstTotal =
        Safe.meaningOn (total body second) region secondTotal := by
  obtain ⟨firstTotal, firstSame⟩ := promote_total_lawRefines body first firstSafe region safe
  obtain ⟨secondTotal, secondSame⟩ := promote_total_lawRefines body second secondSafe region safe
  exact ⟨firstTotal, secondTotal, firstSame.trans secondSame.symm⟩

end RePPL.Ch.Meaning.Rewrite
