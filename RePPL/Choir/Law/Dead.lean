module

public import RePPL.Choir.Law.Polar
meta import Trust.Claim

@[expose] public section

/-! The deadness corollary of the realizer certificate.

This module owns `Realized.dead`, the theorem that states what the certificate
guarantees. It sits above both of the certificate's routes, since it is a
theorem over the two together and belongs to neither route's module: an admitted
`CastRule`, whose cast holds at every grid value under the `Binary64.Subtraction`
hypotheses (`CastRule.sound`), and the polar spine, whose cast succeeds under
its rounding support (`PolarCertificate.check_supported`).

A promoted code lowers with or without a realizer certificate, and a run that
reaches its `fail` refuses with domain. The certificate is what guarantees no
refusal: `Realized.dead` proves every `fail` on a certified code's `sfin` spine
dead at every grid draw, by one of the two routes. -/
set_option autoImplicit false

namespace RePPL.Choir.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- The polar route at a phrase: an `sfin` code the polar certificate recognizes
is its exact source spine, whose one exposed cast succeeds at every pair of grid
draws under the rounding support. A probability code has no `fail` on its
`sfin` spine, so it asks nothing. -/
def Dead.PolarDead {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Prop
  | .code .sfin _, code => ∃ arithmetic, Polar.SourceSpine code arithmetic ∧ arithmetic.Supported
  | _, _ => True

/-- Every `fail` on the `sfin` spine is dead at every grid draw: it is the failing
arm of a cast whose rule holds at every grid draw under the `Binary64.Subtraction`
hypotheses, or it lies in a polar spine whose cast succeeds under the rounding
support. -/
def Dead (draws : List Bool) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop
  | _, _, .bind source body =>
      (Lower.Fragment.PolarCertificate.check (.bind source body) = true ∧
          Dead.PolarDead (.bind source body)) ∨
        (Dead draws source ∧ Dead (Lower.Fragment.DrawsGrid source :: draws) body)
  | _, _, .sumCases scrutinee onLeft onRight =>
      ((Lower.Fragment.IsFail onLeft = true ∧
            ∃ rule,
              Lower.Fragment.castRule? draws scrutinee = some rule ∧
                ∀ (model : Binary64.Subtraction) {value : Rat},
                  Binary64.Grid value → rule.Holds model value) ∨ Dead (false :: draws) onLeft) ∧
        Dead (false :: draws) onRight
  | _, _, .vmap _ body => Dead (false :: draws) body
  | _, _, .fix _ body => Dead (false :: false :: draws) body
  | _, _, .foldM initial step _ => Dead draws initial ∧ Dead (false :: false :: draws) step
  | _, _, .fail => False
  | _, _, _ => True

/-- A guarded phrase's every spine `fail` is dead at every grid draw: an admitted
rule holds there by `CastRule.sound`, and a recognized polar spine's cast
succeeds there by `PolarCertificate.check_supported`. -/
theorem _root_.RePPL.Choir.Binary64.Guarded.dead {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ draws, Binary64.Guarded draws phrase → Dead draws phrase := by
  induction phrase with
  | @bind _ _ _ left right source body sourceIH bodyIH =>
      intro draws guarded
      rcases guarded with polar | ⟨first, rest⟩
      · refine Or.inl ⟨polar, ?_⟩
        cases left <;> cases right
        all_goals first | trivial | exact Polar.check_supported _ polar
      · exact Or.inr ⟨sourceIH _ first, bodyIH _ rest⟩
  | sumCases scrutinee onLeft onRight _ leftIH rightIH =>
      intro draws guarded
      obtain ⟨left, right⟩ := guarded
      refine ⟨?_, rightIH _ right⟩
      rcases left with ⟨failed, rule, found, admitted⟩ | guardedLeft
      · exact Or.inl ⟨failed, rule, found, fun model _ grid => rule.sound model admitted grid⟩
      · exact Or.inr (leftIH _ guardedLeft)
  | vmap values body _ bodyIH => exact fun draws guarded => bodyIH _ guarded
  | fix init body _ bodyIH => exact fun draws guarded => bodyIH _ guarded
  | foldM initial step rows initialIH stepIH _ =>
      exact fun draws guarded => ⟨initialIH _ guarded.1, stepIH _ guarded.2⟩
  | fail => exact fun _ guarded => guarded.elim
  | _ => exact fun _ _ => trivial

/-- A promoted code with a realizer certificate never reaches `fail` at a grid
draw: every `fail` on its `sfin` spine is dead at every grid draw, under the
`Binary64.Subtraction` hypotheses for a certified cast and the polar rounding support
for the polar spine. The refusal side of the reachable-fail law is then empty
for it, so its run keeps every row; that last step is the native
correspondence, which no theorem here asserts. -/
@[trust_claim] theorem _root_.RePPL.Choir.Lower.Fragment.Realized.dead {context : Ctx} {result : Ty}
    (code : Code context .sfin result) (realized : Lower.Fragment.Realized [] code = true) :
    Dead [] code :=
  Binary64.Guarded.dead code [] (Lower.Fragment.Realized.guarded code [] realized)

end RePPL.Choir.Law
