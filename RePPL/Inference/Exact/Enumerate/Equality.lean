module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface
meta import Trust.Claim

public import RePPL.Inference.Exact.Enumerate.Discrete

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Probability.Real

structure Equality (ty : Ty) where
  same : {context : Ctx} → Val context ty → Val context ty → Val context .bool
  pure : ∀ {context : Ctx} {left right : Val context ty}, Syntax.Core.Pure left → Syntax.Core.Pure right →
    Syntax.Core.Pure (same left right)
  sound : ∀ {context : Ctx} {left right : Val context ty}
    (leftPure : Syntax.Core.Pure left) (rightPure : Syntax.Core.Pure right) (input : Env base context),
    (same left right).eval base (pure leftPure rightPure) input = true ↔
      left.eval base leftPure input = right.eval base rightPure input

namespace Equality

def discrete {ty : Ty} (space : Discrete ty) : Equality ty where
  same := space.eqCode
  pure := space.eqCode_pure
  sound leftPure rightPure input := by
    rw [Discrete.eval_eqCode base space leftPure rightPure input]
    exact space.equal_iff base _ _

@[trust_claim] def real : Equality (.real .all) where
  same := fun left right => ch% if left < right then false else if right < left then false else true
  pure leftPure rightPure := by
    simp only [Syntax.Core.Pure] at leftPure rightPure ⊢
    simp [Phrase.admitted, leftPure, rightPure]
  sound := by
    intro context leftCode rightCode leftPure rightPure input
    classical
    simp only [phrase_eval, BinaryOp.eval, LiteralForm.denote]
    generalize leftCode.eval base leftPure input = left
    generalize rightCode.eval base rightPure input = right
    constructor
    · intro accepted
      cases forward : base.lt left.val right.val with
      | true => simp only [forward] at accepted; contradiction
      | false =>
          cases backward : base.lt right.val left.val with
          | true => simp only [forward, backward] at accepted; contradiction
          | false =>
              have noForward : ¬Construction.Dedekind.lt left.val right.val := by
                exact (decide_eq_false_iff_not.mp forward)
              have noBackward : ¬Construction.Dedekind.lt right.val left.val := by
                exact (decide_eq_false_iff_not.mp backward)
              apply Subtype.ext
              rcases Construction.Dedekind.lt_trichotomy left.val right.val with less | same | greater
              · exact False.elim (noForward less)
              · exact same
              · exact False.elim (noBackward greater)
    · intro equal
      subst right
      have noLess : base.lt left.val left.val = false := by
        apply decide_eq_false
        exact fun less => less.2 (Construction.Dedekind.le_refl _)
      simp only [noLess]

end Equality

end RePPL.Inference.Exact.Enumerate
