module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface.Core

public import RePPL.Ch.Carrier.Base
public import Probability.Real.Grind.Basic
import Probability.Real.Grind

@[expose] public section

/-! # The complement of a probability

`complement p` is `1 - p` kept on the unit interval, so the result is again a
probability: it can be scored as a weight, `(complement p : ℝ≥0)`, or passed
to `bernoulli` with no conversion. It is derived code, a classification of
`1 - toReal p`, and `complement_eval` reads it as the subtraction.
-/

set_option autoImplicit false

namespace RePPL.Ch

open RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax
open Probability.Real.Construction.Dedekind (selection sub one)

/-- One minus a probability, as a probability. -/
abbrev complement {context : Ctx} (value : Val context (.real .unitInterval)) :
    Val context (.real .unitInterval) :=
  ch% match toUnitInterval? (1 - toReal value) with
    | inl _ => (0 : 𝕀)
    | inr u => u

theorem complement_eval {context : Ctx} (value : Val context (.real .unitInterval))
    (valuePure : Pure value) (pure : Pure (complement value)) (input : Env base context) :
    ((complement value).eval base pure input).val = sub one (value.eval base valuePure input).val := by
  have unit := (value.eval base valuePure input).property
  simp only [complement, phrase_eval, UnaryOp.eval, BinaryOp.eval]
  rw [show ∀ point, base.classify .unitInterval point =
      RePPL.Ch.Carrier.Base.classify («Type».Domain.unitInterval).Holds point from fun _ => rfl,
    RePPL.Ch.Carrier.Base.classify_of_holds ?inside]
  · exact congrArg (fun one => sub one _) Probability.Real.Construction.Dedekind.ofRat_one
  case inside =>
    change («Type».Domain.unitInterval).Holds (sub (selection.ofRat 1) _)
    rw [Probability.Real.Construction.Dedekind.ofRat_one]
    exact ⟨Probability.Real.Construction.Dedekind.sub_nonnegative unit.2,
      by have low := unit.1; real_grind⟩

end RePPL.Ch
