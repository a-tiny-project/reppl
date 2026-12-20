module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Space.ValueMeasurable
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Reconstruct.FirstIndex

/-- The first listed position whose condition holds, otherwise the given index.
The list bounds the search and the fallback can be the current position. -/
def firstIndex {context : Syntax.Core.Ctx} {extent : Nat} (positions : List (Fin extent))
    (same : Fin extent → Syntax.Core.Val context .bool)
    (fallback : Syntax.Core.Val context (.index [extent])) :
    Syntax.Core.Val context (.index [extent]) :=
  positions.foldr (fun position rest => ch% if same position then position else rest) fallback

theorem firstIndex_pure {context : Syntax.Core.Ctx} {extent : Nat} (positions : List (Fin extent))
    (same : Fin extent → Syntax.Core.Val context .bool)
    (fallback : Syntax.Core.Val context (.index [extent]))
    (samePure : ∀ position, Syntax.Core.Pure (same position))
    (fallbackPure : Syntax.Core.Pure fallback) :
    Syntax.Core.Pure (firstIndex positions same fallback) := by
  induction positions with
  | nil => exact fallbackPure
  | cons position rest induction =>
      exact Bool.and_eq_true_iff.mpr ⟨samePure position, Bool.and_eq_true_iff.mpr ⟨rfl, induction⟩⟩

@[trust_claim] theorem firstIndex_eval {context : Syntax.Core.Ctx} {extent : Nat}
    (positions : List (Fin extent)) (same : Fin extent → Syntax.Core.Val context .bool)
    (fallback : Syntax.Core.Val context (.index [extent]))
    (samePure : ∀ position, Syntax.Core.Pure (same position))
    (fallbackPure : Syntax.Core.Pure fallback) (input : Syntax.Core.Env Carrier.Base.base context) :
    (firstIndex positions same fallback).eval Carrier.Base.base
        (firstIndex_pure positions same fallback samePure fallbackPure) input =
      ((positions.find? fun position =>
            (same position).eval Carrier.Base.base (samePure position) input).map
          fun position => (position, ())).getD
        (fallback.eval Carrier.Base.base fallbackPure input) := by
  induction positions with
  | nil => rfl
  | cons position rest induction =>
      simp only [firstIndex, List.foldr_cons, phrase_eval, List.find?_cons]
      cases (same position).eval Carrier.Base.base (samePure position) input with
      | true => rfl
      | false => exact induction

@[trust_claim] theorem firstIndex_measurable {context : Syntax.Core.Ctx} {extent : Nat}
    (positions : List (Fin extent)) (same : Fin extent → Syntax.Core.Val context .bool)
    (fallback : Syntax.Core.Val context (.index [extent]))
    (samePure : ∀ position, Syntax.Core.Pure (same position))
    (fallbackPure : Syntax.Core.Pure fallback)
    (environment : Carrier.Space.FirstOrderContext context)
    (sameMeasurable : ∀ position,
      Space.ValueMeasurable environment .bool (same position) (samePure position))
    (fallbackMeasurable : Space.ValueMeasurable environment (.index [extent]) fallback
      fallbackPure) :
    Space.ValueMeasurable environment (.index [extent]) (firstIndex positions same fallback)
      (firstIndex_pure positions same fallback samePure fallbackPure) := by
  induction positions with
  | nil => exact fallbackMeasurable
  | cons position rest induction =>
      exact Space.ValueMeasurable.ite (sameMeasurable position)
        (Space.ValueMeasurable.literal environment (.index [extent]) (position, ())) induction

end RePPL.Ch.Meaning.Memo.Reconstruct.FirstIndex
