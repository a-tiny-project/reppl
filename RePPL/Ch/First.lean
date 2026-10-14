import RePPL.Ch.Semantics.Types
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch

/-- The first listed position whose condition holds, otherwise the given index.
The list bounds the search and the fallback can be the current position. -/
def firstIndex {context : Ctx} {extent : Nat} (positions : List (Fin extent))
    (same : Fin extent → Val context .bool) (fallback : Val context (.index [extent])) :
    Val context (.index [extent]) :=
  positions.foldr (fun position rest => .ite (same position)
    (.literal (.index [extent]) (position, ())) rest) fallback

theorem firstIndex_pure {context : Ctx} {extent : Nat} (positions : List (Fin extent))
    (same : Fin extent → Val context .bool) (fallback : Val context (.index [extent]))
    (samePure : ∀ position, Pure (same position)) (fallbackPure : Pure fallback) :
    Pure (firstIndex positions same fallback) := by
  induction positions with
  | nil => exact fallbackPure
  | cons position rest induction =>
      exact Bool.and_eq_true_iff.mpr ⟨samePure position, Bool.and_eq_true_iff.mpr ⟨rfl, induction⟩⟩

@[trust_claim] theorem firstIndex_eval {context : Ctx} {extent : Nat}
    (positions : List (Fin extent)) (same : Fin extent → Val context .bool)
    (fallback : Val context (.index [extent])) (samePure : ∀ position, Pure (same position))
    (fallbackPure : Pure fallback) (input : Env Semantics.base context) :
    (firstIndex positions same fallback).eval Semantics.base
        (firstIndex_pure positions same fallback samePure fallbackPure) input =
      ((positions.find? fun position => (same position).eval Semantics.base (samePure position) input).map fun position => (position, ())).getD (fallback.eval Semantics.base fallbackPure input) := by
  induction positions with
  | nil => rfl
  | cons position rest induction =>
      simp only [firstIndex, List.foldr_cons, Phrase.eval, List.find?_cons]
      cases (same position).eval Semantics.base (samePure position) input with
      | true => rfl
      | false => exact induction

@[trust_claim] theorem firstIndex_measurable {context : Ctx} {extent : Nat}
    (positions : List (Fin extent)) (same : Fin extent → Val context .bool)
    (fallback : Val context (.index [extent])) (samePure : ∀ position, Pure (same position))
    (fallbackPure : Pure fallback) (environment : Semantics.FirstOrderContext context)
    (sameMeasurable : ∀ position, Semantics.ValueMeasurable environment .bool
      (same position) (samePure position))
    (fallbackMeasurable : Semantics.ValueMeasurable environment (.index [extent]) fallback fallbackPure) :
    Semantics.ValueMeasurable environment (.index [extent]) (firstIndex positions same fallback)
      (firstIndex_pure positions same fallback samePure fallbackPure) := by
  induction positions with
  | nil => exact fallbackMeasurable
  | cons position rest induction =>
      exact Semantics.ValueMeasurable.ite (sameMeasurable position)
        (Semantics.ValueMeasurable.literal environment (.index [extent]) (position, ())) induction

end RePPL.Ch
