import RePPL.Ch.Semantics.Uniform
import Problib.Linear.Rational.Sum
import Trust.Claim

set_option autoImplicit false

/-! Sums of embedded rationals in the continuous base. -/

namespace RePPL.Ch.Semantics

open Problib.Real.Construction

/-- A fold adding embedded rationals embeds their rational sum. -/
@[trust_claim] theorem realAdd_fold_ofRat {ι : Type} (indices : List ι) (term : ι → Rat) :
    indices.foldr (fun index total => base.realAdd (base.realLiteral (term index)) total)
        (base.realLiteral 0) = base.realLiteral (Problib.Linear.Rational.listSum indices term) := by
  induction indices with
  | nil => rfl
  | cons index rest previous =>
      rw [List.foldr_cons, previous]
      exact (Dedekind.ofRat_add _ _).symm

end RePPL.Ch.Semantics
