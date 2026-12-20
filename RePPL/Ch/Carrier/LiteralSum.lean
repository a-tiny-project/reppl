module

public import RePPL.Ch.Carrier.Uniform
public import Probability.Linear.Rational.Sum
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! Sums of embedded rationals in the continuous base. -/

namespace RePPL.Ch.Carrier.LiteralSum

open Probability.Real.Construction

/-- A fold adding embedded rationals embeds their rational sum. -/
@[trust_claim] theorem realAdd_fold_ofRat {ι : Type} (indices : List ι) (term : ι → Rat) :
    indices.foldr (fun index total => Base.base.add (Base.base.rat (term index)) total)
        (Base.base.rat 0) = Base.base.rat (Probability.Linear.Rational.listSum indices term) := by
  induction indices with
  | nil => rfl
  | cons index rest previous =>
      rw [List.foldr_cons, previous]
      exact (Dedekind.ofRat_add _ _).symm

end RePPL.Ch.Carrier.LiteralSum
