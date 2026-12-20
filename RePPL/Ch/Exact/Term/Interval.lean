module

public import RePPL.Ch.Exact.Term

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Term.Interval

def bandWidth (lower upper : Term) (nonempty : Term.le? upper lower = some false) : NNTerm :=
  ⟨Term.difference upper lower, by
    rw [Term.denote_difference]
    have below := fun ordered => Bool.false_ne_true ((Term.le?_sound nonempty).mpr ordered)
    exact Probability.Real.Construction.Dedekind.le_of_lt
      (Probability.Real.Construction.Dedekind.sub_positive_iff.mpr
        (Probability.Real.Construction.Dedekind.lt_of_not_le below))⟩

def _root_.RePPL.Ch.Exact.Term.min? (left right : Term) : Option Term :=
  (Term.lt? left right).map fun less => if less then left else right

def _root_.RePPL.Ch.Exact.Term.max? (left right : Term) : Option Term :=
  (Term.lt? left right).map fun less => if less then right else left

end RePPL.Ch.Exact.Term.Interval
