module
public import RePPL.Ch.Syntax.FirstOrderDecision

public import RePPL.Ch.Exact.Check.Enumeration
public import Probability.FiniteEnumeration
public import RePPL.Ch.Exact.Representation
public import RePPL.Ch.Exact.Table.Algebra
public import RePPL.Ch.Surface.Derived.Memo
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation.EnumerationLaw

open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Syntax.FirstOrderDecision
open Probability.Measure Probability.Real Probability.Discrete
open Probability

@[trust_claim] theorem superposeTable?_rows {α β : Type} (family : β → Option (Table α))
    (values : List β) {table : Table α}
    (defined : Table.Algebra.superposeTable? family values = some table) :
    ∃ kernel : β → Table α,
      (∀ value ∈ values, family value = some (kernel value)) ∧
        table = Table.Algebra.superposeTable kernel values := by
  have rows : ∀ (values : List β) {table : Table α},
      Table.Algebra.superposeTable? family values = some table →
        ∀ value ∈ values, ∃ inner, family value = some inner := by
    intro values
    induction values with
    | nil => intro _ _ value member; cases member
    | cons head tail induction =>
        intro table defined value member
        cases tail with
        | nil =>
            rw [List.mem_singleton] at member
            subst member
            exact ⟨table, defined⟩
        | cons next rest =>
            simp only [Table.Algebra.superposeTable?, Option.bind_eq_some_iff,
              Option.map_eq_some_iff] at defined
            obtain ⟨headMeasure, headFound, tailMeasure, tailFound, _⟩ := defined
            cases member with
            | head => exact ⟨headMeasure, headFound⟩
            | tail _ member => exact induction tailFound value member
  have kernelRows : ∀ value ∈ values,
      family value = some ((family value).getD 0) := by
    intro value member
    obtain ⟨inner, found⟩ := rows values defined value member
    rw [found]
    rfl
  refine ⟨fun value => (family value).getD 0, kernelRows, ?_⟩
  exact Option.some.inj
    (defined.symm.trans (Table.Algebra.superposeTable?_of_rows family _ values kernelRows))

end RePPL.Ch.Exact.Representation.EnumerationLaw
