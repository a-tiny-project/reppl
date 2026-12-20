module

public import Probability.Relation.List

set_option autoImplicit false

namespace Probability

public section

universe u

/-- A list containing every inhabitant of a carrier exactly once. -/
structure FiniteEnumeration {α : Type u} (values : List α) : Prop where
  nodup : values.Nodup
  complete : ∀ value, value ∈ values

namespace FiniteEnumeration

/-- The canonical enumeration of a finite index carrier. -/
theorem finRange (size : Nat) : FiniteEnumeration (List.finRange size) :=
  ⟨Relation.List.finRange_nodup size, fun value => List.mem_finRange value⟩

@[expose] def decideForallFin {size : Nat} (predicate : Fin size → Prop) [DecidablePred predicate] :
    Decidable (∀ index, predicate index) :=
  decidable_of_iff ((List.finRange size).all (fun index => decide (predicate index)) = true)
    (by simp [List.all_eq_true, List.mem_finRange])

@[csimp] theorem decideForallFin_eq : @decideForallFin = @Nat.decidableForallFin := by
  funext size predicate decision
  exact Subsingleton.elim _ _

end FiniteEnumeration

end
end Probability
