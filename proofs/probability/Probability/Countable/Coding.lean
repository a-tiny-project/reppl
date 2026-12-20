module

public import Init

set_option autoImplicit false

/-!
# Partial inverses of natural codings

A coding `code : ι → Nat` has the partial inverse `decodeOf code`: the point
coded `index`, when one exists. Under injectivity it inverts the coding
(`decodeOf_code`), and every decoded index has the code it was decoded from
(`code_of_decodeOf`).
-/

namespace Probability.Countable

public section

universe u

variable {ι : Type u}

/-- The point coded `index`, when one exists. -/
noncomputable def decodeOf (code : ι → Nat) (index : Nat) : Option ι :=
  open Classical in
  if found : ∃ point, code point = index then some (Classical.choose found) else none

theorem decodeOf_code {code : ι → Nat} (injective : Function.Injective code) (point : ι) :
    decodeOf code (code point) = some point := by
  have found : ∃ other, code other = code point := ⟨point, rfl⟩
  unfold decodeOf
  rw [dite_eq_left found]
  exact congrArg some (injective (Classical.choose_spec found))

theorem code_of_decodeOf {code : ι → Nat} {index : Nat} {point : ι}
    (decoded : decodeOf code index = some point) : code point = index := by
  unfold decodeOf at decoded
  split at decoded
  · rename_i found
    cases decoded
    exact Classical.choose_spec found
  · cases decoded

/-- No point is coded `index` exactly when `decodeOf` finds none. -/
theorem decodeOf_eq_none {code : ι → Nat} {index : Nat} :
    decodeOf code index = none ↔ ∀ point, code point ≠ index := by
  unfold decodeOf
  constructor
  · intro missing point coded
    rw [dite_eq_left ⟨point, coded⟩] at missing
    cases missing
  · intro never
    exact dite_eq_right (fun ⟨point, coded⟩ => never point coded)

end

end Probability.Countable
