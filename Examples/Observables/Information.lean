module

public import RePPL.Inference.Core.Identification

@[expose] public section

set_option autoImplicit false

namespace Examples.Observables.Information

open RePPL.Inference.Core

abbrev avoid : Request (Fin 3) :=
  Request.request (Request.Interface.unread (W := Fin 3)) fun x w => w ≠ x

def isZero (x : Fin 3) := decide (x = 0)
def isTwo (x : Fin 3) := decide (x = 2)

theorem fromZero : avoid.Identifiable isZero (fun _ => True) := by
  refine ⟨fun b => (if b then 1 else 0 : Fin 3), ?_⟩
  intro x _
  change (if isZero x then 1 else 0) ≠ x
  unfold isZero
  split <;> simp_all <;> omega

theorem fromTwo : avoid.Identifiable isTwo (fun _ => True) := by
  refine ⟨fun b => (if b then 1 else 2 : Fin 3), ?_⟩
  intro x _
  change (if isTwo x then 1 else 2) ≠ x
  unfold isTwo
  split <;> simp_all <;> omega

theorem noCommonView {D : Type} (view : Fin 3 → D) (left right : Bool → D)
    (fromLeft : ∀ x, left (isZero x) = view x)
    (fromRight : ∀ x, right (isTwo x) = view x) :
    ¬ avoid.Identifiable view (fun _ => True) := by
  have same (x : Fin 3) : view x = view 1 := by
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl
    · rw [← fromRight, ← fromRight]
      rfl
    · rfl
    · rw [← fromLeft, ← fromLeft]
      rfl
  rintro ⟨f, ok⟩
  let x : Fin 3 := f (view 1)
  have h : f (view x) ≠ x := ok x trivial
  exact h (congrArg f (same x))

theorem impossible : ¬ avoid.Identifiable (fun _ => ()) (fun _ => True) :=
  noCommonView _ (fun _ => ()) (fun _ => ()) (fun _ => rfl) (fun _ => rfl)

theorem noPair : ¬ Nonempty (avoid.Conflict (fun _ => ()) (fun _ => True)) := by
  rintro ⟨c⟩
  have common : ∀ x y : Fin 3, ∃ z, z ≠ x ∧ z ≠ y := by decide
  obtain ⟨z, hx, hy⟩ := common c.left c.right
  exact c.incompatible z hx hy

end Examples.Observables.Information
