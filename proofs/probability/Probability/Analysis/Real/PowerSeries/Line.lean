module

public import Probability.Analysis.Real.PowerSeries.Raw

set_option autoImplicit false

namespace Probability.Analysis.Real.PowerSeries

open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real.SignedSeries

noncomputable section

private theorem singleton_of_unique {α : Type} {list : List α} {element : α}
    (member : element ∈ list) (unique : ∀ other, other ∈ list → other = element)
    (nodup : list.Nodup) : list = [element] := by
  cases list with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons head tail =>
      have headEqual := unique head List.mem_cons_self
      subst headEqual
      cases tail with
      | nil => rfl
      | cons next rest =>
          have nextEqual := unique next (List.mem_cons_of_mem _ List.mem_cons_self)
          subst nextEqual
          exact False.elim ((List.nodup_cons.mp nodup).left List.mem_cons_self)

@[expose] public def lineIndex (count : Nat) : MultiIndex.carrier 1 := fun _ => count

private theorem degreeShell_line (count : Nat) :
    MultiIndex.degreeShell 1 count = [lineIndex count] := by
  apply singleton_of_unique
  · exact MultiIndex.mem_degreeShell_iff.mpr rfl
  · intro index member
    have degreeEqual : index 0 + 0 = count := MultiIndex.degree_of_mem_shell member
    funext coordinate
    obtain ⟨value, bound⟩ := coordinate
    have single : value = 0 := by omega
    subst single
    exact degreeEqual
  · exact MultiIndex.degreeShell_nodup 1 count

public theorem shellTerm_line
    (coefficients : MultiIndex.carrier 1 → selection.Carrier)
    (displacement : FiniteVector.carrier 1) (count : Nat) :
    shellTerm coefficients displacement count =
      mul (coefficients (lineIndex count)) (power (displacement 0) count) := by
  unfold shellTerm
  rw [degreeShell_line, List.foldr_cons, List.foldr_nil, add_zero]
  change mul (coefficients (lineIndex count))
      (mul (power (displacement 0) count) one) = _
  rw [mul_one]

public theorem shellMagnitude_line
    (coefficients : MultiIndex.carrier 1 → selection.Carrier)
    (displacement : FiniteVector.carrier 1) (count : Nat) :
    shellMagnitude coefficients displacement count =
      abs (mul (coefficients (lineIndex count))
        (power (displacement 0) count)) := by
  unfold shellMagnitude
  rw [degreeShell_line, List.foldr_cons, List.foldr_nil, add_zero]
  change abs (mul (coefficients (lineIndex count))
      (mul (power (displacement 0) count) one)) = _
  rw [mul_one]

end

end Probability.Analysis.Real.PowerSeries
