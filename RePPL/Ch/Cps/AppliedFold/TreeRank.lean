module

public import RePPL.Ch.Cps.Compile
public import RePPL.Ch.Cps.Law
public import RePPL.Ch.Meaning.Fix.Congr
public import RePPL.Ch.Meaning.Rewrite.Pass
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Cps.AppliedFold

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open RePPL.Ch.Cps.Translate (again loop)
open RePPL.Ch.Cps.Compile (compile compile_translates paths mem_paths)

section TreeRank

/-- Every child sort in a constructor's child list is sort `0`. -/
@[expose] def kidsAllZero : List Nat → Bool
  | [] => true
  | 0 :: rest => kidsAllZero rest
  | (_ + 1) :: _ => false

/-- Every child sort across all constructors of a single-sort declaration is sort `0`. -/
@[expose] def ctorsAllZero : List (List Nat) → Bool
  | [] => true
  | kids :: rest => kidsAllZero kids && ctorsAllZero rest

theorem kidsAllZero_get :
    (kids : List Nat) → kidsAllZero kids = true → (index : Fin kids.length) → kids.get index = 0
  | [], _, index => index.elim0
  | 0 :: _, _, ⟨0, _⟩ => rfl
  | 0 :: rest, hz, ⟨i + 1, bound⟩ => kidsAllZero_get rest hz ⟨i, Nat.lt_of_succ_lt_succ bound⟩
  | (_ + 1) :: _, hz, _ => by simp [kidsAllZero] at hz

theorem ctorsAllZero_get {ctors : List (List Nat)} (hz : ctorsAllZero ctors = true)
    (ctor : Fin ctors.length) : kidsAllZero (ctors.get ctor) = true := by
  induction ctors with
  | nil => exact ctor.elim0
  | cons kids rest ih =>
      cases ctor with
      | mk c bound =>
          cases c with
          | zero => exact (Bool.and_eq_true_iff.mp hz).1
          | succ c => exact ih (Bool.and_eq_true_iff.mp hz).2 ⟨c, Nat.lt_of_succ_lt_succ bound⟩

/-- Transport a carrier at sort `s` to sort `0` along `s = 0`. -/
@[expose] def toSortZero {F : Nat → Type} {sort : Nat} (h : sort = 0) (v : F sort) : F 0 :=
  h ▸ v

/-- Transport a carrier from sort `0` to sort `s` along `s = 0`. -/
@[expose] def ofSortZero {F : Nat → Type} {sort : Nat} (h : sort = 0) (v : F 0) : F sort :=
  h.symm ▸ v

end TreeRank

end RePPL.Ch.Cps.AppliedFold
