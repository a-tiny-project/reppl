module
public import Init.Data.RArray
import Init

@[expose] public section

namespace Probability.IndexedList

open Lean

universe u

def tree {α : Type u} (fallback : α) : Nat → Nat → List α → RArray α
  | 0, _, entries => .leaf (entries.headD fallback)
  | level + 1, base, entries =>
      let width := 1 <<< level
      .branch (base + width) (tree fallback level base entries)
        (tree fallback level (base + width) (entries.drop width))

theorem get_tree {α : Type u} (fallback : α) (level base index : Nat) (entries : List α)
    (bound : index < 2 ^ level) :
    (tree fallback level base entries).get (base + index) = entries[index]?.getD fallback := by
  induction level generalizing base index entries with
  | zero =>
    have eq : index = 0 := by simpa using bound
    subst index
    cases entries <;> rfl
  | succ level ih =>
    let width := 1 <<< level
    have twice : 2 ^ (level + 1) = width + width := by
      simp [width, Nat.one_shiftLeft, Nat.pow_succ, Nat.mul_two]
    change (RArray.branch (base + width) _ _).get _ = _
    rw [RArray.get_eq_getImpl, RArray.getImpl]
    split
    · rename_i left
      simpa only [← RArray.get_eq_getImpl] using
        ih base index entries (by rw [← Nat.one_shiftLeft]; omega)
    · rename_i right
      have sub : index - width < 2 ^ level := by rw [← Nat.one_shiftLeft]; omega
      have sum : base + index = base + width + (index - width) := by omega
      rw [← RArray.get_eq_getImpl, sum, ih _ _ _ sub, List.getElem?_drop]
      congr 2
      omega

def getD {α : Type u} (entries : List α) (fallback : α) (index : Nat) : α :=
  (tree fallback (index.log2 + 1) 0 entries).get index

theorem getD_eq {α : Type u} (entries : List α) (fallback : α) (index : Nat) :
    getD entries fallback index = entries[index]?.getD fallback := by
  simpa [getD] using get_tree fallback (index.log2 + 1) 0 index entries Nat.lt_log2_self

@[inline] def getDByIndex {α : Type u} (entries : List α) (fallback : α) (index : Nat) : α :=
  entries[index]?.getD fallback

@[csimp] theorem getD_eq_byIndex : @getD = @getDByIndex := by
  funext α entries fallback index
  exact getD_eq entries fallback index

end Probability.IndexedList
