module
public import Probability.IndexedList
import Init

@[expose] public section

namespace Probability.Inference.KnowledgeCompilation.Lookup

open Lean

universe u

abbrev tree {α : Type u} (fallback : α) := IndexedList.tree fallback

theorem get_tree {α : Type u} (fallback : α) (level base index : Nat) (entries : List α)
    (bound : index < 2 ^ level) :
    (tree fallback level base entries).get (base + index) = entries[index]?.getD fallback :=
  IndexedList.get_tree fallback level base index entries bound

def getD {α : Type u} (entries : Array α) (fallback : α) (index : Nat) : α :=
  if index < entries.size then IndexedList.getD entries.toList fallback index
  else fallback

theorem getD_eq {α : Type u} (entries : Array α) (fallback : α) (index : Nat) :
    getD entries fallback index = entries[index]?.getD fallback := by
  unfold getD
  split
  · simpa using IndexedList.getD_eq entries.toList fallback index
  · rename_i outside
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt outside)]

def get? {α : Type u} [Inhabited α] (entries : Array α) (index : Nat) : Option α :=
  if index < entries.size then some (getD entries default index) else none

theorem get?_eq {α : Type u} [Inhabited α] (entries : Array α) (index : Nat) :
    get? entries index = entries[index]? := by
  unfold get?
  split
  · rename_i inside
    simp [getD_eq, Array.getElem?_eq_getElem inside]
  · rename_i outside
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt outside)]

def assocTree {α : Type u} (fallback : α) (entries : List (Nat × α)) : Nat → Nat → RArray α
  | 0, base => .leaf ((entries.lookup base).getD fallback)
  | depth + 1, base =>
      let middle := base + (1 <<< depth)
      .branch middle (assocTree fallback (entries.filter (·.1 < middle)) depth base)
        (assocTree fallback (entries.filter (middle ≤ ·.1)) depth middle)

private theorem lookup_filter {α : Type u} (entries : List (Nat × α)) (keep : Nat → Bool)
    (key : Nat) (kept : keep key = true) :
    (entries.filter (fun entry => keep entry.1)).lookup key = entries.lookup key := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨label, value⟩ := entry
    by_cases same : key = label
    · subst label
      simp [kept]
    · have different : (key == label) = false := by simpa using same
      by_cases keepLabel : keep label = true <;>
        simp [keepLabel, List.lookup_cons, different, ih]

theorem get_assocTree {α : Type u} (fallback : α) (entries : List (Nat × α))
    (depth base key : Nat) (low : base ≤ key) (high : key < base + 2 ^ depth) :
    (assocTree fallback entries depth base).get key = (entries.lookup key).getD fallback := by
  induction depth generalizing base entries with
  | zero =>
    have eq : key = base := by simp at high; omega
    subst key
    rfl
  | succ depth ih =>
    let width := 1 <<< depth
    have twice : 2 ^ (depth + 1) = width + width := by
      simp [width, Nat.one_shiftLeft, Nat.pow_succ, Nat.mul_two]
    rw [twice] at high
    change (RArray.branch (base + width) _ _).get key = _
    rw [RArray.get_eq_getImpl, RArray.getImpl]
    split
    · rename_i left
      rw [← RArray.get_eq_getImpl, ih _ _ low (by simpa only [width, Nat.one_shiftLeft] using left)]
      rw [lookup_filter _ (fun k => decide (k < base + width)) key (by simpa using left)]
    · rename_i right
      rw [← RArray.get_eq_getImpl, ih _ _ (by omega) (by rw [← Nat.one_shiftLeft]; omega)]
      rw [lookup_filter _ (fun k => decide (base + width ≤ k)) key (by simp; omega)]

@[inline] def getDByIndex {α : Type u} (entries : Array α) (fallback : α) (index : Nat) : α :=
  entries[index]?.getD fallback

@[csimp] theorem getD_eq_byIndex : @getD = @getDByIndex := by
  funext α entries fallback index
  exact getD_eq _ _ _

@[inline] def getByIndex? {α : Type u} [Inhabited α] (entries : Array α) (index : Nat) : Option α :=
  entries[index]?

@[csimp] theorem get?_eq_byIndex : @get? = @getByIndex? := by
  funext α inhabitant entries index
  exact get?_eq _ _

end Probability.Inference.KnowledgeCompilation.Lookup
