module

public import Probability.Measure.Exchangeable.View
public import Probability.Measure.Exchangeable.PitmanYor
meta import Trust.Claim

@[expose] public section

/-! # The partition view of a history

`pattern ys` replaces each observation by its label's position in first-use
order, so it reads the partition of the slots that `ys` induces. As a list it is
`canon (toList ys)` (`toList_pattern`). Relabeling a history inside the pattern
changes nothing: the pattern of `pattern ys ∘ r` is the pattern of `ys ∘ r` for
every reindexing `r` (`pattern_comp`), because the first-use positions are
injective on the labels `ys` uses. Permutation and deletion both reindex, so
the pattern carries a view (`patternView`) whose action and deletion act on
any history and then take its pattern.
-/

set_option autoImplicit false
namespace Probability.Measure.Exchangeable.PitmanYor

open Probability.Measure.Exchangeable.PitmanYor
open Probability.Measure Probability.Measure.Exchangeable

/-- `f` is injective on the members of `z`. -/
private def InjectiveOn (f : Nat → Nat) (z : List Nat) : Prop :=
  ∀ a, a ∈ z → ∀ b, b ∈ z → f a = f b → a = b

private theorem firstUse_map_on (f : Nat → Nat) : ∀ z : List Nat, InjectiveOn f z →
    firstUse (z.map f) = (firstUse z).map f
  | [] , _ => rfl
  | a :: z, injective => by
      have tail : InjectiveOn f z := fun x xm y ym => injective x (.tail _ xm) y (.tail _ ym)
      simp only [List.map_cons, firstUse, firstUse_map_on f z tail, List.filter_map]
      congr 2
      apply List.filter_congr
      intro b member
      have bz : b ∈ a :: z := .tail _ ((mem_firstUse z b).mp member)
      have same : f b = f a ↔ b = a :=
        ⟨injective b bz a (.head _), fun equal => equal ▸ rfl⟩
      simp [same]

private theorem idxOf_map_on (f : Nat → Nat) (a : Nat) :
    ∀ l : List Nat, InjectiveOn f (a :: l) →
    (l.map f).idxOf (f a) = l.idxOf a
  | [], _ => rfl
  | b :: l, injective => by
      have tail : InjectiveOn f (a :: l) := by
        intro x xm y ym
        apply injective x _ y _ <;> grind
      have same : f b = f a ↔ b = a :=
        ⟨injective b (.tail _ (.head _)) a (.head _), fun equal => equal ▸ rfl⟩
      simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, same, idxOf_map_on f a l tail]

private theorem idxOf_injective :
    ∀ (l : List Nat) (a b : Nat), a ∈ l → b ∈ l → l.idxOf a = l.idxOf b → a = b
  | [], _, _, member, _, _ => absurd member List.not_mem_nil
  | c :: l, a, b, am, bm, equal => by
      rw [List.idxOf_cons, List.idxOf_cons] at equal
      by_cases ca : c = a <;> by_cases cb : c = b
      · exact ca ▸ cb
      · rw [ite_eq_left (by simp [ca]), ite_eq_right (by simp [cb])] at equal
        omega
      · rw [ite_eq_right (by simp [ca]), ite_eq_left (by simp [cb])] at equal
        omega
      · rw [ite_eq_right (by simp [ca]), ite_eq_right (by simp [cb])] at equal
        exact idxOf_injective l a b (by grind) (by grind) (Nat.add_right_cancel equal)

/-- Each observation's label in first-use order. -/
@[trust_claim] def pattern {n : Nat} (ys : Fin n → Nat) : Fin n → Nat :=
  fun index => (firstUse (toList ys)).idxOf (ys index)

@[trust_claim] theorem pattern_comp {m n : Nat} (ys : Fin n → Nat) (r : Fin m → Fin n) :
    pattern (fun j => pattern ys (r j)) = pattern (fun j => ys (r j)) := by
  funext j
  let f := (firstUse (toList ys)).idxOf
  have values : ∀ a, a ∈ List.ofFn (fun j => ys (r j)) → a ∈ firstUse (toList ys) := by
    intro a member
    rcases List.mem_ofFn.mp member with ⟨k, rfl⟩
    exact (mem_firstUse _ _).mpr (List.mem_ofFn.mpr ⟨r k, rfl⟩)
  have injective : ∀ l : List Nat, (∀ a, a ∈ l → a ∈ List.ofFn (fun j => ys (r j))) →
      InjectiveOn f l := fun l inside a am b bm =>
    idxOf_injective _ a b (values a (inside a am)) (values b (inside b bm))
  have listed : List.ofFn (fun j => pattern ys (r j)) = (List.ofFn fun j => ys (r j)).map f := by
    rw [List.map_ofFn]; rfl
  show (firstUse (List.ofFn fun j => pattern ys (r j))).idxOf (f (ys (r j))) =
    (firstUse (List.ofFn fun j => ys (r j))).idxOf (ys (r j))
  rw [listed, firstUse_map_on f _ (injective _ fun _ m => m)]
  apply idxOf_map_on
  apply injective
  intro a member
  cases member with
  | head => exact List.mem_ofFn.mpr ⟨j, rfl⟩
  | tail _ member => exact (mem_firstUse _ _).mp member

/-- The pattern as a list is the canonical relabeling of the history. -/
@[trust_claim] theorem toList_pattern {n : Nat} (ys : Fin n → Nat) :
    toList (pattern ys) = canon (toList ys) := by
  unfold toList canon pattern
  rw [List.map_ofFn]
  rfl

/-- The partition view of histories of natural-number labels. -/
@[trust_claim] def patternView : View.{0, 0} (Space.discrete Nat) where
  V n := Fin n → Nat
  space n := Space.discrete (Fin n → Nat)
  view _ := pattern
  view_measurable n := fun _ => historySpace_nat_measurable n _
  act _ σ v := pattern (permute σ v)
  act_measurable _ _ := fun _ => Space.discrete_measurable _
  equivariant _ σ ys := (pattern_comp ys σ.inverse).symm
  deleteView _ i v := pattern (eraseAt i v)
  deleteView_measurable _ _ := fun _ => Space.discrete_measurable _
  delete_view _ i ys := pattern_comp ys (skip i)
  delete_act _ σ i v := by
    change pattern (fun j => pattern (permute σ v) (skip i j)) =
      pattern (fun j => pattern (eraseAt (σ.inverse i) v) ((σ.removeAt i).inverse j))
    rw [pattern_comp, pattern_comp]
    change pattern (fun j => v (σ.inverse (skip i j))) =
      pattern (fun j => v (skip (σ.inverse i) ((σ.removeAt i).inverse j)))
    simp only [Perm.removeAt_spec]

end Probability.Measure.Exchangeable.PitmanYor
