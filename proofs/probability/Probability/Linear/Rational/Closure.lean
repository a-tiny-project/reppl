module

public import Probability.Linear.Rational.Interpolation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Linear.Rational.Interpolation

universe u

variable {ι : Type u} {n : Nat}

def keys (b : Interpolation ι n) : List ι := b.rows.map Prod.fst

variable (obs : ι → Vector n) (steps : List (ι → ι))

theorem keys_extend (b : Interpolation ι n) (i : ι) (p : Fin n) :
    (b.extend obs i p).keys = i :: b.keys := by
  simp only [extend, keys, adjust, List.map_cons, List.map_map, Function.comp_def]

def explore : Nat → Interpolation ι n → List ι → Interpolation ι n
  | 0, b, _ => b
  | _ + 1, b, [] => b
  | k + 1, b, i :: todo =>
    match b.pivot? obs (obs i) with
    | none => explore k b todo
    | some p => explore k (b.extend obs i p) (steps.map (fun s => s i) ++ todo)

def closure (seeds : List ι) : Interpolation ι n :=
  explore obs steps (seeds.length + n * steps.length) ⟨[]⟩ seeds

def Required (seeds : List ι) (b : Interpolation ι n) (i : ι) : Prop :=
  i ∈ seeds ∨ ∃ j ∈ b.keys, ∃ s ∈ steps, s j = i

def Closed (seeds : List ι) (b : Interpolation ι n) : Prop :=
  ∀ i, Required steps seeds b i → b.Covers obs (obs i)

private theorem explore_closed (seeds : List ι) (fuel : Nat) (b : Interpolation ι n)
    (todo : List ι) (free : List (Fin n))
    (budget : todo.length + free.length * steps.length ≤ fuel)
    (size : b.rows.length + free.length ≤ n)
    (fixed : ∀ x, x ∉ free → b.Fixed obs x)
    (pending : ∀ i, Required steps seeds b i → b.Covers obs (obs i) ∨ i ∈ todo) :
    let out := explore obs steps fuel b todo
    Closed obs steps seeds out ∧ out.rows.length ≤ n := by
  induction fuel generalizing b todo free with
  | zero =>
    rw [explore]
    have empty : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst todo
    exact ⟨fun i hi => (pending i hi).resolve_right List.not_mem_nil, by omega⟩
  | succ fuel ih =>
    cases todo with
    | nil =>
      rw [explore]
      exact ⟨fun i hi => (pending i hi).resolve_right List.not_mem_nil, by omega⟩
    | cons i todo =>
      simp only [List.length_cons] at budget
      rw [explore]
      split
      next h =>
        apply ih b todo free (by omega) size fixed
        intro j hj
        rcases pending j hj with h' | h'
        · exact .inl h'
        rcases List.mem_cons.mp h' with rfl | h'
        · exact .inl ((b.pivot_none obs).mp h)
        · exact .inr h'
      next p h =>
        have hp : p ∈ free := by
          apply Decidable.byContradiction
          intro absent
          exact b.pivot_ne obs h (fixed _ absent _)
        have len := List.length_erase_of_mem hp
        have count : free.length = (free.erase p).length + 1 := by
          have := List.length_pos_of_mem hp
          omega
        refine ih _ _ (free.erase p) ?_ ?_ ?_ ?_
        · rw [count, Nat.succ_mul] at budget
          rw [List.length_append, List.length_map]
          omega
        · simp only [extend, List.length_cons, adjust, List.length_map]
          omega
        · intro x outside
          by_cases eq : x = p
          · subst x
            exact b.fixed_new obs h
          · exact b.fixed_extend obs (fixed x (fun hx => outside ((List.mem_erase_of_ne eq).mpr hx))) _ _
        · intro j hj
          have prior : Required steps seeds b j ∨ j ∈ steps.map (fun s => s i) := by
            rcases hj with old | ⟨k, hk, s, hs, rfl⟩
            · exact .inl (.inl old)
            · rw [keys_extend] at hk
              rcases List.mem_cons.mp hk with rfl | hk
              · exact .inr (List.mem_map.mpr ⟨s, hs, rfl⟩)
              · exact .inl (.inr ⟨k, hk, s, hs, rfl⟩)
          rcases prior with h' | child
          · rcases pending j h' with covered | waiting
            · exact .inl (b.covers_extend obs covered _ _)
            rcases List.mem_cons.mp waiting with rfl | waiting
            · exact .inl (b.covers_new obs h)
            · exact .inr (List.mem_append_right _ waiting)
          · exact .inr (List.mem_append_left _ child)

@[trust_claim] theorem closure_spec (seeds : List ι) :
    Closed obs steps seeds (closure obs steps seeds) ∧
      (closure obs steps seeds).rows.length ≤ n := by
  apply explore_closed obs steps seeds _ ⟨[]⟩ seeds (List.finRange n)
  · simp
  · simp
  · exact fun x hx => absurd (List.mem_finRange x) hx
  · intro i hi
    rcases hi with h | ⟨j, hj, _⟩
    · exact .inr h
    · exact False.elim (List.not_mem_nil hj)

structure Dual (b : Interpolation ι n) (obs : ι → Vector n) : Prop where
  fitted : ∀ i ∈ b.keys, b.Covers obs (obs i)
  delta : ∀ i j : Fin b.rows.length,
    (b.rows.get i).2.dot (obs (b.rows.get j).1) = if i = j then 1 else 0

private theorem corrected_dot (r g w f : Vector n) :
    Vector.dot (fun x => r x - r.dot g * w x) f =
      r.dot f - r.dot g * w.dot f := by
  change Vector.dot (fun x => r x - (w.scale (r.dot g)) x) f = _
  rw [Vector.dot_sub, Vector.dot_scale]

theorem Dual.extend {b : Interpolation ι n} (h : b.Dual obs) {i : ι} {p : Fin n}
    (pivot : b.pivot? obs (obs i) = some p) : (b.extend obs i p).Dual obs := by
  have ne : (b.residual obs p).dot (obs i) ≠ 0 := by
    rw [residual_dot]
    have := b.pivot_ne obs pivot
    grind
  let v := b.residual obs p
  let w := v.scale (1 / v.dot (obs i))
  have one : w.dot (obs i) = 1 := by
    unfold w v
    rw [Vector.dot_scale, Rat.div_mul_cancel ne]
  have old (j : Nat) (hj : j < b.rows.length) : w.dot (obs b.rows[j].1) = 0 := by
    have fit : b.project obs (obs b.rows[j].1) = obs b.rows[j].1 :=
      h.fitted _ (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
    unfold w v
    rw [Vector.dot_scale, residual_dot _ _ _ (obs b.rows[j].1), fit]
    grind
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [keys_extend] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact b.covers_new obs pivot
    · exact b.covers_extend obs (h.fitted _ hj) _ _
  · rintro ⟨l, hl⟩ ⟨r, hr⟩
    simp only [Interpolation.extend, adjust, List.length_cons, List.length_map] at hl hr
    simp only [Fin.mk.injEq]
    cases l <;> cases r <;>
      simp only [Interpolation.extend, adjust, tabulate_eq, List.get_eq_getElem,
        List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map, Nat.succ.injEq,
        Nat.succ_ne_zero, Nat.ne_of_lt (Nat.zero_lt_succ _), ↓reduceIte]
    · exact one
    · exact old _ (by omega)
    · rw [corrected_dot, one]
      grind
    · rw [corrected_dot, old _ (by omega), Rat.mul_zero, Rat.sub_eq_add_neg,
        Rat.neg_zero, Rat.add_zero]
      simpa only [List.get_eq_getElem, Fin.mk.injEq] using
        h.delta ⟨_, Nat.lt_of_succ_lt_succ hl⟩ ⟨_, Nat.lt_of_succ_lt_succ hr⟩

private theorem explore_dual (fuel : Nat) (b : Interpolation ι n) (todo : List ι)
    (h : b.Dual obs) : (explore obs steps fuel b todo).Dual obs := by
  induction fuel generalizing b todo with
  | zero => exact h
  | succ fuel ih =>
    cases todo with
    | nil => exact h
    | cons i rest =>
      rw [explore]
      split
      · exact ih _ _ h
      next _ pivot => exact ih _ _ (h.extend obs pivot)

@[trust_claim] theorem closure_dual (seeds : List ι) :
    (closure obs steps seeds).Dual obs :=
  explore_dual obs steps _ ⟨[]⟩ seeds ⟨by simp [keys], fun i => Fin.elim0 i⟩

@[trust_claim] def span (labels : List ι) (complete : ∀ i, i ∈ labels) : Span obs :=
  ⟨closure obs [] labels, fun i => (closure_spec obs [] labels).1 _ (.inl (complete i))⟩

end Probability.Linear.Rational.Interpolation
