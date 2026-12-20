module

public import Probability.Discrete.Finite.PMF

@[expose] public section

namespace Probability.Discrete

universe u v

private theorem submass {α : Type u} [DecidableEq α] (a : α) (xs : List (α × NNRat)) :
    (massWeights a xs : Rat) ≤ (totalWeights xs : Rat) := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons head rest ih =>
    rcases head with ⟨x, w⟩
    rw [massWeights, totalWeights]
    change ((if x = a then w else 0 : NNRat) : Rat) + (massWeights a rest : Rat) ≤
      (w : Rat) + (totalWeights rest : Rat)
    apply Rat.le_trans (b := (w : Rat) + (massWeights a rest : Rat))
    · apply Rat.add_le_add_right.mpr
      split
      · exact Rat.le_refl
      · exact w.nonnegative
    · exact Rat.add_le_add_left.mpr ih

theorem FiniteMeasure.mass_le_total {α : Type u} [DecidableEq α] (p : FiniteMeasure α)
    (a : α) : (p.mass a : Rat) ≤ (p.total : Rat) := submass a _

theorem FinitePMF.prob_le_one {α : Type u} [DecidableEq α] (p : FinitePMF α)
    (a : α) : (p.prob a : Rat) ≤ 1 := by
  have h := p.measure.mass_le_total a
  rw [p.total_one] at h
  exact h

structure Completion (σ : Type u) (α : Type v) where
  emit : σ → FinitePMF (Option α)
  advance : σ → α → σ
  allowed : σ → α → Prop := fun _ _ => True
  accept : σ → Prop := fun _ => True

namespace Completion

variable {σ : Type u} {α : Type v} [DecidableEq α] (p : Completion σ α)

def mass (s : σ) : List α → NNRat
  | [] => (p.emit s).prob none
  | x::xs => (p.emit s).prob (some x) * mass (p.advance s x) xs

def legal (s : σ) : List α → Prop
  | [] => p.accept s
  | x::xs => p.allowed s x ∧ legal (p.advance s x) xs

theorem mass_le_one (s : σ) (xs : List α) : (p.mass s xs : Rat) ≤ 1 := by
  induction xs generalizing s with
  | nil => exact (p.emit s).prob_le_one none
  | cons x xs ih =>
    let factor := (p.emit s).prob (some x)
    have h := Rat.mul_le_mul_of_nonneg_left (ih (p.advance s x)) factor.nonnegative
    rw [Rat.mul_one] at h
    exact Rat.le_trans h ((p.emit s).prob_le_one (some x))

def covers (upper : Rat) (s : σ) (weight : NNRat) : Nat → Prop
  | 0 => p.accept s → ((weight * (p.emit s).prob none : NNRat) : Rat) ≤ upper
  | n+1 =>
    (weight : Rat) ≤ upper ∨
      ((p.accept s → ((weight * (p.emit s).prob none : NNRat) : Rat) ≤ upper) ∧
        ∀ a, p.allowed s a →
          covers upper (p.advance s a) (weight * (p.emit s).prob (some a)) n)

theorem bound {upper : Rat} {s : σ} {w : NNRat} {n : Nat} (h : p.covers upper s w n)
    {xs : List α} (ok : p.legal s xs) (length : xs.length ≤ n) :
    ((w * p.mass s xs : NNRat) : Rat) ≤ upper := by
  induction n generalizing s w xs with
  | zero =>
    cases xs with
    | nil => exact h ok
    | cons => simp at length
  | succ n ih =>
    rw [covers] at h
    rcases h with cut | ⟨finish, children⟩
    · have step := Rat.mul_le_mul_of_nonneg_left (p.mass_le_one s xs) w.nonnegative
      rw [Rat.mul_one] at step
      exact Rat.le_trans step cut
    · cases xs with
      | nil => exact finish ok
      | cons x xs =>
        rw [mass, ← NNRat.mul_assoc]
        exact ih (children x ok.1) ok.2 (Nat.le_of_succ_le_succ length)

theorem optimal {s : σ} {n : Nat} {winner : List α}
    (feasible : p.legal s winner ∧ winner.length ≤ n)
    (cert : p.covers (p.mass s winner : Rat) s 1 n) :
    (p.legal s winner ∧ winner.length ≤ n) ∧
    ∀ xs, p.legal s xs → xs.length ≤ n → (p.mass s xs : Rat) ≤ (p.mass s winner : Rat) := by
  refine ⟨feasible, fun xs ok len => ?_⟩
  simpa only [NNRat.one_mul] using p.bound cert ok len

variable [∀ s, Decidable (p.accept s)] [∀ s a, Decidable (p.allowed s a)]

def check (alphabet : List α) (upper : Rat) (s : σ) (weight : NNRat) : Nat → Bool
  | 0 => decide (p.accept s → ((weight * (p.emit s).prob none : NNRat) : Rat) ≤ upper)
  | n+1 =>
    decide ((weight : Rat) ≤ upper) ||
      (decide (p.accept s → ((weight * (p.emit s).prob none : NNRat) : Rat) ≤ upper) &&
        alphabet.all fun a => !decide (p.allowed s a) ||
          check alphabet upper (p.advance s a) (weight * (p.emit s).prob (some a)) n)

theorem check_iff {alphabet : List α} (all : ∀ a, a ∈ alphabet)
    (upper : Rat) (s : σ) (w : NNRat) (n : Nat) :
    p.check alphabet upper s w n = true ↔ p.covers upper s w n := by
  induction n generalizing s w with
  | zero => simp only [check, covers, decide_eq_true_eq]
  | succ n ih =>
    simp only [check, covers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ih]
    constructor
    · rintro (cut | ⟨finish, more⟩)
      · exact .inl cut
      · exact .inr ⟨finish, fun a permitted => (more a (all a)).resolve_left (fun h => h permitted)⟩
    · rintro (cut | ⟨finish, more⟩)
      · exact .inl cut
      · refine .inr ⟨finish, fun a _ => ?_⟩
        by_cases ok : p.allowed s a
        · exact .inr (more a ok)
        · exact .inl ok

end Completion

end Probability.Discrete
