module

public import Probability.Discrete.Finite.Completion

@[expose] public section

namespace Probability.Discrete.Completion

universe u v

variable {σ : Type u} {α : Type v} [DecidableEq α] (p q : Completion σ α)

theorem covers_of_cut {upper : Rat} {w : NNRat} (s : σ) (n : Nat)
    (cut : (w : Rat) ≤ upper) : p.covers upper s w n := by
  cases n with
  | zero =>
    intro _
    have h := Rat.mul_le_mul_of_nonneg_left ((p.emit s).prob_le_one none) w.nonnegative
    rw [Rat.mul_one] at h
    exact Rat.le_trans h cut
  | succ => exact Or.inl cut

structure Records (known : σ → Prop) : Prop where
  recorded : ∀ s, known s → q.emit s = p.emit s
  unknown : ∀ s, ¬known s → p.accept s ∧ (p.emit s).prob none = 1
  step : q.advance = p.advance
  allows : q.allowed = p.allowed
  final : ∀ s, known s → (q.accept s ↔ p.accept s)

def visited (known : σ → Prop) (s : σ) : List α → Prop
  | [] => known s
  | a::xs => known s ∧ visited known (p.advance s a) xs

variable {p q} {known : σ → Prop}

theorem Records.covers (record : p.Records q known) {upper : Rat} {s : σ} {w : NNRat}
    {n : Nat} (bound : p.covers upper s w n) : q.covers upper s w n := by
  induction n generalizing s w with
  | zero =>
    rw [Completion.covers] at bound
    by_cases h : known s
    · rw [Completion.covers, record.recorded s h, record.final s h]
      exact bound
    · obtain ⟨ok,all⟩ := record.unknown s h
      specialize bound ok
      rw [all,NNRat.mul_one] at bound
      exact q.covers_of_cut _ _ bound
  | succ n ih =>
    rw [Completion.covers] at bound
    rcases bound with cut | ⟨finish,children⟩
    · exact q.covers_of_cut _ _ cut
    by_cases h : known s
    · rw [Completion.covers, record.recorded s h, record.final s h, record.step, record.allows]
      exact .inr ⟨finish, fun a ok => ih (children a ok)⟩
    · obtain ⟨ok,all⟩ := record.unknown s h
      specialize finish ok
      rw [all,NNRat.mul_one] at finish
      exact q.covers_of_cut _ _ finish

theorem Records.exact (record : p.Records q known) {s : σ} {xs : List α}
    (seen : p.visited known s xs) : q.mass s xs = p.mass s xs ∧ (q.legal s xs ↔ p.legal s xs) := by
  induction xs generalizing s with
  | nil =>
    rw [mass, mass, record.recorded s seen, legal, legal, record.final s seen]
    exact ⟨rfl, Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨eq,ok⟩ := ih seen.2
    rw [mass, mass, legal, legal, record.recorded s seen.1, record.step, record.allows, eq, ok]
    exact ⟨rfl, Iff.rfl⟩

theorem Records.optimal (record : p.Records q known) {s : σ} {n : Nat} {xs : List α}
    (seen : p.visited known s xs) (ok : p.legal s xs ∧ xs.length ≤ n)
    (bound : p.covers (p.mass s xs : Rat) s 1 n) :
    (q.legal s xs ∧ xs.length ≤ n) ∧
      ∀ ys, q.legal s ys → ys.length ≤ n → (q.mass s ys : Rat) ≤ (q.mass s xs : Rat) := by
  obtain ⟨eq,legal⟩ := record.exact seen
  apply q.optimal ⟨legal.mpr ok.1,ok.2⟩
  rw [eq]
  exact record.covers bound

end Probability.Discrete.Completion
