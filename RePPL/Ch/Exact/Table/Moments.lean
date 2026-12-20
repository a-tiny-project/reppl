module

public import RePPL.Ch.Exact.Table.Integral
public import Probability.Inference.SecondMoment.Mean
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact

open Probability.Discrete Term

structure Moments where
  mean : NNRat
  second : NNRat
  deriving Repr, DecidableEq

def Moments.variance (moments : Moments) : Rat :=
  moments.second.val - moments.mean.val * moments.mean.val

def Moments.calls (stats : Moments) (precision : Nat) : Nat :=
  max 1 (stats.variance * precision * precision).ceil.toNat

theorem Moments.calls_le_iff (stats : Moments) (precision n : Nat) :
    stats.calls precision ≤ n ↔
      1 ≤ n ∧ stats.variance * precision * precision ≤ (n : Rat) := by
  rw [calls, Nat.max_le, Int.toNat_le, Rat.ceil_le_iff, Rat.intCast_natCast]

instance : ToString Moments where
  toString moments := s!"mean {moments.mean.val}, variance {moments.variance}"

namespace Table

variable {α β : Type}

def moments? (table : Table α) (read : α → NNTerm) : Option Moments := do
  guard ((← table.total.rational?) = 1)
  let mean ← (table.integral read).rational?
  let second ← (table.integral fun value => (read value).mul (read value)).rational?
  return ⟨mean, second⟩

def readMoments (table : Table α) (read : α → NNTerm) : Except String Moments :=
  (table.moments? read).getDM (.error "expected a probability table with rational moments")

theorem readMoments_ok {table : Table α} {read : α → NNTerm} {stats : Moments}
    (result : table.readMoments read = .ok stats) : table.moments? read = some stats := by
  unfold readMoments at result
  cases h : table.moments? read <;> rw [h] at result <;> cases result
  rfl

@[trust_claim] theorem moments?_spec {table : Table α} {read : α → NNTerm} {moments : Moments}
    (found : table.moments? read = some moments) :
    table.total = NNTerm.one ∧
    table.integral read = NNTerm.ofNNRat moments.mean ∧
    table.integral (fun value => (read value).mul (read value)) =
      NNTerm.ofNNRat moments.second := by
  simp [moments?, Option.bind_eq_some_iff] at found
  obtain ⟨total, mass, check, mean, first, second, square, rfl⟩ := found
  have one : total = 1 := by simpa [guard] using check
  subst total
  exact ⟨NNTerm.rational?_spec mass, NNTerm.rational?_spec first, NNTerm.rational?_spec square⟩

open Probability Probability.Measure Probability.Real

variable {table : Table α} {read : α → NNTerm} {moments : Moments}

@[trust_claim] theorem moments?_integrals (found : table.moments? read = some moments)
    (space : Space β) (represent : α → β) (test : β → ENNReal)
    (points : ∀ row ∈ table.weights, space.Measurable (Set.singleton (represent row.1)))
    (agree : ∀ row ∈ table.weights, test (represent row.1) = ENNReal.finite (read row.1).denote) :
    let law := (table.map represent).toMeasure space
    law.IsProbability ∧
    lintegral law test = moments.mean.toENNReal ∧
    lintegral law (fun x => ENNReal.mul (test x) (test x)) = moments.second.toENNReal := by
  obtain ⟨mass, first, second⟩ := moments?_spec found
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [toMeasure_univ, total_map, mass, NNTerm.denote_one]
    rfl
  · rw [lintegral_toMeasure_map_integral space table represent test points read agree,
      first, NNTerm.denote_ofNNRat]
    rfl
  · rw [lintegral_toMeasure_map_integral space table represent _ points
        (fun value => (read value).mul (read value)) (fun row member => by
          rw [agree row member, NNTerm.denote_mul, ENNReal.finite_mul_finite]),
      second, NNTerm.denote_ofNNRat]
    rfl

@[trust_claim] theorem variance_nonnegative (found : table.moments? read = some moments) :
    0 ≤ moments.variance := by
  obtain ⟨probability, mean, second⟩ := moments?_integrals found (Space.discrete α) id
    (fun a => ENNReal.finite (read a).denote) (fun _ _ => trivial) fun _ _ => rfl
  have bound := Probability.Inference.square_lintegral_le probability
    (function := fun a => ENNReal.finite (read a).denote) (fun _ => trivial)
  rw [mean, second, ← NNRat.toENNReal_mul] at bound
  have square : moments.mean.val * moments.mean.val ≤ moments.second.val :=
    (ENNReal.ofRat_le_iff _ _ (moments.mean * moments.mean).nonnegative moments.second.nonnegative).mp bound
  unfold Moments.variance
  grind

end Table

end RePPL.Ch.Exact
