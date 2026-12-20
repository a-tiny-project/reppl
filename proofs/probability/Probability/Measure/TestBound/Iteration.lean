module

public import Probability.Measure.TestBound
public import Probability.Measure.Kernel.FoldList
public import Probability.Real.Extended.Natural
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.TestBound

open Probability.Real (ENNReal)

universe u v

variable {α : Type u} {X : Space α} {K L : Kernel X X} {f : α → ENNReal} {n : Nat}

@[trust_claim] theorem foldList {ι : Type v} {P Q : ι → Kernel X X} {μ ν : Measure X}
    (schedule : List ι) (mf : ENNRealMeasurable X f) (budget : List ι → ENNReal)
    (initial : TestBound μ ν ((Kernel.foldList P schedule).expectation f) (budget []))
    (step : ∀ visited i rest, schedule = visited ++ i :: rest →
      ∃ e, ENNRealMeasurable X e ∧
        ((ν.bind (Kernel.foldList Q visited)).AE fun x =>
          TestBound (P i x) (Q i x) ((Kernel.foldList P rest).expectation f) (e x)) ∧
        ENNReal.le (ENNReal.add (budget visited) (lintegral (ν.bind (Kernel.foldList Q visited)) e))
          (budget (visited ++ [i]))) :
    TestBound (μ.bind (Kernel.foldList P schedule)) (ν.bind (Kernel.foldList Q schedule)) f
      (budget schedule) := by
  have advance : ∀ rest visited, schedule = visited ++ rest →
      TestBound (μ.bind (Kernel.foldList P visited)) (ν.bind (Kernel.foldList Q visited))
        ((Kernel.foldList P rest).expectation f) (budget visited) →
      TestBound (μ.bind (Kernel.foldList P schedule)) (ν.bind (Kernel.foldList Q schedule)) f
        (budget schedule) := by
    intro rest
    induction rest with
    | nil =>
      intro visited split bound
      rw [List.append_nil] at split
      have same : (Kernel.foldList P []).expectation f = f := by
        funext x
        rw [Kernel.expectation, Kernel.foldList_nil, Kernel.deterministic_apply, lintegral_dirac _ _ mf]
      rw [same, ← split] at bound
      exact bound
    | cons i rest ih =>
      intro visited split bound
      obtain ⟨e, me, localBound, fits⟩ := step visited i rest split
      have same : (Kernel.foldList P (i :: rest)).expectation f =
          (P i).expectation ((Kernel.foldList P rest).expectation f) := by
        funext x
        exact Measure.lintegral_bind _ _ mf
      rw [same] at bound
      apply ih (visited ++ [i]) (by rw [List.append_assoc]; exact split)
      rw [Kernel.bind_foldList_snoc, Kernel.bind_foldList_snoc]
      exact (bind ((Kernel.foldList P rest).lintegral_measurable mf) me bound localBound).mono fits
  apply advance schedule [] rfl
  rw [Kernel.bind_foldList_nil, Kernel.bind_foldList_nil]
  exact initial

@[trust_claim] theorem iterate (mf : ENNRealMeasurable X f) (budget : Nat → α → ENNReal)
    (measurable : ∀ i, i < n → ENNRealMeasurable X (budget i))
    (step : ∀ i, i < n → ∀ x, ∃ ε,
      TestBound (K x) (L x) ((K.iterate i).expectation f) ε ∧
      ENNReal.le (ENNReal.add ε (lintegral (L x) (budget i))) (budget (i + 1) x)) :
    ∀ x, TestBound (K.iterate n x) (L.iterate n x) f (budget n x) := by
  induction n with
  | zero => exact fun _ => ENNReal.Within.refl _ _
  | succ n ih =>
    have prior := ih (fun i lt => measurable i (Nat.lt_succ_of_lt lt))
      (fun i lt => step i (Nat.lt_succ_of_lt lt))
    intro x
    obtain ⟨ε, localBound, fits⟩ := step n (Nat.lt_succ_self n) x
    exact (bind mf (measurable n (Nat.lt_succ_self n)) localBound
      (Measure.ae_of_forall prior)).mono fits

@[trust_claim] theorem iterate_uniform {ε : ENNReal}
    (mf : ENNRealMeasurable X f)
    (mass : ∀ x, ENNReal.le (L x Set.univ) ENNReal.one)
    (step : ∀ i, i < n → ∀ x, TestBound (K x) (L x) ((K.iterate i).expectation f) ε) :
    ∀ x, TestBound (K.iterate n x) (L.iterate n x) f (ENNReal.mul ε (ENNReal.natural n)) := by
  apply iterate mf (fun i _ => ENNReal.mul ε (ENNReal.natural i))
    (fun _ _ => ENNRealMeasurable.constant _ _)
  intro i lt x
  refine ⟨ε, step i lt x, ?_⟩
  rw [lintegral_const, ENNReal.natural_add, ENNReal.natural_one, ENNReal.mul_add,
    ENNReal.mul_one, ENNReal.add_comm ε]
  apply ENNReal.add_le_add_right
  exact ENNReal.le_trans (ENNReal.mul_le_mul_left (mass x) _) (by
    rw [ENNReal.mul_one]
    exact ENNReal.le_refl _)

end Probability.Measure.TestBound
