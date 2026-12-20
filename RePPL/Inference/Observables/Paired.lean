module

public import RePPL.Inference.Observables.Dynamics
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables.Dynamics

open Probability.Discrete Probability.Linear.Rational

variable {n k m : Nat}

def indexPair (z : Fin n × Fin n) : Fin (n * n) :=
  ⟨n * z.1.val + z.2.val, by
    have h := Nat.mul_le_mul_left n z.1.isLt
    rw [Nat.mul_succ] at h
    omega⟩

def pairAt (i : Fin (n * n)) : Fin n × Fin n :=
  have pos : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at i; exact Fin.elim0 i)
  (⟨i.val / n, (Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩,
    ⟨i.val % n, Nat.mod_lt i.val pos⟩)

@[simp] theorem pairAt_indexPair (z : Fin n × Fin n) : pairAt (indexPair z) = z := by
  have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) z.1.isLt
  apply Prod.ext <;> apply Fin.ext
  · simp [pairAt, indexPair, Nat.mul_add_div pos, Nat.div_eq_of_lt z.2.isLt]
  · simp [pairAt, indexPair, Nat.mod_eq_of_lt z.2.isLt]

def pairLaw (μ ν : Law n) : Law (n*n) := (μ.product ν).map indexPair

theorem expect_pair (μ ν : Law n) (f g : Vector n) (h : Vector (n*n))
    (fit : ∀ x y, h (indexPair (x, y)) = f x * g y - g x * f y) :
    (pairLaw μ ν).expectation h =
      μ.expectation f * ν.expectation g - μ.expectation g * ν.expectation f := by
  rw [pairLaw, FiniteMeasure.expectation_map, FiniteMeasure.product, FiniteMeasure.expectation_bind]
  have eq : (fun x => (ν.map (fun y => (x,y))).expectation (fun z => h (indexPair z))) =
      fun x => ν.expectation g * f x - ν.expectation f * g x := by
    funext x
    rw [FiniteMeasure.expectation_map]
    simp only [fit, FiniteMeasure.expectation_sub, FiniteMeasure.expectation_scale]
    grind
  rw [eq, FiniteMeasure.expectation_sub, FiniteMeasure.expectation_scale,
    FiniteMeasure.expectation_scale]
  grind

variable (d : Dynamics n k m)

def paired : Dynamics (n*n) k m where
  step a i := pairLaw (d.step a (pairAt i).1) (d.step a (pairAt i).2)
  observe j i := d.observe j (pairAt i).1 - d.observe j (pairAt i).2

def massTest (word : List (Fin k)) : Vector n := word.foldr d.pull (fun _ => 1)

def mass (μ : Law n) (word : List (Fin k)) : Rat := (d.rollout μ word).total

theorem expect_mass (μ : Law n) (word : List (Fin k)) :
    μ.expectation (d.massTest word) = d.mass μ word := by
  unfold massTest mass
  rw [expect_fold, FiniteMeasure.expectation_one]

def weights (word : List (Fin k)) : Table n NNRat :=
  let z := d.backward word (fun _ => 1)
  tabulate fun x => NNRat.ofRat (z.get x) (by
    have h := d.expect_mass (.dirac x) word
    rw [FiniteMeasure.expectation_dirac] at h
    unfold z
    rw [backward_eq]
    change 0 ≤ d.massTest word x
    rw [h]
    exact (d.rollout (.dirac x) word).total.nonnegative)

theorem weights_eq (word : List (Fin k)) :
    (fun x => ((d.weights word).get x : Rat)) = d.massTest word := by
  simp only [weights, tabulate_eq, backward_eq]
  rfl

theorem paired_test (word : List (Fin k)) (j : Fin m) (x y : Fin n) :
    d.paired.test word j (indexPair (x,y)) =
      d.test word j x * d.massTest word y - d.massTest word x * d.test word j y := by
  induction word generalizing x y with
  | nil =>
    simp only [test, paired, List.foldr_nil, pairAt_indexPair, massTest, Rat.mul_one, Rat.one_mul]
  | cons a w ih =>
    change (d.paired.step a (indexPair (x,y))).expectation (d.paired.test w j) = _
    have step : d.paired.step a (indexPair (x,y)) = pairLaw (d.step a x) (d.step a y) := by
      simp only [paired, pairAt_indexPair]
    rw [step]
    exact expect_pair _ _ _ _ _ ih

@[trust_claim] theorem paired_future (μ ν : Law n) (word : List (Fin k)) (j : Fin m) :
    d.paired.future (pairLaw μ ν) word j =
      d.future μ word j * d.mass ν word - d.mass μ word * d.future ν word j := by
  rw [← expect_test, expect_pair μ ν _ _ _ (d.paired_test word j),
    expect_test, expect_test, expect_mass, expect_mass]

def mean (μ : Law n) (word : List (Fin k)) (j : Fin m) :=
  d.future μ word j / d.mass μ word

@[trust_claim] theorem mean_normalize (μ : Law n) (word : List (Fin k)) (j : Fin m)
    (live : (d.rollout μ word).total ≠ 0) :
    d.mean μ word j =
      (FinitePMF.normalize (d.rollout μ word) live).expectation (d.observe j) :=
  (FinitePMF.expectation_normalize _ _ _).symm

theorem mean_mul (μ : Law n) (word : List (Fin k)) (j : Fin m) :
    d.mean μ word j * d.mass μ word = d.future μ word j := by
  by_cases zero : d.mass μ word = 0
  · have h : (d.rollout μ word).total = 0 := NNRat.ext zero
    rw [zero, Rat.mul_zero]
    exact ((d.rollout μ word).expectation_of_total_zero h (d.observe j)).symm
  · exact Rat.div_mul_cancel zero

@[trust_claim] theorem paired_zero (μ ν : Law n) (word : List (Fin k)) (j : Fin m) :
    d.paired.future (pairLaw μ ν) word j = 0 ↔
      (0 < d.mass μ word → 0 < d.mass ν word → d.mean μ word j = d.mean ν word j) := by
  have hm : 0 ≤ d.mass μ word := (d.rollout μ word).total.nonnegative
  have hn : 0 ≤ d.mass ν word := (d.rollout ν word).total.nonnegative
  rw [paired_future, ← d.mean_mul μ, ← d.mean_mul ν]
  constructor
  · intro h p q
    have hp := Rat.ne_of_gt p
    have hq := Rat.ne_of_gt q
    grind
  · intro h
    by_cases p : 0 < d.mass μ word
    · by_cases q : 0 < d.mass ν word
      · rw [h p q]
        grind
      · rw [Rat.le_antisymm (Rat.not_lt.mp q) hn]
        grind
    · rw [Rat.le_antisymm (Rat.not_lt.mp p) hm]
      grind

theorem zero_future (word : List (Fin k)) (j : Fin m) : d.future 0 word j = 0 := by
  rw [← expect_test]
  rfl

@[trust_claim] theorem paired_sufficient (p : d.paired.Plan) (μ ν : Law n)
    (checks : ∀ i, let t := p.probes i
      0 < d.mass μ t.word → 0 < d.mass ν t.word →
        d.mean μ t.word t.output = d.mean ν t.word t.output) :
    ∀ word j, 0 < d.mass μ word → 0 < d.mass ν word → d.mean μ word j = d.mean ν word j := by
  have same : p.initial (pairLaw μ ν) = p.initial 0 := by
    funext i
    rw [← p.extract_future, ← p.extract_future]
    unfold Plan.extract
    rw [zero_future]
    exact (d.paired_zero _ _ _ _).mpr (checks i)
  intro word j
  apply (d.paired_zero _ _ _ _).mp
  rw [(p.same_iff _ _).mp same, zero_future]

end RePPL.Inference.Observables.Dynamics
