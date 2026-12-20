module

public import Probability.Discrete.Finite.Expectation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Discrete.FinitePMF

universe u v

variable {X : Type u} {Y : Type v} {n : Nat}

theorem expectation_bind (p : FinitePMF X) (k : X → FinitePMF Y) (f : Y → Rat) :
    (p.bind k).expectation f = p.expectation fun x => (k x).expectation f :=
  FiniteMeasure.expectation_bind _ _ _

namespace RandomFunction

def cons (y : Y) (f : Fin n → Y) (i : Fin (n+1)) : Y := Fin.cases y f i

def enumerate (values : List Y) : (n : Nat) → List (Fin n → Y)
  | 0 => [Fin.elim0]
  | n+1 =>
    let tail := enumerate values n
    values.flatMap fun y => tail.map (cons y)

theorem complete {values : List Y} (all : ∀ y, y ∈ values) (f : Fin n → Y) :
    f ∈ enumerate values n := by
  induction n with
  | zero =>
    have eq : f = Fin.elim0 := funext fun i => i.elim0
    rw [enumerate, eq]
    exact List.mem_cons_self
  | succ n ih =>
    rw [enumerate]
    refine List.mem_flatMap.mpr ⟨f 0, all _, List.mem_map.mpr ⟨_, ih (fun i => f i.succ), ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp [cons]

def independent : {n : Nat} → (Fin n → FinitePMF Y) → FinitePMF (Fin n → Y)
  | 0, _ => .dirac Fin.elim0
  | n+1, k =>
    let tail := independent (n := n) (fun i => k i.succ)
    (k 0).bind fun y => tail.map (cons y)

def apply (p : FinitePMF (X → Y)) (x : X) : FinitePMF Y := p.map fun f => f x

theorem expectation_independent (k : Fin n → FinitePMF Y) (i : Fin n) (g : Y → Rat) :
    (independent k).expectation (fun f => g (f i)) = (k i).expectation g := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [independent, expectation_bind]
    cases i using Fin.cases with
    | zero =>
      simp only [expectation_map, cons, Fin.cases_zero, expectation_constant]
    | succ i =>
      simp only [expectation_map, cons, Fin.cases_succ]
      rw [expectation_constant]
      exact ih _ i

@[trust_claim] theorem apply_independent (k : Fin n → FinitePMF Y) (i : Fin n) :
    apply (independent k) i ≈ₚ k i := by
  intro g
  apply NNRat.ext
  rw [← FiniteMeasure.expectation_coe_integral, ← FiniteMeasure.expectation_coe_integral]
  exact (expectation_map _ _ (fun y => (g y : Rat))).trans
    (expectation_independent k i (fun y => (g y : Rat)))

@[trust_claim] theorem commute (p : FinitePMF X) (table : FinitePMF (X → Y)) :
    p.bind (apply table) ≈ₚ table.bind (fun f => p.map f) := by
  intro g
  change (p.measure.bind (fun x => table.measure.map (fun f => f x))).integral g =
    (table.measure.bind fun f => p.measure.map f).integral g
  simp only [FiniteMeasure.integral_bind, FiniteMeasure.integral_map]
  exact FiniteMeasure.integral_swap p.measure table.measure fun x f => g (f x)

end RandomFunction

end Probability.Discrete.FinitePMF
