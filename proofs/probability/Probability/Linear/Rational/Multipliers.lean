module

public import Probability.Discrete.Finite.Polytope
public import Probability.Linear.Rational.Observable
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Discrete.FinitePMF.Polytope

open Probability.Linear.Rational

variable {Ω ι : Type}

def multipliers {M : FinitePMF Ω → Prop} (P : Polytope M)
    (g : ι → Ω → Rat) (f : Ω → Rat) (is : List ι) : Formula ι :=
  match is with
  | [] => ⟨[]⟩
  | i :: rest =>
    let a := multipliers (P.slice (g i)) g f rest
    let r := fun x => f x - a.eval (fun j => g j x)
    ⟨(i, P.multiplier (g i) r) :: a.terms⟩

@[trust_claim] theorem multipliers_le {M : FinitePMF Ω → Prop} (P : Polytope M)
    (g : ι → Ω → Rat) (f : Ω → Rat) (is : List ι)
    (bound : ∀ p, M p → (∀ i ∈ is, p.expectation (g i) = 0) → 0 ≤ p.expectation f) :
    ∀ p, M p → (P.multipliers g f is).eval (fun i => p.expectation (g i)) ≤ p.expectation f := by
  induction is generalizing M with
  | nil => exact fun p hp => bound p hp (by simp)
  | cons i is ih =>
    let a := (P.slice (g i)).multipliers g f is
    let r := fun x => f x - a.eval (fun j => g j x)
    have residual (p : FinitePMF Ω) : p.expectation r =
        p.expectation f - a.eval (fun j => p.expectation (g j)) := by
      rw [expectation_sub]
      exact congrArg (fun y => p.expectation f - y) (a.expectation p.measure g).symm
    have ok (p : FinitePMF Ω) (hp : M p) (eq : p.expectation (g i) = 0) :
        0 ≤ p.expectation r := by
      rw [residual]
      apply (Rat.le_iff_sub_nonneg _ _).mp
      apply ih (P.slice (g i)) _ p ⟨hp, eq⟩
      rintro q ⟨hq, hi⟩ rest
      exact bound q hq fun j hj => (List.mem_cons.mp hj).elim (by rintro rfl; exact hi) (rest j)
    intro p hp
    have le := P.multiplier_le (g i) r ok p hp
    rw [residual] at le
    rw [multipliers]
    change P.multiplier (g i) r * p.expectation (g i) +
      a.eval (fun j => p.expectation (g j)) ≤ p.expectation f
    grind

end Probability.Discrete.FinitePMF.Polytope
