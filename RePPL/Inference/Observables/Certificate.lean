module

public import RePPL.Inference.Observables.Bounds
public import Probability.Linear.Rational.Multipliers
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL

open Probability.Discrete Probability.Linear.Rational

variable {Ω ι : Type}

namespace Inference.Observables.Experiment

variable (e : Experiment Ω ι) (read : ι → Rat) (f : Ω → Rat)

structure Certificate where
  formula : Formula ι
  valid : ∀ p, e.admissible p → formula.eval (e.data p) - formula.eval read ≤ p.expectation f

theorem Certificate.atState {e : Experiment Ω ι} {read : ι → Rat} {f : Ω → Rat}
    (c : e.Certificate read f) (x : Ω) (hx : x ∈ e.states) :
    c.formula.eval (fun i => e.observe i x) - c.formula.eval read ≤ f x := by
  have h := c.valid _ (e.admits_dirac hx)
  have eq : e.data (.dirac x) = fun i => e.observe i x := by
    funext i
    rw [data, FinitePMF.expectation_dirac]
  rwa [eq, FinitePMF.expectation_dirac] at h

theorem Certificate.nonneg {e : Experiment Ω ι} {read : ι → Rat} {f : Ω → Rat}
    (c : e.Certificate read f) (p : FinitePMF Ω) (hp : e.compatible read p) :
    0 ≤ p.expectation f := by
  have h := c.valid _ hp.1
  rw [hp.2] at h
  grind

def verifies (a : Formula ι) : Bool :=
  e.states.all fun x => decide (a.eval (fun i => e.observe i x) - a.eval read ≤ f x)

@[trust_claim] theorem verifies_iff (a : Formula ι) :
    e.verifies read f a = true ↔
    ∀ p, e.admissible p → a.eval (e.data p) - a.eval read ≤ p.expectation f := by
  simp only [verifies, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro valid
    let r := fun x => f x - (a.eval (fun i => e.observe i x) - a.eval read)
    have ok : ∀ p ∈ e.simplex.points, 0 ≤ p.expectation r := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      rw [FinitePMF.expectation_dirac]
      exact (Rat.le_iff_sub_nonneg _ _).mp (valid x hx)
    intro p hp
    have bound := e.simplex.complete r ok p hp
    have eq : p.expectation (fun x => a.eval fun i => e.observe i x) = a.eval (e.data p) :=
      (a.expectation p.measure e.observe).symm
    unfold r at bound
    rw [FinitePMF.expectation_sub, FinitePMF.expectation_sub, eq,
      FinitePMF.expectation_constant] at bound
    exact (Rat.le_iff_sub_nonneg _ _).mpr bound
  · exact fun valid => Certificate.atState ⟨a, valid⟩

@[trust_claim] def certify (ok : ∀ p, e.compatible read p → 0 ≤ p.expectation f) :
    e.Certificate read f :=
  let g := fun i x => e.observe i x - read i
  let a := e.simplex.multipliers g f e.labels
  ⟨a.compact, by
    have eq (p : FinitePMF Ω) (i : ι) : p.expectation (g i) = e.data p i - read i := by
      unfold g data
      rw [FinitePMF.expectation_sub, FinitePMF.expectation_constant]
    have bound : ∀ p, e.admissible p → (∀ i ∈ e.labels, p.expectation (g i) = 0) →
        0 ≤ p.expectation f := by
      intro p hp hit
      apply ok p
      refine ⟨hp, ?_⟩
      funext i
      have h := hit i (e.complete i)
      rw [eq] at h
      grind
    intro p hp
    rw [Formula.eval_compact, Formula.eval_compact, ← Formula.eval_sub]
    have h := e.simplex.multipliers_le g f e.labels bound p hp
    simp only [eq] at h
    exact h⟩

@[trust_claim] theorem certificate_iff :
    Nonempty (e.Certificate read f) ↔ ∀ p, e.compatible read p → 0 ≤ p.expectation f :=
  ⟨fun ⟨c⟩ => c.nonneg, fun h => ⟨e.certify read f h⟩⟩

@[trust_claim] def separate (bad : ¬ ∃ p, e.compatible read p) :
    {a : Formula ι // ∀ p, e.admissible p → a.eval (e.data p) + 1 ≤ a.eval read} :=
  let c := e.certify read (fun _ => -1) fun p hp => False.elim (bad ⟨p, hp⟩)
  ⟨c.formula, by
    intro p hp
    have h := c.valid p hp
    rw [FinitePMF.expectation_constant] at h
    grind⟩

end Inference.Observables.Experiment

namespace Inference.Observables.Bounds

open Experiment

variable {e : Experiment Ω ι} {read : ι → Rat} {f : Ω → Rat} {g : Ω → NNRat}
  (b : Bounds (e.compatible read) f g)

@[trust_claim] def lowerCertificate : e.Certificate read (residual f g b.lo) :=
  e.certify _ _ fun p hp => by
    by_cases pos : 0 < p.expectation (mass g)
    · exact (le_iff b.lo pos).mp (b.valid p ⟨hp, pos⟩).1
    · have zero := Rat.le_antisymm (Rat.not_lt.mp pos) (p.expectation_nonneg g)
      rw [residual_eq, zero, Rat.mul_zero]
      exact Rat.le_refl

@[trust_claim] def upperCertificate : e.Certificate read (fun x => 0 - residual f g b.hi x) :=
  e.certify _ _ fun p hp => by
    rw [FinitePMF.expectation_sub, FinitePMF.expectation_zero]
    apply (Rat.le_iff_sub_nonneg _ _).mp
    by_cases pos : 0 < p.expectation (mass g)
    · exact (ge_iff b.hi pos).mp (b.valid p ⟨hp, pos⟩).2
    · have zero := Rat.le_antisymm (Rat.not_lt.mp pos) (p.expectation_nonneg g)
      rw [residual_eq, zero, Rat.mul_zero]
      exact Rat.le_refl

end Inference.Observables.Bounds

end RePPL
