module

public import RePPL.Inference.Observables.Conditional
public import Probability.Discrete.Finite.Polytope
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables

open Probability.Discrete RePPL.Inference.Core Experiment

variable {Ω : Type} {M : FinitePMF Ω → Prop} {f : Ω → Rat} {g : Ω → NNRat}

structure Bounds (M : FinitePMF Ω → Prop) (f : Ω → Rat) (g : Ω → NNRat) where
  lower : FinitePMF Ω
  upper : FinitePMF Ω
  lower_ok : WithEvidence M g lower
  upper_ok : WithEvidence M g upper
  convex : FinitePMF.Convex M
  valid : ∀ p, WithEvidence M g p →
    conditional f g lower ≤ conditional f g p ∧ conditional f g p ≤ conditional f g upper

inductive Recovery (M : FinitePMF Ω → Prop) (f : Ω → Rat) (g : Ω → NNRat) where
  | infeasible (impossible : ¬ ∃ p, M p)
  | noEvidence (exampleLaw : FinitePMF Ω) (ok : M exampleLaw)
      (impossible : ¬ ∃ p, WithEvidence M g p)
  | interval (bounds : Bounds M f g)

namespace Bounds

variable (b : Bounds M f g)

def lo := conditional f g b.lower
def hi := conditional f g b.upper

theorem ordered : b.lo ≤ b.hi := (b.valid _ b.lower_ok).2

def center : Rat := (b.lo + b.hi) / 2
def radius : Rat := (b.hi - b.lo) / 2

def Estimates (M : FinitePMF Ω → Prop) (f : Ω → Rat) (g : Ω → NNRat)
    (guess error : Rat) : Prop :=
  ∀ p, WithEvidence M g p →
    guess - error ≤ conditional f g p ∧ conditional f g p ≤ guess + error

@[trust_claim] theorem estimates_iff (guess error : Rat) :
    Estimates M f g guess error ↔ guess - error ≤ b.lo ∧ b.hi ≤ guess + error := by
  constructor
  · exact fun ok => ⟨(ok _ b.lower_ok).1, (ok _ b.upper_ok).2⟩
  · intro h p hp
    exact ⟨Rat.le_trans h.1 (b.valid p hp).1, Rat.le_trans (b.valid p hp).2 h.2⟩

@[trust_claim] theorem optimal : Estimates M f g b.center b.radius ∧
    ∀ guess error, Estimates M f g guess error → b.radius ≤ error := by
  constructor
  · rw [b.estimates_iff, center, radius]
    grind
  · intro guess error h
    rw [b.estimates_iff] at h
    unfold radius
    grind

def residual (f : Ω → Rat) (g : Ω → NNRat) (y : Rat) (x : Ω) : Rat :=
  weighted f g x - y * mass g x

theorem residual_eq (f : Ω → Rat) (g : Ω → NNRat) (y : Rat) (p : FinitePMF Ω) :
    p.expectation (residual f g y) =
      (conditional f g p - y) * p.expectation (mass g) := by
  have eq : p.expectation (weighted f g) = conditional f g p * p.expectation (mass g) := by
    by_cases zero : p.expectation (mass g) = 0
    · have empty : (p.score g).total = 0 := by
        apply NNRat.ext
        rw [FinitePMF.score_total, ← FiniteMeasure.expectation_coe_integral]
        exact zero
      have h := (p.score g).expectation_of_total_zero empty f
      rw [FinitePMF.score, FiniteMeasure.expectation_reweight] at h
      rw [zero, Rat.mul_zero]
      exact h
    · exact (Rat.div_mul_cancel zero).symm
  unfold residual
  rw [FinitePMF.expectation_sub, FinitePMF.expectation_scale, eq]
  grind

theorem le_iff (y : Rat) {p : FinitePMF Ω} (positive : 0 < p.expectation (mass g)) :
    y ≤ conditional f g p ↔ 0 ≤ p.expectation (residual f g y) := by
  rw [residual_eq, Rat.le_iff_sub_nonneg y]
  exact ⟨fun h => Rat.mul_nonneg h (Rat.le_of_lt positive),
    fun h => Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul]; exact h) positive⟩

theorem ge_iff (y : Rat) {p : FinitePMF Ω} (positive : 0 < p.expectation (mass g)) :
    conditional f g p ≤ y ↔ p.expectation (residual f g y) ≤ 0 := by
  rw [residual_eq]
  constructor
  · intro h
    simpa only [Rat.zero_mul] using Rat.mul_le_mul_of_nonneg_right
      (show conditional f g p - y ≤ 0 by grind) (Rat.le_of_lt positive)
  · intro h
    have le := Rat.le_of_mul_le_mul_right
      (show (conditional f g p - y) * p.expectation (mass g) ≤ 0 * p.expectation (mass g) by
        rw [Rat.zero_mul]
        exact h) positive
    grind

theorem mix_with_evidence {p q : FinitePMF Ω} (convex : FinitePMF.Convex M)
    (hp : WithEvidence M g p) (hq : WithEvidence M g q) (t : Rat) (lo : 0 ≤ t) (hi : t ≤ 1) :
    WithEvidence M g (p.mix q t lo hi) := by
  refine ⟨convex hp.1 hq.1 t lo hi, ?_⟩
  rw [FinitePMF.expectation_mix]
  have one : 0 ≤ 1-t := by grind
  have a := Rat.mul_nonneg lo (Rat.le_of_lt hp.2)
  have b := Rat.mul_nonneg one (Rat.le_of_lt hq.2)
  by_cases zero : t = 0
  · rw [zero]
    have := hq.2
    grind
  · have := Rat.mul_pos (show 0 < t by grind) hp.2
    grind

@[trust_claim] def attain (y : Rat) (lo : b.lo ≤ y) (hi : y ≤ b.hi) :
    {p // WithEvidence M g p ∧ conditional f g p = y} :=
  if eq : b.lo = y then ⟨b.lower, b.lower_ok, eq⟩ else
    let h := residual f g y
    have neg : b.lower.expectation h < 0 := by
      have ne : ¬0 ≤ b.lower.expectation h := fun ge =>
        eq (Rat.le_antisymm lo ((le_iff y b.lower_ok.2).mpr ge))
      exact Rat.not_le.mp ne
    have pos : 0 ≤ b.upper.expectation h := (le_iff y b.upper_ok.2).mp hi
    have lt : b.lower.expectation h < b.upper.expectation h := by grind
    let t := b.upper.expectation h / (b.upper.expectation h - b.lower.expectation h)
    have bounds := FinitePMF.Polytope.weight_bounds (Rat.le_of_lt neg) pos lt
    let p := b.lower.mix b.upper t bounds.1 bounds.2
    have ok : WithEvidence M g p := mix_with_evidence b.convex b.lower_ok b.upper_ok _ _ _
    have hit : p.expectation h = 0 := by
      have nz : b.upper.expectation h - b.lower.expectation h ≠ 0 := by grind
      have eqt : t * (b.upper.expectation h - b.lower.expectation h) =
          b.upper.expectation h := Rat.div_mul_cancel nz
      unfold p
      rw [FinitePMF.expectation_mix]
      grind
    have eq : conditional f g p = y := by
      apply Rat.le_antisymm
      · apply (ge_iff y ok.2).mpr
        unfold h at hit
        rw [hit]
        exact Rat.le_refl
      · apply (le_iff y ok.2).mpr
        unfold h at hit
        rw [hit]
        exact Rat.le_refl
    ⟨p, ok, eq⟩

def attainCenter : {p // WithEvidence M g p ∧ conditional f g p = b.center} :=
  have ordered := b.ordered
  b.attain b.center (by unfold center; grind) (by unfold center; grind)

end Bounds

namespace Recovery

structure Extrema {α : Type} (score : α → Rat) (xs : List α) where
  least : α
  greatest : α
  least_mem : least ∈ xs
  greatest_mem : greatest ∈ xs
  bounds : ∀ x ∈ xs, score least ≤ score x ∧ score x ≤ score greatest

def extrema {α : Type} (score : α → Rat) :
    (x : α) → (xs : List α) → Extrema score (x :: xs)
  | x, [] => ⟨x, x, List.mem_cons_self, List.mem_cons_self, by
      intro y hy
      simp at hy
      subst y
      exact ⟨Rat.le_refl, Rat.le_refl⟩⟩
  | x, y :: xs =>
    let t := extrema score y xs
    ⟨if score x ≤ score t.least then x else t.least,
     if score t.greatest ≤ score x then x else t.greatest,
     by split <;> first | exact List.mem_cons_self | exact List.mem_cons_of_mem x t.least_mem,
     by split <;> first | exact List.mem_cons_self | exact List.mem_cons_of_mem x t.greatest_mem,
     by
       intro z hz
       rcases List.mem_cons.mp hz with rfl | hz
       · split <;> split <;> grind
       · have := t.bounds z hz
         split <;> split <;> grind⟩

variable (P : FinitePMF.Polytope M) (f : Ω → Rat) (g : Ω → NNRat)

def candidates := P.points.filter fun p => decide (0 < p.expectation (mass g))

theorem mem_candidates {p : FinitePMF Ω} :
    p ∈ candidates P g ↔ p ∈ P.points ∧ 0 < p.expectation (mass g) := by
  simp [candidates]

theorem candidate_ok {p : FinitePMF Ω} (hp : p ∈ candidates P g) : WithEvidence M g p :=
  let ok := (mem_candidates P g).mp hp
  ⟨P.sound p ok.1, ok.2⟩

theorem no_evidence (empty : candidates P g = []) : ¬ ∃ p, WithEvidence M g p := by
  rintro ⟨p, hp, pos⟩
  have closed := P.complete (fun x => 0 - mass g x) (by
    intro q hq
    rw [FinitePMF.expectation_sub, FinitePMF.expectation_zero]
    have h : ¬ 0 < q.expectation (mass g) := by
      intro positive
      have := (mem_candidates P g).mpr ⟨hq, positive⟩
      rw [empty] at this
      exact List.not_mem_nil this
    grind) p hp
  rw [FinitePMF.expectation_sub, FinitePMF.expectation_zero] at closed
  grind

theorem lower_bound (t : Rat)
    (ok : ∀ p ∈ candidates P g, t ≤ conditional f g p) (p : FinitePMF Ω)
    (hp : WithEvidence M g p) : t ≤ conditional f g p := by
  apply (Bounds.le_iff t hp.2).mpr
  apply P.complete _ _ _ hp.1
  intro q hq
  by_cases pos : 0 < q.expectation (mass g)
  · exact (Bounds.le_iff t pos).mp (ok q ((mem_candidates P g).mpr ⟨hq, pos⟩))
  · have zero := Rat.le_antisymm (Rat.not_lt.mp pos) (q.expectation_nonneg g)
    rw [Bounds.residual_eq, zero, Rat.mul_zero]
    exact Rat.le_refl

theorem upper_bound (t : Rat)
    (ok : ∀ p ∈ candidates P g, conditional f g p ≤ t) (p : FinitePMF Ω)
    (hp : WithEvidence M g p) : conditional f g p ≤ t := by
  apply (Bounds.ge_iff t hp.2).mpr
  have ge := P.complete (fun x => 0 - Bounds.residual f g t x) (by
    intro q hq
    rw [FinitePMF.expectation_sub, FinitePMF.expectation_zero]
    apply (Rat.le_iff_sub_nonneg _ _).mp
    by_cases pos : 0 < q.expectation (mass g)
    · exact (Bounds.ge_iff t pos).mp (ok q ((mem_candidates P g).mpr ⟨hq, pos⟩))
    · have zero := Rat.le_antisymm (Rat.not_lt.mp pos) (q.expectation_nonneg g)
      rw [Bounds.residual_eq, zero, Rat.mul_zero]
      exact Rat.le_refl) p hp.1
  rw [FinitePMF.expectation_sub, FinitePMF.expectation_zero] at ge
  exact (Rat.le_iff_sub_nonneg _ _).mpr ge

@[trust_claim] def solve : Recovery M f g :=
  match h : P.points with
  | [] => .infeasible (P.empty_iff.mp h)
  | p :: ps =>
    match live : candidates P g with
    | [] => .noEvidence p (P.sound p (by rw [h]; exact List.mem_cons_self)) (no_evidence P g live)
    | x :: xs =>
      let ends : Extrema (conditional f g) (candidates P g) := live.symm ▸ extrema (conditional f g) x xs
      .interval ⟨ends.least, ends.greatest, candidate_ok P g ends.least_mem,
        candidate_ok P g ends.greatest_mem, P.convex, fun q hq =>
          ⟨lower_bound P f g _ (fun y hy => (ends.bounds y hy).1) q hq,
           upper_bound P f g _ (fun y hy => (ends.bounds y hy).2) q hq⟩⟩

end Recovery

end RePPL.Inference.Observables
