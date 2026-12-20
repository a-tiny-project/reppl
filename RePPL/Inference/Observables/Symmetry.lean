module

public import RePPL.Inference.Observables.Certificate
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables.Experiment

open Probability.Discrete Probability.Linear.Rational

variable {Ω ι : Type} (e : Experiment Ω ι)

abbrev Marked := Fin e.states.length × Bool

def signed (f : Ω → Rat) (x : e.Marked) : Rat :=
  let y := f (e.states.get x.1)
  if x.2 then y else 0 - y

def lifted (g : Ω → NNRat) (x : e.Marked) : NNRat := g (e.states.get x.1)

def symmetric : Experiment e.Marked (Option ι) where
  states := (List.finRange e.states.length).flatMap fun i => [(i, true), (i, false)]
  labels := none :: e.labels.map some
  complete := by
    rintro (_ | i)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, e.complete i, rfl⟩)
  observe i := e.signed fun x => withOne (fun j => e.observe j x) i

def balanced (p : FinitePMF e.Marked) := e.symmetric.data p = fun _ => 0

theorem admits_signed (p : FinitePMF e.Marked) : e.symmetric.admissible p := by
  apply e.symmetric.admissible_of_all _ p
  rintro ⟨i, b⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, by cases b <;> simp⟩

theorem symmetric_live (g : Ω → NNRat) (live : ∃ x ∈ e.states, 0 < mass g x) :
    ∃ p, WithEvidence (e.symmetric.compatible (fun _ => 0)) (e.lifted g) p := by
  obtain ⟨x, hx, h⟩ := live
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  let p : FinitePMF e.Marked := (FinitePMF.dirac (i, true)).midpoint (.dirac (i, false))
  refine ⟨p, ⟨e.admits_signed p, ?_⟩, ?_⟩
  · funext j
    simp only [p, data, symmetric, FinitePMF.expectation_midpoint, FinitePMF.expectation_dirac,
      signed, ↓reduceIte, Bool.false_eq_true]
    grind
  · simp only [p, FinitePMF.expectation_midpoint, FinitePMF.expectation_dirac, mass, lifted]
    unfold mass at h
    grind

def side (b : Bool) (x : e.Marked) : NNRat := if x.2 = b then 1 else 0

variable {e} {p : FinitePMF e.Marked}

namespace balanced

variable (h : e.balanced p)
include h

theorem half (b : Bool) : p.expectation (mass (e.side b)) = 1/2 := by
  have zero : p.expectation (e.signed (fun _ => 1)) = 0 := congrFun h none
  have one := p.expectation_one
  have plus : p.expectation (fun _ => 1) = p.expectation (mass (e.side true)) +
      p.expectation (mass (e.side false)) := by
    rw [← FinitePMF.expectation_add]
    apply p.expectation_congr
    rintro ⟨i, v⟩
    cases v <;> simp [mass, side, NNRat.val_one, NNRat.val_zero] <;> grind
  have minus : p.expectation (e.signed (fun _ => 1)) = p.expectation (mass (e.side true)) -
      p.expectation (mass (e.side false)) := by
    rw [← FinitePMF.expectation_sub]
    apply p.expectation_congr
    rintro ⟨i, v⟩
    cases v <;> simp [signed, mass, side, NNRat.val_one, NNRat.val_zero] <;> grind
  cases b <;> grind

theorem side_live (b : Bool) : (p.score (e.side b)).total ≠ 0 :=
  e.symmetric.live_total _ ⟨e.admits_signed p, by rw [h.half]; decide +kernel⟩

def subpopulation (b : Bool) : FinitePMF Ω :=
  (FinitePMF.normalize (p.score (e.side b)) (h.side_live b)).map (fun x => e.states.get x.1)

theorem admissible (b : Bool) : e.admissible (h.subpopulation b) :=
  ⟨(FinitePMF.normalize (p.score (e.side b)) (h.side_live b)).map Prod.fst,
    FinitePMF.map_comp _ _ _⟩

theorem mean (b : Bool) (f : Ω → Rat) :
    (h.subpopulation b).expectation f =
      2 * p.expectation (fun x => mass (e.side b) x * f (e.states.get x.1)) := by
  rw [subpopulation, FinitePMF.expectation_map, FinitePMF.expectation_posterior]
  change _ / p.expectation (mass (e.side b)) = _
  rw [h.half, Rat.div_def]
  unfold mass
  rw [Rat.mul_comm, show ((1/2 : Rat)⁻¹) = 2 by decide +kernel]

theorem difference (f : Ω → Rat) :
    (h.subpopulation true).expectation f - (h.subpopulation false).expectation f =
      2 * p.expectation (e.signed f) := by
  have mul (x y : Rat) : 2*x - 2*y = 2*(x-y) := by grind
  rw [h.mean, h.mean, mul, ← FinitePMF.expectation_sub]
  apply congrArg (fun x : Rat => 2 * x)
  apply p.expectation_congr
  rintro ⟨i,b⟩
  cases b <;> simp [mass, side, signed, NNRat.val_one, NNRat.val_zero] <;> grind

theorem sum (g : Ω → NNRat) :
    (h.subpopulation true).expectation (mass g) + (h.subpopulation false).expectation (mass g) =
      2 * p.expectation (mass (e.lifted g)) := by
  rw [h.mean, h.mean, ← Rat.mul_add, ← FinitePMF.expectation_add]
  apply congrArg (fun x : Rat => 2 * x)
  apply p.expectation_congr
  rintro ⟨i,b⟩
  cases b <;> simp [mass, side, lifted, NNRat.val_one, NNRat.val_zero] <;> grind

@[trust_claim] theorem same :
    e.data (h.subpopulation true) = e.data (h.subpopulation false) := by
  funext i
  have zero : p.expectation (e.signed (e.observe i)) = 0 := congrFun h (some i)
  have gap := h.difference (e.observe i)
  unfold data
  grind

variable {g : Ω → NNRat} (den : e.Solved (mass g))

include den

theorem evidence (b : Bool) :
    (h.subpopulation b).expectation (mass g) = p.expectation (mass (e.lifted g)) := by
  have eq : (h.subpopulation true).expectation (mass g) =
      (h.subpopulation false).expectation (mass g) := by
    rw [← e.predict_eq den (h.admissible true), ← e.predict_eq den (h.admissible false), h.same]
  have both := h.sum g
  cases b <;> grind

theorem live (pos : 0 < p.expectation (mass (e.lifted g))) (b : Bool) :
    e.live g (h.subpopulation b) :=
  ⟨h.admissible b, by rw [h.evidence den]; exact pos⟩

@[trust_claim] theorem conditional_difference (f : Ω → Rat) :
    conditional f g (h.subpopulation true) - conditional f g (h.subpopulation false) =
      2 * conditional (e.signed f) (e.lifted g) p := by
  have eq : weighted (e.signed f) (e.lifted g) = e.signed (weighted f g) := by
    funext x
    rcases x with ⟨i,b⟩
    cases b <;> simp [weighted, signed, mass, lifted] <;> grind
  unfold conditional ratio
  rw [h.evidence den true, h.evidence den false, eq, Rat.div_def, Rat.div_def, Rat.div_def]
  have gap := h.difference (weighted f g)
  grind

end balanced

end RePPL.Inference.Observables.Experiment
