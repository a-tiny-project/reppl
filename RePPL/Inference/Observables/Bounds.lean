module

public import RePPL.Inference.Observables.Recovery
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables

open Probability.Discrete RePPL.Inference.Core

variable {Ω ι : Type}

structure Band (ι : Type) where
  lower : ι → Rat
  upper : ι → Rat

def Band.Contains (b : Band ι) (d : ι → Rat) : Prop :=
  ∀ i, b.lower i ≤ d i ∧ d i ≤ b.upper i

def Band.exact (d : ι → Rat) : Band ι := ⟨d, d⟩

theorem Band.exact_iff (d v : ι → Rat) : (Band.exact d).Contains v ↔ v = d := by
  constructor
  · intro h
    exact funext fun i => Rat.le_antisymm (h i).2 (h i).1
  · rintro rfl i
    exact ⟨Rat.le_refl, Rat.le_refl⟩

namespace Experiment

variable (e : Experiment Ω ι)

def simplex : FinitePMF.Polytope e.admissible where
  points := e.states.map FinitePMF.dirac
  convex := fun hp hq => e.admits_mix hp hq
  sound := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact e.admits_dirac hx
  complete := by
    rintro f ge _ ⟨p, eq⟩
    rw [← eq.expectation_eq, FinitePMF.expectation_map]
    apply p.expectation_nonneg_of_forall
    intro i
    have h := ge _ (List.mem_map.mpr ⟨_, e.states.get_mem i, rfl⟩)
    rwa [FinitePMF.expectation_dirac] at h

def matchesBand (b : Band ι) (p : FinitePMF Ω) := e.admissible p ∧ b.Contains (e.data p)

@[trust_claim] def restrict (b : Band ι) : FinitePMF.Polytope (e.matchesBand b) :=
  let lo := fun i x => e.observe i x - b.lower i
  let hi := fun i x => b.upper i - e.observe i x
  let constraints := e.labels.flatMap fun i => [lo i, hi i]
  (e.simplex.clipAll constraints).reindex fun p => by
    unfold matchesBand
    apply and_congr_right
    intro _
    have low (i : ι) : 0 ≤ p.expectation (lo i) ↔ b.lower i ≤ e.data p i := by
      unfold lo data
      rw [FinitePMF.expectation_sub, FinitePMF.expectation_constant, ← Rat.le_iff_sub_nonneg]
    have high (i : ι) : 0 ≤ p.expectation (hi i) ↔ e.data p i ≤ b.upper i := by
      unfold hi data
      rw [FinitePMF.expectation_sub, FinitePMF.expectation_constant, ← Rat.le_iff_sub_nonneg]
    simp only [constraints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h i
      exact ⟨(low i).mp (h _ ⟨i, e.complete i, .inl rfl⟩),
        (high i).mp (h _ ⟨i, e.complete i, .inr rfl⟩)⟩
    · rintro h _ ⟨i, _, rfl | rfl⟩
      · exact (low i).mpr (h i).1
      · exact (high i).mpr (h i).2

def compatible (read : ι → Rat) (p : FinitePMF Ω) := e.admissible p ∧ e.data p = read

@[trust_claim] def fiber (read : ι → Rat) : FinitePMF.Polytope (e.compatible read) :=
  (e.restrict (.exact read)).reindex fun _ =>
    and_congr_right fun _ => Band.exact_iff _ _

end Experiment

inductive Region where
  | infeasible
  | noEvidence
  | interval (lo hi : Rat)
  deriving Repr, DecidableEq

def Region.Contains : Region → Rat → Prop
  | .interval a b, y => a ≤ y ∧ y ≤ b
  | _, _ => False

def Region.Ordered : Region → Prop
  | .interval a b => a ≤ b
  | _ => True

variable {M : FinitePMF Ω → Prop} {f : Ω → Rat} {g : Ω → NNRat}

def Recovery.region : Recovery M f g → Region
  | .infeasible _ => .infeasible
  | .noEvidence .. => .noEvidence
  | .interval b => .interval b.lo b.hi

@[trust_claim] theorem Recovery.sharp (r : Recovery M f g) (y : Rat) :
    r.region.Contains y ↔
      ∃ p, Experiment.WithEvidence M g p ∧ Experiment.conditional f g p = y := by
  cases r with
  | infeasible h => exact iff_of_false id fun ⟨p, hp, _⟩ => h ⟨p, hp.1⟩
  | noEvidence _ _ h => exact iff_of_false id fun ⟨p, hp, _⟩ => h ⟨p, hp⟩
  | interval b =>
    constructor
    · intro hit
      let p := b.attain y hit.1 hit.2
      exact ⟨p.val, p.property⟩
    · rintro ⟨p, hp, rfl⟩
      exact b.valid p hp

namespace Experiment

variable (e : Experiment Ω ι) (f : Ω → Rat) (g : Ω → NNRat) (read : ι → Rat)

@[trust_claim] def recover : Recovery (e.compatible read) f g :=
  Recovery.solve (e.fiber read) f g

abbrev regionRequest : Request (ι → Rat) :=
  Request.request (⟨Region, Eq⟩ : Request.Interface Region) fun data r =>
    r.Ordered ∧ (r = .infeasible ↔ ¬ ∃ p, e.compatible data p) ∧
    ∀ y, r.Contains y ↔ identifiedSet e.data (conditional f g) (e.live g) data y

@[trust_claim] def regionAnswer :
    Answer (Answer.identitySubject (ι → Rat)) (e.regionRequest f g) read :=
  let r := e.recover f g read
  ⟨r.region, read, r.region, rfl, by
    refine ⟨?_, ?_, ?_⟩
    · cases r with
      | interval b => exact b.ordered
      | _ => exact trivial
    · cases r with
      | infeasible h => exact iff_of_true rfl h
      | noEvidence p ok _ => exact iff_of_false (by intro h; cases h) fun h => h ⟨p, ok⟩
      | interval b =>
        exact iff_of_false (by intro h; cases h) fun h => h ⟨b.lower, b.lower_ok.1⟩
    · intro y
      rw [r.sharp]
      constructor
      · rintro ⟨p, ⟨⟨ok, eq⟩, pos⟩, hit⟩
        exact ⟨p, ⟨ok, pos⟩, eq, hit⟩
      · rintro ⟨p, ⟨ok, pos⟩, eq, hit⟩
        exact ⟨p, ⟨⟨ok, eq⟩, pos⟩, hit⟩, rfl⟩

@[trust_claim] theorem exact_iff (b : Bounds (e.compatible read) f g) (y : Rat) :
    Request.Sat ((ratioTarget (weighted f g) g).onData e.data (e.live g)) read (some y) ↔
      b.lo = y ∧ b.hi = y := by
  rw [Request.sat_onData]
  constructor
  · intro h
    have ok : ∀ p, WithEvidence (e.compatible read) g p → conditional f g p = y := by
      intro p hp
      exact Option.some.inj (Eq.symm (h p ⟨hp.1.1, hp.2⟩ hp.1.2))
    exact ⟨ok _ b.lower_ok, ok _ b.upper_ok⟩
  · intro h p hp eq
    have span : b.lo ≤ conditional f g p ∧ conditional f g p ≤ b.hi :=
      b.valid p ⟨⟨hp.1, eq⟩, hp.2⟩
    rw [h.1, h.2] at span
    exact congrArg some (Rat.le_antisymm span.1 span.2)

end Experiment

end RePPL.Inference.Observables
