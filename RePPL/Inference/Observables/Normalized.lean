module

public import RePPL.Inference.Observables.Conditional
public import RePPL.Inference.Observables.Paired
public import RePPL.Inference.Observables.Prediction
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables

open Probability.Discrete Probability.Linear.Rational RePPL.Inference.Core

variable {Ω ι : Type} {n k m : Nat}

theorem Experiment.ratio_possible_iff {e : Experiment Ω ι} {f : Ω → Rat} {g : Ω → NNRat}
    (decision : e.RatioDecision f g) :
    decision.possible = true ↔ ∀ p q, e.live g p → e.live g q →
      e.data p = e.data q → ratio f g p = ratio f g q := by
  cases decision with
  | identified a =>
    obtain ⟨_, read, rfl, ok, _⟩ := a.holds
    refine iff_of_true rfl ?_
    intro p q hp hq eq
    have l : read (e.data p) = some (ratio f g p) := ok _ hp
    have r : read (e.data q) = some (ratio f g q) := ok _ hq
    rw [eq, r] at l
    exact Option.some.inj l.symm
  | refuted c =>
    exact iff_of_false Bool.false_ne_true fun h =>
      c.incompatible _ rfl (congrArg some (h _ _ c.left_ok c.right_ok c.same))

abbrev RatioProgram (ι : Type) (k m : Nat) := List (Fin k) → Fin m → Ratio ι

def RatioProgram.run (program : RatioProgram ι k m) (data : ι → Rat)
    (word : List (Fin k)) (j : Fin m) : Option Rat :=
  (program word j).eval data

@[implicit_reducible] def RatioProgram.delivery (ι : Type) (k m : Nat) :
    Request.Interface ((ι → Rat) → List (Fin k) → Fin m → Option Rat) :=
  ⟨RatioProgram ι k m, fun program read => program.run = read⟩

namespace Dynamics

variable (d : Dynamics n k m) (e : Experiment (Fin n) ι)

abbrev normalized : Request (FinitePMF (Fin n)) :=
  Request.sections
    (fun p (t : List (Fin k) × Fin m) => 0 < d.mass p.measure t.1)
    (fun p t _ => some (d.mean p.measure t.1 t.2))
    (Algebra.exactLawRequest Request.Interface.unread)
    (Request.Interface.unread (W := List (Fin k) → Fin m → Option Rat))
    (fun f t => f t.1 t.2)

abbrev NormalizedDecision := Request.Identification d.normalized e.data e.admissible
  (RatioProgram.delivery ι k m)

def check (s : Interpolation.Span e.column) (word : List (Fin k)) (j : Fin m) :=
  e.solveRatioWith (d.backward word (d.observe j)).get (d.weights word).get s

theorem live_iff (word : List (Fin k)) (p : FinitePMF (Fin n)) :
    e.live (d.weights word).get p ↔ e.admissible p ∧ 0 < d.mass p.measure word := by
  unfold Experiment.live Experiment.WithEvidence Experiment.mass FinitePMF.expectation
  rw [weights_eq, expect_mass]

theorem ratio_eq (word : List (Fin k)) (j : Fin m) (p : FinitePMF (Fin n)) :
    Experiment.ratio (d.backward word (d.observe j)).get (d.weights word).get p =
      d.mean p.measure word j := by
  unfold Experiment.ratio Experiment.mass FinitePMF.expectation
  rw [weights_eq, expect_mass, backward_eq, expect_fold]
  rfl

variable (s : Interpolation.Span e.column)

theorem check_iff (word : List (Fin k)) (j : Fin m) :
    (d.check e s word j).possible = true ↔
    ∀ p q, e.admissible p → e.admissible q → e.data p = e.data q →
      0 < d.mass p.measure word → 0 < d.mass q.measure word →
        d.mean p.measure word j = d.mean q.measure word j := by
  rw [Experiment.ratio_possible_iff]
  simp only [live_iff, ratio_eq]
  constructor
  · exact fun h p q hp hq eq lp lq => h p q ⟨hp, lp⟩ ⟨hq, lq⟩ eq
  · exact fun h p q hp hq eq => h p q hp.1 hq.1 eq hp.2 hq.2

@[trust_claim] theorem complete (plan : d.paired.Plan)
    (tests : ∀ i, (d.check e s (plan.probes i).word (plan.probes i).output).possible = true) :
    ∀ word j, (d.check e s word j).possible = true := by
  intro word j
  apply (d.check_iff e s word j).mpr
  intro p q hp hq same
  exact d.paired_sufficient plan p.measure q.measure
    (fun i => (d.check_iff e s _ _).mp (tests i) p q hp hq same) word j

def deliver (all : ∀ word j, (d.check e s word j).possible = true) : d.NormalizedDecision e :=
  let program : RatioProgram ι k m := fun w j => ((d.check e s w j).answer (all w j)).exhibit
  .identified ⟨program, e.admissible, program.run, rfl, by
    rintro p ok ⟨w, j⟩ positive
    let a := (d.check e s w j).answer (all w j)
    change Ratio.eval a.exhibit (e.data p) = some (d.mean p.measure w j)
    rw [← d.ratio_eq]
    obtain ⟨_, _, rfl, valid, rfl⟩ := a.holds
    exact valid p ((d.live_iff e w p).mpr ⟨ok, positive⟩), rfl⟩

def reject (word : List (Fin k)) (j : Fin m)
    (failed : (d.check e s word j).possible = false) : d.NormalizedDecision e :=
  let c := (d.check e s word j).conflict failed
  have one := (d.live_iff e word c.left).mp c.left_ok
  have two := (d.live_iff e word c.right).mp c.right_ok
  .refuted ⟨c.left, c.right, one.1, two.1, c.same, by
    intro _ l r
    have same : some (d.mean c.left.measure word j) = some (d.mean c.right.measure word j) :=
      Eq.trans (Eq.symm (l (word, j) one.2)) (r (word, j) two.2)
    rw [← d.ratio_eq, ← d.ratio_eq] at same
    exact c.incompatible _ rfl same⟩

@[trust_claim] def solveNormalized : d.NormalizedDecision e :=
  let plan := d.paired.compile
  let span := e.prepare
  let pass := fun i => (d.check e span (plan.probes i).word (plan.probes i).output).possible
  match h : (List.finRange plan.size).find? fun i => !pass i with
  | none => d.deliver e span (d.complete e span plan (by
      intro i
      have ok : pass i = true := by simpa using List.find?_eq_none.mp h i (List.mem_finRange i)
      exact ok))
  | some i =>
    have failed : pass i = false := by
      simpa using List.find?_some (p := fun i => !pass i) h
    d.reject e span (plan.probes i).word (plan.probes i).output failed

theorem incompatible (c : d.normalized.Conflict e.data e.admissible) :
    d.paired.future (pairLaw c.left.measure c.right.measure) ≠ d.paired.future 0 := by
  intro same
  let answer := fun w j => if 0 < d.mass c.left.measure w then some (d.mean c.left.measure w j)
    else some (d.mean c.right.measure w j)
  apply c.incompatible answer
  · intro t positive
    exact ite_eq_left positive
  · rintro ⟨w, j⟩ pos
    change answer w j = some (d.mean c.right.measure w j)
    unfold answer
    split
    next h =>
      have eq := (d.paired_zero c.left.measure c.right.measure w j).mp
        (by rw [same, zero_future]) h pos
      rw [eq]
    next => rfl

@[trust_claim] def counterexample (c : d.normalized.Conflict e.data e.admissible) :
    {t : d.paired.Probe // 0 < d.mass c.left.measure t.word ∧
      0 < d.mass c.right.measure t.word ∧
      d.mean c.left.measure t.word t.output ≠ d.mean c.right.measure t.word t.output} :=
  let p := d.paired.compile
  let pick := p.distinguish _ _ (d.incompatible e c)
  let t := p.probes pick.val
  have diff := pick.property
  have ne : ¬(0 < d.mass c.left.measure t.word → 0 < d.mass c.right.measure t.word →
      d.mean c.left.measure t.word t.output = d.mean c.right.measure t.word t.output) := by
    intro h
    apply diff
    rw [zero_future]
    exact (d.paired_zero _ _ _ _).mpr h
  ⟨t, by
    have one : 0 < d.mass c.left.measure t.word :=
      Decidable.byContradiction fun h => ne fun hl => False.elim (h hl)
    have two : 0 < d.mass c.right.measure t.word :=
      Decidable.byContradiction fun h => ne fun _ hr => False.elim (h hr)
    exact ⟨one, two, fun h => ne fun _ _ => h⟩⟩

end Dynamics

end RePPL.Inference.Observables
