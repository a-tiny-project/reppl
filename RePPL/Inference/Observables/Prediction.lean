module

public import RePPL.Inference.Observables.Dynamics
public import RePPL.Inference.Observables.Identification
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables

open Probability.Discrete Probability.Linear.Rational RePPL.Inference.Core

variable {n k m r : Nat} {ι : Type}

structure Predictor (ι : Type) (r k m : Nat) where
  formulas : Fin r → Affine ι
  machine : Recurrence r k m

namespace Predictor

variable (a : Predictor ι r k m)

def initial (data : ι → Rat) : Vector r := fun i => predict (a.formulas i) data

def run (data : ι → Rat) := a.machine.predict (a.initial data)

@[implicit_reducible] def delivery (ι : Type) (r k m : Nat) :
    Request.Interface ((ι → Rat) → List (Fin k) → Vector m) :=
  ⟨Predictor ι r k m, fun a f => a.run = f⟩

end Predictor

namespace Dynamics.Plan

variable {d : Dynamics n k m} (p : d.Plan) (e : Experiment (Fin n) ι)

abbrev target (d : Dynamics n k m) := d.query.pullback FinitePMF.measure

abbrev Decision := Request.Identification (target d) e.data e.admissible
  (Predictor.delivery ι p.size k m)

theorem probe_eq (μ : Law n) (i : Fin p.size) :
    p.initial μ i = d.future μ (p.probes i).word (p.probes i).output := by
  rw [← p.extract_future]
  rfl

@[trust_claim] def solve : p.Decision e :=
  let span := e.prepare
  let trials := tabulate fun i =>
    (⟨i, e.solveWith span (p.probes i).value⟩ : Σ j, e.Decision (p.probes j).value)
  have index (i : Fin p.size) : (trials.get i).1 = i := by simp only [trials, tabulate_eq]
  let get (i : Fin p.size) : e.Decision (p.probes i).value := (index i) ▸ (trials.get i).2
  match h : (List.finRange p.size).find? fun i => !(get i).possible with
  | none =>
    have all : ∀ i, (get i).possible = true := by
      intro i
      simpa using List.find?_eq_none.mp h i (List.mem_finRange i)
    let a : Predictor ι p.size k m :=
      ⟨(tabulate fun i => ((get i).answer (all i)).exhibit).get, p.machine⟩
    .identified ⟨a, e.admissible, a.run, rfl, by
      intro μ ok
      have init : a.initial (e.data μ) = p.initial μ.measure := by
        funext i
        simp only [Predictor.initial, a, tabulate_eq]
        exact e.predict_eq _ ok
      exact (congrArg p.machine.predict init).trans (p.correct _), rfl⟩
  | some i =>
    have failed : (get i).possible = false := by
      simpa using List.find?_some (p := fun j => !(get j).possible) h
    let c := (get i).conflict failed
    .refuted ⟨c.left, c.right, c.left_ok, c.right_ok, c.same, by
      intro _ one two
      have same : d.future c.left.measure = d.future c.right.measure := Eq.trans (Eq.symm one) two
      exact e.distinguishes c (congrFun ((p.same_iff _ _).mpr same) i)⟩

@[trust_claim] def distinguish (left right : Law n) (different : d.future left ≠ d.future right) :
    {i : Fin p.size // d.future left (p.probes i).word (p.probes i).output ≠
      d.future right (p.probes i).word (p.probes i).output} :=
  match h : (List.finRange p.size).find? (fun i => decide (p.initial left i ≠ p.initial right i)) with
  | none => False.elim <| different ((p.same_iff left right).mp (by
      funext i
      simpa using List.find?_eq_none.mp h i (List.mem_finRange i)))
  | some i => ⟨i, by
      rw [← p.probe_eq, ← p.probe_eq]
      exact of_decide_eq_true (List.find?_some
        (p := fun j => decide (p.initial left j ≠ p.initial right j)) h)⟩

def counterexample (c : (target d).Conflict e.data e.admissible) :
    {q : d.Probe // d.future c.left.measure q.word q.output ≠
      d.future c.right.measure q.word q.output} :=
  let i := p.distinguish c.left.measure c.right.measure fun h => c.incompatible _ rfl h
  ⟨p.probes i.val, i.property⟩

end Dynamics.Plan

end RePPL.Inference.Observables
