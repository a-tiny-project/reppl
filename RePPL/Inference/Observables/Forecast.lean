module

public import RePPL.Inference.Observables.Bounds
public import RePPL.Inference.Observables.Paired
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables.Dynamics

open Probability.Discrete Probability.Linear.Rational

variable {n k m : Nat} (d : Dynamics n k m) {M : FinitePMF (Fin n) → Prop}
  (P : FinitePMF.Polytope M) (word : List (Fin k)) (j : Fin m)

def response : Table n Rat × Table n NNRat :=
  let z := d.weights word
  let v := d.backward word (d.observe j)
  (tabulate fun x => v.get x / (z.get x : Rat), z)

theorem response_mass :
    Experiment.mass (d.response word j).2.get = d.massTest word :=
  d.weights_eq word

theorem response_weighted :
    Experiment.weighted (d.response word j).1.get (d.response word j).2.get =
      d.test word j := by
  funext x
  have h := d.mean_mul (.dirac x) word j
  unfold mean at h
  rw [← expect_mass, ← expect_test, FiniteMeasure.expectation_dirac,
    FiniteMeasure.expectation_dirac] at h
  unfold Experiment.weighted
  rw [response_mass]
  simp only [response, tabulate_eq, backward_eq]
  rw [congrFun (d.weights_eq word) x, Rat.mul_comm]
  exact h

@[trust_claim] def recover :
    Recovery M (d.response word j).1.get (d.response word j).2.get :=
  let r := d.response word j
  Recovery.solve P r.1.get r.2.get

@[trust_claim] theorem recover_sharp (y : Rat) :
    (d.recover P word j).region.Contains y ↔
      ∃ p, M p ∧ 0 < d.mass p.measure word ∧ d.mean p.measure word j = y := by
  rw [Recovery.sharp]
  simp only [Experiment.WithEvidence, Experiment.conditional, Experiment.ratio,
    response_weighted, response_mass, FinitePMF.expectation, expect_mass, expect_test,
    mean, and_assoc]

end RePPL.Inference.Observables.Dynamics
