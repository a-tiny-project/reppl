module

public import Examples.Observables.Counterfactual
public import Examples.Observables.Filtering
public import RePPL.Inference.Observables.Minimax
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.Observables.Minimax

open Probability.Discrete RePPL.Inference.Observables
open Counterfactual Filtering

def both (x : Response) : Rat := if x.1 && x.2 then 1 else 0

def joint := unrestricted.minimax both (fun _ => 1)
  ((unrestricted.solve (Experiment.mass (fun _ => 1))).answer (by decide +kernel))
  ⟨(true,true), by decide +kernel, by decide +kernel⟩

def conditional := unrestricted.minimax absent observed
  ((unrestricted.solve (Experiment.mass observed)).answer (by decide +kernel))
  ⟨(true,true), by decide +kernel, by decide +kernel⟩

def step := filtering.response [0,1] 1

def twoSteps := means.minimax step.1.get step.2.get
  ((means.solve (Experiment.mass step.2.get)).answer (by decide +kernel))
  ⟨1, by decide +kernel, by decide +kernel⟩

def formula : Ratio (Fin 1) := twoSteps.answer.exhibit

theorem formula_eq :
    formula = .divide ⟨[(none, 13/16), (some 0, 23/16)]⟩
      ⟨[(some 0, 1/2), (none, 3/2)]⟩ := by decide +kernel

theorem radius_eq : twoSteps.radius = 1/8 := by decide +kernel

def predictMean (m : Rat) := formula.eval (fun _ => m)

@[trust_claim] theorem forecast {p : FinitePMF (Fin 3)}
    (live : 0 < filtering.mass p.measure [0,1]) :
    ∃ z, predictMean (p.expectation (fun x => x.val)) = some z ∧
      z - 1/8 ≤ filtering.mean p.measure [0,1] 1 ∧
      filtering.mean p.measure [0,1] 1 ≤ z + 1/8 := by
  have ok : means.live step.2.get p := by
    refine ⟨means.admissible_of_all List.mem_finRange p, ?_⟩
    rw [step, Dynamics.response_mass, FinitePMF.expectation, Dynamics.expect_mass]
    exact live
  have eq : means.data p = fun _ => p.expectation (fun x => x.val) := by
    funext i
    have eq : i = 0 := (by decide +kernel : ∀ j : Fin 1, j = 0) i
    rw [eq]
    rfl
  have h := twoSteps.correct ok
  rw [eq] at h
  rw [← radius_eq]
  simp only [predictMean, formula, step, Experiment.conditional, Experiment.ratio,
    Dynamics.response_weighted, Dynamics.response_mass, FinitePMF.expectation,
    Dynamics.expect_mass, Dynamics.expect_test, Dynamics.mean] at h ⊢
  exact h

end Examples.Observables.Minimax
