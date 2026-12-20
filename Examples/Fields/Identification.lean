module

public import RePPL.Inference.Observables.Bounds

@[expose] public section

set_option autoImplicit false

namespace Examples.Fields.Identification

open Probability.Discrete RePPL.Inference.Observables

abbrev Response := Bool × Bool

def states : List Response := [(false, false), (false, true), (true, false), (true, true)]

def occupied (x : Response) : Rat := if x.1 then 1 else 0

def multiple (x : Response) : Rat := if x.2 then 1 else 0

def both (x : Response) : Rat := occupied x * multiple x

def likelihood (x : Response) : NNRat :=
  if x.1 then ⟨3/4, by decide +kernel⟩ else ⟨1/4, by decide +kernel⟩

def marginals := Experiment.ofList states [occupied, multiple]

def recovery := marginals.recover multiple likelihood (fun _ => 1/2)

theorem bounds : recovery.region = .interval (1/4) (3/4) := by decide +kernel

theorem sharp (q : Rat) :
    1/4 ≤ q ∧ q ≤ 3/4 ↔
      ∃ law, Experiment.WithEvidence (marginals.compatible (fun _ => 1/2)) likelihood law ∧
        Experiment.conditional multiple likelihood law = q := by
  have claim := recovery.sharp q
  rw [bounds] at claim
  exact claim

def paired := Experiment.ofList states [occupied, multiple, both]

theorem posterior (law : FinitePMF Response)
    (atSensor : law.expectation occupied = 1/2) (atQuery : law.expectation multiple = 1/2) :
    Experiment.conditional multiple likelihood law = 1/4 + law.expectation both := by
  have weight : Experiment.mass likelihood = fun x => 1/4 + 1/2 * occupied x := by
    funext ⟨a, b⟩
    cases a <;> cases b <;> decide +kernel
  have joint : Experiment.weighted multiple likelihood =
      fun x => 1/4 * multiple x + 1/2 * both x := by
    funext ⟨a, b⟩
    cases a <;> cases b <;> decide +kernel
  rw [Experiment.conditional, Experiment.ratio, joint, weight,
    law.expectation_add (fun x => 1/4 * multiple x) (fun x => 1/2 * both x),
    law.expectation_add (fun _ => 1/4) (fun x => 1/2 * occupied x),
    law.expectation_constant, law.expectation_scale (1/4) multiple,
    law.expectation_scale (1/2) both, law.expectation_scale (1/2) occupied,
    atSensor, atQuery, Rat.div_def]
  rw [show (1/4 + 1/2 * (1/2) : Rat)⁻¹ = 2 by decide +kernel]
  grind

def identified := (paired.condition multiple likelihood).answer (by decide +kernel)

def estimate (joint : Rat) : Option Rat :=
  Ratio.eval identified.exhibit (fun i => if i.val = 2 then joint else 1/2)

end Examples.Fields.Identification
