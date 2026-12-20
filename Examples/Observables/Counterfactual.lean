module

public import RePPL.Inference.Observables.Estimation

@[expose] public section

set_option autoImplicit false

namespace Examples.Observables.Counterfactual

open Probability.Discrete RePPL.Inference.Observables RePPL.Inference.Core

abbrev Response := Bool × Bool

inductive Switch where
  | off
  | on
  deriving Repr, DecidableEq

def indicator (b : Bool) : Rat := if b then 1 else 0

def experiment (states : List Response) : Experiment Response Switch where
  states := states
  labels := [.off, .on]
  complete := by intro i; cases i <;> decide
  observe i x := match i with
    | .off => indicator x.1
    | .on => indicator x.2

def unrestricted := experiment [(false, false), (false, true), (true, false), (true, true)]
def monotone := experiment [(false, false), (false, true), (true, true)]

def change (x : Response) := indicator x.2 - indicator x.1
def absent (x : Response) := indicator x.1
def observed (x : Response) : NNRat := if x.2 then 1 else 0

def rates (p q : Rat) : Switch → Rat
  | .off => p
  | .on => q

def effect := unrestricted.solve change
def unknown := unrestricted.condition absent observed
def determined := monotone.condition absent observed

def restricted := determined.answer (by decide +kernel)

def estimate (p q : Rat) : Option Rat :=
  Ratio.eval restricted.exhibit (rates p q)

theorem impossible : ¬ ∃ answer, Request.Sat
    ((Experiment.ratioTarget (Experiment.weighted absent observed) observed).identify
      unrestricted.data (ratioDelivery Switch)) (unrestricted.live observed) answer :=
  (unknown.conflict (by decide +kernel)).refute _

def recover (p q : Rat) := unrestricted.recover absent observed (rates p q)

def range (p q : Rat) : Region :=
  (unrestricted.regionAnswer absent observed (rates p q)).exhibit

def readings : Band Switch := ⟨rates (7/16) (11/16), rates (9/16) (13/16)⟩

def uncertain := unrestricted.recoverBand absent observed readings
def uncertainMonotone := monotone.recoverBand absent observed readings

def best : Option (Rat × Rat) :=
  match uncertain with
  | .interval b => some (b.estimate.exhibit, b.radius)
  | _ => none

end Examples.Observables.Counterfactual
