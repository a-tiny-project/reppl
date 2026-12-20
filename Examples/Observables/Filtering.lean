module

public import RePPL.Inference.Observables.Forecast
public import RePPL.Inference.Observables.Normalized

@[expose] public section

set_option autoImplicit false

namespace Examples.Observables.Filtering

open Probability.Discrete RePPL.Inference.Observables

def relax (i : Fin 3) : FiniteMeasure (Fin 3) :=
  ((FinitePMF.dirac i).midpoint (.dirac 1)).measure

def score (i : Fin 3) : FiniteMeasure (Fin 3) :=
  ⟨[(i, 1 + i.val)]⟩

def outputs (j : Fin 2) (x : Fin 3) : Rat := if j = 0 then 1 else x.val

def prediction : Dynamics 3 1 2 := ⟨fun _ => relax, outputs⟩

def filtering : Dynamics 3 2 2 :=
  ⟨fun a => if a = 0 then relax else score, outputs⟩

def reset : Dynamics 3 2 1 :=
  ⟨fun a x => if a = 0 then ⟨[(1, 1 + x.val * x.val)]⟩ else 0, fun _ x => x.val⟩

def central : FiniteMeasure (Fin 3) := .dirac 1
def spread : FiniteMeasure (Fin 3) := ((FinitePMF.dirac 0).midpoint (.dirac 2)).measure

def means := Experiment.ofList (List.finRange 3) [fun x => (x.val : Rat)]
def moments := Experiment.ofList (List.finRange 3)
  [fun x => (x.val : Rat), fun x => (x.val : Rat) * x.val]

def forecast {n k m : Nat} {d : Dynamics n k m} (p : d.Plan) (μ : Dynamics.Law n)
    (word : List (Fin k)) : List Rat :=
  (p.machine.evaluate (p.initial μ) word).toList

def fromMoments (mean second : Rat) (word : List (Fin 2)) : Option (List Rat) :=
  match filtering.compile.solve moments with
  | .refuted _ => none
  | .identified a =>
    let p : Predictor (Fin 2) filtering.compile.size 2 2 := a.exhibit
    some (p.machine.evaluate (p.initial (fun i => if i = 0 then mean else second)) word).toList

def fromMean (mean : Rat) (word : List (Fin 2)) : Region :=
  (filtering.recover (means.fiber (fun _ => mean)) word 1).region

def disagreement : Option (List (Fin 2) × Fin 2 × Rat × Rat) :=
  match filtering.solveNormalized means with
  | .identified _ => none
  | .refuted c =>
    let t := (filtering.counterexample means c).val
    some (t.word, t.output, filtering.mean c.left.measure t.word t.output,
      filtering.mean c.right.measure t.word t.output)

end Examples.Observables.Filtering
