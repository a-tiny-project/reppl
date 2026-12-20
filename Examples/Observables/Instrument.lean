module

public import RePPL.Inference.Observables.Conditional

@[expose] public section

set_option autoImplicit false

namespace Examples.Observables.Instrument

open Probability.Discrete RePPL.Inference.Observables

abbrev Rule := Bool × Bool

def run (r : Rule) (input : Bool) := if input then r.2 else r.1
def bit (b : Bool) : Rat := if b then 1 else 0

structure Response where
  treatment : Rule
  unencouraged : Rule
  encouraged : Rule
  deriving Repr, DecidableEq

inductive Reading where
  | uptake (z : Bool)
  | outcome (z : Bool)
  deriving Repr, DecidableEq

def observe : Reading → Response → Rat
  | .uptake z, s => bit (run s.treatment z)
  | .outcome z, s =>
    let response := if z then s.encouraged else s.unencouraged
    bit (run response (run s.treatment z))

def complier (s : Response) : NNRat := if s.treatment = (false, true) then 1 else 0
def effect (s : Response) : Rat := bit s.unencouraged.2 - bit s.unencouraged.1

def experiment (treatments : List Rule) (responses : List (Rule × Rule)) :
    Experiment Response Reading where
  states := treatments.flatMap fun d => responses.map fun y => ⟨d, y.1, y.2⟩
  labels := [.uptake false, .uptake true, .outcome false, .outcome true]
  complete := by
    intro i
    cases i with
    | uptake z | outcome z => cases z <;> decide
  observe := observe

def rules : List Rule := [(false, false), (false, true), (true, false), (true, true)]
def monotone := rules.filter fun d => d != (true, false)
def exclusion := rules.map fun r => (r, r)

def design := experiment monotone exclusion
def withDefiers := experiment rules exclusion
def withDirectEffect := experiment monotone (rules.flatMap fun a => rules.map fun b => (a, b))

def localEffect := design.condition effect complier
def populationEffect := design.solve effect

def readings (d₀ d₁ y₀ y₁ : Rat) : Reading → Rat
  | .uptake z => if z then d₁ else d₀
  | .outcome z => if z then y₁ else y₀

def answer := localEffect.answer (by decide +kernel)
def learned : Ratio Reading := answer.exhibit

def difference (label : Bool → Reading) : Affine Reading :=
  ⟨[(some (label true), 1), (some (label false), -1)]⟩

theorem learned_eq :
    learned = .divide (difference Reading.outcome) (difference Reading.uptake) := by
  decide +kernel

theorem predict_difference (label : Bool → Reading) (d : Reading → Rat) :
    predict (difference label) d = d (label true) - d (label false) := by
  change 1 * d (label true) + (-1 * d (label false) + 0) = _
  grind

def estimate (d₀ d₁ y₀ y₁ : Rat) := learned.eval (readings d₀ d₁ y₀ y₁)

theorem wald (d₀ d₁ y₀ y₁ : Rat) :
    estimate d₀ d₁ y₀ y₁ =
      if d₀ < d₁ then some ((y₁ - y₀) / (d₁ - d₀)) else none := by
  unfold estimate
  rw [learned_eq]
  by_cases h : d₀ < d₁
  · have pos : 0 < d₁ - d₀ := by grind
    simp [Ratio.eval, predict_difference, readings, guard, h, pos]
  · have neg : ¬ 0 < d₁ - d₀ := by grind
    simp [Ratio.eval, predict_difference, readings, guard, h, neg]

theorem correct (p : FinitePMF Response) (live : design.live complier p) :
    learned.eval (design.data p) =
      some ((FinitePMF.normalize (p.score complier) (design.live_total complier live)).expectation
        effect) :=
  design.posterior effect complier live answer

def missingPopulationEffect :=
  design.liveConflict effect complier (populationEffect.conflict (by decide +kernel))
    (x := ⟨(false, true), (false, false), (false, false)⟩) (by decide +kernel) (by decide +kernel)

theorem populationImpossible :
    ¬ (Experiment.target effect).Identifiable design.data (design.live complier) :=
  missingPopulationEffect.refute _

def competing (e : Experiment Response Reading) : Option (List Rat × Rat × Rat) :=
  match e.condition effect complier with
  | .identified _ => none
  | .refuted c => some (e.labels.map (e.data c.left),
      Experiment.conditional effect complier c.left, Experiment.conditional effect complier c.right)

end Examples.Observables.Instrument
