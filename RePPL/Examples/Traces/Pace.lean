import RePPL.Examples.Traces.Facts
import RePPL.Distributions.Gamma.Realizer

/-! The pace module of the traces model (previous type, goal, what is known →
next type). Before each step an agent decides what kind of step comes next:

    0 call       it writes a program and runs it
    1 narrate    it writes prose that no fact grounds
    2 report     it writes prose about something it knows
    3 conclude   it stops

The types form a Markov chain whose transition from a type also depends on
whether what is known meets the goal, met(goal, facts) (`Facts`). A step is its
actions and the output its program printed, empty after prose, and what is
known before a step is what the outputs of the steps before it establish. The
goal is given here. `Session` infers it with the listener. Each
row of transition weights is a Dirichlet(1) draw: a Gamma(1, 1)
lane per type, which the categorical normalizes. A conclusion ends a turn and
writes nothing, and the first step of every turn, the session's first included,
draws from conclude's row.

A step's type is hidden, and the step's text is its emission (`emission`). The
type fixes the step's first rule, so the walk starts from the stack the rule
opens: `Command More` for a call, `Prose` for a narration or a report. A
conclusion writes nothing. Here a narration and a report score a text step
alike, so the likelihood sees only their sum, and the chain's rows alone tell
them apart. `Session` gives a report its emission through content and the
speaker.

`pace` is the chain as a Church program. `forward` sums out every type by the
forward algorithm, one right fold over the steps, so a session's likelihood is
exact. Steps are listed newest first, as everywhere in these examples, and a
`for` loop runs first element first, so `pace` walks the reversed list. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch Distributions

/-- Each lane's code. -/
def typeCode : Fin 4 → Nat := fun lane => lane.val
def rowCode : Fin 8 → Nat := fun lane => lane.val

/-- The code of each type lane. -/
ch def typeCodes : ℕ^[4] := typeCode

/-- The code of each row lane. -/
ch def rowCodes : ℕ^[8] := rowCode

/-- The row of a previous type and whether the goal is met. -/
ch def rowOf (previous : ℕ) (reached : 𝔹) : ℕ :=
  previous + previous + (if reached then 1 else 0)

/-- The transition weights out of a previous type. -/
ch def transition (rows : (ℝ>0^[4])^[8]) (previous : ℕ) (reached : 𝔹) : ℝ≥0^[4] :=
  ⟨(t : Fin [4]) ↦ ∑ r : Fin [8],
    if rowCodes[r] == rowOf previous reached then toNNReal rows[r][t] else 0⟩

/-- The chance of the next type: its share of the row's weights. -/
ch def step (rows : (ℝ>0^[4])^[8]) (previous : ℕ) (reached : 𝔹) (next : ℕ) : ℝ≥0 :=
  let w := transition rows previous reached
  toNNReal (toReal (∑ t : Fin [4], if typeCodes[t] == next then w[t] else 0) /
    toReal (∑ t : Fin [4], w[t]))

/-- The stack a step type opens. -/
ch def opening (type : ℕ) : List ℕ :=
  if type == 0 then [1, 2] else if type < 3 then [5] else []

/-- A step's score under a type: the walk's likelihood from the stack the type
opens. A conclusion scores one when it writes nothing. -/
ch def emission (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (type : ℕ) (actions : List ℕ) : ℝ≥0 :=
  likelihood symbols (opening type) actions

/-- A list reversed. -/
ch def reverse (items : List (List ℕ × (List (List ℕ) × ℕ))) :
    List (List ℕ × (List (List ℕ) × ℕ)) :=
  foldr (fun (item : List ℕ × (List (List ℕ) × ℕ)) =>
      fun (reversed : List (List ℕ × (List (List ℕ) × ℕ))) =>
        foldr (fun (head : List ℕ × (List (List ℕ) × ℕ)) =>
            fun (rest : List (List ℕ × (List (List ℕ) × ℕ))) => head :: rest)
          [item] reversed)
    ([] : List (List ℕ × (List (List ℕ) × ℕ))) items

/-- The chain over a session's steps toward a goal, each step its actions and
its output, newest first. Returns the last type. -/
ch def pace (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (rows : (ℝ>0^[4])^[8]) (goal : ℕ × ℕ)
    (steps : List (List ℕ × (List (List ℕ) × ℕ))) ⊢ Measure ℕ := do
  let mut type : ℕ := 3
  let mut known : (ℕ × List ℕ) × 𝔹 := unknown
  for item in reverse steps do
    let lane ← prim (Prim.categorical 4 inferInstance false)
      (transition rows type (met goal known))
    score (emission symbols typeCodes[lane] item.1)
    type := typeCodes[lane]
    known := observe known item.2
  return type

/-- The forward algorithm: at each type, the probability of the steps so far
with the last of them of that type, and what their outputs establish. -/
ch def forward (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (rows : (ℝ>0^[4])^[8]) (goal : ℕ × ℕ)
    (steps : List (List ℕ × (List (List ℕ) × ℕ))) : ℝ≥0^[4] :=
  (foldr (fun (item : List ℕ × (List (List ℕ) × ℕ)) => fun (state : ℝ≥0^[4] × ((ℕ × List ℕ) × 𝔹)) =>
      let reached := met goal state.2
      (⟨(t : Fin [4]) ↦
          (∑ s : Fin [4], state.1[s] * step rows typeCodes[s] reached typeCodes[t]) *
            emission symbols typeCodes[t] item.1⟩,
        observe state.2 item.2))
    (⟨(t : Fin [4]) ↦ if typeCodes[t] == 3 then (1 : ℝ≥0) else 0⟩, unknown) steps).1

/-- A session's likelihood, with every type summed out. -/
ch def session (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (rows : (ℝ>0^[4])^[8]) (goal : ℕ × ℕ)
    (steps : List (List ℕ × (List (List ℕ) × ℕ))) : ℝ≥0 :=
  ∑ t : Fin [4], (forward symbols rows goal steps)[t]

/-- Dirichlet(1) concentration, one per type. -/
ch def concentration : ℝ>0^[4] := ⟨(t : Fin [4]) ↦ 1⟩

/-- One slot per row, for `vmap` to draw over. -/
ch def rowSlots : ℝ^[8] := ⟨(r : Fin [8]) ↦ 0⟩

/-- The rows' prior: Gamma(1, 1) lanes, a Dirichlet(1) row once normalized. -/
ch def rowPrior ⊢ Prob ((ℝ>0^[4])^[8]) :=
  vmap rowSlots fun (slot : ℝ) => vmap concentration fun (α : ℝ>0) => Gamma.gamma α 1

/-- The symbol vectors and the transition rows given a session toward a
goal. -/
ch def paced (goal : ℕ × ℕ) (steps : List (List ℕ × (List (List ℕ) × ℕ))) ⊢
    Measure (((ℝ^[2])^[21] × (ℝ^[2])^[6]) × (ℝ>0^[4])^[8]) := do
  let symbols ← prior
  let rows ← rowPrior
  let last ← pace symbols rows goal steps
  return (symbols, rows)

end RePPL.Examples.Traces
