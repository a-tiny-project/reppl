import RePPL.Examples.Traces.Pace
import RePPL.Examples.Traces.Copy
import RePPL.Examples.Traces.Listener
import RePPL.Examples.Traces.Content

/-! The session module of the traces model (given items → the agent's steps),
scoring an observed session exactly. A session is its entries in order: the
instructions a person gave, and the agent's steps, each a call with its
output, a narration, a report or a conclusion. The model scores what the agent
wrote and when it stopped, and conditions on everything else:

    p(y₁ … y_T | x; Θ)

Instructions and outputs are given. They enter what is known (`Facts`, which
reads outputs) and the history that copies draw from (`Copy`), and are never
scored. The goal and each step's type are hidden. The goal is none before the
first instruction and moves only at an instruction, through the pragmatic
listener (`Listener`). Before each step the type moves by pace's chain
(`Pace`), conditioned on whether what is known meets the goal. A type whose
emission has no candidates is masked and the row renormalized, as a harness
masks a tool it lacks: a report, while no fact holds.

A step's emission depends on its type:

    call       the walk with copy from `Command More`, after `Step → run`
    narrate    the walk with copy from `Prose`, after `Step → say`
    report     content, then the speaker, summed over meanings (`report`)
    conclude   one, for a step that writes nothing

A report is written as prose, so its actions are the walk's choices at
`Prose`. The speaker says the `Word` rules and the end, and each
`Prose → Word Prose` between them follows from the next word.

The goal and the type form a hidden Markov chain over pairs, and `track` sums
it by the forward algorithm, one right fold over the entries, so the score is
exact. `converse` is the same process written as a Church program, with each
hidden choice drawn and each emission scored. RePPL's forward elimination,
once its emissions may be scored folds, would compute `track` from `converse`,
and the cells, `heard`, `acted` and `track` would go. Until then they are written by hand,
and the tests check them against the program's enumeration. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- The goal of a hidden goal lane: `noGoal` at lane 0, and the lane's mode
applied to passes at lanes 1 and 2, know(passes) and make(passes). -/
ch def aim (lane : ℕ) : ℕ × ℕ := if lane == 0 then noGoal else (lane, 1)

/-- A history after actions: the pieces they write, newest on top. The right
fold reads the actions oldest first. -/
ch def recall (history : List ℕ) (actions : List ℕ) : List ℕ :=
  foldr (fun (rule : ℕ) => fun (seen : List ℕ) => remember seen rule) history actions

/-- An output's pieces, newest first: its lines in order, each newest first. -/
ch def flatten (lines : List (List ℕ)) : List ℕ :=
  foldr (fun (line : List ℕ) => fun (rest : List ℕ) => append line rest) ([] : List ℕ) lines

/-- The items prose says: its `Word` rules and its end, without the
`Prose → Word Prose` rules between them. -/
ch def utterance (actions : List ℕ) : List ℕ :=
  foldr (fun (rule : ℕ) => fun (rest : List ℕ) => if rule == 10 then rest else rule :: rest)
    ([] : List ℕ) actions

/-- Whether actions walk from `start` to an empty stack, each rewriting the
nonterminal on top. -/
ch def wellFormed (start : List ℕ) (actions : List ℕ) : 𝔹 :=
  let walked := foldr (fun (rule : ℕ) => fun (state : List ℕ × 𝔹) =>
      (rewrite state.1 rule, state.2 && lhs rule == top state.1))
    (start, true) actions
  match walked.1 with
  | [] => walked.2
  | head :: rest => false

/-- The rule a step's type writes first: `Step → run` for a call, and
`Step → say` for prose. -/
ch def firstRule (type : ℕ) : ℕ := if type == 0 then 0 else 1

/-- A call's or a narration's emission: the walk with copy from the stack the
type opens, when it closes. -/
ch def written (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (history : List ℕ)
    (type : ℕ) (actions : List ℕ) : ℝ≥0 :=
  let parsed := copyFrom symbols fresh history (opening type, firstRule type) actions
  parsed.2 * closed parsed.1.1.1

/-- Whether some fact holds, so that a report has something to say. -/
ch def reportable (known : (ℕ × List ℕ) × 𝔹) : 𝔹 :=
  holds known 0 || holds known 1 || holds known 2

/-- Pace's row out of a previous type, with a report masked while no fact
holds. -/
ch def masked (rows : (ℝ>0^[4])^[8]) (previous : ℕ) (goal : ℕ × ℕ)
    (known : (ℕ × List ℕ) × 𝔹) : ℝ≥0^[4] :=
  let w := transition rows previous (met goal known)
  ⟨(t : Fin [4]) ↦ if typeCodes[t] == 2 then (if reportable known then w[t] else 0) else w[t]⟩

/-- The chance of the next type: its share of the masked row. -/
ch def pacing (rows : (ℝ>0^[4])^[8]) (previous : ℕ) (goal : ℕ × ℕ)
    (known : (ℕ × List ℕ) × 𝔹) (next : ℕ) : ℝ≥0 :=
  let w := masked rows previous goal known
  toNNReal (toReal (∑ t : Fin [4], if typeCodes[t] == next then w[t] else 0) /
    toReal (∑ t : Fin [4], w[t]))

/-- The speaker's probability of a report's actions under say(φ), for each fact
φ that holds (fails, passes, failsAt), and zero for a fact that does not or for
actions that are not prose. -/
ch def sayings (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (known : (ℕ × List ℕ) × 𝔹)
    (actions : List ℕ) : ℝ≥0 × ℝ≥0 × ℝ≥0 :=
  let fits := wellFormed [5] actions
  let items := utterance actions
  (if fits && holds known 0 then speak weights rationality cost known.1.2 (0, 0) items else 0,
    if fits && holds known 1 then speak weights rationality cost known.1.2 (0, 1) items else 0,
    if fits && holds known 2 then speak weights rationality cost known.1.2 (0, 2) items else 0)

/-- A report's emission under a goal: content's chance of each fact times the
speaker's probability of the report given it, as `report` sums them. The
speaker's part does not depend on the goal, so a step computes it once. -/
ch def reportChance (θ : ℝ × ℝ) (known : (ℕ × List ℕ) × 𝔹) (goal : ℕ × ℕ)
    (said : ℝ≥0 × ℝ≥0 × ℝ≥0) : ℝ≥0 :=
  content θ known goal 0 * said.1 + content θ known goal 1 * said.2.1 +
    content θ known goal 2 * said.2.2

/-- The emission of a type, from each type's. -/
ch def choose (type : ℕ) (call : ℝ≥0) (prose : ℝ≥0) (report : ℝ≥0) (stop : ℝ≥0) : ℝ≥0 :=
  if type == 0 then call else if type == 1 then prose else if type == 2 then report else stop

/-- A step's emission under a type and a goal. -/
ch def emit (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (θ : ℝ × ℝ)
    (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (history : List ℕ) (known : (ℕ × List ℕ) × 𝔹)
    (goal : ℕ × ℕ) (type : ℕ) (actions : List ℕ) : ℝ≥0 :=
  if type == 2 then reportChance θ known goal (sayings weights rationality cost known actions)
  else if type == 3 then closed actions
  else written symbols fresh history type actions

/-- The forward algorithm's cells: one per hidden goal lane `g` and type `t`,
at code `4g + t`. -/
ch def cellCodes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- The codes of the hidden goal lanes and of the types. -/
ch def laneCodes : List ℕ := [0, 1, 2]
ch def kindCodes : List ℕ := [0, 1, 2, 3]

/-- A cell's code. -/
ch def cellOf (lane : ℕ) (type : ℕ) : ℕ := lane + lane + lane + lane + type

/-- A cell's goal lane and type. -/
ch def laneOf (code : ℕ) : ℕ := if code < 4 then 0 else if code < 8 then 1 else 2
ch def kindOf (code : ℕ) : ℕ := code - cellOf (laneOf code) 0

/-- The value a table holds at a code, and zero where it holds none. A table
is a list of codes and values. The forward algorithm keeps its cells in one,
rather than in a tensor, because the exact evaluator computes a tensor's
entry each time it is read: a tensor carried through a fold would recompute
every earlier step at each read, and a list holds its values once. -/
ch def valueAt (table : List (ℕ × ℝ≥0)) (code : ℕ) : ℝ≥0 :=
  foldr (fun (entry : ℕ × ℝ≥0) => fun (found : ℝ≥0) => if entry.1 == code then entry.2 else found)
    0 table

/-- Before any entry: no goal, and the turn opens as after a conclusion. -/
ch def opened : List (ℕ × ℝ≥0) :=
  foldr (fun (code : ℕ) => fun (rest : List (ℕ × ℝ≥0)) =>
      (code, if code == cellOf 0 3 then (1 : ℝ≥0) else 0) :: rest)
    ([] : List (ℕ × ℝ≥0)) cellCodes

/-- The forward step at an instruction: each goal moves by the listener, and
the type stays. The listener's chance of goal lane `g` after lane `h` is kept
at code `4h + g`. -/
ch def heard (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (stay : ℝ>0) (α : List (ℕ × ℝ≥0))
    (instruction : List ℕ) : List (ℕ × ℝ≥0) :=
  let moves := foldr (fun (code : ℕ) => fun (rest : List (ℕ × ℝ≥0)) =>
      if kindOf code < 3 then
        (code, listener weights rationality cost stay (aim (laneOf code)) instruction
          (aim (kindOf code))) :: rest
      else rest)
    ([] : List (ℕ × ℝ≥0)) cellCodes
  foldr (fun (code : ℕ) => fun (rest : List (ℕ × ℝ≥0)) =>
      (code, foldr (fun (h : ℕ) => fun (sum : ℝ≥0) =>
          sum + valueAt α (cellOf h (kindOf code)) * valueAt moves (cellOf h (laneOf code)))
        0 laneCodes) :: rest)
    ([] : List (ℕ × ℝ≥0)) cellCodes

/-- The forward step at an agent's step: each type moves by the masked row
under its goal, and the step's actions are its emission, computed once for
each type. -/
ch def acted (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (rows : (ℝ>0^[4])^[8])
    (θ : ℝ × ℝ) (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (α : List (ℕ × ℝ≥0))
    (known : (ℕ × List ℕ) × 𝔹) (history : List ℕ) (actions : List ℕ) : List (ℕ × ℝ≥0) :=
  let call := written symbols fresh history 0 actions
  let prose := written symbols fresh history 1 actions
  let said := sayings weights rationality cost known actions
  let stop := closed actions
  foldr (fun (code : ℕ) => fun (rest : List (ℕ × ℝ≥0)) =>
      (code, foldr (fun (s : ℕ) => fun (sum : ℝ≥0) =>
            sum + valueAt α (cellOf (laneOf code) s) *
              pacing rows s (aim (laneOf code)) known (kindOf code))
          0 kindCodes *
        choose (kindOf code) call prose (reportChance θ known (aim (laneOf code)) said) stop)
        :: rest)
    ([] : List (ℕ × ℝ≥0)) cellCodes

/-- The forward algorithm over a session's entries, newest first. An entry is
whether it is an instruction, its actions, and its output: an instruction's
actions are its words as prose, and its output is empty. Returns, at each goal
lane and type, the probability of the entries so far with the last step of that
type, then what the outputs establish and the history. -/
ch def track (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (rows : (ℝ>0^[4])^[8])
    (θ : ℝ × ℝ) (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (stay : ℝ>0)
    (entries : List (𝔹 × (List ℕ × (List (List ℕ) × ℕ)))) :
    List (ℕ × ℝ≥0) × ((ℕ × List ℕ) × 𝔹) × List ℕ :=
  foldr (fun (entry : 𝔹 × (List ℕ × (List (List ℕ) × ℕ))) =>
      fun (state : List (ℕ × ℝ≥0) × ((ℕ × List ℕ) × 𝔹) × List ℕ) =>
        if entry.1 then
          (heard weights rationality cost stay state.1 (utterance entry.2.1),
            state.2.1, recall state.2.2 entry.2.1)
        else
          (acted symbols fresh rows θ weights rationality cost state.1 state.2.1 state.2.2
              entry.2.1,
            observe state.2.1 entry.2.2,
            append (flatten entry.2.2.1) (recall state.2.2 entry.2.1)))
    (opened, unknown, ([] : List ℕ)) entries

/-- A session's probability at each goal lane, with the types summed out. -/
ch def aims (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (rows : (ℝ>0^[4])^[8])
    (θ : ℝ × ℝ) (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (stay : ℝ>0)
    (entries : List (𝔹 × (List ℕ × (List (List ℕ) × ℕ)))) : List (ℕ × ℝ≥0) :=
  let α := (track symbols fresh rows θ weights rationality cost stay entries).1
  foldr (fun (lane : ℕ) => fun (rest : List (ℕ × ℝ≥0)) =>
      (lane, foldr (fun (t : ℕ) => fun (sum : ℝ≥0) => sum + valueAt α (cellOf lane t))
        0 kindCodes) :: rest)
    ([] : List (ℕ × ℝ≥0)) laneCodes

/-- A session's probability, with every goal and type summed out. -/
ch def sessionLikelihood (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2])
    (rows : (ℝ>0^[4])^[8]) (θ : ℝ × ℝ) (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (stay : ℝ>0)
    (entries : List (𝔹 × (List ℕ × (List (List ℕ) × ℕ)))) : ℝ≥0 :=
  foldr (fun (entry : ℕ × ℝ≥0) => fun (sum : ℝ≥0) => sum + entry.2) 0
    (track symbols fresh rows θ weights rationality cost stay entries).1

/-- A session's entries reversed. -/
ch def oldestFirst (entries : List (𝔹 × (List ℕ × (List (List ℕ) × ℕ)))) :
    List (𝔹 × (List ℕ × (List (List ℕ) × ℕ))) :=
  foldr (fun (entry : 𝔹 × (List ℕ × (List (List ℕ) × ℕ))) =>
      fun (reversed : List (𝔹 × (List ℕ × (List (List ℕ) × ℕ)))) =>
        foldr (fun (head : 𝔹 × (List ℕ × (List (List ℕ) × ℕ))) =>
            fun (rest : List (𝔹 × (List ℕ × (List (List ℕ) × ℕ)))) => head :: rest)
          [entry] reversed)
    ([] : List (𝔹 × (List ℕ × (List (List ℕ) × ℕ)))) entries

/-- Pace's sampler for a step: its type, drawn from the masked row, with the
step's emission under that type scored. -/
ch def paceNext (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (rows : (ℝ>0^[4])^[8])
    (θ : ℝ × ℝ) (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (previous : ℕ) (goal : ℕ × ℕ)
    (known : (ℕ × List ℕ) × 𝔹) (history : List ℕ) (actions : List ℕ) ⊢ Measure ℕ := do
  let lane ← prim (Prim.categorical 4 inferInstance false) (masked rows previous goal known)
  score (emit symbols fresh θ weights rationality cost history known goal typeCodes[lane] actions)
  return typeCodes[lane]

/-- The session as a Church program: the goal drawn by the listener at each
instruction (`listenNext`), and each step's type drawn with its emission
scored (`paceNext`). Returns the last goal and type. -/
ch def converse (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (rows : (ℝ>0^[4])^[8])
    (θ : ℝ × ℝ) (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (stay : ℝ>0)
    (entries : List (𝔹 × (List ℕ × (List (List ℕ) × ℕ)))) ⊢ Measure ((ℕ × ℕ) × ℕ) := do
  let mut goal : ℕ × ℕ := noGoal
  let mut type : ℕ := 3
  let mut known : (ℕ × List ℕ) × 𝔹 := unknown
  let mut history : List ℕ := []
  for entry in oldestFirst entries do
    goal ← (if entry.1 then listenNext weights rationality cost stay goal (utterance entry.2.1)
      else pure goal)
    type ← (if entry.1 then lift (pure type)
      else paceNext symbols fresh rows θ weights rationality cost type goal known history entry.2.1)
    known := if entry.1 then known else observe known entry.2.2
    history := if entry.1 then recall history entry.2.1
      else append (flatten entry.2.2.1) (recall history entry.2.1)
  return (goal, type)

end RePPL.Examples.Traces
