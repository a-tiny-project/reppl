import RePPL.Examples.Traces.Session

/-! The predictive module of the traces model: a session's probability spread
over its observed events, each event's chance given everything before it,

    p(eᵢ | e₍<ᵢ₎, x; Θ)

so that held-out bits split by what the agent was doing. An event is the kind
of a step or one of its actions, and instructions and outputs are given, so
they are never events. The kind of a step is what its actions show of its
type: a call, whose first action rewrites `Command`, prose, whose first
rewrites `Prose`, or a conclusion, which writes nothing. It stands for the
`Step → run` or `Step → say` that a step's actions leave out. Narration against
report is never shown, so it stays hidden.

Every event has one label, read from the step's kind and the nonterminal the
action rewrites, which are both observed:

    0 pace             a step's kind, the conclusion's included
    1 call structure   a call's rule at any nonterminal but `Word`
    2 call piece       a call's `Word` leaf, from the vocabulary or copied
    3 prose rule       a prose step's `Prose` rule: say more, or stop
    4 prose word       a prose step's `Word` leaf

Labels 3 and 4 make the prose bucket. A call piece's source is summed out, so
the label does not claim it was copied.

The forward algorithm of `Session` keeps cells over a goal lane and a type, and
an event's chance is the cells' total after it over their total before it. The
total starts at one, and an instruction moves mass between goal lanes without
changing it, so the chances multiply to the session's probability. At a kind
the cells move by pace's masked rows, and only the types of that kind keep
mass. Within a step the parse state is a function of the actions, so every
cell shares it, and an action's chance under a cell depends only on the cell's
type, and for a report on the fact it says. A prose step's cells are therefore
four weights, each summed over the goal lanes: narration, and a report of
each fact that holds, weighed by content. The fact rides in the cell because a
report's words are independent only given what it says. At the step's end
the facts sum back into the report's cell (`acted`), since the next step's type
reads only the type before it.

A report's actions are the speaker's items with `Prose → Word Prose` before
each word. With `S` the speaker under say(φ), given the items said so far,
`Prose → Word Prose` has chance `1 − S(end)`, `Prose → (end)` has `S(end)`,
and a word `w` has `S(w) / (1 − S(end))`, so their product is the speaker's
product over the items (`sayChances`). -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- A list of chances with its newest chance multiplied by `ends`: whether the
walk closed. -/
private ch def closing (chances : List ℝ≥0) (ends : ℝ≥0) : List ℝ≥0 :=
  match chances with
  | [] => []
  | head :: rest => head * ends :: rest

/-- Each action's chance under the walk with copy from `start` after
`history`, newest first. The newest also carries whether the walk closed. -/
private ch def walkChances (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (history : List ℕ)
    (start : List ℕ × ℕ) (actions : List ℕ) : List ℝ≥0 :=
  let walked := foldr (fun (rule : ℕ) =>
      fun (state : ((List ℕ × ℕ) × List ℕ) × List ℝ≥0) =>
        (((rewrite state.1.1.1 rule, rule), remember state.1.2 rule),
          copyChance symbols fresh state.1.2 (top state.1.1.1) state.1.1.2 rule :: state.2))
    ((start, history), ([] : List ℝ≥0)) actions
  closing walked.2 (closed walked.1.1.1)

/-- Each action of a report's prose under the speaker of a meaning, newest
first: `1 − S(end)` for `Prose → Word Prose`, `S(end)` for `Prose → (end)`,
and `S(w) / (1 − S(end))` for a word. The newest also carries whether the
actions are prose that closes. -/
ch def sayChances (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (line : List ℕ)
    (meaning : ℕ × ℕ) (actions : List ℕ) : List ℝ≥0 :=
  let said := foldr (fun (rule : ℕ) =>
      fun (state : (𝔹 × List ℕ)^[7] × List ℝ≥0) =>
        let pull := pulls weights rationality cost state.1 meaning
        let top_ := ∑ p : Fin [7],
          if rule == 10 then (if upcoming state.1[p].2 == 11 then (0 : ℝ≥0) else pull[p])
          else if upcoming state.1[p].2 == rule then pull[p] else (0 : ℝ≥0)
        let bottom := ∑ p : Fin [7],
          if rule == 10 || rule == 11 then pull[p]
          else if upcoming state.1[p].2 == 11 then (0 : ℝ≥0) else pull[p]
        (if rule == 10 then state.1 else advance state.1 rule,
          toNNReal (toReal top_ / toReal bottom) :: state.2))
    (unsaid line, ([] : List ℝ≥0)) actions
  closing said.2 (if wellFormed [5] actions then 1 else 0)

/-- The chance at a position of a list of chances, counting from the oldest at
zero, and zero past its end. -/
private ch def chanceAt (chances : List ℝ≥0) (position : ℕ) : ℝ≥0 :=
  (foldr (fun (chance : ℝ≥0) => fun (state : ℕ × ℝ≥0) =>
      (state.1 + 1, if state.1 == position then chance else state.2))
    (0, (0 : ℝ≥0)) chances).2

/-- A step's kind: `0` when its first action rewrites `Command`, `1` when it
rewrites `Prose`, `3` when it writes nothing, and `4`, which no type has,
otherwise. -/
private ch def stepKind (actions : List ℕ) : ℕ :=
  (foldr (fun (rule : ℕ) => fun (state : 𝔹 × ℕ) =>
      if state.1 then state
      else (true, if lhs rule == 1 then 0 else if lhs rule == 5 then 1 else 4))
    (false, 3) actions).2

/-- Whether a type shows as a kind. -/
private ch def inKind (kind : ℕ) (type : ℕ) : 𝔹 :=
  if kind == 1 then type == 1 || type == 2 else kind == type

/-- An action's label within a step of a kind. -/
private ch def labelOf (kind : ℕ) (rule : ℕ) : ℕ :=
  if kind == 0 then (if lhs rule == 4 then 2 else 1) else (if lhs rule == 4 then 4 else 3)

/-- A step's actions labeled with their chances, newest first. -/
private ch def labeled (kind : ℕ) (actions : List ℕ) (chances : List ℝ≥0) :
    List (ℕ × ℝ≥0) :=
  (foldr (fun (rule : ℕ) => fun (state : ℕ × List (ℕ × ℝ≥0)) =>
      (state.1 + 1, (labelOf kind rule, chanceAt chances state.1) :: state.2))
    (0, ([] : List (ℕ × ℝ≥0))) actions).2

/-- A cell table's total. -/
private ch def total (table : List (ℕ × ℝ≥0)) : ℝ≥0 :=
  foldr (fun (entry : ℕ × ℝ≥0) => fun (sum : ℝ≥0) => sum + entry.2) 0 table

/-- A prose step's chances, newest first. The weights are narration's and a
report's of fails, passes and failsAt, and each action's chance is their total
after it over their total before it. -/
private ch def proseChances (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2])
    (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (history : List ℕ)
    (known : (ℕ × List ℕ) × 𝔹) (start : ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0) (actions : List ℕ) :
    List ℝ≥0 :=
  let narrated := walkChances symbols fresh history ([5], 1) actions
  let fails := sayChances weights rationality cost known.1.2 (0, 0) actions
  let passes := sayChances weights rationality cost known.1.2 (0, 1) actions
  let failsAt := sayChances weights rationality cost known.1.2 (0, 2) actions
  (foldr (fun (rule : ℕ) =>
      fun (state : ℕ × (ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0) × List ℝ≥0) =>
        let w := state.2.1
        let next := (w.1 * chanceAt narrated state.1, w.2.1 * chanceAt fails state.1,
          w.2.2.1 * chanceAt passes state.1, w.2.2.2 * chanceAt failsAt state.1)
        (state.1 + 1, (next,
          toNNReal (toReal (next.1 + next.2.1 + next.2.2.1 + next.2.2.2) /
            toReal (w.1 + w.2.1 + w.2.2.1 + w.2.2.2)) :: state.2.2)))
    (0, (start, ([] : List ℝ≥0))) actions).2.2

/-- A step's events, newest first: its actions, labeled, then its kind. The
cells before the step are `α`. -/
private ch def stepEvents (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2])
    (rows : (ℝ>0^[4])^[8]) (θ : ℝ × ℝ) (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ)
    (α : List (ℕ × ℝ≥0)) (known : (ℕ × List ℕ) × 𝔹) (history : List ℕ) (actions : List ℕ) :
    List (ℕ × ℝ≥0) :=
  let kind := stepKind actions
  let drawn := foldr (fun (code : ℕ) => fun (rest : List (ℕ × ℝ≥0)) =>
      (code, if inKind kind (kindOf code) then
          foldr (fun (s : ℕ) => fun (sum : ℝ≥0) =>
              sum + valueAt α (cellOf (laneOf code) s) *
                pacing rows s (aim (laneOf code)) known (kindOf code))
            0 kindCodes
        else 0) :: rest)
    ([] : List (ℕ × ℝ≥0)) cellCodes
  let pace : ℕ × ℝ≥0 := (0, toNNReal (toReal (total drawn) / toReal (total α)))
  let telling := fun (fact : ℕ) =>
    foldr (fun (lane : ℕ) => fun (sum : ℝ≥0) =>
        sum + valueAt drawn (cellOf lane 2) * content θ known (aim lane) fact *
          (if holds known fact then (1 : ℝ≥0) else 0))
      (0 : ℝ≥0) laneCodes
  if kind == 0 then
    foldr (fun (event : ℕ × ℝ≥0) => fun (rest : List (ℕ × ℝ≥0)) => event :: rest) [pace]
      (labeled 0 actions (walkChances symbols fresh history ([1, 2], 0) actions))
  else if kind == 1 then
    let start := (foldr (fun (lane : ℕ) => fun (sum : ℝ≥0) => sum + valueAt drawn (cellOf lane 1))
        (0 : ℝ≥0) laneCodes, telling 0, telling 1, telling 2)
    foldr (fun (event : ℕ × ℝ≥0) => fun (rest : List (ℕ × ℝ≥0)) => event :: rest) [pace]
      (labeled 1 actions
        (proseChances symbols fresh weights rationality cost history known start actions))
  else [pace]

/-- A session's events, newest first, each its label and its chance given the
events, instructions and outputs before it. The entries are `track`'s. -/
ch def sessionEvents (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2])
    (rows : (ℝ>0^[4])^[8]) (θ : ℝ × ℝ) (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ)
    (stay : ℝ>0) (entries : List (𝔹 × (List ℕ × (List (List ℕ) × ℕ)))) : List (ℕ × ℝ≥0) :=
  (foldr (fun (entry : 𝔹 × (List ℕ × (List (List ℕ) × ℕ))) =>
      fun (state : (List (ℕ × ℝ≥0) × ((ℕ × List ℕ) × 𝔹) × List ℕ) × List (ℕ × ℝ≥0)) =>
        if entry.1 then
          ((heard weights rationality cost stay state.1.1 (utterance entry.2.1),
              state.1.2.1, recall state.1.2.2 entry.2.1), state.2)
        else
          ((acted symbols fresh rows θ weights rationality cost state.1.1 state.1.2.1
                state.1.2.2 entry.2.1,
              observe state.1.2.1 entry.2.2,
              append (flatten entry.2.2.1) (recall state.1.2.2 entry.2.1)),
            foldr (fun (event : ℕ × ℝ≥0) => fun (rest : List (ℕ × ℝ≥0)) => event :: rest)
              state.2
              (stepEvents symbols fresh rows θ weights rationality cost state.1.1 state.1.2.1
                state.1.2.2 entry.2.1)))
    ((opened, unknown, ([] : List ℕ)), ([] : List (ℕ × ℝ≥0))) entries).2

/-- The product of the chances of the events with a label. -/
ch def bucketProduct (events : List (ℕ × ℝ≥0)) (label : ℕ) : ℝ≥0 :=
  foldr (fun (event : ℕ × ℝ≥0) => fun (product : ℝ≥0) =>
      if event.1 == label then product * event.2 else product)
    1 events

end RePPL.Examples.Traces
