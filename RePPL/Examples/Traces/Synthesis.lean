import RePPL.Examples.Traces.Shell

/-! Program synthesis with the traces model as its prior, in the manner of
DreamCoder's wake phase ([Ellis et al., PLDI 2021](https://arxiv.org/abs/2006.08381)).
A task is a list of examples, each a filesystem and the output a program should
print there. Writing a program that does what the task asks is posterior
inference:

    p(program | task, history) ∝ P[task | program] · p(program | history)

The prior is the walk the traces model uses for a call (`Walk`), with copying
at `Word` (`Copy`): the program a coding agent would write given what it has
seen. The
likelihood `fit` is one when the mini shell (`Shell`) reproduces every
example's output and zero otherwise, as DreamCoder's is. `synthesis` draws a
program from the prior, weighs it by the likelihood and returns it, so it is
the posterior up to its mass, and its mass is the chance that one draw from
the prior solves the task.

The prior is the walk from `Step` with its first rule fixed to `run`: a
program, never prose. Each action draws one of the open nonterminal's own
rules, so the walk branches only over legal rules. At `Word` it draws the
piece by Copy's chance (`pieceChance`), with the source summed out: one lane
per rule of the vocabulary, at the vocabulary's draw of it plus the attention
of the history's copies of it, and one lane per piece of the history that the
vocabulary lacks, such as a path only the prompt names, at its copies'
attention. Such a piece's action is its code plus twelve, as `Copy` numbers
pieces. The history is any running history, newest first: a prompt's pieces,
or a session's outputs and earlier steps, then the pieces the program has
written.

Summing out the source trades one check for a draw that a long history fits.
A draw over history positions needs a lane per position, so the history's
length would be bounded. Here only the number of distinct pieces the
vocabulary lacks is bounded: the draw has two lanes for them, so a history may
hold at most two such pieces, and a third's mass would be lost to the draw's
normalization. The hidden source written as a draw is checked in Copy's tests
instead. When copied spans arrive, the source becomes a state, and the draw
returns to history positions.

The walk is bounded: `draft` draws at most `bound` actions after `run`, for a
bound of at most eight, and keeps a program only when the walk closes within
them. The bound truncates the prior to the programs of at most that many
actions after `run`, a measure of mass below one. `priorChance` is the same
measure as a score, the chance of a program's actions by Copy, and the tests
check that `draft` gives every program its score.

The walk's state is the stack of open nonterminals, the previous rule, the
history, and the actions so far, newest first. The bound is a chain of eight
binds, each idle once the walk has closed or drawn `bound` actions, not a
`for`: both denote one measure, and the exact evaluator tables a chain of
binds but not a fold whose step draws. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- Whether the program reproduces every example's output. Each example is a
filesystem and the output expected there. -/
ch def solves (program : List ℕ)
    (task : List (List (ℕ × List (List ℕ)) × (List (List ℕ) × ℕ))) : 𝔹 :=
  foldr (fun (item : List (ℕ × List (List ℕ)) × (List (List ℕ) × ℕ)) => fun (rest : 𝔹) =>
      if sameOutput (run item.1 program) item.2 then rest else false)
    true task

/-- P[task | program]: one when the program solves the task, and zero
otherwise. -/
ch def fit (program : List ℕ)
    (task : List (List (ℕ × List (List ℕ)) × (List (List ℕ) × ℕ))) : ℝ≥0 :=
  if solves program task then 1 else 0

/-- The number of pieces in `items`. -/
private ch def size (items : List ℕ) : ℕ :=
  foldr (fun (item : ℕ) => fun (count : ℕ) => count + 1) 0 items

/-- Whether `items` has a `j`-th element, newest first, and that element. A
right fold meets the elements last first, so it counts positions from the end. -/
private ch def element (items : List ℕ) (j : ℕ) : 𝔹 × ℕ :=
  let length := size items
  let found := foldr (fun (item : ℕ) => fun (state : ℕ × (𝔹 × ℕ)) =>
      (state.1 + 1, if state.1 + j + 1 == length then (true, item) else state.2))
    (0, (false, 0)) items
  found.2

/-- Each lane's code. -/
private def twoCode : Fin 2 → Nat := fun lane => lane.val
private def threeCode : Fin 3 → Nat := fun lane => lane.val
private def sourceCode : Fin 11 → Nat := fun lane => lane.val

/-- The code of each lane of a draw. -/
private ch def twoLanes : ℕ^[2] := twoCode
private ch def threeLanes : ℕ^[3] := threeCode
private ch def sourceLanes : ℕ^[11] := sourceCode

/-- The rules of `Word` in the vocabulary. The draw at `Word` has two more
lanes, for pieces the vocabulary lacks. -/
private ch def vocabulary : ℕ := 9

/-- A rule's lane of a tensor over the rules, zero for a code with no lane. -/
private ch def ruleLane (w : ℝ^[21]) (rule : ℕ) : ℝ :=
  ∑ r : Fin [21], if ruleCodes[r] == rule then w[r] else 0

/-- The distinct pieces of `history` that the vocabulary lacks. -/
private ch def unspelled (history : List ℕ) : List ℕ :=
  foldr (fun (seen : ℕ) => fun (kept : List ℕ) =>
      if seen < vocabulary then kept else if mentions kept seen then kept else seen :: kept)
    ([] : List ℕ) history

/-- The weights of the pieces at `Word`, after `previous`, which the draw
normalizes to Copy's chance. Lane `l` below `vocabulary` is rule `12 + l`:
the vocabulary's weight `weigh fresh c` times the walk's chance of the rule,
plus the attention of the history's copies of its piece. Lane
`vocabulary + j` is the history's `j`-th distinct piece that the vocabulary
lacks, at its copies' attention, and weighs zero when there is none. -/
private ch def pieceWeights (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2])
    (history : List ℕ) (previous : ℕ) : ℝ≥0^[11] :=
  let c := context symbols 4 previous
  let g := weigh fresh c
  let w := weights symbols 4 previous
  let total := ∑ r : Fin [21], w[r]
  let others := unspelled history
  ⟨(l : Fin [11]) ↦
    if sourceLanes[l] < vocabulary then
      toNNReal (g * ruleLane w (12 + sourceLanes[l]) / total +
        (copyWeights symbols c history sourceLanes[l]).1)
    else
      let other := element others (sourceLanes[l] - vocabulary)
      if other.1 then toNNReal (copyWeights symbols c history other.2).1 else 0⟩

/-- The action a lane writes: a vocabulary rule, or the code twelve past a
piece the vocabulary lacks. -/
private ch def laneAction (history : List ℕ) (lane : ℕ) : ℕ :=
  if lane < vocabulary then 12 + lane else (element (unspelled history) (lane - vocabulary)).2 + 12

/-- The first rule of each nonterminal other than `Word`. -/
private ch def firstRuleOf (open_ : ℕ) : ℕ :=
  if open_ == 0 then 0 else if open_ == 1 then 2 else if open_ == 2 then 5
  else if open_ == 3 then 7 else 10

/-- Whether a nonterminal other than `Word` has three rules, as `Command` and
`Args` do. `Step`, `More` and `Prose` have two. -/
private ch def threeRules (open_ : ℕ) : 𝔹 :=
  if open_ == 1 then true else open_ == 3

/-- One rule of the open nonterminal, drawn by its chance: its lanes are its
own rules, each at the walk's weight, which the draw normalizes. `Word` draws
a piece by Copy's chance. -/
ch def drawRule (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (history : List ℕ)
    (open_ : ℕ) (previous : ℕ) ⊢ Prob ℕ :=
  if open_ == 4 then do
    let lane ← prim (Prim.categorical 11 inferInstance false)
      (pieceWeights symbols fresh history previous)
    return laneAction history sourceLanes[lane]
  else if threeRules open_ then do
    let w := weights symbols open_ previous
    let lane ← prim (Prim.categorical 3 inferInstance false)
      ⟨(l : Fin [3]) ↦ toNNReal (ruleLane w (firstRuleOf open_ + threeLanes[l]))⟩
    return firstRuleOf open_ + threeLanes[lane]
  else do
    let w := weights symbols open_ previous
    let lane ← prim (Prim.categorical 2 inferInstance false)
      ⟨(l : Fin [2]) ↦ toNNReal (ruleLane w (firstRuleOf open_ + twoLanes[l]))⟩
    return firstRuleOf open_ + twoLanes[lane]

/-- The walk's state after `run`, with `history` before it: `Command` and
`More` open, `run` the previous rule and the only action. -/
private ch def begin (history : List ℕ) : ((List ℕ × ℕ) × List ℕ) × List ℕ :=
  ((([1, 2], 0), history), [0])

/-- One action of the walk, or nothing once every nonterminal is closed or
`bound` actions follow `run`. -/
ch def act (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (bound : ℕ)
    (state : ((List ℕ × ℕ) × List ℕ) × List ℕ) ⊢ Prob (((List ℕ × ℕ) × List ℕ) × List ℕ) :=
  if top state.1.1.1 == 6 then pure state
  else if bound < size state.2 then pure state
  else do
    let rule ← drawRule symbols fresh state.1.2 (top state.1.1.1) state.1.1.2
    return (((rewrite state.1.1.1 rule, rule), remember state.1.2 rule), rule :: state.2)

/-- p(program | history), truncated: the walk's actions after `run`, at most
`bound` of them and at most eight, kept when the walk closes. -/
ch def draft (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (bound : ℕ)
    (history : List ℕ) ⊢ Measure (List ℕ) := do
  let s₁ ← act symbols fresh bound (begin history)
  let s₂ ← act symbols fresh bound s₁
  let s₃ ← act symbols fresh bound s₂
  let s₄ ← act symbols fresh bound s₃
  let s₅ ← act symbols fresh bound s₄
  let s₆ ← act symbols fresh bound s₅
  let s₇ ← act symbols fresh bound s₆
  let s₈ ← act symbols fresh bound s₇
  score (closed s₈.1.1.1)
  return s₈.2

/-- p(program | history) as a score: each action after `run` at Copy's chance
(`copyChance`), when the walk closes within `bound` actions after `run`, and
zero for a program that does not begin with `run`. For a bound of at most
eight, it is the weight `draft` gives the program. -/
ch def priorChance (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (bound : ℕ)
    (history : List ℕ) (program : List ℕ) : ℝ≥0 :=
  let walked := foldr (fun (rule : ℕ) => fun (state : (((List ℕ × ℕ) × List ℕ) × ℕ) × ℝ≥0) =>
      ((((rewrite state.1.1.1.1 rule, rule), remember state.1.1.2 rule), state.1.2 + 1),
        state.2 * copyChance symbols fresh state.1.1.2 (top state.1.1.1.1) state.1.1.1.2 rule))
    (((([1, 2], 0), history), 0), (1 : ℝ≥0)) (newerItems program)
  let first := oldestItem program
  let begun : ℝ≥0 := if first.1 then (if first.2 == 0 then 1 else 0) else 0
  begun * walked.2 * closed walked.1.1.1.1 * (if bound < walked.1.2 then 0 else 1)

/-- p(program | task, history) up to its mass: a program from the prior within
`bound` actions after `run`, weighed by P[task | program]. -/
ch def synthesis (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (bound : ℕ)
    (history : List ℕ) (task : List (List (ℕ × List (List ℕ)) × (List (List ℕ) × ℕ))) ⊢
    Measure (List ℕ) := do
  let program ← draft symbols fresh bound history
  score (fit program task)
  return program

end RePPL.Examples.Traces
