import RePPL.Examples.Traces.Synthesis

/-! The library of the traces model at a fixed seating: a Pitman–Yor adaptor
over the walk at `Command`, as in adaptor and fragment grammars ([Johnson,
Griffiths and Goldwater, NeurIPS 2006](https://papers.nips.cc/paper/3101),
[O'Donnell 2015](https://mitpress.mit.edu/9780262028844)).

The seating is the store of fragments, each a `Command` subtree whose words may
be holes, with the number of times it has been used. With `n` uses over `K`
fragments, concentration `a` and discount `d`, each `Command` of a program

- reuses fragment `k`, used `n_k` times, with chance `(n_k − d) / (n + a)`. Its
  rules are written as stored, and each hole is filled by Copy's draw at
  `Word`, the walk's or a copy of the history (`pieceChance`);
- or, with chance `(a + d K) / (n + a)`, is built fresh by the walk. Each word of
  the fresh subtree is left a hole with chance `h` and stored as written
  otherwise.

A fresh subtree joins the seating as a fragment used once, and a reused
fragment's count rises by one, so a program's own commands are seated as it is
written: the exact sequential Pitman–Yor update. A second use of a fragment is
likelier than the first.

Holes are only at `Word`, so a fresh fragment with `w` words has `2^w`
carve-ups, at most four within the bound. A hole at `Args` would let one
fragment write commands of any length.

`libraryDraft` draws a program after `run`, at most `bound` actions and at most
eight, as `draft` does, keeping it when the walk closes. `libraryChance` is the
same measure as a score: the forward sum over every derivation of the program,
which fragments its commands reuse and which words they leave as holes. The
draw at `Command` has a lane for each of `tableSlots` fragments and one for each
command built fresh, so every draw at `Command` must see at most `tableSlots`
fragments. A program's first command can add a fragment before its second is
drawn, and a program within eight actions has at most two commands, so the
seating passed in holds at most `tableSlots - 1` fragments. With more, the
draw drops the oldest fragment and renormalizes, and the score does not.

A fragment lists its rules in the order they are written, oldest first, with
`hole` for a hole. The seating lists its fragments newest first. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- The code a fragment stores for a hole at `Word`, outside every rule's code. -/
ch def hole : ℕ := 22

/-- The fragments the draw at `Command` can reuse. -/
ch def tableSlots : ℕ := 3

/-- Each lane's code. -/
def commandCode : Fin 6 → Nat := fun lane => lane.val
def bitCode : Fin 2 → Nat := fun lane => lane.val

/-- The draw at `Command`: a lane per fragment, then a lane per command built
fresh. -/
private ch def commandLanes : ℕ^[6] := commandCode

/-- The draw of a fresh word's carve-up: a hole, then a stored word. -/
private ch def bitLanes : ℕ^[2] := bitCode

/-- Whether `items` has a first element, and that element. -/
private ch def headOf (items : List ℕ) : 𝔹 × ℕ :=
  match items with
  | [] => (false, 0)
  | item :: rest => (true, item)

/-- Every element of `items` but the first. -/
private ch def tailOf (items : List ℕ) : List ℕ :=
  match items with
  | [] => ([] : List ℕ)
  | item :: rest => rest

/-- The number of actions in `items`. -/
private ch def actionCount (items : List ℕ) : ℕ :=
  foldr (fun (item : ℕ) => fun (count : ℕ) => count + 1) 0 items

/-- The fragments in a seating. -/
private ch def tableCount (seating : List (List ℕ × ℕ)) : ℕ :=
  foldr (fun (table : List ℕ × ℕ) => fun (count : ℕ) => count + 1) 0 seating

/-- The uses of all fragments in a seating. -/
private ch def customers (seating : List (List ℕ × ℕ)) : ℕ :=
  foldr (fun (table : List ℕ × ℕ) => fun (count : ℕ) => count + table.2) 0 seating

/-- Whether the seating has a `k`-th fragment, newest first, and that fragment
with its count. A right fold meets the fragments last first, so it counts
positions from the end. -/
private ch def tableAt (seating : List (List ℕ × ℕ)) (k : ℕ) : 𝔹 × (List ℕ × ℕ) :=
  let length := tableCount seating
  (foldr (fun (table : List ℕ × ℕ) => fun (state : ℕ × (𝔹 × (List ℕ × ℕ))) =>
      (state.1 + 1, if state.1 + k + 1 == length then (true, table) else state.2))
    (0, (false, (([] : List ℕ), 0))) seating).2

/-- The seating with the `k`-th fragment's count raised by one. -/
private ch def seatAt (seating : List (List ℕ × ℕ)) (k : ℕ) : List (List ℕ × ℕ) :=
  let length := tableCount seating
  (foldr (fun (table : List ℕ × ℕ) => fun (state : ℕ × List (List ℕ × ℕ)) =>
      (state.1 + 1,
        (if state.1 + k + 1 == length then (table.1, table.2 + 1) else table) :: state.2))
    (0, ([] : List (List ℕ × ℕ))) seating).2

/-- The weights of the draw at `Command`, which it normalizes by `n + a`: a
fragment's uses less the discount, and the walk's chance of a command times
`a + d K`. `rates` are the concentration, the discount and a word's chance of
being left a hole. -/
private ch def commandWeights (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (rates : ℝ × ℝ × ℝ)
    (seating : List (List ℕ × ℕ)) (previous : ℕ) : ℝ≥0^[6] :=
  let novel := toNNReal (rates.1 + rates.2.1 * toReal (tableCount seating))
  ⟨(l : Fin [6]) ↦
    if commandLanes[l] < tableSlots then
      let table := tableAt seating commandLanes[l]
      if table.1 then toNNReal (toReal table.2.2 - rates.2.1) else 0
    else novel * chance symbols 1 previous (commandLanes[l] - tableSlots + 2)⟩

/-- The weights of a fresh word's carve-up: a hole with chance `h`. -/
private ch def holeWeights (rates : ℝ × ℝ × ℝ) : ℝ≥0^[2] :=
  ⟨(l : Fin [2]) ↦ if bitLanes[l] == 0 then toNNReal rates.2.2 else toNNReal (1 - rates.2.2)⟩

/-- The walk after writing `rule`: its stack, previous rule, history and
actions, newest first. -/
private ch def writeRule (walk : ((List ℕ × ℕ) × List ℕ) × List ℕ) (rule : ℕ) :
    ((List ℕ × ℕ) × List ℕ) × List ℕ :=
  (((rewrite walk.1.1.1 rule, rule), remember walk.1.2 rule), rule :: walk.2)

/-- The library's state after a fresh fragment writes `rule`, stored as `item`:
the seating, the reused fragment's rules still to write, and whether a fresh
fragment is being built, with its rules so far. A fresh fragment joins the
seating, used once, when its arguments end. -/
private ch def record (library : List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ))) (rule : ℕ)
    (item : ℕ) : List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)) :=
  if library.2.2.1 then
    if rule == 9 then
      ((append library.2.2.2 [item], 1) :: library.1, (library.2.1, (false, ([] : List ℕ))))
    else (library.1, (library.2.1, (true, append library.2.2.2 [item])))
  else library

/-- The state after the draw at `Command` takes `lane`: a reused fragment's
first rule, with the rest left to write and its count raised, or a command
built fresh. -/
private ch def seatLane
    (state : (((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ))))
    (lane : ℕ) :
    (((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ))) :=
  if lane < tableSlots then
    let fragment := (tableAt state.2.1 lane).2.1
    let first := headOf fragment
    if first.1 then
      (writeRule state.1 first.2, (seatAt state.2.1 lane, (tailOf fragment, (false, ([] : List ℕ)))))
    else state
  else
    let rule := lane - tableSlots + 2
    (writeRule state.1 rule, (state.2.1, (([] : List ℕ), (true, [rule]))))

/-- The walk's state after `run`, with `history` before it and `seating` as the
library. -/
ch def libraryBegin (history : List ℕ) (seating : List (List ℕ × ℕ)) :
    (((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ))) :=
  (((([1, 2], 0), history), [0]), (seating, (([] : List ℕ), (false, ([] : List ℕ)))))

/-- One action of the walk with the library, or nothing once every nonterminal
is closed or `bound` actions follow `run`. A reused fragment's rules are
written as stored and its holes drawn at `Word`. -/
ch def libraryAct (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (rates : ℝ × ℝ × ℝ)
    (bound : ℕ)
    (state : (((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) ⊢
    Prob ((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) :=
  if top state.1.1.1.1 == 6 then pure state
  else if bound < actionCount state.1.2 then pure state
  else
    if (headOf state.2.2.1).1 then
      if (headOf state.2.2.1).2 == hole then do
        let rule ← drawRule symbols fresh state.1.1.2 4 state.1.1.1.2
        return (writeRule state.1 rule, (state.2.1, (tailOf state.2.2.1, state.2.2.2)))
      else pure (writeRule state.1 (headOf state.2.2.1).2, (state.2.1, (tailOf state.2.2.1, state.2.2.2)))
    else
      if top state.1.1.1.1 == 1 then do
        let lane ← prim (Prim.categorical 6 inferInstance false)
          (commandWeights symbols rates state.2.1 state.1.1.1.2)
        return seatLane state commandLanes[lane]
      else if top state.1.1.1.1 == 4 then
        if state.2.2.2.1 then do
          let rule ← drawRule symbols fresh state.1.1.2 4 state.1.1.1.2
          let bit ← prim (Prim.categorical 2 inferInstance false) (holeWeights rates)
          return (writeRule state.1 rule, record state.2 rule (if bitLanes[bit] == 0 then hole else rule))
        else do
          let rule ← drawRule symbols fresh state.1.1.2 4 state.1.1.1.2
          return (writeRule state.1 rule, state.2)
      else do
        let rule ← drawRule symbols fresh state.1.1.2 (top state.1.1.1.1) state.1.1.1.2
        return (writeRule state.1 rule, record state.2 rule rule)

/-- p(program | history, seating), truncated: the walk's actions after `run`
with the library, at most `bound` of them and at most eight, kept when the walk
closes. -/
ch def libraryDraft (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (rates : ℝ × ℝ × ℝ)
    (bound : ℕ) (history : List ℕ) (seating : List (List ℕ × ℕ)) ⊢ Measure (List ℕ) := do
  let s₁ ← libraryAct symbols fresh rates bound (libraryBegin history seating)
  let s₂ ← libraryAct symbols fresh rates bound s₁
  let s₃ ← libraryAct symbols fresh rates bound s₂
  let s₄ ← libraryAct symbols fresh rates bound s₃
  let s₅ ← libraryAct symbols fresh rates bound s₄
  let s₆ ← libraryAct symbols fresh rates bound s₅
  let s₇ ← libraryAct symbols fresh rates bound s₆
  let s₈ ← libraryAct symbols fresh rates bound s₇
  score (closed s₈.1.1.1.1)
  return s₈.1.2

/-- `front` followed by `back`, for lists of weighted states. -/
private ch def appendCells
    (front : List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0))
    (back : List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0)) :
    List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0) :=
  foldr (fun (cell : ((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0) =>
      fun (rest : List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0)) =>
        cell :: rest)
    back front

/-- Each way the draw at `Command` writes `rule` by reusing a fragment: the
state after it, with the fragment's chance `(n_k − d) / (n + a)`. -/
private ch def reuses (rates : ℝ × ℝ × ℝ)
    (state : (((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ))))
    (rule : ℕ) :
    List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0) :=
  let seating := state.2.1
  let length := tableCount seating
  let total := toReal (customers seating) + rates.1
  (foldr (fun (table : List ℕ × ℕ) =>
      fun (found : ℕ × List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0)) =>
        (found.1 + 1,
          if (headOf table.1).1 then
            if (headOf table.1).2 == rule then
              ((writeRule state.1 rule,
                  (seatAt seating (length - found.1 - 1), (tailOf table.1, (false, ([] : List ℕ))))),
                toNNReal ((toReal table.2 - rates.2.1) / total)) :: found.2
            else found.2
          else found.2))
    (0, ([] : List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0)))
    seating).2

/-- Each way the walk with the library writes `rule` next from `state`, with
its chance: a reused fragment's stored rule or hole, a fragment reused or a
command built fresh at `Command`, a fresh word left a hole or stored, or the
walk's own draw. -/
private ch def successors (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2])
    (rates : ℝ × ℝ × ℝ) (bound : ℕ)
    (state : (((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ))))
    (rule : ℕ) :
    List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0) :=
  let open_ := top state.1.1.1.1
  let written := copyChance symbols fresh state.1.1.2 open_ state.1.1.1.2 rule
  if open_ == 6 then []
  else if bound < actionCount state.1.2 then []
  else if lhs rule == open_ then
    let next := headOf state.2.2.1
    let after := (writeRule state.1 rule, (state.2.1, (tailOf state.2.2.1, state.2.2.2)))
    if next.1 then
      if next.2 == hole then [(after, written)]
      else if next.2 == rule then [(after, (1 : ℝ≥0))]
      else []
    else
        if open_ == 1 then
          let novel := toNNReal ((rates.1 + rates.2.1 * toReal (tableCount state.2.1)) /
            (toReal (customers state.2.1) + rates.1))
          appendCells (reuses rates state rule)
            [((writeRule state.1 rule, (state.2.1, (([] : List ℕ), (true, [rule])))), novel * written)]
        else if open_ == 4 then
          if state.2.2.2.1 then
            [((writeRule state.1 rule, record state.2 rule hole), written * toNNReal rates.2.2),
              ((writeRule state.1 rule, record state.2 rule rule), written * toNNReal (1 - rates.2.2))]
          else [((writeRule state.1 rule, state.2), written)]
        else [((writeRule state.1 rule, record state.2 rule rule), written)]
  else []

/-- p(program | history, seating) as a score: the forward sum over the
program's derivations, each action after `run` at its chance, when the walk
closes within `bound` actions after `run`, and zero for a program that does
not begin with `run`. For a bound of at most eight and a seating of at most
`tableSlots - 1` fragments, it is the weight `libraryDraft` gives the
program. -/
ch def libraryChance (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2])
    (rates : ℝ × ℝ × ℝ) (bound : ℕ) (history : List ℕ) (seating : List (List ℕ × ℕ))
    (program : List ℕ) : ℝ≥0 :=
  let cells := foldr (fun (rule : ℕ) =>
      fun (cells : List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0)) =>
        foldr (fun (cell : ((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0) =>
            fun (next : List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0)) =>
              appendCells
                (foldr (fun (found : ((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0) =>
                    fun (scaled : List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0)) =>
                      (found.1, found.2 * cell.2) :: scaled)
                  ([] : List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0))
                  (successors symbols fresh rates bound cell.1 rule))
                next)
          ([] : List (((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0))
          cells)
    [(libraryBegin history seating, (1 : ℝ≥0))] (newerItems program)
  let first := oldestItem program
  let begun : ℝ≥0 := if first.1 then (if first.2 == 0 then 1 else 0) else 0
  begun * foldr (fun (cell : ((((List ℕ × ℕ) × List ℕ) × List ℕ) × (List (List ℕ × ℕ) × (List ℕ × (𝔹 × List ℕ)))) × ℝ≥0) =>
      fun (total : ℝ≥0) => total + cell.2 * closed cell.1.1.1.1.1)
    0 cells

/-- p(program | task, history, seating) up to its mass: a program from the
prior with the library, weighed by P[task | program]. -/
ch def librarySynthesis (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2])
    (rates : ℝ × ℝ × ℝ) (bound : ℕ) (history : List ℕ) (seating : List (List ℕ × ℕ))
    (task : List (List (ℕ × List (List ℕ)) × (List (List ℕ) × ℕ))) ⊢ Measure (List ℕ) := do
  let program ← libraryDraft symbols fresh rates bound history seating
  score (fit program task)
  return program

end RePPL.Examples.Traces
