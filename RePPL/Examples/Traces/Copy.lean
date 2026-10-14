import RePPL.Examples.Traces.Walk
import RePPL.Distributions.Normal.Density

/-! The copy module of the traces model (leaf, session so far → piece). Each
piece of text the walk writes is drawn by the walk or copied from a piece
written or read earlier in the session. Agents name the paths
and identifiers they have already seen, in their own programs and in the
outputs those programs printed, so most pieces repeat an earlier one.

A piece is a rule of `Word` (`Walk`), the rule's code less twelve: `0`
lib/walk.lean, `1` test, `2` the, `3` fails, `4` passes, `5` pass, `6` does,
`7` fix and `8` at. The history is every piece before the
current one, newest first: the pieces of earlier steps' programs and prose, the
outputs of their programs, and the pieces of the current step so far. The
model conditions on the outputs, so they enter the history and are never
scored.

At `Word`, a piece has one source among the vocabulary and each piece of the
history, and the source is a hidden variable. The vocabulary weighs
`exp ⟨fresh, context⟩`, with `fresh` a vector of its own, and the history's
`j`-th piece weighs `exp ⟨vector, context⟩`, with its rule's vector: attention,
log-linear in the vectors. The vocabulary draws by the walk's softmax at `Word`,
and a copy writes its source's piece. Summing out the source is a finite sum,
so a piece's chance is the mixture

    (g · vocabulary(piece) + Σⱼ aⱼ · [historyⱼ = piece]) / (g + Σⱼ aⱼ)

and a trace's likelihood stays exact. Every other nonterminal chooses its rule
by the walk's softmax.

A piece the vocabulary does not hold, such as a line number or a path that only
an output printed, is still written by copying. Its action is the code twelve
past the piece, which `Walk` reads as a `Word` rule with no lane. The vocabulary
gives it zero, attention gives it its share at the zero vector, and the chances
of the vocabulary's rules and of those codes still sum to one. This is how the
model writes a name it has seen but never learned. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- A `Word` rule's piece. -/
ch def piece (rule : ℕ) : ℕ := rule - 12

/-- A vector's weight at a context, `exp ⟨vector, context⟩`. The vocabulary
weighs `weigh fresh c`. -/
ch def weigh (embedding : ℝ^[2]) (c : ℝ^[2]) : ℝ :=
  toReal (exp (∑ d : Fin [2], embedding[d] * c[d]) : ℝ>0)

/-- The attention weight of a piece of the history at a context: its rule's
vector weighed, and the zero vector's weight, one, for a piece the vocabulary
does not hold. -/
ch def attention (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (c : ℝ^[2]) (seen : ℕ) : ℝ :=
  weigh ⟨(d : Fin [2]) ↦
    ∑ r : Fin [21], if ruleCodes[r] == seen + 12 then symbols.1[r][d] else 0⟩ c

/-- The copy weights of the history at a context: the total weight of the
pieces equal to `target`, and the total weight of all of them. -/
ch def copyWeights (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (c : ℝ^[2]) (history : List ℕ)
    (target : ℕ) : ℝ × ℝ :=
  foldr (fun (seen : ℕ) => fun (sums : ℝ × ℝ) =>
      let a := attention symbols c seen
      (sums.1 + (if seen == target then a else 0), sums.2 + a))
    (0, 0) history

/-- The chance of a `Word` rule given the history: the vocabulary's draw and
each copy, with the source summed out. It is zero for any other rule. -/
ch def pieceChance (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (history : List ℕ)
    (previous : ℕ) (rule : ℕ) : ℝ≥0 :=
  let c := context symbols 4 previous
  let g := weigh fresh c
  let copies := copyWeights symbols c history (piece rule)
  if lhs rule == 4 then
    toNNReal ((g * toReal (chance symbols 4 previous rule) + copies.1) / (g + copies.2))
  else 0

/-- The chance of an action: by copying or the vocabulary at `Word`, and by the
walk's softmax elsewhere. -/
ch def copyChance (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (history : List ℕ)
    (open_ : ℕ) (previous : ℕ) (rule : ℕ) : ℝ≥0 :=
  if open_ == 4 then pieceChance symbols fresh history previous rule
  else chance symbols open_ previous rule

/-- The history after an action: its piece on top when it writes one. -/
ch def remember (history : List ℕ) (rule : ℕ) : List ℕ :=
  if lhs rule == 4 then piece rule :: history else history

/-- The parse state after actions walked from `start`, a stack and the rule
before it, after `history`, with their probability. The state is the stack,
the previous rule and the history. The actions are listed newest first. -/
ch def copyFrom (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (history : List ℕ)
    (start : List ℕ × ℕ) (actions : List ℕ) : ((List ℕ × ℕ) × List ℕ) × ℝ≥0 :=
  foldr (fun (rule : ℕ) => fun (state : ((List ℕ × ℕ) × List ℕ) × ℝ≥0) =>
      (((rewrite state.1.1.1 rule, rule), remember state.1.2 rule),
        state.2 * copyChance symbols fresh state.1.2 (top state.1.1.1) state.1.1.2 rule))
    ((start, history), 1) actions

/-- The parse state after a step's actions, walked from `Step` after
`history`, with their probability. -/
ch def copyParse (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2]) (history : List ℕ)
    (actions : List ℕ) : ((List ℕ × ℕ) × List ℕ) × ℝ≥0 :=
  copyFrom symbols fresh history ([0], 21) actions

/-- The history after a trace and the trace's likelihood. Each step is its
actions and the output of the program it ran, both newest first. A step must
close every nonterminal it opened, and its output joins the history unscored. -/
ch def copyLikelihood (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (fresh : ℝ^[2])
    (steps : List (List ℕ × List ℕ)) : List ℕ × ℝ≥0 :=
  foldr (fun (step : List ℕ × List ℕ) => fun (state : List ℕ × ℝ≥0) =>
      let parsed := copyParse symbols fresh state.1 step.1
      (append step.2 parsed.1.2, state.2 * parsed.2 * closed parsed.1.1.1))
    ([], 1) steps

/-- The symbol vectors and the vocabulary's vector given a trace. -/
ch def copying (steps : List (List ℕ × List ℕ)) ⊢
    Measure (((ℝ^[2])^[21] × (ℝ^[2])^[6]) × ℝ^[2]) := do
  let symbols ← prior
  let fresh ← vector
  score (copyLikelihood symbols fresh steps).2
  return (symbols, fresh)

end RePPL.Examples.Traces
