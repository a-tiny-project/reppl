import RePPL.Ch.Surface.Notation
import RePPL.Distributions.Normal.Density

/-! The walk module of the traces model (nonterminal, context → tree), with the
symbol vectors it shares. It spells what an agent writes as a walk through its
parse, each choice log-linear in the vectors. The traces model predicts what a
coding agent writes and runs, given what it has seen, with no language model
inside, and the walk is its lowest layer. A trace is a list of steps. A step
either runs a program and reads its output, or says a piece of prose. The model
generates the program and the prose, and conditions on the output, which it
never generates.

Programs are written in a mini shell: commands, flags, words and pipes. A step
has one derivation, and each action of the walk applies one rule to the leftmost open nonterminal: the walk visits the
syntax tree in prefix order. A parse state is the stack of open nonterminals,
top first. Six nonterminals and twenty-one rules:

    0 Step    → run Command More      8 Args  → Word Args       16 Word → passes
    1 Step    → say Prose             9 Args  → (end)           17 Word → pass
    2 Command → cat Args             10 Prose → Word Prose      18 Word → does
    3 Command → rg Args              11 Prose → (end)           19 Word → fix
    4 Command → head Args            12 Word  → lib/walk.lean   20 Word → at
    5 More    → | Command More       13 Word  → test
    6 More    → (end)                14 Word  → the
    7 Args    → -n Args              15 Word  → fails

Every piece of text, a path in a program or a word of prose, is a rule of
`Word`, and every code from twelve up is read as one, so a code past the last
rule is a piece the vocabulary does not hold. So `cat lib/walk.lean | head -n`
is the walk `0 2 8 12 9 5 4 7 9 6` and `say the test fails` is
`1 10 14 10 13 10 15 11`. A step lists its actions newest first, as a history
grows by `::`.

The grammar is unambiguous by its rules alone. It is LL(1): the rules of each
nonterminal begin with distinct terminals, except one empty rule, and no
terminal that begins one of those rules can follow the nonterminal. A trace marks where
each step ends. So each step's text has exactly one derivation, a tree and its
text determine each other, and a step's likelihood is the exact probability of
its text. A grammar that resolves conflicts by precedence, as tree-sitter's
grammars do, breaks this: the walk can emit a tree the parser never returns
for its text, and the likelihood of the parsed tree is then only a lower bound
on the text's probability.

Every rule and every nonterminal has a vector in ℝ², drawn from a standard
Gaussian lane by lane (`prior`). The walk's context at a state is the vector of
the nonterminal on top of the stack plus the vector of the previous action
(zero before the first). A rule applies only to its own nonterminal, and the
legal ones weigh `exp ⟨vector, context⟩`, so the chance of an action is their
softmax. The likelihood of a step (`likelihood`) is a fold over its observed
actions: each multiplies in its chance and rewrites the stack, and the step
must end with the stack empty.

Actions and nonterminals are naturals, as DreamCoder's tokens are, because a
step is runtime data. A vector is read at a natural by a sum over the lanes
that matches each lane's code. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch Distributions.Normal.Polar.Family

/-- Each lane's code. -/
def ruleCode : Fin 21 → Nat := fun lane => lane.val
def nonterminalCode : Fin 6 → Nat := fun lane => lane.val

/-- The code of each rule lane. -/
ch def ruleCodes : ℕ^[21] := ruleCode

/-- The code of each nonterminal lane. -/
ch def nonterminalCodes : ℕ^[6] := nonterminalCode

/-- The nonterminal a rule rewrites. -/
ch def lhs (rule : ℕ) : ℕ :=
  if rule < 2 then 0 else if rule < 5 then 1 else if rule < 7 then 2
  else if rule < 10 then 3 else if rule < 12 then 5 else 4

/-- The nonterminals a rule opens, leftmost first. -/
ch def opens (rule : ℕ) : List ℕ :=
  if rule == 0 then [1, 2]
  else if rule == 1 then [5]
  else if rule < 5 then [3]
  else if rule == 5 then [1, 2]
  else if rule == 6 then []
  else if rule == 7 then [3]
  else if rule == 8 then [4, 3]
  else if rule == 9 then []
  else if rule == 10 then [4, 5]
  else []

/-- `front` followed by `back`. -/
ch def append (front : List ℕ) (back : List ℕ) : List ℕ :=
  foldr (fun (head : ℕ) => fun (rest : List ℕ) => head :: rest) back front

/-- The open nonterminal on top of the stack, and `6`, which no rule rewrites,
on an empty stack. -/
ch def top (stack : List ℕ) : ℕ :=
  match stack with
  | [] => 6
  | head :: rest => head

/-- The stack after a rule rewrites its top. -/
ch def rewrite (stack : List ℕ) (rule : ℕ) : List ℕ :=
  match stack with
  | [] => []
  | head :: rest => append (opens rule) rest

/-- The context at a parse state: the top nonterminal's vector plus the previous
rule's. A code with no lane, such as `21` before the first action, reads the
zero vector. -/
ch def context (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (open_ : ℕ) (previous : ℕ) : ℝ^[2] :=
  ⟨(d : Fin [2]) ↦
    (∑ n : Fin [6], if nonterminalCodes[n] == open_ then symbols.2[n][d] else 0) +
    (∑ r : Fin [21], if ruleCodes[r] == previous then symbols.1[r][d] else 0)⟩

/-- Each rule's weight at a parse state: `exp ⟨vector, context⟩` when it
rewrites the open nonterminal, and zero otherwise. -/
ch def weights (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (open_ : ℕ) (previous : ℕ) : ℝ^[21] :=
  let c := context symbols open_ previous
  ⟨(r : Fin [21]) ↦ if lhs ruleCodes[r] == open_ then
    toReal (exp (∑ d : Fin [2], symbols.1[r][d] * c[d]) : ℝ>0) else 0⟩

/-- The chance of an action at a parse state: its rule's share of the weights.
It is zero for a rule that does not rewrite the open nonterminal, and on an
empty stack. -/
ch def chance (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (open_ : ℕ) (previous : ℕ)
    (rule : ℕ) : ℝ≥0 :=
  let w := weights symbols open_ previous
  toNNReal ((∑ r : Fin [21], if ruleCodes[r] == rule then w[r] else 0) /
    ∑ r : Fin [21], w[r])

/-- One when the stack is empty, and zero otherwise. -/
ch def closed (stack : List ℕ) : ℝ≥0 :=
  match stack with
  | [] => 1
  | head :: rest => 0

/-- The parse state after a step's actions walked from the stack `start`, with
their probability. The state is the stack and the previous rule. The actions are listed newest first, as a
history grows by `::`, so the right fold walks them oldest first. -/
ch def parse (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (start : List ℕ) (actions : List ℕ) :
    (List ℕ × ℕ) × ℝ≥0 :=
  foldr (fun (rule : ℕ) => fun (state : (List ℕ × ℕ) × ℝ≥0) =>
      ((rewrite state.1.1 rule, rule), state.2 * chance symbols (top state.1.1) state.1.2 rule))
    ((start, 21), 1) actions

/-- The likelihood of one step's program or prose: the probability of its
actions walked from the stack `start`, usually `[0]`, when the walk closes every
nonterminal on it, and zero otherwise. -/
ch def likelihood (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (start : List ℕ) (actions : List ℕ) :
    ℝ≥0 :=
  let parsed := parse symbols start actions
  parsed.2 * closed parsed.1.1

/-- One step, scored by its likelihood. -/
ch def walk (symbols : (ℝ^[2])^[21] × (ℝ^[2])^[6]) (start : List ℕ) (actions : List ℕ) ⊢
    Measure Unit :=
  score (likelihood symbols start actions)

/-- The origin of ℝ², each vector's prior mean. -/
ch def origin : ℝ^[2] := ⟨(d : Fin [2]) ↦ 0⟩

/-- One symbol's vector: a standard Gaussian in each lane. -/
ch def vector ⊢ Prob (ℝ^[2]) := vmap origin fun (mean : ℝ) => gaussian (mean, 1)

/-- One slot per rule and per nonterminal, for `vmap` to draw over. -/
ch def ruleSlots : ℝ^[21] := ⟨(r : Fin [21]) ↦ 0⟩
ch def nonterminalSlots : ℝ^[6] := ⟨(n : Fin [6]) ↦ 0⟩

/-- The symbol vectors' prior. -/
ch def prior ⊢ Prob ((ℝ^[2])^[21] × (ℝ^[2])^[6]) := do
  let rules ← vmap ruleSlots fun (slot : ℝ) => vector
  let nonterminals ← vmap nonterminalSlots fun (slot : ℝ) => vector
  return (rules, nonterminals)

/-- The symbol vectors given a trace. Each step is its actions, walked from
`Step`, and the output of the program it ran, empty after prose. The model
conditions on the outputs, so they enter no score here. -/
ch def traces (steps : List (List ℕ × List ℕ)) ⊢ Measure ((ℝ^[2])^[21] × (ℝ^[2])^[6]) := do
  let symbols ← prior
  for step in steps do
    walk symbols [0] step.1
  return symbols

end RePPL.Examples.Traces
