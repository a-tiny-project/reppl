import RePPL.Examples.Traces.Facts

/-! The lexicon module of the traces model (meaning → phrase), the literal
speaker. It pairs meanings with phrases, and each pair has a weight. Given a
meaning, the literal speaker says the phrase of one of its pairs, drawn in
proportion to the weights. The weights are shared parameters, and this toy
lexicon is written by hand.

A meaning is a mode applied to a fact (`Facts`): say(φ) asserts φ, and
know(φ) and make(φ) are goals. Seven pairs:

    pair  meaning          phrase
    0     say(fails)       the test fails
    1     say(failsAt)     the test fails
    2     say(failsAt)     the test fails at ⟨line⟩
    3     say(passes)      the test passes
    4     know(passes)     does the test pass
    5     make(passes)     does the test pass
    6     make(passes)     fix the test

Pair 2 has a hole for an entity, the line the test fails at. It holds the line
`Facts` read, a piece the vocabulary need not hold, which the agent writes by
copying it from the output (`Copy`).

A phrase is written as the walk's text choices at `Prose` (`Walk`): each piece
is its `Word` rule, the code twelve past it, and `11`, Prose's empty rule, ends
the phrase. These are the items the speaker says, one at a time.

The step function keeps, for each pair, whether its phrase begins with the
items said so far and what remains of it. The literal speaker's probability of
the items so far, given a meaning, is the weight of the meaning's pairs that
remain consistent over the weight of all of them (`spoken`). Its chance of the
next item is the ratio of that probability with the item to that without
(`literal`). The literal listener of `Speaker` reads `spoken`, and these prefix
probabilities are all it needs. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- Each pair's code, and the mode and fact of the meaning it pairs. -/
def pairCode : Fin 7 → Nat := fun pair => pair.val
def pairModeCode : Fin 7 → Nat := fun pair =>
  match pair.val with
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | _ => 0
def pairFactCode : Fin 7 → Nat := fun pair =>
  match pair.val with
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | _ => 1

/-- The code of each pair lane. -/
ch def pairCodes : ℕ^[7] := pairCode

/-- The mode of each pair lane's meaning. -/
ch def pairModes : ℕ^[7] := pairModeCode

/-- The fact of each pair lane's meaning. -/
ch def pairFacts : ℕ^[7] := pairFactCode

/-- Each piece's `Word` rule, in order. -/
ch def words (pieces : List ℕ) : List ℕ :=
  foldr (fun (piece : ℕ) => fun (rest : List ℕ) => (piece + 12) :: rest) ([] : List ℕ) pieces

/-- A pair's phrase, in reading order, as `Word` rules. Pair 2's hole holds
`line`. -/
ch def phrase (pair : ℕ) (line : List ℕ) : List ℕ :=
  if pair < 2 then [14, 13, 15]
  else if pair == 2 then append [14, 13, 15, 20] (words line)
  else if pair == 3 then [14, 13, 16]
  else if pair < 6 then [18, 14, 13, 17]
  else [19, 14, 13]

/-- Before anything is said: every pair consistent, with its whole phrase to
say. -/
ch def unsaid (line : List ℕ) : (𝔹 × List ℕ)^[7] :=
  ⟨(p : Fin [7]) ↦ (true, phrase pairCodes[p] line)⟩

/-- The step function: each pair after one more item. A pair stays consistent
when the item is the next piece of its phrase, or `11` once its phrase is
said. -/
ch def advance (state : (𝔹 × List ℕ)^[7]) (item : ℕ) : (𝔹 × List ℕ)^[7] :=
  ⟨(p : Fin [7]) ↦
    match state[p].2 with
    | [] => (state[p].1 && item == 11, ([] : List ℕ))
    | head :: rest => (state[p].1 && head == item, rest)⟩

/-- The item a pair says next: the next piece of its phrase, or `11`. -/
ch def upcoming (remaining : List ℕ) : ℕ :=
  match remaining with
  | [] => 11
  | head :: rest => head

/-- A meaning's weight on each pair lane, among the pairs still consistent. -/
ch def consistent (weights : ℝ>0^[7]) (state : (𝔹 × List ℕ)^[7]) (meaning : ℕ × ℕ) :
    ℝ≥0^[7] :=
  ⟨(p : Fin [7]) ↦
    if pairModes[p] == meaning.1 && pairFacts[p] == meaning.2 && state[p].1 then
      toNNReal weights[p]
    else 0⟩

/-- The literal speaker's probability of the items said so far, given a
meaning. -/
ch def spoken (weights : ℝ>0^[7]) (state : (𝔹 × List ℕ)^[7]) (meaning : ℕ × ℕ) : ℝ≥0 :=
  toNNReal (toReal (∑ p : Fin [7], (consistent weights state meaning)[p]) /
    toReal (∑ p : Fin [7], (consistent weights (unsaid ([] : List ℕ)) meaning)[p]))

/-- The literal speaker's chance of the next item, given a meaning and the
items said so far. -/
ch def literal (weights : ℝ>0^[7]) (state : (𝔹 × List ℕ)^[7]) (meaning : ℕ × ℕ) (item : ℕ) :
    ℝ≥0 :=
  toNNReal (toReal (spoken weights (advance state item) meaning) /
    toReal (spoken weights state meaning))

/-- The literal speaker's sampler for the next item: a pair among the
meaning's consistent ones, by weight, and the item it says next. -/
ch def literalNext (weights : ℝ>0^[7]) (state : (𝔹 × List ℕ)^[7]) (meaning : ℕ × ℕ) ⊢
    Prob ℕ := do
  let lane ← prim (Prim.categorical 7 inferInstance false) (consistent weights state meaning)
  return upcoming state[lane].2

end RePPL.Examples.Traces
