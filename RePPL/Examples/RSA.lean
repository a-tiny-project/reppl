import RePPL.Ag.Inner
import Trust.Claim

/-! Rational Speech Acts three levels deep, at `α = 3/2`. Two equiprobable
meanings and two equiprobable utterances: utterance `false` is true of both
meanings and utterance `true` only of meaning `true`. The speaker reads the
literal listener's probability of its state as a value, and the pragmatic
listener reads the speaker's probability of the utterance, so each level holds
one exact table per law argument of the level below. A true utterance scores
`exp (3/2 · log L)`, `L` the literal listener's probability; a false one scores
zero, which the comparison `0 < L` decides on rationals before the logarithm is
read.
-/

set_option autoImplicit false

namespace RePPL.Examples.RSA

open Ch Ag Problib.Probability
open scoped Rat

def half : IntervalLiteral := ⟨⟨1 / 2, by decide +kernel⟩, by decide +kernel⟩

/-- Two equiprobable meanings. -/
ch def meaningPrior : Prob 𝔹 := do
  let draw ← uniform
  return draw < half

/-- Two equiprobable utterances. -/
ch def utterancePrior : Prob 𝔹 := do
  let draw ← uniform
  return draw < half

/-- The meanings the utterance is true of, equally weighted. -/
ch def literalListener (word : 𝔹) ⊢ Prob 𝔹 := normalize (do
  let state ← meaningPrior
  score (if word then (if state then 1 else 0) else 1)
  return state)

/-- Each utterance weighed by `L ^ (3/2)`, `L` the literal listener's
probability of the state given the utterance, and by zero where `L` is zero. -/
ch def speaker (state : 𝔹) ⊢ Prob 𝔹 := normalize (do
  let word ← utterancePrior
  let heard ← pure (prob (literalListener word) state)
  let logarithm ← log (toReal heard)
  let utility ← exp ((3 /. 2) * logarithm)
  score (if 0 < heard then toNNReal utility else 0)
  return word)

/-- Each meaning weighed by the speaker's probability of the utterance. -/
ch def pragmaticListener (word : 𝔹) ⊢ Prob 𝔹 := normalize (do
  let state ← meaningPrior
  score (prob (speaker state) word)
  return state)

/-! ### The laws

Each law is the singleton weight of a level at a law argument, under every
interpretation of the program read at that argument. The weights are exact
terms: Bayes quotients over the priors' `1/2`, with `c = exp (3/2 · log (1/2))`
the speaker's utility of a literal probability of `1/2`. The simplified forms
in the docstrings are field algebra on those quotients; the theorems state the
quotients. -/

section Laws

open Semantics Problib.Measure Problib.Real

/-- The program at a closed law argument. -/
private def atArgument (program : [𝔹] ⊢ Prob 𝔹) (argument : Bool) : ⊢ Prob 𝔹 :=
  .bind (.ret (.bool argument)) program

/-- A closed Boolean program's mass at a point is its exact table's weight
there. -/
private theorem singleton_weight {source : Code [] .prob .bool} (table : ExactTable source)
    {environment : FirstOrderContext []} (interpretation : Interpretation environment .bool source)
    (state : Bool) :
    ⟦interpretation⟧ () (Set.singleton state) =
      ENNReal.finite (table.val.weightWhere fun (value : Bool) => value == state).denote := by
  rw [table.sound interpretation, Finite.embedTable]
  exact Finite.Table.toMeasure_map_weightWhere _ table.val _
    (FirstOrder.bool.singleton_measurable state) (fun (value : Bool) => value == state)
    fun _ _ => (beq_iff_eq (α := Bool)).symm

/-- `exp (3/2 · log (1/2))`, the utility of a literal probability of `1/2`. -/
def utility : Finite.Term := .exp (.mul (.rat (3 / 2)) (.log (.rat (1 / 2))))

/-- The literal listener's probability of a state given a word: `1/2` at
either state for the word `false`, and `1` at `true` and `0` at `false` for the
word `true`. -/
def literalLaw : Bool → Bool → Finite.Term
  | false, _ => .rat (1 / 2)
  | true, true => .rat 1
  | true, false => .rat 0

/-- The speaker's probability of a word given a state. At the state `true` it
is `(1/2 · c) / (1/2 · c + 1/2)` for the word `false`, which simplifies to
`c / (1 + c)`, and `(1/2) / (1/2 · c + 1/2)` for the word `true`, which
simplifies to `1 / (1 + c)`. At the state `false` it is `1` for the word
`false` and `0` for the word `true`, which is false there and scores zero. -/
def speakerLaw : Bool → Bool → Finite.Term
  | true, false =>
    .div (.mul (.rat (1 / 2)) utility) (.add (.mul (.rat (1 / 2)) utility) (.rat (1 / 2)))
  | true, true => .div (.rat (1 / 2)) (.add (.mul (.rat (1 / 2)) utility) (.rat (1 / 2)))
  | false, false => .rat 1
  | false, true => .rat 0

/-- The pragmatic listener's probability of a state given a word, with
`s = (1/2 · c) / (1/2 · c + 1/2)` the speaker's probability of the word `false`
at the state `true`. For the word `false` it is `(1/2 · s) / (1/2 + 1/2 · s)`
at the state `true`, which simplifies to `c / (1 + 2c)`, and
`(1/2) / (1/2 + 1/2 · s)` at the state `false`, which simplifies to
`(1 + c) / (1 + 2c)`. For the word `true` it is `1` at `true` and `0` at
`false`. -/
def pragmaticLaw : Bool → Bool → Finite.Term
  | false, true =>
    .div (.mul (.rat (1 / 2)) (speakerLaw true false))
      (.add (.rat (1 / 2)) (.mul (.rat (1 / 2)) (speakerLaw true false)))
  | false, false =>
    .div (.rat (1 / 2)) (.add (.rat (1 / 2)) (.mul (.rat (1 / 2)) (speakerLaw true false)))
  | true, true => .rat 1
  | true, false => .rat 0

private def literalTable : (word : Bool) → ExactTable (atArgument literalListener word)
  | false => by derive
  | true => by derive

private def speakerTable : (state : Bool) → ExactTable (atArgument speaker state)
  | false => by derive
  | true => by derive

private def pragmaticTable : (word : Bool) → ExactTable (atArgument pragmaticListener word)
  | false => by derive
  | true => by derive

/-- The literal listener's mass at every state, for every word, is the exact
term `literalLaw word state`. -/
@[trust_claim] theorem literalListener_law (word state : Bool)
    {environment : FirstOrderContext []}
    (interpretation : Interpretation environment .bool (.bind (.ret (.bool word)) literalListener)) :
    ∃ weight : Finite.NNTerm, weight.val = literalLaw word state ∧
      ⟦interpretation⟧ () (Set.singleton state) = ENNReal.finite weight.denote :=
  ⟨_, by cases word <;> cases state <;> decide +kernel,
    singleton_weight (literalTable word) interpretation state⟩

/-- The speaker's mass at every word, for every state, is the exact Bayes
quotient `speakerLaw state word`. The word that is false of the state has mass
zero. -/
@[trust_claim] theorem speaker_law (state word : Bool) {environment : FirstOrderContext []}
    (interpretation : Interpretation environment .bool (.bind (.ret (.bool state)) speaker)) :
    ∃ weight : Finite.NNTerm, weight.val = speakerLaw state word ∧
      ⟦interpretation⟧ () (Set.singleton word) = ENNReal.finite weight.denote :=
  ⟨_, by cases state <;> cases word <;> decide +kernel,
    singleton_weight (speakerTable state) interpretation word⟩

/-- The pragmatic listener's mass at every state, for every word, is the exact
Bayes quotient `pragmaticLaw word state`. -/
@[trust_claim] theorem pragmaticListener_law (word state : Bool)
    {environment : FirstOrderContext []}
    (interpretation :
      Interpretation environment .bool (.bind (.ret (.bool word)) pragmaticListener)) :
    ∃ weight : Finite.NNTerm, weight.val = pragmaticLaw word state ∧
      ⟦interpretation⟧ () (Set.singleton state) = ENNReal.finite weight.denote :=
  ⟨_, by cases word <;> cases state <;> decide +kernel,
    singleton_weight (pragmaticTable word) interpretation state⟩

end Laws

end RePPL.Examples.RSA
