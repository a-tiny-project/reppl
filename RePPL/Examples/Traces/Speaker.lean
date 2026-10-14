import RePPL.Examples.Traces.Lexicon

/-! The speaker module of the traces model (meaning, session so far → words),
incremental Rational Speech Acts (Cohn-Gordon, Goodman and Potts 2019). The
speaker says its words one item at a time, and weighs each next item by three
factors:

    S1(x | m, said) ∝ S0(x | m, said) · L0(m | said, x)^α · exp (−κ · cost x)

`S0` is the literal speaker (`Lexicon`), and `L0` the literal listener. The
literal listener believes each meaning in proportion to the literal speaker's
probability of the items said so far, among the meanings of the same kind:
assertions for a report, goals for an instruction. `cost x` is one for a piece and
zero for the end, `κ` is the cost per word, and `α` is the speaker's
rationality: how strongly it favors items the literal listener reads
correctly.

Cohn-Gordon et al.'s word-level speaker drops the factor `S0` and keeps it
only to choose the candidates. Here the lexicon is learned and its weights are
not uniform, and without `S0` they would shape nothing the speaker says. Neural
RSA speakers keep the base speaker's probability for the same reason (Andreas
and Klein 2016). The two speakers agree wherever `S0` is uniform over its
candidates.

The power is `L0^α = exp (α · log L0)`, and a belief of zero stays zero. At
`α = 1` it is the belief itself, and the exact evaluator simplifies the power
away, so the speaker's chances at rationality one are rationals.

Each sum is over the lexicon's pairs. `S0(x | m, said)` is the weight of the
meaning's consistent pairs that say `x` next, over the weight of all its
consistent pairs. So the speaker's normalizer is a sum over pairs, each pair
weighed by its weight times the other two factors at the item it says next,
and no sum runs over whole utterances. The step function is `Lexicon`'s
`advance`, and `speakNext` samples the next item. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- The mode and fact of each meaning lane: say(fails), say(passes),
say(failsAt), know(passes) and make(passes). -/
def meaningModeCode : Fin 5 → Nat := fun meaning =>
  match meaning.val with
  | 3 => 1
  | 4 => 2
  | _ => 0
def meaningFactCode : Fin 5 → Nat := fun meaning =>
  match meaning.val with
  | 0 => 0
  | 2 => 2
  | _ => 1

/-- The mode of each meaning lane. -/
ch def meaningModes : ℕ^[5] := meaningModeCode

/-- The fact of each meaning lane. -/
ch def meaningFacts : ℕ^[5] := meaningFactCode

/-- Whether a meaning is of a mode's kind: both assertions or both goals. -/
ch def kin (meaning : ℕ × ℕ) (mode : ℕ) : 𝔹 :=
  if meaning.1 == 0 then mode == 0 else 0 < mode

/-- The literal listener's belief in a meaning after the items said so far. -/
ch def listener0 (weights : ℝ>0^[7]) (state : (𝔹 × List ℕ)^[7]) (meaning : ℕ × ℕ) : ℝ≥0 :=
  toNNReal (toReal (spoken weights state meaning) /
    toReal (∑ m : Fin [5],
      if kin meaning meaningModes[m] then
        spoken weights state (meaningModes[m], meaningFacts[m])
      else 0))

/-- A belief raised to the rationality: `exp (α · log belief)`, and zero for
a belief of zero. -/
ch def sharpened (rationality : ℝ) (belief : ℝ≥0) : ℝ≥0 :=
  match toPositive? (toReal belief) with
  | inl none => 0
  | inr p => toNNReal (exp (rationality * log p) : ℝ>0)

/-- The cost factor of an item: `exp (−κ)` for a piece, and one for the end. -/
ch def effort (cost : ℝ) (item : ℕ) : ℝ≥0 :=
  toNNReal (exp (-cost * (if item == 11 then 0 else 1)) : ℝ>0)

/-- Each pair's pull on the next item: its weight among the meaning's
consistent pairs, times the listener's belief raised to the rationality and
the cost factor at the item it says next. -/
ch def pulls (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (state : (𝔹 × List ℕ)^[7])
    (meaning : ℕ × ℕ) : ℝ≥0^[7] :=
  let lanes := consistent weights state meaning
  ⟨(p : Fin [7]) ↦
    let item := upcoming state[p].2
    lanes[p] * sharpened rationality (listener0 weights (advance state item) meaning) *
      effort cost item⟩

/-- The speaker's chance of the next item, given a meaning and the items said
so far. -/
ch def speaker (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (state : (𝔹 × List ℕ)^[7])
    (meaning : ℕ × ℕ) (item : ℕ) : ℝ≥0 :=
  let pull := pulls weights rationality cost state meaning
  toNNReal (toReal (∑ p : Fin [7], if upcoming state[p].2 == item then pull[p] else 0) /
    toReal (∑ p : Fin [7], pull[p]))

/-- The speaker's sampler for the next item: a pair by its pull, and the item
it says next. -/
ch def speakNext (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (state : (𝔹 × List ℕ)^[7])
    (meaning : ℕ × ℕ) ⊢ Prob ℕ := do
  let lane ← prim (Prim.categorical 7 inferInstance false)
    (pulls weights rationality cost state meaning)
  return upcoming state[lane].2

/-- The speaker's probability of whole words, given a meaning and the failing
line `Facts` read: the product of its chance of each item, through the step
function. The items are listed newest first, and the right fold reads them
oldest first. -/
ch def speak (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (line : List ℕ) (meaning : ℕ × ℕ)
    (items : List ℕ) : ℝ≥0 :=
  (foldr (fun (item : ℕ) => fun (said : (𝔹 × List ℕ)^[7] × ℝ≥0) =>
      (advance said.1 item, said.2 * speaker weights rationality cost said.1 meaning item))
    (unsaid line, (1 : ℝ≥0)) items).2

end RePPL.Examples.Traces
