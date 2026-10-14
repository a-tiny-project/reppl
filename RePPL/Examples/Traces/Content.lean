import RePPL.Examples.Traces.Speaker

/-! The content module of the traces model (what is known, goal → meaning): the
meaning a report conveys. It is a softmax over the facts that hold in what is
known (`Facts`), each weighed by `exp ⟨θ, features⟩`, with two features:

- whether the fact concerns the goal. Every outcome concerns know(passes),
  learning whether the test passes. A pass, and the line a failure names,
  concern make(passes), fixing it.
- whether the latest output established it, which is how recent it is.

A fact that does not hold weighs zero. The plan's content also reads the belief
over causes, which waits on the causes module.

Content chooses a fact φ, and the report's meaning is say(φ). A report's
probability sums over the facts content may choose: each fact's chance times
the speaker's probability of the report's words given say(φ) (`Speaker`).
`contentNext` samples the meaning. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- Each fact lane's code. -/
def factCode : Fin 3 → Nat := fun fact => fact.val

/-- The code of each fact lane. -/
ch def factCodes : ℕ^[3] := factCode

/-- Whether a fact concerns a goal. Every goal here is about passes. -/
ch def concerns (goal : ℕ × ℕ) (fact : ℕ) : 𝔹 :=
  if goal.1 == 1 then true else if goal.1 == 2 then 0 < fact else false

/-- Each fact's weight: `exp (θ₁ · concerns + θ₂ · recent)` where it holds. -/
ch def contentWeights (θ : ℝ × ℝ) (known : (ℕ × List ℕ) × 𝔹) (goal : ℕ × ℕ) : ℝ≥0^[3] :=
  ⟨(f : Fin [3]) ↦
    if holds known factCodes[f] then
      toNNReal (exp (θ.1 * (if concerns goal factCodes[f] then 1 else 0) +
        θ.2 * (if known.2 then 1 else 0)) : ℝ>0)
    else 0⟩

/-- Content's chance of a fact. -/
ch def content (θ : ℝ × ℝ) (known : (ℕ × List ℕ) × 𝔹) (goal : ℕ × ℕ) (fact : ℕ) : ℝ≥0 :=
  let w := contentWeights θ known goal
  toNNReal (toReal (∑ f : Fin [3], if factCodes[f] == fact then w[f] else 0) /
    toReal (∑ f : Fin [3], w[f]))

/-- Content's sampler: a fact by its weight, and the meaning that says it. -/
ch def contentNext (θ : ℝ × ℝ) (known : (ℕ × List ℕ) × 𝔹) (goal : ℕ × ℕ) ⊢
    Prob (ℕ × ℕ) := do
  let lane ← prim (Prim.categorical 3 inferInstance false) (contentWeights θ known goal)
  return (0, factCodes[lane])

/-- A report's probability: each fact's chance times the speaker's probability
of the report's items, newest first, given say(φ). -/
ch def report (θ : ℝ × ℝ) (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ)
    (known : (ℕ × List ℕ) × 𝔹) (goal : ℕ × ℕ) (items : List ℕ) : ℝ≥0 :=
  ∑ f : Fin [3], content θ known goal factCodes[f] *
    speak weights rationality cost known.1.2 (0, factCodes[f]) items

end RePPL.Examples.Traces
