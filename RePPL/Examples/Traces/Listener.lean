import RePPL.Examples.Traces.Speaker

/-! The listener module of the traces model (instruction, previous goal →
goal), RSA's pragmatic listener (Frank and Goodman 2012). The agent takes an
instruction to ask for the goal that best explains it: each candidate goal is
weighed by its prior times the speaker's probability of the instruction if that
were the goal,

    L1(g | instruction, previous) ∝ prior(g | previous) · S1(instruction | g)

The agent assumes the person speaks with its own lexicon and speaker
(`Speaker`). The goals are know(passes), to learn whether the test passes, and
make(passes), to fix it (`Facts`). The prior favors keeping the previous goal:
it weighs that goal by `stay` and every other by one. Before the first
instruction, the previous goal is `noGoal`, which favors neither.

An instruction is given text, so it is never scored. Its items are listed
newest first, as the speaker's are. The step function is the listener itself,
from the previous goal and the next instruction to the goal, and `listenNext`
samples it. -/

set_option autoImplicit false

namespace RePPL.Examples.Traces

open Ch

/-- The previous goal before any instruction: say(fails), which asserts and
is no goal. -/
ch def noGoal : ℕ × ℕ := (0, 0)

/-- Each goal lane's mode: know and make, each applied to passes. -/
def goalModeCode : Fin 2 → Nat := fun goal => goal.val + 1

/-- The mode of each goal lane. -/
ch def goalModes : ℕ^[2] := goalModeCode

/-- Whether a goal lane is a goal. -/
ch def isGoal (mode : ℕ) (goal : ℕ × ℕ) : 𝔹 := goal.1 == mode && goal.2 == 1

/-- Each goal's weight after an instruction: its prior times the speaker's
probability of the instruction. -/
ch def goalWeights (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (stay : ℝ>0)
    (previous : ℕ × ℕ) (instruction : List ℕ) : ℝ≥0^[2] :=
  ⟨(g : Fin [2]) ↦
    (if isGoal goalModes[g] previous then toNNReal stay else 1) *
      speak weights rationality cost ([] : List ℕ) (goalModes[g], 1) instruction⟩

/-- The listener's belief in a goal after an instruction. -/
ch def listener (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (stay : ℝ>0)
    (previous : ℕ × ℕ) (instruction : List ℕ) (goal : ℕ × ℕ) : ℝ≥0 :=
  let w := goalWeights weights rationality cost stay previous instruction
  toNNReal (toReal (∑ g : Fin [2], if isGoal goalModes[g] goal then w[g] else 0) /
    toReal (∑ g : Fin [2], w[g]))

/-- The listener's sampler: a goal by its weight. -/
ch def listenNext (weights : ℝ>0^[7]) (rationality : ℝ) (cost : ℝ) (stay : ℝ>0)
    (previous : ℕ × ℕ) (instruction : List ℕ) ⊢ Prob (ℕ × ℕ) := do
  let lane ← prim (Prim.categorical 2 inferInstance false)
    (goalWeights weights rationality cost stay previous instruction)
  return (goalModes[lane], 1)

end RePPL.Examples.Traces
