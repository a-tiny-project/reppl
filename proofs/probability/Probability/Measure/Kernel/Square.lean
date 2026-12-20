module

public import Probability.Measure.Kernel.Composition

set_option autoImplicit false

/-! # The square

One statement and three laws. `Over entry exit step move` says that running
`step` and reading its result by `exit` is reading by `entry` and running
`move`: `step.comp exit = entry.comp move`. The readouts are kernels and need
not be Markov.

* **Carrying.** A square carries the reading of a law to the reading of the
  law stepped (`Over.carries`).
* **Sequence.** Squares paste (`Over.comp`).
* **Choice.** A choice the state makes between two steps over one move is over
  that move (`Over.select`).

The laws use nothing of the readouts, so each is proved once here and read at
every readout the library uses: a Markov readout (`KernelCommutes`), the
empirical measure of a population (`Intertwines`, and `ResampleInvariant` at
the move that does nothing), the weighted draw of a uniformly picked lane
(`step_invariant_of_pick_intertwines`), and the marked lane of a conditional
population (`conditional_step_of_move`). -/

namespace Probability.Measure

public section

universe u₁ u₂ u₃ u₄ u₅ u₆

variable {ρ : Type u₁} {σ : Type u₂} {τ : Type u₃} {α : Type u₄} {β : Type u₅} {γ : Type u₆}

/-- **The square.** Stepping and then reading is reading and then moving. -/
@[expose] def Over {states : Space ρ} {results : Space σ} {space : Space α} {result : Space β}
    (entry : Kernel states space) (exit : Kernel results result) (step : Kernel states results)
    (move : Kernel space result) : Prop :=
  step.comp exit = entry.comp move

/-- **Carrying.** A square carries the reading of a law to the reading of the
law stepped. -/
theorem Over.carries {states : Space ρ} {results : Space σ} {space : Space α} {result : Space β}
    {entry : Kernel states space} {exit : Kernel results result} {step : Kernel states results}
    {move : Kernel space result} (square : Over entry exit step move) (law : Measure states) :
    (law.bind step).bind exit = (law.bind entry).bind move := by
  unfold Over at square
  rw [Measure.bind_assoc, square, ← Measure.bind_assoc]

/-- **Sequence.** Squares paste. -/
theorem Over.comp {states : Space ρ} {middles : Space σ} {results : Space τ} {space : Space α}
    {middle : Space β} {result : Space γ} {entry : Kernel states space}
    {between : Kernel middles middle} {exit : Kernel results result}
    {step : Kernel states middles} {next : Kernel middles results} {move : Kernel space middle}
    {after : Kernel middle result} (one : Over entry between step move)
    (two : Over between exit next after) :
    Over entry exit (step.comp next) (move.comp after) := by
  unfold Over at one two ⊢
  rw [Kernel.comp_assoc, two, ← Kernel.comp_assoc, one, Kernel.comp_assoc]

/-- **Choice.** A choice the state makes between two steps over one move is
over that move. -/
theorem Over.select {states : Space ρ} {results : Space σ} {space : Space α} {result : Space β}
    {entry : Kernel states space} {exit : Kernel results result}
    {first second selected : Kernel states results} {move : Kernel space result}
    (one : Over entry exit first move) (two : Over entry exit second move)
    (choice : ∀ state, selected state = first state ∨ selected state = second state) :
    Over entry exit selected move := by
  apply Kernel.ext
  intro state
  have atFirst : (first state).bind exit = (entry state).bind move :=
    congrArg (fun kernel => kernel state) one
  have atSecond : (second state).bind exit = (entry state).bind move :=
    congrArg (fun kernel => kernel state) two
  rw [Kernel.comp_apply, Kernel.comp_apply]
  match choice state with
  | Or.inl chosen => rw [chosen]; exact atFirst
  | Or.inr chosen => rw [chosen]; exact atSecond

end

end Probability.Measure
