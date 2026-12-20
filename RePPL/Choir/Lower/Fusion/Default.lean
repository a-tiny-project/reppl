module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Lower.Fusion.Categorical
public import RePPL.Choir.Lower.Wellformed
meta import Trust.Claim

@[expose] public section

/-! # The fusions the lowering reads

Each family exports its fusion as a value and installs no instance. This module
is the default selection: it installs the fusions `emitUnchecked` reads for a module that
imports it (`fusions`), Categorical's alone. A module that lowers a program
imports it, or selects its own with `Fusions.singleton` and `Fusions.append` and
installs that locally. The certificate of exactly this selection, which the
lowering's soundness takes, is in `Choir.Law.Fusion.Default`.

At this configuration the categorical code emits its weights and one native
categorical operation (`Categorical.emit_code`), the input the former primitive
compiled to (`Categorical.emit_code_primitive`). It keeps the scope discipline
(`Categorical.emit_code_scoped`) and it is exempt from the threshold condition
(`Categorical.code_draws`).
-/

set_option autoImplicit false

namespace RePPL.Choir.Lower.Fusion.Default

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Choir.Lower.Fragment RePPL.Choir.Lower.Wellformed

/-- The default selection of the fusions `emitUnchecked` reads. -/
instance fusions : Fusions := Categorical.fusions

namespace Categorical

variable {count : Nat}

theorem fused?_beneath [NeZero count] {context : Ctx} :
    Fusions.fused? (Distributions.Categorical.Code.beneath (count := count) (context := context)) =
      some ⟨.categorical, []⟩ :=
  Categorical.fusions_beneath

theorem fuses_code [NeZero count] {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg))) :
    Fusions.fuses (Distributions.Categorical.Code.code count weights) = true := by
  show (Fusions.fused?
      (Distributions.Categorical.Code.beneath (count := count) (context := context))).isSome = true
  rw [fused?_beneath]
  rfl

/-- The categorical code emits its weights, then one native categorical draw. -/
@[trust_claim] theorem emit_code (budget : Dialect.Loops) [NeZero count] {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg))) (scope : List Nat) (next : Nat) :
    emitUnchecked budget (Distributions.Categorical.Code.code count weights) scope next =
      ((emitUnchecked budget weights scope next).2.2,
        (emitUnchecked budget weights scope next).2.1 ++
          [.mk .categorical [(emitUnchecked budget weights scope next).1] (.index [count]) [] []],
        (emitUnchecked budget weights scope next).2.2 + 1) :=
  emit_bind_of_fused budget weights Distributions.Categorical.Code.beneath fused?_beneath scope next

/-- The fused code keeps the generic scope and counter discipline. -/
@[trust_claim] theorem emit_code_scoped (budget : Dialect.Loops) [NeZero count] {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg))) (scope : List Nat) (next : Nat)
    (native : Native weights) (long : context.length ≤ scope.length)
    (bounded : ∀ level ∈ scope, level < next) :
    Emitted budget (Distributions.Categorical.Code.code count weights) scope next :=
  emit_scoped (budget := budget) _ scope next ((Categorical.code_lowered weights).trans native) long
    bounded

/-- The fused code is exempt from the threshold condition. -/
@[trust_claim] theorem code_draws [NeZero count] {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg))) :
    DrawsByThreshold (Distributions.Categorical.Code.code count weights) := by
  simp only [Distributions.Categorical.Code.code, phrase_walk]
  change if Fusions.fuses (Distributions.Categorical.Code.code count weights) then True else _
  rw [fuses_code]
  trivial

end Categorical

end RePPL.Choir.Lower.Fusion.Default
