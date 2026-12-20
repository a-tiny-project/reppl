module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.FirstOrder.Fold
public import Probability.Measure.Exchangeable.Sampled
meta import Trust.Claim

@[expose] public section

/-!
# Programs that realize an urn

`Realizes` ties a draw program and a pure incorporation to a sampled urn at
each environment. A representation `rep` reads the program's state as the
urn's statistic. At a valid statistic the draw's first-order kernel is the
urn's sampling kernel (`draw_law`), and incorporating a value into the state
incorporates it into the statistic (`inc_rep`). `simStep` is the fold step that
draws a value and incorporates it, reading the state beneath the element it
ignores.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Realizes

open Probability Probability.Measure

universe v

/-- One fold step: draw a value from the state, then incorporate it. The
element at the head of the step's context is ignored. -/
@[trust_claim] abbrev simStep {Γ : Syntax.Core.Ctx} {state value : Syntax.Type.Ty}
    (draw : Syntax.Core.Code (state :: Γ) .prob value)
    (inc : Syntax.Core.Val (value :: state :: Γ) state) {element : Syntax.Type.Ty} :
    Syntax.Core.Code (element :: state :: Γ) .prob state :=
  let proposal := draw.rename (Syntax.Binding.Renaming.weaken element)
  let updated := inc.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken element))
  ch% do
    let value ← proposal
    return updated

end RePPL.Ch.Meaning.Fold.Realizes
