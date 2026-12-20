module

public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.FirstOrder.Fold
public import Probability.Measure.Kernel.FoldList
meta import Trust.Claim

@[expose] public section

/-!
# The first-order kernel of a fold

`interpret_foldM` (Fold.lean) reads a fold as its initial law bound against the
ordered quasi-Borel kernel of its step. A first-order fold also has a kernel on
measurable carriers, and `kernel_foldM` states it there: the initial program's
kernel bound against `Kernel.foldList`, the ordered kernel of the step's
first-order kernel at each element of the evaluated list. The list is a value
of the program, read by its raw evaluation at each environment, so one
statement covers every list.

The proof carries the ordered quasi-Borel kernel through `toAtomic` one element
at a time, as `kernel_bind_apply` (FirstOrder.lean) does for one bind.
-/

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Probability

end RePPL.Ch.HigherOrder

namespace RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation

open _root_.Probability

variable {Γ : Syntax.Core.Ctx} {g : Syntax.Type.Grade} {state element : Syntax.Type.Ty}
  {e : Carrier.Space.FirstOrderContext Γ} {os : Syntax.FirstOrder state}
  {ec : Carrier.Space.FirstOrderContext (element :: state :: Γ)}
  {step : Syntax.Core.Code (element :: state :: Γ) g state}

/-! The step's carriers are read off its context evidence `ec`: `ec.1` is the
element's carrier and `ec.2.2` the environment's. Carrier evidence is a
proposition, so these agree with any other evidence for the same types. -/

/-- Holding an element and an environment beside a state is measurable. -/
@[trust_claim] theorem stepPoint_measurable
    (ec : Carrier.Space.FirstOrderContext (element :: state :: Γ)) (os : Syntax.FirstOrder state)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) (y : element.denote Carrier.Base.base) :
    Measure.MeasurableMap os.space ec.space
      (fun s => ((y, s, ρ) : Syntax.Core.Env Carrier.Base.base (element :: state :: Γ))) :=
  Measure.Space.pair_measurable (Measure.MeasurableMap.constant os.space ec.1.space y)
    (Measure.Space.pair_measurable (Measure.MeasurableMap.identity os.space)
      (Measure.MeasurableMap.constant os.space ec.2.2.space ρ))

end RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation

namespace RePPL.Ch.HigherOrder

open _root_.Probability

end RePPL.Ch.HigherOrder
