module
import RePPL.Ch.Syntax.Notation

public import RePPL.Ch.Exact.Representation.Trust
public import RePPL.Ch.Carrier.Uniform
meta import Trust.Claim

@[expose] public section

/-! # Running delivered value code

An answer delivers Church code. `value?` runs closed value code on the term
evaluator, where every comparison it makes decides. A delivered scalar is
checked by running it, and `value?_embed` states that its real is the
embedding of the value it runs to.
-/

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation.Quote

open RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open Probability.Real Probability.Measure.Real Probability.Real.Construction Probability.Discrete

/-! ### Running delivered code -/

def valueAt? {context : Core.Ctx} {ty : Type.Ty} (code : context ⊢ ty)
    (input : Core.Env Core.base context) : Option (ty.denote Core.base) :=
  if pure : Core.Pure code then
    if Check.accepts code pure input then some (code.eval Core.base pure input) else none
  else none

@[trust_claim] theorem valueAt?_embed {context : Core.Ctx} {ty : Type.Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {code : context ⊢ ty} {input : Core.Env Core.base context}
    {value : ty.denote Core.base} (ran : valueAt? code input = some value) :
    ∃ pure : Core.Pure code,
      code.eval Carrier.Base.base pure (embedEnv environment input) = embed result value := by
  unfold valueAt? at ran
  split at ran
  · rename_i pure
    split at ran
    · rename_i accepted
      cases ran
      exact ⟨pure, Trust.eval_embed environment result code pure input accepted⟩
    · cases ran
  · cases ran

/-- Run closed value code on the term evaluator: its value where the code is
pure and the checker accepts it, so every comparison it makes decides. -/
def value? {ty : Type.Ty} (code : [] ⊢ ty) : Option (ty.denote Core.base) :=
  valueAt? code ()

/-- Code that runs to a value is pure, and its real is the value's embedding. -/
@[trust_claim] theorem value?_embed {ty : Type.Ty} (result : FirstOrder ty) {code : [] ⊢ ty}
    {value : ty.denote Core.base} (ran : value? code = some value) :
    ∃ pure : Core.Pure code, code.eval Carrier.Base.base pure () = embed result value :=
  valueAt?_embed (context := []) True.intro result ran

end RePPL.Ch.Exact.Representation.Quote
