module

public import RePPL.Ch.Meaning.Retry.Rule
public import Probability.QuasiBorel.SFinite.Iteration.Geometric
meta import Trust.Claim

@[expose] public section

/-!
# A retry's law is a geometric series

At each environment a retry means the sum, over the attempt that first
accepts, of the attempt's accepted part scaled by its rejection mass that
many times (`retry_geometric`). It is stated on the general meaning: the
result is any type, so a retry that returns a function or a thunk is covered.

`Retry.Kernel` reads the same fact on first-order carriers as Probability's
rejection loop.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Retry.Geometric

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}

/-- Let `r` be the rejection mass of one attempt. The law of retrying is the
sum of the accepted measure scaled by `1, r, r², …`. Each factor accounts for
one more preceding rejection. -/
@[trust_claim] theorem retry_geometric
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe (Surface.Derived.Retry.retry attempt) region)
    (attemptSafe : Safe attempt region) (point : region.space.Carrier) :
    Safe.meaningOn (Surface.Derived.Retry.retry attempt) region safe point =
      SFinite.Law.sum fun count =>
        SFinite.scale (Space.Types.space ty)
          (Real.ENNReal.pow
            (SFinite.mass (Space.Types.space .unit)
              (SFinite.rejected (Space.Monad.Laws.embed .prob _
                (Safe.meaningOn attempt region attemptSafe point))))
            count,
            SFinite.accepted (Space.Monad.Laws.embed .prob _
              (Safe.meaningOn attempt region attemptSafe point))) := by
  rw [Rule.retry_get attempt safe attemptSafe point]
  exact SFinite.least_constant (X := Space.Types.space .unit) (Y := Space.Types.space ty)
    (Space.Monad.Laws.embed .prob _ (Safe.meaningOn attempt region attemptSafe point)) ()

end RePPL.Ch.Meaning.Retry.Geometric
