module

public import RePPL.Api
@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core

/-- Classification of a subgoal or premise by the kind of artifact that
discharges it during inference derivation:

- `construct`: a typed construction bundled with its soundness proof (such as
  structural fold steps, interpretation witnesses, or measurability data).
- `rep`: a representation artifact paired with the equation stating what it
  denotes (such as a finite enumeration table or supremum bound).
- `prf`: a pure proposition (`Prop`), including finite-mass, positivity,
  support, and analytic side conditions.
- `ans`: a complete `Answer` to a subrequest.

`derive` and `apply_rule` route open obligations to the appropriate solver or
leave them as script subgoals according to their register.

Surfaces in `derive?` traces and rule registration metadata rather than being
written directly in user `request` commands. -/
@[api answers]
inductive Register : Type where
  /-- A construction with its proof. -/
  | construct
  /-- A representation artifact with the equation that says what it denotes. -/
  | rep
  /-- A proposition. -/
  | prf
  /-- A complete answer to a request. -/
  | ans
  deriving DecidableEq, Repr, Inhabited

end RePPL.Inference.Core
