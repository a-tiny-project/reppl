module

public import RePPL.Ch.Meaning.Safe
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Tests that certify safety everywhere

An `Accept` is a decidable test on values and one on code, each implying that
what it accepts is safe on every environment. A pass that needs pieces safe
everywhere, such as the CPS compiler's call-free pieces or a `fix` body's
again-free children, takes one as a parameter: the consumer supplies the
tests it can decide, Choir's lowered values and plain code among them.
`Accept.nothing` accepts nothing, for a pass that rewrites no `fix` body.
-/

namespace RePPL.Ch.Meaning.Safe

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- A test on values and one on code, each implying safety everywhere. -/
structure Accept where
  val : {context : Ctx} → {ty : Ty} → Val context ty → Bool
  code : {context : Ctx} → {grade : Grade} → {ty : Ty} → Code context grade ty → Bool
  val_safe : ∀ {context : Ctx} {ty : Ty} (value : Val context ty), val value = true →
    Safe value Probability.Measure.Set.univ
  code_safe : ∀ {context : Ctx} {grade : Grade} {ty : Ty} (piece : Code context grade ty),
    code piece = true → Safe piece Probability.Measure.Set.univ

/-- The tests that accept nothing. -/
def Accept.nothing : Accept where
  val := fun _ => false
  code := fun _ => false
  val_safe := by
    intro _ _ _ accepted
    cases accepted
  code_safe := by
    intro _ _ _ _ accepted
    cases accepted

end RePPL.Ch.Meaning.Safe
