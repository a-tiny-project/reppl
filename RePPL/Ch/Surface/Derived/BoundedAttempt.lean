module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Derived.Bool
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# One bounded rejection attempt

Draw the proposal, then one Uniform. The exact-real test is `U * b < w`;
its law at a positive bound is the usual threshold `U < w / b`. The code
multiplies and compares, and divides by nothing, so it is safe even when the
weight is zero or negative.
The law makes no compatibility claim at a nonpositive bound.
-/

namespace RePPL.Ch.Surface.Derived.BoundedAttempt

variable {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty}

/-- The Uniform is the newest binder, the proposal draw is beneath it, and
both binders sit above the bound's original environment. -/
@[trust_claim] def boundedAccept (weight : Syntax.Core.Val (τ :: Γ) (.real .all))
    (bound : Syntax.Core.Val Γ (.real .all)) :
    Syntax.Core.Val (.real .unitInterval :: τ :: Γ) (.sum .unit τ) :=
  let shiftedBound := bound.rename fun boundVar => .tail (.tail boundVar)
  let shiftedWeight := weight.rename (Syntax.Binding.Renaming.weaken (.real .unitInterval))
  ch% proposed, uniformDraw ⊢
    if (uniformDraw : ℝ) * shiftedBound < shiftedWeight then inr proposed else inl ()

/-- Exactly one proposal draw followed by one independent Uniform draw. -/
@[trust_claim] def boundedAttempt (proposal : Syntax.Core.Code Γ .prob τ)
    (weight : Syntax.Core.Val (τ :: Γ) (.real .all)) (bound : Syntax.Core.Val Γ (.real .all)) :
    Syntax.Core.Code Γ .prob (.sum .unit τ) :=
  ch% do
    let proposed ← proposal
    let uniformDraw ← uniform
    return boundedAccept weight bound

/-- Purity permits evaluation of the accept test; it does not supply safety. -/
@[trust_claim] theorem boundedAccept_pure {weight : Syntax.Core.Val (τ :: Γ) (.real .all)}
    {bound : Syntax.Core.Val Γ (.real .all)} (total : τ.total = true)
    (weightPure : Syntax.Core.Pure weight) (boundPure : Syntax.Core.Pure bound) :
    Syntax.Core.Pure (boundedAccept weight bound) := by
  have weightRenamed :=
    (weight.admitted_rename (Syntax.Binding.Renaming.weaken (.real .unitInterval))).trans weightPure
  have boundRenamed :=
    (bound.admitted_rename (fun boundVar => .tail (.tail boundVar) : Syntax.Binding.Renaming Γ
        (.real .unitInterval :: τ :: Γ))).trans
      boundPure
  change Syntax.Core.Phrase.admitted _ = true
  simp_all [boundedAccept, Syntax.Core.Phrase.admitted, Syntax.Type.Ty.total]

end RePPL.Ch.Surface.Derived.BoundedAttempt
