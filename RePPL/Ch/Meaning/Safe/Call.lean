module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Ch.Meaning.Safe.FirstOrder
import RePPL.Ch.Surface
meta import Trust.Claim

/-!
# One-argument calls of closed programs

A closed callee with one parameter is called by substituting its argument. Its
call site is the substitution of the assignment `Surface.Core.callAssignment`
elaborates, so a program written with a call and a program spelled with
`callSite` are definitionally equal.

When the argument is pure, the call is safe wherever the callee is, and every
reading of the call has the callee's kernel at the argument's value. The law
needs purity alone: a call site's argument need not be proved measurable to
read its kernel, since the reading of the call already holds what measurability
would add. The value is a parameter of the law, so a call site states what its
argument evaluates to in one step of its own.

A family's call keeps the caller's context and takes `Assignment.id` instead.
Such calls and calls of several arguments use
`FirstOrderInterpretation.kernel_subst_apply` directly.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Call

open Probability

/-- The substitution a one-argument call builds: the callee's parameter becomes
the argument. -/
abbrev callSite {target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    (argument : Syntax.Core.Val target bound) : Syntax.Binding.Substitution [bound] target :=
  (Syntax.Binding.Assignment.cons argument Syntax.Binding.Assignment.nil).substitution

theorem callSite_head {target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    (argument : Syntax.Core.Val target bound) :
    callSite argument (.head : Syntax.Core.Var [bound] bound) = argument := rfl

/-- A pure argument makes a pure call site. -/
theorem callSite_pure {target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {argument : Syntax.Core.Val target bound} (pure : Syntax.Core.Pure argument)
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var [bound] ty) :
    Syntax.Core.Pure (callSite argument boundVar) := by
  cases boundVar with
  | head => exact pure
  | tail boundVar => exact nomatch boundVar

/-- A pure argument makes a call site that is safe everywhere. -/
theorem callSite_safe {target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {argument : Syntax.Core.Val target bound} (pure : Syntax.Core.Pure argument)
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var [bound] ty) :
    Safe (callSite argument boundVar) Measure.Set.univ :=
  Safe.of_pure (callSite_pure pure boundVar) _

/-- A call through a pure argument is safe wherever its callee is. -/
theorem _root_.RePPL.Ch.Meaning.Safe.call {target : Syntax.Core.Ctx} {bound τ : Syntax.Type.Ty}
    {g : Syntax.Type.Grade} (p : Syntax.Core.Code [bound] g τ)
    {argument : Syntax.Core.Val target bound} (pure : Syntax.Core.Pure argument)
    (safe : Safe p Measure.Set.univ) : Safe (p.subst (callSite argument)) Measure.Set.univ :=
  Safe.subst p (callSite argument) (callSite_safe pure) safe

/-- Every reading of a call through a pure argument has the callee's kernel at
the argument's value. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_call
    {target : Syntax.Core.Ctx} {bound τ : Syntax.Type.Ty} {g : Syntax.Type.Grade}
    {environment : Carrier.Space.FirstOrderContext target} {carrier : Syntax.FirstOrder bound}
    {o : Syntax.FirstOrder τ} {p : Syntax.Core.Code [bound] g τ}
    {argument : Syntax.Core.Val target bound}
    (i : FirstOrder.FirstOrderInterpretation environment o (p.subst (callSite argument)))
    (source : FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons (context := []) carrier True.intro) o p)
    (pure : Syntax.Core.Pure argument) (ρ : Syntax.Core.Env Carrier.Base.base target)
    {value : bound.denote Carrier.Base.base}
    (read : Syntax.Core.Phrase.eval Carrier.Base.base argument pure ρ = value) :
    i.kernel ρ = source.kernel (value, ()) := by
  subst read
  rw [FirstOrder.FirstOrderInterpretation.kernel_subst_apply i source (callSite_pure pure)
      (callSite_safe pure) ρ]
  rfl

end RePPL.Ch.Meaning.Safe.Call
