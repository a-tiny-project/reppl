module

public import RePPL.Ch.Carrier.Space
public import RePPL.Ch.Syntax.FirstOrderDecision
meta import Trust.Claim

@[expose] public section

/-! # Deciding a first-order context

A context is first-order where every variable's type is (`firstOrder?`). The
decision computes, so the kernel closes it at a concrete context in one
reduction (`first_order_context`), where unfolding the context type by type
in the elaborator would not.
-/

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Space.FirstOrderContext

open Syntax.FirstOrderDecision

/-- A context's first-order reading, where every variable's type has one. -/
@[trust_claim] def decide? : (context : Syntax.Core.Ctx) → Option (PLift (FirstOrderContext context))
  | [] => some ⟨nil⟩
  | ty :: rest =>
      match firstOrder? ty, decide? rest with
      | some head, some tail => some ⟨cons head.down tail.down⟩
      | _, _ => none

/-- First-order context evidence read off `decide?`. -/
@[trust_claim] theorem of_isSome {context : Syntax.Core.Ctx} (has : (decide? context).isSome = true) :
    FirstOrderContext context :=
  ((decide? context).get has).down

end RePPL.Ch.Carrier.Space.FirstOrderContext

/-- Close `FirstOrderContext context` at a concrete context, decided by the
kernel. -/
macro "first_order_context" : tactic =>
  `(tactic| exact RePPL.Ch.Carrier.Space.FirstOrderContext.of_isSome (by decide +kernel))
