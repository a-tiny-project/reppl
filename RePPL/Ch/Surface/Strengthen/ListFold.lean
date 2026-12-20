module

public import RePPL.Ch.Surface.Derived.List
public meta import RePPL.Ch.Surface.Strengthen

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Strengthen

open Lean Meta

/-- The function and the argument of an application. -/
meta def application? (value : Expr) : Option (Expr × Expr) :=
  match value.getAppFnArgs with
  | (``RePPL.Ch.Syntax.Core.Phrase.app, #[_, _, _, function, argument]) => some (function, argument)
  | _ => none

/-- The body of an abstraction. -/
meta def abstraction? (value : Expr) : Option Expr :=
  if value.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.lam 4 then some value.appArg! else none

/-- Recover a list fold from the application of its step and initial value.
Remove the two binders from the list by undoing weakenings or strengthening
its syntax. Return the reconstructed fold only after the kernel confirms
that it is definitionally equal to the original value. -/
meta def listFold? (value : Expr) : MetaM (Option Expr) := do
  let some (outer, initial) := application? (← evaluate value) | return none
  let some (inner, step) := application? (← evaluate outer) | return none
  let some first := abstraction? (← evaluate inner) | return none
  let some second := abstraction? (← evaluate first) | return none
  let fold ← evaluate second
  unless fold.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.fold 9 do return none
  let weakened := fold.appFn!.appArg!
  let past (weakened : Expr) : MetaM (Option Expr) := do
    if weakened.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.weaken 4 then return some weakened.appArg!
    let types ← contextTypes ((← whnfR (← inferType weakened)).getArg! 0)
    try strengthenSyntax types 0 weakened (pushes := true) catch _ => pure none
  let some once ← past weakened | return none
  let some values ← past once | return none
  let some folded ← (try some <$> mkAppM ``RePPL.Ch.Syntax.Core.Phrase.listFold #[step, initial, values]
    catch _ => pure none) | return none
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) folded value) do
    return none
  return some folded

end RePPL.Ch.Surface.Strengthen
