module

public import RePPL.Ch.Surface.Under

@[expose] public section

set_option autoImplicit false

/-!
# A call, read from a term

A call is written `callee.call arguments`, and substitutions may
also arrive as `Phrase.subst` with `Substitution.push` onto an empty base.
`Call.read?` reads either as the same thing: a callee, its arguments as an
`Assignment`, and, when the term was not already written as that call, a proof
that it equals it. A tool that reads calls reads this view.

A call is a phrase under an environment (`Surface.Under`) whose body is the
callee, and its arguments are the environment read as an `Assignment`. Every
substituted phrase is a call over its substitution as the base, so the view
answers for any substitution. Whether the callee is something a caller may
treat as a program is the caller's question, not the view's. A reader that
reads, moves or composes the environment, rather than the callee and its
arguments, reads `Surface.Under`.

`Call.written?` lists the values the arguments write, the newest variable's
first, and what lies beneath them (`Under.Base`): nothing, the caller's own
context, or some other substitution. `Call.declared?` lists them in the order
the callee declares its parameters, for a call over nothing or over its
caller's context. A base out of the empty context is nothing, whatever it is
called, since there is one substitution out of it.

Reading is by syntax alone and reduces nothing (`Surface.Under`).
-/

namespace RePPL.Ch.Surface

open Lean Meta
open RePPL.Ch.Syntax

/-- A call read from a term: `callee.call arguments`, where `arguments` is an
`Assignment target source`, and the callee under the environment the term
substitutes into it. -/
structure Call extends Under where
  arguments : Expr
  /-- A proof that the term read is `callee.call arguments`, absent when the
  term is that call as written. -/
  same : Option Expr

namespace Call

/-- The phrase called. -/
def callee (call : Call) : Expr := call.body

/-- The call, as a term. -/
def term (call : Call) : Expr :=
  mkApp5 (mkConst ``Core.Phrase.call) call.source call.target call.judgment call.callee
    call.arguments

/-- Read a term as a call. A term in neither spelling is no call. -/
def read? (term : Expr) : Option Call := do
  let under ← Under.read? term
  if let (``Core.Phrase.call, #[_, _, _, _, arguments]) := term.getAppFnArgs then
    return { toUnder := under, arguments, same := none }
  let (arguments, same) := Under.assignment under.source under.target under.environment
  let same := mkAppN (mkConst ``Core.Phrase.subst_eq_call_of)
    #[under.source, under.target, under.judgment, under.body, under.environment, arguments, same]
  return { toUnder := under, arguments, same := some same }

/-- The values a call's arguments write, the newest variable's first, and what
they are written over (`Under.written`). -/
def written? (call : Call) : Option (Array Expr × Under.Base) := Under.written call.arguments

/-- The values a call writes, in the order its callee declares its parameters,
when it is written over nothing or over its caller's context. A call over
another base reads more than the values it writes, and has none. -/
def declared? (call : Call) : Option (Array Expr) :=
  match call.written? with
  | some (values, .empty) | some (values, .caller) => some values.reverse
  | _ => none

end Call

end RePPL.Ch.Surface
