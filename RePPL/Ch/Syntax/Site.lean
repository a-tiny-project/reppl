module

@[expose] public section

/-! # Sites: positions in a written program

A site is a position in a program as written: the path from the declaration's
program of argument indices of `Code`, `Val` and `Phrase` applications, implicit
arguments included and metadata transparent. `Surface.Sites` resolves a written
name to sites by this count, and a derivation carries a site as data and extends
it by the positions below as it descends.

A site is not a function of a `Phrase`. A call (`Phrase.call`) is a definition,
the callee substituted at its arguments, and `p.call Assignment.id` is `p`, so no
function on phrases can see a call as a node. A site belongs to the written term
and a call's boundary to the derivation that enters it. An entered callee's
sites extend the call's own position, the first of the `bind` that binds its
result, so they lie apart from the statements after the call. A binder inside a
call's written arguments would share that prefix; value arguments carry none.

Each `Code` abbreviation takes its `Phrase` constructor's implicit arguments in
the same order, so a child sits at the same index under either spelling;
`Tests.Ch.Surface.Sites` checks that against the constructors' types. -/

set_option autoImplicit false

namespace RePPL.Ch.Syntax

/-- A position in a written program: argument indices from the root. -/
abbrev Site := List Nat

namespace Site

/-- A `bind`'s first computation. -/
def bindFirst : Nat := 5

/-- A `bind`'s body. -/
def bindBody : Nat := 6

/-- A `lift`'s computation. -/
def liftInner : Nat := 2

/-- A `sumCases`'s scrutinee. -/
def sumCasesScrutinee : Nat := 5

/-- A `sumCases`'s left arm. -/
def sumCasesLeft : Nat := 6

/-- A `sumCases`'s right arm. -/
def sumCasesRight : Nat := 7

/-- A `foldM`'s initial computation. -/
def foldMInitial : Nat := 4

/-- A `foldM`'s step. -/
def foldMStep : Nat := 5

/-- A `foldM`'s rows. -/
def foldMRows : Nat := 6

/-- A `lam`'s body. -/
def lamBody : Nat := 3

/-- An `app`'s function. -/
def appFunction : Nat := 3

/-- An `app`'s argument. -/
def appArgument : Nat := 4

/-- A `force`'s suspension. -/
def forceSuspended : Nat := 3

end Site

end RePPL.Ch.Syntax
