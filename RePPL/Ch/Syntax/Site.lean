module

@[expose] public section

/-! # Positions in a written program

Where did a random choice occur? We identify a *site* by the path from the
declaration's program to the corresponding subterm. Each step gives the index
of an argument of `Code`, `Val` or `Phrase`, counting implicit arguments and
skipping metadata. `Surface.Sites` resolves names to paths. A derivation
extends the path as it descends through the program.

We need the written term because `Phrase.call` substitutes the arguments into
the callee. In particular, `p.call Assignment.id` is definitionally equal to
`p`. A function of the resulting phrase alone cannot recover the call.

When a derivation enters a callee it extends the position of the call, the
first argument of the `bind` that binds the result. This keeps sites in the
callee distinct from sites following the call. A binder in an argument would
share this prefix, but value arguments have no binders. Each `Code`
abbreviation has the same implicit argument order as the corresponding
`Phrase` constructor, so either spelling gives the same path. -/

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
