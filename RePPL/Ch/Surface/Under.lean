module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Surface.Core
public import Lean.Expr

@[expose] public section

set_option autoImplicit false

/-!
# A phrase under an environment

A substituted phrase `body.subst environment` is its body read under an
environment, one that gives each of the body's variables an image in the
context the phrase is written in. `Under.read?` reads a term as that pair. It
reads a call `callee.call arguments` too, as the callee under its arguments'
substitution, since a call is that phrase by definition (`Phrase.call_eq_subst`).
The term read is, by definition, `Under.term`, and the kernel checks that
equation without unfolding anything but `Phrase.call`.

The body need not be a program. `(Val.var v).subst σ` is a variable under an
environment, and `(p.rename ρ).subst τ` is a renamed phrase under one. A tool
that reads images, moves an environment between contexts or composes two
environments reads this view, whether the body is a call's callee or not.
A call is the case whose body is a program the reader does not open:
`Surface.Call` reads that case, with the environment as the callee's arguments.

`Under.images?` reads the values an environment writes, one per variable
from the newest, over a base: nothing, the identity, or a residual substitution
the reader treats as opaque. The environment may be written as an assignment's
substitution, or as a substitution `push`ed onto one out of the empty context.
`Under.assignment` reads either as an `Assignment`, with a proof that the
environment is its substitution.

Reading is by syntax alone and reduces nothing, so it reads terms in the
materialiser's normal form: an assignment written in `cons`, `base`, `nil` and
`id`. An assignment left as a computation (`Assignment.subst`, `rename`,
`weaken`), or a call beneath a `rename`, is not in that form and has no reading
here; the producer normalises it, not each reader.
-/

namespace RePPL.Ch.Surface

open Lean Meta
open RePPL.Ch.Syntax

/-- A phrase `body.subst environment`, where `environment` is a
`Substitution source target` and `body` is a phrase over `source`. -/
structure Under where
  source : Expr
  target : Expr
  judgment : Expr
  body : Expr
  environment : Expr

namespace Under

/-- The phrase the view reads, as the substituted phrase it is by definition. -/
def term (under : Under) : Expr :=
  mkApp5 (mkConst ``Core.Phrase.subst) under.source under.judgment under.body under.target
    under.environment

/-- Read a term as a body under an environment: a substituted phrase as
written, or a call as its callee under its arguments' substitution. Any other
term is under no environment. -/
def read? (term : Expr) : Option Under :=
  match term.getAppFnArgs with
  | (``Core.Phrase.subst, #[source, judgment, body, target, environment]) =>
      some { source, target, judgment, body, environment }
  | (``Core.Phrase.call, #[source, target, judgment, callee, arguments]) =>
      some { source, target, judgment, body := callee
             environment := mkApp3 (mkConst ``Binding.Assignment.substitution) source target arguments }
  | _ => none

/-- What the values an environment writes are written over. -/
inductive Base where
  /-- Nothing: the callee is closed once its arguments are written. -/
  | empty
  /-- The caller's context, each variable passed as itself. -/
  | caller
  /-- Some other substitution. -/
  | images (images : Expr)

def substitutionType (source target : Expr) : Expr :=
  mkApp2 (mkConst ``Binding.Substitution) source target

/-- The assignment a substitution spells, and a proof that the substitution is
the assignment's. A `push` tree becomes one written value per level, a
substitution out of the empty context becomes no arguments, and any other
substitution is a base. -/
partial def assignment (source target substitution : Expr) : Expr × Expr :=
  let substitution := substitution.eta
  let refl (arguments : Expr) : Expr × Expr :=
    (arguments, mkApp2 (mkConst ``Eq.refl [Level.one]) (substitutionType source target) substitution)
  let base : Expr × Expr :=
    if source.consumeMData.isAppOf ``List.nil then
      (mkApp3 (mkConst ``Binding.Assignment.base) target source
          (mkApp (mkConst ``Binding.Substitution.empty) target),
        mkApp2 (mkConst ``Binding.Assignment.substitution_nil) target substitution)
    else refl (mkApp3 (mkConst ``Binding.Assignment.base) target source substitution)
  match substitution.getAppFnArgs with
  | (``Binding.Assignment.substitution, #[_, _, arguments]) => refl arguments
  | (``Binding.Substitution.push, #[inner, _, bound, rest, value]) =>
      let (arguments, same) := assignment inner target rest
      (mkApp5 (mkConst ``Binding.Assignment.cons) target bound inner value arguments,
        mkAppN (mkConst ``Binding.Assignment.substitution_push)
          #[inner, target, bound, rest, arguments, value, same])
  | _ => base

/-- The assignment a substitution spells, when the view reads at least one
value in it or it is an assignment's substitution: the assignment and a proof
that the substitution is its substitution. A substitution read as no more than
a base of itself has none. -/
def assignment? (source target substitution : Expr) : Option (Expr × Expr) :=
  let read := assignment source target substitution
  if read.1 == mkApp3 (mkConst ``Binding.Assignment.base) target source substitution.eta then none
  else some read

/-- The levels of an assignment, oldest first: each written value with the
assignment beneath it, above the assignment at the bottom, which writes no
value (`base`, `nil` or `id`). Arguments not written in `Assignment`'s
constructors, `nil` or `id` have no levels. -/
partial def levels (arguments : Expr) : Option (Expr × Array (Expr × Expr)) :=
  let arguments := arguments.consumeMData
  match arguments.getAppFnArgs with
  | (``Binding.Assignment.cons, #[_, _, _, value, rest]) =>
      (levels rest).map fun (bottom, above) => (bottom, above.push (rest, value))
  | (``Binding.Assignment.base, #[_, _, _]) | (``Binding.Assignment.nil, #[_])
  | (``Binding.Assignment.id, #[_]) => some (arguments, #[])
  | _ => none

/-- What an assignment that writes no value stands for. A base out of the
empty context is nothing, whatever it is called. -/
def baseOf (bottom : Expr) : Base :=
  match bottom.getAppFnArgs with
  | (``Binding.Assignment.base, #[_, source, images]) =>
      if source.consumeMData.isAppOf ``List.nil then .empty else
        let images := images.eta
        if images.isAppOf ``Binding.Substitution.empty then
          .empty
        else if images.isAppOf ``Binding.Substitution.id then
          .caller
        else .images images
  | (``Binding.Assignment.id, _) => .caller
  | _ => .empty

/-- The values an assignment writes, the newest variable's first, and what
they are written over. -/
def written (arguments : Expr) : Option (Array Expr × Base) := do
  let (bottom, above) ← levels arguments
  return (above.reverse.map (·.2), baseOf bottom)

/-- The values an environment writes, the newest variable's first, over what
remains of it: nothing, the identity on the target, or a residual
substitution whose images are not written out. -/
def images? (under : Under) : Option (Array Expr × Base) :=
  written (assignment under.source under.target under.environment).1

end Under

end RePPL.Ch.Surface
