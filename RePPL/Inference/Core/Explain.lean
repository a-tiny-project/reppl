module

public import Lean.Elab.Tactic.Basic
public import Std.Do.Triple.SpecLemmas
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Why a hole is open, as the family that owns its kind explains it.

A family explains the holes whose type is headed by one of its constants `K`
with `meta initialize registerHoleExplanation ``K explanation`, where
`explanation` is a `meta def` of type `HoleExplanation`, in a module every
module that can open such a hole imports. `holeExplanation?` in
`RePPL.Inference.Derive.Trace` tries the explanations registered at a hole type's head, then
at its head in `whnfR`, and, for a hole stated under binders, at the heads in
`whnfR` of its binders' types and then of its body, before its own generic
arms. Each explanation receives the hole's whole type in `whnfR`, whichever
head it was found at, and answers nothing for a type it does not read.

The registration is `meta` because Lean runs a module's initializer that is
not `meta` in an importer only when the importer loads the module's code at
compile time (`Lean.Compiler.InitAttr`), which a plain import of the family
does not; a `meta initialize` runs on every import. The family's module
`public meta import`s this one, so the registry it writes is initialized in
every importer too. A family's explanation is then present wherever its
module is imported, and `Trace` imports no family for it. A head
no family explains gets `Trace`'s generic text. The registry holds the
explanations themselves, so no registered name is evaluated and the package
owns no unsafe declaration for it. -/

set_option autoImplicit false

namespace RePPL.Inference.Core.Explain

open Lean Elab Tactic Meta

/-- Why a hole is open, given the hole and its type in `whnfR`: a line naming
what would close it, or nothing when the type is not one this explanation
reads. -/
abbrev HoleExplanation := MVarId → Expr → TacticM (Option MessageData)

/-- The registered explanations, each under the head constant of the hole types
it explains, in the order the importing modules registered them. -/
initialize holeExplanations : IO.Ref (NameMap (Array HoleExplanation)) ← IO.mkRef {}

/-- Register `explanation` for the holes whose type is headed by `head`. -/
def registerHoleExplanation (head : Name) (explanation : HoleExplanation) : IO Unit :=
  holeExplanations.modify fun registered =>
    registered.insert head (((registered.find? head).getD #[]).push explanation)

/-- Whether some family explains the holes headed by `head`. -/
def explainsHead (head : Name) : IO Bool := return ((← holeExplanations.get).find? head).isSome

/-- The heads an explanation of a hole of type `site` may be registered at: the
head of `site`, then of `reduced`, its `whnfR`, then, when `reduced` is stated
under binders, the heads in `whnfR` of the binders' types in order and then of
the body, each once. -/
def explanationHeads (site reduced : Expr) : MetaM (Array Name) := do
  let mut expressions := #[site, reduced]
  if reduced.isForall then
    expressions := expressions ++ (← forallTelescope reduced fun binders body => do
      let types ← binders.mapM fun binder => do whnfR (← inferType binder)
      return types.push (← whnfR body))
  let mut heads : Array Name := #[]
  for expression in expressions do
    if let some head := expression.consumeMData.getAppFn.constName? then
      unless heads.contains head do heads := heads.push head
  return heads

/-- The first registered explanation that answers for `goal`, tried at each of
`explanationHeads site reduced` in turn, where `site` is its type and `reduced`
its `whnfR`. -/
def registeredExplanation? (goal : MVarId) (site reduced : Expr) :
    TacticM (Option MessageData) := do
  let registered ← holeExplanations.get
  let heads ← explanationHeads site reduced
  for head in heads do
    for explanation in (registered.find? head).getD #[] do
      if let some message ← explanation goal reduced then return some message
  return none

end RePPL.Inference.Core.Explain

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
