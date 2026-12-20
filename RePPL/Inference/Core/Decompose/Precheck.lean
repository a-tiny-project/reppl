module

public import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Ch.Syntax.Let
public import RePPL.Inference.Core.SyntaxAnalysis
public meta import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Ch.Syntax.Let
public meta import RePPL.Inference.Core.SyntaxAnalysis
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.Core.Decompose.Precheck

open Lean Meta

def size (phrase : Expr) : MetaM (Except Expr Nat) := do
  SyntaxAnalysis.size (← SyntaxAnalysis.currentState) phrase

def uses (index : Nat) (phrase : Expr) : MetaM (Except Expr Nat) := do
  SyntaxAnalysis.uses (← SyntaxAnalysis.currentState) index phrase

def letParts? (program : Expr) : MetaM (Option (Expr × Expr)) :=
  SyntaxAnalysis.letParts? program

/-- The precheck of a rule at a let: refuse where the copies pass the budget. -/
def letFits : Registry.Precheck := fun program => do
  let some (value, body) ← letParts? program
    | return .admit m!"the program is no let"
  let size ← match ← size value with
    | .ok size => pure size
    | .error head => return .admit m!"the value's size is unknown at an opaque `{head}`"
  if size ≤ 1 then return .admit m!"the value has {size} node"
  let uses ← match ← uses 0 body with
    | .ok uses => pure uses
    | .error head => return .admit m!"the binder's uses are unknown at an opaque `{head}`"
  if Ch.Syntax.Let.letBudgetFits size uses then
    return .admit m!"{uses} uses × {size} nodes, within the budget of \
      {Ch.Syntax.Let.letCopyBudget} nodes"
  return .refuse m!"{uses} uses × {size} nodes, past the budget of \
    {Ch.Syntax.Let.letCopyBudget} nodes"

meta initialize Registry.registerPrecheck ``letFits letFits

/-- Every grade, each with whether it is `prob`. `grades_complete` lists them
all, so a new grade constructor stops this module compiling until the reader
says what it is. -/
def grades : List (Ch.Syntax.Type.Grade × Name × Bool) :=
  [(.prob, ``Ch.Syntax.Type.Grade.prob, true), (.sfin, ``Ch.Syntax.Type.Grade.sfin, false)]

theorem grades_complete (grade : Ch.Syntax.Type.Grade) :
    ∃ entry ∈ grades, entry.1 = grade ∧ entry.2.2 = (grade == .prob) := by
  cases grade <;> simp [grades]

/-- Whether a grade reads `prob`, by its constructors (`grades`) and
`Grade.join`'s: a join is `prob` exactly when both its grades are, as the join
is defined. It reduces heads by `whnfR` alone, so a join is read where it is
written, not unfolded. `none` where a grade is not read: a metavariable, or an
opaque or named grade. -/
partial def probabilityGrade? (grade : Expr) : MetaM (Option Bool) := do
  let grade ← whnfR (← instantiateMVars grade)
  if let some (_, _, probability) := grades.find? (grade.isConstOf ·.2.1) then
    return some probability
  if grade.isAppOfArity ``Ch.Syntax.Type.Grade.join 2 then
    match ← probabilityGrade? grade.appFn!.appArg!, ← probabilityGrade? grade.appArg! with
    | some true, some true => return some true
    | some false, _ | _, some false => return some false
    | _, _ => return none
  return none

/-- Whether a code program's grade reads `prob` (`probabilityGrade?`), read
from its type after its metavariables are instantiated; `none` where the type
is not a code judgment or its grade is not read. -/
def probabilityProgram? (program : Expr) : MetaM (Option Bool) := do
  let type ← whnfR (← instantiateMVars (← inferType program))
  unless type.isApp do return none
  let judgment ← whnfR type.appArg!
  match judgment.getAppFnArgs with
  | (``Ch.Syntax.Core.Judgment.code, #[grade, _]) => probabilityGrade? grade
  | _ => return none

/-- The precheck of the weighted rules at a bind, a case split and a loop:
refuse a probability-grade program. Such a program has an exact sampler, which
`unitWeighted` answers at weight one whole; splitting it would put a weight of
one on every arm and every row and add nothing. A scored program, or one whose
grade is not read, is admitted. -/
def scored : Registry.Precheck := fun program => do
  match ← probabilityProgram? program with
  | some true => return .refuse m!"a probability-grade program, answered whole by its exact sampler"
  | some false => return .admit m!"the program is scored"
  | none => return .admit m!"the program's grade is not read"

meta initialize Registry.registerPrecheck ``scored scored

/-- Whether a Church type, read at its constructors by `whnfR`, holds an arrow
or a thunk: `some true` when one is found, `some false` when every node is a
constructor and none is, and `none` when a node is not a constructor. A
declaration's fields are read where they are written. -/
partial def holdsFunction? (ty : Expr) : MetaM (Option Bool) := do
  let ty ← whnfR ty
  let some head := ty.getAppFn.constName? | return none
  if head == ``Ch.Syntax.Type.Ty.arrow || head == ``Ch.Syntax.Type.Ty.thunk then
    return some true
  if head == ``Ch.Syntax.Type.Ty.unit || head == ``Ch.Syntax.Type.Ty.bool ||
      head == ``Ch.Syntax.Type.Ty.atom || head == ``Ch.Syntax.Type.Ty.nat ||
      head == ``Ch.Syntax.Type.Ty.real || head == ``Ch.Syntax.Type.Ty.index then
    return some false
  if head == ``Ch.Syntax.Type.Ty.data then
    let fields ← instantiateMVars ty
    if (fields.find? fun part => part.isConstOf ``Ch.Syntax.Type.Ty.arrow ||
        part.isConstOf ``Ch.Syntax.Type.Ty.thunk).isSome then
      return some true
    return some false
  let parts := if head == ``Ch.Syntax.Type.Ty.tensor then #[ty.appArg!]
    else if head == ``Ch.Syntax.Type.Ty.product || head == ``Ch.Syntax.Type.Ty.sum then
      #[ty.appFn!.appArg!, ty.appArg!]
    else #[]
  if parts.isEmpty then return none
  let mut known := true
  for part in parts do
    match ← holdsFunction? part with
    | some true => return some true
    | some false => pure ()
    | none => known := false
  return if known then some false else none

/-- The types a context lists, read by `whnfR`, or none where the list is not
written out. -/
partial def contextTypes? (context : Expr) : MetaM (Option (Array Expr)) := do
  let context ← whnfR context
  if context.isAppOfArity ``List.nil 1 then return some #[]
  if context.isAppOfArity ``List.cons 3 then
    let some rest ← contextTypes? context.appArg! | return none
    return some (#[context.appFn!.appArg!] ++ rest)
  return none

/-- The context of a phrase, read from its type. -/
def phraseContext? (phrase : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← inferType phrase)
  unless type.isAppOfArity ``Ch.Syntax.Core.Phrase 2 do return none
  return some type.appFn!.appArg!

/-- The precheck of a rule stated at any encoding beside a rule at first-order
encodings: refuse a program whose context and binders hold only first-order
constructors, where the first-order rule answers. A program that holds an arrow
or a thunk in its context, or binds one, is admitted, and so is one whose types
are not read. -/
def beyondFirstOrder : Registry.Precheck := fun program => do
  let program ← whnfR program
  let program := (← unfoldDefinition? program).getD program
  let some own ← phraseContext? program | return .admit m!"the program's context is not read"
  let mut contexts := #[own]
  for argument in program.getAppArgs do
    if let some context ← phraseContext? argument then contexts := contexts.push context
  for context in contexts do
    let some types ← contextTypes? context | return .admit m!"a context is not written out"
    for ty in types do
      match ← holdsFunction? ty with
      | some true => return .admit m!"`{ty}` holds an arrow or a thunk"
      | none => return .admit m!"`{ty}` is not read at its constructors"
      | some false => pure ()
  return .refuse m!"every type in scope is first order by its constructors"

meta initialize Registry.registerPrecheck ``beyondFirstOrder beyondFirstOrder

end RePPL.Inference.Core.Decompose.Precheck

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
