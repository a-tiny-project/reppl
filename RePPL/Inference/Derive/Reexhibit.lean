module

public import Lean.Elab.Term.TermElabM
public import Std.Do.Triple.SpecLemmas
public import Lean.Compiler.NoncomputableAttr
public import RePPL.Inference.Core.Answer
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.InferType
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.InferType
import all Lean.MetavarContext
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.MetavarContext
import all Lean.PrettyPrinter.Delaborator.TopDownAnalyze
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.PrettyPrinter.Delaborator.TopDownAnalyze
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! `derive` refuses a continuous answer in a declaration that will be compiled.

Lean compiles every definition not marked `noncomputable`, so that `#eval` and
executables can run it. A finite answer holds exact tables and values, and its
definition compiles as `derive` leaves it, so `#eval` reads it. A continuous
answer is about measures and kernels over the reals. Its proof builds
interpretations the compiler makes no code for, and its exhibit is a Church
program that runs once Choir lowers and compiles it. Its definition is
therefore `noncomputable`, and its program reaches compiled code through
`#deliver` (`RePPL.Choir.Deliver`) or `#run` (`RePPLRun`), which expose the
exhibit the answer carries and compile that alone.

`derive` tells the two apart without compiling, by where an answer names
noncomputable constants: an answer built from one outside its proofs and types
is continuous. Proofs and types are erased before code is made, and a finite
answer's proof may well name an interpretation. In a declaration that will be
compiled, `derive` refuses a continuous answer in one line, which says to mark
the declaration `noncomputable`. A declaration marked `noncomputable`, one in a
`noncomputable section`, and a theorem are never compiled, so they take any
answer.

This module also holds the interpretations a run outside a compiled
declaration keeps.
`RePPL.Inference.Derive` imports this module as `meta`, so every module that can run
`derive` runs that state's initializer, including a module that imports
`RePPL.Inference.Derive` without `meta`.
-/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Reexhibit

open Lean Meta

/-- Whether a declaration being elaborated will be compiled, as an `example`, a
`def` or the term of an `#eval` is. A term outside any declaration, such as
the program of a `#run` or a `#deliver`, is not: those commands compile only
the exhibit they expose. Nor is a declaration in a `noncomputable section`, one
declared `noncomputable`, a mark Lean adds before it elaborates the body, or a
theorem whose statement Lean added before elaborating its proof. Both are read
from the local state, where Lean writes them, so the read does not wait for the
kernel to check the declarations above this one. -/
def compiledHere : Elab.Term.TermElabM Bool := do
  let context ← read
  let some name := context.declName? | return false
  let environment ← getEnv
  return !context.isNoncomputableSection &&
    !isNoncomputable (asyncMode := .local) environment name &&
    !(environment.findAsync? name).any (·.kind == .thm)

/-- The first noncomputable constant `answer` is built from outside its proofs
and types, which makes the answer continuous, or `none` when there is none.
Proofs and types are erased before code is made, so they do not count: a
categorical mass names `Interpretation.ofBuildable` in its proof alone, and is
finite. Each distinct subterm is visited once, and marks are read as
`compiledHere` reads them. -/
partial def continuousConstant? (answer : Expr) : MetaM (Option Name) := do
  let environment ← getEnv
  let visited ← IO.mkRef ({} : Std.HashSet Expr)
  let erased (term : Expr) : MetaM Bool := do
    try
      return (← isProof term) || (← isType term)
    catch _ =>
      return false
  let rec visit (term : Expr) : MetaM (Option Name) := do
    if (← visited.get).contains term then
      return none
    visited.modify (·.insert term)
    match term with
    | .bvar .. | .fvar .. | .mvar .. | .sort .. | .lit .. | .forallE .. => return none
    | .mdata _ body => visit body
    | _ =>
      if ← erased term then
        return none
      match term with
      | .const name _ =>
        return if isNoncomputable (asyncMode := .local) environment name then some name else none
      | .app .. =>
        if let some name ← visit term.getAppFn then
          return some name
        let parameters := match term.getAppFn with
          | .const name _ => match environment.find? name with
            | some (.ctorInfo constructor) => constructor.numParams
            | _ => 0
          | _ => 0
        for argument in term.getAppArgs[parameters:] do
          if let some name ← visit argument then
            return some name
        return none
      | .lam .. => lambdaTelescope term fun _ body => visit body
      | .letE .. => lambdaLetTelescope term fun bound body => do
          for local_ in bound do
            if let some value ← local_.fvarId!.getValue? then
              if let some name ← visit value then
                return some name
          visit body
      | .proj _ _ structure_ => visit structure_
      | _ => return none
  visit (← instantiateMVars answer)

/-- The interpretations `derive` keeps at names in this file, each under the
goal type it closed. The state is the environment's, so a re-elaboration or an
editor snapshot reads what the commands before it added, and it is not
exported, so it never crosses an import. A read waits for the proofs
elaborated before it, so a later declaration sees every name kept above it,
whether those proofs elaborated on their own branches or in order. -/
initialize keptInterpretations : EnvExtension (Std.HashMap Expr Name) ←
  registerEnvExtension (pure {}) (asyncMode := .sync)

/-- `derive`'s refusal of a continuous answer in a compiled declaration, naming
the noncomputable constant that makes it continuous. -/
def continuousRefusal (constant : Name) : MessageData :=
  m!"derive: a compiled declaration cannot hold this continuous answer, which names \
    `{MessageData.ofConstName constant}`: mark the declaration `noncomputable`, and \
    run its exhibit with `#run` or `#deliver`"

end RePPL.Inference.Derive.Reexhibit

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
