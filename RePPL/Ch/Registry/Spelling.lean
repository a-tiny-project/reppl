module

public import Lean.DefEqAttrib
public import Lean.Meta.AppBuilder
public import Lean.OriginalConstKind
import RePPL.Ch.Registry.Provenance
public meta import RePPL.Ch.Registry.Provenance
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.ForEachExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.ForEachExpr
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Registered spellings: the equations a rule match may take once.

`derive` decides that a rule applies by syntax. A goal matches a rule's
statement when the two unify with only reducible definitions unfolded, so a
goal written with a named program (`ch def model …`) does not match a rule
stated at the program's body. A *spelling* is an equation the match may use to
cross that gap at one site: a registered definition contributes its own
defining equation `f xs = body xs`, and a registered theorem `lhs = rhs`
contributes its statement. Each is keyed by the head constant of its left side,
and the matcher (`RePPL.Inference.Derive.Match`) looks a spelling up only by the
head it found at a mismatch.

`ch def` registers every program it declares. A plain `def` or a theorem takes
`@[spelling]`, with `local` and `scoped` reach as for any scoped attribute. The
registry lives in `Ch` because the surface elaborator writes to it, and it
imports nothing from `Inference`. -/

namespace RePPL.Ch.Registry.Spelling

open Lean Meta

/-- The registered spellings, by the head constant of their left side, each in
registration order. -/
initialize spellingExtension :
    SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun table (key, declName) =>
      table.insert key ((table.getD key #[]).push declName)
  }

/-- The spellings whose left side has head `key`, in registration order. -/
def spellingsAt (environment : Environment) (key : Name) : Array Name :=
  (spellingExtension.getState environment).getD key #[]

/-- The key a declaration registers under: a definition's own name, or the head
of a theorem's left side. A theorem states an unconditional equation, and its
left side mentions every binder, so matching the left side determines each. -/
def spellingKey? (declName : Name) : MetaM (Except MessageData Name) := do
  -- A module exports a theorem without its proof: read the kind it was declared with.
  match getOriginalConstKind? (← getEnv) declName, (← getEnv).find? declName with
  | some .defn, _ => return .ok declName
  | some .thm, some info =>
      forallTelescope info.type fun binders conclusion => do
        let some (_, lhs, _) := conclusion.eq?
          | return .error m!"its statement concludes `{conclusion}`, not an equation"
        let .const key _ := lhs.getAppFn
          | return .error m!"its left side `{lhs}` has no constant head"
        for binder in binders do
          unless lhs.containsFVar binder.fvarId! do
            return .error m!"its left side `{lhs}` does not mention `{binder}`, so a \
            match cannot determine it"
        return .ok key
  | _, _ => return .error m!"it is neither a definition nor a theorem"

initialize registerBuiltinAttribute {
  name := `spelling
  descr := "register an equation a `derive` rule match may take once at a mismatch: a \
    definition's own equation, or a theorem `lhs = rhs`, keyed by the head of the left side"
  applicationTime := .afterTypeChecking
  add := fun declName stx attributeKind => do
    Attribute.Builtin.ensureNoArgs stx
    match ← MetaM.run' (spellingKey? declName) with
    | .ok key =>
      spellingExtension.add (key, declName) attributeKind
      unless Provenance.chDeclaredAttribute.hasTag (← getEnv) declName do
        Provenance.record `spelling declName attributeKind
    | .error reason =>
      throwError "{declName}: `@[spelling]` registers a definition's equation or a \
        theorem `∀ xs, lhs = rhs`, but {reason}."
}

/-- A theorem `c (x := x) = rhs x`, stated pointwise at a constant's implicit
arguments, at the constant `site` applied to fewer of them: its left side
matched at fresh locals for the rest, and the right side and the equation
closed over them by function extensionality. -/
def pointwiseSpelling? (declName : Name) (site : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const head _ := site.getAppFn | return none
  let theorem_ ← mkConstWithFreshMVarLevels declName
  let lhsArity ← forallTelescope (← inferType theorem_) fun _ statement => do
    let some (_, lhs, _) := statement.eq? | return none
    unless lhs.isAppOf head do return none
    return some lhs.getAppNumArgs
  let some lhsArity := lhsArity | return none
  let extra := lhsArity - site.getAppNumArgs
  unless 0 < extra do return none
  forallBoundedTelescope (← inferType site) extra fun locals _ => do
    unless locals.size == extra do return none
    unless ← locals.allM fun bound => return !(← bound.fvarId!.getBinderInfo).isExplicit do
      return none
    let (arguments, _, statement) ← forallMetaTelescope (← inferType theorem_)
    let some (_, lhs, rhs) := statement.eq? | return none
    unless ← withReducible (isDefEq lhs (mkAppN site locals)) do return none
    unless ← arguments.allM fun argument => argument.mvarId!.isAssigned do return none
    let mut right ← instantiateMVars rhs
    let mut equation ← instantiateMVars (mkAppN theorem_ arguments)
    for bound in locals.reverse do
      equation ← mkFunExt (← mkLambdaFVars #[bound] equation)
      right ← mkLambdaFVars #[bound] right
    return some (right, ← mkExpectedTypeHint equation (← mkEq site right))

/-- One registered spelling at `site`: its right side, and a proof of
`site = right`. A definition unfolds once at the site's head. A theorem applies
when its left side unifies with the site at reducible transparency, which may
assign metavariables of the site. A theorem stated pointwise at a constant's
implicit arguments, `c (x := x) = rhs x`, also applies at `c` itself, as Lean's
implicit lambda leaves it once eta-reduced: its right side is
`fun {x} => rhs x`, by function extensionality. Returns `none`, with the
metavariable context unchanged, when the spelling does not apply. -/
def spellingEquation? (declName : Name) (site : Expr) : MetaM (Option (Expr × Expr)) := do
  match getOriginalConstKind? (← getEnv) declName, (← getEnv).find? declName with
  | some .defn, some (.defnInfo info) =>
      let .const name levels := site.getAppFn | return none
      unless name == declName && levels.length == info.levelParams.length do return none
      let right := (info.value.instantiateLevelParams info.levelParams levels).beta
        site.getAppArgs
      return some (right, ← mkExpectedTypeHint (← mkEqRefl site) (← mkEq site right))
  | some .thm, some _ =>
      let saved ← saveState
      let theorem_ ← mkConstWithFreshMVarLevels declName
      let (arguments, _, statement) ← forallMetaTelescope (← inferType theorem_)
      let some (_, lhs, rhs) := statement.eq? | return none
      if (← withReducible (isDefEq lhs site)) &&
          (← arguments.allM fun argument => argument.mvarId!.isAssigned) then
        return some (← instantiateMVars rhs, ← instantiateMVars (mkAppN theorem_ arguments))
      saved.restore
      if let some spelled ← pointwiseSpelling? declName site then
        return some spelled
      saved.restore
      return none
  | _, _ => return none

/-- Whether a registered spelling holds by definition: a definition's own
equation, or a theorem proved by `rfl`. A term restated along such spellings is
the original term up to unfolding, so it needs no cast. An importing module
does not see a theorem's proof, so a theorem is read by the `backward_defeq`
tag Lean gives every theorem whose proof is `rfl`. -/
def spellingDefinitional (declName : Name) : MetaM Bool := do
  match getOriginalConstKind? (← getEnv) declName, (← getEnv).find? declName with
  | some .defn, some (.defnInfo _) => return true
  | some .thm, _ => return backwardDefeqAttr.hasTag (← getEnv) declName
  | _, _ => return false

/-- Whether `name` is a registered named program: a definition whose own
equation is registered. `ch def` registers every program it declares, and a
plain definition is one once it takes `@[spelling]`. -/
def registeredProgram (environment : Environment) (name : Name) : Bool :=
  (spellingsAt environment name).contains name

/-- A named program's body and its equation, when the program is registered.
`ch def` registers every program it declares, and a plain definition is a named
program once it takes `@[spelling]`. -/
def programEquation? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const name _ := program.getAppFn | return none
  unless registeredProgram (← getEnv) name do return none
  spellingEquation? name program

end RePPL.Ch.Registry.Spelling

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
