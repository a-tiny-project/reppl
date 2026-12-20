module
import Lean.Meta.InferType

public import Lean.Meta.Basic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # Registered draws

A library registers a computation the surface writes by name. `@[surface_draw
name]` on a constant `c` whose application is a computation makes `name a₁ … aₙ`
in a `ch%` program the application of `c`, and the printer writes that
application back the same way. The written arguments are the constant's
explicit value arguments, in order. Its other arguments are found by unifying
the values' types with the constant's, and by instance search.

Registration admits only a constant the surface can write. Each of its other
arguments is an instance that is a proof, or appears in a value argument's
type. A constant has one name. A name may name several constants whose values'
types can't unify (`drawsOverlap`), as `categorical` names the draw at static
lanes `ℝ≥0^[n]` and the one at a runtime list `List ℝ≥0`, and the values written
pick the constant. The attribute refuses a second name for a constant, and a
constant whose values' types could unify with those of one the name already
names. Registrations from different imports can still collide. A name under
which two constants overlap names none of them, and the printer writes a
constant by name only where no other constant under that name overlaps it
(`printedSurface?`).

The registry lives in `Ch` because the surface elaborator and printer read it.
It imports nothing from the libraries that register. -/

namespace RePPL.Ch.Surface.Draw

open Lean

/-- The registered draws, by surface name and by constant. Every registration is
kept, so a collision between imports stays visible. -/
initialize surfaceDrawExtension :
    SimpleScopedEnvExtension (Name × Name) (NameMap (List Name) × NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    initial := ({}, {})
    addEntry := fun (bySurface, byConstant) (surface, constant) =>
      let constants := (bySurface.find? surface).getD []
      let surfaces := (byConstant.find? constant).getD []
      (if constants.contains constant then bySurface
        else bySurface.insert surface (constants ++ [constant]),
       if surfaces.contains surface then byConstant
        else byConstant.insert constant (surfaces ++ [surface]))
  }

/-- The constants registered under a surface name. -/
def surfaceDraws (environment : Environment) (surface : Name) : List Name :=
  ((surfaceDrawExtension.getState environment).1.find? surface).getD []

/-- The surface names a constant is registered under. -/
def surfaceDrawNames (environment : Environment) (constant : Name) : List Name :=
  ((surfaceDrawExtension.getState environment).2.find? constant).getD []

/-- Whether a surface name is registered at all. -/
def isSurfaceDraw (environment : Environment) (surface : Name) : Bool :=
  !(surfaceDraws environment surface).isEmpty

/-- Whether a type is a phrase at a judgment whose head constructor is `judgment`. -/
def phraseAt? (judgment : Name) (type : Expr) : MetaM Bool := do
  let type ← Meta.whnfR (← instantiateMVars type)
  match type.getAppFnArgs with
  | (`RePPL.Ch.Syntax.Core.Phrase, #[_, form]) => return (← Meta.whnfR form).isAppOf judgment
  | _ => return false

/-- The types of a draw's written values, its explicit value arguments, in
order, over fresh metavariables for its other arguments. -/
def writtenTypes (constant : Name) : MetaM (Array Expr) := do
  let callee ← Meta.mkConstWithFreshMVarLevels constant
  let (binders, infos, _) ← Meta.forallMetaTelescopeReducing (← Meta.inferType callee)
  let mut types := #[]
  for (binder, info) in binders.zip infos do
    if info.isExplicit then
      let type ← Meta.inferType binder
      if ← phraseAt? `RePPL.Ch.Syntax.Core.Judgment.val type then types := types.push type
  return types

/-- Whether two draws could take the same values: they take as many, and their
types unify pairwise. -/
def drawsOverlap (first second : Name) : MetaM Bool := Meta.withNewMCtxDepth do
  let firstTypes ← writtenTypes first
  let secondTypes ← writtenTypes second
  unless firstTypes.size == secondTypes.size do return false
  for (one, other) in firstTypes.zip secondTypes do
    unless ← Meta.isDefEq one other do return false
  return true

/-- The name the printer writes a constant by: its one name, where no other
constant under that name could take the same values, so the surface reads the
name back as this constant. -/
def printedSurface? (constant : Name) : MetaM (Option Name) := do
  let environment ← getEnv
  let [surface] := surfaceDrawNames environment constant | return none
  for other in surfaceDraws environment surface do
    if other != constant && (← drawsOverlap constant other) then return none
  return some surface

/-- Refuse a constant the surface can't write: its application must be a
computation, and each argument besides its explicit values must be a proof
found by instance search or appear in a value's type. -/
private def checkWritable (declName : Name) : MetaM Unit := do
  let info ← getConstInfo declName
  Meta.forallTelescopeReducing info.type fun binders result => do
    unless ← phraseAt? `RePPL.Ch.Syntax.Core.Judgment.code result do
      throwError "`{declName}` can't be a surface draw: its application is not a computation"
    let mut values := #[]
    for binder in binders do
      if (← binder.fvarId!.getBinderInfo).isExplicit then
        if ← phraseAt? `RePPL.Ch.Syntax.Core.Judgment.val (← Meta.inferType binder) then
          values := values.push binder
    for binder in binders do
      if values.contains binder then continue
      let type ← Meta.inferType binder
      if (← binder.fvarId!.getBinderInfo).isInstImplicit then
        unless ← Meta.isProp type do
          throwError "`{declName}` takes an instance of `{type}`, which is not a proof"
      else
        let determined ← values.anyM fun value =>
          return (← instantiateMVars (← Meta.inferType value)).containsFVar binder.fvarId!
        unless determined do
          throwError "`{declName}` has `{binder}`, which no value argument's type determines"

initialize registerBuiltinAttribute {
  name := `surface_draw
  descr := "register a computation the surface writes by name, written \
    `@[surface_draw name]`: `name a₁ … aₙ` in a `ch%` program is the constant applied \
    to those values, its explicit value arguments"
  applicationTime := .afterTypeChecking
  add := fun declName stx attributeKind => do
    let some argument := stx[1].getOptional?
      | throwError "{declName}: `@[surface_draw]` names the surface name it registers"
    unless argument.isIdent do
      throwError "{declName}: `@[surface_draw]` names the surface name it registers"
    let surface := argument.getId.eraseMacroScopes
    let environment ← getEnv
    if let other :: _ := (surfaceDrawNames environment declName).filter (· != surface) then
      throwError "`{declName}` is already the draw `{other}`"
    (checkWritable declName).run'
    for other in (surfaceDraws environment surface).filter (· != declName) do
      if ← (drawsOverlap declName other).run' then
        throwError "`{surface}` is already the draw `{other}`, which takes values of the \
          same types. One name names two draws only when their values' types can't unify."
    surfaceDrawExtension.add (surface, declName) attributeKind
}

end RePPL.Ch.Surface.Draw

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
