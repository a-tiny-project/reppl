module

public import RePPL.Ch.Registry.Arguments
public import RePPL.Ch.Surface.Derived.Bool
public import RePPL.Ch.Surface.Under
public meta import RePPL.Ch.Registry.Arguments
public meta import RePPL.Ch.Surface.Under
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # The layers a phrase is read beneath

`subst`, `rename` and `weaken` are not constructors: a phrase built by one
shows a constructor only once reduction has pushed the layer through the
whole phrase beneath. A metaprogram that wants what lies beneath, such as the
function a call names, peels the layers instead. `PhraseLayer.peel?` reads the
top layer of a phrase, so every reader of a callee sees the same layers, and a
layer Ch adds is read in one place. A substitution, and a call in either
spelling, is read by `Surface.Under` as a body under an environment; a
renaming and a weakening are read by their binders' names. What a
reader does with a layer, such as composing it into a call's substitution or
applying its safety law, stays with the reader. -/

set_option autoImplicit false

namespace RePPL.Ch.Surface.Program.Layer

open Lean Meta

/-- A layer a phrase is built beneath: `phrase.subst substitution`,
`phrase.rename map`, or `phrase.weaken bound` at the phrase's context. -/
inductive PhraseLayer where
  | subst (substitution : Expr)
  | rename (map : Expr)
  | weaken (context bound : Expr)
  deriving Inhabited

/-- The layer at the top of `term` and the phrase beneath it, or nothing when
`term` is not built by a layer. -/
def PhraseLayer.peel? (term : Expr) : MetaM (Option (PhraseLayer × Expr)) := do
  let term := (← instantiateMVars term).consumeMData
  unless term.getAppFn.constName?.any heads.contains do return none
  if let some under := Under.read? term then
    return some (.subst under.environment, under.body.consumeMData)
  for (constant, layer) in readings do
    let some arguments ← Registry.Arguments.argumentsNamed? constant term | continue
    let named (binder : Name) := (arguments.find? (·.1 == binder)).map (·.2)
    if let (some inner, some layer) := (named `phrase, layer named) then
      return some (layer, inner.consumeMData)
  return none
where
  /-- The constants that head a layer: the two `Under.read?` reads and each of
  `readings`. A term with another head is refused before its arguments are read. -/
  heads : List Name := [``Syntax.Core.Phrase.subst, ``Syntax.Core.Phrase.call,
    ``Syntax.Core.Phrase.rename, ``Syntax.Core.Phrase.weaken]
  /-- Each layer's constant, and the layer read from its arguments by name. -/
  readings : List (Name × ((Name → Option Expr) → Option PhraseLayer)) := [
    (``Syntax.Core.Phrase.rename, fun named => (named `rename).map .rename),
    (``Syntax.Core.Phrase.weaken, fun named => return .weaken (← named `context) (← named `bound))]

/-- The renaming a renaming or a weakening applies: a weakening's is
`Renaming.weaken bound`, which it unfolds to. A substitution applies none. -/
def PhraseLayer.renaming? : PhraseLayer → Option Expr
  | .rename map => some map
  | .weaken context bound => some (mkApp2 (mkConst ``Syntax.Binding.Renaming.weaken) context bound)
  | .subst _ => none

end RePPL.Ch.Surface.Program.Layer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
