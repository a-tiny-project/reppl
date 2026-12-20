module
import Lean.Elab.InfoTree.Main

import RePPL.Ch.Registry.Provenance
public import Lean.Meta.WHNF
public import RePPL.Inference.Core.RequestMetadata
public meta import RePPL.Ch.Registry.Provenance
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Parser.Extension
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Extension
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # Request descriptors

The decomposition layer reads the request of an answer goal into a descriptor:
the formers it passes through from the outside in, and the base request beneath
them with its schema. A cell of the layer is keyed by a construct and one field
of a descriptor (`Registry`).

The reader runs `whnfR` only, so a named request stays at its name. A name with
a reading is read through it. A reading is either an equality between the name
and its program, or the name's own body when the name is defined as its program.
Both are registered with `@[decompose_reading]` beside the name. A name with no
reading and no schema ends the read with no schema, and the layer reports it as
"no reading".

The formers and base requests are named, not imported. That way the modules that
define them can import this one and register their readings where they are
defined. `Tests.Inference.Core.Decompose` checks that every name here is a declaration. -/

set_option autoImplicit false

namespace RePPL.Inference.Core.Decompose.Descriptor

open Lean Meta

/-- A request former and the head that tags it. A tag of `Name.anonymous` is a
former whose tagging term is not a named constant. -/
inductive Former where
  /-- A qualification, tagged by its guarantee, or by its decoder if the
  guarantee is a graph. -/
  | qualify (guarantee : Name)
  /-- A pullback, tagged by its view. -/
  | pullback (view : Name)
  /-- Sections over a guard, tagged by the guard. -/
  | sections (guard : Name)
  /-- A transport, tagged by its action. -/
  | preserve (action : Name)
  /-- A request asked at every point of a family. -/
  | pointwise
  deriving BEq, Hashable, Repr, Inhabited

/-- The views that read a family at one parameter. Every answer of a family is
asked through one, which asks nothing of a construct, so a cell is never keyed
by it. At the law the view is composition with the encoding. -/
def genericViews : Array Name :=
  #[`RePPL.Inference.Exact.Plan.familyView, `RePPL.Inference.SMC.kernelsAt,
    `Probability.QuasiBorel.Hom.comp]

/-- Whether a former can key a cell. -/
def Former.keys : Former → Bool
  | .pullback view => !genericViews.contains view
  | _ => true

instance : ToMessageData Former where
  toMessageData | .qualify guarantee => m!"qualify·{guarantee}"
                | .pullback view => m!"pullback·{view}"
                | .sections guard => m!"sections·{guard}"
                | .preserve action => m!"preserve·{action}"
                | .pointwise => m!"pointwise"

/-- What a request is: its formers from the outside in, and the base request
under them. -/
structure _root_.RePPL.Inference.Core.Decompose.Descriptor where
  formers : Array Former := #[]
  /-- The head of the base request. `none` when the base is not a named constant. -/
  base : Option Name := none
  schema : Option RequestMetadata.State.Decompose.Schema := none
  /-- The head of a density's reference. -/
  reference : Option Name := none
  /-- A theorem that reads the base request's satisfaction under premises, for a
  base with no unconditional reading. -/
  conditional : Option Name := none
  deriving Inhabited

/-! ### Readings -/

/-- How a reading reads its head. -/
inductive ReadingKind where
  /-- An equality `head args = program`. -/
  | equation
  /-- The head's own body, unfolded once. -/
  | body
  /-- An equivalence that reads the head's satisfaction under premises. -/
  | conditional
  deriving BEq, Repr, Inhabited

/-- A registered reading of a request head. -/
structure Reading where
  head : Name
  declaration : Name
  kind : ReadingKind
  deriving Inhabited

initialize readingExtension : ScopedEnvExtension Reading Reading (Array Reading) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

/-- The readings registered for a head, in registration order. -/
def readingsOf (environment : Environment) (head : Name) : Array Reading :=
  (readingExtension.getState environment).filter (·.head == head)

/-- The request of an answer type, or of a plan of one: `Answer S r p` or
`Refinement (Answer S r p)`, read with `whnfR`. -/
def answerParts? (type : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut type ← whnfR type
  if type.isAppOfArity `RePPL.Refinement 1 then type ← whnfR type.appArg!
  unless type.isAppOfArity `RePPL.Inference.Core.Answer 4 do return none
  return some (type.getArg! 2, type.getArg! 3)

/-- The two sides of an equality between requests. -/
def requestEquation? (type : Expr) : Option (Expr × Expr) :=
  if type.isAppOfArity ``Eq 3 && (type.getArg! 0).isAppOfArity `RePPL.Inference.Core.Request 1 then
    some (type.getArg! 1, type.getArg! 2)
  else none

/-- The head of a term that tags a former. A graph is tagged by its decoder, and
a lambda by its body's head. -/
partial def tagOf (term : Expr) : MetaM Name := do
  let term := (← instantiateMVars term).headBeta
  if term.isAppOfArity `RePPL.Inference.Core.Guarantee.graph 3 then return ← tagOf term.appArg!
  if term.isLambda then return ← tagOf term.bindingBody!
  return term.getAppFn.constName?.getD .anonymous

/-- The most formers and readings one read passes through. A request nests far
fewer, so the bound only makes each read's work finite. -/
def readBound : Nat := 64

/-- Read a request through one reading, if it applies. -/
def readThrough? (request : Expr) (reading : Reading) : MetaM (Option Expr) := do
  match reading.kind with
  | .body => unfoldDefinition? request
  | .conditional => return none
  | .equation =>
      let (_, _, statement) ← forallMetaTelescopeReducing
        (← inferType (← mkConstWithFreshMVarLevels reading.declaration))
      let some (left, right) := requestEquation? statement | return none
      if ← isDefEq left request then
        return some (← instantiateMVars right)
      return none

/-- Read a request into its descriptor. The read leaves no metavariable it
creates behind. -/
def describe (request : Expr) : MetaM Descriptor := withNewMCtxDepth do
  let mut request := request
  let mut formers : Array Former := #[]
  for _ in [0:readBound] do
    request ← whnfR (← instantiateMVars request)
    let some head := request.getAppFn.constName? | return { formers }
    let arguments := request.getAppArgs
    if head == `RePPL.Inference.Core.Guarantee.qualify && arguments.size == 5 then
      formers := formers.push (.qualify (← tagOf arguments[4]!))
      request := arguments[2]!
    else if head == `RePPL.Inference.Core.Request.pullback && arguments.size == 4 then
      formers := formers.push (.pullback (← tagOf arguments[2]!))
      request := arguments[3]!
    else if head == `RePPL.Inference.Core.Request.sections && arguments.size == 9 then
      formers := formers.push (.sections (← tagOf arguments[4]!))
      request := arguments[6]!
    else if head == `RePPL.Inference.Core.Request.preserve && arguments.size == 7 then
      formers := formers.push (.preserve (← tagOf arguments[6]!))
      request := arguments[3]!
    else if head == `RePPL.Inference.Core.Request.pointwise && arguments.size == 4 then
      formers := formers.push .pointwise
      request := arguments[2]!
    else
      let readings := readingsOf (← getEnv) head
      let mut next := none
      for reading in readings do
        if let some read ← readThrough? request reading then
          next := some read
          break
      if let some read := next then
        request := read
      else
        let schema := (RequestMetadata.State.requestFactsFor? (← getEnv) head).bind (·.schema?)
        let reference ← if schema == some .density && !arguments.isEmpty then
            some <$> tagOf arguments.back! else pure none
        let conditional := (readings.find? (·.kind == .conditional)).map (·.declaration)
        return { formers, base := head, schema, reference, conditional }
  return { formers }

/-! ### Statements at readings -/

/-- The head a reading reads, from its statement: the left side's head for an
equation, the declaration itself for a request defined as its program. -/
def readingHead? (declaration : Name) : MetaM (Option (Name × ReadingKind)) := do
  let info ← getConstInfo declaration
  forallTelescopeReducing info.type fun _ conclusion => do
    if let some (left, _) := requestEquation? conclusion then
      return left.getAppFn.constName?.map (·, .equation)
    if info.isDefinition && conclusion.isAppOfArity `RePPL.Inference.Core.Request 1 then
      return some (declaration, .body)
    return none

initialize registerBuiltinAttribute {
  name := `decompose_reading
  descr := "register a reading of a request name for the decomposition layer: an \
    equality between the name and its program, the name's own body, or, with the \
    name as argument, an equivalence that reads it under premises"
  applicationTime := .afterCompilation
  add := fun declaration syntax_ attributeKind => do
    let reading ← match syntax_[1].getOptional? with
      | some argument =>
        let head ← Elab.realizeGlobalConstNoOverloadWithInfo argument
        let statement ← (forallTelescopeReducing (← getConstInfo declaration).type
          fun _ conclusion => pure conclusion : MetaM Expr).run'
        unless statement.isAppOfArity ``Iff 2 do
          throwError "{declaration}: a conditional reading of `{head}` is an equivalence"
        pure { head, declaration, kind := .conditional : Reading }
      | none =>
        let some (head, kind) ← (readingHead? declaration).run'
          | throwError "{declaration}: `@[decompose_reading]` needs an equality of \
              requests, or a request defined as its program"
        if ((RequestMetadata.State.requestFactsFor? (← getEnv) head).bind (·.schema?)).isSome then
          throwError "{declaration}: `{head}` is a base request, which is not read"
        pure { head, declaration, kind }
    readingExtension.add reading attributeKind
    Ch.Registry.Provenance.record `decompose_reading declaration attributeKind
}

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
