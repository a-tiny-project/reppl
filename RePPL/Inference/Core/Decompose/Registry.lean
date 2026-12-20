module
public import Lean.Elab.InfoTree.Main
public import Lean.Meta.AppBuilder
public import Lean.Util.CollectFVars
import RePPL.Ch.Registry.Provenance
public import RePPL.Ch.Surface.Derived.Normalize

public import RePPL.Inference.Core.Decompose.Descriptor
public import RePPL.Inference.Core.Decompose.Absent
public import RePPL.Inference.Core.Rules
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
import all Lean.Meta.PPGoal
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.PPGoal
import all Lean.Meta.Tactic.Simp.SimpCongrTheorems
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Simp.SimpCongrTheorems
import all Lean.Parser.Extension
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Extension
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # The cell registry

A cell is a construct together with a key: a base schema, or a former. Its
status says what the layer may do at a goal of that shape.

- `@[decompose c k]` registers a rule whose conclusion answers key `k` at a
  program built by construct `c`, from answers at the parts. `(rank := r)`, a
  priority or a rank as `@[algorithm]` takes, orders it among the rules at its
  construct and key. A rule without one takes the default priority, 1000.
- `(transport := p)` names a premise through which the rule carries its
  conclusion's request to one part of its construct: an answer to a request
  with the same cell key, at a program that is that part (or the part
  instantiated), keeping every parameter of the request the program does not
  type, such as a population's count. Registration checks each. `apply_rule`
  reaches a site beneath the goal only through transports.
- `@[decompose_absent c k (builder := b)]` registers a counterexample to the
  section's default builder `b` at the cell. A closed `Absent` certificate
  supplies actual answers to the source parts and refutes the exhibit that
  `b` builds from those answers. An absent cell says that builder fails, not
  that no law exists. Another builder may still answer the cell.
- `@[decompose_waiting c k]` registers a rule stated through the kernel
  interpreter, whose cell waits until the rule is restated at readings.

A key is written `weighted`, `density` or `integral` for a schema, or as a
former with its tag: `qualify g`, `pullback f`, `sections g`, `preserve a` or
`pointwise`. Registration checks a rule against its declared cell. Its
conclusion must have that key, and its program must have that construct.
Every status except waiting refuses a declaration stated through a retiring
module, and an absent cell refuses a builder stated through one as well. The
registry holds names, so registering adds no import to the layer. -/

set_option autoImplicit false

namespace RePPL.Inference.Core.Decompose.Registry

open Lean Meta Elab

/-- A cell's key: a base schema, a former, or `any` for a request-polymorphic
rule whose conclusion request is a binder. -/
inductive CellKey where
  | schema (schema : RequestMetadata.State.Decompose.Schema)
  | former (former : Descriptor.Former)
  | any
  deriving BEq, Hashable, Repr, Inhabited

instance : ToMessageData CellKey where
  toMessageData | .schema .weighted => "weighted"
                | .schema .density => "density"
                | .schema .integral => "integral"
                | .former former => m!"{former}"
                | .any => "any"

/-- The key a descriptor answers to: its outermost keying former, or else its
schema. -/
def _root_.RePPL.Inference.Core.Decompose.Descriptor.key? (descriptor : Descriptor) : Option CellKey :=
  match descriptor.formers.find? (·.keys) with
  | some former => some (.former former)
  | none => descriptor.schema.map .schema

/-- The constructs, by the short name an attribute writes. A `Phrase` constructor
is matched after `whnfR`. A derived form is matched at its own name, before it
unfolds. `normalize` is the total normalizer's `ok` arm promoted to a
probability law. -/
def constructs : Array (Name × Name) :=
  #[(`bind, ``RePPL.Ch.Syntax.Core.Phrase.bind), (`vmap, ``RePPL.Ch.Syntax.Core.Phrase.vmap),
    (`lift, ``RePPL.Ch.Syntax.Core.Phrase.lift), (`rename, ``RePPL.Ch.Syntax.Core.Phrase.rename),
    (`mem, ``RePPL.Ch.Syntax.Core.Phrase.mem),
    (`memRec, ``RePPL.Ch.Syntax.Core.Phrase.memRec),
    (`superpose, ``RePPL.Ch.Syntax.Core.Phrase.superpose),
    (`normalize, ``RePPL.Ch.Syntax.Core.Code.normalizeOk),
    (`keepBlock, `RePPL.Ch.Syntax.Core.Code.keepBlock),
    (`score, ``RePPL.Ch.Syntax.Core.Phrase.score),
    (`sumCases, ``RePPL.Ch.Syntax.Core.Phrase.sumCases),
    (`thunk, ``RePPL.Ch.Syntax.Core.Phrase.thunk), (`force, ``RePPL.Ch.Syntax.Core.Phrase.force),
    (`listFold, ``RePPL.Ch.Syntax.Core.Phrase.listFold),
    (`foldM, ``RePPL.Ch.Syntax.Core.Phrase.foldM), (`fix, ``RePPL.Ch.Syntax.Core.Phrase.fix),
    (`promote, ``RePPL.Ch.Syntax.Core.Phrase.promote),
    (`condition, ``RePPL.Ch.Syntax.Core.Code.condition)]

/-- The construct of a program: `normalize` at a promoted total normalizer's
`ok` arm, a derived form's name, or else its `Phrase` constructor after
`whnfR`. A weakened program has the construct it weakens, because a normalized
answer states its source beneath the normalizer's binder. -/
partial def constructOf? (program : Expr) : MetaM (Option Name) := do
  let program ← instantiateMVars program
  let bare ← whnfR program.consumeMData
  if bare.isAppOf ``Ch.Syntax.Core.Phrase.weaken then return ← constructOf? bare.appArg!
  if bare.isAppOf ``Ch.Syntax.Core.Phrase.promote then
    if (← whnfR bare.appArg!).getAppFn.constName? ==
        some ``RePPL.Ch.Syntax.Core.Code.normalizeOk then
      return some ``RePPL.Ch.Syntax.Core.Code.normalizeOk
  if let some head := program.getAppFn.constName? then
    if constructs.any (·.2 == head) then return some head
  let head := (← whnfR program).getAppFn.constName?
  return head.filter fun head => constructs.any (·.2 == head)

/-- The structure beneath a term that is a projection: the argument of a
projection node, or of a projection function applied to its structure. -/
def projected? (environment : Environment) (term : Expr) : Option Expr :=
  match term.getAppFn with
  | .proj _ _ beneath => some beneath
  | .const name _ =>
      (environment.getProjectionFnInfo? name).bind fun information =>
        term.getAppArgs[information.numParams]?
  | _ => none

/-- The definition a term is a field of: the innermost structure beneath the
projections the term is stuck at after `whnfR`, when that structure is a
definition that unfolds. `none` for a term that is no projection, and for one
whose structure is no definition. -/
partial def namedThrough? (term : Expr) : MetaM (Option Expr) := do
  let term ← whnfR (← instantiateMVars term).consumeMData
  let some beneath := projected? (← getEnv) term | return none
  if let some named ← namedThrough? beneath then return some named
  let beneath ← whnfR beneath
  if (← unfoldDefinition? beneath).isSome then return some beneath else return none

/-- A field of a definition with that definition unfolded, after `whnfR`, so
the projections are taken and the definition's value is not carried along.
`none` for a term `namedThrough?` names no definition for. -/
partial def unfoldField? (term : Expr) : MetaM (Option Expr) := do
  let term ← whnfR (← instantiateMVars term).consumeMData
  let some beneath := projected? (← getEnv) term | return none
  let unfolded ← match ← unfoldField? beneath with
    | some unfolded => pure unfolded
    | none =>
        let some unfolded ← unfoldDefinition? (← whnfR beneath) | return none
        pure unfolded
  let rebuilt ← match term.getAppFn with
    | .proj type index _ => pure (mkAppN (.proj type index unfolded) term.getAppArgs)
    | .const name _ =>
        let some information := (← getEnv).getProjectionFnInfo? name | return none
        pure (mkAppN term.getAppFn (term.getAppArgs.set! information.numParams unfolded))
    | _ => return none
  return some (← whnfR rebuilt)

/-- A goal read as far as its head needs: the definitions at its head unfolded,
with the reductions `whnfCore` makes, and no argument evaluated. A `Safe`
goal stays a proposition about its program instead of the program's
denotation computed. -/
def headNormal (term : Expr) : (fuel : Nat := 64) → MetaM Expr
  | 0 => whnfCore term
  | fuel + 1 => do
      let term ← whnfCore term
      match ← unfoldDefinition? term with
      | some unfolded => headNormal unfolded fuel
      | none => return term

/-- `forallTelescope` through binders that `headNormal` exposes. -/
partial def headTelescope {α : Type} (type : Expr) (k : Array Expr → Expr → MetaM α) :
    MetaM α := do
  let type ← headNormal type
  unless type.isForall do return ← k #[] type
  forallTelescope type fun binders body =>
    headTelescope body fun more inner => k (binders ++ more) inner

/-- A program with its head definition unfolded once, after `whnfR`: the step
by which a named program shows its body's construct. If a match remains,
read just the selected arm when its discriminants compute at default
transparency. For a field of a definition, unfold that definition
(`unfoldField?`), and likewise the other fields of it the request is stated
at (`restateFields`). Return `none` when no step applies. A caller repeats
this up to its own stopping point. -/
def unfoldHead? (program : Expr) : MetaM (Option Expr) := do
  let program ← whnfR (← instantiateMVars program).consumeMData
  if let some unfolded ← unfoldDefinition? program then return some unfolded
  if let .reduced arm ← withDefault (reduceMatcher? program) then return some arm
  unfoldField? program

/-- The outermost parts of a term that read as a field of the definition
`named` (`namedThrough?`): a projection of it, or a reducible definition over
one, as an abbreviation of a field is. Only parts that mention `named` and have
no loose bound variable are read. -/
partial def fieldsOf (named term : Expr) (found : Array Expr := #[]) : MetaM (Array Expr) := do
  unless (term.find? (· == named)).isSome do return found
  if !term.hasLooseBVars && term != named then
    if (← namedThrough? term) == some named then
      return if found.contains term then found else found.push term
  match term with
  | .app function argument => fieldsOf named argument (← fieldsOf named function found)
  | .lam _ domain body _ | .forallE _ domain body _ =>
      fieldsOf named body (← fieldsOf named domain found)
  | .letE _ type value body _ =>
      fieldsOf named body (← fieldsOf named value (← fieldsOf named type found))
  | .mdata _ body | .proj _ _ body => fieldsOf named body found
  | _ => return found

/-- `site` with each field of the definition `named` it is stated at unfolded
(`unfoldField?`). A field of any other definition, and `named` where no field
of it is taken, stay as they are. -/
def restateFields (named site : Expr) : MetaM Expr := do
  let mut restated : Array (Expr × Expr) := #[]
  for field in ← fieldsOf named site do
    let some unfolded ← unfoldField? field | continue
    restated := restated.push (field, unfolded)
  if restated.isEmpty then return site
  return site.replace fun part => (restated.find? (·.1 == part)).map (·.2)

/-- The bound on the `unfoldHead?` steps a caller takes. -/
def unfoldBound : Nat := 64

/-- What the layer may do at a cell. -/
inductive Status where
  | rule
  | absent
  | waiting
  deriving BEq, Repr, Inhabited

/-- What a rule's precheck says of a program: admit it, or refuse it, each with
the reason the trace shows. -/
inductive PrecheckVerdict where
  | admit (reason : MessageData)
  | refuse (reason : MessageData)
  deriving Inhabited

/-- A rule's precheck: an untrusted planning policy, read at a program in the
form selection read the rule's construct at, before the rule becomes a
candidate. A precheck is cheap and syntactic: it reduces heads by `whnfR` alone,
and takes no `whnf`, no default, no kernel reduction and no instance synthesis.
It leaves the state as it found it, assigning no metavariable. It refuses only
where it knows the policy fails, and admits where it cannot tell. The kernel
still checks every answer, so a precheck chooses among plans and never makes an
answer pass. -/
abbrev Precheck := Expr → MetaM PrecheckVerdict

/-- A rule can also inspect the request at which its program is read. -/
abbrev RequestPrecheck := Expr → Precheck

/-- A module registers its precheck under the name its rules use. Registration
runs on every import. Holding the functions here lets selection read a rule's
policy without evaluating a declaration by name. -/
initialize precheckRegistry : IO.Ref (NameMap RequestPrecheck) ← IO.mkRef {}

/-- Register a check of a request and a program. -/
def registerRequestPrecheck (name : Name) (precheck : RequestPrecheck) : IO Unit :=
  precheckRegistry.modify (·.insert name precheck)

/-- Register a check of a program, independent of the request. -/
def registerPrecheck (name : Name) (precheck : Precheck) : IO Unit :=
  registerRequestPrecheck name fun _ => precheck

structure Transport where
  premise : Name
  index : Nat
  direct : Bool
  deriving Inhabited

/-- One registered cell. -/
structure Cell where
  construct : Name
  key : CellKey
  status : Status
  declaration : Name
  /-- The default builder an absent cell's theorem refutes. -/
  builder : Option Name := none
  /-- The rank that orders a rule among the cells of its stage. -/
  rank : Nat := 1000
  /-- The rank band of a rule cell, defaulting to the rule band. -/
  band : Rules.Band := .rule
  /-- The rule's precheck, a `Precheck`, when it has one. -/
  precheck : Option Name := none
  /-- The premises through which the rule carries its conclusion's request to a
  part of its construct, each with the index of the construct's argument that
  premise's program is. -/
  transports : Array Transport := #[]
  deriving Inhabited

initialize cellExtension : ScopedEnvExtension Cell Cell (Array Cell) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

/-- The cells registered at a construct and key, in registration order. -/
def cellsAt (environment : Environment) (construct : Name) (key : CellKey) : Array Cell :=
  (cellExtension.getState environment).filter fun cell =>
    cell.construct == construct && cell.key == key

/-- The line a report gives for a cell. -/
def Cell.report (cell : Cell) : CoreM MessageData := do
  let construct := ((constructs.find? (·.2 == cell.construct)).map (·.1)).getD cell.construct
  let at_ := m!"{construct} × {cell.key}"
  match cell.status with
  | .rule => return m!"{at_}: rule `{cell.declaration}`"
  | .absent =>
      let builder := cell.builder.getD .anonymous
      return m!"{at_}: the default builder `{builder}` fails, by `{cell.declaration}`"
  | .waiting => return m!"{at_}: waiting on the reading port of `{cell.declaration}`"

/-- The line a report gives for a descriptor that keys no cell. -/
def _root_.RePPL.Inference.Core.Decompose.Descriptor.report (descriptor : Descriptor) : MessageData :=
  match descriptor.key?, descriptor.base with
  | some key, _ => m!"key {key}"
  | none, some base =>
      match descriptor.conditional with
      | some reading => m!"`{base}` is read only under the premises of `{reading}`"
      | none => m!"no reading for `{base}`"
  | none, none => m!"no reading: the base request is not a named constant"

/-! ### Attributes -/

/-- `decompose c k` and its siblings: a construct and a key. -/
syntax decomposeCell := ident ident (ppSpace ident)?

syntax (name := decompose) "decompose " decomposeCell
  (atomic(" (" &"rank") " := " (num <|> ident) ")")?
  (atomic(" (" &"precheck") " := " ident ")")?
  (atomic(" (" &"transport") " := " ident+ ")")? : attr
syntax (name := decompose_absent) "decompose_absent " decomposeCell
  " (" &"builder" " := " ident ")" : attr
syntax (name := decompose_waiting) "decompose_waiting " decomposeCell : attr

/-- The key a written key names: a schema, `any`, or a former with its tag. -/
def parseKey (written : Syntax) (tag : Option Syntax) : CoreM CellKey := do
  let tag ← match tag with
    | some tag => some <$> realizeGlobalConstNoOverloadWithInfo tag
    | none => pure none
  match written.getId, tag with
  | `weighted, none => pure (.schema .weighted)
  | `density, none => pure (.schema .density)
  | `integral, none => pure (.schema .integral)
  | `any, none => pure .any
  | `pointwise, none => pure (.former .pointwise)
  | `qualify, some tag => pure (.former (.qualify tag))
  | `pullback, some tag => pure (.former (.pullback tag))
  | `sections, some tag => pure (.former (.sections tag))
  | `preserve, some tag => pure (.former (.preserve tag))
  | written, _ => throwError "`{written}` is not a key: write `weighted`, `density`, \
        `integral`, `any`, `pointwise`, or `qualify`, `pullback`, `sections` or `preserve` \
        with its tag"

/-- The construct and key an attribute names. -/
def parseCell (syntax_ : Syntax) : CoreM (Name × CellKey) := do
  let cell := syntax_[1]
  let constructName := cell[0].getId
  let some (_, construct) := constructs.find? (·.1 == constructName)
    | throwError "`{constructName}` is not a construct; the constructs are \
        {", ".intercalate (constructs.map (·.1.toString)).toList}"
  return (construct, ← parseKey cell[1] cell[2].getOptional?)

/-- Check that a rule's conclusion is an answer with the declared key, at a
program with the declared construct. -/
def checkRule (attrName declaration construct : Name) (key : CellKey) : MetaM Unit := do
  forallTelescopeReducing (← getConstInfo declaration).type fun _ conclusion => do
    let some (request, program) ← Descriptor.answerParts? conclusion
      | throwError "{declaration}: `@[{attrName}]` needs a conclusion that is an answer \
          or a plan of one"
    if key == .any then
      unless (← whnfR request).isFVar do
        throwError "{declaration}: `@[{attrName}]` declares the key any, and the \
          conclusion's request is not a polymorphic binder"
    else
      let descriptor ← Descriptor.describe request
      unless descriptor.key? == some key do
        throwError "{declaration}: `@[{attrName}]` declares the key {key}, and the \
          conclusion has {descriptor.report}"
    let found ← constructOf? program
    unless found == some construct do
      throwError "{declaration}: `@[{attrName}]` declares the construct `{construct}`, \
        and the conclusion's program is {found.getD `none}"

/-- Check the closed, typed counterexample's builder, output request and
reconstructed source. Ordinary refutations and premise-bearing declarations
cannot register absent cells. -/
def checkAbsent (declaration builder construct : Name) (key : CellKey) : MetaM Unit := do
  unless construct == ``Ch.Syntax.Core.Phrase.lift do
    throwError "{declaration}: `@[decompose_absent]` has no frame for construct {construct}"
  let type ← whnfR (← getConstInfo declaration).type
  if type.isForall then
    throwError "{declaration}: `@[decompose_absent]` needs a closed `Absent` certificate, \
      without premises or parameters"
  unless type.isAppOfArity ``Absent 8 do
    throwError "{declaration}: `@[decompose_absent]` needs a closed `Absent` certificate"
  let named := type.getArg! 6
  unless named.getAppFn.isConstOf builder do
    throwError "{declaration}: `@[decompose_absent]` declares builder `{builder}`, \
      and the certificate's builder is{indentExpr named}"
  let descriptor ← Descriptor.describe (type.getArg! 5)
  unless descriptor.key? == some key do
    throwError "{declaration}: `@[decompose_absent]` declares the key {key}, \
      and the certificate has {descriptor.report}"
  let frame ← whnf (type.getArg! 3)
  let program ← mkAppM ``Absent.Frame.source #[frame]
  let found ← constructOf? program
  unless found == some construct do
    throwError "{declaration}: `@[decompose_absent]` declares the construct `{construct}`, \
      and the certificate's source is {found.getD `none}"

/-- The rank and band a rule's attribute writes: a bare priority in the rule
band, or a named `PolicyRank` of the category its conclusion's request is of. -/
def parseCellRank (declaration : Name) (written : Syntax) : AttrM (Nat × Rules.Band) := do
  if let some value := written.isNatLit? then return (value, .rule)
  let rankName ← realizeGlobalConstNoOverloadWithInfo written
  let some rank ← (Rules.policyRank? rankName).run'
    | throwError "{declaration}: `{rankName}` is not a rank"
  let key ← (forallTelescopeReducing (← getConstInfo declaration).type fun _ conclusion =>
    Rules.requestKey? conclusion).run'
  unless key.bind (Rules.categoryOf? (← getEnv)) == some rank.category do
    throwError "{declaration}: the rank `{rankName}` orders {repr rank.category}, and the \
      cell's request is of another category"
  return (rank.value, rank.band)

/-- Resolve the precheck named by a rule and check its registration. -/
def parsePrecheck (declaration : Name) (written : Syntax) : AttrM Name := do
  let name ← realizeGlobalConstNoOverloadWithInfo written
  let type := (← getConstInfo name).type
  unless type.isConstOf ``Precheck || type.isConstOf ``RequestPrecheck do
    throwError "{declaration}: the precheck `{name}` needs the type `Precheck` or `RequestPrecheck`"
  unless ((← precheckRegistry.get).find? name).isSome do
    let register := if type.isConstOf ``Precheck then "registerPrecheck" else "registerRequestPrecheck"
    throwError "{declaration}: the precheck `{name}` is not registered: an imported module \
      registers it with `meta initialize {register} ``{name} {name}`"
  return name

/-- The argument of a program's construct that a premise's program is: the
argument itself, or an explicit argument of the premise program's head, as a
body is of its instantiation at a value. -/
def transportFor? (premise : Name) (arguments : Array Expr) (premiseProgram : Expr) :
    MetaM (Option Transport) := do
  let premiseProgram := (← instantiateMVars premiseProgram).consumeMData
  if let some index := arguments.findIdx? (·.consumeMData == premiseProgram) then
    return some { premise, index, direct := true }
  let mut found : Option Transport := none
  for index in [0:arguments.size] do
    let argument := arguments[index]!.consumeMData
    unless argument.isFVar do continue
    unless (← whnfR (← inferType argument)).isAppOf ``Ch.Syntax.Core.Phrase do continue
    if premiseProgram.containsFVar argument.fvarId! then
      if found.isSome then return none
      found := some { premise, index, direct := false }
  return found

/-- Check a transport premise of a rule: an answer to a request with the
conclusion's cell key, at a program that is one argument of the conclusion's
construct, keeping every parameter of the conclusion's request that the program
does not type. -/
def checkTransport (declaration premise : Name) (key : CellKey) : MetaM Transport := do
  forallTelescopeReducing (← getConstInfo declaration).type fun binders conclusion => do
    let some (request, program) ← Descriptor.answerParts? conclusion
      | throwError "{declaration}: a transport needs a conclusion that is an answer"
    let some binder ← binders.findM? fun binder => do
        return (← binder.fvarId!.getUserName).eraseMacroScopes == premise
      | throwError "{declaration}: it has no premise `{premise}` to transport through"
    let premiseType ← inferType binder
    let some (kept, premiseProgram) ← Descriptor.answerParts? premiseType
      | throwError "{declaration}: the transport premise `{premise}` is not an answer"
    if key == .any then
      unless kept == request do
        throwError "{declaration}: the transport premise `{premise}` does not keep the \
          polymorphic request"
    else
      let keptKey := (← Descriptor.describe kept).key?
      unless keptKey == some key do
        throwError "{declaration}: the transport premise `{premise}` asks {keptKey.map (m!"{·}") |>.getD m!"no cell key"}, \
          and the conclusion asks {key}; a transport keeps the request"
    let bare ← whnfR program
    let some transport ← transportFor? premise bare.getAppArgs premiseProgram
      | throwError "{declaration}: the transport premise `{premise}`'s program{indentExpr premiseProgram}\nis no argument of the conclusion's construct{indentExpr bare}"
    let typed := (collectFVars {} (← instantiateMVars (← inferType program))).fvarIds
    let typedAll := (collectFVars {} program).fvarIds ++ typed
    for parameter in binders do
      let id := parameter.fvarId!
      unless request.containsFVar id do continue
      if typedAll.contains id then continue
      let parameterType ← instantiateMVars (← inferType parameter)
      if typedAll.any parameterType.containsFVar then continue
      unless kept.containsFVar id do
        throwError "{declaration}: the transport premise `{premise}` does not keep the \
          request's parameter `{← id.getUserName}`"
    return transport

/-- A cell's precheck at a program. A precheck that throws admits: it is a
policy, and an error is no knowledge that the policy fails. -/
def Cell.prechecked (cell : Cell) (request program : Expr) : MetaM (Option PrecheckVerdict) := do
  let some name := cell.precheck | return none
  let some precheck := (← precheckRegistry.get).find? name
    | return some (.admit m!"the precheck `{name}` is not registered here")
  try
    some <$> withoutModifyingState (precheck request program)
  catch error =>
    return some (.admit m!"it threw: {error.toMessageData}")

/-- Register a cell with a status, after its status's checks. -/
def addCell (attrName : Name) (status : Status) (declaration : Name) (syntax_ : Syntax)
    (kind : AttributeKind) : AttrM Unit := do
  let (construct, key) ← parseCell syntax_
  let mut builder := none
  let mut rank := 1000
  let mut band := Rules.Band.rule
  let mut precheck := none
  let mut transports := #[]
  match status with
  | .rule =>
      (checkRule attrName declaration construct key).run'
      if syntax_[2].getNumArgs > 0 then
        (rank, band) ← parseCellRank declaration syntax_[2][3]
      if syntax_[3].getNumArgs > 0 then
        precheck := some (← parsePrecheck declaration syntax_[3][3])
      if syntax_[4].getNumArgs > 0 then
        for written in syntax_[4][3].getArgs do
          let premise := written.getId.eraseMacroScopes
          transports := transports.push (← (checkTransport declaration premise key).run')
  | .waiting => (checkRule attrName declaration construct key).run'
  | .absent =>
      let named ← realizeGlobalConstNoOverloadWithInfo syntax_[5]
      (checkAbsent declaration named construct key).run'
      builder := some named
  cellExtension.add { construct, key, status, declaration, builder, rank, band, precheck, transports } kind
  Ch.Registry.Provenance.record attrName declaration kind

initialize
  for (attrName, status, descr) in [
      (`decompose, Status.rule, "register a decomposition rule at a construct and key"),
      (`decompose_absent, .absent,
        "register a counterexample to a decomposition cell's default builder"),
      (`decompose_waiting, .waiting,
        "register a decomposition cell waiting on its rule's restatement at readings")] do
    registerBuiltinAttribute {
      name := attrName
      descr
      applicationTime := .afterCompilation
      add := fun declaration syntax_ kind => addCell attrName status declaration syntax_ kind
      erase := fun declaration => do
        unless (cellExtension.getState (← getEnv)).any
            (fun cell => cell.declaration == declaration && cell.status == status) do
          throwError "`{declaration}` has no `@[{attrName}]` registration"
        modifyEnv fun environment => cellExtension.modifyState environment
          (·.filter fun cell => !(cell.declaration == declaration && cell.status == status))
    }

structure BridgePremise where
  binder : Nat
  key : CellKey
  weakeningDepth : Nat
  programBinder : Nat
  dependencies : Array Nat := #[]
  deriving Inhabited, Repr

structure Bridge where
  sources : Array CellKey
  premises : Array BridgePremise
  target : CellKey
  declaration : Name
  /-- The named rank it was registered at, and that rank's value and band. -/
  rankName : Name
  rank : Nat
  band : Rules.Band := .registered
  deriving Inhabited

initialize bridgeExtension : ScopedEnvExtension Bridge Bridge (Array Bridge) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

/-- The bridges whose conclusion has a key, in registration order. -/
def bridgesTo (environment : Environment) (key : CellKey) : Array Bridge :=
  (bridgeExtension.getState environment).filter (·.target == key)

/-- Whether a declaration is a registered bridge. -/
def isBridge (environment : Environment) (declaration : Name) : Bool :=
  (bridgeExtension.getState environment).any (·.declaration == declaration)

/-- A key as an attribute writes it. -/
syntax decomposeKey := ident (ppSpace ident)?

declare_syntax_cat decomposeSources
syntax decomposeKey : decomposeSources
syntax "[" decomposeKey,+ "]" : decomposeSources

syntax (name := decompose_bridge) "decompose_bridge " decomposeSources " → " decomposeKey
  " (" &"rank" " := " ident ")"
  (" (" &"programs" " := " "[" ident,+ "]" ")")? : attr

partial def weakeningDepth? (program source : Expr) : MetaM (Option Nat) := do
  let program ← instantiateMVars program
  if program == source then return some 0
  if program.isAppOf ``Ch.Syntax.Core.Phrase.weaken then
    return (← weakeningDepth? program.appArg! source).map (· + 1)
  return none

def checkBridgeSources (declaration : Name) (sources : Array CellKey) (target : CellKey)
    (programs : Array Name := #[]) :
    MetaM (Array BridgePremise) := do
  if sources.isEmpty then
    throwError "{declaration}: `@[decompose_bridge]` needs at least one source key"
  if sources.contains target then
    throwError "{declaration}: `@[decompose_bridge]` cannot name the target key {target} as a source"
  forallTelescopeReducing (← getConstInfo declaration).type fun binders conclusion => do
    let some (request, program) ← Descriptor.answerParts? conclusion
      | throwError "{declaration}: `@[decompose_bridge]` needs a conclusion that is an answer \
          or a plan of one"
    let descriptor ← Descriptor.describe request
    unless descriptor.key? == some target do
      throwError "{declaration}: `@[decompose_bridge]` declares the conclusion's key {target}, \
        and the conclusion has {descriptor.report}"
    let program ← instantiateMVars program
    unless program.isFVar && binders.contains program do
      throwError "{declaration}: `@[decompose_bridge]` needs the conclusion's program to be a \
        variable, which a bridge does not take apart, and it is{indentExpr program}"
    unless programs.isEmpty || programs.size == sources.size do
      throwError "{declaration}: `@[decompose_bridge]` needs one program binder per source key"
    let targetBinder := binders.idxOf program
    let programBinders ← programs.mapM fun name => do
      let some position ← (Array.range binders.size).findM? fun position => do
        return (← binders[position]!.fvarId!.getUserName).eraseMacroScopes == name.eraseMacroScopes
        | throwError "{declaration}: `@[decompose_bridge]` names unknown program binder `{name}`"
      return position
    let mut premises : Array BridgePremise := #[]
    for position in [:binders.size] do
      let binder := binders[position]!
      let parts ← forallTelescopeReducing (← inferType binder) fun _ premise =>
        Descriptor.answerParts? premise
      let some (premiseRequest, premiseProgram) := parts | continue
      let premiseDescriptor ← Descriptor.describe premiseRequest
      let some expected := sources[premises.size]?
        | throwError "{declaration}: `@[decompose_bridge]` has an undeclared answer premise \
            `{← binder.fvarId!.getUserName}`"
      unless premiseDescriptor.key? == some expected do
        throwError "{declaration}: `@[decompose_bridge]` declares premise {premises.size + 1} \
          with key {expected}, and `{← binder.fvarId!.getUserName}` has {premiseDescriptor.report}"
      let programBinder := programBinders[premises.size]?.getD targetBinder
      let declaredProgram := binders[programBinder]!
      let some weakeningDepth ← weakeningDepth? premiseProgram declaredProgram
        | throwError "{declaration}: `@[decompose_bridge]` needs each answer premise at the \
            declared program binder or a weakening of it, and `{← binder.fvarId!.getUserName}` \
            is at{indentExpr premiseProgram}"
      let mut dependencies := #[]
      for dependency in programBinders.push targetBinder do
        if dependencies.contains dependency then continue
        let mut reachable := #[binders[dependency]!.fvarId!]
        for earlier in binders[:position] do
          let type ← instantiateMVars (← inferType earlier)
          if reachable.any type.containsFVar then reachable := reachable.push earlier.fvarId!
        if reachable.any premiseRequest.containsFVar then
          dependencies := dependencies.push dependency
      premises := premises.push ⟨position, expected, weakeningDepth, programBinder, dependencies⟩
    unless premises.size == sources.size do
      throwError "{declaration}: `@[decompose_bridge]` declares {sources.size} answer premises, \
        and it has {premises.size}"
    let mut connected := #[targetBinder]
    for _ in [:programBinders.size] do
      for premise in premises do
        if connected.contains premise.programBinder ||
            premise.dependencies.any connected.contains then
          for dependency in #[premise.programBinder] ++ premise.dependencies do
            unless connected.contains dependency do connected := connected.push dependency
    for source in programBinders do
      unless connected.contains source do
        throwError "{declaration}: `@[decompose_bridge]` program binder \
          `{← binders[source]!.fvarId!.getUserName}` has no answer-request dependency \
          connecting it to the conclusion's program"
    return premises

def checkBridge (declaration : Name) (source target : CellKey) : MetaM Unit := do
  discard <| checkBridgeSources declaration #[source] target

/-- Register a bridge after its check, at its rank's value. -/
def addBridge (declaration : Name) (syntax_ : Syntax) (kind : AttributeKind) : AttrM Unit := do
  let written := syntax_[1]
  let keys := if written[0].isToken "[" then written[1].getSepArgs else #[written[0]]
  let sources ← keys.mapM fun key => parseKey key[0] key[1].getOptional?
  let target ← parseKey syntax_[3][0] syntax_[3][1].getOptional?
  let programs := if syntax_[9].isNone then #[]
    else syntax_[9][4].getSepArgs.map (·.getId)
  let premises ← (checkBridgeSources declaration sources target programs).run'
  let rankName ← realizeGlobalConstNoOverloadWithInfo syntax_[7]
  let some rank ← (Rules.policyRank? rankName).run'
    | throwError "{declaration}: `{rankName}` is not a rank"
  let key ← (forallTelescopeReducing (← getConstInfo declaration).type fun _ conclusion =>
    Rules.requestKey? conclusion).run'
  unless key.bind (Rules.categoryOf? (← getEnv)) == some rank.category do
    throwError "{declaration}: the rank `{rankName}` orders {repr rank.category}, and the \
      bridge's request is of another category"
  bridgeExtension.add
    { sources, premises, target, declaration, rankName, rank := rank.value, band := rank.band } kind
  Ch.Registry.Provenance.record `decompose_bridge declaration kind

initialize
  registerBuiltinAttribute {
    name := `decompose_bridge
    descr := "register a bridge between two keys at one program"
    applicationTime := .afterCompilation
    add := fun declaration syntax_ kind => addBridge declaration syntax_ kind
  }

/-! ### Law rewrites

`@[law_rewrite k c]` registers a theorem `LawRefines p q` as a rewrite of kind
`k` that eliminates construct `c`. One premise produces the rewritten program.
By default it is `f … p = .ok q`: `derive` reduces its left side with the
kernel to find `q` and closes it by `rfl`. A rewrite that names a compiler,
`(compiler := t)`, has exactly one premise that mentions `q`, a proposition of
any form, and `t` closes it, building `q` and the proof together. Nothing then
evaluates `q`, so named codes keep their names, and the kernel checks the
proof `t` built. The discharger, `safe` unless `(discharger := t)` names
another tactic, closes every other premise. Both tactics are kept as the
attribute parsed them, without source positions. The registry owns the
transport, `Answer.ofLawRefines`, so a rewrite answers every request about a
law.

A rewrite's kind says what it does with a program's structure. An `exploit`
rewrite uses it, as collapsing memo or enumerating a block does, and a
`realize` rewrite encodes it in a richer program, as passing a store does.
`derive` tries exploiting rewrites before realizing ones, and each kind in
registration order, before the rules at a goal, though after an algorithm or rule
that `derive using` lists there. A request that has a plan is the exception for
realizing rewrites: its plan delivers the program, so `derive` tries them where
that delivery is asked, after the deliveries of the program as written, and not
at the answer. A `shape` rewrite changes only
how a program is written, as reducing a bind of a return does. `derive` tries
it last, at a goal every rule refuses, and never while it derives a law
rewrite's premises, a shape rewrite's own included. So a program that derives as
written keeps its structure, a rewrite whose premises derive only once reshaped
gives way to the rules, and inverse shape rewrites cannot undo each other. A
rewrite may name no construct and instead a test, `(when := f)` with `f` a
function from programs to `Bool`: it
applies where the kernel reduces `f p` to `true`. Naming both restricts a
construct's rewrite further. A rewrite with no construct makes progress by
changing the program, and `derive` does not try it again inside the program it
produced. `attribute [-law_rewrite] d` removes every registration of `d` until
the end of the current section, as `-simp` does, and refuses a declaration that
has none. -/

/-- What a law rewrite does with a program's structure: uses it, encodes it in
a richer program, or only changes how the program is written. -/
inductive RewriteKind where
  | exploit
  | realize
  | shape
  deriving Inhabited, Repr, BEq, DecidableEq

/-- One registered law rewrite: its kind, the construct it eliminates or the
test that says where it applies, and the position of its producing premise. -/
structure LawRewrite where
  kind : RewriteKind
  construct : Option Name
  declaration : Name
  producing : Nat
  applies : Option Name := none
  compiler : Option Syntax := none
  discharger : Option Syntax := none
  priority : Nat := 0
  deriving Inhabited, Repr

initialize lawRewriteExtension : ScopedEnvExtension LawRewrite LawRewrite (Array LawRewrite) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

syntax (name := law_rewrite) "law_rewrite " ident (ppSpace ident)?
  (atomic(" (" &"when") " := " ident ")")?
  (atomic(" (" &"compiler") " := " tactic ")")?
  (atomic(" (" &"discharger") " := " tactic ")")?
  (atomic(" (" &"priority") " := " num ")")? : attr

/-- The rewritten program of a premise `f … p = .ok q`, when it has that form. -/
def computedRewrite? (type : Expr) : Option Expr :=
  if type.isAppOfArity ``Eq 3 && (type.getArg! 2).isAppOfArity ``Except.ok 3 then
    some ((type.getArg! 2).getArg! 2)
  else none

/-- Check that a rewrite concludes `LawRefines p q` at a variable `q` that one
premise produces, and return that premise's position: the one premise
`f … p = .ok q`, or, for a rewrite with a compiler, the one premise that
mentions `q`, which is a proposition. -/
def checkRewrite (declaration : Name) (compiled : Bool) : MetaM Nat := do
  forallTelescope (← getConstInfo declaration).type fun binders conclusion => do
    let conclusion ← whnfR conclusion
    unless conclusion.isAppOfArity `RePPL.Ch.Meaning.Rewrite.LawRefines 4 do
      throwError "{declaration}: `@[law_rewrite]` needs a conclusion `LawRefines p q`"
    let rewritten := conclusion.getArg! 3
    unless rewritten.isFVar && binders.contains rewritten do
      throwError "{declaration}: `@[law_rewrite]` needs the rewritten program `q` of \
        `LawRefines p q` to be a variable its producing premise determines"
    let producing ← (Array.range binders.size).filterM fun position => do
      let type ← instantiateMVars (← inferType binders[position]!)
      if compiled then return type.containsFVar rewritten.fvarId!
      return computedRewrite? (← whnfR type) == some rewritten
    let #[position] := producing
      | if compiled then
          throwError "{declaration}: `@[law_rewrite]` with a compiler needs exactly one \
            premise that mentions `q`, and it has {producing.size}"
        else
          throwError "{declaration}: `@[law_rewrite]` needs exactly one premise \
            `f … p = .ok q`, and it has {producing.size}"
    if compiled then
      unless ← isProp (← inferType binders[position]!) do
        throwError "{declaration}: `@[law_rewrite]` needs the premise its compiler closes to \
          be a proposition"
    return position

/-- Syntax without source positions, as the registry keeps a tactic: the
parsed tree, not the text of the file it was read from. -/
partial def withoutPositions : Syntax → Syntax
  | .node _ kind arguments => .node .none kind (arguments.map withoutPositions)
  | .atom _ value => .atom .none value
  | .ident _ _ value preresolved => .ident .none value.toString.toRawSubstring value preresolved
  | .missing => .missing

/-- Check that a rewrite's test is a function of one explicit argument, the
program, to `Bool`. -/
def checkApplies (declaration test : Name) : MetaM Unit := do
  forallTelescopeReducing (← getConstInfo test).type fun binders result => do
    let explicit ← binders.filterM fun binder => return (← binder.fvarId!.getBinderInfo).isExplicit
    unless explicit.size == 1 && (← whnfR result).isConstOf ``Bool do
      throwError "{declaration}: `@[law_rewrite]`'s test `{test}` needs to be a function from \
        programs to `Bool`"

/-- Register a law rewrite after its check. -/
def addLawRewrite (declaration : Name) (syntax_ : Syntax) (kind : AttributeKind) :
    AttrM Unit := do
  let rewriteKind ← match syntax_[1].getId with
    | `exploit => pure RewriteKind.exploit
    | `realize => pure RewriteKind.realize
    | `shape => pure RewriteKind.shape
    | other => throwError "`{other}` is not a rewrite kind; the kinds are exploit, realize and \
        shape"
  let construct ← match syntax_[2].getOptional? with
    | none => pure none
    | some written =>
        let constructName := written.getId
        let some (_, construct) := constructs.find? (·.1 == constructName)
          | throwError "`{constructName}` is not a construct; the constructs are \
              {", ".intercalate (constructs.map (·.1.toString)).toList}"
        pure (some construct)
  let applies ← if syntax_[3].getNumArgs == 0 then pure none
    else some <$> realizeGlobalConstNoOverloadWithInfo syntax_[3][3]
  if construct.isNone && applies.isNone then
    throwError "{declaration}: `@[law_rewrite]` with no construct needs `(when := f)`, the \
      test of the programs it applies to"
  if let some test := applies then (checkApplies declaration test).run'
  let tactic (written : Syntax) : Option Syntax :=
    if written.getNumArgs == 0 then none else some (withoutPositions written[3])
  let compiler := tactic syntax_[4]
  let discharger := tactic syntax_[5]
  let priority := if syntax_[6].getNumArgs == 0 then 0 else syntax_[6][3].isNatLit?.getD 0
  let producing ← (checkRewrite declaration compiler.isSome).run'
  lawRewriteExtension.add
    { kind := rewriteKind, construct, declaration, producing, applies, compiler, discharger, priority } kind
  Ch.Registry.Provenance.record `law_rewrite declaration kind

initialize
  registerBuiltinAttribute {
    name := `law_rewrite
    descr := "register a law rewrite of a kind, at a construct or where a test holds"
    applicationTime := .afterCompilation
    add := fun declaration syntax_ kind => addLawRewrite declaration syntax_ kind
    erase := fun declaration => do
      unless (lawRewriteExtension.getState (← getEnv)).any (·.declaration == declaration) do
        throwError "`{declaration}` has no `@[law_rewrite]` registration"
      modifyEnv fun environment => lawRewriteExtension.modifyState environment
        (·.filter (·.declaration != declaration))
  }

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
