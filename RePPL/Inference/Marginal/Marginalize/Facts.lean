module

public import RePPL.Inference.Marginal.Marginalize.Read
public import RePPL.Inference.Marginal.Marginalize.Linear
public import RePPL.Inference.Marginal.Network
public import RePPL.Inference.Marginal.Frame.Emission
public meta import RePPL.Inference.Marginal.Marginalize.Read
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.CollectMVars
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.CollectMVars
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
import all Lean.Meta.WHNF
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.WHNF
import all Lean.Parser.Extension
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Extension
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-! # Facts: a family's theorems as the planner's data

A family says what its callees do at a frame by theorems: a call draws from the
family (`DrawsAs`), a call draws from a chain's kernel at a cell (`ChainsAs`),
a weight is the family's likelihood of a reading (`ScoresAt`). `@[frame_fact]`
on such a theorem registers it, and this file reads a registered theorem's
statement into the data the planner decides by. Nothing here is a tactic and
nothing searches: the planner matches a statement against the registered
patterns, and the rule it then names is the theorem that was read.

**The pattern.** A fact is stated at any frame over any source context, about
values over that context. The statement is read at the context of exactly
those values, each value a variable: the source it concludes about is then a
program over them, read by `Read` as any program is, and a variable of it
stands for any phrase. A call's substitution written by a reducible
abbreviation is read as the abbreviation's body. A proof the statement leaves
to its user, such as that one domain is within another, stands for any proof.

**The roles.** What a fact asks of a value is a premise about it. A value the
fact translates through the frame (`b.translate v = some v'`) must read no
cell. A score fact may instead observe a value in the frame
(`v.subst b.reads.subst = v'`). It can then depend on other cells.
A linear reading (`LinearAt b v reading slope`) must be linear in one cell.
A value without a premise is read as it stands.

**The families.** A draw fact names the family drawn from. A chain fact names
its chain as `chain.kernel`: the cell it extends is of the chain's family, and
it leaves the chain's conditional and the chain's root. A score fact names its
family as `family.likelihood`; a score fact whose weight is itself a variable
says the family takes any weight. Two families are one where they are equal by
definition.

`@[frame_fact named]` registers a fact that holds only for a binder the script
names. -/

namespace RePPL.Inference.Marginal.Marginalize.Facts

open RePPL.Inference.Marginal.Frame

open Lean Meta
open RePPL.Ch.Syntax (Site)
open RePPL.Inference.Marginal.Marginalize.Plan RePPL.Inference.Marginal.Marginalize.Read

/-- What a fact concludes. -/
meta inductive Kind where
  | draws
  | chains
  | scores
  deriving BEq, Repr, Inhabited

/-- What a fact asks of a value. -/
meta inductive Role where
  | translated
  | observed
  | linear
  | free
  deriving BEq, Repr, Inhabited

/-- A fact as read. `arguments` are the callee's arguments for a draw or a
chain, and the one weight for a score; a source variable of level `n` in them
is the fact's `n`th value, whose role is `roles[n]`. `family` is the family of
the cell the fact makes, extends or scores, as a draw family; `chain` is the
conditional and the root a chain leaves. -/
meta structure Pattern where
  declaration : Name
  kind : Kind
  named : Bool
  callee : Option Expr
  arguments : List (Plan.Phrase Payload)
  roles : Array Role
  family : Expr
  chain : Option (Expr × Expr) := none
  keyed : Bool := false
  emission : Bool := false
  deriving Inhabited

/-- Whether a score fact's weight is itself a value: the family takes any. -/
meta def Pattern.anyWeight (pattern : Pattern) : Bool :=
  pattern.kind == .scores && pattern.arguments matches [.source _]

/-- A term with each substitution a reducible abbreviation writes read as the
abbreviation's body: how many arguments a call takes is then in its spelling,
as it is in a program's. -/
meta def spelled (term : Expr) : MetaM Expr :=
  Meta.transform term (pre := fun term => do
    let .const name _ := term.getAppFn | return .continue
    unless ← isReducible name do return .continue
    let writes ← forallTelescope (← getConstInfo name).type fun _ result =>
      pure (result.isAppOf ``RePPL.Ch.Syntax.Binding.Substitution)
    unless writes do return .continue
    let some unfolded ← unfoldDefinition? term | return .continue
    return .visit unfolded.headBeta)

meta def readSource? (term : Expr) : Option Expr := do
  guard (term.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.subst 5)
  guard ((term.getArg! 4).eta.isAppOf ``RePPL.Inference.Marginal.Frame.Reads.subst)
  return term.getArg! 2

meta def tableArgs? (family : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let t ← if family.isAppOf ``CellFamily.table then pure family else whnfR family
  if t.isAppOfArity ``CellFamily.table 7 then
    return some (t.getArg! 4, t.getArg! 6, t.getArg! 5)
  return none

meta def chainParent (chain : Expr) : MetaM Expr := do
  let type ← whnfR (← inferType chain)
  return type.getArg! (type.getAppNumArgs - 3)

meta def chainTable? (chain : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let parent := (← chainParent chain).consumeMData
  unless parent.isAppOf ``CellFamily.toDrawFamily do return none
  tableArgs? parent.appArg!.consumeMData

/-- Shared binder/role parsing for `@[frame_fact]` and `@[network_fact]` statements. -/
meta def parseStatement {α : Type} (declaration : Name)
    (k : Expr → Array Role → Option (Plan.Phrase Payload) → (String → Expr → MetaM Expr) → (Expr → MetaM (Plan.Phrase Payload)) →
      (Expr → MetaM (Expr × List (Plan.Phrase Payload))) → MetaM α) : MetaM α := do
  let constant ← mkConstWithFreshMVarLevels declaration
  let (binders, _, conclusion) ← forallMetaTelescope (← inferType constant)
  let conclusion := conclusion.consumeTypeAnnotations
  let frames ← binders.filterM fun binder => do
    return (← whnfR (← inferType binder)).isAppOfArity ``RePPL.Inference.Marginal.Frame.Frame 2
  let #[frame] := frames | throwError "{declaration}: a fact is stated at one frame"
  let context := (← whnfR (← inferType frame)).appArg!
  unless context.isMVar do
    throwError "{declaration}: a fact is stated at any source context, and this one is at\
      {indentExpr context}"
  let mut paramMVars : Std.HashSet MVarId := {}
  for binder in binders do
    let type ← whnfR (← instantiateMVars (← inferType binder))
    if type.isConstOf ``Nat || type.isConstOf ``RePPL.Ch.Syntax.Type.Shape then
      paramMVars := paramMVars.insert binder.mvarId!
  if conclusion.isAppOf ``ChainsAs then
    let kernel := conclusion.appFn!.appArg!
    if kernel.isAppOf ``Extend.Chain.kernel then
      if let some (keyType, _, _) ← chainTable? kernel.appArg! then
        let key := (← inferType keyType).appArg!
        for parameter in [key, keyType] do
          if parameter.isMVar then paramMVars := paramMVars.insert parameter.mvarId!
  let mut values : Array (Expr × Expr) := #[]
  for binder in binders do
    let type ← whnfR (← instantiateMVars (← inferType binder))
    if type.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 && type.appFn!.appArg! == context then
      let judgment ← whnfR type.appArg!
      if judgment.isAppOfArity ``RePPL.Ch.Syntax.Core.Judgment.val 1 then
        values := values.push (binder, judgment.appArg!)
  let types := values.reverse.map (·.2)
  context.mvarId!.assign (contextOf types)
  for position in [0:values.size] do
    let (binder, _) := values[values.size - 1 - position]!
    unless ← isDefEq binder (variableAt types position) do
      throwError "{declaration}: a value could not be read as a variable{indentExpr binder}"
  let scope : Scope :=
    { variables := (List.range values.size).reverse.map fun level => (⟨level⟩ : SourceId)
      enter := 0, body := fun _ => pure none }
  let closed (what : String) (term : Expr) : MetaM Expr := do
    let term ← instantiateMVars term
    for open_ in ← getMVars term do
      unless paramMVars.contains open_ do
        throwError "{declaration}: its {what} is not determined by the statement{indentExpr term}"
    return term
  let stated (what : String) (term : Expr) : MetaM Expr := do
    let term ← instantiateMVars term
    for open_ in ← getMVars term do
      unless paramMVars.contains open_ || (← isProp (← open_.getType)) do
        throwError "{declaration}: its {what} is not determined by the fact's values{indentExpr term}"
    return term
  let valueOf (term : Expr) : MetaM (Plan.Phrase Payload) := do
    (Read.value scope (← spelled (← stated "value" term))).run' { next := values.size }
  let call (source : Expr) : MetaM (Expr × List (Plan.Phrase Payload)) := do
    let program ← Read.read 0 (fun _ => pure none) (← spelled (← stated "source" source))
    match program.node with
    | .statement (.call _ callee written) => return (program.callees[callee.index]!, written)
    | _ => throwError "{declaration}: the source a draw fact concludes about is one call\
        {indentExpr source}"
  let mut roles := Array.replicate values.size Role.free
  let mut row := none
  for binder in binders do
    let type := (← instantiateMVars (← inferType binder)).consumeTypeAnnotations
    let levelOf (term : Expr) (what : String) : MetaM Nat := do
      match ← valueOf term with
      | .source id => pure id.index
      | _ => throwError "{declaration}: a premise {what} a value that is not one of the fact's \
          values{indentExpr term}"
    if let some (_, left, _) := type.eq? then
      if left.isAppOf ``RePPL.Inference.Marginal.Frame.Frame.translate then
        roles := roles.set! (← levelOf left.appArg! "translates") .translated
      else if let some observed := readSource? left then
        roles := roles.set! (← levelOf observed "reads") .observed
      else if left.isAppOf ``RePPL.Ch.Syntax.Binding.PartialRenaming.renameOption then
        let renamed := left.getArg! (left.getAppNumArgs - 3)
        if let some reading := readSource? renamed then
          roles := roles.set! (← levelOf reading "reads directly") .linear
    else if type.isAppOf ``RePPL.Inference.Marginal.Network.ResidualOf then
      roles := roles.set! (← levelOf (type.getArg! (type.getAppNumArgs - 2)) "translates") .translated
    else if type.isAppOf ``RePPL.Inference.Marginal.Linear.LinearAt then
      roles := roles.set! (← levelOf (type.getArg! (type.getAppNumArgs - 3)) "reads linearly") .linear
    else if type.isAppOf ``RePPL.Inference.Marginal.Linear.RowAt then
      if row.isSome then throwError "{declaration}: a fact reads at most one row"
      row := some (← valueOf (type.getArg! (type.getAppNumArgs - 4)))
  let conclusion ← instantiateMVars conclusion
  k conclusion roles row closed valueOf call

/-- **A fact read from its statement.** -/
meta def Pattern.of (declaration : Name) (named : Bool) : MetaM Pattern := do
  parseStatement declaration fun conclusion roles row closed valueOf call => do
    let roles ← match row with
      | none => pure roles
      | some (.source id) => pure (roles.set! id.index .linear)
      | _ => throwError "{declaration}: a frame fact reads one value as a row"
    let kind ←
      if conclusion.isAppOf ``RePPL.Inference.Marginal.Frame.DrawsAs then pure Kind.draws
      else if conclusion.isAppOf ``RePPL.Inference.Marginal.Frame.ChainsAs then pure Kind.chains
      else if conclusion.isAppOf ``RePPL.Inference.Marginal.Frame.ScoresAt then pure Kind.scores
      else throwError "{declaration}: `@[frame_fact]` reads a theorem that concludes `DrawsAs`, \
        `ChainsAs` or `ScoresAt`"
    let arguments := conclusion.getAppArgs
    let size := arguments.size
    let linear := (roles.filter (· == .linear)).size
    let free := (roles.filter (· == .free)).size
    match kind with
    | .draws =>
        let (callee, written) ← call arguments[size - 4]!
        unless roles.all (· == .translated) do
          throwError "{declaration}: a draw fact translates each of its values through the frame"
        return { declaration, kind, named, callee, arguments := written, roles
                 family := ← closed "family" arguments[size - 3]! }
    | .chains =>
        let (callee, written) ← call arguments[size - 4]!
        unless linear == 1 && free == 0 && !roles.contains .observed do
          throwError "{declaration}: a chain fact reads one value linearly and translates the rest"
        let kernel ← instantiateMVars arguments[size - 2]!
        unless kernel.isAppOf ``RePPL.Inference.Marginal.Frame.Extend.Chain.kernel do
          throwError "{declaration}: a chain fact names its chain, as `chain.kernel`, and this one \
            concludes{indentExpr kernel}"
        let chain ← closed "chain" kernel.appArg!
        let table ← chainTable? chain
        let family ← match table with
          | some (_, _, inner) => mkAppM ``CellFamily.toDrawFamily #[inner]
          | none => chainParent chain
        return { declaration, kind, named, callee, arguments := written, roles, keyed := table.isSome
                 emission := chain.consumeMData.isAppOf ``Emission.Emission.chain
                 family := ← closed "family" family
                 chain := some (← mkAppM ``RePPL.Inference.Marginal.Frame.Extend.Chain.cond #[chain],
                   ← mkAppM ``RePPL.Inference.Marginal.Frame.Extend.Chain.root #[chain]) }
    | .scores =>
        let weight ← valueOf arguments[size - 4]!
        let likelihood ← instantiateMVars arguments[size - 2]!
        unless likelihood.isAppOf ``RePPL.Inference.Marginal.CellFamily.likelihood do
          throwError "{declaration}: a score fact names its family, as `family.likelihood`, and this \
            one concludes{indentExpr likelihood}"
        let family ← mkAppM ``RePPL.Inference.Marginal.CellFamily.toDrawFamily
          #[← closed "family" likelihood.appArg!]
        let mut roles := roles
        let mut linear := linear
        let mut free := free
        if linear == 0 && free == 1 && !(weight matches .source _) then
          let reading ← instantiateMVars arguments[size - 3]!
          if let some source := readSource? reading then
            match ← valueOf source with
            | .source id =>
                if roles[id.index]! == .free then
                  roles := roles.set! id.index .linear
                  linear := 1
                  free := 0
            | _ => pure ()
        let pattern : Pattern := { declaration, kind, named, callee := none, arguments := [weight], roles, family }
        unless pattern.anyWeight || (linear == 1 && free == 0) do
          throwError "{declaration}: a score fact reads one value linearly and observes or translates the rest, \
            or its weight is itself a value"
        return pattern

/-- A network-cell fact read from `Restates ... grownEntry` or `ScoresAt ... rowLikelihood`. -/
meta structure NetworkPattern where
  declaration : Name
  kind : Kind
  callee : Option Expr
  arguments : List (Plan.Phrase Payload)
  roles : Array Role
  row : Plan.Phrase Payload

/-- Parse a theorem registered with `@[network_fact]`. -/
meta def NetworkPattern.of (declaration : Name) : MetaM NetworkPattern := do
  parseStatement declaration fun conclusion roles row _ valueOf call => do
    let arguments := conclusion.getAppArgs
    let size := arguments.size
    let linears := (List.range roles.size).filter fun i => roles[i]! == .linear
    let row ← match row, linears with
      | some phrase, [] => pure phrase
      | none, [i] => pure (.source ⟨i⟩)
      | _, _ => throwError "{declaration}: a network fact reads one row"
    let inputs := row.free
    if inputs.isEmpty then throwError "{declaration}: a row must read at least one source value"
    for i in [:roles.size] do
      unless roles[i]! == .translated || inputs.contains ⟨i⟩ do
        throwError "{declaration}: a network fact translates values outside the row"
    if conclusion.isAppOf ``RePPL.Inference.Marginal.Frame.Frame.Restates then
      let restated ← instantiateMVars arguments[size - 1]!
      unless restated.isAppOf ``RePPL.Inference.Marginal.Network.grownEntry do
        throwError "{declaration}: `@[network_fact]` restatement must conclude `grownEntry`{indentExpr restated}"
      let (callee, written) ← call arguments[size - 3]!
      return { declaration, kind := .draws, callee := some callee, arguments := written, roles, row }
    else if conclusion.isAppOf ``RePPL.Inference.Marginal.Frame.ScoresAt then
      let weight ← valueOf arguments[size - 4]!
      let likelihood ← instantiateMVars arguments[size - 2]!
      unless likelihood.isAppOf ``RePPL.Inference.Marginal.Distributions.GaussianVector.rowLikelihood do
        throwError "{declaration}: `@[network_fact]` score must use `rowLikelihood`{indentExpr likelihood}"
      return { declaration, kind := .scores, callee := none, arguments := [weight], roles, row }
    else
      throwError "{declaration}: `@[network_fact]` reads a theorem concluding `Frame.Restates` or `ScoresAt`"

meta initialize networkExtension : ScopedEnvExtension Name Name (Array Name) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

meta initialize registerBuiltinAttribute {
  name := `network_fact
  descr := "register a joint Gaussian network fact (`Restates ... grownEntry` or `ScoresAt ... rowLikelihood`)"
  applicationTime := .afterCompilation
  add := fun declaration syntax_ attributeKind => do
    if syntax_[1].getOptional?.isSome then
      throwError "{declaration}: `@[network_fact]` takes no arguments"
    discard <| (NetworkPattern.of declaration).run'
    networkExtension.add declaration attributeKind
}

/-- A registered fact. -/
meta structure Entry where
  declaration : Name
  named : Bool
  deriving Inhabited

meta initialize factExtension : ScopedEnvExtension Entry Entry (Array Entry) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

/-- A registered family law (`CellFamily.Absorbs` or `Chain.Flips`). -/
meta inductive LawEntry where
  | absorbs (declaration : Name)
  | flips (declaration : Name)
  deriving Inhabited

meta initialize lawExtension : ScopedEnvExtension LawEntry LawEntry (Array LawEntry) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

/-- Read the `CellFamily` or `Chain` of a family law theorem, if the declaration concludes one. -/
meta def lawTarget? (declaration : Name) : MetaM (Option (LawEntry × Expr)) := do
  let constant ← mkConstWithFreshMVarLevels declaration
  let (binders, _, conclusion) ← forallMetaTelescope (← inferType constant)
  let conclusion := conclusion.consumeTypeAnnotations
  if conclusion.isAppOf ``RePPL.Inference.Marginal.CellFamily.Absorbs then
    let target ← instantiateMVars conclusion.appArg!
    let targetMVars ← getMVars target
    for binder in binders do
      unless targetMVars.contains binder.mvarId! do
        throwError "{declaration}: its family does not determine every binder{indentExpr target}"
    return some (.absorbs declaration, target)
  if conclusion.isAppOf ``RePPL.Inference.Marginal.Frame.Extend.Chain.Flips then
    let target ← instantiateMVars conclusion.appArg!
    let targetMVars ← getMVars target
    for binder in binders do
      unless targetMVars.contains binder.mvarId! do
        throwError "{declaration}: its chain does not determine every binder{indentExpr target}"
    return some (.flips declaration, target)
  return none

meta initialize registerBuiltinAttribute {
  name := `frame_fact
  descr := "register a family's fact at a frame for the planner: a theorem that concludes \
    `DrawsAs`, `ChainsAs`, `ScoresAt`, `CellFamily.Absorbs` or `Chain.Flips`, read from its \
    statement; `named` for a fact that holds only for a binder the script names"
  applicationTime := .afterCompilation
  add := fun declaration syntax_ attributeKind => do
    let named ← match syntax_[1].getOptional? with
      | some argument =>
          unless argument.isIdent && argument.getId == `named do
            throwError "{declaration}: `@[frame_fact]` takes `named` or nothing"
          pure true
      | none => pure false
    if let some (law, _) ← (lawTarget? declaration).run' then
      if named then
        throwError "{declaration}: `@[frame_fact named]` applies only to draw, chain, or score facts"
      lawExtension.add law attributeKind
    else
      discard <| (Pattern.of declaration named).run'
      factExtension.add { declaration, named } attributeKind
}

/-- A registered fact with its families as the planner names them. -/
meta structure Fact where
  pattern : Pattern
  family : Ref
  chain : Option (Ref × Ref) := none

/-- The registered facts, read, and the families they name: a family's `Ref`
is its position. -/
meta structure Facts where
  facts : Array Fact := #[]
  networkFacts : Array NetworkPattern := #[]
  families : Array Expr := #[]
  absorbs : Array (Expr × Name) := #[]
  flips : Array (Expr × Name) := #[]

/-- Normalize a family expression by projecting `Chain.root` one step without unfolding the
underlying `CellFamily` or `DrawFamily` programs. -/
meta def normalizeFamily (family : Expr) : MetaM Expr := do
  let f := family.consumeMData
  if f.isAppOf ``RePPL.Inference.Marginal.Frame.Extend.Chain.root then
    if let some body ← unfoldDefinition? f.appArg! then
      let body := body.headBeta.consumeMData
      if body.isAppOf ``RePPL.Inference.Marginal.Frame.Extend.Chain.mk then
        if let some idx := (getStructureFields (← getEnv) ``RePPL.Inference.Marginal.Frame.Extend.Chain).idxOf? `root then
          let info ← getConstInfoCtor ``RePPL.Inference.Marginal.Frame.Extend.Chain.mk
          return (body.getArg! (info.numParams + idx)).consumeMData
  return f

/-- A family's name among those known, which it joins if it is new. -/
meta def familyRef (families : Array Expr) (family : Expr) : MetaM (Ref × Array Expr) := do
  let family ← normalizeFamily family
  for index in [0:families.size] do
    if families[index]! == family ||
        (← withoutModifyingState (withReducible (isDefEq families[index]! family))) then
      return (⟨index⟩, families)
  return (⟨families.size⟩, families.push family)

/-- Look up a registered `CellFamily.Absorbs` proof for `family`, instantiating any parameters. -/
meta def Facts.findAbsorbs? (known : Facts) (family : Expr) : MetaM (Option Expr) := do
  for (_, decl) in known.absorbs do
    let saved ← saveState
    let constant ← mkConstWithFreshMVarLevels decl
    let (args, _, conclusion) ← forallMetaTelescope (← inferType constant)
    let conclusion := conclusion.consumeTypeAnnotations
    if conclusion.isAppOf ``RePPL.Inference.Marginal.CellFamily.Absorbs then
      if ← withReducible (isDefEq conclusion.appArg! family) then
        let proof ← instantiateMVars (mkAppN constant args)
        if !proof.hasExprMVar then
          return some proof
    saved.restore
  return none

/-- Look up a registered `Chain.Flips` proof for `chain`, instantiating any parameters. -/
meta def Facts.findFlips? (known : Facts) (chain : Expr) : MetaM (Option Expr) := do
  for (_, decl) in known.flips do
    let saved ← saveState
    let constant ← mkConstWithFreshMVarLevels decl
    let (args, _, conclusion) ← forallMetaTelescope (← inferType constant)
    let conclusion := conclusion.consumeTypeAnnotations
    if conclusion.isAppOf ``RePPL.Inference.Marginal.Frame.Extend.Chain.Flips then
      if ← withReducible (isDefEq conclusion.appArg! chain) then
        let proof ← instantiateMVars (mkAppN constant args)
        if !proof.hasExprMVar then
          return some proof
    saved.restore
  return none

/-- The facts registered in this environment. -/
meta def registered : MetaM Facts := do
  let mut known : Facts := {}
  for entry in factExtension.getState (← getEnv) do
    let pattern ← Pattern.of entry.declaration entry.named
    let (family, families) ← familyRef known.families pattern.family
    let (chain, families) ← match pattern.chain with
      | none => pure (none, families)
      | some (conditional, root) =>
          let (conditional, families) ← familyRef families conditional
          let (root, families) ← familyRef families root
          pure (some (conditional, root), families)
    known := { known with facts := known.facts.push { pattern, family, chain }, families }
  for declaration in networkExtension.getState (← getEnv) do
    let pattern ← NetworkPattern.of declaration
    known := { known with networkFacts := known.networkFacts.push pattern }
  for entry in lawExtension.getState (← getEnv) do
    match entry with
    | .absorbs decl =>
        if let some (_, target) ← lawTarget? decl then
          known := { known with absorbs := known.absorbs.push (target, decl) }
    | .flips decl =>
        if let some (_, target) ← lawTarget? decl then
          known := { known with flips := known.flips.push (target, decl) }
  return known

/-- Whether a pattern's term is a program's: the same term, a proof the
pattern leaves open standing for any proof. -/
meta partial def agrees : Expr → Expr → Bool
  | .mvar _, _ => true
  | .app function argument, .app other value => agrees function other && agrees argument value
  | .lam _ domain body _, .lam _ other value _ => agrees domain other && agrees body value
  | .forallE _ domain body _, .forallE _ other value _ => agrees domain other && agrees body value
  | .mdata _ inner, other => agrees inner other
  | inner, .mdata _ other => agrees inner other
  | one, other => one == other

mutual

meta partial def same : Plan.Phrase Payload → Plan.Phrase Payload → Bool
  | .source one, .source other => one == other
  | .apply body arguments, .apply other values => body == other && sameAll arguments values
  | _, _ => false

meta partial def sameAll : List (Plan.Phrase Payload) → List (Plan.Phrase Payload) → Bool
  | [], [] => true
  | first :: rest, other :: others => same first other && sameAll rest others
  | _, _ => false

end

mutual

/-- A pattern matched against a phrase: what each of the fact's values stands
for. A value met twice stands for one phrase. -/
meta partial def matched (pattern target : Plan.Phrase Payload)
    (bound : Array (Option (Plan.Phrase Payload))) : Option (Array (Option (Plan.Phrase Payload))) :=
  match pattern, target with
  | .source id, target =>
      match bound[id.index]? with
      | some (some earlier) => if same earlier target then some bound else none
      | some none => some (bound.set! id.index (some target))
      | none => none
  | .apply body arguments, .apply other values =>
      if agrees body.callee other.callee then matchedAll arguments values bound else none
  | .apply .., .source _ => none

meta partial def matchedAll (patterns targets : List (Plan.Phrase Payload))
    (bound : Array (Option (Plan.Phrase Payload))) : Option (Array (Option (Plan.Phrase Payload))) :=
  match patterns, targets with
  | [], [] => some bound
  | pattern :: patterns, target :: targets => do
      matchedAll patterns targets (← matched pattern target bound)
  | _, _ => none

end

/-- What the values of a role stand for, in the fact's order. -/
meta def rolesStanding (roles : Array Role) (bound : Array (Option (Plan.Phrase Payload)))
    (role : Role) : List (Plan.Phrase Payload) :=
  (List.range roles.size).filterMap fun level =>
    if roles[level]! == role then bound[level]! else none

meta def NetworkPattern.read? (pattern : NetworkPattern) (arguments : List (Plan.Phrase Payload)) :
    Option (Plan.Phrase Payload × List (Plan.Phrase Payload)) := do
  let bound ← matchedAll pattern.arguments arguments (Array.replicate pattern.roles.size none)
  guard (bound.all (·.isSome))
  let rec instantiate : Plan.Phrase Payload → Option (Plan.Phrase Payload)
    | .source id => bound[id.index]!
    | .apply op args => .apply op <$> args.mapM instantiate
  return (← instantiate pattern.row, rolesStanding pattern.roles bound .translated)

/-- What the values of a role stand for, in the fact's order. -/
meta def Fact.standing (fact : Fact) (bound : Array (Option (Plan.Phrase Payload))) (role : Role) :
    List (Plan.Phrase Payload) :=
  rolesStanding fact.pattern.roles bound role

/-- A fact's values, none standing for anything yet. -/
meta def Fact.unbound (fact : Fact) : Array (Option (Plan.Phrase Payload)) :=
  Array.replicate fact.pattern.roles.size none

/-- **The contracts of a program that was read**: the registered facts whose
pattern its statements match, the operators of its payloads, and the bodies
its callees offered the reader. -/
meta def Facts.contracts (known : Facts) (program : Program) : Contracts Payload :=
  let network : Option (NetworkContract Payload) :=
    if known.networkFacts.isEmpty then none
    else
      some
        { family := ⟨known.families.size⟩
          draw? := fun callee arguments =>
            known.networkFacts.toList.findSome? fun fact => do
              guard (fact.kind == .draws)
              let head ← fact.callee
              guard ((program.callees[callee.index]?).any (agrees head))
              fact.read? arguments
          scores := fun weight =>
            known.networkFacts.toList.filterMap fun fact => do
              guard (fact.kind == .scores)
              fact.read? [weight] }
  { draws := fun callee arguments =>
      known.facts.toList.filterMap fun fact => do
        guard (fact.pattern.kind != .scores)
        let head ← fact.pattern.callee
        guard ((program.callees[callee.index]?).any (agrees head))
        let bound ← matchedAll fact.pattern.arguments arguments fact.unbound
        match fact.chain with
        | none => some (.root fact.family (fact.standing bound .translated) fact.pattern.named)
        | some (conditional, root) =>
            match fact.standing bound .linear with
            | [mean] =>
                some (.chain conditional fact.family root mean (fact.standing bound .translated)
                  fact.pattern.named fact.pattern.keyed fact.pattern.emission)
            | _ => none
    scores := fun weight =>
      known.facts.toList.filterMap fun fact => do
        guard (fact.pattern.kind == .scores && !fact.pattern.anyWeight)
        let bound ← matchedAll fact.pattern.arguments [weight] fact.unbound
        match fact.standing bound .linear with
        | [reading] =>
            some { family := fact.family, reading, observed := fact.standing bound .observed
                   residual := fact.standing bound .translated }
        | _ => none
    scoresAny := fun family => known.facts.any fun fact => fact.pattern.anyWeight && fact.family == family
    operator := Payload.operator
    opens := program.opens
    network }

end RePPL.Inference.Marginal.Marginalize.Facts

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
