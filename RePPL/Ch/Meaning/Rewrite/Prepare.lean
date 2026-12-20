module
import Lean.Meta.AppBuilder

public import RePPL.Ch.Meaning.Rewrite.Pass
public import RePPL.Ch.Syntax.Binding.Materialize
public import RePPL.Ch.Syntax.Site
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.FunInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.FunInfo
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-!
# Semantic preparation, node by node

`prepare` rewrites a phrase by the steps of `Pass.reduction` (`Pass.returning`,
`Pass.forcing`, `Pass.regrouping`) and returns
the rewritten phrase with a proof that the original refines to it (`LawRefines`).
It does not evaluate `Pass.normalize`: it walks the phrase in Meta, rewrites the
children a rewrite carries through (a bind's two sides, a case split's branches, a
`vmap`'s body, a fold's initial code and step, a lift's and a promotion's body),
then tries each step at the root, by `Pass.Step.run_lawRefines` at a run the
kernel computes, and composes the congruences. What a step returns is brought
back to constructors by the materialiser (`Materialize.certified`), an equality.
A phrase whose head is not a constructor, such as a call or a named program, is
a leaf. A `fix`'s body is not prepared yet. Metadata on a phrase stays on what
the phrase prepares to.

A step runs at the phrase's skeleton: the constructors it reads, with every
subterm below them a variable. So preparation never reads a callee's body, the
kernel checks one small step per rewrite instead of the whole pass, and a
subterm a step moves keeps its metadata, the binder marks among it. A binder of
the nodes the step reads is not found again by the code it binds, since two
binders can bind equal code: the step states where each goes
(`Pass.Step.occurrences`), and its mark is moved there. `fuel` bounds the
number of root rewrites; running out is reported as not normal.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Rewrite.Prepare

open Lean Meta

/-- A phrase and a proof that the phrase it came from refines to it. -/
structure Prepared where
  phrase : Expr
  proof : Expr
  deriving Inhabited

/-- The steps of `Pass.reduction`, in the order the pass tries them. -/
def reduction : Array Name := #[``Pass.returning, ``Pass.forcing, ``Pass.regrouping]

def refl (phrase : Expr) : MetaM Prepared :=
  return { phrase, proof := ← mkAppM ``LawRefines.refl #[phrase] }

def trans (first second : Prepared) : MetaM Prepared :=
  return { phrase := second.phrase, proof := ← mkAppM ``LawRefines.trans #[first.proof, second.proof] }

def isConstructor (phrase : Expr) : MetaM Bool := do
  let some head := phrase.consumeMData.getAppFn.constName? | return false
  return (← getEnv).find? head |>.any (·.isCtor)

def isPhrase (type : Expr) : MetaM Bool :=
  return (← whnfR type).isAppOf ``Ch.Syntax.Core.Phrase

/-- A phrase's skeleton at `depth`: its constructor nodes above the depth, with
every other phrase-typed subterm, a leaf or a subterm at the depth, passed to
`visit` with its metadata. A node the skeleton keeps keeps its metadata. -/
partial def skeleton {σ : Type} (depth : Nat) (phrase : Expr)
    (visit : Expr → StateT σ MetaM Expr) : StateT σ MetaM Expr := do
  match phrase with
  | .mdata data inner =>
      if depth == 0 || !(← isConstructor inner) then return ← visit phrase
      return .mdata data (← skeleton depth inner visit)
  | _ =>
      if depth == 0 || !(← isConstructor phrase) then return ← visit phrase
      let arguments ← phrase.getAppArgs.mapM fun argument => do
        if argument.hasLooseBVars then return argument
        if ← isPhrase (← inferType argument) then skeleton (depth - 1) argument visit
        else return argument
      return mkAppN phrase.getAppFn arguments

/-- The key under which preparation numbers a written binder's mark, on the
slot of the body the binder binds. -/
def slotOrigin : Name := `RePPL.Ch.Meaning.Rewrite.Prepare.slotOrigin

/-- The key under which preparation numbers a phrase's own mark, such as a
loop's. -/
def nodeOrigin : Name := `RePPL.Ch.Meaning.Rewrite.Prepare.nodeOrigin

/-- The entries under `keys` in a phrase's outer layers of metadata, and the
phrase without them. -/
def takeKeys (keys : Array Name) : Expr → List (Name × DataValue) × Expr
  | .mdata data inner =>
      let own := data.entries.filter fun (key, _) => keys.contains key
      let rest : MData := { entries := data.entries.filter fun (key, _) => !keys.contains key }
      let (deeper, inner) := takeKeys keys inner
      (own ++ deeper, if rest.entries.isEmpty then inner else .mdata rest inner)
  | phrase => ([], phrase)

/-- Whether a term holds metadata anywhere. The search enters a shared subterm
once, so a phrase's types, which hold none and are shared by all its nodes,
cost one visit each. -/
def marked (phrase : Expr) : Bool :=
  (phrase.find? Expr.isMData).isSome

/-- A phrase without the metadata under `keys`, anywhere in it. A subterm
that holds no metadata is returned as it stands, shared as it was. -/
partial def stripAll (keys : Array Name) (phrase : Expr) : Expr :=
  phrase.replace fun
    | .mdata data inner =>
        let rest : MData := { entries := data.entries.filter fun (key, _) => !keys.contains key }
        let inner := stripAll keys inner
        some (if rest.entries.isEmpty then inner else .mdata rest inner)
    | _ => none

/-- The subterm at a slot, argument indices from the root through metadata. -/
partial def atSlot? (phrase : Expr) : List Nat → Option Expr
  | [] => some phrase
  | index :: rest => (phrase.consumeMData.getAppArgs[index]?).bind (atSlot? · rest)

/-- A phrase with `f` applied to the subterm at a slot. -/
partial def setSlot? (phrase : Expr) (slot : List Nat) (f : Expr → Expr) : Option Expr :=
  match slot, phrase with
  | [], _ => some (f phrase)
  | _, .mdata data inner => (setSlot? inner slot f).map (.mdata data)
  | index :: rest, _ => do
      let arguments := phrase.getAppArgs
      let replaced ← setSlot? (← arguments[index]?) rest f
      return mkAppN phrase.getAppFn (arguments.set! index replaced)

/-- A step's `Pass.Occurrences`, read off the step. -/
inductive Moves where
  | moves (slots : Array (List Nat × Array (List Nat)))
  | removes
  deriving Inhabited

partial def listOf (list : Expr) : MetaM (Array Expr) := do
  let list ← whnfD list
  if list.isAppOfArity ``List.nil 1 then return #[]
  if list.isAppOfArity ``List.cons 3 then return #[list.appFn!.appArg!] ++ (← listOf list.appArg!)
  throwError "prepare: not a list{indentExpr list}"

def slotOf (slot : Expr) : MetaM (List Nat) := do
  let indices ← (← listOf slot).mapM fun index => do
    match ← whnfD index with
    | .lit (.natVal value) => pure value
    | other => throwError "prepare: not a numeral{indentExpr other}"
  return indices.toList

/-- What a step states of the binders it moves (`Pass.Step.occurrences`). -/
def movesOf (step : Name) : MetaM Moves := do
  let stated ← whnfD (mkApp (mkConst ``Pass.Step.occurrences) (mkConst step))
  if stated.isAppOfArity ``Pass.Occurrences.removes 0 then return .removes
  unless stated.isAppOfArity ``Pass.Occurrences.moves 1 do
    throwError "prepare: `{step}` states its occurrences as{indentExpr stated}"
  let pairs ← (← listOf stated.appArg!).mapM fun pair => do
    let pair ← whnfD pair
    unless pair.isAppOfArity ``Prod.mk 4 do throwError "prepare: not a pair{indentExpr pair}"
    return (← slotOf pair.appFn!.appArg!, ← (← listOf pair.appArg!).mapM slotOf)
  return .moves pairs

/-- A phrase with the marks under `keys` taken off the slots a step reads, each
with the slots the step sends it to. A step that keeps no binder's identity
takes every mark off. -/
def detach (moves : Moves) (keys : Array Name) (phrase : Expr) :
    Expr × Array (List (Name × DataValue) × Array (List Nat)) :=
  match moves with
  | .removes => (stripAll keys phrase, #[])
  | .moves slots => slots.foldl (init := (phrase, #[])) fun (phrase, carried) (slot, targets) =>
      match atSlot? phrase slot with
      | none => (phrase, carried)
      | some argument =>
          let (entries, bare) := takeKeys keys argument
          if entries.isEmpty then (phrase, carried) else
          ((setSlot? phrase slot fun _ => bare).getD phrase, carried.push (entries, targets))

/-- Put detached marks on the slots the step sends them to. A slot the
rewritten phrase does not have, or one already marked, is the step's statement
failing, and an error. -/
def place (step : Name) (keys : Array Name)
    (carried : Array (List (Name × DataValue) × Array (List Nat))) (phrase : Expr) :
    MetaM Expr := do
  let mut phrase := phrase
  for (entries, targets) in carried do
    for target in targets do
      let some argument := atSlot? phrase target
        | throwError "prepare: `{step}` sends a binder to {target}, which the phrase it \
            rewrites to does not have"
      unless (takeKeys keys argument).1.isEmpty do
        throwError "prepare: `{step}` sends two binders to {target}"
      let some placed := setSlot? phrase target fun argument => .mdata { entries } argument
        | unreachable!
      phrase := placed
  return phrase

/-- What a step does at a skeleton. -/
inductive StepOutcome where
  | fired (rewritten : Prepared)
  | refused
  | stuck
  deriving Inhabited

/-- Run `step` at the skeleton of `phrase` at `depth`. The cut subterms are
variables while it runs, then put back, so the run the kernel checks is the
skeleton's, and a cut subterm comes back as it was, metadata included. The
marks under `keys` on the slots the step reads are taken off first and put
where the step's `Pass.Step.occurrences` sends them. Also returns whether a cut
subterm is a constructor, so a deeper skeleton differs. -/
def atDepth (step : Name) (moves : Moves) (keys : Array Name) (depth : Nat) (phrase : Expr) :
    MetaM (StepOutcome × Bool) := do
  let (phrase, carried) := detach moves keys phrase
  let (_, cuts) ← (skeleton depth phrase fun part => do
    modify (·.push part); return part).run (#[] : Array Expr)
  let deeper ← cuts.anyM isConstructor
  let types ← cuts.mapM inferType
  let declarations := types.mapIdx fun index type =>
    (Name.mkSimple s!"cut{index}", fun (_ : Array Expr) => pure type)
  withLocalDeclsD declarations fun variables => do
    let (opened, _) ← (skeleton depth phrase fun _ => do
      let remaining ← get
      set (remaining.extract 1 remaining.size)
      return remaining[0]!).run variables
    let run ← mkAppOptM ``Pass.Step.run #[some (mkConst step), none, none, some opened]
    let computed ← try whnfD run catch _ => return (.stuck, deeper)
    if computed.isAppOfArity ``Except.error 3 then return (.refused, deeper)
    unless computed.isAppOfArity ``Except.ok 3 do return (.stuck, deeper)
    let rewritten := computed.appArg!
    if rewritten.hasExprMVar then return (.stuck, deeper)
    let equation ← mkEq run computed
    let same ← mkExpectedTypeHint (← mkEqRefl run) equation
    let law ← mkAppOptM ``Pass.Step.run_lawRefines
      #[some (mkConst step), none, none, some opened, some rewritten, some same]
    let config : Ch.Syntax.Binding.Materialize.Config :=
      { unfoldNamespaces := #[`RePPL.Ch.Meaning.Rewrite.Pass] }
    let (built, equal) ← Ch.Syntax.Binding.Materialize.certified rewritten config
    let law ← mkAppM ``LawRefines.trans #[law, ← mkAppM ``LawRefines.of_eq #[equal]]
    let built ← place step keys carried built
    let law := (← mkLambdaFVars variables law).beta cuts
    let built := (← mkLambdaFVars variables built).beta cuts
    let (ready, equal) ← Ch.Syntax.Binding.Materialize.certified built
    let back ← mkAppM ``LawRefines.of_eq #[equal]
    return (.fired { phrase := ready, proof := ← mkAppM ``LawRefines.trans #[law, back] }, deeper)

/-- The first step that rewrites a phrase at its root, as `Pass.first` takes it,
and what it rewrites to. Each step runs at the shallowest skeleton where it
decides: a step that computes at a skeleton read none of the subterms cut from
it, so its answer there is its answer at the phrase. A step runs deeper only
while it is stuck at a cut subterm that is a constructor; it never reads a leaf. -/
def atRoot (steps : Array (Name × Moves)) (keys : Array Name) (phrase : Expr) :
    MetaM (Option (Name × Prepared)) := do
  unless ← isConstructor phrase do return none
  for (step, moves) in steps do
    let mut depth := 1
    repeat
      let (outcome, deeper) ← atDepth step moves keys depth phrase
      match outcome with
      | .fired rewritten => return some (step, rewritten)
      | .refused => break
      | .stuck =>
          unless deeper do break
          depth := depth + 1
  return none

/-- The phrase arguments of a constructor application, by position. -/
def explicitArguments (phrase : Expr) : MetaM (Array Nat) := do
  let some head := phrase.getAppFn.constName? | return #[]
  let info ← getConstInfo head
  forallTelescopeReducing info.type fun binders _ => do
    let mut found := #[]
    for index in [0:binders.size] do
      if (← binders[index]!.fvarId!.getBinderInfo).isExplicit then found := found.push index
    return found

structure Run where
  steps : Array (Name × Moves)
  keys : Array Name
  fuel : Nat
  rewrites : Array Name := #[]

abbrev PrepareM := StateRefT Run MetaM

mutual

/-- Prepare a phrase: its children, then its root. -/
partial def prepare (phrase : Expr) : PrepareM Prepared := do
  let phrase ← instantiateMVars phrase
  if let .mdata data inner := phrase then
    let prepared ← prepare inner
    return { prepared with phrase := .mdata data prepared.phrase }
  let children ← prepareChildren phrase
  if (← get).fuel == 0 then return children
  match ← atRoot (← get).steps (← get).keys children.phrase with
  | none => return children
  | some (step, rewritten) =>
      modify fun run => { run with fuel := run.fuel - 1, rewrites := run.rewrites.push step }
      let again ← prepare rewritten.phrase
      trans (← trans children rewritten) again

/-- Prepare the children a rewrite carries through, by the congruence of the
constructor. -/
partial def prepareChildren (phrase : Expr) : PrepareM Prepared := do
  let some head := phrase.getAppFn.constName? | refl phrase
  let arguments := phrase.getAppArgs
  let explicit ← explicitArguments phrase
  let child (index : Nat) : Expr := arguments[explicit[index]!]!
  if head == ``Ch.Syntax.Core.Phrase.bind && explicit.size == 2 then
    let source ← prepare (child 0)
    let body ← prepare (child 1)
    let first ← mkAppM ``bind_source_lawRefines #[child 1, source.proof]
    let second ← mkAppM ``bind_congr_lawRefines #[source.phrase, body.proof]
    return { phrase := mkAppN phrase.getAppFn (arguments.set! explicit[0]! source.phrase |>.set! explicit[1]! body.phrase)
             proof := ← mkAppM ``LawRefines.trans #[first, second] }
  if head == ``Ch.Syntax.Core.Phrase.sumCases && explicit.size == 3 then
    let first ← prepare (child 1)
    let second ← prepare (child 2)
    return { phrase := mkAppN phrase.getAppFn (arguments.set! explicit[1]! first.phrase |>.set! explicit[2]! second.phrase)
             proof := ← mkAppM ``sumCases_congr_lawRefines #[child 0, first.proof, second.proof] }
  if head == ``Ch.Syntax.Core.Phrase.vmap && explicit.size == 2 then
    let body ← prepare (child 1)
    return { phrase := mkAppN phrase.getAppFn (arguments.set! explicit[1]! body.phrase)
             proof := ← mkAppM ``vmap_congr_lawRefines #[child 0, body.proof] }
  if head == ``Ch.Syntax.Core.Phrase.foldM && explicit.size == 3 then
    let initial ← prepare (child 0)
    let step ← prepare (child 1)
    return { phrase := mkAppN phrase.getAppFn (arguments.set! explicit[0]! initial.phrase |>.set! explicit[1]! step.phrase)
             proof := ← mkAppM ``foldM_congr_lawRefines #[child 2, initial.proof, step.proof] }
  if head == ``Ch.Syntax.Core.Phrase.lift && explicit.size == 1 then
    let body ← prepare (child 0)
    return { phrase := mkAppN phrase.getAppFn (arguments.set! explicit[0]! body.phrase)
             proof := ← mkAppM ``lift_congr_lawRefines #[body.proof] }
  if head == ``Ch.Syntax.Core.Phrase.promote && explicit.size == 1 then
    let body ← prepare (child 0)
    return { phrase := mkAppN phrase.getAppFn (arguments.set! explicit[0]! body.phrase)
             proof := ← mkAppM ``promote_congr_lawRefines #[body.proof] }
  refl phrase

end

/-- Where a written mark sits: on a slot, the body a binder binds, or on a
phrase. -/
inductive Carrier where
  | slot
  | node
  deriving BEq, Repr, Inhabited

/-- A mark of the phrase preparation started from, where it was, and its
occurrences in the prepared phrase: a set, since a step may copy a binder, and
empty when preparation removed it. -/
structure Origin where
  carrier : Carrier
  path : List Nat
  entries : List (Name × DataValue)
  occurrences : Array (List Nat) := #[]
  deriving Inhabited

/-- Number each mark of a phrase: one under `binderKeys` on a slot by
`slotOrigin`, one under `nodeKeys` on a phrase by `nodeOrigin`. -/
partial def number (binderKeys nodeKeys : Array Name) (path : List Nat) (slot : Bool)
    (phrase : Expr) : StateM (Array Origin) Expr := do
  let (bound, phrase) := if slot then takeKeys binderKeys phrase else ([], phrase)
  let (own, phrase) := takeKeys nodeKeys phrase
  let bound ← mark .slot slotOrigin bound
  let own ← mark .node nodeOrigin own
  let phrase ← inner phrase
  let phrase := if own.isEmpty then phrase else .mdata { entries := own } phrase
  return if bound.isEmpty then phrase else .mdata { entries := bound } phrase
where
  mark (carrier : Carrier) (key : Name) (entries : List (Name × DataValue)) :
      StateM (Array Origin) (List (Name × DataValue)) := do
    if entries.isEmpty then return entries
    let index := (← get).size
    modify (·.push { carrier, path, entries })
    return entries ++ [(key, .ofNat index)]
  inner (phrase : Expr) : StateM (Array Origin) Expr := do
    match phrase with
    | .mdata data inside => return .mdata data (← inner inside)
    | _ =>
        unless phrase.isApp do return phrase
        let arguments ← phrase.getAppArgs.mapIdxM fun index argument =>
          if marked argument then number binderKeys nodeKeys (path ++ [index]) true argument
          else pure argument
        return mkAppN phrase.getAppFn arguments

/-- Where each numbered mark is in a phrase. -/
partial def located (path : List Nat) (slot : Bool) (phrase : Expr) :
    StateM (Array Origin) Unit := do
  match phrase with
  | .mdata data inner =>
      for (key, value) in data.entries do
        if let .ofNat index := value then
          if key == nodeOrigin || (slot && key == slotOrigin) then
            modify fun origins => origins.modify index fun origin =>
              { origin with occurrences := origin.occurrences.push path }
      located path slot inner
  | _ =>
      unless phrase.isApp do return
      for index in [:phrase.getAppNumArgs] do
        let argument := phrase.getArg! index
        if marked argument then located (path ++ [index]) true argument

/-- Whether a run of preparation reached a normal form. -/
inductive Completion where
  /-- No step of `reduction` fires at any node a rewrite carries through, outside
  `fix` bodies. -/
  | normal
  /-- The fuel ran out first; the phrase is not shown normal. -/
  | notNormal
  deriving BEq, Repr

/-- A prepared phrase, the steps that fired in order, and whether the run
completed. -/
structure Outcome where
  prepared : Prepared
  rewrites : Array Name
  completion : Completion
  /-- Each mark of the phrase preparation started from, with its occurrences. -/
  origins : Array Origin := #[]
  /-- The binders preparation removed, by the names their marks gave. -/
  removed : Array Name := #[]

/-- Prepare a phrase by `reduction`, after the materialiser has brought it to
constructors, with at most `fuel` root rewrites. Preparation is oriented: its
steps only remove a return or a force, or group a return into the source before
it, and are never run with `Pass.sequencing`, whose association undoes the
grouping. A run that returns with fuel left is normal outside `fix` bodies,
which it does not enter: `prepare` returns at a
node only when its children are prepared and no step fires at its root. A run
that stops on fuel is reported `notNormal`, and its phrase, though it refines
the original, is not offered as normal.

A mark under `binderKeys` names the binder of the body it sits on; one under
`nodeKeys` belongs to the phrase it sits on. Each is numbered where it starts
(`Origin`), and a step moves a binder's mark where its
`Pass.Step.occurrences` sends it, so a binder is never found by the code it
binds. A phrase's mark stays on what the phrase prepares to, and a mark beneath
a step's nodes moves with its subterm. `origins` relates each mark to the set
of its occurrences in the prepared phrase. -/
def run (phrase : Expr) (binderKeys : Array Name := #[]) (nodeKeys : Array Name := #[])
    (fuel : Nat := 10000) (stepNames : Array Name := reduction) : MetaM Outcome := do
  let marked := !(binderKeys.isEmpty && nodeKeys.isEmpty)
  let phrase ← instantiateMVars phrase
  let (numbered, origins) :=
    if marked then (number binderKeys nodeKeys [] false phrase).run #[] else (phrase, #[])
  let (ready, equal) ← Ch.Syntax.Binding.Materialize.certified numbered
  let steps ← stepNames.mapM fun step => return (step, ← movesOf step)
  let keys := binderKeys.push slotOrigin
  let (prepared, state) ← (prepare ready).run { steps, keys, fuel }
  let prepared ← trans { phrase := ready, proof := ← mkAppM ``LawRefines.of_eq #[equal] } prepared
  let origins := if marked then ((located [] false prepared.phrase).run origins).2 else origins
  let removed := origins.foldl (init := #[]) fun removed origin =>
    if origin.carrier == .slot && origin.occurrences.isEmpty then
      removed ++ origin.entries.filterMap fun
        | (_, .ofName name) => some name
        | _ => none
    else removed
  let phrase := if marked then stripAll #[slotOrigin, nodeOrigin] prepared.phrase else prepared.phrase
  return { prepared := { prepared with phrase }
           rewrites := state.rewrites
           completion := if state.fuel == 0 then .notNormal else .normal
           origins, removed }

end RePPL.Ch.Meaning.Rewrite.Prepare

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
