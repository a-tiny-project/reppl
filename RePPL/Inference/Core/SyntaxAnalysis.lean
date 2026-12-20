module

public import RePPL.Meta.Invocation
public import Lean.Meta.Tactic.Delta
public import Std.Do.Triple.SpecLemmas
public import RePPL.Ch.Syntax.NodeView
public import RePPL.Ch.Surface.Under
public meta import RePPL.Meta.Invocation
public meta import RePPL.Ch.Syntax.Binding.Substitution
public meta import RePPL.Ch.Syntax.NodeView
public meta import RePPL.Ch.Surface.Under
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Inference.Core.SyntaxAnalysis

open Lean Meta

abbrev Count := Except Expr Nat

structure Occurrences where
  entries : PersistentHashMap ExprStructEq Count := {}
  size : Nat := 0
  blocked : Option Expr := none

abbrev Child := Ch.Syntax.NodeView.Child

structure Node where
  phrase : Expr
  constructor : Option Name := none
  context : Option Expr := none
  arguments : Array Expr := #[]
  children : Array Child := #[]
  visibleSize : Nat := 1
  size : Count
  occurrences : Occurrences := {}

/-- What a summary reads of the environment beyond its constants' definitions,
which do not change within an invocation: the module it belongs to and how many
constants have a reducibility set. Within an invocation reducibility is only
set for new constants, so a change of count is a change of policy. -/
structure Key where
  module : Name
  statuses : Nat
  importedStatuses : Nat
  scopedStatuses : Nat
  deriving BEq, Inhabited

def Key.of (environment : Environment) : Key :=
  let core : Std.TreeMap Name ReducibilityStatus Name.quickCmp :=
    reducibilityCoreExt.getState (asyncMode := .local) environment
  let extra := reducibilityExtraExt.getState environment
  { module := environment.mainModule
    statuses := core.size
    importedStatuses := extra.map₁.size
    scopedStatuses := extra.map₂.foldl (fun count _ _ => count + 1) 0 }

structure State where
  key : Option Key := none
  fields : PersistentHashMap Name (Array Child) := {}
  nodes : PersistentHashMap ExprStructEq Node := {}
  deriving Inhabited

def prepare (state : IO.Ref State) : MetaM Unit := do
  let key := Key.of (← getEnv)
  if (← state.get).key == some key then return
  state.set { key := some key }

def add (left right : Count) : Count := do
  return (← left) + (← right)

def Occurrences.insert (uses : Occurrences) (key : ExprStructEq) (count : Count) : Occurrences :=
  { uses with entries := uses.entries.insert key count
              size := uses.size + if uses.entries.contains key then 0 else 1 }

def Occurrences.erase (uses : Occurrences) (key : ExprStructEq) : Occurrences :=
  { uses with entries := uses.entries.erase key
              size := uses.size - if uses.entries.contains key then 1 else 0 }

def Occurrences.count (uses : Occurrences) (context : Expr) : Count :=
  match uses.blocked with
  | some head => .error head
  | none => (uses.entries.find? ⟨context⟩).getD (.ok 0)

def merge (left right : Occurrences) : Occurrences :=
  let (large, small) := if left.size < right.size then (right, left) else (left, right)
  let joined := small.entries.foldl (fun joined key count =>
    joined.insert key (add ((joined.entries.find? key).getD (.ok 0)) count)) large
  { joined with blocked := left.blocked <|> right.blocked }

def fields (state : IO.Ref State) (constructor : Name) : MetaM (Array Child) := do
  if let some found := (← state.get).fields.find? constructor then return found
  let found ← Ch.Syntax.NodeView.fields constructor
  state.modify fun current => { current with fields := current.fields.insert constructor found }
  return found

abbrev view := Ch.Syntax.NodeView.view

partial def variablePosition (boundVar : Expr) : MetaM (Except Expr Nat) := do
  let boundVar := boundVar.consumeMData
  match boundVar.getAppFn.constName? with
  | some ``Ch.Syntax.Core.Var.head => return .ok 0
  | some ``Ch.Syntax.Core.Var.tail => return (← variablePosition boundVar.appArg!).map (· + 1)
  | _ => return .error boundVar.getAppFn

partial def contextAt (index : Nat) (context : Expr) : MetaM (Except Expr Expr) := do
  let context := context.consumeMData
  if index == 0 then return .ok context
  unless context.isAppOfArity ``List.cons 3 do return .error context.getAppFn
  contextAt (index - 1) context.appArg!

def below (outer child : Expr) (binders : Nat) (uses : Occurrences) : MetaM Occurrences := do
  let mut uses := uses
  let mut context := child
  for _ in [:binders] do
    context := context.consumeMData
    unless context.isAppOfArity ``List.cons 3 do
      return { uses with blocked := some context.getAppFn }
    uses := uses.erase ⟨context⟩
    context := context.appArg!
  unless context == outer do
    return { uses with blocked := some context.getAppFn }
  return uses

mutual

partial def analyze (state : IO.Ref State) (phrase : Expr) : MetaM Node := do
  prepare state
  let phrase := (← instantiateMVars phrase).consumeMData
  let stable := !phrase.hasMVar && !phrase.hasLevelMVar
  if stable then
    if let some known := (← state.get).nodes.find? (ExprStructEq.mk phrase) then return known
  checkSystem "phrase analysis"
  let result : Node ← match ← view phrase with
    | .error stuck => do
        let occurrences ← opaqueOccurrences state stuck
        let context := (Ch.Surface.Under.read? stuck).map (·.target)
        pure { phrase, context, size := .error stuck.getAppFn, occurrences }
    | .ok (constructor, arguments) => do
        let children ← fields state constructor
        let mut size : Count := .ok 1
        let mut visibleSize := 1
        let mut occurrences : Occurrences := {}
        if constructor == ``Ch.Syntax.Core.Phrase.var then
          match ← variablePosition arguments.back! with
          | .error head => occurrences := { blocked := some head }
          | .ok position =>
              match ← contextAt position arguments[0]! with
              | .ok context => occurrences := occurrences.insert ⟨context⟩ (.ok 1)
              | .error head => occurrences := { blocked := some head }
        else
          for child in children do
            let some argument := arguments[child.position]? | continue
            let read ← analyze state argument
            size := add size read.size
            visibleSize := visibleSize + read.visibleSize
            if let some binders := child.binders then
              let uses ← match arguments[0]?, read.context with
                | some outer, some inner => below outer inner binders read.occurrences
                | _, _ => pure { read.occurrences with blocked := some argument.getAppFn }
              occurrences := merge occurrences uses
        pure { phrase := phrase
               constructor := some constructor
               context := arguments[0]?
               arguments := arguments
               children := children
               size := size
               visibleSize := visibleSize
               occurrences := occurrences }
  if stable then
    state.modify fun current => { current with nodes := current.nodes.insert ⟨phrase⟩ result }
    return result
  return { result with size := .error phrase.getAppFn, occurrences := { blocked := some phrase.getAppFn } }

partial def imageOccurrences (state : IO.Ref State) (under : Ch.Surface.Under) : MetaM Occurrences := do
  let residual (head : Expr) : Occurrences := { blocked := some head }
  match under.images? with
  | some (values, .empty) =>
      values.foldlM (fun images value => return merge images (← analyze state value).occurrences) {}
  | some (_, .caller) => return residual (mkConst ``Ch.Syntax.Binding.Substitution.id)
  | some (_, .images images) => return residual images.getAppFn
  | none => return residual under.environment.getAppFn

partial def opaqueOccurrences (state : IO.Ref State) (phrase : Expr) : MetaM Occurrences := do
  let some under := Ch.Surface.Under.read? phrase | return { blocked := some phrase.getAppFn }
  let images ← imageOccurrences state under
  let entries := images.entries.foldl (fun entries key _ =>
    entries.insert key (.error phrase.getAppFn)) ({} : PersistentHashMap ExprStructEq Count)
  return { images with entries }

end

def size (state : IO.Ref State) (phrase : Expr) : MetaM Count :=
  return (← analyze state phrase).size

def uses (state : IO.Ref State) (index : Nat) (phrase : Expr) : MetaM Count := do
  let read ← analyze state phrase
  let some context := read.context | return .error phrase.getAppFn
  match ← contextAt index context with
  | .error head => return .error head
  | .ok context => return read.occurrences.count context

/-- `phrase` with every reducible constant unfolded: surface abbreviations read as
the constructors they spell. -/
def spelled (phrase : Expr) : MetaM Expr := do
  let environment ← getEnv
  deltaExpand phrase fun name => getReducibilityStatusCore environment name == .reducible

/-- The value and body of a let, read through reduction to its `bind`/`ret` form and
through the surface abbreviations inside both. -/
def letParts? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let .ok (``Ch.Syntax.Core.Phrase.bind, arguments) ← view (← whnfR program) | return none
  let .ok (``Ch.Syntax.Core.Phrase.ret, source) ← view (← whnfR arguments[arguments.size - 2]!)
    | return none
  return some (← spelled source.back!, ← spelled arguments.back!)

structure Budget where
  programs : Std.HashMap Name Bool := {}
  entered : Std.HashSet ExprStructEq := {}
  inspected : Std.HashSet ExprStructEq := {}
  deriving Inhabited

def namesProgram (count : IO.Ref Budget) (name : Name) (type : Expr) : MetaM Bool := do
  if let some program := (← count.get).programs[name]? then return program
  let program ← forallTelescope type fun _ conclusion => do
    return (← whnfR conclusion).isAppOf ``Ch.Syntax.Core.Phrase
  count.modify fun current => { current with programs := current.programs.insert name program }
  return program

partial def namedBodyNodes (state : IO.Ref State) (count : IO.Ref Budget) (phrase : Expr) : MetaM Nat := do
  let phrase := phrase.consumeMData
  if (← count.get).inspected.contains ⟨phrase⟩ then return 0
  count.modify fun current => { current with inspected := current.inspected.insert ⟨phrase⟩ }
  let read ← analyze state phrase
  if read.constructor.isSome then
    let mut extra := 0
    for child in read.children do
      if let some argument := read.arguments[child.position]? then
        extra := extra + (← namedBodyNodes state count argument)
    return extra
  if let some under := Ch.Surface.Under.read? phrase then
    let mut extra := (← analyze state under.body).visibleSize + (← namedBodyNodes state count under.body)
    if let some (values, _) := under.images? then
      for value in values do
        extra := extra + (← analyze state value).visibleSize + (← namedBodyNodes state count value)
    return extra
  let .const name levels := phrase.getAppFn | return 0
  let some (.defnInfo info) := (← getEnv).find? name | return 0
  unless ← namesProgram count name info.type do return 0
  if (← count.get).entered.contains ⟨phrase⟩ then return 0
  count.modify fun current => { current with entered := current.entered.insert ⟨phrase⟩ }
  let body ← Lean.Core.instantiateValueLevelParams (.defnInfo info) levels
  let body := body.betaRev phrase.getAppRevArgs
  return (← analyze state body).visibleSize + (← namedBodyNodes state count body)

def budgetNodes (state : IO.Ref State) (count : IO.Ref Budget) (phrase : Expr) : MetaM Nat :=
  return (← analyze state phrase).visibleSize + (← namedBodyNodes state count phrase)

initialize cache : RePPL.Meta.Invocation.Cache (IO.Ref State) ← RePPL.Meta.Invocation.Cache.new

def currentState : MetaM (IO.Ref State) := do
  let state ← cache.current (IO.mkRef {})
  prepare state
  return state

end RePPL.Inference.Core.SyntaxAnalysis

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
