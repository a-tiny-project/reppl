module
public import RePPL.Api
public import RePPL.Meta.ShowOption
public import RePPL.Inference.Core.Reading
public meta import RePPL.Meta.ShowOption
public meta import RePPL.Inference.Core.Reading
public meta import Lean.Meta.Tactic.Refl
public import RePPL.Ch.Syntax.Binding.Call
public meta import RePPL.Ch.Registry.Delivery
public meta import RePPL.Inference.Core.Answer.Program
public meta import RePPL.Inference.Core.ProgramRewrite.Inspect

public import RePPL.Inference.Marginal.Marginalize.Interpret
public meta import RePPL.Inference.Marginal.Marginalize.Interpret
public meta import RePPL.Inference.Marginal.Frame.Plain
public meta import RePPL.Ch.Syntax.Binding.Materialize.Cache
public import RePPL.Ch.Syntax.Binding.Materialize
public import RePPL.Inference.Marginal.Compiled
public meta import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Ch.Surface.Core
public meta import RePPL.Ch.Surface.Call
public import RePPL.Ch.Meaning.Rewrite.Spine
public import RePPL.Ch.Meaning.Rewrite.Prepare
public meta import RePPL.Ch.Meaning.Rewrite.Prepare
public import RePPL.Inference.Marginal.Marginalize.ReduceCode
public meta import RePPL.Inference.Marginal.Marginalize.ReduceCode
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.DeclModifiers
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.DeclModifiers
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Simp.SimpTheorems
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Simp.SimpTheorems
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Marginalize

open RePPL.Inference.Marginal.Marginalize.Interpret
open RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Compiled

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Rewrite
open Probability Probability.QuasiBorel

variable {Γ : Ctx} {g h : Grade} {A : Ty}

def delayable : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind _ _ => true
  | _, _, .sumCases _ first second => delayable first || delayable second
  | _, _, .lift body | _, _, .promote body | _, _, .vmap _ body => delayable body
  | _, _, .foldM initial step _ => delayable initial || delayable step
  | _, _, _ => false

open Lean Meta in
meta def namedCode (name : Name) : MetaM Bool := do
  let info ← getConstInfo name
  unless info.hasValue do return false
  if info.type.isForall then return false
  return (← whnfR info.type).isAppOf ``Ch.Syntax.Core.Phrase

open Lean Meta in
meta def walkHead (e : Expr) : Bool :=
  e.isAppOfArity ``Ch.Syntax.Core.Phrase.subst 5 ||
    e.isAppOfArity ``Ch.Syntax.Core.Phrase.call 5 ||
    e.isAppOfArity ``Ch.Syntax.Core.Phrase.rename 5

open Lean Meta in
private meta def walkInnerIdx (e : Expr) : Nat :=
  if e.isAppOf ``Ch.Syntax.Core.Phrase.call then 3 else 2

open Lean Meta in
meta partial def isSite (e : Expr) : MetaM Bool := do
  unless walkHead e do return false
  let inner := e.getAppArgs[walkInnerIdx e]!
  if let some head := inner.getAppFn.constName? then
    if inner.getAppNumArgs == 0 && (← namedCode head) then
      return true
  isSite inner

open Lean Meta in
meta partial def headNormal (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  if walkHead e then
    let args := e.getAppArgs
    let idx := walkInnerIdx e
    let phrase ← headNormal args[idx]!
    let e := mkAppN e.getAppFn (args.set! idx phrase)
    if ← isSite e then return e
    if (← isConstructorApp? phrase).isNone then return e
    let some stepped ← unfoldDefinition? e | return e
    return ← headNormal stepped.headBeta
  let some head := e.getAppFn.constName? | return e
  if ← namedCode head then return e
  if (← isConstructorApp? e).isSome then return e
  let some stepped ← unfoldDefinition? e | return e
  headNormal stepped.headBeta

open Lean Meta in
meta partial def canon (e : Expr) : MetaM (Expr × Expr × Expr) := do
  let args := e.getAppArgs
  let idx := walkInnerIdx e
  let inner := args[idx]!
  let subOfCall :=
    if e.isAppOf ``Ch.Syntax.Core.Phrase.call then
      mkApp3 (mkConst ``Ch.Syntax.Binding.Assignment.substitution) args[0]! args[1]! args[4]!
    else args[4]!
  if let some head := inner.getAppFn.constName? then
    if inner.getAppNumArgs == 0 && (← namedCode head) then
      if e.isAppOf ``Ch.Syntax.Core.Phrase.subst || e.isAppOf ``Ch.Syntax.Core.Phrase.call then
        return (inner, subOfCall, ← mkEqRefl e)
      return (inner, ← mkAppM ``Ch.Syntax.Binding.Substitution.ofRenaming #[args[4]!],
        ← mkEqSymm (← mkAppM ``Ch.Syntax.Core.Phrase.subst_ofRenaming #[inner, args[4]!]))
  let (callee, substitution, same) ← canon inner
  let motive ← withLocalDeclD `phrase (← inferType inner) fun phrase => do
    mkLambdaFVars #[phrase] (mkAppN e.getAppFn (args.set! idx phrase))
  let lifted ← mkCongrArg motive same
  if e.isAppOf ``Ch.Syntax.Core.Phrase.subst || e.isAppOf ``Ch.Syntax.Core.Phrase.call then
    let composed ← mkAppM ``Ch.Syntax.Core.Phrase.subst_comp #[callee, substitution, subOfCall]
    return (callee, ← mkAppM ``Ch.Syntax.Binding.Substitution.comp #[substitution, subOfCall],
      ← mkEqTrans lifted composed)
  let composed ← mkAppM ``Ch.Syntax.Core.Phrase.rename_subst #[callee, substitution, args[4]!]
  return (callee, ← mkAppM ``Ch.Syntax.Binding.Substitution.rename #[substitution, args[4]!],
    ← mkEqTrans lifted composed)

open Lean Meta in
meta partial def exhaust (goal : MVarId) (boundVar : FVarId) : MetaM Unit := do
  for subgoal in ← goal.cases boundVar do
    let inner ← subgoal.mvarId.withContext do
      subgoal.fields.findM? fun field => do
        return (← whnf (← inferType field)).isAppOf ``Ch.Syntax.Core.Var
    match inner with
    | some field => exhaust subgoal.mvarId field.fvarId!
    | none => subgoal.mvarId.refl

open Lean Meta in
meta partial def contextList (context : Expr) : MetaM (List Expr) := do
  let context ← whnf context
  if context.isAppOfArity ``List.cons 3 then
    return context.appFn!.appArg! :: (← contextList context.appArg!)
  return []

open Lean Meta in
meta partial def varAt (context : Expr) (position : Nat) : MetaM Expr := do
  let context ← whnf context
  let first := context.appFn!.appArg!
  let rest := context.appArg!
  if position == 0 then
    mkAppOptM ``Ch.Syntax.Core.Var.head #[some rest, some first]
  else
    let inner ← varAt rest (position - 1)
    mkAppOptM ``Ch.Syntax.Core.Var.tail #[some rest, some (← inferType inner).appArg!, some first, some inner]

structure Site where
  raw : Lean.Expr
  called : Lean.Expr
  same : Lean.Expr

structure Spelling where
  sites : Array Site := #[]
  data : Std.HashMap Lean.Expr Lean.Expr := {}

open Lean Meta in
meta def reduceData (e : Expr) : MetaM Expr :=
  reduce e

open Lean Meta in
meta partial def visit (e : Expr) : StateRefT Spelling MetaM Expr := do
  let type ← whnfR (← inferType e)
  if type.isAppOf ``List || type.isConstOf ``Ch.Syntax.Type.Ty || type.isConstOf ``Ch.Syntax.Type.Grade ||
      type.isConstOf ``Ch.Syntax.Core.Judgment then
    if let some known := (← get).data[e]? then return known
    let reduced ← reduceData e
    modify fun state => { state with data := state.data.insert e reduced }
    return reduced
  unless type.isAppOf ``Ch.Syntax.Core.Phrase || type.isAppOf ``Ch.Syntax.Core.Var do return e
  if let .mdata data inner := e then
    return mkMData data (← visit inner)
  let e ← headNormal e
  if ← isSite e then
    if let some call := Ch.Surface.Call.read? e then
      if let some (values, .empty) := call.written? then
        let called := mkApp5 (mkConst ``Ch.Syntax.Core.Phrase.call)
          (← visit call.source) (← visit call.target) (← visit call.judgment)
          call.callee (← visitAssign call.arguments)
        let called := match call.callee.constName? with
          | some name => mkMData (KVMap.empty.setName Ch.Surface.Core.callKey name)
              (mkMData (KVMap.empty.setNat Ch.Surface.Core.callArityKey values.size) called)
          | none => called
        let some same := call.same | return called
        modify fun state => { state with sites := state.sites.push { raw := e, called, same } }
        return e
    let (callee, substitution, canonical) ← canon e
    let source := (← whnfR (← inferType callee)).getAppArgs[0]!
    let target ← reduceData (if e.isAppOf ``Ch.Syntax.Core.Phrase.call then e.getAppArgs[1]! else e.getAppArgs[3]!)
    let parameters ← (← contextList source).mapM fun parameter => reduceData parameter
    let mut arguments : Array Expr := #[]
    for index in [0:parameters.length] do
      let boundVar ← varAt source (parameters.length - 1 - index)
      let image := (mkApp2 substitution (← inferType boundVar).appArg! boundVar).headBeta
      arguments := arguments.push (← visit image)
    let assign ← Ch.Surface.Core.callAssignment target parameters arguments
    let tree ← mkAppM ``Ch.Syntax.Binding.Assignment.substitution #[assign]
    let agreeType ← withLocalDeclD `ty (mkConst ``Ch.Syntax.Type.Ty) fun ty => do
      let varType ← mkAppM ``Ch.Syntax.Core.Var #[source, ty]
      withLocalDeclD `boundVar varType fun boundVar => do
        mkForallFVars #[ty, boundVar] (← mkEq (mkApp2 substitution ty boundVar) (mkApp2 tree ty boundVar))
    let agree ← mkFreshExprMVar agreeType
    let (fvars, goal) ← agree.mvarId!.introN 2
    exhaust goal fvars[1]!
    let congruent ← mkAppM ``Ch.Syntax.Core.Phrase.subst_congr
      #[callee, substitution, tree, ← instantiateMVars agree]
    let body ← mkAppM ``Ch.Syntax.Core.Phrase.call #[callee, assign]
    let called := mkMData (KVMap.empty.setName Ch.Surface.Core.callKey callee.constName!)
      (mkMData (KVMap.empty.setNat Ch.Surface.Core.callArityKey arguments.size) body)
    let site : Site := { raw := e, called, same := ← mkEqTrans canonical congruent }
    modify fun state => { state with sites := state.sites.push site }
    return e
  if (← isConstructorApp? e).isSome then
    let mut args := e.getAppArgs
    for index in [0:args.size] do
      args := args.set! index (← visit args[index]!)
    return mkAppN e.getAppFn args
  return e
where
  visitAssign (assign : Expr) : StateRefT Spelling MetaM Expr := do
    match assign.consumeMData.getAppFnArgs with
    | (``Ch.Syntax.Binding.Assignment.cons, #[target, bound, source, value, rest]) =>
        return mkApp5 assign.consumeMData.getAppFn (← visit target) (← visit bound)
          (← visit source) (← visit value) (← visitAssign rest)
    | (``Ch.Syntax.Binding.Assignment.base, #[target, source, images]) =>
        let target' ← visit target
        let source' ← visit source
        let images' :=
          if images.eta.isAppOf ``Ch.Syntax.Binding.Substitution.empty then
            mkApp (mkConst ``Ch.Syntax.Binding.Substitution.empty) target'
          else images
        return mkApp3 assign.consumeMData.getAppFn target' source' images'
    | (``Ch.Syntax.Binding.Assignment.nil, #[target]) =>
        return mkApp assign.consumeMData.getAppFn (← visit target)
    | _ => return assign

open Lean Meta in
/-- A program with each call of a named program spelled as a call, and the
proof that the program equals it. The program is first brought to constructors
by the materialiser, along the materialiser's proof, so the walk that finds
the calls reads a literal and the kernel checks that proof and does not
compare the program with its literal by unfolding. -/
meta def spell (program : Expr) : MetaM (Expr × Expr) := do
  let exposed ← whnf program
  let certified? ← try
      let (ready, proof) ← Ch.Syntax.Binding.Materialize.Cache.certified exposed
        { unfoldNamespaces := RePPL.Inference.Marginal.Frame.Plain.frameNamespaces, applied := true }
      pure (if ready == exposed then none else some (ready, proof))
    catch error =>
      if error.isInterrupt then throw error
      pure none
  let (ready, readied) ← match certified? with
    | some (ready, proof) =>
        pure (ready, ← mkEqTrans (← mkExpectedTypeHint (← mkEqRefl program) (← mkEq program exposed)) proof)
    | none => pure (program, ← mkEqRefl program)
  let (evaluated, state) ← (visit ready).run {}
  let sites := state.sites
  let mut spelled := evaluated
  let mut same ←
    if certified?.isNone && sites.isEmpty then
      mkExpectedTypeHint (← mkEqRefl ready) (← mkEq ready evaluated)
    else
      mkEqTrans readied (← mkExpectedTypeHint (← mkEqRefl ready) (← mkEq ready evaluated))
  for site in sites.reverse do
    let motive := spelled.replace fun sub => if sub == site.raw then some (mkBVar 0) else none
    unless motive.hasLooseBVars do continue
    let lambda := Expr.lam `site (← inferType site.raw) motive .default
    same ← mkEqTrans same (← mkCongrArg lambda site.same)
    spelled := motive.instantiate1 site.called
  return (spelled, same)

section
open Lean Meta

private meta structure SourceFold where
  element : Name
  states : List Name
  binders : List Name

private meta structure SourceBinders where
  folds : Array SourceFold := #[]
  topBinders : List Name := []
  valBinders : List Name := []

private meta partial def unfoldSourceBody (e : Expr) : MetaM Expr := do
  match e with
  | .mdata data inner => return mkMData data (← unfoldSourceBody inner)
  | _ =>
      if (Ch.Surface.Marks.phraseApp? e).isSome then return e
      if e.isConst then
        if let some body ← unfoldDefinition? e then
          return ← unfoldSourceBody body.headBeta
      if e.isAppOfArity ``Ch.Syntax.Core.Phrase.subst 5 then
        let callee := e.getAppArgs[2]!
        if callee.isConst then
          if let some body ← unfoldDefinition? callee then
            return ← unfoldSourceBody body.headBeta
      if e.isAppOfArity ``Ch.Syntax.Core.Phrase.call 5 then
        let callee := e.getAppArgs[3]!
        if callee.isConst then
          if let some body ← unfoldDefinition? callee then
            return ← unfoldSourceBody body.headBeta
      return e

private meta def binderNameFrom? (e : Expr) : Option Name :=
  match Ch.Surface.Marks.binderMark? e with
  | some n => if n == `_ || n.isAnonymous then none else some n
  | none => none

private meta partial def collectSourceBinders (e : Expr) : SourceBinders :=
  go e {}
where
  collectCode (acc : List Name) (c : Expr) : List Name :=
    match Ch.Surface.Marks.phraseApp? c with
    | some ("bind", #[_, _, _, _, _, s, b]) =>
        let acc := collectCode acc s
        let acc := match binderNameFrom? b with | some n => acc ++ [n] | none => acc
        collectCode acc b
    | some ("sumCases", #[_, _, _, _, _, _, l, r]) =>
        let acc := match binderNameFrom? l with | some n => acc ++ [n] | none => acc
        let acc := collectCode acc l
        let acc := match binderNameFrom? r with | some n => acc ++ [n] | none => acc
        collectCode acc r
    | some ("vmap", #[_, _, _, _, _, _, b]) =>
        let acc := match binderNameFrom? b with | some n => acc ++ [n] | none => acc
        collectCode acc b
    | some ("lift", #[_, _, inner]) | some ("promote", #[_, _, inner]) =>
        collectCode acc inner
    | _ => acc
  go (e : Expr) (st : SourceBinders) : SourceBinders :=
    match Ch.Surface.Marks.phraseApp? e with
    | some ("bind", #[_, _, _, _, _, s, b]) =>
        if let some (mark, init, step, _) := Ch.Surface.Marks.foldParts? s then
          match Ch.Surface.Marks.readFoldMark mark with
          | some (_, _, elem, states) =>
              let st := go init st
              let inner := collectCode [] step
              let st := { st with folds := st.folds.push { element := elem, states := states, binders := inner } }
              go b st
          | none =>
              let st := go s st
              let st := match binderNameFrom? b with
                | some n => { st with topBinders := st.topBinders ++ [n] }
                | none => st
              go b st
        else
          let st := go s st
          let st := match binderNameFrom? b with
            | some n => { st with topBinders := st.topBinders ++ [n] }
            | none => st
          go b st
    | some ("foldM", #[_, _, _, _, init, step, _]) =>
        if let some (mark, _, _, _) := Ch.Surface.Marks.foldParts? e then
          match Ch.Surface.Marks.readFoldMark mark with
          | some (_, _, elem, states) =>
              let st := go init st
              let inner := collectCode [] step
              { st with folds := st.folds.push { element := elem, states := states, binders := inner } }
          | none => st
        else
          let st := go init st
          let elem := (binderNameFrom? step).getD `each
          let inner := collectCode [] step
          { st with folds := st.folds.push { element := elem, states := [], binders := inner } }
    | some ("sumCases", #[_, _, _, _, _, _, l, r]) =>
        let st := match binderNameFrom? l with | some n => { st with topBinders := st.topBinders ++ [n] } | none => st
        let st := go l st
        let st := match binderNameFrom? r with | some n => { st with topBinders := st.topBinders ++ [n] } | none => st
        go r st
    | some ("vmap", #[_, _, _, _, _, _, b]) =>
        let st := match binderNameFrom? b with | some n => { st with topBinders := st.topBinders ++ [n] } | none => st
        go b st
    | some ("lam", #[_, _, _, b]) =>
        let st := match binderNameFrom? b with | some n => { st with valBinders := st.valBinders ++ [n] } | none => st
        go b st
    | some ("lift", #[_, _, inner]) | some ("promote", #[_, _, inner]) => go inner st
    | _ => st

private meta def withBinderMark (name : Name) (body : Expr) : Expr :=
  if name == `_ || name.isAnonymous then body
  else if (binderNameFrom? body).isSome then body
  else
    match body with
    | .mdata data inner => mkMData (data.setName Ch.Surface.Core.binderKey name) inner
    | _ => mkMData (KVMap.empty.setName Ch.Surface.Core.binderKey name) body

private meta def stringContains (haystack needle : String) : Bool :=
  !(haystack.splitOn needle).tail.isEmpty

private meta def hasCallNamed (e : Expr) (needle : String) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .mdata data _ =>
        match data.find Ch.Surface.Core.callKey with
        | some (.ofName n) => stringContains n.toString needle
        | _ => false
    | _ =>
        sub.isAppOfArity ``Ch.Syntax.Core.Phrase.call 5 &&
          (sub.getAppArgs[3]!.getAppFn.constName?.any fun n => stringContains n.toString needle)).isSome

private meta partial def unwrapMDataPair (e : Expr) : List MData × Expr :=
  match e with
  | .mdata md inner =>
      let (rest, core) := unwrapMDataPair inner
      (md :: rest, core)
  | _ => ([], e)

private meta def rewrapMDataList (mds : List MData) (e : Expr) : Expr :=
  mds.foldr mkMData e

private meta partial def stepVarIdx? (v : Expr) : Option Nat :=
  match v.consumeMData.getAppFnArgs with
  | (``Ch.Syntax.Core.Var.head, _) => some 0
  | (``Ch.Syntax.Core.Var.tail, #[_, _, _, inner]) => (· + 1) <$> stepVarIdx? inner
  | _ => none

mutual

private meta partial def mentionsVarAtAssign (depth : Nat) (a : Expr) : Bool :=
  match a.consumeMData.getAppFnArgs with
  | (``Ch.Syntax.Binding.Assignment.cons, #[_, _, _, value, rest]) =>
      mentionsVarAt depth value || mentionsVarAtAssign depth rest
  | (``Ch.Syntax.Binding.Assignment.base, #[_, _, images]) =>
      mentionsVarAtSubst depth images
  | _ => false

private meta partial def mentionsVarAtSubst (depth : Nat) (s : Expr) : Bool :=
  match s.consumeMData.getAppFnArgs with
  | (``Ch.Syntax.Binding.Assignment.substitution, #[_, _, a]) =>
      mentionsVarAtAssign depth a
  | (``Ch.Syntax.Binding.Substitution.push, #[_, _, _, rest, arg]) =>
      mentionsVarAtSubst depth rest || mentionsVarAt depth arg
  | (``Ch.Syntax.Binding.Substitution.comp, #[_, _, _, l, r]) =>
      mentionsVarAtSubst depth l || mentionsVarAtSubst depth r
  | (``Ch.Syntax.Binding.Substitution.lift, #[_, _, _, inner]) =>
      mentionsVarAtSubst depth inner
  | (``Ch.Syntax.Binding.Substitution.single, #[_, _, arg]) =>
      mentionsVarAt depth arg
  | _ => false

private meta partial def mentionsVarAt (depth : Nat) (e : Expr) : Bool :=
  let core := e.consumeMData
  let fn := core.getAppFn
  let args := core.getAppArgs
  match fn.constName?, args.size with
  | some ``Ch.Syntax.Core.Phrase.var, 3 => stepVarIdx? args[2]! == some depth
  | some ``Ch.Syntax.Core.Phrase.subst, 5 => mentionsVarAtSubst depth args[4]!
  | some ``Ch.Syntax.Core.Phrase.call, 5 => mentionsVarAtAssign depth args[4]!
  | some ``Ch.Syntax.Core.Phrase.atomEq, 3 => mentionsVarAt depth args[1]! || mentionsVarAt depth args[2]!
  | some ``Ch.Syntax.Core.Phrase.indexEq, 4 => mentionsVarAt depth args[2]! || mentionsVarAt depth args[3]!
  | some ``Ch.Syntax.Core.Phrase.indexArith, 6 => mentionsVarAt depth args[4]! || mentionsVarAt depth args[5]!
  | some ``Ch.Syntax.Core.Phrase.pair, 5 => mentionsVarAt depth args[3]! || mentionsVarAt depth args[4]!
  | some ``Ch.Syntax.Core.Phrase.projectFirst, 4 => mentionsVarAt depth args[3]!
  | some ``Ch.Syntax.Core.Phrase.projectSecond, 4 => mentionsVarAt depth args[3]!
  | some ``Ch.Syntax.Core.Phrase.inl, 4 => mentionsVarAt depth args[3]!
  | some ``Ch.Syntax.Core.Phrase.inr, 4 => mentionsVarAt depth args[3]!
  | some ``Ch.Syntax.Core.Phrase.valueSumCases, 7 =>
      mentionsVarAt depth args[4]! || mentionsVarAt (depth + 1) args[5]! || mentionsVarAt (depth + 1) args[6]!
  | some ``Ch.Syntax.Core.Phrase.lam, 4 => mentionsVarAt (depth + 1) args[3]!
  | some ``Ch.Syntax.Core.Phrase.app, 5 => mentionsVarAt depth args[3]! || mentionsVarAt depth args[4]!
  | some ``Ch.Syntax.Core.Phrase.ite, 5 =>
      mentionsVarAt depth args[2]! || mentionsVarAt depth args[3]! || mentionsVarAt depth args[4]!
  | some ``Ch.Syntax.Core.Phrase.unary, 5 => mentionsVarAt depth args[4]!
  | some ``Ch.Syntax.Core.Phrase.binary, 7 => mentionsVarAt depth args[5]! || mentionsVarAt depth args[6]!
  | some ``Ch.Syntax.Core.Phrase.reduce, 6 => mentionsVarAt depth args[5]!
  | some ``Ch.Syntax.Core.Phrase.tabulate, 4 => mentionsVarAt (depth + 1) args[3]!
  | some ``Ch.Syntax.Core.Phrase.tensorIndex, 5 => mentionsVarAt depth args[3]! || mentionsVarAt depth args[4]!
  | some ``Ch.Syntax.Core.Phrase.dotGeneral, 10 => mentionsVarAt depth args[8]! || mentionsVarAt depth args[9]!
  | some ``Ch.Syntax.Core.Phrase.scatterAdd, 8 =>
      mentionsVarAt depth args[5]! || mentionsVarAt depth args[6]! || mentionsVarAt depth args[7]!
  | some ``Ch.Syntax.Core.Phrase.roll, 5 => mentionsVarAt depth args[4]!
  | some ``Ch.Syntax.Core.Phrase.unroll, 7 => mentionsVarAt depth args[5]!
  | some ``Ch.Syntax.Core.Phrase.fold, 9 => mentionsVarAt depth args[6]! || mentionsVarAt depth args[7]!
  | some ``Ch.Syntax.Core.Phrase.argsCons, 5 => mentionsVarAt depth args[3]! || mentionsVarAt depth args[4]!
  | some ``Ch.Syntax.Core.Phrase.ret, 3 => mentionsVarAt depth args[2]!
  | some ``Ch.Syntax.Core.Phrase.prim, 3 => mentionsVarAt depth args[2]!
  | some ``Ch.Syntax.Core.Phrase.lift, 3 => mentionsVarAt depth args[2]!
  | some ``Ch.Syntax.Core.Phrase.bind, 7 => mentionsVarAt depth args[5]! || mentionsVarAt (depth + 1) args[6]!
  | some ``Ch.Syntax.Core.Phrase.score, 2 => mentionsVarAt depth args[1]!
  | some ``Ch.Syntax.Core.Phrase.sumCases, 8 =>
      mentionsVarAt depth args[5]! || mentionsVarAt (depth + 1) args[6]! || mentionsVarAt (depth + 1) args[7]!
  | some ``Ch.Syntax.Core.Phrase.superpose, 5 => mentionsVarAt (depth + 1) args[4]!
  | some ``Ch.Syntax.Core.Phrase.mem, 5 => mentionsVarAt (depth + 1) args[4]!
  | some ``Ch.Syntax.Core.Phrase.vmap, 7 => mentionsVarAt depth args[5]! || mentionsVarAt (depth + 1) args[6]!
  | some ``Ch.Syntax.Core.Phrase.thunk, 3 => mentionsVarAt depth args[2]!
  | some ``Ch.Syntax.Core.Phrase.force, 3 => mentionsVarAt depth args[2]!
  | some ``Ch.Syntax.Core.Phrase.promote, 3 => mentionsVarAt depth args[2]!
  | some ``Ch.Syntax.Core.Phrase.fix, 5 => mentionsVarAt depth args[3]! || mentionsVarAt (depth + 2) args[4]!
  | some ``Ch.Syntax.Core.Phrase.foldM, 7 =>
      mentionsVarAt depth args[4]! || mentionsVarAt (depth + 2) args[5]! || mentionsVarAt depth args[6]!
  | some ``Ch.Syntax.Core.Phrase.normalizeTotal, 3 => mentionsVarAt depth args[2]!
  | _, _ => false

end

private meta def isHeadVarMentioned (depth : Nat) (e : Expr) : Bool :=
  mentionsVarAt depth e

private meta def withMatchBinderMark (name : Name) (body : Expr) : Expr :=
  if name == `_ || name.isAnonymous then body
  else
    match binderNameFrom? body with
    | some existing =>
        if existing == `value || existing == `rest then
          match body with
          | .mdata data inner => mkMData (data.setName Ch.Surface.Core.binderKey name) inner
          | _ => mkMData (KVMap.empty.setName Ch.Surface.Core.binderKey name) body
        else body
    | none =>
        match body with
        | .mdata data inner => mkMData (data.setName Ch.Surface.Core.binderKey name) inner
        | _ => mkMData (KVMap.empty.setName Ch.Surface.Core.binderKey name) body

private meta partial def annotateListMatch (depth : Nat) (headHints : List Name) (e : Expr) : Expr :=
  let (mds, core) := unwrapMDataPair e
  let nextHint := headHints.headD `pos
  let tailHints := headHints.tail
  let tailName := if depth == 0 then `rest else Name.mkSimple s!"rest{depth}"
  match core.getAppFnArgs with
  | (``Ch.Syntax.Core.Phrase.app, #[c₀, a₀, r₀, fn₀, xs]) =>
      let (fMds, fCore) := unwrapMDataPair fn₀
      match fCore.getAppFnArgs with
      | (``Ch.Syntax.Core.Phrase.lam, #[c₁, d₁, r₁, vBody]) =>
          let (vMds, vCore) := unwrapMDataPair vBody
          match vCore.getAppFnArgs with
          | (``Ch.Syntax.Core.Phrase.valueSumCases, #[vc, vl, vr, vres, layer, onEmpty, onEntry]) =>
              let onEntry' :=
                let (eMds, eCore) := unwrapMDataPair onEntry
                match eCore.getAppFnArgs with
                | (``Ch.Syntax.Core.Phrase.app, #[ec₁, ea₁, er₁, efn₁, eaarg₁]) =>
                    let (lf₁Mds, lf₁Core) := unwrapMDataPair efn₁
                    match lf₁Core.getAppFnArgs with
                    | (``Ch.Syntax.Core.Phrase.lam, #[lc₁, ld₁, lr₁, afterEntry]) =>
                        let (aMds, aCore) := unwrapMDataPair afterEntry
                        match aCore.getAppFnArgs with
                        | (``Ch.Syntax.Core.Phrase.app, #[ec₂, ea₂, er₂, efn₂, eaarg₂]) =>
                            let (lf₂Mds, lf₂Core) := unwrapMDataPair efn₂
                            match lf₂Core.getAppFnArgs with
                            | (``Ch.Syntax.Core.Phrase.lam, #[lc₂, ld₂, lr₂, afterHead]) =>
                                let (hMds, hCore) := unwrapMDataPair afterHead
                                match hCore.getAppFnArgs with
                                | (``Ch.Syntax.Core.Phrase.app, #[ec₃, ea₃, er₃, efn₃, eaarg₃]) =>
                                    let (lf₃Mds, lf₃Core) := unwrapMDataPair efn₃
                                    match lf₃Core.getAppFnArgs with
                                    | (``Ch.Syntax.Core.Phrase.lam, #[lc₃, ld₃, lr₃, rest]) =>
                                        let restAnnot := annotateListMatch (depth + 1) tailHints rest
                                        let rest' := withMatchBinderMark tailName restAnnot
                                        let lf₃' := rewrapMDataList lf₃Mds (mkApp4 (mkConst ``Ch.Syntax.Core.Phrase.lam) lc₃ ld₃ lr₃ rest')
                                        let hCore' := mkApp5 (mkConst ``Ch.Syntax.Core.Phrase.app) ec₃ ea₃ er₃ lf₃' eaarg₃
                                        let afterHead' := withMatchBinderMark nextHint (rewrapMDataList hMds hCore')
                                        let lf₂' := rewrapMDataList lf₂Mds (mkApp4 (mkConst ``Ch.Syntax.Core.Phrase.lam) lc₂ ld₂ lr₂ afterHead')
                                        let aCore' := mkApp5 (mkConst ``Ch.Syntax.Core.Phrase.app) ec₂ ea₂ er₂ lf₂' eaarg₂
                                        let afterEntry' := rewrapMDataList aMds aCore'
                                        let lf₁' := rewrapMDataList lf₁Mds (mkApp4 (mkConst ``Ch.Syntax.Core.Phrase.lam) lc₁ ld₁ lr₁ afterEntry')
                                        rewrapMDataList eMds (mkApp5 (mkConst ``Ch.Syntax.Core.Phrase.app) ec₁ ea₁ er₁ lf₁' eaarg₁)
                                    | _ => onEntry
                                | _ => onEntry
                            | _ => onEntry
                        | _ => onEntry
                    | _ => onEntry
                | _ => onEntry
              let vCore' := mkAppN (mkConst ``Ch.Syntax.Core.Phrase.valueSumCases)
                #[vc, vl, vr, vres, layer, onEmpty, onEntry']
              let fn₀' := rewrapMDataList fMds (mkApp4 (mkConst ``Ch.Syntax.Core.Phrase.lam) c₁ d₁ r₁
                (rewrapMDataList vMds vCore'))
              rewrapMDataList mds (mkApp5 (mkConst ``Ch.Syntax.Core.Phrase.app) c₀ a₀ r₀ fn₀' xs)
          | _ => e
      | _ => e
  | _ => e

private meta structure NameState where
  folds : List SourceFold
  binders : List Name
  valBinders : List Name
  params : List Name := []
  used : List Name := []

private meta def takeFresh (hint : Name) (st : NameState) : Name × NameState :=
  if hint != `_ && !hint.isAnonymous && !st.used.contains hint then
    (hint, { st with used := hint :: st.used })
  else
    let rec pick : List Name → (Name × List Name)
      | [] => (`_, [])
      | n :: rest =>
          if n != `_ && !n.isAnonymous && !st.used.contains n then (n, rest)
          else
            let (chosen, rest') := pick rest
            (chosen, n :: rest')
    let (chosen, rest') := pick st.binders
    if chosen != `_ then (chosen, { st with binders := rest', used := chosen :: st.used })
    else (hint, st)

private meta partial def annotateVal (st : NameState) (e : Expr) : Expr × NameState :=
  let (mds, core) := unwrapMDataPair e
  match core.getAppFnArgs with
  | (``Ch.Syntax.Core.Phrase.pair, #[c, l, r, a, b]) =>
      let (a', st) := annotateVal st a
      let (b', st) := annotateVal st b
      (rewrapMDataList mds (mkApp5 (mkConst ``Ch.Syntax.Core.Phrase.pair) c l r a' b'), st)
  | _ =>
      let headHints :=
        let fromBinders := st.binders.filter (fun n => n != `_ && !n.isAnonymous)
        if !fromBinders.isEmpty then fromBinders
        else (st.folds.head?.map (·.binders)).getD []
      (annotateListMatch 0 headHints e, st)

private meta partial def withoutBinderMark (e : Expr) : Expr :=
  match e with
  | .mdata data inner =>
      let erased := data.erase Ch.Surface.Core.binderKey
      let inner' := withoutBinderMark inner
      if erased.isEmpty then inner' else mkMData erased inner'
  | _ => e

private meta partial def annotateCode (st : NameState) (e : Expr) : Expr × NameState :=
  let (mds, core) := unwrapMDataPair e
  let fn := core.getAppFn
  let args := core.getAppArgs
  match fn.constName?, args.size with
  | some ``Ch.Syntax.Core.Phrase.ret, 3 =>
      let (v', st) := annotateVal st args[2]!
      (rewrapMDataList mds (mkAppN fn (args.set! 2 v')), st)
  | some ``Ch.Syntax.Core.Phrase.lift, 3 =>
      let (b', st) := annotateCode st args[2]!
      (rewrapMDataList mds (mkAppN fn (args.set! 2 b')), st)
  | some ``Ch.Syntax.Core.Phrase.promote, 3 =>
      let (b', st) := annotateCode st args[2]!
      (rewrapMDataList mds (mkAppN fn (args.set! 2 b')), st)
  | some ``Ch.Syntax.Core.Phrase.foldM, 7 =>
      let (fold?, foldsRest) := match st.folds with
        | f :: fs => (some f, fs)
        | [] => (none, [])
      let elemHint := (fold?.map (·.element)).getD `y
      let stateHint := match fold? with
        | some f =>
            if f.states.length == 1 then f.states.head!
            else if hasCallNamed args[4]! "Rows" || hasCallNamed args[4]! "rows" then `rows
            else f.states.headD `rows
        | none =>
            if hasCallNamed args[4]! "Rows" || hasCallNamed args[4]! "rows" then `rows else `state
      let (init', st) := annotateCode { st with folds := foldsRest } args[4]!
      let innerSt : NameState := {
        folds := st.folds,
        binders := (fold?.map (·.binders)).getD [] ++ st.binders,
        valBinders := st.valBinders,
        params := st.params,
        used := elemHint :: stateHint :: st.params
      }
      let (stepBody', innerSt') := annotateCode innerSt args[5]!
      let step' := withBinderMark elemHint stepBody'
      let st' := { st with used := stateHint :: elemHint :: st.used ++ innerSt'.used }
      let rebuilt := withBinderMark stateHint (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, init', step', args[6]!])
      (rewrapMDataList mds rebuilt, st')
  | some ``Ch.Syntax.Core.Phrase.bind, 7 =>
      let src := args[5]!
      let body := args[6]!
      let (src', st) := annotateCode st src
      let existing := binderNameFrom? body
      let hint :=
        if !isHeadVarMentioned 0 body && !Ch.Surface.Marks.mutableBinder body then `_
        else if let some n := existing then n
        else if src'.consumeMData.isAppOf ``Ch.Syntax.Core.Phrase.foldM then
          (binderNameFrom? src').getD `rows
        else if hasCallNamed src' "nodes" || hasCallNamed src' "Nodes" then `nodes
        else
          let rec firstUnused : List Name → Name
            | [] => `_
            | n :: rest => if !st.used.contains n then n else firstUnused rest
          firstUnused st.binders
      let (chosen, st) :=
        if hint == `_ then (`_, st)
        else if existing.isSome then (existing.get!, { st with used := existing.get! :: st.used })
        else takeFresh hint st
      let (body', st) := annotateCode st body
      let body'' :=
        if chosen != `_ && (isHeadVarMentioned 0 body' || Ch.Surface.Marks.mutableBinder body') then
          withBinderMark chosen body'
        else if !isHeadVarMentioned 0 body' && !Ch.Surface.Marks.mutableBinder body' then
          withoutBinderMark body'
        else body'
      (rewrapMDataList mds (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, src', body'']), st)
  | some ``Ch.Syntax.Core.Phrase.sumCases, 8 =>
      let (l', st) := annotateCode st args[6]!
      let (r', st) := annotateCode st args[7]!
      (rewrapMDataList mds (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, l', r']), st)
  | some ``Ch.Syntax.Core.Phrase.vmap, 7 =>
      let (b', st) := annotateCode st args[6]!
      (rewrapMDataList mds (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, b']), st)
  | _, _ => (e, st)

private meta def nameBinders (source derived : Expr) : MetaM Expr := do
  let opened ← unfoldSourceBody source
  let info := collectSourceBinders opened
  let params := (← Ch.Surface.Core.parameterNames? opened).getD []
  let st : NameState := {
    folds := info.folds.toList,
    binders := info.topBinders,
    valBinders := info.valBinders,
    params := params,
    used := params
  }
  return (annotateCode st derived).1

end

open Lean Meta Elab Tactic in
private meta def liftClosedAux (kind : Name) (proof : Expr) : TermElabM Expr := do
  let proof ← instantiateMVars proof
  if proof.hasFVar || proof.hasExprMVar || proof.hasLevelParam then
    return proof
  let type ← instantiateMVars (← inferType proof)
  if type.hasFVar || type.hasExprMVar || type.hasLevelParam then
    return proof
  let exported := !((← Term.getDeclName?).any isPrivateName)
  let name ← withExporting (isExporting := exported) <|
    mkAuxLemma [] type proof (kind? := kind) (cache := false)
  return mkConst name

open Lean Meta in
private meta partial def hasNonFirstOrderTy (e : Expr) : Bool :=
  let core := e.consumeMData
  if core.isAppOf ``Ch.Syntax.Type.Ty.thunk || core.isAppOf ``Ch.Syntax.Type.Ty.arrow then true
  else core.getAppArgs.any hasNonFirstOrderTy

open Lean Meta in
private meta partial def needsPrepare (e : Expr) : Bool :=
  let core := e.consumeMData
  let fn := core.getAppFn
  let args := core.getAppArgs
  match fn.constName?, args.size with
  | some ``Ch.Syntax.Core.Phrase.force, _ => true
  | some ``Ch.Syntax.Core.Phrase.thunk, _ => true
  | some ``Ch.Syntax.Core.Phrase.prim, _ => true
  | some ``Ch.Syntax.Core.Phrase.sumCases, _ => true
  | some ``Ch.Syntax.Core.Phrase.bind, 7 =>
      let src := args[5]!
      let body := args[6]!
      let srcCore := src.consumeMData
      let bodyCore := body.consumeMData
      let regroupCandidate :=
        !(srcCore.isAppOf ``Ch.Syntax.Core.Phrase.ret) &&
          bodyCore.isAppOfArity ``Ch.Syntax.Core.Phrase.bind 7 &&
          (bodyCore.getArg! 5).consumeMData.isAppOf ``Ch.Syntax.Core.Phrase.ret
      hasNonFirstOrderTy args[1]! || regroupCandidate || needsPrepare src || needsPrepare body
  | some ``Ch.Syntax.Core.Phrase.foldM, 7 =>
      needsPrepare args[4]! || needsPrepare args[5]!
  | some ``Ch.Syntax.Core.Phrase.lift, 3 => needsPrepare args[2]!
  | some ``Ch.Syntax.Core.Phrase.promote, 3 => needsPrepare args[2]!
  | some ``Ch.Syntax.Core.Phrase.vmap, 7 => needsPrepare args[6]!
  | _, _ => false

open Lean Meta in
private meta def savedPlan? (proof : Expr) : MetaM (Option PlanView.ProgramSummary) := do
  unless RePPL.Graphics.reppl.show.write.get (← getOptions) do return none
  if let some summary := PlanView.recorded? proof then return some summary
  return (← unfoldDefinition? proof.consumeMData) >>= PlanView.recorded?

open Lean Meta Elab Tactic in
meta def compileCollapse (stx : Syntax) (source : Expr) : TacticM (Expr × Expr) := do
  let collapsed ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Collapsed #[source])
  let saved ← getGoals
  setGoals [collapsed.mvarId!]
  try
    withRef stx <| collapseBy stx
    unless (← getUnsolvedGoals).isEmpty do
      throwError "marginalize: the source's derivation is left open"
  finally setGoals saved
  let collapsed ← instantiateMVars collapsed
  let sourceType ← whnfR (← inferType source)
  let grade := sourceType.getAppArgs[1]!.getAppArgs[0]!
  let record := (← savedPlan? collapsed).elim id PlanView.record
  let collapsedCore := collapsed.consumeMData
  if collapsedCore.isAppOfArity ``Collapsed.mk 14 then
    let cArgs := collapsedCore.getAppArgs
    let ctx := cArgs[0]!
    let outTy := cArgs[2]!
    let cGrade := cArgs[4]!
    let cResult := cArgs[5]!
    let residual := cArgs[6]!
    let after := cArgs[7]!
    let readback := cArgs[8]!
    let rawResult := cArgs[9]!
    let raw := cArgs[10]!
    let rawAfter := cArgs[11]!
    let derivation ← liftClosedAux `_collapse_deriv cArgs[12]!
    let plain ← liftClosedAux `_collapse_plain cArgs[13]!
    let program := mkAppN (mkConst ``Ch.Syntax.Core.Code.bind)
      #[ctx, cResult, outTy, cGrade, mkConst ``Ch.Syntax.Type.Grade.prob, residual, readback]
    let (spelled, same) ← spell program
    let (reduced, proof?) ← RePPL.Inference.Marginal.Marginalize.ReduceCode.reduceExpr? spelled
    let named ← nameBinders source reduced
    let collapsedGrade := mkApp2 (mkConst ``Ch.Syntax.Type.Grade.join) cGrade (mkConst ``Ch.Syntax.Type.Grade.prob)
    unless (← reduceData collapsedGrade) == (← reduceData grade) do
      throwError "marginalize: the collapsed program has grade{indentExpr (← reduceData collapsedGrade)}\nnot the source's{indentExpr (← reduceData grade)}"
    let graded ← mkExpectedTypeHint (← mkEqRefl grade) (← mkEq collapsedGrade grade)
    let programType := mkAppN (mkConst ``Ch.Syntax.Core.Code) #[ctx, collapsedGrade, outTy]
    let heqLevel ← getLevel programType
    let outCodeType := mkAppN sourceType.getAppFn sourceType.getAppArgs
    let sameIsRefl :=
      same.isAppOfArity ``Eq.refl 2 ||
        (same.isAppOfArity ``id 2 && (same.appArg!).isAppOfArity ``Eq.refl 2)
    let liftedSame ← if sameIsRefl then pure same else liftClosedAux `_collapse_spell same
    let sameRaw := rawResult == cResult && raw == residual && rawAfter == after
    let compiledBody ←
      if sameRaw then
        let resTy ← inferType residual
        let afterTy ← inferType after
        let rbTy ← inferType readback
        withLetDecl `res resTy residual fun resVar =>
          withLetDecl `after afterTy after fun afterVar =>
            withLetDecl `rb rbTy readback fun rbVar => do
              let progVar := mkAppN (mkConst ``Ch.Syntax.Core.Code.bind)
                #[ctx, cResult, outTy, cGrade, mkConst ``Ch.Syntax.Type.Grade.prob, resVar, rbVar]
              let buildHeq (targetExpr : Expr) : MetaM Expr := do
                let eqProof ← if sameIsRefl then mkEqRefl progVar else pure liftedSame
                mkExpectedTypeHint (← mkAppM ``heq_of_eq #[eqProof])
                  (mkApp4 (mkConst ``HEq [heqLevel]) programType progVar outCodeType targetExpr)
              let body ← match proof? with
                | some certified =>
                    let refines ← liftClosedAux `_collapse_refines
                      (← mkAppM ``RePPL.Inference.Marginal.Marginalize.ReduceCode.Certified.refines #[certified])
                    let spTy ← inferType spelled
                    withLetDecl `spelled spTy spelled fun spVar => do
                      let spelledHeq ← buildHeq spVar
                      let app ← mkAppOptM ``CompiledCollapse.ofSameRefinesParts
                        #[some ctx, some grade, some outTy, some source,
                          some cGrade, some cResult, some resVar, some afterVar, some rbVar,
                          some derivation, some plain,
                          some spVar, some named, some graded, some spelledHeq, some refines]
                      mkLetFVars #[spVar] app
                | none =>
                    let spelledHeq ← buildHeq named
                    mkAppOptM ``CompiledCollapse.ofSameParts
                      #[some ctx, some grade, some outTy, some source,
                        some cGrade, some cResult, some resVar, some afterVar, some rbVar,
                        some derivation, some plain,
                        some named, some graded, some spelledHeq]
              mkLetFVars #[resVar, afterVar, rbVar] body
      else
        let spelledHeq ← mkExpectedTypeHint (← mkAppM ``heq_of_eq #[liftedSame])
          (mkApp4 (mkConst ``HEq [heqLevel]) programType program outCodeType spelled)
        match proof? with
        | some certified =>
            let refines ← liftClosedAux `_collapse_refines
              (← mkAppM ``RePPL.Inference.Marginal.Marginalize.ReduceCode.Certified.refines #[certified])
            mkAppOptM ``CompiledCollapse.ofRefinesParts
              #[some ctx, some grade, some outTy, some source,
                some cGrade, some cResult, some residual, some after, some readback,
                some rawResult, some raw, some rawAfter, some derivation, some plain,
                some spelled, some named, some graded, some spelledHeq, some refines]
        | none =>
            mkAppOptM ``CompiledCollapse.ofParts
              #[some ctx, some grade, some outTy, some source,
                some cGrade, some cResult, some residual, some after, some readback,
                some rawResult, some raw, some rawAfter, some derivation, some plain,
                some named, some graded, some spelledHeq]
    let compiled ← liftClosedAux `_collapse_compiled compiledBody
    return (named, record compiled)
  let program ← mkAppM ``Collapsed.program #[collapsed]
  let (spelled, same) ← spell program
  let (reduced, proof?) ← RePPL.Inference.Marginal.Marginalize.ReduceCode.reduceExpr? spelled
  let named ← nameBinders source reduced
  let programType ← inferType program
  let collapsedGrade := (← whnfR programType).getAppArgs[1]!.getAppArgs[0]!
  unless (← reduceData collapsedGrade) == (← reduceData grade) do
    throwError "marginalize: the collapsed program has grade{indentExpr (← reduceData collapsedGrade)}\nnot the source's{indentExpr (← reduceData grade)}"
  let graded ← mkExpectedTypeHint (← mkEqRefl grade) (← mkEq collapsedGrade grade)
  let spelledHeq ← mkExpectedTypeHint (← mkAppM ``heq_of_eq #[same])
    (mkApp4 (mkConst ``HEq [← getLevel programType]) programType program
      (mkAppN sourceType.getAppFn sourceType.getAppArgs) spelled)
  let compiledBody ← match proof? with
    | some certified =>
        let refines ← mkAppM ``RePPL.Inference.Marginal.Marginalize.ReduceCode.Certified.refines #[certified]
        mkAppOptM ``CompiledCollapse.ofRefines
          #[none, none, none, some source, some collapsed, some spelled, some named,
            some graded, some spelledHeq, some refines]
    | none =>
        mkAppOptM ``CompiledCollapse.of
          #[none, none, none, some source, some collapsed, some named, some graded, some spelledHeq]
  let compiled ← liftClosedAux `_collapse_compiled compiledBody
  return (named, record compiled)

open Lean Meta in
/-- `derived` under the mark that names `source`'s declared parameters, so it
prints over the names its author gave them. A source declared without names
leaves `derived` as it is. -/
meta def overParameters (source derived : Expr) : MetaM Expr := do
  let some declared ← Ch.Surface.Core.declarationMark? source Ch.Surface.Core.parameterKey
    | return derived
  return mkMData (KVMap.empty.setName Ch.Surface.Core.parameterKey declared) derived

open Lean Meta Elab Tactic in
meta def marginalizeStep (stx : Syntax) : TacticM Unit := onOwnAccount do
  let goal ← getMainGoal
  let stated ← instantiateMVars (← goal.getType)
  if stated.isAppOfArity ``CompiledCollapse 5 then
    goal.withContext do
      let (spelled, compiled) ← compileCollapse stx stated.getAppArgs[3]!
      unless ← isDefEq stated.getAppArgs[4]! spelled do
        throwError "marginalize: the output is not the collapsed program{indentExpr spelled}"
      goal.assign compiled
      replaceMainGoal []
    return
  if (← collapsedSource? stated).isSome then throwUnsupportedSyntax
  let target ← whnf stated
  unless target.isAppOf ``RePPL.Inference.Core.Answer do throwUnsupportedSyntax
  goal.withContext do
    let (spelled, compiled) ← compileCollapse stx target.appArg!
    let partial_ ←
      if !needsPrepare spelled then
        mkAppOptM ``answerOfCompiled
          #[none, none, none, some target.appFn!.appArg!, none, none, some compiled]
      else
        let outcome ← Rewrite.Prepare.run spelled
          (binderKeys := Ch.Surface.Marks.binderKeys)
          (nodeKeys := #[Ch.Surface.Core.foldKey])
        unless outcome.completion == .normal do
          throwError "marginalize: preparing the collapsed program ran out of fuel before a normal \
            form{indentExpr outcome.prepared.phrase}"
        if outcome.rewrites.isEmpty && outcome.prepared.phrase == spelled then
          mkAppOptM ``answerOfCompiled
            #[none, none, none, some target.appFn!.appArg!, none, none, some compiled]
        else
          let preparedProof ← liftClosedAux `_collapse_prepared outcome.prepared.proof
          mkAppOptM ``answerOfPrepared
            #[none, none, none, some target.appFn!.appArg!, none, none, none, some compiled,
              some preparedProof]
    let .forallE _ answerType _ _ ← whnfR (← inferType partial_) | throwError "marginalize: no answer premise"
    let answer ← mkFreshExprSyntheticOpaqueMVar
      (mkApp answerType.appFn! (← overParameters target.appArg! answerType.appArg!))
    let record := (PlanView.recorded? compiled).elim id PlanView.record
    goal.assign (record (mkApp partial_ answer))
    replaceMainGoal [answer.mvarId!]

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| marginalize) => do marginalizeStep (← getRef)
  | `(tactic| marginalize [ ]) => do marginalizeStep (← getRef)
  | `(tactic| marginalize using $_:term) => do marginalizeStep (← getRef)
  | `(tactic| marginalize $_:ident,*) => do marginalizeStep (← getRef)
  | `(tactic| marginalize!) => do marginalizeStep (← getRef)
  | `(tactic| marginalize! $_:ident,*) => do marginalizeStep (← getRef)
  | `(tactic| marginalize?) => do marginalizeStep (← getRef)
  | `(tactic| marginalize? [ ]) => do marginalizeStep (← getRef)
  | `(tactic| marginalize? $_:ident,*) => do marginalizeStep (← getRef)
  | `(tactic| marginalize!?) => do marginalizeStep (← getRef)
  | `(tactic| marginalize!? $_:ident,*) => do marginalizeStep (← getRef)

syntax "compile_collapse" : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| compile_collapse) => do marginalizeStep (← `(tactic| marginalize))

attribute [scoped law_rewrite exploit (when := delayable) (compiler := compile_collapse)]
  CompiledCollapse.lawRefines

/-- Inspection command that prints the collapsed λCh program (residual followed
by normalized `Prob` readback) produced by `marginalize` for a declared program
or answer `d`. When `d` is already a `Collapsed` answer or an `Answer` whose
script ran `marginalize`, prints the already-built collapsed program directly
without re-running marginalization. For another answer it shows the
delivered λCh program or the single program bundled with its evidence.
A saved `ProgramRewrite` shows its replacement, even between inference steps.
A `#deliver` declaration shows its executable program. An explicit delay
selection asks for a collapse of the named source, including a delivered program.
Sizes, policies and other parameters of the declaration stay symbolic.

Produces no declarations and modifies no environment state, and fails if deriving
`Collapsed d` leaves open obligations.

Surface syntax at top level: `#program myModel`, `#program myModel x, z`
(delay only named latents), `#program myModel []`, or `#program myAnswer`. -/
@[api marginalization]
syntax (name := programCommand) "#program " ident (("[" "]") <|> (colGt ident),+)? : command

open Lean in
/-- The source and the collapsed program of the `marginalize` step an answer's
body holds, when it holds one outside every binder. -/
meta def builtProgram? (body : Expr) : Option (Expr × Expr) := do
  let step ← body.find? fun term =>
    (term.isAppOf ``answerOfPrepared || term.isAppOf ``answerOfCompiled) &&
      term.getAppNumArgs ≥ 6 && !term.hasLooseBVars
  some (step.getArg! 4, step.getArg! 5)

open Lean Meta in
/-- A delivered program uses the source's parameter names only when the
request kept the source context. -/
private meta def sameContext (source program : Expr) : MetaM Bool := do
  let ty ← whnf (← inferType source)
  unless ty.isAppOfArity ``Phrase 2 do return false
  let target ← whnf (← inferType program)
  unless target.isAppOfArity ``Phrase 2 do return false
  isDefEq (ty.getArg! 0) (target.getArg! 0)

open Lean in
private meta def deliveredModel? (env : Environment) : Expr → Option Expr
  | .mdata _ value | .proj _ _ value => deliveredModel? env value
  | .app fn value => do
      let (name, args) := fn.getAppFnArgs
      if name == ``RePPL.Inference.Core.Answer.exhibit then return ← args[3]?
      if name == ``RePPL.Inference.Core.ProgramRewrite.program then return ← args[3]?
      if name == ``Subtype.val then
        if let some source := RePPL.Inference.Core.ProgramRewrite.predicateSource? (← args[1]?) then
          return source
      let field ← env.getProjectionFnInfo? name
      guard (field.numParams == args.size)
      deliveredModel? env value
  | _ => none

open Lean Meta Elab Command RePPL.Ch.Surface.Sites in
meta def spelledProgram (name : Ident) (tactic : Syntax)
    (selection : Bool := false) : CommandElabM Unit := do
  let writes := RePPL.Graphics.reppl.show.write.get (← getOptions)
  let written := name.getId.eraseMacroScopes.toString
  let line := ((← getFileMap).toPosition (name.raw.getPos?.getD 0)).line
  let view? ← liftTermElabM <| PlanView.withProgramParameters name fun constant term type => do
    let body? ← unfoldDefinition? term
    let collapse (source value : Expr) : MetaM (Expr × Expr × Option Expr) := do
      let (spelled, _) ← spell (← mkAppM ``Collapsed.program #[value])
      let (reduced, _) ← ReduceCode.reduceExpr? spelled
      return (source, ← nameBinders source reduced, some value)
    let checkSelection : TermElabM Unit := do
      if selection then
        throwError "#program: select delays on the source model"
    let select : TermElabM (Expr × Expr × Option Expr) := do
      if let some source ← collapsedSource? type then
        checkSelection
        let some value := body? | throwError "#program: {constant} has no body to read"
        return ← collapse source value
      if let some (source, program) := body? >>= builtProgram? then
        checkSelection
        return (source, program, body?)
      let delivered (source program : Expr) : MetaM (Expr × Expr × Option Expr) := do
        let (spelled, _) ← spell (← Ch.Syntax.Binding.Materialize.evalDiscr program)
        return (source, spelled, none)
      unless selection do
        if let some body ← Ch.Registry.Provenance.deliveredBody? term then
          let model := deliveredModel? (← getEnv) body
          return ← delivered (model.getD term) term
      let reduced ← whnfR type
      if let some source := RePPL.Inference.Core.ProgramRewrite.source? reduced then
        checkSelection
        return ← delivered source (← mkProjection term `val)
      if let (``RePPL.Inference.Core.Answer, #[_, _, _, source]) := reduced.getAppFnArgs then
        checkSelection
        let some program ← RePPL.Inference.Core.Answer.program? term
          | throwError "#program: {constant} does not deliver a single λCh program"
        return ← delivered source program
      let collapsed ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Collapsed #[term])
      let remaining ← Tactic.run collapsed.mvarId! (Tactic.evalTactic tactic)
      unless remaining.isEmpty do throwError "#program: the derivation is left open"
      collapse term (← instantiateMVars collapsed)
    let (source, spelled, proof?) ← select
    let displayed ←
      if proof?.isNone && !(← sameContext source spelled) then pure spelled
      else overParameters source spelled
    logInfo m!"{displayed}"
    unless writes do return none
    let targetName :=
      (source.consumeMData.getAppFn.constName?.map (·.getString!)).getD
        ((← ppExpr source).pretty 100)
    let (residualText, residualSpans) ←
      RePPL.Inference.Core.Reading.churchProgramSpans displayed #[targetName, written] 100
    let some proof := proof? | do
      let summary : PlanView.ProgramSummary :=
        { summary := s!"Program delivered by `{written}`." }
      return some (PlanView.programViewJson "exhibit" targetName written summary residualText residualSpans)
    let summary := (← savedPlan? proof).getD
      { summary := s!"Collapsed residual program for `{targetName}`." }
    return some (PlanView.programViewJson "program" targetName written summary residualText residualSpans)
  if let some view := view? then
    PlanView.writeProgramView s!"{written}.program" line view

open Lean Elab Command in
elab_rules : command
  | `(#program $name:ident) => do spelledProgram name (← `(tactic| marginalize))
  | `(#program $name:ident [ ]) => do spelledProgram name (← `(tactic| marginalize [ ])) true
  | `(#program $name:ident $delays:ident,*) => do
      spelledProgram name (← `(tactic| marginalize $delays,*)) true

namespace Outline

open Lean Meta

/-- The arguments of an application that are phrases. -/
meta def phraseArgs (e : Expr) : MetaM (Array Expr) :=
  e.getAppArgs.filterM fun arg => do
    return (← whnfR (← inferType arg)).getAppFn.isConstOf ``Phrase

/-- A family read out of the cell that holds it. -/
meta partial def family (e : Expr) : MetaM Expr := do
  unless e.isAppOf ``Cell.family do return e
  let inner ← whnf e.appArg!
  let .const name _ := inner.getAppFn | return e
  let some (.ctorInfo constructor) := (← getEnv).find? name | return e
  let some index := (getStructureFields (← getEnv) ``Cell).idxOf? `family | return e
  family inner.getAppArgs[constructor.numParams + index]!

/-- A callee printed with its family read out of its cell and its proofs
hidden. -/
meta def shown (e : Expr) : MetaM MessageData := do
  let e := mkAppN e.getAppFn (← e.getAppArgs.mapM family)
  let hidden ← transform e (pre := fun sub => do
    if ← isProof sub then
      return .done (← mkAppOptM ``id #[← inferType sub, sub])
    return .continue)
  return m!"{hidden}"

/-- A value by its head: a call by its callee, a constructor by its name. -/
meta partial def valueHead (e : Expr) : MetaM MessageData := do
  let e ← whnfR e
  let parts ← phraseArgs e
  match e.getAppFn with
  | .const name _ =>
      match name.getString! with
      | "subst" | "call" => shown parts[0]!
      | "rename" | "weaken" => valueHead parts[0]!
      | short => return m!"{short}"
  | _ => return m!"_"

/-- A program by its statements: a call by its callee, a return or a score by
the head of its value, a loop by its start and its turn, a case by its arms. -/
meta partial def outline (e : Expr) (computed : Bool := false) : MetaM (List MessageData) := do
  let e ← whnfR e
  let parts ← phraseArgs e
  let block (label : MessageData) (inner : Expr) : MetaM (List MessageData) := do
    return label :: (← outline inner).map fun line => m!"  {line}"
  let compute : MetaM (List MessageData) := do
    if computed then return [m!"{e.getAppFn}"]
    outline (← whnf e) true
  match e.getAppFn with
  | .const name _ =>
      match name.getString! with
      | "bind" =>
          let first ← outline parts[0]!
          let first := match first with
            | [line] => [line]
            | lines => m!"do" :: lines.map fun line => m!"  {line}"
          return first ++ (← outline parts[1]!)
      | "foldM" => return (← block m!"from" parts[0]!) ++ (← block m!"each" parts[1]!)
      | "sumCases" => return (← block m!"left" parts[1]!) ++ (← block m!"right" parts[2]!)
      | "mem" => block m!"mem" parts[0]!
      | "lift" | "promote" | "rename" | "weaken" | "raiseRight" | "raiseLeft" => outline parts[0]!
      | "ret" => return [m!"return {← valueHead parts[0]!}"]
      | "score" => return [m!"score {← valueHead parts[0]!}"]
      | "subst" | "call" => return [← shown parts[0]!]
      | _ => compute
  | _ => compute

private meta def fromDerivation (constant : Name) : MetaM Expr := do
  if let some value := (← getConstInfo constant).value? then
    let term := value.consumeMData
    if term.isAppOfArity ``Collapsed.mk 14 then
      let presentation ← inferType term.appArg!
      if presentation.isAppOfArity ``Plain 3 then
        return ← mkAppM ``Collapse.program #[presentation.getArg! 1]
  mkAppM ``Collapsed.program #[mkConst constant]

end Outline

open Lean Meta Elab Command in
/-- Print a collapsed program by its statements: the residual, then the draws
of the latents still delayed and the result read back. -/
elab "#outline " name:ident : command => do
  liftTermElabM do
    let constant ← realizeGlobalConstNoOverload name
    let program ← Outline.fromDerivation constant
    withOptions (fun options => options.setBool `pp.proofs false) do
      logInfo (MessageData.joinSep (← Outline.outline program) "\n")

end RePPL.Inference.Marginal.Marginalize

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
