module
public import RePPL.Api
import Lean.Elab.Command
public meta import Lean.Elab.Command
import RePPL.Ch.Syntax.Notation
public import Lean.Meta.Basic
public import Lean.Compiler.NoncomputableAttr
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.CSimpAttr
public import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.CSimpAttr
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ImplementedByAttr

public import RePPL.Ch.Registry.Provenance
public import RePPL.Ch.Syntax
public import RePPL.Ch.Syntax.Binding.Materialize
public meta import RePPL.Ch.Registry.Provenance
public meta import RePPL.Inference.Core.Answer.Program
public meta import RePPL.Ch.Syntax.Binding.Materialize
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.Match.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.Match
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Simp.SimpTheorems
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Simp.SimpTheorems
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # Extracting a program from an inference proof

An inference script can define a sampler in terms of measures and kernels.
Lean can check a proof about these objects even when its compiler cannot
generate code for them. How can we run the sampler?

For example, `#deliver sample := answer.exhibit` defines `sample` to be the
λCh program in the answer. We can prove `sample = answer.exhibit` by `rfl` and
use `sample` in `#eval`, `#guard` or a compiled executable. To make the
program available to the compiler, we reduce just enough of the answer to
extract the code. We call this step *exposure*. `#run` uses it too.

A projection like `answer.exhibit` is a useful place to reduce. When the
structure contains an imported noncomputable constant with no compiler
replacement (`csimp`), we can often obtain its program field without computing
its other fields. When a compiled function builds a table from its input,
keeping the call intact lets the program compute the table at runtime.

Exposure unfolds definitions in the current file because compiling them would
wait for the preceding kernel checks. It leaves case analysis on locally
declared types intact. Lean can compile the case analysis directly, but
unfolding it would expose a recursor. Exposure also unfolds noncomputable
definitions of λCh code. After processing the arguments of an imported
function, it unfolds the function if a data argument still mentions a
noncomputable constant. This can reveal a projection that discards a measure
and keeps its program.

## Delaying the reduction of kernels

Computing a kernel can be expensive even when an enclosing projection will
discard it. The first pass marks terms of type `Probability.Measure.Kernel`
that mention imported noncomputable constants. It follows up to `aliasFuel`
reducible aliases to recognize the type. It leaves the terms intact so that an
enclosing reduction can eliminate them.

For an opaque definition or one implemented by `implemented_by` or `extern`,
we keep the call intact if only the marked terms would cause it to unfold. The
second pass exposes each surviving marked term in its local context, removes
the marks and reconsiders those calls with the exposed arguments.

Both passes preserve definitional equality. Other functions can make different
unfolding decisions depending on whether their arguments have already been
exposed. Consequently the two passes can fail on a term that immediate
exposure would handle. If compilation fails, the diagnostic lists the kernel
terms that remain. -/

set_option autoImplicit false

open Lean Elab Command Meta

namespace RePPL.Choir.Deliver

open RePPL.Ch RePPL.Ch.Syntax.Core

/-- Whether `constant` is imported and the compiler has no code for it: it is
marked `noncomputable` and no `csimp` theorem replaces it. `Bool.and`, `Bool.or`
and `Bool.not` are marked and replaced, so compiled code runs them. Constants of
the current file are not asked: whether one of them is noncomputable is known
only after its checks. -/
def uncompiled (environment : Environment) (constant : Name) : Bool :=
  (environment.getModuleIdxFor? constant).isSome && isNoncomputable environment constant &&
    !(Compiler.CSimp.ext.getState environment).map.contains constant

/-- Whether `term` names an imported constant the compiler has no code for. -/
def namesNoncomputable (environment : Environment) (term : Expr) : Bool :=
  (term.find? fun sub =>
    match sub with
    | .const constant _ => uncompiled environment constant
    | _ => false).isSome

/-- The `mdata` key that marks a retained term between the two passes. A mark
travels with its term through the visitor's binder reconstruction. -/
def retainedKey : Name := `RePPL.Choir.Deliver.retained

/-- `term`, marked as retained. -/
def markRetained (term : Expr) : Expr := .mdata (KVMap.empty.insert retainedKey (.ofBool true)) term

/-- The term a retained mark wraps, if `term` is one. Other `mdata` is not a
mark. -/
def retainedMark? : Expr → Option Expr
  | .mdata data inner => if data.getBool retainedKey then some inner else none
  | _ => none

/-- `term` with every retained mark removed. A term retained again after an
unfolding may hold marks from before it. -/
partial def stripRetainedMarks (term : Expr) : Expr :=
  term.replace fun sub => (retainedMark? sub).map stripRetainedMarks

/-- Whether `term` holds a retained mark. -/
def hasRetainedMark (term : Expr) : Bool := (term.find? (retainedMark? · |>.isSome)).isSome

/-- Whether `term` names an imported noncomputable constant outside its
retained marks. -/
def namesNoncomputableOutside (environment : Environment) (term : Expr) : Bool :=
  (term.findExt? fun sub =>
    if (retainedMark? sub).isSome then .done
    else
      match sub with
      | .const constant _ =>
          if uncompiled environment constant then .found else .done
      | _ => .visit).isSome

/-- Whether an argument of `expression` that is neither a type nor a proof
satisfies `names`. -/
def carriesData (names : Expr → Bool) (expression : Expr) : MetaM Bool := do
  for argument in expression.getAppArgs do
    if names argument then unless (← isProof argument) || (← isType argument) do return true
  return false

def carriesDataM (names : Expr → IO Bool) (expression : Expr) : MetaM Bool := do
  for argument in expression.getAppArgs do
    if ← names argument then unless (← isProof argument) || (← isType argument) do return true
  return false

partial def checkExprCached (cache : IO.Ref (ExprMap Bool))
    (pred : Expr → Bool) (skip : Expr → Bool := fun _ => false) (term : Expr) : IO Bool := do
  if let some cached := (← cache.get)[term]? then return cached
  let answer ←
    if skip term then pure false
    else if pred term then pure true
    else
      match term with
      | .app fn arg => do
          if ← checkExprCached cache pred skip fn then pure true
          else checkExprCached cache pred skip arg
      | .lam _ domain body _ | .forallE _ domain body _ => do
          if ← checkExprCached cache pred skip domain then pure true
          else checkExprCached cache pred skip body
      | .letE _ type value body _ => do
          if ← checkExprCached cache pred skip type then pure true
          else if ← checkExprCached cache pred skip value then pure true
          else checkExprCached cache pred skip body
      | .mdata _ inner | .proj _ _ inner => checkExprCached cache pred skip inner
      | _ => pure false
  cache.modify (·.insert term answer)
  return answer

/-- Whether an argument of `expression` that is neither a type nor a proof names
an imported noncomputable constant. -/
def carriesNoncomputableData (environment : Environment) (expression : Expr) : MetaM Bool :=
  carriesData (namesNoncomputable environment) expression

/-- Whether the compiler runs `function` as other code than its definition: an
`implemented_by` or `extern` implementation, or an opaque constant, which is
how a `partial` definition is compiled. Unfolding such a constant can lose the
code it runs as. -/
def runtimeSubstituted (environment : Environment) (function : Name) : Bool :=
  (Compiler.getImplementedBy? environment function).isSome ||
    isExtern environment function ||
    getOriginalConstKind? environment function == some .opaque

/-- The fully qualified name of the kernel structure. Using its name lets this
module recognize kernels without importing the measure library. -/
def kernelName : Name := `Probability.Measure.Kernel

/-- The reducible aliases `kernelHead` expands at most. -/
def aliasFuel : Nat := 4

/-- Whether `type`'s head is the kernel structure after at most `fuel`
expansions of a reducible definition at the head. An expansion is the
definition's body at the head's levels, applied to the head's arguments by
beta, and nothing else: no smart unfolding, matcher or projection reduction.
Any other head answers no, and so does running out of fuel. -/
def kernelHead (type : Expr) (fuel : Nat) : CoreM Bool := do
  let .const name levels := type.getAppFn | return false
  if name == kernelName then return true
  match fuel with
  | 0 => return false
  | fuel + 1 =>
    unless (← getReducibilityStatus name) == .reducible do return false
    let some info := (← getEnv).find? name | return false
    unless info matches .defnInfo _ do return false
    kernelHead ((info.instantiateValueLevelParams! levels).beta type.getAppArgs) fuel

/-- Whether exposure retains `term`: its type is the kernel structure
(`kernelHead`) and it names an imported noncomputable constant. The answer
reads `term` alone, so every occurrence of one expression gets the same one.
A binder's type is never a kernel, so binders are not asked. -/
def retained (environment : Environment) (term : Expr) : MetaM Bool := do
  match term with
  | .fvar .. | .bvar .. | .mvar .. | .sort .. | .lit .. | .lam .. | .forallE .. => return false
  | _ =>
      unless ← kernelHead (← inferType term) aliasFuel do return false
      return namesNoncomputable environment term

def retainedWith (namesNoncomp : Expr → IO Bool) (term : Expr) : MetaM Bool := do
  match term with
  | .fvar .. | .bvar .. | .mvar .. | .sort .. | .lit .. | .lam .. | .forallE .. => return false
  | _ =>
      unless ← kernelHead (← inferType term) aliasFuel do return false
      namesNoncomp term

/-- Whether `term` names a noncomputable constant once the current file's
definitions are unfolded: an imported one with no code, or an axiom of the
current file. `known` holds the answer for each constant of the current file
already asked. A theorem needs no code. -/
partial def lacksCode (environment : Environment) (known : IO.Ref (Std.HashMap Name Bool))
    (term : Expr) : MetaM Bool := do
  for constant in term.getUsedConstants do
    if (environment.getModuleIdxFor? constant).isSome then
      if uncompiled environment constant then return true
    else
      let answer ← match (← known.get)[constant]? with
        | some answer => pure answer
        | none => do
            known.modify (·.insert constant false)
            let answer ← match environment.find? constant with
              | some (.defnInfo info) => lacksCode environment known info.value
              | some (.axiomInfo _) => pure true
              | _ => pure false
            known.modify (·.insert constant answer)
            pure answer
      if answer then return true
  return false

partial def lacksCodeCached (environment : Environment)
    (known : IO.Ref (Std.HashMap Name Bool)) (exprCache : IO.Ref (ExprMap Bool))
    (term : Expr) : MetaM Bool := do
  if let some cached := (← exprCache.get)[term]? then return cached
  let answer ← match term with
    | .const constant _ =>
        if (environment.getModuleIdxFor? constant).isSome then
          pure (uncompiled environment constant)
        else
          match (← known.get)[constant]? with
          | some answer => pure answer
          | none => do
              known.modify (·.insert constant false)
              let answer ← match environment.find? constant with
                | some (.defnInfo info) => lacksCodeCached environment known exprCache info.value
                | some (.axiomInfo _) => pure true
                | _ => pure false
              known.modify (·.insert constant answer)
              pure answer
    | .app fn arg => do
        if ← lacksCodeCached environment known exprCache fn then pure true
        else lacksCodeCached environment known exprCache arg
    | .lam _ domain body _ | .forallE _ domain body _ => do
        if ← lacksCodeCached environment known exprCache domain then pure true
        else lacksCodeCached environment known exprCache body
    | .letE _ type value body _ => do
        if ← lacksCodeCached environment known exprCache type then pure true
        else if ← lacksCodeCached environment known exprCache value then pure true
        else lacksCodeCached environment known exprCache body
    | .mdata _ inner | .proj _ _ inner => lacksCodeCached environment known exprCache inner
    | _ => pure false
  exprCache.modify (·.insert term answer)
  return answer

/-- A term the visitor retained, at one cache miss: the term, and the term with
its type for a diagnostic, in the local context where it was met. -/
structure Retention where
  term : Expr
  shown : MessageData

/-- The retained terms that occur in `term`, outermost first, each shown in the
local context of its occurrence. Binders are opened as they are met, so a
retained term that reads a bound variable is found too. -/
partial def retainedIn (environment : Environment) (term : Expr) : MetaM (Array MessageData) := do
  if ← retained environment term then return #[← addMessageContext m!"{term} : {← inferType term}"]
  match term with
  | .app function argument =>
      return (← retainedIn environment function) ++ (← retainedIn environment argument)
  | .lam name domain body info | .forallE name domain body info =>
      let fromDomain ← retainedIn environment domain
      withLocalDecl name info domain
        fun bound => do return fromDomain ++ (← retainedIn environment (body.instantiate1 bound))
  | .letE name type value body _ =>
      let outside := (← retainedIn environment type) ++ (← retainedIn environment value)
      withLetDecl name type value
        fun bound => do return outside ++ (← retainedIn environment (body.instantiate1 bound))
  | .mdata _ inner | .proj _ _ inner => retainedIn environment inner
  | _ => return #[]

/-- `term` as a `Retention`, shown in the current local context. -/
def Retention.of (term : Expr) : MetaM Retention := do
  return { term, shown := ← addMessageContext m!"{term} : {← inferType term}" }

/-- Count the kernel terms marked on cache misses, the calls kept intact
because of those marks, and the marked terms that required exposure in the
second pass. -/
structure Exposure where
  result : Expr
  skips : Array Retention
  deferred : Array Retention
  survivors : Array Retention

/-- One pass of the visitor over `value`. Without `retain` it is the full rules
of the module comment. With `retain`, a retained term is marked and left as
written, a projection whose structure is a marked constant application is
reduced as the full rules reduce it unmarked, and a runtime-substituted parent
that would unfold only for the noncomputable names inside marks is kept folded,
for the second pass to decide. Returns the result, the retained terms and the
parents kept folded. -/
def exposePass (value : Expr) (retain : Bool) :
    MetaM (Expr × Array Retention × Array Retention) := do
  let environment ← getEnv
  let current (constant : Name) := (environment.getModuleIdxFor? constant).isNone
  let retentions ← IO.mkRef #[]
  let deferred ← IO.mkRef #[]
  let known ← IO.mkRef {}
  let lacksCache ← IO.mkRef ({} : ExprMap Bool)
  let mayExposeCache ← IO.mkRef ({} : ExprMap Bool)
  let noncompCache ← IO.mkRef ({} : ExprMap Bool)
  let noncompOutsideCache ← IO.mkRef ({} : ExprMap Bool)
  let mayExpose (term : Expr) : IO Bool :=
    checkExprCached mayExposeCache (fun sub =>
      sub.constName?.any fun name => current name || uncompiled environment name) (term := term)
  let namesNoncomp (term : Expr) : IO Bool :=
    checkExprCached noncompCache (fun sub =>
      sub.constName?.any fun name => uncompiled environment name) (term := term)
  let namesNoncompOutside (term : Expr) : IO Bool :=
    checkExprCached noncompOutsideCache
      (fun sub => sub.constName?.any fun name => uncompiled environment name)
      (fun sub => (retainedMark? sub).isSome)
      term
  let projectTarget (structure_ : Expr) : Option Expr :=
    let inner := (retainedMark? structure_).getD structure_
    if inner.getAppFn.isConst || inner.isProj || inner.isLet || inner.isHeadBetaTarget then
      some inner
    else none
  let exposed ← Meta.transform value (pre := fun original => do
      let mut expression := original
      repeat
        Core.checkSystem "#deliver exposure"
        unless ← mayExpose expression do return .done expression
        if retain then
          if (retainedMark? expression).isSome then return .done expression
          if ← retainedWith namesNoncomp expression then
            if expression != original then return .visit expression
            retentions.modify (·.push (← Retention.of expression))
            return .done (markRetained expression)
        let fn := expression.getAppFn
        if let .proj _ idx structure_ := fn then
          if let some inner := projectTarget structure_ then
            if ← lacksCodeCached environment known lacksCache expression then
              if let some field ← projectCore? (← Syntax.Binding.Materialize.evalDiscr inner) idx then
                expression := (mkAppN field expression.getAppArgs).headBeta
                continue
        let .const function _ := fn | return .continue expression
        if let some info ← getProjectionFnInfo? function then
          if let some structure_ := expression.getAppArgs[info.numParams]? then
            if let some inner := projectTarget structure_ then
              if ← lacksCodeCached environment known lacksCache expression then
                if let some field ← projectCore? (← Syntax.Binding.Materialize.evalDiscr inner) info.i then
                  let arguments := expression.getAppArgs
                  expression := (mkAppN field arguments[(info.numParams + 1)...arguments.size]).headBeta
                  continue
        let syntaxDataType (type : Expr) : Bool :=
          type.isAppOf ``Phrase || type.isAppOf ``Syntax.Type.Ty ||
          type.isConstOf ``Syntax.Type.Children || type.isAppOf ``Syntax.Type.Fields ||
          type.isAppOf ``Syntax.Type.FieldList || type.isConstOf ``Syntax.Type.Shape ||
          type.isAppOf ``Syntax.Core.Judgment || type.isConstOf ``Syntax.Type.Grade ||
          type.isAppOf ``Syntax.Core.LiteralForm
        let noncomputableCode := uncompiled environment function &&
          syntaxDataType (← whnfR (← inferType expression))
        if (current function && !isAuxRecursor environment function) || noncomputableCode then
          if let some unfolded ← unfoldDefinition? expression then
            expression := unfolded.headBeta
            continue
        if retain && expression != original && runtimeSubstituted environment function then
          return .visit expression
        return .continue expression
      return .done expression) (post := fun expression => do
      let .const function _ := expression.getAppFn | return .done expression
      unless ← carriesDataM namesNoncomp expression do return .done expression
      if retain && runtimeSubstituted environment function then
        unless ← carriesDataM namesNoncompOutside expression do
          deferred.modify (·.push (← Retention.of expression))
          return .done expression
      let some unfolded ← unfoldDefinition? expression | return .done expression
      return .visit unfolded.headBeta)
  return (exposed, ← retentions.get, ← deferred.get)

/-- Extract the program from `value`. First delay reduction of kernel terms
that a projection may discard. Then expose the surviving terms in their local
contexts and reconsider calls with runtime implementations. -/
def exposeKeeping (value : Expr) : MetaM Exposure := do
  let environment ← getEnv
  let (first, skips, deferred) ← exposePass value true
  let survivors ← IO.mkRef #[]
  let markCache ← IO.mkRef ({} : ExprMap Bool)
  let noncompCache ← IO.mkRef ({} : ExprMap Bool)
  let hasMark (term : Expr) : IO Bool :=
    checkExprCached markCache (fun sub => (retainedMark? sub).isSome) (term := term)
  let namesNoncomp (term : Expr) : IO Bool :=
    checkExprCached noncompCache (fun sub =>
      sub.constName?.any fun name => uncompiled environment name) (term := term)
  let result ← Meta.transform first (pre := fun expression => do
      unless (← hasMark expression) || (← namesNoncomp expression) do
        return .done expression
      let some inner := retainedMark? expression | return .continue
      let inner := stripRetainedMarks inner
      survivors.modify (·.push (← Retention.of inner))
      return .done (← exposePass inner false).1) (post := fun expression => do
      let .const function _ := expression.getAppFn | return .done expression
      unless runtimeSubstituted environment function do return .done expression
      unless ← carriesDataM namesNoncomp expression do return .done expression
      let some unfolded ← unfoldDefinition? expression | return .done expression
      return .done (← exposePass unfolded.headBeta false).1)
  if hasRetainedMark result then throwError "exposure left a retained mark in {result}"
  return { result, skips, deferred, survivors := ← survivors.get }

/-- Reduce residual `FieldList.rec` / `FieldList.parts._f` nodes left when
reducible WHNF unfolded `@[reducible] FieldList.parts` during tactic elaboration
so the Lean code generator never encounters the unexported auxiliary `._f`. -/
def cleanSyntaxRecursors (value : Expr) : MetaM Expr := do
  let targetCache ← IO.mkRef ({} : ExprMap Bool)
  let hasTarget (e : Expr) : IO Bool :=
    checkExprCached targetCache (fun sub =>
      sub.isConstOf ``RePPL.Ch.Syntax.Type.FieldList.rec ||
      sub.isConstOf `RePPL.Ch.Syntax.Type.FieldList.parts._f) (term := e)
  unless ← hasTarget value do return value
  Meta.transform value (pre := fun e => do
    unless ← hasTarget e do return .done e
    let tryReduce : MetaM TransformStep := do
      let next ← whnf e
      if next != e then return .visit next
      return .continue e
    if e.isAppOf ``RePPL.Ch.Syntax.Type.FieldList.rec && e.getAppNumArgs >= 21 then
      return ← tryReduce
    if e.isAppOf `RePPL.Ch.Syntax.Type.FieldList.parts._f && e.getAppNumArgs >= 4 then
      return ← tryReduce
    match e with
    | .proj ``PProd _ inner =>
        if inner.isAppOf ``PProd.mk || inner.isAppOf ``RePPL.Ch.Syntax.Type.FieldList.rec then
          return ← tryReduce
        return .continue e
    | _ =>
        if (e.isAppOf ``PProd.fst || e.isAppOf ``PProd.snd) && e.getAppNumArgs >= 3 then
          let inner := e.getAppArgs[2]!
          if inner.isAppOf ``PProd.mk || inner.isAppOf ``RePPL.Ch.Syntax.Type.FieldList.rec then
            return ← tryReduce
        return .continue e)

/-- Expose `value`'s program to the compiler, as the module comment describes. -/
def expose (value : Expr) : MetaM Expr := do
  cleanSyntaxRecursors (← exposeKeeping value).result

/-- Run `compile`, the compilation of the delivered term `value`, at once
rather than in a later task, so that its error reaches this caller. An error
is kept as it is, and the retained terms that occur in `value` are added after
it; they are recorded beside the failure, not named as its cause. Runtime,
interrupt and internal exceptions pass unchanged. -/
def compileRefusal {α : Type} (value : Expr) (compile : MetaM α) : MetaM α := do
  try withOptions (Elab.async.set · false) compile catch error =>
    if error.isRuntime || error.isInterrupt then throw error
    let .error ref message := error | throw error
    let survivors ← retainedIn (← getEnv) value
    if survivors.isEmpty then throw error
    throw (.error ref m!"{message}\nthe delivered term still holds these kernel \
      terms:{indentD (MessageData.joinSep survivors.toList "\n")}")

/-- `term` unfolded a step at a time, until its head is a constant `stop` holds
of. `none` when the unfolding ends before one. -/
partial def unfoldTo? (stop : Name → Bool) (term : Expr) : MetaM (Option Expr) := do
  if term.getAppFn.constName?.any stop then return some term
  let reduced ← whnfCore term
  if reduced != term then return ← unfoldTo? stop reduced
  let some unfolded ← unfoldDefinition? term | return none
  unfoldTo? stop unfolded

/-- `term` unfolded until its head is a constructor or `TypeNotation.named`, the
record spelling, and so on through their arguments: a Church type as the
judgment notation spells it. A term that reaches neither is kept as it is. -/
partial def spelledOut (term : Expr) : MetaM Expr := do
  let env ← getEnv
  let spelling (head : Name) := env.isConstructor head || head == ``Syntax.Type.Glyph.named
  let some reduced ← unfoldTo? spelling term | return term
  return mkAppN reduced.getAppFn (← reduced.getAppArgs.mapM spelledOut)

/-- The program type `type` unfolds to at default transparency, `Code Γ grade τ` or
`Val Γ τ` as `Γ ⊢ …` spells it, with `Γ`, `grade` and `τ` spelled out. `none`
when `type` unfolds to no program type. -/
def programType? (type : Expr) : MetaM (Option Expr) := withDefault do
  let some type ← unfoldTo? [``Code, ``Val, ``Phrase].contains type
    | return none
  let arguments ← type.getAppArgs.mapM spelledOut
  match type.getAppFn.constName?, arguments with
  | some ``Phrase, #[context, judgment] =>
    match judgment.getAppFn.constName?, judgment.getAppArgs with
    | some ``Judgment.code, #[grade, result] =>
      return mkApp3 (mkConst ``Code) context grade result
    | some ``Judgment.val, #[result] => return mkApp2 (mkConst ``Val) context result
    | _, _ => return none
  | _, _ => return mkAppN type.getAppFn arguments

/-- Refuse `#deliver name := term`, whose `term` has type `type`, for the reason
`why`, and ask for the annotation. -/
def refuseInferred {α : Type} (name : Name) (term : Syntax) (type : Expr) (why : MessageData) :
    MetaM α :=
  throwErrorAt term m!"cannot infer the type of `{name}`: the term's \
    type{indentExpr type}\n{why}, so state it as `#deliver {name} : type := term`"

/-- The type `#deliver name := term` gives `name`: the program type that the type
of `value`, the elaborated `term`, unfolds to. -/
def deliveredType (name : Name) (term : Syntax) (value : Expr) : MetaM Expr := do
  let inferred ← instantiateMVars (← inferType value)
  if inferred.hasMVar then refuseInferred name term inferred "still has metavariables"
  let some type ← programType? inferred
    | refuseInferred name term inferred "does not unfold to a program type `Γ ⊢ …`"
  return type

initialize registerTraceClass `RePPL.Choir.Deliver.phases

def realizeCodeStep (value : Expr) : MetaM (Expr × Option Expr) := do
  unless (← whnfR (← inferType value)).isAppOf ``Phrase do return (value, none)
  let environment ← getEnv
  let start ← IO.getNumHeartbeats
  let compiledProjection (term : Expr) : Bool := Id.run do
    let producer ← match term.getAppFn with
      | .proj _ _ inner => pure inner
      | .const name _ =>
        let some info := environment.getProjectionFnInfo? name | return false
        let some inner := term.getAppArgs[info.numParams]? | return false
        pure inner
      | _ => return false
    let .const name _ := producer.consumeMData.getAppFn | return false
    return !environment.isConstructor name && !namesNoncomputable environment term
  let (ready, proof) ← RePPL.Ch.Syntax.Binding.Materialize.certified value
    (knownReady := compiledProjection)
  trace[RePPL.Choir.Deliver.phases] "deliver realization+certificate raw={(← IO.getNumHeartbeats) - start}"
  trace[RePPL.Choir.Deliver.phases] "ready noncomputable constants: {ready.getUsedConstants.filter (uncompiled environment)}"
  if ready == value then return (value, none)
  let finishing ← IO.getNumHeartbeats
  let exposed ← if namesNoncomputable environment ready then expose ready else pure ready
  trace[RePPL.Choir.Deliver.phases] "deliver post-realization exposure raw={(← IO.getNumHeartbeats) - finishing}"
  trace[RePPL.Choir.Deliver.phases] "exposed noncomputable constants: {exposed.getUsedConstants.filter (uncompiled environment)}"
  return (exposed, some (← mkExpectedTypeHint proof (← mkEq value exposed)))

partial def realizeCodeLoop (environment : Environment) (seen : Std.HashSet Expr)
    (value : Expr) (proof : Option Expr) : MetaM (Expr × Option Expr) := do
  trace[RePPL.Choir.Deliver.phases] "deliver realization round {seen.size + 1}"
  let (ready, step) ← realizeCodeStep value
  Core.checkMaxHeartbeats "#deliver realization"
  let proof ← match proof, step with
    | some earlier, some step => some <$> mkEqTrans earlier step
    | none, step => pure step
    | earlier, none => pure earlier
  if ready == value || seen.contains ready || !namesNoncomputable environment ready then
    return (ready, proof)
  realizeCodeLoop environment (seen.insert value) ready proof

/-- The realized program for `value`, with a proof that `value` equals it when
realization changed it. -/
def realizeCode (value : Expr) : MetaM (Expr × Option Expr) := do
  realizeCodeLoop (← getEnv) {} value none

/-- `#deliver exact := filter` extracts the program in an inference answer and
defines `exact` to be that program. We can also select the program explicitly,
e.g. `#deliver exact : [ℝ>0] ⊢ Prob (ℝ × ℝ≥0) := filter.exhibit`.

The term must specify a single λCh program of concrete type. It can contain
proofs along with the program, as in `plan : {p // P p}`. In that case
`#deliver code := plan` selects `plan.val`. The resulting definition is equal
to the selected program by `rfl`.

The command records the program in `Ch.Registry.Provenance.deliveredTerms`.
When the compiler needs a simplified implementation, the kernel checks
`name.eq_realized : @name = @name.realized` and `csimp` selects
`name.realized` for execution. -/
@[api commands]
syntax (name := deliverCommand) "#deliver " ident (" : " term)? " := " term : command

@[command_elab deliverCommand] meta def elabDeliver : CommandElab := fun stx => do
  let written := stx[1]
  let name := (← getCurrNamespace) ++ written.getId
  liftTermElabM do
    let type? ← if stx[2].isNone then pure none else some <$> Term.elabType stx[2][1]
    let value ← Term.elabTerm stx[4] type?
    let value ← withRef stx[4] do
      let actual ← whnf (← inferType value)
      let requested ← type?.mapM fun ty => whnf ty
      if actual.isAppOf ``RePPL.Inference.Core.Answer && requested.all (·.isAppOf ``Phrase) then
        let some program ← RePPL.Inference.Core.Answer.program? value
          | throwError "#deliver: this answer does not deliver a single λCh program. \
              Select the program explicitly from its exhibit."
        Term.ensureHasType type? program
      else if actual.isAppOf ``Subtype && requested.all (·.isAppOf ``Phrase) then
        let program ← RePPL.Inference.Core.Answer.singleProgram? value
        Term.ensureHasType type? (program.getD value)
      else Term.ensureHasType type? value
    Term.synthesizeSyntheticMVarsNoPostponing
    let source ← instantiateMVars value
    let type ← match type? with
      | some type => instantiateMVars type
      | none => deliveredType written.getId stx[4] source
    let value ← instantiateMVars (← expose source)
    let (ready, proof) ← realizeCode value
    compileRefusal ready <| withExporting do
      let compiled := if ready == value then name else name.str "realized"
      let program := Declaration.defnDecl (mkDefinitionValEx compiled [] type ready .abbrev .safe [])
      let adding ← IO.getNumHeartbeats
      addDecl program
      trace[RePPL.Choir.Deliver.phases] "deliver program kernel raw={(← IO.getNumHeartbeats) - adding}"
      let compiling ← IO.getNumHeartbeats
      compileDecl program
      trace[RePPL.Choir.Deliver.phases] "deliver Lean compile raw={(← IO.getNumHeartbeats) - compiling}"
      unless compiled == name do
        let some proof := proof | throwError "#deliver: realization changed the program without a proof"
        addDecl (Declaration.defnDecl (mkDefinitionValEx name [] type value .abbrev .safe []))
        let proof ← instantiateMVars proof
        let replacement := name.str "eq_realized"
        let checking ← IO.getNumHeartbeats
        addDecl (Declaration.thmDecl
          { name := replacement
            levelParams := (collectLevelParams {} proof).params.toList
            type := ← mkEq (mkConst name) (mkConst compiled)
            value := proof })
        trace[RePPL.Choir.Deliver.phases] "deliver certificate kernel raw={(← IO.getNumHeartbeats) - checking}"
        Compiler.CSimp.add replacement .global
    modifyEnv (Registry.Provenance.deliveredTerms.addEntry · (name, source))

end RePPL.Choir.Deliver

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
