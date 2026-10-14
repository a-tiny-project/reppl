import Lean.Elab.Command
import RePPL.Ch.Syntax

/-! Deliver an answer's exhibit as a compiled definition.

An answer to a continuous request holds a Church program, its exhibit, beside
measures and kernels the compiler makes no code for, so a definition holding
the answer is `noncomputable`. The exhibit itself is data that runs once Choir
lowers it. `#deliver name : type := term` defines `name` as the program `term`
denotes, with the answer around it taken away, and compiles it. The definition
is `term` by `rfl`, and `#eval`, `#guard` and an executable can then run it.

*Exposure* takes the answer away. A projection out of an application of a
constant is replaced by its weak head normal form, so the compiler sees the
exhibit an answer carries rather than the answer, whose other fields hold
measures. Every constant from the current file is unfolded, because its
compiled code exists only after the checks before it, and so is every imported
noncomputable constant whose value is Church code. Once its arguments are
exposed, an imported function is unfolded if an argument that is neither a type
nor a proof still names a noncomputable constant. That pushes a structure
bundling code with a measure into the projection that takes its code. Each step
is definitional, and exposure stops far short of normalizing the program.

A term whose type is the kernel structure `Problib.Measure.Kernel`, through at
most `aliasFuel` reducible aliases at its type's head, and which names an
imported noncomputable constant, is *retained*: the first pass marks it and
leaves it as written wherever it occurs, and an enclosing reduction may still
consume it. A runtime-substituted parent, one with an `implemented_by` or
`extern` implementation or an opaque one, that would unfold only for the
noncomputable names inside marked terms is kept folded. A second pass then
exposes each marked term still present by the full rules, in its local scope,
which removes every mark, and applies the full rules' unfolding decision to
each runtime-substituted parent with its arguments exposed. Every replacement
is definitional. Other parents decide by a retained term as written, where the
full rules decide by its exposure, so the two passes need not deliver every
term the full rules deliver. A compiler error lists the kernel terms the
delivered term still holds.

`#run` (`choir/Church/Run.lean`) exposes its program the same way before it
runs it natively.
-/

set_option autoImplicit false

open Lean Elab Command Meta

namespace RePPL.Choir

open RePPL.Ch

/-- Whether `term` names an imported noncomputable constant. Constants of the
current file are not asked: whether one of them is noncomputable is known only
after its checks. -/
def namesNoncomputable (environment : Environment) (term : Expr) : Bool :=
  (term.find? fun sub => match sub with
    | .const constant _ =>
      (environment.getModuleIdxFor? constant).isSome && isNoncomputable environment constant
    | _ => false).isSome

/-- The `mdata` key that marks a retained term between the two passes. A mark
travels with its term through the visitor's binder reconstruction. -/
private def retainedKey : Name := `RePPL.Choir.retained

/-- `term`, marked as retained. -/
def markRetained (term : Expr) : Expr :=
  .mdata (KVMap.empty.insert retainedKey (.ofBool true)) term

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
def hasRetainedMark (term : Expr) : Bool :=
  (term.find? (retainedMark? · |>.isSome)).isSome

/-- Whether `term` names an imported noncomputable constant outside its
retained marks. -/
def namesNoncomputableOutside (environment : Environment) (term : Expr) : Bool :=
  (term.findExt? fun sub =>
    if (retainedMark? sub).isSome then .done else
    match sub with
    | .const constant _ =>
      if (environment.getModuleIdxFor? constant).isSome && isNoncomputable environment constant
      then .found else .done
    | _ => .visit).isSome

/-- Whether an argument of `expression` that is neither a type nor a proof
satisfies `names`. -/
def carriesData (names : Expr → Bool) (expression : Expr) : MetaM Bool := do
  for argument in expression.getAppArgs do
    if names argument then
      unless (← isProof argument) || (← isType argument) do
        return true
  return false

/-- Whether an argument of `expression` that is neither a type nor a proof names
an imported noncomputable constant. -/
def carriesNoncomputableData (environment : Environment) (expression : Expr) : MetaM Bool :=
  carriesData (namesNoncomputable environment) expression

/-- Whether the compiler runs `function` as other code than its definition: an
`implemented_by` or `extern` implementation, or an opaque constant, which is
how a `partial` definition is compiled. Unfolding such a constant can lose the
code it runs as. -/
def runtimeSubstituted (environment : Environment) (function : Name) : Bool :=
  (Compiler.getImplementedBy? environment function).isSome || isExtern environment function ||
    environment.find? function matches some (.opaqueInfo _)

/-- The kernel structure, named literally: this module does not import the
measure library. `Tests/DeliverKernel.lean` checks that the name resolves. -/
def kernelName : Name := `Problib.Measure.Kernel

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

/-- A term the visitor retained, at one cache miss: the term, and the term with
its type for a diagnostic, in the local context where it was met. -/
structure Retention where
  term : Expr
  shown : MessageData

/-- The retained terms that occur in `term`, outermost first, each shown in the
local context of its occurrence. Binders are opened as they are met, so a
retained term that reads a bound variable is found too. -/
partial def retainedIn (environment : Environment) (term : Expr) : MetaM (Array MessageData) := do
  if ← retained environment term then
    return #[← addMessageContext m!"{term} : {← inferType term}"]
  match term with
  | .app function argument =>
    return (← retainedIn environment function) ++ (← retainedIn environment argument)
  | .lam name domain body info | .forallE name domain body info =>
    let fromDomain ← retainedIn environment domain
    withLocalDecl name info domain fun bound => do
      return fromDomain ++ (← retainedIn environment (body.instantiate1 bound))
  | .letE name type value body _ =>
    let outside := (← retainedIn environment type) ++ (← retainedIn environment value)
    withLetDecl name type value fun bound => do
      return outside ++ (← retainedIn environment (body.instantiate1 bound))
  | .mdata _ inner | .proj _ _ inner => retainedIn environment inner
  | _ => return #[]

/-- `term` as a `Retention`, shown in the current local context. -/
def Retention.of (term : Expr) : MetaM Retention := do
  return { term, shown := ← addMessageContext m!"{term} : {← inferType term}" }

/-- What exposure did beside the full rules: the terms the first pass retained,
one per cache miss, the runtime-substituted parents it kept folded, and the
retained terms the second pass exposed. -/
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
  let exposed ← Meta.transform value (pre := fun expression => do
    if retain then
      if (retainedMark? expression).isSome then return .done expression
      if ← retained environment expression then
        retentions.modify (·.push (← Retention.of expression))
        return .done (markRetained expression)
    let .const function _ := expression.getAppFn | return .continue
    if let some info ← getProjectionFnInfo? function then
      if let some structure_ := expression.getAppArgs[info.numParams]? then
        if ((retainedMark? structure_).getD structure_).getAppFn.isConst then
          let exposed ← whnf expression
          if exposed != expression then return .visit exposed
    let noncomputableCode := !current function && isNoncomputable environment function &&
      (← whnfR (← inferType expression)).isAppOf ``Phrase
    if current function || noncomputableCode then
      if let some unfolded ← unfoldDefinition? expression then
        return .visit unfolded.headBeta
    return .continue)
    (post := fun expression => do
      let .const function _ := expression.getAppFn | return .done expression
      unless ← carriesNoncomputableData environment expression do return .done expression
      if retain && runtimeSubstituted environment function then
        unless ← carriesData (namesNoncomputableOutside environment) expression do
          deferred.modify (·.push (← Retention.of expression))
          return .done expression
      let some unfolded ← unfoldDefinition? expression | return .done expression
      return .visit unfolded.headBeta)
  return (exposed, ← retentions.get, ← deferred.get)

/-- Expose `value`'s program to the compiler, as the module comment describes.
The first pass retains; the second exposes, by the full rules and in its own
scope, each marked term that survives into the result, which removes every
mark, and then applies the full rules' unfolding decision to each
runtime-substituted parent, whose arguments are now exposed. -/
def exposeKeeping (value : Expr) : MetaM Exposure := do
  let environment ← getEnv
  let (first, skips, deferred) ← exposePass value true
  let survivors ← IO.mkRef #[]
  let result ← Meta.transform first
    (pre := fun expression => do
      let some inner := retainedMark? expression | return .continue
      let inner := stripRetainedMarks inner
      survivors.modify (·.push (← Retention.of inner))
      return .done (← exposePass inner false).1)
    (post := fun expression => do
      let .const function _ := expression.getAppFn | return .done expression
      unless runtimeSubstituted environment function do return .done expression
      unless ← carriesNoncomputableData environment expression do return .done expression
      let some unfolded ← unfoldDefinition? expression | return .done expression
      return .done (← exposePass unfolded.headBeta false).1)
  if hasRetainedMark result then
    throwError "exposure left a retained mark in {result}"
  return { result, skips, deferred, survivors := ← survivors.get }

/-- Expose `value`'s program to the compiler, as the module comment describes. -/
def expose (value : Expr) : MetaM Expr :=
  return (← exposeKeeping value).result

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

/-- `#deliver name : type := term` defines `name` in the current namespace as
`term`'s program, exposed, and compiles it, so that `#eval` or an executable can
call it. The definition is `term` by `rfl`. -/
elab "#deliver " name:ident " : " type:term " := " value:term : command => do
  let name := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let type ← Term.elabType type
    let value ← Term.elabTermEnsuringType value type
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    let value ← instantiateMVars (← expose (← instantiateMVars value))
    compileRefusal value <| addAndCompile (Declaration.defnDecl
      (mkDefinitionValEx name [] type value .abbrev .safe []))

end RePPL.Choir
